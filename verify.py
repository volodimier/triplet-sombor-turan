"""Build the Lean project, check statements and audit axioms, then replay."""
import json
import tempfile
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "TSO.balanced_sums",
    "TSO.balance",
    "TSO.mem_connectedTriples",
    "TripletTuran.moment_bounds",
    "TripletTuran.labelled_gap",
    "TSO.counts_le",
    "TSO.counts_multi",
    "TSO.cap_mono",
    "TSO.cap_deficit",
    "TSO.dominate",
    "TripletTuran.empty_competes",
    "TripletTuran.mem_connectedTriples_iff_induce",
    "TripletTuran.index_eq",
    "TripletTuran.index_iso",
    "TSO.multi_degree",
    "TSO.sum_part",
    "TSO.sum_multi",
    "TSO.multi_degree_sum",
    "TSO.multi_caps",
    "TSO.degrees_balanced",
    "TSO.turan_colors",
    "TSO.colors_balanced",
    "TSO.multi_degree_lower",
    "TSO.transfer",
    "TSO.score_gap",
}
TARGETS = {
    "TripletTuran.admissible",
    "TripletTuran.gap_positive",
    "TripletTuran.gap_bound",
    "TripletTuran.maximum",
    "TripletTuran.minimum_gap",
}


def check_configuration():
    config = json.loads((ROOT / "comparator.json").read_text())
    if (config["challenge_module"] != "Challenge" or config["solution_module"] != "Solution"
            or set(config["theorem_names"]) != TARGETS or len(config["theorem_names"]) != len(TARGETS)
            or config["definition_names"] or set(config["permitted_axioms"]) != STANDARD):
        raise SystemExit("Comparator configuration differs from the five audited statements")
    sources = [*ROOT.glob("*.lean"), *ROOT.glob("Turan/*.lean")]
    for path in sources:
        text = path.read_text()
        if not re.search(r"^module$", text, re.M) or len(text.splitlines()) > 10000:
            raise SystemExit(f"Unexpected module header or length in {path.name}")
        if path.name != "Challenge.lean" and re.search(r"\b(sorry|admit|native_decide|sorryAx)\b", text):
            raise SystemExit(f"Unexpected proof shortcut in {path.name}")
    print(f"Checked {len(sources)} Lean files and {len(TARGETS)} Comparator targets.", flush=True)


def run(*cmd):
    print("$", " ".join(cmd), flush=True)
    p = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    print(p.stdout, end="", flush=True)
    p.check_returncode()
    return p.stdout


def audit(file, expected):
    out = run("lake", "env", "lean", "-DwarningAsError=true", file)
    seen = set()
    for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out):
        seen.add(name)
        extra = {a.strip() for a in raw.split(",")} - STANDARD
        if extra:
            raise SystemExit(f"Unexpected axioms for {name}: {extra}")
    if seen != expected:
        raise SystemExit(f"Mismatch in audited theorems: {seen ^ expected}")


if __name__ == "__main__":
    check_configuration()
    run("lean", "--version")
    run("lake", "build")
    run("lake", "build", "Challenge")  # This specification has intentional holes.
    audit("Audit.lean", EXPECTED | TARGETS)
    audit("StatementCheck.lean", {"StatementCheck." + name for name in (
        "same_index triangleFree_iff bijective_label bipartiteIso same_shape gap_bound triangleFree_maximum conjecture2"
    ).split()})
    output = run("lake", "env", "lean", "-DwarningAsError=true", "--run", "Replay.lean")
    if "Kernel replay passed." not in output or any("OK  " + n not in output for n in EXPECTED | TARGETS):
        raise SystemExit("Missing replay result")
    print("Local Lean checks passed. Run Comparator separately.", flush=True)
    with tempfile.TemporaryDirectory() as d:
        binary = str(Path(d) / "exhaustive")
        run("g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
            "tests/exhaustive.cpp", "-o", binary)
        test = run(binary)
        if "Passed for 2131016 labeled graphs and 10109098 admissible graph/r pairs." not in test:
            raise SystemExit("Exhaustive check incomplete")
    print("All checks in verify.py passed.")
