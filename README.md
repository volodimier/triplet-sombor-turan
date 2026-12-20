# A quantitative Turán theorem for the triplet Sombor index

**Volodymyr Osmuk** (Project lead) · [@volodimier](https://github.com/volodimier) · [ORCID 0009-0000-4026-2249](https://orcid.org/0009-0000-4026-2249) · [Citation](CITATION.cff)

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean statements](Challenge.lean) · [Verification report](Palomar-Checks.txt)

**Registered on 19 December 2026** · [PALOMAR-2026-12-19-000225 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000225&version=1) · [Verified commit 4e2a401f](https://github.com/volodimier/triplet-sombor-turan/tree/4e2a401f8184e5b5beb3772da118f5c361df3f7b) · [Hosted verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50282775473)

The paper and proof guide were revised on 20 December 2026. All Lean files, dependency pins and Comparator settings match the registered commit. [SHA256SUMS](SHA256SUMS) covers the current checkout.

How should we connect $n$ dots to maximize the triplet Sombor index if no $r+1$ dots may all be joined to each other?

**Split the dots as evenly as possible into $r$ groups. Join every two dots from different groups and leave each group internally edgeless.** This is the Turán graph $T_r(n)$. Every winner has this shape, up to renaming the dots. The result holds for every $n\ge3$ and $2\le r\le n$, including disconnected competitors.

For instance, take six dots and forbid four mutually connected dots. The winning groups have sizes $2,2,2$. Every vertex has degree four. All 20 triples are connected, so the score is $20\sqrt{4^2+4^2+4^2}=80\sqrt3$. There are 15 ways to pair the six labels and they all give the same graph up to relabelling.

## What Lean proves

Write $d_G(v)$ for the degree of $v$ in the full graph. The score counts each connected induced three-vertex set once, even when it forms a triangle.

$$
\operatorname{TSO}(G)=\sum_{\substack{S\subseteq V(G),\ |S|=3 \\ G[S]\ \mathrm{connected}}}
\sqrt{\sum_{v\in S}d_G(v)^2}.
$$

For every finite simple undirected graph $G$ satisfying the clique restriction and $G\not\cong T_r(n)$,

$$
\operatorname{TSO}(T_r(n))-\operatorname{TSO}(G)
\;\ge\;\frac{\sqrt3}{48}n(n-2)>0.
$$

A closest competing graph exists for each $n,r$. The formula is a **lower bound** on its loss. The precise minimum can be larger. In the six-dot example, the bound is about $0.8660$ and the exhaustive check places the true minimum loss between $14.720423644749$ and $14.720423644788$. Classifying all runners-up and deriving a sharp formula for arbitrary $n,r$ remain outside this result.

| Lean declaration in `TripletTuran` | Claim |
| --- | --- |
| `admissible` | The Turán graph is connected and obeys the restriction. |
| `gap_positive` | The displayed bound is positive. |
| `gap_bound` | The bound applies to each nonisomorphic competitor on any finite vertex type. |
| `maximum` | The Turán graph maximizes the score, with equality exactly up to isomorphism. |
| `minimum_gap` | Among labelled graphs on $n$ vertices a closest competing graph exists and satisfies the bound. |

The five independent specifications are in [Challenge.lean](Challenge.lean). [Solution.lean](Solution.lean) imports the proofs, including [admissibility](Turan/Examples.lean), without importing Challenge. [Proof.md](Proof.md) follows the Lean argument.

## Connection to the earlier project

At $r=2$, the forbidden clique is a triangle. [StatementCheck.lean](StatementCheck.lean) proves that the index agrees with the earlier definition, that the two triangle exclusions agree, and that odd and even labels give an explicit isomorphism to the balanced complete bipartite graph. It derives the original connected case of Conjecture 2 of Ding, Zuo and Jahanbani with $n\ge4$. It also proves the version with $n\ge3$ and disconnected graphs, with a gap.

The triangle-free case was posed for connected graphs by [Ding, Zuo and Jahanbani](https://doi.org/10.46793/match.98-1.46726) in Conjecture 2. Earlier proofs by [Pengcheng Zhou](https://doi.org/10.5281/zenodo.25273354) and [Zachary J. Lewis](https://github.com/ZachL111/open-conjectures-public/blob/v2026.12.16/problems/graph-hunt-2/triplet-sombor/triplet-sombor.pdf) cover disconnected graphs as well. At $r=n$, every graph is allowed and the qualitative conclusion recovers Proposition 5 of Ding, Zuo and Jahanbani. The present theorem treats all the intermediate clique restrictions too, and gives a uniform quantitative gap.

The original [triplet-sombor-proof](https://github.com/volodimier/triplet-sombor-proof) addresses all three published conjectures. This project adapts definitions and proofs about connected triples and relabelling from that MIT-licensed project. It builds independently using Mathlib.

## Reproduce the checks

Use Lean and Mathlib 4.37.0, pinned in this project. With elan, Git, Python 3 and a GNU C++17 compiler installed, run these from the project root.

```sh
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Extremal.Turan Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Analysis.Real.Sqrt Mathlib.Tactic.NormNum.RealSqrt
python3 verify.py
```

The cache step is optional. Lake builds any missing dependencies. For just the proof, run `lake build`. The verification script also compiles the specification, audits 38 declarations, checks the triangle-free specialization, replays all project declarations in the proof dependency graph in a fresh Lean kernel environment, and runs [the exhaustive test](tests/exhaustive.cpp). The script treats proof warnings as errors. Only the specification has five intentional `sorry` placeholders. The proof uses only `propext`, `Quot.sound` and `Classical.choice`.

[Verification.txt](Verification.txt) records the Lean and enumeration checks. The C++ test visits all 2,131,016 labelled simple graphs on three through seven vertices and checks 10,109,098 admissible graph/parameter pairs. It encloses the radicals between scaled integers, tests the clique restriction, checks the balanced structure and counts the winning labellings. Its finite results supplement Lean's proof for arbitrary order.

Comparator is a separate check. On a compatible installation of Comparator with bubblewrap support, run this from the project root.

```sh
lake comparator --config comparator.json --paranoid
```

[Palomar-Checks.txt](Palomar-Checks.txt) and the [original Comparator report](Comparator-report.json) record the local checks. The host blocked the standard nested sandbox, so the local run used separately prepared exports, outer bubblewrap isolation and a seccomp filter blocking socket creation. This explains the skipped build and export steps and the `sandboxed: false` field.

On 19 December 2026, a separate AI review by Claude reported that the standard sandboxed command above passed on a fresh checkout of `4e2a401f` as an unprivileged user. All six kernels accepted the proofs. The original local reports retain their recorded settings and hashes.

## Registered statements

The project groups all five statements in one [Comparator configuration](comparator.json) and records their mathematical scope, dependencies and provenance in [formalization.yaml](formalization.yaml). The [proof guide](Proof.md#evaluating-the-winning-score) also explains how to evaluate the maximum and discusses the [second-place question](Proof.md#how-close-is-the-gap-bound). These observations go beyond the five registered statements.

## Provenance

Volodymyr Osmuk directed the project. OpenAI ChatGPT and Codex generated the argument, formalization, tests and exposition. The project makes no claim of publication priority or human peer review. See [formalization.yaml](formalization.yaml) for sources, related Lean work by Pengcheng Zhou and Zachary J. Lewis in the triangle-free case, and the formal statement mapping.

Released under the [MIT license](LICENSE).
