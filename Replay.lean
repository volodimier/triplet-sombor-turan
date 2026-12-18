module

import Lean
import Lean.Replay

/-!
Recheck the project declarations using Lean's kernel in an environment
containing just the external dependencies. This uses the same Lean kernel.
-/

open Lean

private def proofModule (n : Name) : Bool := (`Turan).isPrefixOf n || n == `Solution

private def results : List Name :=
  [`TSO.balanced_sums,
   `TSO.balance,
   `TSO.mem_connectedTriples,
   `TripletTuran.moment_bounds,
   `TripletTuran.labelled_gap,
   `TSO.counts_le,
   `TSO.counts_multi,
   `TSO.cap_mono,
   `TSO.cap_deficit,
   `TSO.dominate,
   `TripletTuran.empty_competes,
   `TripletTuran.mem_connectedTriples_iff_induce,
   `TripletTuran.index_eq,
   `TripletTuran.index_iso,
   `TSO.multi_degree,
   `TSO.sum_part,
   `TSO.sum_multi,
   `TSO.multi_degree_sum,
   `TSO.multi_caps,
   `TSO.degrees_balanced,
   `TSO.turan_colors,
   `TSO.colors_balanced,
   `TSO.multi_degree_lower,
   `TSO.transfer,
   `TSO.score_gap,
   `TripletTuran.admissible,
   `TripletTuran.gap_positive,
   `TripletTuran.gap_bound,
   `TripletTuran.maximum,
   `TripletTuran.minimum_gap]

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `Solution
  -- The private part subsumes the public interface and retains the actual proof terms.
  let full ← importModules #[{ module := root }] {} (level := .private)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut deps : NameSet := {}
  let mut count := 0
  for mod in full.header.modules, data in full.header.moduleData do
    if mod.module == `Challenge then throw <| IO.userError "Solution depends on Challenge"
    if !proofModule mod.module then continue
    unless mod.hasData && mod.importAll && data.isModule do
      throw <| IO.userError s!"Missing full module data for {mod.module}"
    count := count + 1
    for imp in data.imports do
      if !proofModule imp.module then deps := deps.insert imp.module
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unsupported declaration {ci.name}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Project axiom {ci.name}"
      decls := decls.insert ci.name ci
  let imports := deps.toList.toArray.map fun n => ({ module := n } : Import)
  let base ← importModules imports {} (level := .private)
  for mod in base.header.moduleNames do
    if proofModule mod then throw <| IO.userError s!"Unexpected project import {mod}"
  IO.println s!"Project modules: {count}. Distinct declarations: {decls.size}."
  IO.println "Replaying declarations in a fresh dependency environment..."
  let checked ← base.toKernelEnv.replay decls
  for (n, _) in decls do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Missing after replay: {n}"
  for n in results do
    unless decls.contains n && (checked.find? n).isSome && !base.contains n do
      throw <| IO.userError s!"Failed to replay {n}"
    IO.println s!"  OK  {n}"
  IO.println "Kernel replay passed."
