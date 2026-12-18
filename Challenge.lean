module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# A quantitative Turán theorem for the triplet Sombor index

Independent specification for Comparator. Only this file contains intentional
proof placeholders. The solution uses no declarations from this module.

The score sums once over each connected induced three-vertex set, using degrees
in the entire graph. The competing graph itself can be disconnected. The
canonical graph joins two labels precisely when they differ modulo r.
-/

@[expose] public section

noncomputable section
namespace TripletTuran
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

def index : ℝ :=
  ∑ s ∈ (univ.powersetCard 3).filter (fun s : Finset V => (G.induce (↑s : Set V)).Connected),
    Real.sqrt (∑ x ∈ s, (G.degree x : ℝ) ^ 2)

/-- The proposed winner is admissible and connected. -/
theorem admissible (n r : ℕ) (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) :
    (turanGraph n r).Connected ∧ (turanGraph n r).CliqueFree (r+1) := by
  sorry

/-- The gap guarantee is positive throughout the range. -/
theorem gap_positive (n : ℕ) (hn : 3 ≤ n) :
    0 < Real.sqrt 3 * n * ((n : ℝ) - 2) / 48 := by
  sorry

/-- Every competing shape loses by at least the displayed amount. -/
theorem gap_bound (r : ℕ) (hn : 3 ≤ Fintype.card V) (hr : 2 ≤ r) (hrn : r ≤ Fintype.card V)
    (hf : G.CliqueFree (r+1)) (hne : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    Real.sqrt 3 * Fintype.card V * ((Fintype.card V : ℝ) - 2) / 48 ≤
      index (turanGraph (Fintype.card V) r) - index G := by
  sorry

/-- Equality characterizes the winner up to a change of labels. -/
theorem maximum (r : ℕ) (hn : 3 ≤ Fintype.card V) (hr : 2 ≤ r) (hrn : r ≤ Fintype.card V)
    (hf : G.CliqueFree (r+1)) :
    index G ≤ index (turanGraph (Fintype.card V) r) ∧
    (index G = index (turanGraph (Fintype.card V) r) ↔
      Nonempty (G ≃g turanGraph (Fintype.card V) r)) := by
  sorry

/-- A closest competing shape exists. Its loss is at least the bound above.
There is no assertion that this lower bound is attained. -/
theorem minimum_gap (n r : ℕ) (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) :
    ∃ G₀ : SimpleGraph (Fin n), G₀.CliqueFree (r+1) ∧
      ¬ Nonempty (G₀ ≃g turanGraph n r) ∧
      Real.sqrt 3 * n * ((n : ℝ) - 2) / 48 ≤ index (turanGraph n r) - index G₀ ∧
      ∀ H : SimpleGraph (Fin n), H.CliqueFree (r+1) →
        ¬ Nonempty (H ≃g turanGraph n r) →
        index (turanGraph n r) - index G₀ ≤ index (turanGraph n r) - index H := by
  sorry

end TripletTuran
