module

public import Turan.Model

@[expose] public section
noncomputable section
namespace TripletTuran
open SimpleGraph Finset TSO

/-- The canonical maximizer is connected as soon as two colors occur. -/
theorem admissible (n r : ℕ) (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) :
    (turanGraph n r).Connected ∧ (turanGraph n r).CliqueFree (r+1) := by
  have hr0 : 0 < r := by omega
  refine ⟨?_, turanGraph_cliqueFree hr0⟩
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  rw [← turan_colors n r hr0]
  refine Connected.mk ?_
  intro u v
  let c := colors n r hr0
  by_cases h : c u = c v
  · -- Two vertices of the same color have a common neighbor of any other color.
    obtain ⟨i, hi⟩ := exists_ne (c u)
    let w := Fin.castLE hrn i
    have hw : c w = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have huw : (multi c).Adj u w := show c u ≠ c w by rw [hw]; exact hi.symm
    have hwv : (multi c).Adj w v := show c w ≠ c v by rw [hw, ← h]; exact hi
    exact huw.reachable.trans hwv.reachable
  · exact Adj.reachable (G := multi c) h

/-- In the unrestricted clique-free family there is always a runner-up candidate. -/
theorem empty_competes (n r : ℕ) (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) :
    (⊥ : SimpleGraph (Fin n)).CliqueFree (r+1) ∧
      ¬ Nonempty ((⊥ : SimpleGraph (Fin n)) ≃g turanGraph n r) := by
  refine ⟨cliqueFree_bot (by omega), ?_⟩
  rintro ⟨e⟩
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  exact not_connected_bot (e.connected_iff.mpr (admissible n r hn hr hrn).1)

end TripletTuran
