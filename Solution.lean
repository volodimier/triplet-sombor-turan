module

public import Turan

/-!
# The maximum and the minimum separation

The proof first labels the graph by Fin n. Isomorphism invariance then
transfers the estimate to any finite vertex type. The minimum over other
shapes exists because the empty graph competes and the labelled set is finite.
-/

@[expose] public section
noncomputable section
namespace TripletTuran
open Finset SimpleGraph TSO
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The gap guarantee is positive throughout the range. -/
theorem gap_positive (n : ℕ) (hn : 3 ≤ n) :
    0 < Real.sqrt 3 * n * ((n : ℝ) - 2) / 48 := by
  have h : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have := sub_pos.mpr h
  positivity

/-- Every competing shape loses by at least the displayed amount. -/
theorem gap_bound (r : ℕ) (hn : 3 ≤ Fintype.card V) (hr : 2 ≤ r) (hrn : r ≤ Fintype.card V)
    (hf : G.CliqueFree (r+1)) (hne : ¬ Nonempty (G ≃g turanGraph (Fintype.card V) r)) :
    Real.sqrt 3 * Fintype.card V * ((Fintype.card V : ℝ) - 2) / 48 ≤
      index (turanGraph (Fintype.card V) r) - index G := by
  let e := Iso.map (Fintype.equivFin V) G
  have he := labelled_gap _ hn hr hrn (hf.comap e.symm.isContained)
    (fun ⟨i⟩ => hne ⟨i.comp e⟩)
  rw [index_iso G e]
  exact le_sub_iff_add_le'.mpr he

/-- Equality characterizes the winner up to a change of labels. -/
theorem maximum (r : ℕ) (hn : 3 ≤ Fintype.card V) (hr : 2 ≤ r) (hrn : r ≤ Fintype.card V)
    (hf : G.CliqueFree (r+1)) :
    index G ≤ index (turanGraph (Fintype.card V) r) ∧
    (index G = index (turanGraph (Fintype.card V) r) ↔
      Nonempty (G ≃g turanGraph (Fintype.card V) r)) := by
  by_cases hi : Nonempty (G ≃g turanGraph (Fintype.card V) r)
  · have eq := index_iso G hi.some
    exact ⟨eq.le, fun _ => hi, fun _ => eq⟩
  · have hlt := sub_pos.mp (lt_of_lt_of_le (gap_positive _ hn)
      (gap_bound G r hn hr hrn hf hi))
    exact ⟨hlt.le, fun h => (hlt.ne h).elim, fun h => (hi h).elim⟩

/-- A closest competing shape exists. Its loss is at least the bound above.
There is no assertion that this lower bound is attained. -/
theorem minimum_gap (n r : ℕ) (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n) :
    ∃ G₀ : SimpleGraph (Fin n), G₀.CliqueFree (r+1) ∧
      ¬ Nonempty (G₀ ≃g turanGraph n r) ∧
      Real.sqrt 3 * n * ((n : ℝ) - 2) / 48 ≤ index (turanGraph n r) - index G₀ ∧
      ∀ H : SimpleGraph (Fin n), H.CliqueFree (r+1) →
        ¬ Nonempty (H ≃g turanGraph n r) →
        index (turanGraph n r) - index G₀ ≤ index (turanGraph n r) - index H := by
  let S := (univ : Finset (SimpleGraph (Fin n))).filter
    (fun H => H.CliqueFree (r+1) ∧ ¬ Nonempty (H ≃g turanGraph n r))
  have hs : S.Nonempty :=
    ⟨⊥, mem_filter.mpr ⟨mem_univ _, empty_competes n r hn hr hrn⟩⟩
  obtain ⟨G₀, hg, hmin⟩ := exists_min_image S (fun H => index (turanGraph n r) - index H) hs
  obtain ⟨hf, hi⟩ := (mem_filter.mp hg).2
  exact ⟨G₀, hf, hi, le_sub_iff_add_le'.mpr (labelled_gap G₀ hn hr hrn hf hi),
    fun H hH hne => hmin H (mem_filter.mpr ⟨mem_univ _, hH, hne⟩)⟩

end TripletTuran
