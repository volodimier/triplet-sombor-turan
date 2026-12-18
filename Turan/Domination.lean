module

public import Turan.Basic

@[expose] public section

/-!
# Degree domination by complete multipartite graphs

In the recursive step the neighbors of a vertex of maximum degree use
one fewer color. All remaining vertices form a new class. The argument
allows empty classes and does not require the original graph to be connected.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Work on a subset of the original vertex type, counting only neighbors in that
subset. The color function can take arbitrary values outside the subset. -/
private theorem dominate_on (k : ℕ) (s : Finset V) (hs : G.CliqueFreeOn s (k + 1 + 1)) :
    ∃ c : V → Fin (k + 1), ∀ v ∈ s,
      (s.filter (G.Adj v)).card ≤ (s.filter (fun w => c v ≠ c w)).card := by
  induction k generalizing s with
  | zero =>
    refine ⟨fun _ => 0, fun v hv => card_le_card ?_⟩
    intro w hw
    obtain ⟨hw, hvw⟩ := mem_filter.mp hw
    exact False.elim (((G.cliqueFreeOn_two).mp hs) hv hw hvw.ne hvw)
  | succ k ih =>
    by_cases h : s.Nonempty
    · obtain ⟨x, hx, hmax⟩ := s.exists_max_image (fun v => (s.filter (G.Adj v)).card) h
      let U := s.filter (G.Adj x)
      have hu : G.CliqueFreeOn U (k + 1 + 1) :=
        (hs.of_succ G hx).subset G (fun _ hw => mem_filter.mp hw)
      obtain ⟨c, hc⟩ := ih U hu
      let d : V → Fin (k + 1 + 1) := fun v => if G.Adj x v then (c v).succ else 0
      refine ⟨d, fun v hv => ?_⟩
      by_cases hxv : G.Adj x v
      · -- Inside U, use the inductive bound. Outside U, every vertex is now a neighbor.
        rw [← card_filter_add_card_filter_not (s := s.filter (G.Adj v)) (G.Adj x),
          ← card_filter_add_card_filter_not (s := s.filter (fun w => d v ≠ d w)) (G.Adj x)]
        apply Nat.add_le_add
        · rw [filter_comm (G.Adj v) (G.Adj x), filter_comm (fun w => d v ≠ d w) (G.Adj x)]
          refine le_trans (hc v (mem_filter.mpr ⟨hv, hxv⟩)) (card_le_card ?_)
          intro w hw
          obtain ⟨hw, hne⟩ := mem_filter.mp hw
          have hxw := (mem_filter.mp hw).2
          exact mem_filter.mpr ⟨hw, by simpa [d, hxv, hxw] using hne⟩
        · apply card_le_card
          intro w hw
          obtain ⟨hw, hxw⟩ := mem_filter.mp hw
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hw).1,
            by simp [d, hxv, hxw]⟩, hxw⟩
      · -- Outside U, the new degree is at least the old maximum.
        refine le_trans (hmax v hv) (card_le_card ?_)
        intro w hw
        obtain ⟨hw, hxw⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨hw, by simp [d, hxv, hxw, Ne.symm (Fin.succ_ne_zero (c w))]⟩
    · exact ⟨fun _ => 0, fun v hv => False.elim (h ⟨v, hv⟩)⟩

/-- Erdős's degree domination lemma for graphs with no clique of size `r + 1`. -/
theorem dominate [Fintype V] {r : ℕ} (hr : 0 < r) (hG : G.CliqueFree (r+1)) :
    ∃ c : V → Fin r, ∀ v, G.degree v ≤ (multi c).degree v := by
  cases r with
  | zero => exact False.elim (Nat.lt_irrefl _ hr)
  | succ k =>
    obtain ⟨c, hc⟩ := dominate_on G k univ hG.cliqueFreeOn
    refine ⟨c, fun v => ?_⟩
    rw [degree, degree, G.neighborFinset_eq_filter, (multi c).neighborFinset_eq_filter]
    exact hc v (mem_univ v)

end TSO
