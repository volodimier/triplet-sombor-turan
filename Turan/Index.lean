/-
Copyright (c) 2026 volodimier. Released under the MIT license.
Adapted from volodimier/triplet-sombor-proof, Triplet/Triples.lean and Challenge.lean.
-/
module

public import Turan.Basic

@[expose] public section

/-!
# Connected triples and graph isomorphisms

The statement uses the connected induced graph definition from the original
triplet Sombor formalization. We prove that it equals the sum used in our
estimates and that a change of vertex labels preserves the index.
-/

noncomputable section
namespace TripletTuran
open Finset SimpleGraph TSO
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Sum over unordered sets of three vertices with connected induced graph.
Each set contributes once, even a triangle. Degrees are taken in the full graph. -/
def index : ℝ :=
  ∑ s ∈ (univ.powersetCard 3).filter (fun s : Finset V => (G.induce (↑s : Set V)).Connected),
    Real.sqrt (∑ x ∈ s, (G.degree x : ℝ) ^ 2)

section Bridge
variable [DecidableEq V] [DecidableRel G.Adj]

/-- For order three, the two-edge criterion is exactly connectivity of
the induced graph in Mathlib. -/
theorem mem_connectedTriples_iff_induce {s : Finset V} :
    s ∈ connectedTriples G ↔ s.card = 3 ∧ (G.induce (↑s : Set V)).Connected := by
  classical
  rw [mem_connectedTriples]
  refine and_congr_right fun hcard => ?_
  constructor
  · rintro ⟨v, x, y, hx, hy, he⟩
    let a : (↑s : Set V) := ⟨v, by simp [he]⟩
    have hreach (w : (↑s : Set V)) : (G.induce (↑s : Set V)).Reachable a w := by
      have hw : w.val ∈ s := w.property
      conv at hw => lhs; rw [he]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw | hw
      · rw [show w = a from Subtype.ext hw]
      · apply SimpleGraph.Adj.reachable
        change G.Adj v w.val
        rwa [hw]
      · apply SimpleGraph.Adj.reachable
        change G.Adj v w.val
        rwa [hw]
    let : Nonempty (↑s : Set V) := ⟨a⟩
    exact ⟨fun u w => (hreach u).symm.trans (hreach w)⟩
  · intro hc
    let : Nontrivial (↑s : Set V) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by
        change 1 < Fintype.card {x // x ∈ s}
        rw [Fintype.card_coe, hcard]
        norm_num)
    have has (v x y : V) (he : s = {v, x, y}) : G.Adj v x ∨ G.Adj v y := by
      let a : (↑s : Set V) := ⟨v, by simp [he]⟩
      obtain ⟨w, hw⟩ := ((G.induce (↑s : Set V)).degree_pos_iff_exists_adj a).mp
        (hc.preconnected.degree_pos_of_nontrivial a)
      change G.Adj v w.val at hw
      have hm : w.val ∈ s := w.property
      conv at hm => lhs; rw [he]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm
      · exact (hw.ne' hm).elim
      · exact Or.inl (hm ▸ hw)
      · exact Or.inr (hm ▸ hw)
    obtain ⟨a, b, c, _, _, _, habc⟩ := Finset.card_eq_three.mp hcard
    have hbac : s = {b, a, c} := by rw [habc, Finset.insert_comm]
    have hcab : s = {c, a, b} := by rw [habc, Finset.pair_comm b c, Finset.insert_comm]
    rcases has a b c habc with hab | hac
    · rcases has c a b hcab with hca | hcb
      · exact ⟨a, b, c, hab, hca.symm, habc⟩
      · exact ⟨b, a, c, hab.symm, hcb.symm, hbac⟩
    · rcases has b a c hbac with hba | hbc
      · exact ⟨a, b, c, hba.symm, hac, habc⟩
      · exact ⟨c, a, b, hac.symm, hbc.symm, hcab⟩

private theorem tso_eq_induced_sum :
    tso G = ∑ s ∈ (univ.powersetCard 3).filter
        (fun s : Finset V => (G.induce (↑s : Set V)).Connected),
      Real.sqrt (∑ x ∈ s, (G.degree x : ℝ)^2) := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s
  simp [mem_connectedTriples_iff_induce]

/-- The external definition agrees with the combinatorial formula. -/
theorem index_eq : index G = tso G := by
  rw [tso_eq_induced_sum]
  unfold index
  congr! 9

section Relabel
variable {W : Type} [Fintype W] [DecidableEq W] (G' : SimpleGraph W) [DecidableRel G'.Adj]

private lemma map_triple (e : G ≃g G') (s : Finset V) (hs : s ∈ connectedTriples G) :
    s.map e.toEquiv.toEmbedding ∈ connectedTriples G' := by
  obtain ⟨hc, v, x, y, hx, hy, rfl⟩ := (mem_connectedTriples G).mp hs
  rw [mem_connectedTriples, Finset.card_map]
  exact ⟨hc, e v, e x, e y, e.map_rel_iff.mpr hx, e.map_rel_iff.mpr hy,
    by rw [Finset.map_insert, Finset.map_insert, Finset.map_singleton]; rfl⟩

omit [DecidableEq V] [DecidableEq W] in
private lemma iso_degree (e : G ≃g G') (x : V) : G'.degree (e x) = G.degree x := by
  have hn : G'.neighborFinset (e x) = (G.neighborFinset x).map e.toEquiv.toEmbedding := by
    ext y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [G'.mem_neighborFinset, e.map_rel_iff, ← G.mem_neighborFinset]
    exact (Finset.mem_map' e.toEquiv.toEmbedding).symm
  rw [← G'.card_neighborFinset_eq_degree, hn, Finset.card_map, G.card_neighborFinset_eq_degree]

/-- Relabelling the vertices preserves the triplet Sombor index. -/
private theorem tso_iso (e : G ≃g G') : tso G = tso G' := by
  unfold tso
  refine Finset.sum_bij (fun s _ => s.map e.toEquiv.toEmbedding)
    (map_triple G G' e) (fun _ _ _ _ he => Finset.map_inj.mp he) ?_ ?_
  · intro s hs
    refine ⟨_, map_triple G' G e.symm s hs, ?_⟩
    ext y
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv]
    change e (e.symm y) ∈ s ↔ y ∈ s
    rw [e.apply_symm_apply]
  · intro s _
    rw [tripleWeight, tripleWeight, Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    change (G.degree x : ℝ)^2 = (G'.degree (e x) : ℝ)^2
    rw [iso_degree G G' e]

end Relabel
end Bridge

/-- A graph isomorphism preserves all triple weights and their sum. -/
theorem index_iso {W : Type} [Fintype W] {H : SimpleGraph W} (e : G ≃g H) :
    index G = index H := by
  rw [index_eq G, index_eq H]
  exact tso_iso G H e

end TripletTuran
