module

public import Turan.Basic

@[expose] public section

/-!
For each vertex, deleting it from any incident connected triple leaves
a pair containing a neighbour. For a complete multipartite graph, every
such pair arises. We double-count with vertex weights 1 and degree squared.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def incident (v : V) : Finset (Finset V) :=
  (connectedTriples G).filter (v ∈ ·)

private def pairsAt (v : V) : Finset (Finset V) :=
  (univ.erase v).powersetCard 2 \ ((univ.erase v) \ G.neighborFinset v).powersetCard 2

private lemma choose_two_real (a : ℕ) :
    (a.choose 2 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by
  cases a with
  | zero => simp
  | succ a =>
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
    have h : (a+1).choose 2 * 2 = (a+1) * a := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self (a+1)).two_dvd]
      simp
    simpa using congrArg (Nat.cast : ℕ → ℝ) h

private lemma card_pairsAt (v : V) :
    ((pairsAt G v).card : ℝ) = f (Fintype.card V) (G.degree v) := by
  have hn : G.neighborFinset v ⊆ univ.erase v := by
    intro w hw
    exact mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne', mem_univ w⟩
  have hp : ((univ.erase v) \ G.neighborFinset v).powersetCard 2 ⊆
      (univ.erase v).powersetCard 2 := powersetCard_mono sdiff_subset
  have hd : G.degree v < Fintype.card V := degree_lt_card_verts v
  rw [pairsAt, card_sdiff_of_subset hp, Nat.cast_sub (card_le_card hp),
    card_powersetCard, card_powersetCard, choose_two_real, choose_two_real,
    card_sdiff_of_subset hn, card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ v),
    card_univ, Nat.cast_sub (show G.degree v ≤ Fintype.card V - 1 by omega),
    Nat.cast_sub (show 1 ≤ Fintype.card V by omega), Nat.cast_one, f]
  ring

private lemma mem_pairsAt (v : V) (s : Finset V) :
    s ∈ pairsAt G v ↔ s.card = 2 ∧ v ∉ s ∧ ∃ x ∈ s, G.Adj v x := by
  rw [pairsAt, mem_sdiff, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs, hc⟩, h⟩
    obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp (fun h' => h ⟨h', hc⟩)
    refine ⟨hc, fun hv => notMem_erase v univ (hs hv), x, hx, ?_⟩
    rw [← G.mem_neighborFinset]
    exact of_not_not fun hnx => hx' (mem_sdiff.mpr ⟨hs hx, hnx⟩)
  · rintro ⟨hc, hv, x, hx, ha⟩
    refine ⟨⟨?_, hc⟩, fun h => (mem_sdiff.mp (h.1 hx)).2 ((G.mem_neighborFinset v x).mpr ha)⟩
    intro y hy
    exact mem_erase.mpr ⟨fun he => hv (he ▸ hy), mem_univ _⟩

private lemma erased_subset (v : V) :
    (incident G v).image (fun s => s.erase v) ⊆ pairsAt G v := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
  obtain ⟨hc, hv⟩ := mem_filter.mp hs
  obtain ⟨hcard, a, b, d, hab, had, rfl⟩ := (mem_connectedTriples G).mp hc
  refine (mem_pairsAt G v _).mpr ⟨by rw [card_erase_of_mem hv, hcard], notMem_erase _ _, ?_⟩
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨b, mem_erase.mpr ⟨hab.ne', by simp⟩, hab⟩
  · exact ⟨a, mem_erase.mpr ⟨hab.ne, by simp⟩, hab.symm⟩
  · exact ⟨a, mem_erase.mpr ⟨had.ne, by simp⟩, had.symm⟩

private lemma erased_eq (c : V → Fin r) (v : V) :
    (incident (multi c) v).image (fun s => s.erase v) = pairsAt (multi c) v := by
  apply Subset.antisymm (erased_subset _ _)
  intro t ht
  obtain ⟨hc, hv, x, hx, ha⟩ := (mem_pairsAt (multi c) v t).mp ht
  refine mem_image.mpr ⟨insert v t, mem_filter.mpr ⟨?_, mem_insert_self _ _⟩, erase_insert hv⟩
  refine (mem_connectedTriples _).mpr ⟨by rw [card_insert_of_notMem hv, hc], ?_⟩
  have hcard : (t.erase x).card = 1 := by rw [card_erase_of_mem hx, hc]
  obtain ⟨y, hy⟩ := card_eq_one.mp hcard
  have ht' : t = {x, y} := by rw [← hy, insert_erase hx]
  rw [ht']
  by_cases h : c v = c y
  · refine ⟨x, v, y, ha.symm, ?_, insert_comm _ _ _⟩
    exact fun hxy => ha (h.trans hxy.symm)
  · exact ⟨v, x, y, ha, h, rfl⟩

private lemma erased_card (v : V) :
    ((incident G v).image (fun s => s.erase v)).card = (incident G v).card := by
  apply card_image_of_injOn
  intro s hs t ht he
  exact (insert_erase (mem_filter.mp hs).2).symm.trans
    ((congrArg (insert v) he).trans (insert_erase (mem_filter.mp ht).2))

private lemma by_vertex (w : V → ℝ) :
    (∑ s ∈ connectedTriples G, ∑ v ∈ s, w v) =
      ∑ v, ((incident G v).card : ℝ) * w v := by
  calc
    _ = ∑ s ∈ connectedTriples G, ∑ v, if v ∈ s then w v else 0 := by
      exact sum_congr rfl fun s _ => by rw [sum_ite_mem, univ_inter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [← sum_filter, sum_const, nsmul_eq_mul, incident]

private lemma count_m :
    3 * m G = ∑ v, ((incident G v).card : ℝ) := by
  have h := by_vertex G (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  have hcard : ∀ s ∈ connectedTriples G, (∑ _v ∈ s, (1 : ℝ)) = 3 := by
    intro s hs
    simp [((mem_connectedTriples G).mp hs).1]
  rw [sum_congr rfl hcard, sum_const, nsmul_eq_mul, mul_comm, m]

private lemma count_Q :
    Q G = ∑ v, ((incident G v).card : ℝ) * (G.degree v : ℝ)^2 := by
  rw [← by_vertex G (fun v => (G.degree v : ℝ)^2), Q]
  exact sum_congr rfl fun _ _ => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- The vertexwise caps bound triple counts and squared weights for all graphs. -/
theorem counts_le : 3 * m G ≤ capM G ∧ Q G ≤ capQ G := by
  have h (v : V) : ((incident G v).card : ℝ) ≤ f (Fintype.card V) (G.degree v) := by
    rw [← card_pairsAt G, ← erased_card G, Nat.cast_le]
    exact card_le_card (erased_subset G v)
  rw [count_m, count_Q]
  exact ⟨sum_le_sum fun v _ => h v,
         sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h v) (sq_nonneg _)⟩

/-- Complete multipartite graphs attain both vertexwise caps. -/
theorem counts_multi (c : V → Fin r) :
    3 * m (multi c) = capM (multi c) ∧ Q (multi c) = capQ (multi c) := by
  have h (v : V) :
      ((incident (multi c) v).card : ℝ) = f (Fintype.card V) ((multi c).degree v) := by
    rw [← card_pairsAt, ← erased_card, erased_eq]
  rw [count_m, count_Q]
  exact ⟨sum_congr rfl fun v _ => h v, sum_congr rfl fun v _ => congrArg (· * _) (h v)⟩

end TSO
