module

public import Turan.Index
public import Turan.Domination
public import Turan.Counts
public import Turan.Balance
public import Turan.Model
public import Turan.Variance
public import Turan.Deficit

@[expose] public section
noncomputable section
namespace TripletTuran
open SimpleGraph Finset TSO
open scoped Classical

variable {n r : ℕ}

/-- The degree sum depends only on the multiset of part sizes. -/
private theorem balanced_edges (c b : Fin n → Fin r)
    (hc : Balanced (part c)) (hb : Balanced (part b)) :
    (multi c).edgeFinset.card = (multi b).edgeFinset.card := by
  have hh : (∑ v, ((multi c).degree v : ℝ)) = ∑ v, ((multi b).degree v : ℝ) := by
    rw [multi_degree_sum, multi_degree_sum]
    exact balanced_sums _ _ (sum_part c) (sum_part b) hc hb
      (fun a => (a:ℝ) * ((Fintype.card (Fin n) - a : ℕ) : ℝ))
  have hs : (∑ v, (multi c).degree v) = ∑ v, (multi b).degree v := by
    exact_mod_cast hh
  rw [sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges] at hs
  omega

private lemma edge_eq_of_eq {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : G = H) : G.edgeFinset.card = H.edgeFinset.card := by
  subst H
  congr 1
  ext e
  simp only [mem_edgeFinset]

private lemma canonical_order {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : Fintype.card V = n) (hm : G.IsTuranMaximal r) :
    Nonempty (G ≃g turanGraph n r) := by
  subst n
  exact hm.nonempty_iso_turanGraph

/-- Equality in Mathlib's edge version of Turán's theorem forces the very
isomorphism excluded in the gap statement. -/
private theorem fewer_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 0 < r) (hf : G.CliqueFree (r+1)) (hne : ¬ Nonempty (G ≃g turanGraph n r))
    (c : Fin n → Fin r) (hc : Balanced (part c)) :
    G.edgeFinset.card < (multi c).edgeFinset.card := by
  rw [balanced_edges c (colors n r hr) hc (colors_balanced n r hr)]
  have he : (multi (colors n r hr)).edgeFinset.card = (turanGraph n r).edgeFinset.card :=
    edge_eq_of_eq (turan_colors n r hr)
  rw [he]
  by_contra! h
  apply hne
  have hmax : G.IsTuranMaximal r :=
    ⟨hf, fun _ _ ht => ((isTuranMaximal_turanGraph hr).2 ht).trans h⟩
  exact canonical_order (Fintype.card_fin n) hmax

/-- For a competitor, either a transfer improves the squared weights or
at least two units of degree are missing in a balanced majorant. -/
theorem moment_bounds (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n)
    (hf : G.CliqueFree (r+1)) (hne : ¬ Nonempty (G ≃g turanGraph n r)) :
    m G ≤ m (multi (colors n r (by omega))) ∧
    Q G + 3*N n/2 ≤ Q (multi (colors n r (by omega))) := by
  have hp : 0 < r := by omega
  let b := colors n r hp
  have hb : Balanced (part b) := colors_balanced n r hp
  obtain ⟨c, hdom⟩ := dominate G hp hf
  obtain ⟨gc, gq⟩ := counts_le G
  obtain ⟨mc, mq⟩ := cap_mono G (multi c) hdom
  obtain ⟨bc, bq⟩ := counts_multi b
  obtain ⟨cm, cq⟩ := multi_caps c
  obtain ⟨bm, bq'⟩ := multi_caps b
  simp only [Fintype.card_fin] at cm cq bm bq'
  have sum (a : Fin n → Fin r) : ∑ i, part a i = n := by
    rw [sum_part, Fintype.card_fin]
  obtain ⟨hm,hq,hstrict⟩ := balance hn hr hrn _ _ (sum c) (sum b) hb
  change m G ≤ m (multi b) ∧ Q G + 3*N n/2 ≤ Q (multi b)
  constructor
  · linarith only [gc, mc, cm, hm, bm, bc]
  · by_cases hc : Balanced (part c)
    · have hdef := cap_deficit G (multi c) (by simpa only [Fintype.card_fin] using hn)
        hdom (multi_degree_lower c hr hc) (fewer_edges G hp hf hne c hc)
      rw [Fintype.card_fin] at hdef
      linarith only [gq, hdef, cq, hq, bq', bq]
    · linarith only [gq, mq, cq, hstrict hc, bq', bq]

theorem labelled_gap (G : SimpleGraph (Fin n)) (hn : 3 ≤ n) (hr : 2 ≤ r)
    (hrn : r ≤ n) (hf : G.CliqueFree (r+1)) (hne : ¬ Nonempty (G ≃g turanGraph n r)) :
    index G + gap n ≤ index (turanGraph n r) := by
  have hp : 0 < r := by omega
  obtain ⟨hm,hq⟩ := moment_bounds G hn hr hrn hf hne
  rw [← turan_colors n r hp, index_eq G, index_eq]
  exact score_gap G _ hn (Fintype.card_fin n)
    (degrees_balanced _ (colors_balanced n r hp)) hm hq

end TripletTuran
