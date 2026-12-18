module

public import Turan.Basic

@[expose] public section

/-!
# Complete multipartite graphs

Each degree is the size of the complement of the vertex's color class.
This makes both moment bounds sums over the class sizes. The canonical
Turán graph uses residues modulo the number of colors.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph

variable {V : Type} [Fintype V] {r : ℕ}

theorem multi_degree (c : V → Fin r) (v : V) :
    (multi c).degree v = Fintype.card V - part c (c v) := by
  rw [degree, neighborFinset_eq_filter, part]
  have h := card_filter_add_card_filter_not (s := univ) (fun w => c w = c v)
  rw [card_univ] at h
  change #{w | c v ≠ c w} = _
  simpa only [ne_comm] using Nat.eq_sub_of_add_eq' h

theorem sum_part (c : V → Fin r) : ∑ i, part c i = Fintype.card V := by
  simpa only [part, card_univ] using
    (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := c) (fun _ _ => mem_univ _)).symm

/-- Regroup any sum depending on degrees by the class of each vertex. -/
theorem sum_multi (c : V → Fin r) (φ : ℕ → ℝ) :
    (∑ v, φ ((multi c).degree v)) = ∑ i, (part c i : ℝ) * φ (Fintype.card V - part c i) := by
  rw [← sum_fiberwise univ c]
  refine sum_congr rfl fun i _ => ?_
  rw [show (part c i : ℝ) * φ (Fintype.card V - part c i) =
      ∑ _v ∈ univ.filter (fun v => c v = i), φ (Fintype.card V - part c i) by
        rw [sum_const, nsmul_eq_mul]; rfl]
  exact sum_congr rfl fun v hv => by rw [multi_degree, (mem_filter.mp hv).2]

theorem multi_degree_sum (c : V → Fin r) :
    (∑ v, ((multi c).degree v : ℝ)) = ∑ i, (part c i : ℝ) * ((Fintype.card V - part c i : ℕ) : ℝ) :=
  sum_multi c Nat.cast

theorem multi_caps (c : V → Fin r) :
    capM (multi c) = ∑ i, termM (Fintype.card V) (part c i) ∧
    capQ (multi c) = ∑ i, termQ (Fintype.card V) (part c i) := by
  refine ⟨sum_multi c (f (Fintype.card V)), ?_⟩
  simpa only [capQ, termQ, termM, mul_assoc] using
    sum_multi c (fun d => f (Fintype.card V) d * (d : ℝ)^2)

theorem degrees_balanced (c : V → Fin r) (h : Balanced (part c)) :
    ∀ u v, (multi c).degree u ≤ (multi c).degree v + 1 := by
  intro u v
  rw [multi_degree, multi_degree]
  have := h (c v) (c u)
  omega

theorem turan_colors (n r : ℕ) (hr : 0 < r) :
    multi (colors n r hr) = turanGraph n r := by
  ext u v
  simp only [multi, colors, Fin.mk.injEq, ne_eq, turanGraph_adj]

theorem colors_balanced (n r : ℕ) (hr : 0 < r) :
    Balanced (part (colors n r hr)) := by
  intro i j
  -- In each residue class, a vertex is determined by its quotient.
  have hi : part (colors n r hr) i ≤ n / r + 1 := by
    refine le_trans (b := #(range (n / r + 1))) ?_ (card_range _).le
    apply card_le_card_of_injOn (fun v : Fin n => v.val / r)
    · exact fun v _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right v.isLt.le))
    · intro u hu v hv huv
      have hm : u.val % r = v.val % r := congrArg Fin.val
        ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
      change u.val / r = v.val / r at huv
      apply Fin.ext
      exact (Nat.mod_add_div u.val r).symm.trans (by rw [hm, huv, Nat.mod_add_div])
  -- Conversely, each complete block of r vertices uses every color.
  have hj : n / r ≤ part (colors n r hr) j := by
    let embed (k : Fin (n / r)) : Fin n :=
      ⟨j.val + r * k.val, calc
        _ < r + r * k.val := Nat.add_lt_add_right j.isLt _
        _ = r * (k.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ r * (n / r) := Nat.mul_le_mul_left _ k.isLt
        _ ≤ n := Nat.mul_div_le _ _⟩
    refine le_trans (b := #(univ : Finset (Fin (n / r)))) (by simp) ?_
    apply card_le_card_of_injOn embed
    · intro k _
      refine mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩
      exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt j.isLt)
    · intro k _ l _ hkl
      have h : j.val + r * k.val = j.val + r * l.val := congrArg Fin.val hkl
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel h))
  exact hi.trans (Nat.add_le_add_right hj 1)

theorem multi_degree_lower (c : V → Fin r) (hr : 2 ≤ r) (h : Balanced (part c)) (v : V) :
    Fintype.card V - 1 ≤ 2 * (multi c).degree v := by
  let : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  obtain ⟨i, hi⟩ := exists_ne (c v)
  have hc := sum_le_sum_of_subset (f := part c) (subset_univ {i, c v})
  rw [sum_pair hi, sum_part] at hc
  rw [multi_degree]
  have := h (c v) i
  omega

end TSO
