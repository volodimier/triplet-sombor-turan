module

public import Turan.Transfer

@[expose] public section
noncomputable section
namespace TSO
open Finset SimpleGraph

variable {n r : ℕ}

/-- On two consecutive integers, any function agrees with an affine one. -/
private lemma two_sum (a : Fin r → ℕ) (k : ℕ) (ha : ∑ i, a i = n)
    (hk : ∀ i, k ≤ a i ∧ a i ≤ k + 1) (φ : ℕ → ℝ) :
    ∑ i, φ (a i) =
      (r : ℝ) * φ k + ((n : ℝ) - (r : ℝ) * (k : ℝ)) * (φ (k + 1) - φ k) := by
  calc
    _ = ∑ i, (φ k + ((a i : ℝ) - k) * (φ (k + 1) - φ k)) := by
      refine sum_congr rfl fun i _ => ?_
      have hl := hk i
      have h : a i = k ∨ a i = k + 1 := by omega
      rcases h with h | h <;> rw [h] <;> push_cast <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← Nat.cast_sum, ha]
      simp

/-- Balanced part sizes with a common total give the same sum for every summand. -/
theorem balanced_sums (a b : Fin r → ℕ) (ha : ∑ i, a i = n) (hb : ∑ i, b i = n)
    (hba : Balanced a) (hbb : Balanced b) (φ : ℕ → ℝ) :
    ∑ i, φ (a i) = ∑ i, φ (b i) := by
  by_cases hu : (univ : Finset (Fin r)).Nonempty
  · obtain ⟨j, _, hj⟩ := exists_min_image _ a hu
    have hl (i : Fin r) : a j ≤ a i := hj i (mem_univ i)
    have ha' (i : Fin r) : a j ≤ a i ∧ a i ≤ a j + 1 := ⟨hl i, hba i j⟩
    have hb' (i : Fin r) : a j ≤ b i ∧ b i ≤ a j + 1 := by
      constructor
      · by_contra hf
        have h : ∑ l, b l < ∑ l, a l := by
          refine sum_lt_sum (fun l _ => ?_) ⟨i, mem_univ i, ?_⟩
          · have := hbb l i
            have := hl l
            omega
          · have := hl i
            omega
        omega
      · by_contra hf
        have h : ∑ l, a l < ∑ l, b l := by
          refine sum_lt_sum (fun l _ => ?_) ⟨i, mem_univ i, ?_⟩
          · have := hbb i l
            have := hba l j
            omega
          · have := hba i j
            omega
        omega
    rw [two_sum a _ ha ha' φ, two_sum b _ hb hb' φ]
  · rw [not_nonempty_iff_eq_empty.mp hu]
    simp

private def moved (a : Fin r → ℕ) (i j k : Fin r) : ℕ :=
  if k = i then a i - 1 else if k = j then a j + 1 else a k

private lemma split_sum {R : Type} [AddCommMonoid R] (a : Fin r → ℕ)
    {i j : Fin r} (h : i ≠ j) (φ : ℕ → R) :
    ∑ k, φ (a k) = φ (a i) + φ (a j) +
      ∑ k ∈ (univ.erase i).erase j, φ (a k) := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _
    (mem_erase.mpr ⟨h.symm, mem_univ j⟩), add_assoc]

private lemma moved_sum {R : Type} [AddCommMonoid R] (a : Fin r → ℕ)
    {i j : Fin r} (h : i ≠ j) (φ : ℕ → R) :
    ∑ k, φ (moved a i j k) = φ (a i - 1) + φ (a j + 1) +
      ∑ k ∈ (univ.erase i).erase j, φ (a k) := by
  rw [split_sum _ h φ]
  congr 1
  · simp [moved, h.symm]
  · apply sum_congr rfl
    intro k hk
    simp [moved, (mem_erase.mp hk).1, (mem_erase.mp (mem_erase.mp hk).2).1]

private lemma pair_drop {x y : ℕ} (h : y + 2 ≤ x) :
    (x - 1)^2 + (y + 1)^2 < x^2 + y^2 := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show y + 2 + z - 1 = y + 1 + z by omega]
  nlinarith

/-- Iterate transfers by induction on the sum of squared part sizes. An unbalanced
partition admits at least one move and gains at least three halves of N in Q. -/
theorem balance (hn : 3 ≤ n) (hr : 2 ≤ r) (hrn : r ≤ n)
    (a b : Fin r → ℕ) (ha : ∑ i, a i = n) (hb : ∑ i, b i = n) (hb' : Balanced b) :
    (∑ i, termM n (a i)) ≤ (∑ i, termM n (b i)) ∧
    (∑ i, termQ n (a i)) ≤ (∑ i, termQ n (b i)) ∧
    (¬Balanced a → (∑ i, termQ n (a i)) + 3*N n/2 ≤ (∑ i, termQ n (b i))) := by
  suffices ∀ t : ℕ, (∑ i, (a i)^2) < t →
      (∑ i, termM n (a i)) ≤ (∑ i, termM n (b i)) ∧
      (∑ i, termQ n (a i)) ≤ (∑ i, termQ n (b i)) ∧
      (¬Balanced a → (∑ i, termQ n (a i)) + 3*N n/2 ≤ (∑ i, termQ n (b i))) from
    this _ (Nat.lt_succ_self _)
  intro t
  induction t generalizing a with
  | zero => intro ht; omega
  | succ t ih =>
    intro ht
    by_cases hba : Balanced a
    · exact ⟨(balanced_sums a b ha hb hba hb' _).le, (balanced_sums a b ha hb hba hb' _).le,
        fun h => (h hba).elim⟩
    obtain ⟨i, hi⟩ := not_forall.mp hba
    obtain ⟨j, hj⟩ := not_forall.mp hi
    have hij : i ≠ j := by intro h; rw [h] at hj; omega
    have hxy : a j + 2 ≤ a i := by omega
    have hsum : a i + a j ≤ n := by
      rw [← ha]
      calc
        _ = ∑ k ∈ {i,j}, a k := (sum_pair hij).symm
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    have htotal : ∑ k, moved a i j k = n := by
      rw [moved_sum a hij (fun k => k), ← ha, split_sum a hij (fun k => k)]
      omega
    have hdrop : ∑ k, (moved a i j k)^2 < t := by
      refine lt_of_lt_of_le ?_ (Nat.lt_succ_iff.mp ht)
      rw [moved_sum a hij (fun k => k^2), split_sum a hij (fun k => k^2)]
      exact add_lt_add_left (pair_drop hxy) _
    obtain ⟨hm, hq, _⟩ := ih _ htotal hdrop
    obtain ⟨hm', hq'⟩ := transfer hn hxy hsum
    refine ⟨le_trans ?_ hm, ?_⟩
    · rw [moved_sum a hij (termM n), split_sum a hij (termM n)]
      exact add_le_add_left hm' _
    · have hgain : (∑ i, termQ n (a i)) + 3*N n/2 ≤ ∑ i, termQ n (b i) := by
        refine le_trans ?_ hq
        rw [moved_sum a hij (termQ n), split_sum a hij (termQ n), add_right_comm]
        exact add_le_add_left hq' _
      have hN : 0 ≤ 3 * N n / 2 := by
        have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hr.trans hrn
        unfold N
        have h1 : 0 ≤ (n : ℝ) - 1 := by linarith
        have h2 : 0 ≤ (n : ℝ) - 2 := by linarith
        positivity
      exact ⟨le_trans (le_add_of_nonneg_right hN) hgain, fun _ => hgain⟩
end TSO
