module

public import Turan.Basic

@[expose] public section

/-!
# From squared weights to the triplet Sombor index

Use one common centre `t` for both graphs. The identity
`2tw = w² + t² - (w-t)²` lets us compare the scores directly.
For the target graph the midpoint of the degree bounds, scaled by
`√3`, makes the cost of each squared deviation at most `3/4`.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G B : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel B.Adj]

private theorem triple_count_bound {n : ℕ} (hn : 3 ≤ n) (hv : Fintype.card V = n) :
    m B ≤ N n := by
  classical
  have hc : (connectedTriples B).card ≤ n.choose 3 := by
    unfold connectedTriples
    exact (card_filter_le _ _).trans (by rw [card_powersetCard, card_univ, hv])
  have he : (n.choose 3 : ℝ) = N n := by
    have e := congrArg (fun k : ℕ => (k : ℝ)) (Nat.descFactorial_eq_factorial_mul_choose n 3)
    norm_num [Nat.descFactorial, Nat.factorial, Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ n by omega)] at e
    unfold N
    linarith
  rw [← he]
  unfold m
  exact_mod_cast hc

private theorem weight_interval (u v : V)
    (hu : ∀ x, B.degree u ≤ B.degree x) (hv : ∀ x, B.degree x ≤ B.degree v)
    (s : Finset V) (hs : s ∈ connectedTriples B) :
    Real.sqrt 3 * B.degree u ≤ tripleWeight B s ∧
    tripleWeight B s ≤ Real.sqrt 3 * B.degree v := by
  have hcard := ((mem_connectedTriples B).mp hs).1
  have he (x : V) :
      (Real.sqrt 3 * (B.degree x : ℝ)) ^ 2 = ∑ _ ∈ s, (B.degree x : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sum_const, hcard, nsmul_eq_mul]
    norm_num
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [he]
    exact sum_le_sum fun x _ => by gcongr; exact hu x
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [he]
    exact sum_le_sum fun x _ => by gcongr; exact hv x

private theorem midpoint {n : ℕ} (hn : 3 ≤ n) (hv : Fintype.card V = n)
    (hd : ∀ u v, B.degree u ≤ B.degree v + 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.sqrt 3 * ((n : ℝ) - 1) ∧
      ∀ s ∈ connectedTriples B, (tripleWeight B s - t) ^ 2 ≤ 3 / 4 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, _, hu⟩ := exists_min_image univ (fun x => B.degree x) univ_nonempty
  obtain ⟨v, _, hmax⟩ := exists_max_image univ (fun x => B.degree x) univ_nonempty
  let a := Real.sqrt 3 * (B.degree u : ℝ)
  let b := Real.sqrt 3 * (B.degree v : ℝ)
  have hab : a ≤ b := by
    unfold a b
    gcongr
    exact hu v (mem_univ _)
  have hb : b ≤ Real.sqrt 3 * ((n : ℝ) - 1) := by
    unfold b
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show B.degree v + 1 ≤ n from hv ▸ B.degree_lt_card_verts v)
  have hwidth : b ≤ a + Real.sqrt 3 := by
    have h : (B.degree v : ℝ) ≤ B.degree u + (1 : ℝ) := by exact_mod_cast hd v u
    unfold a b
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 3)
  refine ⟨(a + b)/2, by unfold a b; positivity, by linarith, ?_⟩
  intro s hs
  obtain ⟨hlo, hhi⟩ := weight_interval B u v (fun x => hu x (mem_univ _))
    (fun x => hmax x (mem_univ _)) s hs
  change a ≤ _ at hlo
  change _ ≤ b at hhi
  have h₁ : 0 ≤ Real.sqrt 3 / 2 - (tripleWeight B s - (a + b) / 2) := by linarith
  have h₂ : 0 ≤ Real.sqrt 3 / 2 + (tripleWeight B s - (a + b) / 2) := by linarith
  nlinarith only [mul_nonneg h₁ h₂, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem centred_identity (t : ℝ) :
    2 * t * tso G = Q G + m G * t ^ 2 -
      ∑ s ∈ connectedTriples G, (tripleWeight G s - t) ^ 2 := by
  unfold tso Q m
  rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

/-- A sufficient squared-weight advantage gives a uniform score gap for
a target graph with degrees differing by at most one. -/
theorem score_gap {n : ℕ} (hn : 3 ≤ n) (hv : Fintype.card V = n)
    (hd : ∀ u v, B.degree u ≤ B.degree v + 1)
    (hm : m G ≤ m B) (hq : Q G + 3 * N n / 2 ≤ Q B) :
    tso G + gap n ≤ tso B := by
  obtain ⟨t, ht, htmax, hdev⟩ := midpoint B hn hv hd
  have hB : (∑ s ∈ connectedTriples B, (tripleWeight B s - t) ^ 2) ≤ m B * (3 / 4) := by
    simpa only [m, nsmul_eq_mul] using
      sum_le_card_nsmul (connectedTriples B) (fun s => (tripleWeight B s - t) ^ 2) (3 / 4) hdev
  have hG : 0 ≤ ∑ s ∈ connectedTriples G, (tripleWeight G s - t) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hmain : 3 * N n / 4 ≤ 2 * t * (tso B - tso G) := by
    rw [mul_sub, centred_identity B, centred_identity G]
    linarith only [hB, hG, hq, triple_count_bound B hn hv, mul_le_mul_of_nonneg_right hm (sq_nonneg t)]
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₂ : 0 < (n : ℝ) - 2 := by linarith
  have hN : 0 < N n := by
    have hn₁ : 0 < (n : ℝ) - 1 := by linarith
    unfold N
    positivity
  have htpos : 0 < t := ht.lt_of_ne (by
    intro he
    rw [← he, mul_zero, zero_mul] at hmain
    linarith)
  apply le_sub_iff_add_le'.mp
  apply le_of_mul_le_mul_left _ (show 0 < 2 * t by positivity)
  calc
    2 * t * gap n ≤ 2 * (Real.sqrt 3 * ((n : ℝ) - 1)) * gap n :=
      mul_le_mul_of_nonneg_right (by gcongr) (by unfold gap; positivity)
    _ = 3 * N n / 4 := by
      unfold gap N
      linear_combination ((n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) / 24) *
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    _ ≤ 2 * t * (tso B - tso G) := hmain

end TSO
