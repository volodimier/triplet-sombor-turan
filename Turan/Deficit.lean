module

public import Turan.Basic

@[expose] public section

/-!
# Comparing graphs by their degrees

The bounds for the triple counts and squared weights increase under pointwise
degree domination. When every degree in the dominating graph is at least
half the number of other vertices, losing even one edge forces a quantitative
loss in the bound for the squared weights.
-/

noncomputable section
namespace TSO
open Finset SimpleGraph

/-- At the last two integer degrees the values of `f` agree. -/
private lemma f_mono {n d D : ℕ} (h : d ≤ D) (hD : D < n) : f n d ≤ f n D := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  have ha : (d : ℝ) + 1 ≤ D := by exact_mod_cast hlt
  have hb : (D : ℝ) + 1 ≤ n := by exact_mod_cast hD
  have hc : 0 ≤ (D : ℝ) - d := by linarith
  have he : 0 ≤ 2 * (n : ℝ) - 3 - D - d := by linarith
  unfold f
  linarith only [mul_nonneg hc he]

private lemma f_nn {n D : ℕ} (hD : D < n) : 0 ≤ f n D := by
  simpa [f] using f_mono (Nat.zero_le D) hD

/-- Lower bound for each unit of degree shortfall. -/
private lemma loss_rate {n D : ℕ} (hn : 3 ≤ n) (hm : n - 1 ≤ 2 * D) (hb : D < n) :
    3 * N n / 4 ≤ f n D * D := by
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hm' : (n : ℝ) ≤ 2 * D + 1 := by exact_mod_cast (show n ≤ 2 * D + 1 by omega)
  have hb' : (D : ℝ) + 1 ≤ n := by exact_mod_cast hb
  have ha : ((n : ℝ) - 1) / 2 ≤ D := by linarith
  have hc : 0 ≤ 2 * (n : ℝ) - 3 - D - ((n : ℝ) - 1) / 2 := by linarith
  have hf : ((n : ℝ) - 1) * (3 * n - 5) / 8 ≤ f n D := by
    unfold f
    linarith only [mul_nonneg (sub_nonneg.mpr ha) hc]
  calc
    3 * N n / 4 ≤ ((n : ℝ) - 1) * (3 * n - 5) / 8 * (((n : ℝ) - 1) / 2) := by
      have h₁ : 0 ≤ (n : ℝ) - 1 := by linarith
      have h₂ : 0 ≤ ((n : ℝ) - 2)^2 + 1 := by positivity
      unfold N
      linarith only [mul_nonneg h₁ h₂]
    _ ≤ f n D * D := mul_le_mul hf ha (by linarith) (f_nn hb)

private lemma loss {n d D : ℕ} (hn : 3 ≤ n) (hle : d ≤ D)
    (hm : n - 1 ≤ 2 * D) (hb : D < n) :
    f n d * (d : ℝ)^2 + 3 * N n / 4 * ((D : ℝ) - d) ≤ f n D * (D : ℝ)^2 := by
  have h : 0 ≤ (D : ℝ) - d := sub_nonneg.mpr (by exact_mod_cast hle)
  linarith only [mul_le_mul_of_nonneg_right (f_mono hle hb) (sq_nonneg (d : ℝ)),
    mul_le_mul_of_nonneg_right (loss_rate hn hm hb) h,
    mul_nonneg (mul_nonneg (f_nn hb) (Nat.cast_nonneg (α := ℝ) d)) h]

variable {V : Type} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

theorem cap_mono (h : ∀ v, G.degree v ≤ H.degree v) :
    capM G ≤ capM H ∧ capQ G ≤ capQ H := by
  constructor
  · exact sum_le_sum fun v _ => f_mono (h v) (degree_lt_card_verts v)
  · apply sum_le_sum
    intro v _
    exact mul_le_mul (f_mono (h v) (degree_lt_card_verts v))
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h v) 2)
      (sq_nonneg _) (f_nn (degree_lt_card_verts v))

/-- The sum of degree shortfalls is at least two by the handshaking lemma. -/
theorem cap_deficit (hn : 3 ≤ Fintype.card V) (hle : ∀ v, G.degree v ≤ H.degree v)
    (hmin : ∀ v, Fintype.card V - 1 ≤ 2 * H.degree v)
    (hs : G.edgeFinset.card < H.edgeFinset.card) :
    capQ G + 3 * N (Fintype.card V) / 2 ≤ capQ H := by
  have he : (∑ v, G.degree v) + 2 ≤ ∑ v, H.degree v := by
    rw [G.sum_degrees_eq_twice_card_edges, H.sum_degrees_eq_twice_card_edges]
    omega
  have hsum : 2 ≤ ∑ v, ((H.degree v : ℝ) - G.degree v) := by
    rw [sum_sub_distrib, le_sub_iff_add_le, add_comm]
    exact_mod_cast he
  have hn' : 3 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hN : 0 ≤ 3 * N (Fintype.card V) / 4 := by
    have h₁ : 0 ≤ (Fintype.card V : ℝ) - 1 := by linarith
    have h₂ : 0 ≤ (Fintype.card V : ℝ) - 2 := by linarith
    unfold N
    positivity
  calc
    _ ≤ capQ G + 3 * N (Fintype.card V) / 4 * ∑ v, ((H.degree v : ℝ) - G.degree v) := by
      linarith only [mul_le_mul_of_nonneg_left hsum hN]
    _ ≤ capQ H := by
      unfold capQ
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun v _ => loss hn (hle v) (hmin v) (degree_lt_card_verts v)

end TSO
