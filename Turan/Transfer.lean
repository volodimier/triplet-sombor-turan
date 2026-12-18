module

public import Turan.Basic

@[expose] public section
noncomputable section
namespace TSO

set_option maxHeartbeats 1500000 in
/-- Moving a vertex from a larger to a smaller part. The identity works even
when the smaller part is empty. The two slacks are q = x-y-2 and t = n-x-y. -/
theorem transfer {n x y : ℕ} (hn : 3 ≤ n) (hxy : y+2 ≤ x) (h : x+y ≤ n) :
    termM n x + termM n y ≤ termM n (x-1) + termM n (y+1) ∧
    termQ n x + termQ n y + 3*N n/2 ≤ termQ n (x-1) + termQ n (y+1) := by
  let q : ℝ := x - (y : ℝ) - 2
  let t : ℝ := n - (x : ℝ) - y
  have hq : 0 ≤ q := by
    have hh : (y : ℝ) + 2 ≤ x := by exact_mod_cast hxy
    dsimp [q]; linarith
  have ht : 0 ≤ t := by
    have hh : (x : ℝ) + y ≤ n := by exact_mod_cast h
    dsimp [t]; linarith
  have hN : 0 ≤ N n := by
    have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    unfold N
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (by linarith)) (by norm_num)
  constructor
  · have eq : termM n (x-1) + termM n (y+1) - (termM n x + termM n y) =
        3*(q+1)*(q+2*y)/2 := by
      unfold termM f q
      push_cast [Nat.cast_sub (show x-1 ≤ n by omega), Nat.cast_sub (show y+1 ≤ n by omega),
        Nat.cast_sub (show x ≤ n by omega), Nat.cast_sub (show y ≤ n by omega),
        Nat.cast_sub (show 1 ≤ x by omega)]
      ring
    exact sub_nonneg.mp (eq.symm ▸ (by positivity : 0 ≤ 3*(q+1)*(q+2*y)/2))
  · let P : ℝ := q^3 + (2*y+1)*q^2 + (16*y+4)*q + 12*(y:ℝ)^2 + 24*y +
        t*(5*q^2 + (36*y+16)*q + 36*(y:ℝ)^2 + 48*y + 2) +
        3*t^2*(7*q+14*y+3) + 7*t^3
    have hp : 0 ≤ P := by unfold P; positivity
    have eq : 4*(termQ n (x-1) + termQ n (y+1) - (termQ n x + termQ n y)) =
        (q+1)*(6*N n + P) := by
      unfold termQ termM f N P t q
      push_cast [Nat.cast_sub (show x-1 ≤ n by omega), Nat.cast_sub (show y+1 ≤ n by omega),
        Nat.cast_sub (show x ≤ n by omega), Nat.cast_sub (show y ≤ n by omega),
        Nat.cast_sub (show 1 ≤ x by omega)]
      ring
    linarith only [eq, hp, mul_nonneg hq (show 0 ≤ 6*N n + P by positivity)]

end TSO
