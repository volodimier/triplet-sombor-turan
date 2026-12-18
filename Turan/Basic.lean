module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Contrapose
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.FinCases
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

@[expose] public section

noncomputable section
namespace TSO
open Finset SimpleGraph

def f (n d : ℕ) : ℝ := (d:ℝ) * (2*(n:ℝ)-3-d)/2
def N (n : ℕ) : ℝ := (n:ℝ) * ((n:ℝ)-1) * ((n:ℝ)-2) / 6
def gap (n : ℕ) : ℝ := Real.sqrt 3 * n * ((n:ℝ)-2) / 48
def Balanced {r : ℕ} (a : Fin r → ℕ) : Prop := ∀ i j, a i ≤ a j + 1
def termM (n a : ℕ) : ℝ := (a:ℝ) * f n (n-a)
def termQ (n a : ℕ) : ℝ := termM n a * ((n-a : ℕ) : ℝ)^2

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
def part (c : V → Fin r) (i : Fin r) : ℕ := (univ.filter (fun v => c v = i)).card
def multi (c : V → Fin r) : SimpleGraph V where
  Adj v w := c v ≠ c w
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩
instance (c : V → Fin r) : DecidableRel (multi c).Adj :=
  fun v w => inferInstanceAs (Decidable (c v ≠ c w))
def colors (n r : ℕ) (hr : 0 < r) : Fin n → Fin r := fun v => ⟨v.val % r, Nat.mod_lt _ hr⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Three-element subsets containing at least two edges. -/
def connectedTriples : Finset (Finset V) := by
  classical
  exact (univ.powersetCard 3).filter (fun s =>
    ∃ v x y, G.Adj v x ∧ G.Adj v y ∧ s = {v, x, y})

/-- The degrees in the summand are computed in the original graph. -/
def tripleWeight (s : Finset V) : ℝ := Real.sqrt (∑ x ∈ s, (G.degree x : ℝ)^2)

theorem mem_connectedTriples {s : Finset V} :
    s ∈ connectedTriples G ↔ s.card = 3 ∧
      ∃ v x y, G.Adj v x ∧ G.Adj v y ∧ s = {v, x, y} := by
  classical
  simp [connectedTriples]

def tso : ℝ := ∑ s ∈ connectedTriples G, tripleWeight G s
def m : ℝ := ((connectedTriples G).card : ℝ)
def Q : ℝ := ∑ s ∈ connectedTriples G, (tripleWeight G s)^2
def capM : ℝ := ∑ v : V, f (Fintype.card V) (G.degree v)
def capQ : ℝ := ∑ v : V, f (Fintype.card V) (G.degree v) * (G.degree v : ℝ)^2

end TSO
