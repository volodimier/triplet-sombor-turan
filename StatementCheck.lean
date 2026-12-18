module

public import Solution

/-!
# Specialization to Conjecture 2 of Ding, Zuo and Jahanbani

The score, the predicate excluding triangles, the bipartite graph, and the final
statement below use the definitions of the original triplet Sombor challenge.
The bridge to the general result is an explicit relabelling by odd and even
vertices. The bound also applies to disconnected graphs of order at least 3.
-/

@[expose] public section

noncomputable section
namespace StatementCheck
open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)
local notation "N" => Fintype.card V

def index : ℝ :=
  ∑ s ∈ (univ.powersetCard 3).filter (fun s : Finset V => (G.induce (↑s : Set V)).Connected),
    Real.sqrt (∑ x ∈ s, (G.degree x : ℝ) ^ 2)

def triangleFree : Prop := ∀ a b c, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)

def balanced (n : ℕ) := completeBipartiteGraph (Fin (n / 2)) (Fin (n - n / 2))

theorem same_index : index G = TripletTuran.index G := rfl

omit [Fintype V] in
theorem triangleFree_iff : triangleFree G ↔ G.CliqueFree 3 := by
  constructor
  · intro ht s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hs.card_eq
    exact ht a b c ⟨hs.isClique (by simp) (by simp) hab,
      hs.isClique (by simp) (by simp) hbc, hs.isClique (by simp) (by simp) hac.symm⟩
  · rintro hf a b c ⟨hab, hbc, hca⟩
    refine hf {a,b,c} ⟨?_, card_eq_three.mpr ⟨a,b,c,hab.ne,hca.ne',hbc.ne,rfl⟩⟩
    rw [coe_insert, coe_insert, coe_singleton, isClique_insert, isClique_pair]
    refine ⟨fun _ => hbc, ?_⟩
    simp [hab, hca.symm]

def label (n : ℕ) : Fin (n / 2) ⊕ Fin (n - n / 2) → Fin n
  | .inl i => ⟨2*i.val + 1, by omega⟩
  | .inr j => ⟨2*j.val, by omega⟩

theorem bijective_label (n : ℕ) : Function.Bijective (label n) := by
  constructor
  · intro a b h
    cases a <;> cases b <;> simp only [label, Sum.inl.injEq, Sum.inr.injEq,
      Fin.ext_iff] at * <;> omega
  · intro v
    by_cases h : v.val % 2 = 1
    · exact ⟨.inl ⟨v.val / 2, by omega⟩, Fin.ext (by simp only [label]; omega)⟩
    · exact ⟨.inr ⟨v.val / 2, by omega⟩, Fin.ext (by simp only [label]; omega)⟩

/-- The smaller side gets odd labels and the larger side gets even labels. -/
def bipartiteIso (n : ℕ) : balanced n ≃g turanGraph n 2 where
  toEquiv := Equiv.ofBijective _ (bijective_label n)
  map_rel_iff' := by
    intro a b
    change (turanGraph n 2).Adj (label n a) (label n b) ↔ _
    cases a <;> cases b <;> simp [balanced, label, turanGraph_adj, completeBipartiteGraph_adj]

theorem same_shape : Nonempty (G ≃g turanGraph N 2) ↔ Nonempty (G ≃g balanced N) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.trans (bipartiteIso N).symm⟩
  · rintro ⟨e⟩
    exact ⟨e.trans (bipartiteIso N)⟩

theorem gap_bound (ht : triangleFree G) (hn : 3 ≤ N) (hne : ¬ Nonempty (G ≃g balanced N)) :
    Real.sqrt 3 * N * ((N : ℝ) - 2) / 48 ≤ index (balanced N) - index G := by
  rw [same_index, same_index, TripletTuran.index_iso _ (bipartiteIso N)]
  exact TripletTuran.gap_bound G 2 hn le_rfl (by omega) ((triangleFree_iff G).mp ht)
    (fun h => hne ((same_shape G).mp h))

/-- The original conjecture follows even when connectivity is dropped. -/
theorem triangleFree_maximum (ht : triangleFree G) (hn : 3 ≤ N) :
    index G ≤ index (balanced N) ∧
    (index G = index (balanced N) ↔ Nonempty (G ≃g balanced N)) := by
  rw [same_index, same_index, TripletTuran.index_iso _ (bipartiteIso N), ← same_shape G]
  exact TripletTuran.maximum G 2 hn le_rfl (by omega) ((triangleFree_iff G).mp ht)

/-- Conjecture 2 with exactly the hypotheses of the original challenge. -/
theorem conjecture2 (_hc : G.Connected) (ht : triangleFree G) (hn : 4 ≤ N) :
    index G ≤ index (balanced N) ∧
    (index G = index (balanced N) ↔ Nonempty (G ≃g balanced N)) := by
  exact triangleFree_maximum G ht (by omega)

end StatementCheck

#print axioms StatementCheck.same_index
#print axioms StatementCheck.triangleFree_iff
#print axioms StatementCheck.bijective_label
#print axioms StatementCheck.bipartiteIso
#print axioms StatementCheck.same_shape
#print axioms StatementCheck.gap_bound
#print axioms StatementCheck.triangleFree_maximum
#print axioms StatementCheck.conjecture2
