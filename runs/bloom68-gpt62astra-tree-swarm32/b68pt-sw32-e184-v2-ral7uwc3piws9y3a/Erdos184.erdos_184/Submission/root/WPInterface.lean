import Submission.WPReducer

/-! ## Support-preserving interface for the two special cases -/

namespace EG184
open SimpleGraph
open scoped Classical
universe u

/-- A numerical graph parameter, on all finite vertex types in one universe. -/
abbrev PolyGraphCost := {V : Type u} → [Fintype V] → SimpleGraph V → ℕ

private lemma support_card {V : Type u} [Fintype V] (P : Finset V) :
    Fintype.card (P : Set V) = P.card := by
  rw [← Set.toFinset_card]; simp

/-- Restrict a standalone bipartite bound and standalone dense bound to a prescribed support. -/
theorem uniform_support_bounds (cost : PolyGraphCost.{u}) (B D : ℕ)
    (htrans : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (s : Finset V),
      G.support ⊆ (s : Set V) → cost G ≤ cost (G.induce (s : Set V)))
    (hB : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (s : Set V),
      (∀ {v w}, G.Adj v w → (v∈s ↔ w∉s)) → cost G ≤ B*Fintype.card V)
    (hD : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (∀ v, (Fintype.card V : ℝ)^(999/1000 : ℝ) ≤ G.degree v) → cost G ≤ D*Fintype.card V) :
    ∀ {V : Type u} [Fintype V], WPCutBound (V:=V) (fun G ↦ cost G) B ∧
      WPDenseBound (V:=V) (fun G ↦ cost G) D := by
  intro V iV
  constructor
  · intro G P s hP hs
    refine (htrans G P hP).trans ?_
    let J := G.induce (P : Set V)
    have := hB J (Subtype.val ⁻¹' s) (fun h ↦ hs (induce_adj.mp h))
    exact this.trans (by rw [support_card P])
  · intro G P hP hd
    refine (htrans G P hP).trans ?_
    let J := G.induce (P : Set V)
    have hdJ (v : (P : Set V)) : (Fintype.card (P : Set V) : ℝ)^(999/1000:ℝ) ≤ J.degree v := by
      change _ ≤ ((G.induce (P : Set V)).degree v : ℝ)
      have he := degree_induce_of_support_subset hP v
      have he' : (G.induce (P : Set V)).degree v = G.degree v := by
        simpa only [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] using he
      rw [he', support_card P]
      exact hd _ v.property
    exact (hD J hdJ).trans (by rw [support_card P])

end EG184
