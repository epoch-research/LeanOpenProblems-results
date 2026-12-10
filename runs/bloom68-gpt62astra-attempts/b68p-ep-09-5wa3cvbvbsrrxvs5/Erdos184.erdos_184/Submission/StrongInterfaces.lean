import Submission.Interfaces
namespace EG
open SimpleGraph Finset
open scoped Classical
noncomputable section

def LinearPaths (A : ℕ) : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
  ∃ (k : ℕ) (x y : Fin k → V) (p : ∀ i, G.Walk (x i) (y i)),
    k ≤ A * Fintype.card V ∧ (∀ i, x i ≠ y i ∧ (p i).IsPath) ∧
    (∀ i j, i ≠ j → Disjoint (p i).edges.toFinset (p j).edges.toFinset) ∧
    (∀ v, (univ.filter (fun i ↦ x i = v ∨ y i = v)).card ≤ A) ∧
    (G \ usedGraph p).edgeFinset.card ≤ A * Fintype.card V

def ColorClosure (A : ℕ) : Prop := ∃ N : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
  N ≤ Fintype.card V → Expands G ((Fintype.card V : ℝ) ^ (0.99 : ℝ)) →
  ∃ c : V → Fin 3, ∀ (k : ℕ) (x y : Fin k → V), k ≤ A * Fintype.card V →
    (∀ i, x i ≠ y i ∧ c (x i) = c (y i)) →
    (∀ v, (univ.filter (fun i ↦ x i = v ∨ y i = v)).card ≤ A) →
    ∃ p : ∀ i, G.Walk (x i) (y i), (∀ i, (p i).IsPath) ∧
      (∀ i j, i ≠ j → Disjoint (p i).edges.toFinset (p j).edges.toFinset) ∧
      (∀ i z, z ∈ (p i).support → z ≠ x i → z ≠ y i → c z ≠ c (x i)) ∧
      (∀ i a b, s(a,b) ∈ (p i).edges → c a ≠ c b)
end
end EG
