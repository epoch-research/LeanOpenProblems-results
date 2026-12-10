import Submission.AlgebraicLower.RandomPolynomial

/-!
# The random algebraic bipartite graph and its exact edge-event law

Vertices are two disjoint copies of `K^β`.  An edge is present when all sampled
polynomials vanish on its ordered pair of endpoints.  This file connects the
algebraic sampling result to actual `SimpleGraph` objects.  It does not assert
that the graph avoids any rooted power.
-/

namespace Erdos571Lower

open MvPolynomial

variable {K β κ ι : Type*} [Field K]

/-- Put the left and right endpoints into disjoint blocks of variables. -/
def edgeInput (e : (β → K) × (β → K)) : β ⊕ β → K := Sum.elim e.1 e.2

omit [Field K] in
theorem edgeInput_injective : Function.Injective (edgeInput (β := β) (K := K)) := by
  intro e e' h
  apply Prod.ext
  · funext i
    exact congrFun h (Sum.inl i)
  · funext i
    exact congrFun h (Sum.inr i)

/-- A bipartite graph cut out by any family of polynomials. -/
def polynomialGraph (f : κ → MvPolynomial (β ⊕ β) K) :
    SimpleGraph ((β → K) ⊕ (β → K)) where
  Adj
    | Sum.inl u, Sum.inr v => ∀ c, eval (edgeInput (u, v)) (f c) = 0
    | Sum.inr v, Sum.inl u => ∀ c, eval (edgeInput (u, v)) (f c) = 0
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

/-- The two formal vertex classes are a proper two-coloring. -/
theorem polynomialGraph_isBipartite (f : κ → MvPolynomial (β ⊕ β) K) :
    (polynomialGraph f).IsBipartite := by
  refine ⟨{ toFun := Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1)
            map_rel' := ?_ }⟩
  intro x y h
  cases x <;> cases y
  · exact h.elim
  · change (0 : Fin 2) ≠ 1
    decide
  · change (1 : Fin 2) ≠ 0
    decide
  · exact h.elim

/-- The exact joint edge-event law.  Distinct ordered potential edges impose
`#κ * #ι` independent field-value constraints, provided `D ≥ #ι - 1`. -/
theorem edge_event_probability [Fintype K] [Finite β] [Fintype κ] [Fintype ι]
    (D : ℕ) (e : ι → (β → K) × (β → K)) (he : Function.Injective e)
    (hD : Fintype.card ι - 1 ≤ D) :
    (Nat.card {p : κ → restrictTotalDegree (β ⊕ β) K D //
      ∀ i, (polynomialGraph (fun c => (p c).val)).Adj
        (Sum.inl (e i).1) (Sum.inr (e i).2)} : ℚ) /
      Nat.card (κ → restrictTotalDegree (β ⊕ β) K D) =
      1 / (Fintype.card K : ℚ) ^ (Fintype.card ι * Fintype.card κ) := by
  have h := family_evaluation_probability (κ := κ) D (edgeInput ∘ e)
    (edgeInput_injective.comp he) hD (0 : κ → ι → K)
  have heq : {p : κ → restrictTotalDegree (β ⊕ β) K D //
      ∀ i, (polynomialGraph (fun c => (p c).val)).Adj
        (Sum.inl (e i).1) (Sum.inr (e i).2)} ≃
      {p : κ → restrictTotalDegree (β ⊕ β) K D //
        ∀ c i, eval ((edgeInput ∘ e) i) (p c).val = (0 : κ → ι → K) c i} :=
    Equiv.subtypeEquivRight (fun p => by
      change (∀ i c, eval (edgeInput (e i)) (p c).val = 0) ↔
        ∀ c i, eval (edgeInput (e i)) (p c).val = 0
      exact forall_comm)
  rwa [← Nat.card_congr heq] at h

end Erdos571Lower

#print axioms Erdos571Lower.polynomialGraph_isBipartite
#print axioms Erdos571Lower.edge_event_probability
