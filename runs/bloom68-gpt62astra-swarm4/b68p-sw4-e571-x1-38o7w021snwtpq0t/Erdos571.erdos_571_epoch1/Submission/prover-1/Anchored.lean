import Submission.Power

/-!
# Anchored, uniformly subdivided shadow patterns

For a pattern `J : Pattern R U E`, think of `R` as naked terminals, `U` as the other shadow
vertices. `J.anchored m` replaces every edge by an `(m+1)`-edge path and attaches a separate
rooted leaf to every nonterminal. Thus the new roots are in bijection with `R ⊕ U`. Each
subdivision point on a shadow edge is indexed by its position starting from `false`.
-/

namespace Erdos571.Pattern

variable {R U E : Type*}

/-- Shadow vertices as vertices of the new pattern. -/
def shadowVertex (m : ℕ) (E : Type*) : R ⊕ U → (R ⊕ U) ⊕ (U ⊕ (E × Fin m)) :=
  Sum.elim (fun r => Sum.inl (.inl r)) (fun u => Sum.inr (.inl u))

/-- Vertex number `i` along the stretched edge `e`, including its two endpoints. -/
def chainVertex (J : Pattern R U E) (m : ℕ) (e : E) : Fin (m+2) → (R ⊕ U) ⊕ (U ⊕ (E × Fin m)) :=
  Fin.cases (shadowVertex m E (J.endpt e false))
    (Fin.lastCases (shadowVertex m E (J.endpt e true)) (fun j => Sum.inr (.inr (e,j))))

/-- Use the parameter `m=k-1` when each final link should have `k` edges. -/
def anchored (J : Pattern R U E) (m : ℕ) :
    Pattern (R ⊕ U) (U ⊕ (E × Fin m)) (U ⊕ (E × Fin (m+1))) where
  endpt z a := match z with
    | .inl u => if a then .inr (.inl u) else .inl (.inr u)
    | .inr (e, i) => J.chainVertex m e (if a then i.succ else i.castSucc)

@[simp] theorem chainVertex_zero (J : Pattern R U E) (m : ℕ) (e : E) :
    J.chainVertex m e 0 = shadowVertex m E (J.endpt e false) := by simp [chainVertex]

@[simp] theorem chainVertex_last (J : Pattern R U E) (m : ℕ) (e : E) :
    J.chainVertex m e (Fin.last (m+1)) = shadowVertex m E (J.endpt e true) := by
  rw [← Fin.succ_last]; simp only [chainVertex, Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem chainVertex_inner (J : Pattern R U E) (m : ℕ) (e : E) (i : Fin m) :
    J.chainVertex m e i.castSucc.succ = .inr (.inr (e,i)) := by simp [chainVertex]

end Erdos571.Pattern
