import Submission.Lower.DimensionConstraints
import Submission.Construction.Oriented

/-! The two-sided random-polynomial graph, with exact coefficient coordinates. -/
noncomputable section
namespace Erdos571Proof.RootedPowerLower
open Classical SimpleGraph Erdos571LowerAudit MvPolynomial
open scoped BigOperators

abbrev Input (b : ℕ) := Fin b ⊕ Fin b
abbrev Monomials (b d : ℕ) := BoundedMonomial (Input b) d
abbrev CoeffIndex (a b d : ℕ) := Fin a × Monomials b d
abbrev HostVertex (b : ℕ) (K : Type*) := Fin 2 × (Fin b → K)

variable {a b d : ℕ} {K : Type*} [Field K]

/-- The coefficient tuple in the actual bounded monomial basis. -/
def boundedPolynomial (t : CoeffIndex a b d → K) (i : Fin a) :
    restrictTotalDegree (Input b) K d :=
  (boundedMonomialBasis (Input b) K d).equivFun.symm (fun m => t (i,m))

def polynomial (t : CoeffIndex a b d → K) (i : Fin a) : MvPolynomial (Input b) K :=
  (boundedPolynomial t i).val

@[simp] theorem polynomial_degree (t : CoeffIndex a b d → K) (i : Fin a) :
    (polynomial t i).totalDegree ≤ d :=
  (mem_restrictTotalDegree _ _ _).mp (boundedPolynomial t i).property

@[simp] theorem polynomial_coeff (t : CoeffIndex a b d → K) (i : Fin a)
    (m : Monomials b d) : coeff m.val (polynomial t i) = t (i,m) := by
  change (boundedMonomialBasis (Input b) K d).equivFun (boundedPolynomial t i) m = _
  exact congrFun ((boundedMonomialBasis (Input b) K d).equivFun.apply_symm_apply
    (fun m => t (i,m))) m

@[simp] theorem eval_polynomial (t : CoeffIndex a b d → K) (i : Fin a) (x : Input b → K) :
    eval x (polynomial t i) = ∑ m : Monomials b d, t (i,m) * m.val.prod (fun j n => x j ^ n) := by
  change eval x (boundedPolynomial t i).val = _
  rw [eval_eq_sum_bounded_coeff d (boundedPolynomial t i) x]
  simp only [boundedMonomialBasis_apply, eval_monomial, one_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [show coeff m.val (boundedPolynomial t i).val = t (i,m) from polynomial_coeff t i m]

/-- The universal evaluation expression, over the integers. -/
def evaluationExpr {σ : Type*} (coeffs : CoeffIndex a b d → MvPolynomial σ ℤ)
    (x : Input b → MvPolynomial σ ℤ) (i : Fin a) : MvPolynomial σ ℤ :=
  ∑ m : Monomials b d, coeffs (i,m) * m.val.prod (fun j n => x j ^ n)

theorem eval_evaluationExpr {σ : Type*} (coeffs : CoeffIndex a b d → MvPolynomial σ ℤ)
    (x : Input b → MvPolynomial σ ℤ) (i : Fin a) (y : σ → K) :
    eval₂ (Int.castRingHom K) y (evaluationExpr coeffs x i) =
      eval (fun j => eval₂ (Int.castRingHom K) y (x j))
        (polynomial (fun k => eval₂ (Int.castRingHom K) y (coeffs k)) i) := by
  simp [evaluationExpr, eval_polynomial, Finsupp.prod, eval₂_sum, eval₂_mul, eval₂_pow]

def edgeCondition (t : CoeffIndex a b d → K) (x y : Fin b → K) : Prop :=
  ∀ i, eval (Sum.elim x y) (polynomial t i) = 0

/-- Each potential edge is indexed once, in left-to-right order. -/
abbrev HostEdge (t : CoeffIndex a b d → K) :=
  {xy : (Fin b → K) × (Fin b → K) // edgeCondition t xy.1 xy.2}

/-- Both sides retain their tags even when their coordinate vectors are equal. -/
def polynomialHost (t : CoeffIndex a b d → K) : SimpleGraph (HostVertex b K) :=
  presentedGraph (fun e : HostEdge t => (0,e.val.1)) (fun e => (1,e.val.2))

private theorem host_edge_ne (t : CoeffIndex a b d → K) (e : HostEdge t) :
    ((0,e.val.1) : HostVertex b K) ≠ (1,e.val.2) := by
  intro h
  exact Fin.zero_ne_one (congrArg Prod.fst h)

@[simp] theorem polynomialHost_adj (t : CoeffIndex a b d → K) (u v : HostVertex b K) :
    (polynomialHost t).Adj u v ↔
      (u.1 = 0 ∧ v.1 = 1 ∧ edgeCondition t u.2 v.2) ∨
      (u.1 = 1 ∧ v.1 = 0 ∧ edgeCondition t v.2 u.2) := by
  rw [polynomialHost, presentedGraph_adj_iff _ _ (host_edge_ne t)]
  constructor
  · rintro ⟨e, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩
    · exact Or.inl ⟨rfl,rfl,e.property⟩
    · exact Or.inr ⟨rfl,rfl,e.property⟩
  · rintro (⟨hu,hv,h⟩ | ⟨hu,hv,h⟩)
    · exact ⟨⟨(u.2,v.2),h⟩,Or.inl ⟨Prod.ext hu.symm rfl,Prod.ext hv.symm rfl⟩⟩
    · exact ⟨⟨(v.2,u.2),h⟩,Or.inr ⟨Prod.ext hv.symm rfl,Prod.ext hu.symm rfl⟩⟩

def hostColoring (t : CoeffIndex a b d → K) : (polynomialHost t).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk Prod.fst (by
    intro u v h
    rcases (polynomialHost_adj t u v).mp h with ⟨hu,hv,_⟩ | ⟨hu,hv,_⟩
    · simp [hu,hv]
    · simp [hu,hv])

@[simp] theorem hostColoring_apply (t : CoeffIndex a b d → K) (v : HostVertex b K) :
    hostColoring t v = v.1 := rfl

@[simp] theorem polynomialHost_edgeCount [Fintype K] (t : CoeffIndex a b d → K) :
    (polynomialHost t).edgeSet.ncard = Fintype.card (HostEdge t) := by
  apply presentedGraph_edgeCount _ _ (host_edge_ne t)
  intro e f h
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun v : HostVertex b K => v.2) h₁)
      (congrArg (fun v : HostVertex b K => v.2) h₂)
  · exact (Fin.zero_ne_one (congrArg Prod.fst h₁)).elim

@[simp] theorem card_hostVertex [Fintype K] : Fintype.card (HostVertex b K) =
    2 * (Fintype.card K) ^ b := by simp [HostVertex]

theorem polynomialHost_edgeCount_le [Fintype K] (t : CoeffIndex a b d → K) :
    (polynomialHost t).edgeSet.ncard ≤ Fintype.card K ^ (2*b) := by
  rw [polynomialHost_edgeCount]
  have h := Fintype.card_subtype_le (p := fun xy : (Fin b → K) × (Fin b → K) => edgeCondition t xy.1 xy.2)
  simpa [Fintype.card_prod, Fintype.card_fun, two_mul, pow_add] using h

end Erdos571Proof.RootedPowerLower
