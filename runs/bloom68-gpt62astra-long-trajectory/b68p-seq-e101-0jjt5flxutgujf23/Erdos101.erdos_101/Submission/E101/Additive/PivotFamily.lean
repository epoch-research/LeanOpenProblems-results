import Submission.E101.Additive.PivotOuter
import Mathlib.Algebra.MvPolynomial.Monad

/-! Proper simultaneous exceptions for the three-state array. Pullback at
any one copy has a polynomial left inverse: set the outer step to zero and
send every left/right start to the corresponding independent inner start.
Only *after* this argument is the outer nonzero-step factor imposed. -/
noncomputable section
namespace E101.Terminal.Pivot
open MvPolynomial
abbrev Variable (S : Finset ℝ) := Option Factor ⊕ (Triple S ⊕ Triple S)
abbrev Values (S : Finset ℝ) := Variable S → ℝ
variable {S : Finset ℝ}

def occurrence (z : ℝ) (v : Values S) := grid z (fun f => v (.inl (some f))) (v (.inl none))
  (fun a => v (.inr (.inl a))) (fun b => v (.inr (.inr b)))

def substitution (i : Occ S) : Fin 7 → MvPolynomial (Variable S) ℝ :=
  let h (f : Factor) := X (Sum.inl (some f))
  ![h 0,h 1,h 2,h 3,h 4,X (.inr (.inl i.1))+C (offset i.1 i.2.2)*X (.inl none),
    X (.inr (.inr i.2.1))-C (offset i.2.1 i.2.2)*X (.inl none)]

private def retract : Variable S → Free
  | .inl none => 0 | .inl (some f) => X (f.castAdd 2) | .inr (.inl _) => X 5 | .inr (.inr _) => X 6

private theorem retract_sub (i : Occ S) : (fun j => bind₁ retract (substitution i j)) = X := by
  funext j; fin_cases j <;> simp [substitution,retract]

def gridPoly (z : ℝ) (S : Finset ℝ) : MvPolynomial (Variable S) ℝ :=
  X (.inl none) * ∏ i : Occ S, bind₁ (substitution i) (goodPoly z)

theorem gridPoly_ne {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) (S : Finset ℝ) : gridPoly z S ≠ 0 := by
  classical
  apply mul_ne_zero (X_ne_zero _) <| Finset.prod_ne_zero_iff.mpr ?_
  intro i _ h
  have e := congrArg (bind₁ (retract (S := S))) h
  simp only [bind₁_bind₁,retract_sub,bind₁_X_left,AlgHom.coe_id,id_eq,map_zero,goodPoly_ne hz h1] at e

theorem regular_grid {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) {v : Values S} (h : eval v (gridPoly z S) ≠ 0) :
    v (.inl none) ≠ 0 ∧ ∀ i, Regular (occurrence z v i) := by
  classical
  simp only [gridPoly,map_mul,map_prod,eval_X,mul_ne_zero_iff,Finset.prod_ne_zero_iff,
    Finset.mem_univ,true_implies] at h
  refine ⟨h.1,fun i => ?_⟩
  let localV (j) := eval v (substitution i j)
  have e : eval localV (goodPoly z) ≠ 0 := by
    have H := h.2 i
    rwa [show eval v (bind₁ (substitution i) (goodPoly z)) = eval localV (goodPoly z) from
      eval₂Hom_bind₁ (RingHom.id ℝ) v _ _] at H
  have pt : coords z localV = occurrence z v i := by
    unfold coords occurrence grid; congr 1
    · funext f; fin_cases f <;> simp [localV,substitution]
    · simp [localV,substitution,leftStart]
    · simp [localV,substitution,rightStart]
  exact pt ▸ regular_of_generic hz h1 e

end E101.Terminal.Pivot
