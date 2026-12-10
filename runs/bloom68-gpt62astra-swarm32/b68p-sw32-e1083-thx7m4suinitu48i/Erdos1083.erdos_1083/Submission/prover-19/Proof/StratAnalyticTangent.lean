import Submission.Proof.StratTemplate

/-! .                                                         -/

namespace Erdos1083.Strat.Block
open MvPolynomial Matrix
noncomputable section

variable {σ : Type*} (b : Block σ ℝ)

/-- .                                                                        -/
def jacAt (x : σ → ℝ) := (eval x).mapMatrix b.jac

@[simp] theorem jacAt_apply (x : σ → ℝ) (r j : Fin b.k) :
    b.jacAt x r j = eval x (pderiv (b.col j) (b.eqn r)) := rfl

theorem eval_minor (x : σ → ℝ) : eval x b.minor = (b.jacAt x).det := (eval x).map_det _

/-- .                                                                             -/
theorem eval_V (x : σ → ℝ) (i : σ) (p : MvPolynomial σ ℝ) :
    eval x (b.V i p) = eval x b.minor * eval x (pderiv i p) -
      (fun j => eval x (pderiv (b.col j) p)) ⬝ᵥ
        ((b.jacAt x).adjugate *ᵥ fun r => eval x (pderiv i (b.eqn r))) := by
  rw [b.V_apply, map_sub, map_mul, RingHom.map_dotProduct]
  congr 2
  funext j
  rw [Function.comp_apply, RingHom.map_mulVec]
  change ((eval x).mapMatrix b.jac.adjugate *ᵥ _) j = _
  rw [RingHom.map_adjugate]
  rfl

/-- .                                                                             
                                                                                     
                                                         -/
theorem eval_V_of_tangent (x : σ → ℝ) (i : σ) (v : Fin b.k → ℝ)
    (ht : ∀ r, eval x (pderiv i (b.eqn r)) + (b.jacAt x *ᵥ v) r = 0)
    (p : MvPolynomial σ ℝ) :
    eval x (b.V i p) = eval x b.minor * (eval x (pderiv i p) +
      (fun j => eval x (pderiv (b.col j) p)) ⬝ᵥ v) := by
  have hcol : (fun r => eval x (pderiv i (b.eqn r))) = -(b.jacAt x *ᵥ v) := by
    funext r
    exact eq_neg_of_add_eq_zero_left (ht r)
  rw [b.eval_V, hcol, mulVec_neg, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    dotProduct_neg, dotProduct_smul, ← b.eval_minor, sub_neg_eq_add, smul_eq_mul, mul_add]

end
end Erdos1083.Strat.Block
