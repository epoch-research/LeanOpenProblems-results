import Submission.Proof.StratTemplate

/-! .                                                   

                                                                                        
                                                -/

namespace Erdos1083.Strat
open MvPolynomial Matrix Finset
open scoped Classical
noncomputable section

namespace RealCoords

variable {σ : Type*}

section Eval
variable [Fintype σ]

/-- .                                    -/
theorem contDiff_eval (p : MvPolynomial σ ℝ) : ContDiff ℝ 1 (fun x => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const (c := a) : ContDiff ℝ 1 (fun _ : σ → ℝ => a))
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | mul_X p i hp => simpa only [eval_mul, eval_X] using hp.mul (contDiff_apply ℝ ℝ i)

/-- .                                                                            
                     -/
theorem fderiv_eval_single (p : MvPolynomial σ ℝ) (x : σ → ℝ) (i : σ) [DecidableEq σ] :
    fderiv ℝ (fun y => eval y p) x (Pi.single i 1) = eval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    rw [fderiv_fun_add ((contDiff_eval p).differentiable one_ne_zero x)
      ((contDiff_eval q).differentiable one_ne_zero x), _root_.add_apply, hp, hq]
  | mul_X p j hp =>
    simp only [eval_X, pderiv_mul, map_add, map_mul]
    rw [fderiv_fun_mul ((contDiff_eval p).differentiable one_ne_zero x)
      (hasFDerivAt_apply j x).differentiableAt, (hasFDerivAt_apply j x).fderiv]
    by_cases h : j = i <;>
      simp [h, hp, mul_comm, add_comm]

/-- .                                                                               -/
theorem fderiv_eval_apply (p : MvPolynomial σ ℝ) (x v : σ → ℝ) :
    fderiv ℝ (fun y => eval y p) x v = (fun i => eval x (pderiv i p)) ⬝ᵥ v := by
  have hv : ∑ i, v i • Pi.single i (1 : ℝ) = v := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℝ σ).sum_repr v
  calc
    _ = fderiv ℝ (fun y => eval y p) x (∑ i, v i • Pi.single i (1 : ℝ)) := congrArg _ hv.symm
    _ = _ := by simp [dotProduct, fderiv_eval_single, mul_comm]

end Eval

variable {I J : Type*}

/-- .                                                                                         -/
def splitCoords (e : I ⊕ J ≃ σ) : (σ → ℝ) ≃L[ℝ] (I → ℝ) × (J → ℝ) :=
  (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : σ => ℝ) e).symm.trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ I J (fun _ => ℝ))

@[simp] theorem splitCoords_fst (e : I ⊕ J ≃ σ) (y : σ → ℝ) (i : I) :
    (splitCoords e y).1 i = y (e (.inl i)) := rfl

@[simp] theorem splitCoords_snd (e : I ⊕ J ≃ σ) (y : σ → ℝ) (j : J) :
    (splitCoords e y).2 j = y (e (.inr j)) := rfl

@[simp] theorem unsplit_inl (e : I ⊕ J ≃ σ) (v : (I → ℝ) × (J → ℝ)) (i : I) :
    (splitCoords e).symm v (e (.inl i)) = v.1 i :=
  congrArg (fun u : (I → ℝ) × (J → ℝ) => u.1 i) ((splitCoords e).apply_symm_apply v)

@[simp] theorem unsplit_inr (e : I ⊕ J ≃ σ) (v : (I → ℝ) × (J → ℝ)) (j : J) :
    (splitCoords e).symm v (e (.inr j)) = v.2 j :=
  congrArg (fun u : (I → ℝ) × (J → ℝ) => u.2 j) ((splitCoords e).apply_symm_apply v)

variable [Fintype σ] [Fintype I] [Fintype J]

/-- .                                                                     -/
theorem fderiv_eval_unsplit (e : I ⊕ J ≃ σ) (p : MvPolynomial σ ℝ) (x : σ → ℝ)
    (v : (I → ℝ) × (J → ℝ)) :
    fderiv ℝ (fun y => eval y p) x ((splitCoords e).symm v) =
      (fun i => eval x (pderiv (e (.inl i)) p)) ⬝ᵥ v.1 +
      (fun j => eval x (pderiv (e (.inr j)) p)) ⬝ᵥ v.2 := by
  rw [fderiv_eval_apply, dotProduct,
    ← e.sum_comp (fun s => eval x (pderiv s p) * (splitCoords e).symm v s), Fintype.sum_sum_type]
  simp [dotProduct]

/-- .                                                              -/
def splitEval (e : I ⊕ J ≃ σ) (p : MvPolynomial σ ℝ) (w : (I → ℝ) × (J → ℝ)) :=
  eval ((splitCoords e).symm w) p

theorem contDiff_splitEval (e : I ⊕ J ≃ σ) (p : MvPolynomial σ ℝ) : ContDiff ℝ 1 (splitEval e p) :=
  (contDiff_eval p).comp (splitCoords e).symm.contDiff

theorem fderiv_splitEval (e : I ⊕ J ≃ σ) (p : MvPolynomial σ ℝ) (w v : (I → ℝ) × (J → ℝ)) :
    fderiv ℝ (splitEval e p) w v =
      (fun i => splitEval e (pderiv (e (.inl i)) p) w) ⬝ᵥ v.1 +
      (fun j => splitEval e (pderiv (e (.inr j)) p) w) ⬝ᵥ v.2 := by
  let h := ((contDiff_eval p).differentiable one_ne_zero ((splitCoords e).symm w)).hasFDerivAt.comp w
    (splitCoords e).symm.toContinuousLinearMap.hasFDerivAt
  change fderiv ℝ ((fun y => eval y p) ∘ (splitCoords e).symm) w v = _
  rw [h.fderiv]
  exact fderiv_eval_unsplit e p _ v

/-- .                                                                       -/
theorem lineDeriv_splitEval_graph [DecidableEq I] (e : I ⊕ J ≃ σ) (p : MvPolynomial σ ℝ)
    {ψ : (I → ℝ) → (J → ℝ)} {u : I → ℝ} (hd : DifferentiableAt ℝ ψ u) (i : I) :
    lineDeriv ℝ (fun t => splitEval e p (t, ψ t)) u (Pi.single i 1) =
      splitEval e (pderiv (e (.inl i)) p) (u, ψ u) +
        (fun j => splitEval e (pderiv (e (.inr j)) p) (u, ψ u)) ⬝ᵥ
          fderiv ℝ ψ u (Pi.single i 1) := by
  let d : I → ℝ := Pi.single i 1
  have h := (((contDiff_splitEval e p).differentiable one_ne_zero (u, ψ u)).hasFDerivAt.comp u
    ((hasFDerivAt_id u).prodMk hd.hasFDerivAt)).hasLineDerivAt d
  calc
    _ = fderiv ℝ (splitEval e p) (u, ψ u) (d, fderiv ℝ ψ u d) := h.lineDeriv
    _ = _ := by rw [fderiv_splitEval, dotProduct_single_one]

end RealCoords
end
end Erdos1083.Strat
