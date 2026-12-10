import Submission.Proof.VelocityReflectWall

/-! # The usual total-degree `(position, velocity)` input interface -/
namespace Audit104.VelocityReflect
noncomputable section
open Polynomial

abbrev Input := MvPolynomial (Fin 2) ℂ

private abbrev oneVar := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
private def packed (F : Input) : Plane := (MvPolynomial.finSuccEquiv ℂ 1 F).map oneVar.toRingHom

/-- `finSuccEquiv` splits off the zeroth variable as *outer*. Swap to make
position (slot 0) the coefficient variable and velocity (slot 1) the outer one. -/
def fromMv (F : Input) : Plane := Bivariate.swap (packed F)

theorem fromMv_ne {F : Input} (h : F ≠ 0) : fromMv F ≠ 0 := by
  intro he; apply h; apply (MvPolynomial.finSuccEquiv ℂ 1).injective
  apply Polynomial.map_injective oneVar.toRingHom oneVar.injective
  apply Bivariate.swap.injective
  simpa only [fromMv, packed, map_zero, Polynomial.map_zero] using he


private theorem oneVar_degree (P : MvPolynomial (Fin 1) ℂ) :
    (oneVar P).natDegree ≤ P.degreeOf 0 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro j hj
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  by_contra hn
  have hh := MvPolynomial.le_degreeOf_of_mem_support (0 : Fin 1) (MvPolynomial.mem_support_iff.mpr hn)
  have hd : (default : Fin 1) = 0 := Subsingleton.elim ..
  simp only [hd, Finsupp.single_eq_same] at hh; omega

theorem fromMv_bounded {F : Input} {D : ℕ} (h : F.totalDegree ≤ D) : Bounded D (fromMv F) := by
  have hc (i : ℕ) : ((packed F).coeff i).natDegree ≤ D := by
    rw [packed,coeff_map]
    exact (oneVar_degree _).trans ((MvPolynomial.degreeOf_coeff_finSuccEquiv F 0 i).trans
      ((MvPolynomial.degreeOf_le_totalDegree ..).trans h))
  refine ⟨swap_bound.mpr hc, swap_bound.mp ?_⟩
  rw [fromMv,Bivariate.swap_swap_apply,packed]
  exact natDegree_map_le.trans ((MvPolynomial.natDegree_finSuccEquiv F).le.trans ((MvPolynomial.degreeOf_le_totalDegree ..).trans h))

private theorem value_aeval (G : Plane) (z v : ℂ) : value G z v = aevalAeval z v G := by
  induction G using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [value, LineSweep.value, Polynomial.map_add, eval_add, map_add] using congrArg₂ (·+·) hp hq
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    simp [value, LineSweep.value]

theorem value_fromMv (F : Input) (z v : ℂ) : value (fromMv F) z v = MvPolynomial.eval ![z,v] F := by
  rw [value_aeval,fromMv,Bivariate.aevalAeval_swap,← value_aeval]
  have e : (evalRingHom v).comp oneVar.toRingHom = MvPolynomial.eval (fun _ : Fin 1 ↦ v) := by
    apply RingHom.ext; intro p; exact MvPolynomial.eval₂_const_uniqueAlgEquiv
  change ((packed F).map (evalRingHom v)).eval z = _
  rw [packed, map_map, e, ← MvPolynomial.eval_eq_eval_mv_eval']
  rw [show (Fin.cons z (fun _ : Fin 1 ↦ v)) = ![z,v] by funext i; fin_cases i <;> rfl]

def Wall.ofMv {D : ℕ} (F : Input) (hn : F ≠ 0) (hd : F.totalDegree ≤ D) : Wall D :=
  ⟨fromMv F, fromMv_ne hn, fromMv_bounded hd⟩

end
end Audit104.VelocityReflect
