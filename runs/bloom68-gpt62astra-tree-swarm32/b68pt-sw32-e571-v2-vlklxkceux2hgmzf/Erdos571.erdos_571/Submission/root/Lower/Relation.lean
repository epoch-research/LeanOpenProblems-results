import Mathlib

namespace Erdos571.Lower
open MvPolynomial

theorem rational_relation {U V : Type*} [Fintype U] [Fintype V]
    (hc : Fintype.card U < Fintype.card V) (num den : V → MvPolynomial U (ZMod 2))
    (hd : ∀ v, den v ≠ 0) :
    ∃ Q : MvPolynomial V (ZMod 2), Q ≠ 0 ∧ ∀ {K : Type} [Field K] [Algebra (ZMod 2) K]
      (x : U → K), (∀ v, MvPolynomial.aeval x (den v) ≠ 0) →
      MvPolynomial.aeval (fun v ↦ MvPolynomial.aeval x (num v) / MvPolynomial.aeval x (den v)) Q
        = 0 := by
  classical
  let F := ZMod 2
  let R := MvPolynomial U F
  let D : R := ∏ v, den v
  let S := Localization.Away D
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ hd v
  let : IsDomain S := Localization.Away.isDomain hD
  let : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr
    (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hD))
  have hU (v : V) : IsUnit (algebraMap R S (den v)) :=
    IsLocalization.Away.isUnit_of_dvd D (Finset.dvd_prod_of_mem den (Finset.mem_univ v))
  let y (v : V) : S := algebraMap R S (num v) * ↑(hU v).unit⁻¹
  have hy (v : V) : y v * algebraMap R S (den v) = algebraMap R S (num v) := by
    dsimp only [y]
    rw [mul_assoc]
    have hmul := Units.inv_mul (hU v).unit
    rw [(hU v).unit_spec] at hmul
    rw [hmul, mul_one]
  have ht : Algebra.trdeg R S = 0 :=
    trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic S (Submonoid.powers D))
  have hdep : ¬AlgebraicIndependent F y := by
    intro hy'
    have hh := hy'.lift_cardinalMk_le_trdeg
    rw [← trdeg_add_eq F R (A := S), ht, add_zero] at hh
    simp [R, Cardinal.mk_fintype, Nat.not_le.mpr hc] at hh
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨Q, hQz, hQ⟩ := hdep
  refine ⟨Q, hQ, ?_⟩
  intro K _ _ x hx
  have hxD : IsUnit (aeval x D) := by
    simp [D, Finset.prod_ne_zero_iff, hx]
  let φ : S →ₐ[F] K := IsLocalization.Away.liftAlgHom D hxD
  have hφ (a : R) : φ (algebraMap R S a) = aeval x a := by simp [φ]
  have hy' (v : V) : φ (y v) = aeval x (num v) / aeval x (den v) := by
    apply (eq_div_iff (hx v)).mpr
    rw [← hφ, ← map_mul, hy, hφ]
  simpa only [comp_aeval_apply, hy', map_zero] using congrArg φ hQz

end Erdos571.Lower
