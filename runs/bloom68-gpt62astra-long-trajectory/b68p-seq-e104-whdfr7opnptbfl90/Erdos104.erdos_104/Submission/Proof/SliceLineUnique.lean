import Submission.Proof.SliceLineLift

/-! # Uniqueness of the lift with fixed parameter images

The formally unramified half of the same chart identifies two lifts agreeing at
zero and exactly on the parameter coordinates. In particular a moving rational
readout implies a moving *parameter seed*, not just some moving seed.
-/
namespace Audit104.SliceLine
noncomputable section
open PowerSeries
variable {k E K L τ : Type*} [Field k] [Field E] [Field K] [Field L] [Algebra k L]
  [Algebra k K] [Algebra k E]

/-- No two branches in `K[[T]]` with these initial values and these parameter
series. The first coefficients do not have to be specified to prove uniqueness. -/
theorem lift_unique [CharZero L] (x : τ → L) (hx : IsTranscendenceBasis k x)
    {g h : L →ₐ[k] K⟦X⟧} (hp : ∀ i, g (x i) = h (x i))
    (hv : ∀ a, constantCoeff (g a) = constantCoeff (h a)) : g = h := by
  let R := MvPolynomial τ k
  let ev := (MvPolynomial.aeval (R := k) x).toRingHom
  let : Algebra R L := ev.toAlgebra
  let : Algebra R K⟦X⟧ := (g.toRingHom.comp ev).toAlgebra
  have := parameters_etale hx
  let I : Ideal K⟦X⟧ := Ideal.span {X}
  have hi : ⨅ n, I^n = ⊥ := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      (inferInstance : IsHausdorff I K⟦X⟧).iInf_pow_smul
  have hc : h.comp (MvPolynomial.aeval x) = g.comp (MvPolynomial.aeval x) := by
    apply MvPolynomial.algHom_ext; intro i; simp [hp]
  let g' : L →ₐ[R] K⟦X⟧ := ⟨g.toRingHom,fun _ ↦ rfl⟩
  let h' : L →ₐ[R] K⟦X⟧ := ⟨h.toRingHom,AlgHom.congr_fun hc⟩
  have he : g' = h' := Algebra.FormallyUnramified.ext_of_iInf I hi fun a ↦ by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_dvd_iff]; exact sub_eq_zero.mpr (hv a)
  exact AlgHom.ext fun a ↦ show g' a = h' a from AlgHom.congr_fun he a

/-- If all the parameter lines are horizontal, the lift is the constant lift,
and the whole original coordinate field has zero tangent in `E`. -/
theorem stationary_of_parameters [CharZero L] (x : τ → L) (hx : IsTranscendenceBasis k x)
    (inc : L →ₐ[k] E) (j : E →ₐ[k] K) (D : Derivation k E E) (hs : ∀ i, D (inc (x i)) = 0) :
    ∀ a, D (inc a) = 0 := by
  obtain ⟨g,hg,hfit⟩ := exists_line_lift x hx inc j D
  let h : L →ₐ[k] K⟦X⟧ := ⟨C.comp (j.comp inc).toRingHom, fun a ↦ by simp [algebraMap_apply]⟩
  have hcoeff (a : L) := (mem_jetIdeal_iff _).mp (hfit a)
  have he : g = h := lift_unique x hx (fun i ↦ by simp [hg,hs,linearSeries,h]) fun a ↦ by
    simpa [coeff_zero_eq_constantCoeff,linearSeries,h,sub_eq_zero] using (hcoeff a).1
  intro a
  have hh := (hcoeff a).2
  rw [he] at hh
  simpa [linearSeries,h,coeff_C] using hh

end
end Audit104.SliceLine
