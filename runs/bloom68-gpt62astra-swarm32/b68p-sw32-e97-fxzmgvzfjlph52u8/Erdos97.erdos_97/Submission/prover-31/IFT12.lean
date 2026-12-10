import FormalConjecturesUtil

/-! # An implicit-curve lemma at a transverse parabolic intersection -/

open Filter Topology
namespace E97D

/-- An implicit curve at a regular two-variable zero with a scalar parameter. -/
theorem implicit_two {F : ℝ × (ℝ × ℝ) → ℝ × ℝ} (z₀ : ℝ × ℝ)
    (hF : ContDiff ℝ 1 F) (h0 : F (0,z₀) = 0)
    {D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ}
    (hd : HasFDerivAt (fun z => F (0,z)) D z₀) (hi : Function.Injective D) :
    ∃ Z : ℝ → ℝ × ℝ, ContinuousAt Z 0 ∧ Z 0 = z₀ ∧
      ∀ᶠ t in 𝓝 (0:ℝ), F (t,Z t) = 0 := by
  have hf := hF.contDiffAt (x := ((0:ℝ),z₀)) |>.hasStrictFDerivAt (by norm_num)
  have hd2 := hf.hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) 0 z₀)
  have he : ((fderiv ℝ F (0,z₀)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ×ℝ))) = D := hd2.unique hd
  have hb : Function.Bijective D := ⟨hi, D.toLinearMap.surjective_of_injective hi⟩
  have hD : D.IsInvertible := ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hb.surjective), rfl⟩
  rw [← he] at hD
  let Z := hf.implicitFunctionOfProdDomain hD
  have hz := ((hf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hD).self_of_nhds).mp rfl
  refine ⟨Z, (hf.hasStrictFDerivAt_implicitFunctionOfProdDomain hD).continuousAt, hz, ?_⟩
  simpa [h0] using hf.eventually_apply_implicitFunctionOfProdDomain hD

set_option backward.isDefEq.respectTransparency false in
/-- A convenient form of the implicit curve result when the limiting zero is the
transverse intersection of two parabolas. Only the restriction at `t = 0` and
smoothness of the full family are needed. -/
theorem implicit_parabolas {F : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    (a b U V C D α β x₀ H₀ : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hF : ContDiff ℝ 1 F) (h0 : F (0,x₀,H₀) = 0)
    (hslice : ∀ z : ℝ × ℝ, F (0,z) =
      (a * (z.2 - U - α * (z.1-C)^2), b * (z.2 - V + β * (z.1-D)^2)))
    (htrans : α * (x₀-C) + β * (x₀-D) ≠ 0) :
    ∃ Z : ℝ → ℝ × ℝ, ContinuousAt Z 0 ∧ Z 0 = (x₀,H₀) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), F (t,Z t) = 0 := by
  have hz := hasFDerivAt_fst (𝕜 := ℝ) (p := (x₀,H₀))
  have hw := hasFDerivAt_snd (𝕜 := ℝ) (p := (x₀,H₀))
  have h1 := ((hw.sub_const U).sub (((hz.sub_const C).pow 2).const_mul α)).const_mul a
  have h2 := ((hw.sub_const V).add (((hz.sub_const D).pow 2).const_mul β)).const_mul b
  apply implicit_two (x₀,H₀) hF h0 (by convert! h1.prodMk h2 using 1; exact funext hslice)
  intro v w h
  have hc := congrArg Prod.fst h
  have hd := congrArg Prod.snd h
  change a * (v.2 - α * (_ * v.1)) = a * (w.2 - α * (_ * w.1)) at hc
  change b * (v.2 + β * (_ * v.1)) = b * (w.2 + β * (_ * w.1)) at hd
  norm_num at hc hd
  have hc' := hc.resolve_right ha
  have hd' := hd.resolve_right hb
  have d : (α*(x₀-C)+β*(x₀-D))*(v.1-w.1) = 0 := by linear_combination (-1/2)*hc' + (1/2)*hd'
  have hv : v.1 = w.1 := sub_eq_zero.mp (mul_eq_zero.mp d |>.resolve_left htrans)
  exact Prod.ext hv (by simp [hv] at hc'; exact hc')

end E97D
