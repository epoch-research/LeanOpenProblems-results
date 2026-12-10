import Submission.Taylor104
import Submission.PairTaylor104
import Submission.ConstDer104
import Submission.IndependentLift104
import Submission.TransportForms104
import Submission.ProperLens104
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# The equal-isotropic-coordinate test for unit-circle webs

If a differential web of triples of points on three curves is realized by unit circles,
then whenever two generic isotropic first coordinates are identified, at points with distinct
second coordinates, the two scalar differential coefficients are opposite. This holds for
*all* lifts of the two curve points, even when the realization and the coefficients were
given on finite covers.

The two unary fields are embedded by Taylor expansion along the flow which keeps the additive
web first integral constant. Unless the slopes are opposite, the two isotropic parameters
separate at first order. The third point is differential constant, so the unit chord lens
would split in the unramified power-series fraction field despite its simple discriminant zero.
-/

namespace Erdos104.WebTaylor

open scoped IntermediateField

section TransferAlgebraic

variable {k P Q : Type*} [Field k] [Field P] [Field Q] [Algebra k P] [Algebra k Q]

/-- A unary field embedding preserves algebraicity over the parameter coordinate. -/
theorem algHom_param_algebraic (f : P →ₐ[k] Q) (z w : P) (h : IsAlgebraic k⟮z⟯ w) :
    IsAlgebraic k⟮f z⟯ (f w) := by
  let g := k⟮z⟯.equivMap f
  have hh : IntermediateField.map f k⟮z⟯ = k⟮f z⟯ := by simp [IntermediateField.adjoin_map]
  let b := g.trans (IntermediateField.equivOfEq hh)
  exact h.ringHom_of_comp_eq b.toRingHom f.toRingHom b.injective rfl

end TransferAlgebraic

section Pair

variable {k E A B L : Type*} [Field k] [IsAlgClosed k]
  [Field E] [Algebra k E] [Field A] [Algebra k A] [Field B] [Algebra k B]
  [Field L] [IsAlgClosed L] [Algebra k L] [CharZero L]

/-- Formal Taylor test for two proper lens endpoints. `z₃,w₃,s₃,u,v` are true values on
an algebraic realization over the independent pair; no choice of third cover is required.
The other two slots are allowed arbitrary algebraic covers of their respective parameters. -/
theorem oppositeSlope (e₁ : A →ₐ[k] E) (e₂ : B →ₐ[k] E) (z₁ w₁ s₁ : A) (z₂ w₂ s₂ : B)
    [Algebra.IsAlgebraic k⟮z₁⟯ A] [Algebra.IsAlgebraic k⟮z₂⟯ B]
    [Algebra.IsAlgebraic ↥(e₁.fieldRange ⊔ e₂.fieldRange) E]
    (hpair : AlgebraicIndependent k ![e₁ z₁, e₂ z₂])
    (z₃ w₃ s₃ u v : E) (h₃ : IsAlgebraic k⟮z₃⟯ w₃)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hs₃ : s₃ ≠ 0)
    (hz₁₂ : e₁ z₁ ≠ e₂ z₂) (hz₁₃ : e₁ z₁ ≠ z₃) (hz₂₃ : e₂ z₂ ≠ z₃)
    (hu₁ : (e₁ z₁ - u) * (e₁ w₁ - v) = 1) (hu₂ : (e₂ z₂ - u) * (e₂ w₂ - v) = 1)
    (hu₃ : (z₃-u)*(w₃-v) = 1)
    (hform : ∀ d : Derivation k E E,
      e₁ s₁ * d (e₁ z₁) + e₂ s₂ * d (e₂ z₂) + s₃ * d z₃ = 0)
    (a : A →ₐ[k] L) (b : B →ₐ[k] L) {t : L} (ht : Transcendental k t)
    (D : Derivation k L L) (hDt : D t = 1) (ha : a z₁ = t) (hb : b z₂ = t)
    (hwn : a w₁ ≠ b w₂) : a s₁ + b s₂ = 0 := by
  classical
  by_contra hbad
  let R := PowerSeries L
  let F := FractionRing R
  let Y := AlgebraicClosure F
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  let D₁ := (a s₁)⁻¹ • D
  let D₂ := (-(b s₂)⁻¹) • D
  let p₁ := (taylorOfDeriv D₁).comp a
  let p₂ := (taylorOfDeriv D₂).comp b
  have hs₁' : a s₁ ≠ 0 := (map_ne_zero a).mpr hs₁
  have hs₂' : b s₂ ≠ 0 := (map_ne_zero b).mpr hs₂
  have hp₁ : (p₁ z₁).constantCoeff = t := by simp [p₁, ha]
  have hp₂ : (p₂ z₂).constantCoeff = t := by simp [p₂, hb]
  have hw : (p₁ w₁).constantCoeff ≠ (p₂ w₂).constantCoeff := by simpa [p₁,p₂] using hwn
  have hn : (p₁ z₁).coeff 1 ≠ (p₂ z₂).coeff 1 := by
    simp only [p₁,p₂, AlgHom.comp_apply, coeff_one_taylorOfDeriv, ha, hb, D₁,D₂,
      Derivation.smul_apply, hDt, smul_eq_mul, mul_one]
    intro h
    apply hbad
    field_simp at h
    linear_combination h
  let i := IsScalarTower.toAlgHom k R F
  let j := IsScalarTower.toAlgHom k F Y
  let f₁ := (j.comp i).comp p₁
  let f₂ := (j.comp i).comp p₂
  have hind : AlgebraicIndependent k ![f₁ z₁, f₂ z₂] := by
    have hi := PairTaylor.algebraicIndependent_frac_of_coeff_one_ne hp₁ hp₂ ht hn
    convert hi.map' (f := j) j.injective using 1
    funext ix; fin_cases ix <;> rfl
  obtain ⟨σ,hσ₁,hσ₂⟩ := IndependentLift.exists_lift_of_independent e₁ e₂ f₁ f₂ z₁ z₂ hpair hind
  have h₁ (x:A) : σ (e₁ x) = algebraMap F Y (i (p₁ x)) := DFunLike.congr_fun hσ₁ x
  have h₂ (x:B) : σ (e₂ x) = algebraMap F Y (i (p₂ x)) := DFunLike.congr_fun hσ₂ x
  let dY := Differential.extend Y (fracDeriv L)
  have hz₁d : dY (σ (e₁ z₁)) = (σ (e₁ s₁))⁻¹ := by
    rw [h₁,h₁]
    change Differential.extend Y (fracDeriv L) ((algebraMap F Y) _) = _
    rw [Differential.extend_algebraMap]
    change (algebraMap F Y) (fracDeriv L ((algebraMap R F) ((taylorOfDeriv D₁) (a z₁)))) = _
    rw [fracDeriv_taylorOfDeriv]
    rw [show D₁ (a z₁) = (a s₁)⁻¹ by simp [D₁,ha,hDt,smul_eq_mul]]
    exact map_inv₀ ((j.comp i).comp (taylorOfDeriv D₁)) _
  have hz₂d : dY (σ (e₂ z₂)) = -(σ (e₂ s₂))⁻¹ := by
    rw [h₂,h₂]
    change Differential.extend Y (fracDeriv L) ((algebraMap F Y) _) = _
    rw [Differential.extend_algebraMap]
    change (algebraMap F Y) (fracDeriv L ((algebraMap R F) ((taylorOfDeriv D₂) (b z₂)))) = _
    rw [fracDeriv_taylorOfDeriv]
    rw [show D₂ (b z₂) = -(b s₂)⁻¹ by simp [D₂,hb,hDt,smul_eq_mul]]
    change ((j.comp i).comp (taylorOfDeriv D₂)) (-(b s₂)⁻¹) = -_⁻¹
    rw [map_neg,map_inv₀]; rfl
  have hz₃d : dY (σ z₃) = 0 := by
    have hh := TransportForms.transport_three hform σ (dY.restrictScalars k)
    simp only [Derivation.restrictScalars_apply, hz₁d, hz₂d] at hh
    have hn₁ : σ (e₁ s₁) ≠ 0 := (map_ne_zero σ).mpr ((map_ne_zero e₁).mpr hs₁)
    have hn₂ : σ (e₂ s₂) ≠ 0 := (map_ne_zero σ).mpr ((map_ne_zero e₂).mpr hs₂)
    rw [mul_neg, mul_inv_cancel₀ hn₁, mul_inv_cancel₀ hn₂, add_neg_cancel, zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left ((map_ne_zero σ).mpr hs₃)
  have hw₃d : dY (σ w₃) = 0 := by
    exact Differential.deriv_eq_zero_of_isAlgebraic_adjoin_singleton (dY.restrictScalars k)
      hz₃d (algHom_param_algebraic σ z₃ w₃ h₃)
  have con (x : Y) (h : dY x = 0) : ∃ c : F, algebraMap F Y c = x := by
    obtain ⟨c,hc⟩ := (Differential.extend_eq_zero_iff (fracDeriv L)
      (fun l ↦ (fracDeriv_eq_zero_iff l).mp) x).mp h
    exact ⟨algebraMap L F c, (IsScalarTower.algebraMap_apply L F Y c).symm.trans hc⟩
  obtain ⟨c,hc⟩ := con _ hz₃d
  obtain ⟨c',hc'⟩ := con _ hw₃d
  have hsq := ProperLens.threePoint_square (i (p₁ z₁)) (i (p₁ w₁)) (i (p₂ z₂)) (i (p₂ w₂))
    c c' (σ u) (σ v)
    (by intro h; apply hz₁₂; exact σ.injective ((h₁ z₁).trans ((congrArg (algebraMap F Y) h).trans (h₂ z₂).symm)))
    (by intro h; apply hz₁₃; exact σ.injective ((h₁ z₁).trans ((congrArg (algebraMap F Y) h).trans hc)))
    (by intro h; apply hz₂₃; exact σ.injective ((h₂ z₂).trans ((congrArg (algebraMap F Y) h).trans hc)))
    (by simpa only [map_mul, map_sub, map_one, h₁] using congrArg σ hu₁)
    (by simpa only [map_mul, map_sub, map_one, h₂] using congrArg σ hu₂)
    (by rw [hc,hc']; simpa only [map_mul,map_sub,map_one] using congrArg σ hu₃)
  have nh := PairTaylor.not_isSquare_frac_mul_sub_four
    (PairTaylor.order_sub_mul_sub (hp₁.trans hp₂.symm) hn hw)
  apply nh
  simp only [map_mul,map_sub]
  exact hsq

end Pair
end Erdos104.WebTaylor
