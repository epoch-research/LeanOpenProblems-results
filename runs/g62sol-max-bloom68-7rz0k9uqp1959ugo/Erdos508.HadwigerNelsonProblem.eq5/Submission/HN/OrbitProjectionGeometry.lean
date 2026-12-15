import Submission.HN.RegularizeMotion
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Algebraic lines and rotations

The ordinary topology is inherited from `ℝ` or `ℂ`, but the coordinates of a
point in an algebraic basis are exactly real algebraic. This also provides the
translations and origin rotations as elements of `AlgFrames`.
-/

namespace HN.Regularize

noncomputable section

/-- Real algebraic scalars with their ordinary topology. -/
abbrev RealAlg : Subfield ℝ := (algebraicClosure ℚ ℝ).toSubfield

private abbrev ofRealAlgHom : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ

private theorem ofReal_mem_algPlane_iff {x : ℝ} :
    (x : ℂ) ∈ AlgPlane ↔ x ∈ RealAlg :=
  map_mem_algebraicClosure_iff ofRealAlgHom

/-- The natural inclusion of the real algebraic scalars into the algebraic plane. -/
def algOfReal : RealAlg →+* AlgPlane where
  toFun x := ⟨((x : ℝ) : ℂ), ofReal_mem_algPlane_iff.mpr x.property⟩
  map_zero' := Subtype.ext Complex.ofReal_zero
  map_one' := Subtype.ext Complex.ofReal_one
  map_add' x y := Subtype.ext (Complex.ofReal_add x.1 y.1)
  map_mul' x y := Subtype.ext (Complex.ofReal_mul x.1 y.1)

@[simp] theorem coe_algOfReal (x : RealAlg) : ((algOfReal x : AlgPlane) : ℂ) = (x : ℝ) := rfl

@[fun_prop] theorem continuous_algOfReal : Continuous algOfReal :=
  (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _

/-- Scalar multiplication is complex multiplication by the real algebraic scalar. -/
instance : Algebra RealAlg AlgPlane := algOfReal.toAlgebra

@[simp] theorem algPlane_coe_smul (x : RealAlg) (z : AlgPlane) :
    ((x • z : AlgPlane) : ℂ) = (x : ℝ) * (z : ℂ) := rfl

@[simp] theorem algebraMap_realAlg_algPlane : algebraMap RealAlg AlgPlane = algOfReal := rfl

/-- The algebraic imaginary unit. -/
def algI : AlgPlane := ⟨Complex.I, by
  apply mem_algebraicClosure_iff'.mpr
  apply IsIntegral.of_pow (show 0 < (2 : ℕ) by decide)
  rw [Complex.I_sq]
  exact (isIntegral_one : IsIntegral ℚ (1 : ℂ)).neg⟩

@[simp] theorem coe_algI : (algI : ℂ) = Complex.I := rfl
@[simp] theorem algI_sq : algI ^ 2 = -1 := Subtype.ext Complex.I_sq

private theorem conj_mem_algPlane (z : AlgPlane) : (starRingEnd ℂ) z.1 ∈ AlgPlane := by
  exact (map_mem_algebraicClosure_iff (Complex.conjAe.restrictScalars ℚ).toAlgHom).mpr z.property

private theorem re_mem_realAlg (z : AlgPlane) : z.1.re ∈ RealAlg := by
  apply ofReal_mem_algPlane_iff.mp
  have h := div_mem (add_mem z.property (conj_mem_algPlane z)) (show (2 : ℂ) ∈ AlgPlane by
    simpa only [one_add_one_eq_two] using add_mem (one_mem AlgPlane) (one_mem AlgPlane))
  have hEq : (↑z.1.re : ℂ) = (z.1 + (starRingEnd ℂ) z.1) / 2 := by
    rw [Complex.add_conj, Complex.ofReal_mul]
    push_cast
    rw [mul_comm, mul_div_cancel_right₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  rwa [← hEq] at h

private theorem im_mem_realAlg (z : AlgPlane) : z.1.im ∈ RealAlg := by
  apply ofReal_mem_algPlane_iff.mp
  have h := div_mem (sub_mem z.property (conj_mem_algPlane z)) (mul_mem
    (show (2 : ℂ) ∈ AlgPlane by
      simpa only [one_add_one_eq_two] using add_mem (one_mem AlgPlane) (one_mem AlgPlane)) algI.property)
  have hEq : (↑z.1.im : ℂ) = (z.1 - (starRingEnd ℂ) z.1) / (2 * Complex.I) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero)).mpr
    rw [Complex.sub_conj, Complex.ofReal_mul]
    push_cast
    ring
  rwa [coe_algI, ← hEq] at h

/-- Exact real algebraic real part. -/
def algRe (z : AlgPlane) : RealAlg := ⟨z.1.re, re_mem_realAlg z⟩

/-- Exact real algebraic imaginary part. -/
def algIm (z : AlgPlane) : RealAlg := ⟨z.1.im, im_mem_realAlg z⟩

@[simp] theorem coe_algRe (z : AlgPlane) : (algRe z : ℝ) = (z : ℂ).re := rfl
@[simp] theorem coe_algIm (z : AlgPlane) : (algIm z : ℝ) = (z : ℂ).im := rfl

@[fun_prop] theorem continuous_algRe : Continuous algRe :=
  (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _

@[fun_prop] theorem continuous_algIm : Continuous algIm :=
  (Complex.continuous_im.comp continuous_subtype_val).subtype_mk _

@[simp] theorem algRe_zero : algRe 0 = 0 := Subtype.ext Complex.zero_re
@[simp] theorem algIm_zero : algIm 0 = 0 := Subtype.ext Complex.zero_im

@[simp] theorem algRe_algOfReal (t : RealAlg) : algRe (algOfReal t) = t :=
  Subtype.ext (Complex.ofReal_re t.1)

@[simp] theorem algIm_algOfReal (t : RealAlg) : algIm (algOfReal t) = 0 :=
  Subtype.ext (Complex.ofReal_im t.1)

@[simp] theorem algRe_smul (t : RealAlg) (z : AlgPlane) : algRe (t • z) = t * algRe z := by
  apply Subtype.ext
  change ((t • z : AlgPlane) : ℂ).re = (t : ℝ) * (z : ℂ).re
  rw [algPlane_coe_smul]
  simp [Complex.mul_re]

@[simp] theorem algIm_smul (t : RealAlg) (z : AlgPlane) : algIm (t • z) = t * algIm z := by
  apply Subtype.ext
  change ((t • z : AlgPlane) : ℂ).im = (t : ℝ) * (z : ℂ).im
  rw [algPlane_coe_smul]
  simp [Complex.mul_im]

/-- The real and imaginary coordinates reconstruct the algebraic point exactly. -/
theorem algRe_add_algIm (z : AlgPlane) : algOfReal (algRe z) + algOfReal (algIm z) * algI = z :=
  Subtype.ext (Complex.re_add_im z.1)

/-- The field line through `a`, parametrized by all real algebraic scalars. -/
def algLine (a : AlgPlane) : RealAlg →+ AlgPlane where
  toFun t := t • a
  map_zero' := zero_smul RealAlg a
  map_add' s t := add_smul s t a

@[simp] theorem algLine_apply (a : AlgPlane) (t : RealAlg) : algLine a t = t • a := rfl

@[fun_prop] theorem continuous_algLine (a : AlgPlane) : Continuous (algLine a) :=
  continuous_algOfReal.mul continuous_const

/-- Dividing by the first vector tests whether the second vector lies on its field line. -/
theorem algIm_div_ne_zero_iff {a b : AlgPlane} (ha : a ≠ 0) :
    algIm (b / a) ≠ 0 ↔ b ∉ Submodule.span RealAlg {a} := by
  refine not_congr ?_
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h
    have h' := algRe_add_algIm (b / a)
    rw [h, map_zero, zero_mul, add_zero] at h'
    exact ⟨algRe (b / a), by rw [Algebra.smul_def, algebraMap_realAlg_algPlane, h', div_mul_cancel₀ _ ha]⟩
  · rintro ⟨t, rfl⟩
    rw [Algebra.smul_def, algebraMap_realAlg_algPlane, mul_div_cancel_right₀ _ ha, algIm_algOfReal]

/-- For two nonzero generators nonparallelism is precisely distinctness of the field lines. -/
theorem algIm_div_ne_zero_iff_span_ne {a b : AlgPlane} (ha : a ≠ 0) (hb : b ≠ 0) :
    algIm (b / a) ≠ 0 ↔ Submodule.span RealAlg {a} ≠ Submodule.span RealAlg {b} := by
  rw [algIm_div_ne_zero_iff ha]
  refine not_congr ?_
  rw [Submodule.mem_span_singleton, Submodule.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h => hb (by simp [h])
    exact ⟨Units.mk0 c hc, rfl⟩
  · rintro ⟨u, hu⟩
    exact ⟨u.val, hu⟩

/-- Coordinates of a point in the oriented pair `(a,b)`. These formulas are total; they
are inverse to the coordinate expansion when `a ≠ 0` and `algIm (b / a) ≠ 0`. -/
def algCoords (a b z : AlgPlane) : RealAlg × RealAlg :=
  let t := algIm (z / a) / algIm (b / a)
  (algRe (z / a) - t * algRe (b / a), t)

@[simp] theorem algCoords_zero (a b : AlgPlane) : algCoords a b 0 = (0, 0) := by
  simp [algCoords]

@[fun_prop] theorem continuous_algCoords (a b : AlgPlane) : Continuous (algCoords a b) := by
  have hr := continuous_algRe.comp (continuous_id.div_const a)
  have hi := (continuous_algIm.comp (continuous_id.div_const a)).div_const (algIm (b / a))
  exact (hr.sub (hi.mul continuous_const)).prodMk hi

/-- The continuous coordinates are exact over the real algebraic field. -/
theorem algCoords_spec {a b : AlgPlane} (ha : a ≠ 0) (hab : algIm (b / a) ≠ 0) (z : AlgPlane) :
    algLine a (algCoords a b z).1 + algLine b (algCoords a b z).2 = z := by
  let u := algRe (z / a)
  let r := algRe (b / a)
  let t := algIm (z / a) / algIm (b / a)
  have ht : t * algIm (b / a) = algIm (z / a) := div_mul_cancel₀ _ hab
  change algOfReal (u - t * r) * a + algOfReal t * b = z
  have h : algOfReal (u - t * r) + algOfReal t * (b / a) = z / a := calc
    _ = algOfReal (u - t * r) + algOfReal t * (algOfReal r + algOfReal (algIm (b / a)) * algI) :=
      congrArg (fun x => algOfReal (u - t * r) + algOfReal t * x) (algRe_add_algIm _).symm
    _ = algOfReal u + algOfReal (t * algIm (b / a)) * algI := by
      simp only [map_sub, map_mul]
      ring
    _ = _ := by rw [ht]; exact algRe_add_algIm _
  calc
    _ = (algOfReal (u - t * r) + algOfReal t * (b / a)) * a := by
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ ha]
    _ = _ := by rw [h, div_mul_cancel₀ _ ha]

/-- The nonnegative real square root remains real algebraic. -/
def realAlgSqrt (t : RealAlg) : RealAlg := ⟨√(t : ℝ), by
  by_cases ht : 0 ≤ (t : ℝ)
  · apply mem_algebraicClosure_iff'.mpr
    apply IsIntegral.of_pow (show 0 < (2 : ℕ) by decide)
    rw [Real.sq_sqrt ht]
    exact mem_algebraicClosure_iff'.mp (show (t : ℝ) ∈ algebraicClosure ℚ ℝ from t.property)
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ht)]
    exact zero_mem RealAlg⟩

@[simp] theorem coe_realAlgSqrt (t : RealAlg) : (realAlgSqrt t : ℝ) = √(t : ℝ) := rfl

theorem realAlgSqrt_sq {t : RealAlg} (ht : 0 ≤ (t : ℝ)) : realAlgSqrt t ^ 2 = t :=
  Subtype.ext (Real.sq_sqrt ht)

/-- Ordinary norm, with its value in the real algebraic field. -/
def algNorm (z : AlgPlane) : RealAlg := realAlgSqrt (algRe z * algRe z + algIm z * algIm z)

@[simp] theorem coe_algNorm (z : AlgPlane) : (algNorm z : ℝ) = ‖(z : ℂ)‖ := by
  simp [algNorm, Complex.norm_def, Complex.normSq_apply]

/-- The complex multiplier of an algebraic rotation, with algebraic codomain. -/
def algMultiplier : algebraicRotations →* AlgPlane where
  toFun u := ⟨(u.val : ℂ), (mem_algebraicRotations u.val).mp u.property⟩
  map_one' := Subtype.ext Circle.coe_one
  map_mul' u v := Subtype.ext (Circle.coe_mul u.val v.val)

@[simp] theorem coe_algMultiplier (u : algebraicRotations) :
    (algMultiplier u : ℂ) = (u.val : ℂ) := rfl

/-- An algebraic norm-one point defines an algebraic rotation. -/
def algRotationOfNormOne (z : AlgPlane) (hz : ‖(z : ℂ)‖ = 1) : algebraicRotations :=
  ⟨⟨z.1, mem_sphere_zero_iff_norm.mpr hz⟩, (mem_algebraicRotations _).mpr z.property⟩

@[simp] theorem algMultiplier_algRotationOfNormOne (z : AlgPlane) (hz : ‖(z : ℂ)‖ = 1) :
    algMultiplier (algRotationOfNormOne z hz) = z := rfl

/-- Origin rotations act additively on displacements, by their exact multiplier. -/
def algRotate (u : algebraicRotations) : AlgPlane ≃+ AlgPlane where
  toFun z := algMultiplier u * z
  invFun z := algMultiplier u⁻¹ * z
  left_inv z := by simp only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  right_inv z := by simp only [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  map_add' z w := mul_add _ z w

@[simp] theorem algRotate_apply (u : algebraicRotations) (z : AlgPlane) :
    algRotate u z = algMultiplier u * z := rfl

@[simp] theorem algRotate_symm_apply (u : algebraicRotations) (z : AlgPlane) :
    (algRotate u).symm z = algMultiplier u⁻¹ * z := rfl

@[fun_prop] theorem continuous_algRotate (u : algebraicRotations) : Continuous (algRotate u) :=
  continuous_const.mul continuous_id

@[fun_prop] theorem continuous_algRotate_symm (u : algebraicRotations) :
    Continuous (algRotate u).symm := continuous_const.mul continuous_id

@[simp] theorem algRotate_line (u : algebraicRotations) (a : AlgPlane) (t : RealAlg) :
    algRotate u (algLine a t) = algLine (algRotate u a) t := by
  simp only [algRotate_apply, algLine_apply, Algebra.smul_def]
  ac_rfl

/-- Algebraic rotations act transitively on the algebraic field lines. -/
theorem exists_algRotate_eq_smul {a b : AlgPlane} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u : algebraicRotations, ∃ c : RealAlg, c ≠ 0 ∧ algRotate u a = c • b := by
  let z := b / a
  have hz : z ≠ 0 := div_ne_zero hb ha
  have hz' : (z : ℂ) ≠ 0 := fun h => hz (Subtype.ext h)
  let r := algNorm z
  have hr : r ≠ 0 := by
    intro h
    have := congrArg (fun t : RealAlg => (t : ℝ)) h
    exact (norm_ne_zero_iff.mpr hz') (by simpa only [r, coe_algNorm, Subfield.coe_zero] using this)
  have hm : ‖(↑(z / algOfReal r) : ℂ)‖ = 1 := by
    change ‖(z : ℂ) / ((r : ℝ) : ℂ)‖ = 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, show (r : ℝ) = ‖(z : ℂ)‖ from coe_algNorm z,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz')]
  refine ⟨algRotationOfNormOne (z / algOfReal r) hm, r⁻¹, inv_ne_zero hr, ?_⟩
  rw [algRotate_apply, algMultiplier_algRotationOfNormOne, Algebra.smul_def, algebraMap_realAlg_algPlane,
    map_inv₀, div_eq_mul_inv, mul_comm z, mul_assoc, show z * a = b from div_mul_cancel₀ _ ha]

/-- An infinite family of nonparallel field lines, of ordinary slopes `0,1,2,...`. -/
def algSlope (n : ℕ) : AlgPlane := 1 + algOfReal (n : RealAlg) * algI

@[simp] theorem algRe_algSlope (n : ℕ) : algRe (algSlope n) = 1 := by
  apply Subtype.ext
  simp [algSlope, Complex.add_re, Complex.mul_re]

@[simp] theorem algIm_algSlope (n : ℕ) : algIm (algSlope n) = (n : RealAlg) := by
  apply Subtype.ext
  simp [algSlope, Complex.add_im, Complex.mul_im]

theorem algSlope_ne_zero (n : ℕ) : algSlope n ≠ 0 := by
  intro h
  simpa only [algRe_algSlope, algRe_zero, one_ne_zero] using congrArg algRe h

theorem algSlope_transverse {i j : ℕ} (hij : i ≠ j) :
    algIm (algSlope j / algSlope i) ≠ 0 := by
  rw [algIm_div_ne_zero_iff (algSlope_ne_zero i)]
  intro h
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
  have ht' : t = 1 := by
    have he := congrArg algRe ht
    change algRe (t • algSlope i) = algRe (algSlope j) at he
    rwa [algRe_smul, algRe_algSlope, mul_one, algRe_algSlope] at he
  have hcast : (i : RealAlg) = (j : RealAlg) := by simpa [ht'] using congrArg algIm ht
  exact hij (Nat.cast_inj.mp hcast)

/-- Embed the translation subgroup into the motion group. -/
def algTranslationHom : Multiplicative AlgPlane →* AlgFrames :=
  ((SemidirectProduct.inl : Multiplicative ℂ →* Frames).comp
    AlgPlane.val.toRingHom.toAddMonoidHom.toMultiplicative).codRestrict algebraicFrames fun z => by
      change (z.toAdd : ℂ) ∈ AlgPlane ∧ ((1 : Circle) : ℂ) ∈ AlgPlane
      exact ⟨z.toAdd.property, Circle.coe_one.symm ▸ one_mem AlgPlane⟩

/-- The frame given by translation by an algebraic displacement. -/
def algTranslate (z : AlgPlane) : AlgFrames := algTranslationHom (Multiplicative.ofAdd z)

@[simp] theorem algTranslate_zero : algTranslate 0 = 1 := algTranslationHom.map_one

@[simp] theorem algTranslate_add (z w : AlgPlane) :
    algTranslate (z + w) = algTranslate z * algTranslate w := algTranslationHom.map_mul _ _

/-- The frame given by rotation about the origin. -/
def algOriginRotation : algebraicRotations →* AlgFrames :=
  ((SemidirectProduct.inr : Circle →* Frames).comp algebraicRotations.subtype).codRestrict
    algebraicFrames fun u => ⟨zero_mem AlgPlane, (mem_algebraicRotations _).mp u.property⟩

@[simp] theorem algTranslate_val (a : AlgPlane) :
    (algTranslate a : Frames) = ⟨Multiplicative.ofAdd (a : ℂ), 1⟩ := rfl

@[simp] theorem algOriginRotation_val (u : algebraicRotations) :
    (algOriginRotation u : Frames) = ⟨Multiplicative.ofAdd 0, u.val⟩ := rfl

@[fun_prop] theorem continuous_algTranslate : Continuous algTranslate :=
  (frameCoords.symm.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _

@[fun_prop] theorem continuous_algOriginRotation : Continuous algOriginRotation :=
  (frameCoords.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _

/-- The exact covariance law in the algebraic motion group. -/
theorem algOriginRotation_mul_algTranslate (u : algebraicRotations) (a : AlgPlane) :
    algOriginRotation u * algTranslate a = algTranslate (algRotate u a) * algOriginRotation u := by
  apply Subtype.ext
  change SemidirectProduct.inr u.val * SemidirectProduct.inl (Multiplicative.ofAdd a.1) =
    SemidirectProduct.inl (Multiplicative.ofAdd ((u.val : ℂ) * a.1)) * SemidirectProduct.inr u.val
  have h := SemidirectProduct.inl_aut (φ := scaleAut Circle.coeHom) u.val (Multiplicative.ofAdd a.1)
  change SemidirectProduct.inl (Multiplicative.ofAdd ((u.val : ℂ) * a.1)) = _ at h
  rw [h, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

@[simp] theorem algTranslate_smul (a z : AlgPlane) : algTranslate a • z = a + z := by
  apply Subtype.ext
  change (a : ℂ) + ((1 : Circle) : ℂ) * (z : ℂ) = (a : ℂ) + (z : ℂ)
  rw [Circle.coe_one, one_mul]

@[simp] theorem algOriginRotation_smul (u : algebraicRotations) (z : AlgPlane) :
    algOriginRotation u • z = algRotate u z :=
  Subtype.ext (zero_add _)

end

end HN.Regularize
