import Submission.HN.Core
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# The square sign theorem

The two-dimensional intermediate value theorem is deduced from Mathlib's homotopy lifting
for `Circle.exp`. In particular, the proof does not take Brouwer's theorem or a separation
theorem for Jordan curves as an input.
-/

open Set Topology Function

namespace HN.Planar

/-- The coordinate square `[0,1] × [0,1]`. -/
def unitBox : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

abbrev Square := ↥unitBox

def leftSide : Set Square := {x | x.val.1 = 0}
def rightSide : Set Square := {x | x.val.1 = 1}
def bottomSide : Set Square := {x | x.val.2 = 0}
def topSide : Set Square := {x | x.val.2 = 1}

theorem isClosed_leftSide : IsClosed leftSide := isClosed_eq (by fun_prop) continuous_const
theorem isClosed_rightSide : IsClosed rightSide := isClosed_eq (by fun_prop) continuous_const
theorem isClosed_bottomSide : IsClosed bottomSide := isClosed_eq (by fun_prop) continuous_const
theorem isClosed_topSide : IsClosed topSide := isClosed_eq (by fun_prop) continuous_const

theorem disjoint_left_right : Disjoint leftSide rightSide :=
  disjoint_left.mpr fun x (hl : x.val.1 = 0) (hr : x.val.1 = 1) => zero_ne_one (hl.symm.trans hr)

theorem disjoint_bottom_top : Disjoint bottomSide topSide :=
  disjoint_left.mpr fun x (hb : x.val.2 = 0) (ht : x.val.2 = 1) => zero_ne_one (hb.symm.trans ht)

theorem isCompact_unitBox : IsCompact unitBox := isCompact_Icc.prod isCompact_Icc

theorem convex_unitBox : Convex ℝ unitBox := (convex_Icc 0 1).prod (convex_Icc 0 1)

instance : CompactSpace Square := isCompact_iff_compactSpace.mp isCompact_unitBox

/-- A convex subset of a real normed space is locally path connected in its subspace topology. -/
theorem locallyPathConnectedSpace_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) : LocallyPathConnectedSpace C := by
  apply LocallyPathConnectedSpace.of_bases (fun x : C => Metric.nhds_basis_ball (x := x))
  intro x r hr
  apply IsEmbedding.subtypeVal.isPathConnected_iff.mpr
  have heq : (Subtype.val : C → E) '' Metric.ball x r = C ∩ Metric.ball (x : E) r := by
    rw [← Subtype.image_preimage_coe]
    rfl
  rw [heq]
  exact (hC.inter (convex_ball _ _)).isPathConnected ⟨x, x.2, Metric.mem_ball_self hr⟩

instance : LocallyPathConnectedSpace Square := locallyPathConnectedSpace_convex convex_unitBox

/-- There is no continuous real-valued argument on the entire unit circle. The two lifts
of `Circle.exp` along the real line would agree, in conflict with its period `2π`. -/
theorem no_continuous_section_circle_exp (u : Circle → ℝ) (hu : Continuous u)
    (h : ∀ z, Circle.exp (u z) = z) : False := by
  have he : (Circle.exp : ℝ → Circle) ∘ (u ∘ Circle.exp) =
      (Circle.exp : ℝ → Circle) ∘ (fun t => t + u 1) := by
    funext t
    simp [Function.comp_apply, h, Circle.exp_add]
  have hu' := Circle.isCoveringMap_exp.eq_of_comp_eq (hu.comp Circle.exp.continuous)
    (continuous_id.add continuous_const) he 0 (by simp)
  have hperiod : Circle.exp (2 * Real.pi) = 1 := by
    rw [← zero_add (2 * Real.pi), Circle.periodic_exp, Circle.exp_zero]
  have h2 := congr_fun hu' (2 * Real.pi)
  change u (Circle.exp (2 * Real.pi)) = 2 * Real.pi + u 1 at h2
  rw [hperiod] at h2
  linarith [Real.pi_pos]

private noncomputable def normalize (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨(‖z‖⁻¹ : ℝ) • z, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

private noncomputable def normalizeMap {Y : Type*} [TopologicalSpace Y] (f : C(Y, ℂ))
    (h : ∀ x, f x ≠ 0) : C(Y, Circle) := by
  refine ⟨fun x => normalize (f x) (h x), ?_⟩
  exact ((f.continuous.norm.inv₀ fun x => norm_ne_zero_iff.mpr (h x)).smul
    f.continuous).subtype_mk _

private theorem lift_at_one {Y : Type*} [TopologicalSpace Y] (H : C(↥unitInterval × Y, Circle))
    (g : C(Y, ℝ)) (hg : ∀ x, H (0, x) = Circle.exp (g x)) :
    ∃ l : C(Y, ℝ), ∀ x, Circle.exp (l x) = H (1, x) := by
  let lift := Circle.isCoveringMap_exp.liftHomotopy H g hg
  refine ⟨⟨fun x => lift (1, x), lift.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => ?_⟩
  exact congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H g hg) (1, x)

private noncomputable def shrink (p : ↥unitInterval × Square) : Square :=
  ⟨(p.1 : ℝ) • (p.2 : ℝ × ℝ), by
    obtain ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩ := p.2.2
    have ht₀ := p.1.2.1
    have ht₁ := p.1.2.2
    exact ⟨⟨mul_nonneg ht₀ hx₀, mul_le_one₀ ht₁ hx₀ hx₁⟩,
      ⟨mul_nonneg ht₀ hy₀, mul_le_one₀ ht₁ hy₀ hy₁⟩⟩⟩

private theorem continuous_shrink : Continuous shrink :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

private def origin : Square := ⟨(0, 0), by simp [unitBox]⟩

private theorem shrink_zero (x : Square) : shrink (0, x) = origin := by
  apply Subtype.ext
  change (0 : ℝ) • (x : ℝ × ℝ) = (0, 0)
  rw [zero_smul]
  rfl

private theorem shrink_one (x : Square) : shrink (1, x) = x := by
  apply Subtype.ext
  change (1 : ℝ) • (x : ℝ × ℝ) = ↑x
  simp

private theorem exists_lift_square (g : C(Square, Circle)) :
    ∃ l : C(Square, ℝ), ∀ x, Circle.exp (l x) = g x := by
  let H : C(↥unitInterval × Square, Circle) := ⟨fun x => g (shrink x),
    g.continuous.comp continuous_shrink⟩
  obtain ⟨l, hl⟩ := lift_at_one H (ContinuousMap.const Square (g origin : ℂ).arg)
    (fun x => by change g (shrink (0, x)) = _; rw [shrink_zero]; exact (Circle.exp_arg _).symm)
  exact ⟨l, fun x => (hl x).trans (congrArg g (shrink_one x))⟩

private def clip (x : ℝ) : ℝ := min 1 (max 0 x)

private theorem continuous_clip : Continuous clip :=
  continuous_const.min (continuous_const.max continuous_id)

private theorem clip_mem (x : ℝ) : clip x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem clip_eq_zero {x : ℝ} (h : x ≤ 0) : clip x = 0 := by
  simp [clip, max_eq_left h]

private theorem clip_eq_one {x : ℝ} (h : 1 ≤ x) : clip x = 1 := by
  simp [clip, h.trans (le_max_right _ _)]

/-- Sample the square by clipping the coordinates of a translated unit circle. -/
private noncomputable def sample (z : Circle) : Square :=
  ⟨(clip ((z : ℂ).re + 1 / 2), clip ((z : ℂ).im + 1 / 2)), ⟨clip_mem _, clip_mem _⟩⟩

private theorem continuous_sample : Continuous sample := by
  apply Continuous.subtype_mk
  exact (continuous_clip.comp ((Complex.continuous_re.comp continuous_subtype_val).add
    continuous_const)).prodMk (continuous_clip.comp
      ((Complex.continuous_im.comp continuous_subtype_val).add continuous_const))

private theorem circle_extreme_coord (z : Circle) :
    ((z : ℂ).re ≤ -(1 / 2) ∨ 1 / 2 ≤ (z : ℂ).re) ∨
    ((z : ℂ).im ≤ -(1 / 2) ∨ 1 / 2 ≤ (z : ℂ).im) := by
  by_contra! h
  have hs := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hs
  nlinarith [mul_pos (sub_pos.mpr h.1.2) (show 0 < (1 / 2 : ℝ) + (z : ℂ).re by linarith [h.1.1]),
    mul_pos (sub_pos.mpr h.2.2) (show 0 < (1 / 2 : ℝ) + (z : ℂ).im by linarith [h.2.1])]

private theorem blend_pos (t : ↥unitInterval) (ht : 0 < (t : ℝ)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) : 0 < (1 - (t : ℝ)) * a + (t : ℝ) * b :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) ha) (mul_pos ht hb)

private theorem blend_neg (t : ↥unitInterval) (ht : 0 < (t : ℝ)) {a b : ℝ}
    (ha : a ≤ 0) (hb : b < 0) : (1 - (t : ℝ)) * a + (t : ℝ) * b < 0 :=
  add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.2.2) ha)
    (mul_neg_of_pos_of_neg ht hb)

/-- Poincaré–Miranda in dimension two: if the two coordinates of a continuous field have
opposite weak signs on their respective opposite sides of the square, it has a zero. -/
theorem square_intermediate_value {f g : Square → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hl : ∀ x : Square, x.val.1 = 0 → f x ≤ 0)
    (hr : ∀ x : Square, x.val.1 = 1 → 0 ≤ f x)
    (hb : ∀ x : Square, x.val.2 = 0 → g x ≤ 0)
    (ht : ∀ x : Square, x.val.2 = 1 → 0 ≤ g x) : ∃ x : Square, f x = 0 ∧ g x = 0 := by
  by_contra hnone
  let F : C(Square, ℂ) := ⟨fun x => Complex.equivRealProd.symm (f x, g x),
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)⟩
  have hre (x : Square) : (F x).re = f x := rfl
  have him (x : Square) : (F x).im = g x := rfl
  have hF (x : Square) : F x ≠ 0 := by
    intro hx
    exact hnone ⟨x, by simpa [hre] using congrArg Complex.re hx,
      by simpa [him] using congrArg Complex.im hx⟩
  -- The normalized field has an angle, by contracting the square to its origin.
  obtain ⟨u, hu⟩ := exists_lift_square (normalizeMap F hF)
  let B : C(↥unitInterval × Circle, ℂ) := ⟨fun p =>
    (1 - (p.1 : ℝ)) • F (sample p.2) + (p.1 : ℝ) • (p.2 : ℂ), by
      have hc : Continuous (fun p : ↥unitInterval × Circle => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub hc).smul
        (F.continuous.comp (continuous_sample.comp continuous_snd))).add
          (hc.smul (continuous_subtype_val.comp continuous_snd))⟩
  have hB : ∀ p, B p ≠ 0 := by
    rintro ⟨t, z⟩ he
    by_cases htz : (t : ℝ) = 0
    · apply hF (sample z)
      simpa [B, htz] using he
    have ht' := lt_of_le_of_ne t.2.1 (Ne.symm htz)
    have he₁ := congrArg Complex.re he
    have he₂ := congrArg Complex.im he
    simp only [B, ContinuousMap.coe_mk, Complex.add_re, Complex.smul_re, smul_eq_mul,
      hre, Complex.zero_re] at he₁
    simp only [B, ContinuousMap.coe_mk, Complex.add_im, Complex.smul_im, smul_eq_mul,
      him, Complex.zero_im] at he₂
    rcases circle_extreme_coord z with (h | h) | (h | h)
    · exact (blend_neg t ht' (hl _ (clip_eq_zero (by linarith))) (by linarith) :
        (1 - (t : ℝ)) * f (sample z) + (t : ℝ) * (z : ℂ).re < 0).ne he₁
    · exact (blend_pos t ht' (hr _ (clip_eq_one (by linarith))) (by linarith) :
        0 < (1 - (t : ℝ)) * f (sample z) + (t : ℝ) * (z : ℂ).re).ne he₁.symm
    · exact (blend_neg t ht' (hb _ (clip_eq_zero (by linarith))) (by linarith) :
        (1 - (t : ℝ)) * g (sample z) + (t : ℝ) * (z : ℂ).im < 0).ne he₂
    · exact (blend_pos t ht' (ht _ (clip_eq_one (by linarith))) (by linarith) :
        0 < (1 - (t : ℝ)) * g (sample z) + (t : ℝ) * (z : ℂ).im).ne he₂.symm
  have hB₀ (z : Circle) : B (0, z) = F (sample z) := by
    change (1 - ((0 : ↥unitInterval) : ℝ)) • F (sample z) +
      ((0 : ↥unitInterval) : ℝ) • (z : ℂ) = _
    simp
  have hB₁ (z : Circle) : B (1, z) = (z : ℂ) := by
    change (1 - ((1 : ↥unitInterval) : ℝ)) • F (sample z) +
      ((1 : ↥unitInterval) : ℝ) • (z : ℂ) = _
    simp
  -- The straight homotopy on clipped circle samples transports that angle to the identity.
  have hstart (z : Circle) : normalizeMap B hB (0, z) = Circle.exp (u (sample z)) := by
    rw [hu]
    apply Circle.ext
    change (‖B (0, z)‖⁻¹ : ℝ) • B (0, z) = (‖F (sample z)‖⁻¹ : ℝ) • F (sample z)
    rw [hB₀]
  obtain ⟨v, hv⟩ := lift_at_one (normalizeMap B hB) (u.comp ⟨sample, continuous_sample⟩) hstart
  apply no_continuous_section_circle_exp v v.continuous
  intro z
  rw [hv]
  apply Circle.ext
  change (‖B (1, z)‖⁻¹ : ℝ) • B (1, z) = (z : ℂ)
  rw [hB₁, Circle.norm_coe, inv_one, one_smul]

/-- A continuous self-map of the square that preserves all four sides is surjective. -/
theorem surjective_of_square_side_preserving {f : Square → Square} (hf : Continuous f)
    (hl : ∀ x : Square, x.val.1 = 0 → (f x).val.1 = 0)
    (hr : ∀ x : Square, x.val.1 = 1 → (f x).val.1 = 1)
    (hb : ∀ x : Square, x.val.2 = 0 → (f x).val.2 = 0)
    (ht : ∀ x : Square, x.val.2 = 1 → (f x).val.2 = 1) : Surjective f := by
  intro y
  obtain ⟨x, hx₁, hx₂⟩ := square_intermediate_value
    (f := fun x => (f x).val.1 - y.val.1) (g := fun x => (f x).val.2 - y.val.2)
    (by fun_prop) (by fun_prop) (fun x hx => by rw [hl x hx]; linarith [y.2.1.1])
    (fun x hx => by rw [hr x hx]; linarith [y.2.1.2])
    (fun x hx => by rw [hb x hx]; linarith [y.2.2.1])
    (fun x hx => by rw [ht x hx]; linarith [y.2.2.2])
  exact ⟨x, Subtype.ext (Prod.ext (sub_eq_zero.mp hx₁) (sub_eq_zero.mp hx₂))⟩

/-- Brouwer's fixed point theorem for the square. -/
theorem exists_fixedPoint_square {f : Square → Square} (hf : Continuous f) : ∃ x, f x = x := by
  obtain ⟨x, hx₁, hx₂⟩ := square_intermediate_value
    (f := fun x => x.val.1 - (f x).val.1) (g := fun x => x.val.2 - (f x).val.2)
    (by fun_prop) (by fun_prop) (fun x hx => by rw [hx]; linarith [(f x).2.1.1])
    (fun x hx => by rw [hx]; linarith [(f x).2.1.2])
    (fun x hx => by rw [hx]; linarith [(f x).2.2.1])
    (fun x hx => by rw [hx]; linarith [(f x).2.2.2])
  exact ⟨x, (Subtype.ext (Prod.ext (sub_eq_zero.mp hx₁) (sub_eq_zero.mp hx₂))).symm⟩

/-- A horizontal side (or slice) of the coordinate square is path connected. -/
theorem isPathConnected_horizontalSide {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    IsPathConnected {x : Square | x.val.2 = a} := by
  apply IsEmbedding.subtypeVal.isPathConnected_iff.mpr
  have heq : (Subtype.val : Square → ℝ × ℝ) '' {x : Square | x.val.2 = a} =
      Icc (0 : ℝ) 1 ×ˢ {a} := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2.1, hx⟩
    · rintro ⟨h₁, h₂⟩
      refine ⟨⟨p, h₁, ?_⟩, h₂, rfl⟩
      simpa only [mem_singleton_iff.mp h₂] using ha
  rw [heq]
  exact ((convex_Icc _ _).prod (convex_singleton _)).isPathConnected
    ⟨(0, a), left_mem_Icc.mpr zero_le_one, mem_singleton a⟩

end HN.Planar
