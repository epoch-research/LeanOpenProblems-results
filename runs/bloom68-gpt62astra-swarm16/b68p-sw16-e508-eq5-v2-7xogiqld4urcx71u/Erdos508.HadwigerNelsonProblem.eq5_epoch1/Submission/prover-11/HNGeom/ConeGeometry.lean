import Mathlib

/-! Local uniqueness on fibers of a projection when a translated neighborhood is
covered by the closures of two open sets avoiding unit distance. -/
namespace HNCones

open Set Filter
open scoped Topology

/-- No two points of this color are a unit distance apart. -/
def UnitFree (A : Set ℂ) : Prop :=
  ∀ ⦃p q : ℂ⦄, p ∈ A → q ∈ A → ‖p - q‖ ≠ 1

/-- One endpoint of a forbidden unit edge can be taken in the closure. -/
theorem UnitFree.norm_sub_ne_one_of_mem_closure {A : Set ℂ} (h : UnitFree A)
    (hA : IsOpen A) {w a : ℂ} (hw : w ∈ closure A) (ha : a ∈ A) : ‖w - a‖ ≠ 1 := by
  intro he
  let V := (fun z : ℂ => z - (w - a)) ⁻¹' A
  have hV : IsOpen V := hA.preimage (by fun_prop)
  have hwV : w ∈ V := by simpa [V] using ha
  obtain ⟨z, hzV, hzA⟩ := mem_closure_iff.mp hw V hV hwV
  exact h hzA (show z - (w - a) ∈ A from hzV) (by simpa using he)

noncomputable section

-- In coordinates divided by u, the chord has endpoints midpoint ± d.
-- When d.im ≠ 0, (1, -slope d) is a continuous choice of normal whose
-- real component is positive. Scale it to make both edges have length one.
private def slope (d : ℂ) : ℝ := d.re / d.im

private def reach (d : ℂ) : ℝ :=
  Real.sqrt ((1 - Complex.normSq d) / (1 + (slope d) ^ 2))

private def offset (d : ℂ) : ℂ := ⟨reach d, -slope d * reach d⟩

private lemma offset_edges {d : ℂ} (hi : d.im ≠ 0) (hd : Complex.normSq d < 1) :
    ‖offset d + d‖ = 1 ∧ ‖offset d - d‖ = 1 := by
  have ht : slope d * d.im = d.re := div_mul_cancel₀ _ hi
  have hpos : 0 < 1 + (slope d) ^ 2 := by positivity
  have hs : reach d ^ 2 * (1 + (slope d) ^ 2) = 1 - Complex.normSq d := by
    rw [reach, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hd.le) hpos.le), div_mul_cancel₀ _ hpos.ne']
  rw [Complex.normSq_apply, ← ht] at hs
  suffices h : Complex.normSq (offset d + d) = 1 ∧ Complex.normSq (offset d - d) = 1 by
    simp [Complex.norm_def, h.1, h.2]
  constructor <;>
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, offset, ← ht] <;> nlinarith only [hs]

private lemma offset_continuousAt {d : ℂ} (hi : d.im ≠ 0) : ContinuousAt offset d := by
  have ht : ContinuousAt slope d :=
    Complex.continuous_re.continuousAt.div Complex.continuous_im.continuousAt hi
  have hs : ContinuousAt reach d := by
    unfold reach
    fun_prop (disch := positivity)
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (hs.prodMk (ht.neg.mul hs))

private def halfChord (u : ℂ) (z : ℂ × ℂ) : ℂ := (z.2 / u - z.1 / u) / 2

private lemma halfChord_continuous (u : ℂ) : Continuous (halfChord u) := by
  unfold halfChord
  fun_prop

private def center (u : ℂ) (off : ℂ → ℂ) (z : ℂ × ℂ) : ℂ :=
  z.1 + (off (halfChord u z) + halfChord u z) * u

private lemma center_edges {u : ℂ} (hu : ‖u‖ = 1) {z : ℂ × ℂ}
    (hi : (halfChord u z).im ≠ 0) (hd : Complex.normSq (halfChord u z) < 1) :
    ‖center u offset z - z.1‖ = 1 ∧ ‖center u offset z - z.2‖ = 1 := by
  obtain ⟨hp, hq⟩ := offset_edges hi hd
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (ne_zero_of_eq_one hu)
  have hchord : 2 * halfChord u z * u = z.2 - z.1 := by
    unfold halfChord
    field_simp
  constructor
  · simpa [center, norm_mul, hu] using hp
  · calc
      ‖center u offset z - z.2‖ = ‖(offset (halfChord u z) - halfChord u z) * u‖ := by
        congr 1
        unfold center
        linear_combination hchord
      _ = 1 := by rw [norm_mul, hq, hu, one_mul]

/-- The continuous branch of chord centers cannot put a common unit neighbor
inside `U`, even if the two input points are only in the closures. -/
private lemma center_not_mem {A B U : Set ℂ} {u p q : ℂ} (hu : ‖u‖ = 1)
    (hA : IsOpen A) (hB : IsOpen B) (hAf : UnitFree A) (hBf : UnitFree B)
    (hU : IsOpen U) (hcover : U ⊆ closure A ∪ closure B)
    (hp : p ∈ closure A) (hq : q ∈ closure B)
    (hi : (halfChord u (p, q)).im ≠ 0) (hd : Complex.normSq (halfChord u (p, q)) < 1) :
    center u offset (p, q) ∉ U := by
  intro hw
  have hc := (halfChord_continuous u).continuousAt (x := (p, q))
  have hf : ContinuousAt (center u offset) (p, q) := by
    unfold center
    exact continuous_fst.continuousAt.add ((((offset_continuousAt hi).comp hc).add hc).mul continuousAt_const)
  have hi' := (Complex.continuous_im.continuousAt.comp hc).eventually_ne hi
  have hd' := (Complex.continuous_normSq.continuousAt.comp hc).eventually_lt continuousAt_const hd
  have hw' : ∀ᶠ z in 𝓝 (p, q), center u offset z ∈ U := hf (hU.mem_nhds hw)
  have hpq : (p, q) ∈ closure (A ×ˢ B) := by rw [closure_prod_eq]; exact ⟨hp, hq⟩
  obtain ⟨z, ⟨hzU, hzi, hzd⟩, hzA, hzB⟩ := mem_closure_iff_nhds.mp hpq _ (hw'.and (hi'.and hd'))
  obtain ⟨hezA, hezB⟩ := center_edges hu hzi hzd
  rcases hcover hzU with ha | hb
  · exact hAf.norm_sub_ne_one_of_mem_closure hA ha hzA hezA
  · exact hBf.norm_sub_ne_one_of_mem_closure hB hb hzB hezB

-- For a vertical chord the normal is horizontal. Unlike `offset`, this
-- simpler formula is continuous even at the zero chord (where it equals 1).
private def axialOffset (d : ℂ) : ℂ := (Real.sqrt (1 - Complex.normSq d) : ℝ)

private lemma offset_eq_axialOffset {d : ℂ} (h : d.re = 0) : offset d = axialOffset d := by
  apply Complex.ext <;> simp [offset, reach, slope, axialOffset, h]

/-- Near `x`, points in opposite color closures with the same real coordinate
in the frame divided by `u` coincide. No disjointness between `A` and `B` is assumed. -/
theorem exists_open_unique_projection {A B U : Set ℂ} {x u : ℂ}
    (hA : IsOpen A) (hB : IsOpen B) (hAf : UnitFree A) (hBf : UnitFree B)
    (hu : ‖u‖ = 1) (hU : IsOpen U) (hxu : x + u ∈ U) (hcover : U ⊆ closure A ∪ closure B) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ x ∈ Ω ∧
      ∀ ⦃p q : ℂ⦄, p ∈ closure A ∩ Ω → q ∈ closure B ∩ Ω → (p / u).re = (q / u).re → p = q := by
  have hc := halfChord_continuous u
  have hf : Continuous (center u axialOffset) := by unfold center axialOffset; fun_prop
  let V : Set (ℂ × ℂ) := {z | center u axialOffset z ∈ U ∧ Complex.normSq (halfChord u z) < 1}
  have hV : IsOpen V := (hU.preimage hf).inter (isOpen_lt (Complex.continuous_normSq.comp hc) continuous_const)
  have hdiag : (x, x) ∈ V := by simpa [V, center, halfChord, axialOffset] using hxu
  obtain ⟨P, Q, hP, hxP, hQ, hxQ, hPQ⟩ := mem_nhds_prod_iff'.mp (hV.mem_nhds hdiag)
  refine ⟨P ∩ Q, hP.inter hQ, ⟨hxP, hxQ⟩, ?_⟩
  intro p q hp hq he
  by_contra hne
  obtain ⟨hw, hd⟩ := hPQ (show (p, q) ∈ P ×ˢ Q from ⟨hp.2.1, hq.2.2⟩)
  have hr : (halfChord u (p, q)).re = 0 := by simp [halfChord, he]
  have hi : (halfChord u (p, q)).im ≠ 0 := by
    intro hi₀
    have hz : halfChord u (p, q) = 0 := Complex.ext hr hi₀
    have heq : q / u = p / u := by simpa [halfChord, sub_eq_zero] using hz
    exact hne ((div_left_inj' (norm_ne_zero_iff.mp (ne_zero_of_eq_one hu))).mp heq).symm
  apply center_not_mem hu hA hB hAf hBf hU hcover hp.1 hq.1 hi hd
  simpa only [center, offset_eq_axialOffset hr] using hw

/-- Coordinates along and perpendicular to a nonzero complex direction. -/
def divCoordinates (u : ℂ) (hu : u ≠ 0) : ℂ ≃ₜ ℝ × ℝ :=
  (Homeomorph.mulRight₀ u hu).symm.trans Complex.equivRealProdCLM.toHomeomorph

@[simp] theorem divCoordinates_apply (u : ℂ) (hu : u ≠ 0) (p : ℂ) :
    divCoordinates u hu p = ((p / u).re, (p / u).im) := rfl

@[simp] theorem divCoordinates_symm_apply (u : ℂ) (hu : u ≠ 0) (y : ℝ × ℝ) :
    (divCoordinates u hu).symm y = (⟨y.1, y.2⟩ : ℂ) * u := rfl

end
end HNCones
