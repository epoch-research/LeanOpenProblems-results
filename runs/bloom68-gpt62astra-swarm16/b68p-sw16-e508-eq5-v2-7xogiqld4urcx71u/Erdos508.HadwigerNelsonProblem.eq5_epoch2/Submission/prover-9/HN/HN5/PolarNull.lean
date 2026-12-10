import Submission.HN.HN5.Reinsert
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Null exceptional pairs and polar sampling

There are two different null transfers. To require a condition on **every** ordered pair
over a.e. sum, take the *image* of the exceptional angular set under the smooth sum map.
To sample a.e. good sums, one instead needs their exceptional set to have null *preimage*
under the sampling map. `polarSample` supplies this for ordinary two-variable polar sampling
with nonzero radial scale. Angles throughout are real, not circle quotients.
-/

noncomputable section
open MeasureTheory Measure Set Filter
open scoped Real Topology ENNReal

namespace HN5.PolarNull
open HN5.Reinsert

/-- Sum of the ordered unit vectors with the given real angles. -/
def sumMap (p : ℝ × ℝ) : ℂ := cis p.1 + cis p.2

/-- The image of any null set of real angular pairs has planar outer measure zero.
No measurability of the set and no choice of an inverse branch are needed. -/
theorem volume_image_sumMap_eq_zero {s : Set (ℝ × ℝ)} (hs : volume s = 0) :
    volume (sumMap '' s) = 0 := by
  let g := fun p ↦ Complex.equivRealProdCLM (sumMap p)
  have hcos : Differentiable ℝ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.differentiable
  have hsum : Differentiable ℝ sumMap := by unfold sumMap cis; fun_prop
  have hg : Differentiable ℝ g := Complex.equivRealProdCLM.differentiable.comp hsum
  have hn := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg.differentiableOn hs
  apply measure_mono_null (t := Complex.measurableEquivRealProd ⁻¹' (g '' s))
  · rintro _ ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  · rwa [Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding]

/-- Simultaneous reverse-null transfer, including both orders and every real lift.
`Q` need not be periodic, symmetric or measurable. -/
theorem ae_all_decompositions {Q : ℝ → ℝ → Prop} (hQ : ∀ᵐ p : ℝ × ℝ, Q p.1 p.2) :
    ∀ᵐ z : ℂ, ∀ α β : ℝ, cis α + cis β = z → Q α β := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_image_sumMap_eq_zero (ae_iff.mp hQ))]
    with z hz
  intro α β hab
  by_contra hbad
  exact hz ⟨(α, β), hbad, hab⟩

/-- Direct planar a.e. statement for the principal ordered decomposition. -/
theorem ae_principal_branches {Q : ℝ → ℝ → Prop} (hQ : ∀ᵐ p : ℝ × ℝ, Q p.1 p.2) :
    ∀ᵐ z : ℂ, ‖z‖ ≤ 2 → Q (z.arg + opening z) (z.arg - opening z) := by
  filter_upwards [ae_all_decompositions hQ] with z hz
  intro h
  have hd := cis_U_add_cis_V_of_norm_le (y := z) (r := 0) (θ := 0) (by simpa [rotated] using h)
  exact hz _ _ (by simpa [U, V, rotated] using hd)

/-- At planar-a.e. `q`, every allowed parameterization centered at `x` can use the
chosen real lifts. The exceptional set is independent of `(y,r,θ)`. -/
theorem ae_reinsert (x : ℂ) {Q : ℝ → ℝ → Prop} (hQ : ∀ᵐ p : ℝ × ℝ, Q p.1 p.2) :
    ∀ᵐ q : ℂ, ∀ (y : ℂ) (r θ : ℝ), Small y r → x + y + (r : ℂ) * cis θ = q →
      Q (U y r θ) (V y r θ) := by
  filter_upwards [(measurePreserving_add_left volume (-x)).quasiMeasurePreserving.tendsto_ae
    (ae_all_decompositions hQ)] with q hq
  intro y r θ hs heq
  exact hq _ _ (by rw [hs.cis_U_add_cis_V θ, ← heq]; simp [← add_assoc])

/-- Finite angular windows, with no periodicity assumption on the predicate. -/
theorem ae_all_decompositions_on {Q : ℝ → ℝ → Prop} {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (hQ : ∀ᵐ p ∂volume.restrict s, Q p.1 p.2) :
    ∀ᵐ z : ℂ, ∀ α β : ℝ, (α, β) ∈ s → cis α + cis β = z → Q α β := by
  filter_upwards [ae_all_decompositions (Q := fun a b ↦ (a, b) ∈ s → Q a b) ((ae_restrict_iff' hs).mp hQ)] with z hz
  exact fun α β hab he ↦ hz α β he hab

/-- Chosen representative in a full turn `(a,a+2π]`. -/
def wrap (a t : ℝ) : ℝ := toIocMod Real.two_pi_pos a t

theorem wrap_mem (a t : ℝ) : wrap a t ∈ Ioc a (a + 2 * π) := toIocMod_mem_Ioc _ _ _

theorem periodic_wrap {X : Type*} {g : ℝ → X} (hg : Function.Periodic g (2 * π)) (a t : ℝ) :
    g (wrap a t) = g t := hg.sub_zsmul_eq _

/-- A joint a.e. assertion on two full-turn windows transfers to wrapped representatives
of every ordered decomposition at planar-a.e. `z`, even for nonperiodic `Q`. -/
theorem ae_all_wrapped (a b : ℝ) {Q : ℝ → ℝ → Prop}
    (hQ : ∀ᵐ p ∂(volume.restrict (Ioc a (a + 2 * π))).prod (volume.restrict (Ioc b (b + 2 * π))),
      Q p.1 p.2) :
    ∀ᵐ z : ℂ, ∀ α β : ℝ, cis α + cis β = z → Q (wrap a α) (wrap b β) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hQ
  filter_upwards [ae_all_decompositions_on (measurableSet_Ioc.prod measurableSet_Ioc) hQ] with z hz
  intro α β he
  exact hz _ _ ⟨wrap_mem _ _, wrap_mem _ _⟩ (by simpa only [periodic_wrap periodic_cis] using he)

/-- For separately periodic predicates no wrapping is needed in the conclusion.
For a predicate on the unit vectors use `Q := fun α β ↦ good (cis α) (cis β)`;
then both periodicity hypotheses follow from `periodic_cis`. -/
theorem ae_all_decompositions_of_turn (a b : ℝ) {Q : ℝ → ℝ → Prop}
    (h₁ : ∀ β, Function.Periodic (fun α ↦ Q α β) (2 * π))
    (h₂ : ∀ α, Function.Periodic (Q α) (2 * π))
    (hQ : ∀ᵐ p ∂(volume.restrict (Ioc a (a + 2 * π))).prod (volume.restrict (Ioc b (b + 2 * π))),
      Q p.1 p.2) :
    ∀ᵐ z : ℂ, ∀ α β : ℝ, cis α + cis β = z → Q α β := by
  filter_upwards [ae_all_wrapped a b hQ] with z hz
  intro α β he
  have h := hz α β he
  rwa [periodic_wrap (h₁ _) a α, periodic_wrap (h₂ _) b β] at h

/-- Compose a planar a.e. exclusion with any nonsingular sampler. No assumption is made
on the separate laws or measurability of `y`, `r`, `θ`, nor on the predicate. -/
theorem ae_branches_of_sampler {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {y : A → ℂ} {r θ : A → ℝ} {Q : ℝ → ℝ → Prop}
    (hgood : ∀ᵐ z : ℂ, ∀ α β : ℝ, cis α + cis β = z → Q α β)
    (hmap : QuasiMeasurePreserving (fun a ↦ y a + (r a : ℂ) * cis (θ a)) μ volume) :
    ∀ᵐ a ∂μ, Small (y a) (r a) → Q (U (y a) (r a) (θ a)) (V (y a) (r a) (θ a)) := by
  filter_upwards [hmap.tendsto_ae hgood] with a ha
  exact fun hs ↦ ha _ _ (hs.cis_U_add_cis_V (θ a))

section Palette

variable {A C : Type*} [MeasurableSpace A] {μ : Measure A}
    {y : A → ℂ} {r θ : A → ℝ} (x : ℂ) (c : ℂ → C) (P : ℝ → Set C)

private theorem palette_transfer
    (hgood : ∀ᵐ z : ℂ, ∀ α β : ℝ, cis α + cis β = z → c (x + z) ∉ P α)
    (hmap : QuasiMeasurePreserving (fun a ↦ y a + (r a : ℂ) * cis (θ a)) μ volume) :
    ∀ᵐ a ∂μ, Small (y a) (r a) →
      c (x + y a + (r a : ℂ) * cis (θ a)) ∉ P (U (y a) (r a) (θ a)) ∧
      c (x + y a + (r a : ℂ) * cis (θ a)) ∉ P (V (y a) (r a) (θ a)) := by
  filter_upwards [hmap.tendsto_ae hgood] with a ha
  intro hs
  have he := hs.cis_U_add_cis_V (θ a)
  simpa only [add_assoc] using And.intro (ha _ _ he) (ha _ _ ((add_comm _ _).trans he))

/-- Concrete exclusion for a palette at the **first** input angle: at a sampled point
both chosen decomposers' palettes are excluded. Apply the full-fiber assertion twice,
so no symmetry assumption on the original angular condition is required. -/
theorem ae_palette_exclusion
    (hQ : ∀ᵐ p : ℝ × ℝ, c (x + cis p.1 + cis p.2) ∉ P p.1)
    (hmap : QuasiMeasurePreserving (fun a ↦ y a + (r a : ℂ) * cis (θ a)) μ volume) :
    ∀ᵐ a ∂μ, Small (y a) (r a) →
      c (x + y a + (r a : ℂ) * cis (θ a)) ∉ P (U (y a) (r a) (θ a)) ∧
      c (x + y a + (r a : ℂ) * cis (θ a)) ∉ P (V (y a) (r a) (θ a)) := by
  apply palette_transfer x c P _ hmap
  filter_upwards [ae_all_decompositions (Q := fun α β ↦ c (x + cis α + cis β) ∉ P α) hQ] with z hz
  intro α β he
  simpa only [add_assoc, he] using hz α β he

/-- Full-turn version for palettes specified on `(a,a+2π]`. If `P` is periodic,
`periodic_wrap` rewrites both conclusions to the original unwrapped angles. -/
theorem ae_palette_exclusion_of_turn (a b : ℝ)
    (hQ : ∀ᵐ p ∂(volume.restrict (Ioc a (a + 2 * π))).prod (volume.restrict (Ioc b (b + 2 * π))),
      c (x + cis p.1 + cis p.2) ∉ P p.1)
    (hmap : QuasiMeasurePreserving (fun u ↦ y u + (r u : ℂ) * cis (θ u)) μ volume) :
    ∀ᵐ u ∂μ, Small (y u) (r u) →
      c (x + y u + (r u : ℂ) * cis (θ u)) ∉ P (wrap a (U (y u) (r u) (θ u))) ∧
      c (x + y u + (r u : ℂ) * cis (θ u)) ∉ P (wrap a (V (y u) (r u) (θ u))) := by
  apply palette_transfer x c (fun t ↦ P (wrap a t)) _ hmap
  filter_upwards [ae_all_wrapped a b (Q := fun α β ↦ c (x + cis α + cis β) ∉ P α) hQ] with z hz
  intro α β he
  simpa only [periodic_wrap periodic_cis, add_assoc, he] using hz α β he

end Palette

/-! ## The opposite direction: sampling points with planar-absolutely-continuous law -/

/-- Local Jacobian lower bounds suffice for nonsingularity, without global injectivity.
The argument is the local volume bound used for rotating arcs in `HNArcSumAC`. -/
private theorem nonsingular_of_ae_regular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → E} (hf : Measurable f)
    (hreg : ∀ᵐ x ∂μ, ∃ A : E →L[ℝ] E, HasStrictFDerivAt f A x ∧ A.det ≠ 0) :
    QuasiMeasurePreserving f μ μ := by
  refine ⟨hf, AbsolutelyContinuous.mk fun t ht₁ ht₀ ↦ ?_⟩
  rw [Measure.map_apply hf ht₁]
  let s := (f ⁻¹' t) ∩ {x | ∃ A : E →L[ℝ] E, HasStrictFDerivAt f A x ∧ A.det ≠ 0}
  apply measure_mono_null_ae (t := s)
  · filter_upwards [hreg] with x hx using fun hxt ↦ ⟨hxt, hx⟩
  refine measure_null_of_locally_null s fun x hx ↦ ?_
  obtain ⟨A, hD, hA⟩ := hx.2
  obtain ⟨m, hm, hmlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr hA))
  obtain ⟨δ, hδ, hpos⟩ :=
    ((mul_le_addHaar_image_of_lt_det μ A hmlt).and self_mem_nhdsWithin).exists
  obtain ⟨u, hu, hApprox⟩ := hD.approximates_deriv_on_nhds (Or.inr hpos)
  refine ⟨u ∩ s, inter_mem (mem_nhdsWithin_of_mem_nhds hu) self_mem_nhdsWithin, ?_⟩
  have him : μ (f '' (u ∩ s)) = 0 := measure_mono_null (image_subset_iff.mpr fun _ h ↦ h.2.1) ht₀
  have hle := hδ (u ∩ s) f (hApprox.mono_set inter_subset_left)
  rw [him, nonpos_iff_eq_zero, mul_eq_zero] at hle
  exact hle.resolve_left hm.ne'

/-- Ordinary polar coordinates with *unrestricted* real angle and radius.
The Jacobian determinant in real coordinates is the radius, nonzero a.e. -/
theorem quasiMeasurePreserving_polar :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * cis p.2) volume volume := by
  have hc : ContDiff ℝ 1 polarCoord.symm := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 * Real.cos p.2, p.1 * Real.sin p.2)); fun_prop
  have hr : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := quasiMeasurePreserving_fst.tendsto_ae (volume.ae_ne (0 : ℝ))
  have hp : QuasiMeasurePreserving polarCoord.symm volume volume := by
    apply nonsingular_of_ae_regular volume hc.continuous.measurable
    filter_upwards [hr] with p h
    exact ⟨_, hc.contDiffAt.hasStrictFDerivAt' (hasFDerivAt_polarCoord_symm p) one_ne_zero,
      by rwa [det_fderivPolarCoordSymm]⟩
  have he : Complex.measurableEquivRealProd.symm ∘ polarCoord.symm =
      fun p : ℝ × ℝ ↦ (p.1 : ℂ) * cis p.2 := by
    funext p
    simp only [Function.comp_apply, Complex.measurableEquivRealProd_symm_polarCoord_symm_apply,
      Complex.polarCoord_symm_apply, cis, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [← he]
  exact Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.comp hp

/-- Input order `(θ,s)`; `R` is the base radius and `ε` the radial scale. -/
def polarSample (y : ℂ) (R ε : ℝ) (p : ℝ × ℝ) : ℂ := y + ((R + ε * p.2 : ℝ) : ℂ) * cis p.1

/-- The law of a translated, radially rescaled polar sample is absolutely continuous
for any input law `ν ≪ volume`, e.g. restricted/weighted angle-radius windows. -/
theorem quasiMeasurePreserving_polarSample (y : ℂ) (R : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    {ν : Measure (ℝ × ℝ)} (hν : ν ≪ volume) : QuasiMeasurePreserving (polarSample y R ε) ν volume := by
  have hrad : QuasiMeasurePreserving (fun s : ℝ ↦ R + ε * s) volume volume :=
    (measurePreserving_add_left volume R).quasiMeasurePreserving.comp (quasiMeasurePreserving_smul volume hε)
  have hchange : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ (R + ε * p.2, p.1)) volume volume :=
    (QuasiMeasurePreserving.prodMap hrad (.id (volume : Measure ℝ))).comp measurePreserving_swap.quasiMeasurePreserving
  exact ((measurePreserving_add_left volume y).quasiMeasurePreserving.comp
    (quasiMeasurePreserving_polar.comp hchange)).mono_left hν

/-- Arbitrarily distributed (even singular) translations and base radii, independently
of the two continuous polar variables. The radial scale may depend on these additional
parameters and need only be nonzero a.e.; no positivity of `R + ε*s` is needed for AC. -/
theorem quasiMeasurePreserving_polarSample_prod {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {ν : Measure (ℝ × ℝ)} [SFinite ν] {y : A → ℂ} {R ε : A → ℝ}
    (hy : Measurable y) (hR : Measurable R) (hε : Measurable ε) (hne : ∀ᵐ a ∂μ, ε a ≠ 0)
    (hν : ν ≪ volume) :
    QuasiMeasurePreserving (fun z : A × (ℝ × ℝ) ↦ polarSample (y z.1) (R z.1) (ε z.1) z.2)
      (μ.prod ν) volume := by
  apply QuasiMeasurePreserving.prod_of_right
  · unfold polarSample cis; fun_prop
  · exact hne.mono fun a ha ↦ quasiMeasurePreserving_polarSample (y a) (R a) ha hν

/-- Reinsertion after a polar sample, allowing a singular outer parameter law.
For real-a.e. pair hypotheses take `hgood := ae_all_decompositions hQ`; for one
full turn use `ae_all_decompositions_of_turn` or the wrapped `ae_all_wrapped`. -/
theorem ae_polarSample_branches {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {ν : Measure (ℝ × ℝ)} [SFinite ν] {y : A → ℂ} {R ε : A → ℝ} {Q : ℝ → ℝ → Prop}
    (hgood : ∀ᵐ z : ℂ, ∀ α β : ℝ, cis α + cis β = z → Q α β)
    (hy : Measurable y) (hR : Measurable R) (hε : Measurable ε) (hne : ∀ᵐ a ∂μ, ε a ≠ 0)
    (hν : ν ≪ volume) : ∀ᵐ z ∂μ.prod ν,
      let r := R z.1 + ε z.1 * z.2.2
      Small (y z.1) r → Q (U (y z.1) r z.2.1) (V (y z.1) r z.2.1) :=
  ae_branches_of_sampler (A := A × (ℝ × ℝ)) (y := fun z ↦ y z.1) (r := fun z ↦ R z.1 + ε z.1 * z.2.2)
    (θ := fun z ↦ z.2.1) hgood (quasiMeasurePreserving_polarSample_prod hy hR hε hne hν)

end HN5.PolarNull
