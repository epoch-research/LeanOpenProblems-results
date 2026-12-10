import Mathlib

/-! # From separate almost-sure rectangle counts to weak limits of intercept clips

`ae_tendsto_clip` needs **separate** conull events for the measurable tag tests and
rational half-open intercept intervals. Its conclusion uses one common conull event for all real
endpoint clips. `ae_tendsto_rescaled_clip` accepts the counts of the original, unscaled process.
No measurable-measure-valued-process hypothesis and no positive-mass hypothesis are needed.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal NNReal CompactlySupported

namespace Erdos101.SlabWeak

/-- Finite-measure counterpart of the π-system probability-measure weak convergence criterion.
One must test total mass in addition to the π-system. The limit can be zero. -/
theorem tendsto_finite_of_piSystem
    {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] {L : Filter ι} [L.IsCountablyGenerated]
    {μ : ι → FiniteMeasure X} {ν : FiniteMeasure X} {S : Set (Set X)} (hπ : IsPiSystem S)
    (hm : ∀ s ∈ S, MeasurableSet s)
    (hb : ∀ G : Set X, IsOpen G → ∀ x ∈ G, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ G)
    (ht : Tendsto (fun i ↦ (μ i : Measure X).real univ) L (𝓝 ((ν : Measure X).real univ)))
    (h : ∀ s ∈ S, Tendsto (fun i ↦ (μ i : Measure X).real s) L (𝓝 ((ν : Measure X).real s))) :
    Tendsto μ L (𝓝 ν) := by
  have hmass : Tendsto (fun i ↦ (μ i).mass) L (𝓝 ν.mass) := NNReal.tendsto_coe.1 ht
  by_cases hn : ν = 0
  · subst ν
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hmass
  have : Nonempty X := by
    by_contra he
    have := not_nonempty_iff.mp he
    apply hn
    ext s
    simp [Set.eq_empty_of_isEmpty s]
  have hn' := ν.mass_nonzero_iff.2 hn
  apply FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass _ hmass
  apply hπ.tendsto_probabilityMeasure_of_tendsto_of_mem hm hb
  intro s hs
  rw [ν.normalize_eq_of_nonzero hn]
  have hc : Tendsto (fun i ↦ μ i s) L (𝓝 (ν s)) := NNReal.tendsto_coe.1 (h s hs)
  refine ((hmass.inv₀ hn').mul hc).congr' ?_
  filter_upwards [hmass.eventually_ne hn'] with i hi
  exact ((μ i).normalize_eq_of_nonzero ((μ i).mass_nonzero_iff.1 hi) s).symm

section Clips

variable {A : Type*}

section
variable [TopologicalSpace A] [MeasurableSpace A] [CompactSpace A]

/-- Half-open intercept clip, as a finite measure on the original tag/intercept space. -/
def clip (μ : Measure (A × ℝ)) [IsFiniteMeasureOnCompacts μ] (l u : ℝ) : FiniteMeasure (A × ℝ) :=
  ⟨μ.restrict (univ ×ˢ Ico l u), isFiniteMeasure_restrict.2 <| ne_of_lt <|
    (measure_mono <| prod_mono_right Ico_subset_Icc_self).trans_lt
      (isCompact_univ.prod isCompact_Icc).measure_lt_top⟩

@[simp] theorem coe_clip (μ : Measure (A × ℝ)) [IsFiniteMeasureOnCompacts μ] (l u : ℝ) :
    (clip μ l u : Measure (A × ℝ)) = μ.restrict (univ ×ˢ Ico l u) := rfl

/-- Product-target form with the Lebesgue factor clipped before taking the product. -/
theorem coe_clip_prod (ν : Measure A) [IsFiniteMeasure ν] (l u : ℝ) :
    (clip (ν.prod volume) l u : Measure (A × ℝ)) = ν.prod (volume.restrict (Ico l u)) := by
  rw [coe_clip, ← Measure.prod_restrict, Measure.restrict_univ]

end

/-- Finite tag-basis intersections, including the whole tag space at `F = ∅`. -/
def tagCell (B : ℕ → Set A) (F : Finset ℕ) : Set A := ⋂ j ∈ F, B j

private theorem tagCell_union (B : ℕ → Set A) (F H : Finset ℕ) :
    tagCell B (F ∪ H) = tagCell B F ∩ tagCell B H := by
  simp only [tagCell, ← Finset.mem_coe, Finset.coe_union, biInter_union]

private theorem isOpen_tagCell [TopologicalSpace A] {B : ℕ → Set A} (hB : IsTopologicalBasis (range B))
    (F : Finset ℕ) : IsOpen (tagCell B F) :=
  isOpen_biInter_finset fun j _ ↦ hB.isOpen ⟨j, rfl⟩

private def basisRectangles (B : ℕ → Set A) : Set (Set (A × ℝ)) :=
  {s | ∃ (F : Finset ℕ) (a b : ℚ), s = tagCell B F ×ˢ Ico (a : ℝ) b}

private theorem rect_pi (B : ℕ → Set A) : IsPiSystem (basisRectangles B) := by
  rintro _ ⟨F, a, b, rfl⟩ _ ⟨H, c, d, rfl⟩ _
  exact ⟨F ∪ H, max a c, min b d,
    by rw [tagCell_union, prod_inter_prod, Ico_inter_Ico, Rat.cast_max, Rat.cast_min]⟩

private theorem rect_basis [TopologicalSpace A] {B : ℕ → Set A} (hB : IsTopologicalBasis (range B))
    (G : Set (A × ℝ)) (hG : IsOpen G) (p : A × ℝ) (hp : p ∈ G) :
    ∃ s ∈ basisRectangles B, s ∈ 𝓝 p ∧ s ⊆ G := by
  obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := isOpen_prod_iff.1 hG p.1 p.2 hp
  obtain ⟨_, ⟨j, rfl⟩, hBj, hsub⟩ := hB.exists_subset_of_mem_open hx hU
  obtain ⟨l, u, ⟨hl, hu⟩, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds hy)
  obtain ⟨a, hla, ha⟩ := exists_rat_btwn hl
  obtain ⟨b, hb, hbu⟩ := exists_rat_btwn hu
  refine ⟨B j ×ˢ Ico (a : ℝ) b, ⟨{j}, a, b, by simp [tagCell]⟩,
    prod_mem_nhds ((hB.isOpen ⟨j, rfl⟩).mem_nhds hBj) (Ico_mem_nhds ha hb), ?_⟩
  exact (prod_mono hsub fun y hy ↦ hI ⟨hla.trans_le hy.1, hy.2.trans hbu⟩).trans hUV

variable [TopologicalSpace A] [MeasurableSpace A] [CompactSpace A]

/-- Extend rational rectangle counts to arbitrary real half-open intervals for a fixed tag set.
In particular this is a *pathwise* operation; it takes no uncountable intersection of events. -/
theorem tendsto_rect_of_rat {ι : Type*} {L : Filter ι}
    (M : ι → Measure (A × ℝ)) [∀ i, IsFiniteMeasureOnCompacts (M i)]
    (ν : Measure A) [IsFiniteMeasure ν] (U : Set A)
    (h : ∀ a b : ℚ, Tendsto (fun i ↦ (M i).real (U ×ˢ Ico (a : ℝ) b)) L
      (𝓝 ((ν.prod volume).real (U ×ˢ Ico (a : ℝ) b)))) (l u : ℝ) :
    Tendsto (fun i ↦ (M i).real (U ×ˢ Ico l u)) L (𝓝 ((ν.prod volume).real (U ×ˢ Ico l u))) := by
  have hlit (a b : ℕ → ℚ) (ha : Tendsto (fun k ↦ (a k : ℝ)) atTop (𝓝 l))
      (hb : Tendsto (fun k ↦ (b k : ℝ)) atTop (𝓝 u)) :
      Tendsto (fun k ↦ (ν.prod volume).real (U ×ˢ Ico (a k : ℝ) (b k))) atTop
        (𝓝 ((ν.prod volume).real (U ×ˢ Ico l u))) := by
    simpa only [measureReal_prod_prod, Real.volume_real_Ico] using
      ((hb.sub ha).max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul (ν.real U)
  have mono (i : ι) {a b c d : ℝ} (ha : c ≤ a) (hb : b ≤ d) :
      (M i).real (U ×ˢ Ico a b) ≤ (M i).real (U ×ˢ Ico c d) :=
    measureReal_mono (prod_mono_right (Ico_subset_Ico ha hb)) <| ne_of_lt <|
      (measure_mono (Set.prod_mono (subset_univ U) Ico_subset_Icc_self)).trans_lt
        (isCompact_univ.prod isCompact_Icc).measure_lt_top
  apply tendsto_order.2
  constructor
  · intro r hr
    obtain ⟨a, _, ha, hla⟩ := Real.exists_seq_rat_strictAnti_tendsto l
    obtain ⟨b, _, hb, hub⟩ := Real.exists_seq_rat_strictMono_tendsto u
    obtain ⟨k, hk⟩ := ((hlit a b hla hub).eventually_const_lt hr).exists
    exact ((h (a k) (b k)).eventually_const_lt hk).mono fun i hi ↦
      hi.trans_le (mono i (ha k).le (hb k).le)
  · intro r hr
    obtain ⟨a, _, ha, hla⟩ := Real.exists_seq_rat_strictMono_tendsto l
    obtain ⟨b, _, hb, hub⟩ := Real.exists_seq_rat_strictAnti_tendsto u
    obtain ⟨k, hk⟩ := ((hlit a b hla hub).eventually_lt_const hr).exists
    exact ((h (a k) (b k)).eventually_lt_const hk).mono fun i hi ↦
      (mono i (ha k).le (hb k).le).trans_lt hi

variable [SecondCountableTopology A] [OpensMeasurableSpace A]

private theorem tendsto_clip_inter {B : ℕ → Set A} (hB : IsTopologicalBasis (range B))
    {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    (M : ι → Measure (A × ℝ)) [∀ i, IsFiniteMeasureOnCompacts (M i)]
    (N : Measure (A × ℝ)) [IsFiniteMeasureOnCompacts N] (l u : ℝ)
    (ht : Tendsto (fun i ↦ (M i).real (univ ×ˢ Ico l u)) L (𝓝 (N.real (univ ×ˢ Ico l u))))
    (h : ∀ (F : Finset ℕ) (a b : ℚ),
      Tendsto (fun i ↦ (M i).real (tagCell B F ×ˢ Ico (max (a : ℝ) l) (min (b : ℝ) u))) L
        (𝓝 (N.real (tagCell B F ×ˢ Ico (max (a : ℝ) l) (min (b : ℝ) u))))) :
    Tendsto (fun i ↦ clip (M i) l u) L (𝓝 (clip N l u)) := by
  apply tendsto_finite_of_piSystem (rect_pi B) _ (rect_basis hB)
  · simpa only [coe_clip, measureReal_restrict_apply_univ] using ht
  · rintro _ ⟨F, a, b, rfl⟩
    have hw : MeasurableSet ((univ : Set A) ×ˢ Ico l u) :=
      MeasurableSet.univ.prod measurableSet_Ico
    simpa only [coe_clip, measureReal_restrict_apply' hw, prod_inter_prod, inter_univ,
      Ico_inter_Ico] using h F a b
  · rintro _ ⟨F, a, b, rfl⟩
    exact (isOpen_tagCell hB F).measurableSet.prod measurableSet_Ico

/-- Pathwise countable criterion. Both the approximants and target need only be finite on
compacts; this form does not presume a product target. -/
theorem tendsto_clip_of_basis {B : ℕ → Set A} (hB : IsTopologicalBasis (range B))
    {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    (M : ι → Measure (A × ℝ)) [∀ i, IsFiniteMeasureOnCompacts (M i)]
    (N : Measure (A × ℝ)) [IsFiniteMeasureOnCompacts N]
    (h : ∀ (F : Finset ℕ) (a b : ℚ),
      Tendsto (fun i ↦ (M i).real (tagCell B F ×ˢ Ico (a : ℝ) b)) L
        (𝓝 (N.real (tagCell B F ×ˢ Ico (a : ℝ) b)))) (l u : ℚ) :
    Tendsto (fun i ↦ clip (M i) l u) L (𝓝 (clip N l u)) := by
  apply tendsto_clip_inter hB
  · simpa [tagCell] using h ∅ l u
  · intro F a b
    simpa only [Rat.cast_max, Rat.cast_min] using h F (max a l) (min b u)

/-- Separate a.e. limits of rectangle counts suffice to get finite weak convergence,
simultaneously for **all real endpoint** intercept clips. Works also for `ν = 0`, empty tags,
and empty/reversed clips. The hypothesis is only needed for intervals of positive length. -/
theorem ae_tendsto_clip {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : ℕ → Ω → Measure (A × ℝ)) [∀ n ω, IsFiniteMeasureOnCompacts (M n ω)]
    (ν : Measure A) [IsFiniteMeasure ν]
    (h : ∀ (U : Set A), MeasurableSet U → ∀ a b : ℚ, a < b →
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (M n ω).real (U ×ˢ Ico (a : ℝ) b)) atTop
        (𝓝 (ν.real U * ((b : ℝ) - a)))) :
    ∀ᵐ ω ∂P, ∀ l u : ℝ, Tendsto (fun n ↦ clip (M n ω) l u) atTop
      (𝓝 (clip (ν.prod volume) l u)) := by
  obtain ⟨B, hB⟩ := exists_seq_basis A
  have hc : ∀ᵐ ω ∂P, ∀ (F : Finset ℕ) (a b : ℚ),
      Tendsto (fun n ↦ (M n ω).real (tagCell B F ×ˢ Ico (a : ℝ) b)) atTop
        (𝓝 ((ν.prod volume).real (tagCell B F ×ˢ Ico (a : ℝ) b))) := by
    simp only [ae_all_iff]
    intro F a b
    by_cases hab : a < b
    · simpa only [measureReal_prod_prod, Real.volume_real_Ico_of_le (Rat.cast_le.2 hab.le)] using
        h _ (isOpen_tagCell hB F).measurableSet a b hab
    · simp [Ico_eq_empty_of_le (Rat.cast_le.2 (le_of_not_gt hab) : (b : ℝ) ≤ a)]
  filter_upwards [hc] with ω hω
  intro l u
  have hreal (F : Finset ℕ) := tendsto_rect_of_rat (fun n ↦ M n ω) ν _ (hω F)
  apply tendsto_clip_inter hB
  · simpa [tagCell] using hreal ∅ l u
  · exact fun F _ _ ↦ hreal F _ _

omit [SecondCountableTopology A] in
/-- Unrestricted integrals of every compactly supported continuous test converge on the event of
weak convergence of the rational clips. -/
theorem tendsto_integral_compact_of_clip {ι : Type*} {L : Filter ι}
    (M : ι → Measure (A × ℝ)) [∀ i, IsFiniteMeasureOnCompacts (M i)]
    (N : Measure (A × ℝ)) [IsFiniteMeasureOnCompacts N]
    (h : ∀ l u : ℚ, Tendsto (fun i ↦ clip (M i) l u) L (𝓝 (clip N l u)))
    (f : C_c(A × ℝ, ℝ)) :
    Tendsto (fun i ↦ ∫ p, f p ∂(M i)) L (𝓝 (∫ p, f p ∂N)) := by
  have hc := f.hasCompactSupport.image (continuous_snd : Continuous (Prod.snd : A × ℝ → ℝ))
  obtain ⟨l, hl⟩ := hc.bddBelow
  obtain ⟨u, hu⟩ := hc.bddAbove
  obtain ⟨a, ha⟩ := exists_rat_lt l
  obtain ⟨b, hb⟩ := exists_rat_gt u
  have hz : ∀ p : A × ℝ, p ∉ univ ×ˢ Ico (a : ℝ) b → f p = 0 := by
    intro p hp
    by_contra hn
    have hp' := mem_image_of_mem Prod.snd (subset_tsupport f hn)
    exact hp ⟨mem_univ _, ha.le.trans (hl hp'), (hu hp').trans_lt hb⟩
  simpa only [coe_clip, CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz] using
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 (h a b) f.toBoundedContinuousFunction)

end Clips

section Rescaling

variable {A : Type*} [MeasurableSpace A]
/-- `n⁻¹` times the pushforward by `(tag,b) ↦ (tag,b/n)`; at `n=0` it is the zero measure. -/
def rescale (η : Measure (A × ℝ)) (n : ℕ) : Measure (A × ℝ) :=
  (n : ℝ≥0)⁻¹ • η.map (fun p ↦ (p.1, p.2 / (n : ℝ)))

/-- Exact real count on a scaled rectangle (also for the artificial initial value `n = 0`). -/
theorem rescale_real_rect (η : Measure (A × ℝ)) (n : ℕ) {U : Set A} (hU : MeasurableSet U)
    (a b : ℝ) : (rescale η n).real (U ×ˢ Ico a b) = η.real (U ×ˢ Ico (a * n) (b * n)) / n := by
  by_cases hn : n = 0
  · simp [rescale, hn]
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpre : (fun p : A × ℝ ↦ (p.1, p.2 / (n : ℝ))) ⁻¹' (U ×ˢ Ico a b) =
      U ×ˢ Ico (a * n) (b * n) := by ext x; simp [le_div_iff₀ hpos, div_lt_iff₀ hpos]
  have hm : Measurable (fun p : A × ℝ ↦ (p.1, p.2 / (n : ℝ))) := by fun_prop
  rw [rescale, measureReal_nnreal_smul_apply, NNReal.coe_inv, NNReal.coe_natCast, measureReal_def,
    Measure.map_apply hm (hU.prod measurableSet_Ico), hpre, measureReal_def, div_eq_inv_mul]

variable [TopologicalSpace A] [SecondCountableTopology A] [BorelSpace A]
instance isFiniteMeasureOnCompacts_rescale (η : Measure (A × ℝ)) [IsFiniteMeasureOnCompacts η]
    (n : ℕ) : IsFiniteMeasureOnCompacts (rescale η n) := by
  by_cases hn : n = 0
  · simp [rescale, hn]; infer_instance
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  let e := (Homeomorph.refl A).prodCongr (Homeomorph.mulRight₀ (n : ℝ)⁻¹ (inv_ne_zero hn'))
  have : IsFiniteMeasureOnCompacts (η.map e) := Measure.IsFiniteMeasureOnCompacts.map η e
  have he : (e : A × ℝ → A × ℝ) = (fun p ↦ (p.1, p.2 / (n : ℝ))) := by
    funext ⟨x, y⟩; simp [e, div_eq_mul_inv]
  simpa only [rescale, ← he] using
    (inferInstance : IsFiniteMeasureOnCompacts ((n : ℝ≥0)⁻¹ • η.map e))

variable [CompactSpace A]
/-- Direct version for the unscaled line process with the per-test normalized count hypothesis. -/
theorem ae_tendsto_rescaled_clip {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (η : Ω → Measure (A × ℝ)) [∀ ω, IsFiniteMeasureOnCompacts (η ω)]
    (ν : Measure A) [IsFiniteMeasure ν]
    (h : ∀ (U : Set A), MeasurableSet U → ∀ a b : ℚ, a < b →
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (η ω).real (U ×ˢ Ico (a * (n : ℝ)) (b * (n : ℝ))) / n)
        atTop (𝓝 (ν.real U * ((b : ℝ) - a)))) :
    ∀ᵐ ω ∂P, ∀ l u : ℝ, Tendsto (fun n ↦ clip (rescale (η ω) n) l u) atTop
      (𝓝 (clip (ν.prod volume) l u)) := by
  apply ae_tendsto_clip P (fun n ω ↦ rescale (η ω) n) ν
  intro U hU a b hab
  simpa only [rescale_real_rect _ _ hU] using h U hU a b hab
end Rescaling

end Erdos101.SlabWeak
