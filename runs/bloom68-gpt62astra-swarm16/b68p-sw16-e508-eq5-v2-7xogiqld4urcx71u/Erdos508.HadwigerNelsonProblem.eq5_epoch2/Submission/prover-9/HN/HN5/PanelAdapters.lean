import Submission.HN.HN5.Palette

/-!
# From physical hue tests to angular palettes

All angular assertions use the unnormalized radian turn `(-π,π]`. A panel tests all
hues on one physical sequence. Panels in a union may use different sequences and
window widths, but must have the same limiting center and the same physical weights.
-/

noncomputable section
open MeasureTheory Measure Set Filter Topology Real HNProfile
open HN5.Slices HN5.Reinsert HN5.PolarNull HN5.Rim

namespace HN5.Palette

variable {k : ℕ} {x : ℂ} {S : Fin k → Set ℂ} {c : ℂ → Fin k}

/-- The indicator weights of the actual Borel hue regions. -/
abbrev bits (S : Fin k → Set ℂ) (i : Fin k) : ℂ → ℝ := bit (S i)

/-- Pointwise independence on the regions, as required by the physical exclusion. -/
abbrev IndependentRegions (S : Fin k → Set ℂ) : Prop :=
  ∀ i, ∀ z ∈ S i, ∀ y ∈ S i, dist z y ≠ 1

/-- Cores are subsets, not arbitrary a.e. representatives: deleting null sets can
preserve pointwise unit-independence, filling them arbitrarily need not. -/
structure ColorCores (c : ℂ → Fin k) (S : Fin k → Set ℂ) : Prop where
  measurable : ∀ i, MeasurableSet (S i)
  subset : ∀ i, S i ⊆ c ⁻¹' {i}
  covers : ∀ᵐ z, z ∈ S (c z)

lemma covers_of_ae_classes (heq : ∀ i, S i =ᵐ[volume] c ⁻¹' {i}) : ∀ᵐ z, z ∈ S (c z) := by
  filter_upwards [ae_all_iff.mpr heq] with z hz
  exact (hz (c z)).mpr rfl

lemma ColorCores.ae_classes (C : ColorCores c S) (i : Fin k) : S i =ᵐ[volume] c ⁻¹' {i} := by
  filter_upwards [C.covers] with z hz
  exact propext ⟨fun h ↦ C.subset i h, fun (h : c z = i) ↦ h ▸ hz⟩

theorem ColorCores.exists_of_aemeasurable (hc : AEMeasurable c volume) :
    ∃ S, ColorCores c S := by
  choose S hs hm heq using fun i : Fin k ↦ (hc.nullMeasurable (measurableSet_singleton i)).exists_measurable_subset_ae_eq
  exact ⟨S, hm, hs, covers_of_ae_classes heq⟩

theorem ColorCores.independent (C : ColorCores c S) (hp : ∀ z y, ‖z-y‖ = 1 → c z ≠ c y) :
    IndependentRegions S := fun i z hz y hy hdist ↦
  hp z y ((dist_eq_norm z y).symm.trans hdist) ((C.subset i hz : c z = i).trans (C.subset i hy).symm)

lemma bits_independent (hi : IndependentRegions S) (i : Fin k) (z u : ℂ) (hu : ‖u‖ = 1) :
    bits S i z * bits S i (z+u) = 0 := by
  by_cases hz : z ∈ S i
  · have hn : z + u ∉ S i := fun hy ↦ hi i z hz _ hy ((dist_self_add_right u z).trans hu)
    simp [bits, bit, hn]
  · simp [bits, bit, hz]

lemma bits_sum_of_ae_classes (heq : ∀ i, S i =ᵐ[volume] c ⁻¹' {i}) :
    ∀ᵐ z, ∑ i, bits S i z = 1 := by
  classical
  filter_upwards [ae_all_iff.mpr heq] with z hz
  have he (i) : bits S i z = if c z = i then 1 else 0 := by
    have hi : z ∈ S i ↔ c z = i := (hz i).to_iff
    simp [bits, bit, Set.indicator_apply, hi]
  simp [he]

/-- Nonsingularity holds on the actual cylinder; no claim is made on a single circle. -/
theorem qmp_sample (b : ℂ) {e : ℝ} (he : e ≠ 0) (L : ℝ) :
    QuasiMeasurePreserving (sample b e) (cylinder L) volume := by
  apply quasiMeasurePreserving_polarSample b 1 he
  unfold Rim.cylinder angles radii
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact Measure.absolutelyContinuous_restrict

/-- Constructor for physical Borel-region tests, on the given common sequence; all
of `L`, the sequence, and the profiles are retained definitionally. -/
def Panel.ofBitTests {L : ℝ} {b : ℕ → ℂ} {e : ℕ → ℝ} {h : Fin k → ℝ × ℝ → ℝ}
    (hb : Tendsto b atTop (𝓝 x)) (he : Tendsto e atTop (𝓝 0)) (hne : ∀ n, e n ≠ 0)
    (H : ∀ i, UnitMass (cylinder L) (h i))
    (T : ∀ i, Tests (cylinder L) (fun n p ↦ bits S i (sample (b n) (e n) p)) (h i)) :
    Panel (bits S) x := ⟨L, b, hb, e, he, hne, h, H, T⟩

/-- Use tests of the true hue classes with *the same* `h`, not newly extracted
limits of the cores. Each sample law is absolutely continuous. -/
def Panel.ofClassTests {L : ℝ} {b : ℕ → ℂ} {e : ℕ → ℝ} {h : Fin k → ℝ × ℝ → ℝ}
    (heq : ∀ i, S i =ᵐ[volume] c ⁻¹' {i}) (hb : Tendsto b atTop (𝓝 x))
    (he : Tendsto e atTop (𝓝 0)) (hne : ∀ n, e n ≠ 0) (H : ∀ i, UnitMass (cylinder L) (h i))
    (T : ∀ i, Tests (cylinder L) (fun n p ↦ bit (c ⁻¹' {i}) (sample (b n) (e n) p)) (h i)) :
    Panel (bits S) x := by
  refine Panel.ofBitTests hb he hne H fun i v hv ↦ (T i v hv).congr fun n ↦ integral_congr_ae ?_
  filter_upwards [(qmp_sample (b n) (hne n) L).tendsto_ae (heq i)] with p hp
  have hi : sample (b n) (e n) p ∈ S i ↔ sample (b n) (e n) p ∈ c ⁻¹' {i} := hp.to_iff
  by_cases hs : sample (b n) (e n) p ∈ S i
  · simp only [bit, bits, Set.indicator_of_mem hs, Set.indicator_of_mem (hi.mp hs)]
  · simp only [bit, bits, Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt hi.mpr hs)]

/-- Actual color exclusion: `c` need not be Borel and may be exceptional on a null set. -/
theorem Panel.avoids_regions (A : Panel (bits S) x) (hm : ∀ i, MeasurableSet (S i))
    (hi : IndependentRegions S) (hc : ∀ᵐ z, z ∈ S (c z)) :
    ∀ᵐ p ∂angles.prod angles, c (x + cis p.1 + cis p.2) ∉ make A.mass p.1 := by
  apply A.avoids (fun i ↦ measurable_bit (hm i)) (fun i ↦ bit_range (S i)) (bits_independent hi) c
  filter_upwards [hc] with z hz; simp [bit, hz]

theorem Panel.avoids_cores (A : Panel (bits S) x) (C : ColorCores c S)
    (hp : ∀ z y, ‖z-y‖ = 1 → c z ≠ c y) :
    ∀ᵐ p ∂angles.prod angles, c (x + cis p.1 + cis p.2) ∉ make A.mass p.1 :=
  A.avoids_regions C.measurable (C.independent hp) C.covers

/-- The per-hue physical exclusion in the region formulation. -/
theorem Panel.excludes_regions (A : Panel (bits S) x) (hm : ∀ i, MeasurableSet (S i))
    (hi : IndependentRegions S) (i : Fin k) :
    ∀ᵐ p ∂angles.prod angles, i ∈ make A.mass p.1 → x + cis p.1 + cis p.2 ∉ S i := by
  filter_upwards [A.area (fun j ↦ measurable_bit (hm j)) (fun j ↦ bit_range (S j))
    (bits_independent hi)] with p hp hmem hz
  simpa [bits, bit, hz] using hp i hmem

section Profiles
variable {w : Fin k → ℂ → ℝ}

/-- Polar pullback of the a.e. partition and passage to its joint weak limit. -/
theorem Panel.sum_eq_one (A : Panel w x) (hm : ∀ i, Measurable (w i))
    (hr : ∀ i z, w i z ∈ Icc 0 1) (hs : ∀ᵐ z, ∑ i, w i z = 1) :
    ∀ᵐ p ∂cylinder A.L, ∑ i, A.h i p = 1 := by
  apply sum_eq_one_of_tests (f := fun i n p ↦ w i (sample (A.centers n) (A.scale n) p)) _ A.mass A.tests
  · intro n
    exact (qmp_sample _ (A.scale_ne n) _).tendsto_ae hs
  · intro i n
    exact ⟨((hm i).comp (measurable_sample ..)).aestronglyMeasurable, .of_forall fun _ ↦ hr i _⟩

theorem Panel.sum_eq_one_regions (A : Panel (bits S) x) (hm : ∀ i, MeasurableSet (S i))
    (heq : ∀ i, S i =ᵐ[volume] c ⁻¹' {i}) : ∀ᵐ p ∂cylinder A.L, ∑ i, A.h i p = 1 :=
  A.sum_eq_one (fun i ↦ measurable_bit (hm i)) (fun i ↦ bit_range (S i)) (bits_sum_of_ae_classes heq)

variable {L : ℝ} {h : Fin k → ℝ × ℝ → ℝ}

/-- The ordinary unwrapped list of positive offset integrals used in Radon tests. -/
def radialList (L : ℝ) (h : Fin k → ℝ × ℝ → ℝ) (t : ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ 0 < ∫ s in Icc (-L) L, h i (t,s)

/-- The periodic measurable version agrees with the *whole* ordinary list a.e. -/
theorem make_ae_radialList (H : ∀ i, UnitMass (cylinder L) (h i)) :
    make H =ᵐ[angles] radialList L h := by
  filter_upwards [make_agrees H] with t ht
  ext i; simpa only [radialList, Finset.mem_filter, Finset.mem_univ, true_and, Rim.average, radii] using ht i

/-- The marginal total is the length `2*L`, not one. -/
theorem sum_average_of_sum_one (H : ∀ i, UnitMass (cylinder L) (h i)) (hL : 0 ≤ L)
    (hs : ∀ᵐ p ∂cylinder L, ∑ i, h i p = 1) : ∀ᵐ t ∂angles, ∑ i, average L (h i) t = 2 * L := by
  have hi i : Integrable (h i) (angles.prod (radii L)) := ((H i).memLp 1).integrable le_rfl
  filter_upwards [ae_all_iff.mpr (fun i ↦ (hi i).prod_right_ae), ae_ae_of_ae_prod hs] with t ht ht'
  calc
    _ = ∫ s, ∑ i, h i (t,s) ∂radii L := (integral_finsetSum _ fun i _ ↦ ht i).symm
    _ = ∫ _ : ℝ, (1 : ℝ) ∂radii L := integral_congr_ae ht'
    _ = 2 * L := by rw [radii, setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]; simp; ring

theorem make_nonempty_of_sum_one (H : ∀ i, UnitMass (cylinder L) (h i)) (hL : 0 < L)
    (hs : ∀ᵐ p ∂cylinder L, ∑ i, h i p = 1) : ∀ᵐ t ∂angles, (make H t).Nonempty := by
  filter_upwards [sum_average_of_sum_one H hL.le hs, make_agrees H] with t hsum hag
  by_contra hnone
  have hle := Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ le_of_not_gt fun hi ↦ hnone ⟨i, (hag i).2 hi⟩
  linarith

/-- Zero integral of one nonnegative profile makes that hue absent a.e. on this window. -/
theorem notMem_make_of_integral_zero (H : ∀ i, UnitMass (cylinder L) (h i)) (i : Fin k)
    (hz : (∫ p, h i p ∂cylinder L) = 0) : ∀ᵐ t ∂angles, i ∉ make H t := by
  have h0 := (integral_eq_zero_iff_of_nonneg_ae ((H i).range.mono fun _ hp ↦ hp.1)
    (((H i).memLp 1).integrable le_rfl)).mp hz
  filter_upwards [make_agrees H, ae_ae_of_ae_prod h0] with t hag ht
  exact fun hm ↦ ((hag i).mp hm).ne' (integral_eq_zero_of_ae ht)

/-- The constant test turns a physical mean tending to zero into omission by the
palette of that very sequence. -/
theorem Panel.omits_of_mass_tendsto (A : Panel w x) (i : Fin k)
    (hz : Tendsto (fun n ↦ ∫ p, w i (sample (A.centers n) (A.scale n) p) ∂cylinder A.L) atTop (𝓝 0)) :
    ∀ᵐ t ∂angles, i ∉ make A.mass t := by
  apply notMem_make_of_integral_zero A.mass i
  have ht := A.tests i (fun _ ↦ 1) (integrable_const 1)
  simp only [mul_one] at ht
  exact tendsto_nhds_unique ht hz

private lemma cylinder_narrow {D L : ℝ} (hle : D ≤ L) :
    cylinder D = (cylinder L).restrict (univ ×ˢ Icc (-D) D) := by
  rw [Rim.cylinder, Rim.cylinder, ← Measure.prod_restrict, Measure.restrict_univ, radii, radii,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Icc (neg_le_neg hle) hle)]

/-- Restrict a panel (including its tests) without changing any physical data or `h`.
If the vanishing mean is known only on `|s| ≤ D`, apply `omits_of_mass_tendsto`
to `A.narrow hle`, **not** to the original wider palette. -/
def Panel.narrow (A : Panel w x) {D : ℝ} (hle : D ≤ A.L) : Panel w x where
  L := D
  centers := A.centers
  center_tendsto := A.center_tendsto
  scale := A.scale
  scale_tendsto := A.scale_tendsto
  scale_ne := A.scale_ne
  h := A.h
  mass i := by
    rw [cylinder_narrow hle]; exact ⟨(A.mass i).meas.restrict, ae_restrict_of_ae (A.mass i).range⟩
  tests i := by
    rw [cylinder_narrow hle]
    let U := (univ : Set ℝ) ×ˢ Icc (-D) D
    have hU : MeasurableSet U := MeasurableSet.univ.prod measurableSet_Icc
    intro v hv
    have hid (g : ℝ × ℝ → ℝ) : (∫ p, g p * U.indicator v p ∂cylinder A.L) =
        ∫ p in U, g p * v p ∂cylinder A.L := by
      simp only [← Set.indicator_mul_right, integral_indicator hU]
    rw [← hid]
    exact (A.tests i (U.indicator v) ((integrable_indicator_iff hU).2 hv)).congr fun n ↦ hid _

/-- A raw weak profile can be represented by a Borel function with *pointwise*
range `[0,1]`; no change to any integrals on the tested cylinder. -/
private theorem bounded_rep {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (H : UnitMass μ g) : ∃ h : X → ℝ, Measurable h ∧ (∀ p, h p ∈ Icc 0 1) ∧ g =ᵐ[μ] h := by
  refine ⟨fun p ↦ max 0 (min (H.meas.mk g p) 1), measurable_const.max (H.meas.measurable_mk.min measurable_const),
    fun _ ↦ ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩, ?_⟩
  filter_upwards [H.range, H.meas.ae_eq_mk] with p hp heq
  rw [← heq, min_eq_left hp.2, max_eq_right hp.1]

/-- One subsequence for all the hues on this physical cylinder. The subsequence
and both sequence identities are returned so other tests (e.g. disk tests) can
be retained with `Tests.subseq`. No width or sign restriction is needed here. -/
theorem exists_panel_subseq (L : ℝ) {b : ℕ → ℂ} {e : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 x))
    (he : Tendsto e atTop (𝓝 0)) (hne : ∀ n, e n ≠ 0)
    (hm : ∀ i, Measurable (w i)) (hr : ∀ i z, w i z ∈ Icc 0 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : Panel w x,
      A.L = L ∧ A.centers = b ∘ φ ∧ A.scale = e ∘ φ ∧
      (∀ i, Measurable (A.h i)) ∧ ∀ i p, A.h i p ∈ Icc 0 1 := by
  let f i (n : ℕ) (p : ℝ × ℝ) := w i (sample (b n) (e n) p)
  have hf i n : UnitMass (cylinder L) (f i n) :=
    ⟨((hm i).comp (measurable_sample ..)).aestronglyMeasurable, .of_forall fun p ↦ hr i _⟩
  obtain ⟨φ, hφ, g, hg⟩ := @exists_tests_subseq (Fin k) _ (fun _ ↦ ℝ × ℝ) (fun _ ↦ inferInstance)
    (fun _ ↦ cylinder L) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) f hf
  choose h hm' hr' ha using fun i ↦ bounded_rep (hg i).1
  have hh i : UnitMass (cylinder L) (h i) := ⟨(hm' i).aestronglyMeasurable, .of_forall (hr' i)⟩
  have ht i : Tests (cylinder L) (f i ∘ φ) (h i) := by
    intro v hv
    rw [← integral_congr_ae ((ha i).mono (fun p hp ↦ congrArg (· * v p) hp))]
    exact (hg i).2 v hv
  exact ⟨φ, hφ, ⟨L, b ∘ φ, hb.comp hφ.tendsto_atTop, e ∘ φ, he.comp hφ.tendsto_atTop,
    fun n ↦ hne (φ n), h, hh, ht⟩, rfl, rfl, rfl, hm', hr'⟩

end Profiles

section Family
variable {I : Type*} [Fintype I] {w : Fin k → ℂ → ℝ}

/-- Union of the positive-radial palettes of a finite family at one limiting center. -/
def panelUnion (A : I → Panel w x) (t : ℝ) : Finset (Fin k) :=
  Finset.univ.biUnion fun j ↦ make (A j).mass t

lemma mem_panelUnion {A : I → Panel w x} {i : Fin k} {t : ℝ} :
    i ∈ panelUnion A t ↔ ∃ j, i ∈ make (A j).mass t := by simp [panelUnion]

lemma make_subset_panelUnion (A : I → Panel w x) (j : I) (t : ℝ) :
    make (A j).mass t ⊆ panelUnion A t := fun _ hi ↦ mem_panelUnion.mpr ⟨j, hi⟩

theorem panelUnion_agrees (A : I → Panel w x) :
    ∀ᵐ t ∂angles, ∀ i, i ∈ panelUnion A t ↔ ∃ j, 0 < average (A j).L ((A j).h i) t := by
  filter_upwards [ae_all_iff.mpr (fun j ↦ make_agrees (A j).mass)] with t ht i
  simp only [mem_panelUnion, ht]

theorem measurable_panelUnion (A : I → Panel w x) : Measurable (panelUnion A) := by
  apply measurable_finset_iff.mpr; intro i
  simpa only [mem_panelUnion] using Measurable.exists (fun j ↦ measurable_finset_iff.mp (measurable_make (A j).mass) i)

theorem periodic_panelUnion (A : I → Panel w x) : Function.Periodic (panelUnion A) (2 * π) := by
  intro t; ext i; simp only [mem_panelUnion, periodic_make _ t]

variable (hm : ∀ i, Measurable (w i)) (hr : ∀ i z, w i z ∈ Icc 0 1)
    (hi : ∀ i z u, ‖u‖ = 1 → w i z * w i (z+u) = 0)
include hm hr hi in
/-- All pairs of panels are compared, not merely each panel with itself. -/
theorem panelUnion_disjoint (A : I → Panel w x) :
    ∀ᵐ t ∂angles, Disjoint (panelUnion A t) (panelUnion A (t + π/3)) := by
  have h j := ae_all_iff.mpr fun l ↦ (A j).cross hm hr hi (A l)
  filter_upwards [ae_all_iff.mpr h] with t ht
  apply Finset.disjoint_left.mpr; intro i ha hb
  obtain ⟨j, hj⟩ := mem_panelUnion.mp ha
  obtain ⟨l, hl⟩ := mem_panelUnion.mp hb
  exact Finset.disjoint_left.mp (ht j l) hj hl

include hm hr hi in
theorem panelUnion_disjoint_wrap (A : I → Panel w x) :
    ∀ᵐ t ∂angles, Disjoint (panelUnion A t) (panelUnion A (wrap (-π) (t + π/3))) := by
  simpa only [periodic_wrap (periodic_panelUnion A)] using panelUnion_disjoint hm hr hi A

include hm hr hi in
theorem panelUnion_avoids (A : I → Panel w x) (c : ℂ → Fin k) (hc : ∀ᵐ z, w (c z) z ≠ 0) :
    ∀ᵐ p ∂angles.prod angles, c (x + cis p.1 + cis p.2) ∉ panelUnion A p.1 := by
  filter_upwards [ae_all_iff.mpr (fun j ↦ (A j).avoids hm hr hi c hc)] with p hp hmem
  obtain ⟨j, hj⟩ := mem_panelUnion.mp hmem
  exact hp j hj

/-- Product-a.e. exclusion of the **actual** color for the entire union. -/
theorem panelUnion_avoids_regions (A : I → Panel (bits S) x) (hmS : ∀ i, MeasurableSet (S i))
    (hiS : IndependentRegions S) (hc : ∀ᵐ z, z ∈ S (c z)) :
    ∀ᵐ p ∂angles.prod angles, c (x + cis p.1 + cis p.2) ∉ panelUnion A p.1 := by
  apply panelUnion_avoids (fun i ↦ measurable_bit (hmS i)) (fun i ↦ bit_range (S i)) (bits_independent hiS) A c
  filter_upwards [hc] with z hz; simp [bit, hz]

theorem panelUnion_excludes_regions (A : I → Panel (bits S) x) (hmS : ∀ i, MeasurableSet (S i))
    (hiS : IndependentRegions S) (i : Fin k) :
    ∀ᵐ p ∂angles.prod angles, i ∈ panelUnion A p.1 → x + cis p.1 + cis p.2 ∉ S i := by
  filter_upwards [ae_all_iff.mpr (fun j ↦ (A j).excludes_regions hmS hiS i)] with p hp hmem
  obtain ⟨j, hj⟩ := mem_panelUnion.mp hmem
  exact hp j hj

/-- Even a single positive-width normalized member gives nonemptiness of the union. -/
theorem panelUnion_nonempty_of_sum_one (A : I → Panel w x) (j : I) (hL : 0 < (A j).L)
    (hs : ∀ᵐ p ∂cylinder (A j).L, ∑ i, (A j).h i p = 1) : ∀ᵐ t ∂angles, (panelUnion A t).Nonempty := by
  filter_upwards [make_nonempty_of_sum_one (A j).mass hL hs] with t ht
  exact ht.mono (make_subset_panelUnion A j t)

/-- At an ordinary angle pick a hue in one panel, then a hue in a panel omitting it.
The latter panel is allowed to depend both on the hue and on the angle. -/
theorem two_le_card_panelUnion [Nonempty I] (A : I → Panel w x)
    (hn : ∀ j, ∀ᵐ t ∂angles, (make (A j).mass t).Nonempty)
    (ho : ∀ᵐ t ∂angles, ∀ i, ∃ j, i ∉ make (A j).mass t) :
    ∀ᵐ t ∂angles, 2 ≤ (panelUnion A t).card := by
  obtain ⟨j₀⟩ := ‹Nonempty I›
  filter_upwards [ae_all_iff.mpr hn, ho] with t ht hmiss
  obtain ⟨a, ha⟩ := ht j₀
  obtain ⟨j, hj⟩ := hmiss a
  obtain ⟨b, hb⟩ := ht j
  exact Finset.one_lt_card.mpr ⟨a, make_subset_panelUnion A j₀ t ha,
    b, make_subset_panelUnion A j t hb, fun h ↦ hj (h ▸ hb)⟩

theorem two_le_card_panelUnion_of_omits [Nonempty I] (A : I → Panel w x)
    (hn : ∀ j, ∀ᵐ t ∂angles, (make (A j).mass t).Nonempty)
    (ho : ∀ i, ∃ j, ∀ᵐ t ∂angles, i ∉ make (A j).mass t) :
    ∀ᵐ t ∂angles, 2 ≤ (panelUnion A t).card := by
  apply two_le_card_panelUnion A hn <| ae_all_iff.mpr fun i ↦ ?_
  obtain ⟨j, hj⟩ := ho i
  exact hj.mono fun _ ht ↦ ⟨j, ht⟩

end Family

/-- Physical premise supplied, at `L = 1/2`, by `HNPureGerm.exists_missing_ann`.
The scale bound and one-sided limit are kept in exactly the producer's form. -/
abbrev MissingAnnuli (s : Set ℂ) (x : ℂ) (L : ℝ) : Prop :=
  ∃ (b : ℕ → ℂ) (e : ℕ → ℝ), Tendsto b atTop (𝓝 x) ∧ (∀ n, 0 < e n ∧ e n ≤ 1) ∧
    Tendsto e atTop (𝓝[>] 0) ∧
    Tendsto (fun n ↦ ∫ p, bit s (sample (b n) (e n) p) ∂cylinder L) atTop (𝓝 0)

/-- Each omitted hue has its *own* physical sequence. Within each chosen sequence
all hues use the *same* extracted subsequence, with Borel bounded limit profiles. -/
theorem panels_of_missing_annuli {L : ℝ} (hm : ∀ i, MeasurableSet (S i))
    (hs : ∀ i, MissingAnnuli (S i) x L) :
    ∃ A : Fin k → Panel (bits S) x, (∀ i, (A i).L = L) ∧
      (∀ i, ∀ᵐ t ∂angles, i ∉ make (A i).mass t) ∧
      (∀ i j, Measurable ((A i).h j)) ∧ ∀ i j p, (A i).h j p ∈ Icc 0 1 := by
  have one (i) : ∃ A : Panel (bits S) x, A.L = L ∧ (∀ᵐ t ∂angles, i ∉ make A.mass t) ∧
      (∀ j, Measurable (A.h j)) ∧ ∀ j p, A.h j p ∈ Icc 0 1 := by
    obtain ⟨b, e, hb, he, he0, hz⟩ := hs i
    obtain ⟨φ, hφ, A, hL, hcenters, hscale, hM, hR⟩ := exists_panel_subseq (w := bits S) L hb
      (he0.mono_right nhdsWithin_le_nhds) (fun n ↦ (he n).1.ne') (fun j ↦ measurable_bit (hm j)) (fun j ↦ bit_range (S j))
    refine ⟨A, hL, A.omits_of_mass_tendsto i ?_, hM, hR⟩
    rw [hL, hcenters, hscale]; exact hz.comp hφ.tendsto_atTop
  choose A hL ho hM hR using one
  exact ⟨A, hL, ho, hM, hR⟩

/-- All-hue germ handshake. The single list supplied to the downstream obstruction
is Borel, periodic, has at least two labels a.e., physically excludes the actual
color, and is disjoint from its 60-degree shift. There is no assumption that
all the missing annuli for different hues come from a common sequence. -/
theorem exists_palette_of_missing_annuli_of_ae_classes [NeZero k] {L : ℝ} (hL : 0 < L)
    (hm : ∀ i, MeasurableSet (S i)) (heq : ∀ i, S i =ᵐ[volume] c ⁻¹' {i})
    (hi : IndependentRegions S) (hs : ∀ i, MissingAnnuli (S i) x L) :
    ∃ P : ℝ → Finset (Fin k), Measurable P ∧ Function.Periodic P (2*π) ∧
      (∀ᵐ t ∂angles, 2 ≤ (P t).card) ∧
      (∀ᵐ p ∂angles.prod angles, c (x + cis p.1 + cis p.2) ∉ P p.1) ∧
      (∀ᵐ t ∂angles, Disjoint (P t) (P (t + π/3))) := by
  obtain ⟨A, hwidth, homit, _, _⟩ := panels_of_missing_annuli hm hs
  refine ⟨panelUnion A, measurable_panelUnion A, periodic_panelUnion A, ?_,
    panelUnion_avoids_regions A hm hi (covers_of_ae_classes heq),
    panelUnion_disjoint (fun i ↦ measurable_bit (hm i)) (fun i ↦ bit_range (S i)) (bits_independent hi) A⟩
  apply two_le_card_panelUnion_of_omits A _ (fun i ↦ ⟨i, homit i⟩)
  exact fun i ↦ make_nonempty_of_sum_one (A i).mass ((hwidth i).symm ▸ hL)
    ((A i).sum_eq_one_regions hm heq)

/-- Version using Borel cores of a pointwise proper total coloring. -/
theorem exists_palette_of_missing_annuli [NeZero k] {L : ℝ} (hL : 0 < L)
    (C : ColorCores c S) (hp : ∀ z y, ‖z-y‖ = 1 → c z ≠ c y) (hs : ∀ i, MissingAnnuli (S i) x L) :
    ∃ P : ℝ → Finset (Fin k), Measurable P ∧ Function.Periodic P (2*π) ∧
      (∀ᵐ t ∂angles, 2 ≤ (P t).card) ∧
      (∀ᵐ p ∂angles.prod angles, c (x + cis p.1 + cis p.2) ∉ P p.1) ∧
      (∀ᵐ t ∂angles, Disjoint (P t) (P (t + π/3))) :=
  exists_palette_of_missing_annuli_of_ae_classes hL C.measurable C.ae_classes (C.independent hp) hs

end HN5.Palette
