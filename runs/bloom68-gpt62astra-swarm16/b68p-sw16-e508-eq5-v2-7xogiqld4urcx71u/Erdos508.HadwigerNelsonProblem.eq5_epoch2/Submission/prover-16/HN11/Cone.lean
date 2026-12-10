import Submission.HN11.Base
import Submission.HNDraft.ProfileCycle

namespace HN11

open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal Pointwise

private abbrev FullAt (S : Set ℂ) (x : ℂ) : Prop :=
  Tendsto (fun r : ℝ => volume (S ∩ closedBall x r) / volume (closedBall x r))
    (𝓝[>] 0) (𝓝 1)

/-- The density ratio is unchanged by applying a nonsingular real homothety and a translation
both to the set and to the shrinking balls. -/
private theorem fullAt_affine {S : Set ℂ} {x : ℂ} (hx : FullAt S x)
    (b : ℂ) {t : ℝ} (ht : t ≠ 0) : FullAt ({b} + t • S) (b + t • x) := by
  have ht' : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hlim : Tendsto (fun r : ℝ => r / ‖t‖) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_id.div_const ‖t‖).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using div_pos hr ht'
  apply (hx.comp hlim).congr
  intro r
  let K := closedBall x (r / ‖t‖)
  have hball : {b} + t • K = closedBall (b + t • x) r := by
    dsimp only [K]
    rw [smul_closedBall' ht, singleton_add_closedBall, mul_div_cancel₀ r ht'.ne']
  have hint : {b} + t • (S ∩ K) = ({b} + t • S) ∩ ({b} + t • K) := by
    simp only [smul_set_inter₀ ht, singleton_add, image_add_left, preimage_inter]
  change volume (S ∩ K) / volume K = _
  rw [← hball, ← hint, addHaar_singleton_add_smul_div_singleton_add_smul volume ht]

/-- If two sets have density one at the same point, their intersection has positive measure:
otherwise their fractions in every ball add up to at most one. -/
private theorem pos_inter_of_fullAt {P Q : Set ℂ} {a : ℂ} (hP : FullAt P a)
    (hQ : FullAt Q a) (hmQ : MeasurableSet Q) : 0 < volume (P ∩ Q) := by
  by_contra! hn
  have hn' : volume (P ∩ Q) = 0 := nonpos_iff_eq_zero.mp hn
  have hle : (1 : ℝ≥0∞) + 1 ≤ 1 := by
    apply le_of_tendsto' (hP.add hQ)
    intro r
    let K := closedBall a r
    have hz : volume ((P ∩ K) ∩ (Q ∩ K)) = 0 :=
      measure_mono_null (t := P ∩ Q) (fun _ h => ⟨h.1.1, h.2.1⟩) hn'
    change volume (P ∩ K) / volume K + volume (Q ∩ K) / volume K ≤ 1
    rw [← ENNReal.add_div, ← measure_union_add_inter _ (hmQ.inter measurableSet_closedBall), hz,
      add_zero]
    exact (ENNReal.div_le_div_right (measure_mono (union_subset inter_subset_right inter_subset_right))
      (volume K)).trans ENNReal.div_self_le_one
  norm_num at hle

private abbrev Homogeneous (T : Set ℂ) : Prop :=
  ∀ r : ℝ, r ≠ 0 → ∀ z : ℂ, r • z ∈ T ↔ z ∈ T

private theorem smul_cone_eq {T : Set ℂ} (h : Homogeneous T) {t : ℝ} (ht : t ≠ 0) : t • T = T := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ ht]
  exact h _ (inv_ne_zero ht) _

/-- At the vertex we use a finite positive-measure test set in the cone. Its small rescalings
remain inside the cone and a set of density one captures a positive fraction of them. -/
private theorem pos_inter_at_vertex {P T : Set ℂ} {a : ℂ} (ha : FullAt P a)
    (hT : MeasurableSet T) (hvol : volume T ≠ 0) (hscale : Homogeneous T) :
    0 < volume (P ∩ ({a} + T)) := by
  obtain ⟨U, hmU, hUT, hpU, hfU⟩ := exists_subset_measure_lt_top hT hvol.bot_lt
  have hlim := tendsto_addHaar_inter_smul_one_of_density_one volume P a ha U hmU hpU.ne' hfU.ne
  have hpos := (tendsto_order.mp hlim).1 0 zero_lt_one
  have hright : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hr'⟩ := (hright.and hpos).exists
  have hp : 0 < volume (P ∩ ({a} + r • U)) := by
    apply pos_iff_ne_zero.mpr
    intro heq
    simp only [heq, ENNReal.zero_div, lt_self_iff_false] at hr'
  apply hp.trans_le (measure_mono (inter_subset_inter_right _ (add_subset_add Subset.rfl ?_)))
  calc r • U ⊆ r • T := smul_set_mono hUT
    _ = T := smul_cone_eq hscale (ne_of_gt hr)

/-- A positive-area set escapes the kernel of any nonzero real linear functional. -/
private theorem exists_outside_kernel {S : Set ℂ} (hpos : volume S ≠ 0)
    (L : ℂ →ₗ[ℝ] ℝ) (u : ℂ) (hu : L u ≠ 0) : ∃ v ∈ S, L v ≠ 0 := by
  apply (not_subset (t := (L.ker : Set ℂ))).mp
  intro hsub
  apply hpos (measure_mono_null hsub (addHaar_submodule volume _ ?_))
  intro htop
  exact hu (show u ∈ L.ker by rw [htop]; trivial)

private theorem two_directions {T : Set ℂ} (hm : MeasurableSet T) (hpos : volume T ≠ 0) :
    ∃ v ∈ core T, ∃ w ∈ core T, v.re * w.im - v.im * w.re ≠ 0 := by
  have hcore : volume (core T) ≠ 0 := (measure_congr (core_ae hm)).trans_ne hpos
  obtain ⟨v, hv, hre⟩ := exists_outside_kernel hcore Complex.reLm 1 (by simp)
  change v.re ≠ 0 at hre
  let L := v.re • Complex.imLm - v.im • Complex.reLm
  have hI : L Complex.I ≠ 0 := by simpa [L] using hre
  obtain ⟨w, hw, hw'⟩ := exists_outside_kernel hcore L Complex.I hI
  exact ⟨v, hv, w, hw, hw'⟩

private theorem measurable_translate {T : Set ℂ} (hT : MeasurableSet T) (b : ℂ) :
    MeasurableSet ({b} + T) := by
  rw [singleton_add, image_add_left]
  exact measurable_const_add _ hT

private theorem pos_inter_on_line {P T : Set ℂ} {a v : ℂ} (ha : FullAt P a) (hv : v ∈ core T)
    (hT : MeasurableSet T) (hvol : volume T ≠ 0) (hscale : Homogeneous T) (t : ℝ) :
    0 < volume (P ∩ ({a + t • v} + T)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa only [zero_smul, add_zero] using pos_inter_at_vertex ha hT hvol hscale
  · let b := a + t • v
    have hQ := fullAt_affine hv.2 b (neg_ne_zero.mpr ht)
    have hcenter : b + (-t) • v = a := by simp [b]
    rw [smul_cone_eq hscale (neg_ne_zero.mpr ht), hcenter] at hQ
    exact pos_inter_of_fullAt ha hQ (measurable_translate hT b)

/-- For `D = P ∩ ({b} + T)`, all of `b + (D - D)` avoids the forbidden set `C`.
If the overlap has positive measure, Steinhaus makes this a neighborhood of `b`. -/
private theorem notMem_closure_of_overlap {P T C : Set ℂ} {b : ℂ} (hP : MeasurableSet P)
    (hT : MeasurableSet T) (hscale : Homogeneous T) (hbad : ∀ p ∈ P, ∀ c ∈ C, c - p ∉ T)
    (hpos : 0 < volume (P ∩ ({b} + T))) : b ∉ closure C := by
  let D := P ∩ ({b} + T)
  have hD : D - D ∈ 𝓝 (0 : ℂ) :=
    sub_mem_nhds_zero_of_addHaar_pos volume D (hP.inter (measurable_translate hT b)) hpos
  have htr : Tendsto (fun y => y - b) (𝓝 b) (𝓝 0) := by
    simpa using (continuous_sub_right b).tendsto b
  rw [mem_closure_iff_frequently, not_frequently]
  filter_upwards [htr.eventually_mem hD] with y hy hyC
  obtain ⟨p, hp, q, hq, hpq⟩ := mem_sub.mp hy
  have hq' : q ∈ (fun x => b + x) '' T := by simpa only [singleton_add] using hq.2
  obtain ⟨u, hu, huq⟩ := hq'
  apply hbad p hp.1 y hyC
  have he : y - p = (-1 : ℝ) • u := by
    rw [neg_one_smul]
    linear_combination huq - hpq
  rw [he]
  exact (hscale (-1) (by norm_num) u).mpr hu

-- Keep the named measurability hypothesis on `B` in the interface, although the
-- forbidden-difference condition alone suffices on this side.
set_option linter.unusedVariables false in
/-- Two nonparallel lines through every point of `core A` miss even the closure of `core B`. -/
theorem badCone_lines {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : BadCone A B) : ∃ v w : ℂ, v.re * w.im - v.im * w.re ≠ 0 ∧
      ∀ a ∈ core A, ∀ t : ℝ,
        a + t • v ∉ closure (core B) ∧ a + t • w ∉ closure (core B) := by
  obtain ⟨T, hT, hvol, hscale, hbad⟩ := h
  obtain ⟨v, hv, w, hw, hd⟩ := two_directions hT hvol
  -- Take a measurable subset of the core without losing any of the density limits.
  have hmA : NullMeasurableSet (core A) volume := ⟨A, hA, core_ae hA⟩
  obtain ⟨P, hPc, hmP, hPcore⟩ := hmA.exists_measurable_subset_ae_eq
  have hPA : P =ᵐ[volume] A := hPcore.trans (core_ae hA)
  refine ⟨v, w, hd, ?_⟩
  intro a ha t
  have haP : FullAt P a := by
    apply ha.2.congr
    intro r
    rw [measure_congr (hPA.inter (EventuallyEq.rfl : closedBall a r =ᵐ[volume] closedBall a r))]
  have avoid (u : ℂ) (hu : u ∈ core T) : a + t • u ∉ closure (core B) :=
    notMem_closure_of_overlap hmP hT hscale (fun p hp => hbad p (hPc hp))
      (pos_inter_on_line haP hu hT hvol hscale t)
  exact ⟨avoid v hv, avoid w hw⟩

end HN11
