import Mathlib

/-! # Exact representative of a proper-a.e. coloring via common infinitesimal translations -/

open scoped Topology ENNReal
open Filter Set MeasureTheory Metric

namespace HN

noncomputable section

/-- Normalized outer measure of `s` in the closed ball of radius `r` centered at `x`. -/
def ballFraction (s : Set ℂ) (x : ℂ) (r : ℝ) : ℝ≥0∞ :=
  volume (s ∩ closedBall x r) / volume (closedBall x r)

lemma ballFraction_mono {s t : Set ℂ} (hst : s ⊆ t) (x : ℂ) (r : ℝ) :
    ballFraction s x r ≤ ballFraction t x r :=
  ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left _ hst)) _

lemma ballFraction_union_le (s t : Set ℂ) (x : ℂ) (r : ℝ) :
    ballFraction (s ∪ t) x r ≤ ballFraction s x r + ballFraction t x r := by
  simp only [ballFraction, Set.union_inter_distrib_right, ← ENNReal.add_div]
  exact ENNReal.div_le_div_right (measure_union_le _ _) _

/-- A possibly nonmeasurable set belongs to this filter when its complement has outer
Lebesgue density zero at the origin. -/
def densityFilter : Filter ℂ where
  sets := {s | Tendsto (ballFraction sᶜ 0) (𝓝[>] 0) (𝓝 0)}
  univ_sets := by
    change Tendsto (fun r ↦ volume (univᶜ ∩ closedBall (0:ℂ) r) / volume (closedBall (0:ℂ) r)) _ _
    simp
  sets_of_superset := by
    intro s t hs hst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (.of_forall fun _ ↦ bot_le) (.of_forall fun _ ↦ ballFraction_mono (compl_subset_compl.mpr hst) _ _)
  inter_sets := by
    intro s t hs ht
    change Tendsto (ballFraction (s ∩ t)ᶜ 0) _ _
    rw [compl_inter]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hs.add ht)
      (.of_forall fun _ ↦ bot_le) (.of_forall fun r ↦ ballFraction_union_le sᶜ tᶜ 0 r)

instance : NeBot densityFilter := by
  rw [Filter.neBot_iff]
  intro h
  have he : (∅ : Set ℂ) ∈ densityFilter := h.symm ▸ Filter.mem_bot
  change Tendsto (ballFraction ((∅ : Set ℂ)ᶜ) 0) (𝓝[>] 0) (𝓝 0) at he
  have h1 : (ballFraction ((∅ : Set ℂ)ᶜ) 0) =ᶠ[𝓝[>] 0] (fun _ ↦ 1) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [ballFraction, compl_empty, univ_inter]
    exact ENNReal.div_self (measure_closedBall_pos volume (0:ℂ) hr).ne' measure_closedBall_lt_top.ne
  have : (1 : ℝ≥0∞) = 0 := tendsto_nhds_unique tendsto_const_nhds (he.congr' h1)
  exact one_ne_zero this

lemma densityFilter_le_ae : densityFilter ≤ ae volume := by
  intro s hs
  change Tendsto (ballFraction sᶜ 0) _ _
  refine tendsto_const_nhds.congr' (.of_forall fun r ↦ ?_)
  rw [ballFraction, measure_mono_null inter_subset_left hs, ENNReal.zero_div]

lemma densityFilter_le_nhds : densityFilter ≤ 𝓝 0 := by
  rw [Metric.nhds_basis_ball.ge_iff]
  intro ε hε
  change Tendsto (ballFraction (ball (0 : ℂ) ε)ᶜ 0) _ _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with r hr
  rw [ballFraction, (Set.disjoint_compl_left_iff_subset.mpr (closedBall_subset_ball hr)).inter_eq,
    measure_empty, ENNReal.zero_div]

/-- Density commutes with translating the set and the center by the same vector. -/
lemma ballFraction_preimage_add (s : Set ℂ) (x : ℂ) (r : ℝ) :
    ballFraction ((x + ·) ⁻¹' s) 0 r = ballFraction s x r := by
  have emb : MeasurableEmbedding (fun h : ℂ ↦ x+h) := (Homeomorph.addLeft x).measurableEmbedding
  have hcb : (fun h : ℂ ↦ x+h) ⁻¹' (closedBall x r) = closedBall 0 r := by ext h; simp [Metric.mem_closedBall, dist_eq_norm]
  have hm := (measurePreserving_add_left (volume : Measure ℂ) x).measure_preimage_emb emb
  rw [ballFraction, ballFraction, ← hcb, ← preimage_inter, hm, hm]

lemma eventually_pick_finite {α ι : Type*} [Finite ι] (u : Ultrafilter α) (f : α → ι) :
    ∃ i : ι, ∀ᶠ h in u, f h = i := by
  obtain ⟨i, hi⟩ := (u.map f).eq_pure_of_finite
  refine ⟨i, ?_⟩
  change ({i} : Set ι) ∈ u.map f
  simp [hi]

/-- Starting from a Borel coloring, with an exceptional null set allowed to depend on each
unit shift, choose one proper representative *simultaneously* at all point pairs. -/
theorem exactify_coloring (c : ℂ → Fin 5) (hm : Measurable c)
    (hc : ∀ u : ℂ, ‖u‖ = 1 → ∀ᵐ x ∂volume, c x ≠ c (x + u)) :
    ∃ c' : ℂ → Fin 5, c' =ᵐ[volume] c ∧
      (∀ x y : ℂ, ‖x-y‖ = 1 → c' x ≠ c' y) ∧
      ∀ x : ℂ, x ∈ (volume.restrict {y | c y = c' x}).support := by
  classical
  let U := Ultrafilter.of densityFilter
  have hUD : (U : Filter ℂ) ≤ densityFilter := Ultrafilter.of_le _
  have hUμ : (U : Filter ℂ) ≤ ae volume := hUD.trans densityFilter_le_ae
  have hU0 : (U : Filter ℂ) ≤ 𝓝 0 := hUD.trans densityFilter_le_nhds
  choose c' hc' using fun x : ℂ ↦ eventually_pick_finite U (fun h ↦ c (x+h))
  refine ⟨c', ?_, ?_, ?_⟩
  · have hD (i : Fin 5) := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
        (volume : Measure ℂ) (s := {z | c z ≠ i}) ((measurableSet_preimage hm (.singleton _)).compl)
    filter_upwards [ae_all_iff.mpr hD] with x hx
    have hdx := hx (c x)
    simp only [Set.indicator_of_notMem (show x ∉ {z : ℂ | c z ≠ c x} by simp)] at hdx
    have hel : {h | c (x+h) = c x} ∈ densityFilter := by
      change Tendsto (ballFraction ((x + ·) ⁻¹' {z | c z ≠ c x}) 0) _ _
      convert! hdx using 1; ext r; exact ballFraction_preimage_add _ _ _
    have hu : ∀ᶠ h in U, c (x+h) = c x := hUD hel
    obtain ⟨h, ha, hb⟩ := ((hc' x).and hu).exists
    exact ha.symm.trans hb
  · intro x y he hh
    have he' : ‖y-x‖ = 1 := (norm_sub_rev _ _).trans he
    have hxy := (measurePreserving_add_left (volume : Measure ℂ) x).quasiMeasurePreserving.ae (hc (y-x) he')
    have : ∀ᶠ h in U, c (x+h) ≠ c (y+h) := (show ∀ᵐ h ∂(volume : Measure ℂ), _ from by
      filter_upwards [hxy] with h hh
      convert! hh using 2 <;> ring).filter_mono hUμ
    obtain ⟨_, ha, hb, hc0⟩ := ((hc' x).and ((hc' y).and this)).exists
    exact hc0 (ha.trans (hh.trans hb.symm))
  · intro x
    by_contra notMem
    obtain ⟨r, hr, hz⟩ := Metric.nhds_basis_ball.notMem_measureSupport.mp notMem
    rw [Measure.restrict_apply measurableSet_ball] at hz
    have ha : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ ball x r ∩ {y | c y = c' x} := by
      rw [ae_iff]
      simpa only [Classical.not_not, Set.ofPred_mem_eq] using hz
    have hxa := (measurePreserving_add_left (volume : Measure ℂ) x).quasiMeasurePreserving.ae ha
    have hb : ∀ᶠ h in U, h ∈ ball (0:ℂ) r := hU0 (ball_mem_nhds _ hr)
    obtain ⟨h, hh, hm', hd⟩ := ((hc' x).and (hb.and (hUμ hxa))).exists
    exact hd ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hm', hh⟩

end
end HN
