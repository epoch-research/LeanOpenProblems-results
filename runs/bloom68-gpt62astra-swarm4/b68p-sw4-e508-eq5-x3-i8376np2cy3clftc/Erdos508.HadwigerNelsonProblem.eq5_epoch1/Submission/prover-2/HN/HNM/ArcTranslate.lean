import Submission.HN.HNM.Basic

/-! # Stable second-step labels along a common sequence of translations

Continuity in measure of translates is used for **area**, not for the
possibly singular one-step law. Borel–Cantelli gives area-a.e. stability
along common late indices. We pull this conull statement back through the
two-step sum using precisely `CircleLaw.double_ac`.
-/

open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped ENNReal symmDiff

namespace HNM.Arc

/-- For finitely many sets of finite area, choose common late translates whose
membership indicators eventually agree at almost every point. -/
theorem translate_stable {k : ℕ} (B : Fin k → Set ℂ) (hB : ∀ j, MeasurableSet (B j))
    (hfin : ∀ j, volume (B j) ≠ ∞) {p : ℂ} {x : ℕ → ℂ} (hx : Tendsto x atTop (𝓝 p)) :
    ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧ ∀ᵐ w ∂(volume : Measure ℂ),
      ∀ j, ∀ᶠ n in atTop, (x (g n) + w ∈ B j ↔ p + w ∈ B j) := by
  let T : ℂ → C(ℂ, ℂ) := ContinuousMap.addLeft
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T continuous_add
  have hmp (z : ℂ) : MeasurePreserving (T z) volume volume := measurePreserving_add_left volume z
  let D (m : ℕ) (j : Fin k) := ((T (x m)) ⁻¹' B j) ∆ ((T p) ⁻¹' B j)
  have hD (j : Fin k) : Tendsto (fun m => volume (D m j)) atTop (𝓝 0) :=
    tendsto_measure_symmDiff_preimage_nhds_zero ((hT.tendsto p).comp hx)
      (.of_forall fun m => hmp (x m)) (hmp p) (hB j).nullMeasurableSet (hfin j)
  have pick (n : ℕ) : ∃ m, n ≤ m ∧ ∀ j, volume (D m j) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    apply Eventually.exists (f := atTop)
    apply (eventually_ge_atTop n).and
    exact eventually_all.2 fun j => ENNReal.tendsto_nhds_zero.1 (hD j) _ (ENNReal.pow_pos (by simp) _)
  choose g hge hg using pick
  refine ⟨g, tendsto_atTop_mono hge tendsto_id, ae_all_iff.2 fun j => ?_⟩
  have hsum : (∑' n, volume (D (g n) j)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun n => hg n j))
    rw [ENNReal.tsum_geometric_two]
    norm_num
  filter_upwards [ae_eventually_notMem hsum] with w hw
  filter_upwards [hw] with n hn
  change ¬ ((x (g n) + w ∈ B j ∧ p + w ∉ B j) ∨ (p + w ∈ B j ∧ x (g n) + w ∉ B j)) at hn
  tauto

/-- At a prescribed `p`, a second-step label at `p+u+v` persists eventually
along selected translates, simultaneously for all labels and a.e. `(u,v)`. -/
theorem double_stable {S : CircleLaw} {k : ℕ} (P : Pack S k)
    {p : ℂ} {x : ℕ → ℂ} (hx : Tendsto x atTop (𝓝 p)) :
    ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧ ∀ᵐ u ∂S.σ, ∀ᵐ v ∂S.σ, ∀ j,
      p + u + v ∈ P.A j → ∀ᶠ n in atTop, x (g n) + u + v ∈ P.A j := by
  let B (j : Fin k) := P.A j ∩ Metric.closedBall p 2
  have hB (j : Fin k) : MeasurableSet (B j) := (P.meas j).inter Metric.isClosed_closedBall.measurableSet
  have hf (j : Fin k) : volume (B j) ≠ ∞ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_right)
  obtain ⟨g, hg, h⟩ := translate_stable B hB hf hx
  have hsum : Measure.QuasiMeasurePreserving (fun z : ℂ × ℂ => z.1 + z.2) (S.σ.prod S.σ) volume :=
    ⟨measurable_add, S.double_ac⟩
  refine ⟨g, hg, ?_⟩
  filter_upwards [ae_ae_of_ae_prod (hsum.ae h), S.unit_ae] with u hu hu₁
  filter_upwards [hu, S.unit_ae] with v hv hv₁
  intro j hj
  have hb : p + (u + v) ∈ B j := by
    refine ⟨by simpa [add_assoc] using hj, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le _ _
      _ = 2 := by rw [hu₁, hv₁]; norm_num
  filter_upwards [hv j] with n hn
  simpa only [add_assoc] using (hn.2 hb).1

end HNM.Arc
