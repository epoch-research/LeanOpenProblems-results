import Submission.NearStage
import Submission.NearChartLimit

/-! # Applying the simultaneous sparse graph tail to the physical near event -/
namespace Erdos66.NearStage
open Filter Finset MeasureTheory Roll NearRows
open scoped Topology
noncomputable section

/-- Every physical chart grows at least geometrically. The log-place scale therefore
absorbs `log k` stage entropy without any scheduling hypothesis. -/
theorem scale_super (c : Chart) : StageBudget.Superlog c.scale := by
  apply StageBudget.superlog_of_linear (c := Real.log 2) (Real.log_pos (by norm_num))
  filter_upwards with k
  have h : (2:ℕ)^k ≤ c.place k := by
    simpa [Chart.place] using (prod_le_prod' (s:=range k) (f:=fun _ ↦ 2) (g:=fun i ↦ (c.slot i).r)
      (fun i _ ↦ (c.slot i).hr))
  rw [← Real.log_pow]; apply Real.log_le_log (by positivity); exact_mod_cast h

/-- The only centering error left when the independent physical baseline is the
reference function is the deterministic diagonal mass. -/
theorem near_summable_of_form {Ctx : ℕ → Type*} (c : Chart) (q : Key → unitInterval) (z : ℕ → ℝ)
    (row : ∀ k, ℕ → V c k → V c k → ℝ) (W : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (co : Coarse c q (V c) row W Ctx) (fi : Fine c (V c) row) (rs : Rows c q (V c) row W b)
    (hform : ∀ k n (p : Key → ℝ), CutMasks.form (row k n) (fun i ↦ p i.val) = score c k n p)
    (hrv : ∀ k n ω, Chart.formRV (V c k) (row k n) ω = score c k n (ChartRows.Mask.bit ω))
    (hz : ∀ n, baseline c (c.stage n) n (fun u ↦ (q u : ℝ)) = z n)
    (hl : ∀ θ > (0:ℝ), ∀ᶠ k in atTop, ∀ n ∈ c.window k, loops c k n ≤ θ*c.scale k)
    (η : ℝ) (hη : 0 < η) :
    Summable fun k ↦ (Chart.maskLaw q).real (⋃ n ∈ c.window k, c.nearBad z η k n) := by
  let p : Key → ℝ := fun u ↦ q u
  have hp : ∀ u, p u ∈ Set.Icc (0:ℝ) 1 := fun u ↦ (q u).2
  let θ := η/2
  have hθ : 0 < θ := half_pos hη
  apply (dev_summable c q (V c) row W hb (scale_super c) co fi rs hθ).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hl θ hθ] with k hloop
  rw [Real.norm_of_nonneg measureReal_nonneg]
  apply measureReal_mono (Set.iUnion₂_mono ?_) (measure_ne_top _ _)
  intro n hn
  have hI := mem_Ico.mp hn
  have hstage : c.stage n = k := (c.stage_eq_iff ((c.place_pos k).trans_le hI.1)).mpr hI
  have hc : |baseline c k n p - z n| ≤ 0 := by rw [←hstage,hz]; simp
  have hs := c.nearBad_subset_score p hp hI.2 z η hc (hloop n hn)
    (s:=θ*c.scale k) (by dsimp [θ]; ring_nf; exact le_rfl)
  simpa only [NearGraph.dev, hrv, hform k n (fun u ↦ (q u : ℝ)), p] using hs

end
end Erdos66.NearStage
