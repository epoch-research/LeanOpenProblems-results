import Submission.CanonicalNear
import Submission.Production
import Submission.ChosenMeans16
import Submission.NearHeavy

/-! Construct the row certificate from the physical multiplicities and two stage-wide bounds. -/
namespace Erdos66.Roll.HeavyKeys
open Erdos66 Erdos66.Roll Erdos66.NearRows Finset Filter MeasureTheory
open scoped Topology

private theorem real_stage_of_window (c : Chart) {k n : ℕ} (hn : n ∈ c.window k) : c.stage n = k :=
  (c.stage_eq_iff ((c.place_pos k).trans_le (mem_Ico.mp hn).1)).mpr (mem_Ico.mp hn)

/-- The row certificate obtained from a stage-uniform total-mean bound, an exponentially tilted
marked-mean bound, and uniform selected-slot width. -/
theorem rows_of_envelopes (c : Chart) (q : Key → unitInterval) (d : ℕ → ℕ) {raw : ℕ → ℕ → ℕ}
    (hc : HeavyKeys.LocalCaps c raw)
    (hd : ∀ᶠ k in atTop, (c.active (k-1)).card ≤ d k ∧ (c.active k).card ≤ d k)
    (hM : ∃ B ≥ (0 : ℝ), ∀ᶠ k in atTop, ∀ n ∈ c.window k,
      Frozen.fakeMean c (fun u ↦ (q u : ℝ)) (fun _ _ ↦ 1) n ≤ B*c.scale k)
    (hH : ∀ A > (0 : ℝ), ∀ h > (0 : ℝ), ∀ᶠ k in atTop, ∀ n ∈ c.window k,
      Frozen.fakeMean c (fun u ↦ (q u : ℝ)) (ChartMean.heavyFlag c raw) n *
        Real.exp (A * (2 : ℝ)^(d k+1)) ≤ h*c.scale k) :
    NearStage.Rows c q (V c) (matrix c) (fun k ↦ (2 : ℝ)^(d k+1)) 2 := by
  let p : Key → ℝ := fun u ↦ q u
  refine ⟨.of_forall (fun k n _ ↦ matrix_diag c k n),
    .of_forall (fun k n _ ↦ matrix_nonneg c k n), ?_, ?_, ?_⟩
  · filter_upwards [hd] with k hk
    intro n _ u v
    have h := matrix_le_of_W_le_nat c k n u v (HeavyKeys.W_uniform hc hk.1 hk.2 u.property)
    simpa [Nat.cast_pow, pow_succ, mul_comm] using h
  · obtain ⟨B,hB,hm⟩ := hM
    refine ⟨B,hB,?_⟩
    filter_upwards [hm] with k hk
    intro n hn
    calc
      _ ≤ baseline c k n p := (form_matrix c k n p).trans_le ((mean_matrix c k n p).symm.trans_le
        (mean_matrix_le_baseline c k n (mem_Ico.mp hn).2 p))
      _ = _ := by simpa only [real_stage_of_window c hn] using HeavyKeys.baseline_eq_fakeMean c p n
      _ ≤ _ := hk n hn
  · intro A hA h hh
    filter_upwards [hH A hA h hh] with k hk
    intro n hn
    have he : CutMasks.form (NearUniform.heavy 2 (matrix c k n)) (fun i : V c k ↦ p i) =
        HeavyKeys.heavyCost c k n p := form_heavy_matrix c k n p
    have hle := HeavyKeys.heavyCost_le_fakeMean hc p (fun u ↦ (q u).property.1) n
    rw [real_stage_of_window c hn] at hle
    exact (mul_le_mul_of_nonneg_right (he.trans_le hle) (Real.exp_nonneg _)).trans (hk n hn)

open WindowProduct

/-- The production chart satisfies the complete near-row hypotheses, including the
amplified exceptional weighted mass at each fixed positive tilt. -/
theorem production_rows (a : Production.System) :
    let c := a.chart Production.reserve
    NearStage.Rows c (Activity.unitProb c Kernel.model) (V c) (matrix c)
      (fun k => (2 : ℝ) ^ (maxWidth (a.level k) + 1)) 2 := by
  let C := Production.reserve
  let c := a.chart C
  have hcap : LocalCaps c (tileRaw a.tile) :=
    localCaps_of_tiles a.tile (fun j => (a.supplied j).good) (fun _ => rfl)
  have widths (k : ℕ) : (c.active k).card ≤ maxWidth (a.level k) :=
    (a.card_active_le C k).trans (Production.width_ok _)
  have means := a.uniform_deterministic_means (C:=C) (by decide)
  apply rows_of_envelopes c (Activity.unitProb c Kernel.model) (fun k => maxWidth (a.level k)) hcap
  · exact .of_forall fun k => ⟨(widths (k-1)).trans (mono_maxWidth (a.level_mono (Nat.sub_le ..))), widths k⟩
  · refine ⟨1,zero_le_one,?_⟩
    filter_upwards [means.1] with k hk n hn
    exact (hk n hn).trans_eq (one_mul (c.scale k)).symm
  · exact fun A _ η hη => means.2 A hη

end Erdos66.Roll.HeavyKeys
