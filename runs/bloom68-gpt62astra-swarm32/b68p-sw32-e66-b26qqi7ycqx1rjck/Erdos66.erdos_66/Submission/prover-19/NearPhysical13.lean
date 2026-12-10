import Submission.CanonicalNear
import Submission.ChosenMeans16
import Submission.Production
import Submission.NearHeavy

/-! # Independent physical-row applicator for the production chart

No extra centering, normalization, marked-mass, or matrix cap assumptions.
The supplied coarse, fine, and loop certificates are for this same system.
-/
namespace Erdos66.NearMean13

open Roll NearRows Filter Finset WindowProduct
open scoped Topology

noncomputable abbrev chart (a : Production.System) := a.chart Production.reserve
noncomputable abbrev prob (a : Production.System) := Activity.unitProb (chart a) Kernel.model
noncomputable abbrev rowCap (a : Production.System) (k : ℕ) : ℝ :=
  2 ^ (maxWidth (a.level k) + 1)

/-- The deterministic independent-activation baseline has exactly the center used in f315. -/
theorem baseline_eq_center (a : Production.System) (n : ℕ) :
    baseline (chart a) ((chart a).stage n) n (fun u => (prob a u : ℝ)) =
      a.center16 Production.reserve n :=
  HeavyKeys.baseline_eq_fakeMean _ _ n

/-- All five physical fields of `Rows`, at heavy threshold 2 and the doubled oriented cap. -/
theorem stage_rows (a : Production.System) :
    NearStage.Rows (chart a) (prob a) (V (chart a)) (matrix (chart a)) (rowCap a) 2 := by
  let c := chart a
  let p : Key → ℝ := fun u => prob a u
  have hc : HeavyKeys.LocalCaps c (HeavyKeys.tileRaw a.tile) :=
    HeavyKeys.localCaps_of_tiles a.tile (fun j => (a.supplied j).good) (fun _ => rfl)
  have width {i k : ℕ} (hi : i ≤ k) : (c.active i).card ≤ maxWidth (a.level k) :=
    ((a.card_active_le Production.reserve i).trans (Production.width_ok _)).trans
      (mono_maxWidth (a.level_mono hi))
  have stage_eq {k n : ℕ} (hn : n ∈ c.window k) : c.stage n = k :=
    (c.stage_eq_iff ((c.place_pos k).trans_le (mem_Ico.mp hn).1)).2 (mem_Ico.mp hn)
  have hm := a.uniform_deterministic_means (C := Production.reserve) (by decide)
  refine ⟨.of_forall (fun k n _ => matrix_diag c k n),
    .of_forall (fun k n _ => matrix_nonneg c k n), ?_, ?_, ?_⟩
  · apply Filter.Eventually.of_forall
    intro k n _ i j
    calc
      _ ≤ 2 * ((2 ^ maxWidth (a.level k) : ℕ) : ℝ) :=
        matrix_le_of_W_le_nat c k n i j
          (HeavyKeys.W_uniform hc (width (Nat.sub_le k 1)) (width (le_refl k)) i.property)
      _ = rowCap a k := by simp only [rowCap, pow_succ, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  · refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [hm.1] with k hk n hn
    calc
      _ = NearScalar.mean (p ∘ Subtype.val) (p ∘ Subtype.val) (matrix c k n) :=
        (scalar_mean_eq_form ..).symm
      _ ≤ baseline c k n p := mean_matrix_le_baseline c k n (mem_Ico.mp hn).2 p
      _ = a.center16 Production.reserve n := by rw [← stage_eq hn]; exact baseline_eq_center a n
      _ ≤ 1 * c.scale k := by rw [one_mul]; exact hk n hn
  · intro A _ η hη
    filter_upwards [hm.2 A hη] with k hk n hn
    have heavy_le : CutMasks.form (NearUniform.heavy 2 (matrix c k n)) (p ∘ Subtype.val) ≤
        a.marked16 Production.reserve n := calc
      _ = HeavyKeys.heavyCost c k n p := form_heavy_matrix c k n p
      _ ≤ _ := by
        rw [← stage_eq hn]
        exact HeavyKeys.heavyCost_le_fakeMean hc p (fun u => (prob a u).2.1) n
    exact (mul_le_mul_of_nonneg_right heavy_le (Real.exp_pos _).le).trans (hk n hn)

/-- Exact terminal applicator. Only the three separately supplied chart certificates remain. -/
theorem near_ok_of (a : Production.System) {Ctx : ℕ → Type*}
    (co : NearStage.Coarse (chart a) (prob a) (V (chart a)) (matrix (chart a)) (rowCap a) Ctx)
    (fi : NearStage.Fine (chart a) (V (chart a)) (matrix (chart a)))
    (hl : ∀ θ > (0 : ℝ), ∀ᶠ k in atTop, ∀ n ∈ (chart a).window k,
      loops (chart a) k n ≤ θ * (chart a).scale k) :
    ∀ η > (0 : ℝ), Summable fun k => (Chart.maskLaw (prob a)).real
      (⋃ n ∈ (chart a).window k, (chart a).nearBad (a.center16 Production.reserve) η k n) :=
  NearStage.near_summable (chart a) (prob a) (rowCap a) (a.center16 Production.reserve)
    co fi (stage_rows a) (baseline_eq_center a) hl

end Erdos66.NearMean13
