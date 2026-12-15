import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Joint representatives of continuous real `L²` families

A countable dense parameter grid approximates the `L²` orbit with uniform
geometric errors. A Borel limsup of the chosen representatives agrees with
the `L²` class almost everywhere at **each fixed** parameter. This statement
does not assert a common null set for the uncountable parameter space.
-/

namespace HN.Regularize.Factor

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- The index of the first successful test. -/
def firstTest {T : Type*} {U : ℕ → Set T} (h : ∀ t, ∃ n, t ∈ U n) (t : T) : ℕ := by
  classical
  exact Nat.find (h t)

/-- The first successful test from a countable measurable search is measurable. -/
theorem measurable_natFind {T : Type*} [MeasurableSpace T] {U : ℕ → Set T}
    (hU : ∀ n, MeasurableSet (U n)) (h : ∀ t, ∃ n, t ∈ U n) :
    Measurable (firstTest h) := by
  classical
  refine measurable_to_countable' (f := firstTest h) fun n => ?_
  have he : firstTest h ⁻¹' ({n} : Set ℕ) = U n \ ⋃ k : {k : ℕ // k < n}, U k := by
    ext t
    simp only [mem_preimage, mem_singleton_iff, firstTest, Nat.find_eq_iff, Set.mem_sdiff, mem_iUnion, not_exists,
      Subtype.forall]
  rw [he]
  exact (hU n).diff (MeasurableSet.iUnion fun k => hU k)

private def dyadic (n : ℕ) : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ n

private theorem dyadic_pos (n : ℕ) : 0 < dyadic n := by
  simp only [dyadic]
  positivity

private theorem tendsto_dyadic : Tendsto (fun n => (dyadic n : ℝ)) atTop (𝓝 0) := by
  simp only [dyadic, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

private theorem measure_large_dist_le (f g : Lp ℝ 2 μ) (n : ℕ)
    (hfg : dist f g ≤ (dyadic n : ℝ)^2) :
    μ {z | (dyadic n : ℝ) ≤ dist (f z) (g z)} ≤ (dyadic n : ℝ≥0∞)^2 := by
  let ε := dyadic n
  have hset : {z | (ε : ℝ) ≤ dist (f z) (g z)} =ᵐ[μ] {z | (ε : ℝ≥0∞) ≤ ‖(f - g) z‖₊} := by
    rw [eventuallyEq_set]
    filter_upwards [Lp.coeFn_sub f g] with z hz
    simp only [hz, Pi.sub_apply, ENNReal.coe_le_coe, dist_eq_norm]
    rfl
  have h := Lp.mul_meas_ge_le_pow_enorm' (f - g) (by norm_num) (by norm_num) (ε : ℝ≥0∞)
  have ht : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [ht, ← measure_congr hset] at h
  simp only [ENNReal.rpow_ofNat] at h
  have hnorm : ENNReal.ofReal ‖f - g‖ ≤ (ε : ℝ≥0∞)^2 := by
    rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, ← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal hfg
  have hpos : (ε : ℝ≥0∞)^2 ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast (dyadic_pos n).ne')
  have hfin : (ε : ℝ≥0∞)^2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  apply (ENNReal.mul_le_mul_iff_left hpos hfin).mp
  rw [mul_comm (μ _), ← pow_two ((ε : ℝ≥0∞)^2)]
  exact h.trans (pow_le_pow_left' hnorm 2)

/-- A real `L²` continuum over a separable parameter space has jointly measurable
representatives, with equality in every `L²` section. No finiteness of `μ` is needed. -/
theorem exists_jointRepresentative {T : Type*} [TopologicalSpace T] [SeparableSpace T] [Nonempty T]
    [MeasurableSpace T] [OpensMeasurableSpace T] {v : T → Lp ℝ 2 μ} (hv : Continuous v) :
    ∃ W : T × S → ℝ, Measurable W ∧ ∀ t : T, (fun z => W (t, z)) =ᵐ[μ] v t := by
  classical
  let d := denseSeq T
  let U (n k : ℕ) : Set T := {t | dist (v (d k)) (v t) < (dyadic n : ℝ)^2}
  have hU (n k : ℕ) : IsOpen (U n k) := isOpen_lt (continuous_const.dist hv) continuous_const
  have hcover (n : ℕ) (t : T) : ∃ k, t ∈ U n k := by
    have hpos : 0 < (dyadic n : ℝ)^2 := pow_pos (NNReal.coe_pos.mpr (dyadic_pos n)) _
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (denseRange_denseSeq T).inter_nhds_nonempty
      (hv.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (v t) hpos))
    exact ⟨k, hk⟩
  let k (n : ℕ) : T → ℕ := firstTest (hcover n)
  have hk (n : ℕ) : Measurable (k n) := measurable_natFind (fun j => (hU n j).measurableSet) (hcover n)
  let A (n : ℕ) (p : T × S) : ℝ := v (d (k n p.1)) p.2
  have hA (n : ℕ) : Measurable (A n) := by
    have hm : Measurable (fun p : ℕ × S => v (d p.1) p.2) :=
      measurable_from_prod_countable_right (fun j => (Lp.stronglyMeasurable (v (d j))).measurable)
    exact hm.comp (((hk n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun p => limsup (fun n => A n p) atTop, Measurable.limsup hA, fun t => ?_⟩
  let D (n : ℕ) : Set S := {z | (dyadic n : ℝ) ≤ dist (A n (t, z)) (v t z)}
  have hD (n : ℕ) : μ (D n) ≤ (dyadic n : ℝ≥0∞)^2 :=
    measure_large_dist_le (v (d (k n t))) (v t) n (le_of_lt (Nat.find_spec (hcover n t)))
  have hD' (n : ℕ) : μ (D n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    have he : (dyadic n : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ ^ n := by simp [dyadic, ENNReal.coe_inv, ENNReal.inv_pow]
    rw [← he]
    have hle : (dyadic n : ℝ≥0∞) ≤ 1 := by rw [he]; exact pow_le_one₀ (by simp) (by simp)
    exact (hD n).trans (by rw [pow_two]; exact mul_le_of_le_one_right' hle)
  have hs : (∑' n, μ (D n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hD')
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem hs] with z hz
  have hlim : Tendsto (fun n => A n (t, z)) atTop (𝓝 (v t z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (hz.mono fun n hn => (lt_of_not_ge hn).le) tendsto_dyadic
  exact hlim.limsup_eq

end

end HN.Regularize.Factor
