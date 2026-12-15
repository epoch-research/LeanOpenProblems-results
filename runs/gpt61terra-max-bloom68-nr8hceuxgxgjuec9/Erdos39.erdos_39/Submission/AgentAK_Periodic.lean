import Submission.AgentAK_Measurable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A one-parameter periodic small-interval estimate

This is a kernel-checked real-measure estimate for the common slope, not a
postulated random model.  It is intended for the high-suffix certificate;
it does not count prime-product quadruples.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace AgentAK

/-- The event that a real multiple of the random slope is within `δ` of
some integer. -/
def slopeNearInteger (σ δ : ℝ) : Set Slope :=
  {α | ∃ k : ℤ, |σ * α.1 - (k : ℝ)| < δ}

/-- The near-integer event is measurable for every real `σ,δ`. -/
theorem measurableSet_slopeNearInteger (σ δ : ℝ) :
    MeasurableSet (slopeNearInteger σ δ) := by
  have hmeas (k : ℤ) : MeasurableSet {α : Slope | |σ * α.1 - (k : ℝ)| < δ} := by
    have hf : Measurable (fun α : Slope => |σ * α.1 - (k : ℝ)|) := by
      exact ((measurable_subtype_coe.const_mul σ).sub_const (k : ℝ)).abs
    exact measurableSet_lt hf measurable_const
  have heq : slopeNearInteger σ δ = ⋃ k : ℤ, {α : Slope | |σ * α.1 - (k : ℝ)| < δ} := by
    ext α
    simp [slopeNearInteger]
  rw [heq]
  exact MeasurableSet.iUnion hmeas

/-- On our uniform interval, a nonzero frequency `σ` hits a `δ`-neighborhood
of the integers with probability at most `4δ + 256δ/|σ|`.  The bound is
valid even when the slope interval contains fewer than one period. -/
theorem slopeNearInteger_measure_le (σ δ : ℝ) (hσ : 0 < σ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    slopeMeasure (slopeNearInteger σ δ) ≤
      ENNReal.ofReal (4*δ + 256*δ/σ) := by
  let N : ℕ := ⌊σ/32⌋₊ + 2
  let U : ℕ → Set ℝ := fun k => Set.Ioo (((k : ℝ)-δ)/σ) (((k : ℝ)+δ)/σ)
  have hσ32 : 0 ≤ σ/32 := by positivity
  have hfloor := Nat.floor_le hσ32
  have hN : (N : ℝ) ≤ σ/32+2 := by
    dsimp [N]
    push_cast
    linarith
  have hsubset : Subtype.val '' slopeNearInteger σ δ ⊆ ⋃ k ∈ Finset.range N, U k := by
    rintro x ⟨α, hα, rfl⟩
    rcases hα with ⟨k, hk⟩
    have hkabs := abs_lt.mp hk
    have hαlow : (0 : ℝ) ≤ α.1 := by have := α.2.1; norm_num at this ⊢; linarith
    have hαup : α.1 ≤ (1 : ℝ)/32 := α.2.2
    have hprodlo : 0 ≤ σ*α.1 := mul_nonneg hσ.le hαlow
    have hprodup : σ*α.1 ≤ σ/32 := by
      have hh := mul_le_mul_of_nonneg_left hαup hσ.le
      nlinarith only [hh]
    have hkgeR : (-1 : ℝ) < k := by linarith [hkabs.2, hprodlo, hδ1]
    have hkge : (0 : ℤ) ≤ k := by
      have hh : (-1 : ℤ) < k := by exact_mod_cast hkgeR
      omega
    let n : ℕ := k.toNat
    have hnK : (n : ℤ) = k := Int.toNat_of_nonneg hkge
    have hnKR : (n : ℝ) = k := by exact_mod_cast hnK
    have hnltR : (n : ℝ) < (N : ℝ) := by
      have hh := Nat.lt_floor_add_one (σ/32)
      dsimp [N]
      push_cast
      rw [hnKR]
      linarith [hkabs.1, hprodup, hδ1, hh]
    have hnlt : n < N := by exact_mod_cast hnltR
    apply Set.mem_iUnion.mpr
    refine ⟨n, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hnlt, ?_⟩⟩
    have hmem : ((n : ℝ)-δ)/σ < α.1 ∧ α.1 < ((n : ℝ)+δ)/σ := by
      constructor
      · apply (div_lt_iff₀ hσ).2
        rw [hnKR]
        linarith [hkabs.2]
      · apply (lt_div_iff₀ hσ).2
        rw [hnKR]
        linarith [hkabs.1]
    exact hmem
  have hU (k : ℕ) : volume (U k) = ENNReal.ofReal (2*δ/σ) := by
    dsimp [U]
    rw [Real.volume_Ioo]
    congr 1
    field_simp
    ring
  have hNatCast : (N : ℝ≥0∞) ≤ ENNReal.ofReal (σ/32+2) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hN
  have hreal : (64 : ℝ≥0∞) * (ENNReal.ofReal (σ/32+2) * ENNReal.ofReal (2*δ/σ)) =
      ENNReal.ofReal (4*δ + 256*δ/σ) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ σ/32+2)]
    have h64 : (64 : ℝ≥0∞) = ENNReal.ofReal (64 : ℝ) := by norm_num
    rw [h64, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64)]
    congr 1
    field_simp
    ring
  calc
    slopeMeasure (slopeNearInteger σ δ) =
        64 * volume (Subtype.val '' slopeNearInteger σ δ) := by
      rw [slopeMeasure, Measure.smul_apply, smul_eq_mul,
        comap_subtype_coe_apply (show MeasurableSet slopeInterval from measurableSet_Icc)]
    _ ≤ 64 * volume (⋃ k ∈ Finset.range N, U k) :=
      mul_le_mul_right (measure_mono hsubset) _
    _ ≤ 64 * (∑ k ∈ Finset.range N, volume (U k)) :=
      mul_le_mul_right (measure_biUnion_finset_le (Finset.range N) U) _
    _ = 64 * ((N : ℝ≥0∞) * ENNReal.ofReal (2*δ/σ)) := by simp [hU]
    _ ≤ 64 * (ENNReal.ofReal (σ/32+2) * ENNReal.ofReal (2*δ/σ)) := by gcongr
    _ = ENNReal.ofReal (4*δ + 256*δ/σ) := hreal

#print axioms measurableSet_slopeNearInteger
#print axioms slopeNearInteger_measure_le

end AgentAK
