import Submission.Erdos975SourceAudit

/-!
# Convolution transfer from an arbitrary arithmetic mean

A convergent normalized summatory function is automatically bounded at all
real cutoffs after the natural-floor interpolation.  Therefore any absolutely
summable Dirichlet-convolution weight transfers its mean.  No sign,
multiplicativity or ideal-counting hypothesis is needed.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975ArithmeticMeanTransfer

open Erdos975SourceAudit

noncomputable def arithmeticSum (g : ArithmeticFunction ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N, g n

noncomputable def arithmeticRatio (g : ArithmeticFunction ℝ) (t : ℝ) : ℝ :=
  arithmeticSum g ⌊t⌋₊ / t

lemma arithmeticRatio_tendsto (g : ArithmeticFunction ℝ) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦ arithmeticSum g N / (N : ℝ)) atTop (𝓝 C)) :
    Tendsto (arithmeticRatio g) atTop (𝓝 C) := by
  have h₁ := hmean.comp (tendsto_nat_floor_atTop (α := ℝ))
  have h₂ := tendsto_nat_floor_div_atTop (R := ℝ)
  have h : Tendsto (fun t : ℝ ↦
      (arithmeticSum g ⌊t⌋₊ / (⌊t⌋₊ : ℝ)) * ((⌊t⌋₊ : ℝ) / t))
      atTop (𝓝 C) := by simpa using h₁.mul h₂
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hn : (⌊t⌋₊ : ℝ) ≠ 0 := by
    have hfloor : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
    exact Nat.cast_ne_zero.mpr (by omega)
  dsimp [arithmeticRatio]
  field_simp

/-- Natural-cutoff convergence supplies a uniform bound even when the
coefficients are signed. -/
lemma arithmeticRatio_bounded (g : ArithmeticFunction ℝ) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦ arithmeticSum g N / (N : ℝ)) atTop (𝓝 C)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 1, ‖arithmeticRatio g t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hmean).exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ ⟨0, rfl⟩)
  refine ⟨M, hM0, ?_⟩
  intro t ht
  have hn : (⌊t⌋₊ : ℝ) ≠ 0 := by
    have hfloor : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
    exact Nat.cast_ne_zero.mpr (by omega)
  have hf := Nat.floor_le (show 0 ≤ t by linarith)
  have htpos : 0 < t := by linarith
  have hratio : 0 ≤ (⌊t⌋₊ : ℝ) / t ∧ (⌊t⌋₊ : ℝ) / t ≤ 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) htpos.le, (div_le_one htpos).mpr hf⟩
  have heq : arithmeticRatio g t =
      (arithmeticSum g ⌊t⌋₊ / (⌊t⌋₊ : ℝ)) * ((⌊t⌋₊ : ℝ) / t) := by
    dsimp [arithmeticRatio]
    field_simp
  rw [heq, norm_mul]
  have hnorm : ‖(⌊t⌋₊ : ℝ) / t‖ = (⌊t⌋₊ : ℝ) / t := by
    rw [Real.norm_eq_abs, abs_of_nonneg hratio.1]
  rw [hnorm]
  calc
    ‖arithmeticSum g ⌊t⌋₊ / (⌊t⌋₊ : ℝ)‖ * ((⌊t⌋₊ : ℝ) / t)
        ≤ M * ((⌊t⌋₊ : ℝ) / t) :=
          mul_le_mul_of_nonneg_right (hM _ ⟨⌊t⌋₊, rfl⟩) hratio.1
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left hratio.2 hM0
    _ = M := mul_one _

/-- Transfer a natural-cutoff mean through a Dirichlet convolution. -/
theorem arithmetic_convolution_mean (g h : ArithmeticFunction ℝ) (C : ℝ)
    (hmean : Tendsto (fun N : ℕ ↦ arithmeticSum g N / (N : ℝ)) atTop (𝓝 C))
    (habs : Summable (fun n : ℕ ↦ ‖h n / (n : ℝ)‖)) :
    Tendsto (fun N : ℕ ↦ arithmeticSum (h * g) N / (N : ℝ)) atTop
      (𝓝 ((∑' n : ℕ, h n / (n : ℝ)) * C)) := by
  obtain ⟨M, hM, hbound⟩ := arithmeticRatio_bounded g C hmean
  have htransfer := transferSum_tendsto (fun n : ℕ ↦ h n / (n : ℝ))
    (arithmeticRatio g) C M (by simp) habs (arithmeticRatio_tendsto g C hmean) hM hbound
  have ht := htransfer.comp tendsto_natCast_atTop_atTop
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Function.comp_apply, transferSum, Nat.floor_natCast, arithmeticSum]
  rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_Ioc.mp hn).1.ne'
  unfold arithmeticRatio arithmeticSum
  rw [Nat.floor_div_natCast, Nat.floor_natCast]
  field_simp

#print axioms arithmeticRatio_bounded
#print axioms arithmetic_convolution_mean
end Erdos975ArithmeticMeanTransfer
