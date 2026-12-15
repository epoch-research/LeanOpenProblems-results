import Submission.GPY.PolyaVinogradov
import Submission.GPY.PrefixHarmonic

/-!
# A finite monotone-weight partial summation bound

A bound for all prefixes of a complex sequence controls its sum against a
nonnegative monotone weight.  This supplies the logarithmic weight needed in
Vaughan's first Type-I term, without an analytic integral or any prime
number theorem.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 1000000

namespace GPY.MonotoneSummation

open GPY.PolyaVinogradov GPY.ScaleBounds

/-- A standard finite Abel bound.  The factor 2 is deliberately nonoptimal. -/
theorem norm_sum_monotone_le (N : ℕ) (a : ℕ → ℂ) (f : ℕ → ℝ)
    (hf : Monotone f) (hf0 : 0 ≤ f 0) (B : ℝ)
    (hB : ∀ n ≤ N, ‖∑ i ∈ Finset.range n, a i‖ ≤ B) :
    ‖∑ i ∈ Finset.range N, f i • a i‖ ≤ 2 * f (N - 1) * B := by
  have hB0 : 0 ≤ B := by simpa using hB 0 (Nat.zero_le N)
  have hfN : 0 ≤ f (N - 1) := hf0.trans (hf (Nat.zero_le _))
  have hfirst : ‖f (N - 1) • ∑ i ∈ Finset.range N, a i‖ ≤ f (N - 1) * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hfN]
    exact mul_le_mul_of_nonneg_left (hB N le_rfl) hfN
  have hdiff (i : ℕ) : 0 ≤ f (i + 1) - f i := sub_nonneg.mpr (hf (by omega))
  have hsum : ‖∑ i ∈ Finset.range (N - 1),
      (f (i + 1) - f i) • ∑ j ∈ Finset.range (i + 1), a j‖ ≤
      (f (N - 1) - f 0) * B := by
    calc
      _ ≤ ∑ i ∈ Finset.range (N - 1),
          ‖(f (i + 1) - f i) • ∑ j ∈ Finset.range (i + 1), a j‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) * B := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hdiff i)]
        apply mul_le_mul_of_nonneg_left _ (hdiff i)
        apply hB
        have := Finset.mem_range.mp hi
        omega
      _ = (f (N - 1) - f 0) * B := by
        rw [← Finset.sum_mul, Finset.sum_range_sub]
  have ht := norm_sub_le (f (N - 1) • ∑ i ∈ Finset.range N, a i)
    (∑ i ∈ Finset.range (N - 1),
      (f (i + 1) - f i) • ∑ j ∈ Finset.range (i + 1), a j)
  rw [Finset.sum_range_by_parts] 
  have hh : (f (N - 1) - f 0) * B ≤ f (N - 1) * B := by
    exact mul_le_mul_of_nonneg_right (sub_le_self _ hf0) hB0
  linarith

/-- The logarithmic weight on the positive integers is nonnegative and
monotone when indexed from zero. -/
theorem monotone_log_succ : Monotone (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ)) := by
  intro a b hab
  apply Real.log_le_log
  · exact_mod_cast (show 0 < a + 1 by omega)
  · exact_mod_cast (show a + 1 ≤ b + 1 by omega)

/-- Explicit Pólya–Vinogradov bound with the extra `log n` weight. -/
theorem primitive_log_prefix_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : 1 < q) (N : ℕ) :
    ‖∑ n ∈ Finset.range N,
        (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * χ ((1 + n : ℕ) : ZMod q)‖ ≤
      2 * logScale N * (Real.sqrt (q : ℝ) * (1 + 2 * (1 + Real.log (q : ℝ)))) := by
  let B : ℝ := Real.sqrt (q : ℝ) * (1 + 2 * (1 + Real.log (q : ℝ)))
  have hB0 : 0 ≤ B := by
    have hl := Real.log_natCast_nonneg q
    dsimp [B]
    positivity
  have hprefix (n : ℕ) (hn : n ≤ N) :
      ‖∑ i ∈ Finset.range n, χ ((1 + i : ℕ) : ZMod q)‖ ≤ B :=
    primitive_character_interval_le χ hχ hq n 1
  have h := norm_sum_monotone_le N (fun n => χ ((1 + n : ℕ) : ZMod q))
    (fun n => Real.log ((n + 1 : ℕ) : ℝ)) monotone_log_succ (by norm_num) B hprefix
  have hlog : Real.log (((N - 1) + 1 : ℕ) : ℝ) ≤ logScale N := by
    by_cases hN : N = 0
    · subst N
      simp [logScale]
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
      rw [Nat.sub_add_cancel hN1]
      dsimp [logScale]
      linarith
  have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2)) hB0
  calc
    _ = ‖∑ n ∈ Finset.range N,
        Real.log ((n + 1 : ℕ) : ℝ) • χ ((1 + n : ℕ) : ZMod q)‖ := by
          simp only [RCLike.real_smul_eq_coe_mul]
          rfl
    _ ≤ _ := h.trans hbound

#print axioms norm_sum_monotone_le
#print axioms primitive_log_prefix_le

end GPY.MonotoneSummation
