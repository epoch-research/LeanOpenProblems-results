import Submission.Majorant
import Submission.Reduction

/-!
# The order of the divisor sum

The small-divisor majorant gives a uniform upper bound of the right order
in every degree. Together with the positive small-divisor asymptotic this
gives compactness away from zero of the normalized sums.
-/

noncomputable section
open Filter Finset Polynomial Real
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975

variable {f : ℤ[X]}

lemma polyVal_bound_uniform (hd : f.natDegree ≠ 0) (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, polyVal f n ≤ N ^ (f.natDegree + 1) := by
  obtain ⟨C, -, hC⟩ := polyVal_bound hd hpos
  obtain ⟨M,hM⟩ := eventually_atTop.mp hC
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop ((Iic M).sup (polyVal f))]
    with N h₁ h₂
  intro n hn
  rcases le_total n M with h|h
  · exact ((le_sup (f := polyVal f) (mem_Iic.mpr h)).trans h₂).trans
      (Nat.le_self_pow (by omega) N)
  · rw [pow_succ']
    exact (hM n h).trans (Nat.mul_le_mul h₁ (Nat.pow_le_pow_left hn _))

/-- Majorization by a constant times the logarithmic small-modulus root sum. -/
lemma tauSum_upper (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, tauSum f N ≤ C * N * logRoots f N := by
  let k := f.natDegree + 1
  obtain ⟨B,hB,hmajor⟩ := divisor_majorant k
  obtain ⟨D,hD,hweight⟩ := divWeight_mean f hd hi k
  refine ⟨2 * B * D, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℕ), polyVal_bound_uniform hd hpos] with N hN h
  calc
    _ ≤ ∑ n ∈ Iic N, B * ∑ d ∈ (polyVal f n).divisors with d ≤ N, divWeight k N d :=
      sum_le_sum fun n hn => hmajor _ N hN (h n (mem_Iic.mp hn))
    _ ≤ B * (2 * N * (D * logRoots f N)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((weighted_small_bound f N _ (divWeight_nonneg k N)).trans
        (mul_le_mul_of_nonneg_left (hweight N hN) (by positivity))) hB.le
    _ = _ := by ring

/-- Upper and lower bounds of the expected order, for arbitrary degree. -/
theorem tauSum_order (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    ∃ a b : ℝ, 0 < a ∧ ∀ᶠ N in atTop, tauSum f N / scale N ∈ Set.Icc a b := by
  obtain ⟨C,hC,h⟩ := tauSum_upper hd hi hpos
  obtain ⟨c,hc,hm⟩ := rho_mean f hd hi
  refine ⟨c / 2, C * (c + 1), by positivity, ?_⟩
  filter_upwards [h, (half_mean hm hpos).eventually_const_le (half_lt_self hc),
    (tendsto_logRoots f hm).eventually_lt_const (lt_add_one c),
    eventually_gt_atTop (0 : ℕ)] with N hu hl hu' hN
  refine ⟨hl.trans (div_le_div_of_nonneg_right ?_ (scale_nonneg _)), ?_⟩
  · exact sum_le_sum fun _ _ => Nat.cast_le.mpr (smallDiv_le ..)
  · refine (div_le_div_of_nonneg_right hu (scale_nonneg N)).trans ?_
    rw [scale, mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (show (N : ℝ) ≠ 0 by positivity)]
    exact mul_le_mul_of_nonneg_left hu'.le hC

/-- Every sequence of arguments going to infinity has a further subsequence
along which the normalized divisor sum converges to a positive constant. -/
theorem tauSum_subseq (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    ∃ c : ℝ, 0 < c ∧ ∃ v : ℕ → ℕ, StrictMono v ∧
      Tendsto (fun n => tauSum f (u (v n)) / scale (u (v n))) atTop (𝓝 c) := by
  obtain ⟨a,b,ha,h⟩ := tauSum_order hd hi hpos
  obtain ⟨c,hc,v,hv,ht⟩ := isCompact_Icc.tendsto_subseq' (hu.eventually h).frequently
  exact ⟨c,ha.trans_le hc.1,v,hv,ht⟩

end Erdos975
