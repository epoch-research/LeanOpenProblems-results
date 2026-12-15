import Submission.Setup

/-!
# Splitting a twisted divisor sum

For a single divisor we separate the sum over multiples, reindexed by the
cofactor, from the centering term. We use the same identity on dyadic intervals
and on initial segments.
-/

noncomputable section
namespace ET.DP
open Finset

/-- Twisted centered divisibility test. -/
def coeff (d : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  ((if d ∣ n then 1 else 0) - 1 / (d : ℂ)) * z^n

/-- Contribution of one divisor, without its weight or the normalization. -/
def part (N : ℝ) (z : ℂ) (t : ℤ) (d : ℕ) : ℂ :=
  ∑ n ∈ dyad N, chi t n * coeff d z n

lemma norm_dp_le (N : ℝ) (s : Finset ℕ) {w : ℕ → ℝ} (hw : ∀ d ∈ s, |w d| ≤ 1)
    (z : ℂ) (t : ℤ) :
    ‖dp (dyad N) (twist (divSum s w) z) t‖ ≤ ∑ d ∈ s, ‖part N z t d‖ := by
  have he : dp (dyad N) (twist (divSum s w) z) t =
      ∑ d ∈ s, (w d : ℂ) * part N z t d := by
    simp only [dp, twist, divSum, Complex.ofReal_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [part, mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases h : d ∣ n <;> simp [coeff, h] <;> ring
  rw [he]
  refine norm_sum_le_of_le _ fun d hd ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw d hd)

lemma sum_coeff {S T : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (h : ∀ m, m ∈ T ↔ d*m ∈ S) (z : ℂ) (f : ℕ → ℂ) :
    (∑ n ∈ S, f n * coeff d z n) =
      (∑ m ∈ T, z^(d*m) * f (d*m)) - (∑ n ∈ S, z^n * f n) / d := by
  have he (n : ℕ) : f n * coeff d z n =
      (if d ∣ n then z^n * f n else 0) - z^n * f n / d := by
    unfold coeff
    split <;> ring
  simp_rw [he]
  rw [sum_sub_distrib, ← sum_div, ← sum_filter]
  congr 1
  symm
  refine sum_bij (fun m _ ↦ d*m) (fun m hm ↦ mem_filter.mpr ⟨(h m).mp hm, dvd_mul_right d m⟩)
    (fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hd he) ?_ (fun _ _ ↦ rfl)
  intro n hn
  obtain ⟨hn, ⟨m, rfl⟩⟩ := mem_filter.mp hn
  exact ⟨m, (h m).mpr hn, rfl⟩

lemma part_eq {N : ℝ} (hN : 0 ≤ N) {d : ℕ} (hd : 0 < d) (z : ℂ) (t : ℤ) :
    part N z t d = chi t d * (∑ m ∈ dyad (N / d), (z^d)^m * chi t m) -
      (∑ n ∈ dyad N, z^n * chi t n) / d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have he (m : ℕ) : m ∈ dyad (N / d) ↔ d*m ∈ dyad N := by
    rw [mem_dyad (by positivity), mem_dyad hN, Nat.cast_mul, div_lt_iff₀ hd',
      ← mul_div_assoc, le_div_iff₀ hd', mul_comm (d : ℝ)]
  rw [part, sum_coeff hd he, mul_sum]
  congr 1
  refine sum_congr rfl fun m hm ↦ ?_
  rw [pow_mul, chi_mul t hd.ne' (pos_of_mem_dyad hm).ne', mul_left_comm]

end ET.DP
