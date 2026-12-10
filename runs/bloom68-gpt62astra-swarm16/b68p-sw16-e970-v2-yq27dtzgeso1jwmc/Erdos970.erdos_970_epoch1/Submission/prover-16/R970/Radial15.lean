import Submission.R970.RadialPair15
import Submission.R970.RadialSum15
import Submission.R970.GraphSlope15

/-! # Whole-word variance of an arbitrary bounded signed sieve polynomial

The interval length `N` may be far smaller than the support cutoff `D`.
The finite population is *one* CRT residue, common to every divisor test.
-/
namespace Erdos970.Radial
open Finset

/-- Raw unweighted score evaluated on the consecutive sites `[0,N)`. -/
def score (N : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ d ∈ S, c d * hits N d a
/-- The score's complete-period mean. -/
noncomputable def main (N : ℕ) (S : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ d ∈ S, c d * ((N : ℝ)/d)

theorem score_mean {N T : ℕ} {S : Finset ℕ} (c : ℕ → ℝ)
    (hT : 0 < T) (hd : ∀ d ∈ S, 0 < d ∧ d ∣ T) :
    (∑ a ∈ range T, score N S c a) / T = main N S c := by
  unfold score main; rw [sum_comm, sum_div]
  apply sum_congr rfl; intro d hm
  rw [← mul_sum, sum_hits N T d hT (hd d hm).1 (hd d hm).2]
  field_simp

/-- Expanding the square preserves all two-class overlaps. -/
theorem variance_score_eq {N T : ℕ} (S : Finset ℕ) (c : ℕ → ℝ) :
    (∑ a ∈ range T, (score N S c a - main N S c)^2) / T =
    ∑ d ∈ S, ∑ e ∈ S, c d*c e * ((∑ a ∈ range T,
      ((hits N d a : ℝ)-(N : ℝ)/d) * ((hits N e a : ℝ)-(N : ℝ)/e)) / T) := by
  let u (d a : ℕ) := (hits N d a : ℝ)-(N : ℝ)/d
  have hsc (a : ℕ) : score N S c a - main N S c = ∑ d ∈ S, c d * u d a := by
    simp [score,main,u,mul_sub,sum_sub_distrib]
  simp_rw [hsc, sq, sum_mul_sum]
  have hw (a d e : ℕ) : (c d*u d a)*(c e*u e a) = (c d*c e)*(u d a*u e a) := by ring
  simp_rw [hw]; rw [sum_comm, sum_div]; apply sum_congr rfl; intro d _
  rw [sum_comm, sum_div]; apply sum_congr rfl; intro e _
  rw [← mul_sum, mul_div_assoc]

/-- Uniform upper, with absolute constant one, for the full population variance of
any bounded signed coefficient family on positive divisors of a common period. -/
theorem variance_score_le {N T D : ℕ} (S : Finset ℕ) (c : ℕ → ℝ) {K : ℝ}
    (hD : 0 < D) (hT : 0 < T) (hs : S ⊆ Icc 1 D)
    (hd : ∀ d ∈ S, d ∣ T) (hK : 0 ≤ K) (hc : ∀ d ∈ S, |c d| ≤ K) :
    (∑ a ∈ range T, (score N S c a-main N S c)^2) / T ≤
      K^2 * N * (1+Real.log D)^3 := by
  rw [variance_score_eq]
  let V (d e : ℕ) := (∑ a ∈ range T, ((hits N d a : ℝ)-(N:ℝ)/d)*
       ((hits N e a : ℝ)-(N:ℝ)/e))/T
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, (K^2 * N) * ((d.gcd e : ℝ)/((d:ℝ)*e)) := by
      apply sum_le_sum; intro d hm; apply sum_le_sum; intro e he
      change (c d*c e)*V d e ≤ _
      have hv := abs_cov_hits_le N T d e hT (mem_Icc.mp (hs hm)).1 (mem_Icc.mp (hs he)).1
        (hd _ hm) (hd _ he)
      calc
        _ ≤ |(c d*c e)*V d e| := le_abs_self _
        _ = |c d| * |c e| * |V d e| := by simp [abs_mul]
        _ ≤ (K*K) * ((N:ℝ)*d.gcd e/((d:ℝ)*e)) :=
          mul_le_mul (mul_le_mul (hc _ hm) (hc _ he) (abs_nonneg _) hK) hv
            (abs_nonneg _) (by positivity)
        _ = _ := by ring
    _ = K^2 * N * (∑ d ∈ S, ∑ e ∈ S, (d.gcd e : ℝ)/((d:ℝ)*e)) := by
      simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (gcd_sum_le_log_cube_of_subset D hD hs hs) (by positivity)

#print axioms variance_score_le
end Erdos970.Radial
