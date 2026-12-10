import Submission.StarWindowMatrixFiniteLaw

/-!
# Finite scalar iteration of the proved moment recurrences

This algebraic module records the sharper coefficients `100/3,103/2` and
the convenient rounded envelope `40,60`. Variance proxies may vanish.
-/

set_option maxHeartbeats 0
open scoped BigOperators
noncomputable section
namespace StarWindowMatrix

/-- Deterministic cumulative conditional-variance proxy through a finite time. -/
def varianceSum (v : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, v j

@[simp] lemma varianceSum_zero (v : ℕ → ℝ) : varianceSum v 0 = 0 := by
  simp [varianceSum]

lemma varianceSum_succ (v : ℕ → ℝ) (n : ℕ) :
    varianceSum v (n + 1) = varianceSum v n + v n := Finset.sum_range_succ ..

lemma varianceSum_nonneg (v : ℕ → ℝ) (n : ℕ) (hv : ∀ j < n, 0 ≤ v j) :
    0 ≤ varianceSum v n := by
  exact Finset.sum_nonneg fun j hj => hv j (Finset.mem_range.mp hj)

/-- Purely algebraic simultaneous iteration; no probabilistic conclusion is a hypothesis. -/
theorem scalar_moment_recurrence (a b c v : ℕ → ℝ) (d R : ℝ) (hd : 0 ≤ d) (n : ℕ)
    (hv : ∀ j < n, 0 ≤ v j) (ha0 : a 0 ≤ 0) (hb0 : b 0 ≤ 0) (hc0 : c 0 ≤ 0)
    (ha : ∀ j < n, a (j + 1) ≤ a j + d * v j)
    (hb : ∀ j < n, b (j + 1) ≤ b j + 8 * v j * a j + 3 * R ^ 2 * v j * d)
    (hc : ∀ j < n, c (j + 1) ≤ c j + 25 * v j * b j +
      28 * R ^ 2 * v j * a j + 4 * R ^ 4 * v j * d) :
    a n ≤ d * varianceSum v n ∧
    b n ≤ d * (4 * varianceSum v n ^ 2 + 3 * R ^ 2 * varianceSum v n) ∧
    c n ≤ d * ((100 / 3 : ℝ) * varianceSum v n ^ 3 +
      (103 / 2 : ℝ) * R ^ 2 * varianceSum v n ^ 2 + 4 * R ^ 4 * varianceSum v n) := by
  induction n with
  | zero => simpa using And.intro ha0 (And.intro hb0 hc0)
  | succ n ih =>
    have hvn := hv n (Nat.lt_succ_self n)
    have hvprev : ∀ j < n, 0 ≤ v j := fun j hj => hv j (Nat.lt_trans hj (Nat.lt_succ_self n))
    obtain ⟨haN, hbN, hcN⟩ := ih hvprev
      (fun j hj => ha j (Nat.lt_trans hj (Nat.lt_succ_self n)))
      (fun j hj => hb j (Nat.lt_trans hj (Nat.lt_succ_self n)))
      (fun j hj => hc j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    have hV := varianceSum_nonneg v n hvprev
    rw [varianceSum_succ]
    refine ⟨?_, ?_, ?_⟩
    · have h := ha n (Nat.lt_succ_self n)
      nlinarith
    · have h := hb n (Nat.lt_succ_self n)
      have hmul := mul_le_mul_of_nonneg_left haN (show 0 ≤ 8 * v n by positivity)
      have hextra : 0 ≤ 4 * d * v n ^ 2 := by positivity
      nlinarith
    · have h := hc n (Nat.lt_succ_self n)
      have hm4 := mul_le_mul_of_nonneg_left hbN (show 0 ≤ 25 * v n by positivity)
      have hm2 := mul_le_mul_of_nonneg_left haN (show 0 ≤ 28 * R ^ 2 * v n by positivity)
      have he1 : 0 ≤ 100 * d * varianceSum v n * v n ^ 2 := by positivity
      have he2 : 0 ≤ (100 / 3 : ℝ) * d * v n ^ 3 := by positivity
      have he3 : 0 ≤ (103 / 2 : ℝ) * d * R ^ 2 * v n ^ 2 := by positivity
      nlinarith

/-- Rounded fixed-sixth-moment envelope used by matrix consumers. -/
lemma sixth_envelope_round {d R V : ℝ} (hd : 0 ≤ d) (hV : 0 ≤ V) :
    d * ((100 / 3 : ℝ) * V ^ 3 + (103 / 2 : ℝ) * R ^ 2 * V ^ 2 + 4 * R ^ 4 * V) ≤
      d * (40 * V ^ 3 + 60 * R ^ 2 * V ^ 2 + 4 * R ^ 4 * V) := by
  apply mul_le_mul_of_nonneg_left _ hd
  have h1 : 0 ≤ V ^ 3 := by positivity
  have h2 : 0 ≤ R ^ 2 * V ^ 2 := by positivity
  nlinarith

end StarWindowMatrix
