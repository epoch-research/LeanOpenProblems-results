import Submission.WalkSetup

/-!
# A trace bound for balanced transitions

Balance makes a matrix self-adjoint for the weighted sum. Squaring the
bilinear form thus doubles the walk length. At the last step we apply
Cauchy–Schwarz on pairs of vertices to get a trace.
-/

noncomputable section
namespace ET
open Finset

namespace BA
open Walk

/-- Weighted Cauchy–Schwarz with a multiplier of absolute value at most one.
Writing the square as `m i * v i` avoids divisions by the weights. -/
lemma weighted_cs {ι : Type*} [Fintype ι] {m u v w : ι → ℝ}
    (hm : ∀ i, 0 < m i) (hu : ∀ i, (u i)^2 = m i * v i) (hw : ∀ i, |w i| ≤ 1) :
    |∑ i, u i * w i|^2 ≤ (∑ i, m i) * ∑ i, v i := by
  rw [sq_abs]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ ↦ (hm i).le) ?_ ?_
  · exact fun i _ ↦ nonneg_of_mul_nonneg_right ((sq_nonneg _).trans_eq (hu i)) (hm i)
  · intro i _
    rw [mul_pow, ← hu i]
    exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hw i))

variable {V : Type*} [Fintype V] {μ : V → ℝ} {A : Matrix V V ℝ} {f g : V → ℝ}

lemma bil_mulVec (μ : V → ℝ) (A : Matrix V V ℝ) (f g : V → ℝ) :
    bil μ A f g = ∑ i, μ i * A.mulVec g i * f i := by
  simp only [bil, Matrix.mulVec_apply_eq_sum, mul_sum, mul_left_comm, mul_comm]

lemma bil_symm (hb : Balanced μ A) (f g : V → ℝ) :
    bil μ A f g = bil μ A g f := by
  unfold bil
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [mul_right_comm (μ j) (f j), hb j i]
  ac_rfl

variable [DecidableEq V]

lemma balanced_sq (hb : Balanced μ A) : Balanced μ (A^2) := by
  intro i j
  simp only [sq, Matrix.mul_apply, mul_sum, ← mul_assoc]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [hb i a, hb j a, mul_right_comm]

lemma bil_sq (hb : Balanced μ A) (g : V → ℝ) :
    bil μ (A^2) g g = ∑ i, μ i * (A.mulVec g i)^2 := by
  rw [sq A, bil_mulVec, ← Matrix.mulVec_mulVec, ← bil_mulVec, bil_symm hb, bil_mulVec]
  simp only [sq, mul_assoc]

/-- Cauchy–Schwarz in the first vertex doubles the length of the walk. -/
lemma bil_step (hμ : ∀ i, 0 < μ i) (hb : Balanced μ A)
    (g : V → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    |bil μ A f g|^2 ≤ (∑ i, μ i) * bil μ (A^2) g g := by
  rw [bil_mulVec, bil_sq hb]
  refine weighted_cs hμ ?_ hf
  intro i
  rw [mul_pow, sq (μ i), mul_assoc]

/-- Cauchy–Schwarz on `V × V`, with weights `μ i * μ j`. -/
lemma bil_sq_trace (hμ : ∀ i, 0 < μ i) (hb : Balanced μ A)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |bil μ A f g|^2 ≤ (∑ i, μ i)^2 * Matrix.trace (A^2) := by
  have hu (p : V × V) : (μ p.1 * A p.1 p.2)^2 =
      μ p.1 * μ p.2 * (A p.1 p.2 * A p.2 p.1) := by
    rw [sq, mul_mul_mul_comm (μ p.1) (μ p.2), hb p.2 p.1]
  have hw (p : V × V) : |f p.1 * g p.2| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (hf _) (abs_nonneg _) (hg _)
  rw [sq (∑ i, μ i), sum_mul_sum, sq A]
  simpa only [bil, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, mul_assoc, mul_left_comm, mul_comm] using
    weighted_cs (fun p : V × V ↦ mul_pos (hμ p.1) (hμ p.2)) hu hw

lemma bil_pow_trace (hμ : ∀ i, 0 < μ i) (hb : Balanced μ A) (k : ℕ) (hk : 1 ≤ k)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |bil μ A f g|^(2^k : ℕ) ≤ (∑ i, μ i)^(2^k : ℕ) * Matrix.trace (A^(2^k : ℕ)) := by
  induction k, hk using Nat.le_induction generalizing A f with
  | base =>
    rw [pow_one]
    exact bil_sq_trace hμ hb hf hg
  | succ k hk ih =>
    have hM : 0 ≤ ∑ i, μ i := sum_nonneg fun i _ ↦ (hμ i).le
    have hle := (bil_step hμ hb g hf).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hM)
    rw [pow_succ' (2 : ℕ), pow_mul, pow_mul A, two_mul (2^k : ℕ), pow_add, mul_assoc]
    refine (pow_le_pow_left₀ (sq_nonneg _) hle (2^k)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (ih (balanced_sq hb) hg) (pow_nonneg hM _)

/-- Above the threshold `M * R`, use `n - 1` of the powers to pay for it. -/
lemma from_moment {x M R T : ℝ} {n : ℕ} (hx : 0 ≤ x) (hM : 0 < M) (hR : 0 < R)
    (hn : 0 < n) (h : x^n ≤ M^n * T) : x ≤ M * (R + R * (T / R^n)) := by
  have hMR := mul_pos hM hR
  rw [mul_add, ← mul_assoc]
  rcases le_total x (M * R) with hxR | hxR
  · have hT : 0 ≤ T := nonneg_of_mul_nonneg_right ((pow_nonneg hx _).trans h) (pow_pos hM _)
    exact hxR.trans (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left hMR.le)
    refine le_of_mul_le_mul_right ?_ (pow_pos hMR (n - 1))
    calc
      x * (M * R)^(n-1) ≤ x * x^(n-1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hMR.le hxR _) hx
      _ = x^n := by rw [← pow_succ', Nat.sub_add_cancel hn]
      _ ≤ M^n * T := h
      _ = M * R * (T / R^n) * (M * R)^(n-1) := by
        rw [mul_right_comm, ← pow_succ', Nat.sub_add_cancel hn, mul_pow,
          mul_assoc, mul_div_cancel₀ _ (pow_pos hR _).ne']

end BA

namespace Walk

/-- Control a balanced bilinear form by the trace of a power of the transition matrix. -/
theorem bil_trace {V : Type*} [Fintype V] [DecidableEq V] (μ : V → ℝ) (hμ : ∀ i, 0 < μ i)
    (A : Matrix V V ℝ) (hb : Balanced μ A) (k : ℕ) (hk : 0 < k) {R : ℝ} (hR : 0 < R)
    (f g : V → ℝ) (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |bil μ A f g| ≤ (∑ i, μ i) * (R + R * (Matrix.trace (A ^ (2^k : ℕ)) / R ^ (2^k : ℕ))) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [bil]
  have hM : 0 < ∑ i, μ i := sum_pos (fun i _ ↦ hμ i) univ_nonempty
  exact BA.from_moment (abs_nonneg _) hM hR (by positivity) (BA.bil_pow_trace hμ hb k hk hf hg)

end Walk
end ET
