import Submission.Erdos571.DualInputs

/-! Moving powers across a symmetric mark in a trace. Frobenius polarization
makes the even-gap terms discretely convex; the odd gaps lie below the
average of their two even neighbours. This works for arbitrary real symmetric
matrices, without any sign assumption on their eigenvalues. -/
namespace E571Work.Dual
open Matrix Finset
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V]

private lemma frob_expand (X Y : Matrix V V ℝ) :
    (Xᵀ * Y).trace = ∑ x, ∑ y, X x y * Y x y := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact sum_comm

private lemma frob_two_mul_le (X Y : Matrix V V ℝ) :
    2 * (Xᵀ * Y).trace ≤ (Xᵀ * X).trace + (Yᵀ * Y).trace := by
  simp only [frob_expand, mul_sum, ← sum_add_distrib]
  apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
  nlinarith only [sq_nonneg (X x y - Y x y)]

variable {A T : Matrix V V ℝ} (hA : A.IsSymm) (hT : T.IsSymm)
include hA hT

/-- Pair the entries of two marked products, then rotate the trace. -/
lemma split_frob_trace (a b d e : ℕ) :
    ((A^a * T * A^b)ᵀ * (A^d * T * A^e)).trace =
      (T * A^(a+d) * T * A^(e+b)).trace := by
  have hp (i : ℕ) : (A^i)ᵀ = A^i := hA.pow i
  have ht : Tᵀ = T := hT
  simp only [Matrix.transpose_mul, hp, ht, pow_add]
  calc _ = (A^b * (T * A^a * A^d * T * A^e)).trace := by simp only [mul_assoc]
       _ = _ := (Matrix.trace_mul_comm _ _).trans (by simp only [mul_assoc])

lemma split_sum_sq_trace (a b : ℕ) :
    (∑ x, ∑ y, ((A^a * T * A^b) x y)^2) = (T * A^(a+a) * T * A^(b+b)).trace := by
  rw [← split_frob_trace hA hT a b a b, frob_expand]; simp only [sq]

private lemma gap_midpoint (a b d e : ℕ) :
    2 * (T * A^(a+d) * T * A^(e+b)).trace ≤
      (T * A^(a+a) * T * A^(b+b)).trace + (T * A^(d+d) * T * A^(e+e)).trace := by
  simpa only [split_frob_trace hA hT] using frob_two_mul_le (A^a*T*A^b) (A^d*T*A^e)

omit hA hT in
/-- Maximum principle for a finite discretely convex sequence. -/
private lemma convex_ends {f : ℕ → ℝ} {s : ℕ} {C : ℝ} (h0 : f 0 ≤ C) (hs : f s ≤ C)
    (hc : ∀ i, i+2 ≤ s → 2 * f (i+1) ≤ f i + f (i+2)) {i : ℕ} (hi : i ≤ s) : f i ≤ C := by
  have right (a b : ℕ) (hab : a+1+b = s) (hup : f a ≤ f (a+1)) : f (a+1) ≤ C := by
    induction b generalizing a with
    | zero => simpa only [Nat.add_zero] using hab ▸ hs
    | succ b ih =>
      have h := hc a (by omega)
      have h' : f (a+1) ≤ f (a+2) := by linarith
      exact h'.trans (ih (a+1) (by omega) h')
  induction i with
  | zero => exact h0
  | succ i ih =>
    by_cases h : f (i+1) ≤ f i
    · exact h.trans (ih (by omega))
    · exact right i (s-(i+1)) (by omega) (le_of_not_ge h)

/-- The first inequality of (1), mark by mark. This includes two odd gaps,
and also `s = 0`. -/
theorem trace_gap_le (p q s : ℕ) (hs : p+q = 2*s) :
    (T * A^p * T * A^q).trace ≤ (T^2 * A^(2*s)).trace := by
  let f (i : ℕ) := (T * A^(i+i) * T * A^((s-i)+(s-i))).trace
  have h0 : f 0 ≤ (T^2 * A^(2*s)).trace := by simp [f, two_mul, sq]
  have he : f s ≤ (T^2 * A^(2*s)).trace := by
    simp only [f, Nat.sub_self, Nat.zero_add, pow_zero, mul_one, sq, two_mul]
    exact (Matrix.trace_mul_cycle _ _ _).le
  have hc (i : ℕ) (hi : i+2 ≤ s) : 2*f (i+1) ≤ f i + f (i+2) := by
    simpa only [f, show i+(i+2) = i+1+(i+1) by omega,
      show s-(i+2)+(s-i) = s-(i+1)+(s-(i+1)) by omega] using
      gap_midpoint hA hT i (s-i) (i+2) (s-(i+2))
  have hf (i : ℕ) (hi : i ≤ s) := convex_ends h0 he hc hi
  let i := p / 2
  have hi : i ≤ s := by dsimp [i]; omega
  by_cases h : p % 2 = 0
  · simpa only [f, show i+i = p by dsimp [i]; omega,
      show s-i+(s-i) = q by dsimp [i]; omega] using hf i hi
  · have hi1 : i+1 ≤ s := by dsimp [i]; omega
    have hm : 2*(T*A^p*T*A^q).trace ≤ f i + f (i+1) := by
      simpa only [f, show i+(i+1) = p by dsimp [i]; omega,
        show s-(i+1)+(s-i) = q by dsimp [i]; omega] using
        gap_midpoint hA hT i (s-i) (i+1) (s-(i+1))
    linarith only [hm, hf i hi, hf (i+1) hi1]

end
end E571Work.Dual
