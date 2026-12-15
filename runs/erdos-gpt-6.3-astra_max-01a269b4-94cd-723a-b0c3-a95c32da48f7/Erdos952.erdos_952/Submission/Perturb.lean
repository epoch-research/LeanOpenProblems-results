import Submission.Fourier

/-! Stability of a Bessel bound under small changes of frequency. -/
noncomputable section
namespace Moat.Fourier
open Finset
open scoped BigOperators ComplexConjugate Real
variable {n : ℕ}

private theorem norm_ph_sub_one {d : ℝ} (hd : |d| ≤ 1/(n:ℝ)) :
    ‖ph d - 1‖ ≤ 8/(n:ℝ) := by
  have he : ph d = Complex.exp (Complex.I * ((2 * π * d : ℝ) : ℂ)) := by
    unfold ph
    push_cast
    ring_nf
  rw [he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π)]
  calc
    _ ≤ 8 * (1/(n:ℝ)) := mul_le_mul (by linarith [Real.pi_lt_four]) hd
      (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- Telescope the phase, extending the sum to a fixed length by zero. -/
private theorem ph_steps (d : ℝ) {m : ℕ} (hm : m ≤ n) :
    ph (d * m) = 1 + (ph d - 1) * ∑ k ∈ range n, if k < m then ph (d * k) else 0 := by
  have hr : (range n).filter (· < m) = range m := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, hr, mul_sum]
  have step (k : ℕ) : (ph d - 1) * ph (d * k) =
      ph (d * ((k + 1 : ℕ) : ℝ)) - ph (d * k) := by
    rw [Nat.cast_add_one, mul_add, mul_one, ph_add, sub_mul, one_mul, mul_comm]
  simp_rw [step]
  rw [sum_range_sub (fun k : ℕ ↦ ph (d * k)), Nat.cast_zero, mul_zero, ph_zero]
  ring

/-- After interchanging sums, each step uses the original kernel on a tail of `Y`. -/
private theorem coeff_steps {S : Finset GaussianInt} (f V : GaussianInt → ℂ) (d : ℝ)
    {Y : GaussianInt → ℕ} (hy : ∀ z ∈ S, Y z ≤ n) :
    (∑ z ∈ S, f z * (V z * ph (d * Y z))) =
      (∑ z ∈ S, f z * V z) + (ph d - 1) *
        ∑ k ∈ range n, ph (d * k) * ∑ z ∈ S, (if k < Y z then f z else 0) * V z := by
  simp only [mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun z hz ↦ ?_
  rw [ph_steps d (hy z hz)]
  simp only [mul_add, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

private theorem coeff_bound {d : ℝ} (hd : |d| ≤ 1/(n:ℝ)) (a : ℂ) (b : ℕ → ℂ) :
    ‖a + (ph d - 1) * ∑ k ∈ range n, ph (d * k) * b k‖ ^ 2 ≤
      2 * (‖a‖ ^ 2 + (8/(n:ℝ)) ^ 2 * (n * ∑ k ∈ range n, ‖b k‖ ^ 2)) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le.trans ?_)
  rw [norm_mul, mul_pow]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_ph_sub_one hd) 2) ?_
    (sq_nonneg _) (sq_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sq_sum_le_card_mul_sum_sq.trans_eq ?_
  simp only [card_range, norm_mul, norm_ph, one_mul]

theorem perturb {ι : Type*} (hn : 0 < n) {S : Finset GaussianInt} {T : Finset ι}
    {V : ι → GaussianInt → ℂ} {B : ℝ} (hB : 0 ≤ B) (hb : Bessel S T V B)
    (d : ι → ℝ) (hd : ∀ t ∈ T, |d t| ≤ 1/(n:ℝ))
    (X : GaussianInt → ℤ) (hx : ∀ z ∈ S, (X z).natAbs ≤ n/4) :
    Bessel S T (fun t z ↦ V t z * ph (d t * X z)) (1000*B) := by
  intro f
  -- Translate the coordinates into [0,n]. This only multiplies each row by a unit.
  let Y (z : GaussianInt) := (X z + (n/4 : ℕ)).toNat
  have hy (z) (hz : z ∈ S) : Y z ≤ n := by
    have := hx z hz
    dsimp [Y]
    omega
  have shift (t : ι) : ‖∑ z ∈ S, f z * (V t z * ph (d t * X z))‖ =
      ‖∑ z ∈ S, f z * (V t z * ph (d t * Y z))‖ := by
    rw [← mul_one ‖_‖, ← norm_ph (d t * (n/4 : ℕ)), ← norm_mul, sum_mul]
    congr 1
    refine sum_congr rfl fun z hz ↦ ?_
    have he : (Y z : ℤ) = X z + (n/4 : ℕ) := by
      have := hx z hz
      dsimp [Y]
      omega
    have hr : (Y z : ℝ) = (X z : ℝ) + (n/4 : ℕ) := by
      rw [← Int.cast_natCast, he, Int.cast_add, Int.cast_natCast]
    rw [hr, mul_add, ph_add, mul_assoc, mul_assoc]
  let g (k : ℕ) (z : GaussianInt) := if k < Y z then f z else 0
  let a (t : ι) := ∑ z ∈ S, f z * V t z
  let b (k : ℕ) (t : ι) := ∑ z ∈ S, g k z * V t z
  let M := B * ∑ z ∈ S, ‖f z‖ ^ 2
  have tail (k : ℕ) : ∑ t ∈ T, ‖b k t‖ ^ 2 ≤ M := by
    refine (hb (g k)).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ ?_) hB)
    dsimp [g]
    split
    · exact le_rfl
    · simp
  have tails : ∑ t ∈ T, ∑ k ∈ range n, ‖b k t‖ ^ 2 ≤ (n:ℝ) * M := by
    rw [sum_comm]
    refine (sum_le_sum fun k _ ↦ tail k).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  calc
    _ ≤ ∑ t ∈ T, 2 * (‖a t‖ ^ 2 + (8/(n:ℝ)) ^ 2 *
        (n * ∑ k ∈ range n, ‖b k t‖ ^ 2)) := by
      refine sum_le_sum fun t ht ↦ ?_
      rw [shift t, coeff_steps f (V t) (d t) hy]
      exact coeff_bound (hd t ht) (a t) (fun k ↦ b k t)
    _ ≤ 2 * (M + (8/(n:ℝ)) ^ 2 * (n * (n * M))) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add (hb f) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left tails (by positivity)) (sq_nonneg _))) (by norm_num)
    _ = 130 * M := by
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      field_simp
      ring
    _ ≤ 1000 * M := mul_le_mul_of_nonneg_right (by norm_num) (by unfold M; positivity)
    _ = _ := (mul_assoc _ _ _).symm

end Moat.Fourier
