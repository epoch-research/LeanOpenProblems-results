import Submission.Proof.MomentTowerHarmonic
import Submission.Proof.EdgeParitySquares
import Submission.Proof.HighTailMertens

/-! # Inverting the ordinary harmonic tower

`invert_step` solves for the highest unsieved moment, for *any* sequence
satisfying a linear absolute prefix bound. For Mangoldt the prefix bound is
Chebyshev's, not the pointwise bound by `log n`. All cutoffs include equality.
-/

namespace Erdos970.Research.Brun.Edge.Parity.Tower
open Finset Real
open scoped ArithmeticFunction
noncomputable section

/-- Convolve a height test with the finite measure `a(n)/n`. -/
def kernel (a : ℕ → ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ := ∑ n ∈ upTo u, a n / n * f (u - log n)

def divSum (a : ℕ → ℝ) (k : ℕ) := ∑ d ∈ k.divisors, a d

/-- Finite hyperbola switch with a free factor `a(d)` and test `F(dm)`. -/
theorem switch (a F : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / d), a d * F (d * m) =
    ∑ k ∈ Ioc 0 N, divSum a k * F k := by
  let s := Ioc 0 N
  let g := fun p : ℕ × ℕ => p.1 * p.2
  let f := fun p : ℕ × ℕ => a p.1 * F (g p)
  symm
  calc
    _ = ∑ k ∈ s, ∑ p ∈ (s ×ˢ s) with g p = k, f p := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hk0, hkN⟩ := mem_Ioc.mp hk
      rw [← Nat.divisorsAntidiagonal_eq_prod_filter_of_le hk0.ne' hkN,
        divSum, sum_mul, ← Nat.sum_divisorsAntidiagonal (fun d _ => a d * F k)]
      exact sum_congr rfl fun p hp => by simp [f, g, (Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = ∑ p ∈ (s ×ˢ s) with g p ∈ s, f p := sum_fiberwise_eq_sum_filter ..
    _ = _ := by
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter]
      apply sum_congr _ fun _ _ => rfl
      ext m
      have hd0 := (mem_Ioc.mp hd).1
      simp only [s, g, mem_filter, mem_Ioc, Nat.le_div_iff_mul_le hd0]
      constructor
      · rintro ⟨⟨hm, _⟩, _, h⟩
        exact ⟨hm, mul_comm d m ▸ h⟩
      · rintro ⟨hm, h⟩
        exact ⟨⟨hm, (Nat.le_mul_of_pos_right m hd0).trans h⟩, Nat.mul_pos hd0 hm, mul_comm m d ▸ h⟩

theorem kernel_H (a : ℕ → ℝ) (j : ℕ) (u : ℝ) : kernel a (H j) u = moment (divSum a) j u := by
  let F := fun k : ℕ => 1 / (k : ℝ) * basis j (u - log k)
  calc
    _ = ∑ d ∈ Ioc 0 ⌊exp u⌋₊, ∑ m ∈ Ioc 0 (⌊exp u⌋₊ / d), a d * F (d*m) := by
      refine sum_congr rfl fun d hd => ?_
      have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr (mem_upTo.mp hd).1
      have hc : upTo (u - log d) = Ioc 0 (⌊exp u⌋₊ / d) := by
        rw [upTo, exp_sub, exp_log hdR, Nat.floor_div_natCast]
      rw [H, moment, hc, mul_sum]
      refine sum_congr rfl fun m hm => ?_
      have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp hm).1
      simp only [F, basis, Nat.cast_mul, log_mul hdR.ne' hmR.ne', ← sub_sub, div_mul_eq_div_div]
      ring
    _ = ∑ k ∈ upTo u, divSum a k * F k := switch a F _
    _ = _ := sum_congr rfl fun k _ => by simp only [F, basis]; ring

theorem kernel_main (a : ℕ → ℝ) (j : ℕ) (b : ℕ → ℝ) (u : ℝ) :
    kernel a (main j b) u = moment a (j+1) u + ∑ i ∈ range (j+1), b i * moment a i u := by
  simp only [kernel, main, mul_add, mul_sum, sum_add_distrib, moment, basis]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun n _ => by ring

/-- The exponential factor cancels the divisor denominator, *including at
`v = u - log n = 0`*. No estimate for an unsigned harmonic sum is used. -/
theorem kernel_error (a : ℕ → ℝ) {f g : ℝ → ℝ} {B u C : ℝ} (hB : 0 ≤ B)
    (herr : ∀ v, 0 ≤ v → |f v - g v| ≤ B * exp (-v))
    (hA : ∑ n ∈ upTo u, |a n| ≤ C * exp u) : |kernel a f u - kernel a g u| ≤ B*C := by
  simp only [kernel, ← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ n ∈ upTo u, |a n| * (B * exp (-u)) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn0, hnu⟩ := mem_upTo.mp hn
      have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
      rw [abs_mul, abs_div, abs_of_pos hnR]
      calc
        _ ≤ (|a n| / n) * (B * exp (-(u - log n))) :=
          mul_le_mul_of_nonneg_left (herr _ (sub_nonneg.mpr hnu)) (by positivity)
        _ = _ := by rw [neg_sub, exp_sub, exp_log hnR, exp_neg]; field_simp
    _ = (∑ n ∈ upTo u, |a n|) * (B * exp (-u)) := (sum_mul ..).symm
    _ ≤ (C * exp u) * (B * exp (-u)) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by rw [exp_neg]; field_simp

/-- Unitriangular inversion: the error budget is `2*C`, independent of `j,u`.
The coefficients *below* the leading moment must not be discarded. -/
theorem invert_step (a : ℕ → ℝ) (j : ℕ) {u C : ℝ}
    (hA : ∑ n ∈ upTo u, |a n| ≤ C * exp u) :
    |moment a (j+1) u - (moment (divSum a) j u - ∑ i ∈ range (j+1), coeff j i * moment a i u)| ≤ 2*C := by
  have he := kernel_error a (by norm_num : (0:ℝ) ≤ 2) (fun _ hv => harmonic_error j hv) hA
  rw [kernel_H, harmonicPoly, kernel_main, abs_sub_comm] at he
  rwa [show ∀ x y z : ℝ, x - (y-z) = (x+z)-y by intro x y z; ring]

theorem lam_prefix (u : ℝ) : ∑ n ∈ upTo u, |lam n| ≤ 1 * exp u := by
  simp only [one_mul]
  calc _ = ∑ _n ∈ upTo u, (1:ℝ) := sum_congr rfl fun n hn => abs_lam (mem_upTo.mp hn).1.ne'
       _ ≤ _ := by simpa [card_upTo] using (Nat.floor_le (exp_pos u).le)

theorem mangoldt_prefix (u : ℝ) : ∑ n ∈ upTo u, |Λ n| ≤ (log 4 + 4) * exp u := by
  simpa only [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Chebyshev.psi, upTo] using
    Chebyshev.psi_le_const_mul_self (exp_pos u).le

theorem lam_image (j : ℕ) (u : ℝ) : moment (divSum lam) j u = squareMoment j u := by
  let F := fun n : ℕ => 1 / (n : ℝ) * basis j (u - log n)
  calc
    _ = ∑ k ∈ upTo u, (if IsSquare k then 1 else 0) * F k := by
      refine sum_congr rfl fun k hk => ?_
      rw [divSum, sum_lam_divisors (mem_upTo.mp hk).1.ne']; dsimp [F,basis]; ring
    _ = ∑ r ∈ roots u, F (r^2) := sum_squares _ _
    _ = _ := by simp [squareMoment, squareWeight, F, basis, Real.log_pow]

/-- `Λ * 1 = log` followed by `log n = u - (u - log n)`. -/
theorem mangoldt_image (j : ℕ) (u : ℝ) : moment (divSum (fun n => Λ n)) j u =
    u * H j u - ((j:ℝ)+1) * H (j+1) u := by
  simp only [H, moment, mul_sum, ← sum_sub_distrib, divSum, ArithmeticFunction.vonMangoldt_sum,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  refine sum_congr rfl fun n hn => ?_
  have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_upTo.mp hn).1.ne'
  have hj : (j:ℝ)+1 ≠ 0 := by positivity
  field_simp; ring

end
end Erdos970.Research.Brun.Edge.Parity.Tower
