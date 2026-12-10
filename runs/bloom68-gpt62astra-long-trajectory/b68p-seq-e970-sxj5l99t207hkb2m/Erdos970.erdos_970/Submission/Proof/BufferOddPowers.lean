import Submission.Proof.BufferDefs

/-! # Removing proper powers on a full odd window

A bound for the spline and Chebyshev's elementary estimate for `ψ−θ`
suffice. Splitting the support into **two** log intervals leaves exponential
saving on both, even at the endpoint `c = 2H`.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real Parity Tower
open scoped ArithmeticFunction
noncomputable section

/-- A degree-dependent sup bound suffices; no continuity assumption is needed
at the endpoints, including for the order-one box. -/
theorem spline_le_const_div (j : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ {h : ℝ}, 0 < h → ∀ x, spline j h x ≤ D/h := by
  let r := j+1
  let D := ∑ i ∈ range (r+1), |signCoeff r i| * (r:ℝ)^j
  have hD : 0 ≤ D := sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)
  refine ⟨D,hD,fun {h} hh x => ?_⟩
  by_cases hz : spline j h x = 0
  · rw [hz]; exact div_nonneg hD hh.le
  have hs := support_spline j hh (show x ∈ Function.support (spline j h) from hz)
  have he (i : ℕ) (hi : i ∈ range (r+1)) :
      ramp j (-radius j h-x+i*h) ≤ (r:ℝ)^j*h^j := by
    rw [← mul_pow, ramp]
    split_ifs with hn
    · have hir : (i:ℝ) ≤ r := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      have hl := mul_le_mul_of_nonneg_right hir hh.le
      unfold basis
      refine (div_le_self (pow_nonneg hn _) (by exact_mod_cast Nat.factorial_pos j)).trans ?_
      exact pow_le_pow_left₀ hn (by linarith only [hs.1, hl]) _
    · positivity
  have hsum : diff r h (ramp j) (-radius j h-x) ≤ D * h^j := by
    rw [diff]; dsimp only [D]; rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hnn : 0 ≤ ramp j (-radius j h-x+i*h) := by unfold ramp basis; split_ifs <;> positivity
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) (he i hi) hnn (abs_nonneg _)
  change diff r h (ramp j) (-radius j h-x) / h^(j+1) ≤ D/h
  calc _ ≤ (D*h^j)/h^(j+1) := div_le_div_of_nonneg_right hsum (pow_pos hh _).le
       _ = D/h := by rw [pow_succ]; field_simp

private theorem power_band {C : ℝ} (hC : ∀ x, Chebyshev.psi x - Chebyshev.theta x ≤ C * sqrt x)
    (S : Finset ℕ) {a b : ℝ} (hS : ∀ n ∈ S, ¬n.Prime ∧ 0 < n ∧ a ≤ log n ∧ log n ≤ b) :
    (∑ n ∈ S, Λ n / (n:ℝ)) ≤ C * exp (b/2-a) := by
  have hsub : S ⊆ (Parity.upTo b).filter fun n => ¬n.Prime := by
    intro n hn; obtain ⟨hnp,hn',_,hb⟩ := hS n hn
    exact mem_filter.mpr ⟨mem_upTo.mpr ⟨hn',hb⟩,hnp⟩
  have hmass := (sum_le_sum_of_subset_of_nonneg (f := fun n => Λ n) hsub (fun _ _ _ =>
    ArithmeticFunction.vonMangoldt_nonneg)).trans (by
      simpa only [Parity.upTo, ← Chebyshev.psi_sub_theta_eq_sum_not_prime, ← exp_half] using hC (exp b))
  calc
    _ ≤ ∑ n ∈ S, Λ n / exp a := sum_le_sum fun n hn => div_le_div_of_nonneg_left
      ArithmeticFunction.vonMangoldt_nonneg (exp_pos _) ((le_log_iff_exp_le (Nat.cast_pos.mpr (hS n hn).2.1)).mp (hS n hn).2.2.1)
    _ = (∑ n ∈ S, Λ n) / exp a := (sum_div ..).symm
    _ ≤ C * exp (b/2) / exp a := div_le_div_of_nonneg_right hmass (exp_pos _).le
    _ = _ := by rw [exp_sub, mul_div_assoc]

/-- The centered-window Mangoldt mass from nonprimes, including its `1/n`
weight, is exponentially small. The same cutoff `upTo` as in `sample` is used. -/
theorem nonprime_sample_le (j : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ {h c : ℝ}, 1 ≤ h → 2*radius j h ≤ c →
    (∑ n ∈ (Parity.upTo (c+radius j h)).filter (fun n => ¬n.Prime),
      Λ n / (n:ℝ) * spline j h (log n-c)) ≤ D * exp (-(c/16)) := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨A,hA,hsp⟩ := spline_le_const_div j
  have hC' (x : ℝ) : Chebyshev.psi x - Chebyshev.theta x ≤ |C| *sqrt x :=
    (hC x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sqrt_nonneg _))
  refine ⟨2 * |C| *A,by positivity,fun {h c} hh hc => ?_⟩
  let H := radius j h
  have hh' := zero_lt_one.trans_le hh
  have hH : 0 ≤ H := by dsimp [H,radius]; positivity
  have hc' : 0 ≤ c := by change 2*H ≤ c at hc; linarith
  let S := (Parity.upTo (c+H)).filter (fun n => ¬n.Prime)
  let W := S.filter fun n : ℕ => spline j h (log n-c) ≠ 0
  have mem (n : ℕ) (hn : n ∈ W) : ¬n.Prime ∧ 0 < n ∧ c/2 ≤ log n ∧ log n ≤ 3*c/2 := by
    obtain ⟨hnS,hne⟩ := mem_filter.mp hn
    obtain ⟨hnU,hnp⟩ := mem_filter.mp hnS
    obtain ⟨hn0,htop⟩ := mem_upTo.mp hnU
    have hx := (support_spline j hh' (show log n-c ∈ Function.support (spline j h) from hne)).1
    exact ⟨hnp,hn0,by dsimp [H] at *; linarith,by dsimp [H] at *; linarith⟩
  let lo := W.filter fun n : ℕ => log n ≤ 7*c/8
  let hi := W.filter fun n : ℕ => ¬log n ≤ 7*c/8
  have hlo := power_band hC' (a := c/2) (b := 7*c/8) lo (fun n hn => by
    obtain ⟨hnw,hcut⟩ := mem_filter.mp hn
    obtain ⟨hnp,hn0,hlog,_⟩ := mem n hnw
    exact ⟨hnp,hn0,hlog,hcut⟩)
  have hhi := power_band hC' (a := 7*c/8) (b := 3*c/2) hi (fun n hn => by
    obtain ⟨hnw,hcut⟩ := mem_filter.mp hn
    obtain ⟨hnp,hn0,_,hlog⟩ := mem n hnw
    exact ⟨hnp,hn0,(lt_of_not_ge hcut).le,hlog⟩)
  have hsplit : (∑ n ∈ lo, Λ n / (n:ℝ)) + (∑ n ∈ hi, Λ n / (n:ℝ)) = ∑ n ∈ W, Λ n / (n:ℝ) :=
    sum_filter_add_sum_filter_not ..
  have hpow : (∑ n ∈ W, Λ n / (n:ℝ)) ≤ 2 * |C| * exp (-(c/16)) := by
    rw [show 7*c/8/2-c/2 = -(c/16) by ring] at hlo
    have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show 3*c/2/2-7*c/8 ≤ -(c/16) by linarith only [hc'])) (abs_nonneg C)
    linarith only [hsplit,hlo,hhi,he]
  change (∑ n ∈ S, _) ≤ _
  calc
    _ = ∑ n ∈ W, Λ n / (n:ℝ) * spline j h (log n-c) := by
      conv_rhs => rw [sum_filter]
      apply sum_congr rfl; intro n _
      by_cases hz : spline j h (log n-c) = 0 <;> simp [hz]
    _ ≤ ∑ n ∈ W, Λ n / (n:ℝ) * A := sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left ((hsp hh' _).trans (div_le_self hA hh)) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg n.cast_nonneg)
    _ ≤ _ := by rw [← sum_mul]; exact (mul_le_mul_of_nonneg_right hpow hA).trans_eq (by ring)

end
end Erdos970.Research.Brun.Edge.Buffer
