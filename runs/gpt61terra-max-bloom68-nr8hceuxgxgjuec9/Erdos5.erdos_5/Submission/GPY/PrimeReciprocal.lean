import Submission.GPY.ScaledEulerPointwise
import Submission.GPY.ScaleBounds
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# An elementary upper bound for the prime reciprocal sum

The pole of zeta and its absolutely convergent Euler product imply
`∑_{p≤N} 1/p = O(log log N)`.  Only the pole at one and the half-plane
`Re s > 1` are used: neither the prime number theorem nor a zero-free region
is required.  This estimate is useful for controlling the finitely many
small or colliding local Euler factors as the tuple window grows.
-/

open Filter Set Real Complex Finset
open scoped Topology ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.PrimeReciprocal
open GPY.ScaleBounds GPY.ScaledEulerPointwise

/-- Reciprocal sum over the primes up to a natural cutoff. -/
noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 1 / (p : ℝ)

/-- On the real segment `(1,2]`, zeta is at most a constant times the
reciprocal distance to its pole. -/
theorem zeta_real_pole_upper :
    ∃ C : ℝ, 1 < C ∧ ∀ c : ℝ, 0 < c → c ≤ 1 →
      (riemannZeta (((1 + c : ℝ) : ℂ))).re ≤ C / c := by
  have hcont : Continuous (fun c : ℝ => (poleRemoved (c : ℂ)).re) :=
    Complex.continuous_re.comp (poleRemoved_continuous.comp Complex.continuous_ofReal)
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨|B| + 2, by have := abs_nonneg B; linarith, ?_⟩
  intro c hc hc1
  have hb : (poleRemoved (c : ℂ)).re ≤ |B| + 2 := by
    have h := hB c ⟨hc.le, hc1⟩
    have h' := Real.le_norm_self ((poleRemoved (c : ℂ)).re)
    have hBabs := le_abs_self B
    linarith
  have hne : (((1 + c : ℝ) : ℂ)) ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have heq : (riemannZeta (((1 + c : ℝ) : ℂ))).re =
      (poleRemoved (c : ℂ)).re / c := by
    have hsub : (((1 + c : ℝ) : ℂ) - 1) = (c : ℂ) := by push_cast; ring
    rw [riemannZeta_eq_inv_sub_mul hne, hsub, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      poleRemoved, Complex.ofReal_add, Complex.ofReal_one, div_eq_mul_inv]
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right hb hc.le

/-- The nonnegative summand of the logarithm of zeta. -/
noncomputable def zetaLogSummand (s : ℝ) (n : ℕ) : ℝ :=
  Λ n / ((n : ℝ) ^ s * Real.log (n : ℝ))

theorem zetaLogSummand_nonneg (s : ℝ) (n : ℕ) : 0 ≤ zetaLogSummand s n := by
  unfold zetaLogSummand
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.log_natCast_nonneg n))

/-- The logarithmic zeta series converges absolutely for real `s > 1`. -/
theorem summable_zetaLogSummand {s : ℝ} (hs : 1 < s) :
    Summable (zetaLogSummand s) := by
  have hmaj : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s) :=
    Real.summable_one_div_nat_rpow.mpr hs
  apply Summable.of_nonneg_of_le (zetaLogSummand_nonneg s) _ hmaj
  intro n
  by_cases hn : n ≤ 1
  · interval_cases n <;> simp [zetaLogSummand, Real.rpow_nonneg]
  · have hn2 : 2 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hp : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos hn0 s
    calc
      zetaLogSummand s n ≤ Real.log (n : ℝ) / ((n : ℝ) ^ s * Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity)
      _ = 1 / (n : ℝ) ^ s := by field_simp

/-- The reciprocal `s`-power sum over any finite set of primes is bounded
by `log ζ(s)` for every real `s > 1`. -/
theorem sum_prime_rpow_le_log_zeta {s : ℝ} (hs : 1 < s) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ s) ≤ Real.log (riemannZeta (s : ℂ)).re := by
  have hsum := (summable_zetaLogSummand hs).sum_le_tsum P
    (fun n hn => zetaLogSummand_nonneg s n)
  have heq : (∑ p ∈ P, 1 / (p : ℝ) ^ s) = ∑ p ∈ P, zetaLogSummand s p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := hP p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hl : Real.log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hp'.one_lt))
    have hpow : (p : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hp0 s).ne'
    rw [zetaLogSummand, ArithmeticFunction.vonMangoldt_apply_prime hp']
    field_simp
  rw [heq, log_riemannZeta_eq hs]
  exact hsum

/-- For primes up to `N`, moving from `1/p` to the exponent
`1 + 1/logScale N` costs at most a fixed factor `e`. -/
theorem prime_reciprocal_le_rpow (N p : ℕ) (hp : p.Prime) (hpN : p ≤ N) :
    1 / (p : ℝ) ≤ Real.exp 1 / (p : ℝ) ^ (1 + 1 / logScale N) := by
  have hL : 0 < logScale N := lt_of_lt_of_le (by norm_num) (logScale_ge_one N)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hp.pos hpN)
  have hpn : (p : ℝ) ≤ N := by exact_mod_cast hpN
  have hlog := Real.log_le_log hp0 hpn
  have hratio : Real.log (p : ℝ) * (1 / logScale N) ≤ 1 := by
    dsimp [logScale] at *
    have hnlog := Real.log_natCast_nonneg N
    rw [mul_one_div, div_le_iff₀ (by linarith : 0 < 1 + Real.log (N : ℝ))]
    linarith
  have hpw : (p : ℝ) ^ (1 / logScale N) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hp0]
    exact Real.exp_le_exp.mpr hratio
  have hpos : 0 ≤ (p : ℝ) ^ (1 + 1 / logScale N) := Real.rpow_nonneg hp0.le _
  calc
    1 / (p : ℝ) = (p : ℝ) ^ (1 / logScale N) /
        (p : ℝ) ^ (1 + 1 / logScale N) := by
      rw [Real.rpow_add hp0, Real.rpow_one]
      field_simp
    _ ≤ Real.exp 1 / (p : ℝ) ^ (1 + 1 / logScale N) :=
      div_le_div_of_nonneg_right hpw hpos

/-- An unconditional Mertens-type upper bound, sufficient for growing
Euler products.  The constant is absolute. -/
theorem reciprocalSum_le_log_logScale :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      reciprocalSum N ≤ C * (1 + Real.log (logScale N)) := by
  obtain ⟨A, hA, hζ⟩ := zeta_real_pole_upper
  have hA0 : 0 < A := by linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA.le
  refine ⟨Real.exp 1 * (1 + Real.log A), by positivity, ?_⟩
  intro N
  let L := logScale N
  let c : ℝ := 1 / L
  let P := (Finset.Icc 1 N).filter Nat.Prime
  have hL1 : 1 ≤ L := logScale_ge_one N
  have hL0 : 0 < L := by linarith
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; exact (div_le_one hL0).2 hL1
  have hzpos : 0 < (riemannZeta (((1 + c : ℝ) : ℂ))).re :=
    riemannZeta_re_pos_of_one_lt (by linarith)
  have hzbound : (riemannZeta (((1 + c : ℝ) : ℂ))).re ≤ A * L := by
    calc
      _ ≤ A / c := hζ c hc0 hc1
      _ = A * L := by dsimp [c]; field_simp
  have hlogz : Real.log (riemannZeta (((1 + c : ℝ) : ℂ))).re ≤
      Real.log A + Real.log L := by
    have h := Real.log_le_log hzpos hzbound
    rw [Real.log_mul hA0.ne' hL0.ne'] at h
    exact h
  have hprime : (∑ p ∈ P, 1 / (p : ℝ) ^ (1 + c)) ≤
      Real.log (riemannZeta (((1 + c : ℝ) : ℂ))).re := by
    apply sum_prime_rpow_le_log_zeta (by linarith) P
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hsum : reciprocalSum N ≤ Real.exp 1 * (Real.log A + Real.log L) := by
    calc
      reciprocalSum N ≤ ∑ p ∈ P, Real.exp 1 / (p : ℝ) ^ (1 + c) := by
        unfold reciprocalSum
        apply Finset.sum_le_sum
        intro p hp
        exact prime_reciprocal_le_rpow N p (Finset.mem_filter.mp hp).2
          ((Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
      _ = Real.exp 1 * ∑ p ∈ P, 1 / (p : ℝ) ^ (1 + c) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _ ≤ Real.exp 1 * Real.log (riemannZeta (((1 + c : ℝ) : ℂ))).re :=
        mul_le_mul_of_nonneg_left hprime (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogz (Real.exp_pos _).le
  have hextra : Real.log A + Real.log L ≤ (1 + Real.log A) * (1 + Real.log L) := by
    nlinarith [mul_nonneg hlogA hlogL]
  simpa [L, mul_assoc] using
    hsum.trans (mul_le_mul_of_nonneg_left hextra (Real.exp_pos (1 : ℝ)).le)

#print axioms zeta_real_pole_upper
#print axioms summable_zetaLogSummand
#print axioms sum_prime_rpow_le_log_zeta
#print axioms prime_reciprocal_le_rpow
#print axioms reciprocalSum_le_log_logScale
end GPY.PrimeReciprocal
