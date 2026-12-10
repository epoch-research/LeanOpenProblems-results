import Submission.Proof.StripActual14
import Submission.Proof.NonprincipalMode14
import Submission.Proof.Level27

/-! # Conductor- and height-uniform differentiated Möbius-character modes

Only the real-character Siegel lower bound is required. Every pole, regularization,
positive moment, Euler factor, and amplification step uses its verified implementation.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.AllMode14
open Filter MobiusMode14 PrincipalMode14

/-- The explicit finite Euler-factor bounds give the uniform subpower hypothesis
for all principal-character modes. -/
theorem eulerControl : EulerControl := by
  intro K k ε hK hε
  let H : ℝ := 1+K+K/Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hH : 1 ≤ H := by dsimp [H]; linarith [div_nonneg hK h2.le]
  have hK0 := div_nonneg hK h2.le
  have hh := Hybrid11.polylog (H^(k+1)) 0 (k+1) ε hε (by positivity) le_rfl
  filter_upwards [hh,Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)]
    with L h hf hL q _ hq s hs
  have hL0 : 0 < L := by linarith
  have hp := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq' : (0:ℝ)<q := by exact_mod_cast hp
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hp
  have hc := Real.log_le_log hq' hq
  rw [Real.log_rpow hL0] at hc
  have hlog : Real.log (q:ℝ) ≤ H*Real.log L := by
    exact hc.trans (mul_le_mul_of_nonneg_right (by dsimp [H]; linarith) (by linarith))
  have hw : (q.primeFactors.card:ℝ)+1 ≤ H*Real.log L := by
    have hw := (Level27.omega_bound hp).trans (div_le_div_of_nonneg_right hc h2.le)
    rw [mul_div_right_comm] at hw
    dsimp [H]; nlinarith [mul_nonneg hK (by linarith : 0≤Real.log L)]
  have hHL : 1 ≤ H*Real.log L := one_le_mul_of_one_le_of_one_le hH hf
  have hpow : (H*Real.log L)^(k+1) ≤ L^ε := by simpa only [mul_pow, add_zero] using h
  constructor
  · have hn := (Level27.factor_norm (1 : DirichletCharacter ℂ 1) q.primeFactors
      (fun p h => (Nat.prime_of_mem_primeFactors h).two_le) hs.le).1
    have ht (p : ℕ) : (1 : DirichletCharacter ℂ 1) p = 1 := MulChar.one_apply (isUnit_of_subsingleton _)
    simp only [ht,one_mul,one_div] at hn
    rw [norm_inv]
    apply (inv_le_of_inv_le₀ (by positivity : (0:ℝ)<q.primeFactors.card+1) hn).trans
    refine hw.trans <| le_trans ?_ hpow
    simpa using pow_le_pow_right₀ hHL (by omega : 1 ≤ k+1)
  · intro j _ hj
    have he : Level27.corr q (fun _ => 1) = euler q := by funext z; simp [Level27.corr,euler]
    have hd := Level27.corr_deriv q hp (fun _ => 1) (fun _ _ => by simp) j s hs.le
    rw [he] at hd
    apply hd.trans
    calc
      _ ≤ (H*Real.log L)*(H*Real.log L)^k := mul_le_mul hw
        ((pow_le_pow_left₀ (Real.log_nonneg hq1) hlog j).trans <| pow_le_pow_right₀ hHL hj)
        (pow_nonneg (Real.log_nonneg hq1) j) (by linarith)
      _ ≤ L^ε := by simpa only [pow_succ'] using hpow

/-- All characters, not just principal ones, at one and the same log-moment
order. The order threshold is independent of the modulus/height exponent. -/
theorem mode_all (hR : Hybrid11.RealLower) (a K : ℝ) (k : ℕ) (hK : 0 ≤ K)
    (hk : 20*(a+1) ≤ (k:ℝ)) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ L^K → ∀ χ : DirichletCharacter ℂ q,
      ∀ t : ℝ, |t| ≤ L^K → ‖mode χ k L (1+1/(L:ℂ)+Complex.I*t)‖ ≤ L^(-a) := by
  have hpr := principal_mode Actual14.strip eulerControl k hK
  have hnp := NonprincipalMode14.nonprincipal hR a K hK k
    (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  filter_upwards [hpr,hnp,eventually_ge_atTop (1:ℝ)] with L hp hn hL q _ hq χ t ht
  by_cases hc : χ = 1
  · subst hc
    have h := hp q hq t ht
    simp only [line,Complex.ofReal_div,Complex.ofReal_one] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
  · exact hn q hq χ hc t ht

end Erdos970.AllMode14
