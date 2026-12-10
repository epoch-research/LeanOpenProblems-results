import Submission.Proof.CharHyper27
import Submission.Proof.ResidueExtra19

/-! # Actual arithmetic and analytic residue data for quadratic characters.

The summatory remainders are valid with a fixed exponent and polynomial in the input levels.
The coefficient identities include all ramified primes at their original levels.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.CharHyper27
noncomputable section
open Hyper27 ArithmeticFunction DirichletCharacter Finset
open AbelResidue19 (Datum ErrorBound)

private lemma sum_bound (f : AF) (A Q : ℝ) (hQ : 1 ≤ Q) (hA : |A| ≤ (4*Q)^3)
    (h : ∀ n : ℕ, 0<n → |S f n - n*A| ≤ price Q*(n:ℝ)^(7/8:ℝ)) :
    ErrorBound f A ((10:ℝ)^6*Q^4) (7/8) := by
  have hQ0 := zero_le_one.trans hQ
  have hh := AbelResidue19.ErrorBound.of_nat (f:=f) (A:=A) (K:=price Q) (θ:=7/8) (by dsimp [price]; positivity) (by norm_num) <| by
    intro n hn
    have he : Icc 1 n = Ioc 0 n := by ext i; simp; omega
    simpa only [S,←he,mul_comm (n:ℝ) A] using h n hn
  have hp := pow_le_pow_left₀ (show 0 ≤ 26+2*Q by linarith) (show 26+2*Q ≤ 28*Q by linarith) 3
  have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ 24*Q by positivity)
  have h4 : 1 ≤ Q^4 := one_le_pow₀ hQ
  have h3 : Q^3 ≤ Q^4 := pow_le_pow_right₀ hQ (show 3≤4 by decide)
  have hT : price Q + |A| ≤ (10:ℝ)^6*Q^4 := by
    dsimp [price]; nlinarith only [hp',h4,h3,hA]
  intro x hx
  exact (hh x hx).trans (mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg (zero_le_one.trans hx) _))

private lemma value_Q {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) {Q : ℝ} (hq : (q:ℝ) ≤ Q) :
    |value (rf χ)| ≤ 4*Q := by
  have q1 : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le q1)
  linarith only [value_bound χ hn,hq,q1,h]

/-- The `Datum` for the *actual analytic L-function*. -/
theorem two_datum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (hχ : χ^2=1) :
    Datum (two χ) (value (rf χ)) ((10:ℝ)^6*(q:ℝ)^4) (7/8) χ.LFunction where
  bound := by
    have hq : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
    apply sum_bound _ _ _ hq _ (two_estimate χ hn)
    apply (value_Q χ hn le_rfl).trans
    simpa only [pow_one] using pow_le_pow_right₀ (a:=4*(q:ℝ)) (by linarith) (show 1≤3 by decide)
  error_nonneg := by positivity
  theta_nonneg := by norm_num
  theta_lt := by norm_num
  entire := differentiable_LFunction hn
  summable z hz := by rw [two_eq χ hχ]; exact χ.LSeriesSummable_zetaMul hz
  euler z hz := by
    rw [two_eq χ hχ,zetaMul]
    have hh : LSeriesSummable (CharFour14.cf χ) z :=
      (LSeriesSummable_congr _ (fun h ↦ χ.apply_eq_toArithmeticFunction_apply h)).mp (χ.LSeriesSummable_of_one_lt_re hz)
    have hh' : LSeries (CharFour14.cf χ) z = χ.LFunction z :=
      (LSeries_congr (fun h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm) z).trans (χ.LFunction_eq_LSeries hz).symm
    have hzeta : LSeriesSummable (↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) z := LSeriesSummable_zeta_iff.mpr hz
    have ht := ArithmeticFunction.LSeries_mul' hzeta hh
    rw [← hh',ht]; simp only [natCoe_apply, LSeries_zeta_eq_riemannZeta hz]

/-- The fourfold analytic `Datum` has only a fourth-power level cost. -/
theorem four_datum {q r : ℕ} [NeZero q] [NeZero r] [NeZero (q.lcm r)]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hn : χ ≠ 1) (hn' : ψ ≠ 1)
    (hχ : χ^2=1) (hψ : ψ^2=1) (hpair : χ.mul ψ ≠ 1) :
    Datum (four χ ψ) (main4 χ ψ) ((10:ℝ)^6*((q:ℝ)*r)^4) (7/8)
      (fun z ↦ χ.LFunction z * ψ.LFunction z * (χ.mul ψ).LFunction z) where
  bound := by
    have hq : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
    have hr : 1 ≤ (r:ℝ) := by exact_mod_cast NeZero.pos r
    have Q1 := one_le_mul_of_one_le_of_one_le hq hr
    apply sum_bound _ _ _ Q1 _ (four_estimate χ ψ hn hn' hpair)
    have ha := value_Q χ hn (Q:=(q:ℝ)*r) (by exact_mod_cast Nat.le_mul_of_pos_right q (NeZero.pos r))
    have hb := value_Q ψ hn' (Q:=(q:ℝ)*r) (by exact_mod_cast Nat.le_mul_of_pos_left r (NeZero.pos q))
    have hc := value_Q (χ.mul ψ) hpair (Q:=(q:ℝ)*r) (by exact_mod_cast Nat.lcm_le_mul (NeZero.pos q) (NeZero.pos r))
    dsimp [main4]; rw [abs_mul,abs_mul,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (by positivity)) hc (abs_nonneg _) (by positivity)
  error_nonneg := by positivity
  theta_nonneg := by norm_num
  theta_lt := by norm_num
  entire := ((differentiable_LFunction hn).mul (differentiable_LFunction hn')).mul (differentiable_LFunction hpair)
  summable z hz := by rw [four_eq χ ψ hχ hψ]; exact CharFour14.four_summable χ ψ hz
  euler z hz := by rw [four_eq χ ψ hχ hψ,CharFour14.four_series χ ψ hz]; ring

/-- Positivity and exact identification of the limiting coefficient. -/
theorem value_at_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (hχ : χ^2=1) :
    χ.LFunction 1 = (value (rf χ) : ℂ) ∧ 0 < value (rf χ) := by
  have h := two_datum χ hn hχ
  exact ⟨h.residue_eq,h.residue_pos (two_pos χ hχ).1 (LFunction_apply_one_ne_zero hn)⟩

end
end Erdos970.CharHyper27
