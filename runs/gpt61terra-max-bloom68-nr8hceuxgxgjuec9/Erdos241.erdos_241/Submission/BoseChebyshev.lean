import Submission.BosePrimeGap
import Submission.ChebyshevAux

/-!
# An unconditional `5/6` lower limit

The adapted Chebyshev finite-difference estimate gives, for a fixed `a > 0`,
`(a-o(1))x ≤ θ(x) ≤ ψ(x) ≤ ((6/5)a+o(1))x`. Therefore, for every fixed
`c < 5/6`, all sufficiently large `[c*x,x]` contain a prime. Combining this
with the Bose–Chowla construction proves `liminf f(N,r)/N^(1/r) ≥ 5/6`
without a prime-number-theorem hypothesis, for all `r ≥ 2`.
-/

open Filter Finset Real Topology Asymptotics
open scoped Asymptotics Chebyshev
open LeanPool.Zeta3Irrational.ChebyshevAux

namespace BoseChebyshev

lemma a_pos : 0 < a := by
  have h := a_bound.1
  norm_num at h
  linarith

/-- The weighted Chebyshev estimate gives a linear lower bound for `θ`, with
arbitrarily small error in the coefficient. -/
theorem eventually_theta_lower (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (a - η) * x ≤ θ x := by
  have hdiff : (ψ - θ) =o[atTop] (id : ℝ → ℝ) :=
    Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO BosePrimeGap.sqrt_isLittleO_id
  have hlog : (fun x : ℝ => 5 * log x - 5) =o[atTop] (id : ℝ → ℝ) := by
    simpa using (Real.isLittleO_log_id_atTop.const_mul_left (5 : ℝ)).sub
      (isLittleO_const_id_atTop (5 : ℝ))
  have hd := hdiff.bound (c := η / 2) (by linarith)
  have hl := hlog.bound (c := η / 2) (by linarith)
  filter_upwards [hd, hl, eventually_ge_atTop (30 : ℝ)] with x hd hl hx
  have hxpos : 0 < x := by linarith
  have hd' : |ψ x - θ x| ≤ η / 2 * x := by
    simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_pos hxpos] using hd
  have hl' : |5 * log x - 5| ≤ η / 2 * x := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_pos hxpos] using hl
  have hdiff' : ψ x - θ x ≤ η / 2 * x := (le_abs_self _).trans hd'
  have hlog' : 5 * log x - 5 ≤ η / 2 * x := (le_abs_self _).trans hl'
  have hU : a*x - U x ≤ 5 * log x - 5 := (abs_sub_le_iff.mp (U_bound x hx)).2
  have hpsi := psi_ge_weighted x hxpos
  linarith

/-- The adapted Chebyshev upper bound with an arbitrarily small error term. -/
theorem eventually_psi_upper (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ψ x ≤ ((6/5 : ℝ) * a + η) * x := by
  have h_logsq : (fun x : ℝ => 5 * (log x)^2 + 180) =o[atTop] (fun x : ℝ => x) :=
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).const_mul_left (5 : ℝ)).add
      (isLittleO_const_id_atTop (180 : ℝ))
  have hsmall := h_logsq.bound (c := η) hη
  filter_upwards [hsmall, eventually_ge_atTop (30 : ℝ), eventually_ge_atTop (5 : ℝ),
    eventually_ge_atTop (3 : ℝ)] with x hxsmall hx30 hx5 hx3
  have hxpos : 0 < x := by linarith
  have hlog_nonneg : 0 ≤ log x := log_nonneg (by linarith)
  have hlog1 : 1 ≤ log x := by
    rw [le_log_iff_exp_le hxpos]
    exact le_trans Real.exp_one_lt_three.le hx3
  have hlog6 : 1 ≤ log 6 := by
    rw [le_log_iff_exp_le (by norm_num : (0 : ℝ) < 6)]
    exact le_trans Real.exp_one_lt_three.le (by norm_num)
  have hrem_small : 5 * (log x)^2 + 180 ≤ η * x := by
    have hnonneg : 0 ≤ 5 * (log x)^2 + 180 := by nlinarith [sq_nonneg (log x)]
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg hxpos.le] using hxsmall
  have hfloor_le : (⌊log (x / 5) / log 6⌋₊ : ℝ) ≤ log (x / 5) / log 6 := by
    apply Nat.floor_le
    apply div_nonneg
    · apply log_nonneg
      exact one_le_div (by norm_num : (0 : ℝ) < 5) |>.mpr hx5
    · linarith
  have hlog_div_le : log (x / 5) ≤ log x := by
    apply log_le_log
    · positivity
    · exact div_le_self hxpos.le (by norm_num : (1 : ℝ) ≤ 5)
  have hmiddle :
      (⌊log (x / 5) / log 6⌋₊ : ℝ) * (5 * log x - 5) ≤ 5 * (log x)^2 := by
    have hfactor_nonneg : 0 ≤ 5 * log x - 5 := by nlinarith
    have hdiv_le_log : log (x / 5) / log 6 ≤ log x :=
      div_le_of_le_mul₀ (by linarith) hlog_nonneg
        (by nlinarith [hlog_div_le, hlog6, hlog_nonneg])
    calc
      (⌊log (x / 5) / log 6⌋₊ : ℝ) * (5 * log x - 5)
          ≤ (log (x / 5) / log 6) * (5 * log x - 5) :=
            mul_le_mul_of_nonneg_right hfloor_le hfactor_nonneg
      _ ≤ log x * (5 * log x - 5) := by
        exact mul_le_mul_of_nonneg_right hdiv_le_log hfactor_nonneg
      _ ≤ 5 * (log x)^2 := by nlinarith
  have hup := psi_upper_coarse x hx30
  nlinarith

/-- For every `0<c<5/6`, the interval `(c*x,x]` contains a prime for all
sufficiently large real `x`. This uses only the Chebyshev estimates above. -/
theorem eventually_prime_near (c : ℝ) (hc : 0 < c) (hc5 : c < 5/6) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ c*x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  let G := a - (6/5 : ℝ) * a * c
  have hG : 0 < G := by
    dsimp [G]
    have hp : 0 < a * ((5/6 : ℝ) - c) := mul_pos a_pos (by linarith)
    nlinarith
  let η := G / 4
  have hη : 0 < η := by dsimp [η]; linarith
  have hcoeff : ((6/5 : ℝ) * a + η) * c < a - η := by
    have hfac : 0 < G * (3 - c) / 4 := by
      apply div_pos (mul_pos hG (by linarith)) (by norm_num)
    have hid : (a - η) - (((6/5 : ℝ) * a + η) * c) = G * (3 - c) / 4 := by
      dsimp [η, G]
      ring
    linarith
  have hcx : Tendsto (fun x : ℝ => c*x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hlo := eventually_theta_lower η hη
  have hup := hcx.eventually (eventually_psi_upper η hη)
  filter_upwards [hlo, hup, eventually_ge_atTop (1 : ℝ)] with x hlo hup hx
  have hxpos : 0 < x := by linarith
  have hcx_le : c*x ≤ x := by nlinarith
  have hcst := mul_lt_mul_of_pos_right hcoeff hxpos
  have htheta : θ (c*x) < θ x := by
    have := Chebyshev.theta_le_psi (c*x)
    nlinarith
  by_contra h
  have hno : ∀ p : ℕ, p.Prime → c*x < (p : ℝ) → (p : ℝ) ≤ x → False := by
    intro p hp hlow hhigh
    exact h ⟨p, hp, hlow, hhigh⟩
  have heq := BosePrimeGap.theta_eq_of_no_prime hcx_le hno
  linarith

/-- Every constant below `5/6` is an eventual normalized lower bound, with
no prime-gap assumption. -/
theorem eventually_ratio_gt {r : ℕ} (hr : 2 ≤ r) (c : ℝ)
    (hc : 0 < c) (hc5 : c < 5/6) :
    ∀ᶠ N : ℕ in atTop, c < (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N := by
  have hr0 : r ≠ 0 := by omega
  have hroot := BoseAsymptotic.scale_tendsto r (by omega)
  filter_upwards [hroot.eventually (eventually_prime_near c hc hc5),
    eventually_ge_atTop 1] with N hN hNpos
  obtain ⟨p, hp, hlo, hup⟩ := hN
  have hp_powR : (p : ℝ)^r ≤ (N : ℝ) := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ (p : ℝ) by positivity) hup r
    simpa only [BoseAsymptotic.scale_pow r N hr0] using h
  have hp_pow : p^r ≤ N := by exact_mod_cast hp_powR
  have hp_sub : p^r - 1 ≤ N := by omega
  have hp_f : p ≤ Erdos241.f N r := BoseBound.bose_chowla_le_of_pow_le hp.isPrimePow hr hp_sub
  apply (lt_div_iff₀ (BoseAsymptotic.scale_pos (r := r) (by omega))).2
  exact hlo.trans_le (by exact_mod_cast hp_f)

/-- Unconditional normalized liminf estimate, valid for every `r ≥ 2`. -/
theorem liminf_ratio_ge_five_sixths {r : ℕ} (hr : 2 ≤ r) :
    (5 / 6 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop := by
  let L := Filter.liminf
    (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop
  have hhalf : (1/2 : ℝ) ≤ L := BoseCounting.liminf_ratio_ge_half hr
  have hupper := BoseCounting.eventually_ratio_bounded (r := r) (by omega)
  have hco : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) :=
    IsCoboundedUnder.of_frequently_le hupper.frequently
  by_contra h
  have hL : L < 5/6 := lt_of_not_ge h
  let c := (L + 5/6) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hc5 : c < 5/6 := by dsimp [c]; linarith
  have he := (eventually_ratio_gt hr c hc hc5).mono fun _ h => h.le
  have hb : c ≤ L := le_liminf_of_le hco he
  dsimp [c] at hb
  linarith

#print axioms eventually_theta_lower
#print axioms eventually_psi_upper
#print axioms eventually_prime_near
#print axioms eventually_ratio_gt
#print axioms liminf_ratio_ge_five_sixths

end BoseChebyshev
