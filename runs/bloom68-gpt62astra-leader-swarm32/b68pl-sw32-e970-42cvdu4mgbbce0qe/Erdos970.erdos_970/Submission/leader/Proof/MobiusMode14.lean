import FormalConjecturesUtil
import Submission.Proof.ClipAPEndpoints2

/-! # Differentiated Möbius-character modes

A finite Fourier test in `log n / L` can use the mode with weight
`(log n / L)^k` at any fixed order. It equals a derivative of the reciprocal
Dirichlet L-function, avoiding integration by parts in the frequency variable.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.MobiusMode14
open Complex Metric Filter ArithmeticFunction DirichletCharacter
open scoped Topology ArithmeticFunction.Moebius
variable {q : ℕ} [NeZero q]

noncomputable def twist (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  fun n => χ n * (↑(μ n) : ℂ)

noncomputable def mode (χ : DirichletCharacter ℂ q) (k : ℕ) (L : ℝ) (s : ℂ) : ℂ :=
  LSeries (fun n => (Complex.log n / (L : ℂ))^k * twist χ n) s

omit [NeZero q] in
private theorem conv (χ : DirichletCharacter ℂ q) : LSeries.abscissaOfAbsConv (twist χ) ≤ 1 := by
  suffices h : LSeries.abscissaOfAbsConv (twist χ) ≤ ((1:ℝ) : EReal) by simpa using h
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  apply DirichletCharacter.LSeriesSummable_mul χ
  exact LSeriesSummable_moebius_iff.mpr (by simpa using hy)

lemma twist_eq_inv (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (twist χ) s = (χ.LFunction s)⁻¹ := by
  have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [χ.LFunction_eq_LSeries hs]
  exact eq_inv_of_mul_eq_one_right h

private lemma powlog (f : ℕ → ℂ) (k : ℕ) (n : ℕ) :
    (LSeries.logMul^[k] f) n = (Complex.log n)^k * f n := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ]; ring

/-- Exact Fourier mode identity. No bound on the L-function is assumed. -/
theorem mode_norm (χ : DirichletCharacter ℂ q) (k : ℕ) {L : ℝ} (hL : 0 < L) {s : ℂ}
    (hs : 1 < s.re) :
    ‖mode χ k L s‖ = ‖iteratedDeriv k (fun z => (χ.LFunction z)⁻¹) s‖ / L ^ k := by
  have he : LSeries (twist χ) =ᶠ[𝓝 s] fun z => (χ.LFunction z)⁻¹ := by
    have h := (isOpen_lt continuous_const continuous_re).mem_nhds hs
    exact Filter.eventually_of_mem h (fun _ h' => twist_eq_inv χ h')
  rw [← he.iteratedDeriv_eq k, LSeries_iteratedDeriv]
  · have heq : (fun n : ℕ => (Complex.log n / (L : ℂ))^k * twist χ n) =
        ((L : ℂ)^k)⁻¹ • (LSeries.logMul^[k] (twist χ)) := by
      funext n; rw [Pi.smul_apply, smul_eq_mul, powlog, div_pow]; ring
    rw [mode, heq, LSeries_smul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hL]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    ring
  · exact (conv χ).trans_lt (by exact_mod_cast hs)

private lemma leibniz_isolate {f g h : ℂ → ℂ} {s : ℂ} (n : ℕ)
    (hf : AnalyticAt ℂ f s) (hg : AnalyticAt ℂ g s) (he : f * g =ᶠ[𝓝 s] h) :
    iteratedDeriv n f s * g s = iteratedDeriv n h s - ∑ j ∈ Finset.range n,
      (n.choose j : ℂ) * iteratedDeriv j f s * iteratedDeriv (n-j) g s := by
  have hh := he.iteratedDeriv_eq n
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_range_succ] at hh
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero] at hh
  linear_combination hh

/-- Finite-order quotient estimate at a single point. All upper derivative bounds
are at the center, not on a strip or disk. `h` need only be equal to `f * g` locally. -/
theorem quotient_bound {f g h : ℂ → ℂ} {s : ℂ} (k : ℕ)
    (hf : AnalyticAt ℂ f s) (hg : AnalyticAt ℂ g s) (he : f * g =ᶠ[𝓝 s] h)
    (hg0 : g s ≠ 0) {A B M : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hinv : ‖(g s)⁻¹‖ ≤ B) (hnum : ∀ j ≤ k, ‖iteratedDeriv j h s‖ ≤ A)
    (hden : ∀ j, 0 < j → j ≤ k → ‖iteratedDeriv j g s‖ ≤ M) :
    ‖iteratedDeriv k f s‖ ≤ A*B * (((1+(2:ℝ)^k)*B*M)^k) := by
  let D := (1+(2:ℝ)^k)*B*M
  have hB0 : 0 ≤ B := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hD : 1 ≤ D := by
    apply one_le_mul_of_one_le_of_one_le _ hM
    exact one_le_mul_of_one_le_of_one_le (by linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k]) hB
  suffices hh : ∀ n ≤ k, ‖iteratedDeriv n f s‖ ≤ A*B*D^n from hh k le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hr := (eq_div_iff hg0).2 (leibniz_isolate n hf hg he)
    rw [hr, div_eq_mul_inv, norm_mul]
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
      exact mul_le_mul (hnum 0 (by omega)) hinv (norm_nonneg _) hA
    | succ i =>
      let T := A*B*D^i*M
      have hTi : A ≤ T := by
        have : A ≤ A*B := le_mul_of_one_le_right hA hB
        have : A ≤ A*B*D^i := this.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD))
        exact this.trans (le_mul_of_one_le_right (by positivity) hM)
      have hT0 : 0 ≤ T := hA.trans hTi
      have hsumm : (∑ j ∈ Finset.range (i+1), ‖((i+1).choose j : ℂ) * iteratedDeriv j f s *
          iteratedDeriv (i+1-j) g s‖) ≤ 2^k*T := by
        calc
          _ ≤ ∑ j ∈ Finset.range (i+1), ((i+1).choose j : ℝ)*T := by
            apply Finset.sum_le_sum
            intro j hj
            have hjl := Finset.mem_range.mp hj
            have hb := (ih j hjl (by omega)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (by omega : j ≤ i)) (by positivity))
            simp only [norm_mul, Complex.norm_natCast]
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hb (hden _ (by omega) (by omega)) (norm_nonneg _) (by positivity))
              (Nat.cast_nonneg _)
          _ = (∑ j ∈ Finset.range (i+1), ((i+1).choose j : ℝ))*T := (Finset.sum_mul _ _ _).symm
          _ ≤ 2^k*T := by
            apply mul_le_mul_of_nonneg_right _ hT0
            have hsum := Nat.sum_range_choose (i+1)
            rw [Finset.sum_range_succ] at hsum
            have hle : (∑ j ∈ Finset.range (i+1), (i+1).choose j) ≤ 2^(i+1) := by omega
            exact_mod_cast hle.trans (pow_le_pow_right₀ (by decide : 1 ≤ 2) hn)
      refine (mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hnum _ hn)
        ((norm_sum_le _ _).trans hsumm))) hinv (norm_nonneg _) (by positivity)).trans ?_
      calc
        (A + 2^k*T)*B ≤ (T + 2^k*T)*B := by gcongr
        _ = A*B*D^(i+1) := by rw [pow_succ]; dsimp [T, D]; ring

private theorem analytic_L (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ χ.LFunction s := by
  suffices H : DifferentiableOn ℂ χ.LFunction {z | 1 < z.re} from
    H.analyticOnNhd (isOpen_lt continuous_const continuous_re) _ hs
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply χ.differentiableAt_LFunction _ (.inl _)
  intro he
  subst he
  norm_num at hz

/-- Quantitative mode estimate from a reciprocal value bound and upper bounds on
positive derivatives of the L-function at the same point. -/
theorem mode_bound (χ : DirichletCharacter ℂ q) (k : ℕ) {L : ℝ} (hL : 0 < L) {s : ℂ}
    (hs : 1 < s.re) {B M : ℝ} (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hinv : ‖(χ.LFunction s)⁻¹‖ ≤ B)
    (hder : ∀ j, 0 < j → j ≤ k → ‖iteratedDeriv j χ.LFunction s‖ ≤ M) :
    ‖mode χ k L s‖ ≤ B * (((1+2^k)*B*M)/L)^k := by
  have h0 : χ.LFunction s ≠ 0 := χ.LFunction_eq_LSeries hs ▸ χ.LSeries_ne_zero_of_one_lt_re hs
  have ha := analytic_L χ hs
  have he : (fun z => (χ.LFunction z)⁻¹) * χ.LFunction =ᶠ[𝓝 s] (fun _ => 1) := by
    filter_upwards [ha.continuousAt.eventually_ne h0] with z hz using inv_mul_cancel₀ hz
  have hh := quotient_bound k (ha.inv h0) ha he h0 (by norm_num : (0:ℝ) ≤ 1) hB hM hinv
    (fun j _ => by simp only [iteratedDeriv_const]; split <;> simp) hder
  rw [mode_norm χ k hL hs, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by simpa only [one_mul, Pi.inv_def] using hh) (by positivity)

/-- The analytic derivative equals the logarithmic Dirichlet mode in norm. -/
lemma char_deriv_moment (χ : DirichletCharacter ℂ q) (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    ‖iteratedDeriv j χ.LFunction s‖ =
      ‖LSeries (LSeries.logMul^[j] (fun n : ℕ => χ n)) s‖ := by
  have he : χ.LFunction =ᶠ[𝓝 s] LSeries (fun n : ℕ => χ n) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
      (fun _ => χ.LFunction_eq_LSeries)
  rw [he.iteratedDeriv_eq j, LSeries_iteratedDeriv]
  · simp
  · rw [χ.absicssaOfAbsConv_eq_one (NeZero.ne _)]
    exact_mod_cast hs

/-- `mode_bound` with a supplied local numerator/denominator for the reciprocal,
e.g. an Euler factor or a pole-cleared principal character. -/
theorem mode_quotient (χ : DirichletCharacter ℂ q) (k : ℕ) {L : ℝ} (hL : 0 < L) {s : ℂ}
    (hs : 1 < s.re) {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g s)
    (he : (fun z => (χ.LFunction z)⁻¹) * g =ᶠ[𝓝 s] h) (hg0 : g s ≠ 0)
    {A B M : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hinv : ‖(g s)⁻¹‖ ≤ B) (hnum : ∀ j ≤ k, ‖iteratedDeriv j h s‖ ≤ A)
    (hden : ∀ j, 0 < j → j ≤ k → ‖iteratedDeriv j g s‖ ≤ M) :
    ‖mode χ k L s‖ ≤ A*B * (((1+2^k)*B*M)/L)^k := by
  have h0 : χ.LFunction s ≠ 0 := χ.LFunction_eq_LSeries hs ▸ χ.LSeries_ne_zero_of_one_lt_re hs
  have hh := quotient_bound k ((analytic_L χ hs).inv h0) hg he hg0 hA hB hM hinv hnum hden
  rw [mode_norm χ k hL hs, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by simpa only [Pi.inv_def] using hh) (by positivity)

/-- Amplification on a single vertical line: inverse cost `L^β`, each bounded
positive character moment costs `L^γ`. The gain exponent tends to infinity
with `k` once `β+γ<1`. Thresholds are uniform in both `q` and `s`. -/
theorem mode_saving (k : ℕ) (β γ a : ℝ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hk : β + (β+γ-1)*k < -a) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 < s.re → ‖(χ.LFunction s)⁻¹‖ ≤ L^β →
      (∀ j, 0 < j → j ≤ k → ‖LSeries (LSeries.logMul^[j] (fun n : ℕ => χ n)) s‖ ≤ L^γ) →
      ‖mode χ k L s‖ ≤ L^(-a) := by
  let d := β+(β+γ-1)*k
  let C := (1+(2:ℝ)^k)^k
  have hlim := (tendsto_rpow_atTop (by linarith [hk] : 0 < -a-d)).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (1:ℝ), hlim] with L hL hC
  intro q _ χ s hs hinv hm
  have hLp : 0 < L := by linarith
  have h := mode_bound χ k hLp hs (Real.one_le_rpow hL hβ) (Real.one_le_rpow hL hγ) hinv
    (fun j hj hj' => (char_deriv_moment χ j hs).trans_le (hm j hj hj'))
  have hd : ((1+2^k)*L^β*L^γ)/L = (1+2^k)*L^(β+γ-1) := by
    rw [Real.rpow_sub hLp, Real.rpow_add hLp, Real.rpow_one]; ring
  calc
    _ ≤ L^β * (((1+2^k)*L^β*L^γ)/L)^k := h
    _ = C*L^d := by
      rw [hd, mul_pow, ← Real.rpow_mul_natCast hLp.le, mul_left_comm, ← Real.rpow_add hLp]
    _ ≤ L^(-a-d)*L^d := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hLp.le _)
    _ = L^(-a) := by rw [← Real.rpow_add hLp]; ring_nf

end Erdos970.MobiusMode14
