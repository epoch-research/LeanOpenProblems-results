import FormalConjecturesUtil

/-!
# Smoothed logarithmic Euler mass

For `t > 0`, compare the prime weight `-log (1-1/p) * p^(-t)` with the
logarithm `-log (1-p^(-1-t))` of the local Euler factor. Their difference
is nonnegative, tends pointwise to zero, and is bounded by `2/p²`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Third10

open Filter Topology

noncomputable section

private def damp (t : ℝ) (p : Nat.Primes) : ℝ :=
  Real.exp (-t * Real.log (p : ℕ))

private def smoothTerm (t : ℝ) (p : Nat.Primes) : ℝ :=
  -Real.log (1 - (p : ℝ)⁻¹) * damp t p

private def eulerTerm (t : ℝ) (p : Nat.Primes) : ℝ :=
  -Real.log (1 - (p : ℝ)⁻¹ * damp t p)

private def gap (t : ℝ) (p : Nat.Primes) : ℝ :=
  smoothTerm t p - eulerTerm t p

private lemma prime_inv_le_half (p : Nat.Primes) : (p : ℝ)⁻¹ ≤ 1 / 2 := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  rw [inv_le_iff_one_le_mul₀ (by linarith : (0 : ℝ) < p)]
  linarith

private lemma damp_le_one {t : ℝ} (ht : 0 ≤ t) (p : Nat.Primes) : damp t p ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
    (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le))

private lemma prime_rpow_eq (t : ℝ) (p : Nat.Primes) :
    (p : ℝ) ^ (-(1 + t)) = (p : ℝ)⁻¹ * damp t p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
  rw [neg_add, Real.rpow_add hp, Real.rpow_neg_one, Real.rpow_def_of_pos hp]
  simp only [damp, mul_comm (Real.log (p : ℕ))]

/-- Concavity gives the sign. For the upper bound the linear terms cancel,
leaving at most the quadratic remainder of `-log (1-x)`. -/
private lemma log_gap_bound {x u : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 1 / 2)
    (hu₀ : 0 ≤ u) (hu : u ≤ 1) :
    0 ≤ -Real.log (1 - x) * u - (-Real.log (1 - x * u)) ∧
    -Real.log (1 - x) * u - (-Real.log (1 - x * u)) ≤ 2 * x ^ 2 := by
  have h₁ : 0 < 1 - x := by linarith
  have hxu : x * u ≤ x := mul_le_of_le_one_right hx₀ hu
  have h₂ : 0 < 1 - x * u := by linarith
  constructor
  · have hc := strictConcaveOn_log_Ioi.concaveOn.2 (x := 1 - x) (y := 1)
      h₁ (zero_lt_one : (0 : ℝ) < 1) hu₀ (sub_nonneg.mpr hu) (show u + (1 - u) = 1 by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at hc
    rw [show u * (1 - x) + (1 - u) = 1 - x * u by ring] at hc
    linarith only [hc]
  · have hlin := Real.log_le_sub_one_of_pos h₂
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h₁)
    rw [Real.log_inv] at hlog
    have hrem : -Real.log (1 - x) - x ≤ 2 * x ^ 2 := calc
      _ ≤ (1 - x)⁻¹ - 1 - x := sub_le_sub_right hlog x
      _ = x ^ 2 / (1 - x) := by field_simp [h₁.ne']; ring
      _ ≤ 2 * x ^ 2 := by
        rw [div_le_iff₀ h₁]
        nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
    have hm := mul_le_mul_of_nonneg_right hrem hu₀
    have hs := mul_le_of_le_one_right (show 0 ≤ 2 * x ^ 2 by positivity) hu
    linarith only [hlin, hm, hs]

private lemma gap_norm_le {t : ℝ} (ht : 0 ≤ t) (p : Nat.Primes) :
    ‖gap t p‖ ≤ 2 * ((p : ℝ)⁻¹) ^ 2 := by
  have h := log_gap_bound (x := (p : ℝ)⁻¹) (by positivity) (prime_inv_le_half p)
    (Real.exp_pos _).le (damp_le_one ht p)
  exact (Real.norm_of_nonneg (show 0 ≤ gap t p from h.1)).le.trans h.2

private lemma bound_summable : Summable (fun p : Nat.Primes ↦ 2 * ((p : ℝ)⁻¹) ^ 2) := by
  have h : Summable (fun p : Nat.Primes ↦ ((p : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).subtype Nat.Prime
  simpa only [inv_pow] using h.mul_left (2 : ℝ)

private lemma euler_summable {t : ℝ} (ht : 0 < t) : Summable (eulerTerm t) := by
  have hr : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-(1 + t))) :=
    (Real.summable_nat_rpow.mpr (show -(1 + t) < -1 by linarith)).subtype Nat.Prime
  refine (Real.summable_log_one_add_of_summable hr.neg).neg.congr (fun p ↦ ?_)
  simp only [eulerTerm, sub_eq_add_neg, prime_rpow_eq]

/-- At every positive smoothing parameter the weighted prime series converges. -/
theorem smooth_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun p : Nat.Primes ↦ (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹)) *
      Real.exp (-t * Real.log (p : ℕ))) := by
  have hd : Summable (gap t) := bound_summable.of_norm_bounded (gap_norm_le ht.le)
  exact (hd.add (euler_summable ht)).congr (fun p ↦ sub_add_cancel _ _)

private def stepSize (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma stepSize_pos (n : ℕ) : 0 < stepSize n := by unfold stepSize; positivity

private lemma stepSize_zero : Tendsto stepSize atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma gap_zero : Tendsto (fun n : ℕ ↦ ∑' p, gap (stepSize n) p) atTop (𝓝 0) := by
  have hd (p : Nat.Primes) : Tendsto (fun n ↦ damp (stepSize n) p) atTop (𝓝 1) := by
    simpa only [damp, neg_zero, zero_mul, Real.exp_zero] using
      (stepSize_zero.neg.mul_const (Real.log (p : ℕ))).rexp
  have hpoint (p : Nat.Primes) : Tendsto (fun n ↦ gap (stepSize n) p) atTop (𝓝 0) := by
    have hx : 1 - (p : ℝ)⁻¹ * 1 ≠ 0 := by linarith [prime_inv_le_half p]
    have h₁ := (hd p).const_mul (-Real.log (1 - (p : ℝ)⁻¹))
    have h₂ := (((hd p).const_mul (p : ℝ)⁻¹).const_sub 1).log hx
    simpa only [gap, smoothTerm, eulerTerm, mul_one, sub_self] using h₁.sub h₂.neg
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (g := fun _ : Nat.Primes ↦ (0 : ℝ)) bound_summable hpoint
    (Eventually.of_forall (fun n ↦ gap_norm_le (stepSize_pos n).le))

private lemma exp_eulerTerm {t : ℝ} (ht : 0 < t) :
    (Real.exp (∑' p, eulerTerm t p) : ℂ) = riemannZeta ((1 + t : ℝ) : ℂ) := by
  have hs : 1 < ((1 + t : ℝ) : ℂ).re := by simpa using ht
  have hcast (p : Nat.Primes) : ((eulerTerm t p : ℝ) : ℂ) =
      -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-((1 + t : ℝ) : ℂ))) := by
    have hle := mul_le_of_le_one_right (show 0 ≤ (p : ℝ)⁻¹ by positivity) (damp_le_one ht.le p)
    have hpos : 0 ≤ 1 - (p : ℝ)⁻¹ * damp t p := by linarith [prime_inv_le_half p]
    rw [eulerTerm, Complex.ofReal_neg, Complex.ofReal_log hpos, Complex.ofReal_sub,
      Complex.ofReal_one, ← prime_rpow_eq, Complex.ofReal_cpow (Nat.cast_nonneg (p : ℕ)),
      Complex.ofReal_natCast, Complex.ofReal_neg]
  rw [Complex.ofReal_exp, Complex.ofReal_tsum]
  simp_rw [hcast]
  exact (EulerProduct.exp_tsum_primes_log_eq_tsum (summable_riemannZetaSummand hs)).trans
    (tsum_riemannZetaSummand hs)

private lemma euler_zero :
    Tendsto (fun n : ℕ ↦ (∑' p, eulerTerm (stepSize n) p) + Real.log (stepSize n))
      atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ ↦ ((1 + stepSize n : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun n ↦ ?_)⟩
    · simpa only [add_zero, Complex.ofReal_one] using (stepSize_zero.const_add 1).ofReal
    · change ((1 + stepSize n : ℝ) : ℂ) ≠ 1
      exact_mod_cast (ne_of_gt (lt_add_of_pos_right 1 (stepSize_pos n)))
  have hr : Tendsto (fun n : ℕ ↦ stepSize n * Real.exp (∑' p, eulerTerm (stepSize n) p))
      atTop (𝓝 1) := by
    rw [← tendsto_ofReal_iff, Complex.ofReal_one]
    apply (riemannZeta_residue_one.comp hs).congr
    intro n
    simp only [Function.comp_apply, Complex.ofReal_mul, exp_eulerTerm (stepSize_pos n),
      Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_left]
  have hlog := hr.log one_ne_zero
  rw [Real.log_one] at hlog
  exact hlog.congr (fun n ↦ by
    rw [Real.log_mul (stepSize_pos n).ne' (Real.exp_pos _).ne', Real.log_exp, add_comm])

/-- The smoothed logarithmic Euler mass, normalized by `log t` at `t = 1/(n+1)`, tends to zero. -/
theorem smooth_euler_zero :
    Tendsto (fun n : ℕ ↦ (∑' p : Nat.Primes, (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹)) *
      Real.exp (-((1 : ℝ) / (n + 1)) * Real.log (p : ℕ))) + Real.log ((1 : ℝ) / (n + 1)))
      atTop (𝓝 0) := by
  have h := gap_zero.add euler_zero
  rw [zero_add] at h
  apply h.congr
  intro n
  have hsm : Summable (smoothTerm (stepSize n)) := smooth_summable (stepSize_pos n)
  have hg : (∑' p, gap (stepSize n) p) =
      (∑' p, smoothTerm (stepSize n) p) - ∑' p, eulerTerm (stepSize n) p :=
    hsm.tsum_sub (euler_summable (stepSize_pos n))
  change (∑' p, gap (stepSize n) p) + ((∑' p, eulerTerm (stepSize n) p) + Real.log (stepSize n)) =
    (∑' p, smoothTerm (stepSize n) p) + Real.log (stepSize n)
  rw [hg]
  ring

end

end Erdos970.Third10
