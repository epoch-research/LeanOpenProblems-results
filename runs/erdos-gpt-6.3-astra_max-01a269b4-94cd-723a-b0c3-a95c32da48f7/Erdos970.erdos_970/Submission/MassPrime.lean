import Submission.SelDef

/-!
An elementary lower bound for the reciprocal sum on `(L, L^b]`. No prime
number theorem is needed: use Chebyshev's lower bound for prime counting,
followed by Abel summation. In particular, we only need a one-sided bound
and may lose a constant factor in front of `log b`.
-/

set_option autoImplicit false

noncomputable section
namespace E970.MassAux
open Real Finset Filter MeasureTheory

lemma card_seg_le {x : ℝ} (hx : 0 ≤ x) : ((seg x).card:ℝ) ≤ x := by
  simpa only [seg, Nat.card_Ioc, Nat.sub_zero] using Nat.floor_le hx

lemma card_pr_le (a : ℝ) {x : ℝ} (hx : 0 ≤ x) : ((pr a x).card:ℝ) ≤ x := by
  have h : pr a x ⊆ seg x := fun p hp ↦
    mem_seg.mpr ⟨(mem_pr.mp hp).1.pos, (mem_pr.mp hp).2.2⟩
  exact (Nat.cast_le.mpr (card_le_card h)).trans (card_seg_le hx)

private def c (n : ℕ) : ℝ := if n.Prime then 1 else 0

private def pc (x : ℝ) : ℝ := ∑ n ∈ Icc 0 ⌊x⌋₊, c n

private lemma pc_eq (x : ℝ) : pc x = (Nat.primeCounting ⌊x⌋₊:ℝ) := by
  have h : (Icc 0 ⌊x⌋₊).filter Nat.Prime = Nat.primesLE ⌊x⌋₊ := by
    ext n
    simp [Nat.mem_primesLE, and_comm]
  rw [pc, ← Nat.primesLE_card_eq_primeCounting]
  simp only [c, ← sum_filter, h, sum_const, nsmul_eq_mul, mul_one]

private lemma pc_upper {x : ℝ} (hx : 0 ≤ x) : pc x ≤ x := by
  have h : pr 0 x = Nat.primesLE ⌊x⌋₊ := by
    ext n
    simp only [mem_pr, Nat.mem_primesLE, Nat.le_floor_iff hx, Nat.cast_pos]
    exact ⟨fun h ↦ ⟨h.2.2, h.1⟩, fun h ↦ ⟨h.2, h.2.pos, h.1⟩⟩
  rw [pc_eq, ← Nat.primesLE_card_eq_primeCounting, ← h]
  exact card_pr_le 0 hx

private lemma pc_lower {x : ℝ} (hx : 100 ≤ x) : x / 8 / log x ≤ pc x := by
  have hx1 : 1 < x := by linarith
  have hlog : log (x+2) ≤ x/4 := by
    have h := log_le_sub_one_of_pos (show 0 < (x+2)/8 by linarith)
    rw [log_div (by linarith) (by norm_num)] at h
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]
  rw [pc_eq]
  refine le_trans ?_ (Chebyshev.pi_ge' hx1)
  apply div_le_div_of_nonneg_right _ (log_nonneg hx1.le)
  nlinarith [log_two_gt_d9]

private lemma abel_primes {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∑ p ∈ pr a b, (1:ℝ)/p = b⁻¹ * pc b - a⁻¹ * pc a + ∫ u in a..b, (u^2)⁻¹ * pc u := by
  have ha0 : 0 ≤ a := by linarith
  have h : pr a b = (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    ext n
    simp only [mem_pr, mem_filter, mem_Ioc, Nat.floor_lt ha0, Nat.le_floor_iff (ha0.trans hab)]
    tauto
  rw [h, sum_filter]
  trans ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (n:ℝ)⁻¹ * c n
  · refine sum_congr rfl fun n _ ↦ ?_
    simp [c, one_div]
  have hdiff : ∀ u ∈ Set.Icc a b, DifferentiableAt ℝ (fun u : ℝ ↦ u⁻¹) u := by
    intro u hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    fun_prop
  have hint : IntegrableOn (deriv (fun u : ℝ ↦ u⁻¹)) (Set.Icc a b) := by
    rw [deriv_inv']
    refine ContinuousOn.integrableOn_Icc fun u hu ↦ ContinuousAt.continuousWithinAt ?_
    have hu0 : u ^ 2 ≠ 0 := pow_ne_zero _ (by linarith [hu.1])
    fun_prop
  rw [sum_mul_eq_sub_sub_integral_mul c ha0 hab hdiff hint, ← intervalIntegral.integral_of_le hab]
  simp only [pc, deriv_inv, neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add]

private lemma abel_integral {a b : ℝ} (ha : 100 ≤ a) (hab : a ≤ b) :
    1/8 * (log (log b) - log (log a)) ≤ ∫ u in a..b, (u^2)⁻¹ * pc u := by
  have ha1 : 1 < a := by linarith
  rw [← integral_inv_div_log ha1 (ha1.trans_le hab), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab ?_ ?_ ?_
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine ContinuousOn.integrableOn_Icc fun u hu ↦ ContinuousAt.continuousWithinAt ?_
    have hu0 : u ≠ 0 := by linarith [hu.1]
    have hul : log u ≠ 0 := (log_pos (ha1.trans_le hu.1)).ne'
    fun_prop
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine integrableOn_mul_sum_Icc c (m := 0) (by linarith : 0 ≤ a) ?_
    refine ContinuousOn.integrableOn_Icc fun u hu ↦ ContinuousAt.continuousWithinAt ?_
    have hu0 : u ^ 2 ≠ 0 := pow_ne_zero _ (by linarith [hu.1])
    fun_prop
  · intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hul := log_pos (ha1.trans_le hu.1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pc_lower (ha.trans hu.1))
      (show 0 ≤ (u^2)⁻¹ by positivity))
    exact le_of_eq (by field_simp)

/-- A fixed arbitrarily large lower bound for the mean number of prime divisors
in the prescribed range. -/
lemma reciprocal_lower (M : ℝ) : ∀ᶠ b : ℝ in atTop, ∀ᶠ L : ℝ in atTop,
    M ≤ ∑ p ∈ pr L (L^b), (1:ℝ)/p := by
  filter_upwards [eventually_ge_atTop 1, tendsto_log_atTop.eventually
    (eventually_ge_atTop (8*(M+1)))] with b hb hlog
  filter_upwards [eventually_ge_atTop 100] with L hL
  have h1 : 1 < L := by linarith
  have h0 : 0 < L := by linarith
  have hle : L ≤ L^b := self_le_rpow_of_one_le h1.le hb
  have h := abel_integral hL hle
  rw [log_rpow h0, log_mul (by linarith) (log_pos h1).ne'] at h
  have hneg : L⁻¹ * pc L ≤ 1 := by
    rw [inv_mul_le_iff₀ h0, mul_one]
    exact pc_upper h0.le
  have hpos : 0 ≤ (L^b)⁻¹ * pc (L^b) := by rw [pc_eq]; positivity
  rw [abel_primes h1 hle]
  linarith

end E970.MassAux
