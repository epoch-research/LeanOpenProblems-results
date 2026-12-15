import Submission.SMDivisors

/-!
# Approximation on a fixed multiple of the main interval

The truncation error vanishes if a prime in a suitable band divides the input.
On the exceptional set the variance of the prime hit count pays for the error.
Mertens' estimate lets us make the mass of the band large before choosing the
fixed multiple `C` of `X`.
-/

noncomputable section
namespace ET.SM
open Finset Real Filter

lemma abs_smooth (y n : ℕ) : |smooth y n| ≤ 1 := by unfold smooth; split <;> simp

/-- Charge the error to the second moment of the centered hit count. -/
lemma raw_error {a X N T δ : ℝ} (ha : 0 < a) (hX : 1 < X) {y : ℕ} (hy : X^a ≤ y)
    (hNX : N ≤ X^2) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ y ∧ N ≤ (p:ℝ)*T)
    (hc : (s.card:ℝ)^2 ≤ N) (hm : 1 ≤ mass s) (hδ : 5*(1 + bound a) ≤ δ*mass s) :
    (∑ n ∈ box 0 N, |smooth y n - raw (support y T) weight n|) ≤ δ*N := by
  have hb := bound_pos a
  have hM := zero_lt_one.trans_le hm
  have hN := (sq_nonneg _).trans hc
  have hv := hits_variance s (fun p hp ↦ (hs p hp).1) N hN
  have point (n : ℕ) (hn : n ∈ box 0 N) :
      |smooth y n - raw (support y T) weight n| * (mass s)^2 ≤
        (1 + bound a) * (hits s n - mass s)^2 := by
    have hn₀ := pos_of_mem_box hn
    have hnN := ((mem_box le_rfl).mp hn).2
    by_cases hhit : hits s n = 0
    · rw [hhit, zero_sub, neg_sq]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (abs_smooth y n)
        (raw_bound ha hX hy hn₀ (hnN.trans hNX) T))) (sq_nonneg _)
    · obtain ⟨p, hp, hpn⟩ := exists_ne_zero_of_sum_ne_zero hhit
      have hd : p ∣ n := by by_contra h; exact hpn (if_neg h)
      obtain ⟨hp, hpy, hpT⟩ := hs p hp
      rw [raw_eq_smooth hn₀ hp hd hpy (hnN.trans hpT), sub_self, abs_zero, zero_mul]
      positivity
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hM)).mp
  rw [sum_mul]
  calc
    _ ≤ ∑ n ∈ box 0 N, (1 + bound a) * (hits s n - mass s)^2 := sum_le_sum point
    _ ≤ (1 + bound a) * (N * mass s + 4 * (s.card : ℝ)^2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ (1 + bound a) * (5*N*mass s) :=
      mul_le_mul_of_nonneg_left (by linarith only [hc, mul_le_mul_of_nonneg_left hm hN])
        (by positivity)
    _ = (5*(1 + bound a)) * (N*mass s) := by ring
    _ ≤ (δ*mass s) * (N*mass s) := mul_le_mul_of_nonneg_right hδ (by positivity)
    _ = _ := by ring

lemma prime_card_sq (P : ℝ) {Q : ℝ} (hQ : 0 ≤ Q) : ((primes P Q).card : ℝ)^2 ≤ Q^2 := by
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [box, Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hQ)

/-- For any prescribed mass, lower the left endpoint exponent sufficiently. -/
lemma band_mass {α H : ℝ} (hα : 0 < α) (hH : 0 < H) :
    ∃ b : ℝ, 0 < b ∧ 2*b ≤ α ∧ ∀ᶠ X : ℝ in atTop,
      H ≤ mass (primes (X^(2*b)) (X^α)) := by
  obtain ⟨K, hK, hM⟩ := mertens
  let b := exp (log α - (H + K)) / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have he : 2*b = exp (log α - (H + K)) := by dsimp [b]; ring
  have hba : 2*b ≤ α := by
    rw [he]
    exact (exp_le_exp.mpr (sub_le_self _ (by positivity))).trans_eq (exp_log hα)
  refine ⟨b, hb, hba, ?_⟩
  have hb₂ : 0 < 2*b := by positivity
  filter_upwards [eventually_gt_atTop (1:ℝ), (tendsto_rpow_atTop hb₂).eventually_ge_atTop 2]
    with X hX hx
  have hX₀ := zero_lt_one.trans hX
  have hl := log_pos hX
  have he' : log (2*b) = log α - (H + K) := by rw [he, log_exp]
  have h := hM _ _ hx (rpow_le_rpow_of_exponent_le hX.le hba)
  rw [log_rpow hX₀, log_rpow hX₀, log_mul hα.ne' hl.ne', log_mul hb₂.ne' hl.ne', he',
    abs_le] at h
  linarith only [h.1]

lemma trunc_le {X b R : ℝ} (hX : 0 < X) (hR : 0 < R) (h : 1/R ≤ X^b) :
    X^(1-b) ≤ R*X := by
  rw [rpow_sub hX, rpow_one, div_le_iff₀ (rpow_pos_of_pos hX _)]
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hR).mp h) hX.le]

/-- The same cutoff exponent works on every fixed dilate of `(0,X]`. -/
lemma raw_model (a : ℝ) (ha : 0 < a) (δ : ℝ) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ C : ℝ, 0 < C → ∀ᶠ X : ℝ in atTop,
      0 < X ∧ X^(1-b) ≤ δ*X ∧ ∀ y : ℕ, X^a ≤ y →
        (∀ n ∈ box 0 (C*X), |raw (support y (X^(1-b))) weight n| ≤ bound a) ∧
        (∑ n ∈ box 0 (C*X), |smooth y n - raw (support y (X^(1-b))) weight n|) ≤ δ*(C*X) := by
  let α := min a (1/4)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαa : α ≤ a := min_le_left _ _
  have hα4 : α ≤ 1/4 := min_le_right _ _
  let H := max 1 (5*(1 + bound a) / δ)
  have hH : 1 ≤ H := le_max_left _ _
  obtain ⟨b, hb, hbα, hm⟩ := band_mass hα (zero_lt_one.trans_le hH)
  have hb₁ : b < 1 := by linarith only [hbα, hα4]
  refine ⟨b, hb, hb₁, ?_⟩
  intro C hC
  have hR := tendsto_rpow_atTop hb
  filter_upwards [eventually_gt_atTop (1:ℝ), hm, hR.eventually_ge_atTop C,
    hR.eventually_ge_atTop (1/δ), hR.eventually_ge_atTop (1/C)] with X hX hm hCX hδX hCX'
  have hX₀ := zero_lt_one.trans hX
  have hQ : (X^α)^2 ≤ C*X := by
    rw [sq, ← rpow_add hX₀]
    exact (rpow_le_rpow_of_exponent_le hX.le (by linarith only [hbα, hα4])).trans
      (trunc_le hX₀ hC hCX')
  have hNX : C*X ≤ X^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (hCX.trans ((rpow_le_rpow_of_exponent_le hX.le hb₁.le).trans_eq (rpow_one X))) hX₀.le
  have hNT : C*X ≤ X^(2*b) * X^(1-b) := by
    rw [← rpow_add hX₀, show 2*b + (1-b) = b + 1 by ring, rpow_add hX₀, rpow_one]
    exact mul_le_mul_of_nonneg_right hCX hX₀.le
  refine ⟨hX₀, trunc_le hX₀ hδ hδX, ?_⟩
  intro y hy
  refine ⟨fun n hn ↦ raw_bound ha hX hy (pos_of_mem_box hn)
    (((mem_box le_rfl).mp hn).2.trans hNX) _, ?_⟩
  refine raw_error ha hX hy hNX (primes (X^(2*b)) (X^α)) ?_
    ((prime_card_sq _ (by positivity)).trans hQ) (hH.trans hm) ?_
  · intro p hp
    obtain ⟨⟨hpl, hpu⟩, hp⟩ := (mem_primes (by positivity)).mp hp
    exact ⟨hp, Nat.cast_le.mp ((hpu.trans (rpow_le_rpow_of_exponent_le hX.le hαa)).trans hy),
      hNT.trans (mul_le_mul_of_nonneg_right hpl.le (by positivity))⟩
  · rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hm)

end ET.SM
