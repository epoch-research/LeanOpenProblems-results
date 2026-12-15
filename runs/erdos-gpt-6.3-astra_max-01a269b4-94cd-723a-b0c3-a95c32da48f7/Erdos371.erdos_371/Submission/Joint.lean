import Submission.Decorrelation

/-!
# Rectangular discrepancy for pairs of largest prime factors

First bound the mass below a small power of `X` by counting prime factors
above that power. This extends the decorrelation estimate to arbitrary
cutoffs. Both factors in the product law use the *same* empirical CDF `F`.
-/

noncomputable section
namespace ET.Pairs
open Finset Filter Real

def F (X y : ℕ) := avg X (smooth y)

def J (X y z : ℕ) := corr X (smooth y) (smooth z) 1

lemma smooth_nn (y n : ℕ) : 0 ≤ smooth y n := by unfold smooth; split <;> simp

lemma smooth_le (y n : ℕ) : smooth y n ≤ 1 := (le_abs_self _).trans (SM.abs_smooth y n)

lemma F_nn (X y : ℕ) : 0 ≤ F X y := avg_nonneg (smooth_nn y)

lemma F_le {X : ℕ} (hX : 0 < X) (y : ℕ) : F X y ≤ 1 :=
  (le_abs_self _).trans (SM.avg_smooth_bound (by exact_mod_cast hX) y)

/-- Smooth numbers have no hits in a whole band of primes. -/
lemma small_cutoff {δ : ℝ} (hd : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, (y:ℝ) < (X:ℝ)^a → F X y ≤ δ := by
  let H := max 1 (5/δ)
  have hH : 1 ≤ H := le_max_left _ _
  obtain ⟨b, hb, _, hm⟩ := SM.band_mass (α := 1/2) (by norm_num) (zero_lt_one.trans_le hH)
  refine ⟨2*b, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), tendsto_natCast_atTop_atTop.eventually hm]
    with X hX hm
  intro y hy
  let s := primes ((X:ℝ)^(2*b)) ((X:ℝ)^(1/(2:ℝ)))
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hm₁ : 1 ≤ mass s := hH.trans hm
  have hm₀ := zero_lt_one.trans_le hm₁
  have hd' : 5 ≤ δ * mass s := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp ((le_max_right _ _).trans hm)
  have hc : (s.card:ℝ)^2 ≤ X := by
    refine (SM.prime_card_sq _ (by positivity)).trans ?_
    rw [← sqrt_eq_rpow, sq_sqrt hx.le]
  have hv := hits_variance s (fun p hp ↦ prime_of_mem hp) X hx.le
  have point (n : ℕ) (hn : n ∈ box 0 X) :
      smooth y n * (mass s)^2 ≤ (hits s n - mass s)^2 := by
    unfold smooth
    split
    · rename_i hny
      have hh : hits s n = 0 := by
        refine sum_eq_zero fun p hp ↦ if_neg ?_
        intro hpn
        obtain ⟨⟨hyP, _⟩, hpP⟩ := (mem_primes (by positivity)).mp hp
        exact (hy.trans hyP).not_ge (Nat.cast_le.mpr
          ((Nat.le_maxPrimeFac (pos_of_mem_box hn).ne' hpP hpn).trans hny))
      rw [hh, zero_sub, neg_sq, one_mul]
    · rw [zero_mul]; exact sq_nonneg _
  have hbox : Ioc 0 X = box 0 (X:ℝ) := by simp [box]
  rw [F, avg, hbox, div_le_iff₀ hx]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm₀)).mp
  rw [sum_mul]
  calc
    _ ≤ _ := (sum_le_sum point).trans hv
    _ ≤ 5 * ((X:ℝ) * mass s) := by
      linarith only [hc, mul_le_mul_of_nonneg_left hm₁ hx.le]
    _ ≤ (δ * mass s) * ((X:ℝ) * mass s) := mul_le_mul_of_nonneg_right hd' (by positivity)
    _ = _ := by ring

/-- The empirical distribution of the pair agrees on all lower rectangles,
up to a uniformly vanishing error, with the product of the empirical marginals. -/
theorem joint_all {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ y z : ℕ, |J X y z - F X y * F X z| ≤ ε := by
  have hd := half_pos he
  obtain ⟨a, ha, hs⟩ := small_cutoff hd
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 2
  filter_upwards [eventually_gt_atTop (0:ℕ), hs, decorrelation a _ ha hd,
    ht.eventually_le_const hd] with X hX hs hdec hx
  intro y z
  have hshift : |avg X (fun n ↦ smooth z (n+1)) - F X z| ≤ ε / 2 := by
    refine le_trans ?_ hx
    simpa [F] using SW.shift_bound (SM.abs_smooth z) X 1
  have hJ : 0 ≤ J X y z := avg_nonneg fun n ↦ mul_nonneg (smooth_nn y n) (smooth_nn z (n+1))
  have hF := mul_nonneg (F_nn X y) (F_nn X z)
  rcases lt_or_ge (y:ℝ) ((X:ℝ)^a) with hy | hy
  · have hj : J X y z ≤ F X y := avg_mono fun n _ ↦
      mul_le_of_le_one_right (smooth_nn y n) (smooth_le z (n+1))
    have hf := mul_le_of_le_one_right (F_nn X y) (F_le hX z)
    rw [abs_le]
    constructor <;> linarith only [hj, hf, hJ, hF, he, hs y hy]
  rcases lt_or_ge (z:ℝ) ((X:ℝ)^a) with hz | hz
  · have hj : J X y z ≤ avg X (fun n ↦ smooth z (n+1)) := avg_mono fun n _ ↦
      mul_le_of_le_one_left (smooth_nn z (n+1)) (smooth_le y n)
    have hf := mul_le_of_le_one_left (F_nn X z) (F_le hX y)
    rw [abs_le]
    constructor <;> linarith only [hj, hf, hJ, hF, he, hs z hz, (abs_le.mp hshift).2]
  refine (abs_sub_le _ (F X y * avg X (fun n ↦ smooth z (n+1))) _).trans ?_
  refine (add_le_add ?_ ?_).trans (add_halves ε).le
  · simpa only [J, F, corr, centered, sub_mul, avg_sub, mul_avg] using hdec y z hy hz
  · rw [← mul_sub, abs_mul, abs_of_nonneg (F_nn X y)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (F_le hX y)).trans hshift

end ET.Pairs
