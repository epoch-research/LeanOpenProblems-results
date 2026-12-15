import Submission.PEResonance

/-!
# Exponential sums for the squared score

A translation by one period cancels all but the end terms in a twisted sum.
After excising the multiples of the prime supplied by `nonresonant_subfamily`,
this suffices for every pair. The cost of excision is estimated in terms of
three untwisted second moments.
-/

noncomputable section
namespace ET.PE
open Finset

def twist (f : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℂ := ∑ n ∈ Ioc 0 N, (f n : ℂ) * z^n

lemma twist_periodic_le {f : ℕ → ℝ} {m : ℕ} (hper : Function.Periodic f m)
    (hf : ∀ n, |f n| ≤ 1) (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖twist f N z‖ * gap z m ≤ 2 * m := by
  let g (n : ℕ) := (f n : ℂ) * z^n
  have hblock (k : ℕ) : ‖∑ i ∈ Ioc 0 m, g (i + k)‖ ≤ m := by
    calc
      _ ≤ ∑ _i ∈ Ioc 0 m, (1 : ℝ) := by
        refine norm_sum_le_of_le _ fun i _ ↦ ?_
        dsimp only [g]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz, one_pow, mul_one]
        exact hf _
      _ = _ := by simp
  have hshift : ∑ i ∈ Ioc 0 N, g (i + m) = twist f N z * z^m := by
    rw [twist, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]
    rw [hper i, pow_add, mul_assoc]
  have hblocks : (∑ i ∈ Ioc 0 m, g i) + ∑ i ∈ Ioc 0 N, g (i + m) =
      (∑ i ∈ Ioc 0 N, g i) + ∑ i ∈ Ioc 0 m, g (i + N) := by
    rw [← sum_block_add, ← sum_block_add, Nat.add_comm N m]
  have hdiff : twist f N z * (z^m - 1) =
      (∑ i ∈ Ioc 0 m, g (i + N)) - ∑ i ∈ Ioc 0 m, g i := by
    rw [mul_sub, mul_one, ← hshift]
    change (∑ i ∈ Ioc 0 N, g (i + m)) - (∑ i ∈ Ioc 0 N, g i) = _
    linear_combination hblocks
  rw [gap, ← norm_mul, hdiff, two_mul]
  exact norm_sub_le_of_le (hblock N) (by simpa using hblock 0)

lemma twist_pair_le {D d e : ℕ} (hd : d ∈ sieve D) (he : e ∈ sieve D)
    (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (hgap : 1 ≤ gap z (period d e) * (D : ℝ)^8) :
    ‖twist (pair d e) N z‖ ≤ 2 * (D : ℝ)^10 := by
  calc
    _ ≤ ‖twist (pair d e) N z‖ * (gap z (period d e) * (D : ℝ)^8) :=
      le_mul_of_one_le_right (norm_nonneg _) hgap
    _ ≤ 2 * (period d e : ℝ) * (D : ℝ)^8 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (twist_periodic_le (pair_periodic d e) (abs_pair_le d e) N hz) (by positivity)
    _ ≤ 2 * (D : ℝ)^2 * (D : ℝ)^8 := by
      have h : (period d e : ℝ) ≤ (D : ℝ)^2 := by exact_mod_cast period_le hd he
      gcongr
    _ = _ := by ring

def quadSum (s : Finset ℕ) (N : ℕ) (z : ℂ) := twist (fun n ↦ (score s n)^2) N z

lemma quadSum_expand (s : Finset ℕ) (N : ℕ) (z : ℂ) :
    quadSum s N z = ∑ d ∈ s, ∑ e ∈ s, twist (pair d e) N z := by
  simp only [quadSum, twist, score_sq, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

lemma quadSum_nonresonant_le {D : ℕ} {s : Finset ℕ} (hs : s ⊆ sieve D) (N : ℕ)
    {z : ℂ} (hz : ‖z‖ = 1)
    (hgap : ∀ d ∈ s, ∀ e ∈ s, 1 ≤ gap z (period d e) * (D : ℝ)^8) :
    ‖quadSum s N z‖ ≤ 2 * (D : ℝ)^12 := by
  rw [quadSum_expand]
  calc
    _ ≤ ∑ _d ∈ s, ∑ _e ∈ s, 2 * (D : ℝ)^10 := by
      refine norm_sum_le_of_le _ fun d hd ↦ norm_sum_le_of_le _ fun e he ↦ ?_
      exact twist_pair_le (hs hd) (hs he) _ hz (hgap d hd e he)
    _ = (#s : ℝ) * ((#s : ℝ) * (2 * (D : ℝ)^10)) := by simp [nsmul_eq_mul]
    _ ≤ (D : ℝ) * ((D : ℝ) * (2 * (D : ℝ)^10)) := by
      have h := (card_le_card hs).trans (card_sieve_le D)
      gcongr
    _ = _ := by ring

lemma twist_sub_le (f g : ℕ → ℝ) (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖twist f N z - twist g N z‖ ≤ ∑ n ∈ Ioc 0 N, |f n - g n| := by
  rw [twist, twist, ← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun n _ ↦ ?_
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, hz, one_pow, mul_one]

lemma scaled_sq_diff_le {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    t * |x^2 - y^2| ≤ x^2 + y^2 + t^2 * (x - y)^2 := by
  have h : t * |x^2 - y^2| = |t * (x^2 - y^2)| := by rw [abs_mul, abs_of_nonneg ht]
  rw [h, abs_le]
  constructor
  · linarith only [sq_nonneg (x + t*(x-y)), sq_nonneg (y + t*(x-y)), sq_nonneg x, sq_nonneg y]
  · linarith only [sq_nonneg (x - t*(x-y)), sq_nonneg (y - t*(x-y)), sq_nonneg x, sq_nonneg y]

/-- A scaled Cauchy inequality for the error in omitting multiples of `q`. -/
lemma quadSum_sub_le (s : Finset ℕ) (q N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    t * ‖quadSum s N z - quadSum (withoutFactor s q) N z‖ ≤
      (∑ n ∈ Ioc 0 N, (score s n)^2) + (∑ n ∈ Ioc 0 N, (score (withoutFactor s q) n)^2) +
      t^2 * ∑ n ∈ Ioc 0 N, (score (withFactor s q) n)^2 := by
  unfold quadSum
  refine (mul_le_mul_of_nonneg_left (twist_sub_le _ _ _ hz) ht).trans ?_
  rw [mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n _ ↦ ?_
  have he : score s n - score (withoutFactor s q) n = score (withFactor s q) n :=
    sub_eq_iff_eq_add.mpr (score_split s q n).symm
  simpa only [he] using scaled_sq_diff_le ht (score s n) (score (withoutFactor s q) n)

end ET.PE
