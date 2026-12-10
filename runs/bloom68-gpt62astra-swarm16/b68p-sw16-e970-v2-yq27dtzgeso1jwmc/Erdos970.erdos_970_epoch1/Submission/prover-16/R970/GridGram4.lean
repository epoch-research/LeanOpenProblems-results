import Mathlib

/-!
# A finite Gram bound for trials with large means

Rotate each trial by a constant of norm one to align its mean with the
nonnegative real axis. Cauchy–Schwarz bounds the squared mean of their sum
by its second moment. Expanding that moment gives the sum of the diagonal
and off-diagonal Gram entries, without any independence assumption.
-/

namespace Erdos970.Grid4

open Finset
open scoped BigOperators

variable {V T : Type*} [Fintype V]

/-- Trials whose uniform complex mean has norm at least `τ`. -/
noncomputable def largeMeanTrials [Fintype T] (K : T → V → ℂ) (τ : ℝ) : Finset T :=
  univ.filter fun t ↦ τ ≤ ‖𝔼 x, K t x‖

@[simp] theorem mem_largeMeanTrials [Fintype T] {K : T → V → ℂ} {τ : ℝ} {t : T} :
    t ∈ largeMeanTrials K τ ↔ τ ≤ ‖𝔼 x, K t x‖ := by simp [largeMeanTrials]

variable [Nonempty V]

private theorem norm_mean_sq_le_second_moment (g : V → ℂ) :
    ‖𝔼 x, g x‖ ^ 2 ≤ ‖𝔼 x, g x * star (g x)‖ := by
  calc
    _ ≤ (𝔼 x, ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) _
    _ ≤ 𝔼 x, ‖g x‖ ^ 2 := by
      simpa only [mul_one, one_pow, Fintype.expect_const] using
        expect_mul_sq_le_sq_mul_sq univ (fun x ↦ ‖g x‖) (fun _ ↦ (1 : ℝ))
    _ = ‖((𝔼 x, ‖g x‖ ^ 2 : ℝ) : ℂ)‖ := (Complex.norm_of_nonneg (by positivity)).symm
    _ = _ := by simp only [Complex.ofReal_expect, Complex.ofReal_pow, Complex.star_def, Complex.mul_conj']

/-- A finite Gram estimate. No pointwise or pairwise bounds are needed here. -/
theorem sum_norm_mean_sq_le_gram (s : Finset T) (K : T → V → ℂ) :
    (∑ t ∈ s, ‖𝔼 x, K t x‖) ^ 2 ≤ ∑ t ∈ s, ∑ u ∈ s, ‖𝔼 x, K t x * star (K u x)‖ := by
  choose w hw hphase using fun t ↦ Complex.exists_norm_eq_mul_self (𝔼 x, K t x)
  let g (x : V) := ∑ t ∈ s, w t * K t x
  have hmean : (𝔼 x, g x) = ((∑ t ∈ s, ‖𝔼 x, K t x‖ : ℝ) : ℂ) := by
    simp only [g, expect_sum_comm, ← mul_expect, ← hphase, Complex.ofReal_sum]
  have hexpand : (𝔼 x, g x * star (g x)) =
      ∑ t ∈ s, ∑ u ∈ s, (w t * star (w u)) * (𝔼 x, K t x * star (K u x)) := by
    simp_rw [g, star_sum, star_mul, sum_mul, mul_sum, expect_sum_comm, mul_expect]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  calc
    _ = ‖𝔼 x, g x‖ ^ 2 := by rw [hmean, Complex.norm_of_nonneg (by positivity)]
    _ ≤ ‖𝔼 x, g x * star (g x)‖ := norm_mean_sq_le_second_moment g
    _ ≤ _ := by
      rw [hexpand]
      refine (norm_sum_le ..).trans (sum_le_sum fun t _ ↦ ?_)
      simpa only [norm_mul, norm_star, hw, one_mul] using
        norm_sum_le s (fun u ↦ (w t * star (w u)) * (𝔼 x, K t x * star (K u x)))

/-- Sharp gap bound on a nonempty set of large-mean trials. Only the trials in
`s` need satisfy the hypotheses. -/
theorem gram_card_mul_gap_le_of_nonempty (s : Finset T) (K : T → V → ℂ) {τ ε : ℝ}
    (hs : s.Nonempty) (hτ : 0 ≤ τ) (hK : ∀ t ∈ s, ∀ x, ‖K t x‖ ≤ 1)
    (hpair : ∀ t ∈ s, ∀ u ∈ s, t ≠ u → ‖𝔼 x, K t x * star (K u x)‖ ≤ ε)
    (hlarge : ∀ t ∈ s, τ ≤ ‖𝔼 x, K t x‖) :
    (s.card : ℝ) * (τ ^ 2 - ε) ≤ 1 - ε := by
  classical
  let A (t u : T) := ‖𝔼 x, K t x * star (K u x)‖
  have hdiag (t : T) (ht : t ∈ s) : A t t ≤ 1 := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun x _ ↦ ?_)
    simpa only [norm_mul, norm_star, one_mul] using
      mul_le_mul (hK t ht x) (hK t ht x) (norm_nonneg _) zero_le_one
  have hrow (t : T) (ht : t ∈ s) : ∑ u ∈ s, A t u ≤ 1 - ε + s.card * ε := by
    calc
      _ ≤ ∑ u ∈ s, ((if t = u then 1 - ε else 0) + ε) := by
        refine sum_le_sum fun u hu ↦ ?_
        split_ifs with h
        · subst u; simpa using hdiag t ht
        · simpa only [zero_add, A] using hpair t ht u hu h
      _ = _ := by simp [sum_add_distrib, ht, nsmul_eq_mul]
  have hlo : (s.card : ℝ) * τ ≤ ∑ t ∈ s, ‖𝔼 x, K t x‖ := by
    simpa only [nsmul_eq_mul] using s.card_nsmul_le_sum _ τ hlarge
  have h : (s.card : ℝ) * (s.card * τ ^ 2) ≤ s.card * (1 - ε + s.card * ε) := calc
    _ = ((s.card : ℝ) * τ) ^ 2 := by ring
    _ ≤ (∑ t ∈ s, ‖𝔼 x, K t x‖) ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    _ ≤ ∑ t ∈ s, ∑ u ∈ s, A t u := sum_norm_mean_sq_le_gram s K
    _ ≤ ∑ _ ∈ s, (1 - ε + s.card * ε) := sum_le_sum hrow
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h' := (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hs.card_pos)).1 h
  linarith only [h']

variable [Fintype T]

/-- Uniform bound on the number of large means, also valid when the filter is empty. -/
theorem largeMeanTrials_card_mul_gap_le_one (K : T → V → ℂ) {τ ε : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hK : ∀ t x, ‖K t x‖ ≤ 1)
    (hpair : ∀ t u, t ≠ u → ‖𝔼 x, K t x * star (K u x)‖ ≤ ε) :
    ((largeMeanTrials K τ).card : ℝ) * (τ ^ 2 - ε) ≤ 1 := by
  rcases (largeMeanTrials K τ).eq_empty_or_nonempty with hs | hs
  · simp [hs]
  · exact (gram_card_mul_gap_le_of_nonempty _ K hs hτ (fun t _ ↦ hK t)
      (fun t _ u _ ↦ hpair t u) (fun _ ht ↦ mem_largeMeanTrials.mp ht)).trans
      (sub_le_self _ hε)

/-- Integral list-size bound when the squared threshold exceeds the correlation error. -/
theorem largeMeanTrials_card_le_floor (K : T → V → ℂ) {τ ε : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hK : ∀ t x, ‖K t x‖ ≤ 1)
    (hpair : ∀ t u, t ≠ u → ‖𝔼 x, K t x * star (K u x)‖ ≤ ε) (hgap : 0 < τ ^ 2 - ε) :
    (largeMeanTrials K τ).card ≤ ⌊1 / (τ ^ 2 - ε)⌋₊ :=
  Nat.le_floor ((le_div_iff₀ hgap).2 (largeMeanTrials_card_mul_gap_le_one K hτ hε hK hpair))

/-- Ceiling version for callers that use a rounded-up list capacity. -/
theorem largeMeanTrials_card_le_ceil (K : T → V → ℂ) {τ ε : ℝ}
    (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (hK : ∀ t x, ‖K t x‖ ≤ 1)
    (hpair : ∀ t u, t ≠ u → ‖𝔼 x, K t x * star (K u x)‖ ≤ ε) (hgap : 0 < τ ^ 2 - ε) :
    (largeMeanTrials K τ).card ≤ ⌈1 / (τ ^ 2 - ε)⌉₊ :=
  (largeMeanTrials_card_le_floor K hτ hε hK hpair hgap).trans (Nat.floor_le_ceil _)

end Erdos970.Grid4
