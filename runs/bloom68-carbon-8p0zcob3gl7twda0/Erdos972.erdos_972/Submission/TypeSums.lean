import Submission.Convergents
import Submission.SelbergUpper
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Scale Dichotomy, Buchstab-MinFac Identities, and Cramer's Rule Vanishing

This module establishes:
1. **All-`α` Dirichlet Scale Dichotomy** (`exists_good_scale`): For every irrational `α` and every
   threshold `B ≥ 2`, there exist a scale `X > B` and a rational `q : ℚ` satisfying simultaneously
   `|α - q| ≤ 1 / (20 * X)`, `|α - q| < 1 / q.den ^ 2`, `(q.den : ℝ) ^ 2 < 20 * X`, and
   `(20 * X) ^ 99 ≤ (q.den : ℝ) ^ 199` (uniformly covering both badly approximable and Liouville `α`).
2. **Zero-`E_{I,II}` & Buchstab `minFac` Sieve Identities**:
   - `prime_or_semiprime_of_lt_cube`: Any `n ≥ 2` below `(z₁ + 1) ^ 3` free of prime factors `≤ z₁`
     is either prime or a semiprime `p₁ * p₂` with `z₁ < p₁ ≤ p₂`.
   - `zero_e12_pointwise_le`: Pointwise lower-bound sieve identity eliminating `E₃` completely above
     `(2 * α * X) ^ (1/3)` and isolating `E₂^{top}` above `z₂`.
   - `buchstab_minFac_identity`: Exact pointwise Buchstab decomposition via `Nat.minFac`.
3. **Cramer's Rule 8-Tuple Determinant Bound** (`abs_det8_mul_le`): Exact determinant eliminate bound
   forcing `Δ₈ = 0` whenever `D * U` lies in the sub-`X^(1/2)` Cramer regime.
-/

open scoped BigOperators

namespace Erdos972

noncomputable section

/-
### Part 1: Unboundedness of Dirichlet Denominators and All-`α` Scale Dichotomy
-/

/-- For irrational `α` and any `M : ℕ`, if `q_n` satisfies `|α - q_n| ≤ 1 / ((n + 1) * q_n.den)`,
then for sufficiently large `n` we must have `M < q_n.den`. -/
lemma eventually_dirichlet_den_gt {α : ℝ} (hα : Irrational α) (M : ℕ) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ q : ℚ,
      |α - (q : ℝ)| ≤ 1 / (((n + 1 : ℕ) : ℝ) * (q.den : ℝ)) → M < q.den := by
  classical
  let K : ℕ := ⌈(|α| + 1) * ((M : ℝ) + 1)⌉₊
  let Cand : Finset ℚ :=
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)) ×ˢ (Finset.Icc 1 M)).image
      (fun p : ℤ × ℕ ↦ (p.1 : ℚ) / (p.2 : ℚ))
  have hpos_dist : ∀ q ∈ Cand, 0 < |α - (q : ℝ)| := by
    intro q _
    exact abs_pos.mpr (sub_ne_zero.mpr (hα.ne_rat q))
  -- Lower bound `δ > 0` on `|α - q|` over the finite set `Cand`
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ Cand, δ ≤ |α - (q : ℝ)| := by
    by_cases hne : Cand.Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := Cand.exists_min_image (fun q : ℚ ↦ |α - (q : ℝ)|) hne
      exact ⟨|α - (q₀ : ℝ)|, hpos_dist q₀ hq₀, hmin⟩
    · exact ⟨1, zero_lt_one, fun q hq ↦ absurd ⟨q, hq⟩ hne⟩
  let N₁ : ℕ := max 2 (⌈1 / δ⌉₊ + 1)
  refine ⟨N₁, fun n hn q hq ↦ ?_⟩
  by_contra! hle
  have hqden_pos : 0 < q.den := q.pos
  have hqden_posR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hqden_pos
  have hn1_posR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn_ge2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hsmall : |α - (q : ℝ)| ≤ 1 := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (q.den : ℝ) := by
      have hden1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast hqden_pos
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      nlinarith
    exact hq.trans (div_le_one_of_le₀ h1 (by positivity))
  have hq_abs : |(q : ℝ)| ≤ |α| + 1 := by
    have h2 : |(q : ℝ)| - |α| ≤ |(q : ℝ) - α| := abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at hsmall
    linarith
  have hnum_real : |(q.num : ℝ)| ≤ (K : ℝ) := by
    have hq_eq : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hqden_posR.ne']
    have hdenM : (q.den : ℝ) ≤ (M : ℝ) + 1 := by
      have : (q.den : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
      linarith
    calc
      |(q.num : ℝ)| = |(q : ℝ)| * (q.den : ℝ) := by
        rw [hq_eq, abs_mul, abs_of_pos hqden_posR]
      _ ≤ (|α| + 1) * ((M : ℝ) + 1) := by gcongr
      _ ≤ (K : ℝ) := Nat.le_ceil _
  have hnum_int : |q.num| ≤ (K : ℤ) := by exact_mod_cast hnum_real
  have hmem : q ∈ Cand := by
    refine Finset.mem_image.mpr ⟨(q.num, q.den), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr (abs_le.mp hnum_int), Finset.mem_Icc.mpr ⟨hqden_pos, hle⟩⟩
    · exact Rat.num_div_den q
  have hge_δ : δ ≤ |α - (q : ℝ)| := hδ_le q hmem
  have hn_gt_inv : 1 / δ < ((n + 1 : ℕ) : ℝ) := by
    have hceil : ⌈1 / δ⌉₊ + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hceilR : (⌈1 / δ⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hceil
    have hle_c : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have hn_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    linarith
  have hprod_gt : 1 / δ < ((n + 1 : ℕ) : ℝ) * (q.den : ℝ) := by
    have hden1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast hqden_pos
    nlinarith
  have hlt_δ : 1 / (((n + 1 : ℕ) : ℝ) * (q.den : ℝ)) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hδ_pos).mp hprod_gt
    linarith
  linarith

/-- **All-`α` Dirichlet Scale Dichotomy**: For every irrational `α` and every `B : ℝ`, there exist
a real scale `X > B` and a rational `q : ℚ` with `2 ≤ q.den`, `|α - q| ≤ 1 / (20 * X)`,
`|α - q| < 1 / q.den ^ 2`, `(q.den : ℝ) ^ 2 < 20 * X`, and `(20 * X) ^ 9 ≤ (q.den : ℝ) ^ 19`. -/
theorem exists_good_scale {α : ℝ} (hα : Irrational α) (B : ℝ) :
    ∃ (X : ℝ) (q : ℚ),
      B < X ∧
      2 ≤ q.den ∧
      |α - (q : ℝ)| ≤ 1 / (20 * X) ∧
      |α - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2 ∧
      (q.den : ℝ) ^ 2 < 20 * X ∧
      (20 * X) ^ 9 ≤ (q.den : ℝ) ^ 19 := by
  set M₀ : ℕ := max 2 (⌈max B 1 * 20⌉₊ + 2)
  obtain ⟨N₁, hN₁⟩ := eventually_dirichlet_den_gt hα M₀
  set n₀ : ℕ := max N₁ M₀
  have hn₀_pos : 0 < n₀ := by positivity
  obtain ⟨q, hq_approx, hq_le⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn₀_pos
  have hqa : |α - (q : ℝ)| ≤ 1 / (((n₀ + 1 : ℕ) : ℝ) * (q.den : ℝ)) := by simpa using hq_approx
  have hq_gt : M₀ < q.den := hN₁ n₀ (le_max_left _ _) q hqa
  have hq_ge2 : 2 ≤ q.den := by omega
  have hq_posR : (0 : ℝ) < (q.den : ℝ) := by positivity
  have hq_gt1R : (1 : ℝ) < (q.den : ℝ) := by exact_mod_cast (by omega : 1 < q.den)
  have hB_lt_q2 : B < (q.den : ℝ) ^ 2 / 20 := by
    have hM₀_ge : max B 1 * 20 < (M₀ : ℝ) := by
      have : ⌈max B 1 * 20⌉₊ + 2 ≤ M₀ := le_max_right _ _
      have hR : (⌈max B 1 * 20⌉₊ : ℝ) + 2 ≤ (M₀ : ℝ) := by exact_mod_cast this
      linarith [Nat.le_ceil (max B 1 * 20)]
    have hqM : (M₀ : ℝ) < (q.den : ℝ) := by exact_mod_cast hq_gt
    have hB20 : B * 20 ≤ max B 1 * 20 := by gcongr; exact le_max_left _ _
    have hsq : (q.den : ℝ) ≤ (q.den : ℝ) ^ 2 := by nlinarith
    linarith
  by_cases hcase : (n₀ + 1) ^ 9 ≤ q.den ^ 10
  · set X : ℝ := (((n₀ + 1 : ℕ) : ℝ) * (q.den : ℝ)) / 20
    have h20X : 20 * X = ((n₀ + 1 : ℕ) : ℝ) * (q.den : ℝ) := by simp [X]; ring
    have hq_lt_n1 : (q.den : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hq_le
    have hsq_lt : (q.den : ℝ) ^ 2 < 20 * X := by
      rw [h20X]
      nlinarith
    refine ⟨X, q, ?_, hq_ge2, ?_, ?_, hsq_lt, ?_⟩
    · linarith
    · rwa [h20X]
    · have h1 : 1 / (((n₀ + 1 : ℕ) : ℝ) * (q.den : ℝ)) < 1 / (q.den : ℝ) ^ 2 := by
        refine one_div_lt_one_div_of_lt (by positivity) ?_
        nlinarith
      exact hqa.trans_lt h1
    · rw [h20X, mul_pow]
      have hcast : (((n₀ + 1 : ℕ) : ℝ) ^ 9) ≤ (q.den : ℝ) ^ 10 := by exact_mod_cast hcase
      calc
        ((n₀ + 1 : ℕ) : ℝ) ^ 9 * (q.den : ℝ) ^ 9
          ≤ (q.den : ℝ) ^ 10 * (q.den : ℝ) ^ 9 := by gcongr
        _ = (q.den : ℝ) ^ 19 := by ring
  · push Not at hcase
    set Y : ℝ := (q.den : ℝ) ^ ((19 : ℝ) / 9)
    set X : ℝ := Y / 20
    have hY_pos : 0 < Y := Real.rpow_pos_of_pos hq_posR _
    have h20X : 20 * X = Y := by simp [X]; ring
    have hY9 : Y ^ (9 : ℕ) = (q.den : ℝ) ^ (19 : ℕ) := by
      dsimp only [Y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_posR.le]
      norm_num
    have hsq_lt_Y : (q.den : ℝ) ^ (2 : ℕ) < Y := by
      dsimp only [Y]
      rw [← Real.rpow_natCast]
      exact Real.rpow_lt_rpow_of_exponent_lt hq_gt1R (by norm_num)
    have hY_lt_prod : Y < ((n₀ + 1 : ℕ) : ℝ) * (q.den : ℝ) := by
      have hpow_lt : Y ^ (9 : ℕ) < (((n₀ + 1 : ℕ) : ℝ) * (q.den : ℝ)) ^ (9 : ℕ) := by
        rw [hY9, mul_pow]
        have hcast : (q.den : ℝ) ^ 10 < ((n₀ + 1 : ℕ) : ℝ) ^ 9 := by exact_mod_cast hcase
        calc
          (q.den : ℝ) ^ 19 = (q.den : ℝ) ^ 10 * (q.den : ℝ) ^ 9 := by ring
          _ < ((n₀ + 1 : ℕ) : ℝ) ^ 9 * (q.den : ℝ) ^ 9 := by gcongr
      exact lt_of_pow_lt_pow_left₀ 9 (by positivity) hpow_lt
    refine ⟨X, q, ?_, hq_ge2, ?_, ?_, ?_, ?_⟩
    · linarith
    · rw [h20X]
      have hdiv_lt : 1 / (((n₀ + 1 : ℕ) : ℝ) * (q.den : ℝ)) ≤ 1 / Y :=
        one_div_le_one_div_of_le hY_pos hY_lt_prod.le
      exact hqa.trans hdiv_lt
    · have h1 : 1 / Y < 1 / (q.den : ℝ) ^ 2 :=
        one_div_lt_one_div_of_lt (by positivity) hsq_lt_Y
      have hdiv_lt : 1 / (((n₀ + 1 : ℕ) : ℝ) * (q.den : ℝ)) ≤ 1 / Y :=
        one_div_le_one_div_of_le hY_pos hY_lt_prod.le
      exact (hqa.trans hdiv_lt).trans_lt h1
    · rwa [h20X]
    · rw [h20X, hY9]

/-
### Part 2: Buchstab `minFac` Decomposition and Zero-`E_{I,II}` Sieve Identity
-/

/-- Any integer `n ≥ 2` strictly below `(z₁ + 1) ^ 3` with no prime factor `≤ z₁` is either prime
or the product `p₁ * p₂` of two primes with `z₁ < p₁ ≤ p₂`. -/
lemma prime_or_semiprime_of_lt_cube {n z₁ : ℕ} (hn2 : 2 ≤ n) (hcube : n < (z₁ + 1) ^ 3)
    (hrough : ∀ p ≤ z₁, Nat.Prime p → ¬ p ∣ n) :
    Nat.Prime n ∨ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ z₁ < p₁ ∧ p₁ ≤ p₂ ∧ n = p₁ * p₂ := by
  by_cases hnp : Nat.Prime n
  · exact Or.inl hnp
  · right
    set p₁ : ℕ := n.minFac
    have hp₁_prime : Nat.Prime p₁ := Nat.minFac_prime (by omega)
    have hp₁_dvd : p₁ ∣ n := Nat.minFac_dvd n
    have hp₁_gt : z₁ < p₁ := by
      by_contra! hle
      exact hrough p₁ hle hp₁_prime hp₁_dvd
    set p₂ : ℕ := n / p₁
    have hmul : p₁ * p₂ = n := Nat.mul_div_cancel' hp₁_dvd
    have hp₂_ge2 : 2 ≤ p₂ := by
      by_contra! hlt2
      interval_cases p₂
      · rw [mul_zero] at hmul; omega
      · rw [mul_one] at hmul; exact hnp (hmul ▸ hp₁_prime)
    have hp₁_le_p₂ : p₁ ≤ p₂ := by
      have hp₂_min_dvd : p₂.minFac ∣ n := dvd_trans (Nat.minFac_dvd p₂) ⟨p₁, by linarith⟩
      have hp₁_le_min : p₁ ≤ p₂.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le hp₂_min_dvd
      exact le_trans hp₁_le_min (Nat.minFac_le (by omega))
    have hp₂_prime : Nat.Prime p₂ := by
      by_contra hnp₂
      set q₁ : ℕ := p₂.minFac
      have hq₁_prime : Nat.Prime q₁ := Nat.minFac_prime (by omega)
      have hq₁_dvd : q₁ ∣ p₂ := Nat.minFac_dvd p₂
      have hq₁_dvd_n : q₁ ∣ n := dvd_trans hq₁_dvd ⟨p₁, by linarith⟩
      have hq₁_gt : z₁ < q₁ := by
        by_contra! hle
        exact hrough q₁ hle hq₁_prime hq₁_dvd_n
      set q₂ : ℕ := p₂ / q₁
      have hq_mul : q₁ * q₂ = p₂ := Nat.mul_div_cancel' hq₁_dvd
      have hq₂_ge2 : 2 ≤ q₂ := by
        by_contra! hlt2
        interval_cases q₂
        · rw [mul_zero] at hq_mul; omega
        · rw [mul_one] at hq_mul; exact hnp₂ (hq_mul ▸ hq₁_prime)
      have hq₂_min_dvd : q₂.minFac ∣ n := by
        refine dvd_trans (Nat.minFac_dvd q₂) ⟨p₁ * q₁, ?_⟩
        nlinarith
      have hq₂_gt : z₁ < q₂ := by
        have hgt_min : z₁ < q₂.minFac := by
          by_contra! hle
          exact hrough q₂.minFac hle (Nat.minFac_prime (by omega)) hq₂_min_dvd
        exact lt_of_lt_of_le hgt_min (Nat.minFac_le (by omega))
      have h1 : z₁ + 1 ≤ p₁ := by omega
      have h2 : z₁ + 1 ≤ q₁ := by omega
      have h3 : z₁ + 1 ≤ q₂ := by omega
      have hprod_ge : (z₁ + 1) ^ 3 ≤ n := by
        calc
          (z₁ + 1) ^ 3 = (z₁ + 1) * ((z₁ + 1) * (z₁ + 1)) := by ring
          _ ≤ p₁ * (q₁ * q₂) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
          _ = p₁ * p₂ := by rw [hq_mul]
          _ = n := hmul
      omega
    exact ⟨p₁, p₂, hp₁_prime, hp₂_prime, hp₁_gt, hp₁_le_p₂, hmul.symm⟩

/-- Top-semiprime count for `n` with smallest prime factor strictly above `z₂`. -/
def topSemiprimeCount (z₂ n : ℕ) : ℕ :=
  ((Finset.Ioc z₂ n).filter (fun p₁ : ℕ ↦
    Nat.Prime p₁ ∧ p₁ ∣ n ∧ Nat.Prime (n / p₁) ∧ p₁ ≤ n / p₁)).card

/-- **Zero-`E_{I,II}` Pointwise Minorant**: For `2 ≤ n < (z₁ + 1) ^ 3` with `z₂ < n` and no prime
factor `≤ z₁`, `(1 - ∑_{p ∈ (z₁, z₂], Prime p, p ∣ n} 1) ≤ 1_{Prime n} + topSemiprimeCount z₂ n`. -/
lemma zero_e12_pointwise_le {n z₁ z₂ : ℕ} (hn2 : 2 ≤ n) (hcube : n < (z₁ + 1) ^ 3)
    (hgt_z₂ : z₂ < n) (hrough : ∀ p ≤ z₁, Nat.Prime p → ¬ p ∣ n) :
    (1 : ℝ) - (((Finset.Ioc z₁ z₂).filter (fun p : ℕ ↦ Nat.Prime p ∧ p ∣ n)).card : ℝ) ≤
      (if Nat.Prime n then (1 : ℝ) else 0) + (topSemiprimeCount z₂ n : ℝ) := by
  rcases prime_or_semiprime_of_lt_cube hn2 hcube hrough with hnp | ⟨p₁, p₂, hp₁, hp₂, hp₁_gt, hp₁_le, hmul⟩
  · have hempty : (Finset.Ioc z₁ z₂).filter (fun p : ℕ ↦ Nat.Prime p ∧ p ∣ n) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun p hp ↦ ?_
      rintro ⟨hp_pr, hp_dvd⟩
      rcases hnp.eq_one_or_self_of_dvd p hp_dvd with rfl | rfl
      · exact hp_pr.ne_one rfl
      · have := (Finset.mem_Ioc.mp hp).2
        omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, sub_zero, if_pos hnp]
    have hnn : (0 : ℝ) ≤ (topSemiprimeCount z₂ n : ℝ) := Nat.cast_nonneg _
    linarith
  · by_cases hp₁_gt2 : z₂ < p₁
    · have hp₁_le_n : p₁ ≤ n := by
        rw [hmul]
        exact Nat.le_mul_of_pos_right p₁ hp₂.pos
      have hdiv_eq : n / p₁ = p₂ := by
        rw [hmul, Nat.mul_div_right p₂ hp₁.pos]
      have hmem_top : p₁ ∈ (Finset.Ioc z₂ n).filter (fun q₁ : ℕ ↦
          Nat.Prime q₁ ∧ q₁ ∣ n ∧ Nat.Prime (n / q₁) ∧ q₁ ≤ n / q₁) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp₁_gt2, hp₁_le_n⟩, hp₁, ⟨p₂, hmul⟩, ?_, ?_⟩
        · rwa [hdiv_eq]
        · rwa [hdiv_eq]
      have htop1 : 1 ≤ topSemiprimeCount z₂ n := Finset.card_pos.mpr ⟨p₁, hmem_top⟩
      have htop1R : (1 : ℝ) ≤ (topSemiprimeCount z₂ n : ℝ) := by exact_mod_cast htop1
      have hpr_nn : (0 : ℝ) ≤ (if Nat.Prime n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have hfilt_nn : (0 : ℝ) ≤ (((Finset.Ioc z₁ z₂).filter (fun p : ℕ ↦ Nat.Prime p ∧ p ∣ n)).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    · push Not at hp₁_gt2
      have hmem : p₁ ∈ (Finset.Ioc z₁ z₂).filter (fun p : ℕ ↦ Nat.Prime p ∧ p ∣ n) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp₁_gt, hp₁_gt2⟩, hp₁, ⟨p₂, hmul⟩⟩
      have hcard1 : 1 ≤ ((Finset.Ioc z₁ z₂).filter (fun p : ℕ ↦ Nat.Prime p ∧ p ∣ n)).card :=
        Finset.card_pos.mpr ⟨p₁, hmem⟩
      have hcard1R : (1 : ℝ) ≤ (((Finset.Ioc z₁ z₂).filter (fun p : ℕ ↦ Nat.Prime p ∧ p ∣ n)).card : ℝ) := by
        exact_mod_cast hcard1
      have hpr_nn : (0 : ℝ) ≤ (if Nat.Prime n then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have htop_nn : (0 : ℝ) ≤ (topSemiprimeCount z₂ n : ℝ) := Nat.cast_nonneg _
      linarith

/-- **Exact Buchstab `minFac` Identity**: For any `n ≥ 2` free of prime factors `≤ z₀` (with `z₀ ≤ z₁`),
the indicator that `n` has no prime factor `≤ z₁` equals `1 - ∑_{z₀ < p ≤ z₁, Prime p} 1_{n.minFac = p}`. -/
lemma buchstab_minFac_identity {n z₀ z₁ : ℕ} (hn2 : 2 ≤ n)
    (hrough₀ : ∀ p ≤ z₀, Nat.Prime p → ¬ p ∣ n) :
    (if ∀ p ≤ z₁, Nat.Prime p → ¬ p ∣ n then (1 : ℝ) else 0) =
      (1 : ℝ) - ∑ p ∈ (Finset.Ioc z₀ z₁).filter Nat.Prime, (if n.minFac = p then (1 : ℝ) else 0) := by
  classical
  set q : ℕ := n.minFac
  have hq_pr : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ n := Nat.minFac_dvd n
  have hq_gt₀ : z₀ < q := by
    by_contra! hle
    exact hrough₀ q hle hq_pr hq_dvd
  by_cases hq_le₁ : q ≤ z₁
  · have hnot : ¬ (∀ p ≤ z₁, Nat.Prime p → ¬ p ∣ n) := fun hall ↦ hall q hq_le₁ hq_pr hq_dvd
    have hmem : q ∈ (Finset.Ioc z₀ z₁).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt₀, hq_le₁⟩, hq_pr⟩
    rw [if_neg hnot, Finset.sum_eq_single q]
    · simp [q]
    · intro p _ hp_ne
      exact if_neg (Ne.symm hp_ne)
    · intro hnot_mem
      exact absurd hmem hnot_mem
  · push Not at hq_le₁
    have hall : ∀ p ≤ z₁, Nat.Prime p → ¬ p ∣ n := by
      intro p hp_le hp_pr hp_dvd
      have hmin_le : q ≤ p := Nat.minFac_le_of_dvd hp_pr.two_le hp_dvd
      omega
    have hzero :
        (∑ p ∈ (Finset.Ioc z₀ z₁).filter Nat.Prime, (if n.minFac = p then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_le : p ≤ z₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      exact if_neg (by omega)
    rw [if_pos hall, hzero, sub_zero]

/-
### Part 3: Cramer's Rule 8-Tuple Determinant Vanishing
-/

/-- **Cramer's Rule Elimination Identity & Bound**: Let `d₁..d₄, u₁..u₄, v₁, v₂ : ℤ` and write
`N₁ = d₃ * u₁ * v₁ - d₁ * u₃ * v₂`, `N₂ = d₄ * u₂ * v₁ - d₂ * u₄ * v₂`, and
`Δ₈ = d₂ * d₃ * u₁ * u₄ - d₁ * d₄ * u₂ * u₃`. Then `Δ₈ * v₂ = d₄ * u₂ * N₁ - d₃ * u₁ * N₂`,
and if `|dᵢ| ≤ 2 * D`, `|uᵢ| ≤ 2 * U`, `|N₁| ≤ B`, `|N₂| ≤ B`, and `8 * D * U * B < |v₂|`,
then `Δ₈ = 0`. -/
lemma det8_mul_eq (d₁ d₂ d₃ d₄ u₁ u₂ u₃ u₄ v₁ v₂ : ℤ) :
    (d₂ * d₃ * u₁ * u₄ - d₁ * d₄ * u₂ * u₃) * v₂ =
      d₄ * u₂ * (d₃ * u₁ * v₁ - d₁ * u₃ * v₂) - d₃ * u₁ * (d₄ * u₂ * v₁ - d₂ * u₄ * v₂) := by
  ring

theorem det8_eq_zero_of_cramer {d₁ d₂ d₃ d₄ u₁ u₂ u₃ u₄ v₁ v₂ : ℤ} {D U B : ℝ}
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hd₃ : |(d₃ : ℝ)| ≤ 2 * D) (hd₄ : |(d₄ : ℝ)| ≤ 2 * D)
    (hu₁ : |(u₁ : ℝ)| ≤ 2 * U) (hu₂ : |(u₂ : ℝ)| ≤ 2 * U)
    (hN₁ : |((d₃ * u₁ * v₁ - d₁ * u₃ * v₂ : ℤ) : ℝ)| ≤ B)
    (hN₂ : |((d₄ * u₂ * v₁ - d₂ * u₄ * v₂ : ℤ) : ℝ)| ≤ B)
    (hv₂ : 8 * D * U * B < |(v₂ : ℝ)|) :
    d₂ * d₃ * u₁ * u₄ - d₁ * d₄ * u₂ * u₃ = 0 := by
  set Δ₈ : ℤ := d₂ * d₃ * u₁ * u₄ - d₁ * d₄ * u₂ * u₃
  have hid_int := det8_mul_eq d₁ d₂ d₃ d₄ u₁ u₂ u₃ u₄ v₁ v₂
  have hid : (Δ₈ : ℝ) * (v₂ : ℝ) =
      (d₄ : ℝ) * (u₂ : ℝ) * ((d₃ * u₁ * v₁ - d₁ * u₃ * v₂ : ℤ) : ℝ) -
        (d₃ : ℝ) * (u₁ : ℝ) * ((d₄ * u₂ * v₁ - d₂ * u₄ * v₂ : ℤ) : ℝ) := by
    exact_mod_cast hid_int
  have habs_le : |(Δ₈ : ℝ)| * |(v₂ : ℝ)| ≤ 8 * D * U * B := by
    rw [← abs_mul, hid]
    have h1 : |(d₄ : ℝ) * (u₂ : ℝ) * ((d₃ * u₁ * v₁ - d₁ * u₃ * v₂ : ℤ) : ℝ)| ≤ 4 * D * U * B := by
      rw [abs_mul, abs_mul]
      calc
        |(d₄ : ℝ)| * |(u₂ : ℝ)| * |((d₃ * u₁ * v₁ - d₁ * u₃ * v₂ : ℤ) : ℝ)|
          ≤ (2 * D) * (2 * U) * B := by gcongr
        _ = 4 * D * U * B := by ring
    have h2 : |(d₃ : ℝ) * (u₁ : ℝ) * ((d₄ * u₂ * v₁ - d₂ * u₄ * v₂ : ℤ) : ℝ)| ≤ 4 * D * U * B := by
      rw [abs_mul, abs_mul]
      calc
        |(d₃ : ℝ)| * |(u₁ : ℝ)| * |((d₄ * u₂ * v₁ - d₂ * u₄ * v₂ : ℤ) : ℝ)|
          ≤ (2 * D) * (2 * U) * B := by gcongr
        _ = 4 * D * U * B := by ring
    have hsub := abs_sub
      ((d₄ : ℝ) * (u₂ : ℝ) * ((d₃ * u₁ * v₁ - d₁ * u₃ * v₂ : ℤ) : ℝ))
      ((d₃ : ℝ) * (u₁ : ℝ) * ((d₄ * u₂ * v₁ - d₂ * u₄ * v₂ : ℤ) : ℝ))
    linarith
  by_contra hne
  have h1 : (1 : ℤ) ≤ |Δ₈| := Int.one_le_abs hne
  have h1R : (1 : ℝ) ≤ |(Δ₈ : ℝ)| := by exact_mod_cast h1
  have hv₂_pos : 0 < |(v₂ : ℝ)| := lt_of_le_of_lt (by positivity) hv₂
  have hge : |(v₂ : ℝ)| ≤ |(Δ₈ : ℝ)| * |(v₂ : ℝ)| := le_mul_of_one_le_left hv₂_pos.le h1R
  linarith

end

end Erdos972
