import Mathlib

/-! Two estimates for primes in intervals, using Chebyshev's bounds for `θ`. -/

namespace Erdos1057

open Chebyshev Filter Finset Real

private lemma half_le_log_two : 1 / 2 ≤ log 2 := by
  linarith [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]

/-- The primes above a rounded quarter of `Z` carry a positive fraction of `Z`
in logarithmic weight. -/
lemma eventually_theta_gap :
    ∀ᶠ Z : ℕ in atTop, ∀ y : ℕ, 4 * y ≤ Z + 4 → (Z : ℝ) ≤ 32 * (θ Z - θ y) := by
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 32 by norm_num)
  filter_upwards [eventually_ge_atTop 16, tendsto_natCast_atTop_atTop.eventually hsmall]
    with Z hZ hs
  intro y hy
  have hz : (16 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hy' : 4 * (y : ℝ) ≤ Z + 4 := by exact_mod_cast hy
  have hlog : log Z ≤ 1 / 32 * √(Z : ℝ) := by
    rw [← sqrt_eq_rpow, Real.norm_of_nonneg (sqrt_nonneg _)] at hs
    exact (le_norm_self _).trans hs
  have herr₁ : log ((Z : ℝ) + 1) ≤ (Z : ℝ) / 16 := by
    have h := log_le_log (by positivity) (show (Z : ℝ) + 1 ≤ (Z : ℝ) ^ 2 by nlinarith only [hz])
    rw [log_pow, Nat.cast_ofNat] at h
    have hsq : √(Z : ℝ) ≤ Z := sqrt_le_self_iff.mpr (.inr (by linarith only [hz]))
    linarith only [h, hlog, hsq]
  have herr₂ : 2 * √(Z : ℝ) * log Z ≤ (Z : ℝ) / 16 := by
    nlinarith only [mul_le_mul_of_nonneg_left hlog (sqrt_nonneg (Z : ℝ)),
      sq_sqrt (Nat.cast_nonneg (α := ℝ) Z)]
  have hupper : θ y ≤ log 4 * ((Z : ℝ) / 4 + 1) :=
    (theta_le_log4_mul_x (by positivity)).trans <|
      mul_le_mul_of_nonneg_left (by linarith only [hy']) (log_nonneg (by norm_num))
  rw [log_four_eq] at hupper
  have hmain := mul_le_mul_of_nonneg_right half_le_log_two
    (show 0 ≤ (Z : ℝ) / 2 - 2 by linarith only [hz])
  linarith only [theta_ge Z, hupper, herr₁, herr₂, hmain, hz]

/-- Convert the logarithmic weight on `(u,v]` to a count. -/
private lemma many_primes_of_theta_gap {Z u v : ℕ} (huv : u ≤ v) (hvZ : v ≤ Z)
    (hv : v ≤ 2 * u) (hgap : (Z : ℝ) ≤ 64 * (θ v - θ u)) :
    ∃ A : Finset ℕ, (Z : ℝ) ≤ 64 * A.card * log Z ∧
      ∀ q ∈ A, q.Prime ∧ q ≤ Z ∧ u < q ∧ q ≤ 2 * u := by
  let A := v.primesLE \ u.primesLE
  have hmem : ∀ q ∈ A, q.Prime ∧ q ≤ Z ∧ u < q ∧ q ≤ 2 * u := by
    intro q hq
    obtain ⟨hqv, hqu⟩ := mem_sdiff.mp hq
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hqv
    exact ⟨hp, hle.trans hvZ, lt_of_not_ge (fun h ↦ hqu (Nat.mem_primesLE.mpr ⟨h, hp⟩)),
      hle.trans hv⟩
  refine ⟨A, hgap.trans ?_, hmem⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log,
    ← sum_sdiff_eq_sub (Nat.primesLE_mono huv), ← nsmul_eq_mul]
  refine sum_le_card_nsmul A _ _ fun q hq ↦ log_le_log ?_ ?_
  · exact_mod_cast (hmem q hq).1.pos
  · exact_mod_cast (hmem q hq).2.1

/-- For large `Z`, one dyadic interval above `L` contains many primes at most `Z`. -/
theorem dyadic_primes :
    ∀ᶠ Z : ℕ in atTop, ∀ L : ℕ, L ^ 2 ≤ Z → ∃ Y : ℕ, L ≤ Y ∧
      ∃ A : Finset ℕ, (Z : ℝ) ≤ 64 * A.card * Real.log Z ∧
        ∀ q ∈ A, q.Prime ∧ q ≤ Z ∧ Y < q ∧ q ≤ 2 * Y := by
  filter_upwards [eventually_ge_atTop 16, eventually_theta_gap] with Z hZ hgap
  intro L hL
  have h4L : 4 * L ≤ Z := by
    rcases le_total 4 L with h | h
    · nlinarith only [h, hL]
    · omega
  let y := Z / 4 + 1
  have hsum := hgap y (by omega)
  by_cases h : (Z : ℝ) ≤ 64 * (θ (2 * y : ℕ) - θ y)
  · exact ⟨y, by omega, many_primes_of_theta_gap (by omega) (by omega) le_rfl h⟩
  · refine ⟨2 * y, by omega, many_primes_of_theta_gap (v := Z) (by omega) le_rfl (by omega) ?_⟩
    linarith only [hsum, h]

/-- Count the multiples `i * p ≤ T` first by `p`, then by `i`. For each fixed `i`
the total weight is at most `θ (T / i)`. -/
private lemma sum_floor_mul_log_le {T : ℝ} (hT : 0 ≤ T) (M : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ ⌊T / p⌋₊ ≤ M) :
    (∑ p ∈ P, (⌊T / p⌋₊ : ℝ) * log p) ≤ log 4 * T * (1 + log M) := by
  calc
    _ = ∑ p ∈ P, ∑ i ∈ Icc 1 M, if i ≤ ⌊T / p⌋₊ then log p else 0 := by
      refine sum_congr rfl fun p hp ↦ ?_
      have hI : (Icc 1 M).filter (fun i ↦ i ≤ ⌊T / p⌋₊) = Icc 1 ⌊T / p⌋₊ := by
        ext i
        simp only [mem_filter, mem_Icc]
        have := (hP p hp).2
        omega
      rw [← sum_filter, hI, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Icc 1 M, θ (T / i) := by
      rw [sum_comm]
      refine sum_le_sum fun i hi ↦ ?_
      have hi' : (0 : ℝ) < i := Nat.cast_pos.mpr (mem_Icc.mp hi).1
      rw [← sum_filter, theta_eq_sum_primesLE]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ log_natCast_nonneg p)
      intro p hp
      obtain ⟨hpP, hpi⟩ := mem_filter.mp hp
      have hprime := (hP p hpP).1
      have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hprime.pos
      have hdiv : (i : ℝ) ≤ T / p := (Nat.le_floor_iff (by positivity)).mp hpi
      refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hprime⟩
      exact (le_div_iff₀' hi').mpr ((le_div_iff₀ hp').mp hdiv)
    _ ≤ ∑ i ∈ Icc 1 M, log 4 * (T / i) :=
      sum_le_sum fun i _ ↦ theta_le_log4_mul_x (by positivity)
    _ = log 4 * T * (harmonic M : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M) (by positivity)

/-- The reciprocal mass of primes in `(n^a, n^(a+3)]` is at most `32 / a`. -/
theorem short_prime_reciprocals {n a : ℕ} (hn : 4 ≤ n) (ha : 1 ≤ a) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ n ^ a < p ∧ p ≤ n ^ (a + 3)) :
    (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 32 / (a : ℝ) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith only [hn']
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hlog : 1 ≤ log n := by
    refine le_trans ?_ (log_le_log (by norm_num) hn')
    rw [log_four_eq]
    linarith only [half_le_log_two]
  have hlogpos : 0 < log n := by linarith only [hlog]
  let T := (n : ℝ) ^ (a + 3)
  have hT : 0 < T := by unfold T; positivity
  have hfloor (p : ℕ) (hp : p ∈ P) : p.Prime ∧ ⌊T / p⌋₊ ≤ n ^ 3 := by
    obtain ⟨hpp, hlo, _⟩ := hP p hp
    refine ⟨hpp, Nat.floor_le_of_le ?_⟩
    have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
    apply (div_le_iff₀' hp').mpr
    unfold T
    rw [pow_add, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo.le) (by positivity)
  rw [le_div_iff₀' ha']
  apply (mul_le_mul_iff_right₀ (mul_pos hT hlogpos)).mp
  calc
    _ ≤ 2 * (∑ p ∈ P, (⌊T / p⌋₊ : ℝ) * log p) := by
      rw [mul_sum, mul_sum, mul_sum]
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hpp, hlo, hhi⟩ := hP p hp
      have hpT : 1 ≤ T / p := by
        apply (one_le_div (Nat.cast_pos.mpr hpp.pos)).mpr
        unfold T
        exact_mod_cast hhi
      have hlogp : (a : ℝ) * log n ≤ log p := by
        rw [← log_pow]
        exact log_le_log (by positivity) (by exact_mod_cast hlo.le)
      calc
        _ = T / p * ((a : ℝ) * log n) := by rw [div_eq_mul_inv]; ring
        _ ≤ 2 * (⌊T / p⌋₊ : ℝ) * log p :=
          mul_le_mul (by linarith only [Nat.div_two_lt_floor hpT]) hlogp
            (mul_nonneg ha'.le hlogpos.le) (by positivity)
        _ = _ := mul_assoc _ _ _
    _ ≤ 2 * (log 4 * T * (1 + log ↑(n ^ 3))) :=
      mul_le_mul_of_nonneg_left (sum_floor_mul_log_le hT.le (n ^ 3) P hfloor) (by norm_num)
    _ ≤ 2 * (4 * T * (4 * log n)) := by
      rw [Nat.cast_pow, log_pow, Nat.cast_ofNat]
      have h₁ : log 4 ≤ 4 := log_le_self (by norm_num)
      have h₂ : 1 + 3 * log n ≤ 4 * log n := by linarith only [hlog]
      gcongr
    _ = _ := by ring

end Erdos1057
