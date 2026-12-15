import Mathlib

/-!
# A dense separated set of primes in a short interval

The only analytic input is Chebyshev's elementary upper and lower bounds for
`theta` (not the prime number theorem).  For sufficiently large `X`, the
interval `(X,4X]` has a positive proportion of `X / log X` primes.  Splitting
it at `2X` leaves one dyadic interval with the same order of magnitude.  Odd
primes in a dyadic interval are automatically separated: if `p ∣ q - 1`, then
`q - 1 = p`, which is impossible by parity.
-/

namespace Erdos821.PrimeInterval

open Finset Filter Asymptotics

/-- The primes in the half-open natural-number interval `(a,b]`. -/
def primesIn (a b : ℕ) : Finset ℕ := b.primesLE \ a.primesLE

@[simp] theorem mem_primesIn {a b p : ℕ} :
    p ∈ primesIn a b ↔ a < p ∧ p ≤ b ∧ p.Prime := by
  change p ∈ b.primesLE \ a.primesLE ↔ _
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpb, hp⟩, hnot⟩
    exact ⟨by by_contra h; exact hnot ⟨by omega, hp⟩, hpb, hp⟩
  · rintro ⟨hap, hpb, hp⟩
    exact ⟨⟨hpb, hp⟩, by rintro ⟨hpa, _⟩; omega⟩

/-- A dyadic interval of odd primes is separated. -/
theorem dyadic_separated (Y : ℕ) (hY : 2 ≤ Y) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Y < p ∧ p ≤ 2 * Y) :
    ∀ p ∈ P, ∀ q ∈ P, ¬p ∣ q - 1 := by
  intro p hp q hq hd
  obtain ⟨hpprime, hpY, hp2Y⟩ := hP p hp
  obtain ⟨hqprime, hqY, hq2Y⟩ := hP q hq
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hpprime.odd_iff.mpr (by omega))
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hqprime.odd_iff.mpr (by omega))
  have heq : q - 1 = p := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
  omega

/-- The elementary Chebyshev lower bound has asymptotic coefficient at least
`3 log 2 / 4`.  This form is tailored to comparing `theta (4X)` and `theta X`. -/
theorem eventually_theta_lower :
    ∀ᶠ x : ℝ in atTop, (3 / 4 : ℝ) * Real.log 2 * x ≤ Chebyshev.theta x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : ∀ᶠ x : ℝ in atTop, Real.log x ≤ (Real.log 2 / 32) * Real.sqrt x := by
    have h := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
      (show 0 < Real.log 2 / 32 by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hs : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hh : Real.log x ≤ (Real.log 2 / 32) * x ^ (1 / 2 : ℝ) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hs] using hx
    simpa only [Real.sqrt_eq_rpow] using hh
  filter_upwards [hsmall, eventually_ge_atTop (64 : ℝ)] with x hsmall hx
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hsqrt : Real.sqrt x ≤ x := (Real.sqrt_le_left hx0).2 (by nlinarith)
  have hlogx : Real.log x ≤ (Real.log 2 / 32) * x :=
    hsmall.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  have hlog_add : Real.log (x + 2) ≤ Real.log 2 + Real.log x := by
    have h := Real.log_le_log (show 0 < x + 2 by linarith) (show x + 2 ≤ 2 * x by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hxpos.ne'] at h
    exact h
  have herr : 2 * Real.sqrt x * Real.log x ≤ Real.log 2 / 16 * x := by
    calc
      2 * Real.sqrt x * Real.log x ≤
          2 * Real.sqrt x * ((Real.log 2 / 32) * Real.sqrt x) := by gcongr
      _ = Real.log 2 / 16 * (Real.sqrt x) ^ 2 := by ring
      _ = Real.log 2 / 16 * x := by rw [Real.sq_sqrt hx0]
  have hcost : 2 * Real.log 2 + Real.log 2 / 32 * x + Real.log 2 / 16 * x ≤
      (1 / 4 : ℝ) * Real.log 2 * x := by
    nlinarith [mul_nonneg hlog2.le (show 0 ≤ x - 64 by linarith)]
  have hcheb := Chebyshev.theta_ge' (show 1 ≤ x by linarith)
  nlinarith

/-- The total Chebyshev weight in `(X,4X]` is eventually at least `log 2 * X`. -/
theorem eventually_theta_gap :
    ∀ᶠ X : ℕ in atTop,
      Real.log 2 * (X : ℝ) ≤ Chebyshev.theta ((4 * X : ℕ) : ℝ) - Chebyshev.theta X := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp eventually_theta_lower
  obtain ⟨K, hK⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop K] with X hX
  have hXK : (K : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
  have hlow := hB ((4 * X : ℕ) : ℝ) (by push_cast; nlinarith)
  have hhigh := Chebyshev.theta_le_log4_mul_x hx0
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)
    norm_num at h ⊢
    linarith
  rw [hlog4] at hhigh
  push_cast at hlow ⊢
  nlinarith

/-- The theta difference is the sum of the prime weights over the interval. -/
theorem theta_sub_eq_sum (a b : ℕ) (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) =
      ∑ p ∈ primesIn a b, Real.log p := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  have h := Finset.sum_sdiff (f := fun p : ℕ => Real.log p) (Nat.primesLE_mono hab)
  change (∑ p ∈ primesIn a b, Real.log p) + _ = _ at h
  linarith

/-- Splitting `(a,c]` at `b` partitions its prime set. -/
theorem primesIn_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    primesIn a c = primesIn a b ∪ primesIn b c := by
  ext p
  simp only [mem_union, mem_primesIn]
  constructor
  · rintro ⟨ha, hc, hp⟩
    by_cases hb : p ≤ b
    · exact Or.inl ⟨ha, hb, hp⟩
    · exact Or.inr ⟨by omega, hc, hp⟩
  · rintro (⟨ha, hb, hp⟩ | ⟨hb, hc, hp⟩)
    · exact ⟨ha, le_trans hb hbc, hp⟩
    · exact ⟨by omega, hc, hp⟩

theorem primesIn_split_card (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (primesIn a c).card = (primesIn a b).card + (primesIn b c).card := by
  rw [primesIn_split a b c hab hbc, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hp' := mem_primesIn.mp hp
  have hq' := mem_primesIn.mp hq
  omega

/-- A handy elementary comparison for the two logarithmic scales. -/
theorem log_four_mul_le_two_log {x : ℝ} (hx : 4 ≤ x) :
    Real.log (4 * x) ≤ 2 * Real.log x := by
  have hxpos : 0 < x := by linarith
  have h4 : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hxpos.ne']
  linarith

/-- There is a separated set of primes in `(X,4X]` with at least a constant
multiple of `X / log X` members, for all sufficiently large natural `X`.
The multiplication form avoids rounding and division. -/
theorem eventually_exists_dense_separated :
    ∀ᶠ X : ℕ in atTop, ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ X < p ∧ p ≤ 4 * X) ∧
      (∀ p ∈ P, ∀ q ∈ P, ¬p ∣ q - 1) ∧
      (Real.log 2 / 4) * (X : ℝ) ≤ (P.card : ℝ) * Real.log X := by
  filter_upwards [eventually_theta_gap, eventually_ge_atTop (4 : ℕ)] with X hgap hX
  let P₁ := primesIn X (2 * X)
  let P₂ := primesIn (2 * X) (4 * X)
  have hXreal : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog : 0 ≤ Real.log ((4 * X : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ 4 * X by omega)
  have hsum : (∑ p ∈ primesIn X (4 * X), Real.log p) ≤
      ((primesIn X (4 * X)).card : ℝ) * Real.log ((4 * X : ℕ) : ℝ) := by
    simpa only [nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul (primesIn X (4 * X)) (fun p : ℕ => Real.log p)
        (Real.log ((4 * X : ℕ) : ℝ)) (by
          intro p hp
          have hp' := mem_primesIn.mp hp
          apply Real.log_le_log
          · exact_mod_cast hp'.2.2.pos
          · exact_mod_cast hp'.2.1))
  have htotal : Real.log 2 * (X : ℝ) ≤
      ((P₁.card : ℝ) + P₂.card) * Real.log ((4 * X : ℕ) : ℝ) := by
    rw [theta_sub_eq_sum X (4 * X) (by omega)] at hgap
    have hc := primesIn_split_card X (2 * X) (4 * X) (by omega) (by omega)
    dsimp [P₁, P₂]
    rw [hc, Nat.cast_add] at hsum
    exact hgap.trans hsum
  have hlogbound : Real.log ((4 * X : ℕ) : ℝ) ≤ 2 * Real.log X := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using log_four_mul_le_two_log hXreal
  have hP₁ : ∀ p ∈ P₁, p.Prime ∧ X < p ∧ p ≤ 2 * X := by
    intro p hp
    have h := mem_primesIn.mp hp
    exact ⟨h.2.2, h.1, h.2.1⟩
  have hP₂ : ∀ p ∈ P₂, p.Prime ∧ 2 * X < p ∧ p ≤ 2 * (2 * X) := by
    intro p hp
    have h := mem_primesIn.mp hp
    exact ⟨h.2.2, h.1, by omega⟩
  rcases le_total P₂.card P₁.card with hle | hle
  · refine ⟨P₁, ?_, dyadic_separated X (by omega) P₁ hP₁, ?_⟩
    · intro p hp
      obtain ⟨hpprime, hplow, hpup⟩ := hP₁ p hp
      exact ⟨hpprime, hplow, by omega⟩
    · have hm := mul_le_mul_of_nonneg_right (show (P₂.card : ℝ) ≤ P₁.card by exact_mod_cast hle) hlog
      have hm' := mul_le_mul_of_nonneg_left hlogbound (show 0 ≤ (P₁.card : ℝ) by positivity)
      nlinarith
  · refine ⟨P₂, ?_, dyadic_separated (2 * X) (by omega) P₂ hP₂, ?_⟩
    · intro p hp
      obtain ⟨hpprime, hplow, hpup⟩ := hP₂ p hp
      exact ⟨hpprime, by omega, by omega⟩
    · have hm := mul_le_mul_of_nonneg_right (show (P₁.card : ℝ) ≤ P₂.card by exact_mod_cast hle) hlog
      have hm' := mul_le_mul_of_nonneg_left hlogbound (show 0 ≤ (P₂.card : ℝ) by positivity)
      nlinarith

#print axioms Erdos821.PrimeInterval.eventually_exists_dense_separated

end Erdos821.PrimeInterval
