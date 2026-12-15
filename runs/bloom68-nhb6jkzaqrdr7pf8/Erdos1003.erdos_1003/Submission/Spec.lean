import FormalConjecturesUtil

/-!
# Erdős Problem 1003

*Reference:* [erdosproblems.com/1003](https://www.erdosproblems.com/1003)
-/

namespace Erdos1003

open scoped Nat
open Filter

/-- Radical-absorption totient law: if every prime factor of `u` divides `R`,
then `φ (R * u) = φ R * u`. -/
lemma totient_mul_eq_mul_of_prime_dvd {R u : ℕ} (h : ∀ p, Nat.Prime p → p ∣ u → p ∣ R) :
    φ (R * u) = φ R * u := by
  induction u using Nat.recOnMul generalizing R with
  | zero => simp
  | one => simp
  | prime p hp =>
    rw [mul_comm R p, Nat.totient_mul_of_prime_of_dvd hp (h p hp dvd_rfl), mul_comm]
  | mul a b ha hb =>
    rw [← mul_assoc, hb (fun p hp hpb => dvd_mul_of_dvd_left (h p hp (dvd_mul_of_dvd_right hpb a)) a),
        ha (fun p hp hpa => h p hp (dvd_mul_of_dvd_left hpa b)), mul_assoc]

/-- Universal Totient-Divisor Bound:
If `0 < u`, every prime dividing `u` is `< m`, and every prime dividing `φ R` is `< m`,
then every prime dividing `φ (R * u)` is `< m`. -/
lemma prime_dvd_totient_mul_lt {R u m : ℕ} (hu_pos : 0 < u)
    (hφR : ∀ p, Nat.Prime p → p ∣ φ R → p < m)
    (hu : ∀ q, Nat.Prime q → q ∣ u → q < m) :
    ∀ p, Nat.Prime p → p ∣ φ (R * u) → p < m := by
  induction u using Nat.recOnMul generalizing R with
  | zero => omega
  | one =>
    simpa using hφR
  | prime q hq =>
    intro p hp hdvd
    have hqm : q < m := hu q hq dvd_rfl
    by_cases hqR : q ∣ R
    · rw [mul_comm R q, Nat.totient_mul_of_prime_of_dvd hq hqR] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact lt_of_le_of_lt (Nat.le_of_dvd hq.pos h1) hqm
      · exact hφR p hp h2
    · have hcop : Nat.Coprime R q := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqR |>.symm
      rw [Nat.totient_mul hcop, Nat.totient_prime hq] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact hφR p hp h1
      · have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
        have hp_le : p ≤ q - 1 := Nat.le_of_dvd hq1_pos h2
        omega
  | mul a b ha hb =>
    have ha_pos : 0 < a := Nat.pos_of_mul_pos_right hu_pos
    have hb_pos : 0 < b := Nat.pos_of_mul_pos_left hu_pos
    rw [← mul_assoc]
    exact hb hb_pos (ha ha_pos hφR (fun q hq hqa => hu q hq (dvd_mul_of_dvd_left hqa b)))
      (fun q hq hqb => hu q hq (dvd_mul_of_dvd_right hqb a))

/-- Primorial Totient-Closure Theorem:
Any positive integer `N` whose prime factors are precisely the primes `< m` (such as a primorial
`∏_{p < m} p` or `lcm(1, ..., m - 1)`) is automatically totient-closed (`p ∣ φ N → p ∣ N`). -/
theorem totient_closed_of_prime_iff_lt {N m : ℕ} (hN_pos : 0 < N)
    (hN_primes : ∀ p, Nat.Prime p → p < m → p ∣ N)
    (hN_lt : ∀ q, Nat.Prime q → q ∣ N → q < m) :
    ∀ p, Nat.Prime p → p ∣ φ N → p ∣ N := by
  intro p hp hdvd
  apply hN_primes p hp
  have h1 : ∀ r, Nat.Prime r → r ∣ φ 1 → r < m := by
    intro r hr hd
    exfalso
    exact Nat.Prime.not_dvd_one hr hd
  have hdvd1 : p ∣ φ (1 * N) := by simpa using hdvd
  exact prime_dvd_totient_mul_lt hN_pos h1 hN_lt p hp hdvd1

/-- The LCM-Totient Master Theorem (Automatic Sign-Dominance):
For any `R₁, R₂ : ℕ`, let `g = gcd(φ R₁, φ R₂)`, `u₁ = φ R₁ / g`, `u₂ = φ R₂ / g`.
If every prime factor of `u₁` and `u₂` divides `R₁ * R₂` and `R₂ * u₁ = R₁ * u₂ + 1`,
then `n = R₁ * u₂` and `n + 1 = R₂ * u₁` automatically satisfy `φ n = φ (n + 1)`. -/
theorem lcm_totient_master {R₁ R₂ : ℕ}
    (h_closed₁ : ∀ p, Nat.Prime p → p ∣ φ R₂ / Nat.gcd (φ R₁) (φ R₂) → p ∣ R₁ * R₂)
    (h_closed₂ : ∀ p, Nat.Prime p → p ∣ φ R₁ / Nat.gcd (φ R₁) (φ R₂) → p ∣ R₁ * R₂)
    (h_gap : R₂ * (φ R₁ / Nat.gcd (φ R₁) (φ R₂)) = R₁ * (φ R₂ / Nat.gcd (φ R₁) (φ R₂)) + 1) :
    φ (R₁ * (φ R₂ / Nat.gcd (φ R₁) (φ R₂))) = φ (R₂ * (φ R₁ / Nat.gcd (φ R₁) (φ R₂))) := by
  set g := Nat.gcd (φ R₁) (φ R₂)
  set u₁ := φ R₁ / g
  set u₂ := φ R₂ / g
  have h_cop : Nat.Coprime (R₁ * u₂) (R₂ * u₁) := by
    rw [Nat.coprime_comm]
    exact Nat.coprime_of_dvd (fun p hp h1 h2 => by
      have hdvd : p ∣ R₂ * u₁ - R₁ * u₂ := Nat.dvd_sub h1 h2
      rw [h_gap, Nat.add_sub_cancel_left] at hdvd
      exact Nat.Prime.not_dvd_one hp hdvd)
  have hu₂ : ∀ p, Nat.Prime p → p ∣ u₂ → p ∣ R₁ := by
    intro p hp hpu₂
    have hpM₁ : p ∣ R₁ * u₂ := dvd_mul_of_dvd_right hpu₂ R₁
    have hp_not_M₂ : ¬ (p ∣ R₂ * u₁) := fun hpM₂ =>
      Nat.Prime.not_dvd_one hp (h_cop.gcd_eq_one ▸ Nat.dvd_gcd hpM₁ hpM₂)
    have hp_not_R₂ : ¬ (p ∣ R₂) := fun hpR₂ => hp_not_M₂ (dvd_mul_of_dvd_left hpR₂ u₁)
    exact (hp.dvd_mul.mp (h_closed₁ p hp hpu₂)).resolve_right hp_not_R₂
  have hu₁ : ∀ p, Nat.Prime p → p ∣ u₁ → p ∣ R₂ := by
    intro p hp hpu₁
    have hpM₂ : p ∣ R₂ * u₁ := dvd_mul_of_dvd_right hpu₁ R₂
    have hp_not_M₁ : ¬ (p ∣ R₁ * u₂) := fun hpM₁ =>
      Nat.Prime.not_dvd_one hp (h_cop.gcd_eq_one ▸ Nat.dvd_gcd hpM₁ hpM₂)
    have hp_not_R₁ : ¬ (p ∣ R₁) := fun hpR₁ => hp_not_M₁ (dvd_mul_of_dvd_left hpR₁ u₂)
    exact (hp.dvd_mul.mp (h_closed₂ p hp hpu₁)).resolve_left hp_not_R₁
  rw [totient_mul_eq_mul_of_prime_dvd hu₂, totient_mul_eq_mul_of_prime_dvd hu₁]
  have hg₁ : g ∣ φ R₁ := Nat.gcd_dvd_left (φ R₁) (φ R₂)
  have hg₂ : g ∣ φ R₂ := Nat.gcd_dvd_right (φ R₁) (φ R₂)
  calc φ R₁ * (φ R₂ / g) = (φ R₁ * φ R₂) / g := (Nat.mul_div_assoc (φ R₁) hg₂).symm
    _ = (φ R₂ * φ R₁) / g := by rw [mul_comm (φ R₁) (φ R₂)]
    _ = φ R₂ * (φ R₁ / g) := Nat.mul_div_assoc (φ R₂) hg₁

/-- For any totient-closed product `R₁ * R₂`, the closure hypotheses of `lcm_totient_master`
hold automatically. -/
lemma closed_of_totient_closed {R₁ R₂ : ℕ}
    (hN : ∀ p, Nat.Prime p → p ∣ φ (R₁ * R₂) → p ∣ R₁ * R₂) :
    (∀ p, Nat.Prime p → p ∣ φ R₂ / Nat.gcd (φ R₁) (φ R₂) → p ∣ R₁ * R₂) ∧
    (∀ p, Nat.Prime p → p ∣ φ R₁ / Nat.gcd (φ R₁) (φ R₂) → p ∣ R₁ * R₂) := by
  refine ⟨fun p hp hd => hN p hp ?_, fun p hp hd => hN p hp ?_⟩
  · exact dvd_trans (dvd_trans hd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (φ R₁) (φ R₂))))
      (Nat.totient_dvd_of_dvd (dvd_mul_left R₂ R₁))
  · exact dvd_trans (dvd_trans hd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (φ R₁) (φ R₂))))
      (Nat.totient_dvd_of_dvd (dvd_mul_right R₁ R₂))

/-- Eratosthenes window primality criterion: if `1 < q < m^2` and no prime `< m` divides `q`,
then `q` is prime. -/
lemma prime_of_no_prime_factors_lt {q m : ℕ} (hq1 : 1 < q) (hqm : q < m * m)
    (hno : ∀ p, Nat.Prime p → p < m → ¬ (p ∣ q)) : Nat.Prime q := by
  by_contra hnp
  have hmin_prime : Nat.Prime q.minFac := Nat.minFac_prime (ne_of_gt hq1)
  have hmin_sq : q.minFac * q.minFac ≤ q := by
    simpa [sq] using Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hq1) hnp
  have hmin_lt : q.minFac < m := by
    nlinarith
  exact hno q.minFac hmin_prime hmin_lt (Nat.minFac_dvd q)

/-- Unconditional Totient-Closed Prime Generator in the Eratosthenes Window `< m^2`:
If `R` is divisible by all primes `< m`, and `0 < u` satisfies `1 + u < m * m`,
`Coprime (1 + u) R`, and every prime factor of `u` is `< m` (e.g. `u < m`, or `u` is a product
of positive integers `< m`), then `q = 1 + u` is unconditionally prime and every prime factor
of `φ q = u` divides `R` (so adjoining `q` to `R` preserves totient-closure for
`lcm_totient_master`). -/
theorem unconditional_prime_and_totient_closed_of_lt_sq {m u R : ℕ}
    (hu_pos : 0 < u) (hu_lt : 1 + u < m * m)
    (hR_primes : ∀ p, Nat.Prime p → p < m → p ∣ R)
    (hu_smooth : ∀ p, Nat.Prime p → p ∣ u → p < m)
    (h_cop : Nat.Coprime (1 + u) R) :
    Nat.Prime (1 + u) ∧ (∀ p, Nat.Prime p → p ∣ φ (1 + u) → p ∣ R) := by
  have hq_prime : Nat.Prime (1 + u) := by
    apply prime_of_no_prime_factors_lt (by omega) hu_lt
    intro p hp hpm hdvd
    have hdvdR : p ∣ R := hR_primes p hp hpm
    exact Nat.Prime.not_dvd_one hp (h_cop.gcd_eq_one ▸ Nat.dvd_gcd hdvd hdvdR)
  refine ⟨hq_prime, fun p hp hdvd => ?_⟩
  rw [Nat.totient_prime hq_prime, Nat.add_sub_cancel_left] at hdvd
  exact hR_primes p hp (hu_smooth p hp hdvd)

/-- Inductive Totient-Closure Preservation in the Eratosthenes Window `< m^2`:
If `N` is totient-closed (`p ∣ φ N → p ∣ N`) and divisible by all primes `< m`, then for any
`0 < u` with `1 + u < m * m`, `Coprime (1 + u) N`, and all prime factors of `u` strictly
less than `m`, the product `N * (1 + u)` is again totient-closed and divisible by all primes
`< m` (without any primality hypothesis on `1 + u`). -/
theorem totient_closed_mul_of_lt_sq {m u N : ℕ}
    (hN_closed : ∀ p, Nat.Prime p → p ∣ φ N → p ∣ N)
    (hN_primes : ∀ p, Nat.Prime p → p < m → p ∣ N)
    (hu_pos : 0 < u) (hu_lt : 1 + u < m * m)
    (hu_smooth : ∀ p, Nat.Prime p → p ∣ u → p < m)
    (h_cop : Nat.Coprime (1 + u) N) :
    (∀ p, Nat.Prime p → p ∣ φ (N * (1 + u)) → p ∣ N * (1 + u)) ∧
    (∀ p, Nat.Prime p → p < m → p ∣ N * (1 + u)) := by
  rcases unconditional_prime_and_totient_closed_of_lt_sq hu_pos hu_lt hN_primes hu_smooth h_cop
    with ⟨hq_prime, hq_closed⟩
  refine ⟨fun p hp hdvd => ?_, fun p hp hpm => dvd_mul_of_dvd_left (hN_primes p hp hpm) (1 + u)⟩
  rw [Nat.totient_mul h_cop.symm] at hdvd
  rcases hp.dvd_mul.mp hdvd with hdvd_N | hdvd_q
  · exact dvd_mul_of_dvd_left (hN_closed p hp hdvd_N) (1 + u)
  · exact dvd_mul_of_dvd_left (hq_closed p hp hdvd_q) (1 + u)

/-- Ghost-Modulus Inductive Totient-Closure Preservation in the Eratosthenes Window `< m^2`:
If `N` is totient-closed (`p ∣ φ N → p ∣ N`) and every prime `< m` divides `N * R'` (where `R'` is
an arbitrary ghost sieve modulus that never enters `N`), then for any `0 < u` with
`1 + u < m * m`, `Coprime (1 + u) (N * R')`, and every prime factor of `u` dividing `N`,
`1 + u` is unconditionally prime and `N * (1 + u)` is again totient-closed (with every prime `< m`
dividing `(N * (1 + u)) * R'`). -/
theorem totient_closed_mul_of_lt_sq_ghost {m u N R' : ℕ}
    (hN_closed : ∀ p, Nat.Prime p → p ∣ φ N → p ∣ N)
    (h_primes : ∀ p, Nat.Prime p → p < m → p ∣ N * R')
    (hu_pos : 0 < u) (hu_lt : 1 + u < m * m)
    (hu_smooth : ∀ p, Nat.Prime p → p ∣ u → p ∣ N)
    (h_cop : Nat.Coprime (1 + u) (N * R')) :
    Nat.Prime (1 + u) ∧
    (∀ p, Nat.Prime p → p ∣ φ (N * (1 + u)) → p ∣ N * (1 + u)) ∧
    (∀ p, Nat.Prime p → p < m → p ∣ (N * (1 + u)) * R') := by
  have hq_prime : Nat.Prime (1 + u) := by
    apply prime_of_no_prime_factors_lt (by omega) hu_lt
    intro p hp hpm hdvd
    have hdvdNR' : p ∣ N * R' := h_primes p hp hpm
    exact Nat.Prime.not_dvd_one hp (h_cop.gcd_eq_one ▸ Nat.dvd_gcd hdvd hdvdNR')
  have hcop_N_q : Nat.Coprime N (1 + u) :=
    (h_cop.coprime_dvd_right (dvd_mul_right N R')).symm
  refine ⟨hq_prime, fun p hp hdvd => ?_, fun p hp hpm => ?_⟩
  · rw [Nat.totient_mul hcop_N_q, Nat.totient_prime hq_prime, Nat.add_sub_cancel_left] at hdvd
    rcases hp.dvd_mul.mp hdvd with hdvd_N | hdvd_u
    · exact dvd_mul_of_dvd_left (hN_closed p hp hdvd_N) (1 + u)
    · exact dvd_mul_of_dvd_left (hu_smooth p hp hdvd_u) (1 + u)
  · rw [mul_right_comm]
    exact dvd_mul_of_dvd_left (h_primes p hp hpm) (1 + u)

/-- Determinant Form of the LCM-Totient Master Theorem for Totient-Closed Products:
For any positive `R₁` and any `R₂` such that `R₁ * R₂` is totient-closed (`p ∣ φ(R₁ * R₂) → p ∣ R₁ * R₂`),
the single scalar identity `R₂ * φ R₁ = R₁ * φ R₂ + gcd(φ R₁, φ R₂)` is sufficient to guarantee
that `n = R₁ * (φ R₂ / gcd(φ R₁, φ R₂))` satisfies `n + 1 = R₂ * (φ R₁ / gcd(φ R₁, φ R₂))` and
`φ n = φ (n + 1)` (automatically routing all leftover prime factors of `φ R₁` and `φ R₂` to the
appropriate side). -/
theorem lcm_totient_master_of_totient_closed {R₁ R₂ : ℕ}
    (hR₁_pos : 0 < R₁)
    (h_closed : ∀ p, Nat.Prime p → p ∣ φ (R₁ * R₂) → p ∣ R₁ * R₂)
    (h_det : R₂ * φ R₁ = R₁ * φ R₂ + Nat.gcd (φ R₁) (φ R₂)) :
    R₁ * (φ R₂ / Nat.gcd (φ R₁) (φ R₂)) + 1 = R₂ * (φ R₁ / Nat.gcd (φ R₁) (φ R₂)) ∧
    φ (R₁ * (φ R₂ / Nat.gcd (φ R₁) (φ R₂))) = φ (R₁ * (φ R₂ / Nat.gcd (φ R₁) (φ R₂)) + 1) := by
  set g := Nat.gcd (φ R₁) (φ R₂)
  have hφ₁_pos : 0 < φ R₁ := Nat.totient_pos.mpr hR₁_pos
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (φ R₂) hφ₁_pos
  have hg₁ : g ∣ φ R₁ := Nat.gcd_dvd_left (φ R₁) (φ R₂)
  have hg₂ : g ∣ φ R₂ := Nat.gcd_dvd_right (φ R₁) (φ R₂)
  have h_gap_mul : (R₂ * (φ R₁ / g)) * g = (R₁ * (φ R₂ / g) + 1) * g := by
    calc (R₂ * (φ R₁ / g)) * g
      _ = R₂ * ((φ R₁ / g) * g) := by ring
      _ = R₂ * φ R₁ := by rw [Nat.div_mul_cancel hg₁]
      _ = R₁ * φ R₂ + g := h_det
      _ = R₁ * ((φ R₂ / g) * g) + g := by rw [Nat.div_mul_cancel hg₂]
      _ = (R₁ * (φ R₂ / g) + 1) * g := by ring
  have h_gap : R₂ * (φ R₁ / g) = R₁ * (φ R₂ / g) + 1 :=
    Nat.eq_of_mul_eq_mul_right hg_pos h_gap_mul
  rcases closed_of_totient_closed h_closed with ⟨hc₁, hc₂⟩
  have h_phi := lcm_totient_master hc₁ hc₂ h_gap
  exact ⟨h_gap.symm, by rw [← h_gap, h_phi]⟩

/-- Unconditional Totient-Closed Window Step (Left Adjoining):
If `R₁ * R₂` is totient-closed and every prime `< m` divides `(R₁ * R₂) * R'`, then for any
`(R₁ * R₂)`-smooth `u > 0` with `1 + u < m * m` and `Coprime (1 + u) ((R₁ * R₂) * R')`,
if `R₂ * (φ R₁ * u) = (R₁ * (1 + u)) * φ R₂ + gcd(φ R₁ * u, φ R₂)`, then
`n = (R₁ * (1 + u)) * (φ R₂ / gcd(φ R₁ * u, φ R₂))` unconditionally satisfies `φ n = φ (n + 1)`. -/
theorem erdos_1003_totient_closed_window_step_left {R₁ R₂ R' u m : ℕ}
    (hR₁_pos : 0 < R₁)
    (h_closed : ∀ p, Nat.Prime p → p ∣ φ (R₁ * R₂) → p ∣ R₁ * R₂)
    (h_primes : ∀ p, Nat.Prime p → p < m → p ∣ (R₁ * R₂) * R')
    (hu_pos : 0 < u) (hu_lt : 1 + u < m * m)
    (hu_smooth : ∀ p, Nat.Prime p → p ∣ u → p ∣ R₁ * R₂)
    (h_cop : Nat.Coprime (1 + u) ((R₁ * R₂) * R'))
    (h_det : R₂ * (φ R₁ * u) = (R₁ * (1 + u)) * φ R₂ + Nat.gcd (φ R₁ * u) (φ R₂)) :
    (R₁ * (1 + u)) * (φ R₂ / Nat.gcd (φ R₁ * u) (φ R₂)) + 1 =
      R₂ * ((φ R₁ * u) / Nat.gcd (φ R₁ * u) (φ R₂)) ∧
    φ ((R₁ * (1 + u)) * (φ R₂ / Nat.gcd (φ R₁ * u) (φ R₂))) =
      φ ((R₁ * (1 + u)) * (φ R₂ / Nat.gcd (φ R₁ * u) (φ R₂)) + 1) := by
  rcases totient_closed_mul_of_lt_sq_ghost h_closed h_primes hu_pos hu_lt hu_smooth h_cop
    with ⟨hq_prime, h_closed', _⟩
  have hcop_R₁ : Nat.Coprime R₁ (1 + u) :=
    (h_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right R₁ R₂) R')).symm
  have hφ_eq : φ (R₁ * (1 + u)) = φ R₁ * u := by
    rw [Nat.totient_mul hcop_R₁, Nat.totient_prime hq_prime, Nat.add_sub_cancel_left]
  have h_closed'' : ∀ p, Nat.Prime p → p ∣ φ ((R₁ * (1 + u)) * R₂) → p ∣ (R₁ * (1 + u)) * R₂ := by
    intro p hp hdvd
    rw [mul_right_comm] at hdvd ⊢
    exact h_closed' p hp hdvd
  rw [← hφ_eq] at h_det ⊢
  exact lcm_totient_master_of_totient_closed (Nat.mul_pos hR₁_pos (by omega)) h_closed'' h_det

/-- Unconditional Totient-Closed Window Step (Right Adjoining):
If `R₁ * R₂` is totient-closed and every prime `< m` divides `(R₁ * R₂) * R'`, then for any
`(R₁ * R₂)`-smooth `u > 0` with `1 + u < m * m` and `Coprime (1 + u) ((R₁ * R₂) * R')`,
if `(R₂ * (1 + u)) * φ R₁ = R₁ * (φ R₂ * u) + gcd(φ R₁, φ R₂ * u)`, then
`n = R₁ * ((φ R₂ * u) / gcd(φ R₁, φ R₂ * u))` unconditionally satisfies `φ n = φ (n + 1)`. -/
theorem erdos_1003_totient_closed_window_step_right {R₁ R₂ R' u m : ℕ}
    (hR₁_pos : 0 < R₁)
    (h_closed : ∀ p, Nat.Prime p → p ∣ φ (R₁ * R₂) → p ∣ R₁ * R₂)
    (h_primes : ∀ p, Nat.Prime p → p < m → p ∣ (R₁ * R₂) * R')
    (hu_pos : 0 < u) (hu_lt : 1 + u < m * m)
    (hu_smooth : ∀ p, Nat.Prime p → p ∣ u → p ∣ R₁ * R₂)
    (h_cop : Nat.Coprime (1 + u) ((R₁ * R₂) * R'))
    (h_det : (R₂ * (1 + u)) * φ R₁ = R₁ * (φ R₂ * u) + Nat.gcd (φ R₁) (φ R₂ * u)) :
    R₁ * ((φ R₂ * u) / Nat.gcd (φ R₁) (φ R₂ * u)) + 1 =
      (R₂ * (1 + u)) * (φ R₁ / Nat.gcd (φ R₁) (φ R₂ * u)) ∧
    φ (R₁ * ((φ R₂ * u) / Nat.gcd (φ R₁) (φ R₂ * u))) =
      φ (R₁ * ((φ R₂ * u) / Nat.gcd (φ R₁) (φ R₂ * u)) + 1) := by
  rcases totient_closed_mul_of_lt_sq_ghost h_closed h_primes hu_pos hu_lt hu_smooth h_cop
    with ⟨hq_prime, h_closed', _⟩
  have hcop_R₂ : Nat.Coprime R₂ (1 + u) :=
    (h_cop.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left R₂ R₁) R')).symm
  have hφ_eq : φ (R₂ * (1 + u)) = φ R₂ * u := by
    rw [Nat.totient_mul hcop_R₂, Nat.totient_prime hq_prime, Nat.add_sub_cancel_left]
  have h_closed'' : ∀ p, Nat.Prime p → p ∣ φ (R₁ * (R₂ * (1 + u))) → p ∣ R₁ * (R₂ * (1 + u)) := by
    intro p hp hdvd
    rw [← mul_assoc] at hdvd ⊢
    exact h_closed' p hp hdvd
  rw [← hφ_eq] at h_det ⊢
  exact lcm_totient_master_of_totient_closed hR₁_pos h_closed'' h_det

/-- Universal Unconditional Relative-Totient Law for `< m^2` Rough Parts:
If every prime `< m` divides `R * R'`, every prime factor of `s` divides `R`, and `q` satisfies
`1 < q < m * m` and `Coprime q (R * R')`, then `q` is unconditionally prime and
`φ (R * (s * q)) = φ R * (s * (q - 1))` (with relative cototient `s * q - s * (q - 1) = s`),
without any primality hypothesis on `q`. -/
theorem totient_mul_smooth_rough_of_lt_sq {R R' s q m : ℕ}
    (hs : ∀ p, Nat.Prime p → p ∣ s → p ∣ R)
    (h_primes : ∀ p, Nat.Prime p → p < m → p ∣ R * R')
    (hq1 : 1 < q) (hqm : q < m * m)
    (h_cop : Nat.Coprime q (R * R')) :
    Nat.Prime q ∧ φ (R * (s * q)) = φ R * (s * (q - 1)) := by
  have hq_prime : Nat.Prime q := by
    apply prime_of_no_prime_factors_lt hq1 hqm
    intro p hp hpm hdvd
    have hdvdRR' : p ∣ R * R' := h_primes p hp hpm
    exact Nat.Prime.not_dvd_one hp (h_cop.gcd_eq_one ▸ Nat.dvd_gcd hdvd hdvdRR')
  have hcop_R_q : Nat.Coprime R q :=
    (h_cop.coprime_dvd_right (dvd_mul_right R R')).symm
  have hcop_s_q : Nat.Coprime s q := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd hq_prime).mpr (fun hdvd =>
      Nat.Prime.not_dvd_one hq_prime (hcop_R_q.gcd_eq_one ▸ Nat.dvd_gcd (hs q hq_prime hdvd) dvd_rfl))
  have hcop_Rs_q : Nat.Coprime (R * s) q := Nat.Coprime.mul_left hcop_R_q hcop_s_q
  refine ⟨hq_prime, ?_⟩
  rw [← mul_assoc, Nat.totient_mul hcop_Rs_q, totient_mul_eq_mul_of_prime_dvd hs,
      Nat.totient_prime hq_prime, mul_assoc]

/-- The `n₀²`-divisor `(1, 2)`-prime solution-generating theorem:
Given a solution `φ n₀ = φ (n₀ + 1)` and any factorization `s₀ * t = n₀ * n₀`,
let `q₁ = n₀ + 1 + s₀`, `q₂ = n₀ + 1 + t`, and `P₁ = 1 + (n₀ + s₀) * (n₀ + t)`.
Then `(n₀ * q₁ * q₂) + 1 = (n₀ + 1) * P₁`, and whenever `q₁, q₂, P₁` are distinct primes
coprime to `n₀` and `n₀ + 1`, `n₁ = n₀ * q₁ * q₂` satisfies `φ n₁ = φ (n₁ + 1)`. -/
theorem erdos_1003_square_divisor_step {n₀ s₀ t : ℕ}
    (hsol : φ n₀ = φ (n₀ + 1)) (hst : s₀ * t = n₀ * n₀)
    {q₁ q₂ P₁ : ℕ}
    (hq₁_def : q₁ = n₀ + 1 + s₀) (hq₂_def : q₂ = n₀ + 1 + t)
    (hP₁_def : P₁ = 1 + (n₀ + s₀) * (n₀ + t))
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (hP₁ : Nat.Prime P₁)
    (hq₁₂ : q₁ ≠ q₂) (hc₁ : Nat.Coprime n₀ q₁) (hc₂ : Nat.Coprime n₀ q₂)
    (hcP : Nat.Coprime (n₀ + 1) P₁) :
    n₀ * q₁ * q₂ + 1 = (n₀ + 1) * P₁ ∧ φ (n₀ * q₁ * q₂) = φ (n₀ * q₁ * q₂ + 1) := by
  have h_add : n₀ * q₁ * q₂ + 1 = (n₀ + 1) * P₁ := by
    rw [hq₁_def, hq₂_def, hP₁_def]
    calc n₀ * (n₀ + 1 + s₀) * (n₀ + 1 + t) + 1
        = n₀ * ((n₀ + 1) * (n₀ + 1 + s₀ + t) + s₀ * t) + 1 := by ring
      _ = n₀ * ((n₀ + 1) * (n₀ + 1 + s₀ + t) + n₀ * n₀) + 1 := by rw [hst]
      _ = (n₀ + 1) * (1 + (n₀ * n₀ + n₀ * (s₀ + t) + n₀ * n₀)) := by ring
      _ = (n₀ + 1) * (1 + (n₀ * n₀ + n₀ * (s₀ + t) + s₀ * t)) := by rw [← hst]
      _ = (n₀ + 1) * (1 + (n₀ + s₀) * (n₀ + t)) := by ring
  refine ⟨h_add, ?_⟩
  rw [h_add]
  have hcop_q : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hq₁₂
  have hcop_n₀_q₂ : Nat.Coprime (n₀ * q₁) q₂ := Nat.Coprime.mul_left hc₂ hcop_q
  rw [Nat.totient_mul hcop_n₀_q₂, Nat.totient_mul hc₁, Nat.totient_mul hcP,
      Nat.totient_prime hq₁, Nat.totient_prime hq₂, Nat.totient_prime hP₁,
      hq₁_def, hq₂_def, hP₁_def, hsol]
  have hsub₁ : n₀ + 1 + s₀ - 1 = n₀ + s₀ := by omega
  have hsub₂ : n₀ + 1 + t - 1 = n₀ + t := by omega
  have hsub₃ : 1 + (n₀ + s₀) * (n₀ + t) - 1 = (n₀ + s₀) * (n₀ + t) := by omega
  rw [hsub₁, hsub₂, hsub₃]
  ring

/-- Generalized `(c₀, c₁)` Radical-Quotient `(1, 2)`-Prime Step (`ε = -1` branch):
For `A * c₀ = n₀`, `B * c₁ = n₀ + 1`, `φ A * c₀ = φ B * c₁`, and any factorization
`s * t + c₀ * B = n₀ * (n₀ + 1) + c₀`, let `q₁ = n₀ + 1 + s`, `q₂ = n₀ + 1 + t`, and
`c₀ * (P₁ - 1) = c₁ * (n₀ + s) * (n₀ + t)`. If `q₁, q₂, P₁` are primes with `q₁ ≠ q₂`,
`Coprime A q₁`, `Coprime A q₂`, and `Coprime B P₁`, then `n₁ = A * q₁ * q₂` satisfies
`n₁ + 1 = B * P₁` and `φ n₁ = φ (n₁ + 1)`. -/
theorem erdos_1003_generalized_one_two_prime_neg {n₀ A B c₀ c₁ s t q₁ q₂ P₁ : ℕ}
    (hc₀ : 0 < c₀) (h_phi : φ A * c₀ = φ B * c₁)
    (hA : A * c₀ = n₀) (hB : B * c₁ = n₀ + 1)
    (hst : s * t + c₀ * B = n₀ * (n₀ + 1) + c₀)
    (hq₁_def : q₁ = n₀ + 1 + s) (hq₂_def : q₂ = n₀ + 1 + t)
    (hP₁_def : c₀ * (P₁ - 1) = c₁ * (n₀ + s) * (n₀ + t))
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (hP₁ : Nat.Prime P₁)
    (hq₁₂ : q₁ ≠ q₂) (hc₁ : Nat.Coprime A q₁) (hc₂ : Nat.Coprime A q₂)
    (hcP : Nat.Coprime B P₁) :
    A * q₁ * q₂ + 1 = B * P₁ ∧ φ (A * q₁ * q₂) = φ (A * q₁ * q₂ + 1) := by
  have hP₁_pos : 1 ≤ P₁ := Nat.one_le_of_lt hP₁.one_lt
  have hP₁_mul : c₀ * P₁ = c₁ * (n₀ + s) * (n₀ + t) + c₀ := by
    have h1 : c₀ * (P₁ - 1) + c₀ = c₁ * (n₀ + s) * (n₀ + t) + c₀ := by rw [hP₁_def]
    have h2 : c₀ * (P₁ - 1) + c₀ = c₀ * P₁ := by
      calc c₀ * (P₁ - 1) + c₀ = c₀ * (P₁ - 1 + 1) := by ring
        _ = c₀ * P₁ := by rw [Nat.sub_add_cancel hP₁_pos]
    linarith
  have h_add : A * q₁ * q₂ + 1 = B * P₁ := by
    apply Nat.eq_of_mul_eq_mul_left hc₀
    have h_aux : c₀ * (A * q₁ * q₂ + 1) + s * t = c₀ * (B * P₁) + s * t := by
      rw [hq₁_def, hq₂_def]
      calc c₀ * (A * (n₀ + 1 + s) * (n₀ + 1 + t) + 1) + s * t
          = (A * c₀) * (n₀ + 1 + s) * (n₀ + 1 + t) + c₀ + s * t := by ring
        _ = n₀ * (n₀ + 1 + s) * (n₀ + 1 + t) + c₀ + s * t := by rw [hA]
        _ = (n₀ + 1) * (n₀ + s) * (n₀ + t) + (n₀ * (n₀ + 1) + c₀) := by ring
        _ = (B * c₁) * (n₀ + s) * (n₀ + t) + (s * t + c₀ * B) := by rw [← hst, ← hB]
        _ = B * (c₁ * (n₀ + s) * (n₀ + t) + c₀) + s * t := by ring
        _ = B * (c₀ * P₁) + s * t := by rw [← hP₁_mul]
        _ = c₀ * (B * P₁) + s * t := by ring
    omega
  refine ⟨h_add, ?_⟩
  rw [h_add]
  have hcop_q : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hq₁₂
  have hcop_A_q₂ : Nat.Coprime (A * q₁) q₂ := Nat.Coprime.mul_left hc₂ hcop_q
  rw [Nat.totient_mul hcop_A_q₂, Nat.totient_mul hc₁, Nat.totient_mul hcP,
      Nat.totient_prime hq₁, Nat.totient_prime hq₂, Nat.totient_prime hP₁,
      hq₁_def, hq₂_def]
  have hsub₁ : n₀ + 1 + s - 1 = n₀ + s := by omega
  have hsub₂ : n₀ + 1 + t - 1 = n₀ + t := by omega
  rw [hsub₁, hsub₂]
  apply Nat.eq_of_mul_eq_mul_left hc₀
  calc c₀ * (φ A * (n₀ + s) * (n₀ + t))
      = (φ A * c₀) * (n₀ + s) * (n₀ + t) := by ring
    _ = (φ B * c₁) * (n₀ + s) * (n₀ + t) := by rw [h_phi]
    _ = φ B * (c₁ * (n₀ + s) * (n₀ + t)) := by ring
    _ = φ B * (c₀ * (P₁ - 1)) := by rw [← hP₁_def]
    _ = c₀ * (φ B * (P₁ - 1)) := by ring

/-- Generalized `(c₀, c₁)` Radical-Quotient `(1, 2)`-Prime Step (`ε = +1` branch):
For `A * c₀ = n₀`, `B * c₁ = n₀ + 1`, `φ A * c₀ = φ B * c₁`, and any factorization
`s * t + c₀ * (B + 1) = n₀ * (n₀ + 1)`, let `q₁ = n₀ + 1 + s`, `q₂ = n₀ + 1 + t`, and
`c₀ * (P₁ - 1) = c₁ * (n₀ + s) * (n₀ + t)`. If `q₁, q₂, P₁` are primes with `q₁ ≠ q₂`,
`Coprime A q₁`, `Coprime A q₂`, and `Coprime B P₁`, then `n₁ = B * P₁` satisfies
`n₁ + 1 = A * q₁ * q₂` and `φ n₁ = φ (n₁ + 1)`. -/
theorem erdos_1003_generalized_one_two_prime_pos {n₀ A B c₀ c₁ s t q₁ q₂ P₁ : ℕ}
    (hc₀ : 0 < c₀) (h_phi : φ A * c₀ = φ B * c₁)
    (hA : A * c₀ = n₀) (hB : B * c₁ = n₀ + 1)
    (hst : s * t + c₀ * (B + 1) = n₀ * (n₀ + 1))
    (hq₁_def : q₁ = n₀ + 1 + s) (hq₂_def : q₂ = n₀ + 1 + t)
    (hP₁_def : c₀ * (P₁ - 1) = c₁ * (n₀ + s) * (n₀ + t))
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (hP₁ : Nat.Prime P₁)
    (hq₁₂ : q₁ ≠ q₂) (hc₁ : Nat.Coprime A q₁) (hc₂ : Nat.Coprime A q₂)
    (hcP : Nat.Coprime B P₁) :
    B * P₁ + 1 = A * q₁ * q₂ ∧ φ (B * P₁) = φ (B * P₁ + 1) := by
  have hP₁_pos : 1 ≤ P₁ := Nat.one_le_of_lt hP₁.one_lt
  have hP₁_mul : c₀ * P₁ = c₁ * (n₀ + s) * (n₀ + t) + c₀ := by
    have h1 : c₀ * (P₁ - 1) + c₀ = c₁ * (n₀ + s) * (n₀ + t) + c₀ := by rw [hP₁_def]
    have h2 : c₀ * (P₁ - 1) + c₀ = c₀ * P₁ := by
      calc c₀ * (P₁ - 1) + c₀ = c₀ * (P₁ - 1 + 1) := by ring
        _ = c₀ * P₁ := by rw [Nat.sub_add_cancel hP₁_pos]
    linarith
  have h_add : B * P₁ + 1 = A * q₁ * q₂ := by
    apply Nat.eq_of_mul_eq_mul_left hc₀
    have h_aux : c₀ * (B * P₁ + 1) + s * t = c₀ * (A * q₁ * q₂) + s * t := by
      rw [hq₁_def, hq₂_def]
      calc c₀ * (B * P₁ + 1) + s * t
          = B * (c₀ * P₁) + c₀ + s * t := by ring
        _ = B * (c₁ * (n₀ + s) * (n₀ + t) + c₀) + c₀ + s * t := by rw [hP₁_mul]
        _ = (B * c₁) * (n₀ + s) * (n₀ + t) + (s * t + c₀ * (B + 1)) := by ring
        _ = (n₀ + 1) * (n₀ + s) * (n₀ + t) + n₀ * (n₀ + 1) := by rw [hB, hst]
        _ = n₀ * (n₀ + 1 + s) * (n₀ + 1 + t) + s * t := by ring
        _ = (A * c₀) * (n₀ + 1 + s) * (n₀ + 1 + t) + s * t := by rw [← hA]
        _ = c₀ * (A * (n₀ + 1 + s) * (n₀ + 1 + t)) + s * t := by ring
    omega
  refine ⟨h_add, ?_⟩
  rw [h_add]
  have hcop_q : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hq₁₂
  have hcop_A_q₂ : Nat.Coprime (A * q₁) q₂ := Nat.Coprime.mul_left hc₂ hcop_q
  rw [Nat.totient_mul hcop_A_q₂, Nat.totient_mul hc₁, Nat.totient_mul hcP,
      Nat.totient_prime hq₁, Nat.totient_prime hq₂, Nat.totient_prime hP₁,
      hq₁_def, hq₂_def]
  have hsub₁ : n₀ + 1 + s - 1 = n₀ + s := by omega
  have hsub₂ : n₀ + 1 + t - 1 = n₀ + t := by omega
  rw [hsub₁, hsub₂]
  apply Nat.eq_of_mul_eq_mul_left hc₀
  calc c₀ * (φ B * (P₁ - 1))
      = φ B * (c₀ * (P₁ - 1)) := by ring
    _ = φ B * (c₁ * (n₀ + s) * (n₀ + t)) := by rw [hP₁_def]
    _ = (φ B * c₁) * (n₀ + s) * (n₀ + t) := by ring
    _ = (φ A * c₀) * (n₀ + s) * (n₀ + t) := by rw [← h_phi]
    _ = c₀ * (φ A * (n₀ + s) * (n₀ + t)) := by ring

/-- Universal Radical-Scaling 2-Prime Step (`ε = +1` branch):
For any `A, B, C₀, C₁, d, k : ℕ` with `φ A * C₀ = φ B * C₁`, `A * C₀ + d = B * C₁`,
and `A = B + k * d + 1`, let `P = 1 + k * C₀` and `Q = 1 + k * C₁`.
If `P, Q` are primes coprime to `A, B` respectively, then `n₁ = B * Q` satisfies
`n₁ + 1 = A * P` and `φ n₁ = φ (n₁ + 1)`. -/
theorem erdos_1003_radical_scaling_pos {A B C₀ C₁ d k P Q : ℕ}
    (h_phi : φ A * C₀ = φ B * C₁) (h_lin : A * C₀ + d = B * C₁)
    (h_k : A = B + k * d + 1)
    (hP_def : P = 1 + k * C₀) (hQ_def : Q = 1 + k * C₁)
    (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hcA : Nat.Coprime A P) (hcB : Nat.Coprime B Q) :
    B * Q + 1 = A * P ∧ φ (B * Q) = φ (B * Q + 1) := by
  have h_add : B * Q + 1 = A * P := by
    rw [hP_def, hQ_def]
    calc B * (1 + k * C₁) + 1
        = B + k * (B * C₁) + 1 := by ring
      _ = B + k * (A * C₀ + d) + 1 := by rw [← h_lin]
      _ = (B + k * d + 1) + A * k * C₀ := by ring
      _ = A + A * k * C₀ := by rw [← h_k]
      _ = A * (1 + k * C₀) := by ring
  refine ⟨h_add, ?_⟩
  rw [h_add, Nat.totient_mul hcB, Nat.totient_mul hcA, Nat.totient_prime hP, Nat.totient_prime hQ,
      hP_def, hQ_def]
  have hsubP : 1 + k * C₀ - 1 = k * C₀ := by omega
  have hsubQ : 1 + k * C₁ - 1 = k * C₁ := by omega
  rw [hsubP, hsubQ]
  calc φ B * (k * C₁) = k * (φ B * C₁) := by ring
    _ = k * (φ A * C₀) := by rw [← h_phi]
    _ = φ A * (k * C₀) := by ring

/-- Universal Radical-Scaling 2-Prime Step (`ε = -1` branch):
For any `A, B, C₀, C₁, d, k : ℕ` with `φ A * C₀ = φ B * C₁`, `A * C₀ + d = B * C₁`,
and `A + 1 = B + k * d`, let `P = 1 + k * C₀` and `Q = 1 + k * C₁`.
If `P, Q` are primes coprime to `A, B` respectively, then `n₁ = A * P` satisfies
`n₁ + 1 = B * Q` and `φ n₁ = φ (n₁ + 1)`. -/
theorem erdos_1003_radical_scaling_neg {A B C₀ C₁ d k P Q : ℕ}
    (h_phi : φ A * C₀ = φ B * C₁) (h_lin : A * C₀ + d = B * C₁)
    (h_k : A + 1 = B + k * d)
    (hP_def : P = 1 + k * C₀) (hQ_def : Q = 1 + k * C₁)
    (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hcA : Nat.Coprime A P) (hcB : Nat.Coprime B Q) :
    A * P + 1 = B * Q ∧ φ (A * P) = φ (A * P + 1) := by
  have h_add : A * P + 1 = B * Q := by
    have h_aux : A * P + 1 + k * d = B * Q + k * d := by
      rw [hP_def, hQ_def]
      calc A * (1 + k * C₀) + 1 + k * d
          = (A + 1) + k * (A * C₀ + d) := by ring
        _ = (B + k * d) + k * (B * C₁) := by rw [h_k, h_lin]
        _ = B * (1 + k * C₁) + k * d := by ring
    omega
  refine ⟨h_add, ?_⟩
  rw [h_add, Nat.totient_mul hcA, Nat.totient_mul hcB, Nat.totient_prime hP, Nat.totient_prime hQ,
      hP_def, hQ_def]
  have hsubP : 1 + k * C₀ - 1 = k * C₀ := by omega
  have hsubQ : 1 + k * C₁ - 1 = k * C₁ := by omega
  rw [hsubP, hsubQ]
  calc φ A * (k * C₀) = k * (φ A * C₀) := by ring
    _ = k * (φ B * C₁) := by rw [h_phi]
    _ = φ B * (k * C₁) := by ring

/-- Exact Converse of the LCM-Totient Master Theorem:
Every solution `n` to `φ n = φ (n + 1)` decomposed into its radical cores `n = R₁ * a₁` and
`n + 1 = R₂ * a₂` (where every prime factor of `aᵢ` divides `Rᵢ`, e.g. `R₁ = rad(n)`,
`R₂ = rad(n + 1)`) necessarily satisfies `a₁ = φ R₂ / gcd(φ R₁, φ R₂)`,
`a₂ = φ R₁ / gcd(φ R₁, φ R₂)`, and the unit-determinant equation
`R₂ * (φ R₁ / gcd(φ R₁, φ R₂)) = R₁ * (φ R₂ / gcd(φ R₁, φ R₂)) + 1`. -/
theorem lcm_totient_master_converse {R₁ R₂ a₁ a₂ : ℕ} (hR₁ : 0 < R₁)
    (ha₁ : ∀ p, Nat.Prime p → p ∣ a₁ → p ∣ R₁)
    (ha₂ : ∀ p, Nat.Prime p → p ∣ a₂ → p ∣ R₂)
    (h_consec : R₂ * a₂ = R₁ * a₁ + 1)
    (h_sol : φ (R₁ * a₁) = φ (R₂ * a₂)) :
    a₁ = φ R₂ / Nat.gcd (φ R₁) (φ R₂) ∧
    a₂ = φ R₁ / Nat.gcd (φ R₁) (φ R₂) ∧
    R₂ * (φ R₁ / Nat.gcd (φ R₁) (φ R₂)) = R₁ * (φ R₂ / Nat.gcd (φ R₁) (φ R₂)) + 1 := by
  set g := Nat.gcd (φ R₁) (φ R₂)
  set u₁ := φ R₁ / g
  set u₂ := φ R₂ / g
  have h_cop_n : Nat.Coprime (R₁ * a₁) (R₂ * a₂) := by
    rw [h_consec]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (R₁ * a₁))
  have h_cop_a : Nat.Coprime a₁ a₂ :=
    (h_cop_n.coprime_dvd_left (dvd_mul_left a₁ R₁)).coprime_dvd_right (dvd_mul_left a₂ R₂)
  have h_tot : φ R₁ * a₁ = φ R₂ * a₂ := by
    rwa [totient_mul_eq_mul_of_prime_dvd ha₁, totient_mul_eq_mul_of_prime_dvd ha₂] at h_sol
  have hφR₁_pos : 0 < φ R₁ := Nat.totient_pos.mpr hR₁
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (φ R₂) hφR₁_pos
  have h_cop_u : Nat.Coprime u₁ u₂ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hg₁ : u₁ * g = φ R₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left (φ R₁) (φ R₂))
  have hg₂ : u₂ * g = φ R₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right (φ R₁) (φ R₂))
  have h_u_eq : u₁ * a₁ = u₂ * a₂ := by
    apply Nat.eq_of_mul_eq_mul_right hg_pos
    calc u₁ * a₁ * g = (u₁ * g) * a₁ := by ring
      _ = φ R₁ * a₁ := by rw [hg₁]
      _ = φ R₂ * a₂ := h_tot
      _ = (u₂ * g) * a₂ := by rw [hg₂]
      _ = u₂ * a₂ * g := by ring
  have ha₁_eq : a₁ = u₂ := by
    apply Nat.dvd_antisymm
    · exact h_cop_a.dvd_of_dvd_mul_right (h_u_eq ▸ dvd_mul_left a₁ u₁)
    · exact h_cop_u.symm.dvd_of_dvd_mul_left (h_u_eq.symm ▸ dvd_mul_right u₂ a₂)
  have ha₂_eq : a₂ = u₁ := by
    apply Nat.dvd_antisymm
    · exact h_cop_a.symm.dvd_of_dvd_mul_right (h_u_eq.symm ▸ dvd_mul_left a₂ u₂)
    · exact h_cop_u.dvd_of_dvd_mul_left (h_u_eq ▸ dvd_mul_right u₁ a₁)
  exact ⟨ha₁_eq, ha₂_eq, by rwa [← ha₁_eq, ← ha₂_eq]⟩

/-- Universal Unit-Determinant Theorem for Radical Quotients:
For any solution `φ n₀ = φ (n₀ + 1)` and any factorizations `n₀ = A * c₀`, `n₀ + 1 = B * c₁`
preserving the radicals of `A` and `B` (`p ∣ c₀ → p ∣ A` and `p ∣ c₁ → p ∣ B`),
`(A, B)` automatically has reduced totients `c₁ = φ A / gcd(φ A, φ B)` and
`c₀ = φ B / gcd(φ A, φ B)` with unit determinant `B * c₁ = A * c₀ + 1`, so both
`erdos_1003_radical_scaling_pos` (`d = 1, k = A - B - 1`) and
`erdos_1003_radical_scaling_neg` (`d = 1, k = A - B + 1`) apply with zero congruence conditions. -/
theorem erdos_1003_radical_quotient_unit_det {n₀ A B c₀ c₁ : ℕ} (hA_pos : 0 < A)
    (hsol : φ n₀ = φ (n₀ + 1)) (hA : A * c₀ = n₀) (hB : B * c₁ = n₀ + 1)
    (hc₀ : ∀ p, Nat.Prime p → p ∣ c₀ → p ∣ A)
    (hc₁ : ∀ p, Nat.Prime p → p ∣ c₁ → p ∣ B) :
    φ A * c₀ = φ B * c₁ ∧
    A * c₀ + 1 = B * c₁ ∧
    c₀ = φ B / Nat.gcd (φ A) (φ B) ∧
    c₁ = φ A / Nat.gcd (φ A) (φ B) := by
  have h_phi : φ A * c₀ = φ B * c₁ := by
    rw [← totient_mul_eq_mul_of_prime_dvd hc₀, ← totient_mul_eq_mul_of_prime_dvd hc₁, hA, hB, hsol]
  have h_consec : B * c₁ = A * c₀ + 1 := by rw [hA, hB]
  have h_sol' : φ (A * c₀) = φ (B * c₁) := by rw [hA, hB, hsol]
  rcases lcm_totient_master_converse hA_pos hc₀ hc₁ h_consec h_sol' with ⟨hc₀_eq, hc₁_eq, _⟩
  exact ⟨h_phi, h_consec.symm, hc₀_eq, hc₁_eq⟩

/-- Exact Biconditional Characterization of All Solutions to `φ n = φ (n + 1)`:
For any `R₁, R₂, a₁, a₂ : ℕ` with `0 < R₁`, `rad(a₁) ∣ R₁`, and `rad(a₂) ∣ R₂`, let
`g = gcd(φ R₁, φ R₂)`. Then `R₁ * a₁ + 1 = R₂ * a₂ ∧ φ (R₁ * a₁) = φ (R₂ * a₂)` holds
if and only if `a₁ = φ R₂ / g ∧ a₂ = φ R₁ / g ∧ R₂ * φ R₁ = R₁ * φ R₂ + g` (with no
totient-closure assumption on `R₁ * R₂`). -/
theorem erdos_1003_radical_quotient_iff {R₁ R₂ a₁ a₂ : ℕ} (hR₁_pos : 0 < R₁)
    (ha₁ : ∀ p, Nat.Prime p → p ∣ a₁ → p ∣ R₁)
    (ha₂ : ∀ p, Nat.Prime p → p ∣ a₂ → p ∣ R₂) :
    let g := Nat.gcd (φ R₁) (φ R₂)
    (R₁ * a₁ + 1 = R₂ * a₂ ∧ φ (R₁ * a₁) = φ (R₂ * a₂)) ↔
      (a₁ = φ R₂ / g ∧ a₂ = φ R₁ / g ∧ R₂ * φ R₁ = R₁ * φ R₂ + g) := by
  intro g
  have hφR₁_pos : 0 < φ R₁ := Nat.totient_pos.mpr hR₁_pos
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (φ R₂) hφR₁_pos
  have hg₁ : (φ R₁ / g) * g = φ R₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left (φ R₁) (φ R₂))
  have hg₂ : (φ R₂ / g) * g = φ R₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right (φ R₁) (φ R₂))
  constructor
  · rintro ⟨h_consec, h_sol⟩
    rcases lcm_totient_master_converse hR₁_pos ha₁ ha₂ h_consec.symm h_sol with
      ⟨ha₁_eq, ha₂_eq, h_det⟩
    refine ⟨ha₁_eq, ha₂_eq, ?_⟩
    calc R₂ * φ R₁ = R₂ * ((φ R₁ / g) * g) := by rw [hg₁]
      _ = (R₂ * (φ R₁ / g)) * g := by ring
      _ = (R₁ * (φ R₂ / g) + 1) * g := by rw [h_det]
      _ = R₁ * ((φ R₂ / g) * g) + g := by ring
      _ = R₁ * φ R₂ + g := by rw [hg₂]
  · rintro ⟨ha₁_eq, ha₂_eq, h_det⟩
    have h_consec : R₁ * a₁ + 1 = R₂ * a₂ := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos
      calc (R₁ * a₁ + 1) * g = R₁ * (a₁ * g) + g := by ring
        _ = R₁ * ((φ R₂ / g) * g) + g := by rw [ha₁_eq]
        _ = R₁ * φ R₂ + g := by rw [hg₂]
        _ = R₂ * φ R₁ := h_det.symm
        _ = R₂ * ((φ R₁ / g) * g) := by rw [hg₁]
        _ = R₂ * (a₂ * g) := by rw [← ha₂_eq]
        _ = (R₂ * a₂) * g := by ring
    refine ⟨h_consec, ?_⟩
    rw [totient_mul_eq_mul_of_prime_dvd ha₁, totient_mul_eq_mul_of_prime_dvd ha₂]
    apply Nat.eq_of_mul_eq_mul_right hg_pos
    calc (φ R₁ * a₁) * g = φ R₁ * ((φ R₂ / g) * g) := by rw [ha₁_eq]; ring
      _ = φ R₁ * φ R₂ := by rw [hg₂]
      _ = φ R₂ * ((φ R₁ / g) * g) := by rw [hg₁]; ring
      _ = (φ R₂ * a₂) * g := by rw [← ha₂_eq]; ring

/-- Non-Totient-Closed Prime Valuation Balance Theorem:
In any solution `R₁ * a₁ + 1 = R₂ * a₂` with `φ (R₁ * a₁) = φ (R₂ * a₂)` (`0 < R₁`,
`rad(a₁) ∣ R₁`, `rad(a₂) ∣ R₂`), any prime `r` dividing `φ R₁ * φ R₂` that does not divide
`R₁ * R₂` cannot divide the reduced totient quotients `φ R₂ / g` or `φ R₁ / g`, and therefore
must divide `g = gcd(φ R₁, φ R₂)` (so `r ∣ φ R₁` and `r ∣ φ R₂` with identical `r`-adic
valuation). -/
theorem erdos_1003_non_closed_prime_dvd_gcd {R₁ R₂ a₁ a₂ r : ℕ} (hR₁_pos : 0 < R₁)
    (ha₁ : ∀ p, Nat.Prime p → p ∣ a₁ → p ∣ R₁)
    (ha₂ : ∀ p, Nat.Prime p → p ∣ a₂ → p ∣ R₂)
    (h_consec : R₁ * a₁ + 1 = R₂ * a₂)
    (h_sol : φ (R₁ * a₁) = φ (R₂ * a₂))
    (hr : Nat.Prime r) (hr_tot : r ∣ φ R₁ * φ R₂) (hr_not_dvd : ¬ r ∣ R₁ * R₂) :
    let g := Nat.gcd (φ R₁) (φ R₂)
    r ∣ g ∧ ¬ r ∣ (φ R₂ / g) ∧ ¬ r ∣ (φ R₁ / g) := by
  intro g
  rcases (erdos_1003_radical_quotient_iff hR₁_pos ha₁ ha₂).mp ⟨h_consec, h_sol⟩ with
    ⟨ha₁_eq, ha₂_eq, _⟩
  have h_not_q₂ : ¬ r ∣ (φ R₂ / g) := by
    intro hdvd
    rw [← ha₁_eq] at hdvd
    exact hr_not_dvd (dvd_mul_of_dvd_left (ha₁ r hr hdvd) R₂)
  have h_not_q₁ : ¬ r ∣ (φ R₁ / g) := by
    intro hdvd
    rw [← ha₂_eq] at hdvd
    exact hr_not_dvd (dvd_mul_of_dvd_right (ha₂ r hr hdvd) R₁)
  have hg₁ : (φ R₁ / g) * g = φ R₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left (φ R₁) (φ R₂))
  have hg₂ : (φ R₂ / g) * g = φ R₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right (φ R₁) (φ R₂))
  have hr_g : r ∣ g := by
    rcases hr.dvd_mul.mp hr_tot with h1 | h2
    · rw [← hg₁] at h1
      exact (hr.dvd_mul.mp h1).resolve_left h_not_q₁
    · rw [← hg₂] at h2
      exact (hr.dvd_mul.mp h2).resolve_left h_not_q₂
  exact ⟨hr_g, h_not_q₂, h_not_q₁⟩

/-- The Classical `(n₀ + 2)`-Prime (Fermat) Step:
If `n₀ > 0` satisfies `φ n₀ = φ (n₀ + 1)` and `n₀ + 2` is prime, then `n₁ = n₀ * (n₀ + 2)`
satisfies `n₁ + 1 = (n₀ + 1)^2` and `φ n₁ = φ (n₁ + 1)`. -/
theorem erdos_1003_fermat_step {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hsol : φ n₀ = φ (n₀ + 1)) (hp : Nat.Prime (n₀ + 2)) :
    n₀ * (n₀ + 2) + 1 = (n₀ + 1) * (n₀ + 1) ∧
    φ (n₀ * (n₀ + 2)) = φ (n₀ * (n₀ + 2) + 1) := by
  have h_add : n₀ * (n₀ + 2) + 1 = (n₀ + 1) * (n₀ + 1) := by ring
  refine ⟨h_add, ?_⟩
  have h_odd : ¬ (2 ∣ n₀) := by
    intro h2
    have h2' : 2 ∣ n₀ + 2 := dvd_add h2 dvd_rfl
    have h_eq : 2 = n₀ + 2 := (Nat.Prime.eq_one_or_self_of_dvd hp 2 h2').resolve_left (by omega)
    omega
  have h_cop : Nat.Coprime n₀ (n₀ + 2) := by
    have h_gcd : Nat.gcd n₀ (n₀ + 2) = Nat.gcd n₀ 2 := by
      simp
    rw [Nat.Coprime, h_gcd, Nat.gcd_comm]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h_odd
  rw [h_add, Nat.totient_mul h_cop, Nat.totient_prime hp,
      totient_mul_eq_mul_of_prime_dvd (fun _ _ h => h), hsol]
  have hsub : n₀ + 2 - 1 = n₀ + 1 := by omega
  rw [hsub]

/-- Universal Composite-`Z` One-Prime Step:
Given any equal-totient pair `φ A = φ B` and any integer `Z` (composite or prime) coprime to `A`,
let `P₁ = 1 + φ Z`. If `P₁` is a prime coprime to `B` and `A * Z + 1 = B * P₁` (or `B * P₁ + 1 = A * Z`),
then `φ (A * Z) = φ (B * P₁)`. -/
theorem erdos_1003_composite_one_prime_step {A B Z P₁ : ℕ}
    (hsol : φ A = φ B) (hcZ : Nat.Coprime A Z)
    (hP₁_def : P₁ = 1 + φ Z) (hP₁ : Nat.Prime P₁) (hcP₁ : Nat.Coprime B P₁) :
    φ (A * Z) = φ (B * P₁) := by
  rw [Nat.totient_mul hcZ, Nat.totient_mul hcP₁, Nat.totient_prime hP₁, hP₁_def, hsol]
  have hsub : 1 + φ Z - 1 = φ Z := by omega
  rw [hsub]

/-- Universal Relative-Totient Master Theorem (`ε = -1` branch):
For any `A * c₀ = n₀`, `B * c₁ = n₀ + 1` with `c₀ > 0` and `φ A * c₀ = φ B * c₁`,
and any multiplier `Z` with relative totient `φ (A * Z) = φ A * Φ_Z` satisfying
`n₀ * Z + c₀ = (n₀ + 1) * Φ_Z + c₀ * B`, if `P₁` is a prime coprime to `B` with
`c₀ * (P₁ - 1) = c₁ * Φ_Z`, then `n₁ = A * Z` satisfies `n₁ + 1 = B * P₁` and
`φ n₁ = φ (n₁ + 1)`.
This single theorem unifies the Fermat step (`Z = r`), the radical-scaling 2-prime step
(`Z = r * q`), the prime-square step (`Z = q^2`), and the `(1, 2)`-prime step (`Z = q₁ * q₂`). -/
theorem erdos_1003_relative_totient_master_neg {n₀ A B c₀ c₁ Z Φ_Z P₁ : ℕ}
    (hc₀ : 0 < c₀) (h_phi : φ A * c₀ = φ B * c₁)
    (hA : A * c₀ = n₀) (hB : B * c₁ = n₀ + 1)
    (hΦ_Z : φ (A * Z) = φ A * Φ_Z)
    (h_lin : n₀ * Z + c₀ = (n₀ + 1) * Φ_Z + c₀ * B)
    (hP₁_def : c₀ * (P₁ - 1) = c₁ * Φ_Z)
    (hP₁ : Nat.Prime P₁) (hcP : Nat.Coprime B P₁) :
    A * Z + 1 = B * P₁ ∧ φ (A * Z) = φ (A * Z + 1) := by
  have hP₁_pos : 1 ≤ P₁ := Nat.one_le_of_lt hP₁.one_lt
  have hP₁_mul : c₀ * P₁ = c₁ * Φ_Z + c₀ := by
    have h1 : c₀ * (P₁ - 1) + c₀ = c₁ * Φ_Z + c₀ := by rw [hP₁_def]
    have h2 : c₀ * (P₁ - 1) + c₀ = c₀ * P₁ := by
      calc c₀ * (P₁ - 1) + c₀ = c₀ * (P₁ - 1 + 1) := by ring
        _ = c₀ * P₁ := by rw [Nat.sub_add_cancel hP₁_pos]
    linarith
  have h_add : A * Z + 1 = B * P₁ := by
    apply Nat.eq_of_mul_eq_mul_left hc₀
    calc c₀ * (A * Z + 1) = (A * c₀) * Z + c₀ := by ring
      _ = n₀ * Z + c₀ := by rw [hA]
      _ = (n₀ + 1) * Φ_Z + c₀ * B := h_lin
      _ = (B * c₁) * Φ_Z + c₀ * B := by rw [← hB]
      _ = B * (c₁ * Φ_Z + c₀) := by ring
      _ = B * (c₀ * P₁) := by rw [← hP₁_mul]
      _ = c₀ * (B * P₁) := by ring
  refine ⟨h_add, ?_⟩
  rw [h_add, hΦ_Z, Nat.totient_mul hcP, Nat.totient_prime hP₁]
  apply Nat.eq_of_mul_eq_mul_left hc₀
  calc c₀ * (φ A * Φ_Z) = (φ A * c₀) * Φ_Z := by ring
    _ = (φ B * c₁) * Φ_Z := by rw [h_phi]
    _ = φ B * (c₁ * Φ_Z) := by ring
    _ = φ B * (c₀ * (P₁ - 1)) := by rw [← hP₁_def]
    _ = c₀ * (φ B * (P₁ - 1)) := by ring

/-- Universal Relative-Totient Master Theorem (`ε = +1` branch):
For any `A * c₀ = n₀`, `B * c₁ = n₀ + 1` with `c₀ > 0` and `φ A * c₀ = φ B * c₁`,
and any multiplier `Z` with relative totient `φ (A * Z) = φ A * Φ_Z` satisfying
`n₀ * Z = (n₀ + 1) * Φ_Z + c₀ * (B + 1)`, if `P₁` is a prime coprime to `B` with
`c₀ * (P₁ - 1) = c₁ * Φ_Z`, then `n₁ = B * P₁` satisfies `n₁ + 1 = A * Z` and
`φ n₁ = φ (n₁ + 1)`. -/
theorem erdos_1003_relative_totient_master_pos {n₀ A B c₀ c₁ Z Φ_Z P₁ : ℕ}
    (hc₀ : 0 < c₀) (h_phi : φ A * c₀ = φ B * c₁)
    (hA : A * c₀ = n₀) (hB : B * c₁ = n₀ + 1)
    (hΦ_Z : φ (A * Z) = φ A * Φ_Z)
    (h_lin : n₀ * Z = (n₀ + 1) * Φ_Z + c₀ * (B + 1))
    (hP₁_def : c₀ * (P₁ - 1) = c₁ * Φ_Z)
    (hP₁ : Nat.Prime P₁) (hcP : Nat.Coprime B P₁) :
    B * P₁ + 1 = A * Z ∧ φ (B * P₁) = φ (B * P₁ + 1) := by
  have hP₁_pos : 1 ≤ P₁ := Nat.one_le_of_lt hP₁.one_lt
  have hP₁_mul : c₀ * P₁ = c₁ * Φ_Z + c₀ := by
    have h1 : c₀ * (P₁ - 1) + c₀ = c₁ * Φ_Z + c₀ := by rw [hP₁_def]
    have h2 : c₀ * (P₁ - 1) + c₀ = c₀ * P₁ := by
      calc c₀ * (P₁ - 1) + c₀ = c₀ * (P₁ - 1 + 1) := by ring
        _ = c₀ * P₁ := by rw [Nat.sub_add_cancel hP₁_pos]
    linarith
  have h_add : B * P₁ + 1 = A * Z := by
    apply Nat.eq_of_mul_eq_mul_left hc₀
    calc c₀ * (B * P₁ + 1) = B * (c₀ * P₁) + c₀ := by ring
      _ = B * (c₁ * Φ_Z + c₀) + c₀ := by rw [hP₁_mul]
      _ = (B * c₁) * Φ_Z + c₀ * (B + 1) := by ring
      _ = (n₀ + 1) * Φ_Z + c₀ * (B + 1) := by rw [hB]
      _ = n₀ * Z := h_lin.symm
      _ = (A * c₀) * Z := by rw [← hA]
      _ = c₀ * (A * Z) := by ring
  refine ⟨h_add, ?_⟩
  rw [h_add, hΦ_Z, Nat.totient_mul hcP, Nat.totient_prime hP₁]
  apply Nat.eq_of_mul_eq_mul_left hc₀
  calc c₀ * (φ B * (P₁ - 1)) = φ B * (c₀ * (P₁ - 1)) := by ring
    _ = φ B * (c₁ * Φ_Z) := by rw [hP₁_def]
    _ = (φ B * c₁) * Φ_Z := by ring
    _ = (φ A * c₀) * Φ_Z := by rw [← h_phi]
    _ = c₀ * (φ A * Φ_Z) := by ring

/-- Universal Relative-Cototient Master Theorem (`ε = +1` branch):
For any `A, B, c₀, c₁, d : ℕ` with `φ A * c₀ = φ B * c₁` and `A * c₀ + d = B * c₁`,
and any multipliers `Z, W : ℕ` with relative totients `Φ_Z = c₀ * K`, `Φ_W = c₁ * K`
(`φ (A * Z) = φ A * (c₀ * K)` and `φ (B * W) = φ B * (c₁ * K)`) and relative cototients
`Δ_Z, Δ_W` (`Z = c₀ * K + Δ_Z`, `W = c₁ * K + Δ_W`), if `A * Δ_Z = B * Δ_W + K * d + 1`,
then `n₁ = B * W` satisfies `n₁ + 1 = A * Z` and `φ n₁ = φ (n₁ + 1)` unconditionally
(without requiring `Z` or `W` to be prime). -/
theorem erdos_1003_universal_cototient_master_pos {A B c₀ c₁ d K Z W Δ_Z Δ_W : ℕ}
    (h_phi : φ A * c₀ = φ B * c₁) (h_lin : A * c₀ + d = B * c₁)
    (hΦ_Z : φ (A * Z) = φ A * (c₀ * K)) (hΦ_W : φ (B * W) = φ B * (c₁ * K))
    (hZ_def : Z = c₀ * K + Δ_Z) (hW_def : W = c₁ * K + Δ_W)
    (h_K : A * Δ_Z = B * Δ_W + K * d + 1) :
    B * W + 1 = A * Z ∧ φ (B * W) = φ (B * W + 1) := by
  have h_add : B * W + 1 = A * Z := by
    rw [hZ_def, hW_def]
    calc B * (c₁ * K + Δ_W) + 1
        = K * (B * c₁) + B * Δ_W + 1 := by ring
      _ = K * (A * c₀ + d) + B * Δ_W + 1 := by rw [← h_lin]
      _ = A * c₀ * K + (B * Δ_W + K * d + 1) := by ring
      _ = A * c₀ * K + A * Δ_Z := by rw [← h_K]
      _ = A * (c₀ * K + Δ_Z) := by ring
  refine ⟨h_add, ?_⟩
  rw [h_add, hΦ_W, hΦ_Z]
  calc φ B * (c₁ * K) = (φ B * c₁) * K := by ring
    _ = (φ A * c₀) * K := by rw [← h_phi]
    _ = φ A * (c₀ * K) := by ring

/-- Universal Relative-Cototient Master Theorem (`ε = -1` branch):
For any `A, B, c₀, c₁, d : ℕ` with `φ A * c₀ = φ B * c₁` and `A * c₀ + d = B * c₁`,
and any multipliers `Z, W : ℕ` with relative totients `Φ_Z = c₀ * K`, `Φ_W = c₁ * K`
(`φ (A * Z) = φ A * (c₀ * K)` and `φ (B * W) = φ B * (c₁ * K)`) and relative cototients
`Δ_Z, Δ_W` (`Z = c₀ * K + Δ_Z`, `W = c₁ * K + Δ_W`), if `A * Δ_Z + 1 = B * Δ_W + K * d`,
then `n₁ = A * Z` satisfies `n₁ + 1 = B * W` and `φ n₁ = φ (n₁ + 1)` unconditionally
(without requiring `Z` or `W` to be prime). -/
theorem erdos_1003_universal_cototient_master_neg {A B c₀ c₁ d K Z W Δ_Z Δ_W : ℕ}
    (h_phi : φ A * c₀ = φ B * c₁) (h_lin : A * c₀ + d = B * c₁)
    (hΦ_Z : φ (A * Z) = φ A * (c₀ * K)) (hΦ_W : φ (B * W) = φ B * (c₁ * K))
    (hZ_def : Z = c₀ * K + Δ_Z) (hW_def : W = c₁ * K + Δ_W)
    (h_K : A * Δ_Z + 1 = B * Δ_W + K * d) :
    A * Z + 1 = B * W ∧ φ (A * Z) = φ (A * Z + 1) := by
  have h_add : A * Z + 1 = B * W := by
    have h_aux : (A * Z + 1) + K * d = B * W + K * d := by
      rw [hZ_def, hW_def]
      calc (A * (c₀ * K + Δ_Z) + 1) + K * d
          = K * (A * c₀ + d) + (A * Δ_Z + 1) := by ring
        _ = K * (B * c₁) + (B * Δ_W + K * d) := by rw [h_lin, h_K]
        _ = B * (c₁ * K + Δ_W) + K * d := by ring
    omega
  refine ⟨h_add, ?_⟩
  rw [h_add, hΦ_Z, hΦ_W]
  calc φ A * (c₀ * K) = (φ A * c₀) * K := by ring
    _ = (φ B * c₁) * K := by rw [h_phi]
    _ = φ B * (c₁ * K) := by ring

/-- Primes-Free Eratosthenes-Window Cototient Master Theorem (`ε = +1` branch):
If every prime `< m` divides `A * B`, `φ A * c₀ = φ B * c₁`, `A * c₀ + d = B * c₁`,
`s_Z` is `A`-smooth, `s_W` is `B`-smooth, `s_Z * u_Z = c₀ * K`, `s_W * u_W = c₁ * K`,
`A * s_Z = B * s_W + K * d + 1`, and the rough factors `q_Z = 1 + u_Z`, `q_W = 1 + u_W`
lie in the Eratosthenes window `1 < q_Z, q_W < m^2` with `Coprime q_Z A` and `Coprime q_W B`,
then `n₁ = B * (s_W * q_W)` unconditionally satisfies `n₁ + 1 = A * (s_Z * q_Z)` and
`φ n₁ = φ (n₁ + 1)` with ZERO primality hypotheses on `q_Z` or `q_W`. -/
theorem erdos_1003_unconditional_window_cototient_pos
    {A B c₀ c₁ d K s_Z s_W u_Z u_W m : ℕ}
    (h_primes : ∀ p, Nat.Prime p → p < m → p ∣ A * B)
    (h_phi : φ A * c₀ = φ B * c₁) (h_lin : A * c₀ + d = B * c₁)
    (hs_Z : ∀ p, Nat.Prime p → p ∣ s_Z → p ∣ A)
    (hs_W : ∀ p, Nat.Prime p → p ∣ s_W → p ∣ B)
    (hu_Z : s_Z * u_Z = c₀ * K) (hu_W : s_W * u_W = c₁ * K)
    (hu_Z_pos : 0 < u_Z) (hu_W_pos : 0 < u_W)
    (h_K : A * s_Z = B * s_W + K * d + 1)
    (hq_Z_lt : 1 + u_Z < m * m) (hq_W_lt : 1 + u_W < m * m)
    (hc_Z : Nat.Coprime (1 + u_Z) A) (hc_W : Nat.Coprime (1 + u_W) B) :
    B * (s_W * (1 + u_W)) + 1 = A * (s_Z * (1 + u_Z)) ∧
    φ (B * (s_W * (1 + u_W))) = φ (B * (s_W * (1 + u_W)) + 1) := by
  set q_Z := 1 + u_Z
  set q_W := 1 + u_W
  set Z := s_Z * q_Z
  set W := s_W * q_W
  have hZ_def : Z = c₀ * K + s_Z := by
    calc s_Z * (1 + u_Z) = s_Z * u_Z + s_Z := by ring
      _ = c₀ * K + s_Z := by rw [hu_Z]
  have hW_def : W = c₁ * K + s_W := by
    calc s_W * (1 + u_W) = s_W * u_W + s_W := by ring
      _ = c₁ * K + s_W := by rw [hu_W]
  have h_add : B * W + 1 = A * Z := by
    rw [hZ_def, hW_def]
    calc B * (c₁ * K + s_W) + 1
        = K * (B * c₁) + B * s_W + 1 := by ring
      _ = K * (A * c₀ + d) + B * s_W + 1 := by rw [← h_lin]
      _ = A * c₀ * K + (B * s_W + K * d + 1) := by ring
      _ = A * c₀ * K + A * s_Z := by rw [← h_K]
      _ = A * (c₀ * K + s_Z) := by ring
  have h_cop_BW_AZ : Nat.Coprime (B * W) (A * Z) := by
    rw [← h_add]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (B * W))
  have hc_Z_B : Nat.Coprime q_Z B := by
    have hdvd1 : B ∣ B * W := dvd_mul_right B W
    have hdvd2 : q_Z ∣ A * Z := dvd_mul_of_dvd_right (dvd_mul_left q_Z s_Z) A
    exact (h_cop_BW_AZ.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2 |>.symm
  have hc_W_A : Nat.Coprime q_W A := by
    have hdvd1 : q_W ∣ B * W := dvd_mul_of_dvd_right (dvd_mul_left q_W s_W) B
    have hdvd2 : A ∣ A * Z := dvd_mul_right A Z
    exact (h_cop_BW_AZ.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2
  have hc_Z_AB : Nat.Coprime q_Z (A * B) := Nat.Coprime.mul_right hc_Z hc_Z_B
  have hc_W_BA : Nat.Coprime q_W (B * A) := Nat.Coprime.mul_right hc_W hc_W_A
  have h_primes_BA : ∀ p, Nat.Prime p → p < m → p ∣ B * A := by
    intro p hp hpm
    rw [mul_comm]
    exact h_primes p hp hpm
  have hΦ_Z : φ (A * Z) = φ A * (c₀ * K) := by
    rcases totient_mul_smooth_rough_of_lt_sq hs_Z h_primes (by omega) hq_Z_lt hc_Z_AB with ⟨_, htotZ⟩
    rw [htotZ, Nat.add_sub_cancel_left, hu_Z]
  have hΦ_W : φ (B * W) = φ B * (c₁ * K) := by
    rcases totient_mul_smooth_rough_of_lt_sq hs_W h_primes_BA (by omega) hq_W_lt hc_W_BA with ⟨_, htotW⟩
    rw [htotW, Nat.add_sub_cancel_left, hu_W]
  exact erdos_1003_universal_cototient_master_pos h_phi h_lin hΦ_Z hΦ_W hZ_def hW_def h_K

/-- Primes-Free Eratosthenes-Window Cototient Master Theorem (`ε = -1` branch):
If every prime `< m` divides `A * B`, `φ A * c₀ = φ B * c₁`, `A * c₀ + d = B * c₁`,
`s_Z` is `A`-smooth, `s_W` is `B`-smooth, `s_Z * u_Z = c₀ * K`, `s_W * u_W = c₁ * K`,
`A * s_Z + 1 = B * s_W + K * d`, and the rough factors `q_Z = 1 + u_Z`, `q_W = 1 + u_W`
lie in the Eratosthenes window `1 < q_Z, q_W < m^2` with `Coprime q_Z A` and `Coprime q_W B`,
then `n₁ = A * (s_Z * q_Z)` unconditionally satisfies `n₁ + 1 = B * (s_W * q_W)` and
`φ n₁ = φ (n₁ + 1)` with ZERO primality hypotheses on `q_Z` or `q_W`. -/
theorem erdos_1003_unconditional_window_cototient_neg
    {A B c₀ c₁ d K s_Z s_W u_Z u_W m : ℕ}
    (h_primes : ∀ p, Nat.Prime p → p < m → p ∣ A * B)
    (h_phi : φ A * c₀ = φ B * c₁) (h_lin : A * c₀ + d = B * c₁)
    (hs_Z : ∀ p, Nat.Prime p → p ∣ s_Z → p ∣ A)
    (hs_W : ∀ p, Nat.Prime p → p ∣ s_W → p ∣ B)
    (hu_Z : s_Z * u_Z = c₀ * K) (hu_W : s_W * u_W = c₁ * K)
    (hu_Z_pos : 0 < u_Z) (hu_W_pos : 0 < u_W)
    (h_K : A * s_Z + 1 = B * s_W + K * d)
    (hq_Z_lt : 1 + u_Z < m * m) (hq_W_lt : 1 + u_W < m * m)
    (hc_Z : Nat.Coprime (1 + u_Z) A) (hc_W : Nat.Coprime (1 + u_W) B) :
    A * (s_Z * (1 + u_Z)) + 1 = B * (s_W * (1 + u_W)) ∧
    φ (A * (s_Z * (1 + u_Z))) = φ (A * (s_Z * (1 + u_Z)) + 1) := by
  set q_Z := 1 + u_Z
  set q_W := 1 + u_W
  set Z := s_Z * q_Z
  set W := s_W * q_W
  have hZ_def : Z = c₀ * K + s_Z := by
    calc s_Z * (1 + u_Z) = s_Z * u_Z + s_Z := by ring
      _ = c₀ * K + s_Z := by rw [hu_Z]
  have hW_def : W = c₁ * K + s_W := by
    calc s_W * (1 + u_W) = s_W * u_W + s_W := by ring
      _ = c₁ * K + s_W := by rw [hu_W]
  have h_add : A * Z + 1 = B * W := by
    have h_aux : (A * Z + 1) + K * d = B * W + K * d := by
      rw [hZ_def, hW_def]
      calc (A * (c₀ * K + s_Z) + 1) + K * d
          = K * (A * c₀ + d) + (A * s_Z + 1) := by ring
        _ = K * (B * c₁) + (B * s_W + K * d) := by rw [h_lin, h_K]
        _ = B * (c₁ * K + s_W) + K * d := by ring
    omega
  have h_cop_AZ_BW : Nat.Coprime (A * Z) (B * W) := by
    rw [← h_add]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (A * Z))
  have hc_Z_B : Nat.Coprime q_Z B := by
    have hdvd1 : q_Z ∣ A * Z := dvd_mul_of_dvd_right (dvd_mul_left q_Z s_Z) A
    have hdvd2 : B ∣ B * W := dvd_mul_right B W
    exact (h_cop_AZ_BW.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2
  have hc_W_A : Nat.Coprime q_W A := by
    have hdvd1 : A ∣ A * Z := dvd_mul_right A Z
    have hdvd2 : q_W ∣ B * W := dvd_mul_of_dvd_right (dvd_mul_left q_W s_W) B
    exact (h_cop_AZ_BW.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2 |>.symm
  have hc_Z_AB : Nat.Coprime q_Z (A * B) := Nat.Coprime.mul_right hc_Z hc_Z_B
  have hc_W_BA : Nat.Coprime q_W (B * A) := Nat.Coprime.mul_right hc_W hc_W_A
  have h_primes_BA : ∀ p, Nat.Prime p → p < m → p ∣ B * A := by
    intro p hp hpm
    rw [mul_comm]
    exact h_primes p hp hpm
  have hΦ_Z : φ (A * Z) = φ A * (c₀ * K) := by
    rcases totient_mul_smooth_rough_of_lt_sq hs_Z h_primes (by omega) hq_Z_lt hc_Z_AB with ⟨_, htotZ⟩
    rw [htotZ, Nat.add_sub_cancel_left, hu_Z]
  have hΦ_W : φ (B * W) = φ B * (c₁ * K) := by
    rcases totient_mul_smooth_rough_of_lt_sq hs_W h_primes_BA (by omega) hq_W_lt hc_W_BA with ⟨_, htotW⟩
    rw [htotW, Nat.add_sub_cancel_left, hu_W]
  exact erdos_1003_universal_cototient_master_neg h_phi h_lin hΦ_Z hΦ_W hZ_def hW_def h_K

/-- Primes-Free One-Sided Eratosthenes-Window Cototient Theorem (`ε = -1` branch, `Δ_W = 0`):
If every prime `< m` divides `A * B`, `φ A * c₀ = φ B * c₁`, `A * c₀ + d = B * c₁`,
`s_Z` is `A`-smooth, `c₁ * K` is `B`-smooth (`Δ_W = 0`), `s_Z * u_Z = c₀ * K`,
`A * s_Z + 1 = K * d`, and `1 < 1 + u_Z < m * m` with `Coprime (1 + u_Z) A`,
then `n₁ = A * (s_Z * (1 + u_Z))` unconditionally satisfies `n₁ + 1 = B * (c₁ * K)` and
`φ n₁ = φ (n₁ + 1)` with ZERO primality hypotheses. -/
theorem erdos_1003_unconditional_one_prime_window_neg
    {A B c₀ c₁ d K s_Z u_Z m : ℕ}
    (h_primes : ∀ p, Nat.Prime p → p < m → p ∣ A * B)
    (h_phi : φ A * c₀ = φ B * c₁) (h_lin : A * c₀ + d = B * c₁)
    (hs_Z : ∀ p, Nat.Prime p → p ∣ s_Z → p ∣ A)
    (hW_smooth : ∀ p, Nat.Prime p → p ∣ c₁ * K → p ∣ B)
    (hu_Z : s_Z * u_Z = c₀ * K) (hu_Z_pos : 0 < u_Z)
    (h_K : A * s_Z + 1 = K * d)
    (hq_Z_lt : 1 + u_Z < m * m) (hc_Z : Nat.Coprime (1 + u_Z) A) :
    A * (s_Z * (1 + u_Z)) + 1 = B * (c₁ * K) ∧
    φ (A * (s_Z * (1 + u_Z))) = φ (A * (s_Z * (1 + u_Z)) + 1) := by
  set q_Z := 1 + u_Z
  set Z := s_Z * q_Z
  set W := c₁ * K
  have hZ_def : Z = c₀ * K + s_Z := by
    calc s_Z * (1 + u_Z) = s_Z * u_Z + s_Z := by ring
      _ = c₀ * K + s_Z := by rw [hu_Z]
  have hW_def : W = c₁ * K + 0 := by omega
  have h_K' : A * s_Z + 1 = B * 0 + K * d := by omega
  have h_add : A * Z + 1 = B * W := by
    have h_aux : (A * Z + 1) + K * d = B * W + K * d := by
      rw [hZ_def]
      calc (A * (c₀ * K + s_Z) + 1) + K * d
          = K * (A * c₀ + d) + (A * s_Z + 1) := by ring
        _ = K * (B * c₁) + K * d := by rw [h_lin, h_K]
        _ = B * (c₁ * K) + K * d := by ring
    omega
  have h_cop_AZ_BW : Nat.Coprime (A * Z) (B * W) := by
    rw [← h_add]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (A * Z))
  have hc_Z_B : Nat.Coprime q_Z B := by
    have hdvd1 : q_Z ∣ A * Z := dvd_mul_of_dvd_right (dvd_mul_left q_Z s_Z) A
    have hdvd2 : B ∣ B * W := dvd_mul_right B W
    exact (h_cop_AZ_BW.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2
  have hc_Z_AB : Nat.Coprime q_Z (A * B) := Nat.Coprime.mul_right hc_Z hc_Z_B
  have hΦ_Z : φ (A * Z) = φ A * (c₀ * K) := by
    rcases totient_mul_smooth_rough_of_lt_sq hs_Z h_primes (by omega) hq_Z_lt hc_Z_AB with ⟨_, htotZ⟩
    rw [htotZ, Nat.add_sub_cancel_left, hu_Z]
  have hΦ_W : φ (B * W) = φ B * (c₁ * K) := totient_mul_eq_mul_of_prime_dvd hW_smooth
  exact erdos_1003_universal_cototient_master_neg h_phi h_lin hΦ_Z hΦ_W hZ_def hW_def h_K'

/-- Primes-Free One-Sided Eratosthenes-Window Cototient Theorem (`ε = +1` branch, `Δ_W = 0`):
If every prime `< m` divides `A * B`, `φ A * c₀ = φ B * c₁`, `A * c₀ + d = B * c₁`,
`s_Z` is `A`-smooth, `c₁ * K` is `B`-smooth (`Δ_W = 0`), `s_Z * u_Z = c₀ * K`,
`A * s_Z = K * d + 1`, and `1 < 1 + u_Z < m * m` with `Coprime (1 + u_Z) A`,
then `n₁ = B * (c₁ * K)` unconditionally satisfies `n₁ + 1 = A * (s_Z * (1 + u_Z))` and
`φ n₁ = φ (n₁ + 1)` with ZERO primality hypotheses. -/
theorem erdos_1003_unconditional_one_prime_window_pos
    {A B c₀ c₁ d K s_Z u_Z m : ℕ}
    (h_primes : ∀ p, Nat.Prime p → p < m → p ∣ A * B)
    (h_phi : φ A * c₀ = φ B * c₁) (h_lin : A * c₀ + d = B * c₁)
    (hs_Z : ∀ p, Nat.Prime p → p ∣ s_Z → p ∣ A)
    (hW_smooth : ∀ p, Nat.Prime p → p ∣ c₁ * K → p ∣ B)
    (hu_Z : s_Z * u_Z = c₀ * K) (hu_Z_pos : 0 < u_Z)
    (h_K : A * s_Z = K * d + 1)
    (hq_Z_lt : 1 + u_Z < m * m) (hc_Z : Nat.Coprime (1 + u_Z) A) :
    B * (c₁ * K) + 1 = A * (s_Z * (1 + u_Z)) ∧
    φ (B * (c₁ * K)) = φ (B * (c₁ * K) + 1) := by
  set q_Z := 1 + u_Z
  set Z := s_Z * q_Z
  set W := c₁ * K
  have hZ_def : Z = c₀ * K + s_Z := by
    calc s_Z * (1 + u_Z) = s_Z * u_Z + s_Z := by ring
      _ = c₀ * K + s_Z := by rw [hu_Z]
  have hW_def : W = c₁ * K + 0 := by omega
  have h_K' : A * s_Z = B * 0 + K * d + 1 := by omega
  have h_add : B * W + 1 = A * Z := by
    rw [hZ_def]
    calc B * (c₁ * K) + 1
        = K * (B * c₁) + 1 := by ring
      _ = K * (A * c₀ + d) + 1 := by rw [← h_lin]
      _ = A * c₀ * K + (K * d + 1) := by ring
      _ = A * c₀ * K + A * s_Z := by rw [← h_K]
      _ = A * (c₀ * K + s_Z) := by ring
  have h_cop_BW_AZ : Nat.Coprime (B * W) (A * Z) := by
    rw [← h_add]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (B * W))
  have hc_Z_B : Nat.Coprime q_Z B := by
    have hdvd1 : B ∣ B * W := dvd_mul_right B W
    have hdvd2 : q_Z ∣ A * Z := dvd_mul_of_dvd_right (dvd_mul_left q_Z s_Z) A
    exact (h_cop_BW_AZ.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2 |>.symm
  have hc_Z_AB : Nat.Coprime q_Z (A * B) := Nat.Coprime.mul_right hc_Z hc_Z_B
  have hΦ_Z : φ (A * Z) = φ A * (c₀ * K) := by
    rcases totient_mul_smooth_rough_of_lt_sq hs_Z h_primes (by omega) hq_Z_lt hc_Z_AB with ⟨_, htotZ⟩
    rw [htotZ, Nat.add_sub_cancel_left, hu_Z]
  have hΦ_W : φ (B * W) = φ B * (c₁ * K) := totient_mul_eq_mul_of_prime_dvd hW_smooth
  exact erdos_1003_universal_cototient_master_pos h_phi h_lin hΦ_Z hΦ_W hZ_def hW_def h_K'

/-- Universal Defect-Transfer Eratosthenes-Window Theorem (`ε = +1` branch):
For any `R₀, R', d₀, d, K, c, u_p, u_q, m : ℕ` such that `2 * φ R₀ = R₀ + d₀`,
`d₀ * u_p + d = R₀`, `K * d = 2 * c + 1`, and `c * u_q = K * φ R₀ * u_p`:
let `p = 1 + u_p` and `q = 1 + u_q`. If every prime `< m` divides `(2 * R₀) * R'`,
`c` is `2`-smooth, `K` is `R₀`-smooth, and `1 < p, q < m^2` with `Coprime p (R₀ * R')` and
`Coprime q (2 * R')`, then `n₁ = 2 * (c * q)` unconditionally satisfies `n₁ + 1 = R₀ * (K * p)`
and `φ n₁ = φ (n₁ + 1)` with ZERO primality hypotheses on `p` or `q`. -/
theorem erdos_1003_defect_transfer_window_pos
    {R₀ R' d₀ d K c u_p u_q m : ℕ}
    (h_primes : ∀ r, Nat.Prime r → r < m → r ∣ (2 * R₀) * R')
    (h_R₀ : 2 * φ R₀ = R₀ + d₀)
    (h_p : d₀ * u_p + d = R₀)
    (h_d : K * d = 2 * c + 1)
    (h_q : c * u_q = K * φ R₀ * u_p)
    (hc_smooth : ∀ r, Nat.Prime r → r ∣ c → r ∣ 2)
    (hK_smooth : ∀ r, Nat.Prime r → r ∣ K → r ∣ R₀)
    (hu_p_pos : 0 < u_p) (hu_q_pos : 0 < u_q)
    (hp_lt : 1 + u_p < m * m) (hq_lt : 1 + u_q < m * m)
    (hc_p : Nat.Coprime (1 + u_p) (R₀ * R'))
    (hc_q : Nat.Coprime (1 + u_q) (2 * R')) :
    2 * (c * (1 + u_q)) + 1 = R₀ * (K * (1 + u_p)) ∧
    φ (2 * (c * (1 + u_q))) = φ (2 * (c * (1 + u_q)) + 1) := by
  set p := 1 + u_p
  set q := 1 + u_q
  have h_add : 2 * (c * q) + 1 = R₀ * (K * p) := by
    calc 2 * (c * (1 + u_q)) + 1
        = 2 * (c * u_q) + (2 * c + 1) := by ring
      _ = 2 * (K * φ R₀ * u_p) + K * d := by rw [h_q, ← h_d]
      _ = K * (2 * φ R₀) * u_p + K * d := by ring
      _ = K * (R₀ + d₀) * u_p + K * d := by rw [h_R₀]
      _ = K * R₀ * u_p + K * (d₀ * u_p + d) := by ring
      _ = K * R₀ * u_p + K * R₀ := by rw [h_p]
      _ = R₀ * (K * (1 + u_p)) := by ring
  have h_cop_consec : Nat.Coprime (2 * (c * q)) (R₀ * (K * p)) := by
    rw [← h_add]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (2 * (c * q)))
  have hc_p_2 : Nat.Coprime p 2 := by
    have hdvd1 : 2 ∣ 2 * (c * q) := dvd_mul_right 2 (c * q)
    have hdvd2 : p ∣ R₀ * (K * p) := dvd_mul_of_dvd_right (dvd_mul_left p K) R₀
    exact (h_cop_consec.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2 |>.symm
  have hc_q_R₀ : Nat.Coprime q R₀ := by
    have hdvd1 : q ∣ 2 * (c * q) := dvd_mul_of_dvd_right (dvd_mul_left q c) 2
    have hdvd2 : R₀ ∣ R₀ * (K * p) := dvd_mul_right R₀ (K * p)
    exact (h_cop_consec.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2
  have hc_p_all : Nat.Coprime p (R₀ * (2 * R')) := by
    rw [← mul_assoc, mul_comm R₀ 2, mul_assoc]
    exact Nat.Coprime.mul_right hc_p_2 hc_p
  have hc_q_all : Nat.Coprime q (2 * (R₀ * R')) := by
    rw [← mul_assoc, mul_right_comm 2 R₀ R']
    exact Nat.Coprime.mul_right hc_q hc_q_R₀
  have h_primes_p : ∀ r, Nat.Prime r → r < m → r ∣ R₀ * (2 * R') := by
    intro r hr hrm
    rw [← mul_assoc, mul_comm R₀ 2]
    exact h_primes r hr hrm
  have h_primes_q : ∀ r, Nat.Prime r → r < m → r ∣ 2 * (R₀ * R') := by
    intro r hr hrm
    rw [← mul_assoc]
    exact h_primes r hr hrm
  rcases totient_mul_smooth_rough_of_lt_sq hK_smooth h_primes_p (by omega) hp_lt hc_p_all
    with ⟨_, htot_p⟩
  rcases totient_mul_smooth_rough_of_lt_sq hc_smooth h_primes_q (by omega) hq_lt hc_q_all
    with ⟨_, htot_q⟩
  refine ⟨h_add, ?_⟩
  rw [h_add, htot_q, htot_p, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have hφ2 : φ 2 = 1 := Nat.totient_prime Nat.prime_two
  rw [hφ2, one_mul, h_q]
  ring

/-- Universal Defect-Transfer Eratosthenes-Window Theorem (`ε = -1` branch):
For any `R₀, R', d₀, d, K, c, u_p, u_q, m : ℕ` such that `2 * φ R₀ = R₀ + d₀`,
`d₀ * u_p + d = R₀`, `K * d + 1 = 2 * c`, and `c * u_q = K * φ R₀ * u_p`:
let `p = 1 + u_p` and `q = 1 + u_q`. If every prime `< m` divides `(2 * R₀) * R'`,
`c` is `2`-smooth, `K` is `R₀`-smooth, and `1 < p, q < m^2` with `Coprime p (R₀ * R')` and
`Coprime q (2 * R')`, then `n₁ = R₀ * (K * p)` unconditionally satisfies `n₁ + 1 = 2 * (c * q)`
and `φ n₁ = φ (n₁ + 1)` with ZERO primality hypotheses on `p` or `q`. -/
theorem erdos_1003_defect_transfer_window_neg
    {R₀ R' d₀ d K c u_p u_q m : ℕ}
    (h_primes : ∀ r, Nat.Prime r → r < m → r ∣ (2 * R₀) * R')
    (h_R₀ : 2 * φ R₀ = R₀ + d₀)
    (h_p : d₀ * u_p + d = R₀)
    (h_d : K * d + 1 = 2 * c)
    (h_q : c * u_q = K * φ R₀ * u_p)
    (hc_smooth : ∀ r, Nat.Prime r → r ∣ c → r ∣ 2)
    (hK_smooth : ∀ r, Nat.Prime r → r ∣ K → r ∣ R₀)
    (hu_p_pos : 0 < u_p) (hu_q_pos : 0 < u_q)
    (hp_lt : 1 + u_p < m * m) (hq_lt : 1 + u_q < m * m)
    (hc_p : Nat.Coprime (1 + u_p) (R₀ * R'))
    (hc_q : Nat.Coprime (1 + u_q) (2 * R')) :
    R₀ * (K * (1 + u_p)) + 1 = 2 * (c * (1 + u_q)) ∧
    φ (R₀ * (K * (1 + u_p))) = φ (R₀ * (K * (1 + u_p)) + 1) := by
  set p := 1 + u_p
  set q := 1 + u_q
  have h_add : R₀ * (K * p) + 1 = 2 * (c * q) := by
    calc R₀ * (K * (1 + u_p)) + 1
        = K * R₀ * u_p + K * R₀ + 1 := by ring
      _ = K * R₀ * u_p + K * (d₀ * u_p + d) + 1 := by rw [← h_p]
      _ = K * (R₀ + d₀) * u_p + (K * d + 1) := by ring
      _ = K * (2 * φ R₀) * u_p + 2 * c := by rw [← h_R₀, h_d]
      _ = 2 * (K * φ R₀ * u_p) + 2 * c := by ring
      _ = 2 * (c * u_q) + 2 * c := by rw [← h_q]
      _ = 2 * (c * (1 + u_q)) := by ring
  have h_cop_consec : Nat.Coprime (R₀ * (K * p)) (2 * (c * q)) := by
    rw [← h_add]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (R₀ * (K * p)))
  have hc_p_2 : Nat.Coprime p 2 := by
    have hdvd1 : p ∣ R₀ * (K * p) := dvd_mul_of_dvd_right (dvd_mul_left p K) R₀
    have hdvd2 : 2 ∣ 2 * (c * q) := dvd_mul_right 2 (c * q)
    exact (h_cop_consec.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2
  have hc_q_R₀ : Nat.Coprime q R₀ := by
    have hdvd1 : R₀ ∣ R₀ * (K * p) := dvd_mul_right R₀ (K * p)
    have hdvd2 : q ∣ 2 * (c * q) := dvd_mul_of_dvd_right (dvd_mul_left q c) 2
    exact (h_cop_consec.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2 |>.symm
  have hc_p_all : Nat.Coprime p (R₀ * (2 * R')) := by
    rw [← mul_assoc, mul_comm R₀ 2, mul_assoc]
    exact Nat.Coprime.mul_right hc_p_2 hc_p
  have hc_q_all : Nat.Coprime q (2 * (R₀ * R')) := by
    rw [← mul_assoc, mul_right_comm 2 R₀ R']
    exact Nat.Coprime.mul_right hc_q hc_q_R₀
  have h_primes_p : ∀ r, Nat.Prime r → r < m → r ∣ R₀ * (2 * R') := by
    intro r hr hrm
    rw [← mul_assoc, mul_comm R₀ 2]
    exact h_primes r hr hrm
  have h_primes_q : ∀ r, Nat.Prime r → r < m → r ∣ 2 * (R₀ * R') := by
    intro r hr hrm
    rw [← mul_assoc]
    exact h_primes r hr hrm
  rcases totient_mul_smooth_rough_of_lt_sq hK_smooth h_primes_p (by omega) hp_lt hc_p_all
    with ⟨_, htot_p⟩
  rcases totient_mul_smooth_rough_of_lt_sq hc_smooth h_primes_q (by omega) hq_lt hc_q_all
    with ⟨_, htot_q⟩
  refine ⟨h_add, ?_⟩
  rw [h_add, htot_p, htot_q, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have hφ2 : φ 2 = 1 := Nat.totient_prime Nat.prime_two
  rw [hφ2, one_mul, h_q]
  ring

/-- Zero-Parameter Pseudo-Base Eratosthenes-Window Theorem (`a₀ = a₁ + r + 1`):
For ANY `a₀, d₀, a₁, d₁ : ℕ` satisfying `φ a₀ * d₀ = φ a₁ * d₁` and `a₀ * d₀ + 1 = a₁ * d₁`
(with ZERO smoothness conditions on `d₀` or `d₁`, so `a₀ * d₀` is not required to be a solution
to `φ n = φ (n + 1)`!):
for `r = a₀ - a₁ - 1 > 0` (`a₀ = a₁ + r + 1`), the shifts `p = 1 + d₀ * r` and `q = 1 + d₁ * r`
satisfy `a₁ * q + 1 = a₀ * p` identically, and if `p, q < m^2` are coprime to `a₀ * R'` and
`a₁ * R'` (where every prime `< m` divides `(a₀ * a₁) * R'`), then `n₁ = a₁ * q` unconditionally
satisfies `n₁ + 1 = a₀ * p` and `φ n₁ = φ (n₁ + 1)` with ZERO primality or smoothness hypotheses. -/
theorem erdos_1003_pseudo_base_window_pos
    {a₀ d₀ a₁ d₁ r R' m : ℕ}
    (h_phi : φ a₀ * d₀ = φ a₁ * d₁)
    (h_lin : a₀ * d₀ + 1 = a₁ * d₁)
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ (a₀ * a₁) * R')
    (hd₀_pos : 0 < d₀) (hd₁_pos : 0 < d₁) (hr_pos : 0 < r)
    (hr : a₀ = a₁ + r + 1)
    (hp_lt : 1 + d₀ * r < m * m) (hq_lt : 1 + d₁ * r < m * m)
    (hc_p : Nat.Coprime (1 + d₀ * r) (a₀ * R'))
    (hc_q : Nat.Coprime (1 + d₁ * r) (a₁ * R')) :
    a₁ * (1 + d₁ * r) + 1 = a₀ * (1 + d₀ * r) ∧
    φ (a₁ * (1 + d₁ * r)) = φ (a₁ * (1 + d₁ * r) + 1) := by
  set p := 1 + d₀ * r
  set q := 1 + d₁ * r
  have h_add : a₁ * q + 1 = a₀ * p := by
    calc a₁ * (1 + d₁ * r) + 1
        = a₁ + (a₁ * d₁) * r + 1 := by ring
      _ = a₁ + (a₀ * d₀ + 1) * r + 1 := by rw [← h_lin]
      _ = (a₁ + r + 1) + (a₀ * d₀) * r := by ring
      _ = a₀ + (a₀ * d₀) * r := by rw [← hr]
      _ = a₀ * (1 + d₀ * r) := by ring
  have h_cop_consec : Nat.Coprime (a₁ * q) (a₀ * p) := by
    rw [← h_add]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (a₁ * q))
  have hc_p_a₁ : Nat.Coprime p a₁ := by
    have hdvd1 : a₁ ∣ a₁ * q := dvd_mul_right a₁ q
    have hdvd2 : p ∣ a₀ * p := dvd_mul_left p a₀
    exact (h_cop_consec.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2 |>.symm
  have hc_q_a₀ : Nat.Coprime q a₀ := by
    have hdvd1 : q ∣ a₁ * q := dvd_mul_left q a₁
    have hdvd2 : a₀ ∣ a₀ * p := dvd_mul_right a₀ p
    exact (h_cop_consec.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2
  have hc_p_all : Nat.Coprime p (a₀ * (a₁ * R')) := by
    rw [← mul_assoc, mul_right_comm a₀ a₁ R']
    exact Nat.Coprime.mul_right hc_p hc_p_a₁
  have hc_q_all : Nat.Coprime q (a₁ * (a₀ * R')) := by
    rw [← mul_assoc, mul_comm a₁ a₀, mul_assoc]
    exact Nat.Coprime.mul_right hc_q_a₀ hc_q
  have hs_one_a₀ : ∀ l, Nat.Prime l → l ∣ 1 → l ∣ a₀ :=
    fun l hl hd => False.elim (Nat.Prime.not_dvd_one hl hd)
  have hs_one_a₁ : ∀ l, Nat.Prime l → l ∣ 1 → l ∣ a₁ :=
    fun l hl hd => False.elim (Nat.Prime.not_dvd_one hl hd)
  have h_primes_p : ∀ l, Nat.Prime l → l < m → l ∣ a₀ * (a₁ * R') := by
    intro l hl hlm
    rw [← mul_assoc]
    exact h_primes l hl hlm
  have h_primes_q : ∀ l, Nat.Prime l → l < m → l ∣ a₁ * (a₀ * R') := by
    intro l hl hlm
    rw [← mul_assoc, mul_comm a₁ a₀]
    exact h_primes l hl hlm
  have hp_gt1 : 1 < p := by
    have : 0 < d₀ * r := Nat.mul_pos hd₀_pos hr_pos
    omega
  have hq_gt1 : 1 < q := by
    have : 0 < d₁ * r := Nat.mul_pos hd₁_pos hr_pos
    omega
  rcases totient_mul_smooth_rough_of_lt_sq hs_one_a₀ h_primes_p hp_gt1 hp_lt hc_p_all
    with ⟨_, htot_p⟩
  rcases totient_mul_smooth_rough_of_lt_sq hs_one_a₁ h_primes_q hq_gt1 hq_lt hc_q_all
    with ⟨_, htot_q⟩
  rw [one_mul, Nat.add_sub_cancel_left] at htot_p htot_q
  refine ⟨h_add, ?_⟩
  rw [h_add, htot_q, htot_p]
  calc φ a₁ * (1 * (d₁ * r)) = (φ a₁ * d₁) * r := by ring
    _ = (φ a₀ * d₀) * r := by rw [← h_phi]
    _ = φ a₀ * (1 * (d₀ * r)) := by ring

/-- Zero-Parameter Pseudo-Base Eratosthenes-Window Theorem (`a₀ + 1 = a₁ + r`):
For ANY `a₀, d₀, a₁, d₁ : ℕ` satisfying `φ a₀ * d₀ = φ a₁ * d₁` and `a₀ * d₀ + 1 = a₁ * d₁`
(with ZERO smoothness conditions on `d₀` or `d₁`, so `a₀ * d₀` is not required to be a solution
to `φ n = φ (n + 1)`!):
for `r = a₀ - a₁ + 1 > 0` (`a₀ + 1 = a₁ + r`), the shifts `p = 1 + d₀ * r` and `q = 1 + d₁ * r`
satisfy `a₀ * p + 1 = a₁ * q` identically, and if `p, q < m^2` are coprime to `a₀ * R'` and
`a₁ * R'` (where every prime `< m` divides `(a₀ * a₁) * R'`), then `n₁ = a₀ * p` unconditionally
satisfies `n₁ + 1 = a₁ * q` and `φ n₁ = φ (n₁ + 1)` with ZERO primality or smoothness hypotheses. -/
theorem erdos_1003_pseudo_base_window_neg
    {a₀ d₀ a₁ d₁ r R' m : ℕ}
    (h_phi : φ a₀ * d₀ = φ a₁ * d₁)
    (h_lin : a₀ * d₀ + 1 = a₁ * d₁)
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ (a₀ * a₁) * R')
    (hd₀_pos : 0 < d₀) (hd₁_pos : 0 < d₁) (hr_pos : 0 < r)
    (hr : a₀ + 1 = a₁ + r)
    (hp_lt : 1 + d₀ * r < m * m) (hq_lt : 1 + d₁ * r < m * m)
    (hc_p : Nat.Coprime (1 + d₀ * r) (a₀ * R'))
    (hc_q : Nat.Coprime (1 + d₁ * r) (a₁ * R')) :
    a₀ * (1 + d₀ * r) + 1 = a₁ * (1 + d₁ * r) ∧
    φ (a₀ * (1 + d₀ * r)) = φ (a₀ * (1 + d₀ * r) + 1) := by
  set p := 1 + d₀ * r
  set q := 1 + d₁ * r
  have h_add : a₀ * p + 1 = a₁ * q := by
    calc a₀ * (1 + d₀ * r) + 1
        = (a₀ + 1) + (a₀ * d₀) * r := by ring
      _ = (a₁ + r) + (a₀ * d₀) * r := by rw [hr]
      _ = a₁ + (a₀ * d₀ + 1) * r := by ring
      _ = a₁ + (a₁ * d₁) * r := by rw [h_lin]
      _ = a₁ * (1 + d₁ * r) := by ring
  have h_cop_consec : Nat.Coprime (a₀ * p) (a₁ * q) := by
    rw [← h_add]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (a₀ * p))
  have hc_p_a₁ : Nat.Coprime p a₁ := by
    have hdvd1 : p ∣ a₀ * p := dvd_mul_left p a₀
    have hdvd2 : a₁ ∣ a₁ * q := dvd_mul_right a₁ q
    exact (h_cop_consec.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2
  have hc_q_a₀ : Nat.Coprime q a₀ := by
    have hdvd1 : a₀ ∣ a₀ * p := dvd_mul_right a₀ p
    have hdvd2 : q ∣ a₁ * q := dvd_mul_left q a₁
    exact (h_cop_consec.coprime_dvd_left hdvd1).coprime_dvd_right hdvd2 |>.symm
  have hc_p_all : Nat.Coprime p (a₀ * (a₁ * R')) := by
    rw [← mul_assoc, mul_right_comm a₀ a₁ R']
    exact Nat.Coprime.mul_right hc_p hc_p_a₁
  have hc_q_all : Nat.Coprime q (a₁ * (a₀ * R')) := by
    rw [← mul_assoc, mul_comm a₁ a₀, mul_assoc]
    exact Nat.Coprime.mul_right hc_q_a₀ hc_q
  have hs_one_a₀ : ∀ l, Nat.Prime l → l ∣ 1 → l ∣ a₀ :=
    fun l hl hd => False.elim (Nat.Prime.not_dvd_one hl hd)
  have hs_one_a₁ : ∀ l, Nat.Prime l → l ∣ 1 → l ∣ a₁ :=
    fun l hl hd => False.elim (Nat.Prime.not_dvd_one hl hd)
  have h_primes_p : ∀ l, Nat.Prime l → l < m → l ∣ a₀ * (a₁ * R') := by
    intro l hl hlm
    rw [← mul_assoc]
    exact h_primes l hl hlm
  have h_primes_q : ∀ l, Nat.Prime l → l < m → l ∣ a₁ * (a₀ * R') := by
    intro l hl hlm
    rw [← mul_assoc, mul_comm a₁ a₀]
    exact h_primes l hl hlm
  have hp_gt1 : 1 < p := by
    have : 0 < d₀ * r := Nat.mul_pos hd₀_pos hr_pos
    omega
  have hq_gt1 : 1 < q := by
    have : 0 < d₁ * r := Nat.mul_pos hd₁_pos hr_pos
    omega
  rcases totient_mul_smooth_rough_of_lt_sq hs_one_a₀ h_primes_p hp_gt1 hp_lt hc_p_all
    with ⟨_, htot_p⟩
  rcases totient_mul_smooth_rough_of_lt_sq hs_one_a₁ h_primes_q hq_gt1 hq_lt hc_q_all
    with ⟨_, htot_q⟩
  rw [one_mul, Nat.add_sub_cancel_left] at htot_p htot_q
  refine ⟨h_add, ?_⟩
  rw [h_add, htot_p, htot_q]
  calc φ a₀ * (1 * (d₀ * r)) = (φ a₀ * d₀) * r := by ring
    _ = (φ a₁ * d₁) * r := by rw [h_phi]
    _ = φ a₁ * (1 * (d₁ * r)) := by ring

/-- Stage-1 Pseudo-Base Generator in the Eratosthenes Window (`ε = +1` branch):
Given `φ A * c₀ = φ B * c₁` and `A * c₀ + d = B * c₁`, suppose `s₀` is `A`-smooth, `s₁` is `B`-smooth,
`s₀ * d₀ * u₀ = c₀ * K₀`, `s₁ * d₁ = c₁ * K₀`, and `A * (s₀ * d₀) = K₀ * d + 1` (with ZERO
smoothness condition on `d₀`, `d₁`, or `K₀`!). If every prime `< m` divides `(A * B) * R'` and
`1 < 1 + u₀ < m * m` is coprime to `(A * B) * R'`, then `a₀ = A * (s₀ * (1 + u₀))` and `a₁ = B * s₁`
form a unit-determinant pseudo-base:
`a₁ * d₁ + 1 = a₀ * d₀` and `φ a₀ * d₀ = φ a₁ * d₁`. -/
theorem erdos_1003_pseudo_base_of_one_prime_window_pos
    {A B R' c₀ c₁ d s₀ d₀ u₀ s₁ d₁ K₀ m : ℕ}
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ (A * B) * R')
    (h_phi : φ A * c₀ = φ B * c₁) (h_lin : A * c₀ + d = B * c₁)
    (hs₀ : ∀ l, Nat.Prime l → l ∣ s₀ → l ∣ A)
    (hs₁ : ∀ l, Nat.Prime l → l ∣ s₁ → l ∣ B)
    (hu₀ : s₀ * d₀ * u₀ = c₀ * K₀) (hd₁ : s₁ * d₁ = c₁ * K₀)
    (hu₀_pos : 0 < u₀) (h_K₀ : A * (s₀ * d₀) = K₀ * d + 1)
    (hp₀_lt : 1 + u₀ < m * m) (hc_p₀ : Nat.Coprime (1 + u₀) ((A * B) * R')) :
    (B * s₁) * d₁ + 1 = (A * (s₀ * (1 + u₀))) * d₀ ∧
    φ (A * (s₀ * (1 + u₀))) * d₀ = φ (B * s₁) * d₁ := by
  have h_add : (B * s₁) * d₁ + 1 = (A * (s₀ * (1 + u₀))) * d₀ := by
    calc (B * s₁) * d₁ + 1
        = B * (s₁ * d₁) + 1 := by ring
      _ = B * (c₁ * K₀) + 1 := by rw [hd₁]
      _ = K₀ * (B * c₁) + 1 := by ring
      _ = K₀ * (A * c₀ + d) + 1 := by rw [← h_lin]
      _ = A * (c₀ * K₀) + (K₀ * d + 1) := by ring
      _ = A * (s₀ * d₀ * u₀) + A * (s₀ * d₀) := by rw [← hu₀, ← h_K₀]
      _ = (A * (s₀ * (1 + u₀))) * d₀ := by ring
  have h_primes' : ∀ l, Nat.Prime l → l < m → l ∣ A * (B * R') := by
    intro l hl hlm
    rw [← mul_assoc]
    exact h_primes l hl hlm
  have hc_p₀' : Nat.Coprime (1 + u₀) (A * (B * R')) := by
    rw [← mul_assoc]
    exact hc_p₀
  rcases totient_mul_smooth_rough_of_lt_sq hs₀ h_primes' (by omega) hp₀_lt hc_p₀' with ⟨_, htot₀⟩
  refine ⟨h_add, ?_⟩
  calc φ (A * (s₀ * (1 + u₀))) * d₀
      = φ A * (s₀ * u₀) * d₀ := by rw [htot₀, Nat.add_sub_cancel_left]
    _ = φ A * (s₀ * d₀ * u₀) := by ring
    _ = φ A * (c₀ * K₀) := by rw [hu₀]
    _ = (φ A * c₀) * K₀ := by ring
    _ = (φ B * c₁) * K₀ := by rw [h_phi]
    _ = φ B * (c₁ * K₀) := by ring
    _ = φ B * (s₁ * d₁) := by rw [← hd₁]
    _ = (φ B * s₁) * d₁ := by ring
    _ = φ (B * s₁) * d₁ := by rw [← totient_mul_eq_mul_of_prime_dvd hs₁]

/-- Stage-1 Pseudo-Base Generator in the Eratosthenes Window (`ε = -1` branch):
Given `φ A * c₀ = φ B * c₁` and `A * c₀ + d = B * c₁`, suppose `s₀` is `A`-smooth, `s₁` is `B`-smooth,
`s₀ * d₀ * u₀ = c₀ * K₀`, `s₁ * d₁ = c₁ * K₀`, and `A * (s₀ * d₀) + 1 = K₀ * d` (with ZERO
smoothness condition on `d₀`, `d₁`, or `K₀`!). If every prime `< m` divides `(A * B) * R'` and
`1 < 1 + u₀ < m * m` is coprime to `(A * B) * R'`, then `a₀ = A * (s₀ * (1 + u₀))` and `a₁ = B * s₁`
form a unit-determinant pseudo-base:
`a₀ * d₀ + 1 = a₁ * d₁` and `φ a₀ * d₀ = φ a₁ * d₁`. -/
theorem erdos_1003_pseudo_base_of_one_prime_window_neg
    {A B R' c₀ c₁ d s₀ d₀ u₀ s₁ d₁ K₀ m : ℕ}
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ (A * B) * R')
    (h_phi : φ A * c₀ = φ B * c₁) (h_lin : A * c₀ + d = B * c₁)
    (hs₀ : ∀ l, Nat.Prime l → l ∣ s₀ → l ∣ A)
    (hs₁ : ∀ l, Nat.Prime l → l ∣ s₁ → l ∣ B)
    (hu₀ : s₀ * d₀ * u₀ = c₀ * K₀) (hd₁ : s₁ * d₁ = c₁ * K₀)
    (hu₀_pos : 0 < u₀) (h_K₀ : A * (s₀ * d₀) + 1 = K₀ * d)
    (hp₀_lt : 1 + u₀ < m * m) (hc_p₀ : Nat.Coprime (1 + u₀) ((A * B) * R')) :
    (A * (s₀ * (1 + u₀))) * d₀ + 1 = (B * s₁) * d₁ ∧
    φ (A * (s₀ * (1 + u₀))) * d₀ = φ (B * s₁) * d₁ := by
  have h_add : (A * (s₀ * (1 + u₀))) * d₀ + 1 = (B * s₁) * d₁ := by
    have h_aux : ((A * (s₀ * (1 + u₀))) * d₀ + 1) + K₀ * d = (B * s₁) * d₁ + K₀ * d := by
      calc ((A * (s₀ * (1 + u₀))) * d₀ + 1) + K₀ * d
          = A * (s₀ * d₀ * u₀) + (A * (s₀ * d₀) + 1) + K₀ * d := by ring
        _ = A * (c₀ * K₀) + K₀ * d + K₀ * d := by rw [hu₀, h_K₀]
        _ = K₀ * (A * c₀ + d) + K₀ * d := by ring
        _ = K₀ * (B * c₁) + K₀ * d := by rw [h_lin]
        _ = B * (c₁ * K₀) + K₀ * d := by ring
        _ = B * (s₁ * d₁) + K₀ * d := by rw [← hd₁]
        _ = (B * s₁) * d₁ + K₀ * d := by ring
    omega
  have h_primes' : ∀ l, Nat.Prime l → l < m → l ∣ A * (B * R') := by
    intro l hl hlm
    rw [← mul_assoc]
    exact h_primes l hl hlm
  have hc_p₀' : Nat.Coprime (1 + u₀) (A * (B * R')) := by
    rw [← mul_assoc]
    exact hc_p₀
  rcases totient_mul_smooth_rough_of_lt_sq hs₀ h_primes' (by omega) hp₀_lt hc_p₀' with ⟨_, htot₀⟩
  refine ⟨h_add, ?_⟩
  calc φ (A * (s₀ * (1 + u₀))) * d₀
      = φ A * (s₀ * u₀) * d₀ := by rw [htot₀, Nat.add_sub_cancel_left]
    _ = φ A * (s₀ * d₀ * u₀) := by ring
    _ = φ A * (c₀ * K₀) := by rw [hu₀]
    _ = (φ A * c₀) * K₀ := by ring
    _ = (φ B * c₁) * K₀ := by rw [h_phi]
    _ = φ B * (c₁ * K₀) := by ring
    _ = φ B * (s₁ * d₁) := by rw [← hd₁]
    _ = (φ B * s₁) * d₁ := by ring
    _ = φ (B * s₁) * d₁ := by rw [← totient_mul_eq_mul_of_prime_dvd hs₁]

/-- Two-Stage Pseudo-Base Eratosthenes-Window Cascade (`a₁ * q + 1 = a₀ * p`):
Composes `erdos_1003_pseudo_base_of_one_prime_window_neg` (Stage 1: adjoining `p₀ = 1 + u₀` to `A * s₀`
to form a unit-determinant pseudo-base `a₀ = A * (s₀ * p₀), a₁ = B * s₁` with `a₀ * d₀ + 1 = a₁ * d₁`)
with `erdos_1003_pseudo_base_window_pos` (Stage 2: adjoining `p = 1 + d₀ * r` and `q = 1 + d₁ * r`
for `r = a₀ - a₁ - 1`) to produce a true `(1, 2)`-prime solution `n₁ = (B * s₁) * q`,
`n₁ + 1 = (A * (s₀ * p₀)) * p` with ZERO primality hypotheses and ZERO smoothness conditions on
`d₀, d₁, K₀`. -/
theorem erdos_1003_pseudo_base_cascade_pos
    {A B R' c₀ c₁ d s₀ d₀ u₀ s₁ d₁ K₀ r m : ℕ}
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ (A * B) * R')
    (h_phi : φ A * c₀ = φ B * c₁) (h_lin : A * c₀ + d = B * c₁)
    (hs₀ : ∀ l, Nat.Prime l → l ∣ s₀ → l ∣ A)
    (hs₁ : ∀ l, Nat.Prime l → l ∣ s₁ → l ∣ B)
    (hu₀ : s₀ * d₀ * u₀ = c₀ * K₀) (hd₁ : s₁ * d₁ = c₁ * K₀)
    (hd₀_pos : 0 < d₀) (hd₁_pos : 0 < d₁) (hu₀_pos : 0 < u₀) (hr_pos : 0 < r)
    (h_K₀ : A * (s₀ * d₀) + 1 = K₀ * d)
    (hr : A * (s₀ * (1 + u₀)) = B * s₁ + r + 1)
    (hp₀_lt : 1 + u₀ < m * m)
    (hp_lt : 1 + d₀ * r < m * m) (hq_lt : 1 + d₁ * r < m * m)
    (hc_p₀ : Nat.Coprime (1 + u₀) ((A * B) * R'))
    (hc_p : Nat.Coprime (1 + d₀ * r) ((A * (s₀ * (1 + u₀))) * R'))
    (hc_q : Nat.Coprime (1 + d₁ * r) ((B * s₁) * R')) :
    (B * s₁) * (1 + d₁ * r) + 1 = (A * (s₀ * (1 + u₀))) * (1 + d₀ * r) ∧
    φ ((B * s₁) * (1 + d₁ * r)) = φ ((B * s₁) * (1 + d₁ * r) + 1) := by
  rcases erdos_1003_pseudo_base_of_one_prime_window_neg h_primes h_phi h_lin hs₀ hs₁
    hu₀ hd₁ hu₀_pos h_K₀ hp₀_lt hc_p₀ with ⟨h_lin_pb, h_phi_pb⟩
  have h_primes_pb : ∀ l, Nat.Prime l → l < m →
      l ∣ ((A * (s₀ * (1 + u₀))) * (B * s₁)) * R' := by
    intro l hl hlm
    have hdvd : (A * B) * R' ∣ ((A * (s₀ * (1 + u₀))) * (B * s₁)) * R' := by
      refine mul_dvd_mul_right ?_ R'
      exact mul_dvd_mul (dvd_mul_right A (s₀ * (1 + u₀))) (dvd_mul_right B s₁)
    exact dvd_trans (h_primes l hl hlm) hdvd
  exact erdos_1003_pseudo_base_window_pos h_phi_pb h_lin_pb h_primes_pb
    hd₀_pos hd₁_pos hr_pos hr hp_lt hq_lt hc_p hc_q

/-- Two-Stage Pseudo-Base Eratosthenes-Window Cascade (`a₀ * p + 1 = a₁ * q`):
Composes `erdos_1003_pseudo_base_of_one_prime_window_neg` (Stage 1) with
`erdos_1003_pseudo_base_window_neg` (Stage 2: `r = a₀ - a₁ + 1`) to produce a true `(1, 2)`-prime
solution `n₁ = (A * (s₀ * p₀)) * p`, `n₁ + 1 = (B * s₁) * q` with ZERO primality hypotheses and
ZERO smoothness conditions on `d₀, d₁, K₀`. -/
theorem erdos_1003_pseudo_base_cascade_neg
    {A B R' c₀ c₁ d s₀ d₀ u₀ s₁ d₁ K₀ r m : ℕ}
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ (A * B) * R')
    (h_phi : φ A * c₀ = φ B * c₁) (h_lin : A * c₀ + d = B * c₁)
    (hs₀ : ∀ l, Nat.Prime l → l ∣ s₀ → l ∣ A)
    (hs₁ : ∀ l, Nat.Prime l → l ∣ s₁ → l ∣ B)
    (hu₀ : s₀ * d₀ * u₀ = c₀ * K₀) (hd₁ : s₁ * d₁ = c₁ * K₀)
    (hd₀_pos : 0 < d₀) (hd₁_pos : 0 < d₁) (hu₀_pos : 0 < u₀) (hr_pos : 0 < r)
    (h_K₀ : A * (s₀ * d₀) + 1 = K₀ * d)
    (hr : A * (s₀ * (1 + u₀)) + 1 = B * s₁ + r)
    (hp₀_lt : 1 + u₀ < m * m)
    (hp_lt : 1 + d₀ * r < m * m) (hq_lt : 1 + d₁ * r < m * m)
    (hc_p₀ : Nat.Coprime (1 + u₀) ((A * B) * R'))
    (hc_p : Nat.Coprime (1 + d₀ * r) ((A * (s₀ * (1 + u₀))) * R'))
    (hc_q : Nat.Coprime (1 + d₁ * r) ((B * s₁) * R')) :
    (A * (s₀ * (1 + u₀))) * (1 + d₀ * r) + 1 = (B * s₁) * (1 + d₁ * r) ∧
    φ ((A * (s₀ * (1 + u₀))) * (1 + d₀ * r)) =
      φ ((A * (s₀ * (1 + u₀))) * (1 + d₀ * r) + 1) := by
  rcases erdos_1003_pseudo_base_of_one_prime_window_neg h_primes h_phi h_lin hs₀ hs₁
    hu₀ hd₁ hu₀_pos h_K₀ hp₀_lt hc_p₀ with ⟨h_lin_pb, h_phi_pb⟩
  have h_primes_pb : ∀ l, Nat.Prime l → l < m →
      l ∣ ((A * (s₀ * (1 + u₀))) * (B * s₁)) * R' := by
    intro l hl hlm
    have hdvd : (A * B) * R' ∣ ((A * (s₀ * (1 + u₀))) * (B * s₁)) * R' := by
      refine mul_dvd_mul_right ?_ R'
      exact mul_dvd_mul (dvd_mul_right A (s₀ * (1 + u₀))) (dvd_mul_right B s₁)
    exact dvd_trans (h_primes l hl hlm) hdvd
  exact erdos_1003_pseudo_base_window_neg h_phi_pb h_lin_pb h_primes_pb
    hd₀_pos hd₁_pos hr_pos hr hp_lt hq_lt hc_p hc_q

/-- Zero-Parameter Smooth-Quotient Eratosthenes-Window Theorem (`a₀ = a₁ + r + 1`):
Given any solution `φ n₀ = φ (n₀ + 1)` decomposed as `n₀ = a₀ * d₀` and `n₀ + 1 = a₁ * d₁`
where every prime factor of `d₀` divides `a₀` and every prime factor of `d₁` divides `a₁`:
for `r = a₀ - a₁ - 1 > 0` (`a₀ = a₁ + r + 1`), the shifts `p = 1 + d₀ * r` and `q = 1 + d₁ * r`
satisfy `a₁ * q + 1 = a₀ * p` identically (with `p, q < n₀` whenever `d₀ < d₁ ≤ 2 * d₀`), and if
`p, q < m^2` are coprime to `a₀ * R'` and `a₁ * R'` (where every prime `< m` divides `(a₀ * a₁) * R'`),
then `n₁ = a₁ * q` unconditionally satisfies `n₁ + 1 = a₀ * p` and `φ n₁ = φ (n₁ + 1)` with ZERO
primality hypotheses. -/
theorem erdos_1003_smooth_quotient_window_pos
    {n₀ a₀ d₀ a₁ d₁ r R' m : ℕ}
    (hsol : φ n₀ = φ (n₀ + 1))
    (ha₀ : a₀ * d₀ = n₀) (ha₁ : a₁ * d₁ = n₀ + 1)
    (hd₀ : ∀ l, Nat.Prime l → l ∣ d₀ → l ∣ a₀)
    (hd₁ : ∀ l, Nat.Prime l → l ∣ d₁ → l ∣ a₁)
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ (a₀ * a₁) * R')
    (hd₀_pos : 0 < d₀) (hd₁_pos : 0 < d₁) (hr_pos : 0 < r)
    (hr : a₀ = a₁ + r + 1)
    (hp_lt : 1 + d₀ * r < m * m) (hq_lt : 1 + d₁ * r < m * m)
    (hc_p : Nat.Coprime (1 + d₀ * r) (a₀ * R'))
    (hc_q : Nat.Coprime (1 + d₁ * r) (a₁ * R')) :
    a₁ * (1 + d₁ * r) + 1 = a₀ * (1 + d₀ * r) ∧
    φ (a₁ * (1 + d₁ * r)) = φ (a₁ * (1 + d₁ * r) + 1) := by
  have h_phi : φ a₀ * d₀ = φ a₁ * d₁ := by
    rw [← totient_mul_eq_mul_of_prime_dvd hd₀, ha₀, hsol, ← ha₁,
        totient_mul_eq_mul_of_prime_dvd hd₁]
  have h_lin : a₀ * d₀ + 1 = a₁ * d₁ := by omega
  exact erdos_1003_pseudo_base_window_pos h_phi h_lin h_primes hd₀_pos hd₁_pos hr_pos hr
    hp_lt hq_lt hc_p hc_q

/-- Zero-Parameter Smooth-Quotient Eratosthenes-Window Theorem (`a₀ + 1 = a₁ + r`):
Given any solution `φ n₀ = φ (n₀ + 1)` decomposed as `n₀ = a₀ * d₀` and `n₀ + 1 = a₁ * d₁`
where every prime factor of `d₀` divides `a₀` and every prime factor of `d₁` divides `a₁`:
for `r = a₀ - a₁ + 1 > 0` (`a₀ + 1 = a₁ + r`), the shifts `p = 1 + d₀ * r` and `q = 1 + d₁ * r`
satisfy `a₀ * p + 1 = a₁ * q` identically, and if `p, q < m^2` are coprime to `a₀ * R'` and
`a₁ * R'` (where every prime `< m` divides `(a₀ * a₁) * R'`), then `n₁ = a₀ * p` unconditionally
satisfies `n₁ + 1 = a₁ * q` and `φ n₁ = φ (n₁ + 1)` with ZERO primality hypotheses. -/
theorem erdos_1003_smooth_quotient_window_neg
    {n₀ a₀ d₀ a₁ d₁ r R' m : ℕ}
    (hsol : φ n₀ = φ (n₀ + 1))
    (ha₀ : a₀ * d₀ = n₀) (ha₁ : a₁ * d₁ = n₀ + 1)
    (hd₀ : ∀ l, Nat.Prime l → l ∣ d₀ → l ∣ a₀)
    (hd₁ : ∀ l, Nat.Prime l → l ∣ d₁ → l ∣ a₁)
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ (a₀ * a₁) * R')
    (hd₀_pos : 0 < d₀) (hd₁_pos : 0 < d₁) (hr_pos : 0 < r)
    (hr : a₀ + 1 = a₁ + r)
    (hp_lt : 1 + d₀ * r < m * m) (hq_lt : 1 + d₁ * r < m * m)
    (hc_p : Nat.Coprime (1 + d₀ * r) (a₀ * R'))
    (hc_q : Nat.Coprime (1 + d₁ * r) (a₁ * R')) :
    a₀ * (1 + d₀ * r) + 1 = a₁ * (1 + d₁ * r) ∧
    φ (a₀ * (1 + d₀ * r)) = φ (a₀ * (1 + d₀ * r) + 1) := by
  have h_phi : φ a₀ * d₀ = φ a₁ * d₁ := by
    rw [← totient_mul_eq_mul_of_prime_dvd hd₀, ha₀, hsol, ← ha₁,
        totient_mul_eq_mul_of_prime_dvd hd₁]
  have h_lin : a₀ * d₀ + 1 = a₁ * d₁ := by omega
  exact erdos_1003_pseudo_base_window_neg h_phi h_lin h_primes hd₀_pos hd₁_pos hr_pos hr
    hp_lt hq_lt hc_p hc_q

/-- Sub-Linear Cunningham Eratosthenes-Window Step (`p = (n₀ - 1)/2 < n₀`, `q = n₀ - 2 < n₀`):
For any solution `φ n₀ = φ (n₀ + 1)` with `n₀ + 1 = a₁ * 2` (`2 ∣ a₁`, i.e., `n₀ ≡ 3 (mod 4)`)
and `n₀ = a₁ + r + 1` (`r = (n₀ - 3)/2 > 0`), both candidate primes `p = 1 + r = (n₀ - 1)/2`
and `q = 1 + 2 * r = n₀ - 2 = 2 * p - 1` are strictly less than `n₀`, and if `1 + 2 * r < m * m`
(so `m ≈ √n₀` suffices!) with `Coprime (1 + r) (n₀ * R')` and `Coprime (1 + 2 * r) (a₁ * R')`,
then `n₁ = a₁ * (1 + 2 * r)` unconditionally satisfies `n₁ + 1 = n₀ * (1 + r)` and
`φ n₁ = φ (n₁ + 1)` with ZERO primality hypotheses. -/
theorem erdos_1003_sublinear_cunningham_window
    {n₀ a₁ r R' m : ℕ}
    (hsol : φ n₀ = φ (n₀ + 1))
    (ha₁ : a₁ * 2 = n₀ + 1) (h2_a₁ : 2 ∣ a₁)
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ (n₀ * a₁) * R')
    (hr_pos : 0 < r) (hr : n₀ = a₁ + r + 1)
    (hq_lt : 1 + 2 * r < m * m)
    (hc_p : Nat.Coprime (1 + r) (n₀ * R'))
    (hc_q : Nat.Coprime (1 + 2 * r) (a₁ * R')) :
    a₁ * (1 + 2 * r) + 1 = n₀ * (1 + r) ∧
    φ (a₁ * (1 + 2 * r)) = φ (a₁ * (1 + 2 * r) + 1) := by
  have hd₀ : ∀ l, Nat.Prime l → l ∣ 1 → l ∣ n₀ :=
    fun l hl hd => False.elim (Nat.Prime.not_dvd_one hl hd)
  have hd₁ : ∀ l, Nat.Prime l → l ∣ 2 → l ∣ a₁ :=
    fun _ _ hd => dvd_trans hd h2_a₁
  have h := erdos_1003_smooth_quotient_window_pos hsol (mul_one n₀) ha₁ hd₀ hd₁ h_primes
    Nat.one_pos Nat.two_pos hr_pos hr (by omega) hq_lt (by simpa using hc_p) hc_q
  simpa using h

/-- Square-Part Divisor Eratosthenes-Window Theorem:
Given any solution `φ n₀ = φ (n₀ + 1)` decomposed as `n₀ = a₀ * c₀'` where every prime factor
of `c₀'` divides `a₀`, let `a₀ = r + 1` (`r = a₀ - 1 > 0`). Then the shifts
`p₀ = 1 + c₀' * r = n₀ + 1 - c₀' ≤ n₀` and `p₁ = 1 + n₀ * r = 1 + n₀ * (a₀ - 1)` satisfy
`(a₀ * n₀) * p₀ + 1 = (n₀ + 1) * p₁` identically, and if `p₀, p₁ < m^2` are coprime to `a₀`
and `n₀ + 1` (where every prime `< m` divides `a₀ * (n₀ + 1)`), then `n₁ = (a₀ * n₀) * p₀`
unconditionally satisfies `n₁ + 1 = (n₀ + 1) * p₁` and `φ n₁ = φ (n₁ + 1)` with ZERO primality
hypotheses. -/
theorem erdos_1003_square_part_divisor_window
    {n₀ a₀ c₀' r m : ℕ}
    (hsol : φ n₀ = φ (n₀ + 1))
    (ha₀ : a₀ * c₀' = n₀)
    (hc₀' : ∀ l, Nat.Prime l → l ∣ c₀' → l ∣ a₀)
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ a₀ * (n₀ + 1))
    (hc₀'_pos : 0 < c₀') (hr_pos : 0 < r)
    (hr : a₀ = r + 1)
    (hp₀_lt : 1 + c₀' * r < m * m) (hp₁_lt : 1 + n₀ * r < m * m)
    (hc_p₀ : Nat.Coprime (1 + c₀' * r) a₀)
    (hc_p₁ : Nat.Coprime (1 + n₀ * r) (n₀ + 1)) :
    a₀ * (n₀ * (1 + c₀' * r)) + 1 = (n₀ + 1) * (1 + n₀ * r) ∧
    φ (a₀ * (n₀ * (1 + c₀' * r))) = φ (a₀ * (n₀ * (1 + c₀' * r)) + 1) := by
  have h_phi : φ a₀ * c₀' = φ (n₀ + 1) * 1 := by
    rw [← totient_mul_eq_mul_of_prime_dvd hc₀', ha₀, hsol, mul_one]
  have h_lin : a₀ * c₀' + 1 = (n₀ + 1) * 1 := by omega
  have hs_Z : ∀ l, Nat.Prime l → l ∣ n₀ → l ∣ a₀ := by
    intro l hl hdvd
    rw [← ha₀] at hdvd
    rcases hl.dvd_mul.mp hdvd with h1 | h2
    · exact h1
    · exact hc₀' l hl h2
  have hs_W : ∀ l, Nat.Prime l → l ∣ 1 → l ∣ n₀ + 1 :=
    fun l hl hd => False.elim (Nat.Prime.not_dvd_one hl hd)
  have hu_Z : n₀ * (c₀' * r) = c₀' * (n₀ * r) := by ring
  have hu_W : 1 * (n₀ * r) = 1 * (n₀ * r) := rfl
  have hn₀_pos : 0 < n₀ := by
    rw [← ha₀]
    exact Nat.mul_pos (by omega) hc₀'_pos
  have hu_Z_pos : 0 < c₀' * r := Nat.mul_pos hc₀'_pos hr_pos
  have hu_W_pos : 0 < n₀ * r := Nat.mul_pos hn₀_pos hr_pos
  have h_K : a₀ * n₀ + 1 = (n₀ + 1) * 1 + (n₀ * r) * 1 := by
    calc a₀ * n₀ + 1 = (r + 1) * n₀ + 1 := by rw [hr]
      _ = (n₀ + 1) * 1 + (n₀ * r) * 1 := by ring
  have h := erdos_1003_unconditional_window_cototient_neg h_primes h_phi h_lin hs_Z hs_W
    hu_Z hu_W hu_Z_pos hu_W_pos h_K hp₀_lt hp₁_lt hc_p₀ hc_p₁
  simpa [one_mul] using h

/-- Two-Sided Smooth-Multiplier Eratosthenes-Window Theorem (`ε = +1` branch):
Given any solution `φ n₀ = φ (n₀ + 1)` decomposed as `n₀ = a₀ * c₀` (`rad(c₀) ∣ a₀`) and
`n₀ + 1 = a₁ * c₁` (`rad(c₁) ∣ a₁`), and any `a₀`-smooth `s₀` and `a₁`-smooth `s₁` such that
`a₀ * s₀ = a₁ * s₁ + s₀ * s₁ * r + 1`, the shifts `p₀ = 1 + c₀ * s₁ * r` and `p₁ = 1 + c₁ * s₀ * r`
satisfy `(a₁ * s₁) * p₁ + 1 = (a₀ * s₀) * p₀` identically, and if `p₀, p₁ < m^2` are coprime to
`a₀, a₁` (where every prime `< m` divides `a₀ * a₁`), then `n₁ = a₁ * (s₁ * p₁)` unconditionally
satisfies `n₁ + 1 = a₀ * (s₀ * p₀)` and `φ n₁ = φ (n₁ + 1)` with ZERO primality hypotheses. -/
theorem erdos_1003_smooth_multiplier_window_pos
    {n₀ a₀ c₀ a₁ c₁ s₀ s₁ r m : ℕ}
    (hsol : φ n₀ = φ (n₀ + 1))
    (ha₀ : a₀ * c₀ = n₀) (ha₁ : a₁ * c₁ = n₀ + 1)
    (hc₀ : ∀ l, Nat.Prime l → l ∣ c₀ → l ∣ a₀)
    (hc₁ : ∀ l, Nat.Prime l → l ∣ c₁ → l ∣ a₁)
    (hs₀ : ∀ l, Nat.Prime l → l ∣ s₀ → l ∣ a₀)
    (hs₁ : ∀ l, Nat.Prime l → l ∣ s₁ → l ∣ a₁)
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ a₀ * a₁)
    (hc₀_pos : 0 < c₀) (hc₁_pos : 0 < c₁)
    (hs₀_pos : 0 < s₀) (hs₁_pos : 0 < s₁) (hr_pos : 0 < r)
    (hr : a₀ * s₀ = a₁ * s₁ + s₀ * s₁ * r + 1)
    (hp₀_lt : 1 + c₀ * s₁ * r < m * m) (hp₁_lt : 1 + c₁ * s₀ * r < m * m)
    (hc_p₀ : Nat.Coprime (1 + c₀ * s₁ * r) a₀)
    (hc_p₁ : Nat.Coprime (1 + c₁ * s₀ * r) a₁) :
    a₁ * (s₁ * (1 + c₁ * s₀ * r)) + 1 = a₀ * (s₀ * (1 + c₀ * s₁ * r)) ∧
    φ (a₁ * (s₁ * (1 + c₁ * s₀ * r))) = φ (a₁ * (s₁ * (1 + c₁ * s₀ * r)) + 1) := by
  have h_phi : φ a₀ * c₀ = φ a₁ * c₁ := by
    rw [← totient_mul_eq_mul_of_prime_dvd hc₀, ha₀, hsol, ← ha₁,
        totient_mul_eq_mul_of_prime_dvd hc₁]
  have h_lin : a₀ * c₀ + 1 = a₁ * c₁ := by omega
  have hu_Z : s₀ * (c₀ * s₁ * r) = c₀ * (s₀ * s₁ * r) := by ring
  have hu_W : s₁ * (c₁ * s₀ * r) = c₁ * (s₀ * s₁ * r) := by ring
  have hu_Z_pos : 0 < c₀ * s₁ * r := Nat.mul_pos (Nat.mul_pos hc₀_pos hs₁_pos) hr_pos
  have hu_W_pos : 0 < c₁ * s₀ * r := Nat.mul_pos (Nat.mul_pos hc₁_pos hs₀_pos) hr_pos
  have h_K : a₀ * s₀ = a₁ * s₁ + (s₀ * s₁ * r) * 1 + 1 := by omega
  exact erdos_1003_unconditional_window_cototient_pos h_primes h_phi h_lin hs₀ hs₁
    hu_Z hu_W hu_Z_pos hu_W_pos h_K hp₀_lt hp₁_lt hc_p₀ hc_p₁

/-- Two-Sided Smooth-Multiplier Eratosthenes-Window Theorem (`ε = -1` branch):
Given any solution `φ n₀ = φ (n₀ + 1)` decomposed as `n₀ = a₀ * c₀` (`rad(c₀) ∣ a₀`) and
`n₀ + 1 = a₁ * c₁` (`rad(c₁) ∣ a₁`), and any `a₀`-smooth `s₀` and `a₁`-smooth `s₁` such that
`a₀ * s₀ + 1 = a₁ * s₁ + s₀ * s₁ * r`, the shifts `p₀ = 1 + c₀ * s₁ * r` and `p₁ = 1 + c₁ * s₀ * r`
satisfy `(a₀ * s₀) * p₀ + 1 = (a₁ * s₁) * p₁` identically, and if `p₀, p₁ < m^2` are coprime to
`a₀, a₁` (where every prime `< m` divides `a₀ * a₁`), then `n₁ = a₀ * (s₀ * p₀)` unconditionally
satisfies `n₁ + 1 = a₁ * (s₁ * p₁)` and `φ n₁ = φ (n₁ + 1)` with ZERO primality hypotheses. -/
theorem erdos_1003_smooth_multiplier_window_neg
    {n₀ a₀ c₀ a₁ c₁ s₀ s₁ r m : ℕ}
    (hsol : φ n₀ = φ (n₀ + 1))
    (ha₀ : a₀ * c₀ = n₀) (ha₁ : a₁ * c₁ = n₀ + 1)
    (hc₀ : ∀ l, Nat.Prime l → l ∣ c₀ → l ∣ a₀)
    (hc₁ : ∀ l, Nat.Prime l → l ∣ c₁ → l ∣ a₁)
    (hs₀ : ∀ l, Nat.Prime l → l ∣ s₀ → l ∣ a₀)
    (hs₁ : ∀ l, Nat.Prime l → l ∣ s₁ → l ∣ a₁)
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ a₀ * a₁)
    (hc₀_pos : 0 < c₀) (hc₁_pos : 0 < c₁)
    (hs₀_pos : 0 < s₀) (hs₁_pos : 0 < s₁) (hr_pos : 0 < r)
    (hr : a₀ * s₀ + 1 = a₁ * s₁ + s₀ * s₁ * r)
    (hp₀_lt : 1 + c₀ * s₁ * r < m * m) (hp₁_lt : 1 + c₁ * s₀ * r < m * m)
    (hc_p₀ : Nat.Coprime (1 + c₀ * s₁ * r) a₀)
    (hc_p₁ : Nat.Coprime (1 + c₁ * s₀ * r) a₁) :
    a₀ * (s₀ * (1 + c₀ * s₁ * r)) + 1 = a₁ * (s₁ * (1 + c₁ * s₀ * r)) ∧
    φ (a₀ * (s₀ * (1 + c₀ * s₁ * r))) = φ (a₀ * (s₀ * (1 + c₀ * s₁ * r)) + 1) := by
  have h_phi : φ a₀ * c₀ = φ a₁ * c₁ := by
    rw [← totient_mul_eq_mul_of_prime_dvd hc₀, ha₀, hsol, ← ha₁,
        totient_mul_eq_mul_of_prime_dvd hc₁]
  have h_lin : a₀ * c₀ + 1 = a₁ * c₁ := by omega
  have hu_Z : s₀ * (c₀ * s₁ * r) = c₀ * (s₀ * s₁ * r) := by ring
  have hu_W : s₁ * (c₁ * s₀ * r) = c₁ * (s₀ * s₁ * r) := by ring
  have hu_Z_pos : 0 < c₀ * s₁ * r := Nat.mul_pos (Nat.mul_pos hc₀_pos hs₁_pos) hr_pos
  have hu_W_pos : 0 < c₁ * s₀ * r := Nat.mul_pos (Nat.mul_pos hc₁_pos hs₀_pos) hr_pos
  have h_K : a₀ * s₀ + 1 = a₁ * s₁ + (s₀ * s₁ * r) * 1 := by omega
  exact erdos_1003_unconditional_window_cototient_neg h_primes h_phi h_lin hs₀ hs₁
    hu_Z hu_W hu_Z_pos hu_W_pos h_K hp₀_lt hp₁_lt hc_p₀ hc_p₁

/-- Left Fractional-Shift Eratosthenes-Window Theorem (`n₀ + s₀ * r = a₀ * s₀`):
For any solution `φ n₀ = φ (n₀ + 1)` decomposed as `n₀ = a₀ * c₀` (`rad(c₀) ∣ a₀`) and any
`a₀`-smooth `s₀` with `n₀ + s₀ * r = a₀ * s₀` (whenever `c₀ < s₀ < 2 * c₀`, both
`p₀ = 1 + c₀ * r < n₀` and `p₁ = 1 + s₀ * r < n₀`!), if `p₀, p₁ < m^2` are coprime to `a₀`
and `n₀ + 1`, then `n₁ = a₀ * (s₀ * p₀)` unconditionally satisfies `n₁ + 1 = (n₀ + 1) * p₁`
and `φ n₁ = φ (n₁ + 1)` with ZERO primality hypotheses. -/
theorem erdos_1003_left_fractional_shift_window
    {n₀ a₀ c₀ s₀ r m : ℕ}
    (hsol : φ n₀ = φ (n₀ + 1))
    (ha₀ : a₀ * c₀ = n₀)
    (hc₀ : ∀ l, Nat.Prime l → l ∣ c₀ → l ∣ a₀)
    (hs₀ : ∀ l, Nat.Prime l → l ∣ s₀ → l ∣ a₀)
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ a₀ * (n₀ + 1))
    (hc₀_pos : 0 < c₀) (hs₀_pos : 0 < s₀) (hr_pos : 0 < r)
    (hr : n₀ + s₀ * r = a₀ * s₀)
    (hp₀_lt : 1 + c₀ * r < m * m) (hp₁_lt : 1 + s₀ * r < m * m)
    (hc_p₀ : Nat.Coprime (1 + c₀ * r) a₀)
    (hc_p₁ : Nat.Coprime (1 + s₀ * r) (n₀ + 1)) :
    a₀ * (s₀ * (1 + c₀ * r)) + 1 = (n₀ + 1) * (1 + s₀ * r) ∧
    φ (a₀ * (s₀ * (1 + c₀ * r))) = φ (a₀ * (s₀ * (1 + c₀ * r)) + 1) := by
  have h1 : ∀ l, Nat.Prime l → l ∣ 1 → l ∣ n₀ + 1 :=
    fun l hl hd => False.elim (Nat.Prime.not_dvd_one hl hd)
  have hr' : a₀ * s₀ + 1 = (n₀ + 1) * 1 + s₀ * 1 * r := by linarith
  have h := erdos_1003_smooth_multiplier_window_neg hsol ha₀ (mul_one (n₀ + 1)) hc₀ h1 hs₀ h1
    h_primes hc₀_pos Nat.one_pos hs₀_pos Nat.one_pos hr_pos hr'
    (by simpa using hp₀_lt) (by simpa using hp₁_lt) (by simpa using hc_p₀) (by simpa using hc_p₁)
  simpa using h

/-- Right Fractional-Shift Eratosthenes-Window Theorem (`a₁ * s₁ + s₁ * r = n₀ + 1`):
For any solution `φ n₀ = φ (n₀ + 1)` with `n₀ + 1 = a₁ * c₁` (`rad(c₁) ∣ a₁`) and any
`a₁`-smooth `s₁` with `a₁ * s₁ + s₁ * r = n₀ + 1` (whenever `c₁ < 2 * s₁` and `s₁ < c₁`, both
`p₀ = 1 + s₁ * r < n₀` and `p₁ = 1 + c₁ * r < n₀`!), if `p₀, p₁ < m^2` are coprime to `n₀`
and `a₁`, then `n₁ = n₀ * p₀` unconditionally satisfies `n₁ + 1 = a₁ * (s₁ * p₁)` and
`φ n₁ = φ (n₁ + 1)` with ZERO primality hypotheses. -/
theorem erdos_1003_right_fractional_shift_window
    {n₀ a₁ c₁ s₁ r m : ℕ}
    (hsol : φ n₀ = φ (n₀ + 1))
    (ha₁ : a₁ * c₁ = n₀ + 1)
    (hc₁ : ∀ l, Nat.Prime l → l ∣ c₁ → l ∣ a₁)
    (hs₁ : ∀ l, Nat.Prime l → l ∣ s₁ → l ∣ a₁)
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ n₀ * a₁)
    (hc₁_pos : 0 < c₁) (hs₁_pos : 0 < s₁) (hr_pos : 0 < r)
    (hr : a₁ * s₁ + s₁ * r = n₀ + 1)
    (hp₀_lt : 1 + s₁ * r < m * m) (hp₁_lt : 1 + c₁ * r < m * m)
    (hc_p₀ : Nat.Coprime (1 + s₁ * r) n₀)
    (hc_p₁ : Nat.Coprime (1 + c₁ * r) a₁) :
    n₀ * (1 + s₁ * r) + 1 = a₁ * (s₁ * (1 + c₁ * r)) ∧
    φ (n₀ * (1 + s₁ * r)) = φ (n₀ * (1 + s₁ * r) + 1) := by
  have h1 : ∀ l, Nat.Prime l → l ∣ 1 → l ∣ n₀ :=
    fun l hl hd => False.elim (Nat.Prime.not_dvd_one hl hd)
  have hr' : n₀ * 1 + 1 = a₁ * s₁ + 1 * s₁ * r := by linarith
  have h := erdos_1003_smooth_multiplier_window_neg hsol (mul_one n₀) ha₁ h1 hc₁ h1 hs₁
    h_primes Nat.one_pos hc₁_pos Nat.one_pos hs₁_pos hr_pos hr'
    (by simpa using hp₀_lt) (by simpa using hp₁_lt) (by simpa using hc_p₀) (by simpa using hc_p₁)
  simpa using h

/-- Decoupled Dual-Divisor Eratosthenes-Window Theorem (`ε = -1` branch):
Given any solution `φ n₀ = φ (n₀ + 1)` with two factorizations `n₀ = a₀ * c₀ = q₀ * s₀`
(`rad(c₀) ∣ a₀`) and `n₀ + 1 = a₁ * c₁ = q₁ * s₁` (`rad(c₁) ∣ a₁`), if `q₀ + s₁ * r₀ = a₀`
and `a₁ + s₀ * r₁ = q₁` with `0 < r₀ + r₁`, then `s₀` is automatically `a₀`-smooth, `s₁` is
automatically `a₁`-smooth, and for `r = r₀ + r₁`, the shifts `p₀ = 1 + c₀ * s₁ * r` and
`p₁ = 1 + c₁ * s₀ * r` satisfy `(a₀ * s₀) * p₀ + 1 = (a₁ * s₁) * p₁` identically. If
`p₀, p₁ < m^2` are coprime to `a₀, a₁`, then `n₁ = a₀ * (s₀ * p₀)` unconditionally satisfies
`n₁ + 1 = a₁ * (s₁ * p₁)` and `φ n₁ = φ (n₁ + 1)` with ZERO primality or `sᵢ`-smoothness
hypotheses. -/
theorem erdos_1003_dual_divisor_window_neg
    {n₀ a₀ c₀ q₀ s₀ a₁ c₁ q₁ s₁ r₀ r₁ m : ℕ}
    (hsol : φ n₀ = φ (n₀ + 1))
    (ha₀ : a₀ * c₀ = n₀) (hq₀ : q₀ * s₀ = n₀)
    (ha₁ : a₁ * c₁ = n₀ + 1) (hq₁ : q₁ * s₁ = n₀ + 1)
    (hc₀ : ∀ l, Nat.Prime l → l ∣ c₀ → l ∣ a₀)
    (hc₁ : ∀ l, Nat.Prime l → l ∣ c₁ → l ∣ a₁)
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ a₀ * a₁)
    (hc₀_pos : 0 < c₀) (hc₁_pos : 0 < c₁)
    (hs₀_pos : 0 < s₀) (hs₁_pos : 0 < s₁) (hr_pos : 0 < r₀ + r₁)
    (hr₀ : q₀ + s₁ * r₀ = a₀) (hr₁ : a₁ + s₀ * r₁ = q₁)
    (hp₀_lt : 1 + c₀ * s₁ * (r₀ + r₁) < m * m)
    (hp₁_lt : 1 + c₁ * s₀ * (r₀ + r₁) < m * m)
    (hc_p₀ : Nat.Coprime (1 + c₀ * s₁ * (r₀ + r₁)) a₀)
    (hc_p₁ : Nat.Coprime (1 + c₁ * s₀ * (r₀ + r₁)) a₁) :
    a₀ * (s₀ * (1 + c₀ * s₁ * (r₀ + r₁))) + 1 = a₁ * (s₁ * (1 + c₁ * s₀ * (r₀ + r₁))) ∧
    φ (a₀ * (s₀ * (1 + c₀ * s₁ * (r₀ + r₁)))) = φ (a₀ * (s₀ * (1 + c₀ * s₁ * (r₀ + r₁))) + 1) := by
  have hs₀ : ∀ l, Nat.Prime l → l ∣ s₀ → l ∣ a₀ := by
    intro l hl hdvd
    have hdvd_n₀ : l ∣ a₀ * c₀ := by
      rw [ha₀, ← hq₀]
      exact dvd_mul_of_dvd_right hdvd q₀
    rcases hl.dvd_mul.mp hdvd_n₀ with h1 | h2
    · exact h1
    · exact hc₀ l hl h2
  have hs₁ : ∀ l, Nat.Prime l → l ∣ s₁ → l ∣ a₁ := by
    intro l hl hdvd
    have hdvd_n₁ : l ∣ a₁ * c₁ := by
      rw [ha₁, ← hq₁]
      exact dvd_mul_of_dvd_right hdvd q₁
    rcases hl.dvd_mul.mp hdvd_n₁ with h1 | h2
    · exact h1
    · exact hc₁ l hl h2
  have hr : a₀ * s₀ + 1 = a₁ * s₁ + s₀ * s₁ * (r₀ + r₁) := by
    calc a₀ * s₀ + 1 = (q₀ + s₁ * r₀) * s₀ + 1 := by rw [← hr₀]
      _ = (q₀ * s₀ + 1) + s₀ * s₁ * r₀ := by ring
      _ = q₁ * s₁ + s₀ * s₁ * r₀ := by rw [hq₀, ← hq₁]
      _ = (a₁ + s₀ * r₁) * s₁ + s₀ * s₁ * r₀ := by rw [← hr₁]
      _ = a₁ * s₁ + s₀ * s₁ * (r₀ + r₁) := by ring
  exact erdos_1003_smooth_multiplier_window_neg hsol ha₀ ha₁ hc₀ hc₁ hs₀ hs₁ h_primes
    hc₀_pos hc₁_pos hs₀_pos hs₁_pos hr_pos hr hp₀_lt hp₁_lt hc_p₀ hc_p₁

/-- Decoupled Dual-Divisor Eratosthenes-Window Theorem (`ε = +1` branch):
Given any solution `φ n₀ = φ (n₀ + 1)` with two factorizations `n₀ = a₀ * c₀ = q₀ * s₀`
(`rad(c₀) ∣ a₀`) and `n₀ + 1 = a₁ * c₁ = q₁ * s₁` (`rad(c₁) ∣ a₁`), if `a₀ + q₀ = s₁ * r₀`,
`a₁ + q₁ = s₀ * r₁`, and `r₀ = r₁ + r` with `0 < r`, then `s₀` is automatically `a₀`-smooth,
`s₁` is automatically `a₁`-smooth, and the shifts `p₀ = 1 + c₀ * s₁ * r` and `p₁ = 1 + c₁ * s₀ * r`
satisfy `(a₁ * s₁) * p₁ + 1 = (a₀ * s₀) * p₀` identically. If `p₀, p₁ < m^2` are coprime to
`a₀, a₁`, then `n₁ = a₁ * (s₁ * p₁)` unconditionally satisfies `n₁ + 1 = a₀ * (s₀ * p₀)` and
`φ n₁ = φ (n₁ + 1)` with ZERO primality or `sᵢ`-smoothness hypotheses. -/
theorem erdos_1003_dual_divisor_window_pos
    {n₀ a₀ c₀ q₀ s₀ a₁ c₁ q₁ s₁ r₀ r₁ r m : ℕ}
    (hsol : φ n₀ = φ (n₀ + 1))
    (ha₀ : a₀ * c₀ = n₀) (hq₀ : q₀ * s₀ = n₀)
    (ha₁ : a₁ * c₁ = n₀ + 1) (hq₁ : q₁ * s₁ = n₀ + 1)
    (hc₀ : ∀ l, Nat.Prime l → l ∣ c₀ → l ∣ a₀)
    (hc₁ : ∀ l, Nat.Prime l → l ∣ c₁ → l ∣ a₁)
    (h_primes : ∀ l, Nat.Prime l → l < m → l ∣ a₀ * a₁)
    (hc₀_pos : 0 < c₀) (hc₁_pos : 0 < c₁)
    (hs₀_pos : 0 < s₀) (hs₁_pos : 0 < s₁) (hr_pos : 0 < r)
    (hr₀ : a₀ + q₀ = s₁ * r₀) (hr₁ : a₁ + q₁ = s₀ * r₁) (hr_def : r₀ = r₁ + r)
    (hp₀_lt : 1 + c₀ * s₁ * r < m * m)
    (hp₁_lt : 1 + c₁ * s₀ * r < m * m)
    (hc_p₀ : Nat.Coprime (1 + c₀ * s₁ * r) a₀)
    (hc_p₁ : Nat.Coprime (1 + c₁ * s₀ * r) a₁) :
    a₁ * (s₁ * (1 + c₁ * s₀ * r)) + 1 = a₀ * (s₀ * (1 + c₀ * s₁ * r)) ∧
    φ (a₁ * (s₁ * (1 + c₁ * s₀ * r))) = φ (a₁ * (s₁ * (1 + c₁ * s₀ * r)) + 1) := by
  have hs₀ : ∀ l, Nat.Prime l → l ∣ s₀ → l ∣ a₀ := by
    intro l hl hdvd
    have hdvd_n₀ : l ∣ a₀ * c₀ := by
      rw [ha₀, ← hq₀]
      exact dvd_mul_of_dvd_right hdvd q₀
    rcases hl.dvd_mul.mp hdvd_n₀ with h1 | h2
    · exact h1
    · exact hc₀ l hl h2
  have hs₁ : ∀ l, Nat.Prime l → l ∣ s₁ → l ∣ a₁ := by
    intro l hl hdvd
    have hdvd_n₁ : l ∣ a₁ * c₁ := by
      rw [ha₁, ← hq₁]
      exact dvd_mul_of_dvd_right hdvd q₁
    rcases hl.dvd_mul.mp hdvd_n₁ with h1 | h2
    · exact h1
    · exact hc₁ l hl h2
  have hr : a₀ * s₀ = a₁ * s₁ + s₀ * s₁ * r + 1 := by
    have h_id : a₀ * s₀ + (q₀ * s₀ + q₁ * s₁) =
        (a₁ * s₁ + s₀ * s₁ * r + 1) + (q₀ * s₀ + q₁ * s₁) := by
      calc a₀ * s₀ + (q₀ * s₀ + q₁ * s₁)
          = (a₀ + q₀) * s₀ + q₁ * s₁ := by ring
        _ = (s₁ * r₀) * s₀ + (n₀ + 1) := by rw [hr₀, hq₁]
        _ = (s₁ * (r₁ + r)) * s₀ + (q₀ * s₀ + 1) := by rw [hr_def, hq₀]
        _ = (s₀ * r₁) * s₁ + s₀ * s₁ * r + 1 + q₀ * s₀ := by ring
        _ = (a₁ + q₁) * s₁ + s₀ * s₁ * r + 1 + q₀ * s₀ := by rw [← hr₁]
        _ = (a₁ * s₁ + s₀ * s₁ * r + 1) + (q₀ * s₀ + q₁ * s₁) := by ring
    exact Nat.add_right_cancel h_id
  exact erdos_1003_smooth_multiplier_window_pos hsol ha₀ ha₁ hc₀ hc₁ hs₀ hs₁ h_primes
    hc₀_pos hc₁_pos hs₀_pos hs₁_pos hr_pos hr hp₀_lt hp₁_lt hc_p₀ hc_p₁

/-- Divisor-Parametrized Eratosthenes-Window Cototient Theorem (`ε = +1` branch):
For `g_Z * c₀' = c₀`, `g_W * c₁' = c₁`, and any `B`-smooth divisor `s_W'` of `A * g_Z - 1`
such that `A * g_Z = (B * g_W + r * d) * s_W' + 1`, let `u_Z = r * c₀' * s_W'` and
`u_W = r * c₁'`. If `1 < 1 + u_Z, 1 + u_W < m^2` are coprime to `A, B` (where every prime
`< m` divides `A * B`), then `n₁ = B * ((g_W * s_W') * (1 + u_W))` unconditionally satisfies
`n₁ + 1 = A * (g_Z * (1 + u_Z))` and `φ n₁ = φ (n₁ + 1)` with ZERO primality hypotheses. -/
theorem erdos_1003_divisor_window_cototient_pos
    {A B c₀ c₁ c₀' c₁' d g_Z g_W s_W' r m : ℕ}
    (h_primes : ∀ p, Nat.Prime p → p < m → p ∣ A * B)
    (h_phi : φ A * c₀ = φ B * c₁) (h_lin : A * c₀ + d = B * c₁)
    (hg_Z : g_Z * c₀' = c₀) (hg_W : g_W * c₁' = c₁)
    (hs_Z : ∀ p, Nat.Prime p → p ∣ g_Z → p ∣ A)
    (hs_W : ∀ p, Nat.Prime p → p ∣ g_W * s_W' → p ∣ B)
    (hc₀'_pos : 0 < c₀') (hc₁'_pos : 0 < c₁')
    (hs_W'_pos : 0 < s_W') (hr_pos : 0 < r)
    (h_div : A * g_Z = (B * g_W + r * d) * s_W' + 1)
    (hq_Z_lt : 1 + r * c₀' * s_W' < m * m) (hq_W_lt : 1 + r * c₁' < m * m)
    (hc_Z : Nat.Coprime (1 + r * c₀' * s_W') A) (hc_W : Nat.Coprime (1 + r * c₁') B) :
    B * ((g_W * s_W') * (1 + r * c₁')) + 1 = A * (g_Z * (1 + r * c₀' * s_W')) ∧
    φ (B * ((g_W * s_W') * (1 + r * c₁'))) = φ (B * ((g_W * s_W') * (1 + r * c₁')) + 1) := by
  have hu_Z : g_Z * (r * c₀' * s_W') = c₀ * (r * s_W') := by
    calc g_Z * (r * c₀' * s_W') = (g_Z * c₀') * (r * s_W') := by ring
      _ = c₀ * (r * s_W') := by rw [hg_Z]
  have hu_W : (g_W * s_W') * (r * c₁') = c₁ * (r * s_W') := by
    calc (g_W * s_W') * (r * c₁') = (g_W * c₁') * (r * s_W') := by ring
      _ = c₁ * (r * s_W') := by rw [hg_W]
  have hu_Z_pos : 0 < r * c₀' * s_W' := Nat.mul_pos (Nat.mul_pos hr_pos hc₀'_pos) hs_W'_pos
  have hu_W_pos : 0 < r * c₁' := Nat.mul_pos hr_pos hc₁'_pos
  have h_K : A * g_Z = B * (g_W * s_W') + (r * s_W') * d + 1 := by
    calc A * g_Z = (B * g_W + r * d) * s_W' + 1 := h_div
      _ = B * (g_W * s_W') + (r * s_W') * d + 1 := by ring
  exact erdos_1003_unconditional_window_cototient_pos h_primes h_phi h_lin hs_Z hs_W
    hu_Z hu_W hu_Z_pos hu_W_pos h_K hq_Z_lt hq_W_lt hc_Z hc_W

/-- Divisor-Parametrized Eratosthenes-Window Cototient Theorem (`ε = -1` branch):
For `g_Z * c₀' = c₀`, `g_W * c₁' = c₁`, and any `B`-smooth divisor `s_W'` of `A * g_Z + 1`
such that `A * g_Z + 1 = (B * g_W + r * d) * s_W'`, let `u_Z = r * c₀' * s_W'` and
`u_W = r * c₁'`. If `1 < 1 + u_Z, 1 + u_W < m^2` are coprime to `A, B` (where every prime
`< m` divides `A * B`), then `n₁ = A * (g_Z * (1 + u_Z))` unconditionally satisfies
`n₁ + 1 = B * ((g_W * s_W') * (1 + u_W))` and `φ n₁ = φ (n₁ + 1)` with ZERO primality hypotheses. -/
theorem erdos_1003_divisor_window_cototient_neg
    {A B c₀ c₁ c₀' c₁' d g_Z g_W s_W' r m : ℕ}
    (h_primes : ∀ p, Nat.Prime p → p < m → p ∣ A * B)
    (h_phi : φ A * c₀ = φ B * c₁) (h_lin : A * c₀ + d = B * c₁)
    (hg_Z : g_Z * c₀' = c₀) (hg_W : g_W * c₁' = c₁)
    (hs_Z : ∀ p, Nat.Prime p → p ∣ g_Z → p ∣ A)
    (hs_W : ∀ p, Nat.Prime p → p ∣ g_W * s_W' → p ∣ B)
    (hc₀'_pos : 0 < c₀') (hc₁'_pos : 0 < c₁')
    (hs_W'_pos : 0 < s_W') (hr_pos : 0 < r)
    (h_div : A * g_Z + 1 = (B * g_W + r * d) * s_W')
    (hq_Z_lt : 1 + r * c₀' * s_W' < m * m) (hq_W_lt : 1 + r * c₁' < m * m)
    (hc_Z : Nat.Coprime (1 + r * c₀' * s_W') A) (hc_W : Nat.Coprime (1 + r * c₁') B) :
    A * (g_Z * (1 + r * c₀' * s_W')) + 1 = B * ((g_W * s_W') * (1 + r * c₁')) ∧
    φ (A * (g_Z * (1 + r * c₀' * s_W'))) = φ (A * (g_Z * (1 + r * c₀' * s_W')) + 1) := by
  have hu_Z : g_Z * (r * c₀' * s_W') = c₀ * (r * s_W') := by
    calc g_Z * (r * c₀' * s_W') = (g_Z * c₀') * (r * s_W') := by ring
      _ = c₀ * (r * s_W') := by rw [hg_Z]
  have hu_W : (g_W * s_W') * (r * c₁') = c₁ * (r * s_W') := by
    calc (g_W * s_W') * (r * c₁') = (g_W * c₁') * (r * s_W') := by ring
      _ = c₁ * (r * s_W') := by rw [hg_W]
  have hu_Z_pos : 0 < r * c₀' * s_W' := Nat.mul_pos (Nat.mul_pos hr_pos hc₀'_pos) hs_W'_pos
  have hu_W_pos : 0 < r * c₁' := Nat.mul_pos hr_pos hc₁'_pos
  have h_K : A * g_Z + 1 = B * (g_W * s_W') + (r * s_W') * d := by
    calc A * g_Z + 1 = (B * g_W + r * d) * s_W' := h_div
      _ = B * (g_W * s_W') + (r * s_W') * d := by ring
  exact erdos_1003_unconditional_window_cototient_neg h_primes h_phi h_lin hs_Z hs_W
    hu_Z hu_W hu_Z_pos hu_W_pos h_K hq_Z_lt hq_W_lt hc_Z hc_W

/-- The Relative-Cototient Asymmetry Law:
For any radical quotients `A * c₀ = n₀`, `B * c₁ = n₀ + 1` of a solution `(n₀, n₀ + 1)`,
and any multipliers `Z = c₀ * K + Δ_Z`, `W = c₁ * K + Δ_W` with `K > 1` such that
`B * W + 1 = A * Z` or `A * Z + 1 = B * W`, the relative cototients must satisfy the
strict asymmetry inequality `B * Δ_W < A * Δ_Z` (and in particular `0 < Δ_Z`). -/
theorem erdos_1003_cototient_asymmetry_law {n₀ A B c₀ c₁ K Z W Δ_Z Δ_W : ℕ}
    (hK : 1 < K) (hA : A * c₀ = n₀) (hB : B * c₁ = n₀ + 1)
    (hZ_def : Z = c₀ * K + Δ_Z) (hW_def : W = c₁ * K + Δ_W)
    (h_consec : B * W + 1 = A * Z ∨ A * Z + 1 = B * W) :
    B * Δ_W < A * Δ_Z ∧ 0 < Δ_Z := by
  have h_lin : A * c₀ + 1 = B * c₁ := by rw [hA, hB]
  have h_ineq : B * Δ_W < A * Δ_Z := by
    rcases h_consec with hpos | hneg
    · have h_id : A * Δ_Z + A * c₀ * K = B * Δ_W + K + 1 + A * c₀ * K := by
        calc A * Δ_Z + A * c₀ * K
            = A * (c₀ * K + Δ_Z) := by ring
          _ = A * Z := by rw [← hZ_def]
          _ = B * W + 1 := hpos.symm
          _ = B * (c₁ * K + Δ_W) + 1 := by rw [hW_def]
          _ = B * Δ_W + K * (B * c₁) + 1 := by ring
          _ = B * Δ_W + K * (A * c₀ + 1) + 1 := by rw [← h_lin]
          _ = B * Δ_W + K + 1 + A * c₀ * K := by ring
      omega
    · have h_id : A * Δ_Z + 1 + A * c₀ * K = B * Δ_W + K + A * c₀ * K := by
        calc A * Δ_Z + 1 + A * c₀ * K
            = A * (c₀ * K + Δ_Z) + 1 := by ring
          _ = A * Z + 1 := by rw [← hZ_def]
          _ = B * W := hneg
          _ = B * (c₁ * K + Δ_W) := by rw [hW_def]
          _ = B * Δ_W + K * (B * c₁) := by ring
          _ = B * Δ_W + K * (A * c₀ + 1) := by rw [← h_lin]
          _ = B * Δ_W + K + A * c₀ * K := by ring
      omega
  refine ⟨h_ineq, ?_⟩
  rcases Nat.eq_zero_or_pos Δ_Z with h0 | hpos
  · rw [h0, mul_zero] at h_ineq
    omega
  · exact hpos

/-- Bézout-Totient Duality Theorem (`ε = +1` branch):
For any radical quotients `A, B` of a solution `(n₀, n₀ + 1)` (`A * c₀ + 1 = B * c₁` and
`φ A * c₀ = φ B * c₁`), the totient-ratio coefficients `(c₀, c₁)` simultaneously serve as
explicit Bézout coefficients for `(A, B)`. Thus for any `m : ℕ`, `Z + c₀ = m * B` and
`W + c₁ = m * A` automatically satisfy `B * W + 1 = A * Z`, and yield `φ (B * W) = φ (B * W + 1)`
whenever their relative totients `Φ_Z, Φ_W` satisfy `c₁ * Φ_Z = c₀ * Φ_W`. -/
theorem erdos_1003_bezout_totient_duality_pos {A B c₀ c₁ m Z W Φ_Z Φ_W : ℕ}
    (hc₀ : 0 < c₀) (h_phi : φ A * c₀ = φ B * c₁) (h_bezout : A * c₀ + 1 = B * c₁)
    (hZ : Z + c₀ = m * B) (hW : W + c₁ = m * A)
    (hΦ_Z : φ (A * Z) = φ A * Φ_Z) (hΦ_W : φ (B * W) = φ B * Φ_W)
    (h_tot_eq : c₁ * Φ_Z = c₀ * Φ_W) :
    B * W + 1 = A * Z ∧ φ (B * W) = φ (B * W + 1) := by
  have h_add : B * W + 1 = A * Z := by
    have h_aux : (B * W + 1) + B * c₁ = A * Z + B * c₁ := by
      calc (B * W + 1) + B * c₁
          = B * (W + c₁) + 1 := by ring
        _ = B * (m * A) + 1 := by rw [hW]
        _ = A * (m * B) + 1 := by ring
        _ = A * (Z + c₀) + 1 := by rw [← hZ]
        _ = A * Z + (A * c₀ + 1) := by ring
        _ = A * Z + B * c₁ := by rw [h_bezout]
    omega
  refine ⟨h_add, ?_⟩
  rw [h_add, hΦ_W, hΦ_Z]
  apply Nat.eq_of_mul_eq_mul_left hc₀
  calc c₀ * (φ B * Φ_W)
      = φ B * (c₀ * Φ_W) := by ring
    _ = φ B * (c₁ * Φ_Z) := by rw [← h_tot_eq]
    _ = (φ B * c₁) * Φ_Z := by ring
    _ = (φ A * c₀) * Φ_Z := by rw [← h_phi]
    _ = c₀ * (φ A * Φ_Z) := by ring

/-- Bézout-Totient Duality Theorem (`ε = -1` branch):
For any `A, B, c₀, c₁` with `A * c₀ + 1 = B * c₁` and `φ A * c₀ = φ B * c₁`,
and any `m : ℕ`, `Z = m * B + c₀` and `W = m * A + c₁` automatically satisfy
`A * Z + 1 = B * W`, and yield `φ (A * Z) = φ (A * Z + 1)` whenever their relative totients
`Φ_Z, Φ_W` satisfy `c₁ * Φ_Z = c₀ * Φ_W`. -/
theorem erdos_1003_bezout_totient_duality_neg {A B c₀ c₁ m Z W Φ_Z Φ_W : ℕ}
    (hc₀ : 0 < c₀) (h_phi : φ A * c₀ = φ B * c₁) (h_bezout : A * c₀ + 1 = B * c₁)
    (hZ : Z = m * B + c₀) (hW : W = m * A + c₁)
    (hΦ_Z : φ (A * Z) = φ A * Φ_Z) (hΦ_W : φ (B * W) = φ B * Φ_W)
    (h_tot_eq : c₁ * Φ_Z = c₀ * Φ_W) :
    A * Z + 1 = B * W ∧ φ (A * Z) = φ (A * Z + 1) := by
  have h_add : A * Z + 1 = B * W := by
    rw [hZ, hW]
    calc A * (m * B + c₀) + 1
        = m * A * B + (A * c₀ + 1) := by ring
      _ = m * A * B + B * c₁ := by rw [h_bezout]
      _ = B * (m * A + c₁) := by ring
  refine ⟨h_add, ?_⟩
  rw [h_add, hΦ_Z, hΦ_W]
  apply Nat.eq_of_mul_eq_mul_left hc₀
  calc c₀ * (φ A * Φ_Z)
      = (φ A * c₀) * Φ_Z := by ring
    _ = (φ B * c₁) * Φ_Z := by rw [h_phi]
    _ = φ B * (c₁ * Φ_Z) := by ring
    _ = φ B * (c₀ * Φ_W) := by rw [h_tot_eq]
    _ = c₀ * (φ B * Φ_W) := by ring

/-- Exact Converse of Universal Radical-Scaling (`ε = +1` branch):
Every solution `(n, n + 1) = (B * Q, A * P)` with `B < A` and simple prime factors `P, Q`
coprime to `A, B` arises from `erdos_1003_radical_scaling_pos` with
`C₁ = φ A / gcd(φ A, φ B)` and `C₀ = φ B / gcd(φ A, φ B)`. -/
theorem erdos_1003_radical_scaling_converse_pos {A B P Q : ℕ}
    (hB : 0 < B) (hBA : B < A)
    (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hcA : Nat.Coprime A P) (hcB : Nat.Coprime B Q)
    (h_consec : B * Q + 1 = A * P)
    (h_sol : φ (B * Q) = φ (A * P)) :
    let g := Nat.gcd (φ A) (φ B)
    let C₁ := φ A / g
    let C₀ := φ B / g
    φ A * C₀ = φ B * C₁ ∧
    ∃ d k : ℕ, A * C₀ + d = B * C₁ ∧ A = B + k * d + 1 ∧
      P = 1 + k * C₀ ∧ Q = 1 + k * C₁ := by
  intro g C₁ C₀
  have hA : 0 < A := by omega
  have hφA : 0 < φ A := Nat.totient_pos.mpr hA
  have hφB : 0 < φ B := Nat.totient_pos.mpr hB
  have hg : 0 < g := Nat.gcd_pos_of_pos_left (φ B) hφA
  have hC₁g : C₁ * g = φ A := Nat.div_mul_cancel (Nat.gcd_dvd_left (φ A) (φ B))
  have hC₀g : C₀ * g = φ B := Nat.div_mul_cancel (Nat.gcd_dvd_right (φ A) (φ B))
  have hC₀_pos : 0 < C₀ := by
    rcases Nat.eq_zero_or_pos C₀ with hC₀0 | hpos
    · rw [hC₀0, zero_mul] at hC₀g
      omega
    · exact hpos
  have h_phi : φ A * C₀ = φ B * C₁ := by
    calc φ A * C₀ = (C₁ * g) * C₀ := by rw [hC₁g]
      _ = (C₀ * g) * C₁ := by ring
      _ = φ B * C₁ := by rw [hC₀g]
  refine ⟨h_phi, ?_⟩
  have h_tot : φ B * (Q - 1) = φ A * (P - 1) := by
    have h1 := h_sol
    rwa [Nat.totient_mul hcB, Nat.totient_mul hcA, Nat.totient_prime hQ, Nat.totient_prime hP] at h1
  have h_C_eq : C₀ * (Q - 1) = C₁ * (P - 1) := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc C₀ * (Q - 1) * g = (C₀ * g) * (Q - 1) := by ring
      _ = φ B * (Q - 1) := by rw [hC₀g]
      _ = φ A * (P - 1) := h_tot
      _ = (C₁ * g) * (P - 1) := by rw [hC₁g]
      _ = C₁ * (P - 1) * g := by ring
  have h_cop_C : Nat.Coprime C₁ C₀ := Nat.coprime_div_gcd_div_gcd hg
  have hdvdP : C₀ ∣ P - 1 :=
    h_cop_C.symm.dvd_of_dvd_mul_left (h_C_eq ▸ dvd_mul_right C₀ (Q - 1))
  rcases hdvdP with ⟨k, hkP⟩
  have hQ_sub : Q - 1 = k * C₁ := by
    apply Nat.eq_of_mul_eq_mul_left hC₀_pos
    calc C₀ * (Q - 1) = C₁ * (P - 1) := h_C_eq
      _ = C₁ * (C₀ * k) := by rw [hkP]
      _ = C₀ * (k * C₁) := by ring
  have hP_ge : 2 ≤ P := hP.two_le
  have hQ_ge : 2 ≤ Q := hQ.two_le
  have hkP' : P - 1 = k * C₀ := by rw [hkP, mul_comm]
  have hP_def : P = 1 + k * C₀ := by omega
  have hQ_def : Q = 1 + k * C₁ := by omega
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hpos
    · rw [hk0, zero_mul, add_zero] at hP_def
      omega
    · exact hpos
  have h_expand : B + k * (B * C₁) + 1 = A + k * (A * C₀) := by
    calc B + k * (B * C₁) + 1 = B * (1 + k * C₁) + 1 := by ring
      _ = B * Q + 1 := by rw [← hQ_def]
      _ = A * P := h_consec
      _ = A * (1 + k * C₀) := by rw [hP_def]
      _ = A + k * (A * C₀) := by ring
  have h_lin_ineq : A * C₀ ≤ B * C₁ := by
    by_contra hlt
    have hlt' : B * C₁ < A * C₀ := Nat.lt_of_not_ge hlt
    have hmul : k * (B * C₁) < k * (A * C₀) := Nat.mul_lt_mul_of_pos_left hlt' hk_pos
    linarith
  refine ⟨B * C₁ - A * C₀, k, by omega, ?_, hP_def, hQ_def⟩
  have h_kd : k * (B * C₁ - A * C₀) = k * (B * C₁) - k * (A * C₀) := Nat.mul_sub_left_distrib k (B * C₁) (A * C₀)
  omega

/-- Exact Converse of Universal Radical-Scaling (`ε = -1` branch):
Every solution `(n, n + 1) = (A * P, B * Q)` with `B ≤ A` and simple prime factors `P, Q`
coprime to `A, B` arises from `erdos_1003_radical_scaling_neg` with
`C₁ = φ A / gcd(φ A, φ B)` and `C₀ = φ B / gcd(φ A, φ B)`. -/
theorem erdos_1003_radical_scaling_converse_neg {A B P Q : ℕ}
    (hB : 0 < B) (hBA : B ≤ A)
    (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hcA : Nat.Coprime A P) (hcB : Nat.Coprime B Q)
    (h_consec : A * P + 1 = B * Q)
    (h_sol : φ (A * P) = φ (B * Q)) :
    let g := Nat.gcd (φ A) (φ B)
    let C₁ := φ A / g
    let C₀ := φ B / g
    φ A * C₀ = φ B * C₁ ∧
    ∃ d k : ℕ, A * C₀ + d = B * C₁ ∧ A + 1 = B + k * d ∧
      P = 1 + k * C₀ ∧ Q = 1 + k * C₁ := by
  intro g C₁ C₀
  have hA : 0 < A := by omega
  have hφA : 0 < φ A := Nat.totient_pos.mpr hA
  have hφB : 0 < φ B := Nat.totient_pos.mpr hB
  have hg : 0 < g := Nat.gcd_pos_of_pos_left (φ B) hφA
  have hC₁g : C₁ * g = φ A := Nat.div_mul_cancel (Nat.gcd_dvd_left (φ A) (φ B))
  have hC₀g : C₀ * g = φ B := Nat.div_mul_cancel (Nat.gcd_dvd_right (φ A) (φ B))
  have hC₀_pos : 0 < C₀ := by
    rcases Nat.eq_zero_or_pos C₀ with hC₀0 | hpos
    · rw [hC₀0, zero_mul] at hC₀g
      omega
    · exact hpos
  have h_phi : φ A * C₀ = φ B * C₁ := by
    calc φ A * C₀ = (C₁ * g) * C₀ := by rw [hC₁g]
      _ = (C₀ * g) * C₁ := by ring
      _ = φ B * C₁ := by rw [hC₀g]
  refine ⟨h_phi, ?_⟩
  have h_tot : φ A * (P - 1) = φ B * (Q - 1) := by
    have h1 := h_sol
    rwa [Nat.totient_mul hcA, Nat.totient_mul hcB, Nat.totient_prime hP, Nat.totient_prime hQ] at h1
  have h_C_eq : C₀ * (Q - 1) = C₁ * (P - 1) := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc C₀ * (Q - 1) * g = (C₀ * g) * (Q - 1) := by ring
      _ = φ B * (Q - 1) := by rw [hC₀g]
      _ = φ A * (P - 1) := h_tot.symm
      _ = (C₁ * g) * (P - 1) := by rw [hC₁g]
      _ = C₁ * (P - 1) * g := by ring
  have h_cop_C : Nat.Coprime C₁ C₀ := Nat.coprime_div_gcd_div_gcd hg
  have hdvdP : C₀ ∣ P - 1 :=
    h_cop_C.symm.dvd_of_dvd_mul_left (h_C_eq ▸ dvd_mul_right C₀ (Q - 1))
  rcases hdvdP with ⟨k, hkP⟩
  have hQ_sub : Q - 1 = k * C₁ := by
    apply Nat.eq_of_mul_eq_mul_left hC₀_pos
    calc C₀ * (Q - 1) = C₁ * (P - 1) := h_C_eq
      _ = C₁ * (C₀ * k) := by rw [hkP]
      _ = C₀ * (k * C₁) := by ring
  have hP_ge : 2 ≤ P := hP.two_le
  have hQ_ge : 2 ≤ Q := hQ.two_le
  have hkP' : P - 1 = k * C₀ := by rw [hkP, mul_comm]
  have hP_def : P = 1 + k * C₀ := by omega
  have hQ_def : Q = 1 + k * C₁ := by omega
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hpos
    · rw [hk0, zero_mul, add_zero] at hP_def
      omega
    · exact hpos
  have h_expand : A + k * (A * C₀) + 1 = B + k * (B * C₁) := by
    calc A + k * (A * C₀) + 1 = A * (1 + k * C₀) + 1 := by ring
      _ = A * P + 1 := by rw [← hP_def]
      _ = B * Q := h_consec
      _ = B * (1 + k * C₁) := by rw [hQ_def]
      _ = B + k * (B * C₁) := by ring
  have h_lin_ineq : A * C₀ < B * C₁ := by
    by_contra hle
    have hle' : B * C₁ ≤ A * C₀ := Nat.le_of_not_lt hle
    have hmul : k * (B * C₁) ≤ k * (A * C₀) := Nat.mul_le_mul_left k hle'
    linarith
  refine ⟨B * C₁ - A * C₀, k, by omega, ?_, hP_def, hQ_def⟩
  have h_kd : k * (B * C₁ - A * C₀) = k * (B * C₁) - k * (A * C₀) := Nat.mul_sub_left_distrib k (B * C₁) (A * C₀)
  omega

/-- Cunningham-Chain Even-Pair & Triple-Totient Theorem:
For any `m > 0`, if `p = 1 + 2 * m` and `q = 1 + 4 * m` are primes (e.g. `2 * m = 1296`,
`p = 1297`, `q = 2593`), then `2 * q + 2 = 4 * p` and `φ (2 * q) = φ (4 * p) = 4 * m`.
Whenever the odd midpoint `2 * q + 1` also has `φ (2 * q + 1) = 4 * m` (such as
`5187 = 3 * 7 * 13 * 19`), both `n = 2 * q` and `n = 2 * q + 1` are solutions to
`φ n = φ (n + 1)`. -/
theorem erdos_1003_cunningham_even_pair {m p q : ℕ} (hm : 0 < m)
    (hp_def : p = 1 + 2 * m) (hq_def : q = 1 + 4 * m)
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    2 * q + 2 = 4 * p ∧ φ (2 * q) = 4 * m ∧ φ (4 * p) = 4 * m := by
  have h_add : 2 * q + 2 = 4 * p := by
    rw [hp_def, hq_def]
    ring
  have hcop_2_q : Nat.Coprime 2 q := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  have hcop_4_p : Nat.Coprime 4 p := by
    change Nat.Coprime (2 ^ 2) p
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  have hφ4 : φ 4 = 2 := rfl
  have hφ2 : φ 2 = 1 := rfl
  have h_tot_2q : φ (2 * q) = 4 * m := by
    rw [Nat.totient_mul hcop_2_q, hφ2, Nat.totient_prime hq, hq_def]
    omega
  have h_tot_4p : φ (4 * p) = 4 * m := by
    rw [Nat.totient_mul hcop_4_p, hφ4, Nat.totient_prime hp, hp_def]
    omega
  exact ⟨h_add, h_tot_2q, h_tot_4p⟩

/-- The Defect-3 Cunningham Triple Theorem:
Since `3 = 2^1 + 1 = 2^2 - 1` is the unique integer of the form `2^a₁ + 1 = 2^a₂ - 1`,
any integer `M` satisfying `M = 2 * φ M + 3` with `φ M = 4 * m` (`m > 0`) such that
`p = 1 + 2 * m` and `q = 1 + 4 * m` are primes (e.g. `M = 5187 = 3 * 7 * 13 * 19`,
`m = 648`, `p = 1297`, `q = 2593`) yields a consecutive triple `(2 * q, 2 * q + 1, 2 * q + 2)`
with `φ (2 * q) = φ (2 * q + 1) = φ (2 * q + 2)`. -/
theorem erdos_1003_cunningham_triple_of_defect_three {M m p q : ℕ} (hm : 0 < m)
    (hM_phi : φ M = 4 * m) (hM_defect : M = 2 * φ M + 3)
    (hp_def : p = 1 + 2 * m) (hq_def : q = 1 + 4 * m)
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    2 * q + 1 = M ∧ φ (2 * q) = φ (2 * q + 1) ∧ φ (2 * q + 1) = φ (2 * q + 2) := by
  rcases erdos_1003_cunningham_even_pair hm hp_def hq_def hp hq with ⟨h_add, h_tot_2q, h_tot_4p⟩
  have hM_eq : 2 * q + 1 = M := by omega
  refine ⟨hM_eq, ?_, ?_⟩
  · rw [hM_eq, h_tot_2q, hM_phi]
  · rw [hM_eq, h_add, hM_phi, h_tot_4p]

/-- Top-Prime & Shifted-Prime Smoothness Obstruction Theorem:
For any `n₀, n₁, m : ℕ` with `φ n₀ = φ n₁` and `0 < n₁`, if every prime factor of `n₁` is `< m`,
then:
1. every prime factor `l` of `φ n₀` satisfies `l < m`,
2. for every prime factor `p` of `n₀`, every prime factor `l` of `p - 1` satisfies `l < m`, and
3. every repeated prime factor `p` of `n₀` (`p * p ∣ n₀`) satisfies `p < m` (so every prime factor
   `p ≥ m` of `n₀` divides `n₀` to the first power only, with `m`-smooth `p - 1`). -/
theorem erdos_1003_smooth_totient_and_shifted_prime_of_smooth
    {n₀ n₁ m : ℕ}
    (hsol : φ n₀ = φ n₁) (hn₁_pos : 0 < n₁)
    (h_smooth : ∀ q, Nat.Prime q → q ∣ n₁ → q < m) :
    (∀ l, Nat.Prime l → l ∣ φ n₀ → l < m) ∧
    (∀ p, Nat.Prime p → p ∣ n₀ → ∀ l, Nat.Prime l → l ∣ p - 1 → l < m) ∧
    (∀ p, Nat.Prime p → p * p ∣ n₀ → p < m) := by
  have hφ1 : ∀ l, Nat.Prime l → l ∣ φ 1 → l < m := by
    intro l hl hdvd
    rw [Nat.totient_one] at hdvd
    exact False.elim (Nat.Prime.not_dvd_one hl hdvd)
  have h_tot_lt : ∀ l, Nat.Prime l → l ∣ φ n₀ → l < m := by
    intro l hl hdvd
    rw [hsol, ← one_mul n₁] at hdvd
    exact prime_dvd_totient_mul_lt hn₁_pos hφ1 h_smooth l hl hdvd
  refine ⟨h_tot_lt, ?_, ?_⟩
  · intro p hp hpn₀ l hl hlp
    have hdvd_tot : p - 1 ∣ φ n₀ := by
      rw [← Nat.totient_prime hp]
      exact Nat.totient_dvd_of_dvd hpn₀
    exact h_tot_lt l hl (dvd_trans hlp hdvd_tot)
  · intro p hp hpp
    have hdvd_tot : φ (p * p) ∣ φ n₀ := Nat.totient_dvd_of_dvd hpp
    have hp_dvd_pp : p ∣ φ (p * p) := by
      rw [Nat.totient_mul_of_prime_of_dvd hp dvd_rfl]
      exact dvd_mul_right p (φ p)
    exact h_tot_lt p hp (dvd_trans hp_dvd_pp hdvd_tot)

/-- Critical Totient-Prime Multiplicity Theorem:
For any `n₀, n₁, r : ℕ` with `φ n₀ = φ n₁`, `0 < n₁`, and `r` prime such that `r ∣ φ n₀`,
if every prime factor `q` of `n₁` satisfies `q ≤ r`, then `r * r ∣ n₁` (`r^2` divides `n₁`). -/
theorem erdos_1003_sq_dvd_of_prime_dvd_totient_le
    {n₀ n₁ r : ℕ}
    (hsol : φ n₀ = φ n₁) (hn₁_pos : 0 < n₁)
    (hr : Nat.Prime r) (hr_tot : r ∣ φ n₀)
    (h_le : ∀ q, Nat.Prime q → q ∣ n₁ → q ≤ r) :
    r * r ∣ n₁ := by
  by_contra h_not_sq
  by_cases hr_dvd : r ∣ n₁
  · rcases hr_dvd with ⟨u, rfl⟩
    have hu_pos : 0 < u := Nat.pos_of_mul_pos_left hn₁_pos
    have hr_not_u : ¬ r ∣ u := by
      intro hru
      rcases hru with ⟨k, rfl⟩
      exact h_not_sq ⟨k, by ring⟩
    have hφr : ∀ l, Nat.Prime l → l ∣ φ r → l < r := by
      intro l hl hdvd
      rw [Nat.totient_prime hr] at hdvd
      have h_pos : 0 < r - 1 := Nat.sub_pos_of_lt hr.one_lt
      have hle : l ≤ r - 1 := Nat.le_of_dvd h_pos hdvd
      omega
    have hu_lt : ∀ q, Nat.Prime q → q ∣ u → q < r := by
      intro q hq hqu
      have hqr : q ≤ r := h_le q hq (dvd_mul_of_dvd_right hqu r)
      have hne : q ≠ r := by
        rintro rfl
        exact hr_not_u hqu
      omega
    have h_lt := prime_dvd_totient_mul_lt hu_pos hφr hu_lt r hr (hsol ▸ hr_tot)
    exact Nat.lt_irrefl r h_lt
  · have h_lt_all : ∀ q, Nat.Prime q → q ∣ n₁ → q < r := by
      intro q hq hqn₁
      have hqr : q ≤ r := h_le q hq hqn₁
      have hne : q ≠ r := by
        rintro rfl
        exact hr_dvd hqn₁
      omega
    have h_lt := (erdos_1003_smooth_totient_and_shifted_prime_of_smooth hsol hn₁_pos h_lt_all).1
      r hr hr_tot
    exact Nat.lt_irrefl r h_lt

/-- Exact Totient-Divisor Witness Auxiliary Lemma (`R * u` form):
If `0 < u`, `r` is a prime dividing `φ (R * u)`, `¬ r ∣ R * u`, and either `¬ r ∣ φ R` or `R` has
a prime factor `q` with `r ∣ q - 1` and `r < q`, then `R * u` has a prime factor `q` with
`r ∣ q - 1` and `r < q`. -/
lemma exists_prime_dvd_and_dvd_sub_one_of_not_dvd_mul
    {R u r : ℕ} (hu_pos : 0 < u) (hr : Nat.Prime r)
    (hR : r ∣ φ R → ¬ r ∣ R → ∃ q, Nat.Prime q ∧ q ∣ R ∧ r ∣ q - 1 ∧ r < q)
    (hr_tot : r ∣ φ (R * u)) (hr_not_dvd : ¬ r ∣ R * u) :
    ∃ q, Nat.Prime q ∧ q ∣ R * u ∧ r ∣ q - 1 ∧ r < q := by
  induction u using Nat.recOnMul generalizing R with
  | zero => omega
  | one =>
    rw [mul_one] at hr_tot hr_not_dvd ⊢
    exact hR hr_tot hr_not_dvd
  | prime q hq =>
    have hr_not_R : ¬ r ∣ R := fun h => hr_not_dvd (dvd_mul_of_dvd_left h q)
    by_cases hqR : q ∣ R
    · rw [mul_comm R q, Nat.totient_mul_of_prime_of_dvd hq hqR] at hr_tot
      rcases hr.dvd_mul.mp hr_tot with h1 | h2
      · exact False.elim (hr_not_R (dvd_trans h1 hqR))
      · rcases hR h2 hr_not_R with ⟨q', hq', hq'R, hrq', hlt⟩
        exact ⟨q', hq', dvd_mul_of_dvd_left hq'R q, hrq', hlt⟩
    · have hcop : Nat.Coprime R q := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqR |>.symm
      rw [Nat.totient_mul hcop, Nat.totient_prime hq] at hr_tot
      rcases hr.dvd_mul.mp hr_tot with h1 | h2
      · rcases hR h1 hr_not_R with ⟨q', hq', hq'R, hrq', hlt⟩
        exact ⟨q', hq', dvd_mul_of_dvd_left hq'R q, hrq', hlt⟩
      · have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
        have hle : r ≤ q - 1 := Nat.le_of_dvd hq1_pos h2
        exact ⟨q, hq, dvd_mul_left q R, h2, by omega⟩
  | mul a b ha hb =>
    have ha_pos : 0 < a := Nat.pos_of_mul_pos_right hu_pos
    have hb_pos : 0 < b := Nat.pos_of_mul_pos_left hu_pos
    rw [← mul_assoc] at hr_tot hr_not_dvd ⊢
    exact hb hb_pos (fun h_tot_Ra h_not_Ra => ha ha_pos hR h_tot_Ra h_not_Ra) hr_tot hr_not_dvd

/-- Exact Totient-Divisor Witness Lemma (`¬ r ∣ m` case):
If `0 < m`, `r` is a prime dividing `φ m`, and `¬ r ∣ m`, then there exists a prime factor
`q` of `m` such that `r ∣ q - 1` and `r < q`. -/
theorem exists_prime_dvd_and_dvd_sub_one_of_not_dvd
    {m r : ℕ} (hm_pos : 0 < m) (hr : Nat.Prime r) (hr_tot : r ∣ φ m) (hr_not_dvd : ¬ r ∣ m) :
    ∃ q, Nat.Prime q ∧ q ∣ m ∧ r ∣ q - 1 ∧ r < q := by
  have h1 : r ∣ φ 1 → ¬ r ∣ 1 → ∃ q, Nat.Prime q ∧ q ∣ 1 ∧ r ∣ q - 1 ∧ r < q := by
    intro h_tot _
    rw [Nat.totient_one] at h_tot
    exact False.elim (Nat.Prime.not_dvd_one hr h_tot)
  have h := exists_prime_dvd_and_dvd_sub_one_of_not_dvd_mul hm_pos hr h1
    (by simpa using hr_tot) (by simpa using hr_not_dvd)
  simpa using h

/-- Exact Totient-Divisor Witness Theorem (`¬ r * r ∣ m` case):
If `0 < m`, `r` is a prime dividing `φ m`, and `¬ r * r ∣ m`, then there exists a prime factor
`q` of `m` such that `r ∣ q - 1` and `r < q`. -/
theorem exists_prime_dvd_and_dvd_sub_one_of_not_sq_dvd
    {m r : ℕ} (hm_pos : 0 < m) (hr : Nat.Prime r) (hr_tot : r ∣ φ m)
    (hr_not_sq : ¬ r * r ∣ m) :
    ∃ q, Nat.Prime q ∧ q ∣ m ∧ r ∣ q - 1 ∧ r < q := by
  by_cases hr_dvd : r ∣ m
  · rcases hr_dvd with ⟨u, rfl⟩
    have hu_pos : 0 < u := Nat.pos_of_mul_pos_left hm_pos
    have hr_not_u : ¬ r ∣ u := by
      intro hru
      rcases hru with ⟨k, rfl⟩
      exact hr_not_sq ⟨k, by ring⟩
    have hcop : Nat.Coprime r u := (Nat.Prime.coprime_iff_not_dvd hr).mpr hr_not_u
    rw [Nat.totient_mul hcop, Nat.totient_prime hr] at hr_tot
    rcases hr.dvd_mul.mp hr_tot with h_r1 | h_u
    · have hr1_pos : 0 < r - 1 := Nat.sub_pos_of_lt hr.one_lt
      have hle : r ≤ r - 1 := Nat.le_of_dvd hr1_pos h_r1
      omega
    · rcases exists_prime_dvd_and_dvd_sub_one_of_not_dvd hu_pos hr h_u hr_not_u with
        ⟨q, hq, hqu, hrq, hlt⟩
      exact ⟨q, hq, dvd_mul_of_dvd_right hqu r, hrq, hlt⟩
  · exact exists_prime_dvd_and_dvd_sub_one_of_not_dvd hm_pos hr hr_tot hr_dvd

/-- Square-Factor Ascent Law for `φ n = φ (n + 1)`:
In any solution `φ n = φ (n + 1)`:
1. For every repeated prime factor `r` of `n` (`r * r ∣ n`), there exists a strictly larger
   prime factor `q > r` of `n + 1` such that `r ∣ q - 1` (`q ≡ 1 (mod r)`).
2. For every repeated prime factor `r` of `n + 1` (`r * r ∣ n + 1`), there exists a strictly
   larger prime factor `p > r` of `n` such that `r ∣ p - 1` (`p ≡ 1 (mod r)`). -/
theorem erdos_1003_square_factor_ascent
    {n : ℕ} (hsol : φ n = φ (n + 1)) :
    (∀ r, Nat.Prime r → r * r ∣ n →
      ∃ q, Nat.Prime q ∧ q ∣ n + 1 ∧ r ∣ q - 1 ∧ r < q) ∧
    (∀ r, Nat.Prime r → r * r ∣ n + 1 →
      ∃ p, Nat.Prime p ∧ p ∣ n ∧ r ∣ p - 1 ∧ r < p) := by
  have hcop : Nat.Coprime n (n + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  refine ⟨?_, ?_⟩
  · intro r hr hrr
    have hr_n : r ∣ n := dvd_trans (dvd_mul_left r r) hrr
    have hr_not_n1 : ¬ r ∣ n + 1 := by
      intro hr_n1
      have hdvd1 : r ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hr_n hr_n1
      exact Nat.Prime.not_dvd_one hr hdvd1
    have hr_tot : r ∣ φ (n + 1) := by
      rw [← hsol]
      have hdvd_tot : φ (r * r) ∣ φ n := Nat.totient_dvd_of_dvd hrr
      have hr_rr : r ∣ φ (r * r) := by
        rw [Nat.totient_mul_of_prime_of_dvd hr dvd_rfl]
        exact dvd_mul_right r (φ r)
      exact dvd_trans hr_rr hdvd_tot
    exact exists_prime_dvd_and_dvd_sub_one_of_not_dvd (Nat.succ_pos n) hr hr_tot hr_not_n1
  · intro r hr hrr
    have hr_n1 : r ∣ n + 1 := dvd_trans (dvd_mul_left r r) hrr
    have hr_not_n : ¬ r ∣ n := by
      intro hr_n
      have hdvd1 : r ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hr_n hr_n1
      exact Nat.Prime.not_dvd_one hr hdvd1
    have hr_tot : r ∣ φ n := by
      rw [hsol]
      have hdvd_tot : φ (r * r) ∣ φ (n + 1) := Nat.totient_dvd_of_dvd hrr
      have hr_rr : r ∣ φ (r * r) := by
        rw [Nat.totient_mul_of_prime_of_dvd hr dvd_rfl]
        exact dvd_mul_right r (φ r)
      exact dvd_trans hr_rr hdvd_tot
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [Nat.totient_zero] at hr_tot
        exact False.elim (hr_not_n ( dvd_zero r))
      · exact hpos
    exact exists_prime_dvd_and_dvd_sub_one_of_not_dvd hn_pos hr hr_tot hr_not_n

/-- Structural Classification of Shifted Prime Factors (`r ∣ p - 1`):
In any solution `φ n = φ (n + 1)`, for every prime factor `p` of `n` and every prime factor `r`
of `p - 1`, either:
1. `r * r ∣ n + 1` (`r` is a repeated prime factor of `n + 1`, the 1-prime Cunningham regime), or
2. there exists a prime factor `q > r` of `n + 1` such that `r ∣ q - 1` (`r` is a shared prime
   divisor of `p - 1` and `q - 1`, the 2-prime cototient/smooth-multiplier regime). -/
theorem erdos_1003_cunningham_or_shared_shifted_prime
    {n p r : ℕ} (hsol : φ n = φ (n + 1))
    (hp : Nat.Prime p) (hpn : p ∣ n)
    (hr : Nat.Prime r) (hrp : r ∣ p - 1) :
    r * r ∣ n + 1 ∨ ∃ q, Nat.Prime q ∧ q ∣ n + 1 ∧ r ∣ q - 1 ∧ r < q := by
  by_cases hrr : r * r ∣ n + 1
  · exact Or.inl hrr
  · right
    have hr_tot : r ∣ φ (n + 1) := by
      rw [← hsol]
      have hdvd_tot : p - 1 ∣ φ n := by
        rw [← Nat.totient_prime hp]
        exact Nat.totient_dvd_of_dvd hpn
      exact dvd_trans hrp hdvd_tot
    exact exists_prime_dvd_and_dvd_sub_one_of_not_sq_dvd (Nat.succ_pos n) hr hr_tot hrr

/-- Top-Prime Simplicity & Totient-Exclusion Theorem:
In any solution `φ n = φ (n + 1)`, if every prime factor `q` of `n * (n + 1)` satisfies `q ≤ P`
for a prime `P`, then `P` cannot divide `n` or `n + 1` to the second power (`¬ P * P ∣ n` and
`¬ P * P ∣ n + 1`), and `P` cannot divide `φ n` or `φ (n + 1)`. -/
theorem erdos_1003_top_prime_not_sq_dvd
    {n P : ℕ} (hsol : φ n = φ (n + 1)) (hP : Nat.Prime P)
    (h_max : ∀ q, Nat.Prime q → q ∣ n * (n + 1) → q ≤ P) :
    ¬ P * P ∣ n ∧ ¬ P * P ∣ n + 1 ∧ ¬ P ∣ φ n ∧ ¬ P ∣ φ (n + 1) := by
  have h_not_sq_n : ¬ P * P ∣ n := by
    intro hPP
    rcases (erdos_1003_square_factor_ascent hsol).1 P hP hPP with ⟨q, hq, hqn1, _, hlt⟩
    have hle : q ≤ P := h_max q hq (dvd_mul_of_dvd_right hqn1 n)
    omega
  have h_not_sq_n1 : ¬ P * P ∣ n + 1 := by
    intro hPP
    rcases (erdos_1003_square_factor_ascent hsol).2 P hP hPP with ⟨p, hp, hpn, _, hlt⟩
    have hle : p ≤ P := h_max p hp (dvd_mul_of_dvd_left hpn (n + 1))
    omega
  have h_not_tot_n1 : ¬ P ∣ φ (n + 1) := by
    intro hP_tot
    rcases exists_prime_dvd_and_dvd_sub_one_of_not_sq_dvd (Nat.succ_pos n) hP hP_tot h_not_sq_n1 with
      ⟨q, hq, hqn1, _, hlt⟩
    have hle : q ≤ P := h_max q hq (dvd_mul_of_dvd_right hqn1 n)
    omega
  have h_not_tot_n : ¬ P ∣ φ n := by
    rw [hsol]
    exact h_not_tot_n1
  exact ⟨h_not_sq_n, h_not_sq_n1, h_not_tot_n, h_not_tot_n1⟩

/-- Non-Totient-Closed Prime Twin-Ascent Theorem:
In any solution `φ n = φ (n + 1)` with `0 < n`, if `r` is a prime dividing `φ n` that does not
divide `n * (n + 1)`, then there exist BOTH a prime factor `p > r` of `n` with `r ∣ p - 1`
AND a prime factor `q > r` of `n + 1` with `r ∣ q - 1`. -/
theorem erdos_1003_non_closed_prime_twin_ascent
    {n r : ℕ} (hn_pos : 0 < n) (hsol : φ n = φ (n + 1))
    (hr : Nat.Prime r) (hr_tot : r ∣ φ n) (hr_not_dvd : ¬ r ∣ n * (n + 1)) :
    (∃ p, Nat.Prime p ∧ p ∣ n ∧ r ∣ p - 1 ∧ r < p) ∧
    (∃ q, Nat.Prime q ∧ q ∣ n + 1 ∧ r ∣ q - 1 ∧ r < q) := by
  have hr_not_n : ¬ r ∣ n := fun h => hr_not_dvd (dvd_mul_of_dvd_left h (n + 1))
  have hr_not_n1 : ¬ r ∣ n + 1 := fun h => hr_not_dvd (dvd_mul_of_dvd_right h n)
  refine ⟨exists_prime_dvd_and_dvd_sub_one_of_not_dvd hn_pos hr hr_tot hr_not_n,
    exists_prime_dvd_and_dvd_sub_one_of_not_dvd (Nat.succ_pos n) hr (hsol ▸ hr_tot) hr_not_n1⟩

/-- Universal Max-Prime Dichotomy & Radical-Scaling Decomposition Theorem:
In any solution `φ n = φ (n + 1)`, let `P` be the largest prime factor of `n` and `Q` be the
largest prime factor of `n + 1` with `Q ≤ P` (the case `P ≤ Q` is symmetric). Then:
1. `P` divides `n` to the first power only (`n = A * P` with `Coprime A P`), and
2. Either:
   - **Cunningham / Square-Factor Branch (`Q * Q ∣ n + 1`):** `Q^2 ∣ n + 1` and there exists a
     prime factor `p > Q` of `n` with `Q ∣ p - 1`, or
   - **Simple-Max-Prime / Strict Totient-Descent Branch (`¬ Q * Q ∣ n + 1`):** `Q` divides `n + 1`
     to the first power only (`n + 1 = B * Q` with `Coprime B Q`), and every prime factor `l` of
     `φ n` (and hence of `P - 1` and `Q - 1`) is strictly less than `Q` (`l < Q`). -/
theorem erdos_1003_max_prime_dichotomy
    {n P Q : ℕ} (hsol : φ n = φ (n + 1))
    (hP : Nat.Prime P) (hPn : P ∣ n)
    (hQ : Nat.Prime Q) (hQn1 : Q ∣ n + 1)
    (hQP : Q ≤ P)
    (hP_max : ∀ p, Nat.Prime p → p ∣ n → p ≤ P)
    (hQ_max : ∀ q, Nat.Prime q → q ∣ n + 1 → q ≤ Q) :
    (¬ P * P ∣ n ∧ ∃ A, n = A * P ∧ Nat.Coprime A P) ∧
    ((Q * Q ∣ n + 1 ∧ ∃ p, Nat.Prime p ∧ p ∣ n ∧ Q ∣ p - 1 ∧ Q < p) ∨
     (¬ Q * Q ∣ n + 1 ∧ (∀ l, Nat.Prime l → l ∣ φ n → l < Q) ∧
      ∃ B, n + 1 = B * Q ∧ Nat.Coprime B Q)) := by
  have h_all_le_P : ∀ q, Nat.Prime q → q ∣ n * (n + 1) → q ≤ P := by
    intro q hq hqdvd
    rcases hq.dvd_mul.mp hqdvd with hqn | hqn1
    · exact hP_max q hq hqn
    · exact le_trans (hQ_max q hq hqn1) hQP
  have h_not_PP : ¬ P * P ∣ n := (erdos_1003_top_prime_not_sq_dvd hsol hP h_all_le_P).1
  have hA_decomp : ∃ A, n = A * P ∧ Nat.Coprime A P := by
    rcases hPn with ⟨A, hA⟩
    have hP_not_A : ¬ P ∣ A := by
      intro hPA
      rcases hPA with ⟨k, rfl⟩
      exact h_not_PP ⟨k, by linarith⟩
    exact ⟨A, by linarith, (Nat.Prime.coprime_iff_not_dvd hP).mpr hP_not_A |>.symm⟩
  refine ⟨⟨h_not_PP, hA_decomp⟩, ?_⟩
  by_cases hQQ : Q * Q ∣ n + 1
  · left
    exact ⟨hQQ, (erdos_1003_square_factor_ascent hsol).2 Q hQ hQQ⟩
  · right
    have h_tot_lt : ∀ l, Nat.Prime l → l ∣ φ n → l < Q := by
      intro l hl hl_tot
      by_contra h_not_lt
      have hQl : Q ≤ l := Nat.le_of_not_lt h_not_lt
      have h_le_l : ∀ q, Nat.Prime q → q ∣ n + 1 → q ≤ l :=
        fun q hq hqn1 => le_trans (hQ_max q hq hqn1) hQl
      have hll : l * l ∣ n + 1 :=
        erdos_1003_sq_dvd_of_prime_dvd_totient_le hsol (Nat.succ_pos n) hl hl_tot h_le_l
      have hl_n1 : l ∣ n + 1 := dvd_trans (dvd_mul_left l l) hll
      have hlQ : l ≤ Q := hQ_max l hl hl_n1
      have h_eq : l = Q := le_antisymm hlQ hQl
      rw [h_eq] at hll
      exact hQQ hll
    have hB_decomp : ∃ B, n + 1 = B * Q ∧ Nat.Coprime B Q := by
      rcases hQn1 with ⟨B, hB⟩
      have hQ_not_B : ¬ Q ∣ B := by
        intro hQB
        rcases hQB with ⟨k, rfl⟩
        exact hQQ ⟨k, by linarith⟩
      exact ⟨B, by linarith, (Nat.Prime.coprime_iff_not_dvd hQ).mpr hQ_not_B |>.symm⟩
    exact ⟨hQQ, h_tot_lt, hB_decomp⟩

/-- Symmetric Max-Prime Dichotomy & Radical-Scaling Decomposition Theorem (`P ≤ Q` case):
In any solution `φ n = φ (n + 1)`, let `P` be the largest prime factor of `n` and `Q` be the
largest prime factor of `n + 1` with `P ≤ Q`. Then:
1. `Q` divides `n + 1` to the first power only (`n + 1 = B * Q` with `Coprime B Q`), and
2. Either:
   - **Cunningham / Square-Factor Branch (`P * P ∣ n`):** `P^2 ∣ n` and there exists a
     prime factor `q > P` of `n + 1` with `P ∣ q - 1`, or
   - **Simple-Max-Prime / Strict Totient-Descent Branch (`¬ P * P ∣ n`):** `P` divides `n`
     to the first power only (`n = A * P` with `Coprime A P`), and every prime factor `l` of
     `φ n` (and hence of `P - 1` and `Q - 1`) is strictly less than `P` (`l < P`). -/
theorem erdos_1003_max_prime_dichotomy_symm
    {n P Q : ℕ} (hsol : φ n = φ (n + 1))
    (hP : Nat.Prime P) (hPn : P ∣ n)
    (hQ : Nat.Prime Q) (hQn1 : Q ∣ n + 1)
    (hPQ : P ≤ Q)
    (hP_max : ∀ p, Nat.Prime p → p ∣ n → p ≤ P)
    (hQ_max : ∀ q, Nat.Prime q → q ∣ n + 1 → q ≤ Q) :
    (¬ Q * Q ∣ n + 1 ∧ ∃ B, n + 1 = B * Q ∧ Nat.Coprime B Q) ∧
    ((P * P ∣ n ∧ ∃ q, Nat.Prime q ∧ q ∣ n + 1 ∧ P ∣ q - 1 ∧ P < q) ∨
     (¬ P * P ∣ n ∧ (∀ l, Nat.Prime l → l ∣ φ n → l < P) ∧
      ∃ A, n = A * P ∧ Nat.Coprime A P)) := by
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at hsol
    · exact hpos
  have h_all_le_Q : ∀ q, Nat.Prime q → q ∣ n * (n + 1) → q ≤ Q := by
    intro q hq hqdvd
    rcases hq.dvd_mul.mp hqdvd with hqn | hqn1
    · exact le_trans (hP_max q hq hqn) hPQ
    · exact hQ_max q hq hqn1
  have h_not_QQ : ¬ Q * Q ∣ n + 1 := (erdos_1003_top_prime_not_sq_dvd hsol hQ h_all_le_Q).2.1
  have hB_decomp : ∃ B, n + 1 = B * Q ∧ Nat.Coprime B Q := by
    rcases hQn1 with ⟨B, hB⟩
    have hQ_not_B : ¬ Q ∣ B := by
      intro hQB
      rcases hQB with ⟨k, rfl⟩
      exact h_not_QQ ⟨k, by linarith⟩
    exact ⟨B, by linarith, (Nat.Prime.coprime_iff_not_dvd hQ).mpr hQ_not_B |>.symm⟩
  refine ⟨⟨h_not_QQ, hB_decomp⟩, ?_⟩
  by_cases hPP : P * P ∣ n
  · left
    exact ⟨hPP, (erdos_1003_square_factor_ascent hsol).1 P hP hPP⟩
  · right
    have h_tot_lt : ∀ l, Nat.Prime l → l ∣ φ n → l < P := by
      intro l hl hl_tot
      by_contra h_not_lt
      have hPl : P ≤ l := Nat.le_of_not_lt h_not_lt
      have h_le_l : ∀ p, Nat.Prime p → p ∣ n → p ≤ l :=
        fun p hp hpn => le_trans (hP_max p hp hpn) hPl
      have hll : l * l ∣ n :=
        erdos_1003_sq_dvd_of_prime_dvd_totient_le hsol.symm hn_pos hl (hsol ▸ hl_tot) h_le_l
      have hl_n : l ∣ n := dvd_trans (dvd_mul_left l l) hll
      have hlP : l ≤ P := hP_max l hl hl_n
      have h_eq : l = P := le_antisymm hlP hPl
      rw [h_eq] at hll
      exact hPP hll
    have hA_decomp : ∃ A, n = A * P ∧ Nat.Coprime A P := by
      rcases hPn with ⟨A, hA⟩
      have hP_not_A : ¬ P ∣ A := by
        intro hPA
        rcases hPA with ⟨k, rfl⟩
        exact hPP ⟨k, by linarith⟩
      exact ⟨A, by linarith, (Nat.Prime.coprime_iff_not_dvd hP).mpr hP_not_A |>.symm⟩
    exact ⟨hPP, h_tot_lt, hA_decomp⟩

/-- Exact Converse of the Cunningham / Square-Factor Branch (`Q ∣ B'` case):
If `(n, n + 1) = (A * P, B' * Q)` satisfies `φ (A * P) = φ (B' * Q)` and `A * P + 1 = B' * Q`
with `P, Q` prime, `Coprime A P`, `Q ∣ B'` (`Q^2 ∣ n + 1`), and `¬ Q ∣ φ A` (which holds
automatically whenever `P` is the unique prime factor of `n` greater than `Q`), then
`φ A ∣ φ B'` and for `k = φ B' / φ A` and `d = B' - k * A` we have:
`φ B' = k * φ A`, `P = 1 + k * Q`, `B' = k * A + d`, and `A + 1 = d * Q`. -/
theorem erdos_1003_cunningham_branch_converse
    {A B' P Q : ℕ}
    (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hcA : Nat.Coprime A P) (hQB' : Q ∣ B')
    (h_consec : A * P + 1 = B' * Q)
    (h_sol : φ (A * P) = φ (B' * Q))
    (hQ_not_phiA : ¬ Q ∣ φ A) :
    φ A ∣ φ B' ∧
    ∃ k d : ℕ, 0 < k ∧ 0 < d ∧ φ B' = k * φ A ∧
      P = 1 + k * Q ∧ B' = k * A + d ∧ A + 1 = d * Q := by
  have h_tot : φ A * (P - 1) = Q * φ B' := by
    have h1 := h_sol
    rwa [Nat.totient_mul hcA, Nat.totient_prime hP, mul_comm B' Q,
      Nat.totient_mul_of_prime_of_dvd hQ hQB'] at h1
  have hQ_dvd_prod : Q ∣ φ A * (P - 1) := h_tot ▸ dvd_mul_right Q (φ B')
  have hQ_dvd_P1 : Q ∣ P - 1 := (hQ.dvd_mul.mp hQ_dvd_prod).resolve_left hQ_not_phiA
  rcases hQ_dvd_P1 with ⟨k, hk⟩
  have hφB'_eq : φ B' = k * φ A := by
    apply Nat.eq_of_mul_eq_mul_left hQ.pos
    calc Q * φ B' = φ A * (P - 1) := h_tot.symm
      _ = φ A * (Q * k) := by rw [hk]
      _ = Q * (k * φ A) := by ring
  have hP_ge : 2 ≤ P := hP.two_le
  have hk' : P - 1 = k * Q := by rw [hk, mul_comm]
  have hP_def : P = 1 + k * Q := by omega
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hP_def; omega
    · exact hpos
  have h_expand : A + 1 + (k * A) * Q = B' * Q := by
    calc A + 1 + (k * A) * Q = A * (1 + k * Q) + 1 := by ring
      _ = A * P + 1 := by rw [← hP_def]
      _ = B' * Q := h_consec
  have hkA_lt : k * A < B' := by
    by_contra hle
    have hle' : B' ≤ k * A := Nat.le_of_not_lt hle
    have hmul : B' * Q ≤ (k * A) * Q := Nat.mul_le_mul_right Q hle'
    omega
  refine ⟨⟨k, by linarith⟩, k, B' - k * A, hk_pos, by omega, hφB'_eq, hP_def, by omega, ?_⟩
  have h_sub : (B' - k * A) * Q = B' * Q - (k * A) * Q := Nat.sub_mul B' (k * A) Q
  omega

/-- Symmetric Converse of the Cunningham / Square-Factor Branch (`P ∣ A'` case):
If `(n, n + 1) = (A' * P, B * Q)` satisfies `φ (A' * P) = φ (B * Q)` and `A' * P + 1 = B * Q`
with `0 < B`, `P, Q` prime, `P ∣ A'` (`P^2 ∣ n`), `Coprime B Q`, and `¬ P ∣ φ B` (which holds
automatically whenever `Q` is the unique prime factor of `n + 1` greater than `P`), then
`φ B ∣ φ A'` and for `k = φ A' / φ B` and `d = A' - k * B` we have:
`φ A' = k * φ B`, `Q = 1 + k * P`, `A' = k * B + d`, and `B = d * P + 1`. -/
theorem erdos_1003_cunningham_branch_converse_symm
    {A' B P Q : ℕ} (hB_pos : 0 < B)
    (hP : Nat.Prime P) (hQ : Nat.Prime Q)
    (hPA' : P ∣ A') (hcB : Nat.Coprime B Q)
    (h_consec : A' * P + 1 = B * Q)
    (h_sol : φ (A' * P) = φ (B * Q))
    (hP_not_phiB : ¬ P ∣ φ B) :
    φ B ∣ φ A' ∧
    ∃ k d : ℕ, 0 < k ∧ 0 < d ∧ φ A' = k * φ B ∧
      Q = 1 + k * P ∧ A' = k * B + d ∧ B = d * P + 1 := by
  have h_tot : P * φ A' = φ B * (Q - 1) := by
    have h1 := h_sol
    rwa [mul_comm A' P, Nat.totient_mul_of_prime_of_dvd hP hPA',
      Nat.totient_mul hcB, Nat.totient_prime hQ] at h1
  have hP_dvd_prod : P ∣ φ B * (Q - 1) := h_tot ▸ dvd_mul_right P (φ A')
  have hP_dvd_Q1 : P ∣ Q - 1 := (hP.dvd_mul.mp hP_dvd_prod).resolve_left hP_not_phiB
  rcases hP_dvd_Q1 with ⟨k, hk⟩
  have hφA'_eq : φ A' = k * φ B := by
    apply Nat.eq_of_mul_eq_mul_left hP.pos
    calc P * φ A' = φ B * (Q - 1) := h_tot
      _ = φ B * (P * k) := by rw [hk]
      _ = P * (k * φ B) := by ring
  have hQ_ge : 2 ≤ Q := hQ.two_le
  have hk' : Q - 1 = k * P := by rw [hk, mul_comm]
  have hQ_def : Q = 1 + k * P := by omega
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hQ_def; omega
    · exact hpos
  have h_expand : A' * P + 1 = B + (k * B) * P := by
    calc A' * P + 1 = B * Q := h_consec
      _ = B * (1 + k * P) := by rw [hQ_def]
      _ = B + (k * B) * P := by ring
  have hkB_lt : k * B < A' := by
    by_contra hle
    have hle' : A' ≤ k * B := Nat.le_of_not_lt hle
    have hP_ge2 : 2 ≤ P := hP.two_le
    rcases Nat.eq_or_lt_of_le hle' with h_eq | h_lt
    · rw [h_eq] at h_expand
      have hB1 : B = 1 := by omega
      have hA'_eq : A' = k := by rw [h_eq, hB1, mul_one]
      have hφA'_self : φ A' = A' := by
        rw [hφA'_eq, hB1, Nat.totient_one, mul_one, hA'_eq]
      have hA'_pos : 0 < A' := by omega
      have hP_le_A' : P ≤ A' := Nat.le_of_dvd hA'_pos hPA'
      have h_lt_self : φ A' < A' := Nat.totient_lt A' (by omega)
      omega
    · have h_diff : 1 * P ≤ (k * B - A') * P := Nat.mul_le_mul_right P (by omega)
      rw [Nat.sub_mul] at h_diff
      omega
  refine ⟨⟨k, by linarith⟩, k, A' - k * B, hk_pos, by omega, hφA'_eq, hQ_def, by omega, ?_⟩
  have h_sub : (A' - k * B) * P = A' * P - (k * B) * P := Nat.sub_mul A' (k * B) P
  omega

/-- Universal Submultiplicativity Upper Bound for Euler's Totient Function:
For all `x, y : ℕ`, `φ (x * y) ≤ φ x * y`. -/
lemma totient_mul_le (x y : ℕ) : φ (x * y) ≤ φ x * y := by
  induction y using Nat.recOnMul generalizing x with
  | zero => simp
  | one => simp
  | prime p hp =>
    by_cases hpx : p ∣ x
    · rw [mul_comm x p, Nat.totient_mul_of_prime_of_dvd hp hpx, mul_comm]
    · have hcop : Nat.Coprime x p := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpx |>.symm
      rw [Nat.totient_mul hcop, Nat.totient_prime hp]
      exact Nat.mul_le_mul_left (φ x) (Nat.sub_le p 1)
  | mul a b ha hb =>
    calc φ (x * (a * b)) = φ (x * a * b) := by rw [mul_assoc]
      _ ≤ φ (x * a) * b := hb (x * a)
      _ ≤ (φ x * a) * b := Nat.mul_le_mul_right b (ha x)
      _ = φ x * (a * b) := by rw [mul_assoc]

/-- Uniqueness of Solutions with `n + 1` Prime:
In `φ n = φ (n + 1)`, `n + 1` is prime if and only if `n = 1` (`φ 1 = φ 2 = 1`). -/
theorem erdos_1003_unique_succ_prime {n : ℕ} :
    (φ n = φ (n + 1) ∧ Nat.Prime (n + 1)) ↔ n = 1 := by
  constructor
  · rintro ⟨hsol, hp⟩
    rw [Nat.totient_prime hp, Nat.add_sub_cancel] at hsol
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact False.elim (Nat.not_prime_one hp)
    · rcases Nat.eq_or_lt_of_le hpos with h1 | hgt1
      · exact h1.symm
      · have hlt : φ n < n := Nat.totient_lt n hgt1
        omega
  · rintro rfl
    exact ⟨rfl, Nat.prime_two⟩

/-- Uniqueness of Prime Solutions to `φ n = φ (n + 1)`:
`n` is a prime solution to `φ n = φ (n + 1)` if and only if `n = 3` (`φ 3 = φ 4 = 2`). -/
theorem erdos_1003_unique_prime {n : ℕ} :
    (φ n = φ (n + 1) ∧ Nat.Prime n) ↔ n = 3 := by
  constructor
  · rintro ⟨hsol, hp⟩
    have hn_ge2 : 2 ≤ n := hp.two_le
    by_cases h2 : 2 ∣ n
    · have h_eq2 : n = 2 := (Nat.Prime.eq_one_or_self_of_dvd hp 2 h2).resolve_left (by omega) |>.symm
      subst h_eq2
      revert hsol; decide
    · have h2_n1 : 2 ∣ n + 1 := by omega
      rcases h2_n1 with ⟨k, hk⟩
      have h_le : φ (n + 1) ≤ k := by
        rw [hk]
        simpa using totient_mul_le 2 k
      rw [← hsol, Nat.totient_prime hp] at h_le
      omega
  · rintro rfl
    exact ⟨rfl, Nat.prime_three⟩

/-- Universal Density Upper Bound (`2 * φ n ≤ n + 1`):
For every solution `φ n = φ (n + 1)`, we have `2 * φ n ≤ n + 1`, and if `2 ∣ n` then
`2 * φ n ≤ n`. -/
theorem erdos_1003_two_mul_totient_le_succ {n : ℕ} (hsol : φ n = φ (n + 1)) :
    2 * φ n ≤ n + 1 ∧ (2 ∣ n → 2 * φ n ≤ n) := by
  have h_even : 2 ∣ n → 2 * φ n ≤ n := by
    rintro ⟨k, rfl⟩
    have hle : φ (2 * k) ≤ k := by simpa using totient_mul_le 2 k
    omega
  refine ⟨?_, h_even⟩
  by_cases h2 : 2 ∣ n
  · have h := h_even h2
    omega
  · have h2_n1 : 2 ∣ n + 1 := by omega
    rcases h2_n1 with ⟨k, hk⟩
    have hle : φ (n + 1) ≤ k := by
      rw [hk]
      simpa using totient_mul_le 2 k
    rw [← hsol] at hle
    omega

/-- Odd Prime-Power Classification & Obstruction Theorem:
Suppose `φ n = φ (n + 1)`, `p` is an odd prime (`p ≠ 2`), `0 < k`, and every prime factor of `k`
divides `p`:
1. `n = p * k` holds if and only if `n = 3` (`p = 3` and `k = 1`).
2. `n + 1 = p * k` is impossible (`n + 1` can never be an odd prime power for `n ≥ 1`). -/
theorem erdos_1003_odd_prime_power_iff {n p k : ℕ}
    (hsol : φ n = φ (n + 1)) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hk_pos : 0 < k)
    (hk : ∀ l, Nat.Prime l → l ∣ k → l ∣ p) :
    (n = p * k → n = 3 ∧ p = 3 ∧ k = 1) ∧ n + 1 ≠ p * k := by
  have hp_ge3 : 3 ≤ p := by
    have h2 : 2 ≤ p := hp.two_le
    omega
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
  have htot_pk : φ ((q + 3) * k) = (q + 2) * k := by
    rw [totient_mul_eq_mul_of_prime_dvd hk, Nat.totient_prime hp]
    rfl
  rcases erdos_1003_two_mul_totient_le_succ hsol with ⟨hle_succ, hle_even⟩
  refine ⟨?_, ?_⟩
  · intro hn
    rw [hn, htot_pk] at hle_succ
    have hq0 : q = 0 := by nlinarith
    have hk1 : k = 1 := by nlinarith
    exact ⟨by rw [hn, hq0, hk1], by omega, hk1⟩
  · intro hn1
    have h2_not_pk : ¬ 2 ∣ (q + 3) * k := by
      intro h2pk
      rcases Nat.prime_two.dvd_mul.mp h2pk with h2p | h2k
      · have h_eq : 2 = q + 3 := (Nat.Prime.eq_one_or_self_of_dvd hp 2 h2p).resolve_left (by omega)
        omega
      · have h2p := hk 2 Nat.prime_two h2k
        have h_eq : 2 = q + 3 := (Nat.Prime.eq_one_or_self_of_dvd hp 2 h2p).resolve_left (by omega)
        omega
    have h2_not_n1 : ¬ 2 ∣ n + 1 := hn1 ▸ h2_not_pk
    have h2_n : 2 ∣ n := by omega
    have hle := hle_even h2_n
    rw [hsol, hn1, htot_pk] at hle
    nlinarith

/-- Explicit Prime-Power (`p ^ a`) Obstruction Corollary:
In any solution `φ n = φ (n + 1)` with `p` an odd prime (`p ≠ 2`) and `1 ≤ a`,
`n = p ^ a` implies `n = 3` (`p = 3, a = 1`), and `n + 1 ≠ p ^ a`. -/
theorem erdos_1003_odd_prime_pow_obstruction {n p a : ℕ}
    (hsol : φ n = φ (n + 1)) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (ha : 1 ≤ a) :
    (n = p ^ a → n = 3 ∧ p = 3 ∧ a = 1) ∧ n + 1 ≠ p ^ a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hpow : p ^ (b + 1) = p * p ^ b := pow_succ' p b
  have hk_pos : 0 < p ^ b := pow_pos hp.pos b
  have hk : ∀ l, Nat.Prime l → l ∣ p ^ b → l ∣ p :=
    fun _ hl hdvd => hl.dvd_of_dvd_pow hdvd
  rcases erdos_1003_odd_prime_power_iff hsol hp hp_odd hk_pos hk with ⟨h_n, h_n1⟩
  refine ⟨?_, ?_⟩
  · intro hn
    rw [hpow] at hn
    rcases h_n hn with ⟨hn3, hp3, hpb1⟩
    have hb0 : b = 0 := by
      rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · rfl
      · have hgt1 : 1 < p ^ b := Nat.one_lt_pow (by omega) hp.one_lt
        omega
    exact ⟨hn3, hp3, by omega⟩
  · rw [hpow]
    exact h_n1

/-- Divisibility Hierarchy for `2`-Smooth Numbers:
If `0 < u < v` and every prime factor of `u` and `v` is `2`, then `2 * u ∣ v`. -/
lemma two_mul_dvd_of_lt_of_prime_dvd_two {u v : ℕ} (hu_pos : 0 < u) (huv : u < v)
    (hu : ∀ l, Nat.Prime l → l ∣ u → l = 2)
    (hv : ∀ l, Nat.Prime l → l ∣ v → l = 2) :
    2 * u ∣ v := by
  induction u using Nat.strong_induction_on generalizing v with
  | h u ih =>
    rcases Nat.eq_or_lt_of_le hu_pos with rfl | hu_gt1
    · have hv_ne1 : v ≠ 1 := by omega
      have hpv : Nat.Prime v.minFac := Nat.minFac_prime hv_ne1
      have hdvd : v.minFac ∣ v := Nat.minFac_dvd v
      have heq2 : v.minFac = 2 := hv v.minFac hpv hdvd
      change 2 * 1 ∣ v
      rw [mul_one, ← heq2]
      exact hdvd
    · have hu_ne1 : u ≠ 1 := by omega
      have hpu : Nat.Prime u.minFac := Nat.minFac_prime hu_ne1
      have hdvdu : u.minFac ∣ u := Nat.minFac_dvd u
      have hu2 : 2 ∣ u := hu u.minFac hpu hdvdu ▸ hdvdu
      have hv_ne1 : v ≠ 1 := by omega
      have hpv : Nat.Prime v.minFac := Nat.minFac_prime hv_ne1
      have hdvdv : v.minFac ∣ v := Nat.minFac_dvd v
      have hv2 : 2 ∣ v := hv v.minFac hpv hdvdv ▸ hdvdv
      rcases hu2 with ⟨u', rfl⟩
      rcases hv2 with ⟨v', rfl⟩
      have hu'_pos : 0 < u' := by omega
      have hu'_lt_u : u' < 2 * u' := by omega
      have hu'_lt_v' : u' < v' := by omega
      have hu' : ∀ l, Nat.Prime l → l ∣ u' → l = 2 :=
        fun l hl hd => hu l hl (dvd_mul_of_dvd_right hd 2)
      have hv' : ∀ l, Nat.Prime l → l ∣ v' → l = 2 :=
        fun l hl hd => hv l hl (dvd_mul_of_dvd_right hd 2)
      rcases ih u' hu'_lt_u hu'_pos hu'_lt_v' hu' hv' with ⟨k, hk⟩
      exact ⟨k, by linarith⟩

/-- Multiplicative Congruence Lemma (`d ∣ u - 1` from prime factors):
If `0 < u` and every prime factor `q` of `u` satisfies `d ∣ q - 1`, then `d ∣ u - 1`. -/
lemma dvd_sub_one_of_prime_dvd_sub_one {d u : ℕ} (hu_pos : 0 < u)
    (h : ∀ q, Nat.Prime q → q ∣ u → d ∣ q - 1) :
    d ∣ u - 1 := by
  induction u using Nat.recOnMul with
  | zero => omega
  | one => simp
  | prime q hq => exact h q hq dvd_rfl
  | mul a b ha hb =>
    have ha_pos : 0 < a := Nat.pos_of_mul_pos_right hu_pos
    have hb_pos : 0 < b := Nat.pos_of_mul_pos_left hu_pos
    have hda : d ∣ a - 1 := ha ha_pos (fun q hq hqa => h q hq (dvd_mul_of_dvd_left hqa b))
    have hdb : d ∣ b - 1 := hb hb_pos (fun q hq hqb => h q hq (dvd_mul_of_dvd_right hqb a))
    have h_decomp : a * b - 1 = a * (b - 1) + (a - 1) := by
      have hb1 : (b - 1) + 1 = b := Nat.sub_add_cancel hb_pos
      have hab : a * (b - 1) + a = a * b := by
        calc a * (b - 1) + a = a * ((b - 1) + 1) := by ring
          _ = a * b := by rw [hb1]
      omega
    rw [h_decomp]
    exact dvd_add (dvd_mul_of_dvd_right hdb a) hda

/-- Unconditional Power-of-Two Obstruction Theorem (`n ≠ 2 * k` for `2`-smooth `k`):
No positive power of `2` (`n = 2 * k` where `0 < k` and every prime factor of `k` divides `2`,
i.e., `n = 2 ^ a` with `a ≥ 1`) can satisfy `φ n = φ (n + 1)` (ruling out Lehmer counterexamples
of the form `n + 1 = 2 ^ a + 1` unconditionally). -/
theorem erdos_1003_even_power_obstruction {n k : ℕ}
    (hsol : φ n = φ (n + 1)) (hk_pos : 0 < k)
    (hk : ∀ l, Nat.Prime l → l ∣ k → l ∣ 2) :
    n ≠ 2 * k := by
  intro hn
  have htot_n : φ n = k := by
    rw [hn, totient_mul_eq_mul_of_prime_dvd hk, Nat.totient_two, one_mul]
  have hn_eq_2phi : n = 2 * φ (n + 1) := by omega
  have hn_smooth : ∀ p, Nat.Prime p → p ∣ n → p < 3 := by
    intro p hp hpn
    rw [hn] at hpn
    have hp2 : p ∣ 2 := by
      rcases hp.dvd_mul.mp hpn with h1 | h2
      · exact h1
      · exact hk p hp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp2
    omega
  rcases erdos_1003_smooth_totient_and_shifted_prime_of_smooth hsol.symm (by omega) hn_smooth with
    ⟨_, h_shifted, h_sqfree⟩
  have hn1_ne1 : n + 1 ≠ 1 := by omega
  set q := (n + 1).minFac
  have hq : Nat.Prime q := Nat.minFac_prime hn1_ne1
  have hqn1 : q ∣ n + 1 := Nat.minFac_dvd (n + 1)
  rcases hqn1 with ⟨u, hu_eq⟩
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | hpos
    · omega
    · exact hpos
  have hq_not_sq : ¬ q * q ∣ n + 1 := by
    intro hqq
    have hlt3 : q < 3 := h_sqfree q hq hqq
    have hge2 : 2 ≤ q := hq.two_le
    have hq2 : q = 2 := by omega
    have h2_n1 : 2 ∣ n + 1 := hq2 ▸ Nat.minFac_dvd (n + 1)
    omega
  have hq_not_u : ¬ q ∣ u := by
    intro hqu
    rcases hqu with ⟨m, rfl⟩
    exact hq_not_sq ⟨m, by linarith⟩
  have hcop_qu : Nat.Coprime q u := (Nat.Prime.coprime_iff_not_dvd hq).mpr hq_not_u
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hq_smooth : ∀ l, Nat.Prime l → l ∣ q - 1 → l = 2 := by
    intro l hl hdvd
    have hlt3 := h_shifted q hq (Nat.minFac_dvd (n + 1)) l hl hdvd
    have hge2 := hl.two_le
    omega
  have hu_mod : 2 * (q - 1) ∣ u - 1 := by
    apply dvd_sub_one_of_prime_dvd_sub_one hu_pos
    intro q' hq' hq'u
    have hq'n1 : q' ∣ n + 1 := hu_eq ▸ dvd_mul_of_dvd_right hq'u q
    have hq_le_q' : q ≤ q' := Nat.minFac_le_of_dvd hq'.two_le hq'n1
    have hq_ne_q' : q ≠ q' := by
      rintro rfl
      exact hq_not_u hq'u
    have hlt_sub : q - 1 < q' - 1 := by omega
    have hq'_smooth : ∀ l, Nat.Prime l → l ∣ q' - 1 → l = 2 := by
      intro l hl hdvd
      have hlt3 := h_shifted q' hq' hq'n1 l hl hdvd
      have hge2 := hl.two_le
      omega
    exact two_mul_dvd_of_lt_of_prime_dvd_two hq1_pos hlt_sub hq_smooth hq'_smooth
  have hdvd_n : 2 * (q - 1) ∣ n := by
    rw [hn_eq_2phi, hu_eq, Nat.totient_mul hcop_qu, Nat.totient_prime hq]
    exact ⟨φ u, by ring⟩
  rcases hu_mod with ⟨m₁, hm₁⟩
  rcases hdvd_n with ⟨m₂, hm₂⟩
  have hn_eq : (q - 1) * (2 * m₂) = (q - 1) * (2 * (q * m₁) + 1) := by
    have hu1 : (u - 1) + 1 = u := Nat.sub_add_cancel hu_pos
    have hqu : q * (u - 1) + q = n + 1 := by
      calc q * (u - 1) + q = q * ((u - 1) + 1) := by ring
        _ = q * u := by rw [hu1]
        _ = n + 1 := hu_eq.symm
    have hq_ge2 : 2 ≤ q := hq.two_le
    calc (q - 1) * (2 * m₂) = 2 * (q - 1) * m₂ := by ring
      _ = n := hm₂.symm
      _ = q * (u - 1) + (q - 1) := by omega
      _ = q * (2 * (q - 1) * m₁) + (q - 1) := by rw [hm₁]
      _ = (q - 1) * (2 * (q * m₁) + 1) := by ring
  have h_even_odd : 2 * m₂ = 2 * (q * m₁) + 1 := Nat.eq_of_mul_eq_mul_left hq1_pos hn_eq
  omega

/-- Complete Prime-Power Uniqueness Theorem for `φ n = φ (n + 1)`:
For ANY prime `p` (even or odd!) and ANY exponent `a ≥ 1`, `n = p ^ a` is a solution to
`φ n = φ (n + 1)` if and only if `n = 3` (`p = 3` and `a = 1`). -/
theorem erdos_1003_prime_pow_iff {n p a : ℕ}
    (hp : Nat.Prime p) (ha : 1 ≤ a) :
    (φ n = φ (n + 1) ∧ n = p ^ a) ↔ (n = 3 ∧ p = 3 ∧ a = 1) := by
  constructor
  · rintro ⟨hsol, hn⟩
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      rw [pow_succ' 2 b] at hn
      have hk_pos : 0 < 2 ^ b := pow_pos (by omega) b
      have hk : ∀ l, Nat.Prime l → l ∣ 2 ^ b → l ∣ 2 :=
        fun _ hl hdvd => hl.dvd_of_dvd_pow hdvd
      exact False.elim (erdos_1003_even_power_obstruction hsol hk_pos hk hn)
    · exact (erdos_1003_odd_prime_pow_obstruction hsol hp hp2 ha).1 hn
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Fermat Prefix-Forced-Prime Step Theorem for `n + 1 = 2 * k`:
If `φ n = φ (n + 1)` where `n + 1 = 2 * k` (`0 < k`, `k` `2`-smooth), and `n = a * u` with
`2 * φ a = a + 1` and `1 < u`, then the smallest prime factor `q = u.minFac` of `u` MUST satisfy
`q = a + 2` (so `a + 2` is prime!), `n = (a * (a + 2)) * (u / (a + 2))`, and
`2 * φ (a * (a + 2)) = a * (a + 2) + 1`. -/
theorem erdos_1003_fermat_prefix_step {n k a u : ℕ}
    (hsol : φ n = φ (n + 1)) (_hk_pos : 0 < k)
    (hk : ∀ l, Nat.Prime l → l ∣ k → l ∣ 2)
    (hn1 : n + 1 = 2 * k) (hn_eq : n = a * u)
    (ha : 2 * φ a = a + 1) (hu_gt1 : 1 < u) :
    Nat.Prime (a + 2) ∧ u.minFac = a + 2 ∧
    2 * φ (a * (a + 2)) = a * (a + 2) + 1 ∧
    ∃ w, 0 < w ∧ u = (a + 2) * w ∧ n = (a * (a + 2)) * w := by
  have htot_n1 : φ (n + 1) = k := by
    rw [hn1, totient_mul_eq_mul_of_prime_dvd hk, Nat.totient_two, one_mul]
  have hn1_eq_2phi : n + 1 = 2 * φ n := by omega
  have hn1_smooth : ∀ p, Nat.Prime p → p ∣ n + 1 → p < 3 := by
    intro p hp hpn1
    rw [hn1] at hpn1
    have hp2 : p ∣ 2 := by
      rcases hp.dvd_mul.mp hpn1 with h1 | h2
      · exact h1
      · exact hk p hp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp2
    omega
  rcases erdos_1003_smooth_totient_and_shifted_prime_of_smooth hsol (by omega) hn1_smooth with
    ⟨_, h_shifted, h_sqfree⟩
  have h_not_sq : ∀ p, Nat.Prime p → ¬ p * p ∣ n := by
    intro p hp hpp
    have hlt3 : p < 3 := h_sqfree p hp hpp
    have hge2 : 2 ≤ p := hp.two_le
    have hp2 : p = 2 := by omega
    have h2_n : 2 ∣ n := hp2 ▸ dvd_trans (dvd_mul_right p p) hpp
    omega
  set q := u.minFac
  have hu_ne1 : u ≠ 1 := by omega
  have hq : Nat.Prime q := Nat.minFac_prime hu_ne1
  have hqu : q ∣ u := Nat.minFac_dvd u
  rcases hqu with ⟨w, hw_eq⟩
  have hw_pos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · rw [mul_zero] at hw_eq
      omega
    · exact hpos
  have hcop_au : Nat.Coprime a u := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpu
    exact h_not_sq p hp (hn_eq ▸ mul_dvd_mul hpa hpu)
  have hq_not_w : ¬ q ∣ w := by
    intro hqw
    exact h_not_sq q hq (hn_eq ▸ dvd_mul_of_dvd_right (hw_eq ▸ mul_dvd_mul_left q hqw) a)
  have hcop_qw : Nat.Coprime q w := (Nat.Prime.coprime_iff_not_dvd hq).mpr hq_not_w
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hqn : q ∣ n := hn_eq ▸ dvd_mul_of_dvd_right ⟨w, hw_eq⟩ a
  have hq_smooth : ∀ l, Nat.Prime l → l ∣ q - 1 → l = 2 := by
    intro l hl hdvd
    have hlt3 := h_shifted q hq hqn l hl hdvd
    have hge2 := hl.two_le
    omega
  have hw_mod : 2 * (q - 1) ∣ w - 1 := by
    apply dvd_sub_one_of_prime_dvd_sub_one hw_pos
    intro q' hq' hq'w
    have hq'u : q' ∣ u := hw_eq ▸ dvd_mul_of_dvd_right hq'w q
    have hq'n : q' ∣ n := hn_eq ▸ dvd_mul_of_dvd_right hq'u a
    have hq_le_q' : q ≤ q' := Nat.minFac_le_of_dvd hq'.two_le hq'u
    have hq_ne_q' : q ≠ q' := by
      rintro rfl
      exact hq_not_w hq'w
    have hlt_sub : q - 1 < q' - 1 := by omega
    have hq'_smooth : ∀ l, Nat.Prime l → l ∣ q' - 1 → l = 2 := by
      intro l hl hdvd
      have hlt3 := h_shifted q' hq' hq'n l hl hdvd
      have hge2 := hl.two_le
      omega
    exact two_mul_dvd_of_lt_of_prime_dvd_two hq1_pos hlt_sub hq_smooth hq'_smooth
  have hn1_tot : n + 1 = (a + 1) * (q - 1) * φ w := by
    calc n + 1 = 2 * φ n := hn1_eq_2phi
      _ = 2 * φ (a * (q * w)) := by rw [hn_eq, hw_eq]
      _ = 2 * (φ a * φ (q * w)) := by rw [Nat.totient_mul (hw_eq ▸ hcop_au)]
      _ = (2 * φ a) * (φ q * φ w) := by rw [Nat.totient_mul hcop_qw]; ring
      _ = (a + 1) * (q - 1) * φ w := by rw [ha, Nat.totient_prime hq]; ring
  have hdvd_n1 : 2 * (q - 1) ∣ n + 1 := by
    rw [hn1_tot, ← ha]
    exact ⟨φ a * φ w, by ring⟩
  have ha_odd : ∃ m_a, a = 2 * m_a + 1 := by
    refine ⟨a / 2, ?_⟩
    have h_not_even : ¬ 2 ∣ a := by
      intro h2a
      have h2n : 2 ∣ n := hn_eq ▸ dvd_mul_of_dvd_left h2a u
      omega
    omega
  rcases ha_odd with ⟨m_a, hm_a⟩
  rcases hw_mod with ⟨m₁, hm₁⟩
  rcases hdvd_n1 with ⟨m₂, hm₂⟩
  have hsum_eq : (q - 1) + (a + 1) + 2 * (q - 1) * (a * q * m₁ + m_a) = 2 * (q - 1) * m₂ := by
    have hw1 : (w - 1) + 1 = w := Nat.sub_add_cancel hw_pos
    have hqw : q * (w - 1) + q = u := by
      calc q * (w - 1) + q = q * ((w - 1) + 1) := by ring
        _ = q * w := by rw [hw1]
        _ = u := hw_eq.symm
    have haqu : a * q * (w - 1) + a * q = n := by
      calc a * q * (w - 1) + a * q = a * (q * (w - 1) + q) := by ring
        _ = a * u := by rw [hqw]
        _ = n := hn_eq.symm
    have hq1 : (q - 1) + 1 = q := Nat.sub_add_cancel (by omega)
    have haq_decomp : a * q = 2 * (q - 1) * m_a + (q - 1) + a := by
      calc a * q = (2 * m_a + 1) * ((q - 1) + 1) := by rw [← hm_a, hq1]
        _ = 2 * (q - 1) * m_a + (q - 1) + (2 * m_a + 1) := by ring
        _ = 2 * (q - 1) * m_a + (q - 1) + a := by rw [← hm_a]
    calc (q - 1) + (a + 1) + 2 * (q - 1) * (a * q * m₁ + m_a)
      _ = a * q * (2 * (q - 1) * m₁) + (2 * (q - 1) * m_a + (q - 1) + a) + 1 := by ring
      _ = a * q * (w - 1) + a * q + 1 := by rw [← hm₁, ← haq_decomp]
      _ = n + 1 := by rw [haqu]
      _ = 2 * (q - 1) * m₂ := hm₂
  have hdvd_sum : 2 * (q - 1) ∣ (q - 1) + (a + 1) := by
    have hdvd1 : 2 * (q - 1) ∣ (q - 1) + (a + 1) + 2 * (q - 1) * (a * q * m₁ + m_a) :=
      ⟨m₂, hsum_eq⟩
    exact (Nat.dvd_add_left (dvd_mul_right (2 * (q - 1)) (a * q * m₁ + m_a))).mp hdvd1
  have hq_eq_a2 : q = a + 2 := by
    rcases lt_trichotomy (q - 1) (a + 1) with hlt | heq | hgt
    · have ha1_smooth : ∀ l, Nat.Prime l → l ∣ a + 1 → l = 2 := by
        intro l hl hdvd
        have hdvd_n1' : l ∣ n + 1 := hn1_tot ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd (q - 1)) (φ w)
        have hlt3 := hn1_smooth l hl hdvd_n1'
        have hge2 := hl.two_le
        omega
      have hdvd_a1 : 2 * (q - 1) ∣ a + 1 :=
        two_mul_dvd_of_lt_of_prime_dvd_two hq1_pos hlt hq_smooth ha1_smooth
      rcases hdvd_a1 with ⟨m₃, hm₃⟩
      rcases hdvd_sum with ⟨m₄, hm₄⟩
      have h_mul : (q - 1) * (2 * m₄) = (q - 1) * (2 * m₃ + 1) := by
        calc (q - 1) * (2 * m₄) = 2 * (q - 1) * m₄ := by ring
          _ = (q - 1) + (a + 1) := hm₄.symm
          _ = (q - 1) + 2 * (q - 1) * m₃ := by rw [hm₃]
          _ = (q - 1) * (2 * m₃ + 1) := by ring
      have h_contra := Nat.eq_of_mul_eq_mul_left hq1_pos h_mul
      omega
    · omega
    · have hle := Nat.le_of_dvd (by omega) hdvd_sum
      omega
  have hcop_aq : Nat.Coprime a q := Nat.Coprime.coprime_dvd_right ⟨w, hw_eq⟩ hcop_au
  have hq_sub1 : q - 1 = a + 1 := by omega
  have htot_aq : 2 * φ (a * (a + 2)) = a * (a + 2) + 1 := by
    rw [← hq_eq_a2, Nat.totient_mul hcop_aq, Nat.totient_prime hq]
    calc 2 * (φ a * (q - 1)) = (2 * φ a) * (q - 1) := by ring
      _ = (a + 1) * (a + 1) := by rw [ha, hq_sub1]
      _ = a * (a + 2) + 1 := by ring
      _ = a * q + 1 := by rw [hq_eq_a2]
  refine ⟨hq_eq_a2 ▸ hq, hq_eq_a2, htot_aq, w, hw_pos, hq_eq_a2 ▸ hw_eq, ?_⟩
  rw [← hq_eq_a2, hn_eq, hw_eq, mul_assoc]

/-- Complete Fermat-Number Classification for `n + 1 = 2 * k` (`k` `2`-smooth):
If `φ n = φ (n + 1)` and `n + 1 = 2 * k` where `0 < k` and every prime factor of `k` divides `2`,
then `n` is one of the 6 known Fermat-product solutions `1, 3, 15, 255, 65535, 4294967295`. -/
theorem erdos_1003_succ_even_power_classification {n k : ℕ}
    (hsol : φ n = φ (n + 1)) (hk_pos : 0 < k)
    (hk : ∀ l, Nat.Prime l → l ∣ k → l ∣ 2)
    (hn1 : n + 1 = 2 * k) :
    n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295 := by
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [Nat.totient_zero, zero_add, Nat.totient_one] at hsol
      omega
    · exact hpos
  rcases Nat.eq_or_lt_of_le hn_pos with rfl | hn_gt1
  · exact Or.inl rfl
  · have h0 : n = 1 * n := (one_mul n).symm
    have ha0 : 2 * φ 1 = 1 + 1 := rfl
    rcases erdos_1003_fermat_prefix_step hsol hk_pos hk hn1 h0 ha0 hn_gt1 with
      ⟨_, _, ha1, u₁, hu₁_pos, _, hn_eq1⟩
    have h_a1 : 1 * (1 + 2) = 3 := rfl
    rw [h_a1] at ha1 hn_eq1
    rcases Nat.eq_or_lt_of_le hu₁_pos with rfl | hu₁_gt1
    · exact Or.inr (Or.inl hn_eq1)
    · rcases erdos_1003_fermat_prefix_step hsol hk_pos hk hn1 hn_eq1 ha1 hu₁_gt1 with
        ⟨_, _, ha2, u₂, hu₂_pos, _, hn_eq2⟩
      have h_a2 : 3 * (3 + 2) = 15 := rfl
      rw [h_a2] at ha2 hn_eq2
      rcases Nat.eq_or_lt_of_le hu₂_pos with rfl | hu₂_gt1
      · exact Or.inr (Or.inr (Or.inl hn_eq2))
      · rcases erdos_1003_fermat_prefix_step hsol hk_pos hk hn1 hn_eq2 ha2 hu₂_gt1 with
          ⟨_, _, ha3, u₃, hu₃_pos, _, hn_eq3⟩
        have h_a3 : 15 * (15 + 2) = 255 := rfl
        rw [h_a3] at ha3 hn_eq3
        rcases Nat.eq_or_lt_of_le hu₃_pos with rfl | hu₃_gt1
        · exact Or.inr (Or.inr (Or.inr (Or.inl hn_eq3)))
        · rcases erdos_1003_fermat_prefix_step hsol hk_pos hk hn1 hn_eq3 ha3 hu₃_gt1 with
            ⟨_, _, ha4, u₄, hu₄_pos, _, hn_eq4⟩
          have h_a4 : 255 * (255 + 2) = 65535 := rfl
          rw [h_a4] at ha4 hn_eq4
          rcases Nat.eq_or_lt_of_le hu₄_pos with rfl | hu₄_gt1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn_eq4))))
          · rcases erdos_1003_fermat_prefix_step hsol hk_pos hk hn1 hn_eq4 ha4 hu₄_gt1 with
              ⟨_, _, ha5, u₅, hu₅_pos, _, hn_eq5⟩
            have h_a5 : 65535 * (65535 + 2) = 4294967295 := rfl
            rw [h_a5] at ha5 hn_eq5
            rcases Nat.eq_or_lt_of_le hu₅_pos with rfl | hu₅_gt1
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hn_eq5))))
            · rcases erdos_1003_fermat_prefix_step hsol hk_pos hk hn1 hn_eq5 ha5 hu₅_gt1 with
                ⟨hp_F5, _, _, _⟩
              have hdvd_F5 : 641 ∣ 4294967295 + 2 := ⟨6700417, rfl⟩
              rcases hp_F5.eq_one_or_self_of_dvd 641 hdvd_F5 with h | h <;>
                exact absurd h (by decide)

/-- Complete Shifted-Prime-Power Classification Theorem for `φ n = φ (n + 1)`:
For ANY prime `p` (even or odd!) and ANY exponent `a ≥ 1`, `n + 1 = p ^ a` is a solution to
`φ n = φ (n + 1)` if and only if `p = 2` and `(n, a)` is one of the 6 Fermat solutions
`(1, 1), (3, 2), (15, 4), (255, 8), (65535, 16), (4294967295, 32)`. -/
theorem erdos_1003_succ_prime_pow_iff {n p a : ℕ}
    (hp : Nat.Prime p) (ha : 1 ≤ a) :
    (φ n = φ (n + 1) ∧ n + 1 = p ^ a) ↔
    (p = 2 ∧ ((n = 1 ∧ a = 1) ∨ (n = 3 ∧ a = 2) ∨ (n = 15 ∧ a = 4) ∨
      (n = 255 ∧ a = 8) ∨ (n = 65535 ∧ a = 16) ∨ (n = 4294967295 ∧ a = 32))) := by
  constructor
  · rintro ⟨hsol, hn1⟩
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      subst hb
      have hn1_mul : n + 1 = 2 * 2 ^ b := by rw [hn1, pow_succ' 2 b]
      have hk_pos : 0 < 2 ^ b := pow_pos (by omega) b
      have hk : ∀ l, Nat.Prime l → l ∣ 2 ^ b → l ∣ 2 :=
        fun _ hl hdvd => hl.dvd_of_dvd_pow hdvd
      refine ⟨rfl, ?_⟩
      rcases erdos_1003_succ_even_power_classification hsol hk_pos hk hn1_mul with
        rfl | rfl | rfl | rfl | rfl | rfl
      · left
        have hpow : 2 ^ (b + 1) = 2 ^ 1 := by rw [← hn1]; rfl
        exact ⟨rfl, Nat.pow_right_injective (by omega) hpow⟩
      · right; left
        have hpow : 2 ^ (b + 1) = 2 ^ 2 := by rw [← hn1]; rfl
        exact ⟨rfl, Nat.pow_right_injective (by omega) hpow⟩
      · right; right; left
        have hpow : 2 ^ (b + 1) = 2 ^ 4 := by rw [← hn1]; rfl
        exact ⟨rfl, Nat.pow_right_injective (by omega) hpow⟩
      · right; right; right; left
        have hpow : 2 ^ (b + 1) = 2 ^ 8 := by rw [← hn1]; rfl
        exact ⟨rfl, Nat.pow_right_injective (by omega) hpow⟩
      · right; right; right; right; left
        have hpow : 2 ^ (b + 1) = 2 ^ 16 := by rw [← hn1]; rfl
        exact ⟨rfl, Nat.pow_right_injective (by omega) hpow⟩
      · right; right; right; right; right
        have hpow : 2 ^ (b + 1) = 2 ^ 32 := by rw [← hn1]; rfl
        exact ⟨rfl, Nat.pow_right_injective (by omega) hpow⟩
    · exact False.elim ((erdos_1003_odd_prime_pow_obstruction hsol hp hp2 ha).2 hn1)
  · rintro ⟨rfl, hcases⟩
    have hsol1 : φ 1 = φ (1 + 1) := rfl
    have hsol3 : φ 3 = φ (3 + 1) := rfl
    have hsol15 : φ 15 = φ (15 + 1) :=
      (erdos_1003_fermat_step (by omega) hsol3 (by norm_num)).2
    have hsol255 : φ 255 = φ (255 + 1) :=
      (erdos_1003_fermat_step (by omega) hsol15 (by norm_num)).2
    have hsol65535 : φ 65535 = φ (65535 + 1) :=
      (erdos_1003_fermat_step (by omega) hsol255 (by norm_num)).2
    have hsol4294967295 : φ 4294967295 = φ (4294967295 + 1) :=
      (erdos_1003_fermat_step (by omega) hsol65535 (by norm_num)).2
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hsol1, rfl⟩
    · exact ⟨hsol3, rfl⟩
    · exact ⟨hsol15, rfl⟩
    · exact ⟨hsol255, rfl⟩
    · exact ⟨hsol65535, rfl⟩
    · exact ⟨hsol4294967295, rfl⟩

/-- Exact Totient Lower Bound for Products of Two Odd Prime Powers (`p < q`):
For any odd primes `p < q` and exponents `a, b ≥ 1`:
1. `p ^ a * q ^ b + 1 ≤ 2 * φ (p ^ a * q ^ b)` always holds;
2. `2 * φ (p ^ a * q ^ b) ≤ p ^ a * q ^ b + 1` holds if and only if
   `p ^ a * q ^ b = 15 ∧ p = 3 ∧ q = 5 ∧ a = 1 ∧ b = 1`. -/
theorem erdos_1003_odd_two_prime_power_iff {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp2 : p ≠ 2) (hpq : p < q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    p ^ a * q ^ b + 1 ≤ 2 * φ (p ^ a * q ^ b) ∧
    (2 * φ (p ^ a * q ^ b) ≤ p ^ a * q ^ b + 1 ↔
      p ^ a * q ^ b = 15 ∧ p = 3 ∧ q = 5 ∧ a = 1 ∧ b = 1) := by
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hq_ne4 : q ≠ 4 := by
    rintro rfl
    exact absurd hq (by decide)
  have hq_ge5 : 5 ≤ q := by omega
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hcop_pq : Nat.Coprime p q :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hdvd => by
      have hq_eq : p = q := (hq.eq_one_or_self_of_dvd p hdvd).resolve_left (by omega)
      omega)
  have hcop_pow : Nat.Coprime (p ^ (a' + 1)) (q ^ (b' + 1)) := hcop_pq.pow (a' + 1) (b' + 1)
  have htot : φ (p ^ (a' + 1) * q ^ (b' + 1)) = (p - 1) * (q - 1) * (p ^ a' * q ^ b') := by
    rw [Nat.totient_mul hcop_pow, Nat.totient_prime_pow hp (by omega),
        Nat.totient_prime_pow hq (by omega)]
    simp only [Nat.add_sub_cancel]
    ring
  have hpow : p ^ (a' + 1) * q ^ (b' + 1) = p * q * (p ^ a' * q ^ b') := by
    rw [pow_succ p a', pow_succ q b']
    ring
  set k := p ^ a' * q ^ b'
  have hk_pos : 1 ≤ k := Nat.mul_pos (pow_pos (by omega) a') (pow_pos (by omega) b')
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 3 := ⟨p - 3, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 5 := ⟨q - 5, by omega⟩
  have hp_sub : p' + 3 - 1 = p' + 2 := by omega
  have hq_sub : q' + 5 - 1 = q' + 4 := by omega
  have h_ident : 2 * φ ((p' + 3) ^ (a' + 1) * (q' + 5) ^ (b' + 1)) =
      (p' + 3) ^ (a' + 1) * (q' + 5) ^ (b' + 1) + (p' * q' + 3 * p' + q') * k + k := by
    rw [htot, hpow, hp_sub, hq_sub]
    ring
  refine ⟨by omega, ⟨fun hle => ?_, ?_⟩⟩
  · have hk_eq1 : k = 1 := by omega
    have h_lin_zero : (p' * q' + 3 * p' + q') * k = 0 := by omega
    rw [hk_eq1, mul_one] at h_lin_zero
    have hp'_zero : p' = 0 := by omega
    have hq'_zero : q' = 0 := by omega
    subst hp'_zero hq'_zero
    have ha'_zero : a' = 0 := by
      rcases Nat.eq_zero_or_pos a' with h0 | hpos
      · exact h0
      · have hgt1 : 1 < 3 ^ a' := Nat.one_lt_pow (by omega) (by omega)
        have hqb_pos : 1 ≤ 5 ^ b' := pow_pos (by omega : 0 < 5) b'
        have hk_gt1 : 1 < k := by dsimp [k]; nlinarith
        omega
    have hb'_zero : b' = 0 := by
      rcases Nat.eq_zero_or_pos b' with h0 | hpos
      · exact h0
      · have hgt1 : 1 < 5 ^ b' := Nat.one_lt_pow (by omega) (by omega)
        have hpa_pos : 1 ≤ 3 ^ a' := pow_pos (by omega : 0 < 3) a'
        have hk_gt1 : 1 < k := by dsimp [k]; nlinarith
        omega
    subst ha'_zero hb'_zero
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨_, hp3, hq5, ha1, hb1⟩
    have hp'0 : p' = 0 := by omega
    have hq'0 : q' = 0 := by omega
    have ha'0 : a' = 0 := by omega
    have hb'0 : b' = 0 := by omega
    subst hp'0 hq'0 ha'0 hb'0
    decide

/-- Complete Two-Odd-Prime-Power Uniqueness & Obstruction Theorem for `φ n = φ (n + 1)`:
For any odd primes `p < q` and exponents `a, b ≥ 1`, if `φ n = φ (n + 1)`:
1. `n = p ^ a * q ^ b` implies `n = 15`, `p = 3`, `q = 5`, `a = 1`, `b = 1`
   (`15 = 3 * 5` is the unique odd two-prime-power solution);
2. `n + 1 ≠ p ^ a * q ^ b` (`n + 1` can NEVER be a product of two odd prime powers). -/
theorem erdos_1003_odd_two_prime_pow_obstruction {n p q a b : ℕ}
    (hsol : φ n = φ (n + 1)) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp2 : p ≠ 2) (hpq : p < q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (n = p ^ a * q ^ b → n = 15 ∧ p = 3 ∧ q = 5 ∧ a = 1 ∧ b = 1) ∧
    n + 1 ≠ p ^ a * q ^ b := by
  rcases erdos_1003_two_mul_totient_le_succ hsol with ⟨hle_succ, hle_even⟩
  rcases erdos_1003_odd_two_prime_power_iff hp hq hp2 hpq ha hb with ⟨hge, hiff⟩
  refine ⟨fun hn => ?_, fun hn1 => ?_⟩
  · subst hn
    exact hiff.mp hle_succ
  · have h_not_even : ¬ 2 ∣ p ^ a * q ^ b := by
      intro h2
      rcases Nat.prime_two.dvd_mul.mp h2 with h2p | h2q
      · have hdvd_p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2p
        have heq : 2 = p := (hp.eq_one_or_self_of_dvd 2 hdvd_p).resolve_left (by omega)
        exact hp2 heq.symm
      · have hdvd_q : 2 ∣ q := Nat.prime_two.dvd_of_dvd_pow h2q
        have heq : 2 = q := (hq.eq_one_or_self_of_dvd 2 hdvd_q).resolve_left (by omega)
        have hp_ge2 := hp.two_le
        omega
    have h2n : 2 ∣ n := by omega
    have hle_n : 2 * φ n ≤ n := hle_even h2n
    have htot_eq : 2 * φ (p ^ a * q ^ b) = 2 * φ n := by rw [← hn1, hsol]
    omega

/-- Universal `6`-Divisibility Totient Density Bound for `φ n = φ (n + 1)`:
In any solution to `φ n = φ (n + 1)`:
1. If `6 ∣ n`, then `3 * φ n ≤ n` and `3 * φ (n + 1) ≤ n`;
2. If `6 ∣ n + 1`, then `3 * φ n ≤ n + 1` and `3 * φ (n + 1) ≤ n + 1`. -/
theorem erdos_1003_three_mul_totient_le_of_six_dvd {n : ℕ} (hsol : φ n = φ (n + 1)) :
    (6 ∣ n → 3 * φ n ≤ n ∧ 3 * φ (n + 1) ≤ n) ∧
    (6 ∣ n + 1 → 3 * φ n ≤ n + 1 ∧ 3 * φ (n + 1) ≤ n + 1) := by
  have hphi6 : φ 6 = 2 := rfl
  refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩
  · have hle : φ n ≤ 2 * k := by
      rw [hk, ← hphi6]
      exact totient_mul_le 6 k
    exact ⟨by omega, by omega⟩
  · have hle : φ (n + 1) ≤ 2 * k := by
      rw [hk, ← hphi6]
      exact totient_mul_le 6 k
    exact ⟨by omega, by omega⟩

/-- Left Radical-Core Density & Squarefree-Forcing Theorem (`n = R * c`):
In any solution `φ n = φ (n + 1)`, if `n = R * c` with `0 < c` and every prime factor of `c`
dividing `R`:
1. `2 * φ R * c ≤ R * c + 1`;
2. `2 * φ R ≤ R + 1` (so no `R` with `R + 2 ≤ 2 * φ R` can ever be the radical core of `n`);
3. If `2 * φ R = R + 1` (e.g. `R ∈ {1, 3, 15, 255, 65535, 4294967295}`), then `c = 1` and `n = R`;
4. If `2 ∣ n`, then `2 * φ R ≤ R`. -/
theorem erdos_1003_radical_core_left {n R c : ℕ}
    (hsol : φ n = φ (n + 1)) (hc_pos : 0 < c)
    (hc : ∀ p, Nat.Prime p → p ∣ c → p ∣ R)
    (hn : n = R * c) :
    2 * φ R * c ≤ R * c + 1 ∧
    2 * φ R ≤ R + 1 ∧
    (2 * φ R = R + 1 → c = 1 ∧ n = R) ∧
    (2 ∣ n → 2 * φ R ≤ R) := by
  rcases erdos_1003_two_mul_totient_le_succ hsol with ⟨hle_succ, hle_even⟩
  have htot : φ n = φ R * c := by
    rw [hn, totient_mul_eq_mul_of_prime_dvd hc]
  have h1 : 2 * φ R * c ≤ R * c + 1 := by linarith
  have h2 : 2 * φ R ≤ R + 1 := by
    by_contra hgt
    have hge : R + 2 ≤ 2 * φ R := by omega
    have hmul : (R + 2) * c ≤ 2 * φ R * c := Nat.mul_le_mul_right c hge
    nlinarith
  refine ⟨h1, h2, fun heq => ?_, fun h2n => ?_⟩
  · have hc_le1 : c ≤ 1 := by nlinarith
    have hc1 : c = 1 := by omega
    exact ⟨hc1, by rw [hn, hc1, mul_one]⟩
  · have h_even : 2 * φ R * c ≤ R * c := by
      have := hle_even h2n
      linarith
    by_contra hgt
    have hge : R + 1 ≤ 2 * φ R := by omega
    have hmul : (R + 1) * c ≤ 2 * φ R * c := Nat.mul_le_mul_right c hge
    nlinarith

/-- Right Radical-Core Density Obstruction Theorem (`n + 1 = R * c`):
In any solution `φ n = φ (n + 1)`, if `n + 1 = R * c` with `0 < c` and every prime factor of `c`
dividing `R`:
1. `2 * φ R * c ≤ R * c` and `2 * φ R ≤ R` (so no `R` with `R + 1 ≤ 2 * φ R`, including all Fermat
   products `R ∈ {1, 3, 15, 255, 65535, 4294967295}`, can ever be the radical core of `n + 1`);
2. If `2 ∣ n` (e.g. when `R * c` is odd), then `2 * φ R * c + 1 ≤ R * c` and `2 * φ R + 1 ≤ R`. -/
theorem erdos_1003_radical_core_right {n R c : ℕ}
    (hsol : φ n = φ (n + 1)) (hc_pos : 0 < c)
    (hc : ∀ p, Nat.Prime p → p ∣ c → p ∣ R)
    (hn1 : n + 1 = R * c) :
    2 * φ R * c ≤ R * c ∧
    2 * φ R ≤ R ∧
    (2 ∣ n → 2 * φ R * c + 1 ≤ R * c ∧ 2 * φ R + 1 ≤ R) := by
  rcases erdos_1003_two_mul_totient_le_succ hsol with ⟨hle_succ, hle_even⟩
  have htot : φ (n + 1) = φ R * c := by
    rw [hn1, totient_mul_eq_mul_of_prime_dvd hc]
  have h1 : 2 * φ R * c ≤ R * c := by linarith
  have h2 : 2 * φ R ≤ R := by
    by_contra hgt
    have hge : R + 1 ≤ 2 * φ R := by omega
    have hmul : (R + 1) * c ≤ 2 * φ R * c := Nat.mul_le_mul_right c hge
    nlinarith
  refine ⟨h1, h2, fun h2n => ?_⟩
  have h_even : 2 * φ R * c ≤ n := by
    have := hle_even h2n
    linarith
  have h3 : 2 * φ R * c + 1 ≤ R * c := by omega
  have h4 : 2 * φ R + 1 ≤ R := by
    by_contra hgt
    have hge : R ≤ 2 * φ R := by omega
    have hmul : R * c ≤ 2 * φ R * c := Nat.mul_le_mul_right c hge
    omega
  exact ⟨h3, h4⟩

/-- Complete Three-Odd-Prime Radical Classification Theorem for `φ n = φ (n + 1)`:
For any odd primes `p < q < r` and any `0 < c` whose prime factors divide `p * q * r`
(for example, `p ^ a * q ^ b * r ^ d` with `a, b, d ≥ 1`), if `φ n = φ (n + 1)`:
1. If `n = p * q * r * c`, then `p = 3`, `q = 5`, and either `r ∈ {7, 11, 13}` or
   `(r = 17 ∧ c = 1 ∧ n = 255)`;
2. If `n + 1 = p * q * r * c`, then `p = 3`, `q = 5`, and `r ∈ {7, 11, 13}`. -/
theorem erdos_1003_three_odd_primes_classification {n p q r c : ℕ}
    (hsol : φ n = φ (n + 1))
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hp2 : p ≠ 2) (hpq : p < q) (hqr : q < r)
    (hc_pos : 0 < c) (hc : ∀ l, Nat.Prime l → l ∣ c → l ∣ p * q * r) :
    (n = p * q * r * c →
      p = 3 ∧ q = 5 ∧ (r = 7 ∨ r = 11 ∨ r = 13 ∨ (r = 17 ∧ c = 1 ∧ n = 255))) ∧
    (n + 1 = p * q * r * c →
      p = 3 ∧ q = 5 ∧ (r = 7 ∨ r = 11 ∨ r = 13)) := by
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hq_ne4 : q ≠ 4 := by rintro rfl; exact absurd hq (by decide)
  have hq_ge5 : 5 ≤ q := by omega
  have hr_ne6 : r ≠ 6 := by rintro rfl; exact absurd hr (by decide)
  have hr_ge7 : 7 ≤ r := by omega
  have hcop_pq : Nat.Coprime p q :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hdvd => by
      have := (hq.eq_one_or_self_of_dvd p hdvd).resolve_left (by omega)
      omega)
  have hcop_pr : Nat.Coprime p r :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hdvd => by
      have := (hr.eq_one_or_self_of_dvd p hdvd).resolve_left (by omega)
      omega)
  have hcop_qr : Nat.Coprime q r :=
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (fun hdvd => by
      have := (hr.eq_one_or_self_of_dvd q hdvd).resolve_left (by omega)
      omega)
  have hcop_pq_r : Nat.Coprime (p * q) r := hcop_pr.mul_left hcop_qr
  have htot_R : φ (p * q * r) = (p - 1) * (q - 1) * (r - 1) := by
    rw [Nat.totient_mul hcop_pq_r, Nat.totient_mul hcop_pq,
        Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hr]
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 3 := ⟨p - 3, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 5 := ⟨q - 5, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 7 := ⟨r - 7, by omega⟩
  have hp_sub : p' + 3 - 1 = p' + 2 := by omega
  have hq_sub : q' + 5 - 1 = q' + 4 := by omega
  have hr_sub : r' + 7 - 1 = r' + 6 := by omega
  have h_ident : 2 * φ ((p' + 3) * (q' + 5) * (r' + 7)) + 9 =
      (p' + 3) * (q' + 5) * (r' + 7) +
      (p' * q' * r' + 5 * p' * q' + 3 * p' * r' + q' * r') + 13 * p' + 3 * q' + r' := by
    rw [htot_R, hp_sub, hq_sub, hr_sub]
    ring
  have h_from_le10 : 2 * φ ((p' + 3) * (q' + 5) * (r' + 7)) ≤ (p' + 3) * (q' + 5) * (r' + 7) + 1 →
      p' = 0 ∧ q' = 0 ∧ (r' = 0 ∨ r' = 4 ∨ r' = 6 ∨ r' = 10) := by
    intro hle
    have hp'0 : p' = 0 := by omega
    have hq'0 : q' = 0 := by
      have hq'_le3 : q' ≤ 3 := by omega
      interval_cases q'
      · rfl
      · exact False.elim (absurd hq (by decide))
      · have hr'1 : r' = 1 := by omega
        subst hr'1
        exact False.elim (absurd hr (by decide))
      · exact False.elim (absurd hq (by decide))
    have hr'_le10 : r' ≤ 10 := by omega
    refine ⟨hp'0, hq'0, ?_⟩
    interval_cases r'
    · exact Or.inl rfl
    · exact False.elim (absurd hr (by decide))
    · exact False.elim (absurd hr (by decide))
    · exact False.elim (absurd hr (by decide))
    · exact Or.inr (Or.inl rfl)
    · exact False.elim (absurd hr (by decide))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact False.elim (absurd hr (by decide))
    · exact False.elim (absurd hr (by decide))
    · exact False.elim (absurd hr (by decide))
    · exact Or.inr (Or.inr (Or.inr rfl))
  refine ⟨fun hn => ?_, fun hn1 => ?_⟩
  · rcases erdos_1003_radical_core_left hsol hc_pos hc hn with ⟨_, hle_R1, heq_R1, _⟩
    rcases h_from_le10 hle_R1 with ⟨rfl, rfl, rfl | rfl | rfl | rfl⟩
    · exact ⟨rfl, rfl, Or.inl rfl⟩
    · exact ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨rfl, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · have h255 : 2 * φ ((0 + 3) * (0 + 5) * (10 + 7)) = (0 + 3) * (0 + 5) * (10 + 7) + 1 := by
        omega
      rcases heq_R1 h255 with ⟨rfl, hn255⟩
      exact ⟨rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hn255⟩))⟩
  · rcases erdos_1003_radical_core_right hsol hc_pos hc hn1 with ⟨_, hle_R, _⟩
    have hle_R1 : 2 * φ ((p' + 3) * (q' + 5) * (r' + 7)) ≤ (p' + 3) * (q' + 5) * (r' + 7) + 1 := by
      omega
    rcases h_from_le10 hle_R1 with ⟨rfl, rfl, rfl | rfl | rfl | rfl⟩
    · exact ⟨rfl, rfl, Or.inl rfl⟩
    · exact ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩
    · omega

/-- Complete Squarefree Three-Odd-Prime Uniqueness Theorem for `n` (`n = p * q * r`):
For any odd primes `p < q < r`, `n = p * q * r` satisfies `φ n = φ (n + 1)` if and only if
`n = 255`, `p = 3`, `q = 5`, and `r = 17`. -/
theorem erdos_1003_odd_three_primes_left_iff {n p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hp2 : p ≠ 2) (hpq : p < q) (hqr : q < r) :
    (φ n = φ (n + 1) ∧ n = p * q * r) ↔ (n = 255 ∧ p = 3 ∧ q = 5 ∧ r = 17) := by
  constructor
  · rintro ⟨hsol, hn⟩
    have hn_mul1 : n = p * q * r * 1 := by rw [hn, mul_one]
    have hc1 : ∀ l, Nat.Prime l → l ∣ 1 → l ∣ p * q * r :=
      fun l hl hd => False.elim (hl.not_dvd_one hd)
    rcases (erdos_1003_three_odd_primes_classification hsol hp hq hr hp2 hpq hqr
      (by omega) hc1).1 hn_mul1 with ⟨rfl, rfl, rfl | rfl | rfl | ⟨rfl, _, rfl⟩⟩
    · subst hn
      exact False.elim (absurd hsol (by decide))
    · subst hn
      exact False.elim (absurd hsol (by decide))
    · subst hn
      exact False.elim (absurd hsol (by decide))
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, rfl⟩
    have hsol3 : φ 3 = φ (3 + 1) := rfl
    have hsol15 : φ 15 = φ (15 + 1) :=
      (erdos_1003_fermat_step (by omega) hsol3 (by norm_num)).2
    exact (erdos_1003_fermat_step (by omega) hsol15 (by norm_num)).2

/-- Complete Squarefree Three-Odd-Prime Classification Theorem for `n + 1` (`n + 1 = p * q * r`):
For any odd primes `p < q < r`, `n + 1 = p * q * r` satisfies `φ n = φ (n + 1)` if and only if
`p = 3`, `q = 5`, and `(n, r) ∈ {(104, 7), (164, 11), (194, 13)}`. -/
theorem erdos_1003_odd_three_primes_right_iff {n p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hp2 : p ≠ 2) (hpq : p < q) (hqr : q < r) :
    (φ n = φ (n + 1) ∧ n + 1 = p * q * r) ↔
    (p = 3 ∧ q = 5 ∧ ((n = 104 ∧ r = 7) ∨ (n = 164 ∧ r = 11) ∨ (n = 194 ∧ r = 13))) := by
  constructor
  · rintro ⟨hsol, hn1⟩
    have hn1_mul1 : n + 1 = p * q * r * 1 := by rw [hn1, mul_one]
    have hc1 : ∀ l, Nat.Prime l → l ∣ 1 → l ∣ p * q * r :=
      fun l hl hd => False.elim (hl.not_dvd_one hd)
    rcases (erdos_1003_three_odd_primes_classification hsol hp hq hr hp2 hpq hqr
      (by omega) hc1).2 hn1_mul1 with ⟨rfl, rfl, rfl | rfl | rfl⟩
    · exact ⟨rfl, rfl, Or.inl ⟨by omega, rfl⟩⟩
    · exact ⟨rfl, rfl, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
    · exact ⟨rfl, rfl, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    exact ⟨by decide, rfl⟩

/-- Elementary Cross-Multiplication Inequality for Shifted Factors (`1 ≤ q ≤ p`):
If `1 ≤ q ≤ p`, then `(q - 1) * p ≤ q * (p - 1)`. -/
lemma mul_sub_one_ge_sub_one_mul {q p : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    (q - 1) * p ≤ q * (p - 1) := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, p = q' + 1 + d := ⟨p - (q' + 1), by omega⟩
  have h1 : q' + 1 - 1 = q' := by omega
  have h2 : q' + 1 + d - 1 = q' + d := by omega
  rw [h1, h2]
  nlinarith

/-- Multiplicative Totient Cross-Comparison Step:
If `R₀ ≤ R` and `Φ₀ * R ≤ R₀ * φ R`, then adjoining any prime `p ≥ q ≥ 1` with `¬ p ∣ R`
preserves both inequalities: `R₀ * q ≤ R * p` and `(Φ₀ * (q - 1)) * (R * p) ≤ (R₀ * q) * φ (R * p)`. -/
lemma totient_cross_mul_step {R₀ Φ₀ R q p : ℕ}
    (hp : Nat.Prime p) (hnot : ¬ p ∣ R) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hle : R₀ ≤ R) (hcross : Φ₀ * R ≤ R₀ * φ R) :
    R₀ * q ≤ R * p ∧ (Φ₀ * (q - 1)) * (R * p) ≤ (R₀ * q) * φ (R * p) := by
  have hcop : Nat.Coprime R p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnot).symm
  refine ⟨Nat.mul_le_mul hle hqp, ?_⟩
  rw [Nat.totient_mul hcop, Nat.totient_prime hp]
  have hmul := Nat.mul_le_mul hcross (mul_sub_one_ge_sub_one_mul hq hqp)
  linarith [show (Φ₀ * (q - 1)) * (R * p) = (Φ₀ * R) * ((q - 1) * p) by ring,
            show (R₀ * q) * (φ R * (p - 1)) = (R₀ * φ R) * (q * (p - 1)) by ring]

/-- Totient Excess Transfer from a Lower-Bound Reference Radical `(R₀, Φ₀)`:
If `0 < R₀ ≤ R`, `Φ₀ * R ≤ R₀ * φ R`, and `R₀ + d ≤ 2 * Φ₀`, then `R + d ≤ 2 * φ R`. -/
lemma two_mul_totient_ge_of_cross_mul {R₀ Φ₀ R d : ℕ}
    (hle : R₀ ≤ R) (hcross : Φ₀ * R ≤ R₀ * φ R) (hR₀ : 0 < R₀)
    (hd : R₀ + d ≤ 2 * Φ₀) :
    R + d ≤ 2 * φ R := by
  have hmul : R₀ * (R + d) ≤ R₀ * (2 * φ R) := by
    calc R₀ * (R + d) = R₀ * R + d * R₀ := by ring
      _ ≤ R₀ * R + d * R := Nat.add_le_add_left (Nat.mul_le_mul_left d hle) (R₀ * R)
      _ = (R₀ + d) * R := by ring
      _ ≤ (2 * Φ₀) * R := Nat.mul_le_mul_right R hd
      _ = 2 * (Φ₀ * R) := by ring
      _ ≤ 2 * (R₀ * φ R) := Nat.mul_le_mul_left 2 hcross
      _ = R₀ * (2 * φ R) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hR₀

/-- Chained Multiplicative Totient Cross-Comparison Step:
Bundles `R₀ ≤ R`, `Φ₀ * R ≤ R₀ * φ R`, and the prime upper bound `∀ l, Prime l → l ∣ R → l ≤ B`
so that adjoining any prime `p > B` with `1 ≤ q ≤ p` requires zero manual coprimality proofs. -/
lemma totient_cross_mul_chain_step {R₀ Φ₀ R B q p : ℕ}
    (hp : Nat.Prime p) (hBp : B < p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (h_chain : R₀ ≤ R ∧ Φ₀ * R ≤ R₀ * φ R ∧ (∀ l, Nat.Prime l → l ∣ R → l ≤ B)) :
    R₀ * q ≤ R * p ∧ (Φ₀ * (q - 1)) * (R * p) ≤ (R₀ * q) * φ (R * p) ∧
    (∀ l, Nat.Prime l → l ∣ R * p → l ≤ p) := by
  rcases h_chain with ⟨hle, hcross, hB⟩
  have hnot : ¬ p ∣ R := fun hdvd => by
    have := hB p hp hdvd
    omega
  rcases totient_cross_mul_step hp hnot hq hqp hle hcross with ⟨hle', hcross'⟩
  refine ⟨hle', hcross', fun l hl hdvd => ?_⟩
  rcases hl.dvd_mul.mp hdvd with h1 | h2
  · exact le_trans (hB l hl h1) (le_of_lt hBp)
  · exact Nat.le_of_dvd hp.pos h2

/-- Universal `Coprime 6` Radical Obstruction for `4, 5,` and `6` Distinct Primes (`≥ 5`):
For any strictly increasing primes `5 ≤ p₁ < p₂ < p₃ < p₄ < p₅ < p₆`:
1. `(p₁ * p₂ * p₃ * p₄) + 755 ≤ 2 * φ (p₁ * p₂ * p₃ * p₄)`;
2. `(p₁ * p₂ * p₃ * p₄ * p₅) + 7075 ≤ 2 * φ (p₁ * p₂ * p₃ * p₄ * p₅)`;
3. `(p₁ * p₂ * p₃ * p₄ * p₅ * p₆) + 42265 ≤ 2 * φ (p₁ * p₂ * p₃ * p₄ * p₅ * p₆)`;
and consequently, for any `R ∈ {p₁*p₂*p₃*p₄, p₁*p₂*p₃*p₄*p₅, p₁*p₂*p₃*p₄*p₅*p₆}` and any `0 < c`
with `rad(c) ∣ R`, NO solution to `φ n = φ (n + 1)` can satisfy `n = R * c` or `n + 1 = R * c`.
Combined with `erdos_1003_odd_prime_pow_obstruction`, `erdos_1003_odd_two_prime_pow_obstruction`,
and `erdos_1003_three_odd_primes_classification`, this proves that EVERY odd side `m > 1` with at
most `6` distinct prime factors in a solution to `φ n = φ (n + 1)` MUST be divisible by `3`! -/
theorem erdos_1003_coprime_six_four_to_six_primes_obstruction
    {n p₁ p₂ p₃ p₄ p₅ p₆ c : ℕ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃)
    (hp₄ : Nat.Prime p₄) (hp₅ : Nat.Prime p₅) (hp₆ : Nat.Prime p₆)
    (hp₁_ge5 : 5 ≤ p₁) (hp₁₂ : p₁ < p₂) (hp₂₃ : p₂ < p₃)
    (hp₃₄ : p₃ < p₄) (hp₄₅ : p₄ < p₅) (hp₅₆ : p₅ < p₆) :
    p₁ * p₂ * p₃ * p₄ + 755 ≤ 2 * φ (p₁ * p₂ * p₃ * p₄) ∧
    p₁ * p₂ * p₃ * p₄ * p₅ + 7075 ≤ 2 * φ (p₁ * p₂ * p₃ * p₄ * p₅) ∧
    p₁ * p₂ * p₃ * p₄ * p₅ * p₆ + 42265 ≤ 2 * φ (p₁ * p₂ * p₃ * p₄ * p₅ * p₆) ∧
    (∀ R ∈ ({p₁ * p₂ * p₃ * p₄, p₁ * p₂ * p₃ * p₄ * p₅, p₁ * p₂ * p₃ * p₄ * p₅ * p₆} : Set ℕ),
      φ n = φ (n + 1) → 0 < c → (∀ l, Nat.Prime l → l ∣ c → l ∣ R) →
      n ≠ R * c ∧ n + 1 ≠ R * c) := by
  have hp₂_ne6 : p₂ ≠ 6 := by rintro rfl; exact absurd hp₂ (by decide)
  have hp₂_ge7 : 7 ≤ p₂ := by omega
  have hp₃_ne8 : p₃ ≠ 8 := by rintro rfl; exact absurd hp₃ (by decide)
  have hp₃_ne9 : p₃ ≠ 9 := by rintro rfl; exact absurd hp₃ (by decide)
  have hp₃_ne10 : p₃ ≠ 10 := by rintro rfl; exact absurd hp₃ (by decide)
  have hp₃_ge11 : 11 ≤ p₃ := by omega
  have hp₄_ne12 : p₄ ≠ 12 := by rintro rfl; exact absurd hp₄ (by decide)
  have hp₄_ge13 : 13 ≤ p₄ := by omega
  have hp₅_ne14 : p₅ ≠ 14 := by rintro rfl; exact absurd hp₅ (by decide)
  have hp₅_ne15 : p₅ ≠ 15 := by rintro rfl; exact absurd hp₅ (by decide)
  have hp₅_ne16 : p₅ ≠ 16 := by rintro rfl; exact absurd hp₅ (by decide)
  have hp₅_ge17 : 17 ≤ p₅ := by omega
  have hp₆_ne18 : p₆ ≠ 18 := by rintro rfl; exact absurd hp₆ (by decide)
  have hp₆_ge19 : 19 ≤ p₆ := by omega
  have h0 : 1 ≤ 1 ∧ 1 * 1 ≤ 1 * φ 1 ∧ (∀ l, Nat.Prime l → l ∣ 1 → l ≤ 4) :=
    ⟨le_rfl, le_rfl, fun l hl hd => False.elim (hl.not_dvd_one hd)⟩
  have h1 := totient_cross_mul_chain_step hp₁ (by omega) (by omega : 1 ≤ 5) hp₁_ge5 h0
  simp only [one_mul] at h1
  have h2 := totient_cross_mul_chain_step hp₂ hp₁₂ (by omega : 1 ≤ 7) hp₂_ge7 h1
  have h3 := totient_cross_mul_chain_step hp₃ hp₂₃ (by omega : 1 ≤ 11) hp₃_ge11 h2
  have h4 := totient_cross_mul_chain_step hp₄ hp₃₄ (by omega : 1 ≤ 13) hp₄_ge13 h3
  have h5 := totient_cross_mul_chain_step hp₅ hp₄₅ (by omega : 1 ≤ 17) hp₅_ge17 h4
  have h6 := totient_cross_mul_chain_step hp₆ hp₅₆ (by omega : 1 ≤ 19) hp₆_ge19 h5
  have h_ex4 : p₁ * p₂ * p₃ * p₄ + 755 ≤ 2 * φ (p₁ * p₂ * p₃ * p₄) :=
    two_mul_totient_ge_of_cross_mul h4.1 h4.2.1 (by decide) (by decide)
  have h_ex5 : p₁ * p₂ * p₃ * p₄ * p₅ + 7075 ≤ 2 * φ (p₁ * p₂ * p₃ * p₄ * p₅) :=
    two_mul_totient_ge_of_cross_mul h5.1 h5.2.1 (by decide) (by decide)
  have h_ex6 : p₁ * p₂ * p₃ * p₄ * p₅ * p₆ + 42265 ≤ 2 * φ (p₁ * p₂ * p₃ * p₄ * p₅ * p₆) :=
    two_mul_totient_ge_of_cross_mul h6.1 h6.2.1 (by decide) (by decide)
  refine ⟨h_ex4, h_ex5, h_ex6, fun R hR hsol hc_pos hc => ?_⟩
  have hR_ge2 : R + 2 ≤ 2 * φ R := by
    rcases hR with rfl | rfl | rfl <;> omega
  refine ⟨fun hn => ?_, fun hn1 => ?_⟩
  · have hle := (erdos_1003_radical_core_left hsol hc_pos hc hn).2.1
    omega
  · have hle := (erdos_1003_radical_core_right hsol hc_pos hc hn1).2.1
    omega

/-- Structural Identity & Top-Prime Dominance for `2 ^ a * p` Solutions:
Suppose `φ n₀ = φ n₁`, `n₀ ≤ n₁ + 1`, `n₀ = 2 ^ a * p` (`a ≥ 1`, `p` odd prime):
1. `n₀ = 2 * φ n₀ + 2 ^ a` and `n₀ = 2 * φ n₁ + 2 ^ a`;
2. If `n₁ = u * q` with `q` prime, `Coprime u q`, and `u ≤ 2 * φ u`, then `q ≤ p` and
   `2 ^ (a - 1) ≤ φ u` (and if `Coprime n₀ n₁`, then `q < p`). -/
theorem erdos_1003_even_two_prime_structure {n₀ n₁ a p : ℕ}
    (hsol : φ n₀ = φ n₁) (hle_gap : n₀ ≤ n₁ + 1)
    (ha : 1 ≤ a) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hn₀ : n₀ = 2 ^ a * p) :
    n₀ = 2 * φ n₀ + 2 ^ a ∧
    n₀ = 2 * φ n₁ + 2 ^ a ∧
    (∀ u q, Nat.Prime q → Nat.Coprime u q → n₁ = u * q → u ≤ 2 * φ u →
      q ≤ p ∧ 2 ^ (a - 1) ≤ φ u ∧ (Nat.Coprime n₀ n₁ → q < p)) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hcop_2p : Nat.Coprime (2 ^ (a' + 1)) p := by
    apply Nat.Coprime.pow_left (a' + 1)
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun hdvd =>
      hp2 ((hp.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by omega)).symm)
  have htot₀ : φ n₀ = 2 ^ a' * (p - 1) := by
    rw [hn₀, Nat.totient_mul hcop_2p, Nat.totient_prime_pow Nat.prime_two (by omega),
        Nat.totient_prime hp]
    simp
  have hp_sub : (p - 1) + 1 = p := Nat.sub_add_cancel (by omega)
  have h_id₀ : n₀ = 2 * φ n₀ + 2 ^ (a' + 1) := by
    rw [htot₀, hn₀, pow_succ' 2 a']
    calc 2 * 2 ^ a' * p = 2 * 2 ^ a' * ((p - 1) + 1) := by rw [hp_sub]
      _ = 2 * (2 ^ a' * (p - 1)) + 2 * 2 ^ a' := by ring
  have h_id₁ : n₀ = 2 * φ n₁ + 2 ^ (a' + 1) := by rw [← hsol, ← h_id₀]
  refine ⟨h_id₀, h_id₁, fun u q hq hcop_uq hn₁ hu_le => ?_⟩
  have htot₁ : φ n₁ = φ u * (q - 1) := by
    rw [hn₁, Nat.totient_mul hcop_uq, Nat.totient_prime hq]
  have hq_ge2 : 2 ≤ q := hq.two_le
  have hq_sub : (q - 1) + 1 = q := Nat.sub_add_cancel (by omega)
  have h_eq_phi : φ u * (q - 1) = 2 ^ a' * (p - 1) := by linarith
  have h_pow_le : 2 ^ a' ≤ φ u := by
    by_contra hlt
    have h_two_a : 2 * φ u + 2 ≤ 2 ^ (a' + 1) := by
      rw [pow_succ' 2 a']
      omega
    have h_uq_id : 2 * φ u * q + 2 ^ (a' + 1) = n₀ + 2 * φ u := by
      calc 2 * φ u * q + 2 ^ (a' + 1)
        _ = 2 * φ u * ((q - 1) + 1) + 2 ^ (a' + 1) := by rw [hq_sub]
        _ = 2 * (φ u * (q - 1)) + 2 ^ (a' + 1) + 2 * φ u := by ring
        _ = 2 * φ n₁ + 2 ^ (a' + 1) + 2 * φ u := by rw [htot₁]
        _ = n₀ + 2 * φ u := by rw [← h_id₁]
    have h_ineq : 2 * φ u * q + 1 ≤ u * q := by
      have : 2 * φ u * q + 2 * φ u + 2 ≤ u * q + 1 + 2 * φ u := by
        calc 2 * φ u * q + 2 * φ u + 2
          _ ≤ 2 * φ u * q + 2 ^ (a' + 1) := by omega
          _ = n₀ + 2 * φ u := h_uq_id
          _ ≤ (u * q + 1) + 2 * φ u := by omega
      omega
    have h_mul_le : u * q ≤ 2 * φ u * q := Nat.mul_le_mul_right q hu_le
    omega
  have hq_le_p : q ≤ p := by
    by_contra hgt
    have hp_lt_q : p - 1 < q - 1 := by omega
    have h1 : 2 ^ a' * (p - 1) < 2 ^ a' * (q - 1) :=
      Nat.mul_lt_mul_of_pos_left hp_lt_q (pow_pos (by omega) a')
    have h2 : 2 ^ a' * (q - 1) ≤ φ u * (q - 1) := Nat.mul_le_mul_right (q - 1) h_pow_le
    omega
  refine ⟨hq_le_p, by simpa using h_pow_le, fun hcop_n => ?_⟩
  rcases eq_or_lt_of_le hq_le_p with rfl | hlt
  · exfalso
    have hqn₀ : q ∣ n₀ := hn₀ ▸ dvd_mul_of_dvd_right dvd_rfl (2 ^ (a' + 1))
    have hqn₁ : q ∣ n₁ := hn₁ ▸ dvd_mul_left q u
    exact hq.not_dvd_one (hcop_n.gcd_eq_one ▸ Nat.dvd_gcd hqn₀ hqn₁)
  · exact hlt

lemma two_pow_mul_odd_prime_totient {a p : ℕ}
    (ha : 1 ≤ a) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    2 ^ a * p = 2 * φ (2 ^ a * p) + 2 ^ a ∧ 2 ≤ 2 ^ a := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hcop_2p : Nat.Coprime (2 ^ (a' + 1)) p := by
    apply Nat.Coprime.pow_left (a' + 1)
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun hdvd =>
      hp2 ((hp.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by omega)).symm)
  have htot : φ (2 ^ (a' + 1) * p) = 2 ^ a' * (p - 1) := by
    rw [Nat.totient_mul hcop_2p, Nat.totient_prime_pow Nat.prime_two (by omega),
        Nat.totient_prime hp]
    simp
  have hp_sub : (p - 1) + 1 = p := Nat.sub_add_cancel (by omega)
  have h_id : 2 ^ (a' + 1) * p = 2 * φ (2 ^ (a' + 1) * p) + 2 ^ (a' + 1) := by
    rw [htot, pow_succ' 2 a']
    calc 2 * 2 ^ a' * p = 2 * 2 ^ a' * ((p - 1) + 1) := by rw [hp_sub]
      _ = 2 * (2 ^ a' * (p - 1)) + 2 * 2 ^ a' := by ring
  have h_pos : 1 ≤ 2 ^ a' := pow_pos (by omega : 0 < 2) a'
  exact ⟨h_id, by rw [pow_succ' 2 a']; omega⟩

lemma totient_three_five_mul {p₃ c : ℕ}
    (hp₃ : p₃ = 7 ∨ p₃ = 11 ∨ p₃ = 13)
    (hc : ∀ l, Nat.Prime l → l ∣ c → l ∣ 3 * 5 * p₃) :
    φ (3 * 5 * p₃ * c) = 8 * (p₃ - 1) * c := by
  rcases hp₃ with rfl | rfl | rfl <;>
  · rw [totient_mul_eq_mul_of_prime_dvd hc]; rfl

/-- Exact Biconditional Characterization of `(2 ^ a * p, p₁ * p₂ * p₃ * c)` Solutions:
For any `a ≥ 1`, odd prime `p`, odd primes `p₁ < p₂ < p₃`, and `0 < c` whose prime factors divide
`p₁ * p₂ * p₃`:
1. `(n = 2 ^ a * p ∧ n + 1 = p₁ * p₂ * p₃ * c ∧ φ n = φ (n + 1))` holds if and only if
   `p₁ = 3 ∧ p₂ = 5 ∧ p₃ ∈ {7, 11, 13} ∧ (16 - p₃) * c = 2 ^ a + 1 ∧ 2 ^ a * p + 1 = 15 * p₃ * c`;
2. `(n = p₁ * p₂ * p₃ * c ∧ n + 1 = 2 ^ a * p ∧ φ n = φ (n + 1))` holds if and only if
   `p₁ = 3 ∧ p₂ = 5 ∧ p₃ ∈ {7, 11, 13} ∧ (16 - p₃) * c + 1 = 2 ^ a ∧ 15 * p₃ * c + 1 = 2 ^ a * p`.
This single theorem explains all 6 non-Fermat solutions `< 1000` (`104, 164, 194, 495, 584, 975`). -/
theorem erdos_1003_even_two_prime_vs_three_odd_primes_iff {n a p p₁ p₂ p₃ c : ℕ}
    (ha : 1 ≤ a) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃)
    (hp₁2 : p₁ ≠ 2) (hp₁₂ : p₁ < p₂) (hp₂₃ : p₂ < p₃)
    (hc_pos : 0 < c) (hc : ∀ l, Nat.Prime l → l ∣ c → l ∣ p₁ * p₂ * p₃) :
    ((n = 2 ^ a * p ∧ n + 1 = p₁ * p₂ * p₃ * c ∧ φ n = φ (n + 1)) ↔
      (p₁ = 3 ∧ p₂ = 5 ∧ (p₃ = 7 ∨ p₃ = 11 ∨ p₃ = 13) ∧
       (16 - p₃) * c = 2 ^ a + 1 ∧ n = 2 ^ a * p ∧ n + 1 = 15 * p₃ * c)) ∧
    ((n = p₁ * p₂ * p₃ * c ∧ n + 1 = 2 ^ a * p ∧ φ n = φ (n + 1)) ↔
      (p₁ = 3 ∧ p₂ = 5 ∧ (p₃ = 7 ∨ p₃ = 11 ∨ p₃ = 13) ∧
       (16 - p₃) * c + 1 = 2 ^ a ∧ n = 15 * p₃ * c ∧ n + 1 = 2 ^ a * p)) := by
  rcases two_pow_mul_odd_prime_totient ha hp hp2 with ⟨h_id_even, h_pow_pos⟩
  constructor
  · constructor
    · rintro ⟨hn, hn1, hsol⟩
      rcases (erdos_1003_three_odd_primes_classification hsol hp₁ hp₂ hp₃ hp₁2 hp₁₂ hp₂₃ hc_pos hc).2 hn1 with
        ⟨rfl, rfl, hp₃_cases⟩
      have hphi_odd : φ (n + 1) = 8 * (p₃ - 1) * c := hn1 ▸ totient_three_five_mul hp₃_cases hc
      have hid_n : n = 2 * φ n + 2 ^ a := hn ▸ h_id_even
      refine ⟨rfl, rfl, hp₃_cases, ?_, hn, by linarith⟩
      rcases hp₃_cases with rfl | rfl | rfl <;> linarith
    · rintro ⟨rfl, rfl, hp₃_cases, h_rel, hn, hn1⟩
      have hn1' : n + 1 = 3 * 5 * p₃ * c := by linarith
      have hphi_odd : φ (n + 1) = 8 * (p₃ - 1) * c := hn1' ▸ totient_three_five_mul hp₃_cases hc
      have hid_n : n = 2 * φ n + 2 ^ a := hn ▸ h_id_even
      refine ⟨hn, hn1, ?_⟩
      rcases hp₃_cases with rfl | rfl | rfl <;> linarith
  · constructor
    · rintro ⟨hn, hn1, hsol⟩
      rcases (erdos_1003_three_odd_primes_classification hsol hp₁ hp₂ hp₃ hp₁2 hp₁₂ hp₂₃ hc_pos hc).1 hn with
        ⟨rfl, rfl, hp₃_cases⟩
      have hid_n1 : n + 1 = 2 * φ (n + 1) + 2 ^ a := hn1 ▸ h_id_even
      rcases hp₃_cases with h7 | h11 | h13 | ⟨_, _, hn255⟩
      · have hphi_odd : φ n = 8 * (p₃ - 1) * c := hn ▸ totient_three_five_mul (Or.inl h7) hc
        subst h7
        exact ⟨rfl, rfl, Or.inl rfl, by linarith, by linarith, hn1⟩
      · have hphi_odd : φ n = 8 * (p₃ - 1) * c := hn ▸ totient_three_five_mul (Or.inr (Or.inl h11)) hc
        subst h11
        exact ⟨rfl, rfl, Or.inr (Or.inl rfl), by linarith, by linarith, hn1⟩
      · have hphi_odd : φ n = 8 * (p₃ - 1) * c := hn ▸ totient_three_five_mul (Or.inr (Or.inr h13)) hc
        subst h13
        exact ⟨rfl, rfl, Or.inr (Or.inr rfl), by linarith, by linarith, hn1⟩
      · exfalso
        have hphi255 : φ n = 128 := by rw [hn255]; rfl
        linarith
    · rintro ⟨rfl, rfl, hp₃_cases, h_rel, hn, hn1⟩
      have hn' : n = 3 * 5 * p₃ * c := by linarith
      have hphi_odd : φ n = 8 * (p₃ - 1) * c := hn' ▸ totient_three_five_mul hp₃_cases hc
      have hid_n1 : n + 1 = 2 * φ (n + 1) + 2 ^ a := hn1 ▸ h_id_even
      refine ⟨hn, hn1, ?_⟩
      rcases hp₃_cases with rfl | rfl | rfl <;> linarith

/-- Structural Theorem for `{2, 3}`-Smooth (`6 * k`) Sides in `φ n = φ (n + 1)`:
If `φ n₀ = φ n₁` with `n₀ + 1 = n₁ ∨ n₁ + 1 = n₀` and `n₁ = 6 * k` (`0 < k`, `rad(k) ∣ 6`,
i.e. `n₁ = 2 ^ a * 3 ^ b` with `a, b ≥ 1`), then:
1. `n₁ = 3 * φ n₀` and `3 * φ n₀ ≤ n₀ + 1`;
2. Every prime factor `q ∣ n₀` satisfies `5 ≤ q` (`Coprime n₀ 6`);
3. `n₀` is squarefree (`∀ q, Prime q → ¬ q * q ∣ n₀`);
4. Every prime factor `q ∣ n₀` is a Pierpont prime (`∀ r, Prime r → r ∣ q - 1 → r = 2 ∨ r = 3`). -/
theorem erdos_1003_six_smooth_structure {n₀ n₁ k : ℕ}
    (hsol : φ n₀ = φ n₁) (hgap : n₀ + 1 = n₁ ∨ n₁ + 1 = n₀)
    (hk_pos : 0 < k) (hk : ∀ l, Nat.Prime l → l ∣ k → l ∣ 6)
    (hn₁ : n₁ = 6 * k) :
    n₁ = 3 * φ n₀ ∧
    3 * φ n₀ ≤ n₀ + 1 ∧
    (∀ q, Nat.Prime q → q ∣ n₀ → 5 ≤ q) ∧
    (∀ q, Nat.Prime q → ¬ q * q ∣ n₀) ∧
    (∀ q, Nat.Prime q → q ∣ n₀ → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) := by
  have hphi6 : φ 6 = 2 := rfl
  have htot₁ : φ n₁ = 2 * k := by
    rw [hn₁, totient_mul_eq_mul_of_prime_dvd hk, hphi6]
  have hn₁_eq : n₁ = 3 * φ n₀ := by omega
  have hn₁_smooth : ∀ p, Nat.Prime p → p ∣ n₁ → p < 5 := by
    intro p hp hpn₁
    rw [hn₁] at hpn₁
    have hp6 : p ∣ 6 := by
      rcases hp.dvd_mul.mp hpn₁ with h1 | h2
      · exact h1
      · exact hk p hp h2
    have hle6 : p ≤ 6 := Nat.le_of_dvd (by omega) hp6
    have hge2 : 2 ≤ p := hp.two_le
    interval_cases p
    · omega
    · omega
    · omega
    · exact False.elim (absurd hp6 (by decide))
    · exact False.elim (absurd hp (by decide))
  rcases erdos_1003_smooth_totient_and_shifted_prime_of_smooth hsol (by omega) hn₁_smooth with
    ⟨_, h_shifted, h_sqfree⟩
  have hq_ge5 : ∀ q, Nat.Prime q → q ∣ n₀ → 5 ≤ q := by
    intro q hq hqn₀
    by_contra hlt
    have hge2 : 2 ≤ q := hq.two_le
    have hq_dvd6 : q ∣ 6 := by
      interval_cases q
      · decide
      · decide
      · exact False.elim (absurd hq (by decide))
    have hqn₁ : q ∣ n₁ := hn₁ ▸ dvd_mul_of_dvd_left hq_dvd6 k
    have hq1 : q ∣ 1 := by
      rcases hgap with h1 | h2
      · have hd := Nat.dvd_sub hqn₁ hqn₀
        rw [← h1, Nat.add_sub_cancel_left] at hd
        exact hd
      · have hd := Nat.dvd_sub hqn₀ hqn₁
        rw [← h2, Nat.add_sub_cancel_left] at hd
        exact hd
    exact hq.not_dvd_one hq1
  have h_not_sq : ∀ q, Nat.Prime q → ¬ q * q ∣ n₀ := by
    intro q hq hqq
    have hlt5 : q < 5 := h_sqfree q hq hqq
    have hge5 : 5 ≤ q := hq_ge5 q hq (dvd_trans (dvd_mul_right q q) hqq)
    omega
  refine ⟨hn₁_eq, by omega, hq_ge5, h_not_sq, fun q hq hqn₀ r hr hdvd => ?_⟩
  have hlt5 : r < 5 := h_shifted q hq hqn₀ r hr hdvd
  have hge2 : 2 ≤ r := hr.two_le
  interval_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim (absurd hr (by decide))

/-- Complete Finite Classification of ALL `(2 ^ a * p, p₁ * p₂ * p₃ * c)` Solutions in `ℕ`:
For any `a ≥ 1`, odd prime `p`, odd primes `p₁ < p₂ < p₃`, and `0 < c` whose prime factors divide
`p₁ * p₂ * p₃` (covering all products of three odd prime powers `p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃`):
1. `n = 2 ^ a * p ∧ n + 1 = p₁ * p₂ * p₃ * c ∧ φ n = φ (n + 1)` holds if and only if
   `p₁ = 3 ∧ p₂ = 5` and `(n, a, p, p₃, c)` is one of the 4 solutions:
   `(104, 3, 13, 7, 1)`, `(164, 2, 41, 11, 1)`, `(194, 1, 97, 13, 1)`, or `(584, 3, 73, 13, 3)`;
2. `n = p₁ * p₂ * p₃ * c ∧ n + 1 = 2 ^ a * p ∧ φ n = φ (n + 1)` holds if and only if
   `p₁ = 3 ∧ p₂ = 5` and `(n, a, p, p₃, c)` is one of the 2 solutions:
   `(495, 4, 31, 11, 3)` or `(975, 4, 61, 13, 5)`. -/
theorem erdos_1003_even_two_prime_vs_three_odd_primes_complete {n a p p₁ p₂ p₃ c : ℕ}
    (ha : 1 ≤ a) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃)
    (hp₁2 : p₁ ≠ 2) (hp₁₂ : p₁ < p₂) (hp₂₃ : p₂ < p₃)
    (hc_pos : 0 < c) (hc : ∀ l, Nat.Prime l → l ∣ c → l ∣ p₁ * p₂ * p₃) :
    ((n = 2 ^ a * p ∧ n + 1 = p₁ * p₂ * p₃ * c ∧ φ n = φ (n + 1)) ↔
      (p₁ = 3 ∧ p₂ = 5 ∧
       ((n = 104 ∧ a = 3 ∧ p = 13 ∧ p₃ = 7 ∧ c = 1) ∨
        (n = 164 ∧ a = 2 ∧ p = 41 ∧ p₃ = 11 ∧ c = 1) ∨
        (n = 194 ∧ a = 1 ∧ p = 97 ∧ p₃ = 13 ∧ c = 1) ∨
        (n = 584 ∧ a = 3 ∧ p = 73 ∧ p₃ = 13 ∧ c = 3)))) ∧
    ((n = p₁ * p₂ * p₃ * c ∧ n + 1 = 2 ^ a * p ∧ φ n = φ (n + 1)) ↔
      (p₁ = 3 ∧ p₂ = 5 ∧
       ((n = 495 ∧ a = 4 ∧ p = 31 ∧ p₃ = 11 ∧ c = 3) ∨
        (n = 975 ∧ a = 4 ∧ p = 61 ∧ p₃ = 13 ∧ c = 5)))) := by
  constructor
  · rw [(erdos_1003_even_two_prime_vs_three_odd_primes_iff
      ha hp hp2 hp₁ hp₂ hp₃ hp₁2 hp₁₂ hp₂₃ hc_pos hc).1]
    constructor
    · rintro ⟨rfl, rfl, hp₃_cases, h_rel, hn, hn1⟩
      have h_elim : (16 - p₃) * (2 ^ a * p + 1) = 15 * p₃ * (2 ^ a + 1) := by
        calc (16 - p₃) * (2 ^ a * p + 1) = (16 - p₃) * (n + 1) := by rw [← hn]
          _ = (16 - p₃) * (15 * p₃ * c) := by rw [hn1]
          _ = 15 * p₃ * ((16 - p₃) * c) := by ring
          _ = 15 * p₃ * (2 ^ a + 1) := by rw [h_rel]
      have ha_le7 : a ≤ 7 := by
        by_contra hgt
        have h256 : 256 ≤ 2 ^ a :=
          calc 256 = 2 ^ 8 := rfl
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
        rcases hp₃_cases with rfl | rfl | rfl
        · have hp_ge : 12 ≤ p := by nlinarith
          nlinarith
        · have hp_ge : 34 ≤ p := by nlinarith
          nlinarith
        · have hp_ge : 66 ≤ p := by nlinarith
          nlinarith
      refine ⟨rfl, rfl, ?_⟩
      rcases hp₃_cases with rfl | rfl | rfl
      · have ha3 : a = 3 := by interval_cases a <;> omega
        subst ha3
        exact Or.inl ⟨by omega, rfl, by omega, rfl, by omega⟩
      · have ha2 : a = 2 := by interval_cases a <;> omega
        subst ha2
        exact Or.inr (Or.inl ⟨by omega, rfl, by omega, rfl, by omega⟩)
      · have ha135 : a = 1 ∨ a = 3 ∨ a = 5 := by interval_cases a <;> omega
        rcases ha135 with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl, by omega, rfl, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl, by omega, rfl, by omega⟩))
        · have hc11 : c = 11 := by omega
          have hdvd11 : 11 ∣ 3 * 5 * 13 := hc 11 (by decide) (hc11 ▸ dvd_rfl)
          exact False.elim (absurd hdvd11 (by decide))
    · rintro ⟨rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨rfl, rfl, Or.inl rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, Or.inr (Or.inl rfl), rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, Or.inr (Or.inr rfl), rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, Or.inr (Or.inr rfl), rfl, rfl, rfl⟩
  · rw [(erdos_1003_even_two_prime_vs_three_odd_primes_iff
      ha hp hp2 hp₁ hp₂ hp₃ hp₁2 hp₁₂ hp₂₃ hc_pos hc).2]
    constructor
    · rintro ⟨rfl, rfl, hp₃_cases, h_rel, hn, hn1⟩
      have h_elim : (16 - p₃) * (2 ^ a * p) + 15 * p₃ = 15 * p₃ * 2 ^ a + (16 - p₃) := by
        calc (16 - p₃) * (2 ^ a * p) + 15 * p₃
          _ = (16 - p₃) * (15 * p₃ * c + 1) + 15 * p₃ := by rw [← hn1, hn]
          _ = 15 * p₃ * ((16 - p₃) * c + 1) + (16 - p₃) := by ring
          _ = 15 * p₃ * 2 ^ a + (16 - p₃) := by rw [h_rel]
      have ha_le7 : a ≤ 7 := by
        by_contra hgt
        have h256 : 256 ≤ 2 ^ a :=
          calc 256 = 2 ^ 8 := rfl
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
        rcases hp₃_cases with rfl | rfl | rfl
        · have hp_le : p ≤ 11 := by nlinarith
          nlinarith
        · have hp_le : p ≤ 32 := by nlinarith
          nlinarith
        · have hp_le : p ≤ 64 := by nlinarith
          nlinarith
      refine ⟨rfl, rfl, ?_⟩
      rcases hp₃_cases with rfl | rfl | rfl
      · exfalso
        interval_cases a <;> omega
      · have ha4 : a = 4 := by interval_cases a <;> omega
        subst ha4
        exact Or.inl ⟨by omega, rfl, by omega, rfl, by omega⟩
      · have ha246 : a = 2 ∨ a = 4 ∨ a = 6 := by interval_cases a <;> omega
        rcases ha246 with rfl | rfl | rfl
        · have hp49 : p = 49 := by omega
          subst hp49
          exact False.elim (absurd hp (by decide))
        · exact Or.inr ⟨by omega, rfl, by omega, rfl, by omega⟩
        · have hp64 : p = 64 := by omega
          subst hp64
          exact False.elim (absurd hp (by decide))
    · rintro ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨rfl, rfl, Or.inr (Or.inl rfl), rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, Or.inr (Or.inr rfl), rfl, rfl, rfl⟩

/-- Universal Odd-Squarefreeness Theorem Opposite an Odd-Totient-Closed Side:
If `φ n₀ = φ n₁`, `Coprime n₀ n₁`, and every odd prime factor of `φ n₁` divides `n₁`, then:
1. No odd prime square divides `n₀` (`∀ p, Prime p → p ≠ 2 → ¬ p * p ∣ n₀`);
2. If `n₀ = 2 ^ a * p ^ b` (`a, b ≥ 1`, `p` odd prime), then `b = 1` and `n₀ = 2 ^ a * p`. -/
theorem erdos_1003_odd_sqfree_of_odd_totient_closed {n₀ n₁ : ℕ}
    (hsol : φ n₀ = φ n₁) (hcop : Nat.Coprime n₀ n₁)
    (h_closed : ∀ p, Nat.Prime p → p ≠ 2 → p ∣ φ n₁ → p ∣ n₁) :
    (∀ p, Nat.Prime p → p ≠ 2 → ¬ p * p ∣ n₀) ∧
    (∀ a b p, 1 ≤ a → 1 ≤ b → Nat.Prime p → p ≠ 2 → n₀ = 2 ^ a * p ^ b → b = 1 ∧ n₀ = 2 ^ a * p) := by
  have h_sqfree : ∀ p, Nat.Prime p → p ≠ 2 → ¬ p * p ∣ n₀ := by
    intro p hp hp2 hpp
    have hdvd_tot : φ (p * p) ∣ φ n₀ := Nat.totient_dvd_of_dvd hpp
    have hp_dvd_pp : p ∣ φ (p * p) := by
      rw [Nat.totient_mul_of_prime_of_dvd hp dvd_rfl]
      exact dvd_mul_right p (φ p)
    have hp_tot₁ : p ∣ φ n₁ := hsol ▸ dvd_trans hp_dvd_pp hdvd_tot
    have hpn₁ : p ∣ n₁ := h_closed p hp hp2 hp_tot₁
    have hpn₀ : p ∣ n₀ := dvd_trans (dvd_mul_right p p) hpp
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn₀ hpn₁)
  refine ⟨h_sqfree, fun a b p _ hb hp hp2 hn₀ => ?_⟩
  have hb1 : b = 1 := by
    by_contra hne1
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have hpp : p * p ∣ n₀ := by
      rw [hn₀, pow_add p b' 2, sq]
      exact dvd_mul_of_dvd_right (dvd_mul_left (p * p) (p ^ b')) (2 ^ a)
    exact h_sqfree p hp hp2 hpp
  subst hb1
  exact ⟨rfl, by simpa using hn₀⟩

lemma odd_totient_closed_three_five_p3 {p₃ c : ℕ}
    (hp₃ : p₃ = 7 ∨ p₃ = 11 ∨ p₃ = 13 ∨ p₃ = 17)
    (hc : ∀ l, Nat.Prime l → l ∣ c → l ∣ 3 * 5 * p₃) :
    ∀ p, Nat.Prime p → p ≠ 2 → p ∣ φ (3 * 5 * p₃ * c) → p ∣ 3 * 5 * p₃ * c := by
  intro p hp hp2 hdvd
  rw [totient_mul_eq_mul_of_prime_dvd hc] at hdvd
  rcases hp.dvd_mul.mp hdvd with h_phi | h_c
  · have h_dvd_R : p ∣ 3 * 5 * p₃ := by
      rcases hp₃ with rfl | rfl | rfl | rfl
      · change p ∣ 2 ^ 4 * 3 at h_phi
        rcases hp.dvd_mul.mp h_phi with h16 | h3
        · exact False.elim (hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow h16)).resolve_left hp.ne_one))
        · exact dvd_trans h3 (by decide)
      · change p ∣ 2 ^ 4 * 5 at h_phi
        rcases hp.dvd_mul.mp h_phi with h16 | h5
        · exact False.elim (hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow h16)).resolve_left hp.ne_one))
        · exact dvd_trans h5 (by decide)
      · change p ∣ 2 ^ 5 * 3 at h_phi
        rcases hp.dvd_mul.mp h_phi with h32 | h3
        · exact False.elim (hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow h32)).resolve_left hp.ne_one))
        · exact dvd_trans h3 (by decide)
      · rw [Nat.totient_mul (by decide : Nat.Coprime (3 * 5) 17)] at h_phi
        change p ∣ 2 ^ 7 at h_phi
        exact False.elim (hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow h_phi)).resolve_left hp.ne_one))
    exact dvd_mul_of_dvd_left h_dvd_R c
  · exact dvd_mul_of_dvd_right h_c (3 * 5 * p₃)

/-- Complete Finite Classification of ALL `(2 ^ a * p ^ b, p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃)` Solutions in `ℕ`:
For any `a, b ≥ 1`, odd prime `p`, odd primes `p₁ < p₂ < p₃`, and `0 < c` whose prime factors divide
`p₁ * p₂ * p₃`:
1. `n = 2 ^ a * p ^ b ∧ n + 1 = p₁ * p₂ * p₃ * c ∧ φ n = φ (n + 1)` holds if and only if
   `b = 1 ∧ p₁ = 3 ∧ p₂ = 5` and `(n, a, p, p₃, c)` is one of the 4 solutions:
   `(104, 3, 13, 7, 1)`, `(164, 2, 41, 11, 1)`, `(194, 1, 97, 13, 1)`, or `(584, 3, 73, 13, 3)`;
2. `n = p₁ * p₂ * p₃ * c ∧ n + 1 = 2 ^ a * p ^ b ∧ φ n = φ (n + 1)` holds if and only if
   `b = 1 ∧ p₁ = 3 ∧ p₂ = 5` and `(n, a, p, p₃, c)` is one of the 2 solutions:
   `(495, 4, 31, 11, 3)` or `(975, 4, 61, 13, 5)`. -/
theorem erdos_1003_two_prime_pow_vs_three_odd_primes_complete {n a b p p₁ p₂ p₃ c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃)
    (hp₁2 : p₁ ≠ 2) (hp₁₂ : p₁ < p₂) (hp₂₃ : p₂ < p₃)
    (hc_pos : 0 < c) (hc : ∀ l, Nat.Prime l → l ∣ c → l ∣ p₁ * p₂ * p₃) :
    ((n = 2 ^ a * p ^ b ∧ n + 1 = p₁ * p₂ * p₃ * c ∧ φ n = φ (n + 1)) ↔
      (b = 1 ∧ p₁ = 3 ∧ p₂ = 5 ∧
       ((n = 104 ∧ a = 3 ∧ p = 13 ∧ p₃ = 7 ∧ c = 1) ∨
        (n = 164 ∧ a = 2 ∧ p = 41 ∧ p₃ = 11 ∧ c = 1) ∨
        (n = 194 ∧ a = 1 ∧ p = 97 ∧ p₃ = 13 ∧ c = 1) ∨
        (n = 584 ∧ a = 3 ∧ p = 73 ∧ p₃ = 13 ∧ c = 3)))) ∧
    ((n = p₁ * p₂ * p₃ * c ∧ n + 1 = 2 ^ a * p ^ b ∧ φ n = φ (n + 1)) ↔
      (b = 1 ∧ p₁ = 3 ∧ p₂ = 5 ∧
       ((n = 495 ∧ a = 4 ∧ p = 31 ∧ p₃ = 11 ∧ c = 3) ∨
        (n = 975 ∧ a = 4 ∧ p = 61 ∧ p₃ = 13 ∧ c = 5)))) := by
  rcases erdos_1003_even_two_prime_vs_three_odd_primes_complete
    ha hp hp2 hp₁ hp₂ hp₃ hp₁2 hp₁₂ hp₂₃ hc_pos hc with ⟨h_left, h_right⟩
  have hcop : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  constructor
  · constructor
    · rintro ⟨hn, hn1, hsol⟩
      rcases (erdos_1003_three_odd_primes_classification hsol hp₁ hp₂ hp₃ hp₁2 hp₁₂ hp₂₃ hc_pos hc).2 hn1 with
        ⟨rfl, rfl, hp₃_cases⟩
      have hp₃_4 : p₃ = 7 ∨ p₃ = 11 ∨ p₃ = 13 ∨ p₃ = 17 := by
        rcases hp₃_cases with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      have h_closed : ∀ q, Nat.Prime q → q ≠ 2 → q ∣ φ (n + 1) → q ∣ n + 1 := by
        rw [hn1]
        exact odd_totient_closed_three_five_p3 hp₃_4 hc
      rcases (erdos_1003_odd_sqfree_of_odd_totient_closed hsol hcop h_closed).2 a b p ha hb hp hp2 hn with
        ⟨rfl, hn_b1⟩
      rcases h_left.mp ⟨hn_b1, hn1, hsol⟩ with ⟨_, _, h_or⟩
      exact ⟨rfl, rfl, rfl, h_or⟩
    · rintro ⟨rfl, hp₁3, hp₂5, h_or⟩
      rw [pow_one]
      exact h_left.mpr ⟨hp₁3, hp₂5, h_or⟩
  · constructor
    · rintro ⟨hn, hn1, hsol⟩
      rcases (erdos_1003_three_odd_primes_classification hsol hp₁ hp₂ hp₃ hp₁2 hp₁₂ hp₂₃ hc_pos hc).1 hn with
        ⟨rfl, rfl, hp₃_cases⟩
      have hp₃_4 : p₃ = 7 ∨ p₃ = 11 ∨ p₃ = 13 ∨ p₃ = 17 := by
        rcases hp₃_cases with h | h | h | ⟨h, _, _⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      have h_closed : ∀ q, Nat.Prime q → q ≠ 2 → q ∣ φ n → q ∣ n := by
        rw [hn]
        exact odd_totient_closed_three_five_p3 hp₃_4 hc
      rcases (erdos_1003_odd_sqfree_of_odd_totient_closed hsol.symm hcop.symm h_closed).2 a b p ha hb hp hp2 hn1 with
        ⟨rfl, hn1_b1⟩
      rcases h_right.mp ⟨hn, hn1_b1, hsol⟩ with ⟨_, _, h_or⟩
      exact ⟨rfl, rfl, rfl, h_or⟩
    · rintro ⟨rfl, hp₁3, hp₂5, h_or⟩
      rw [pow_one]
      exact h_right.mpr ⟨hp₁3, hp₂5, h_or⟩

lemma exists_two_three_pow_of_smooth :
    ∀ m : ℕ, 0 < m → (∀ r, Nat.Prime r → r ∣ m → r = 2 ∨ r = 3) →
    ∃ u v : ℕ, m = 2 ^ u * 3 ^ v ∧ u ≤ m ∧ v ≤ m := by
  intro m
  induction' m using Nat.strong_induction_on with m ih
  intro hm_pos h_smooth
  by_cases hm1 : m = 1
  · exact ⟨0, 0, by omega, by omega, by omega⟩
  · have hm_gt1 : 1 < m := by omega
    let r := m.minFac
    have hr_prime : Nat.Prime r := Nat.minFac_prime hm1
    have hr_dvd : r ∣ m := Nat.minFac_dvd m
    have hr_ge2 : 2 ≤ r := hr_prime.two_le
    let m' := m / r
    have hm_eq : m = r * m' := (Nat.mul_div_cancel' hr_dvd).symm
    have hm'_pos : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | hpos
      · rw [h0, mul_zero] at hm_eq; omega
      · exact hpos
    have hm'_lt : m' < m := Nat.div_lt_self hm_pos hr_ge2
    have hm'_smooth : ∀ l, Nat.Prime l → l ∣ m' → l = 2 ∨ l = 3 := by
      intro l hl hlm'
      exact h_smooth l hl (hm_eq ▸ dvd_mul_of_dvd_right hlm' r)
    rcases ih m' hm'_lt hm'_pos hm'_smooth with ⟨u, v, hm'_eq, hu, hv⟩
    rcases h_smooth r hr_prime hr_dvd with hr2 | hr3
    · refine ⟨u + 1, v, ?_, by omega, by omega⟩
      rw [hm_eq, hr2, hm'_eq, pow_succ', mul_assoc]
    · refine ⟨u, v + 1, ?_, by omega, by omega⟩
      rw [hm_eq, hr3, hm'_eq, pow_succ']
      ring

lemma pierpont_prime_gt_seven_structure {q : ℕ} (hq : Nat.Prime q) (hq7 : 7 < q)
    (h_smooth : ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) :
    ∃ u v : ℕ, q - 1 = 2 ^ u * 3 ^ v ∧ 1 ≤ u ∧ u ≤ q ∧ v ≤ q ∧
      (u, v) ≠ (1, 0) ∧ (u, v) ≠ (2, 0) ∧ (u, v) ≠ (1, 1) ∧ (u, v) ≠ (3, 0) ∧
      (u, v) ≠ (3, 1) ∧ (u, v) ≠ (5, 0) ∧ (u, v) ≠ (4, 1) := by
  rcases exists_two_three_pow_of_smooth (q - 1) (by omega) h_smooth with ⟨u, v, hq1, hu, hv⟩
  have hu1 : 1 ≤ u := by
    by_contra hu0
    have hu_eq : u = 0 := by omega
    subst hu_eq
    have h_even : 2 ∣ q := by
      have h3v_odd : 3 ^ v % 2 = 1 := by
        rw [Nat.pow_mod]
        change 1 ^ v % 2 = 1
        rw [one_pow]
        rfl
      omega
    have hq2 : q = 2 := ((hq.eq_one_or_self_of_dvd 2 h_even).resolve_left (by decide)).symm
    omega
  refine ⟨u, v, hq1, hu1, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩; omega
  · rintro ⟨rfl, rfl⟩; omega
  · rintro ⟨rfl, rfl⟩; omega
  · rintro ⟨rfl, rfl⟩
    have hq9 : q = 9 := by omega
    subst hq9
    exact absurd hq (by decide)
  · rintro ⟨rfl, rfl⟩
    have hq25 : q = 25 := by omega
    subst hq25
    exact absurd hq (by decide)
  · rintro ⟨rfl, rfl⟩
    have hq33 : q = 33 := by omega
    subst hq33
    exact absurd hq (by decide)
  · rintro ⟨rfl, rfl⟩
    have hq49 : q = 49 := by omega
    subst hq49
    exact absurd hq (by decide)

lemma pierpont_prime_gt_nineteen_structure {q : ℕ} (hq : Nat.Prime q) (hq19 : 19 < q)
    (h_smooth : ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) :
    ∃ u v : ℕ, q - 1 = 2 ^ u * 3 ^ v ∧ 1 ≤ u ∧ u ≤ q ∧ v ≤ q ∧
      (7 ≤ u ∨ 4 ≤ v ∨ (u, v) = (2, 2) ∨ (u, v) = (3, 2) ∨ (u, v) = (5, 1) ∨
       (u, v) = (2, 3) ∨ (u, v) = (6, 1) ∨ (u, v) = (4, 3) ∨ (u, v) = (6, 2)) := by
  rcases pierpont_prime_gt_seven_structure hq (by omega) h_smooth with
    ⟨u, v, hq1, hu1, huq, hvq, _, _, _, _, _, _, _⟩
  refine ⟨u, v, hq1, hu1, huq, hvq, ?_⟩
  by_cases hu7 : 7 ≤ u
  · exact Or.inl hu7
  · by_cases hv4 : 4 ≤ v
    · exact Or.inr (Or.inl hv4)
    · have h3_not : ¬ 3 ∣ q := fun h => by
        have := (hq.eq_one_or_self_of_dvd 3 h).resolve_left (by decide); omega
      have h5_not : ¬ 5 ∣ q := fun h => by
        have := (hq.eq_one_or_self_of_dvd 5 h).resolve_left (by decide); omega
      have h7_not : ¬ 7 ∣ q := fun h => by
        have := (hq.eq_one_or_self_of_dvd 7 h).resolve_left (by decide); omega
      have h17_not : ¬ 17 ∣ q := fun h => by
        have := (hq.eq_one_or_self_of_dvd 17 h).resolve_left (by decide); omega
      interval_cases u <;> interval_cases v <;> first | decide | omega

lemma pierpont_prime_gt_nineteen_ge_thirty_seven {q : ℕ} (hq : Nat.Prime q) (hq19 : 19 < q)
    (h_smooth : ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) :
    37 ≤ q ∧ (q ≠ 37 → 73 ≤ q) := by
  rcases pierpont_prime_gt_nineteen_structure hq hq19 h_smooth with
    ⟨u, v, hq1, hu1, _, _, hu7 | hv4 | h | h | h | h | h | h | h⟩
  · have h2 : 2 ^ 7 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu7
    have h3 : 1 ≤ 3 ^ v := pow_pos (by decide : 0 < 3) v
    have hmul := Nat.mul_le_mul h2 h3
    exact ⟨by omega, fun _ => by omega⟩
  · have h2 : 2 ^ 1 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu1
    have h3 : 3 ^ 4 ≤ 3 ^ v := Nat.pow_le_pow_right (by decide) hv4
    have hmul := Nat.mul_le_mul h2 h3
    exact ⟨by omega, fun _ => by omega⟩
  all_goals { injection h with h1 h2; subst h1 h2; exact ⟨by omega, fun _ => by omega⟩ }

lemma totient_pierpont_finset_bound {W : ℕ} :
    ∀ (m : ℕ) (A : Finset (ℕ × ℕ)), 0 < m →
    (∀ q, Nat.Prime q → ¬ q * q ∣ m) →
    (∀ q, Nat.Prime q → q ∣ m → ∃ p ∈ A, (q - 1) * (2 ^ p.1 * 3 ^ p.2) = W) →
    W * (m - φ m) ≤ (∑ p ∈ A, 2 ^ p.1 * 3 ^ p.2) * m := by
  intro m
  induction' m using Nat.strong_induction_on with m ih
  intro A hm_pos h_sqfree hA
  by_cases hm1 : m = 1
  · subst hm1
    simp
  · let q := m.minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime hm1
    have hq_dvd : q ∣ m := Nat.minFac_dvd m
    have hq_ge2 : 2 ≤ q := hq_prime.two_le
    let m' := m / q
    have hm_eq : m = q * m' := (Nat.mul_div_cancel' hq_dvd).symm
    have hm'_pos : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | hpos
      · rw [h0, mul_zero] at hm_eq; omega
      · exact hpos
    have hm'_lt : m' < m := Nat.div_lt_self hm_pos hq_ge2
    have hqm'_not_dvd : ¬ q ∣ m' := by
      intro hqm'
      rcases hqm' with ⟨k, hk⟩
      apply h_sqfree q hq_prime
      exact ⟨k, by rw [hm_eq, hk, mul_assoc]⟩
    have hcop : Nat.Coprime q m' := hq_prime.coprime_iff_not_dvd.mpr hqm'_not_dvd
    have htot_m : φ m = (q - 1) * φ m' := by
      rw [hm_eq, Nat.totient_mul hcop, Nat.totient_prime hq_prime]
    rcases hA q hq_prime hq_dvd with ⟨p₀, hp₀_mem, hp₀_eq⟩
    have hm'_sqfree : ∀ r, Nat.Prime r → ¬ r * r ∣ m' := by
      intro r hr hrr
      exact h_sqfree r hr (hm_eq ▸ dvd_mul_of_dvd_right hrr q)
    have hA' : ∀ r, Nat.Prime r → r ∣ m' → ∃ p ∈ A.erase p₀, (r - 1) * (2 ^ p.1 * 3 ^ p.2) = W := by
      intro r hr hrm'
      rcases hA r hr (hm_eq ▸ dvd_mul_of_dvd_right hrm' q) with ⟨p, hp_mem, hp_eq⟩
      refine ⟨p, Finset.mem_erase.mpr ⟨?_, hp_mem⟩, hp_eq⟩
      intro hp_eq_p₀
      subst hp_eq_p₀
      have hw_pos : 0 < 2 ^ p.1 * 3 ^ p.2 := Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
      have hrq1 : r - 1 = q - 1 := Nat.eq_of_mul_eq_mul_right hw_pos (hp_eq.trans hp₀_eq.symm)
      have hr_ge2 : 2 ≤ r := hr.two_le
      have hrq : r = q := by omega
      exact hqm'_not_dvd (hrq ▸ hrm')
    have h_ih := ih m' hm'_lt (A.erase p₀) hm'_pos hm'_sqfree hA'
    have h_sum : (∑ p ∈ A.erase p₀, 2 ^ p.1 * 3 ^ p.2) + 2 ^ p₀.1 * 3 ^ p₀.2 =
        ∑ p ∈ A, 2 ^ p.1 * 3 ^ p.2 :=
      Finset.sum_erase_add A (fun p => 2 ^ p.1 * 3 ^ p.2) hp₀_mem
    have htot_le : φ m' ≤ m' := Nat.totient_le m'
    have htot_m_le : φ m ≤ m := Nat.totient_le m
    have hW_le : W ≤ q * (2 ^ p₀.1 * 3 ^ p₀.2) := by
      rw [← hp₀_eq]
      exact Nat.mul_le_mul_right _ (by omega)
    have h_sub_m : W * (m - φ m) + W * ((q - 1) * φ m') = W * (q * m') := by
      rw [← htot_m, ← hm_eq, ← mul_add, Nat.sub_add_cancel htot_m_le]
    have h_sub_m' : W * (q * m') = q * (W * (m' - φ m')) + q * (W * φ m') := by
      have : W * (m' - φ m') + W * φ m' = W * m' := by
        rw [← mul_add, Nat.sub_add_cancel htot_le]
      calc W * (q * m') = q * (W * m') := by ring
        _ = q * (W * (m' - φ m') + W * φ m') := by rw [this]
        _ = q * (W * (m' - φ m')) + q * (W * φ m') := by ring
    have h_q1 : W * ((q - 1) * φ m') + W * φ m' = q * (W * φ m') := by
      have : (q - 1) * φ m' + φ m' = q * φ m' := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
      calc W * ((q - 1) * φ m') + W * φ m' = W * ((q - 1) * φ m' + φ m') := by ring
        _ = W * (q * φ m') := by rw [this]
        _ = q * (W * φ m') := by ring
    have h_decomp : W * (m - φ m) = q * (W * (m' - φ m')) + W * φ m' := by omega
    have h_le1 : q * (W * (m' - φ m')) ≤ q * ((∑ p ∈ A.erase p₀, 2 ^ p.1 * 3 ^ p.2) * m') :=
      Nat.mul_le_mul_left q h_ih
    have h_le2 : W * φ m' ≤ (q * (2 ^ p₀.1 * 3 ^ p₀.2)) * m' :=
      le_trans (Nat.mul_le_mul_left W htot_le) (Nat.mul_le_mul_right m' hW_le)
    have h_comb : q * ((∑ p ∈ A.erase p₀, 2 ^ p.1 * 3 ^ p.2) * m') +
        (q * (2 ^ p₀.1 * 3 ^ p₀.2)) * m' = (∑ p ∈ A, 2 ^ p.1 * 3 ^ p.2) * m := by
      rw [← h_sum, hm_eq]
      ring
    omega

lemma sum_range_two_pow (U : ℕ) : (∑ i ∈ Finset.range U, 2 ^ i) + 1 = 2 ^ U := by
  induction U with
  | zero => rfl
  | succ U ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma two_mul_sum_range_three_pow (K : ℕ) : 2 * (∑ j ∈ Finset.range K, 3 ^ j) + 1 = 3 ^ K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma finset_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

lemma finset_sum_insert_le {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]
    omega
  · rw [Finset.sum_insert ha]

lemma pierpont_sqfree_gt_nineteen_totient_bound {m : ℕ}
    (hm_pos : 0 < m) (h_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ m)
    (h_gt19 : ∀ q, Nat.Prime q → q ∣ m → 19 < q)
    (h_smooth : ∀ q, Nat.Prime q → q ∣ m → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) :
    3067 * m ≤ 3456 * φ m := by
  let U := m + 6
  let V := m + 3
  let f : ℕ × ℕ → ℕ := fun p => 2 ^ p.1 * 3 ^ p.2
  let A₁ : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range (m + 4)
  let A₂ : Finset (ℕ × ℕ) := Finset.range (m + 6) ×ˢ Finset.range m
  let p₁ : ℕ × ℕ := (m + 4, m + 1)
  let p₂ : ℕ × ℕ := (m + 3, m + 1)
  let p₃ : ℕ × ℕ := (m + 1, m + 2)
  let p₄ : ℕ × ℕ := (m + 4, m)
  let p₅ : ℕ × ℕ := (m, m + 2)
  let p₆ : ℕ × ℕ := (m + 2, m)
  let p₇ : ℕ × ℕ := (m, m + 1)
  let A₃ : Finset (ℕ × ℕ) := {p₁, p₂, p₃, p₄, p₅, p₆, p₇}
  let A : Finset (ℕ × ℕ) := A₁ ∪ A₂ ∪ A₃
  have h_prod1 : ∑ p ∈ A₁, f p = (∑ i ∈ Finset.range m, 2 ^ i) * (∑ j ∈ Finset.range (m + 4), 3 ^ j) := by
    dsimp [A₁, f]
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2m := sum_range_two_pow m
  have h3m4 := two_mul_sum_range_three_pow (m + 4)
  have h3m4_pow : 3 ^ (m + 4) = 81 * 3 ^ m := by rw [pow_add]; ring
  have h2_A1 : 2 * (∑ p ∈ A₁, f p) ≤ 81 * (2 ^ m * 3 ^ m) := by
    rw [h_prod1]
    have h_mul : (∑ i ∈ Finset.range m, 2 ^ i) * (2 * ∑ j ∈ Finset.range (m + 4), 3 ^ j) ≤
        (2 ^ m) * (81 * 3 ^ m) :=
      Nat.mul_le_mul (by omega) (by omega)
    linarith
  have h_prod2 : ∑ p ∈ A₂, f p = (∑ i ∈ Finset.range (m + 6), 2 ^ i) * (∑ j ∈ Finset.range m, 3 ^ j) := by
    dsimp [A₂, f]
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2m6 := sum_range_two_pow (m + 6)
  have h2m6_pow : 2 ^ (m + 6) = 64 * 2 ^ m := by rw [pow_add]; ring
  have h3m := two_mul_sum_range_three_pow m
  have h2_A2 : 2 * (∑ p ∈ A₂, f p) ≤ 64 * (2 ^ m * 3 ^ m) := by
    rw [h_prod2]
    have h_mul : (∑ i ∈ Finset.range (m + 6), 2 ^ i) * (2 * ∑ j ∈ Finset.range m, 3 ^ j) ≤
        (64 * 2 ^ m) * (3 ^ m) :=
      Nat.mul_le_mul (by omega) (by omega)
    linarith
  have h_A3_le : ∑ p ∈ A₃, f p ≤ f p₁ + f p₂ + f p₃ + f p₄ + f p₅ + f p₆ + f p₇ := by
    dsimp [A₃]
    have s1 := finset_sum_insert_le p₁ {p₂, p₃, p₄, p₅, p₆, p₇} f
    have s2 := finset_sum_insert_le p₂ {p₃, p₄, p₅, p₆, p₇} f
    have s3 := finset_sum_insert_le p₃ {p₄, p₅, p₆, p₇} f
    have s4 := finset_sum_insert_le p₄ {p₅, p₆, p₇} f
    have s5 := finset_sum_insert_le p₅ {p₆, p₇} f
    have s6 := finset_sum_insert_le p₆ {p₇} f
    have s7 : ∑ x ∈ ({p₇} : Finset (ℕ × ℕ)), f x = f p₇ := Finset.sum_singleton f p₇
    omega
  have hp1_val : f p₁ = 48 * (2 ^ m * 3 ^ m) := by dsimp [f, p₁]; rw [pow_add, pow_add]; ring
  have hp2_val : f p₂ = 24 * (2 ^ m * 3 ^ m) := by dsimp [f, p₂]; rw [pow_add, pow_add]; ring
  have hp3_val : f p₃ = 18 * (2 ^ m * 3 ^ m) := by dsimp [f, p₃]; rw [pow_add, pow_add]; ring
  have hp4_val : f p₄ = 16 * (2 ^ m * 3 ^ m) := by dsimp [f, p₄]; rw [pow_add]; ring
  have hp5_val : f p₅ = 9 * (2 ^ m * 3 ^ m) := by dsimp [f, p₅]; rw [pow_add]; ring
  have hp6_val : f p₆ = 4 * (2 ^ m * 3 ^ m) := by dsimp [f, p₆]; rw [pow_add]; ring
  have hp7_val : f p₇ = 3 * (2 ^ m * 3 ^ m) := by dsimp [f, p₇]; rw [pow_add]; ring
  have h_u12 : ∑ p ∈ A₁ ∪ A₂, f p ≤ ∑ p ∈ A₁, f p + ∑ p ∈ A₂, f p := finset_sum_union_le _ _ _
  have h_u123 : ∑ p ∈ A, f p ≤ ∑ p ∈ A₁ ∪ A₂, f p + ∑ p ∈ A₃, f p := finset_sum_union_le _ _ _
  have h2_A : 2 * (∑ p ∈ A, f p) ≤ 389 * (2 ^ m * 3 ^ m) := by omega
  have hA_cond : ∀ q, Nat.Prime q → q ∣ m → ∃ p ∈ A, (q - 1) * (2 ^ p.1 * 3 ^ p.2) = 2 ^ U * 3 ^ V := by
    intro q hq hqm
    have hq_le : q ≤ m := Nat.le_of_dvd hm_pos hqm
    rcases pierpont_prime_gt_nineteen_structure hq (h_gt19 q hq hqm) (h_smooth q hq hqm) with
      ⟨u, v, hq1, hu1, huq, hvq, h_cases⟩
    have huU : u ≤ U := by omega
    have hvV : v ≤ V := by omega
    refine ⟨(U - u, V - v), ?_, ?_⟩
    · rcases h_cases with hu7 | hv4 | h22 | h32 | h51 | h23 | h61 | h43 | h62
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩))
      · have hp : (U - u, V - v) = p₁ := by injection h22 with h1 h2; ext <;> dsimp [U, V, p₁] <;> omega
        rw [hp]; exact Finset.mem_union_right _ (by simp [A₃])
      · have hp : (U - u, V - v) = p₂ := by injection h32 with h1 h2; ext <;> dsimp [U, V, p₂] <;> omega
        rw [hp]; exact Finset.mem_union_right _ (by simp [A₃])
      · have hp : (U - u, V - v) = p₃ := by injection h51 with h1 h2; ext <;> dsimp [U, V, p₃] <;> omega
        rw [hp]; exact Finset.mem_union_right _ (by simp [A₃])
      · have hp : (U - u, V - v) = p₄ := by injection h23 with h1 h2; ext <;> dsimp [U, V, p₄] <;> omega
        rw [hp]; exact Finset.mem_union_right _ (by simp [A₃])
      · have hp : (U - u, V - v) = p₅ := by injection h61 with h1 h2; ext <;> dsimp [U, V, p₅] <;> omega
        rw [hp]; exact Finset.mem_union_right _ (by simp [A₃])
      · have hp : (U - u, V - v) = p₆ := by injection h43 with h1 h2; ext <;> dsimp [U, V, p₆] <;> omega
        rw [hp]; exact Finset.mem_union_right _ (by simp [A₃])
      · have hp : (U - u, V - v) = p₇ := by injection h62 with h1 h2; ext <;> dsimp [U, V, p₇] <;> omega
        rw [hp]; exact Finset.mem_union_right _ (by simp [A₃])
    · dsimp
      rw [hq1]
      have h2_add : 2 ^ u * 2 ^ (U - u) = 2 ^ U := by rw [← pow_add, Nat.add_sub_of_le huU]
      have h3_add : 3 ^ v * 3 ^ (V - v) = 3 ^ V := by rw [← pow_add, Nat.add_sub_of_le hvV]
      calc (2 ^ u * 3 ^ v) * (2 ^ (U - u) * 3 ^ (V - v))
          = (2 ^ u * 2 ^ (U - u)) * (3 ^ v * 3 ^ (V - v)) := by ring
        _ = 2 ^ U * 3 ^ V := by rw [h2_add, h3_add]
  have h_bound := totient_pierpont_finset_bound m A hm_pos h_sqfree hA_cond
  have hK_pos : 0 < 2 ^ m * 3 ^ m := Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
  have hW_val : 2 ^ U * 3 ^ V = 1728 * (2 ^ m * 3 ^ m) := by dsimp [U, V]; rw [pow_add, pow_add]; ring
  have htot_le : φ m ≤ m := Nat.totient_le m
  have h_sub_m : (2 ^ U * 3 ^ V) * (m - φ m) + (2 ^ U * 3 ^ V) * φ m = (2 ^ U * 3 ^ V) * m := by
    rw [← mul_add, Nat.sub_add_cancel htot_le]
  change (2 ^ U * 3 ^ V) * (m - φ m) ≤ (∑ p ∈ A, f p) * m at h_bound
  nlinarith

lemma not_prime_of_sub_one_eq_mul {q a b : ℕ} (hq : Nat.Prime q) (ha : 1 < a) (hb : 1 < b)
    (heq : q - 1 + 1 = a * b) : False := by
  have hq_pos : 1 ≤ q := hq.pos
  have hq_eq : q = a * b := by omega
  have hdvd : a ∣ q := ⟨b, hq_eq⟩
  have := (hq.eq_one_or_self_of_dvd a hdvd).resolve_left (by omega)
  nlinarith

lemma pierpont_prime_gt_seventy_three_structure {q : ℕ} (hq : Nat.Prime q) (hq73 : 73 < q)
    (h_smooth : ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) :
    ∃ u v : ℕ, q - 1 = 2 ^ u * 3 ^ v ∧ 1 ≤ u ∧ u ≤ q ∧ v ≤ q ∧
      (11 ≤ u ∨ 5 ≤ v ∨ (u, v) = (5, 1) ∨ (u, v) = (2, 3) ∨ (u, v) = (1, 4) ∨
       (u, v) = (6, 1) ∨ (u, v) = (8, 0) ∨ (u, v) = (4, 3) ∨ (u, v) = (6, 2) ∨
       (u, v) = (8, 1) ∨ (u, v) = (7, 2) ∨ (u, v) = (4, 4) ∨ (u, v) = (5, 4) ∨
       (u, v) = (7, 3) ∨ (u, v) = (7, 4)) := by
  rcases pierpont_prime_gt_nineteen_structure hq (by omega) h_smooth with
    ⟨u, v, hq1, hu1, huq, hvq, hu7 | hv4 | h22 | h32 | h51 | h23 | h61 | h43 | h62⟩
  · refine ⟨u, v, hq1, hu1, huq, hvq, ?_⟩
    by_cases hu11 : 11 ≤ u
    · exact Or.inl hu11
    · by_cases hv5 : 5 ≤ v
      · exact Or.inr (Or.inl hv5)
      · have h_comp : q - 1 + 1 = 2 ^ u * 3 ^ v + 1 := by rw [hq1]
        interval_cases u <;> interval_cases v
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 43) (by decide) (by decide) h_comp)
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 77) (by decide) (by decide) h_comp)
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 461) (by decide) (by decide) h_comp)
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 31) (b := 223) (by decide) (by decide) h_comp)
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 89) (b := 233) (by decide) (by decide) h_comp)
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 171) (by decide) (by decide) h_comp)
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 29) (b := 53) (by decide) (by decide) h_comp)
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 11) (b := 419) (by decide) (by decide) h_comp)
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 2765) (by decide) (by decide) h_comp)
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 67) (b := 619) (by decide) (by decide) h_comp)
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 205) (by decide) (by decide) h_comp)
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 7) (b := 439) (by decide) (by decide) h_comp)
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 13) (b := 709) (by decide) (by decide) h_comp)
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 43) (b := 643) (by decide) (by decide) h_comp)
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 16589) (by decide) (by decide) h_comp)
  · refine ⟨u, v, hq1, hu1, huq, hvq, ?_⟩
    by_cases hv5 : 5 ≤ v
    · exact Or.inr (Or.inl hv5)
    · have hv_eq : v = 4 := by omega
      subst hv_eq
      have h_comp : q - 1 + 1 = 2 ^ u * 3 ^ 4 + 1 := by rw [hq1]
      by_cases hu7 : 7 ≤ u
      · by_cases hu11 : 11 ≤ u
        · exact Or.inl hu11
        · interval_cases u
          · decide
          · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 89) (b := 233) (by decide) (by decide) h_comp)
          · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 67) (b := 619) (by decide) (by decide) h_comp)
          · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 16589) (by decide) (by decide) h_comp)
      · interval_cases u
        · decide
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 65) (by decide) (by decide) h_comp)
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 11) (b := 59) (by decide) (by decide) h_comp)
        · decide
        · decide
        · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 1037) (by decide) (by decide) h_comp)
  · injection h22 with hu hv; subst hu hv; omega
  · injection h32 with hu hv; subst hu hv; omega
  · exact ⟨u, v, hq1, hu1, huq, hvq, Or.inr (Or.inr (Or.inl h51))⟩
  · exact ⟨u, v, hq1, hu1, huq, hvq, Or.inr (Or.inr (Or.inr (Or.inl h23)))⟩
  · exact ⟨u, v, hq1, hu1, huq, hvq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h61)))))⟩
  · exact ⟨u, v, hq1, hu1, huq, hvq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h43)))))))⟩
  · exact ⟨u, v, hq1, hu1, huq, hvq, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h62))))))))⟩

lemma finset_sum_seven_le {α : Type*} [DecidableEq α] (a₁ a₂ a₃ a₄ a₅ a₆ a₇ : α) (f : α → ℕ) :
    ∑ x ∈ ({a₁, a₂, a₃, a₄, a₅, a₆, a₇} : Finset α), f x ≤
      f a₁ + f a₂ + f a₃ + f a₄ + f a₅ + f a₆ + f a₇ := by
  have s1 := finset_sum_insert_le a₁ {a₂, a₃, a₄, a₅, a₆, a₇} f
  have s2 := finset_sum_insert_le a₂ {a₃, a₄, a₅, a₆, a₇} f
  have s3 := finset_sum_insert_le a₃ {a₄, a₅, a₆, a₇} f
  have s4 := finset_sum_insert_le a₄ {a₅, a₆, a₇} f
  have s5 := finset_sum_insert_le a₅ {a₆, a₇} f
  have s6 := finset_sum_insert_le a₆ {a₇} f
  have s7 : ∑ x ∈ ({a₇} : Finset α), f x = f a₇ := Finset.sum_singleton f a₇
  omega

lemma finset_sum_six_le {α : Type*} [DecidableEq α] (a₁ a₂ a₃ a₄ a₅ a₆ : α) (f : α → ℕ) :
    ∑ x ∈ ({a₁, a₂, a₃, a₄, a₅, a₆} : Finset α), f x ≤
      f a₁ + f a₂ + f a₃ + f a₄ + f a₅ + f a₆ := by
  have s1 := finset_sum_insert_le a₁ {a₂, a₃, a₄, a₅, a₆} f
  have s2 := finset_sum_insert_le a₂ {a₃, a₄, a₅, a₆} f
  have s3 := finset_sum_insert_le a₃ {a₄, a₅, a₆} f
  have s4 := finset_sum_insert_le a₄ {a₅, a₆} f
  have s5 := finset_sum_insert_le a₅ {a₆} f
  have s6 : ∑ x ∈ ({a₆} : Finset α), f x = f a₆ := Finset.sum_singleton f a₆
  omega

lemma pierpont_sqfree_gt_seventy_three_totient_bound {m : ℕ}
    (hm_pos : 0 < m) (h_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ m)
    (h_gt73 : ∀ q, Nat.Prime q → q ∣ m → 73 < q)
    (h_smooth : ∀ q, Nat.Prime q → q ∣ m → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) :
    52511 * m ≤ 55296 * φ m := by
  let U := m + 10
  let V := m + 4
  let f : ℕ × ℕ → ℕ := fun p => 2 ^ p.1 * 3 ^ p.2
  let A₁ : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range (m + 5)
  let A₂ : Finset (ℕ × ℕ) := Finset.range (m + 10) ×ˢ Finset.range m
  let p₁ : ℕ × ℕ := (m + 5, m + 3)
  let p₂ : ℕ × ℕ := (m + 8, m + 1)
  let p₃ : ℕ × ℕ := (m + 9, m)
  let p₄ : ℕ × ℕ := (m + 4, m + 3)
  let p₅ : ℕ × ℕ := (m + 2, m + 4)
  let p₆ : ℕ × ℕ := (m + 6, m + 1)
  let p₇ : ℕ × ℕ := (m + 4, m + 2)
  let p₈ : ℕ × ℕ := (m + 2, m + 3)
  let p₉ : ℕ × ℕ := (m + 3, m + 2)
  let p₁₀ : ℕ × ℕ := (m + 6, m)
  let p₁₁ : ℕ × ℕ := (m + 5, m)
  let p₁₂ : ℕ × ℕ := (m + 3, m + 1)
  let p₁₃ : ℕ × ℕ := (m + 3, m)
  let A₃ : Finset (ℕ × ℕ) := {p₁, p₂, p₃, p₄, p₅, p₆, p₇}
  let A₄ : Finset (ℕ × ℕ) := {p₈, p₉, p₁₀, p₁₁, p₁₂, p₁₃}
  let A : Finset (ℕ × ℕ) := A₁ ∪ A₂ ∪ A₃ ∪ A₄
  have h_prod1 : ∑ p ∈ A₁, f p = (∑ i ∈ Finset.range m, 2 ^ i) * (∑ j ∈ Finset.range (m + 5), 3 ^ j) := by
    dsimp [A₁, f]
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2m := sum_range_two_pow m
  have h3m5 := two_mul_sum_range_three_pow (m + 5)
  have h3m5_pow : 3 ^ (m + 5) = 243 * 3 ^ m := by rw [pow_add]; ring
  have h2_A1 : 2 * (∑ p ∈ A₁, f p) ≤ 243 * (2 ^ m * 3 ^ m) := by
    rw [h_prod1]
    have h_mul : (∑ i ∈ Finset.range m, 2 ^ i) * (2 * ∑ j ∈ Finset.range (m + 5), 3 ^ j) ≤
        (2 ^ m) * (243 * 3 ^ m) :=
      Nat.mul_le_mul (by omega) (by omega)
    linarith
  have h_prod2 : ∑ p ∈ A₂, f p = (∑ i ∈ Finset.range (m + 10), 2 ^ i) * (∑ j ∈ Finset.range m, 3 ^ j) := by
    dsimp [A₂, f]
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have h2m10 := sum_range_two_pow (m + 10)
  have h2m10_pow : 2 ^ (m + 10) = 1024 * 2 ^ m := by rw [pow_add]; ring
  have h3m := two_mul_sum_range_three_pow m
  have h2_A2 : 2 * (∑ p ∈ A₂, f p) ≤ 1024 * (2 ^ m * 3 ^ m) := by
    rw [h_prod2]
    have h_mul : (∑ i ∈ Finset.range (m + 10), 2 ^ i) * (2 * ∑ j ∈ Finset.range m, 3 ^ j) ≤
        (1024 * 2 ^ m) * (3 ^ m) :=
      Nat.mul_le_mul (by omega) (by omega)
    linarith
  have h_A3_le : ∑ p ∈ A₃, f p ≤ f p₁ + f p₂ + f p₃ + f p₄ + f p₅ + f p₆ + f p₇ :=
    finset_sum_seven_le p₁ p₂ p₃ p₄ p₅ p₆ p₇ f
  have h_A4_le : ∑ p ∈ A₄, f p ≤ f p₈ + f p₉ + f p₁₀ + f p₁₁ + f p₁₂ + f p₁₃ :=
    finset_sum_six_le p₈ p₉ p₁₀ p₁₁ p₁₂ p₁₃ f
  have hp1_val : f p₁ = 864 * (2 ^ m * 3 ^ m) := by dsimp [f, p₁]; rw [pow_add, pow_add]; ring
  have hp2_val : f p₂ = 768 * (2 ^ m * 3 ^ m) := by dsimp [f, p₂]; rw [pow_add, pow_add]; ring
  have hp3_val : f p₃ = 512 * (2 ^ m * 3 ^ m) := by dsimp [f, p₃]; rw [pow_add]; ring
  have hp4_val : f p₄ = 432 * (2 ^ m * 3 ^ m) := by dsimp [f, p₄]; rw [pow_add, pow_add]; ring
  have hp5_val : f p₅ = 324 * (2 ^ m * 3 ^ m) := by dsimp [f, p₅]; rw [pow_add, pow_add]; ring
  have hp6_val : f p₆ = 192 * (2 ^ m * 3 ^ m) := by dsimp [f, p₆]; rw [pow_add, pow_add]; ring
  have hp7_val : f p₇ = 144 * (2 ^ m * 3 ^ m) := by dsimp [f, p₇]; rw [pow_add, pow_add]; ring
  have hp8_val : f p₈ = 108 * (2 ^ m * 3 ^ m) := by dsimp [f, p₈]; rw [pow_add, pow_add]; ring
  have hp9_val : f p₉ = 72 * (2 ^ m * 3 ^ m) := by dsimp [f, p₉]; rw [pow_add, pow_add]; ring
  have hp10_val : f p₁₀ = 64 * (2 ^ m * 3 ^ m) := by dsimp [f, p₁₀]; rw [pow_add]; ring
  have hp11_val : f p₁₁ = 32 * (2 ^ m * 3 ^ m) := by dsimp [f, p₁₁]; rw [pow_add]; ring
  have hp12_val : f p₁₂ = 24 * (2 ^ m * 3 ^ m) := by dsimp [f, p₁₂]; rw [pow_add, pow_add]; ring
  have hp13_val : f p₁₃ = 8 * (2 ^ m * 3 ^ m) := by dsimp [f, p₁₃]; rw [pow_add]; ring
  have h_u12 : ∑ p ∈ A₁ ∪ A₂, f p ≤ ∑ p ∈ A₁, f p + ∑ p ∈ A₂, f p := finset_sum_union_le _ _ _
  have h_u123 : ∑ p ∈ A₁ ∪ A₂ ∪ A₃, f p ≤ ∑ p ∈ A₁ ∪ A₂, f p + ∑ p ∈ A₃, f p := finset_sum_union_le _ _ _
  have h_u1234 : ∑ p ∈ A, f p ≤ ∑ p ∈ A₁ ∪ A₂ ∪ A₃, f p + ∑ p ∈ A₄, f p := finset_sum_union_le _ _ _
  have h2_A : 2 * (∑ p ∈ A, f p) ≤ 8355 * (2 ^ m * 3 ^ m) := by linarith
  have hA_cond : ∀ q, Nat.Prime q → q ∣ m → ∃ p ∈ A, (q - 1) * (2 ^ p.1 * 3 ^ p.2) = 2 ^ U * 3 ^ V := by
    intro q hq hqm
    have hq_le : q ≤ m := Nat.le_of_dvd hm_pos hqm
    rcases pierpont_prime_gt_seventy_three_structure hq (h_gt73 q hq hqm) (h_smooth q hq hqm) with
      ⟨u, v, hq1, hu1, huq, hvq, h_cases⟩
    have huU : u ≤ U := by omega
    have hvV : v ≤ V := by omega
    refine ⟨(U - u, V - v), ?_, ?_⟩
    · rcases h_cases with hu11 | hv5 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩)))
      · have hp : (U - u, V - v) = p₁ := by injection h1 with _ _; ext <;> dsimp [U, V, p₁] <;> omega
        rw [hp]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [A₃]))
      · have hp : (U - u, V - v) = p₂ := by injection h2 with _ _; ext <;> dsimp [U, V, p₂] <;> omega
        rw [hp]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [A₃]))
      · have hp : (U - u, V - v) = p₃ := by injection h3 with _ _; ext <;> dsimp [U, V, p₃] <;> omega
        rw [hp]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [A₃]))
      · have hp : (U - u, V - v) = p₄ := by injection h4 with _ _; ext <;> dsimp [U, V, p₄] <;> omega
        rw [hp]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [A₃]))
      · have hp : (U - u, V - v) = p₅ := by injection h5 with _ _; ext <;> dsimp [U, V, p₅] <;> omega
        rw [hp]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [A₃]))
      · have hp : (U - u, V - v) = p₆ := by injection h6 with _ _; ext <;> dsimp [U, V, p₆] <;> omega
        rw [hp]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [A₃]))
      · have hp : (U - u, V - v) = p₇ := by injection h7 with _ _; ext <;> dsimp [U, V, p₇] <;> omega
        rw [hp]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [A₃]))
      · have hp : (U - u, V - v) = p₈ := by injection h8 with _ _; ext <;> dsimp [U, V, p₈] <;> omega
        rw [hp]; exact Finset.mem_union_right _ (by simp [A₄])
      · have hp : (U - u, V - v) = p₉ := by injection h9 with _ _; ext <;> dsimp [U, V, p₉] <;> omega
        rw [hp]; exact Finset.mem_union_right _ (by simp [A₄])
      · have hp : (U - u, V - v) = p₁₀ := by injection h10 with _ _; ext <;> dsimp [U, V, p₁₀] <;> omega
        rw [hp]; exact Finset.mem_union_right _ (by simp [A₄])
      · have hp : (U - u, V - v) = p₁₁ := by injection h11 with _ _; ext <;> dsimp [U, V, p₁₁] <;> omega
        rw [hp]; exact Finset.mem_union_right _ (by simp [A₄])
      · have hp : (U - u, V - v) = p₁₂ := by injection h12 with _ _; ext <;> dsimp [U, V, p₁₂] <;> omega
        rw [hp]; exact Finset.mem_union_right _ (by simp [A₄])
      · have hp : (U - u, V - v) = p₁₃ := by injection h13 with _ _; ext <;> dsimp [U, V, p₁₃] <;> omega
        rw [hp]; exact Finset.mem_union_right _ (by simp [A₄])
    · dsimp
      rw [hq1]
      have h2_add : 2 ^ u * 2 ^ (U - u) = 2 ^ U := by rw [← pow_add, Nat.add_sub_of_le huU]
      have h3_add : 3 ^ v * 3 ^ (V - v) = 3 ^ V := by rw [← pow_add, Nat.add_sub_of_le hvV]
      calc (2 ^ u * 3 ^ v) * (2 ^ (U - u) * 3 ^ (V - v))
          = (2 ^ u * 2 ^ (U - u)) * (3 ^ v * 3 ^ (V - v)) := by ring
        _ = 2 ^ U * 3 ^ V := by rw [h2_add, h3_add]
  have h_bound := totient_pierpont_finset_bound m A hm_pos h_sqfree hA_cond
  have hK_pos : 0 < 2 ^ m * 3 ^ m := Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
  have hW_val : 2 ^ U * 3 ^ V = 82944 * (2 ^ m * 3 ^ m) := by dsimp [U, V]; rw [pow_add, pow_add]; ring
  have htot_le : φ m ≤ m := Nat.totient_le m
  have h_sub_m : (2 ^ U * 3 ^ V) * (m - φ m) + (2 ^ U * 3 ^ V) * φ m = (2 ^ U * 3 ^ V) * m := by
    rw [← mul_add, Nat.sub_add_cancel htot_le]
  change (2 ^ U * 3 ^ V) * (m - φ m) ≤ (∑ p ∈ A, f p) * m at h_bound
  have h_bound2 : 2 * ((2 ^ U * 3 ^ V) * (m - φ m)) ≤ 8355 * (2 ^ m * 3 ^ m) * m := by
    calc 2 * ((2 ^ U * 3 ^ V) * (m - φ m)) ≤ 2 * ((∑ p ∈ A, f p) * m) := Nat.mul_le_mul_left 2 h_bound
      _ = (2 * ∑ p ∈ A, f p) * m := by ring
      _ ≤ (8355 * (2 ^ m * 3 ^ m)) * m := Nat.mul_le_mul_right m h2_A
  have h_final : (2 ^ m * 3 ^ m) * (2 * (52511 * m)) ≤ (2 ^ m * 3 ^ m) * (2 * (55296 * φ m)) := by
    clear h_prod1 h2m h3m5 h3m5_pow h2_A1 h_prod2 h2m10 h2m10_pow h3m h2_A2
      h_A3_le h_A4_le hp1_val hp2_val hp3_val hp4_val hp5_val hp6_val hp7_val
      hp8_val hp9_val hp10_val hp11_val hp12_val hp13_val h_u12 h_u123 h_u1234 hA_cond h2_A h_bound
    rw [hW_val] at h_sub_m h_bound2
    linarith
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h_final hK_pos) (by decide : 0 < 2)

lemma pierpont_sqfree_prime_step {P A B n : ℕ} (hP : Nat.Prime P)
    (h_ih : ∀ m : ℕ, m ∣ n → 0 < m → (∀ q, Nat.Prime q → ¬ q * q ∣ m) →
      (∀ q, Nat.Prime q → q ∣ m → P < q) →
      (∀ q, Nat.Prime q → q ∣ m → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) →
      A * m ≤ B * φ m)
    (hn_pos : 0 < n)
    (hn_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ n)
    (hn_ge : ∀ q, Nat.Prime q → q ∣ n → P ≤ q)
    (hn_smooth : ∀ q, Nat.Prime q → q ∣ n → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) :
    A * (P - 1) * n ≤ B * P * φ n := by
  by_cases hPn : P ∣ n
  · rcases hPn with ⟨m, rfl⟩
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hn_pos
      · exact hpos
    have hPm_not : ¬ P ∣ m := fun hPm => hn_sqfree P hP (mul_dvd_mul_left P hPm)
    have hcop : Nat.Coprime P m := hP.coprime_iff_not_dvd.mpr hPm_not
    have htot : φ (P * m) = (P - 1) * φ m := by
      rw [Nat.totient_mul hcop, Nat.totient_prime hP]
    have hm_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ m :=
      fun q hq hqq => hn_sqfree q hq (dvd_mul_of_dvd_right hqq P)
    have hm_gt : ∀ q, Nat.Prime q → q ∣ m → P < q := by
      intro q hq hqm
      have hle := hn_ge q hq (dvd_mul_of_dvd_right hqm P)
      have hne : q ≠ P := fun h => hPm_not (h ▸ hqm)
      omega
    have hm_smooth : ∀ q, Nat.Prime q → q ∣ m → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3 :=
      fun q hq hqm => hn_smooth q hq (dvd_mul_of_dvd_right hqm P)
    have h_bound := h_ih m (dvd_mul_left m P) hm_pos hm_sqfree hm_gt hm_smooth
    rw [htot]
    calc A * (P - 1) * (P * m) = P * (P - 1) * (A * m) := by ring
      _ ≤ P * (P - 1) * (B * φ m) := Nat.mul_le_mul_left _ h_bound
      _ = B * P * ((P - 1) * φ m) := by ring
  · have hn_gt : ∀ q, Nat.Prime q → q ∣ n → P < q := by
      intro q hq hqn
      have hle := hn_ge q hq hqn
      have hne : q ≠ P := fun h => hPn (h ▸ hqn)
      omega
    have h_bound := h_ih n dvd_rfl hn_pos hn_sqfree hn_gt hn_smooth
    have hP_pos : 1 ≤ P := hP.pos
    calc A * (P - 1) * n ≤ A * P * n :=
        Nat.mul_le_mul_right n (Nat.mul_le_mul_left A (by omega))
      _ = P * (A * n) := by ring
      _ ≤ P * (B * φ n) := Nat.mul_le_mul_left P h_bound
      _ = B * P * φ n := by ring

lemma pierpont_sqfree_gt_seven_totient_bound {m : ℕ}
    (hm_pos : 0 < m) (h_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ m)
    (h_gt7 : ∀ q, Nat.Prime q → q ∣ m → 7 < q)
    (h_smooth : ∀ q, Nat.Prime q → q ∣ m → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) :
    8506782 * m ≤ 11341499 * φ m ∧ 3 * m < 4 * φ m ∧ 3067 * m ≤ 4199 * φ m ∧
    61 * m ≤ 96 * φ m ∧ 13 * m ≤ 24 * φ m := by
  have h_gt37 : ∀ k : ℕ, 0 < k → (∀ q, Nat.Prime q → ¬ q * q ∣ k) →
      (∀ q, Nat.Prime q → q ∣ k → 37 < q) →
      (∀ q, Nat.Prime q → q ∣ k → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) →
      52511 * k ≤ 56064 * φ k := by
    intro k hk_pos hk_sqfree hk_gt37 hk_smooth
    have hk_ge73 : ∀ q, Nat.Prime q → q ∣ k → 73 ≤ q := by
      intro q hq hqk
      have h37 := hk_gt37 q hq hqk
      exact (pierpont_prime_gt_nineteen_ge_thirty_seven hq (by omega) (hk_smooth q hq hqk)).2 (by omega)
    have h73 := pierpont_sqfree_prime_step (P := 73) (A := 52511) (B := 55296) (by decide)
      (fun m' _ hm' hsq hgt hsm => pierpont_sqfree_gt_seventy_three_totient_bound hm' hsq hgt hsm)
      hk_pos hk_sqfree hk_ge73 hk_smooth
    omega
  have h_gt19 : ∀ k : ℕ, 0 < k → (∀ q, Nat.Prime q → ¬ q * q ∣ k) →
      (∀ q, Nat.Prime q → q ∣ k → 19 < q) →
      (∀ q, Nat.Prime q → q ∣ k → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) →
      157533 * k ≤ 172864 * φ k := by
    intro k hk_pos hk_sqfree hk_gt19 hk_smooth
    have hk_ge37 : ∀ q, Nat.Prime q → q ∣ k → 37 ≤ q :=
      fun q hq hqk => (pierpont_prime_gt_nineteen_ge_thirty_seven hq (hk_gt19 q hq hqk) (hk_smooth q hq hqk)).1
    have h37 := pierpont_sqfree_prime_step (P := 37) (A := 52511) (B := 56064) (by decide)
      (fun m' _ hm' hsq hgt hsm => h_gt37 m' hm' hsq hgt hsm)
      hk_pos hk_sqfree hk_ge37 hk_smooth
    omega
  have h_ge19_of_gt17 : ∀ k : ℕ, (∀ q, Nat.Prime q → q ∣ k → 17 < q) →
      (∀ q, Nat.Prime q → q ∣ k → 19 ≤ q) := by
    intro k hk_gt17 q hq hqk
    have h17 := hk_gt17 q hq hqk
    by_contra hlt19
    have hq18 : q = 18 := by omega
    subst hq18
    exact absurd hq (by decide)
  have h_ge17_of_gt13 : ∀ k : ℕ, (∀ q, Nat.Prime q → q ∣ k → 13 < q) →
      (∀ q, Nat.Prime q → q ∣ k → 17 ≤ q) := by
    intro k hk_gt13 q hq hqk
    have h13 := hk_gt13 q hq hqk
    by_contra hlt17
    interval_cases q <;> exact absurd hq (by decide)
  have h_gt17 : ∀ k : ℕ, 0 < k → (∀ q, Nat.Prime q → ¬ q * q ∣ k) →
      (∀ q, Nat.Prime q → q ∣ k → 17 < q) →
      (∀ q, Nat.Prime q → q ∣ k → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) →
      1417797 * k ≤ 1642208 * φ k := by
    intro k hk_pos hk_sqfree hk_gt17 hk_smooth
    have h19 := pierpont_sqfree_prime_step (P := 19) (A := 157533) (B := 172864) (by decide)
      (fun m' _ hm' hsq hgt hsm => h_gt19 m' hm' hsq hgt hsm)
      hk_pos hk_sqfree (h_ge19_of_gt17 k hk_gt17) hk_smooth
    omega
  have h_gt13 : ∀ k : ℕ, 0 < k → (∀ q, Nat.Prime q → ¬ q * q ∣ k) →
      (∀ q, Nat.Prime q → q ∣ k → 13 < q) →
      (∀ q, Nat.Prime q → q ∣ k → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) →
      1417797 * k ≤ 1744846 * φ k := by
    intro k hk_pos hk_sqfree hk_gt13 hk_smooth
    have h17 := pierpont_sqfree_prime_step (P := 17) (A := 1417797) (B := 1642208) (by decide)
      (fun m' _ hm' hsq hgt hsm => h_gt17 m' hm' hsq hgt hsm)
      hk_pos hk_sqfree (h_ge17_of_gt13 k hk_gt13) hk_smooth
    omega
  have hm_ge13 : ∀ q, Nat.Prime q → q ∣ m → 13 ≤ q := by
    intro q hq hqm
    have h7 := h_gt7 q hq hqm
    by_contra hlt13
    interval_cases q
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
    · rcases h_smooth 11 hq hqm 5 (by decide) (by decide) with h | h <;> omega
    · exact absurd hq (by decide)
  have h13 := pierpont_sqfree_prime_step (P := 13) (A := 1417797) (B := 1744846) (by decide)
    (fun m' _ hm' hsq hgt hsm => h_gt13 m' hm' hsq hgt hsm)
    hm_pos h_sqfree hm_ge13 h_smooth
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma pierpont_sqfree_gt_five_totient_bound {n₁ : ℕ}
    (hn₁_pos : 0 < n₁) (h_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ n₁)
    (h_gt5 : ∀ q, Nat.Prime q → q ∣ n₁ → 5 < q)
    (h_smooth : ∀ q, Nat.Prime q → q ∣ n₁ → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) :
    51040692 * n₁ ≤ 79390493 * φ n₁ ∧ 9 * n₁ < 14 * φ n₁ ∧ 61 * n₁ ≤ 112 * φ n₁ ∧
    (¬ 7 ∣ n₁ → 3 * n₁ < 4 * φ n₁) := by
  have hn₁_ge7 : ∀ q, Nat.Prime q → q ∣ n₁ → 7 ≤ q := by
    intro q hq hqn₁
    have h5 := h_gt5 q hq hqn₁
    by_contra hlt7
    have hq6 : q = 6 := by omega
    subst hq6
    exact absurd hq (by decide)
  have h7 := pierpont_sqfree_prime_step (P := 7) (A := 8506782) (B := 11341499) (by decide)
    (fun m _ hm hsq hgt hsm => (pierpont_sqfree_gt_seven_totient_bound hm hsq hgt hsm).1)
    hn₁_pos h_sqfree hn₁_ge7 h_smooth
  refine ⟨by omega, by omega, by omega, fun h_not7 => ?_⟩
  have h_gt7 : ∀ q, Nat.Prime q → q ∣ n₁ → 7 < q := by
    intro q hq hqn₁
    have hge7 := hn₁_ge7 q hq hqn₁
    have hne7 : q ≠ 7 := fun h => h_not7 (h ▸ hqn₁)
    omega
  exact (pierpont_sqfree_gt_seven_totient_bound hn₁_pos h_sqfree h_gt7 h_smooth).2.1

lemma pierpont_sqfree_ge_five_totient_bound {n₀ : ℕ}
    (hn₀_pos : 0 < n₀) (h_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ n₀)
    (h_ge5 : ∀ q, Nat.Prime q → q ∣ n₀ → 5 ≤ q)
    (h_smooth : ∀ q, Nat.Prime q → q ∣ n₀ → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) :
    204162768 * n₀ ≤ 396952465 * φ n₀ ∧ n₀ < 2 * φ n₀ ∧ 18 * n₀ < 35 * φ n₀ ∧
    13 * n₀ ≤ 35 * φ n₀ := by
  have h5 := pierpont_sqfree_prime_step (P := 5) (A := 51040692) (B := 79390493) (by decide)
    (fun m _ hm hsq hgt hsm => (pierpont_sqfree_gt_five_totient_bound hm hsq hgt hsm).1)
    hn₀_pos h_sqfree h_ge5 h_smooth
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Unconditional Six-Smooth Obstruction Theorem:
No integer of the form `6 * k` with `0 < k` and `rad(k) ∣ 6` (i.e. `2 ^ a * 3 ^ b` with `a, b ≥ 1`)
can ever be `n` or `n + 1` in a solution `φ n = φ (n + 1)`.
Proof combines `erdos_1003_six_smooth_structure` (`3 * φ n₀ ≤ n₀ + 1` and `n₀` is a squarefree
product of Pierpont primes `≥ 5`) with `pierpont_sqfree_ge_five_totient_bound` (`13 * n₀ ≤ 35 * φ n₀`). -/
theorem erdos_1003_six_smooth_obstruction {n k : ℕ}
    (hsol : φ n = φ (n + 1)) (hk_pos : 0 < k)
    (hk : ∀ l, Nat.Prime l → l ∣ k → l ∣ 6) :
    n ≠ 6 * k ∧ n + 1 ≠ 6 * k := by
  have h_obs : ∀ n₀ n₁ : ℕ, φ n₀ = φ n₁ → (n₀ + 1 = n₁ ∨ n₁ + 1 = n₀) → n₁ = 6 * k → False := by
    intro n₀ n₁ hsol₀ hgap hn₁
    rcases erdos_1003_six_smooth_structure hsol₀ hgap hk_pos hk hn₁ with
      ⟨_, h3phi_le, h_ge5, h_sqfree, h_smooth⟩
    have hn₀_ge5 : 5 ≤ n₀ := by omega
    have h_bound := (pierpont_sqfree_ge_five_totient_bound (by omega) h_sqfree h_ge5 h_smooth).2.1
    omega
  exact ⟨fun hn => h_obs (n + 1) n hsol.symm (Or.inr rfl) hn,
         fun hn1 => h_obs n (n + 1) hsol (Or.inl rfl) hn1⟩

/-- Complete Classification of ALL `{2, 3}`-Smooth Numbers `2 ^ a * 3 ^ b` in `φ n = φ (n + 1)`:
For all `n, a, b : ℕ`:
1. `n = 2 ^ a * 3 ^ b ∧ φ n = φ (n + 1)` holds if and only if
   `(n = 1 ∧ a = 0 ∧ b = 0) ∨ (n = 3 ∧ a = 0 ∧ b = 1)`;
2. `n + 1 = 2 ^ a * 3 ^ b ∧ φ n = φ (n + 1)` holds if and only if
   `b = 0` and `(n, a)` is one of the 6 Fermat-prefix solutions:
   `(1, 1), (3, 2), (15, 4), (255, 8), (65535, 16), (4294967295, 32)`. -/
theorem erdos_1003_two_three_smooth_iff {n a b : ℕ} :
    ((n = 2 ^ a * 3 ^ b ∧ φ n = φ (n + 1)) ↔
      ((n = 1 ∧ a = 0 ∧ b = 0) ∨ (n = 3 ∧ a = 0 ∧ b = 1))) ∧
    ((n + 1 = 2 ^ a * 3 ^ b ∧ φ n = φ (n + 1)) ↔
      (b = 0 ∧ ((n = 1 ∧ a = 1) ∨ (n = 3 ∧ a = 2) ∨ (n = 15 ∧ a = 4) ∨
        (n = 255 ∧ a = 8) ∨ (n = 65535 ∧ a = 16) ∨ (n = 4294967295 ∧ a = 32)))) := by
  have hk_smooth : ∀ u v l, Nat.Prime l → l ∣ 2 ^ u * 3 ^ v → l ∣ 6 := by
    intro u v l hl hldvd
    rcases hl.dvd_mul.mp hldvd with h2 | h3
    · exact dvd_trans (hl.dvd_of_dvd_pow h2) (by decide)
    · exact dvd_trans (hl.dvd_of_dvd_pow h3) (by decide)
  constructor
  · constructor
    · rintro ⟨hn, hsol⟩
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · exact Or.inl ⟨by simpa using hn, rfl, rfl⟩
        · rw [pow_zero, one_mul] at hn
          rcases (erdos_1003_prime_pow_iff (by decide) hb).mp ⟨hsol, hn⟩ with ⟨rfl, _, rfl⟩
          exact Or.inr ⟨rfl, rfl, rfl⟩
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · rw [pow_zero, mul_one] at hn
          rcases (erdos_1003_prime_pow_iff (by decide) ha).mp ⟨hsol, hn⟩ with ⟨_, h23, _⟩
          exact False.elim (by omega)
        · have hn6 : n = 6 * (2 ^ (a - 1) * 3 ^ (b - 1)) := by
            have h2 : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
            have h3 : 3 ^ b = 3 * 3 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
            rw [hn, h2, h3]; ring
          exact False.elim ((erdos_1003_six_smooth_obstruction hsol
            (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
            (hk_smooth (a - 1) (b - 1))).1 hn6)
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> exact ⟨by decide, by decide⟩
  · constructor
    · rintro ⟨hn1, hsol⟩
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · rw [pow_zero, mul_one] at hn1
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · have hn0 : n = 0 := by omega
          subst hn0
          exact False.elim (absurd hsol (by decide))
        · rcases (erdos_1003_succ_prime_pow_iff (by decide) ha).mp ⟨hsol, hn1⟩ with ⟨_, h_or⟩
          exact ⟨rfl, h_or⟩
      · rcases Nat.eq_zero_or_pos a with rfl | ha
        · rw [pow_zero, one_mul] at hn1
          rcases (erdos_1003_succ_prime_pow_iff (by decide) hb).mp ⟨hsol, hn1⟩ with ⟨h32, _⟩
          exact False.elim (by omega)
        · have hn1_6 : n + 1 = 6 * (2 ^ (a - 1) * 3 ^ (b - 1)) := by
            have h2 : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
            have h3 : 3 ^ b = 3 * 3 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
            rw [hn1, h2, h3]; ring
          exact False.elim ((erdos_1003_six_smooth_obstruction hsol
            (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
            (hk_smooth (a - 1) (b - 1))).2 hn1_6)
    · rintro ⟨rfl, h_or⟩
      rw [pow_zero, mul_one]
      have h_iff := (erdos_1003_succ_prime_pow_iff (p := 2) (a := a) (n := n) (by decide) (by
        rcases h_or with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega)).mpr ⟨rfl, h_or⟩
      exact ⟨h_iff.2, h_iff.1⟩

/-- Universal Pierpont-Totient Obstruction for `6`-Divisible Sides:
In any solution `φ n = φ (n + 1)`:
If every prime factor of `φ n` is `2` or `3` (`∀ r, Prime r → r ∣ φ n → r = 2 ∨ r = 3`, i.e.,
`φ n = 2 ^ u * 3 ^ v`), then NEITHER `n` NOR `n + 1` can be divisible by `6` (`¬ 6 ∣ n ∧ ¬ 6 ∣ n + 1`),
and every prime factor `q ≥ 5` of `n` or `n + 1` is a simple Pierpont prime factor (`¬ q * q ∣ n`,
`¬ q * q ∣ n + 1`, and `∀ r, Prime r → r ∣ q - 1 → r = 2 ∨ r = 3`).
In particular, no integer of the form `2 ^ a * 3 ^ b * q₁ * ... * q_s` (`a, b ≥ 1`, `q_i` Pierpont primes)
can ever be `n` or `n + 1` in `φ n = φ (n + 1)`. -/
theorem erdos_1003_six_dvd_pierpont_totient_obstruction {n : ℕ}
    (hsol : φ n = φ (n + 1))
    (h_tot_smooth : ∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3) :
    ¬ 6 ∣ n ∧ ¬ 6 ∣ n + 1 ∧
    (∀ q, Nat.Prime q → 5 ≤ q → ¬ q * q ∣ n ∧ ¬ q * q ∣ n + 1) ∧
    (∀ q, Nat.Prime q → (q ∣ n ∨ q ∣ n + 1) → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) := by
  have h_no_sq : ∀ m, φ m = φ n → ∀ q, Nat.Prime q → 5 ≤ q → ¬ q * q ∣ m := by
    intro m hphi_m q hq hq5 hqq
    have hdvd_tot : φ (q * q) ∣ φ n := hphi_m ▸ Nat.totient_dvd_of_dvd hqq
    have hq_dvd_qq : q ∣ φ (q * q) := by
      rw [Nat.totient_mul_of_prime_of_dvd hq dvd_rfl]
      exact dvd_mul_right q (φ q)
    rcases h_tot_smooth q hq (dvd_trans hq_dvd_qq hdvd_tot) with rfl | rfl <;> omega
  have h_pierpont : ∀ m, φ m = φ n → ∀ q, Nat.Prime q → q ∣ m → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3 := by
    intro m hphi_m q hq hqm r hr hrq1
    have hq1_dvd : q - 1 ∣ φ n := by
      rw [← Nat.totient_prime hq, ← hphi_m]
      exact Nat.totient_dvd_of_dvd hqm
    exact h_tot_smooth r hr (dvd_trans hrq1 hq1_dvd)
  have h_obs : ∀ n₀ n₁ : ℕ, φ n₀ = φ n → φ n₁ = φ n → (n₀ + 1 = n₁ ∨ n₁ + 1 = n₀) → 6 ∣ n₁ → False := by
    intro n₀ n₁ hphi₀ hphi₁ hgap ⟨k, hn₁⟩
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · have hn₀1 : n₀ = 1 := by omega
        have hn₁0 : n₁ = 0 := by omega
        subst hn₀1 hn₁0
        have : φ 1 = φ 0 := hphi₀.trans hphi₁.symm
        exact absurd this (by decide)
      · exact hpos
    have h3phi_le : 3 * φ n₀ ≤ n₀ + 1 := by
      have hphi6 : φ 6 = 2 := rfl
      have hle : φ n₁ ≤ 2 * k := by
        rw [hn₁, ← hphi6]
        exact totient_mul_le 6 k
      have hphi_eq : φ n₀ = φ n₁ := hphi₀.trans hphi₁.symm
      omega
    have hcop : Nat.Coprime n₀ n₁ := by
      rcases hgap with rfl | rfl
      · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n₀)
      · exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n₁)).symm
    have h_ge5 : ∀ q, Nat.Prime q → q ∣ n₀ → 5 ≤ q := by
      intro q hq hqn₀
      by_contra hlt5
      have hq_ge2 : 2 ≤ q := hq.two_le
      have hq6 : q ∣ 6 := by
        interval_cases q
        · decide
        · decide
        · exact False.elim (absurd hq (by decide))
      have hqn₁ : q ∣ n₁ := hn₁ ▸ dvd_mul_of_dvd_left hq6 k
      exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqn₀ hqn₁)
    have h_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ n₀ := by
      intro q hq hqq
      exact h_no_sq n₀ hphi₀ q hq (h_ge5 q hq (dvd_trans (dvd_mul_left q q) hqq)) hqq
    have h_smooth : ∀ q, Nat.Prime q → q ∣ n₀ → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3 :=
      h_pierpont n₀ hphi₀
    have hn₀_ge5 : 5 ≤ n₀ := by omega
    have h_bound := (pierpont_sqfree_ge_five_totient_bound (by omega) h_sqfree h_ge5 h_smooth).2.1
    omega
  refine ⟨fun h6n => h_obs (n + 1) n hsol.symm rfl (Or.inr rfl) h6n,
          fun h6n1 => h_obs n (n + 1) rfl hsol.symm (Or.inl rfl) h6n1,
          fun q hq hq5 => ⟨h_no_sq n rfl q hq hq5, h_no_sq (n + 1) hsol.symm q hq hq5⟩,
          fun q hq hq_or r hr hrq1 => ?_⟩
  rcases hq_or with hqn | hqn1
  · exact h_pierpont n rfl q hq hqn r hr hrq1
  · exact h_pierpont (n + 1) hsol.symm q hq hqn1 r hr hrq1

/-- Exact Equality-Case Classification for `2 * φ n ≤ n + 1`:
In any solution `φ n = φ (n + 1)`:
1. If `2 * φ n = n + 1`, then `n ∈ {1, 3, 15, 255, 65535, 4294967295}`;
2. If `n ∉ {1, 3, 15, 255, 65535, 4294967295}`, then `2 * φ n ≤ n` and `2 * φ (n + 1) ≤ n`. -/
theorem erdos_1003_two_mul_totient_eq_succ_classification {n : ℕ} (hsol : φ n = φ (n + 1)) :
    (2 * φ n = n + 1 →
      (n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295)) ∧
    (¬ (n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295) →
      2 * φ n ≤ n ∧ 2 * φ (n + 1) ≤ n) := by
  rcases erdos_1003_two_mul_totient_le_succ hsol with ⟨hle_succ, _⟩
  have h_fwd : 2 * φ n = n + 1 →
      (n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295) := by
    intro heq
    let k := φ (n + 1)
    have hn1 : n + 1 = 2 * k := by omega
    have hk_pos : 0 < k := by omega
    have hk_smooth : ∀ p, Nat.Prime p → p ∣ k → p ∣ 2 := by
      intro p hp hpk
      by_contra hp2_not
      have hp2_ne : p ≠ 2 := fun h => hp2_not (h ▸ dvd_rfl)
      have hcop2p : Nat.Coprime 2 p :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2p =>
          hp2_ne ((hp.eq_one_or_self_of_dvd 2 h2p).resolve_left (by decide)).symm)
      rcases hpk with ⟨r, hk⟩
      have hr_pos : 0 < r := by nlinarith
      have hn1_eq : n + 1 = (2 * p) * r := by linarith
      have htot_2p : φ (2 * p) = p - 1 := by
        rw [Nat.totient_mul hcop2p, Nat.totient_prime hp]
        change 1 * (p - 1) = p - 1
        omega
      have hle_tot : k ≤ (p - 1) * r := by
        change φ (n + 1) ≤ (p - 1) * r
        rw [hn1_eq, ← htot_2p]
        exact totient_mul_le (2 * p) r
      have hp_ge2 : 2 ≤ p := hp.two_le
      have h2k_le : 2 * k + 2 * r ≤ 2 * (p * r) := by
        have : (p - 1) * r + r = p * r := by
          rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
        linarith
      linarith
    exact erdos_1003_succ_even_power_classification hsol hk_pos hk_smooth hn1
  refine ⟨h_fwd, fun h_not => ?_⟩
  have hne : 2 * φ n ≠ n + 1 := fun heq => h_not (h_fwd heq)
  clear h_fwd h_not
  exact ⟨by omega, by omega⟩

/-- Universal `{2, 3}`-Parity Partition & `6`-Divisibility Theorem for Pierpont-Totient Solutions:
In any solution `φ n = φ (n + 1)` where every prime factor of `φ n` is `2` or `3`
(`∀ r, Prime r → r ∣ φ n → r = 2 ∨ r = 3`):
1. For any `m ∈ {n, n + 1}` with `1 < m`, `2 ∣ m ∨ 3 ∣ m` (neither side `> 1` is coprime to `6`);
2. For the odd side `m ∈ {n, n + 1}` (`¬ 2 ∣ m`) with `1 < m`, `3 ∣ m` ALWAYS holds;
3. For the even side `m ∈ {n, n + 1}` (`2 ∣ m`), `¬ 3 ∣ m` ALWAYS holds;
4. If `1 < n`, then `6 ∣ n * (n + 1)`. -/
theorem erdos_1003_pierpont_totient_odd_side_dvd_fifteen {n : ℕ}
    (hsol : φ n = φ (n + 1))
    (h_tot_smooth : ∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3) :
    (∀ m, (m = n ∨ m = n + 1) → 1 < m → 2 ∣ m ∨ 3 ∣ m) ∧
    (∀ m, (m = n ∨ m = n + 1) → 1 < m → ¬ 2 ∣ m → 3 ∣ m) ∧
    (∀ m, (m = n ∨ m = n + 1) → 2 ∣ m → ¬ 3 ∣ m) ∧
    (1 < n → 6 ∣ n * (n + 1)) := by
  rcases erdos_1003_six_dvd_pierpont_totient_obstruction hsol h_tot_smooth with
    ⟨h6n, h6n1, h_no_sq, h_pierpont⟩
  rcases erdos_1003_two_mul_totient_le_succ hsol with ⟨hle_succ, _⟩
  have h_main : ∀ m, (m = n ∨ m = n + 1) → 1 < m → 2 ∣ m ∨ 3 ∣ m := by
    intro m hm_or hm_gt1
    by_contra h_none
    have h2m : ¬ 2 ∣ m := fun h => h_none (Or.inl h)
    have h3m : ¬ 3 ∣ m := fun h => h_none (Or.inr h)
    have h_ge5 : ∀ q, Nat.Prime q → q ∣ m → 5 ≤ q := by
      intro q hq hqm
      by_contra hlt5
      have hq_ge2 : 2 ≤ q := hq.two_le
      interval_cases q
      · exact h2m hqm
      · exact h3m hqm
      · exact absurd hq (by decide)
    have hm_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ m := by
      intro q hq hqq
      have hq_ge5 := h_ge5 q hq (dvd_trans (dvd_mul_left q q) hqq)
      rcases hm_or with rfl | rfl
      · exact (h_no_sq q hq hq_ge5).1 hqq
      · exact (h_no_sq q hq hq_ge5).2 hqq
    have hm_smooth : ∀ q, Nat.Prime q → q ∣ m → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3 := by
      intro q hq hqm
      rcases hm_or with rfl | rfl
      · exact h_pierpont q hq (Or.inl hqm)
      · exact h_pierpont q hq (Or.inr hqm)
    have hm_lt_2phi := (pierpont_sqfree_ge_five_totient_bound (by omega) hm_sqfree h_ge5 hm_smooth).2.1
    rcases hm_or with rfl | rfl
    · have heq : 2 * φ m = m + 1 := by omega
      rcases (erdos_1003_two_mul_totient_eq_succ_classification hsol).1 heq with
        hm | hm | hm | hm | hm | hm
      · omega
      · exact h3m ⟨1, hm⟩
      · exact h3m ⟨5, hm⟩
      · exact h3m ⟨85, hm⟩
      · exact h3m ⟨21845, hm⟩
      · exact h3m ⟨1431655765, hm⟩
    · have : 2 * φ (n + 1) ≤ n + 1 := hsol ▸ hle_succ
      omega
  have h_odd3 : ∀ m, (m = n ∨ m = n + 1) → 1 < m → ¬ 2 ∣ m → 3 ∣ m :=
    fun m hm_or hm_gt1 h2m => (h_main m hm_or hm_gt1).resolve_left h2m
  have h_even_not3 : ∀ m, (m = n ∨ m = n + 1) → 2 ∣ m → ¬ 3 ∣ m := by
    intro m hm_or ⟨a, ha⟩ ⟨b, hb⟩
    have h6m : 6 ∣ m := by omega
    rcases hm_or with rfl | rfl
    · exact h6n h6m
    · exact h6n1 h6m
  refine ⟨h_main, h_odd3, h_even_not3, fun hn_gt1 => ?_⟩
  by_cases h2n : 2 ∣ n
  · have h2n1 : ¬ 2 ∣ n + 1 := by omega
    have h3n1 : 3 ∣ n + 1 := h_odd3 (n + 1) (Or.inr rfl) (by omega) h2n1
    rcases h2n with ⟨a, ha⟩
    rcases h3n1 with ⟨b, hb⟩
    exact ⟨a * b, by rw [hb, ha]; ring⟩
  · have h2n1 : 2 ∣ n + 1 := by omega
    have h3n : 3 ∣ n := h_odd3 n (Or.inl rfl) hn_gt1 h2n
    rcases h3n with ⟨a, ha⟩
    rcases h2n1 with ⟨b, hb⟩
    exact ⟨a * b, by rw [hb, ha]; ring⟩

lemma exists_pow_three_mul_not_dvd :
    ∀ m : ℕ, 0 < m → ∃ b k : ℕ, m = 3 ^ b * k ∧ 0 < k ∧ ¬ 3 ∣ k := by
  intro m
  induction' m using Nat.strong_induction_on with m ih
  intro hm_pos
  by_cases h3 : 3 ∣ m
  · rcases h3 with ⟨m', rfl⟩
    have hm'_pos : 0 < m' := by omega
    have hm'_lt : m' < 3 * m' := by omega
    rcases ih m' hm'_lt hm'_pos with ⟨b, k, hm'_eq, hk_pos, hk3⟩
    exact ⟨b + 1, k, by rw [hm'_eq, pow_succ']; ring, hk_pos, hk3⟩
  · exact ⟨0, m, by simp, hm_pos, h3⟩

/-- Universal Totient-Density Lower Bound `n + 1 ≤ 3 * φ n`, Unconditional `{15, 21}` Odd-Side
Divisibility, & `10`-Divisibility Obstruction for All Pierpont-Totient Solutions:
In any solution `φ n = φ (n + 1)` where every prime factor of `φ n` is `2` or `3`
(`∀ r, Prime r → r ∣ φ n → r = 2 ∨ r = 3`):
1. For the odd side `m ∈ {n, n + 1}` (`¬ 2 ∣ m`), `408325536 * m ≤ 1190857395 * φ m`,
   `(1 < m → 12 * m < 35 * φ m)`, `m + 1 ≤ 3 * φ n`,
   if `3 < n` then `3 ∣ m ∧ (5 ∣ m ∨ 7 ∣ m)` (i.e. `15 ∣ m ∨ 21 ∣ m` unconditionally), and if
   `3 < n ∧ ¬ 5 ∣ m` then `21 ∣ m ∧ 3 * m < 7 * φ m ∧ 102081384 * m ≤ 238171479 * φ m`;
2. `n < 3 * φ n`, `n + 1 ≤ 3 * φ n`, `¬ 10 ∣ n`, and `¬ 10 ∣ n + 1` hold unconditionally for all `n : ℕ`. -/
theorem erdos_1003_pierpont_totient_three_mul_gt {n : ℕ}
    (hsol : φ n = φ (n + 1))
    (h_tot_smooth : ∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3) :
    (∀ m, (m = n ∨ m = n + 1) → ¬ 2 ∣ m →
      408325536 * m ≤ 1190857395 * φ m ∧ (1 < m → 12 * m < 35 * φ m) ∧ m + 1 ≤ 3 * φ n ∧
      (3 < n → 3 ∣ m ∧ (5 ∣ m ∨ 7 ∣ m)) ∧
      (3 < n → ¬ 5 ∣ m → 21 ∣ m ∧ 3 * m < 7 * φ m ∧ 102081384 * m ≤ 238171479 * φ m)) ∧
    n < 3 * φ n ∧ n + 1 ≤ 3 * φ n ∧ ¬ 10 ∣ n ∧ ¬ 10 ∣ n + 1 := by
  rcases erdos_1003_six_dvd_pierpont_totient_obstruction hsol h_tot_smooth with
    ⟨h6n, h6n1, h_no_sq, h_pierpont⟩
  rcases erdos_1003_pierpont_totient_odd_side_dvd_fifteen hsol h_tot_smooth with
    ⟨h6_prod, h_odd3, h_even_not3, h_not_cop6⟩
  clear h6n h6n1 h6_prod h_even_not3 h_not_cop6
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact False.elim (absurd hsol (by decide))
    · exact hpos
  rcases erdos_1003_two_mul_totient_le_succ hsol with ⟨hle_succ, _⟩
  have h_odd_bound : ∀ m, (m = n ∨ m = n + 1) → ¬ 2 ∣ m →
      408325536 * m ≤ 1190857395 * φ m ∧ (1 < m → 12 * m < 35 * φ m) ∧ m + 1 ≤ 3 * φ n ∧
      (3 < n → 3 ∣ m ∧ (5 ∣ m ∨ 7 ∣ m)) ∧
      (3 < n → ¬ 5 ∣ m → 21 ∣ m ∧ 3 * m < 7 * φ m ∧ 102081384 * m ≤ 238171479 * φ m) := by
    intro m hm_or h2m
    have hm_pos : 0 < m := by omega
    by_cases hm1 : m = 1
    · subst hm1
      have hn1 : n = 1 := by omega
      subst hn1
      refine ⟨by decide, fun h => False.elim (by omega), by decide,
        fun h => False.elim (by omega), fun h => False.elim (by omega)⟩
    · have hm_gt1 : 1 < m := by omega
      have h3m : 3 ∣ m := h_odd3 m hm_or hm_gt1 h2m
      rcases exists_pow_three_mul_not_dvd m hm_pos with ⟨b, k, hm_eq, hk_pos, hk3⟩
      have hb_pos : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with rfl | hpos
        · rw [pow_zero, one_mul] at hm_eq
          exact False.elim (hk3 (hm_eq ▸ h3m))
        · exact hpos
      have hk2 : ¬ 2 ∣ k := fun h2k => h2m (hm_eq ▸ dvd_mul_of_dvd_right h2k (3 ^ b))
      have hcop3k : Nat.Coprime (3 ^ b) k :=
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hk3).pow_left b
      have h3b_pow : 3 ^ b = 3 ^ (b - 1) * 3 := by
        rw [← pow_succ, Nat.sub_add_cancel hb_pos]
      have htot_3b : φ (3 ^ b) = 3 ^ (b - 1) * 2 :=
        Nat.totient_prime_pow (by decide : Nat.Prime 3) hb_pos
      have htot_m : φ m = 2 * 3 ^ (b - 1) * φ k := by
        rw [hm_eq, Nat.totient_mul hcop3k, htot_3b]; ring
      have h3_tot_m : 3 * φ m = 2 * 3 ^ b * φ k := by
        rw [htot_m, h3b_pow]; ring
      have hk_ge5 : ∀ q, Nat.Prime q → q ∣ k → 5 ≤ q := by
        intro q hq hqk
        by_contra hlt5
        have hq_ge2 : 2 ≤ q := hq.two_le
        interval_cases q
        · exact hk2 hqk
        · exact hk3 hqk
        · exact absurd hq (by decide)
      have hk_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ k := by
        intro q hq hqq
        have hq_ge5 := hk_ge5 q hq (dvd_trans (dvd_mul_left q q) hqq)
        have hqq_m : q * q ∣ m := hm_eq ▸ dvd_mul_of_dvd_right hqq (3 ^ b)
        rcases hm_or with rfl | rfl
        · exact (h_no_sq q hq hq_ge5).1 hqq_m
        · exact (h_no_sq q hq hq_ge5).2 hqq_m
      have hk_smooth : ∀ q, Nat.Prime q → q ∣ k → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3 := by
        intro q hq hqk
        have hqm : q ∣ m := hm_eq ▸ dvd_mul_of_dvd_right hqk (3 ^ b)
        rcases hm_or with rfl | rfl
        · exact h_pierpont q hq (Or.inl hqm)
        · exact h_pierpont q hq (Or.inr hqm)
      rcases pierpont_sqfree_ge_five_totient_bound hk_pos hk_sqfree hk_ge5 hk_smooth with
        ⟨h204, hk_lt_2phi, h18_35, _⟩
      have h3b_pos : 0 < 3 ^ b := pow_pos (by decide) b
      have h_mul1 : 2 * 3 ^ b * (204162768 * k) ≤ 2 * 3 ^ b * (396952465 * φ k) :=
        Nat.mul_le_mul_left (2 * 3 ^ b) h204
      have h_mul2 : 3 ^ b * k < 3 ^ b * (2 * φ k) :=
        Nat.mul_lt_mul_of_pos_left hk_lt_2phi h3b_pos
      have h_mul18 : 2 * 3 ^ b * (18 * k) < 2 * 3 ^ b * (35 * φ k) :=
        Nat.mul_lt_mul_of_pos_left h18_35 (by omega)
      have h_dense : 408325536 * m ≤ 1190857395 * φ m := by linarith
      have hm_12_35 : 12 * m < 35 * φ m := by linarith
      have hm_lt_3phi : m < 3 * φ m := by linarith
      have hphi_eq : φ m = φ n := by
        rcases hm_or with rfl | rfl
        · rfl
        · exact hsol.symm
      have h2_phi : 2 ∣ φ m := ⟨3 ^ (b - 1) * φ k, by rw [htot_m]; ring⟩
      have h_57 : 3 < n → 5 ∣ m ∨ 7 ∣ m := by
        intro hn_gt3
        by_contra h_none
        have h5k : ¬ 5 ∣ k := fun h => h_none (Or.inl (hm_eq ▸ dvd_mul_of_dvd_right h (3 ^ b)))
        have h7k : ¬ 7 ∣ k := fun h => h_none (Or.inr (hm_eq ▸ dvd_mul_of_dvd_right h (3 ^ b)))
        have hk_gt7 : ∀ q, Nat.Prime q → q ∣ k → 7 < q := by
          intro q hq hqk
          have hge5 := hk_ge5 q hq hqk
          by_contra hle7
          interval_cases q
          · exact h5k hqk
          · exact absurd hq (by decide)
          · exact h7k hqk
        have h3k_lt : 3 * k < 4 * φ k :=
          (pierpont_sqfree_gt_seven_totient_bound hk_pos hk_sqfree hk_gt7 hk_smooth).2.1
        have h_mul3 : 3 ^ b * (3 * k) < 3 ^ b * (4 * φ k) :=
          Nat.mul_lt_mul_of_pos_left h3k_lt h3b_pos
        have hm_lt_2phi : m < 2 * φ m := by linarith
        rcases hm_or with rfl | rfl
        · have heq : 2 * φ m = m + 1 := by omega
          rcases (erdos_1003_two_mul_totient_eq_succ_classification hsol).1 heq with
            hm | hm | hm | hm | hm | hm
          · omega
          · omega
          · exact h_none (Or.inl ⟨3, hm⟩)
          · exact h_none (Or.inl ⟨51, hm⟩)
          · exact h_none (Or.inl ⟨13107, hm⟩)
          · exact h_none (Or.inl ⟨858993459, hm⟩)
        · clear h3m hk2 hk3 h5k h7k h2_phi h2m
          omega
      refine ⟨h_dense, fun _ => hm_12_35, by clear h3m hk2 hk3 h2_phi h2m; omega,
        fun hn_gt3 => ⟨h3m, h_57 hn_gt3⟩, fun hn_gt3 h5m => ?_⟩
      have h7m : 7 ∣ m := (h_57 hn_gt3).resolve_left h5m
      have h21m : 21 ∣ m :=
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by decide)).mul_dvd_of_dvd_of_dvd h3m h7m
      have h5k : ¬ 5 ∣ k := fun h => h5m (hm_eq ▸ dvd_mul_of_dvd_right h (3 ^ b))
      have hk_gt5 : ∀ q, Nat.Prime q → q ∣ k → 5 < q := by
        intro q hq hqk
        have hge5 := hk_ge5 q hq hqk
        have hne5 : q ≠ 5 := fun h => h5k (h ▸ hqk)
        omega
      rcases pierpont_sqfree_gt_five_totient_bound hk_pos hk_sqfree hk_gt5 hk_smooth with
        ⟨h510, h9_14, _, _⟩
      have h_mul510 : 2 * 3 ^ b * (51040692 * k) ≤ 2 * 3 ^ b * (79390493 * φ k) :=
        Nat.mul_le_mul_left (2 * 3 ^ b) h510
      have h_mul9 : 3 ^ b * (9 * k) < 3 ^ b * (14 * φ k) :=
        Nat.mul_lt_mul_of_pos_left h9_14 h3b_pos
      exact ⟨h21m, by linarith, by linarith⟩
  have h_not10 : ∀ m₀ m, ((m₀ = n ∧ m = n + 1) ∨ (m₀ = n + 1 ∧ m = n)) → ¬ 10 ∣ m₀ := by
    rintro m₀ m h_pair ⟨r, hr⟩
    have hm₀_pos : 0 < m₀ := by
      rcases Nat.eq_zero_or_pos m₀ with rfl | hpos
      · rcases h_pair with ⟨h0, _⟩ | ⟨h0, _⟩
        · subst h0; exact absurd hsol (by decide)
        · omega
      · exact hpos
    have hm₀_ge10 : 10 ≤ m₀ := Nat.le_of_dvd hm₀_pos ⟨r, hr⟩
    have hn_gt3 : 3 < n := by rcases h_pair with ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
    have h2m₀ : 2 ∣ m₀ := ⟨5 * r, by omega⟩
    have h5m₀ : 5 ∣ m₀ := ⟨2 * r, by omega⟩
    have h2m : ¬ 2 ∣ m := by rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hm_or : m = n ∨ m = n + 1 := by
      rcases h_pair with ⟨_, h1⟩ | ⟨_, h1⟩ <;> [exact Or.inr h1; exact Or.inl h1]
    have hcop : Nat.Coprime m₀ m := by
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      · exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm
    have h5m : ¬ 5 ∣ m := fun h5 =>
      (by decide : ¬ 5 ∣ 1) (hcop.gcd_eq_one ▸ Nat.dvd_gcd h5m₀ h5)
    rcases (h_odd_bound m hm_or h2m).2.2.2.2 hn_gt3 h5m with ⟨h21m, h3m_lt, _⟩
    have hm_ge21 : 21 ≤ m := Nat.le_of_dvd (by omega) h21m
    have htot10 : φ 10 = 4 := rfl
    have hle_tot10 : φ m₀ ≤ 4 * r := by
      rw [hr, ← htot10]
      exact totient_mul_le 10 r
    have hphi_eq : φ m₀ = φ m := by
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hsol; exact hsol.symm]
    have h5_phi : 5 * φ m ≤ 2 * m₀ := by
      clear h2m₀ h5m₀ h2m h5m h21m
      omega
    have hm₀_le : m₀ ≤ m + 1 := by rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    clear h2m₀ h5m₀ h2m h5m h21m
    omega
  refine ⟨h_odd_bound, ?_⟩
  by_cases h2n : 2 ∣ n
  · have h2n1 : ¬ 2 ∣ n + 1 := by omega
    have h_b := (h_odd_bound (n + 1) (Or.inr rfl) h2n1).2.2.1
    exact ⟨by clear h2n h2n1; omega, by clear h2n h2n1; omega,
      h_not10 n (n + 1) (Or.inl ⟨rfl, rfl⟩), h_not10 (n + 1) n (Or.inr ⟨rfl, rfl⟩)⟩
  · have h_b := (h_odd_bound n (Or.inl rfl) h2n).2.2.1
    exact ⟨by clear h2n; omega, by clear h2n; omega,
      h_not10 n (n + 1) (Or.inl ⟨rfl, rfl⟩), h_not10 (n + 1) n (Or.inr ⟨rfl, rfl⟩)⟩

/-- Complete Unconditional Characterization of `35`-Divisible Odd Sides Opposite `2 ^ a * p ^ b`
in Pierpont-Totient Solutions (with Arbitrary Number of Odd Prime Factors):
In any solution `φ n = φ (n + 1)` where every prime factor of `φ n` is `2` or `3`:
If `{m₀, m₁} = {n, n + 1}` with `m₀ = 2 ^ a * p ^ b` (`1 ≤ a`, `1 ≤ b`, `Prime p`, `p ≠ 2`) and
`35 ∣ m₁` (with ZERO restriction on how many prime factors `m₁` has), then
`n = 104`, `m₀ = 104`, `m₁ = 105`, `a = 3`, `b = 1`, and `p = 13`. -/
theorem erdos_1003_pierpont_totient_even_two_prime_35_iff {n m₀ m₁ a b p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (φ n = φ (n + 1) ∧
     (∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3) ∧
     ((m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n)) ∧
     m₀ = 2 ^ a * p ^ b ∧ 35 ∣ m₁) ↔
    (n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ b = 1 ∧ p = 13) := by
  constructor
  · rintro ⟨hsol, h_tot_smooth, h_pair, hm₀, h35m₁⟩
    rcases erdos_1003_six_dvd_pierpont_totient_obstruction hsol h_tot_smooth with
      ⟨h_six_not1, h_six_not2, h_no_sq, h_pierpont⟩
    rcases erdos_1003_pierpont_totient_odd_side_dvd_fifteen hsol h_tot_smooth with
      ⟨h_six_dvd, h_odd3, h_even_not3, h_not_cop6⟩
    clear h_six_not1 h_six_not2 h_six_dvd h_not_cop6
    have hm₀_or : m₀ = n ∨ m₀ = n + 1 := by rcases h_pair with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    have hm₁_or : m₁ = n ∨ m₁ = n + 1 := by rcases h_pair with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]
    have h2m₀ : 2 ∣ m₀ := by
      have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
      exact ⟨2 ^ (a - 1) * p ^ b, by rw [hm₀, h2a]; ring⟩
    have h2m₁ : ¬ 2 ∣ m₁ := by
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hpm₀ : p ∣ m₀ := by
      have hpb : p ^ b = p * p ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
      exact ⟨2 ^ a * p ^ (b - 1), by rw [hm₀, hpb]; ring⟩
    have hp3 : p ≠ 3 := fun h => h_even_not3 m₀ hm₀_or h2m₀ (h ▸ hpm₀)
    have hp_ge5 : 5 ≤ p := by
      by_contra hlt5
      have hp_ge2 : 2 ≤ p := hp.two_le
      interval_cases p
      · exact hp2 rfl
      · exact hp3 rfl
      · exact absurd hp (by decide)
    have hb1 : b = 1 := by
      by_contra hne1
      have hb2 : 2 ≤ b := by omega
      have hpp_m₀ : p * p ∣ m₀ := by
        have hpb : p ^ b = p * p * p ^ (b - 2) := by
          calc p ^ b = p ^ (2 + (b - 2)) := by rw [Nat.add_sub_of_le hb2]
            _ = p ^ 2 * p ^ (b - 2) := pow_add p 2 (b - 2)
            _ = p * p * p ^ (b - 2) := by ring
        exact ⟨2 ^ a * p ^ (b - 2), by rw [hm₀, hpb]; ring⟩
      rcases hm₀_or with rfl | rfl
      · exact (h_no_sq p hp hp_ge5).1 hpp_m₀
      · exact (h_no_sq p hp hp_ge5).2 hpp_m₀
    subst hb1
    rw [pow_one] at hm₀
    have hm₁_pos : 0 < m₁ := by
      have hp_pos : 0 < 2 ^ a * p := Nat.mul_pos (pow_pos (by decide) a) hp.pos
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hm₁_ge35 : 35 ≤ m₁ := Nat.le_of_dvd hm₁_pos h35m₁
    have h3m₁ : 3 ∣ m₁ := h_odd3 m₁ hm₁_or (by omega) h2m₁
    have h105m₁ : 105 ∣ m₁ :=
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by decide)).mul_dvd_of_dvd_of_dvd h3m₁ h35m₁
    rcases h105m₁ with ⟨r, hr⟩
    have htot105 : φ 105 = 48 := rfl
    have hle_tot105 : φ m₁ ≤ 48 * r := by
      rw [hr, ← htot105]
      exact totient_mul_le 105 r
    have h35_phi : 35 * φ m₁ ≤ 16 * m₁ := by omega
    have hcop_m : Nat.Coprime m₀ m₁ := by
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      · exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm
    have hp5 : p ≠ 5 := by
      intro h
      have h5m₁ : 5 ∣ m₁ := dvd_trans (by decide : 5 ∣ 35) h35m₁
      exact (by decide : ¬ 5 ∣ 1) (hcop_m.gcd_eq_one ▸ Nat.dvd_gcd (h ▸ hpm₀) h5m₁)
    have hp7 : p ≠ 7 := by
      intro h
      have h7m₁ : 7 ∣ m₁ := dvd_trans (by decide : 7 ∣ 35) h35m₁
      exact (by decide : ¬ 7 ∣ 1) (hcop_m.gcd_eq_one ▸ Nat.dvd_gcd (h ▸ hpm₀) h7m₁)
    have hp_smooth : ∀ s, Nat.Prime s → s ∣ p - 1 → s = 2 ∨ s = 3 := by
      rcases hm₀_or with rfl | rfl
      · exact h_pierpont p hp (Or.inl hpm₀)
      · exact h_pierpont p hp (Or.inr hpm₀)
    have hp_ge13 : 13 ≤ p := by
      by_contra hlt13
      interval_cases p
      · exact hp5 rfl
      · exact absurd hp (by decide)
      · exact hp7 rfl
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · rcases hp_smooth 5 (by decide) (by decide) with h | h <;> omega
      · exact absurd hp (by decide)
    clear h35m₁ h3m₁ h2m₀ h2m₁ hpm₀ h_no_sq h_pierpont h_odd3 h_even_not3 hp_smooth hcop_m
    have htot_m₀ : 2 * φ m₀ = 2 ^ a * (p - 1) := by
      have htot_eq := (two_pow_mul_odd_prime_totient ha hp hp2).1
      have hsub : 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * p := by
        calc 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * (p - 1 + 1) := by ring
          _ = 2 ^ a * p := by rw [Nat.sub_add_cancel hp.pos]
      rw [hm₀]
      omega
    have h12p : 12 * p ≤ 13 * (p - 1) := by omega
    have h6m₀ : 6 * m₀ ≤ 13 * φ m₁ := by
      have hphi_eq : φ m₀ = φ m₁ := by rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hsol; exact hsol.symm]
      have hmul : 2 ^ a * (12 * p) ≤ 2 ^ a * (13 * (p - 1)) := Nat.mul_le_mul_left (2 ^ a) h12p
      have h1 : 12 * m₀ = 2 ^ a * (12 * p) := by rw [hm₀]; ring
      have h2 : 2 ^ a * (13 * (p - 1)) = 26 * φ m₁ := by
        calc 2 ^ a * (13 * (p - 1)) = 13 * (2 ^ a * (p - 1)) := by ring
          _ = 13 * (2 * φ m₀) := by rw [← htot_m₀]
          _ = 26 * φ m₁ := by rw [hphi_eq]; ring
      omega
    have hm₁_le : m₁ ≤ m₀ + 1 := by
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hr1 : r = 1 := by omega
    have hm₁_105 : m₁ = 105 := by omega
    have hphi_48 : φ m₀ = 48 := by
      have hphi_eq : φ m₀ = φ m₁ := by rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hsol; exact hsol.symm]
      rw [hphi_eq, hm₁_105, htot105]
    have hm₀_104 : m₀ = 104 := by
      rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · omega
      · have hm₀_106 : m₀ = 106 := by omega
        rw [hm₀_106] at hphi_48
        exact False.elim (absurd hphi_48 (by decide))
    have hn_104 : n = 104 := by
      rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
    have ha_le3 : a ≤ 3 := by
      by_contra hgt3
      have ha4 : 4 ≤ a := by omega
      have h16 : 2 ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha4
      have hmul := Nat.mul_le_mul h16 hp_ge13
      omega
    interval_cases a
    · have hp52 : p = 52 := by omega
      subst hp52; exact False.elim (absurd hp (by decide))
    · have hp26 : p = 26 := by omega
      subst hp26; exact False.elim (absurd hp (by decide))
    · exact ⟨hn_104, hm₀_104, hm₁_105, rfl, rfl, by omega⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨by decide, ?_, Or.inl ⟨rfl, rfl⟩, by decide, by decide⟩
    intro r hr hrdvd
    change r ∣ 48 at hrdvd
    have hr_le : r ≤ 48 := Nat.le_of_dvd (by decide) hrdvd
    have h2 : r ≠ 1 := hr.ne_one
    by_cases hr3 : r ≤ 3
    · have hr2 : 2 ≤ r := hr.two_le
      omega
    · have hr_cop : Nat.Coprime r 16 := by
        refine (Nat.Prime.coprime_iff_not_dvd hr).mpr (fun hr16 => ?_)
        have hr2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 4 from hr16)
        have := (Nat.Prime.eq_one_or_self_of_dvd (by decide) r hr2).resolve_left h2
        omega
      have hr3_dvd : r ∣ 3 := hr_cop.dvd_of_dvd_mul_left (show r ∣ 16 * 3 from hrdvd)
      have := (Nat.Prime.eq_one_or_self_of_dvd (by decide) r hr3_dvd).resolve_left h2
      omega

/-- Unconditional `2 ^ a * 5` Obstruction & Complete `{2, 5}`-Prime-Power Classification
for `b ≤ 1`:
1. For all `n, a : ℕ` with `1 ≤ a` and `φ n = φ (n + 1)`, `n ≠ 2 ^ a * 5 ∧ n + 1 ≠ 2 ^ a * 5`;
2. More generally, for any `a : ℕ` and `b ≤ 1`:
   - `n = 2 ^ a * 5 ^ b ∧ φ n = φ (n + 1)` holds if and only if `n = 1 ∧ a = 0 ∧ b = 0`;
   - `n + 1 = 2 ^ a * 5 ^ b ∧ φ n = φ (n + 1)` holds if and only if `b = 0` and `(n, a)` is one of
     the 6 Fermat-prefix solutions `(1, 1), (3, 2), (15, 4), (255, 8), (65535, 16), (4294967295, 32)`. -/
theorem erdos_1003_two_pow_mul_five_obstruction {n a b : ℕ} :
    (1 ≤ a → φ n = φ (n + 1) → n ≠ 2 ^ a * 5 ∧ n + 1 ≠ 2 ^ a * 5) ∧
    (b ≤ 1 →
      ((n = 2 ^ a * 5 ^ b ∧ φ n = φ (n + 1)) ↔ (n = 1 ∧ a = 0 ∧ b = 0)) ∧
      ((n + 1 = 2 ^ a * 5 ^ b ∧ φ n = φ (n + 1)) ↔
        (b = 0 ∧ ((n = 1 ∧ a = 1) ∨ (n = 3 ∧ a = 2) ∨ (n = 15 ∧ a = 4) ∨
          (n = 255 ∧ a = 8) ∨ (n = 65535 ∧ a = 16) ∨ (n = 4294967295 ∧ a = 32))))) := by
  have h_obs : 1 ≤ a → φ n = φ (n + 1) → n ≠ 2 ^ a * 5 ∧ n + 1 ≠ 2 ^ a * 5 := by
    intro ha hsol
    have h_tot : φ (2 ^ a * 5) = 2 ^ (a + 1) := by
      have hcop : Nat.Coprime (2 ^ a) 5 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)).pow_left a
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two ha]
      change 2 ^ (a - 1) * 1 * 4 = 2 ^ (a + 1)
      have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel ha]
      rw [pow_succ, h2a]
      ring
    have h_smooth : ∀ m, m = 2 ^ a * 5 → φ n = φ m → ∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3 := by
      intro m hm hphi r hr hrdvd
      rw [hphi, hm, h_tot] at hrdvd
      have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow hrdvd
      exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd r hr2).resolve_left hr.ne_one)
    have h10 : 10 ∣ 2 ^ a * 5 := by
      have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
      exact ⟨2 ^ (a - 1), by rw [h2a]; ring⟩
    exact ⟨fun hn => (erdos_1003_pierpont_totient_three_mul_gt hsol (h_smooth n hn rfl)).2.2.2.1 (hn ▸ h10),
           fun hn1 => (erdos_1003_pierpont_totient_three_mul_gt hsol (h_smooth (n + 1) hn1 hsol)).2.2.2.2 (hn1 ▸ h10)⟩
  refine ⟨h_obs, fun hb => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨hn, hsol⟩
    interval_cases b
    · rw [pow_zero, mul_one] at hn
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact ⟨by simpa using hn, rfl, rfl⟩
      · rcases (erdos_1003_prime_pow_iff Nat.prime_two ha).mp ⟨hsol, hn⟩ with ⟨_, h23, _⟩
        exact False.elim (by omega)
    · rw [pow_one] at hn
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · rw [pow_zero, one_mul] at hn
        subst hn
        exact False.elim (absurd hsol (by decide))
      · exact False.elim ((h_obs ha hsol).1 hn)
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨by decide, by decide⟩
  · rintro ⟨hn1, hsol⟩
    interval_cases b
    · rw [pow_zero, mul_one] at hn1
      exact (erdos_1003_two_three_smooth_iff (n := n) (a := a) (b := 0)).2.mp
        ⟨by simpa using hn1, hsol⟩
    · rw [pow_one] at hn1
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have hn4 : n = 4 := by omega
        subst hn4
        exact False.elim (absurd hsol (by decide))
      · exact False.elim ((h_obs ha hsol).2 hn1)
  · rintro ⟨rfl, h_or⟩
    rw [pow_zero, mul_one]
    have h_iff := (erdos_1003_two_three_smooth_iff (n := n) (a := a) (b := 0)).2.mpr ⟨rfl, h_or⟩
    exact ⟨by simpa using h_iff.1, h_iff.2⟩

lemma pierpont_sqfree_not_nine_dvd_totient_bound {k : ℕ}
    (hk_pos : 0 < k) (h_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ k)
    (h_ge5 : ∀ q, Nat.Prime q → q ∣ k → 5 ≤ q)
    (h_smooth : ∀ q, Nat.Prime q → q ∣ k → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3)
    (h_no9 : ∀ q, Nat.Prime q → q ∣ k → ¬ 9 ∣ q - 1) :
    (¬ 7 ∣ k → 52511 * k ≤ 79560 * φ k ∧ 9 * k < 14 * φ k) ∧
    (¬ 7 ∣ k → ¬ 13 ∣ k → 52511 * k ≤ 73440 * φ k ∧ 12 * k < 17 * φ k) ∧
    (¬ 5 ∣ k → ¬ 13 ∣ k → 3 * k < 4 * φ k) ∧
    (¬ 7 ∣ k → ¬ 13 ∣ k → ¬ 17 ∣ k → 3 * k < 4 * φ k) := by
  have h_gt17_to_gt73 : ∀ m : ℕ, m ∣ k → (∀ q, Nat.Prime q → q ∣ m → 17 < q) →
      (∀ q, Nat.Prime q → q ∣ m → 73 < q) := by
    intro m hmk hm_gt17 q hq hqm
    have hqk : q ∣ k := dvd_trans hqm hmk
    have h17 := hm_gt17 q hq hqm
    have hno9 := h_no9 q hq hqk
    have hq18 : q ≠ 18 := fun h => by subst h; exact absurd hq (by decide)
    have hq19 : q ≠ 19 := fun h => by subst h; exact hno9 (by decide)
    have hq_gt19 : 19 < q := by omega
    rcases pierpont_prime_gt_nineteen_ge_thirty_seven hq hq_gt19 (h_smooth q hq hqk) with ⟨h37, h73⟩
    have hq37 : q ≠ 37 := fun h => by subst h; exact hno9 (by decide)
    have hq_ge73 : 73 ≤ q := h73 hq37
    have hq73 : q ≠ 73 := fun h => by subst h; exact hno9 (by decide)
    omega
  have h_ge17_of_gt13 : ∀ m : ℕ, (∀ q, Nat.Prime q → q ∣ m → 13 < q) →
      (∀ q, Nat.Prime q → q ∣ m → 17 ≤ q) := by
    intro m hm_gt13 q hq hqm
    have h13 := hm_gt13 q hq hqm
    by_contra hlt17
    interval_cases q <;> exact absurd hq (by decide)
  have h_gt13 : ∀ m : ℕ, m ∣ k → 0 < m → (∀ q, Nat.Prime q → ¬ q * q ∣ m) →
      (∀ q, Nat.Prime q → q ∣ m → 13 < q) →
      (∀ q, Nat.Prime q → q ∣ m → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) →
      52511 * m ≤ 58752 * φ m := by
    intro m hmk hm_pos hm_sqfree hm_gt13 hm_smooth
    have h17 := pierpont_sqfree_prime_step (P := 17) (A := 52511) (B := 55296) (by decide)
      (fun m' hm'm hm' hsq hgt hsm => pierpont_sqfree_gt_seventy_three_totient_bound hm' hsq
        (h_gt17_to_gt73 m' (dvd_trans hm'm hmk) hgt) hsm)
      hm_pos hm_sqfree (h_ge17_of_gt13 m hm_gt13) hm_smooth
    omega
  have h_ge13_of_gt7 : ∀ m : ℕ, m ∣ k → (∀ q, Nat.Prime q → q ∣ m → 7 < q) →
      (∀ q, Nat.Prime q → q ∣ m → 13 ≤ q) := by
    intro m hmk hm_gt7 q hq hqm
    have h7 := hm_gt7 q hq hqm
    have hqk : q ∣ k := dvd_trans hqm hmk
    by_contra hlt13
    interval_cases q
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
    · rcases h_smooth 11 hq hqk 5 (by decide) (by decide) with h | h <;> omega
    · exact absurd hq (by decide)
  have h_gt7 : ∀ m : ℕ, m ∣ k → 0 < m → (∀ q, Nat.Prime q → ¬ q * q ∣ m) →
      (∀ q, Nat.Prime q → q ∣ m → 7 < q) →
      (∀ q, Nat.Prime q → q ∣ m → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) →
      52511 * m ≤ 63648 * φ m := by
    intro m hmk hm_pos hm_sqfree hm_gt7 hm_smooth
    have h13 := pierpont_sqfree_prime_step (P := 13) (A := 52511) (B := 58752) (by decide)
      (fun m' hm'm hm' hsq hgt hsm => h_gt13 m' (dvd_trans hm'm hmk) hm' hsq hgt hsm)
      hm_pos hm_sqfree (h_ge13_of_gt7 m hmk hm_gt7) hm_smooth
    omega
  refine ⟨fun h7k => ?_, fun h7k h13k => ?_, fun h5k h13k => ?_, fun h7k h13k h17k => ?_⟩
  · have h5 := pierpont_sqfree_prime_step (P := 5) (A := 52511) (B := 63648) (by decide)
      (fun m' hm'k hm' hsq hgt hsm => h_gt7 m' hm'k hm' hsq
        (fun q hq hqm' => by
          have h5q := hgt q hq hqm'
          have hq6 : q ≠ 6 := fun h => by subst h; exact absurd hq (by decide)
          have hq7 : q ≠ 7 := fun h => h7k (h ▸ dvd_trans hqm' hm'k)
          omega) hsm)
      hk_pos h_sqfree h_ge5 h_smooth
    exact ⟨by clear h7k; omega, by clear h7k; omega⟩
  · have h5 := pierpont_sqfree_prime_step (P := 5) (A := 52511) (B := 58752) (by decide)
      (fun m' hm'k hm' hsq hgt hsm => h_gt13 m' hm'k hm' hsq
        (fun q hq hqm' => by
          have h5q := hgt q hq hqm'
          have hq6 : q ≠ 6 := fun h => by subst h; exact absurd hq (by decide)
          have hq7 : q ≠ 7 := fun h => h7k (h ▸ dvd_trans hqm' hm'k)
          have hge13 := h_ge13_of_gt7 m' hm'k (fun r hr hrm' => by
            have := hgt r hr hrm'
            have : r ≠ 6 := fun h => by subst h; exact absurd hr (by decide)
            have : r ≠ 7 := fun h => h7k (h ▸ dvd_trans hrm' hm'k)
            omega) q hq hqm'
          have hq13 : q ≠ 13 := fun h => h13k (h ▸ dvd_trans hqm' hm'k)
          omega) hsm)
      hk_pos h_sqfree h_ge5 h_smooth
    exact ⟨by clear h7k h13k; omega, by clear h7k h13k; omega⟩
  · have hk_ge7 : ∀ q, Nat.Prime q → q ∣ k → 7 ≤ q := by
      intro q hq hqk
      have hge5 := h_ge5 q hq hqk
      have hq5 : q ≠ 5 := fun h => h5k (h ▸ hqk)
      have hq6 : q ≠ 6 := fun h => by subst h; exact absurd hq (by decide)
      omega
    have h7 := pierpont_sqfree_prime_step (P := 7) (A := 52511) (B := 58752) (by decide)
      (fun m' hm'k hm' hsq hgt hsm => h_gt13 m' hm'k hm' hsq
        (fun q hq hqm' => by
          have hge13 := h_ge13_of_gt7 m' hm'k hgt q hq hqm'
          have hq13 : q ≠ 13 := fun h => h13k (h ▸ dvd_trans hqm' hm'k)
          omega) hsm)
      hk_pos h_sqfree hk_ge7 h_smooth
    clear h5k h13k
    omega
  · have h5 := pierpont_sqfree_prime_step (P := 5) (A := 52511) (B := 55296) (by decide)
      (fun m' hm'k hm' hsq hgt hsm => pierpont_sqfree_gt_seventy_three_totient_bound hm' hsq
        (h_gt17_to_gt73 m' hm'k (fun q hq hqm' => by
          have hge13 := h_ge13_of_gt7 m' hm'k (fun r hr hrm' => by
            have := hgt r hr hrm'
            have : r ≠ 6 := fun h => by subst h; exact absurd hr (by decide)
            have : r ≠ 7 := fun h => h7k (h ▸ dvd_trans hrm' hm'k)
            omega) q hq hqm'
          have hq13 : q ≠ 13 := fun h => h13k (h ▸ dvd_trans hqm' hm'k)
          have hge17 := h_ge17_of_gt13 m' (fun r hr hrm' => by
            have hge13' := h_ge13_of_gt7 m' hm'k (fun s hs hsm' => by
              have := hgt s hs hsm'
              have : s ≠ 6 := fun h => by subst h; exact absurd hs (by decide)
              have : s ≠ 7 := fun h => h7k (h ▸ dvd_trans hsm' hm'k)
              omega) r hr hrm'
            have : r ≠ 13 := fun h => h13k (h ▸ dvd_trans hrm' hm'k)
            omega) q hq hqm'
          have hq17 : q ≠ 17 := fun h => h17k (h ▸ dvd_trans hqm' hm'k)
          omega)) hsm)
      hk_pos h_sqfree h_ge5 h_smooth
    clear h7k h13k h17k
    omega

/-- Complete Unconditional Classification of `2 ^ a * p` for the First Five Pierpont Primes
`p ∈ {3, 5, 7, 13, 17}` (with Zero Smoothness or Prime-Count Assumptions):
For any `n, m₀, m₁, a, p : ℕ` with `1 ≤ a` and `p ∈ {3, 5, 7, 13, 17}`:
`φ n = φ (n + 1)` with `{m₀, m₁} = {n, n + 1}` and `m₀ = 2 ^ a * p` holds if and only if
`n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ p = 13`.
In particular, for `p ∈ {3, 5, 7, 17}` and all `a ≥ 1`, `2 ^ a * p` is NEVER `n` or `n + 1` in any
solution `φ n = φ (n + 1)`. -/
theorem erdos_1003_two_pow_mul_small_pierpont_iff {n m₀ m₁ a p : ℕ}
    (ha : 1 ≤ a) (hp_mem : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17) :
    (φ n = φ (n + 1) ∧
     ((m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n)) ∧
     m₀ = 2 ^ a * p) ↔
    (n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ p = 13) := by
  constructor
  · rintro ⟨hsol, h_pair, hm₀⟩
    rcases hp_mem with rfl | rfl | hp_7_13_17
    · have hm₀_3 : m₀ = 2 ^ a * 3 ^ 1 := by rw [pow_one, hm₀]
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases (erdos_1003_two_three_smooth_iff (n := m₀) (a := a) (b := 1)).1.mp ⟨hm₀_3, hsol⟩ with
          ⟨_, _, h10⟩ | ⟨_, ha0, _⟩ <;> omega
      · rcases (erdos_1003_two_three_smooth_iff (n := m₁) (a := a) (b := 1)).2.mp ⟨hm₀_3, hsol⟩ with
          ⟨h10, _⟩
        omega
    · rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (((erdos_1003_two_pow_mul_five_obstruction (b := 0)).1 ha hsol).1 hm₀)
      · exact False.elim (((erdos_1003_two_pow_mul_five_obstruction (b := 0)).1 ha hsol).2 hm₀)
    · have hp : Nat.Prime p := by rcases hp_7_13_17 with rfl | rfl | rfl <;> decide
      have hp2 : p ≠ 2 := by rcases hp_7_13_17 with rfl | rfl | rfl <;> decide
      have htot_m₀ : 2 * φ m₀ = 2 ^ a * (p - 1) := by
        have htot_eq := (two_pow_mul_odd_prime_totient ha hp hp2).1
        have hsub : 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * p := by
          calc 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * (p - 1 + 1) := by ring
            _ = 2 ^ a * p := by rw [Nat.sub_add_cancel hp.pos]
        rw [hm₀]
        omega
      have hphi_eq : φ m₀ = φ m₁ := by
        rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hsol; exact hsol.symm]
      have hphi_n : φ m₀ = φ n := by
        rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact hsol.symm]
      have h_tot_smooth : ∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3 := by
        intro r hr hrdvd
        have hr_2phi : r ∣ 2 * φ m₀ := dvd_trans hrdvd ⟨2, by rw [hphi_n]; ring⟩
        rw [htot_m₀] at hr_2phi
        rcases hr.dvd_mul.mp hr_2phi with hr2a | hrp1
        · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr2a)).resolve_left hr.ne_one)
        · rcases hp_7_13_17 with rfl | rfl | rfl
          · have hr6 : r ∣ 2 * 3 := hrp1
            rcases hr.dvd_mul.mp hr6 with h2 | h3
            · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd r h2).resolve_left hr.ne_one)
            · exact Or.inr (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd r h3).resolve_left hr.ne_one)
          · have hr12 : r ∣ 2 ^ 2 * 3 := hrp1
            rcases hr.dvd_mul.mp hr12 with h4 | h3
            · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h4)).resolve_left hr.ne_one)
            · exact Or.inr (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd r h3).resolve_left hr.ne_one)
          · have hr16 : r ∣ 2 ^ 4 := hrp1
            exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr16)).resolve_left hr.ne_one)
      have h_no9_phi : ¬ 9 ∣ φ m₁ := by
        intro h9
        have h9_2phi : 9 ∣ 2 ^ a * (p - 1) := by
          rw [← htot_m₀, hphi_eq]
          exact dvd_mul_of_dvd_right h9 2
        have hcop9 : Nat.Coprime 9 (2 ^ a) :=
          ((by decide : Nat.Coprime 9 2)).pow_right a
        have h9_p1 : 9 ∣ p - 1 := hcop9.dvd_of_dvd_mul_left h9_2phi
        rcases hp_7_13_17 with rfl | rfl | rfl <;> exact absurd h9_p1 (by decide)
      rcases erdos_1003_six_dvd_pierpont_totient_obstruction hsol h_tot_smooth with
        ⟨_, _, h_no_sq, h_pierpont⟩
      rcases erdos_1003_pierpont_totient_odd_side_dvd_fifteen hsol h_tot_smooth with
        ⟨_, h_odd3, _, _⟩
      have hm₀_ge14 : 14 ≤ m₀ := by
        have h2a_ge2 : 2 ≤ 2 ^ a := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
          omega
        have hp_ge7 : 7 ≤ p := by rcases hp_7_13_17 with rfl | rfl | rfl <;> decide
        have := Nat.mul_le_mul h2a_ge2 hp_ge7
        omega
      have hm₁_gt1 : 1 < m₁ := by rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have h2m₀ : 2 ∣ m₀ := by
        have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
        exact ⟨2 ^ (a - 1) * p, by rw [hm₀, h2a]; ring⟩
      have h2m₁ : ¬ 2 ∣ m₁ := by rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hm₁_or : m₁ = n ∨ m₁ = n + 1 := by
        rcases h_pair with ⟨_, h1⟩ | ⟨_, h1⟩ <;> [exact Or.inr h1; exact Or.inl h1]
      have h3m₁ : 3 ∣ m₁ := h_odd3 m₁ hm₁_or hm₁_gt1 h2m₁
      rcases exists_pow_three_mul_not_dvd m₁ (by omega) with ⟨b, k, hm₁_eq, hk_pos, hk3⟩
      have hb_pos : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with rfl | hpos
        · rw [pow_zero, one_mul] at hm₁_eq
          exact False.elim (hk3 (hm₁_eq ▸ h3m₁))
        · exact hpos
      have hk2 : ¬ 2 ∣ k := fun h2k => h2m₁ (hm₁_eq ▸ dvd_mul_of_dvd_right h2k (3 ^ b))
      have hcop3k : Nat.Coprime (3 ^ b) k :=
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hk3).pow_left b
      have h3b_pow : 3 ^ b = 3 ^ (b - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel hb_pos]
      have htot_3b : φ (3 ^ b) = 3 ^ (b - 1) * 2 :=
        Nat.totient_prime_pow (by decide : Nat.Prime 3) hb_pos
      have htot_m₁ : φ m₁ = 2 * 3 ^ (b - 1) * φ k := by
        rw [hm₁_eq, Nat.totient_mul hcop3k, htot_3b]; ring
      have h3_tot_m₁ : 3 * φ m₁ = 2 * 3 ^ b * φ k := by rw [htot_m₁, h3b_pow]; ring
      have h3b_pos : 0 < 3 ^ b := pow_pos (by decide) b
      have hk_ge5 : ∀ q, Nat.Prime q → q ∣ k → 5 ≤ q := by
        intro q hq hqk
        by_contra hlt5
        have hq_ge2 : 2 ≤ q := hq.two_le
        interval_cases q
        · exact hk2 hqk
        · exact hk3 hqk
        · exact absurd hq (by decide)
      have hk_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ k := by
        intro q hq hqq
        have hq_ge5 := hk_ge5 q hq (dvd_trans (dvd_mul_left q q) hqq)
        have hqq_m₁ : q * q ∣ m₁ := hm₁_eq ▸ dvd_mul_of_dvd_right hqq (3 ^ b)
        rcases hm₁_or with rfl | rfl
        · exact (h_no_sq q hq hq_ge5).1 hqq_m₁
        · exact (h_no_sq q hq hq_ge5).2 hqq_m₁
      have hk_smooth : ∀ q, Nat.Prime q → q ∣ k → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3 := by
        intro q hq hqk
        have hqm₁ : q ∣ m₁ := hm₁_eq ▸ dvd_mul_of_dvd_right hqk (3 ^ b)
        rcases hm₁_or with rfl | rfl
        · exact h_pierpont q hq (Or.inl hqm₁)
        · exact h_pierpont q hq (Or.inr hqm₁)
      have hk_no9 : ∀ q, Nat.Prime q → q ∣ k → ¬ 9 ∣ q - 1 := by
        intro q hq hqk h9q1
        have hqm₁ : q ∣ m₁ := hm₁_eq ▸ dvd_mul_of_dvd_right hqk (3 ^ b)
        have hq1_dvd : q - 1 ∣ φ m₁ := by
          rw [← Nat.totient_prime hq]
          exact Nat.totient_dvd_of_dvd hqm₁
        exact h_no9_phi (dvd_trans h9q1 hq1_dvd)
      have hcop_m : Nat.Coprime m₀ m₁ := by
        rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
        · exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm
      have hpm₀ : p ∣ m₀ := ⟨2 ^ a, by rw [hm₀]; ring⟩
      have hpk : ¬ p ∣ k := fun h => by
        have hpm₁ : p ∣ m₁ := hm₁_eq ▸ dvd_mul_of_dvd_right h (3 ^ b)
        have hp1 : p ∣ 1 := hcop_m.gcd_eq_one ▸ Nat.dvd_gcd hpm₀ hpm₁
        exact hp.not_dvd_one hp1
      have h_bounds := pierpont_sqfree_not_nine_dvd_totient_bound hk_pos hk_sqfree hk_ge5 hk_smooth hk_no9
      have hm₀_le : m₀ ≤ m₁ + 1 := by rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hm₁_le : m₁ ≤ m₀ + 1 := by rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      rcases hp_7_13_17 with rfl | rfl | rfl
      · have h52511 := (h_bounds.1 hpk).1
        have h_mul : 2 * 3 ^ b * (52511 * k) ≤ 2 * 3 ^ b * (79560 * φ k) :=
          Nat.mul_le_mul_left (2 * 3 ^ b) h52511
        have h_m₁_phi : 52511 * m₁ ≤ 119340 * φ m₁ := by linarith
        have h7_phi : 7 * φ m₁ = 3 * m₀ := by
          clear h2m₀ h2m₁ h3m₁ hk2 hk3 hpm₀ hpk h_no9_phi
          omega
        have hm₁_le37 : m₁ ≤ 37 := by
          clear h2m₀ h2m₁ h3m₁ hk2 hk3 hpm₀ hpk h_no9_phi
          omega
        have ha_le2 : a ≤ 2 := by
          by_contra hgt2
          have ha3 : 3 ≤ a := by omega
          have h8 : 2 ^ 3 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha3
          clear h2m₀ h2m₁ h3m₁ hk2 hk3 hpm₀ hpk h_no9_phi
          omega
        interval_cases a <;>
          (rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
            (have hn_val : n = 13 ∨ n = 14 ∨ n = 27 ∨ n = 28 := by
              clear h2m₀ h2m₁ h3m₁ hk2 hk3 hpm₀ hpk h_no9_phi; omega
             rcases hn_val with rfl | rfl | rfl | rfl <;> exact False.elim (absurd hsol (by decide))))
      · have h5k : 5 ∣ k := by
          by_contra h5k
          have h3k := h_bounds.2.2.1 h5k hpk
          have h_mul : 3 ^ b * (3 * k) < 3 ^ b * (4 * φ k) :=
            Nat.mul_lt_mul_of_pos_left h3k h3b_pos
          have hm₁_lt : m₁ < 2 * φ m₁ := by linarith
          have h2a_ge2 : 2 ≤ 2 ^ a := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
            omega
          clear h2m₀ h2m₁ h3m₁ hk2 hk3 hpm₀ hpk h5k h_no9_phi
          omega
        have h7k : 7 ∣ k := by
          by_contra h7k
          have h12k := (h_bounds.2.1 h7k hpk).2
          have h_mul : 2 * 3 ^ b * (12 * k) < 2 * 3 ^ b * (17 * φ k) :=
            Nat.mul_lt_mul_of_pos_left h12k (by omega)
          have h8m₁_lt : 8 * m₁ < 17 * φ m₁ := by linarith
          have h13_phi : 13 * φ m₁ = 6 * m₀ := by
            clear h2m₀ h2m₁ h3m₁ hk2 hk3 hpm₀ hpk h5k h7k h_no9_phi
            omega
          have hm₁_le50 : m₁ ≤ 50 := by
            clear h2m₀ h2m₁ h3m₁ hk2 hk3 hpm₀ hpk h5k h7k h_no9_phi
            omega
          have ha1 : a = 1 := by
            by_contra hne1
            have ha2 : 2 ≤ a := by omega
            have h4 : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha2
            clear h2m₀ h2m₁ h3m₁ hk2 hk3 hpm₀ hpk h5k h7k h_no9_phi
            omega
          subst ha1
          rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
            (have hn_val : n = 25 ∨ n = 26 := by
              clear h2m₀ h2m₁ h3m₁ hk2 hk3 hpm₀ hpk h5k h7k h_no9_phi; omega
             rcases hn_val with rfl | rfl <;> exact False.elim (absurd hsol (by decide)))
        have h35k : 35 ∣ k :=
          ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by decide)).mul_dvd_of_dvd_of_dvd h5k h7k
        have h35m₁ : 35 ∣ m₁ := hm₁_eq ▸ dvd_mul_of_dvd_right h35k (3 ^ b)
        have hm₀_pow : m₀ = 2 ^ a * 13 ^ 1 := by rw [pow_one, hm₀]
        rcases (erdos_1003_pierpont_totient_even_two_prime_35_iff ha (by decide : 1 ≤ 1)
          (by decide : Nat.Prime 13) (by decide)).mp ⟨hsol, h_tot_smooth, h_pair, hm₀_pow, h35m₁⟩ with
          ⟨rfl, rfl, rfl, rfl, _, _⟩
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · have h_no3_phi : ¬ 3 ∣ φ m₁ := by
          intro h3
          have h3_2phi : 3 ∣ 2 ^ (a + 4) := by
            have h16 : 2 ^ a * (17 - 1) = 2 ^ (a + 4) := by rw [pow_add]; ring
            rw [← h16, ← htot_m₀, hphi_eq]
            exact dvd_mul_of_dvd_right h3 2
          have h32 : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3_2phi
          exact absurd h32 (by decide)
        have h7k : ¬ 7 ∣ k := fun h => by
          have h7m₁ : 7 ∣ m₁ := hm₁_eq ▸ dvd_mul_of_dvd_right h (3 ^ b)
          have h6_phi : 6 ∣ φ m₁ := by
            rw [show 6 = φ 7 from rfl]
            exact Nat.totient_dvd_of_dvd h7m₁
          exact h_no3_phi (dvd_trans (by decide : 3 ∣ 6) h6_phi)
        have h13k : ¬ 13 ∣ k := fun h => by
          have h13m₁ : 13 ∣ m₁ := hm₁_eq ▸ dvd_mul_of_dvd_right h (3 ^ b)
          have h12_phi : 12 ∣ φ m₁ := by
            rw [show 12 = φ 13 from rfl]
            exact Nat.totient_dvd_of_dvd h13m₁
          exact h_no3_phi (dvd_trans (by decide : 3 ∣ 12) h12_phi)
        have h3k := h_bounds.2.2.2 h7k h13k hpk
        have h_mul : 3 ^ b * (3 * k) < 3 ^ b * (4 * φ k) :=
          Nat.mul_lt_mul_of_pos_left h3k h3b_pos
        have hm₁_lt : m₁ < 2 * φ m₁ := by linarith
        have h2a_ge2 : 2 ≤ 2 ^ a := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
          omega
        clear h2m₀ h2m₁ h3m₁ hk2 hk3 hpm₀ hpk h7k h13k h_no9_phi h_no3_phi
        omega
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨by decide, Or.inl ⟨rfl, rfl⟩, by decide⟩

lemma pierpont_prime_gt_seventy_three_ge_ninety_seven {q : ℕ} (hq : Nat.Prime q) (hq73 : 73 < q)
    (h_smooth : ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) :
    97 ≤ q ∧ (q ≠ 97 → 109 ≤ q) := by
  rcases pierpont_prime_gt_seventy_three_structure hq hq73 h_smooth with
    ⟨u, v, hq1, hu1, _, _, hu11 | hv5 | h | h | h | h | h | h | h | h | h | h | h | h | h⟩
  · have h2 : 2 ^ 11 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu11
    have h3 : 1 ≤ 3 ^ v := pow_pos (by decide : 0 < 3) v
    have hmul := Nat.mul_le_mul h2 h3
    exact ⟨by omega, fun _ => by omega⟩
  · have h2 : 2 ^ 1 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu1
    have h3 : 3 ^ 5 ≤ 3 ^ v := Nat.pow_le_pow_right (by decide) hv5
    have hmul := Nat.mul_le_mul h2 h3
    exact ⟨by omega, fun _ => by omega⟩
  all_goals { injection h with h1 h2; subst h1 h2; exact ⟨by omega, fun _ => by omega⟩ }

lemma pierpont_prime_lt_ninety_seven_classification {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (hq97 : q < 97) (h_smooth : ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) :
    (q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 37 ∨ q = 73) ∧
    (¬ 9 ∣ q - 1 → (q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 17)) := by
  have h_all : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 37 ∨ q = 73 := by
    by_cases hle19 : q ≤ 19
    · have hge2 : 2 ≤ q := hq.two_le
      interval_cases q
      · exact False.elim (hq2 rfl)
      · exact Or.inl rfl
      · exact False.elim (absurd hq (by decide))
      · exact Or.inr (Or.inl rfl)
      · exact False.elim (absurd hq (by decide))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact False.elim (absurd hq (by decide))
      · exact False.elim (absurd hq (by decide))
      · exact False.elim (absurd hq (by decide))
      · rcases h_smooth 5 (by decide) (by decide) with h | h <;> omega
      · exact False.elim (absurd hq (by decide))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact False.elim (absurd hq (by decide))
      · exact False.elim (absurd hq (by decide))
      · exact False.elim (absurd hq (by decide))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact False.elim (absurd hq (by decide))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · have hgt19 : 19 < q := by omega
      have h37 := pierpont_prime_gt_nineteen_ge_thirty_seven hq hgt19 h_smooth
      by_cases hq37 : q = 37
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq37))))))
      · have hge73 := h37.2 hq37
        by_cases hq73 : q = 73
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq73))))))
        · have hgt73 : 73 < q := by omega
          have h97 := (pierpont_prime_gt_seventy_three_ge_ninety_seven hq hgt73 h_smooth).1
          omega
  refine ⟨h_all, fun h_no9 => ?_⟩
  rcases h_all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact False.elim (h_no9 (by decide))
  · exact False.elim (h_no9 (by decide))
  · exact False.elim (h_no9 (by decide))

/-- Sharp `< 97` Threshold Characterization for `2 ^ a * p ^ b` in Pierpont-Totient Solutions
with `¬ 9 ∣ p - 1`:
For any `n, m₀, m₁, a, b, p : ℕ` with `1 ≤ a`, `1 ≤ b`, `Prime p`, `p ≠ 2`, `p < 97`, and `¬ 9 ∣ p - 1`:
In any solution `φ n = φ (n + 1)` where every prime factor of `φ n` is `2` or `3` and
`{m₀, m₁} = {n, n + 1}` with `m₀ = 2 ^ a * p ^ b`, we have
`n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ b = 1 ∧ p = 13`.
(The threshold `p < 97` is sharp because `p = 97` satisfies `¬ 9 ∣ 97 - 1` and yields the solution
`n = 194 = 2 * 97`, `n + 1 = 195 = 3 * 5 * 13` with `φ 194 = φ 195 = 96 = 2 ^ 5 * 3`.) -/
theorem erdos_1003_two_pow_mul_pierpont_lt_ninety_seven_not_nine_dvd_iff {n m₀ m₁ a b p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp97 : p < 97)
    (h_no9 : ¬ 9 ∣ p - 1) :
    (φ n = φ (n + 1) ∧
     (∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3) ∧
     ((m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n)) ∧
     m₀ = 2 ^ a * p ^ b) ↔
    (n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ b = 1 ∧ p = 13) := by
  constructor
  · rintro ⟨hsol, h_tot_smooth, h_pair, hm₀⟩
    by_cases hp3 : p = 3
    · subst hp3
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases (erdos_1003_two_three_smooth_iff (n := m₀) (a := a) (b := b)).1.mp ⟨hm₀, hsol⟩ with
          ⟨_, _, hb0⟩ | ⟨_, ha0, _⟩ <;> omega
      · rcases (erdos_1003_two_three_smooth_iff (n := m₁) (a := a) (b := b)).2.mp ⟨hm₀, hsol⟩ with
          ⟨hb0, _⟩
        omega
    · have hphi_n : φ m₀ = φ n := by
        rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact hsol.symm]
      have hpb_dvd : p ^ b ∣ m₀ := ⟨2 ^ a, by rw [hm₀]; ring⟩
      have htot_pb_dvd : φ (p ^ b) ∣ φ n := by
        rw [← hphi_n]
        exact Nat.totient_dvd_of_dvd hpb_dvd
      rw [Nat.totient_prime_pow hp hb] at htot_pb_dvd
      have hb1 : b = 1 := by
        by_contra hne1
        have hb2 : 1 ≤ b - 1 := by omega
        have hp_dvd_pow : p ∣ p ^ (b - 1) := dvd_pow_self p (by omega)
        have hp_dvd_phi : p ∣ φ n :=
          dvd_trans hp_dvd_pow (dvd_trans (dvd_mul_right _ (p - 1)) htot_pb_dvd)
        rcases h_tot_smooth p hp hp_dvd_phi with h2 | h3
        · exact hp2 h2
        · exact hp3 h3
      subst hb1
      rw [pow_one] at hm₀
      have hp1_dvd_phi : p - 1 ∣ φ n := by
        simpa using htot_pb_dvd
      have hp_smooth : ∀ r, Nat.Prime r → r ∣ p - 1 → r = 2 ∨ r = 3 :=
        fun r hr hrdvd => h_tot_smooth r hr (dvd_trans hrdvd hp1_dvd_phi)
      have hp_small :=
        (pierpont_prime_lt_ninety_seven_classification hp hp2 hp97 hp_smooth).2 h_no9
      rcases (erdos_1003_two_pow_mul_small_pierpont_iff ha hp_small).mp ⟨hsol, h_pair, hm₀⟩ with
        ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨by decide, ?_, Or.inl ⟨rfl, rfl⟩, by decide⟩
    intro r hr hrdvd
    have hr48 : r ∣ 2 ^ 4 * 3 := hrdvd
    rcases hr.dvd_mul.mp hr48 with h16 | h3
    · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h16)).resolve_left hr.ne_one)
    · exact Or.inr (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd r h3).resolve_left hr.ne_one)

/-- Complete Structural Theorem for `2 ^ a * p ^ b` in Pierpont-Totient Solutions with `¬ 9 ∣ φ n`
(for Arbitrary Prime `p` with Zero Upper Bound):
In any solution `φ n = φ (n + 1)` where every prime factor of `φ n` is `2` or `3`, `¬ 9 ∣ φ n`,
and `{m₀, m₁} = {n, n + 1}` with `m₀ = 2 ^ a * p ^ b` (`1 ≤ a`, `1 ≤ b`, `Prime p`, `p ≠ 2`):
1. `b = 1`, `2 * φ m₁ < m₁`, `15 ∣ m₁`, and `¬ 91 ∣ m₁`;
2. `105 ∣ m₁ ∨ 195 ∣ m₁ ∨ 255 ∣ m₁` (corresponding to the three fundamental odd-side families
   `3 * 5 * 7 = 105` at `n = 104`, `3 * 5 * 13 = 195` at `n = 194`, and `3 * 5 * 17 = 255` at `n = 255`);
3. If `7 ∣ m₁` (or `105 ∣ m₁`), then `n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ b = 1 ∧ p = 13`. -/
theorem erdos_1003_pierpont_totient_not_nine_dvd_structure {n m₀ m₁ a b p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hsol : φ n = φ (n + 1))
    (h_tot_smooth : ∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3)
    (h_no9 : ¬ 9 ∣ φ n)
    (h_pair : (m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n))
    (hm₀ : m₀ = 2 ^ a * p ^ b) :
    b = 1 ∧ 2 * φ m₁ < m₁ ∧ 15 ∣ m₁ ∧ ¬ 91 ∣ m₁ ∧
    (105 ∣ m₁ ∨ 195 ∣ m₁ ∨ 255 ∣ m₁) ∧
    (7 ∣ m₁ → n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ b = 1 ∧ p = 13) := by
  by_cases hp3 : p = 3
  · subst hp3
    rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases (erdos_1003_two_three_smooth_iff (n := m₀) (a := a) (b := b)).1.mp ⟨hm₀, hsol⟩ with
        ⟨_, _, hb0⟩ | ⟨_, ha0, _⟩ <;> omega
    · rcases (erdos_1003_two_three_smooth_iff (n := m₁) (a := a) (b := b)).2.mp ⟨hm₀, hsol⟩ with
        ⟨hb0, _⟩
      omega
  · have hphi_n : φ m₀ = φ n := by
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact hsol.symm]
    have hphi_m₁ : φ m₁ = φ n := by
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hsol.symm; rfl]
    have hpb_dvd : p ^ b ∣ m₀ := ⟨2 ^ a, by rw [hm₀]; ring⟩
    have htot_pb_dvd : φ (p ^ b) ∣ φ n := by
      rw [← hphi_n]
      exact Nat.totient_dvd_of_dvd hpb_dvd
    rw [Nat.totient_prime_pow hp hb] at htot_pb_dvd
    have hb1 : b = 1 := by
      by_contra hne1
      have hp_dvd_pow : p ∣ p ^ (b - 1) := dvd_pow_self p (by omega)
      have hp_dvd_phi : p ∣ φ n :=
        dvd_trans hp_dvd_pow (dvd_trans (dvd_mul_right _ (p - 1)) htot_pb_dvd)
      rcases h_tot_smooth p hp hp_dvd_phi with h2 | h3
      · exact hp2 h2
      · exact hp3 h3
    subst hb1
    have hm₀_1 : m₀ = 2 ^ a * p := by simpa using hm₀
    have htot_m₀ : 2 * φ m₀ = 2 ^ a * (p - 1) := by
      have htot_eq := (two_pow_mul_odd_prime_totient ha hp hp2).1
      have hsub : 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * p := by
        calc 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * (p - 1 + 1) := by ring
          _ = 2 ^ a * p := by rw [Nat.sub_add_cancel hp.pos]
      rw [hm₀_1]
      omega
    have h2a_ge2 : 2 ≤ 2 ^ a := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
      omega
    have hp_ge5 : 5 ≤ p := by
      by_contra hlt5
      have hp_ge2 : 2 ≤ p := hp.two_le
      interval_cases p
      · exact hp2 rfl
      · exact hp3 rfl
      · exact absurd hp (by decide)
    have hm₁_gt : 2 * φ m₁ < m₁ := by
      have hsub : 2 ^ a * (p - 1) + 2 ^ a = m₀ := by
        rw [hm₀_1]
        calc 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * (p - 1 + 1) := by ring
          _ = 2 ^ a * p := by rw [Nat.sub_add_cancel hp.pos]
      have hm₀_le : m₀ ≤ m₁ + 1 := by rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      omega
    have h_no9_m₁ : ¬ 9 ∣ φ m₁ := by rw [hphi_m₁]; exact h_no9
    have h91 : ¬ 91 ∣ m₁ := fun h91m₁ => by
      have h72 : 72 ∣ φ m₁ := by
        rw [show 72 = φ 91 from rfl]
        exact Nat.totient_dvd_of_dvd h91m₁
      exact h_no9_m₁ (dvd_trans (by decide : 9 ∣ 72) h72)
    rcases erdos_1003_six_dvd_pierpont_totient_obstruction hsol h_tot_smooth with
      ⟨_, _, h_no_sq, h_pierpont⟩
    rcases erdos_1003_pierpont_totient_odd_side_dvd_fifteen hsol h_tot_smooth with
      ⟨_, h_odd3, _, _⟩
    have hm₁_gt1 : 1 < m₁ := by omega
    have h2m₀ : 2 ∣ m₀ := by
      have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
      exact ⟨2 ^ (a - 1) * p, by rw [hm₀_1, h2a]; ring⟩
    have h2m₁ : ¬ 2 ∣ m₁ := by rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hm₁_or : m₁ = n ∨ m₁ = n + 1 := by
      rcases h_pair with ⟨_, h1⟩ | ⟨_, h1⟩ <;> [exact Or.inr h1; exact Or.inl h1]
    have h3m₁ : 3 ∣ m₁ := h_odd3 m₁ hm₁_or hm₁_gt1 h2m₁
    rcases exists_pow_three_mul_not_dvd m₁ (by omega) with ⟨c, k, hm₁_eq, hk_pos, hk3⟩
    have hc_pos : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hpos
      · rw [pow_zero, one_mul] at hm₁_eq
        exact False.elim (hk3 (hm₁_eq ▸ h3m₁))
      · exact hpos
    have hk2 : ¬ 2 ∣ k := fun h2k => h2m₁ (hm₁_eq ▸ dvd_mul_of_dvd_right h2k (3 ^ c))
    have hcop3k : Nat.Coprime (3 ^ c) k :=
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hk3).pow_left c
    have h3c_pow : 3 ^ c = 3 ^ (c - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel hc_pos]
    have htot_3c : φ (3 ^ c) = 3 ^ (c - 1) * 2 :=
      Nat.totient_prime_pow (by decide : Nat.Prime 3) hc_pos
    have htot_m₁ : φ m₁ = 2 * 3 ^ (c - 1) * φ k := by
      rw [hm₁_eq, Nat.totient_mul hcop3k, htot_3c]; ring
    have h3_tot_m₁ : 3 * φ m₁ = 2 * 3 ^ c * φ k := by rw [htot_m₁, h3c_pow]; ring
    have h3c_pos : 0 < 3 ^ c := pow_pos (by decide) c
    have hk_ge5 : ∀ q, Nat.Prime q → q ∣ k → 5 ≤ q := by
      intro q hq hqk
      by_contra hlt5
      have hq_ge2 : 2 ≤ q := hq.two_le
      interval_cases q
      · exact hk2 hqk
      · exact hk3 hqk
      · exact absurd hq (by decide)
    have hk_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ k := by
      intro q hq hqq
      have hq_ge5 := hk_ge5 q hq (dvd_trans (dvd_mul_left q q) hqq)
      have hqq_m₁ : q * q ∣ m₁ := hm₁_eq ▸ dvd_mul_of_dvd_right hqq (3 ^ c)
      rcases hm₁_or with rfl | rfl
      · exact (h_no_sq q hq hq_ge5).1 hqq_m₁
      · exact (h_no_sq q hq hq_ge5).2 hqq_m₁
    have hk_smooth : ∀ q, Nat.Prime q → q ∣ k → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3 := by
      intro q hq hqk
      have hqm₁ : q ∣ m₁ := hm₁_eq ▸ dvd_mul_of_dvd_right hqk (3 ^ c)
      rcases hm₁_or with rfl | rfl
      · exact h_pierpont q hq (Or.inl hqm₁)
      · exact h_pierpont q hq (Or.inr hqm₁)
    have hk_no9 : ∀ q, Nat.Prime q → q ∣ k → ¬ 9 ∣ q - 1 := by
      intro q hq hqk h9q1
      have hqm₁ : q ∣ m₁ := hm₁_eq ▸ dvd_mul_of_dvd_right hqk (3 ^ c)
      have hq1_dvd : q - 1 ∣ φ m₁ := by
        rw [← Nat.totient_prime hq]
        exact Nat.totient_dvd_of_dvd hqm₁
      exact h_no9_m₁ (dvd_trans h9q1 hq1_dvd)
    have h_bounds := pierpont_sqfree_not_nine_dvd_totient_bound hk_pos hk_sqfree hk_ge5 hk_smooth hk_no9
    have h5k : 5 ∣ k := by
      by_contra h5k
      by_cases h13k : 13 ∣ k
      · have h7k : ¬ 7 ∣ k := fun h7k => by
          have h91k : 91 ∣ k :=
            ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (by decide)).mul_dvd_of_dvd_of_dvd h7k h13k
          exact h91 (hm₁_eq ▸ dvd_mul_of_dvd_right h91k (3 ^ c))
        have hk_gt7 : ∀ q, Nat.Prime q → q ∣ k → 7 < q := by
          intro q hq hqk
          have h5q := hk_ge5 q hq hqk
          have hq5 : q ≠ 5 := fun h => h5k (h ▸ hqk)
          have hq6 : q ≠ 6 := fun h => by subst h; exact absurd hq (by decide)
          have hq7 : q ≠ 7 := fun h => h7k (h ▸ hqk)
          omega
        have h3k := (pierpont_sqfree_gt_seven_totient_bound hk_pos hk_sqfree hk_gt7 hk_smooth).2.1
        have h_mul : 3 ^ c * (3 * k) < 3 ^ c * (4 * φ k) :=
          Nat.mul_lt_mul_of_pos_left h3k h3c_pos
        linarith
      · have h3k := h_bounds.2.2.1 h5k h13k
        have h_mul : 3 ^ c * (3 * k) < 3 ^ c * (4 * φ k) :=
          Nat.mul_lt_mul_of_pos_left h3k h3c_pos
        linarith
    have h15m₁ : 15 ∣ m₁ := by
      have h3_dvd_3c : 3 ∣ 3 ^ c := dvd_pow_self 3 (by omega)
      rw [hm₁_eq, show (15 : ℕ) = 3 * 5 from rfl]
      exact mul_dvd_mul h3_dvd_3c h5k
    have h_7_13_17 : 7 ∣ k ∨ 13 ∣ k ∨ 17 ∣ k := by
      by_contra h_none
      have h7k : ¬ 7 ∣ k := fun h => h_none (Or.inl h)
      have h13k : ¬ 13 ∣ k := fun h => h_none (Or.inr (Or.inl h))
      have h17k : ¬ 17 ∣ k := fun h => h_none (Or.inr (Or.inr h))
      have h3k := h_bounds.2.2.2 h7k h13k h17k
      have h_mul : 3 ^ c * (3 * k) < 3 ^ c * (4 * φ k) :=
        Nat.mul_lt_mul_of_pos_left h3k h3c_pos
      linarith
    have h_105_195_255 : 105 ∣ m₁ ∨ 195 ∣ m₁ ∨ 255 ∣ m₁ := by
      rcases h_7_13_17 with h7k | h13k | h17k
      · left
        have h7m₁ : 7 ∣ m₁ := hm₁_eq ▸ dvd_mul_of_dvd_right h7k (3 ^ c)
        exact ((by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15m₁ h7m₁)
      · right; left
        have h13m₁ : 13 ∣ m₁ := hm₁_eq ▸ dvd_mul_of_dvd_right h13k (3 ^ c)
        exact ((by decide : Nat.Coprime 15 13).mul_dvd_of_dvd_of_dvd h15m₁ h13m₁)
      · right; right
        have h17m₁ : 17 ∣ m₁ := hm₁_eq ▸ dvd_mul_of_dvd_right h17k (3 ^ c)
        exact ((by decide : Nat.Coprime 15 17).mul_dvd_of_dvd_of_dvd h15m₁ h17m₁)
    refine ⟨rfl, hm₁_gt, h15m₁, h91, h_105_195_255, fun h7m₁ => ?_⟩
    have h5m₁ : 5 ∣ m₁ := dvd_trans (by decide : 5 ∣ 15) h15m₁
    have h35m₁ : 35 ∣ m₁ :=
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by decide)).mul_dvd_of_dvd_of_dvd h5m₁ h7m₁
    exact (erdos_1003_pierpont_totient_even_two_prime_35_iff ha (by decide : 1 ≤ 1) hp hp2).mp
      ⟨hsol, h_tot_smooth, h_pair, hm₀, h35m₁⟩

lemma fermat_prime_structure {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (h_fermat : ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2) :
    q = 3 ∨ q = 5 ∨ q = 17 ∨ q = 257 ∨ q = 65537 ∨ ∃ u, 34 ≤ u ∧ q - 1 = 2 ^ u := by
  have hq_ge2 : 2 ≤ q := hq.two_le
  have h_smooth : ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3 :=
    fun r hr hrdvd => Or.inl (h_fermat r hr hrdvd)
  rcases exists_two_three_pow_of_smooth (q - 1) (by omega) h_smooth with ⟨u, v, hq1, _, _⟩
  have hv0 : v = 0 := by
    rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · rfl
    · have h3_dvd : 3 ∣ q - 1 := by
        rw [hq1]
        exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) (2 ^ u)
      have h32 := h_fermat 3 (by decide) h3_dvd
      omega
  have hq1_2 : q - 1 = 2 ^ u := by rw [hq1, hv0, pow_zero, mul_one]
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with rfl | hpos
    · omega
    · exact hpos
  by_cases hu34 : 34 ≤ u
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu34, hq1_2⟩))))
  · have hu_le33 : u ≤ 33 := by omega
    have h_comp : q - 1 + 1 = 2 ^ u + 1 := by rw [hq1_2]
    interval_cases u
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 3) (by decide) (by decide) (h_comp.trans rfl))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 11) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 13) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 43) (by decide) (by decide) (h_comp.trans rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 171) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 205) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 683) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 17) (b := 241) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 2731) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 3277) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 10923) (by decide) (by decide) (h_comp.trans rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 43691) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 52429) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 174763) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 17) (b := 61681) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 699051) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 838861) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 2796203) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 97) (b := 172961) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 11184811) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 13421773) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 44739243) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 17) (b := 15790321) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 178956971) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 5) (b := 214748365) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 715827883) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 641) (b := 6700417) (by decide) (by decide) (h_comp.trans rfl))
    · exact False.elim (not_prime_of_sub_one_eq_mul hq (a := 3) (b := 2863311531) (by decide) (by decide) (h_comp.trans rfl))

lemma fermat_prime_gaps {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (h_fermat : ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2) :
    3 ≤ q ∧ (3 < q → 5 ≤ q) ∧ (5 < q → 17 ≤ q) ∧ (17 < q → 257 ≤ q) ∧ (257 < q → 65537 ≤ q) := by
  rcases fermat_prime_structure hq hq2 h_fermat with
    rfl | rfl | rfl | rfl | rfl | ⟨u, hu34, hq1⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · have h2 : 2 ^ 34 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu34
    exact ⟨by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

lemma fermat_sqfree_gt_65537_totient_bound {m : ℕ} (hm_pos : 0 < m)
    (h_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ m)
    (h_gt65537 : ∀ q, Nat.Prime q → q ∣ m → 65537 < q)
    (h_fermat : ∀ q, Nat.Prime q → q ∣ m → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2) :
    8589934591 * m ≤ 8589934592 * φ m := by
  let K := m + 34
  let W := 2 ^ K
  let A : Finset (ℕ × ℕ) := Finset.range (K - 33) ×ˢ ({0} : Finset ℕ)
  have hA_mem : ∀ q, Nat.Prime q → q ∣ m → ∃ p ∈ A, (q - 1) * (2 ^ p.1 * 3 ^ p.2) = W := by
    intro q hq hqm
    have hq_gt : 65537 < q := h_gt65537 q hq hqm
    have hq_le_m : q ≤ m := Nat.le_of_dvd hm_pos hqm
    rcases fermat_prime_structure hq (by omega) (h_fermat q hq hqm) with
      rfl | rfl | rfl | rfl | rfl | ⟨u, hu34, hq1⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hu_le_K : u ≤ K := by
        have h2u_le : u ≤ 2 ^ u := le_of_lt (Nat.lt_two_pow_self)
        omega
      refine ⟨(K - u, 0), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
        exact ⟨by omega, rfl⟩
      · rw [hq1, pow_zero, mul_one, ← pow_add, Nat.add_sub_of_le hu_le_K]
  have h_tot := totient_pierpont_finset_bound m A hm_pos h_sqfree hA_mem
  have h_sum : ∑ p ∈ A, 2 ^ p.1 * 3 ^ p.2 = ∑ i ∈ Finset.range (K - 33), 2 ^ i := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_singleton, pow_zero, mul_one]
  have h_sum_le : ∑ p ∈ A, 2 ^ p.1 * 3 ^ p.2 ≤ 2 ^ (K - 33) := by
    rw [h_sum]
    have := sum_range_two_pow (K - 33)
    omega
  have h_W_split : W = 8589934592 * 2 ^ (K - 33) := by
    change 2 ^ K = 2 ^ 33 * 2 ^ (K - 33)
    rw [← pow_add, show 33 + (K - 33) = K by omega]
  have h_le2 : W * (m - φ m) ≤ 2 ^ (K - 33) * m :=
    le_trans h_tot (Nat.mul_le_mul_right m h_sum_le)
  rw [h_W_split] at h_le2
  have h2_pos : 0 < 2 ^ (K - 33) := pow_pos (by decide) _
  have h_phi_le : φ m ≤ m := Nat.totient_le m
  have h_le3 : 8589934592 * (m - φ m) ≤ m := by
    have : 2 ^ (K - 33) * (8589934592 * (m - φ m)) ≤ 2 ^ (K - 33) * m := by linarith
    exact Nat.le_of_mul_le_mul_left this h2_pos
  omega

lemma fermat_sqfree_totient_bound {m : ℕ} (hm_pos : 0 < m) (h2m : ¬ 2 ∣ m)
    (hm_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ m)
    (hm_fermat : ∀ q, Nat.Prime q → q ∣ m → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2) :
    8589934591 * m ≤ 17179869180 * φ m ∧ m < 2 * φ m := by
  have hm_smooth : ∀ q, Nat.Prime q → q ∣ m → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3 :=
    fun q hq hqm r hr hrq1 => Or.inl (hm_fermat q hq hqm r hr hrq1)
  have h_prime_of_min : ∀ P k : ℕ, 1 < P → P ∣ k →
      (∀ q, Nat.Prime q → q ∣ k → P ≤ q) → Nat.Prime P := by
    intro P k hP1 hPk hge
    have hq : Nat.Prime P.minFac := Nat.minFac_prime (by omega)
    have hqP : P.minFac ∣ P := Nat.minFac_dvd P
    have hq_le : P.minFac ≤ P := Nat.le_of_dvd (by omega) hqP
    have hP_le : P ≤ P.minFac := hge P.minFac hq (dvd_trans hqP hPk)
    have h_eq : P.minFac = P := by omega
    exact h_eq ▸ hq
  have h_gt257 : ∀ k : ℕ, k ∣ m → 0 < k → (∀ q, Nat.Prime q → ¬ q * q ∣ k) →
      (∀ q, Nat.Prime q → q ∣ k → 257 < q) →
      (∀ q, Nat.Prime q → q ∣ k → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) →
      8589934591 * k ≤ 8590065664 * φ k := by
    intro k hkm hk_pos hk_sqfree hk_gt257 hk_sm
    have hk_ge65537 : ∀ q, Nat.Prime q → q ∣ k → 65537 ≤ q := fun q hq hqk =>
      (fermat_prime_gaps hq (fun h => h2m (h ▸ dvd_trans hqk hkm))
        (hm_fermat q hq (dvd_trans hqk hkm))).2.2.2.2 (hk_gt257 q hq hqk)
    by_cases h65537k : 65537 ∣ k
    · have hp65537 : Nat.Prime 65537 := h_prime_of_min 65537 k (by decide) h65537k hk_ge65537
      have h65537 := pierpont_sqfree_prime_step (P := 65537) (A := 8589934591) (B := 8589934592) hp65537
        (fun m' hm'k hm' hsq hgt _ => fermat_sqfree_gt_65537_totient_bound hm' hsq hgt
          (fun q hq hqm' => hm_fermat q hq (dvd_trans hqm' (dvd_trans hm'k hkm))))
        hk_pos hk_sqfree hk_ge65537 hk_sm
      omega
    · have hk_gt65537 : ∀ q, Nat.Prime q → q ∣ k → 65537 < q := by
        intro q hq hqk
        have hge := hk_ge65537 q hq hqk
        have hne : q ≠ 65537 := fun h => h65537k (h ▸ hqk)
        omega
      have h_b := fermat_sqfree_gt_65537_totient_bound hk_pos hk_sqfree hk_gt65537
        (fun q hq hqk => hm_fermat q hq (dvd_trans hqk hkm))
      omega
  have h_gt17 : ∀ k : ℕ, k ∣ m → 0 < k → (∀ q, Nat.Prime q → ¬ q * q ∣ k) →
      (∀ q, Nat.Prime q → q ∣ k → 17 < q) →
      (∀ q, Nat.Prime q → q ∣ k → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) →
      8589934591 * k ≤ 8623620608 * φ k := by
    intro k hkm hk_pos hk_sqfree hk_gt17 hk_sm
    have hk_ge257 : ∀ q, Nat.Prime q → q ∣ k → 257 ≤ q := fun q hq hqk =>
      (fermat_prime_gaps hq (fun h => h2m (h ▸ dvd_trans hqk hkm))
        (hm_fermat q hq (dvd_trans hqk hkm))).2.2.2.1 (hk_gt17 q hq hqk)
    by_cases h257k : 257 ∣ k
    · have hp257 : Nat.Prime 257 := h_prime_of_min 257 k (by decide) h257k hk_ge257
      have h257 := pierpont_sqfree_prime_step (P := 257) (A := 8589934591) (B := 8590065664) hp257
        (fun m' hm'k hm' hsq hgt hsm => h_gt257 m' (dvd_trans hm'k hkm) hm' hsq hgt hsm)
        hk_pos hk_sqfree hk_ge257 hk_sm
      omega
    · have hk_gt257 : ∀ q, Nat.Prime q → q ∣ k → 257 < q := by
        intro q hq hqk
        have hge := hk_ge257 q hq hqk
        have hne : q ≠ 257 := fun h => h257k (h ▸ hqk)
        omega
      have h_b := h_gt257 k hkm hk_pos hk_sqfree hk_gt257 hk_sm
      omega
  have h_gt5 : ∀ k : ℕ, k ∣ m → 0 < k → (∀ q, Nat.Prime q → ¬ q * q ∣ k) →
      (∀ q, Nat.Prime q → q ∣ k → 5 < q) →
      (∀ q, Nat.Prime q → q ∣ k → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) →
      8589934591 * k ≤ 9162596896 * φ k := by
    intro k hkm hk_pos hk_sqfree hk_gt5 hk_sm
    have hk_ge17 : ∀ q, Nat.Prime q → q ∣ k → 17 ≤ q := fun q hq hqk =>
      (fermat_prime_gaps hq (fun h => h2m (h ▸ dvd_trans hqk hkm))
        (hm_fermat q hq (dvd_trans hqk hkm))).2.2.1 (hk_gt5 q hq hqk)
    have h17 := pierpont_sqfree_prime_step (P := 17) (A := 8589934591) (B := 8623620608) (by decide)
      (fun m' hm'k hm' hsq hgt hsm => h_gt17 m' (dvd_trans hm'k hkm) hm' hsq hgt hsm)
      hk_pos hk_sqfree hk_ge17 hk_sm
    omega
  have h_gt3 : ∀ k : ℕ, k ∣ m → 0 < k → (∀ q, Nat.Prime q → ¬ q * q ∣ k) →
      (∀ q, Nat.Prime q → q ∣ k → 3 < q) →
      (∀ q, Nat.Prime q → q ∣ k → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3) →
      8589934591 * k ≤ 11453246120 * φ k := by
    intro k hkm hk_pos hk_sqfree hk_gt3 hk_sm
    have hk_ge5 : ∀ q, Nat.Prime q → q ∣ k → 5 ≤ q := fun q hq hqk =>
      (fermat_prime_gaps hq (fun h => h2m (h ▸ dvd_trans hqk hkm))
        (hm_fermat q hq (dvd_trans hqk hkm))).2.1 (hk_gt3 q hq hqk)
    have h5 := pierpont_sqfree_prime_step (P := 5) (A := 8589934591) (B := 9162596896) (by decide)
      (fun m' hm'k hm' hsq hgt hsm => h_gt5 m' (dvd_trans hm'k hkm) hm' hsq hgt hsm)
      hk_pos hk_sqfree hk_ge5 hk_sm
    omega
  have hm_ge3 : ∀ q, Nat.Prime q → q ∣ m → 3 ≤ q := fun q hq hqm =>
    (fermat_prime_gaps hq (fun h => h2m (h ▸ hqm)) (hm_fermat q hq hqm)).1
  have h3 := pierpont_sqfree_prime_step (P := 3) (A := 8589934591) (B := 11453246120) (by decide)
    (fun m' hm'm hm' hsq hgt hsm => h_gt3 m' hm'm hm' hsq hgt hsm)
    hm_pos hm_sqfree hm_ge3 hm_smooth
  exact ⟨by clear h2m; omega, by clear h2m; omega⟩

/-- Unconditional `< 2` Totient Ratio Theorem for Odd Integers with Power-of-2 Totients:
Because `F₅ = 2 ^ 32 + 1 = 641 * 6700417` is composite, every odd positive integer `m` whose totient
`φ m` has only prime factor `2` (`∀ r, Prime r → r ∣ φ m → r = 2`) satisfies
`8589934591 * m ≤ 17179869180 * φ m` and `m < 2 * φ m` unconditionally across all of `ℕ`
(even if infinitely many Fermat primes `> 65537` existed). -/
theorem odd_power_of_two_totient_bound {m : ℕ} (hm_pos : 0 < m) (h2m : ¬ 2 ∣ m)
    (h_tot_two : ∀ r, Nat.Prime r → r ∣ φ m → r = 2) :
    8589934591 * m ≤ 17179869180 * φ m ∧ m < 2 * φ m := by
  have hm_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ m := by
    intro q hq hqq
    have hq_dvd_qq : q ∣ φ (q * q) := by
      rw [Nat.totient_mul_of_prime_of_dvd hq dvd_rfl]
      exact dvd_mul_right q (φ q)
    have hqq_tot : φ (q * q) ∣ φ m := Nat.totient_dvd_of_dvd hqq
    have hq2 : q = 2 := h_tot_two q hq (dvd_trans hq_dvd_qq hqq_tot)
    exact h2m (hq2 ▸ dvd_trans (dvd_mul_left q q) hqq)
  have hm_fermat : ∀ q, Nat.Prime q → q ∣ m → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 := by
    intro q hq hqm r hr hrq1
    have hq1_dvd : q - 1 ∣ φ m := by
      rw [← Nat.totient_prime hq]
      exact Nat.totient_dvd_of_dvd hqm
    exact h_tot_two r hr (dvd_trans hrq1 hq1_dvd)
  exact fermat_sqfree_totient_bound hm_pos h2m hm_sqfree hm_fermat

/-- Complete Unconditional Classification of ALL Power-of-2 Totient Solutions Across All of `ℕ`:
For any `n : ℕ`, `φ n = φ (n + 1)` with `φ n` a power of `2`
(`∀ r, Prime r → r ∣ φ n → r = 2`) holds if and only if
`n ∈ {1, 3, 15, 255, 65535, 4294967295}`. -/
theorem erdos_1003_power_of_two_totient_iff {n : ℕ} :
    (φ n = φ (n + 1) ∧ ∀ r, Nat.Prime r → r ∣ φ n → r = 2) ↔
    (n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295) := by
  constructor
  · rintro ⟨hsol, h_two⟩
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact False.elim (absurd hsol (by decide))
      · exact hpos
    by_cases h2n : 2 ∣ n
    · have h2n1 : ¬ 2 ∣ n + 1 := by omega
      have h_two_n1 : ∀ r, Nat.Prime r → r ∣ φ (n + 1) → r = 2 := by
        rw [← hsol]; exact h_two
      have h_lt := (odd_power_of_two_totient_bound (by omega) h2n1 h_two_n1).2
      have h_le := (erdos_1003_two_mul_totient_le_succ hsol).2
      have h_not_f : ¬ (n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 255 ∨ n = 65535 ∨ n = 4294967295) := by
        rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact absurd h2n (by decide)
      have h_le_n := ((erdos_1003_two_mul_totient_eq_succ_classification hsol).2 h_not_f).2
      omega
    · have h_lt := (odd_power_of_two_totient_bound hn_pos h2n h_two).2
      have h_le := (erdos_1003_two_mul_totient_le_succ hsol).1
      have h_eq : 2 * φ n = n + 1 := by omega
      exact (erdos_1003_two_mul_totient_eq_succ_classification hsol).1 h_eq
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨rfl, fun r hr h => False.elim (hr.not_dvd_one h)⟩
    · refine ⟨rfl, fun r hr h => ?_⟩
      exact (Nat.prime_two.eq_one_or_self_of_dvd r h).resolve_left hr.ne_one
    · refine ⟨rfl, fun r hr h => ?_⟩
      have h23 : r ∣ 2 ^ 3 := h
      exact (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h23)).resolve_left hr.ne_one
    · have hsol255 : φ 255 = φ (255 + 1) :=
        ((erdos_1003_succ_prime_pow_iff (n := 255) (p := 2) (a := 8) (by decide) (by decide)).mpr
          ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩).1
      refine ⟨hsol255, fun r hr h => ?_⟩
      rw [hsol255, show 255 + 1 = 2 ^ 8 from rfl, Nat.totient_prime_pow Nat.prime_two (by decide)] at h
      have h27 : r ∣ 2 ^ 7 := by simpa using h
      exact (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h27)).resolve_left hr.ne_one
    · have hsol65535 : φ 65535 = φ (65535 + 1) :=
        ((erdos_1003_succ_prime_pow_iff (n := 65535) (p := 2) (a := 16) (by decide) (by decide)).mpr
          ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩).1
      refine ⟨hsol65535, fun r hr h => ?_⟩
      rw [hsol65535, show 65535 + 1 = 2 ^ 16 from rfl, Nat.totient_prime_pow Nat.prime_two (by decide)] at h
      have h215 : r ∣ 2 ^ 15 := by simpa using h
      exact (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h215)).resolve_left hr.ne_one
    · have hsolF : φ 4294967295 = φ (4294967295 + 1) :=
        ((erdos_1003_succ_prime_pow_iff (n := 4294967295) (p := 2) (a := 32) (by decide) (by decide)).mpr
          ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩).1
      refine ⟨hsolF, fun r hr h => ?_⟩
      rw [hsolF, show 4294967295 + 1 = 2 ^ 32 from rfl, Nat.totient_prime_pow Nat.prime_two (by decide)] at h
      have h231 : r ∣ 2 ^ 31 := by simpa using h
      exact (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h231)).resolve_left hr.ne_one

/-- Unconditional Obstruction for `2 ^ a * p` with Any Fermat Prime `p` Across All of `ℕ`:
For ANY `a ≥ 1` and ANY odd prime `p` whose `p - 1` has only prime factor `2`
(including `p ∈ {3, 5, 17, 257, 65537}` and any hypothetical larger Fermat prime),
`2 ^ a * p` is NEVER `n` or `n + 1` in any solution `φ n = φ (n + 1)`. -/
theorem erdos_1003_two_pow_mul_fermat_prime_obstruction {n a p : ℕ}
    (ha : 1 ≤ a) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (h_fermat : ∀ r, Nat.Prime r → r ∣ p - 1 → r = 2)
    (hsol : φ n = φ (n + 1)) :
    n ≠ 2 ^ a * p ∧ n + 1 ≠ 2 ^ a * p := by
  have h_obs : ∀ m₀, (m₀ = n ∨ m₀ = n + 1) → m₀ = 2 ^ a * p → False := by
    intro m₀ hm₀_or hm₀
    have htot_m₀ : 2 * φ m₀ = 2 ^ a * (p - 1) := by
      have htot_eq := (two_pow_mul_odd_prime_totient ha hp hp2).1
      have hsub : 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * p := by
        calc 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * (p - 1 + 1) := by ring
          _ = 2 ^ a * p := by rw [Nat.sub_add_cancel hp.pos]
      rw [hm₀]
      omega
    have hphi_n : φ m₀ = φ n := by
      rcases hm₀_or with rfl | rfl <;> [rfl; exact hsol.symm]
    have h_two : ∀ r, Nat.Prime r → r ∣ φ n → r = 2 := by
      intro r hr hrdvd
      have hr_2phi : r ∣ 2 * φ m₀ := dvd_trans hrdvd ⟨2, by rw [hphi_n]; ring⟩
      rw [htot_m₀] at hr_2phi
      rcases hr.dvd_mul.mp hr_2phi with hr2a | hrp1
      · exact (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr2a)).resolve_left hr.ne_one
      · exact h_fermat r hr hrp1
    have h2m₀ : 2 ∣ m₀ := by
      have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
      exact ⟨2 ^ (a - 1) * p, by rw [hm₀, h2a]; ring⟩
    have hpm₀ : p ∣ m₀ := ⟨2 ^ a, by rw [hm₀]; ring⟩
    have h_not_pow2 : ∀ k, m₀ ≠ 2 ^ k := by
      intro k hk
      have hp_dvd : p ∣ 2 ^ k := hk ▸ hpm₀
      exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hp_dvd)).resolve_left hp.ne_one)
    rcases erdos_1003_power_of_two_totient_iff.mp ⟨hsol, h_two⟩ with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hm₀_or with rfl | rfl
      · exact absurd h2m₀ (by decide)
      · exact h_not_pow2 1 rfl
    · rcases hm₀_or with rfl | rfl
      · exact absurd h2m₀ (by decide)
      · exact h_not_pow2 2 rfl
    · rcases hm₀_or with rfl | rfl
      · exact absurd h2m₀ (by decide)
      · exact h_not_pow2 4 rfl
    · rcases hm₀_or with rfl | rfl
      · exact absurd h2m₀ (by decide)
      · exact h_not_pow2 8 rfl
    · rcases hm₀_or with rfl | rfl
      · exact absurd h2m₀ (by decide)
      · exact h_not_pow2 16 rfl
    · rcases hm₀_or with rfl | rfl
      · exact absurd h2m₀ (by decide)
      · exact h_not_pow2 32 rfl
  exact ⟨fun h => h_obs n (Or.inl rfl) h, fun h => h_obs (n + 1) (Or.inr rfl) h⟩

/-- Complete Unconditional Synthesis for `2 ^ a * p ^ b` in Pierpont-Totient Solutions with `¬ 9 ∣ φ n`:
In any solution `φ n = φ (n + 1)` where every prime factor of `φ n` is `2` or `3`, `¬ 9 ∣ φ n`,
and `{m₀, m₁} = {n, n + 1}` with `m₀ = 2 ^ a * p ^ b` (`1 ≤ a`, `1 ≤ b`, `Prime p`, `p ≠ 2`):
1. `b = 1` and `3 ∣ p - 1` (since Fermat primes `¬ 3 ∣ p - 1` are unconditionally ruled out by
   `erdos_1003_two_pow_mul_fermat_prime_obstruction`);
2. `¬ 9 ∣ m₁` and `m₁` is completely squarefree (`∀ q, Prime q → ¬ q * q ∣ m₁`);
3. `15 ∣ m₁`, `¬ 91 ∣ m₁`, and `105 ∣ m₁ ∨ 195 ∣ m₁ ∨ 255 ∣ m₁`;
4. `(7 ∣ m₁ ↔ n = 104)` and `(p < 97 ↔ n = 104)`;
5. Every prime factor `q ∣ m₁` with `3 ∣ q - 1` satisfies
   `(q - 1) * m₁ < 2 * q * φ m₁`, `(2 ^ a + 1) * q ≤ m₁`, and `q < p`. -/
theorem erdos_1003_two_pow_mul_pierpont_not_nine_dvd_complete {n m₀ m₁ a b p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hsol : φ n = φ (n + 1))
    (h_tot_smooth : ∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3)
    (h_no9 : ¬ 9 ∣ φ n)
    (h_pair : (m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n))
    (hm₀ : m₀ = 2 ^ a * p ^ b) :
    b = 1 ∧ 3 ∣ p - 1 ∧ ¬ 9 ∣ m₁ ∧ (∀ q, Nat.Prime q → ¬ q * q ∣ m₁) ∧
    15 ∣ m₁ ∧ ¬ 91 ∣ m₁ ∧ (105 ∣ m₁ ∨ 195 ∣ m₁ ∨ 255 ∣ m₁) ∧
    (7 ∣ m₁ ↔ n = 104) ∧ (p < 97 ↔ n = 104) ∧
    (∀ q, Nat.Prime q → q ∣ m₁ → 3 ∣ q - 1 →
      (q - 1) * m₁ < 2 * q * φ m₁ ∧ (2 ^ a + 1) * q ≤ m₁ ∧ q < p) := by
  rcases erdos_1003_pierpont_totient_not_nine_dvd_structure ha hb hp hp2 hsol h_tot_smooth
    h_no9 h_pair hm₀ with ⟨hb1, hm₁_gt, h15m₁, h91, h_div, h7_imp⟩
  subst hb1
  have hm₀_1 : m₀ = 2 ^ a * p := by simpa using hm₀
  have hphi_n : φ m₀ = φ n := by
    rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact hsol.symm]
  have hphi_m₁ : φ m₁ = φ n := by
    rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hsol.symm; rfl]
  have hp_dvd_m₀ : p ∣ m₀ := ⟨2 ^ a, by rw [hm₀_1]; ring⟩
  have hp1_dvd_phi : p - 1 ∣ φ n := by
    rw [← hphi_n, ← Nat.totient_prime hp]
    exact Nat.totient_dvd_of_dvd hp_dvd_m₀
  have hp_smooth : ∀ r, Nat.Prime r → r ∣ p - 1 → r = 2 ∨ r = 3 :=
    fun r hr hrdvd => h_tot_smooth r hr (dvd_trans hrdvd hp1_dvd_phi)
  have h3_p1 : 3 ∣ p - 1 := by
    by_contra h3_not
    have h_fermat : ∀ r, Nat.Prime r → r ∣ p - 1 → r = 2 := by
      intro r hr hrdvd
      rcases hp_smooth r hr hrdvd with rfl | rfl
      · rfl
      · exact False.elim (h3_not hrdvd)
    have h_obs := erdos_1003_two_pow_mul_fermat_prime_obstruction ha hp hp2 h_fermat hsol
    rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h_obs.1 hm₀_1
    · exact h_obs.2 hm₀_1
  have h_no9_p1 : ¬ 9 ∣ p - 1 := fun h9 => h_no9 (dvd_trans h9 hp1_dvd_phi)
  have h2m₀ : 2 ∣ m₀ := by
    have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
    exact ⟨2 ^ (a - 1) * p, by rw [hm₀_1, h2a]; ring⟩
  have h2m₁ : ¬ 2 ∣ m₁ := by rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h9m₁ : ¬ 9 ∣ m₁ := by
    intro h9
    rcases exists_pow_three_mul_not_dvd m₁ (by omega) with ⟨c, k, hm₁_eq, hk_pos, hk3⟩
    have hc_ge2 : 2 ≤ c := by
      by_contra hlt2
      have hc_le1 : c ≤ 1 := by omega
      interval_cases c
      · rw [pow_zero, one_mul] at hm₁_eq
        exact hk3 (dvd_trans (by decide : 3 ∣ 9) (hm₁_eq ▸ h9))
      · rw [pow_one] at hm₁_eq
        rcases h9 with ⟨d, hd⟩
        have h3k : 3 ∣ k := ⟨d, by omega⟩
        exact hk3 h3k
    have hc_pos : 1 ≤ c := by omega
    have hk2 : ¬ 2 ∣ k := fun h2k => h2m₁ (hm₁_eq ▸ dvd_mul_of_dvd_right h2k (3 ^ c))
    have hcop3k : Nat.Coprime (3 ^ c) k :=
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hk3).pow_left c
    have htot_3c : φ (3 ^ c) = 3 ^ (c - 1) * 2 :=
      Nat.totient_prime_pow (by decide : Nat.Prime 3) hc_pos
    have htot_m₁ : φ m₁ = 3 ^ (c - 1) * (2 * φ k) := by
      rw [hm₁_eq, Nat.totient_mul hcop3k, htot_3c]; ring
    have hcop_3_k : Nat.Coprime 3 k := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hk3
    have htot_3k : φ (3 * k) = 2 * φ k := by
      rw [Nat.totient_mul hcop_3_k, show φ 3 = 2 from rfl]
    have h3_dvd_pow : 3 ∣ 3 ^ (c - 1) := dvd_pow_self 3 (by omega)
    have h_two_3k : ∀ r, Nat.Prime r → r ∣ φ (3 * k) → r = 2 := by
      intro r hr hrdvd
      have hr_m₁ : r ∣ φ n := by
        rw [← hphi_m₁, htot_m₁, ← htot_3k]
        exact dvd_mul_of_dvd_right hrdvd (3 ^ (c - 1))
      rcases h_tot_smooth r hr hr_m₁ with rfl | rfl
      · rfl
      · exfalso
        have h9_m₁ : 9 ∣ φ n := by
          rw [← hphi_m₁, htot_m₁, ← htot_3k, show (9 : ℕ) = 3 * 3 from rfl]
          exact mul_dvd_mul h3_dvd_pow hrdvd
        exact h_no9 h9_m₁
    have h2_3k : ¬ 2 ∣ 3 * k := fun h2 => by
      rcases Nat.prime_two.dvd_mul.mp h2 with h23 | h2k
      · exact absurd h23 (by decide)
      · exact hk2 h2k
    have h_lt := (odd_power_of_two_totient_bound (by omega) h2_3k h_two_3k).2
    rw [htot_3k] at h_lt
    have h3c_split : 3 ^ c * k = 3 ^ (c - 1) * (3 * k) := by
      have : 3 ^ c = 3 ^ (c - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel hc_pos]
      rw [this]; ring
    have h_mul : 3 ^ (c - 1) * (3 * k) < 3 ^ (c - 1) * (2 * (2 * φ k)) :=
      Nat.mul_lt_mul_of_pos_left h_lt (pow_pos (by decide) _)
    linarith
  rcases erdos_1003_six_dvd_pierpont_totient_obstruction hsol h_tot_smooth with
    ⟨_, _, h_no_sq, _⟩
  have hm₁_sqfree : ∀ q, Nat.Prime q → ¬ q * q ∣ m₁ := by
    intro q hq hqq
    by_cases hq5 : 5 ≤ q
    · rcases h_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (h_no_sq q hq hq5).2 hqq
      · exact (h_no_sq q hq hq5).1 hqq
    · have hq_ge2 : 2 ≤ q := hq.two_le
      interval_cases q
      · exact h2m₁ (dvd_trans (dvd_mul_left 2 2) hqq)
      · exact h9m₁ hqq
      · exact absurd hq (by decide)
  have h7_iff : 7 ∣ m₁ ↔ n = 104 := by
    constructor
    · intro h7
      exact (h7_imp h7).1
    · rintro rfl
      rcases h_pair with ⟨h0, rfl⟩ | ⟨h0, rfl⟩
      · decide
      · exact False.elim (absurd h2m₁ (by decide))
  have hp97_iff : p < 97 ↔ n = 104 := by
    constructor
    · intro hp97
      exact ((erdos_1003_two_pow_mul_pierpont_lt_ninety_seven_not_nine_dvd_iff ha (by decide : 1 ≤ 1)
        hp hp2 hp97 h_no9_p1).mp ⟨hsol, h_tot_smooth, h_pair, hm₀⟩).1
    · rintro rfl
      have hm₀_104 : m₀ = 104 := by
        rcases h_pair with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · rfl
        · exact False.elim (absurd h2m₁ (by decide))
      have hp104 : p ∣ 2 ^ 3 * 13 := by
        rw [show 2 ^ 3 * 13 = m₀ from hm₀_104.symm]
        exact hp_dvd_m₀
      rcases hp.dvd_mul.mp hp104 with hp8 | hp13
      · exact False.elim (hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hp8)).resolve_left hp.ne_one))
      · have hp_eq13 : p = 13 := ((by decide : Nat.Prime 13).eq_one_or_self_of_dvd p hp13).resolve_left hp.ne_one
        omega
  have h_q_bound : ∀ q, Nat.Prime q → q ∣ m₁ → 3 ∣ q - 1 →
      (q - 1) * m₁ < 2 * q * φ m₁ ∧ (2 ^ a + 1) * q ≤ m₁ ∧ q < p := by
    intro q hq hqm₁ h3q1
    rcases hqm₁ with ⟨k₀, hm₁_q⟩
    have hk₀_pos : 0 < k₀ := by
      rcases Nat.eq_zero_or_pos k₀ with rfl | hpos
      · omega
      · exact hpos
    have hqk₀ : ¬ q ∣ k₀ := fun hqk => hm₁_sqfree q hq (hm₁_q ▸ mul_dvd_mul_left q hqk)
    have hcop_qk₀ : Nat.Coprime q k₀ := hq.coprime_iff_not_dvd.mpr hqk₀
    have htot_qk₀ : φ m₁ = (q - 1) * φ k₀ := by
      rw [hm₁_q, Nat.totient_mul hcop_qk₀, Nat.totient_prime hq]
    have h_two_k₀ : ∀ r, Nat.Prime r → r ∣ φ k₀ → r = 2 := by
      intro r hr hrdvd
      have hr_n : r ∣ φ n := by
        rw [← hphi_m₁, htot_qk₀]
        exact dvd_mul_of_dvd_right hrdvd (q - 1)
      rcases h_tot_smooth r hr hr_n with rfl | rfl
      · rfl
      · exfalso
        have h9_n : 9 ∣ φ n := by
          rw [← hphi_m₁, htot_qk₀, show (9 : ℕ) = 3 * 3 from rfl]
          exact mul_dvd_mul h3q1 hrdvd
        exact h_no9 h9_n
    have h2k₀ : ¬ 2 ∣ k₀ := fun h2k => h2m₁ (hm₁_q ▸ dvd_mul_of_dvd_right h2k q)
    have h_lt_k₀ := (odd_power_of_two_totient_bound hk₀_pos h2k₀ h_two_k₀).2
    have hq_ge2 : 2 ≤ q := hq.two_le
    have hq1_pos : 0 < q - 1 := by omega
    have h_mul_q1 : (q - 1) * k₀ < (q - 1) * (2 * φ k₀) :=
      Nat.mul_lt_mul_of_pos_left h_lt_k₀ hq1_pos
    have h_q1_k₀_lt : (q - 1) * k₀ < 2 * φ m₁ := by
      have : (q - 1) * (2 * φ k₀) = 2 * ((q - 1) * φ k₀) := by ring
      rw [this, ← htot_qk₀] at h_mul_q1
      exact h_mul_q1
    have h_first : (q - 1) * m₁ < 2 * q * φ m₁ := by
      have h_mul_q : q * ((q - 1) * k₀) < q * (2 * φ m₁) :=
        Nat.mul_lt_mul_of_pos_left h_q1_k₀_lt (by omega)
      have h_lhs : q * ((q - 1) * k₀) = (q - 1) * (q * k₀) := by ring
      have h_rhs : q * (2 * φ m₁) = 2 * q * φ m₁ := by ring
      rw [h_lhs, ← hm₁_q, h_rhs] at h_mul_q
      exact h_mul_q
    have hsub_p : 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * p := by
      calc 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * (p - 1 + 1) := by ring
        _ = 2 ^ a * p := by rw [Nat.sub_add_cancel hp.pos]
    have htot_m₀ : 2 * φ m₁ = 2 ^ a * (p - 1) := by
      have htot_eq := (two_pow_mul_odd_prime_totient ha hp hp2).1
      have hphi_eq : φ m₀ = φ m₁ := hphi_n.trans hphi_m₁.symm
      rw [hm₀_1] at hphi_eq
      omega
    have hm₀_le : 2 ^ a * p ≤ m₁ + 1 := by
      rw [← hm₀_1]
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hm₁_le : m₁ ≤ 2 ^ a * p + 1 := by
      rw [← hm₀_1]
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have h_sub_q : (q - 1) * k₀ + k₀ = m₁ := by
      rw [hm₁_q]
      calc (q - 1) * k₀ + k₀ = (q - 1 + 1) * k₀ := by ring
        _ = q * k₀ := by rw [Nat.sub_add_cancel (by omega)]
    have hk₀_ge_2a : 2 ^ a ≤ k₀ := by omega
    have h2_2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have hk₀_ne_2a : k₀ ≠ 2 ^ a := fun h => h2k₀ (h ▸ h2_2a)
    have hk₀_ge_succ : 2 ^ a + 1 ≤ k₀ := by omega
    have h_second : (2 ^ a + 1) * q ≤ m₁ := by
      rw [hm₁_q, mul_comm q k₀]
      exact Nat.mul_le_mul_right q hk₀_ge_succ
    have h_third : q < p := by
      have h2a_pos : 0 < 2 ^ a := pow_pos (by decide) a
      have h_expand : (2 ^ a + 1) * q = 2 ^ a * q + q := by ring
      have h_lt_mul : 2 ^ a * q < 2 ^ a * p := by omega
      exact Nat.lt_of_mul_lt_mul_left h_lt_mul
    exact ⟨h_first, h_second, h_third⟩
  exact ⟨rfl, h3_p1, h9m₁, hm₁_sqfree, h15m₁, h91, h_div, h7_iff, hp97_iff, h_q_bound⟩

/-- Unconditional Classification of `2 ^ a * 97` and `2 ^ a * p` for `p ∈ {3, 5, 7, 13, 17, 97}`
Across All of `ℕ` (with Zero Smoothness or Prime-Count Assumptions):
For any `n, m₀, m₁, a, p : ℕ` with `1 ≤ a` and `p ∈ {3, 5, 7, 13, 17, 97}`:
`φ n = φ (n + 1)` with `{m₀, m₁} = {n, n + 1}` and `m₀ = 2 ^ a * p` holds if and only if
`(n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ p = 13) ∨
 (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ p = 97)`. -/
theorem erdos_1003_two_pow_mul_ninety_seven_iff {n m₀ m₁ a p : ℕ}
    (ha : 1 ≤ a) (hp_mem : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 97) :
    (φ n = φ (n + 1) ∧
     ((m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n)) ∧
     m₀ = 2 ^ a * p) ↔
    ((n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ p = 13) ∨
     (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ p = 97)) := by
  have hp97 : Nat.Prime 97 := by decide
  have htot195 : φ 195 = 96 := by
    rw [show (195 : ℕ) = 15 * 13 from rfl, Nat.totient_mul (by decide : Nat.Coprime 15 13),
      show φ 15 = 8 from rfl, Nat.totient_prime (by decide : Nat.Prime 13)]
  constructor
  · rintro ⟨hsol, h_pair, hm₀⟩
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ((erdos_1003_two_pow_mul_small_pierpont_iff ha (Or.inl rfl)).mp ⟨hsol, h_pair, hm₀⟩)
    · exact Or.inl ((erdos_1003_two_pow_mul_small_pierpont_iff ha (Or.inr (Or.inl rfl))).mp ⟨hsol, h_pair, hm₀⟩)
    · exact Or.inl ((erdos_1003_two_pow_mul_small_pierpont_iff ha (Or.inr (Or.inr (Or.inl rfl)))).mp ⟨hsol, h_pair, hm₀⟩)
    · exact Or.inl ((erdos_1003_two_pow_mul_small_pierpont_iff ha (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).mp ⟨hsol, h_pair, hm₀⟩)
    · exact Or.inl ((erdos_1003_two_pow_mul_small_pierpont_iff ha (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).mp ⟨hsol, h_pair, hm₀⟩)
    · have htot_m₀ : 2 * φ m₀ = 2 ^ a * 96 := by
        have htot_eq := (two_pow_mul_odd_prime_totient ha hp97 (by decide)).1
        have hsub : 2 ^ a * 96 + 2 ^ a = 2 ^ a * 97 := by ring
        rw [hm₀]
        omega
      have hphi_n : φ m₀ = φ n := by
        rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact hsol.symm]
      have hphi_m₁ : φ m₀ = φ m₁ := by
        rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hsol; exact hsol.symm]
      have h_tot_smooth : ∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3 := by
        intro r hr hrdvd
        have hr_2phi : r ∣ 2 * φ m₀ := dvd_trans hrdvd ⟨2, by rw [hphi_n]; ring⟩
        rw [htot_m₀] at hr_2phi
        rcases hr.dvd_mul.mp hr_2phi with hr2a | hr96
        · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr2a)).resolve_left hr.ne_one)
        · have hr25_3 : r ∣ 2 ^ 5 * 3 := hr96
          rcases hr.dvd_mul.mp hr25_3 with h32 | h3
          · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h32)).resolve_left hr.ne_one)
          · exact Or.inr (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd r h3).resolve_left hr.ne_one)
      have h_no9 : ¬ 9 ∣ φ n := by
        intro h9
        have h9_2phi : 9 ∣ 2 ^ a * 96 := by
          rw [← htot_m₀, hphi_n]
          exact dvd_mul_of_dvd_right h9 2
        have hcop9 : Nat.Coprime 9 (2 ^ a) := ((by decide : Nat.Coprime 9 2)).pow_right a
        have h9_96 : 9 ∣ 96 := hcop9.dvd_of_dvd_mul_left h9_2phi
        exact absurd h9_96 (by decide)
      have hm₀_pow : m₀ = 2 ^ a * 97 ^ 1 := by rw [pow_one, hm₀]
      rcases erdos_1003_two_pow_mul_pierpont_not_nine_dvd_complete ha (by decide : 1 ≤ 1)
        hp97 (by decide) hsol h_tot_smooth h_no9 h_pair hm₀_pow with
        ⟨_, _, _, hm₁_sqfree, h15m₁, _, _, h7_iff, hp97_iff, h_q_bound⟩
      have h2m₀ : 2 ∣ m₀ := by
        have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
        exact ⟨2 ^ (a - 1) * 97, by rw [hm₀, h2a]; ring⟩
      have hm₀_le : m₀ ≤ m₁ + 1 := by rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
      have hm₁_le : m₁ ≤ m₀ + 1 := by rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
      have h2m₁ : ¬ 2 ∣ m₁ := by rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
      have h2a_ge2 : 2 ≤ 2 ^ a := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
        omega
      have hm₁_gt : 2 * φ m₁ < m₁ := by
        clear hsol h_pair h2m₀ h2m₁ hm₁_sqfree h15m₁ h7_iff hp97_iff h_q_bound
        omega
      have h_exists_q : ∃ q, Nat.Prime q ∧ q ∣ m₁ ∧ 3 ∣ q - 1 := by
        by_contra h_none
        have hm₁_fermat : ∀ q, Nat.Prime q → q ∣ m₁ → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 := by
          intro q hq hqm₁ r hr hrq1
          have hq1_dvd : q - 1 ∣ φ n := by
            rw [← hphi_n, hphi_m₁, ← Nat.totient_prime hq]
            exact Nat.totient_dvd_of_dvd hqm₁
          rcases h_tot_smooth r hr (dvd_trans hrq1 hq1_dvd) with rfl | rfl
          · rfl
          · exact False.elim (h_none ⟨q, hq, hqm₁, hrq1⟩)
        have h_lt := (fermat_sqfree_totient_bound (by omega) h2m₁ hm₁_sqfree hm₁_fermat).2
        omega
      rcases h_exists_q with ⟨q, hq, hqm₁, h3q1⟩
      have hq_lt97 : q < 97 := (h_q_bound q hq hqm₁ h3q1).2.2
      have hq2 : q ≠ 2 := fun h => h2m₁ (h ▸ hqm₁)
      have hq1_dvd_phi : q - 1 ∣ φ n := by
        rw [← hphi_n, hphi_m₁, ← Nat.totient_prime hq]
        exact Nat.totient_dvd_of_dvd hqm₁
      have hq_smooth : ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3 :=
        fun r hr hrdvd => h_tot_smooth r hr (dvd_trans hrdvd hq1_dvd_phi)
      have hq_no9 : ¬ 9 ∣ q - 1 := fun h9 => h_no9 (dvd_trans h9 hq1_dvd_phi)
      rcases (pierpont_prime_lt_ninety_seven_classification hq hq2 hq_lt97 hq_smooth).2 hq_no9 with
        rfl | rfl | rfl | rfl | rfl
      · exact False.elim (absurd h3q1 (by decide))
      · exact False.elim (absurd h3q1 (by decide))
      · have hn104 : n = 104 := h7_iff.mp hqm₁
        have h97_lt : 97 < 97 := hp97_iff.mpr hn104
        omega
      · have h195m₁ : 195 ∣ m₁ :=
          ((by decide : Nat.Coprime 15 13).mul_dvd_of_dvd_of_dvd h15m₁ hqm₁)
        rcases h195m₁ with ⟨d, hm₁_195⟩
        have hle_tot195 : φ m₁ ≤ 96 * d := by
          rw [hm₁_195, ← htot195]
          exact totient_mul_le 195 d
        clear hsol hphi_n h_tot_smooth h_no9 hm₀_pow hm₁_sqfree h15m₁ h7_iff hp97_iff h_q_bound
          h2m₀ h2m₁ hq hqm₁ h3q1 hq_lt97 hq2 hq1_dvd_phi hq_smooth hq_no9 htot195 hp97
        have ha1 : a = 1 := by
          by_contra hne1
          have ha2 : 2 ≤ a := by omega
          have h4 : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha2
          clear h_pair
          omega
        subst ha1
        have hm₀_eq194 : m₀ = 194 := by clear h_pair; omega
        have hm₁_eq195 : m₁ = 195 := by clear h_pair; omega
        have hn_eq194 : n = 194 := by
          rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
        exact Or.inr ⟨hn_eq194, hm₀_eq194, hm₁_eq195, rfl, rfl⟩
      · exact False.elim (absurd h3q1 (by decide))
  · rintro (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩)
    · exact (erdos_1003_two_pow_mul_small_pierpont_iff (by decide : 1 ≤ 3)
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have htot194 : φ 194 = 96 := by
        rw [show (194 : ℕ) = 2 * 97 from rfl, Nat.totient_mul (by decide : Nat.Coprime 2 97),
          Nat.totient_prime Nat.prime_two, Nat.totient_prime hp97]
      exact ⟨htot194.trans htot195.symm, Or.inl ⟨rfl, rfl⟩, rfl⟩

lemma pierpont_prime_lt_193_not_nine_dvd_classification {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2)
    (hq193 : q < 193) (h_smooth : ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3)
    (h_no9 : ¬ 9 ∣ q - 1) :
    q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 17 ∨ q = 97 := by
  by_cases hlt97 : q < 97
  · rcases (pierpont_prime_lt_ninety_seven_classification hq hq2 hlt97 h_smooth).2 h_no9 with
      rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · by_cases hq97 : q = 97
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq97))))
    · exfalso
      have hgt73 : 73 < q := by omega
      rcases pierpont_prime_gt_seventy_three_structure hq hgt73 h_smooth with
        ⟨u, v, hq1, hu1, _, _, hu11 | hv5 | h | h | h | h | h | h | h | h | h | h | h | h | h⟩
      · have h2 : 2 ^ 11 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu11
        have h3 : 1 ≤ 3 ^ v := pow_pos (by decide : 0 < 3) v
        have hmul := Nat.mul_le_mul h2 h3
        omega
      · have h2 : 2 ^ 1 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu1
        have h3 : 3 ^ 5 ≤ 3 ^ v := Nat.pow_le_pow_right (by decide) hv5
        have hmul := Nat.mul_le_mul h2 h3
        omega
      all_goals {
        injection h with h1 h2; subst h1 h2
        omega
      }

/-- Complete Unconditional `< 193` Classification for `2 ^ a * p ^ b` in Pierpont-Totient Solutions
with `¬ 9 ∣ p - 1`:
For any `n, m₀, m₁, a, b, p : ℕ` with `1 ≤ a`, `1 ≤ b`, `Prime p`, `p ≠ 2`, `p < 193`, and `¬ 9 ∣ p - 1`:
In any solution `φ n = φ (n + 1)` where every prime factor of `φ n` is `2` or `3` and
`{m₀, m₁} = {n, n + 1}` with `m₀ = 2 ^ a * p ^ b`, we have
`(n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ b = 1 ∧ p = 13) ∨
 (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ b = 1 ∧ p = 97)`. -/
theorem erdos_1003_two_pow_mul_pierpont_lt_193_not_nine_dvd_iff {n m₀ m₁ a b p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp193 : p < 193)
    (h_no9 : ¬ 9 ∣ p - 1) :
    (φ n = φ (n + 1) ∧
     (∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3) ∧
     ((m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n)) ∧
     m₀ = 2 ^ a * p ^ b) ↔
    ((n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ b = 1 ∧ p = 13) ∨
     (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ b = 1 ∧ p = 97)) := by
  constructor
  · rintro ⟨hsol, h_tot_smooth, h_pair, hm₀⟩
    by_cases hp3 : p = 3
    · subst hp3
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases (erdos_1003_two_three_smooth_iff (n := m₀) (a := a) (b := b)).1.mp ⟨hm₀, hsol⟩ with
          ⟨_, _, hb0⟩ | ⟨_, ha0, _⟩ <;> omega
      · rcases (erdos_1003_two_three_smooth_iff (n := m₁) (a := a) (b := b)).2.mp ⟨hm₀, hsol⟩ with
          ⟨hb0, _⟩
        omega
    · have hphi_n : φ m₀ = φ n := by
        rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact hsol.symm]
      have hpb_dvd : p ^ b ∣ m₀ := ⟨2 ^ a, by rw [hm₀]; ring⟩
      have htot_pb_dvd : φ (p ^ b) ∣ φ n := by
        rw [← hphi_n]
        exact Nat.totient_dvd_of_dvd hpb_dvd
      rw [Nat.totient_prime_pow hp hb] at htot_pb_dvd
      have hb1 : b = 1 := by
        by_contra hne1
        have hp_dvd_pow : p ∣ p ^ (b - 1) := dvd_pow_self p (by omega)
        have hp_dvd_phi : p ∣ φ n :=
          dvd_trans hp_dvd_pow (dvd_trans (dvd_mul_right _ (p - 1)) htot_pb_dvd)
        rcases h_tot_smooth p hp hp_dvd_phi with h2 | h3
        · exact hp2 h2
        · exact hp3 h3
      subst hb1
      rw [pow_one] at hm₀
      have hp1_dvd_phi : p - 1 ∣ φ n := by simpa using htot_pb_dvd
      have hp_smooth : ∀ r, Nat.Prime r → r ∣ p - 1 → r = 2 ∨ r = 3 :=
        fun r hr hrdvd => h_tot_smooth r hr (dvd_trans hrdvd hp1_dvd_phi)
      have hp_mem := pierpont_prime_lt_193_not_nine_dvd_classification hp hp2 hp193 hp_smooth h_no9
      rcases (erdos_1003_two_pow_mul_ninety_seven_iff ha hp_mem).mp ⟨hsol, h_pair, hm₀⟩ with
        ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · exact (erdos_1003_two_pow_mul_pierpont_lt_ninety_seven_not_nine_dvd_iff
        (by decide : 1 ≤ 3) (by decide : 1 ≤ 1) (by decide : Nat.Prime 13)
        (by decide) (by decide) (by decide)).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hsol194 := ((erdos_1003_two_pow_mul_ninety_seven_iff (n := 194) (m₀ := 194) (m₁ := 195)
        (a := 1) (p := 97) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).mpr
        (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)).1
      have htot194 : φ 194 = 96 := by
        rw [show (194 : ℕ) = 2 * 97 from rfl, Nat.totient_mul (by decide : Nat.Coprime 2 97),
          Nat.totient_prime Nat.prime_two, Nat.totient_prime (by decide : Nat.Prime 97)]
      refine ⟨hsol194, ?_, Or.inl ⟨rfl, rfl⟩, rfl⟩
      intro r hr hrdvd
      rw [htot194] at hrdvd
      have hr96 : r ∣ 2 ^ 5 * 3 := hrdvd
      rcases hr.dvd_mul.mp hr96 with h32 | h3
      · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h32)).resolve_left hr.ne_one)
      · exact Or.inr (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd r h3).resolve_left hr.ne_one)

/-- Complete Unconditional Characterization of `7 ∣ m₁ ∨ 13 ∣ m₁` Opposite `2 ^ a * p ^ b`
in Pierpont-Totient Solutions with `¬ 9 ∣ φ n` (for Arbitrary Prime `p` with Zero Upper Bound):
For any `n, m₀, m₁, a, b, p : ℕ` with `1 ≤ a`, `1 ≤ b`, `Prime p`, `p ≠ 2`:
In any solution `φ n = φ (n + 1)` where every prime factor of `φ n` is `2` or `3`, `¬ 9 ∣ φ n`,
`{m₀, m₁} = {n, n + 1}`, `m₀ = 2 ^ a * p ^ b`, and `7 ∣ m₁ ∨ 13 ∣ m₁`, we have
`(n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ b = 1 ∧ p = 13) ∨
 (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ b = 1 ∧ p = 97)`. -/
theorem erdos_1003_pierpont_totient_not_nine_dvd_13_iff {n m₀ m₁ a b p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (φ n = φ (n + 1) ∧
     (∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3) ∧
     ¬ 9 ∣ φ n ∧
     ((m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n)) ∧
     m₀ = 2 ^ a * p ^ b ∧
     (7 ∣ m₁ ∨ 13 ∣ m₁)) ↔
    ((n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ b = 1 ∧ p = 13) ∨
     (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ b = 1 ∧ p = 97)) := by
  constructor
  · rintro ⟨hsol, h_tot_smooth, h_no9, h_pair, hm₀, h7_or_13⟩
    rcases erdos_1003_pierpont_totient_not_nine_dvd_structure ha hb hp hp2 hsol h_tot_smooth
      h_no9 h_pair hm₀ with ⟨hb1, _, h15m₁, _, _, h7_imp⟩
    rcases h7_or_13 with h7m₁ | h13m₁
    · exact Or.inl (h7_imp h7m₁)
    · subst hb1
      have hm₀_1 : m₀ = 2 ^ a * p := by simpa using hm₀
      have hphi_n : φ m₀ = φ n := by
        rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact hsol.symm]
      have hphi_m₁ : φ m₀ = φ m₁ := by
        rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hsol; exact hsol.symm]
      have hp_dvd_m₀ : p ∣ m₀ := ⟨2 ^ a, by rw [hm₀_1]; ring⟩
      have hp1_dvd_phi : p - 1 ∣ φ n := by
        rw [← hphi_n, ← Nat.totient_prime hp]
        exact Nat.totient_dvd_of_dvd hp_dvd_m₀
      have h_no9_p1 : ¬ 9 ∣ p - 1 := fun h9 => h_no9 (dvd_trans h9 hp1_dvd_phi)
      have h195m₁ : 195 ∣ m₁ :=
        ((by decide : Nat.Coprime 15 13).mul_dvd_of_dvd_of_dvd h15m₁ h13m₁)
      rcases h195m₁ with ⟨d, hm₁_195⟩
      have htot195 : φ 195 = 96 := by
        rw [show (195 : ℕ) = 15 * 13 from rfl, Nat.totient_mul (by decide : Nat.Coprime 15 13),
          show φ 15 = 8 from rfl, Nat.totient_prime (by decide : Nat.Prime 13)]
      have hle_tot195 : φ m₁ ≤ 96 * d := by
        rw [hm₁_195, ← htot195]
        exact totient_mul_le 195 d
      have hsub_p : 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * p := by
        calc 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * (p - 1 + 1) := by ring
          _ = 2 ^ a * p := by rw [Nat.sub_add_cancel hp.pos]
      have htot_m₀ : 2 * φ m₁ = 2 ^ a * (p - 1) := by
        have htot_eq := (two_pow_mul_odd_prime_totient ha hp hp2).1
        rw [hm₀_1] at hphi_m₁
        omega
      have hm₁_le : m₁ ≤ 2 ^ a * p + 1 := by
        rw [← hm₀_1]
        rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
      have h2a_ge2 : 2 ≤ 2 ^ a := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
        omega
      have hp193 : p < 193 := by
        by_contra hge193
        have hp_ge193 : 193 ≤ p := by omega
        have hmul_193 : 2 ^ a * 193 ≤ 2 ^ a * p := Nat.mul_le_mul_left (2 ^ a) hp_ge193
        clear hsol h_tot_smooth h_no9 h_pair hm₀ h7_imp h15m₁ h13m₁ hm₀_1 hphi_n hphi_m₁
          hp_dvd_m₀ hp1_dvd_phi h_no9_p1 htot195 hp hp2
        omega
      exact (erdos_1003_two_pow_mul_pierpont_lt_193_not_nine_dvd_iff ha (by decide : 1 ≤ 1)
        hp hp2 hp193 h_no9_p1).mp ⟨hsol, h_tot_smooth, h_pair, hm₀⟩
  · rintro (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · rcases (erdos_1003_two_pow_mul_pierpont_lt_193_not_nine_dvd_iff
        (by decide : 1 ≤ 3) (by decide : 1 ≤ 1) (by decide : Nat.Prime 13)
        (by decide) (by decide) (by decide)).mpr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) with
        ⟨hsol, h_sm, h_pair, hm₀⟩
      exact ⟨hsol, h_sm, by decide, h_pair, hm₀, Or.inl (by decide)⟩
    · rcases (erdos_1003_two_pow_mul_pierpont_lt_193_not_nine_dvd_iff
        (by decide : 1 ≤ 1) (by decide : 1 ≤ 1) (by decide : Nat.Prime 97)
        (by decide) (by decide) (by decide)).mpr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) with
        ⟨hsol, h_sm, h_pair, hm₀⟩
      have htot194 : φ 194 = 96 := by
        rw [show (194 : ℕ) = 2 * 97 from rfl, Nat.totient_mul (by decide : Nat.Coprime 2 97),
          Nat.totient_prime Nat.prime_two, Nat.totient_prime (by decide : Nat.Prime 97)]
      exact ⟨hsol, h_sm, by rw [htot194]; decide, h_pair, hm₀, Or.inr (by decide)⟩

/-- Unconditional Classification of `2 ^ a * p` for `p ∈ {3, 5, 7, 13, 17, 97, 193}`
Across All of `ℕ` (with Zero Smoothness or Prime-Count Assumptions):
For any `n, m₀, m₁, a, p : ℕ` with `1 ≤ a` and `p ∈ {3, 5, 7, 13, 17, 97, 193}`:
`φ n = φ (n + 1)` with `{m₀, m₁} = {n, n + 1}` and `m₀ = 2 ^ a * p` holds if and only if
`(n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ p = 13) ∨
 (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ p = 97)`.
In particular, for `p = 193` (as well as `p ∈ {3, 5, 7, 17}`) and all `a ≥ 1`,
`2 ^ a * p` is NEVER `n` or `n + 1` in any solution `φ n = φ (n + 1)`. -/
theorem erdos_1003_two_pow_mul_193_iff {n m₀ m₁ a p : ℕ}
    (ha : 1 ≤ a) (hp : Nat.Prime p)
    (hp_mem : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 97 ∨ p = 193) :
    (φ n = φ (n + 1) ∧
     ((m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n)) ∧
     m₀ = 2 ^ a * p) ↔
    ((n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ p = 13) ∨
     (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ p = 97)) := by
  constructor
  · rintro ⟨hsol, h_pair, hm₀⟩
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (erdos_1003_two_pow_mul_ninety_seven_iff ha (Or.inl rfl)).mp ⟨hsol, h_pair, hm₀⟩
    · exact (erdos_1003_two_pow_mul_ninety_seven_iff ha (Or.inr (Or.inl rfl))).mp ⟨hsol, h_pair, hm₀⟩
    · exact (erdos_1003_two_pow_mul_ninety_seven_iff ha (Or.inr (Or.inr (Or.inl rfl)))).mp ⟨hsol, h_pair, hm₀⟩
    · exact (erdos_1003_two_pow_mul_ninety_seven_iff ha (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).mp ⟨hsol, h_pair, hm₀⟩
    · exact (erdos_1003_two_pow_mul_ninety_seven_iff ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).mp ⟨hsol, h_pair, hm₀⟩
    · exact (erdos_1003_two_pow_mul_ninety_seven_iff ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).mp ⟨hsol, h_pair, hm₀⟩
    · exfalso
      have hp193 : Nat.Prime 193 := hp
      have hp97 : Nat.Prime 97 := by decide
      have hm₀_le : m₀ ≤ m₁ + 1 := by rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
      have hm₁_le : m₁ ≤ m₀ + 1 := by rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
      have h2m₀ : 2 ∣ m₀ := by
        have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
        exact ⟨2 ^ (a - 1) * 193, by rw [hm₀, h2a]; ring⟩
      have h2m₁ : ¬ 2 ∣ m₁ := by
        clear hsol hp193 hp97 hm₀ hm₀_le hm₁_le
        rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
      have h2a_ge2 : 2 ≤ 2 ^ a := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
        omega
      have htot_m₀ : 2 * φ m₀ = 2 ^ a * 192 := by
        have htot_eq := (two_pow_mul_odd_prime_totient ha hp193 (by decide)).1
        have hsub : 2 ^ a * 192 + 2 ^ a = 2 ^ a * 193 := by ring
        rw [hm₀]
        omega
      have hphi_n : φ m₀ = φ n := by
        rcases h_pair with ⟨h0, _⟩ | ⟨h0, _⟩
        · rw [h0]
        · rw [h0, hsol]
      have hphi_m₁ : φ m₀ = φ m₁ := by
        rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> [exact hsol; exact hsol.symm]
      have hm₁_gt : 2 * φ m₁ < m₁ := by
        clear hsol h_pair h2m₀ h2m₁ hphi_n hp193 hp97
        omega
      have h_tot_smooth : ∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3 := by
        intro r hr hrdvd
        have hr_2phi : r ∣ 2 * φ m₀ := dvd_trans hrdvd ⟨2, by rw [hphi_n]; ring⟩
        rw [htot_m₀] at hr_2phi
        rcases hr.dvd_mul.mp hr_2phi with hr2a | hr192
        · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr2a)).resolve_left hr.ne_one)
        · have hr26_3 : r ∣ 2 ^ 6 * 3 := hr192
          rcases hr.dvd_mul.mp hr26_3 with h64 | h3
          · exact Or.inl ((Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h64)).resolve_left hr.ne_one)
          · exact Or.inr (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd r h3).resolve_left hr.ne_one)
      have h_no9 : ¬ 9 ∣ φ n := by
        intro h9
        have h9_2phi : 9 ∣ 2 ^ a * 192 := by
          rw [← htot_m₀, hphi_n]
          exact dvd_mul_of_dvd_right h9 2
        have hcop9 : Nat.Coprime 9 (2 ^ a) := ((by decide : Nat.Coprime 9 2)).pow_right a
        have h9_192 : 9 ∣ 192 := hcop9.dvd_of_dvd_mul_left h9_2phi
        exact absurd h9_192 (by decide)
      have hm₀_pow : m₀ = 2 ^ a * 193 ^ 1 := by rw [pow_one, hm₀]
      rcases erdos_1003_two_pow_mul_pierpont_not_nine_dvd_complete ha (by decide : 1 ≤ 1)
        hp193 (by decide) hsol h_tot_smooth h_no9 h_pair hm₀_pow with
        ⟨_, _, _, hm₁_sqfree, h15m₁, _, h_div, _, _, h_q_bound⟩
      have h_exists_q : ∃ q, Nat.Prime q ∧ q ∣ m₁ ∧ 3 ∣ q - 1 := by
        by_contra h_none
        have hm₁_fermat : ∀ q, Nat.Prime q → q ∣ m₁ → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 := by
          intro q hq hqm₁ r hr hrq1
          have hq1_dvd : q - 1 ∣ φ n := by
            rw [← hphi_n, hphi_m₁, ← Nat.totient_prime hq]
            exact Nat.totient_dvd_of_dvd hqm₁
          rcases h_tot_smooth r hr (dvd_trans hrq1 hq1_dvd) with rfl | rfl
          · rfl
          · exact False.elim (h_none ⟨q, hq, hqm₁, hrq1⟩)
        have h_lt := (fermat_sqfree_totient_bound (by omega) h2m₁ hm₁_sqfree hm₁_fermat).2
        omega
      rcases h_exists_q with ⟨q, hq, hqm₁, h3q1⟩
      have hq_lt193 : q < 193 := (h_q_bound q hq hqm₁ h3q1).2.2
      have hq2 : q ≠ 2 := fun h => h2m₁ (h ▸ hqm₁)
      have hq1_dvd_phi : q - 1 ∣ φ n := by
        rw [← hphi_n, hphi_m₁, ← Nat.totient_prime hq]
        exact Nat.totient_dvd_of_dvd hqm₁
      have hq_smooth : ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3 :=
        fun r hr hrdvd => h_tot_smooth r hr (dvd_trans hrdvd hq1_dvd_phi)
      have hq_no9 : ¬ 9 ∣ q - 1 := fun h9 => h_no9 (dvd_trans h9 hq1_dvd_phi)
      have h_not_7_13 : ¬ (7 ∣ m₁ ∨ 13 ∣ m₁) := by
        intro h713
        rcases (erdos_1003_pierpont_totient_not_nine_dvd_13_iff ha (by decide : 1 ≤ 1)
          hp193 (by decide)).mp ⟨hsol, h_tot_smooth, h_no9, h_pair, hm₀_pow, h713⟩ with
          ⟨_, _, _, _, _, h_eq⟩ | ⟨_, _, _, _, _, h_eq⟩ <;> omega
      rcases pierpont_prime_lt_193_not_nine_dvd_classification hq hq2 hq_lt193 hq_smooth hq_no9 with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd h3q1 (by decide)
      · exact absurd h3q1 (by decide)
      · exact h_not_7_13 (Or.inl hqm₁)
      · exact h_not_7_13 (Or.inr hqm₁)
      · exact absurd h3q1 (by decide)
      · have h255m₁ : 255 ∣ m₁ := by
          rcases h_div with h105 | h195 | h255
          · exact False.elim (h_not_7_13 (Or.inl (dvd_trans (by decide : 7 ∣ 105) h105)))
          · exact False.elim (h_not_7_13 (Or.inr (dvd_trans (by decide : 13 ∣ 195) h195)))
          · exact h255
        have h24735m₁ : 24735 ∣ m₁ :=
          ((by decide : Nat.Coprime 255 97).mul_dvd_of_dvd_of_dvd h255m₁ hqm₁)
        rcases h24735m₁ with ⟨d, hm₁_24735⟩
        have htot255 : φ 255 = 128 := by
          rw [show (255 : ℕ) = 15 * 17 from rfl, Nat.totient_mul (by decide : Nat.Coprime 15 17),
            show φ 15 = 8 from rfl, Nat.totient_prime (by decide : Nat.Prime 17)]
        have htot24735 : φ 24735 = 12288 := by
          rw [show (24735 : ℕ) = 255 * 97 from rfl, Nat.totient_mul (by decide : Nat.Coprime 255 97),
            htot255, Nat.totient_prime hp97]
        have hle_tot24735 : φ m₁ ≤ 12288 * d := by
          rw [hm₁_24735, ← htot24735]
          exact totient_mul_le 24735 d
        rcases d with _ | d
        · linarith
        · have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
          linarith
  · rintro (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩)
    · exact (erdos_1003_two_pow_mul_ninety_seven_iff (by decide : 1 ≤ 3)
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).mpr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
    · exact (erdos_1003_two_pow_mul_ninety_seven_iff (by decide : 1 ≤ 1)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).mpr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- Complete Unconditional Obstruction for `97 ∣ m₁` in Pierpont-Totient Solutions with `¬ 9 ∣ φ n`
Across All of `ℕ` (with Zero Upper-Bound or Prime-Count Assumptions on `m₁` or `p`):
For any `n, m₀, m₁, a, b, p : ℕ` with `1 ≤ a`, `1 ≤ b`, and `p` an odd prime:
if `φ n = φ (n + 1)`, every prime factor of `φ n` is in `{2, 3}`, `¬ 9 ∣ φ n`,
`{m₀, m₁} = {n, n + 1}`, and `m₀ = 2 ^ a * p ^ b`, then `¬ 97 ∣ m₁`. -/
theorem erdos_1003_pierpont_totient_not_nine_dvd_97_obstruction {n m₀ m₁ a b p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hsol : φ n = φ (n + 1))
    (h_tot_smooth : ∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3)
    (h_no9 : ¬ 9 ∣ φ n)
    (h_pair : (m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n))
    (hm₀ : m₀ = 2 ^ a * p ^ b) :
    ¬ 97 ∣ m₁ := by
  intro h97m₁
  have hp97 : Nat.Prime 97 := by decide
  have hm₁_le : m₁ ≤ m₀ + 1 := by rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
  have hphi_n : φ m₀ = φ n := by
    rcases h_pair with ⟨h0, _⟩ | ⟨h0, _⟩
    · rw [h0]
    · rw [h0, hsol]
  have hphi_m₁ : φ m₀ = φ m₁ := by
    rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> [exact hsol; exact hsol.symm]
  have hsub_p : 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * p := by
    calc 2 ^ a * (p - 1) + 2 ^ a = 2 ^ a * (p - 1 + 1) := by ring
      _ = 2 ^ a * p := by rw [Nat.sub_add_cancel hp.pos]
  rcases erdos_1003_two_pow_mul_pierpont_not_nine_dvd_complete ha hb hp hp2
    hsol h_tot_smooth h_no9 h_pair hm₀ with
    ⟨rfl, _, _, _, _, _, h_div, _, _, h_q_bound⟩
  have hm₀_1 : m₀ = 2 ^ a * p := by rw [pow_one] at hm₀; exact hm₀
  have htot_eq := (two_pow_mul_odd_prime_totient ha hp hp2).1
  rw [← hm₀_1] at htot_eq
  have hm₀_eq : m₀ = 2 * φ m₀ + 2 ^ a := htot_eq
  have htot_m₀ : 2 * φ m₀ = 2 ^ a * (p - 1) := by linarith
  have h_not_7_13 : ¬ (7 ∣ m₁ ∨ 13 ∣ m₁) := by
    intro h713
    rcases (erdos_1003_pierpont_totient_not_nine_dvd_13_iff ha (by decide : 1 ≤ 1)
      hp hp2).mp ⟨hsol, h_tot_smooth, h_no9, h_pair, hm₀, h713⟩ with
      ⟨_, _, h1, _, _, _⟩ | ⟨_, _, h1, _, _, _⟩ <;>
    · rw [h1] at h97m₁
      exact absurd h97m₁ (by decide)
  have h255m₁ : 255 ∣ m₁ := by
    rcases h_div with h105 | h195 | h255
    · exact False.elim (h_not_7_13 (Or.inl (dvd_trans (by decide : 7 ∣ 105) h105)))
    · exact False.elim (h_not_7_13 (Or.inr (dvd_trans (by decide : 13 ∣ 195) h195)))
    · exact h255
  have h24735m₁ : 24735 ∣ m₁ :=
    ((by decide : Nat.Coprime 255 97).mul_dvd_of_dvd_of_dvd h255m₁ h97m₁)
  rcases h24735m₁ with ⟨d, hm₁_24735⟩
  have hp_gt97 : 97 < p := (h_q_bound 97 hp97 h97m₁ (by decide)).2.2
  have hp1_dvd : p - 1 ∣ φ n := by
    rw [← hphi_n, hm₀_1, ← Nat.totient_prime hp]
    exact Nat.totient_dvd_of_dvd ⟨2 ^ a, by ring⟩
  have hp_smooth : ∀ r, Nat.Prime r → r ∣ p - 1 → r = 2 ∨ r = 3 :=
    fun r hr hrdvd => h_tot_smooth r hr (dvd_trans hrdvd hp1_dvd)
  have hp_no9 : ¬ 9 ∣ p - 1 := fun h9 => h_no9 (dvd_trans h9 hp1_dvd)
  have hp_gt192 : 192 < p := by
    by_contra hle
    have hlt : p < 193 := Nat.lt_succ_of_le (Nat.le_of_not_lt hle)
    rcases pierpont_prime_lt_193_not_nine_dvd_classification hp hp2 hlt hp_smooth hp_no9 with
      rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hp_gt97 (by decide)
  have h192_le : 2 ^ a * 192 ≤ 2 * φ m₀ := by
    rw [htot_m₀]
    exact Nat.mul_le_mul_left (2 ^ a) (Nat.le_sub_one_of_lt hp_gt192)
  have htot255 : φ 255 = 128 := by
    rw [show (255 : ℕ) = 15 * 17 from rfl, Nat.totient_mul (by decide : Nat.Coprime 15 17),
      show φ 15 = 8 from rfl, Nat.totient_prime (by decide : Nat.Prime 17)]
  have htot24735 : φ 24735 = 12288 := by
    rw [show (24735 : ℕ) = 255 * 97 from rfl, Nat.totient_mul (by decide : Nat.Coprime 255 97),
      htot255, Nat.totient_prime hp97]
  have hle_tot24735 : φ m₁ ≤ 12288 * d := by
    rw [hm₁_24735, ← htot24735]
    exact totient_mul_le 24735 d
  have h2a_pos : 0 < 2 ^ a := pow_pos (by decide) a
  rcases d with _ | d
  · linarith
  · have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
    linarith

/-- Complete Classification of Odd Pierpont Primes `< 769` with `¬ 9 ∣ q - 1`:
Every odd prime `q < 769` such that all prime factors of `q - 1` lie in `{2, 3}` and `¬ 9 ∣ q - 1`
belongs to `{3, 5, 7, 13, 17, 97, 193, 257}`. -/
lemma pierpont_prime_lt_769_not_nine_dvd_classification {q : ℕ}
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (hq_lt : q < 769)
    (h_smooth : ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3)
    (h_no9 : ¬ 9 ∣ q - 1) :
    q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 17 ∨ q = 97 ∨ q = 193 ∨ q = 257 := by
  by_cases hlt193 : q < 193
  · rcases pierpont_prime_lt_193_not_nine_dvd_classification hq hq2 hlt193 h_smooth h_no9 with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · have hq_ge193 : 193 ≤ q := Nat.le_of_not_lt hlt193
    have hq1_pos : 0 < q - 1 := by omega
    rcases exists_two_three_pow_of_smooth (q - 1) hq1_pos h_smooth with ⟨u, v, huv, _, _⟩
    have hv_le1 : v ≤ 1 := by
      by_contra hv2
      have hv_ge2 : 2 ≤ v := by omega
      have h9 : 9 ∣ q - 1 := by
        rw [huv, show (9 : ℕ) = 3 ^ 2 from rfl]
        exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 hv_ge2) (2 ^ u)
      exact h_no9 h9
    interval_cases v
    · rw [pow_zero, mul_one] at huv
      have hu_ge8 : 8 ≤ u := by
        by_contra hu7
        have : 2 ^ u ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hu_le9 : u ≤ 9 := by
        by_contra hu10
        have : 2 ^ 10 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      interval_cases u
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))
      · exfalso
        exact not_prime_of_sub_one_eq_mul hq (a := 3) (b := 171) (by decide) (by decide) (by omega)
    · rw [pow_one] at huv
      have hu_ge6 : 6 ≤ u := by
        by_contra hu5
        have : 2 ^ u ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hu_le7 : u ≤ 7 := by
        by_contra hu8
        have : 2 ^ 8 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      interval_cases u
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
      · exfalso
        exact not_prime_of_sub_one_eq_mul hq (a := 5) (b := 77) (by decide) (by decide) (by omega)

/-- Complete Unconditional Classification of `2 ^ a * p ^ b` for `p < 769` in Pierpont-Totient
Solutions with `¬ 9 ∣ φ n`:
For any `n, m₀, m₁, a, b, p : ℕ` with `1 ≤ a`, `1 ≤ b`, and `p` an odd prime `< 769`:
`φ n = φ (n + 1)` with `{2, 3}`-smooth `φ n`, `¬ 9 ∣ φ n`, `{m₀, m₁} = {n, n + 1}`,
and `m₀ = 2 ^ a * p ^ b` holds if and only if
`(n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ b = 1 ∧ p = 13) ∨
 (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ b = 1 ∧ p = 97)`. -/
theorem erdos_1003_two_pow_mul_pierpont_lt_769_not_nine_dvd_iff {n m₀ m₁ a b p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp_lt : p < 769) :
    (φ n = φ (n + 1) ∧
     (∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3) ∧
     ¬ 9 ∣ φ n ∧
     ((m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n)) ∧
     m₀ = 2 ^ a * p ^ b) ↔
    ((n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ b = 1 ∧ p = 13) ∨
     (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ b = 1 ∧ p = 97)) := by
  constructor
  · rintro ⟨hsol, h_tot_smooth, h_no9, h_pair, hm₀⟩
    rcases erdos_1003_two_pow_mul_pierpont_not_nine_dvd_complete ha hb hp hp2
      hsol h_tot_smooth h_no9 h_pair hm₀ with
      ⟨rfl, h3p1, _, _, _, _, _, _, _, _⟩
    have hm₀_1 : m₀ = 2 ^ a * p := by rw [pow_one] at hm₀; exact hm₀
    have hphi_n : φ m₀ = φ n := by
      rcases h_pair with ⟨h0, _⟩ | ⟨h0, _⟩
      · rw [h0]
      · rw [h0, hsol]
    have hp1_dvd : p - 1 ∣ φ n := by
      rw [← hphi_n, hm₀_1, ← Nat.totient_prime hp]
      exact Nat.totient_dvd_of_dvd ⟨2 ^ a, by ring⟩
    have hp_smooth : ∀ r, Nat.Prime r → r ∣ p - 1 → r = 2 ∨ r = 3 :=
      fun r hr hrdvd => h_tot_smooth r hr (dvd_trans hrdvd hp1_dvd)
    have hp_no9 : ¬ 9 ∣ p - 1 := fun h9 => h_no9 (dvd_trans h9 hp1_dvd)
    rcases pierpont_prime_lt_769_not_nine_dvd_classification hp hp2 hp_lt hp_smooth hp_no9 with
      hp_eq | hp_eq | hp_eq | hp_eq | hp_eq | hp_eq | hp_eq | rfl
    · rcases (erdos_1003_two_pow_mul_193_iff ha hp (Or.inl hp_eq)).mp ⟨hsol, h_pair, hm₀_1⟩ with
        ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨h1, h2, h3, h4, rfl, h5⟩
      · exact Or.inr ⟨h1, h2, h3, h4, rfl, h5⟩
    · rcases (erdos_1003_two_pow_mul_193_iff ha hp (Or.inr (Or.inl hp_eq))).mp ⟨hsol, h_pair, hm₀_1⟩ with
        ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨h1, h2, h3, h4, rfl, h5⟩
      · exact Or.inr ⟨h1, h2, h3, h4, rfl, h5⟩
    · rcases (erdos_1003_two_pow_mul_193_iff ha hp (Or.inr (Or.inr (Or.inl hp_eq)))).mp ⟨hsol, h_pair, hm₀_1⟩ with
        ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨h1, h2, h3, h4, rfl, h5⟩
      · exact Or.inr ⟨h1, h2, h3, h4, rfl, h5⟩
    · rcases (erdos_1003_two_pow_mul_193_iff ha hp (Or.inr (Or.inr (Or.inr (Or.inl hp_eq))))).mp ⟨hsol, h_pair, hm₀_1⟩ with
        ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨h1, h2, h3, h4, rfl, h5⟩
      · exact Or.inr ⟨h1, h2, h3, h4, rfl, h5⟩
    · rcases (erdos_1003_two_pow_mul_193_iff ha hp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp_eq)))))).mp ⟨hsol, h_pair, hm₀_1⟩ with
        ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨h1, h2, h3, h4, rfl, h5⟩
      · exact Or.inr ⟨h1, h2, h3, h4, rfl, h5⟩
    · rcases (erdos_1003_two_pow_mul_193_iff ha hp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp_eq))))))).mp ⟨hsol, h_pair, hm₀_1⟩ with
        ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨h1, h2, h3, h4, rfl, h5⟩
      · exact Or.inr ⟨h1, h2, h3, h4, rfl, h5⟩
    · rcases (erdos_1003_two_pow_mul_193_iff ha hp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp_eq))))))).mp ⟨hsol, h_pair, hm₀_1⟩ with
        ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨h1, h2, h3, h4, rfl, h5⟩
      · exact Or.inr ⟨h1, h2, h3, h4, rfl, h5⟩
    · exact False.elim (absurd h3p1 (by decide))
  · rintro (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · rcases (erdos_1003_pierpont_totient_not_nine_dvd_13_iff
        (by decide : 1 ≤ 3) (by decide : 1 ≤ 1) (by decide : Nat.Prime 13)
        (by decide)).mpr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) with
        ⟨hsol, h_sm, h_no9, h_pair, hm₀, _⟩
      exact ⟨hsol, h_sm, h_no9, h_pair, hm₀⟩
    · rcases (erdos_1003_pierpont_totient_not_nine_dvd_13_iff
        (by decide : 1 ≤ 1) (by decide : 1 ≤ 1) (by decide : Nat.Prime 97)
        (by decide)).mpr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) with
        ⟨hsol, h_sm, h_no9, h_pair, hm₀, _⟩
      exact ⟨hsol, h_sm, h_no9, h_pair, hm₀⟩

/-- Complete Unconditional Dichotomy for Pierpont-Totient Solutions with `¬ 9 ∣ φ n`
Across All of `ℕ`:
For any `n, m₀, m₁, a, b, p : ℕ` with `1 ≤ a`, `1 ≤ b`, and `p` an odd prime:
if `φ n = φ (n + 1)`, every prime factor of `φ n` is in `{2, 3}`, `¬ 9 ∣ φ n`,
`{m₀, m₁} = {n, n + 1}`, and `m₀ = 2 ^ a * p ^ b`, then either:
1. `(n, m₀, m₁, a, b, p) = (104, 104, 105, 3, 1, 13)`, or
2. `(n, m₀, m₁, a, b, p) = (194, 194, 195, 1, 1, 97)`, or
3. `b = 1 ∧ 769 ≤ p ∧ 255 ∣ m₁ ∧ ¬ 7 ∣ m₁ ∧ ¬ 13 ∣ m₁ ∧ ¬ 97 ∣ m₁`. -/
theorem erdos_1003_pierpont_totient_not_nine_dvd_dichotomy {n m₀ m₁ a b p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hsol : φ n = φ (n + 1))
    (h_tot_smooth : ∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3)
    (h_no9 : ¬ 9 ∣ φ n)
    (h_pair : (m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n))
    (hm₀ : m₀ = 2 ^ a * p ^ b) :
    (n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ b = 1 ∧ p = 13) ∨
    (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ b = 1 ∧ p = 97) ∨
    (b = 1 ∧ 769 ≤ p ∧ 255 ∣ m₁ ∧ ¬ 7 ∣ m₁ ∧ ¬ 13 ∣ m₁ ∧ ¬ 97 ∣ m₁) := by
  by_cases hp_lt : p < 769
  · rcases (erdos_1003_two_pow_mul_pierpont_lt_769_not_nine_dvd_iff ha hb hp hp2 hp_lt).mp
      ⟨hsol, h_tot_smooth, h_no9, h_pair, hm₀⟩ with h104 | h194
    · exact Or.inl h104
    · exact Or.inr (Or.inl h194)
  · right; right
    have hp_ge769 : 769 ≤ p := Nat.le_of_not_lt hp_lt
    have h_no97 : ¬ 97 ∣ m₁ :=
      erdos_1003_pierpont_totient_not_nine_dvd_97_obstruction ha hb hp hp2
        hsol h_tot_smooth h_no9 h_pair hm₀
    have h_not_7_13 : ¬ (7 ∣ m₁ ∨ 13 ∣ m₁) := by
      intro h713
      rcases (erdos_1003_pierpont_totient_not_nine_dvd_13_iff ha hb hp hp2).mp
        ⟨hsol, h_tot_smooth, h_no9, h_pair, hm₀, h713⟩ with
        ⟨_, _, _, _, _, hp_eq⟩ | ⟨_, _, _, _, _, hp_eq⟩ <;>
      · rw [hp_eq] at hp_ge769
        exact absurd hp_ge769 (by decide)
    rcases erdos_1003_two_pow_mul_pierpont_not_nine_dvd_complete ha hb hp hp2
      hsol h_tot_smooth h_no9 h_pair hm₀ with
      ⟨hb1, _, _, _, _, _, h_div, _, _, _⟩
    have h255m₁ : 255 ∣ m₁ := by
      rcases h_div with h105 | h195 | h255
      · exact False.elim (h_not_7_13 (Or.inl (dvd_trans (by decide : 7 ∣ 105) h105)))
      · exact False.elim (h_not_7_13 (Or.inr (dvd_trans (by decide : 13 ∣ 195) h195)))
      · exact h255
    exact ⟨hb1, hp_ge769, h255m₁, fun h7 => h_not_7_13 (Or.inl h7),
      fun h13 => h_not_7_13 (Or.inr h13), h_no97⟩

/-- Unconditional Classification of `2 ^ a * p` for `p ∈ {3, 5, 7, 13, 17, 97, 193, 257, 65537}`
Across All of `ℕ` (with Zero Smoothness or Prime-Count Assumptions):
For any `n, m₀, m₁, a, p : ℕ` with `1 ≤ a`, `p` prime, and
`p ∈ {3, 5, 7, 13, 17, 97, 193, 257, 65537}`:
`φ n = φ (n + 1)` with `{m₀, m₁} = {n, n + 1}` and `m₀ = 2 ^ a * p` holds if and only if
`(n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ p = 13) ∨
 (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ p = 97)`. -/
theorem erdos_1003_two_pow_mul_pierpont_or_fermat_iff {n m₀ m₁ a p : ℕ}
    (ha : 1 ≤ a) (hp : Nat.Prime p)
    (hp_mem : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 97 ∨ p = 193 ∨ p = 257 ∨ p = 65537) :
    (φ n = φ (n + 1) ∧
     ((m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n)) ∧
     m₀ = 2 ^ a * p) ↔
    ((n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ p = 13) ∨
     (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ p = 97)) := by
  constructor
  · rintro ⟨hsol, h_pair, hm₀⟩
    rcases hp_mem with hp_eq | hp_eq | hp_eq | hp_eq | hp_eq | hp_eq | hp_eq | rfl | rfl
    · exact (erdos_1003_two_pow_mul_193_iff ha hp (Or.inl hp_eq)).mp ⟨hsol, h_pair, hm₀⟩
    · exact (erdos_1003_two_pow_mul_193_iff ha hp (Or.inr (Or.inl hp_eq))).mp ⟨hsol, h_pair, hm₀⟩
    · exact (erdos_1003_two_pow_mul_193_iff ha hp (Or.inr (Or.inr (Or.inl hp_eq)))).mp ⟨hsol, h_pair, hm₀⟩
    · exact (erdos_1003_two_pow_mul_193_iff ha hp (Or.inr (Or.inr (Or.inr (Or.inl hp_eq))))).mp ⟨hsol, h_pair, hm₀⟩
    · exact (erdos_1003_two_pow_mul_193_iff ha hp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp_eq)))))).mp ⟨hsol, h_pair, hm₀⟩
    · exact (erdos_1003_two_pow_mul_193_iff ha hp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp_eq))))))).mp ⟨hsol, h_pair, hm₀⟩
    · exact (erdos_1003_two_pow_mul_193_iff ha hp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp_eq))))))).mp ⟨hsol, h_pair, hm₀⟩
    · exfalso
      have h_fermat : ∀ r, Nat.Prime r → r ∣ 257 - 1 → r = 2 := by
        intro r hr hrdvd
        have hr28 : r ∣ 2 ^ 8 := hrdvd
        exact (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr28)).resolve_left hr.ne_one
      have h_obs := erdos_1003_two_pow_mul_fermat_prime_obstruction ha hp (by decide) h_fermat hsol
      rcases h_pair with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact h_obs.1 (h0 ▸ hm₀)
      · exact h_obs.2 (h0 ▸ hm₀)
    · exfalso
      have h_fermat : ∀ r, Nat.Prime r → r ∣ 65537 - 1 → r = 2 := by
        intro r hr hrdvd
        have hr216 : r ∣ 2 ^ 16 := hrdvd
        exact (Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr216)).resolve_left hr.ne_one
      have h_obs := erdos_1003_two_pow_mul_fermat_prime_obstruction ha hp (by decide) h_fermat hsol
      rcases h_pair with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact h_obs.1 (h0 ▸ hm₀)
      · exact h_obs.2 (h0 ▸ hm₀)
  · rintro (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩)
    · exact (erdos_1003_two_pow_mul_193_iff (by decide : 1 ≤ 3) (by decide : Nat.Prime 13)
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).mpr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
    · exact (erdos_1003_two_pow_mul_193_iff (by decide : 1 ≤ 1) (by decide : Nat.Prime 97)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).mpr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- Complete Unconditional Lower Bound (`n ≥ 49214`, `m₁ ≥ 49215`, `p ≥ 769`) Beyond `n = 194`
for Pierpont-Totient Solutions with `¬ 9 ∣ φ n` Across All of `ℕ`:
For any `n, m₀, m₁, a, b, p : ℕ` with `1 ≤ a`, `1 ≤ b`, and `p` an odd prime:
if `φ n = φ (n + 1)`, every prime factor of `φ n` is in `{2, 3}`, `¬ 9 ∣ φ n`,
`{m₀, m₁} = {n, n + 1}`, and `m₀ = 2 ^ a * p ^ b`, then either:
1. `(n, m₀, m₁, a, b, p) = (104, 104, 105, 3, 1, 13)`, or
2. `(n, m₀, m₁, a, b, p) = (194, 194, 195, 1, 1, 97)`, or
3. `b = 1 ∧ 769 ≤ p ∧ 255 ∣ m₁ ∧ 49215 ≤ m₁ ∧ 49214 ≤ n ∧
    ∃ q, Nat.Prime q ∧ q ∣ m₁ ∧ 3 ∣ q - 1 ∧ 193 ≤ q ∧ q < p ∧ 255 * q ∣ m₁`. -/
theorem erdos_1003_pierpont_totient_not_nine_dvd_lower_bound {n m₀ m₁ a b p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hsol : φ n = φ (n + 1))
    (h_tot_smooth : ∀ r, Nat.Prime r → r ∣ φ n → r = 2 ∨ r = 3)
    (h_no9 : ¬ 9 ∣ φ n)
    (h_pair : (m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n))
    (hm₀ : m₀ = 2 ^ a * p ^ b) :
    (n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ b = 1 ∧ p = 13) ∨
    (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ b = 1 ∧ p = 97) ∨
    (b = 1 ∧ 769 ≤ p ∧ 255 ∣ m₁ ∧ 49215 ≤ m₁ ∧ 49214 ≤ n ∧
     ∃ q, Nat.Prime q ∧ q ∣ m₁ ∧ 3 ∣ q - 1 ∧ 193 ≤ q ∧ q < p ∧ 255 * q ∣ m₁) := by
  rcases erdos_1003_pierpont_totient_not_nine_dvd_dichotomy ha hb hp hp2
    hsol h_tot_smooth h_no9 h_pair hm₀ with
    h104 | h194 | ⟨hb1, hp_ge769, h255m₁, h_no7, h_no13, h_no97⟩
  · exact Or.inl h104
  · exact Or.inr (Or.inl h194)
  · right; right
    rcases erdos_1003_pierpont_totient_not_nine_dvd_structure ha hb hp hp2
      hsol h_tot_smooth h_no9 h_pair hm₀ with
      ⟨_, hm₁_gt, _, _, _, _⟩
    rcases erdos_1003_two_pow_mul_pierpont_not_nine_dvd_complete ha hb hp hp2
      hsol h_tot_smooth h_no9 h_pair hm₀ with
      ⟨_, _, _, hm₁_sqfree, _, _, _, _, _, h_q_bound⟩
    have hm₁_pos : 0 < m₁ := by omega
    have h2m₀ : 2 ∣ m₀ := by
      have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
      exact ⟨2 ^ (a - 1) * p ^ b, by rw [hm₀, h2a]; ring⟩
    have h2m₁ : ¬ 2 ∣ m₁ := by
      clear hsol h_tot_smooth h_no9 hm₀ hm₁_gt hm₁_sqfree h_q_bound h255m₁ h_no7 h_no13 h_no97
      rcases h_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
    have hphi_m₁ : φ m₁ = φ n := by
      rcases h_pair with ⟨_, h1⟩ | ⟨_, h1⟩
      · rw [h1, ← hsol]
      · rw [h1]
    have h_exists_q : ∃ q, Nat.Prime q ∧ q ∣ m₁ ∧ 3 ∣ q - 1 := by
      by_contra h_none
      have hm₁_fermat : ∀ q, Nat.Prime q → q ∣ m₁ → ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 := by
        intro q hq hqm₁ r hr hrq1
        have hq1_dvd : q - 1 ∣ φ n := by
          rw [← hphi_m₁, ← Nat.totient_prime hq]
          exact Nat.totient_dvd_of_dvd hqm₁
        rcases h_tot_smooth r hr (dvd_trans hrq1 hq1_dvd) with rfl | rfl
        · rfl
        · exact False.elim (h_none ⟨q, hq, hqm₁, hrq1⟩)
      have h_lt := (fermat_sqfree_totient_bound hm₁_pos h2m₁ hm₁_sqfree hm₁_fermat).2
      omega
    rcases h_exists_q with ⟨q, hq, hqm₁, h3q1⟩
    have hq_lt_p : q < p := (h_q_bound q hq hqm₁ h3q1).2.2
    have hq2 : q ≠ 2 := fun h => h2m₁ (h ▸ hqm₁)
    have hq1_dvd_phi : q - 1 ∣ φ n := by
      rw [← hphi_m₁, ← Nat.totient_prime hq]
      exact Nat.totient_dvd_of_dvd hqm₁
    have hq_smooth : ∀ r, Nat.Prime r → r ∣ q - 1 → r = 2 ∨ r = 3 :=
      fun r hr hrdvd => h_tot_smooth r hr (dvd_trans hrdvd hq1_dvd_phi)
    have hq_no9 : ¬ 9 ∣ q - 1 := fun h9 => h_no9 (dvd_trans h9 hq1_dvd_phi)
    have hq_ge193 : 193 ≤ q := by
      by_contra hlt
      have hlt' : q < 193 := Nat.lt_of_not_ge hlt
      rcases pierpont_prime_lt_193_not_nine_dvd_classification hq hq2 hlt' hq_smooth hq_no9 with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd h3q1 (by decide)
      · exact absurd h3q1 (by decide)
      · exact h_no7 hqm₁
      · exact h_no13 hqm₁
      · exact absurd h3q1 (by decide)
      · exact h_no97 hqm₁
    have hq_not_dvd_255 : ¬ q ∣ 255 := by
      intro hq255
      have hq_le255 : q ≤ 255 := Nat.le_of_dvd (by decide) hq255
      have hq_lt769 : q < 769 := by omega
      rcases pierpont_prime_lt_769_not_nine_dvd_classification hq hq2 hq_lt769 hq_smooth hq_no9 with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hq_ge193 (by decide) | exact absurd hq255 (by decide)
    have hcop_255_q : Nat.Coprime 255 q := (hq.coprime_iff_not_dvd.mpr hq_not_dvd_255).symm
    have h255q_dvd : 255 * q ∣ m₁ := hcop_255_q.mul_dvd_of_dvd_of_dvd h255m₁ hqm₁
    have h255q_le : 255 * q ≤ m₁ := Nat.le_of_dvd hm₁_pos h255q_dvd
    have h49215_le : 49215 ≤ 255 * q := by
      calc 49215 = 255 * 193 := rfl
        _ ≤ 255 * q := Nat.mul_le_mul_left 255 hq_ge193
    have hm₁_ge49215 : 49215 ≤ m₁ := le_trans h49215_le h255q_le
    have hm₁_le_n1 : m₁ ≤ n + 1 := by rcases h_pair with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
    have hn_ge49214 : 49214 ≤ n := by omega
    exact ⟨hb1, hp_ge769, h255m₁, hm₁_ge49215, hn_ge49214,
      q, hq, hqm₁, h3q1, hq_ge193, hq_lt_p, h255q_dvd⟩

/-- Unconditional Classification of `2 ^ a * p` for All Odd Pierpont Primes `p < 769`
with `¬ 9 ∣ p - 1` Across All of `ℕ` (with Zero Assumptions on `m₁` or `φ n`):
For any `n, m₀, m₁, a, p : ℕ` with `1 ≤ a`, `p` an odd prime `< 769`,
`p - 1` `{2, 3}`-smooth, and `¬ 9 ∣ p - 1`:
`φ n = φ (n + 1)` with `{m₀, m₁} = {n, n + 1}` and `m₀ = 2 ^ a * p` holds if and only if
`(n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ p = 13) ∨
 (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ p = 97)`. -/
theorem erdos_1003_two_pow_mul_pierpont_lt_769_unconditional_iff {n m₀ m₁ a p : ℕ}
    (ha : 1 ≤ a) (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp_lt : p < 769)
    (hp_smooth : ∀ r, Nat.Prime r → r ∣ p - 1 → r = 2 ∨ r = 3)
    (hp_no9 : ¬ 9 ∣ p - 1) :
    (φ n = φ (n + 1) ∧
     ((m₀ = n ∧ m₁ = n + 1) ∨ (m₀ = n + 1 ∧ m₁ = n)) ∧
     m₀ = 2 ^ a * p) ↔
    ((n = 104 ∧ m₀ = 104 ∧ m₁ = 105 ∧ a = 3 ∧ p = 13) ∨
     (n = 194 ∧ m₀ = 194 ∧ m₁ = 195 ∧ a = 1 ∧ p = 97)) := by
  have hp_mem : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 97 ∨ p = 193 ∨ p = 257 ∨ p = 65537 := by
    rcases pierpont_prime_lt_769_not_nine_dvd_classification hp hp2 hp_lt hp_smooth hp_no9 with
      h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  exact erdos_1003_two_pow_mul_pierpont_or_fermat_iff ha hp hp_mem

/-- Complete Unconditional Classification of Solutions with an Odd Side of `≤ 2` Prime Factors:
For any `n : ℕ`:
1. `n + 1` can NEVER be `1`, `p₁ ^ e₁` (`p₁` odd prime, `e₁ ≥ 1`), or `p₁ ^ e₁ * p₂ ^ e₂`
   (`p₁ < p₂` odd primes, `e₁, e₂ ≥ 1`) in a solution `φ n = φ (n + 1)`;
2. `n` is of the form `1`, `p₁ ^ e₁` (`p₁` odd prime, `e₁ ≥ 1`), or `p₁ ^ e₁ * p₂ ^ e₂`
   (`p₁ < p₂` odd primes, `e₁, e₂ ≥ 1`) with `φ n = φ (n + 1)` if and only if `n ∈ {1, 3, 15}`. -/
theorem erdos_1003_odd_le_two_primes_complete {n : ℕ} :
    (φ n = φ (n + 1) →
      n + 1 ≠ 1 ∧
      (∀ p₁ e₁, Nat.Prime p₁ → p₁ ≠ 2 → 1 ≤ e₁ → n + 1 ≠ p₁ ^ e₁) ∧
      (∀ p₁ p₂ e₁ e₂, Nat.Prime p₁ → Nat.Prime p₂ → p₁ ≠ 2 → p₁ < p₂ →
        1 ≤ e₁ → 1 ≤ e₂ → n + 1 ≠ p₁ ^ e₁ * p₂ ^ e₂)) ∧
    ((φ n = φ (n + 1) ∧
      (n = 1 ∨
       (∃ p₁ e₁, Nat.Prime p₁ ∧ p₁ ≠ 2 ∧ 1 ≤ e₁ ∧ n = p₁ ^ e₁) ∨
       (∃ p₁ p₂ e₁ e₂, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ≠ 2 ∧ p₁ < p₂ ∧
         1 ≤ e₁ ∧ 1 ≤ e₂ ∧ n = p₁ ^ e₁ * p₂ ^ e₂))) ↔
      (n = 1 ∨ n = 3 ∨ n = 15)) := by
  constructor
  · intro hsol
    refine ⟨?_, fun p₁ e₁ hp₁ hp₁2 he₁ => (erdos_1003_odd_prime_pow_obstruction hsol hp₁ hp₁2 he₁).2,
      fun p₁ p₂ e₁ e₂ hp₁ hp₂ hp₁2 hp₁₂ he₁ he₂ =>
        (erdos_1003_odd_two_prime_pow_obstruction hsol hp₁ hp₂ hp₁2 hp₁₂ he₁ he₂).2⟩
    intro hn1
    have hn0 : n = 0 := by omega
    subst hn0
    exact absurd hsol (by decide)
  · constructor
    · rintro ⟨hsol, rfl | ⟨p₁, e₁, hp₁, hp₁2, he₁, hn⟩ | ⟨p₁, p₂, e₁, e₂, hp₁, hp₂, hp₁2, hp₁₂, he₁, he₂, hn⟩⟩
      · exact Or.inl rfl
      · rcases (erdos_1003_prime_pow_iff hp₁ he₁).mp ⟨hsol, hn⟩ with ⟨rfl, _, _⟩
        exact Or.inr (Or.inl rfl)
      · rcases erdos_1003_two_mul_totient_le_succ hsol with ⟨hle_succ, _⟩
        have hle_pow : 2 * φ (p₁ ^ e₁ * p₂ ^ e₂) ≤ p₁ ^ e₁ * p₂ ^ e₂ + 1 := hn ▸ hle_succ
        rcases (erdos_1003_odd_two_prime_power_iff hp₁ hp₂ hp₁2 hp₁₂ he₁ he₂).2.mp hle_pow with
          ⟨h15, _, _, _, _⟩
        exact Or.inr (Or.inr (hn.trans h15))
    · rintro (rfl | rfl | rfl)
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr (Or.inl ⟨3, 1, by decide, by decide, by decide, rfl⟩)⟩
      · exact ⟨rfl, Or.inr (Or.inr ⟨3, 5, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩)⟩

/-- Exact Diophantine Characterization of All 10 Solutions `< 2204` Across All of `ℕ`:
For any `n : ℕ`, `n ∈ {1, 3, 15, 104, 164, 194, 255, 495, 584, 975}` if and only if
`φ n = φ (n + 1)` and `{n, n + 1}` consists of:
- an even integer `m₀` with at most `2` distinct prime factors (`m₀ = 2 ^ a` with `a ≥ 1`, or
  `m₀ = 2 ^ a * p ^ b` with `a, b ≥ 1` and `p` an odd prime), and
- an odd integer `m₁` with at most `3` distinct prime factors (`m₁ = 1`, `m₁ = p₁ ^ e₁`,
  `m₁ = p₁ ^ e₁ * p₂ ^ e₂`, or `m₁ = p₁ * p₂ * p₃ * c` with `0 < c` and `rad(c) ∣ p₁ * p₂ * p₃`). -/
theorem erdos_1003_first_ten_solutions_characterization {n : ℕ} :
    (φ n = φ (n + 1) ∧
     ∃ m₀ m₁, ((m₀ = n ∧ m₁ = n + 1) ∨ (m₁ = n ∧ m₀ = n + 1)) ∧
       ((∃ a, 1 ≤ a ∧ m₀ = 2 ^ a) ∨
        (∃ a b p, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Prime p ∧ p ≠ 2 ∧ m₀ = 2 ^ a * p ^ b)) ∧
       (m₁ = 1 ∨
        (∃ p₁ e₁, Nat.Prime p₁ ∧ p₁ ≠ 2 ∧ 1 ≤ e₁ ∧ m₁ = p₁ ^ e₁) ∨
        (∃ p₁ p₂ e₁ e₂, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ≠ 2 ∧ p₁ < p₂ ∧
          1 ≤ e₁ ∧ 1 ≤ e₂ ∧ m₁ = p₁ ^ e₁ * p₂ ^ e₂) ∨
        (∃ p₁ p₂ p₃ c, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ Nat.Prime p₃ ∧ p₁ ≠ 2 ∧
          p₁ < p₂ ∧ p₂ < p₃ ∧ 0 < c ∧ (∀ l, Nat.Prime l → l ∣ c → l ∣ p₁ * p₂ * p₃) ∧
          m₁ = p₁ * p₂ * p₃ * c))) ↔
    (n = 1 ∨ n = 3 ∨ n = 15 ∨ n = 104 ∨ n = 164 ∨ n = 194 ∨
     n = 255 ∨ n = 495 ∨ n = 584 ∨ n = 975) := by
  constructor
  · rintro ⟨hsol, m₀, m₁, h_pair, h_even, h_odd⟩
    rcases h_even with ⟨a, ha, hm₀⟩ | ⟨a, b, p, ha, hb, hp, hp2, hm₀⟩
    · rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases (erdos_1003_prime_pow_iff Nat.prime_two ha).mp ⟨hsol, hm₀⟩ with ⟨_, h23, _⟩
        exact False.elim (by omega)
      · rcases h_odd with rfl | ⟨p₁, e₁, hp₁, hp₁2, he₁, hm₁⟩ |
          ⟨p₁, p₂, e₁, e₂, hp₁, hp₂, hp₁2, hp₁₂, he₁, he₂, hm₁⟩ |
          ⟨p₁, p₂, p₃, c, hp₁, hp₂, hp₃, hp₁2, hp₁₂, hp₂₃, hc_pos, hc, hm₁⟩
        · exact Or.inl rfl
        · rcases (erdos_1003_odd_le_two_primes_complete.2.mp
            ⟨hsol, Or.inr (Or.inl ⟨p₁, e₁, hp₁, hp₁2, he₁, hm₁⟩)⟩) with rfl | rfl | rfl
          · omega
          · exact Or.inr (Or.inl rfl)
          · omega
        · rcases (erdos_1003_odd_le_two_primes_complete.2.mp
            ⟨hsol, Or.inr (Or.inr ⟨p₁, p₂, e₁, e₂, hp₁, hp₂, hp₁2, hp₁₂, he₁, he₂, hm₁⟩)⟩) with rfl | rfl | rfl
          · omega
          · omega
          · exact Or.inr (Or.inr (Or.inl rfl))
        · rcases (erdos_1003_three_odd_primes_classification hsol hp₁ hp₂ hp₃ hp₁2 hp₁₂ hp₂₃ hc_pos hc).1 hm₁ with
            ⟨rfl, rfl, hp₃_cases⟩
          rcases (erdos_1003_succ_prime_pow_iff Nat.prime_two ha).mp ⟨hsol, hm₀⟩ with ⟨_, h_fermat⟩
          rcases h_fermat with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩
          · exfalso; have := hp₃.two_le; nlinarith
          · exfalso; have := hp₃.two_le; nlinarith
          · exfalso; nlinarith
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          · exfalso
            rcases hp₃_cases with rfl | rfl | rfl | ⟨_, _, hn255⟩
            · omega
            · omega
            · omega
            · omega
          · exfalso
            rcases hp₃_cases with rfl | rfl | rfl | ⟨_, _, hn255⟩
            · omega
            · omega
            · omega
            · omega
    · have hm₀_ge6 : 6 ≤ m₀ := by
        have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
        have h2a : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha)
        have hpb : 3 ≤ p ^ b := le_trans hp_ge3 (Nat.le_self_pow (by omega) p)
        nlinarith
      have hm₀_not_pow2 : ∀ k, m₀ ≠ 2 ^ k := by
        intro k hk
        have hp_dvd : p ∣ 2 ^ k := by
          rw [← hk, hm₀]
          exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) (2 ^ a)
        exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hp_dvd)).resolve_left hp.ne_one)
      rcases h_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases h_odd with hm₁ | ⟨p₁, e₁, hp₁, hp₁2, he₁, hm₁⟩ |
          ⟨p₁, p₂, e₁, e₂, hp₁, hp₂, hp₁2, hp₁₂, he₁, he₂, hm₁⟩ |
          ⟨p₁, p₂, p₃, c, hp₁, hp₂, hp₃, hp₁2, hp₁₂, hp₂₃, hc_pos, hc, hm₁⟩
        · omega
        · exact False.elim ((erdos_1003_odd_le_two_primes_complete.1 hsol).2.1 p₁ e₁ hp₁ hp₁2 he₁ hm₁)
        · exact False.elim ((erdos_1003_odd_le_two_primes_complete.1 hsol).2.2 p₁ p₂ e₁ e₂ hp₁ hp₂ hp₁2 hp₁₂ he₁ he₂ hm₁)
        · rcases (erdos_1003_two_prime_pow_vs_three_odd_primes_complete ha hb hp hp2 hp₁ hp₂ hp₃ hp₁2 hp₁₂ hp₂₃ hc_pos hc).1.mp
            ⟨hm₀, hm₁, hsol⟩ with ⟨_, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · rcases h_odd with rfl | ⟨p₁, e₁, hp₁, hp₁2, he₁, hm₁⟩ |
          ⟨p₁, p₂, e₁, e₂, hp₁, hp₂, hp₁2, hp₁₂, he₁, he₂, hm₁⟩ |
          ⟨p₁, p₂, p₃, c, hp₁, hp₂, hp₃, hp₁2, hp₁₂, hp₂₃, hc_pos, hc, hm₁⟩
        · omega
        · rcases (erdos_1003_odd_le_two_primes_complete.2.mp
            ⟨hsol, Or.inr (Or.inl ⟨p₁, e₁, hp₁, hp₁2, he₁, hm₁⟩)⟩) with rfl | rfl | rfl
          · exact False.elim (hm₀_not_pow2 1 rfl)
          · exact False.elim (hm₀_not_pow2 2 rfl)
          · exact False.elim (hm₀_not_pow2 4 rfl)
        · rcases (erdos_1003_odd_le_two_primes_complete.2.mp
            ⟨hsol, Or.inr (Or.inr ⟨p₁, p₂, e₁, e₂, hp₁, hp₂, hp₁2, hp₁₂, he₁, he₂, hm₁⟩)⟩) with rfl | rfl | rfl
          · exact False.elim (hm₀_not_pow2 1 rfl)
          · exact False.elim (hm₀_not_pow2 2 rfl)
          · exact False.elim (hm₀_not_pow2 4 rfl)
        · rcases (erdos_1003_two_prime_pow_vs_three_odd_primes_complete ha hb hp hp2 hp₁ hp₂ hp₃ hp₁2 hp₁₂ hp₂₃ hc_pos hc).2.mp
            ⟨hm₁, hm₀, hsol⟩ with ⟨_, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨by decide, 2, 1, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨1, by decide, rfl⟩, Or.inl rfl⟩
    · refine ⟨by decide, 4, 3, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨2, by decide, rfl⟩,
        Or.inr (Or.inl ⟨3, 1, by decide, by decide, by decide, rfl⟩)⟩
    · refine ⟨by decide, 16, 15, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨4, by decide, rfl⟩,
        Or.inr (Or.inr (Or.inl ⟨3, 5, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩))⟩
    · refine ⟨by decide, 104, 105, Or.inl ⟨rfl, rfl⟩,
        Or.inr ⟨3, 1, 13, by decide, by decide, by decide, by decide, rfl⟩,
        Or.inr (Or.inr (Or.inr ⟨3, 5, 7, 1, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          fun l _ h => dvd_trans h (by decide), rfl⟩))⟩
    · refine ⟨by decide, 164, 165, Or.inl ⟨rfl, rfl⟩,
        Or.inr ⟨2, 1, 41, by decide, by decide, by decide, by decide, rfl⟩,
        Or.inr (Or.inr (Or.inr ⟨3, 5, 11, 1, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          fun l _ h => dvd_trans h (by decide), rfl⟩))⟩
    · refine ⟨by decide, 194, 195, Or.inl ⟨rfl, rfl⟩,
        Or.inr ⟨1, 1, 97, by decide, by decide, by decide, by decide, rfl⟩,
        Or.inr (Or.inr (Or.inr ⟨3, 5, 13, 1, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          fun l _ h => dvd_trans h (by decide), rfl⟩))⟩
    · have hsol255 : φ 255 = φ (255 + 1) :=
        ((erdos_1003_succ_prime_pow_iff (n := 255) (p := 2) (a := 8) (by decide) (by decide)).mpr
          ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩).1
      refine ⟨hsol255, 256, 255, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨8, by decide, rfl⟩,
        Or.inr (Or.inr (Or.inr ⟨3, 5, 17, 1, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          fun l _ h => dvd_trans h (by decide), rfl⟩))⟩
    · have hsol495 : φ 495 = φ (495 + 1) :=
        ((erdos_1003_two_prime_pow_vs_three_odd_primes_complete (n := 495) (a := 4) (b := 1) (p := 31)
          (p₁ := 3) (p₂ := 5) (p₃ := 11) (c := 3) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun l _ h => dvd_trans h (by decide))).2.mpr ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩).2.2
      refine ⟨hsol495, 496, 495, Or.inr ⟨rfl, rfl⟩,
        Or.inr ⟨4, 1, 31, by decide, by decide, by decide, by decide, rfl⟩,
        Or.inr (Or.inr (Or.inr ⟨3, 5, 11, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          fun l _ h => dvd_trans h (by decide), rfl⟩))⟩
    · have hsol584 : φ 584 = φ (584 + 1) :=
        ((erdos_1003_two_prime_pow_vs_three_odd_primes_complete (n := 584) (a := 3) (b := 1) (p := 73)
          (p₁ := 3) (p₂ := 5) (p₃ := 13) (c := 3) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun l _ h => dvd_trans h (by decide))).1.mpr
          ⟨rfl, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))⟩).2.2
      refine ⟨hsol584, 584, 585, Or.inl ⟨rfl, rfl⟩,
        Or.inr ⟨3, 1, 73, by decide, by decide, by decide, by decide, rfl⟩,
        Or.inr (Or.inr (Or.inr ⟨3, 5, 13, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          fun l _ h => dvd_trans h (by decide), rfl⟩))⟩
    · have hsol975 : φ 975 = φ (975 + 1) :=
        ((erdos_1003_two_prime_pow_vs_three_odd_primes_complete (n := 975) (a := 4) (b := 1) (p := 61)
          (p₁ := 3) (p₂ := 5) (p₃ := 13) (c := 5) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun l _ h => dvd_trans h (by decide))).2.mpr ⟨rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩).2.2
      refine ⟨hsol975, 976, 975, Or.inr ⟨rfl, rfl⟩,
        Or.inr ⟨4, 1, 61, by decide, by decide, by decide, by decide, rfl⟩,
        Or.inr (Or.inr (Or.inr ⟨3, 5, 13, 5, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          fun l _ h => dvd_trans h (by decide), rfl⟩))⟩

/-- Reduction of `erdos_1003` to unbounded solution existence:
If for every `m : ℕ` there exists `n > m` with `φ n = φ (n + 1)`, then `{n | φ n = φ (n + 1)}`
is infinite. -/
theorem erdos_1003_of_forall_exists_gt (h : ∀ m : ℕ, ∃ n > m, φ n = φ (n + 1)) :
    Set.Infinite {n | φ n = φ (n + 1)} :=
  Set.infinite_of_forall_exists_gt (fun m => by
    rcases h m with ⟨n, hnm, hsol⟩
    exact ⟨n, hsol, hnm⟩)

/-- Reduction of `erdos_1003` to a solution-stepping oracle:
Since `φ 1 = φ 2 = 1`, if every positive solution `n₀` to `φ n₀ = φ (n₀ + 1)` admits a
strictly larger solution `n₁ > n₀` (e.g. via `erdos_1003_fermat_step`,
`erdos_1003_radical_scaling_pos`, `erdos_1003_radical_scaling_neg`, or
`erdos_1003_square_divisor_step`), then `{n | φ n = φ (n + 1)}` is infinite. -/
theorem erdos_1003_of_step
    (h_step : ∀ n₀ > 0, φ n₀ = φ (n₀ + 1) → ∃ n₁ > n₀, φ n₁ = φ (n₁ + 1)) :
    Set.Infinite {n | φ n = φ (n + 1)} := by
  apply erdos_1003_of_forall_exists_gt
  intro m
  induction m with
  | zero => exact ⟨1, by omega, rfl⟩
  | succ m ih =>
    rcases ih with ⟨n₀, hn₀m, hsol₀⟩
    rcases h_step n₀ (by omega) hsol₀ with ⟨n₁, hn₁, hsol₁⟩
    exact ⟨n₁, by omega, hsol₁⟩

/--
Are there infinitely many solutions to $\phi(n) = \phi(n+1)$, where $\phi$ is the Euler totient
function?
-/
theorem erdos_1003 : Set.Infinite {n | φ n = φ (n + 1)} := by
  sorry

end Erdos1003

theorem Erdos1003.erdos_1003.disproof : ¬ (type_of% @Erdos1003.erdos_1003) := sorry
