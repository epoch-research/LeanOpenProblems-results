import Submission.Basic

/-!
# Hecke Second-Difference Identity and Closing Reductions for Erdős Problem 647

This module establishes the universal Hecke second-difference identity
`σ 0 (p * (p * v)) + σ 0 v = 2 * σ 0 (p * v)` for any prime `p` and `v : ℕ` via
`Finset.card_union_add_card_inter` on divisor finsets, together with its consequences for
minimal quotient witnesses.
-/

namespace Erdos647

open Filter ArithmeticFunction.sigma

/-- **Universal Hecke Second-Difference Identity for `σ 0`**:
For any prime `p` and any natural number `v`,
`σ 0 (p * (p * v)) + σ 0 v = 2 * σ 0 (p * v)`. -/
theorem sigma_zero_mul_prime_mul_prime_add (p v : ℕ) (hp : p.Prime) :
    (σ 0) (p * (p * v)) + (σ 0) v = 2 * (σ 0) (p * v) := by
  by_cases hv : v = 0
  · subst hv
    simp
  have hp_pos : 0 < p := hp.pos
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hpv_ne : p * v ≠ 0 := mul_ne_zero hp_ne hv
  have hppv_ne : p * (p * v) ≠ 0 := mul_ne_zero hp_ne hpv_ne
  let S₁ := Nat.divisors (p * v)
  let S₂ := S₁.image (fun d => p * d)
  have hunion : S₁ ∪ S₂ = Nat.divisors (p * (p * v)) := by
    ext x
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro (⟨hdvd, _⟩ | ⟨d, ⟨hdvd, _⟩, rfl⟩)
      · exact ⟨dvd_trans hdvd (dvd_mul_left (p * v) p), hppv_ne⟩
      · exact ⟨mul_dvd_mul_left p hdvd, hppv_ne⟩
    · rintro ⟨hdvd, _⟩
      by_cases hpx : p ∣ x
      · rcases hpx with ⟨d, rfl⟩
        right
        refine ⟨d, ⟨?_, hpv_ne⟩, rfl⟩
        exact (mul_dvd_mul_iff_left hp_ne).mp hdvd
      · left
        have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hpx).symm
        exact ⟨hcop.dvd_of_dvd_mul_left hdvd, hpv_ne⟩
  have hinter : S₁ ∩ S₂ = (Nat.divisors v).image (fun d => p * d) := by
    ext x
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdvd1, _⟩, ⟨d, ⟨_, _⟩, rfl⟩⟩
      refine ⟨d, ⟨?_, hv⟩, rfl⟩
      exact (mul_dvd_mul_iff_left hp_ne).mp hdvd1
    · rintro ⟨d, ⟨hdvd, _⟩, rfl⟩
      refine ⟨⟨mul_dvd_mul_left p hdvd, hpv_ne⟩, ⟨d, ⟨dvd_trans hdvd (dvd_mul_left v p), hpv_ne⟩, rfl⟩⟩
  have hinj : Function.Injective (fun d => p * d) := mul_right_injective₀ hp_ne
  have hcard_S₁ : S₁.card = (Nat.divisors (p * v)).card := rfl
  have hcard_S₂ : S₂.card = S₁.card := Finset.card_image_of_injective S₁ hinj
  have hcard_inter : (S₁ ∩ S₂).card = (Nat.divisors v).card := by
    rw [hinter, Finset.card_image_of_injective _ hinj]
  have hcard_union : (S₁ ∪ S₂).card = (Nat.divisors (p * (p * v))).card := by
    rw [hunion]
  have hsum := Finset.card_union_add_card_inter S₁ S₂
  rw [sigma_zero_eq_card_divisors, sigma_zero_eq_card_divisors, sigma_zero_eq_card_divisors]
  omega

/-- **Divisor Second-Difference Identity (`p ∣ u`)**:
If `p` is prime and `p ∣ u`, then `σ 0 (p * u) + σ 0 (u / p) = 2 * σ 0 u`. -/
lemma sigma_zero_mul_prime_add_div_prime {p u : ℕ} (hp : p.Prime) (hdvd : p ∣ u) :
    (σ 0) (p * u) + (σ 0) (u / p) = 2 * (σ 0) u := by
  rcases hdvd with ⟨v, rfl⟩
  rw [Nat.mul_div_cancel_left v hp.pos]
  exact sigma_zero_mul_prime_mul_prime_add p v hp

/-- **Universal Prime-Power Progression Identity for `σ 0`**:
For any prime `p`, any `r : ℕ`, and any `u : ℕ` with `p ^ r ∣ u`,
`σ 0 (u / p ^ r) + r * σ 0 (p * u) = (r + 1) * σ 0 u`. -/
theorem sigma_zero_div_prime_pow_add_mul {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ∀ {u : ℕ}, p ^ r ∣ u → (σ 0) (u / p ^ r) + r * (σ 0) (p * u) = (r + 1) * (σ 0) u := by
  induction r with
  | zero =>
    intro u _
    simp
  | succ r ih =>
    intro u hdvd
    have hp_dvd : p ∣ u := dvd_trans (by rw [pow_succ']; exact dvd_mul_right p (p ^ r)) hdvd
    have hpr_dvd : p ^ r ∣ (u / p) := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hk, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    have hih := ih hpr_dvd
    have hdiv : (u / p) / p ^ r = u / p ^ (r + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    have hmul : p * (u / p) = u := Nat.mul_div_cancel' hp_dvd
    rw [hdiv, hmul] at hih
    have hstep := sigma_zero_mul_prime_add_div_prime hp hp_dvd
    nlinarith

/-- For any non-lifting even witness `u = X - j` (`2 ∣ u`, `j + 3 ≤ σ 0 u`, `σ 0 (2 * u) ≤ 2 * j + 2`),
we have `4 ≤ σ 0 (u / 2)`. -/
lemma four_le_sigma_zero_div_two_of_nonlifting {u j : ℕ} (hu2 : 2 ∣ u)
    (hwit : j + 3 ≤ (σ 0) u) (hnonlift : (σ 0) (2 * u) ≤ 2 * j + 2) :
    4 ≤ (σ 0) (u / 2) := by
  have hsum := sigma_zero_mul_prime_add_div_prime Nat.prime_two hu2
  omega

/-- **Universal Affine-Linearity of `a ↦ σ 0 (p ^ a * z)`**:
For any prime `p`, any `a : ℕ`, and any `z : ℕ` (with zero coprimality assumptions),
`σ 0 (p ^ (a + 1) * z) + a * σ 0 z = (a + 1) * σ 0 (p * z)`. -/
theorem sigma_zero_pow_succ_add_mul {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ∀ z : ℕ, (σ 0) (p ^ (a + 1) * z) + a * (σ 0) z = (a + 1) * (σ 0) (p * z) := by
  induction a with
  | zero =>
    intro z
    simp
  | succ a ih =>
    intro z
    have hih := ih (p * z)
    have heq : p ^ (a + 1) * (p * z) = p ^ (a + 1 + 1) * z := by ring
    rw [heq] at hih
    have hstep := sigma_zero_mul_prime_mul_prime_add p z hp
    nlinarith

/-- **Universal Coprime-Free Prime-Power Identity**:
For any prime `p`, any `a : ℕ`, and any `z : ℕ` (with zero coprimality assumptions),
`a * σ 0 (p ^ (a + 1) * z) + σ 0 z = (a + 1) * σ 0 (p ^ a * z)`. -/
theorem mul_sigma_zero_pow_succ_add_eq {p : ℕ} (hp : p.Prime) (a z : ℕ) :
    a * (σ 0) (p ^ (a + 1) * z) + (σ 0) z = (a + 1) * (σ 0) (p ^ a * z) := by
  rcases a with _ | a
  · simp
  · have h1 := sigma_zero_pow_succ_add_mul hp a z
    have h2 := sigma_zero_pow_succ_add_mul hp (a + 1) z
    nlinarith

/-- For any natural number `z ≥ 2`, `2 ≤ σ 0 z`. -/
lemma two_le_sigma_zero_of_two_le {z : ℕ} (hz : 2 ≤ z) : 2 ≤ (σ 0) z := by
  rw [sigma_zero_eq_card_divisors]
  have hsub : ({1, z} : Finset ℕ) ⊆ Nat.divisors z := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    rcases hx with rfl | rfl
    · exact ⟨one_dvd z, by omega⟩
    · exact ⟨dvd_refl x, by omega⟩
  have hcard : ({1, z} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  have hle := Finset.card_le_card hsub
  omega

/-- **Universal Halving Witness Preservation (`4 ∣ u`)**:
If `1 ≤ i`, `4 ∣ u`, and `2 * i + 3 ≤ σ 0 u`, then `i + 3 ≤ σ 0 (u / 2)`. -/
theorem half_witness_of_four_dvd {u i : ℕ} (hi : 1 ≤ i) (h4 : 4 ∣ u)
    (hwit : 2 * i + 3 ≤ (σ 0) u) :
    i + 3 ≤ (σ 0) (u / 2) := by
  rcases h4 with ⟨z, rfl⟩
  have hz2 : 2 ≤ z := by
    by_contra hlt
    interval_cases z
    · simp at hwit
    · have : (σ 0) (4 * 1) = 3 := by decide
      omega
  have hz_tau : 2 ≤ (σ 0) z := two_le_sigma_zero_of_two_le hz2
  have hsum := sigma_zero_mul_prime_mul_prime_add 2 z Nat.prime_two
  have heq4 : 2 * (2 * z) = 4 * z := by ring
  have hdiv : (4 * z) / 2 = 2 * z := by omega
  rw [heq4] at hsum
  rw [hdiv]
  omega

/-- **Iterated `2`-Adic Halving Witness Preservation (`2 ^ (r + 1) ∣ u`)**:
For any `r : ℕ`, if `1 ≤ i`, `2 ^ (r + 1) ∣ u`, and `2 ^ r * i + 3 ≤ σ 0 u`, then
`i + 3 ≤ σ 0 (u / 2 ^ r)`. -/
theorem pow_two_div_witness_of_pow_two_dvd (r : ℕ) :
    ∀ {u i : ℕ}, 1 ≤ i → 2 ^ (r + 1) ∣ u → 2 ^ r * i + 3 ≤ (σ 0) u →
      i + 3 ≤ (σ 0) (u / 2 ^ r) := by
  induction r with
  | zero =>
    intro u i _ _ hwit
    simpa using hwit
  | succ r ih =>
    intro u i hi hdvd hwit
    have h4 : 4 ∣ u := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨2 ^ r * k, ?_⟩
      rw [hk]
      ring
    have hr_pos : 0 < 2 ^ r := by positivity
    have h2ri : 1 ≤ 2 ^ r * i := Nat.mul_pos hr_pos hi
    have hwit' : 2 * (2 ^ r * i) + 3 ≤ (σ 0) u := by
      have heq : 2 * (2 ^ r * i) = 2 ^ (r + 1) * i := by ring
      rw [heq]
      exact hwit
    have hhalf := half_witness_of_four_dvd h2ri h4 hwit'
    have hdvd' : 2 ^ (r + 1) ∣ (u / 2) := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have heq : 2 ^ (r + 2) * k = 2 * (2 ^ (r + 1) * k) := by ring
      rw [hk, heq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hih := ih hi hdvd' hhalf
    have hdiv : (u / 2) / 2 ^ r = u / 2 ^ (r + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rwa [hdiv] at hih

/-- **Quarter-Witness Preservation for `u % 8 = 4` (`i ≥ 4`)**:
If `4 ≤ i`, `u % 8 = 4`, and `4 * i + 3 ≤ σ 0 u`, then `i + 3 ≤ σ 0 (u / 4)`. -/
theorem quarter_witness_of_mod_eight_eq_four {u i : ℕ} (hi : 4 ≤ i) (hu : u % 8 = 4)
    (hwit : 4 * i + 3 ≤ (σ 0) u) :
    i + 3 ≤ (σ 0) (u / 4) := by
  have hv_odd : (u / 4) % 2 = 1 := by omega
  have h_eq : u = 4 * (u / 4) := by omega
  have hcop2 : Nat.Coprime 2 (u / 4) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop4 : Nat.Coprime 4 (u / 4) := hcop2.pow_left 2
  have h4_tau : (σ 0) 4 = 3 := by decide
  have htau_u : (σ 0) u = 3 * (σ 0) (u / 4) := by
    conv_lhs => rw [h_eq]
    rw [sigma_zero_mul_of_coprime hcop4, h4_tau]
  omega

/-- **Unconditional Quarter and Eighth Witness Descent for `4 ∣ j₁` (`16 ∣ n`)**:
If `16 ∣ n`, `8 ≤ j₁`, `j₁ < n / 2`, `j₁ ≠ 12`, `4 ∣ j₁`, and `j₁ + 3 ≤ σ 0 (n / 2 - j₁)`,
then `j₁ / 2 + 3 ≤ σ 0 (n / 4 - j₁ / 2)` and `j₁ / 4 + 3 ≤ σ 0 (n / 8 - j₁ / 4)`. -/
theorem quarter_and_eighth_witness_of_four_dvd {n j₁ : ℕ} (h16 : 16 ∣ n)
    (hj1_ge8 : 8 ≤ j₁) (hj1_lt : j₁ < n / 2) (hj1_ne12 : j₁ ≠ 12) (hj1_4 : 4 ∣ j₁)
    (hwit : j₁ + 3 ≤ (σ 0) (n / 2 - j₁)) :
    j₁ / 2 + 3 ≤ (σ 0) (n / 4 - j₁ / 2) ∧ j₁ / 4 + 3 ≤ (σ 0) (n / 8 - j₁ / 4) := by
  have hu4 : 4 ∣ (n / 2 - j₁) := by omega
  have hdiv2 : (n / 2 - j₁) / 2 = n / 4 - j₁ / 2 := by omega
  have hdiv4 : (n / 2 - j₁) / 4 = n / 8 - j₁ / 4 := by omega
  have hhalf : j₁ / 2 + 3 ≤ (σ 0) (n / 4 - j₁ / 2) := by
    rw [← hdiv2]
    exact half_witness_of_four_dvd (by omega) hu4 (by omega)
  refine ⟨hhalf, ?_⟩
  rw [← hdiv4]
  by_cases hu8 : 8 ∣ (n / 2 - j₁)
  · exact pow_two_div_witness_of_pow_two_dvd 2 (by omega) hu8 (by omega)
  · have hmod8 : (n / 2 - j₁) % 8 = 4 := by omega
    have hj1_ne8 : j₁ ≠ 8 := by omega
    exact quarter_witness_of_mod_eight_eq_four (by omega) hmod8 (by omega)

/-- **Quarter-Target Dichotomy for Even Half-Witnesses (`8 ∣ n`, `2 ∣ j₁`)**:
If `8 ∣ n`, `2 ≤ j₁`, `j₁ < n / 2`, `2 ∣ j₁`, and `j₁ + 3 ≤ σ 0 (n / 2 - j₁)`, then
`j₁ / 2 + 2 ≤ σ 0 (n / 4 - j₁ / 2)`, and either `n / 4 - j₁ / 2` is a witness for `n / 4`
(`j₁ / 2 + 3 ≤ σ 0 (n / 4 - j₁ / 2)`) or `j₁ % 4 = 2`, `σ 0 (n / 4 - j₁ / 2) = j₁ / 2 + 2`,
and `σ 0 (n / 2 - j₁) = j₁ + 4`. -/
theorem quarter_witness_or_singly_even_eq {n j₁ : ℕ} (h8 : 8 ∣ n)
    (hj1_ge2 : 2 ≤ j₁) (hj1_lt : j₁ < n / 2) (hj1_even : 2 ∣ j₁)
    (hwit : j₁ + 3 ≤ (σ 0) (n / 2 - j₁)) :
    j₁ / 2 + 3 ≤ (σ 0) (n / 4 - j₁ / 2) ∨
      (j₁ % 4 = 2 ∧ (σ 0) (n / 4 - j₁ / 2) = j₁ / 2 + 2 ∧ (σ 0) (n / 2 - j₁) = j₁ + 4) := by
  have hdiv2 : (n / 2 - j₁) / 2 = n / 4 - j₁ / 2 := by omega
  by_cases hj4 : 4 ∣ j₁
  · left
    rw [← hdiv2]
    exact half_witness_of_four_dvd (by omega) (by omega) (by omega)
  · have hj_mod4 : j₁ % 4 = 2 := by omega
    have hu_mod4 : (n / 2 - j₁) % 4 = 2 := by omega
    have hv_odd : ((n / 2 - j₁) / 2) % 2 = 1 := by omega
    have h_eq : n / 2 - j₁ = 2 * ((n / 2 - j₁) / 2) := by omega
    have hcop2 : Nat.Coprime 2 ((n / 2 - j₁) / 2) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have h2_tau : (σ 0) 2 = 2 := by decide
    have htau_u : (σ 0) (n / 2 - j₁) = 2 * (σ 0) (n / 4 - j₁ / 2) := by
      conv_lhs => rw [h_eq]
      rw [sigma_zero_mul_of_coprime hcop2, h2_tau, hdiv2]
    omega

/-- **Exact `j₁ = 8` Forcing when `64 ∣ (n - 16)`**:
If `36036000 < n`, `16 ∣ n`, `64 ∣ (n - 16)`, `8 ≤ j₁`, and `j₁` is the minimal half-witness
(`∀ 1 ≤ j < j₁, σ 0 (n / 2 - j) ≤ j + 2`), then `j₁ = 8`. -/
lemma minimal_half_witness_eq_eight_of_dvd_64 {n j₁ : ℕ} (hn : 36036000 < n) (h16 : 16 ∣ n)
    (h64 : 64 ∣ (n - 16)) (hj1_ge8 : 8 ≤ j₁)
    (hj1_min : ∀ j, 1 ≤ j → j < j₁ → (σ 0) (n / 2 - j) ≤ j + 2) :
    j₁ = 8 := by
  have hrem : (n / 2 - 1) % 32 + 4 ≤ 2 * (Nat.divisors 32).card := by
    have hcard : (Nat.divisors 32).card = 6 := by decide
    omega
  have hle := le_sub_one_mod_add_one_of_minimal_witness (by decide : 0 < 32) (by omega) hrem hj1_min
  omega

/-- **Exclusion of `512 ∣ (n - 16)`**:
In any counterexample `n > 36036000`, `¬ 512 ∣ (n - 16)`. -/
lemma not_dvd_512_sub_sixteen {n : ℕ} (hn : 36036000 < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    ¬ 512 ∣ (n - 16) := by
  intro h512
  have htau : 2 * (Nat.divisors 512).card ≤ (Nat.divisors (n - 16)).card :=
    two_mul_card_divisors_le (by decide : 0 < 512) h512 (by omega)
  have hcard : (Nat.divisors 512).card = 10 := by decide
  rw [← sigma_zero_eq_card_divisors (n - 16)] at htau
  have hall := h_all (n - 16) (by omega)
  omega

/-- **Complete Prime-Cofactor Structure of `n - 8` when `¬ 16 ∣ n`**:
If `36036000 < n`, `24 ∣ n`, `¬ 16 ∣ n`, and `∀ m < n, m + (σ 0) m ≤ n + 2`, then
`n % 64 = 56`, `((n - 8) / 16).Prime`, `σ 0 (n - 8) = 10`, and `σ 0 (n / 2 - 4) = 8`. -/
theorem prime_cofactor_sub_eight_of_not_dvd_16 {n : ℕ} (hn : 36036000 < n) (h24 : 24 ∣ n)
    (h16 : ¬ 16 ∣ n) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    n % 64 = 56 ∧ ((n - 8) / 16).Prime ∧ (σ 0) (n - 8) = 10 ∧ (σ 0) (n / 2 - 4) = 8 := by
  have hmod64 : n % 64 = 56 := mod_64_eq_56_of_not_dvd_16 h24 (by omega) h_all h16
  set M := (n - 8) / 16
  have h16_eq : 16 * M = n - 8 := by omega
  have hM_odd : M % 2 = 1 := by omega
  have hcop2 : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop16 : Nat.Coprime 16 M := hcop2.pow_left 4
  have htau16 : n + 3 ≤ 16 * M + 3 * (σ 0) 16 := by
    have h5 : (σ 0) 16 = 5 := by decide
    rw [h5, h16_eq]
    omega
  have hp : M.Prime := prime_cofactor_of_three_mul (by omega) (by omega) hcop16 htau16 h_all
  have htau_n8 : (σ 0) (n - 8) = 10 := by
    have heq : n - 8 = 16 * M := h16_eq.symm
    rw [heq, sigma_zero_mul_prime_of_lt (by decide) hp (by omega)]
    decide
  have htau_half4 : (σ 0) (n / 2 - 4) = 8 := by
    have heq : n / 2 - 4 = 8 * M := by omega
    rw [heq, sigma_zero_mul_prime_of_lt (by decide) hp (by omega)]
    decide
  exact ⟨hmod64, hp, htau_n8, htau_half4⟩

/-- **Prime-Cofactor Structure of `n - 16` for Exact 2-Powers `2 ^ a ∥ (n - 16)` (`6 ≤ a ≤ 8`)**:
If `36036000 < n`, `6 ≤ a`, `a ≤ 8`, `2 ^ a ∣ (n - 16)`, `¬ 2 ^ (a + 1) ∣ (n - 16)`, and
`∀ m < n, m + (σ 0) m ≤ n + 2`, then `((n - 16) / 2 ^ a).Prime` and
`σ 0 (n / 2 - 8) = 2 * a`. -/
theorem prime_cofactor_sub_sixteen_of_pow_two {n a : ℕ} (hn : 36036000 < n)
    (ha6 : 6 ≤ a) (ha8 : a ≤ 8) (hdvd : 2 ^ a ∣ (n - 16)) (hnot : ¬ 2 ^ (a + 1) ∣ (n - 16))
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    ((n - 16) / 2 ^ a).Prime ∧ (σ 0) (n / 2 - 8) = 2 * a := by
  interval_cases a
  · set M := (n - 16) / 64
    have h_eq : 64 * M = n - 16 := by
      change 2 ^ 6 ∣ (n - 16) at hdvd
      exact Nat.mul_div_cancel' hdvd
    have h_not2 : ¬ 128 ∣ (n - 16) := hnot
    have hcop2 : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop64 : Nat.Coprime 64 M := hcop2.pow_left 6
    have htau : n + 3 ≤ 64 * M + 3 * (σ 0) 64 := by
      have h7 : (σ 0) 64 = 7 := by decide
      rw [h7, h_eq]; omega
    have hp : M.Prime := prime_cofactor_of_three_mul (by omega) (by omega) hcop64 htau h_all
    refine ⟨hp, ?_⟩
    have heq2 : n / 2 - 8 = 32 * M := by omega
    rw [heq2, sigma_zero_mul_prime_of_lt (by decide) hp (by omega)]
    decide
  · set M := (n - 16) / 128
    have h_eq : 128 * M = n - 16 := by
      change 2 ^ 7 ∣ (n - 16) at hdvd
      exact Nat.mul_div_cancel' hdvd
    have h_not2 : ¬ 256 ∣ (n - 16) := hnot
    have hcop2 : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop128 : Nat.Coprime 128 M := hcop2.pow_left 7
    have htau : n + 3 ≤ 128 * M + 3 * (σ 0) 128 := by
      have h8 : (σ 0) 128 = 8 := by decide
      rw [h8, h_eq]; omega
    have hp : M.Prime := prime_cofactor_of_three_mul (by omega) (by omega) hcop128 htau h_all
    refine ⟨hp, ?_⟩
    have heq2 : n / 2 - 8 = 64 * M := by omega
    rw [heq2, sigma_zero_mul_prime_of_lt (by decide) hp (by omega)]
    decide
  · set M := (n - 16) / 256
    have h_eq : 256 * M = n - 16 := by
      change 2 ^ 8 ∣ (n - 16) at hdvd
      exact Nat.mul_div_cancel' hdvd
    have h_not2 : ¬ 512 ∣ (n - 16) := hnot
    have hcop2 : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop256 : Nat.Coprime 256 M := hcop2.pow_left 8
    have htau : n + 3 ≤ 256 * M + 3 * (σ 0) 256 := by
      have h9 : (σ 0) 256 = 9 := by decide
      rw [h9, h_eq]; omega
    have hp : M.Prime := prime_cofactor_of_three_mul (by omega) (by omega) hcop256 htau h_all
    refine ⟨hp, ?_⟩
    have heq2 : n / 2 - 8 = 128 * M := by omega
    rw [heq2, sigma_zero_mul_prime_of_lt (by decide) hp (by omega)]
    decide

/-- **Non-Square Divisor Parity Theorem**:
If `∀ d, d * d ≠ M`, then `2 ∣ (σ 0) M` (the divisors of `M` pair up via `d ↔ M / d`). -/
theorem even_sigma_zero_of_not_square {M : ℕ} (hnsq : ∀ d, d * d ≠ M) :
    2 ∣ (σ 0) M := by
  have hM_ne : M ≠ 0 := by
    intro rfl
    exact hnsq 0 rfl
  let S₁ := (Nat.divisors M).filter (fun d => d * d < M)
  let S₂ := S₁.image (fun d => M / d)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁
    rcases Finset.mem_image.mp hx₂ with ⟨d, hd, rfl⟩
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    have hmul : d * (M / d) = M := Nat.mul_div_cancel' hd.1.1
    nlinarith
  have hinj : Set.InjOn (fun d => M / d) S₁ := by
    intro d₁ hd₁ d₂ hd₂ hdiv
    have hd₁_div : d₁ ∈ Nat.divisors M := (Finset.mem_filter.mp hd₁).1
    have hd₂_div : d₂ ∈ Nat.divisors M := (Finset.mem_filter.mp hd₂).1
    have hd₁_m : d₁ ∣ M := (Nat.mem_divisors.mp hd₁_div).1
    have hd₂_m : d₂ ∣ M := (Nat.mem_divisors.mp hd₂_div).1
    have h1 : d₁ * (M / d₁) = M := Nat.mul_div_cancel' hd₁_m
    have h2 : d₂ * (M / d₂) = M := Nat.mul_div_cancel' hd₂_m
    have hq_pos : 0 < M / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM_ne) hd₁_m)
      (Nat.pos_of_mem_divisors hd₁_div)
    nlinarith
  have hunion : S₁ ∪ S₂ = Nat.divisors M := by
    ext x
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro (⟨⟨hdvd, _⟩, _⟩ | ⟨d, ⟨⟨hdvd, _⟩, _⟩, rfl⟩)
      · exact ⟨hdvd, hM_ne⟩
      · exact ⟨Nat.div_dvd_of_dvd hdvd, hM_ne⟩
    · rintro ⟨hdvd, _⟩
      by_cases hlt : x * x < M
      · exact Or.inl ⟨⟨hdvd, hM_ne⟩, hlt⟩
      · right
        have hgt : M < x * x := by
          have hne := hnsq x
          omega
        refine ⟨M / x, ⟨⟨Nat.div_dvd_of_dvd hdvd, hM_ne⟩, ?_⟩, ?_⟩
        · have hmul : x * (M / x) = M := Nat.mul_div_cancel' hdvd
          have hlt_x : M / x < x := by nlinarith
          have hpos : 0 < M / x :=
            Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM_ne) hdvd) (by nlinarith)
          nlinarith
        · exact Nat.div_div_self hdvd hM_ne
  have hcard₂ : S₂.card = S₁.card := Finset.card_image_of_injOn hinj
  have hcard : (Nat.divisors M).card = 2 * S₁.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard₂]
    ring
  rw [sigma_zero_eq_card_divisors, hcard]
  exact dvd_mul_right 2 S₁.card

/-- Any `M` with `M % 3 = 2 ∨ M % 4 = 2 ∨ M % 4 = 3` is not a square, hence `2 ∣ (σ 0) M`. -/
lemma even_sigma_zero_of_mod_three_or_four {M : ℕ}
    (hmod : M % 3 = 2 ∨ M % 4 = 2 ∨ M % 4 = 3) :
    2 ∣ (σ 0) M := by
  apply even_sigma_zero_of_not_square
  intro d heq
  rcases hmod with h3 | h4 | h4
  · have h := congr_arg (· % 3) heq
    rw [Nat.mul_mod] at h
    have : d % 3 < 3 := Nat.mod_lt d (by decide)
    interval_cases d % 3 <;> omega
  · have h := congr_arg (· % 4) heq
    rw [Nat.mul_mod] at h
    have : d % 4 < 4 := Nat.mod_lt d (by decide)
    interval_cases d % 4 <;> omega
  · have h := congr_arg (· % 4) heq
    rw [Nat.mul_mod] at h
    have : d % 4 < 4 := Nat.mod_lt d (by decide)
    interval_cases d % 4 <;> omega

/-- **Elimination of `j = 14` (`σ 0 (n / 2 - 14) ≤ 16`) when `¬ 2401 ∣ (n - 28)`**:
If `36036000 < n`, `16 ∣ n`, `3 ∣ n`, `7 ∣ n`, `¬ 2401 ∣ (n - 28)`, and
`∀ m < n, m + (σ 0) m ≤ n + 2`, then `σ 0 (n / 2 - 14) ≤ 16`. -/
theorem sigma_zero_half_sub_fourteen_le {n : ℕ} (hn : 36036000 < n) (h16 : 16 ∣ n)
    (h3 : 3 ∣ n) (h7 : 7 ∣ n) (h2401 : ¬ 2401 ∣ (n - 28))
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (σ 0) (n / 2 - 14) ≤ 16 := by
  have hall28 := h_all (n - 28) (by omega)
  have htau28 : (σ 0) (n - 28) ≤ 30 := by omega
  clear h_all hall28
  set v := (n - 28) / 4
  have hv_odd : v % 2 = 1 := by omega
  have hcop4 : Nat.Coprime 4 v := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
  have hcop2 : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have heq4 : n - 28 = 4 * v := by omega
  have heq2 : n / 2 - 14 = 2 * v := by omega
  have h4_tau : (σ 0) 4 = 3 := by decide
  have h2_tau : (σ 0) 2 = 2 := by decide
  rw [heq4, sigma_zero_mul_of_coprime hcop4, h4_tau] at htau28
  rw [heq2, sigma_zero_mul_of_coprime hcop2, h2_tau]
  by_cases h49 : 49 ∣ v
  · by_cases h343 : 343 ∣ v
    · set M := v / 343
      have h_eq : v = 343 * M := by omega
      have hnot7 : ¬ 7 ∣ M := by omega
      have hcop7 : Nat.Coprime 7 M := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hnot7
      have hcop343 : Nat.Coprime 343 M := hcop7.pow_left 3
      have h343_tau : (σ 0) 343 = 4 := by decide
      rw [h_eq, sigma_zero_mul_of_coprime hcop343, h343_tau] at htau28 ⊢
      omega
    · set M := v / 49
      have h_eq : v = 49 * M := by omega
      have hnot7 : ¬ 7 ∣ M := by omega
      have hcop7 : Nat.Coprime 7 M := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hnot7
      have hcop49 : Nat.Coprime 49 M := hcop7.pow_left 2
      have h49_tau : (σ 0) 49 = 3 := by decide
      have hmod3 : M % 3 = 2 := by
        clear h16 h7 h2401 htau28 hv_odd h49 h343 hnot7
        omega
      have heven : 2 ∣ (σ 0) M := even_sigma_zero_of_mod_three_or_four (Or.inl hmod3)
      rw [h_eq, sigma_zero_mul_of_coprime hcop49, h49_tau] at htau28 ⊢
      omega
  · set M := v / 7
    have h_eq : v = 7 * M := by omega
    have hnot7 : ¬ 7 ∣ M := by omega
    have hcop7 : Nat.Coprime 7 M := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr hnot7
    have h7_tau : (σ 0) 7 = 2 := by decide
    have hmod3 : M % 3 = 2 := by
      clear h16 h7 h2401 htau28 hv_odd h49 hnot7
      omega
    have heven : 2 ∣ (σ 0) M := even_sigma_zero_of_mod_three_or_four (Or.inl hmod3)
    rw [h_eq, sigma_zero_mul_of_coprime hcop7, h7_tau] at htau28 ⊢
    omega

/-- **Elimination of `j = 22` (`σ 0 (n / 2 - 22) ≤ 24`) when `¬ 121 ∣ (n - 44)`**:
If `36036000 < n`, `16 ∣ n`, `3 ∣ n`, `11 ∣ n`, `¬ 121 ∣ (n - 44)`, and
`∀ m < n, m + (σ 0) m ≤ n + 2`, then `σ 0 (n / 2 - 22) ≤ 24`. -/
theorem sigma_zero_half_sub_twentytwo_le {n : ℕ} (hn : 36036000 < n) (h16 : 16 ∣ n)
    (h3 : 3 ∣ n) (h11 : 11 ∣ n) (h121 : ¬ 121 ∣ (n - 44))
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (σ 0) (n / 2 - 22) ≤ 24 := by
  have hall44 := h_all (n - 44) (by omega)
  have htau44 : (σ 0) (n - 44) ≤ 46 := by omega
  clear h_all hall44
  set M := (n - 44) / 44
  have h_eq : n - 44 = 44 * M := by omega
  have h_eq2 : n / 2 - 22 = 22 * M := by omega
  have hcop2 : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop11 : Nat.Coprime 11 M := (by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr (by omega)
  have hcop44 : Nat.Coprime 44 M := (hcop2.pow_left 2).mul_left hcop11
  have hcop22 : Nat.Coprime 22 M := hcop2.mul_left hcop11
  have h44_tau : (σ 0) 44 = 6 := by decide
  have h22_tau : (σ 0) 22 = 4 := by decide
  have hmod3 : M % 3 = 2 := by
    clear h16 h11 h121 htau44
    omega
  have heven : 2 ∣ (σ 0) M := even_sigma_zero_of_mod_three_or_four (Or.inl hmod3)
  rw [h_eq, sigma_zero_mul_of_coprime hcop44, h44_tau] at htau44
  rw [h_eq2, sigma_zero_mul_of_coprime hcop22, h22_tau]
  omega

/-- **Quarter-Witness Upgrade for Non-Square `n / 4 - j₁ / 2`**:
If `8 ∣ n`, `2 ≤ j₁`, `j₁ < n / 2`, `2 ∣ j₁`, `j₁ + 3 ≤ σ 0 (n / 2 - j₁)`, and
`∀ d, d * d ≠ n / 4 - j₁ / 2`, then `j₁ / 2 + 3 ≤ σ 0 (n / 4 - j₁ / 2)`. -/
theorem quarter_witness_of_not_square {n j₁ : ℕ} (h8 : 8 ∣ n)
    (hj1_ge2 : 2 ≤ j₁) (hj1_lt : j₁ < n / 2) (hj1_even : 2 ∣ j₁)
    (hwit : j₁ + 3 ≤ (σ 0) (n / 2 - j₁))
    (hnsq : ∀ d, d * d ≠ n / 4 - j₁ / 2) :
    j₁ / 2 + 3 ≤ (σ 0) (n / 4 - j₁ / 2) := by
  rcases quarter_witness_or_singly_even_eq h8 hj1_ge2 hj1_lt hj1_even hwit with
    hw | ⟨hj_mod4, htau_q, _⟩
  · exact hw
  · have heven : 2 ∣ (σ 0) (n / 4 - j₁ / 2) := even_sigma_zero_of_not_square hnsq
    omega

/-- **Unconditional Quarter-Witness Preservation for `j₁ % 8 ≠ 6` (`16 ∣ n`)**:
If `16 ∣ n`, `2 ≤ j₁`, `j₁ < n / 2`, `2 ∣ j₁`, `j₁ % 8 ≠ 6`, and `j₁ + 3 ≤ σ 0 (n / 2 - j₁)`,
then `j₁ / 2 + 3 ≤ σ 0 (n / 4 - j₁ / 2)`. -/
theorem quarter_witness_of_mod_eight_ne_six {n j₁ : ℕ} (h16 : 16 ∣ n)
    (hj1_ge2 : 2 ≤ j₁) (hj1_lt : j₁ < n / 2) (hj1_even : 2 ∣ j₁) (hj1_mod8 : j₁ % 8 ≠ 6)
    (hwit : j₁ + 3 ≤ (σ 0) (n / 2 - j₁)) :
    j₁ / 2 + 3 ≤ (σ 0) (n / 4 - j₁ / 2) := by
  have h8 : 8 ∣ n := dvd_trans (by decide : 8 ∣ 16) h16
  rcases quarter_witness_or_singly_even_eq h8 hj1_ge2 hj1_lt hj1_even hwit with
    hw | ⟨hj_mod4, htau_q, _⟩
  · exact hw
  · have hmod4 : (n / 4 - j₁ / 2) % 4 = 3 := by omega
    have heven : 2 ∣ (σ 0) (n / 4 - j₁ / 2) :=
      even_sigma_zero_of_mod_three_or_four (Or.inr (Or.inr hmod4))
    omega

/-- **Unified Non-Square Cofactor Bound (`σ 0 M ≤ 4` and `σ 0 (n / 2 - j) ≤ 4 * σ 0 j`)**:
For any `1 ≤ j` with `2 * j < n`, if `n - 2 * j = (2 * j) * M` and `n / 2 - j = j * M` with
`Nat.Coprime (2 * j) M`, `2 ∣ (σ 0) M`, `2 * j + 3 ≤ 6 * (σ 0) (2 * j)`, and
`∀ m < n, m + (σ 0) m ≤ n + 2`, then `(σ 0) M ≤ 4` and `(σ 0) (n / 2 - j) ≤ 4 * (σ 0) j`.
Moreover, if `j + 3 ≤ (σ 0) (n / 2 - j)`, then `(σ 0) M = 4`,
`(σ 0) (n / 2 - j) = 4 * (σ 0) j`, and `4 * (σ 0) (2 * j) ≤ 2 * j + 2`. -/
theorem sigma_zero_cofactor_le_four_of_even {n j M : ℕ} (hj : 1 ≤ j) (h2j_lt : 2 * j < n)
    (heq_n : n - 2 * j = (2 * j) * M) (heq_half : n / 2 - j = j * M)
    (hcop : Nat.Coprime (2 * j) M) (heven : 2 ∣ (σ 0) M)
    (h6 : 2 * j + 3 ≤ 6 * (σ 0) (2 * j))
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (σ 0) M ≤ 4 ∧ (σ 0) (n / 2 - j) ≤ 4 * (σ 0) j ∧
      (j + 3 ≤ (σ 0) (n / 2 - j) →
        (σ 0) M = 4 ∧ (σ 0) (n / 2 - j) = 4 * (σ 0) j ∧ 4 * (σ 0) (2 * j) ≤ 2 * j + 2) := by
  have hall := h_all (n - 2 * j) (by omega)
  have htau_n : (σ 0) (n - 2 * j) ≤ 2 * j + 2 := by omega
  have hcop_j : Nat.Coprime j M := hcop.of_dvd_left (dvd_mul_left j 2)
  rw [heq_n, sigma_zero_mul_of_coprime hcop] at htau_n
  have hM_lt6 : (σ 0) M < 6 := by nlinarith
  have hM_le4 : (σ 0) M ≤ 4 := by omega
  have htau_half : (σ 0) (n / 2 - j) = (σ 0) j * (σ 0) M := by
    rw [heq_half, sigma_zero_mul_of_coprime hcop_j]
  have hle_half : (σ 0) (n / 2 - j) ≤ 4 * (σ 0) j := by nlinarith
  refine ⟨hM_le4, hle_half, fun hwit => ?_⟩
  have h2_le : 2 * (σ 0) j ≤ j + 2 := two_mul_sigma_zero_le_add_two hj
  have hM_gt2 : 2 < (σ 0) M := by nlinarith
  have hM_eq4 : (σ 0) M = 4 := by omega
  refine ⟨hM_eq4, by nlinarith, by nlinarith⟩

/-- **Universal Square-Root Divisor Bound (`σ 0 m ≤ 2 * Nat.sqrt m`)**:
For every natural number `m`, `(σ 0) m ≤ 2 * Nat.sqrt m`. -/
theorem sigma_zero_le_two_mul_sqrt (m : ℕ) : (σ 0) m ≤ 2 * Nat.sqrt m := by
  by_cases hm : m = 0
  · subst hm; simp
  let S₁ := (Nat.divisors m).filter (fun d => d * d ≤ m)
  let S₂ := S₁.image (fun d => m / d)
  have hsub_union : Nat.divisors m ⊆ S₁ ∪ S₂ := by
    intro x hx
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    by_cases hle : x * x ≤ m
    · exact Or.inl ⟨hx, hle⟩
    · right
      have hgt : m < x * x := by omega
      have hdvd : x ∣ m := (Nat.mem_divisors.mp hx).1
      refine ⟨m / x, ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm⟩, ?_⟩,
        Nat.div_div_self hdvd hm⟩
      have hmul : x * (m / x) = m := Nat.mul_div_cancel' hdvd
      have hlt_x : m / x < x := by nlinarith
      have hpos : 0 < m / x :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd) (by nlinarith)
      nlinarith
  have hsub_Icc : S₁ ⊆ Finset.Icc 1 (Nat.sqrt m) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_mem_divisors hd.1, Nat.le_sqrt.mpr hd.2⟩
  have hcard₁ : S₁.card ≤ Nat.sqrt m := by
    have hle := Finset.card_le_card hsub_Icc
    rw [Nat.card_Icc] at hle
    omega
  have hcard₂ : S₂.card ≤ S₁.card := Finset.card_image_le
  have hcard_m : (Nat.divisors m).card ≤ S₁.card + S₂.card :=
    le_trans (Finset.card_le_card hsub_union) (Finset.card_union_le S₁ S₂)
  rw [sigma_zero_eq_card_divisors]
  omega

/-- **Unconditional Upper Bound for `j + 3 ≤ 4 * σ 0 g` (`g ≤ j ⟹ g ≤ 24 ∧ j ≤ 29`)**:
For any natural numbers `g ≤ j` with `j + 3 ≤ 4 * (σ 0) g`, we have `g ≤ 24` and `j ≤ 29`. -/
theorem le_twentyfour_of_le_four_mul_sigma_zero {g j : ℕ} (hgj : g ≤ j)
    (hle : j + 3 ≤ 4 * (σ 0) g) :
    g ≤ 24 ∧ j ≤ 29 := by
  have hsqrt := sigma_zero_le_two_mul_sqrt g
  have hsq : Nat.sqrt g * Nat.sqrt g ≤ g := Nat.sqrt_le g
  have hsqrt_lt : Nat.sqrt g < 8 := by nlinarith
  have hg_lt : g < 64 := by
    by_contra hge
    have : 8 ≤ Nat.sqrt g := Nat.le_sqrt.mpr (by omega)
    omega
  have hg_le24 : g ≤ 24 := by
    by_contra hgt
    have hcheck : ∀ x < 64, 24 < x → 4 * (Nat.divisors x).card < x + 3 := by decide
    have hlt := hcheck g hg_lt (by omega)
    rw [← sigma_zero_eq_card_divisors g] at hlt
    omega
  have hmax : (σ 0) g ≤ 8 := by
    have hcheck : ∀ x ≤ 24, (Nat.divisors x).card ≤ 8 := by decide
    have hle8 := hcheck g hg_le24
    rwa [← sigma_zero_eq_card_divisors g] at hle8
  exact ⟨hg_le24, by omega⟩

/-- **Complete Unconditional Classification of Non-Lifting Semiprime Half-Witness Pairs `(j, g)`**:
For any natural numbers `1 ≤ g ≤ j` with `g ∣ j`, `j + 3 ≤ 4 * (σ 0) g`, and
`4 * (σ 0) (2 * g) ≤ 2 * j + 2`, we have
`(j = 8 ∧ g = 4) ∨ (j = 12 ∧ g = 6) ∨ (j = 16 ∧ g = 16) ∨
 (j = 18 ∧ g = 18) ∨ (j = 20 ∧ g = 20) ∨ (j = 24 ∧ g = 24)`. -/
theorem mem_semiprime_half_witness_pairs {g j : ℕ} (hg : 1 ≤ g) (hgj : g ≤ j) (hdvd : g ∣ j)
    (hwit : j + 3 ≤ 4 * (σ 0) g) (hnonlift : 4 * (σ 0) (2 * g) ≤ 2 * j + 2) :
    (j = 8 ∧ g = 4) ∨ (j = 12 ∧ g = 6) ∨ (j = 16 ∧ g = 16) ∨
      (j = 18 ∧ g = 18) ∨ (j = 20 ∧ g = 20) ∨ (j = 24 ∧ g = 24) := by
  obtain ⟨hg24, hj29⟩ := le_twentyfour_of_le_four_mul_sigma_zero hgj hwit
  rw [sigma_zero_eq_card_divisors] at hwit hnonlift
  have hmod : j % g = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hcheck : ∀ j ∈ List.range 30, ∀ g ∈ List.range 25, 1 ≤ g → g ≤ j → j % g = 0 →
      j + 3 ≤ 4 * (Nat.divisors g).card → 4 * (Nat.divisors (2 * g)).card ≤ 2 * j + 2 →
      ((j = 8 ∧ g = 4) ∨ (j = 12 ∧ g = 6) ∨ (j = 16 ∧ g = 16) ∨
        (j = 18 ∧ g = 18) ∨ (j = 20 ∧ g = 20) ∨ (j = 24 ∧ g = 24)) := by
    decide
  exact hcheck j (List.mem_range.mpr (by omega)) g (List.mem_range.mpr (by omega))
    hg hgj hmod hwit hnonlift

/-- **Sub-Sqrt Divisor Bound at `n - 2 * j₁`**:
If `1 ≤ j₁`, `2 * j₁ < n`, `∀ m < n, m + (σ 0) m ≤ n + 2`, and `L ∣ (n - 2 * j₁)` satisfies
`L * L < n - 2 * j₁`, then `(σ 0) L ≤ j₁ + 1`. -/
lemma sigma_zero_le_add_one_of_dvd_sub_two_mul {n j₁ L : ℕ} (hj₁ : 1 ≤ j₁) (h2j_lt : 2 * j₁ < n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hL_pos : 0 < L) (hL_dvd : L ∣ (n - 2 * j₁)) (hL_sq : L * L < n - 2 * j₁) :
    (σ 0) L ≤ j₁ + 1 := by
  have htau : 2 * (Nat.divisors L).card ≤ (Nat.divisors (n - 2 * j₁)).card :=
    two_mul_card_divisors_le hL_pos hL_dvd hL_sq
  rw [← sigma_zero_eq_card_divisors L, ← sigma_zero_eq_card_divisors (n - 2 * j₁)] at htau
  have hall := h_all (n - 2 * j₁) (by omega)
  omega

/-- For any `a : ℕ`, `(σ 0) (2 ^ a) = a + 1`. -/
lemma sigma_zero_pow_two (a : ℕ) : (σ 0) (2 ^ a) = a + 1 := by
  rcases a with _ | a
  · decide
  · have h1 := sigma_zero_pow_succ_add_mul Nat.prime_two a 1
    have h2 : (σ 0) 2 = 2 := by decide
    have h0 : (σ 0) 1 = 1 := by decide
    simp only [mul_one] at h1
    rw [h2, h0] at h1
    omega

/-- **Exact `2`-Adic Odd-Quotient Sandwich for Half-Witnesses**:
If `1 ≤ j₁`, `n - 2 * j₁ = 2 ^ (a + 1) * w₀` and `n / 2 - j₁ = 2 ^ a * w₀` with `w₀` odd
(`w₀ % 2 = 1`), `j₁ + 3 ≤ (σ 0) (n / 2 - j₁)`, and `∀ m < n, m + (σ 0) m ≤ n + 2`
(with `2 * j₁ < n`), then
`(σ 0) (n / 2 - j₁) = (a + 1) * (σ 0) w₀`, `(σ 0) (n - 2 * j₁) = (a + 2) * (σ 0) w₀`,
`j₁ + 3 ≤ (a + 1) * (σ 0) w₀`, and `(a + 2) * (σ 0) w₀ ≤ 2 * j₁ + 2`. -/
theorem odd_quotient_sandwich_of_pow_two {n j₁ a w₀ : ℕ} (hj₁ : 1 ≤ j₁) (h2j_lt : 2 * j₁ < n)
    (heq_n : n - 2 * j₁ = 2 ^ (a + 1) * w₀) (heq_half : n / 2 - j₁ = 2 ^ a * w₀)
    (hw_odd : w₀ % 2 = 1) (hwit : j₁ + 3 ≤ (σ 0) (n / 2 - j₁))
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (σ 0) (n / 2 - j₁) = (a + 1) * (σ 0) w₀ ∧
      (σ 0) (n - 2 * j₁) = (a + 2) * (σ 0) w₀ ∧
      j₁ + 3 ≤ (a + 1) * (σ 0) w₀ ∧
      (a + 2) * (σ 0) w₀ ≤ 2 * j₁ + 2 := by
  have hcop2 : Nat.Coprime 2 w₀ := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop_a : Nat.Coprime (2 ^ a) w₀ := hcop2.pow_left a
  have hcop_a1 : Nat.Coprime (2 ^ (a + 1)) w₀ := hcop2.pow_left (a + 1)
  have h1 : (σ 0) (n / 2 - j₁) = (a + 1) * (σ 0) w₀ := by
    rw [heq_half, sigma_zero_mul_of_coprime hcop_a, sigma_zero_pow_two]
  have h2 : (σ 0) (n - 2 * j₁) = (a + 2) * (σ 0) w₀ := by
    rw [heq_n, sigma_zero_mul_of_coprime hcop_a1, sigma_zero_pow_two]
  have hall := h_all (n - 2 * j₁) (by omega)
  exact ⟨h1, h2, by omega, by omega⟩

/-- **Universal Submultiplicativity of the Divisor Function (`σ 0 (a * b) ≤ σ 0 a * σ 0 b`)**:
For any natural numbers `a` and `b`, `(σ 0) (a * b) ≤ (σ 0) a * (σ 0) b`. -/
theorem sigma_zero_mul_le (a b : ℕ) : (σ 0) (a * b) ≤ (σ 0) a * (σ 0) b := by
  have hsub : Nat.divisors (a * b) ⊆
      (Nat.divisors a ×ˢ Nat.divisors b).image (fun p : ℕ × ℕ => p.1 * p.2) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdvd, hab_ne⟩ := hd
    have ha_ne : a ≠ 0 := left_ne_zero_of_mul hab_ne
    have hb_ne : b ≠ 0 := right_ne_zero_of_mul hab_ne
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
    rw [Finset.mem_image]
    refine ⟨(d₁, d₂), ?_, rfl⟩
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨hd₁, ha_ne⟩, ⟨hd₂, hb_ne⟩⟩
  have hcard1 : (Nat.divisors (a * b)).card ≤
      ((Nat.divisors a ×ˢ Nat.divisors b).image (fun p : ℕ × ℕ => p.1 * p.2)).card :=
    Finset.card_le_card hsub
  have hcard2 : ((Nat.divisors a ×ˢ Nat.divisors b).image (fun p : ℕ × ℕ => p.1 * p.2)).card ≤
      (Nat.divisors a).card * (Nat.divisors b).card := by
    simpa [Finset.card_product] using
      (Finset.card_image_le (s := Nat.divisors a ×ˢ Nat.divisors b)
        (f := fun p : ℕ × ℕ => p.1 * p.2))
  rw [sigma_zero_eq_card_divisors, sigma_zero_eq_card_divisors, sigma_zero_eq_card_divisors]
  exact le_trans hcard1 hcard2

/-- **Composite Cofactor Theorem for Witnesses (`3 ≤ σ 0 M`)**:
If `g ≤ j`, `j + 3 ≤ (σ 0) (g * M)`, then `3 ≤ (σ 0) M` (so `M` is composite). -/
theorem three_le_sigma_zero_of_witness_mul {g j M : ℕ} (hgj : g ≤ j)
    (hwit : j + 3 ≤ (σ 0) (g * M)) :
    3 ≤ (σ 0) M := by
  have hg_pos : 1 ≤ g := by
    rcases eq_or_ne g 0 with rfl | hne
    · simp only [zero_mul] at hwit
      have h0 : (σ 0) 0 = 0 := by decide
      omega
    · omega
  have hmul : (σ 0) (g * M) ≤ (σ 0) g * (σ 0) M := sigma_zero_mul_le g M
  have hg2 : 2 * (σ 0) g ≤ g + 2 := two_mul_sigma_zero_le_add_two hg_pos
  by_contra hlt
  have hM_le : (σ 0) M ≤ 2 := by omega
  have hprod : (σ 0) g * (σ 0) M ≤ (σ 0) g * 2 := Nat.mul_le_mul_left ((σ 0) g) hM_le
  omega

/-- **Four-Divisor Cofactor Theorem for Non-Square Witnesses (`4 ≤ σ 0 M`)**:
If `g ≤ j`, `j + 3 ≤ (σ 0) (g * M)`, and `∀ d, d * d ≠ M`, then `4 ≤ (σ 0) M`. -/
theorem four_le_sigma_zero_of_witness_mul_not_square {g j M : ℕ} (hgj : g ≤ j)
    (hwit : j + 3 ≤ (σ 0) (g * M)) (hnsq : ∀ d, d * d ≠ M) :
    4 ≤ (σ 0) M := by
  have h3 : 3 ≤ (σ 0) M := three_le_sigma_zero_of_witness_mul hgj hwit
  have heven : 2 ∣ (σ 0) M := even_sigma_zero_of_not_square hnsq
  omega

/-- **Universal GCD Cofactor Coprimality & Decomposition Theorem**:
For any `1 ≤ j < x`, let `g = Nat.gcd x j` and `M = (x - j) / g`. Then:
1. `1 ≤ g`, `g ≤ j`, `g ∣ x`, `g ∣ j`, and `g * M = x - j`.
2. `M + j / g = x / g`.
3. `Nat.Coprime (x / g) (j / g)`, `Nat.Coprime (x / g) M`, and `Nat.Coprime (j / g) M`. -/
theorem gcd_cofactor_decomposition {x j : ℕ} (hj : 1 ≤ j) (hjx : j < x) :
    let g := Nat.gcd x j
    let M := (x - j) / g
    1 ≤ g ∧ g ≤ j ∧ g ∣ x ∧ g ∣ j ∧ g * M = x - j ∧
      M + j / g = x / g ∧
      Nat.Coprime (x / g) (j / g) ∧
      Nat.Coprime (x / g) M ∧
      Nat.Coprime (j / g) M := by
  intro g M
  have hg_dvd_x : g ∣ x := Nat.gcd_dvd_left x j
  have hg_dvd_j : g ∣ j := Nat.gcd_dvd_right x j
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x hj
  have hg_le_j : g ≤ j := Nat.le_of_dvd hj hg_dvd_j
  have hg_dvd_sub : g ∣ x - j := Nat.dvd_sub hg_dvd_x hg_dvd_j
  have hgM : g * M = x - j := Nat.mul_div_cancel' hg_dvd_sub
  have hgx : g * (x / g) = x := Nat.mul_div_cancel' hg_dvd_x
  have hgj : g * (j / g) = j := Nat.mul_div_cancel' hg_dvd_j
  have hadd : M + j / g = x / g := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    rw [Nat.mul_add, hgM, hgj, hgx]
    omega
  have hcop_xj : Nat.Coprime (x / g) (j / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_jM : Nat.Coprime (j / g) M := by
    rw [Nat.Coprime] at hcop_xj ⊢
    rw [← hadd, Nat.gcd_add_self_left] at hcop_xj
    rwa [Nat.gcd_comm]
  have hcop_xM : Nat.Coprime (x / g) M := by
    rw [Nat.Coprime] at hcop_jM ⊢
    rw [← hadd, add_comm, Nat.gcd_add_self_left]
    exact hcop_jM
  exact ⟨hg_pos, hg_le_j, hg_dvd_x, hg_dvd_j, hgM, hadd, hcop_xj, hcop_xM, hcop_jM⟩

/-- **Exact Valuation-Matching Theorem for Cofactor Prime Divisors**:
For any `1 ≤ j < x`, let `g = Nat.gcd x j` and `M = (x - j) / g`.
If a prime `p` divides `M`, then for every `r : ℕ`, `p ^ r ∣ x ↔ p ^ r ∣ j`
(and both are equivalent to `p ^ r ∣ g`).
Equivalently, if `p ^ r ∣ x` and `¬ (p ^ r ∣ j)` (or vice versa), then `Nat.Coprime p M`. -/
theorem prime_pow_dvd_iff_of_dvd_cofactor {x j p : ℕ} (hj : 1 ≤ j) (hjx : j < x)
    (hp : Nat.Prime p) (hpM : p ∣ (x - j) / Nat.gcd x j) (r : ℕ) :
    (p ^ r ∣ x ↔ p ^ r ∣ Nat.gcd x j) ∧ (p ^ r ∣ j ↔ p ^ r ∣ Nat.gcd x j) := by
  obtain ⟨_, _, hg_dvd_x, hg_dvd_j, _, _, _, hcop_xM, hcop_jM⟩ :=
    gcd_cofactor_decomposition hj hjx
  set g := Nat.gcd x j
  set M := (x - j) / g
  have hnot_xg : ¬ (p ∣ x / g) := by
    intro hpx
    have hdvd1 : p ∣ 1 := hcop_xM.gcd_eq_one ▸ Nat.dvd_gcd hpx hpM
    exact hp.not_dvd_one hdvd1
  have hnot_jg : ¬ (p ∣ j / g) := by
    intro hpj
    have hdvd1 : p ∣ 1 := hcop_jM.gcd_eq_one ▸ Nat.dvd_gcd hpj hpM
    exact hp.not_dvd_one hdvd1
  have hcop_px : Nat.Coprime (p ^ r) (x / g) := (hp.coprime_iff_not_dvd.mpr hnot_xg).pow_left r
  have hcop_pj : Nat.Coprime (p ^ r) (j / g) := (hp.coprime_iff_not_dvd.mpr hnot_jg).pow_left r
  have hgx : (x / g) * g = x := Nat.div_mul_cancel hg_dvd_x
  have hgj : (j / g) * g = j := Nat.div_mul_cancel hg_dvd_j
  refine ⟨⟨fun h => ?_, fun h => dvd_trans h hg_dvd_x⟩,
    ⟨fun h => ?_, fun h => dvd_trans h hg_dvd_j⟩⟩
  · rw [← hgx] at h
    exact hcop_px.dvd_of_dvd_mul_left h
  · rw [← hgj] at h
    exact hcop_pj.dvd_of_dvd_mul_left h

/-- Helper: for every `a : ℕ`, `a + 1 ≤ 2 ^ a` and `2 * a ≤ 2 ^ a`. -/
lemma add_one_le_two_pow_and_two_mul_le (a : ℕ) : a + 1 ≤ 2 ^ a ∧ 2 * a ≤ 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ]
    omega

/-- **Universal Sub-Sqrt Halving Inequality**:
For any `a, i₀, t : ℕ` with `i₀ % 2 = 1`, if `2 ^ a * i₀ + 3 ≤ 2 * (a + 1) * t`, then
`i₀ + 3 ≤ 2 * t`. -/
theorem odd_sub_sqrt_halving {a i₀ t : ℕ} (hi_odd : i₀ % 2 = 1)
    (hle : 2 ^ a * i₀ + 3 ≤ 2 * (a + 1) * t) :
    i₀ + 3 ≤ 2 * t := by
  obtain ⟨ha1, ha2⟩ := add_one_le_two_pow_and_two_mul_le a
  have hi_pos : 1 ≤ i₀ := by omega
  by_contra hlt
  have h2t_le : 2 * t ≤ i₀ + 1 := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha1
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hi_pos
  rw [hd] at hle ha2
  rw [hc] at hle h2t_le
  have hmul1 : (a + 1 + d) * (1 + c) + 3 ≤ (a + 1) * (1 + c + 1) := by
    calc (a + 1 + d) * (1 + c) + 3 ≤ 2 * (a + 1) * t := hle
      _ = (a + 1) * (2 * t) := by ring
      _ ≤ (a + 1) * (1 + c + 1) := Nat.mul_le_mul_left (a + 1) h2t_le
  have hexp : (a + 1) * (1 + c + 1) + d + d * c + 2 = (a + 1 + d) * (1 + c) + a + 3 := by ring
  omega

/-- **Proper Cofactor Divisor Theorem for Non-Divisor Moduli**:
If `1 ≤ A`, `¬ A ∣ x`, and `k = x % A`, then setting `g = Nat.gcd x k`, `h = Nat.gcd g A`,
and `M = (x - k) / g`, we have `1 ≤ k`, `k < A`, `1 < A / h`, and `(A / h) ∣ M`. -/
theorem dvd_cofactor_of_not_dvd {x A : ℕ} (hA : 1 ≤ A) (hnot : ¬ A ∣ x) :
    let k := x % A
    let g := Nat.gcd x k
    let h := Nat.gcd g A
    let M := (x - k) / g
    1 ≤ k ∧ k < A ∧ 1 < A / h ∧ (A / h) ∣ M := by
  intro k g h M
  have hk_lt : k < A := Nat.mod_lt x hA
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    exact hnot (Nat.dvd_of_mod_eq_zero hk0)
  have hdiv_mod : A * (x / A) + k = x := Nat.div_add_mod x A
  have hA_dvd_sub : A ∣ x - k := ⟨x / A, by omega⟩
  have hg_dvd_x : g ∣ x := Nat.gcd_dvd_left x k
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_right x k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x hk_pos
  have hg_le_k : g ≤ k := Nat.le_of_dvd hk_pos hg_dvd_k
  have hh_pos : 0 < h := Nat.gcd_pos_of_pos_left A hg_pos
  have hh_dvd_g : h ∣ g := Nat.gcd_dvd_left g A
  have hh_dvd_A : h ∣ A := Nat.gcd_dvd_right g A
  have hh_le_g : h ≤ g := Nat.le_of_dvd hg_pos hh_dvd_g
  have hh_lt_A : h < A := lt_of_le_of_lt hh_le_g (lt_of_le_of_lt hg_le_k hk_lt)
  have hAh : h * (A / h) = A := Nat.mul_div_cancel' hh_dvd_A
  have hgh : h * (g / h) = g := Nat.mul_div_cancel' hh_dvd_g
  have hAh_gt1 : 1 < A / h := by
    by_contra hle1
    have : A / h ≤ 1 := by omega
    nlinarith
  have hgM : g * M = x - k := Nat.mul_div_cancel' (Nat.dvd_sub hg_dvd_x hg_dvd_k)
  have hcop : Nat.Coprime (A / h) (g / h) := (Nat.coprime_div_gcd_div_gcd hh_pos).symm
  have hdvd_mul : (A / h) ∣ (g / h) * M := by
    rcases hA_dvd_sub with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hh_pos
    calc h * ((g / h) * M) = (h * (g / h)) * M := by ring
      _ = g * M := by rw [hgh]
      _ = x - k := hgM
      _ = A * q := hq
      _ = (h * (A / h)) * q := by rw [hAh]
      _ = h * (A / h * q) := by ring
  exact ⟨hk_pos, hk_lt, hAh_gt1, hcop.dvd_of_dvd_mul_left hdvd_mul⟩

/-- **Universal Witness GCD-Descent Theorem (`j / g + 3 ≤ σ 0 M`)**:
For any `1 ≤ g ≤ j` with `g ∣ j`, `g ≠ 2`, and `j ∉ ({3, 4, 6, 8, 12} : Finset ℕ)`,
if `j + 3 ≤ (σ 0) (g * M)`, then `j / g + 3 ≤ (σ 0) M`. -/
theorem witness_gcd_descent {g j M : ℕ} (hg : 1 ≤ g) (hgj : g ≤ j) (hdvd : g ∣ j)
    (hg_ne2 : g ≠ 2) (hj_ne : j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 6 ∧ j ≠ 8 ∧ j ≠ 12)
    (hwit : j + 3 ≤ (σ 0) (g * M)) :
    j / g + 3 ≤ (σ 0) M := by
  by_contra hlt
  set j' := j / g
  have hgj' : g * j' = j := Nat.mul_div_cancel' hdvd
  have hj'_pos : 1 ≤ j' := Nat.div_pos hgj hg
  have hM_le : (σ 0) M ≤ j' + 2 := by omega
  have hmul : (σ 0) (g * M) ≤ (σ 0) g * (σ 0) M := sigma_zero_mul_le g M
  have hle1 : j + 3 ≤ (σ 0) g * (j' + 2) :=
    le_trans hwit (le_trans hmul (Nat.mul_le_mul_left ((σ 0) g) hM_le))
  have hg2 : 2 * (σ 0) g ≤ g + 2 := two_mul_sigma_zero_le_add_two hg
  have hbound : g ≤ 24 ∧ j ≤ 29 := by
    by_cases hj'2 : j' ≤ 2
    · have h4 : j + 3 ≤ 4 * (σ 0) g := by nlinarith
      exact le_twentyfour_of_le_four_mul_sigma_zero hgj h4
    · have hj'3 : 3 ≤ j' := by omega
      rcases eq_or_ne g 1 with rfl | hg_ne1
      · have h1 : (σ 0) 1 = 1 := by decide
        rw [h1] at hle1
        omega
      · have hg3 : 3 ≤ g := by omega
        have h2mul : 2 * (j + 3) ≤ (g + 2) * (j' + 2) := by nlinarith
        rw [← hgj'] at h2mul
        have hg_le4 : g ≤ 4 := by nlinarith
        have hj'_le4 : j' ≤ 4 := by nlinarith
        exact ⟨by omega, by nlinarith⟩
  rw [sigma_zero_eq_card_divisors] at hle1
  have hmod : j % g = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hcheck : ∀ j ∈ List.range 30, ∀ g ∈ List.range 25, 1 ≤ g → g ≤ j → j % g = 0 →
      g ≠ 2 → j + 3 ≤ (Nat.divisors g).card * (j / g + 2) →
      (j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 12) := by
    decide
  have hmem := hcheck j (List.mem_range.mpr (by omega)) g (List.mem_range.mpr (by omega))
    hg hgj hmod hg_ne2 hle1
  omega

/-- **Smallest Non-Divisor & Remainder Divisibility Theorem**:
For any `n > 0` with `360360 ∣ n`, there exists a smallest positive integer `A₀` such that
`¬ A₀ ∣ n`. It satisfies `16 ≤ A₀`, `A₀ ≤ n + 1`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, and at
`k = n % A₀`, we have `1 ≤ k`, `k < A₀`, `k ∣ n`, `1 < A₀ / Nat.gcd k A₀`, and
`(A₀ / Nat.gcd k A₀) ∣ (n / k - 1)`. -/
theorem exists_smallest_non_divisor {n : ℕ} (hn : 0 < n) (h360360 : 360360 ∣ n) :
    ∃ A₀, 16 ≤ A₀ ∧ A₀ ≤ n + 1 ∧ ¬ A₀ ∣ n ∧
      (∀ d, 1 ≤ d → d < A₀ → d ∣ n) ∧
      1 ≤ n % A₀ ∧ n % A₀ < A₀ ∧ (n % A₀) ∣ n ∧
      1 < A₀ / Nat.gcd (n % A₀) A₀ ∧
      (A₀ / Nat.gcd (n % A₀) A₀) ∣ (n / (n % A₀) - 1) := by
  classical
  have hex : ∃ A, 1 ≤ A ∧ ¬ A ∣ n := by
    refine ⟨n + 1, by omega, ?_⟩
    intro hdvd
    have := Nat.le_of_dvd hn hdvd
    omega
  obtain ⟨hA_ge1, hA_not_dvd⟩ := Nat.find_spec hex
  have hA_min : ∀ d, 1 ≤ d → d < Nat.find hex → d ∣ n := by
    intro d hd1 hd_lt
    have hnot := Nat.find_min hex hd_lt
    push Not at hnot
    exact hnot hd1
  have hA_le : Nat.find hex ≤ n + 1 := by
    apply Nat.find_min' hex
    refine ⟨by omega, ?_⟩
    intro hdvd
    have := Nat.le_of_dvd hn hdvd
    omega
  generalize Nat.find hex = A₀ at hA_ge1 hA_not_dvd hA_min hA_le
  clear hex
  have hA_ge16 : 16 ≤ A₀ := by
    by_contra hlt16
    have hdvd_360360 : A₀ ∣ 360360 := by
      interval_cases A₀ <;> decide
    exact hA_not_dvd (dvd_trans hdvd_360360 h360360)
  obtain ⟨hk_pos, hk_lt, hAh_gt1, hdvd_M⟩ := dvd_cofactor_of_not_dvd hA_ge1 hA_not_dvd
  set k := n % A₀
  have hk_dvd_n : k ∣ n := hA_min k hk_pos hk_lt
  have hgcd_eq : Nat.gcd n k = k := Nat.gcd_eq_right hk_dvd_n
  have hM_eq : (n - k) / k = n / k - 1 := by
    rcases hk_dvd_n with ⟨q, hq⟩
    have h1 : n - k = k * (q - 1) := by
      calc n - k = k * q - k * 1 := by rw [← hq, mul_one]
        _ = k * (q - 1) := (Nat.mul_sub_left_distrib k q 1).symm
    have h2 : n / k = q := by
      rw [hq, Nat.mul_div_right q hk_pos]
    rw [h1, h2, Nat.mul_div_right (q - 1) hk_pos]
  rw [hgcd_eq] at hAh_gt1 hdvd_M
  rw [hM_eq] at hdvd_M
  exact ⟨A₀, hA_ge16, hA_le, hA_not_dvd, hA_min, hk_pos, hk_lt, hk_dvd_n, hAh_gt1, hdvd_M⟩

/-- **Complete `S₁₄` Exact Primality Theorem under `32 ∣ n ∧ 27 ∣ n ∧ 25 ∣ n`**:
If `n > 262656` has no witness (`∀ m < n, m + σ 0 m ≤ n + 2`) and satisfies
`32 ∣ n`, `27 ∣ n`, and `25 ∣ n` (which holds automatically whenever the smallest non-divisor
`A₀` of `n` satisfies `32 < A₀`), then for every `k ∈ [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24]`,
`(n / k - 1).Prime`. -/
theorem prime_div_sub_one_of_mem_S14 {n k : ℕ} (hn : 262656 < n)
    (h32 : 32 ∣ n) (h27 : 27 ∣ n) (h25 : 25 ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hk : k ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ)) :
    (n / k - 1).Prime := by
  have hn24 : 24 < n := by omega
  have hn500 : 500 < n := by omega
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 27) h27
  have h8 : 8 ∣ n := dvd_trans (by decide : 8 ∣ 32) h32
  have h9 : 9 ∣ n := dvd_trans (by decide : 9 ∣ 27) h27
  have h16 : 16 ∣ n := dvd_trans (by decide : 16 ∣ 32) h32
  have h72 : 72 ∣ n := (by decide : Nat.Coprime 8 9).mul_dvd_of_dvd_of_dvd h8 h9
  have h144 : 144 ∣ n := (by decide : Nat.Coprime 16 9).mul_dvd_of_dvd_of_dvd h16 h9
  have h216 : 216 ∣ n := (by decide : Nat.Coprime 8 27).mul_dvd_of_dvd_of_dvd h8 h27
  have h1800 : 1800 ∣ n := (by decide : Nat.Coprime 72 25).mul_dvd_of_dvd_of_dvd h72 h25
  fin_cases hk
  · exact prime_div_sub_one_of_mem_twelve h72 hn24 h_all (by decide)
  · exact prime_div_sub_one_of_mem_twelve h72 hn24 h_all (by decide)
  · exact prime_div_sub_one_of_mem_twelve h72 hn24 h_all (by decide)
  · exact prime_div_sub_one_of_mem_twelve h72 hn24 h_all (by decide)
  · exact prime_div_sub_one_of_dvd_1800 h1800 hn24 h_all (by decide)
  · exact prime_div_sub_one_of_mem_twelve h72 hn24 h_all (by decide)
  · exact prime_div_sub_one_of_dvd_144 h144 hn24 h_all (by decide)
  · exact prime_div_sub_one_of_dvd_216 h216 hn24 h_all (by decide)
  · exact prime_div_sub_one_of_dvd_1800 h1800 hn24 h_all (by decide)
  · exact prime_div_sub_one_of_mem_twelve h72 hn24 h_all (by decide)
  · exact (sigma_zero_half_sub_eight_eq h32 h3 hn500 h_all).1
  · exact prime_div_sub_one_of_dvd_216 h216 hn24 h_all (by decide)
  · exact prime_div_sub_one_of_dvd_1800 h1800 hn24 h_all (by decide)
  · exact prime_div_sub_one_of_dvd_144 h144 hn24 h_all (by decide)

/-- **Universal `minFac` Coprimality Lemma**:
For any `A ≥ 1` and any `1 ≤ c < A.minFac`, `Nat.Coprime A c` (and for any `B ∣ A`,
`Nat.Coprime B c`). -/
theorem coprime_of_lt_minFac {A c : ℕ} (hc1 : 1 ≤ c) (hlt : c < A.minFac) :
    Nat.Coprime A c := by
  rw [Nat.Coprime]
  by_contra hne
  set g := Nat.gcd A c
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right A hc1
  have hg_gt1 : 1 < g := by omega
  have hq_prime : g.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_g : g.minFac ∣ g := g.minFac_dvd
  have hq_dvd_A : g.minFac ∣ A := dvd_trans hq_dvd_g (Nat.gcd_dvd_left A c)
  have hq_dvd_c : g.minFac ∣ c := dvd_trans hq_dvd_g (Nat.gcd_dvd_right A c)
  have hmin_le : A.minFac ≤ g.minFac := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_A
  have hle_c : g.minFac ≤ c := Nat.le_of_dvd hc1 hq_dvd_c
  omega

/-- **Complete Structural Decomposition of the Smallest Non-Divisor `A₀`**:
Let `A₀ ≥ 16` satisfy `¬ A₀ ∣ n` and `∀ d, 1 ≤ d → d < A₀ → d ∣ n`.
Setting `p = A₀.minFac`, `B₀ = A₀ / p`, `k = n % A₀`, and `c = k / B₀`, we have:
1. `p.Prime`, `2 ≤ p`, `p ∣ A₀`, `B₀ * p = A₀`, `1 ≤ B₀`, `B₀ < A₀`, and `B₀ ∣ n`.
2. `B₀ * c = k`, `1 ≤ c`, `c < p`, `c ∣ n`, and `k ∣ n`.
3. `Nat.Coprime A₀ c`, `Nat.Coprime B₀ c`, and `Nat.Coprime p c`.
4. `A₀ * c = k * p`, `(A₀ * c) ∣ (n - k)`, and `p ∣ (n / k - 1)`.
5. `(σ 0) k = (σ 0) B₀ * (σ 0) c` and `(σ 0) (A₀ * c) = (σ 0) A₀ * (σ 0) c`.
6. If `1 < B₀`, then `p ∣ B₀` and `p ∣ n`. -/
theorem smallest_non_divisor_structure {n A₀ : ℕ} (hA16 : 16 ≤ A₀) (hnot : ¬ A₀ ∣ n)
    (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n) :
    let p := A₀.minFac
    let B₀ := A₀ / p
    let k := n % A₀
    let c := k / B₀
    p.Prime ∧ 2 ≤ p ∧ p ∣ A₀ ∧ B₀ * p = A₀ ∧ 1 ≤ B₀ ∧ B₀ < A₀ ∧ B₀ ∣ n ∧
      B₀ * c = k ∧ 1 ≤ c ∧ c < p ∧ c ∣ n ∧ k ∣ n ∧
      Nat.Coprime A₀ c ∧ Nat.Coprime B₀ c ∧ Nat.Coprime p c ∧
      A₀ * c = k * p ∧ (A₀ * c) ∣ (n - k) ∧ p ∣ (n / k - 1) ∧
      (σ 0) k = (σ 0) B₀ * (σ 0) c ∧ (σ 0) (A₀ * c) = (σ 0) A₀ * (σ 0) c ∧
      (1 < B₀ → p ∣ B₀ ∧ p ∣ n) := by
  dsimp only
  set p := A₀.minFac
  set B₀ := A₀ / p
  set k := n % A₀
  set c := k / B₀
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_dvd : p ∣ A₀ := A₀.minFac_dvd
  have hB₀_mul : B₀ * p = A₀ := Nat.div_mul_cancel hp_dvd
  have hB₀_pos : 1 ≤ B₀ := by
    rcases eq_or_ne B₀ 0 with h0 | hne
    · rw [h0, zero_mul] at hB₀_mul; omega
    · exact Nat.pos_of_ne_zero hne
  have hB₀_lt : B₀ < A₀ := by nlinarith
  have hB₀_dvd_n : B₀ ∣ n := hmin B₀ hB₀_pos hB₀_lt
  have hk_lt : k < A₀ := Nat.mod_lt n (by omega)
  have hk_pos : 1 ≤ k := by
    rcases eq_or_ne k 0 with h0 | hne
    · exact False.elim (hnot (Nat.dvd_of_mod_eq_zero h0))
    · exact Nat.pos_of_ne_zero hne
  have hk_dvd_n : k ∣ n := hmin k hk_pos hk_lt
  have hdiv_mod : A₀ * (n / A₀) + k = n := Nat.div_add_mod n A₀
  have hB₀_dvd_A₀ : B₀ ∣ A₀ := ⟨p, by rw [← hB₀_mul]⟩
  have hB₀_dvd_k : B₀ ∣ k := by
    have h1 : B₀ ∣ A₀ * (n / A₀) := dvd_mul_of_dvd_left hB₀_dvd_A₀ (n / A₀)
    exact (Nat.dvd_add_right h1).mp (hdiv_mod.symm ▸ hB₀_dvd_n)
  have hB₀c : B₀ * c = k := Nat.mul_div_cancel' hB₀_dvd_k
  have hc_pos : 1 ≤ c := by
    rcases eq_or_ne c 0 with h0 | hne
    · rw [h0, mul_zero] at hB₀c; omega
    · exact Nat.pos_of_ne_zero hne
  have hc_lt_p : c < p := by nlinarith
  have hc_lt_A₀ : c < A₀ := by
    have hp_le : p ≤ A₀ := Nat.le_of_dvd (by omega) hp_dvd
    omega
  have hc_dvd_n : c ∣ n := hmin c hc_pos hc_lt_A₀
  have hcop_A₀c : Nat.Coprime A₀ c := coprime_of_lt_minFac hc_pos hc_lt_p
  have hcop_B₀c : Nat.Coprime B₀ c := hcop_A₀c.of_dvd_left hB₀_dvd_A₀
  have hcop_pc : Nat.Coprime p c := hcop_A₀c.of_dvd_left hp_dvd
  have hA₀c_eq : A₀ * c = k * p := by
    calc A₀ * c = (B₀ * p) * c := by rw [hB₀_mul]
      _ = (B₀ * c) * p := by ring
      _ = k * p := by rw [hB₀c]
  have hA₀_dvd_sub : A₀ ∣ (n - k) := ⟨n / A₀, by omega⟩
  have hk_dvd_sub : k ∣ (n - k) := Nat.dvd_sub hk_dvd_n (dvd_refl k)
  have hB₀_dvd_sub : B₀ ∣ (n - k) := dvd_trans hB₀_dvd_k hk_dvd_sub
  have hc_dvd_sub_div : c ∣ (n - k) / B₀ := by
    rcases hk_dvd_sub with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hB₀_pos
    calc B₀ * ((n - k) / B₀) = n - k := Nat.mul_div_cancel' hB₀_dvd_sub
      _ = k * q := hq
      _ = (B₀ * c) * q := by rw [hB₀c]
      _ = B₀ * (c * q) := by ring
  have hp_dvd_sub_div : p ∣ (n - k) / B₀ := by
    rcases hA₀_dvd_sub with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hB₀_pos
    calc B₀ * ((n - k) / B₀) = n - k := Nat.mul_div_cancel' hB₀_dvd_sub
      _ = A₀ * q := hq
      _ = (B₀ * p) * q := by rw [hB₀_mul]
      _ = B₀ * (p * q) := by ring
  have hpc_dvd_sub_div : p * c ∣ (n - k) / B₀ :=
    hcop_pc.mul_dvd_of_dvd_of_dvd hp_dvd_sub_div hc_dvd_sub_div
  have hA₀c_dvd_sub : A₀ * c ∣ (n - k) := by
    rcases hpc_dvd_sub_div with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc n - k = B₀ * ((n - k) / B₀) := (Nat.mul_div_cancel' hB₀_dvd_sub).symm
      _ = B₀ * (p * c * q) := by rw [hq]
      _ = (B₀ * p) * c * q := by ring
      _ = A₀ * c * q := by rw [hB₀_mul]
  have hp_dvd_div_sub : p ∣ (n / k - 1) := by
    rcases hA₀c_dvd_sub with ⟨q, hq⟩
    rw [hA₀c_eq] at hq
    rcases hk_dvd_n with ⟨Q, hQ⟩
    have hsub_eq : n - k = k * (Q - 1) := by
      calc n - k = k * Q - k * 1 := by rw [← hQ, mul_one]
        _ = k * (Q - 1) := (Nat.mul_sub_left_distrib k Q 1).symm
    have hdiv_eq : n / k = Q := by rw [hQ, Nat.mul_div_right Q hk_pos]
    rw [hdiv_eq]
    refine ⟨q, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hk_pos
    calc k * (Q - 1) = n - k := hsub_eq.symm
      _ = k * p * q := hq
      _ = k * (p * q) := by ring
  have htau_k : (σ 0) k = (σ 0) B₀ * (σ 0) c := by
    conv_lhs => rw [← hB₀c]
    exact sigma_zero_mul_of_coprime hcop_B₀c
  have htau_A₀c : (σ 0) (A₀ * c) = (σ 0) A₀ * (σ 0) c :=
    sigma_zero_mul_of_coprime hcop_A₀c
  have hB₀_gt1 : 1 < B₀ → p ∣ B₀ ∧ p ∣ n := by
    intro hgt1
    have hp_lt_A₀ : p < A₀ := by nlinarith
    have hp_dvd_n : p ∣ n := hmin p (by omega) hp_lt_A₀
    refine ⟨?_, hp_dvd_n⟩
    by_contra hnot_p
    have hcop_pB₀ : Nat.Coprime p B₀ := hp_prime.coprime_iff_not_dvd.mpr hnot_p
    have hdvd_A₀ : p * B₀ ∣ n := hcop_pB₀.mul_dvd_of_dvd_of_dvd hp_dvd_n hB₀_dvd_n
    rw [mul_comm, hB₀_mul] at hdvd_A₀
    exact hnot hdvd_A₀
  exact ⟨hp_prime, hp2, hp_dvd, hB₀_mul, hB₀_pos, hB₀_lt, hB₀_dvd_n,
    hB₀c, hc_pos, hc_lt_p, hc_dvd_n, hk_dvd_n,
    hcop_A₀c, hcop_B₀c, hcop_pc,
    hA₀c_eq, hA₀c_dvd_sub, hp_dvd_div_sub,
    htau_k, htau_A₀c, hB₀_gt1⟩

/-- **Exception-Free Odd Witness GCD-Descent Theorem**:
For any odd `i₀ ≥ 1` (`i₀ % 2 = 1`), any `1 ≤ g₀ ≤ i₀` with `g₀ ∣ i₀`, and any non-square `M`
(`∀ d, d * d ≠ M`), if `i₀ + 3 ≤ (σ 0) (g₀ * M)`, then `i₀ / g₀ + 3 ≤ (σ 0) M`. -/
theorem odd_witness_gcd_descent {g₀ i₀ M : ℕ} (hi_odd : i₀ % 2 = 1)
    (hg : 1 ≤ g₀) (hgi : g₀ ≤ i₀) (hdvd : g₀ ∣ i₀)
    (hnsq : ∀ d, d * d ≠ M) (hwit : i₀ + 3 ≤ (σ 0) (g₀ * M)) :
    i₀ / g₀ + 3 ≤ (σ 0) M := by
  have hg_ne2 : g₀ ≠ 2 := by
    rintro rfl
    omega
  by_cases hi3 : i₀ = 3
  · subst hi3
    have h4 : 4 ≤ (σ 0) M := four_le_sigma_zero_of_witness_mul_not_square hgi hwit hnsq
    have hg_cases : g₀ = 1 ∨ g₀ = 3 := by
      have : g₀ ≤ 3 := hgi
      interval_cases g₀ <;> omega
    rcases hg_cases with rfl | rfl
    · simpa using hwit
    · omega
  · exact witness_gcd_descent hg hgi hdvd hg_ne2 ⟨hi3, by omega, by omega, by omega, by omega⟩ hwit

/-- **Three-Factor Pairwise-Coprime Archimedean Bound on `A₀`**:
If `36036000 < n`, `16 ≤ A₀`, and `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, then setting
`m = (A₀ - 1) / 2`, we have `(2 * m - 3) * (2 * m - 2) * (2 * m - 1) ∣ n`,
`(2 * m - 3) * (2 * m - 2) * (2 * m - 1) ≤ n`, and `25 * A₀ < n`. -/
theorem three_coprime_mul_le_of_min_non_divisor {n A₀ : ℕ} (hn : 36036000 < n)
    (hA16 : 16 ≤ A₀) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n) :
    let m := (A₀ - 1) / 2
    (2 * m - 3) * (2 * m - 2) * (2 * m - 1) ∣ n ∧
      (2 * m - 3) * (2 * m - 2) * (2 * m - 1) ≤ n ∧
      25 * A₀ < n := by
  dsimp only
  set m := (A₀ - 1) / 2
  have hm7 : 7 ≤ m := by omega
  set a := 2 * m - 3
  set b := 2 * m - 2
  set c := 2 * m - 1
  have ha_dvd : a ∣ n := hmin a (by omega) (by omega)
  have hb_dvd : b ∣ n := hmin b (by omega) (by omega)
  have hc_dvd : c ∣ n := hmin c (by omega) (by omega)
  have hab_eq : b = a + 1 := by omega
  have hbc_eq : c = b + 1 := by omega
  have hac_eq : c = a + 2 := by omega
  have hcop_ab : Nat.Coprime a b := by
    rw [hab_eq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)
  have hcop_bc : Nat.Coprime b c := by
    rw [hbc_eq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right b)
  have hcop_2a : Nat.Coprime 2 a := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop_ac : Nat.Coprime a c := by
    rw [hac_eq]
    exact Nat.coprime_self_add_right.mpr hcop_2a.symm
  have hcop_abc : Nat.Coprime (a * b) c := hcop_ac.mul_left hcop_bc
  have hab_dvd : a * b ∣ n := hcop_ab.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
  have habc_dvd : a * b * c ∣ n := hcop_abc.mul_dvd_of_dvd_of_dvd hab_dvd hc_dvd
  have habc_le : a * b * c ≤ n := Nat.le_of_dvd (by omega) habc_dvd
  refine ⟨habc_dvd, habc_le, ?_⟩
  clear ha_dvd hb_dvd hc_dvd hab_dvd habc_dvd hmin
  by_cases hA100 : A₀ ≤ 100
  · omega
  · have hm50 : 50 ≤ m := by dsimp [m]; omega
    have hA_le_2m : A₀ ≤ 2 * m + 2 := by dsimp [m]; omega
    have ha97 : 97 ≤ a := by dsimp [a]; omega
    have hb98 : 98 ≤ b := by dsimp [b]; omega
    have hc_eq : c + 3 = 2 * m + 2 := by dsimp [c]; omega
    have hmul1 : 97 * c ≤ a * c := Nat.mul_le_mul_right c ha97
    have hmul2 : 98 * (97 * c) ≤ b * (a * c) := Nat.mul_le_mul hb98 hmul1
    have hba : b * (a * c) = a * b * c := by ring
    omega

/-- **Composite Quotient Theorem at `k = n % A₀` (`k ≤ 24 ⟹ ¬ (n / k - 1).Prime`)**:
For the smallest non-divisor `A₀ ≥ 16` of `n > 36036000`, setting `k = n % A₀`:
1. If `k ≤ 24`, then `¬ (n / k - 1).Prime`.
2. If `360360 ∣ n` and `∀ m < n, m + (σ 0) m ≤ n + 2`, then
   `k ∉ ([1, 2, 3, 4, 6, 12] : List ℕ)`, and if `32 < A₀`, then
   `k ∉ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ)`. -/
theorem not_prime_and_not_mem_S14_of_min_non_divisor {n A₀ : ℕ} (hn : 36036000 < n)
    (h360360 : 360360 ∣ n) (hA16 : 16 ≤ A₀) (hnot : ¬ A₀ ∣ n)
    (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    let k := n % A₀
    (k ≤ 24 → ¬ (n / k - 1).Prime) ∧
      k ∉ ([1, 2, 3, 4, 6, 12] : List ℕ) ∧
      (32 < A₀ → k ∉ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ)) := by
  dsimp only
  have h72 : 72 ∣ n := dvd_trans (by decide : 72 ∣ 360360) h360360
  clear h360360
  set k := n % A₀
  obtain ⟨hp_prime, hp2, hp_dvd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp_dvd_q, _, _, _⟩ :=
    smallest_non_divisor_structure hA16 hnot hmin
  set p := A₀.minFac
  have h25A : 25 * A₀ < n := (three_coprime_mul_le_of_min_non_divisor hn hA16 hmin).2.2
  have hp_le_A₀ : p ≤ A₀ := Nat.le_of_dvd (by omega) hp_dvd
  have hnp : k ≤ 24 → ¬ (n / k - 1).Prime := by
    intro hk24 hprime
    have hk_pos : 1 ≤ k := by
      rcases eq_or_ne k 0 with h0 | hne
      · exact False.elim (hnot (Nat.dvd_of_mod_eq_zero h0))
      · exact Nat.pos_of_ne_zero hne
    have hdiv_ge : n / 24 ≤ n / k := Nat.div_le_div_left hk24 hk_pos
    have hp_lt_q : p < n / k - 1 := by
      clear h72 hmin h_all hprime hp_dvd_q
      omega
    rcases (Nat.dvd_prime hprime).mp hp_dvd_q with hp1 | hp_eq
    · clear h72 hmin h_all hprime hp_dvd_q
      omega
    · clear h72 hmin h_all hprime hp_dvd_q
      omega
  refine ⟨hnp, ?_, ?_⟩
  · intro hmem
    have hk24 : k ≤ 24 := by
      clear h72 hmin h_all hnp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega
    have hn24 : 24 < n := by clear h72 hmin h_all hnp; omega
    exact hnp hk24 (prime_div_sub_one_of_mem_twelve h72 hn24 h_all hmem)
  · intro hA32 hmem
    clear h72
    have hk24 : k ≤ 24 := by
      clear hmin h_all hnp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega
    have h32 : 32 ∣ n := hmin 32 (by decide) (by omega)
    have h27 : 27 ∣ n := hmin 27 (by decide) (by omega)
    have h25 : 25 ∣ n := hmin 25 (by decide) (by omega)
    have hn262656 : 262656 < n := by
      clear h32 h27 h25 hmin h_all hnp
      omega
    exact hnp hk24 (prime_div_sub_one_of_mem_S14 hn262656 h32 h27 h25 h_all hmem)

/-- **Sub-Sqrt Divisor Inequality for `A₀ ≤ 32` (`2 * σ 0 A₀ * σ 0 c ≤ k + 2`)**:
If `36036000 < n`, `16 ≤ A₀ ≤ 32`, `¬ A₀ ∣ n`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, and
`∀ m < n, m + (σ 0) m ≤ n + 2`, then setting `p = A₀.minFac`, `B₀ = A₀ / p`,
`k = n % A₀`, and `c = k / B₀`, we have:
1. `2 * (σ 0) A₀ * (σ 0) c ≤ k + 2`.
2. If `B₀ = 1` (i.e. `A₀` is prime), then `4 * (σ 0) k ≤ k + 2` and
   `k ∉ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ)`. -/
theorem two_mul_sigma_zero_le_of_min_non_divisor_le_32 {n A₀ : ℕ} (hn : 36036000 < n)
    (hA16 : 16 ≤ A₀) (hA32 : A₀ ≤ 32) (hnot : ¬ A₀ ∣ n)
    (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    let p := A₀.minFac
    let B₀ := A₀ / p
    let k := n % A₀
    let c := k / B₀
    2 * (σ 0) A₀ * (σ 0) c ≤ k + 2 ∧
      (B₀ = 1 → 4 * (σ 0) k ≤ k + 2 ∧
        k ∉ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ)) := by
  dsimp only
  obtain ⟨hp_prime, hp2, hp_dvd, hB₀_mul, hB₀_pos, hB₀_lt, hB_dvd,
    hB₀c, hc_pos, hc_lt_p, hc_dvd, hk_dvd, _, _, _, _, hA₀c_dvd_sub, hp_dvd_q, _, htau_A₀c, _⟩ :=
    smallest_non_divisor_structure hA16 hnot hmin
  clear hB_dvd hc_dvd hk_dvd hp_dvd_q
  set p := A₀.minFac
  set B₀ := A₀ / p
  set k := n % A₀
  set c := k / B₀
  have hp_le_A₀ : p ≤ A₀ := Nat.le_of_dvd (by omega) hp_dvd
  have hk_lt : k < A₀ := Nat.mod_lt n (by omega)
  have hAc_pos : 0 < A₀ * c := Nat.mul_pos (by omega) hc_pos
  have hAc_le : A₀ * c ≤ 32 * 31 := by
    have hc31 : c ≤ 31 := by omega
    exact Nat.mul_le_mul hA32 hc31
  have hsq : (A₀ * c) * (A₀ * c) < n - k := by
    have hsq_le : (A₀ * c) * (A₀ * c) ≤ (32 * 31) * (32 * 31) := Nat.mul_le_mul hAc_le hAc_le
    clear hmin h_all hA₀c_dvd_sub htau_A₀c
    omega
  have h2tau : 2 * (Nat.divisors (A₀ * c)).card ≤ (Nat.divisors (n - k)).card :=
    two_mul_card_divisors_le hAc_pos hA₀c_dvd_sub hsq
  rw [← sigma_zero_eq_card_divisors (A₀ * c), ← sigma_zero_eq_card_divisors (n - k),
    htau_A₀c, ← mul_assoc] at h2tau
  have hall_k := h_all (n - k) (by
    clear hmin h_all hA₀c_dvd_sub htau_A₀c h2tau
    omega)
  have hle1 : 2 * (σ 0) A₀ * (σ 0) c ≤ k + 2 := by
    clear hmin h_all hA₀c_dvd_sub htau_A₀c
    omega
  refine ⟨hle1, fun hB1 => ?_⟩
  have hA_eq_p : A₀ = p := by rw [← hB₀_mul, hB1, one_mul]
  have hc_eq_k : c = k := by rw [← hB₀c, hB1, one_mul]
  have htau_p : (σ 0) A₀ = 2 := by
    rw [hA_eq_p, sigma_zero_eq_card_divisors, hp_prime.divisors,
      Finset.card_pair hp_prime.ne_one.symm]
  have h4tau : 4 * (σ 0) k ≤ k + 2 := by
    rw [htau_p, hc_eq_k] at hle1
    omega
  refine ⟨h4tau, fun hmem => ?_⟩
  rw [sigma_zero_eq_card_divisors] at h4tau
  have hcheck : ∀ x ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ),
      x + 3 ≤ 4 * (Nat.divisors x).card := by decide
  have hge := hcheck k hmem
  omega

/-- **Four-Factor Pairwise-Coprime Cubic Bound (`10 * (A₀ * A₀ * A₀) < n`)**:
For any `n > 36036000` and `A₀ ≥ 16` with `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, we have
`10 * (A₀ * A₀ * A₀) < n`. -/
theorem ten_mul_cube_lt_of_min_non_divisor {n A₀ : ℕ} (hn : 36036000 < n)
    (_hA16 : 16 ≤ A₀) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n) :
    10 * (A₀ * A₀ * A₀) < n := by
  by_cases hA96 : A₀ ≤ 96
  · clear hmin
    have h1 : A₀ * A₀ ≤ 96 * 96 := Nat.mul_le_mul hA96 hA96
    have h2 : A₀ * A₀ * A₀ ≤ 96 * 96 * 96 := Nat.mul_le_mul h1 hA96
    omega
  · set t := (A₀ - 4) / 6
    have ht15 : 15 ≤ t := by dsimp [t]; omega
    set x₁ := 6 * t - 1
    set x₂ := 6 * t + 1
    set x₃ := 6 * t + 2
    set x₄ := 6 * t + 3
    have hx₁_dvd : x₁ ∣ n := hmin x₁ (by dsimp [x₁, t]; omega) (by dsimp [x₁, t]; omega)
    have hx₂_dvd : x₂ ∣ n := hmin x₂ (by dsimp [x₂, t]; omega) (by dsimp [x₂, t]; omega)
    have hx₃_dvd : x₃ ∣ n := hmin x₃ (by dsimp [x₃, t]; omega) (by dsimp [x₃, t]; omega)
    have hx₄_dvd : x₄ ∣ n := hmin x₄ (by dsimp [x₄, t]; omega) (by dsimp [x₄, t]; omega)
    clear hmin
    have hcop_2x₁ : Nat.Coprime 2 x₁ :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [x₁]; omega)
    have hcop_3x₁ : Nat.Coprime 3 x₁ :=
      (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by dsimp [x₁]; omega)
    have hcop_4x₁ : Nat.Coprime 4 x₁ := hcop_2x₁.pow_left 2
    have hcop_2x₂ : Nat.Coprime 2 x₂ :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [x₂]; omega)
    have hcop_12 : Nat.Coprime x₁ x₂ := by
      have heq : x₂ = x₁ + 2 := by dsimp [x₁, x₂]; omega
      rw [heq]
      exact Nat.coprime_self_add_right.mpr hcop_2x₁.symm
    have hcop_13 : Nat.Coprime x₁ x₃ := by
      have heq : x₃ = x₁ + 3 := by dsimp [x₁, x₃]; omega
      rw [heq]
      exact Nat.coprime_self_add_right.mpr hcop_3x₁.symm
    have hcop_14 : Nat.Coprime x₁ x₄ := by
      have heq : x₄ = x₁ + 4 := by dsimp [x₁, x₄]; omega
      rw [heq]
      exact Nat.coprime_self_add_right.mpr hcop_4x₁.symm
    have hcop_23 : Nat.Coprime x₂ x₃ :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x₂)
    have hcop_24 : Nat.Coprime x₂ x₄ :=
      Nat.coprime_self_add_right.mpr hcop_2x₂.symm
    have hcop_34 : Nat.Coprime x₃ x₄ :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x₃)
    have h12_dvd : x₁ * x₂ ∣ n := hcop_12.mul_dvd_of_dvd_of_dvd hx₁_dvd hx₂_dvd
    have hcop_12_3 : Nat.Coprime (x₁ * x₂) x₃ := hcop_13.mul_left hcop_23
    have h123_dvd : x₁ * x₂ * x₃ ∣ n := hcop_12_3.mul_dvd_of_dvd_of_dvd h12_dvd hx₃_dvd
    have hcop_123_4 : Nat.Coprime (x₁ * x₂ * x₃) x₄ := (hcop_14.mul_left hcop_24).mul_left hcop_34
    have h1234_dvd : x₁ * x₂ * x₃ * x₄ ∣ n := hcop_123_4.mul_dvd_of_dvd_of_dvd h123_dvd hx₄_dvd
    have h1234_le : x₁ * x₂ * x₃ * x₄ ≤ n := Nat.le_of_dvd (by omega) h1234_dvd
    clear hx₁_dvd hx₂_dvd hx₃_dvd hx₄_dvd h12_dvd h123_dvd h1234_dvd
    have hx₁_ge : 89 ≤ x₁ := by dsimp [x₁]; omega
    have h2x₂ : A₀ ≤ 2 * x₂ := by dsimp [x₂, t]; omega
    have h2x₃ : A₀ ≤ 2 * x₃ := by dsimp [x₃, t]; omega
    have h2x₄ : A₀ ≤ 2 * x₄ := by dsimp [x₄, t]; omega
    have hm1 : A₀ * A₀ ≤ (2 * x₂) * (2 * x₃) := Nat.mul_le_mul h2x₂ h2x₃
    have hm2 : A₀ * A₀ * A₀ ≤ ((2 * x₂) * (2 * x₃)) * (2 * x₄) := Nat.mul_le_mul hm1 h2x₄
    have hm3 : 89 * (A₀ * A₀ * A₀) ≤ x₁ * (((2 * x₂) * (2 * x₃)) * (2 * x₄)) :=
      Nat.mul_le_mul hx₁_ge hm2
    have hring : x₁ * (((2 * x₂) * (2 * x₃)) * (2 * x₄)) = 8 * (x₁ * x₂ * x₃ * x₄) := by ring
    have hcube_pos : 1 ≤ A₀ * A₀ * A₀ :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega

/-- **Universal Sub-Sqrt Divisor & Four-Divisor Quotient Theorem for `A₀`**:
For any `n > 36036000` and `A₀ ≥ 16` with `¬ A₀ ∣ n`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, and
`∀ m < n, m + (σ 0) m ≤ n + 2`, setting `p = A₀.minFac`, `B₀ = A₀ / p`, `k = n % A₀`, and
`c = k / B₀`, we have:
1. `p * p < n / k - 1` and `4 ≤ (σ 0) (n / k - 1)`.
2. If `1 < B₀` (i.e. `A₀` is composite), then `(A₀ * c) * (A₀ * c) < n - k` and
   `2 * (σ 0) A₀ * (σ 0) c ≤ k + 2`. -/
theorem four_le_and_composite_bound_of_min_non_divisor {n A₀ : ℕ} (hn : 36036000 < n)
    (hA16 : 16 ≤ A₀) (hnot : ¬ A₀ ∣ n) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    let p := A₀.minFac
    let B₀ := A₀ / p
    let k := n % A₀
    let c := k / B₀
    p * p < n / k - 1 ∧
      4 ≤ (σ 0) (n / k - 1) ∧
      (1 < B₀ → (A₀ * c) * (A₀ * c) < n - k ∧ 2 * (σ 0) A₀ * (σ 0) c ≤ k + 2) := by
  dsimp only
  have hA3 : 10 * (A₀ * A₀ * A₀) < n := ten_mul_cube_lt_of_min_non_divisor hn hA16 hmin
  have hA_le_cube : A₀ ≤ A₀ * A₀ * A₀ := by
    have h1 : 1 ≤ A₀ * A₀ := Nat.mul_pos (by omega) (by omega)
    nlinarith
  obtain ⟨hp_prime, hp2, hp_dvd, hB₀_mul, hB₀_pos, hB₀_lt, hB_dvd,
    hB₀c, hc_pos, hc_lt_p, hc_dvd, hk_dvd, _, _, _, _, hA₀c_dvd_sub, hp_dvd_q, _, htau_A₀c, hB_gt1⟩ :=
    smallest_non_divisor_structure hA16 hnot hmin
  clear hB_dvd hc_dvd hmin
  set p := A₀.minFac
  set B₀ := A₀ / p
  set k := n % A₀
  set c := k / B₀
  have hp_le_A₀ : p ≤ A₀ := Nat.le_of_dvd (by omega) hp_dvd
  have hk_lt : k < A₀ := Nat.mod_lt n (by omega)
  have hk_pos : 1 ≤ k := by
    rcases eq_or_ne k 0 with h0 | hne
    · exact False.elim (hnot (Nat.dvd_of_mod_eq_zero h0))
    · exact Nat.pos_of_ne_zero hne
  have hp_sq_lt : p * p < n / k - 1 := by
    rcases hk_dvd with ⟨Q, hQ⟩
    have hdiv_eq : n / k = Q := by rw [hQ, Nat.mul_div_right Q hk_pos]
    rw [hdiv_eq]
    have hp_sq_le : p * p ≤ A₀ * A₀ := Nat.mul_le_mul hp_le_A₀ hp_le_A₀
    have hk_p : k * (p * p + 1) ≤ A₀ * (A₀ * A₀ + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hexp : A₀ * (A₀ * A₀ + 1) = A₀ * A₀ * A₀ + A₀ := by ring
    have hQ_gt : p * p + 1 < Q := by
      by_contra hle
      have hQ_le : Q ≤ p * p + 1 := by omega
      have hkQ : k * Q ≤ k * (p * p + 1) := Nat.mul_le_mul_left k hQ_le
      clear h_all hA₀c_dvd_sub hp_dvd_q htau_A₀c hB_gt1
      omega
    omega
  have hcard_p : (Nat.divisors p).card = 2 := by
    rw [hp_prime.divisors, Finset.card_pair hp_prime.ne_one.symm]
  have h4_le : 4 ≤ (σ 0) (n / k - 1) := by
    rw [sigma_zero_eq_card_divisors]
    have h2 := two_mul_card_divisors_le hp_prime.pos hp_dvd_q hp_sq_lt
    omega
  refine ⟨hp_sq_lt, h4_le, fun hB1 => ?_⟩
  obtain ⟨hp_dvd_B₀, _⟩ := hB_gt1 hB1
  have hp_le_B₀ : p ≤ B₀ := Nat.le_of_dvd (by omega) hp_dvd_B₀
  have hc_le_B₀ : c ≤ B₀ := by omega
  have hcc_le_A₀ : c * c ≤ A₀ := by
    have h1 : c * c ≤ B₀ * p := Nat.mul_le_mul hc_le_B₀ (by omega)
    rwa [hB₀_mul] at h1
  have hAc_sq_le : (A₀ * c) * (A₀ * c) ≤ A₀ * A₀ * A₀ := by
    have h1 : (A₀ * c) * (A₀ * c) = (A₀ * A₀) * (c * c) := by ring
    rw [h1]
    exact Nat.mul_le_mul_left (A₀ * A₀) hcc_le_A₀
  have hsq : (A₀ * c) * (A₀ * c) < n - k := by
    clear hk_dvd h_all hA₀c_dvd_sub hp_dvd_q htau_A₀c hB_gt1 hp_dvd_B₀
    omega
  have hAc_pos : 0 < A₀ * c := Nat.mul_pos (by omega) hc_pos
  have h2tau : 2 * (Nat.divisors (A₀ * c)).card ≤ (Nat.divisors (n - k)).card :=
    two_mul_card_divisors_le hAc_pos hA₀c_dvd_sub hsq
  rw [← sigma_zero_eq_card_divisors (A₀ * c), ← sigma_zero_eq_card_divisors (n - k),
    htau_A₀c, ← mul_assoc] at h2tau
  have hall_k := h_all (n - k) (by
    clear hk_dvd h_all hA₀c_dvd_sub hp_dvd_q htau_A₀c hB_gt1 hp_dvd_B₀ h2tau
    omega)
  have hle1 : 2 * (σ 0) A₀ * (σ 0) c ≤ k + 2 := by
    clear hk_dvd h_all hA₀c_dvd_sub hp_dvd_q htau_A₀c hB_gt1 hp_dvd_B₀
    omega
  exact ⟨hsq, hle1⟩

/-- **Five-Factor Pairwise-Coprime Quartic Bound (`2 * (A₀ * A₀ * A₀ * A₀) < n`)**:
For any `n > 36036000` and `A₀ ≥ 16` with `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, we have
`2 * (A₀ * A₀ * A₀ * A₀) < n`. -/
theorem two_mul_fourth_pow_lt_of_min_non_divisor {n A₀ : ℕ} (hn : 36036000 < n)
    (_hA16 : 16 ≤ A₀) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n) :
    2 * (A₀ * A₀ * A₀ * A₀) < n := by
  by_cases hA64 : A₀ ≤ 64
  · clear hmin
    have h1 : A₀ * A₀ ≤ 64 * 64 := Nat.mul_le_mul hA64 hA64
    have h2 : A₀ * A₀ * A₀ ≤ 64 * 64 * 64 := Nat.mul_le_mul h1 hA64
    have h3 : A₀ * A₀ * A₀ * A₀ ≤ 64 * 64 * 64 * 64 := Nat.mul_le_mul h2 hA64
    omega
  · set s := (A₀ - 4) / 12
    set t := 2 * s
    have hs5 : 5 ≤ s := by dsimp [s]; omega
    have ht10 : 10 ≤ t := by dsimp [t]; omega
    set x₁ := 6 * t - 1
    set x₂ := 6 * t + 1
    set y₃ := 3 * t + 1
    set x₄ := 6 * t + 3
    have h16_dvd : 16 ∣ n := hmin 16 (by omega) (by omega)
    have hx₁_dvd : x₁ ∣ n := hmin x₁ (by dsimp [x₁, t, s]; omega) (by dsimp [x₁, t, s]; omega)
    have hx₂_dvd : x₂ ∣ n := hmin x₂ (by dsimp [x₂, t, s]; omega) (by dsimp [x₂, t, s]; omega)
    have hy₃_dvd : y₃ ∣ n := hmin y₃ (by dsimp [y₃, t, s]; omega) (by dsimp [y₃, t, s]; omega)
    have hx₄_dvd : x₄ ∣ n := hmin x₄ (by dsimp [x₄, t, s]; omega) (by dsimp [x₄, t, s]; omega)
    clear hmin
    have hcop_2x₁ : Nat.Coprime 2 x₁ :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [x₁]; omega)
    have hcop_3x₁ : Nat.Coprime 3 x₁ :=
      (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by dsimp [x₁]; omega)
    have hcop_4x₁ : Nat.Coprime 4 x₁ := hcop_2x₁.pow_left 2
    have hcop_2x₂ : Nat.Coprime 2 x₂ :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [x₂]; omega)
    have hcop_2y₃ : Nat.Coprime 2 y₃ :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [y₃, t]; omega)
    have hcop_2x₄ : Nat.Coprime 2 x₄ :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [x₄]; omega)
    have hcop_12 : Nat.Coprime x₁ x₂ := by
      have heq : x₂ = x₁ + 2 := by dsimp [x₁, x₂]; omega
      rw [heq]
      exact Nat.coprime_self_add_right.mpr hcop_2x₁.symm
    have hcop_13_full : Nat.Coprime x₁ (2 * y₃) := by
      have heq : 2 * y₃ = x₁ + 3 := by dsimp [x₁, y₃]; omega
      rw [heq]
      exact Nat.coprime_self_add_right.mpr hcop_3x₁.symm
    have hcop_13 : Nat.Coprime x₁ y₃ := hcop_13_full.coprime_mul_left_right
    have hcop_14 : Nat.Coprime x₁ x₄ := by
      have heq : x₄ = x₁ + 4 := by dsimp [x₁, x₄]; omega
      rw [heq]
      exact Nat.coprime_self_add_right.mpr hcop_4x₁.symm
    have hcop_23_full : Nat.Coprime x₂ (2 * y₃) := by
      have heq : 2 * y₃ = x₂ + 1 := by dsimp [x₂, y₃]; omega
      rw [heq]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x₂)
    have hcop_23 : Nat.Coprime x₂ y₃ := hcop_23_full.coprime_mul_left_right
    have hcop_24 : Nat.Coprime x₂ x₄ :=
      Nat.coprime_self_add_right.mpr hcop_2x₂.symm
    have hcop_34_full : Nat.Coprime (2 * y₃) x₄ := by
      have heq : x₄ = 2 * y₃ + 1 := by dsimp [y₃, x₄]; omega
      rw [heq]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (2 * y₃))
    have hcop_34 : Nat.Coprime y₃ x₄ := hcop_34_full.coprime_mul_left
    have h12_dvd : x₁ * x₂ ∣ n := hcop_12.mul_dvd_of_dvd_of_dvd hx₁_dvd hx₂_dvd
    have hcop_12_3 : Nat.Coprime (x₁ * x₂) y₃ := hcop_13.mul_left hcop_23
    have h123_dvd : x₁ * x₂ * y₃ ∣ n := hcop_12_3.mul_dvd_of_dvd_of_dvd h12_dvd hy₃_dvd
    have hcop_123_4 : Nat.Coprime (x₁ * x₂ * y₃) x₄ := (hcop_14.mul_left hcop_24).mul_left hcop_34
    have h1234_dvd : x₁ * x₂ * y₃ * x₄ ∣ n := hcop_123_4.mul_dvd_of_dvd_of_dvd h123_dvd hx₄_dvd
    have hcop_2_all : Nat.Coprime 2 (x₁ * x₂ * y₃ * x₄) :=
      ((hcop_2x₁.mul_right hcop_2x₂).mul_right hcop_2y₃).mul_right hcop_2x₄
    have hcop_16_all : Nat.Coprime 16 (x₁ * x₂ * y₃ * x₄) := hcop_2_all.pow_left 4
    have h16_prod_dvd : 16 * (x₁ * x₂ * y₃ * x₄) ∣ n :=
      hcop_16_all.mul_dvd_of_dvd_of_dvd h16_dvd h1234_dvd
    have h16_prod_le : 16 * (x₁ * x₂ * y₃ * x₄) ≤ n := Nat.le_of_dvd (by omega) h16_prod_dvd
    clear h16_dvd hx₁_dvd hx₂_dvd hy₃_dvd hx₄_dvd h12_dvd h123_dvd h1234_dvd h16_prod_dvd
    have h3x₁ : 3 * A₀ ≤ 4 * x₁ := by dsimp [x₁, t, s]; omega
    have h3x₂ : 3 * A₀ ≤ 4 * x₂ := by dsimp [x₂, t, s]; omega
    have h3y₃ : 3 * A₀ ≤ 8 * y₃ := by dsimp [y₃, t, s]; omega
    have h3x₄ : 3 * A₀ ≤ 4 * x₄ := by dsimp [x₄, t, s]; omega
    have hm1 : (3 * A₀) * (3 * A₀) ≤ (4 * x₁) * (4 * x₂) := Nat.mul_le_mul h3x₁ h3x₂
    have hm2 : (3 * A₀) * (3 * A₀) * (3 * A₀) ≤ ((4 * x₁) * (4 * x₂)) * (8 * y₃) :=
      Nat.mul_le_mul hm1 h3y₃
    have hm3 : (3 * A₀) * (3 * A₀) * (3 * A₀) * (3 * A₀) ≤
        (((4 * x₁) * (4 * x₂)) * (8 * y₃)) * (4 * x₄) := Nat.mul_le_mul hm2 h3x₄
    have hring_lhs : (3 * A₀) * (3 * A₀) * (3 * A₀) * (3 * A₀) = 81 * (A₀ * A₀ * A₀ * A₀) := by ring
    have hring_rhs : (((4 * x₁) * (4 * x₂)) * (8 * y₃)) * (4 * x₄) =
        32 * (16 * (x₁ * x₂ * y₃ * x₄)) := by ring
    have hpow4_pos : 1 ≤ A₀ * A₀ * A₀ * A₀ :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    omega

/-- **Unconditional Sub-Sqrt Divisor Bound for All `A₀ ≥ 16`**:
For any `n > 36036000` and `A₀ ≥ 16` with `¬ A₀ ∣ n`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, and
`∀ m < n, m + (σ 0) m ≤ n + 2`, setting `p = A₀.minFac`, `B₀ = A₀ / p`, `k = n % A₀`, and
`c = k / B₀`, we have unconditionally:
`(A₀ * c) * (A₀ * c) < n - k`, `2 * (σ 0) A₀ * (σ 0) c ≤ k + 2`, and if `B₀ = 1` then
`4 * (σ 0) k ≤ k + 2` and `k ∉ [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24]`. -/
theorem unconditional_bound_of_min_non_divisor {n A₀ : ℕ} (hn : 36036000 < n)
    (hA16 : 16 ≤ A₀) (hnot : ¬ A₀ ∣ n) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    let p := A₀.minFac
    let B₀ := A₀ / p
    let k := n % A₀
    let c := k / B₀
    (A₀ * c) * (A₀ * c) < n - k ∧
      2 * (σ 0) A₀ * (σ 0) c ≤ k + 2 ∧
      (B₀ = 1 → 4 * (σ 0) k ≤ k + 2 ∧
        k ∉ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ)) := by
  dsimp only
  have hA4 : 2 * (A₀ * A₀ * A₀ * A₀) < n := two_mul_fourth_pow_lt_of_min_non_divisor hn hA16 hmin
  obtain ⟨hp_prime, _, hp_dvd, hB₀_mul, _, _, hB_dvd,
    hB₀c, hc_pos, hc_lt_p, hc_dvd, _, _, _, _, _, hA₀c_dvd_sub, _, _, htau_A₀c, _⟩ :=
    smallest_non_divisor_structure hA16 hnot hmin
  clear hB_dvd hc_dvd hmin
  set p := A₀.minFac
  set B₀ := A₀ / p
  set k := n % A₀
  set c := k / B₀
  have hp_le_A₀ : p ≤ A₀ := Nat.le_of_dvd (by omega) hp_dvd
  have hk_lt : k < A₀ := Nat.mod_lt n (by omega)
  have hc_le_A₀ : c ≤ A₀ := by omega
  have hAc_le : A₀ * c ≤ A₀ * A₀ := Nat.mul_le_mul_left A₀ hc_le_A₀
  have hAc_sq_le : (A₀ * c) * (A₀ * c) ≤ A₀ * A₀ * A₀ * A₀ := by
    have h1 : (A₀ * c) * (A₀ * c) ≤ (A₀ * A₀) * (A₀ * A₀) := Nat.mul_le_mul hAc_le hAc_le
    have h2 : (A₀ * A₀) * (A₀ * A₀) = A₀ * A₀ * A₀ * A₀ := by ring
    rwa [h2] at h1
  have hA_le_pow4 : A₀ ≤ A₀ * A₀ * A₀ * A₀ := by
    have h1 : 1 ≤ A₀ * A₀ * A₀ := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    nlinarith
  have hsq : (A₀ * c) * (A₀ * c) < n - k := by
    clear h_all hA₀c_dvd_sub htau_A₀c
    omega
  have hAc_pos : 0 < A₀ * c := Nat.mul_pos (by omega) hc_pos
  have h2tau : 2 * (Nat.divisors (A₀ * c)).card ≤ (Nat.divisors (n - k)).card :=
    two_mul_card_divisors_le hAc_pos hA₀c_dvd_sub hsq
  rw [← sigma_zero_eq_card_divisors (A₀ * c), ← sigma_zero_eq_card_divisors (n - k),
    htau_A₀c, ← mul_assoc] at h2tau
  have hall_k := h_all (n - k) (by
    clear h_all hA₀c_dvd_sub htau_A₀c h2tau
    omega)
  have hle1 : 2 * (σ 0) A₀ * (σ 0) c ≤ k + 2 := by
    clear h_all hA₀c_dvd_sub htau_A₀c
    omega
  refine ⟨hsq, hle1, fun hB1 => ?_⟩
  have hA_eq_p : A₀ = p := by rw [← hB₀_mul, hB1, one_mul]
  have hc_eq_k : c = k := by rw [← hB₀c, hB1, one_mul]
  have htau_p : (σ 0) A₀ = 2 := by
    rw [hA_eq_p, sigma_zero_eq_card_divisors, hp_prime.divisors,
      Finset.card_pair hp_prime.ne_one.symm]
  have h4tau : 4 * (σ 0) k ≤ k + 2 := by
    rw [htau_p, hc_eq_k] at hle1
    omega
  refine ⟨h4tau, fun hmem => ?_⟩
  rw [sigma_zero_eq_card_divisors] at h4tau
  have hcheck : ∀ x ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ),
      x + 3 ≤ 4 * (Nat.divisors x).card := by decide
  have hge := hcheck k hmem
  omega

/-- **Universal Cofactor Prime Non-Divisibility & `A₀ ≤ d * g * p` Theorem**:
For any divisor `d ∣ n` (`1 ≤ d`), any offset `1 ≤ j < n / d`, let `g = Nat.gcd (n / d) j` and
`M = (n / d - j) / g`. For any prime `p` dividing `M`:
1. `¬ (g * p ∣ n / d)` and `¬ (d * g * p ∣ n)`.
2. If `∀ x, 1 ≤ x → x < A₀ → x ∣ n`, then `A₀ ≤ d * g * p`. -/
theorem min_non_divisor_le_mul_of_prime_dvd_cofactor {n d j p A₀ : ℕ} (hd_pos : 1 ≤ d)
    (hd_dvd : d ∣ n) (hj_pos : 1 ≤ j) (hj_lt : j < n / d)
    (hp_prime : p.Prime) (hp_dvd_M : p ∣ (n / d - j) / Nat.gcd (n / d) j)
    (hmin : ∀ x, 1 ≤ x → x < A₀ → x ∣ n) :
    let g := Nat.gcd (n / d) j
    ¬ (g * p ∣ n / d) ∧ ¬ (d * g * p ∣ n) ∧ A₀ ≤ d * g * p := by
  dsimp only
  obtain ⟨hg_pos, _, hg_dvd_x, _, _, _, _, hcop_xM, _⟩ :=
    gcd_cofactor_decomposition hj_pos hj_lt
  set X := n / d
  set g := Nat.gcd X j
  set M := (X - j) / g
  have hgx : g * (X / g) = X := Nat.mul_div_cancel' hg_dvd_x
  have hnot_p_xg : ¬ (p ∣ X / g) := by
    intro hpx
    have hdvd1 : p ∣ 1 := hcop_xM.gcd_eq_one ▸ Nat.dvd_gcd hpx hp_dvd_M
    exact hp_prime.not_dvd_one hdvd1
  have hnot_gp_X : ¬ (g * p ∣ X) := by
    intro hgp
    rw [← hgx] at hgp
    exact hnot_p_xg ((Nat.mul_dvd_mul_iff_left hg_pos).mp hgp)
  have hdX : d * X = n := Nat.mul_div_cancel' hd_dvd
  have hnot_dgp_n : ¬ (d * g * p ∣ n) := by
    intro hdgp
    rw [← hdX, mul_assoc] at hdgp
    exact hnot_gp_X ((Nat.mul_dvd_mul_iff_left hd_pos).mp hdgp)
  have hA_le : A₀ ≤ d * g * p := by
    by_contra hlt
    have hdgp_pos : 1 ≤ d * g * p := Nat.mul_pos (Nat.mul_pos hd_pos hg_pos) hp_prime.pos
    exact hnot_dgp_n (hmin (d * g * p) hdgp_pos (by omega))
  exact ⟨hnot_gp_X, hnot_dgp_n, hA_le⟩

/-- **Exact Coprime Decomposition of `n - k` for Small Offsets (`k * k < A₀`)**:
If `∀ d, 1 ≤ d → d < A₀ → d ∣ n` and `1 ≤ k < A₀` satisfies `∀ p, p.Prime → p ∣ k → p * k < A₀`
(which holds in particular whenever `k * k < A₀`), then `k ∣ n`, `Nat.Coprime k (n / k - 1)`,
and `(σ 0) (n - k) = (σ 0) k * (σ 0) (n / k - 1)`. -/
theorem coprime_div_sub_one_of_lt_min_non_divisor {n A₀ k : ℕ} (hn : 0 < n)
    (hk_pos : 1 ≤ k) (hk_lt : k < A₀)
    (hpk : ∀ p, p.Prime → p ∣ k → p * k < A₀)
    (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n) :
    k ∣ n ∧ Nat.Coprime k (n / k - 1) ∧ (σ 0) (n - k) = (σ 0) k * (σ 0) (n / k - 1) := by
  have hk_dvd : k ∣ n := hmin k hk_pos hk_lt
  have hcop : Nat.Coprime k (n / k - 1) := by
    by_contra hncop
    set g := Nat.gcd k (n / k - 1)
    have hg_ne1 : g ≠ 1 := hncop
    set p := g.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hg_ne1
    have hp_dvd_g : p ∣ g := g.minFac_dvd
    have hp_dvd_k : p ∣ k := dvd_trans hp_dvd_g (Nat.gcd_dvd_left k (n / k - 1))
    have hp_dvd_q1 : p ∣ (n / k - 1) := dvd_trans hp_dvd_g (Nat.gcd_dvd_right k (n / k - 1))
    have hpk_lt : p * k < A₀ := hpk p hp_prime hp_dvd_k
    have hpk_pos : 1 ≤ p * k := Nat.mul_pos hp_prime.pos hk_pos
    have hpk_dvd : p * k ∣ n := hmin (p * k) hpk_pos hpk_lt
    have hkQ : k * (n / k) = n := Nat.mul_div_cancel' hk_dvd
    have hp_dvd_q : p ∣ (n / k) := by
      rw [← hkQ, mul_comm p k] at hpk_dvd
      exact (Nat.mul_dvd_mul_iff_left hk_pos).mp hpk_dvd
    have hq_pos : 1 ≤ n / k := Nat.div_pos (Nat.le_of_dvd hn hk_dvd) hk_pos
    have hsub : n / k - (n / k - 1) = 1 := by omega
    have hp_dvd_1 : p ∣ 1 := by
      rw [← hsub]
      exact Nat.dvd_sub hp_dvd_q hp_dvd_q1
    exact hp_prime.not_dvd_one hp_dvd_1
  have hsub_eq : n - k = k * (n / k - 1) := by
    have hkQ : k * (n / k) = n := Nat.mul_div_cancel' hk_dvd
    calc n - k = k * (n / k) - k * 1 := by rw [hkQ, mul_one]
      _ = k * (n / k - 1) := (Nat.mul_sub_left_distrib k (n / k) 1).symm
  have htau : (σ 0) (n - k) = (σ 0) k * (σ 0) (n / k - 1) := by
    rw [hsub_eq, sigma_zero_mul_of_coprime hcop]
  exact ⟨hk_dvd, hcop, htau⟩

/-- **Exact Cofactor Structure & Semiprime Reduction When `2 * j₁ * j₁ < A₀`**:
If `0 < n`, `16 ≤ A₀`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, `∀ m < n, m + (σ 0) m ≤ n + 2`, and an even
half-witness `j₁` (`4 ≤ j₁`, `2 * j₁ < n`, `2 ∣ j₁`, `j₁ + 3 ≤ (σ 0) (n / 2 - j₁)`) satisfies
`2 * j₁ * j₁ < A₀`, then setting `M := n / (2 * j₁) - 1`, we have:
1. `2 * j₁ ∣ n`, `j₁ ∣ (n / 2)`, and `n / 2 - j₁ = j₁ * M`.
2. `Nat.Coprime (2 * j₁) M`, `(σ 0) (n / 2 - j₁) = (σ 0) j₁ * (σ 0) M`, and
   `(σ 0) (n - 2 * j₁) = (σ 0) (2 * j₁) * (σ 0) M`.
3. `M % 4 = 3`, `2 ∣ (σ 0) M`, and `4 ≤ (σ 0) M`.
4. If `j₁ ≤ 24` and `j₁ ≠ 22`, then `(σ 0) M = 4` and `j₁ ∈ ([16, 18, 20, 24] : List ℕ)`. -/
theorem coprime_and_four_le_of_two_mul_sq_lt_min_non_divisor {n A₀ j₁ : ℕ} (hn : 0 < n)
    (_hA16 : 16 ≤ A₀) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hj1_ge4 : 4 ≤ j₁) (h2j_lt_n : 2 * j₁ < n) (hj1_even : 2 ∣ j₁)
    (hwit : j₁ + 3 ≤ (σ 0) (n / 2 - j₁)) (hsq_lt : 2 * j₁ * j₁ < A₀) :
    let M := n / (2 * j₁) - 1
    2 * j₁ ∣ n ∧ j₁ ∣ (n / 2) ∧ n / 2 - j₁ = j₁ * M ∧
      Nat.Coprime (2 * j₁) M ∧
      (σ 0) (n / 2 - j₁) = (σ 0) j₁ * (σ 0) M ∧
      (σ 0) (n - 2 * j₁) = (σ 0) (2 * j₁) * (σ 0) M ∧
      M % 4 = 3 ∧ 2 ∣ (σ 0) M ∧ 4 ≤ (σ 0) M ∧
      j₁ / 2 + 3 ≤ (σ 0) (n / 4 - j₁ / 2) ∧
      (j₁ ≤ 24 → (σ 0) M = 4 ∧ j₁ ∈ ([16, 18, 20, 24] : List ℕ)) := by
  dsimp only
  have h2j_pos : 1 ≤ 2 * j₁ := by omega
  have h2j_lt_A₀ : 2 * j₁ < A₀ := by nlinarith
  have hpk : ∀ p, p.Prime → p ∣ 2 * j₁ → p * (2 * j₁) < A₀ := by
    intro p hp hdvd
    have hp_le : p ≤ j₁ := by
      rcases hp.dvd_mul.mp hdvd with h2 | hj
      · have := Nat.le_of_dvd (by decide) h2
        omega
      · exact Nat.le_of_dvd (by omega) hj
    have hmul : p * (2 * j₁) ≤ j₁ * (2 * j₁) := Nat.mul_le_mul_right (2 * j₁) hp_le
    nlinarith
  obtain ⟨h2j_dvd, hcop_2j, htau_2j⟩ :=
    coprime_div_sub_one_of_lt_min_non_divisor hn h2j_pos h2j_lt_A₀ hpk hmin
  set M := n / (2 * j₁) - 1
  have h8j_lt : 8 * j₁ < A₀ := by nlinarith
  have h8j_dvd : 8 * j₁ ∣ n := hmin (8 * j₁) (by omega) h8j_lt
  clear hmin hpk
  rcases h8j_dvd with ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by
    rcases eq_or_ne q 0 with rfl | hne
    · omega
    · exact Nat.pos_of_ne_zero hne
  have hdiv_2j : n / (2 * j₁) = 4 * q := by
    have heq : n = (2 * j₁) * (4 * q) := by linarith
    rw [heq, Nat.mul_div_right (4 * q) h2j_pos]
  have hM_eq : M = 4 * q - 1 := by dsimp [M]; rw [hdiv_2j]
  have hM_mod4 : M % 4 = 3 := by omega
  have hhalf_eq : n / 2 = j₁ * (4 * q) := by
    have heq : n = 2 * (j₁ * (4 * q)) := by linarith
    rw [heq, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hj1_dvd_half : j₁ ∣ (n / 2) := ⟨4 * q, hhalf_eq⟩
  have hhalf_sub : n / 2 - j₁ = j₁ * M := by
    calc n / 2 - j₁ = j₁ * (4 * q) - j₁ * 1 := by rw [hhalf_eq, mul_one]
      _ = j₁ * M := by rw [← Nat.mul_sub_left_distrib, hM_eq]
  have hcop_j1 : Nat.Coprime j₁ M := hcop_2j.coprime_mul_left
  have htau_j1 : (σ 0) (n / 2 - j₁) = (σ 0) j₁ * (σ 0) M := by
    rw [hhalf_sub, sigma_zero_mul_of_coprime hcop_j1]
  have heven_M : 2 ∣ (σ 0) M :=
    even_sigma_zero_of_mod_three_or_four (Or.inr (Or.inr hM_mod4))
  have hwit_mul : j₁ + 3 ≤ (σ 0) (j₁ * M) := by rwa [← hhalf_sub]
  have h3_le_M : 3 ≤ (σ 0) M :=
    three_le_sigma_zero_of_witness_mul (le_refl j₁) hwit_mul
  have h4_le_M : 4 ≤ (σ 0) M := by
    rcases heven_M with ⟨t, ht⟩
    omega
  have h8_dvd_n : 8 ∣ n := ⟨j₁ * q, by linarith⟩
  have hq_sub : n / 4 - j₁ / 2 = (j₁ / 2) * M := by
    have hq_eq : n / 4 = (j₁ / 2) * (4 * q) := by
      set k := j₁ / 2
      have hj_eq : j₁ = 2 * k := (Nat.mul_div_cancel' hj1_even).symm
      have hn_eq : n = 4 * (k * (4 * q)) := by rw [hq, hj_eq]; ring
      rw [hn_eq, Nat.mul_div_right _ (by decide : 0 < 4)]
    calc n / 4 - j₁ / 2 = (j₁ / 2) * (4 * q) - (j₁ / 2) * 1 := by rw [hq_eq, mul_one]
      _ = (j₁ / 2) * M := by rw [← Nat.mul_sub_left_distrib, hM_eq]
  have hcop_j2 : Nat.Coprime (j₁ / 2) M := hcop_j1.of_dvd_left (Nat.div_dvd_of_dvd hj1_even)
  have htau_q : (σ 0) (n / 4 - j₁ / 2) = (σ 0) (j₁ / 2) * (σ 0) M := by
    rw [hq_sub, sigma_zero_mul_of_coprime hcop_j2]
  have hq_wit : j₁ / 2 + 3 ≤ (σ 0) (n / 4 - j₁ / 2) := by
    rcases quarter_witness_or_singly_even_eq h8_dvd_n (by omega) (by omega) hj1_even hwit with
      hw | ⟨hj_mod4, htau_eq, _⟩
    · exact hw
    · rcases heven_M with ⟨t, ht⟩
      have hdiv_even : 2 ∣ (σ 0) (n / 4 - j₁ / 2) := ⟨(σ 0) (j₁ / 2) * t, by rw [htau_q, ht]; ring⟩
      rcases hdiv_even with ⟨s, hs⟩
      omega
  refine ⟨h2j_dvd, hj1_dvd_half, hhalf_sub, hcop_2j, htau_j1, htau_2j,
    hM_mod4, heven_M, h4_le_M, hq_wit, fun hj24 => ?_⟩
  have hall_2j := h_all (n - 2 * j₁) (by omega)
  have h2j_bound : (σ 0) (2 * j₁) * (σ 0) M ≤ 2 * j₁ + 2 := by omega
  have hjne22 : j₁ ≠ 22 := by
    rintro rfl
    have htau22 : (σ 0) 22 = 4 := by decide
    have htau44 : (σ 0) 44 = 6 := by decide
    rw [htau22] at htau_j1
    rw [show 2 * 22 = 44 from rfl, htau44] at h2j_bound
    rcases heven_M with ⟨t, ht⟩
    omega
  have hM_eq4 : (σ 0) M = 4 := by
    by_contra hne4
    rcases heven_M with ⟨t, ht⟩
    have h6_le : 6 ≤ (σ 0) M := by omega
    have h6_mul : 6 * (σ 0) (2 * j₁) ≤ (σ 0) (2 * j₁) * (σ 0) M := by nlinarith
    have h6_le_bound : 6 * (σ 0) (2 * j₁) ≤ 2 * j₁ + 2 := by omega
    rw [sigma_zero_eq_card_divisors] at h6_le_bound
    have hmod2 : j₁ % 2 = 0 := Nat.mod_eq_zero_of_dvd hj1_even
    have hcheck : ∀ j ∈ List.range 25, 4 ≤ j → j % 2 = 0 → j ≠ 22 →
        2 * j + 3 ≤ 6 * (Nat.divisors (2 * j)).card := by decide
    have hge := hcheck j₁ (List.mem_range.mpr (by omega)) hj1_ge4 hmod2 hjne22
    omega
  have hwit4 : j₁ + 3 ≤ 4 * (σ 0) j₁ := by
    rw [htau_j1, hM_eq4] at hwit
    omega
  have hnonlift4 : 4 * (σ 0) (2 * j₁) ≤ 2 * j₁ + 2 := by
    rw [hM_eq4] at h2j_bound
    omega
  have hmem := mem_semiprime_half_witness_pairs (by omega) (le_refl j₁) (dvd_refl j₁)
    hwit4 hnonlift4
  refine ⟨hM_eq4, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- **Universal Zero-Exception Odd-Quotient Witness GCD-Descent Theorem**:
For any `1 ≤ g ≤ j` with `g ∣ j`, `(j / g) % 2 = 1`, and any non-square `M` (`∀ d, d * d ≠ M`),
if `j + 3 ≤ (σ 0) (g * M)`, then `j / g + 3 ≤ (σ 0) M`. -/
theorem odd_quotient_witness_gcd_descent {g j M : ℕ} (hg : 1 ≤ g) (hgj : g ≤ j) (hdvd : g ∣ j)
    (hj'_odd : (j / g) % 2 = 1) (hnsq : ∀ d, d * d ≠ M)
    (hwit : j + 3 ≤ (σ 0) (g * M)) :
    j / g + 3 ≤ (σ 0) M := by
  have h4_le : 4 ≤ (σ 0) M := four_le_sigma_zero_of_witness_mul_not_square hgj hwit hnsq
  have heven_M : 2 ∣ (σ 0) M := even_sigma_zero_of_not_square hnsq
  have hgj' : g * (j / g) = j := Nat.mul_div_cancel' hdvd
  generalize j / g = j' at hj'_odd hgj' ⊢
  rcases eq_or_ne g 1 with rfl | hg_ne1
  · rw [one_mul] at hgj' hwit
    rwa [hgj']
  · rcases eq_or_ne j' 1 with h1 | hne1
    · omega
    · have hg_ge2 : 2 ≤ g := by omega
      have hj'_ge3 : 3 ≤ j' := by omega
      by_contra hlt
      rcases heven_M with ⟨t, ht⟩
      have hM_le : (σ 0) M ≤ j' + 1 := by omega
      have hmul : (σ 0) (g * M) ≤ (σ 0) g * (σ 0) M := sigma_zero_mul_le g M
      have hle1 : j + 3 ≤ (σ 0) g * (j' + 1) :=
        le_trans hwit (le_trans hmul (Nat.mul_le_mul_left ((σ 0) g) hM_le))
      have hg2 : 2 * (σ 0) g ≤ g + 2 := two_mul_sigma_zero_le_add_two hg
      have h2mul : 2 * (g * j' + 3) ≤ (g + 2) * (j' + 1) := by nlinarith
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hg_ge2
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj'_ge3
      rw [hc, hd] at h2mul
      have hexp : 2 * ((2 + c) * (3 + d) + 3) = (2 + c + 2) * (3 + d + 1) + c * d + 2 * c + 2 := by ring
      omega

/-- **Deterministic `j₁ = 8` Theorem When `64 ∣ (n - 16)`**:
If `2064 < n`, `8 ≤ j₁`, `∀ j, 1 ≤ j → j < j₁ → (σ 0) (n / 2 - j) ≤ j + 2`, and `64 ∣ (n - 16)`,
then `j₁ = 8`. -/
theorem eight_eq_of_dvd_64_sub_16 {n j₁ : ℕ} (hn : 2064 < n) (hj1_ge8 : 8 ≤ j₁)
    (hj1_min : ∀ j, 1 ≤ j → j < j₁ → (σ 0) (n / 2 - j) ≤ j + 2)
    (h64 : 64 ∣ (n - 16)) :
    j₁ = 8 := by
  have hdvd32 : 32 ∣ (n / 2 - 8) := by omega
  have htau : 2 * (Nat.divisors 32).card ≤ (Nat.divisors (n / 2 - 8)).card :=
    two_mul_card_divisors_le (by decide : 0 < 32) hdvd32 (by omega)
  have h32tau : (Nat.divisors 32).card = 6 := by decide
  rw [h32tau, ← sigma_zero_eq_card_divisors] at htau
  by_contra hne8
  have hlt8 : 8 < j₁ := by omega
  have hmin8 := hj1_min 8 (by decide) hlt8
  omega

/-- **Universal Sub-`A₀` Divisor Exclusion for Half-Witnesses**:
If `2 ∣ n`, `j₁ < n / 2`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, `j₁ = 2 ^ b * i₀` with `i₀ % 2 = 1`,
and `L = 2 ^ a * w₀` (`w₀ % 2 = 1`) divides `n / 2 - j₁` with `a ≤ b` and `w₀ < A₀`, then
`2 * (σ 0) (2 ^ a * w₀) ≤ j₁ + 2`. -/
theorem two_mul_sigma_zero_le_of_dvd_half_sub {n A₀ j₁ a b i₀ w₀ : ℕ}
    (h2_n : 2 ∣ n) (hj_lt : j₁ < n / 2) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (hi_odd : i₀ % 2 = 1) (hj_eq : j₁ = 2 ^ b * i₀)
    (hw_odd : w₀ % 2 = 1) (hab : a ≤ b) (hw_lt : w₀ < A₀)
    (hdvd : 2 ^ a * w₀ ∣ n / 2 - j₁) :
    2 * (σ 0) (2 ^ a * w₀) ≤ j₁ + 2 := by
  have hw_pos : 1 ≤ w₀ := by omega
  have hw_dvd_n : w₀ ∣ n := hmin w₀ hw_pos hw_lt
  have hcop2w : Nat.Coprime 2 w₀ := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have h2w_dvd_n : 2 * w₀ ∣ n := hcop2w.mul_dvd_of_dvd_of_dvd h2_n hw_dvd_n
  have hw_dvd_half : w₀ ∣ n / 2 := by
    rcases h2w_dvd_n with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have heq : n = 2 * (w₀ * q) := by linarith
    rw [heq, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hw_dvd_sub : w₀ ∣ n / 2 - j₁ := dvd_trans (dvd_mul_left w₀ (2 ^ a)) hdvd
  have hw_dvd_j1 : w₀ ∣ j₁ := by
    have h := Nat.dvd_sub hw_dvd_half hw_dvd_sub
    rwa [Nat.sub_sub_self (by omega)] at h
  have hcop_pow : Nat.Coprime w₀ (2 ^ b) := (hcop2w.pow_left b).symm
  have hw_dvd_i0 : w₀ ∣ i₀ := hcop_pow.dvd_of_dvd_mul_left (hj_eq ▸ hw_dvd_j1)
  have hw_le_i0 : w₀ ≤ i₀ := Nat.le_of_dvd (by omega) hw_dvd_i0
  have htau_L : (σ 0) (2 ^ a * w₀) = (a + 1) * (σ 0) w₀ := by
    rw [sigma_zero_mul_of_coprime (hcop2w.pow_left a), sigma_zero_pow_two]
  have hw_tau : 2 * (σ 0) w₀ ≤ w₀ + 2 := two_mul_sigma_zero_le_add_two hw_pos
  by_contra hlt
  rw [htau_L, ← mul_assoc] at hlt
  have hpow_le : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
  have hmul_le : 2 ^ a * i₀ ≤ j₁ := by
    rw [hj_eq]
    exact Nat.mul_le_mul_right i₀ hpow_le
  have hge : 2 ^ a * i₀ + 3 ≤ 2 * (a + 1) * (σ 0) w₀ := by omega
  have hi_ge : i₀ + 3 ≤ 2 * (σ 0) w₀ := odd_sub_sqrt_halving hi_odd hge
  omega

/-- **Square of `A₀` Below `Nat.sqrt (n / 2 - 1)` and `Nat.sqrt (n - 1)`**:
If `36036000 < n`, `16 ≤ A₀`, and `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, then
`A₀ * A₀ ≤ Nat.sqrt (n / 2 - 1)` and `A₀ * A₀ ≤ Nat.sqrt (n - 1)`. -/
theorem sq_min_non_divisor_le_sqrt {n A₀ : ℕ} (hn : 36036000 < n)
    (hA16 : 16 ≤ A₀) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n) :
    A₀ * A₀ ≤ Nat.sqrt (n / 2 - 1) ∧ A₀ * A₀ ≤ Nat.sqrt (n - 1) := by
  have hA4 : 2 * (A₀ * A₀ * A₀ * A₀) < n :=
    two_mul_fourth_pow_lt_of_min_non_divisor hn hA16 hmin
  have h2_n : 2 ∣ n := hmin 2 (by decide) (by omega)
  have heq : (A₀ * A₀) * (A₀ * A₀) = A₀ * A₀ * A₀ * A₀ := by ring
  exact ⟨Nat.le_sqrt.mpr (by omega), Nat.le_sqrt.mpr (by omega)⟩

/-- **Complete Minimal Half-Witness Trichotomy**:
In any minimal counterexample `n > 36036000` with `360360 ∣ n`, `∀ m < n, m + (σ 0) m ≤ n + 2`,
and `∀ x, 24 < x → x < n → ∃ u < x, x + 3 ≤ u + (σ 0) u`, there exists a minimal half-witness
`j₁ < n / 2` with `2 ∣ j₁`, `j₁ + 3 ≤ (σ 0) (n / 2 - j₁)`, `(σ 0) (2 * (n / 2 - j₁)) ≤ 2 * j₁ + 2`,
`∀ j, 1 ≤ j → j < j₁ → (σ 0) (n / 2 - j) ≤ j + 2`, and exactly one of the following holds:
1. `¬ 16 ∣ n`, `j₁ = 4`, `n % 64 = 56`, `((n - 8) / 16).Prime`, `(σ 0) (n - 8) = 10`, and
   `(σ 0) (n / 2 - 4) = 8`.
2. `16 ∣ n`, `64 ∣ (n - 16)`, `¬ 32 ∣ n`, and `j₁ = 8`.
3. `16 ∣ n`, `¬ 64 ∣ (n - 16)`, `14 ≤ j₁`, and (`¬ 2401 ∣ (n - 28) → 16 ≤ j₁`). -/
theorem minimal_half_witness_trichotomy {n : ℕ} (hn : 36036000 < n) (h360360 : 360360 ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (h_min : ∀ x, 24 < x → x < n → ∃ u < x, x + 3 ≤ u + (σ 0) u) :
    ∃ j₁ < n / 2, 2 ∣ j₁ ∧ j₁ + 3 ≤ (σ 0) (n / 2 - j₁) ∧
      (σ 0) (2 * (n / 2 - j₁)) ≤ 2 * j₁ + 2 ∧
      (∀ j, 1 ≤ j → j < j₁ → (σ 0) (n / 2 - j) ≤ j + 2) ∧
      ((¬ 16 ∣ n ∧ j₁ = 4 ∧ n % 64 = 56 ∧ ((n - 8) / 16).Prime ∧
          (σ 0) (n - 8) = 10 ∧ (σ 0) (n / 2 - 4) = 8) ∨
       (16 ∣ n ∧ 64 ∣ (n - 16) ∧ ¬ 32 ∣ n ∧ j₁ = 8) ∨
       (16 ∣ n ∧ ¬ 64 ∣ (n - 16) ∧ 14 ≤ j₁ ∧ (¬ 2401 ∣ (n - 28) → 16 ≤ j₁))) := by
  have h360 : 360 ∣ n := dvd_trans (by decide : 360 ∣ 360360) h360360
  have h2520 : 2520 ∣ n := dvd_trans (by decide : 2520 ∣ 360360) h360360
  have h24 : 24 ∣ n := dvd_trans (by decide : 24 ∣ 360360) h360360
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 360360) h360360
  have h7 : 7 ∣ n := dvd_trans (by decide : 7 ∣ 360360) h360360
  clear h360360
  obtain ⟨j₁, hj1_ge4, hj1_lt, hj1_even, hj1_ne10, hj1_wit, hj1_min, hj1_nonlift,
    hj1_not16, hj1_16, _⟩ := exists_minimal_half_witness hn h360 h_all h_min
  clear h360
  refine ⟨j₁, hj1_lt, hj1_even, hj1_wit, hj1_nonlift, hj1_min, ?_⟩
  by_cases h16 : 16 ∣ n
  · obtain ⟨hj1_ge8, hj1_ne12⟩ := hj1_16 h16
    by_cases h64 : 64 ∣ (n - 16)
    · right; left
      clear h2520 h24 h3 h7
      have hnot32 : ¬ 32 ∣ n := by omega
      exact ⟨h16, h64, hnot32, eight_eq_of_dvd_64_sub_16 (by omega) hj1_ge8 hj1_min h64⟩
    · right; right
      have h14 : 14 ≤ j₁ :=
        fourteen_le_of_not_dvd_64 hn h2520 h16 h_all h64 hj1_even hj1_ge8 hj1_ne10 hj1_ne12 hj1_wit
      clear h2520 h24
      refine ⟨h16, h64, h14, fun h2401 => ?_⟩
      have hle16 := sigma_zero_half_sub_fourteen_le hn h16 h3 h7 h2401 h_all
      clear h16 h3 h7 h2401 h_all h64
      have hj1_ne14 : j₁ ≠ 14 := by
        rintro rfl
        omega
      rcases hj1_even with ⟨t, rfl⟩
      omega
  · left
    clear h2520 h3 h7
    obtain ⟨hmod64, hp, htau8, htau4⟩ := prime_cofactor_sub_eight_of_not_dvd_16 hn h24 h16 h_all
    exact ⟨h16, hj1_not16 h16, hmod64, hp, htau8, htau4⟩

/-- For any `x > 0` and any prime `p`, `x` factors as `p ^ a * m` with `¬ p ∣ m`. -/
lemma exists_eq_prime_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ x > 0, ∃ a m, x = p ^ a * m ∧ 1 ≤ m ∧ ¬ p ∣ m := by
  intro x
  induction' x using Nat.strong_induction_on with x ih
  intro hx
  by_cases hpx : p ∣ x
  · rcases hpx with ⟨y, rfl⟩
    have hp_gt1 : 1 < p := hp.one_lt
    have hy_pos : 0 < y := by nlinarith
    have hy_lt : y < p * y := by nlinarith
    obtain ⟨a, m, rfl, hm1, hnot⟩ := ih y hy_lt hy_pos
    exact ⟨a + 1, m, by ring, hm1, hnot⟩
  · exact ⟨0, x, by simp, hx, hpx⟩

/-- For any prime `p` and any `a : ℕ`, `(σ 0) (p ^ a) = a + 1`. -/
lemma sigma_zero_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) : (σ 0) (p ^ a) = a + 1 := by
  rcases a with _ | a
  · rw [pow_zero]; decide
  · have h1 := sigma_zero_pow_succ_add_mul hp a 1
    have hp_tau : (σ 0) p = 2 := by
      rw [sigma_zero_eq_card_divisors, hp.divisors, Finset.card_pair hp.ne_one.symm]
    have h0 : (σ 0) 1 = 1 := by decide
    simp only [mul_one] at h1
    rw [hp_tau, h0] at h1
    omega

/-- **Exact Prime-Power Theorem for the Smallest Non-Divisor `A₀` (`A₀ = p ^ a`)**:
If `16 ≤ A₀`, `¬ A₀ ∣ n`, and `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, then setting `p = A₀.minFac`,
there exists `a ≥ 1` such that `A₀ = p ^ a`, `A₀ / p = p ^ (a - 1)`, `(σ 0) A₀ = a + 1`,
`(σ 0) (A₀ / p) = a`, and for every `d` with `¬ p ∣ d`, `Nat.Coprime A₀ d`. -/
theorem exists_eq_minFac_pow_of_min_non_divisor {n A₀ : ℕ} (hA16 : 16 ≤ A₀)
    (hnot : ¬ A₀ ∣ n) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n) :
    let p := A₀.minFac
    ∃ a ≥ 1, A₀ = p ^ a ∧ A₀ / p = p ^ (a - 1) ∧
      (σ 0) A₀ = a + 1 ∧ (σ 0) (A₀ / p) = a ∧
      ∀ d, ¬ p ∣ d → Nat.Coprime A₀ d := by
  dsimp only
  set p := A₀.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ A₀ := A₀.minFac_dvd
  obtain ⟨a, m, hAm, hm1, hnot_pm⟩ := exists_eq_prime_pow_mul_not_dvd hp A₀ (by omega)
  have ha_pos : 1 ≤ a := by
    rcases eq_or_ne a 0 with rfl | hne
    · simp only [pow_zero, one_mul] at hAm
      subst hAm
      exact False.elim (hnot_pm hp_dvd)
    · omega
  have hm_eq1 : m = 1 := by
    by_contra hm_ne1
    have hm_gt1 : 1 < m := by omega
    have hpa_pos : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
    have hp_gt1 : 1 < p := hp.one_lt
    have hpa_gt1 : 1 < p ^ a := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0) with ⟨k, rfl⟩
      rw [pow_succ]
      have : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      nlinarith
    have hpa_lt : p ^ a < A₀ := by nlinarith
    have hm_lt : m < A₀ := by nlinarith
    have hpa_dvd : p ^ a ∣ n := hmin (p ^ a) hpa_pos hpa_lt
    have hm_dvd : m ∣ n := hmin m hm1 hm_lt
    have hcop : Nat.Coprime (p ^ a) m := (hp.coprime_iff_not_dvd.mpr hnot_pm).pow_left a
    have hA_dvd : A₀ ∣ n := by
      rw [hAm]
      exact hcop.mul_dvd_of_dvd_of_dvd hpa_dvd hm_dvd
    exact hnot hA_dvd
  subst hm_eq1
  rw [mul_one] at hAm
  have hB_pow : A₀ / p = p ^ (a - 1) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0) with ⟨k, rfl⟩
    rw [hAm, Nat.succ_sub_one, pow_succ]
    exact Nat.mul_div_cancel (p ^ k) hp.pos
  have htau_A : (σ 0) A₀ = a + 1 := by rw [hAm, sigma_zero_prime_pow hp]
  have htau_B : (σ 0) (A₀ / p) = a := by
    rw [hB_pow, sigma_zero_prime_pow hp]
    omega
  refine ⟨a, ha_pos, hAm, hB_pow, htau_A, htau_B, fun d hnd => ?_⟩
  rw [hAm]
  exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left a

/-- **Complete Prime-Power & Remainder Inequality Theorem for `A₀`**:
If `36036000 < n`, `16 ≤ A₀`, `¬ A₀ ∣ n`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, and
`∀ m < n, m + (σ 0) m ≤ n + 2`, then setting `p = A₀.minFac`, `B₀ = A₀ / p`,
`k = n % A₀`, and `c = k / B₀`, there exists `a ≥ 1` such that:
1. `p.Prime`, `A₀ = p ^ a`, `B₀ = p ^ (a - 1)`, `(σ 0) A₀ = a + 1`, and `(σ 0) B₀ = a`.
2. `1 ≤ c`, `c < p`, and `k = p ^ (a - 1) * c`.
3. `2 * (a + 1) * (σ 0) c ≤ p ^ (a - 1) * c + 2`.
4. If `p = 2`, then `4 ≤ a`, `c = 1`, `A₀ = 2 ^ a`, and `k = 2 ^ (a - 1)`.
5. If `a = 1`, then `A₀.Prime`, `k = c`, `4 * (σ 0) k ≤ k + 2`, and
   `k ∉ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ)`. -/
theorem prime_pow_bound_of_min_non_divisor {n A₀ : ℕ} (hn : 36036000 < n)
    (hA16 : 16 ≤ A₀) (hnot : ¬ A₀ ∣ n) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    let p := A₀.minFac
    let B₀ := A₀ / p
    let k := n % A₀
    let c := k / B₀
    ∃ a ≥ 1, p.Prime ∧ A₀ = p ^ a ∧ B₀ = p ^ (a - 1) ∧
      (σ 0) A₀ = a + 1 ∧ (σ 0) B₀ = a ∧
      1 ≤ c ∧ c < p ∧ k = p ^ (a - 1) * c ∧
      2 * (a + 1) * (σ 0) c ≤ p ^ (a - 1) * c + 2 ∧
      (p = 2 → 4 ≤ a ∧ c = 1 ∧ A₀ = 2 ^ a ∧ k = 2 ^ (a - 1)) ∧
      (a = 1 → A₀.Prime ∧ k = c ∧ 4 * (σ 0) k ≤ k + 2 ∧
        k ∉ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ)) := by
  dsimp only
  obtain ⟨hp_prime, _, _, _, _, _, _, hB₀c, hc_pos, hc_lt_p, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    smallest_non_divisor_structure hA16 hnot hmin
  obtain ⟨a, ha_pos, hA_pow, hB_pow, htau_A, htau_B, _⟩ :=
    exists_eq_minFac_pow_of_min_non_divisor hA16 hnot hmin
  obtain ⟨_, h2tau_Ac, hB1_S14⟩ :=
    unconditional_bound_of_min_non_divisor hn hA16 hnot hmin h_all
  set p := A₀.minFac
  set B₀ := A₀ / p
  set k := n % A₀
  set c := k / B₀
  have hk_eq : k = p ^ (a - 1) * c := by rw [← hB_pow, hB₀c]
  have h2a_le : 2 * (a + 1) * (σ 0) c ≤ p ^ (a - 1) * c + 2 := by
    rw [htau_A, hk_eq] at h2tau_Ac
    exact h2tau_Ac
  refine ⟨a, ha_pos, hp_prime, hA_pow, hB_pow, htau_A, htau_B, hc_pos, hc_lt_p, hk_eq, h2a_le,
    fun hp2 => ?_, fun ha1 => ?_⟩
  · have hc1 : c = 1 := by omega
    have hA_pow2 : A₀ = 2 ^ a := by rw [hA_pow, hp2]
    have ha4 : 4 ≤ a := by
      by_contra hlt4
      interval_cases a <;> omega
    have hk_pow2 : k = 2 ^ (a - 1) := by rw [hk_eq, hp2, hc1, mul_one]
    exact ⟨ha4, hc1, hA_pow2, hk_pow2⟩
  · have hB1 : B₀ = 1 := by rw [hB_pow, ha1, Nat.sub_self, pow_zero]
    have hA_eq_p : A₀ = p := by rw [hA_pow, ha1, pow_one]
    have hA_prime : A₀.Prime := hA_eq_p ▸ hp_prime
    have hk_eq_c : k = c := by rw [← hB₀c, hB1, one_mul]
    obtain ⟨h4tau, hnot_mem⟩ := hB1_S14 hB1
    exact ⟨hA_prime, hk_eq_c, h4tau, hnot_mem⟩

/-- **Universal Odd-Offset Bound Across the `2`-Adic Tower (`X_r = n / 2 ^ r`)**:
If `2 ^ (r + 1) ∣ n`, `2 ^ r * j < n`, `j % 2 = 1`, and `∀ m < n, m + (σ 0) m ≤ n + 2`, then
`(r + 1) * (σ 0) (n / 2 ^ r - j) ≤ 2 ^ r * j + 2`.
In particular, `(σ 0) (n / 2 - j) ≤ j + 1` (for `4 ∣ n`) and `(σ 0) (n / 8 - j) ≤ 2 * j` (for `16 ∣ n`). -/
theorem sigma_zero_div_pow_two_sub_odd_le {n r j : ℕ} (hdvd : 2 ^ (r + 1) ∣ n)
    (hj_lt : 2 ^ r * j < n) (hj_odd : j % 2 = 1)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    (r + 1) * (σ 0) (n / 2 ^ r - j) ≤ 2 ^ r * j + 2 := by
  rcases hdvd with ⟨q, hq⟩
  have hpow_pos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  have heq : n = 2 ^ r * (2 * q) := by rw [hq, pow_succ]; ring
  have hdiv : n / 2 ^ r = 2 * q := by rw [heq, Nat.mul_div_right (2 * q) hpow_pos]
  have hj_lt_div : j < 2 * q := by nlinarith
  have hmul_pos : 1 ≤ 2 ^ r * j := Nat.mul_pos hpow_pos (by omega)
  set u := n / 2 ^ r - j
  have hu_odd : u % 2 = 1 := by dsimp [u]; omega
  have hcop : Nat.Coprime (2 ^ r) u :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left r
  have hsub_eq : n - 2 ^ r * j = 2 ^ r * u := by
    dsimp [u]
    rw [hdiv, Nat.mul_sub_left_distrib, ← heq]
  have htau : (σ 0) (n - 2 ^ r * j) = (r + 1) * (σ 0) u := by
    rw [hsub_eq, sigma_zero_mul_of_coprime hcop, sigma_zero_pow_two]
  have hall := h_all (n - 2 ^ r * j) (by omega)
  omega

/-- **Universal Cofactor Divisor Non-Divisibility & `A₀ ≤ d * g * D` Theorem**:
For any divisor `d ∣ n` (`1 ≤ d`), any offset `1 ≤ j < n / d`, let `g = Nat.gcd (n / d) j` and
`M = (n / d - j) / g`. For any divisor `D > 1` of `M`:
1. `¬ (g * D ∣ n / d)` and `¬ (d * g * D ∣ n)`.
2. If `∀ x, 1 ≤ x → x < A₀ → x ∣ n`, then `A₀ ≤ d * g * D`. -/
theorem min_non_divisor_le_mul_of_dvd_cofactor {n d j D A₀ : ℕ} (hd_pos : 1 ≤ d)
    (hd_dvd : d ∣ n) (hj_pos : 1 ≤ j) (hj_lt : j < n / d)
    (hD_gt1 : 1 < D) (hD_dvd_M : D ∣ (n / d - j) / Nat.gcd (n / d) j)
    (hmin : ∀ x, 1 ≤ x → x < A₀ → x ∣ n) :
    let g := Nat.gcd (n / d) j
    ¬ (g * D ∣ n / d) ∧ ¬ (d * g * D ∣ n) ∧ A₀ ≤ d * g * D := by
  dsimp only
  obtain ⟨hg_pos, _, hg_dvd_x, _, _, _, _, hcop_xM, _⟩ :=
    gcd_cofactor_decomposition hj_pos hj_lt
  set X := n / d
  set g := Nat.gcd X j
  set M := (X - j) / g
  have hgx : g * (X / g) = X := Nat.mul_div_cancel' hg_dvd_x
  have hnot_D_xg : ¬ (D ∣ X / g) := by
    intro hDx
    have hdvd1 : D ∣ 1 := hcop_xM.gcd_eq_one ▸ Nat.dvd_gcd hDx hD_dvd_M
    have := Nat.le_of_dvd (by decide) hdvd1
    omega
  have hnot_gD_X : ¬ (g * D ∣ X) := by
    intro hgD
    rw [← hgx] at hgD
    exact hnot_D_xg ((Nat.mul_dvd_mul_iff_left hg_pos).mp hgD)
  have hdX : d * X = n := Nat.mul_div_cancel' hd_dvd
  have hnot_dgD_n : ¬ (d * g * D ∣ n) := by
    intro hdgD
    rw [← hdX, mul_assoc] at hdgD
    exact hnot_gD_X ((Nat.mul_dvd_mul_iff_left hd_pos).mp hdgD)
  have hA_le : A₀ ≤ d * g * D := by
    by_contra hlt
    have hdgD_pos : 1 ≤ d * g * D := Nat.mul_pos (Nat.mul_pos hd_pos hg_pos) (by omega)
    exact hnot_dgD_n (hmin (d * g * D) hdgD_pos (by omega))
  exact ⟨hnot_gD_X, hnot_dgD_n, hA_le⟩

/-- **Forbidden `S₁₃` Modulo Residues for Prime `A₀`**:
If `36036000 < n`, `360360 ∣ n`, `16 ≤ A₀`, `¬ A₀ ∣ n`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`,
`∀ m < n, m + (σ 0) m ≤ n + 2`, and `A₀.Prime`, then:
1. `17 ≤ A₀` and `n % A₀ ∉ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ)`.
2. For every `m ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 20, 24] : List ℕ)`, `n % A₀ ≠ m % A₀`.
3. In particular, if `A₀ = 17`, then `n % 17 ∈ ([11, 13, 14, 15] : List ℕ)`. -/
theorem prime_min_non_divisor_mod_constraints {n A₀ : ℕ} (hn : 36036000 < n)
    (h360360 : 360360 ∣ n) (hA16 : 16 ≤ A₀) (hnot : ¬ A₀ ∣ n)
    (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) (hA_prime : A₀.Prime) :
    17 ≤ A₀ ∧
      n % A₀ ∉ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ) ∧
      (∀ m ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 20, 24] : List ℕ), n % A₀ ≠ m % A₀) ∧
      (A₀ = 17 → n % 17 ∈ ([11, 13, 14, 15] : List ℕ)) := by
  have h360 : 360 ∣ n := dvd_trans (by decide : 360 ∣ 360360) h360360
  clear h360360
  have hA17 : 17 ≤ A₀ := by
    by_contra hlt17
    have hA_eq16 : A₀ = 16 := by omega
    subst hA_eq16
    exact absurd hA_prime (by decide)
  have hB1 : A₀ / A₀.minFac = 1 := by
    rw [hA_prime.minFac_eq]
    exact Nat.div_self hA_prime.pos
  obtain ⟨_, _, hB1_S14⟩ := unconditional_bound_of_min_non_divisor hn hA16 hnot hmin h_all
  obtain ⟨_, hnot_S14⟩ := hB1_S14 hB1
  clear hB1_S14
  have hA4 : 2 * (A₀ * A₀ * A₀ * A₀) < n :=
    two_mul_fourth_pow_lt_of_min_non_divisor hn hA16 hmin
  have hA2 : 256 ≤ A₀ * A₀ := by nlinarith
  have hA3 : 256 * A₀ ≤ A₀ * A₀ * A₀ := by nlinarith
  have h162A : 162 * A₀ < A₀ * A₀ * A₀ * A₀ := by nlinarith
  have hA_lt_bound : A₀ < (n - 24) / 162 := by omega
  have hnot_mod_S13 :
      ∀ m ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 20, 24] : List ℕ), n % A₀ ≠ m % A₀ := by
    intro m hm heq
    have hm_le : m ≤ 24 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    have hn_mod : A₀ * (n / A₀) + n % A₀ = n := Nat.div_add_mod n A₀
    have hm_mod : A₀ * (m / A₀) + m % A₀ = m := Nat.div_add_mod m A₀
    have hdvd : A₀ ∣ (n - m) := ⟨n / A₀ - m / A₀, by rw [Nat.mul_sub_left_distrib]; omega⟩
    exact not_dvd_sub_of_mem_S13 h360 (by omega) h_all hm hA_prime (by omega) hA_lt_bound hdvd
  refine ⟨hA17, hnot_S14, hnot_mod_S13, fun h17 => ?_⟩
  subst h17
  have hmem17 := mod_seventeen_mem_of_no_witness h360 (by omega) h_all
  clear h360 hnot_mod_S13
  have hne0 : n % 17 ≠ 0 := by
    intro h0
    exact hnot (Nat.dvd_of_mod_eq_zero h0)
  have hne16 : n % 17 ≠ 16 := by
    intro h16
    apply hnot_S14
    rw [h16]
    decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem17 ⊢
  omega

/-- **Complete Classification of Composite Smallest Non-Divisors `A₀ ≤ 32`**:
If `36036000 < n`, `16 ≤ A₀`, `A₀ ≤ 32`, `¬ A₀ ∣ n`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`,
`∀ m < n, m + (σ 0) m ≤ n + 2`, and ` ¬ A₀.Prime`, then:
`(A₀ = 16 ∧ n % A₀ = 8) ∨ (A₀ = 25 ∧ n % A₀ ∈ ([5, 10, 15, 20] : List ℕ)) ∨
 (A₀ = 27 ∧ (n % A₀ = 9 ∨ n % A₀ = 18)) ∨ (A₀ = 32 ∧ n % A₀ = 16)`. -/
theorem composite_min_non_divisor_le_32_classification {n A₀ : ℕ} (hn : 36036000 < n)
    (hA16 : 16 ≤ A₀) (hA32 : A₀ ≤ 32) (hnot : ¬ A₀ ∣ n)
    (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) (hnot_prime : ¬ A₀.Prime) :
    (A₀ = 16 ∧ n % A₀ = 8) ∨
      (A₀ = 25 ∧ n % A₀ ∈ ([5, 10, 15, 20] : List ℕ)) ∨
      (A₀ = 27 ∧ (n % A₀ = 9 ∨ n % A₀ = 18)) ∨
      (A₀ = 32 ∧ n % A₀ = 16) := by
  obtain ⟨a, ha_pos, hp_prime, hA_pow, _, _, _, hc_pos, hc_lt_p, hk_eq, _, _, ha1_struct⟩ :=
    prime_pow_bound_of_min_non_divisor hn hA16 hnot hmin h_all
  set p := A₀.minFac
  set k := n % A₀
  set c := k / (A₀ / p)
  have ha_ge2 : 2 ≤ a := by
    by_contra hlt2
    have ha1 : a = 1 := by omega
    exact hnot_prime (ha1_struct ha1).1
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hp_sq_le : p * p ≤ A₀ := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha_ge2
    rw [hA_pow, pow_add, sq]
    have hpb : 1 ≤ p ^ b := Nat.one_le_pow b p hp_prime.pos
    nlinarith
  have hp_le5 : p ≤ 5 := by nlinarith
  have ha_le5 : a ≤ 5 := by
    by_contra hgt5
    have ha6 : 6 ≤ a := by omega
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha6
    have hpow2 : 2 ^ (6 + b) ≤ p ^ (6 + b) := Nat.pow_le_pow_left hp_ge2 (6 + b)
    have h64 : 64 ≤ 2 ^ (6 + b) := by
      rw [pow_add]
      have : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
      omega
    omega
  interval_cases p
  · interval_cases a
    · exfalso; revert hA_pow; omega
    · exfalso; revert hA_pow; omega
    · left
      have hc1 : c = 1 := by omega
      exact ⟨by omega, by rw [hk_eq, hc1]; decide⟩
    · right; right; right
      have hc1 : c = 1 := by omega
      exact ⟨by omega, by rw [hk_eq, hc1]; decide⟩
  · interval_cases a
    · exfalso; revert hA_pow; omega
    · right; right; left
      refine ⟨by omega, ?_⟩
      rw [hk_eq]
      omega
    · exfalso; revert hA_pow; omega
    · exfalso; revert hA_pow; omega
  · exact False.elim (absurd hp_prime (by decide))
  · interval_cases a
    · right; left
      refine ⟨by omega, ?_⟩
      rw [hk_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · exfalso; revert hA_pow; omega
    · exfalso; revert hA_pow; omega
    · exfalso; revert hA_pow; omega

/-- **Strict Interior Divisor Coprimality Theorem (`Nat.Coprime n (n / k - 1)`)**:
If `1 ≤ k`, `k < n`, `k ∣ n`, and for every prime `p ∣ k`, `p * k ∣ n`, then:
1. `Nat.Coprime n (n / k - 1)` and `Nat.Coprime k (n / k - 1)`.
2. `(σ 0) (n - k) = (σ 0) k * (σ 0) (n / k - 1)`.
3. If `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, then for every divisor `D > 1` of `n / k - 1`,
   `¬ D ∣ n` and `A₀ ≤ D`. -/
theorem coprime_self_div_sub_one_of_mul_prime_dvd {n k A₀ : ℕ}
    (hk_pos : 1 ≤ k) (hk_lt : k < n) (hk_dvd : k ∣ n)
    (hpk : ∀ p, p.Prime → p ∣ k → p * k ∣ n)
    (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n) :
    Nat.Coprime n (n / k - 1) ∧
      Nat.Coprime k (n / k - 1) ∧
      (σ 0) (n - k) = (σ 0) k * (σ 0) (n / k - 1) ∧
      ∀ D > 1, D ∣ (n / k - 1) → ¬ D ∣ n ∧ A₀ ≤ D := by
  have hk_mul : k * (n / k) = n := Nat.mul_div_cancel' hk_dvd
  have hdiv_gt1 : 1 < n / k := by nlinarith
  have hcop_n : Nat.Coprime n (n / k - 1) := by
    refine Nat.coprime_of_dvd (fun p hp hp_n hp_sub => ?_)
    have hp_not_div : ¬ p ∣ (n / k) := by
      intro hp_div
      have hdvd1 : p ∣ 1 := by
        have h := Nat.dvd_sub hp_div hp_sub
        rwa [Nat.sub_sub_self (by omega)] at h
      exact hp.not_dvd_one hdvd1
    rw [← hk_mul] at hp_n
    rcases hp.dvd_mul.mp hp_n with hp_k | hp_nk
    · obtain ⟨q, hq⟩ := hpk p hp hp_k
      have hp_nk : p ∣ (n / k) := ⟨q, by nlinarith⟩
      exact hp_not_div hp_nk
    · exact hp_not_div hp_nk
  have hcop_k : Nat.Coprime k (n / k - 1) := hcop_n.of_dvd_left hk_dvd
  have hsub_eq : n - k = k * (n / k - 1) := by
    rw [Nat.mul_sub_left_distrib, hk_mul, mul_one]
  have htau : (σ 0) (n - k) = (σ 0) k * (σ 0) (n / k - 1) := by
    rw [hsub_eq, sigma_zero_mul_of_coprime hcop_k]
  refine ⟨hcop_n, hcop_k, htau, fun D hD_gt1 hD_dvd => ?_⟩
  have hnot_D_n : ¬ D ∣ n := by
    intro hDn
    have hdvd1 : D ∣ 1 := hcop_n.gcd_eq_one ▸ Nat.dvd_gcd hDn hD_dvd
    have := Nat.le_of_dvd (by decide) hdvd1
    omega
  have hA_le : A₀ ≤ D := by
    by_contra hlt
    exact hnot_D_n (hmin D (by omega) (by omega))
  exact ⟨hnot_D_n, hA_le⟩

/-- **Exact Remainder Locking `n % D = 2 * j₁` for All Cofactor Divisors When `2 * j₁ * j₁ < A₀`**:
If `0 < n`, `16 ≤ A₀`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, `∀ m < n, m + (σ 0) m ≤ n + 2`, and an even
half-witness `j₁` (`4 ≤ j₁`, `2 * j₁ < n`, `2 ∣ j₁`, `j₁ + 3 ≤ (σ 0) (n / 2 - j₁)`) satisfies
`2 * j₁ * j₁ < A₀`, then setting `M := n / (2 * j₁) - 1` and `q := M.minFac`:
1. `Nat.Coprime n M`, `q.Prime`, `q ∣ M`, `¬ q ∣ n`, `A₀ ≤ q`, `q * q ≤ M`, and `A₀ * A₀ ≤ M`.
2. For every divisor `D > 1` of `M`, `¬ D ∣ n`, `A₀ ≤ D`, and `n % D = 2 * j₁`. -/
theorem divisor_of_half_witness_cofactor_mod_eq {n A₀ j₁ : ℕ} (hn : 0 < n)
    (hA16 : 16 ≤ A₀) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hj1_ge4 : 4 ≤ j₁) (h2j_lt_n : 2 * j₁ < n) (hj1_even : 2 ∣ j₁)
    (hwit : j₁ + 3 ≤ (σ 0) (n / 2 - j₁)) (hsq_lt : 2 * j₁ * j₁ < A₀) :
    let M := n / (2 * j₁) - 1
    let q := M.minFac
    Nat.Coprime n M ∧ q.Prime ∧ q ∣ M ∧ ¬ q ∣ n ∧ A₀ ≤ q ∧ q * q ≤ M ∧ A₀ * A₀ ≤ M ∧
      ∀ D > 1, D ∣ M → ¬ D ∣ n ∧ A₀ ≤ D ∧ n % D = 2 * j₁ := by
  dsimp only
  obtain ⟨h2j_dvd, _, _, _, _, _, _, _, h4_le_M, _, _⟩ :=
    coprime_and_four_le_of_two_mul_sq_lt_min_non_divisor hn hA16 hmin h_all
      hj1_ge4 h2j_lt_n hj1_even hwit hsq_lt
  have h2j_pos : 1 ≤ 2 * j₁ := by omega
  have h2j_lt_A₀ : 2 * j₁ < A₀ := by nlinarith
  have hpk : ∀ p, p.Prime → p ∣ 2 * j₁ → p * (2 * j₁) ∣ n := by
    intro p hp hdvd
    have hp_le : p ≤ j₁ := by
      rcases hp.dvd_mul.mp hdvd with h2 | hj
      · have := Nat.le_of_dvd (by decide) h2
        omega
      · exact Nat.le_of_dvd (by omega) hj
    have hmul : p * (2 * j₁) ≤ j₁ * (2 * j₁) := Nat.mul_le_mul_right (2 * j₁) hp_le
    exact hmin (p * (2 * j₁)) (Nat.mul_pos hp.pos h2j_pos) (by nlinarith)
  obtain ⟨hcop_n, _, _, hD_prop⟩ :=
    coprime_self_div_sub_one_of_mul_prime_dvd h2j_pos h2j_lt_n h2j_dvd hpk hmin
  set M := n / (2 * j₁) - 1
  have h2j_mul : (2 * j₁) * (n / (2 * j₁)) = n := Nat.mul_div_cancel' h2j_dvd
  have hsub_eq : n - 2 * j₁ = (2 * j₁) * M := by
    dsimp [M]
    rw [Nat.mul_sub_left_distrib, h2j_mul, mul_one]
  have hD_all : ∀ D > 1, D ∣ M → ¬ D ∣ n ∧ A₀ ≤ D ∧ n % D = 2 * j₁ := by
    intro D hD_gt1 hD_dvd
    obtain ⟨hnot_D, hA_le_D⟩ := hD_prop D hD_gt1 hD_dvd
    rcases hD_dvd with ⟨r, hr⟩
    have hmul_eq : (2 * j₁) * M = D * (2 * j₁ * r) := by rw [hr]; ring
    have hn_eq : n = D * (2 * j₁ * r) + 2 * j₁ := by omega
    have hmod_eq : n % D = 2 * j₁ := by
      rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hnot_D, hA_le_D, hmod_eq⟩
  have hM_gt1 : 1 < M := by
    by_contra hle1
    interval_cases M
    · have : (σ 0) 0 = 0 := by decide
      omega
    · have : (σ 0) 1 = 1 := by decide
      omega
  have hM_not_prime : ¬ M.Prime := by
    intro hpM
    have htau2 : (σ 0) M = 2 := by
      rw [sigma_zero_eq_card_divisors, hpM.divisors, Finset.card_pair hpM.ne_one.symm]
    omega
  set q := M.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ M := M.minFac_dvd
  have hq_sq_le : q * q ≤ M := by
    have h := Nat.minFac_sq_le_self (by omega : 0 < M) hM_not_prime
    rwa [sq] at h
  obtain ⟨hnot_q, hA_le_q, _⟩ := hD_all q hq_prime.one_lt hq_dvd
  have hA_sq_le : A₀ * A₀ ≤ M := le_trans (Nat.mul_le_mul hA_le_q hA_le_q) hq_sq_le
  exact ⟨hcop_n, hq_prime, hq_dvd, hnot_q, hA_le_q, hq_sq_le, hA_sq_le, hD_all⟩

/-- **Complete Prime-Cofactor Structure of `n - 16` When `64 ∣ (n - 16)`**:
If `36036000 < n`, `64 ∣ (n - 16)`, and `∀ m < n, m + (σ 0) m ≤ n + 2`, then there exists
`a ∈ ([6, 7, 8] : List ℕ)` such that `2 ^ a ∣ (n - 16)`, `¬ 2 ^ (a + 1) ∣ (n - 16)`,
`((n - 16) / 2 ^ a).Prime`, and `(σ 0) (n / 2 - 8) = 2 * a`. -/
theorem exists_prime_cofactor_sub_sixteen_of_dvd_64 {n : ℕ} (hn : 36036000 < n)
    (h64 : 64 ∣ (n - 16)) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    ∃ a ∈ ([6, 7, 8] : List ℕ), 2 ^ a ∣ (n - 16) ∧ ¬ 2 ^ (a + 1) ∣ (n - 16) ∧
      ((n - 16) / 2 ^ a).Prime ∧ (σ 0) (n / 2 - 8) = 2 * a := by
  have hnot512 : ¬ 512 ∣ (n - 16) := not_dvd_512_sub_sixteen hn h_all
  by_cases h128 : 128 ∣ (n - 16)
  · by_cases h256 : 256 ∣ (n - 16)
    · obtain ⟨hp, htau⟩ :=
        prime_cofactor_sub_sixteen_of_pow_two hn (a := 8) (by decide) (by decide) h256 hnot512 h_all
      exact ⟨8, by decide, h256, hnot512, hp, htau⟩
    · obtain ⟨hp, htau⟩ :=
        prime_cofactor_sub_sixteen_of_pow_two hn (a := 7) (by decide) (by decide) h128 h256 h_all
      exact ⟨7, by decide, h128, h256, hp, htau⟩
  · obtain ⟨hp, htau⟩ :=
      prime_cofactor_sub_sixteen_of_pow_two hn (a := 6) (by decide) (by decide) h64 h128 h_all
    exact ⟨6, by decide, h64, h128, hp, htau⟩

/-- **Exact `A₀ = 16` and Dual Prime Cofactors `(n - 8) / 16`, `(n - 24) / 96` When `¬ 16 ∣ n`**:
If `36036000 < n`, `360360 ∣ n`, `16 ≤ A₀`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, `¬ 16 ∣ n`, and
`∀ m < n, m + (σ 0) m ≤ n + 2`, then `A₀ = 16`, `n % 64 = 56`, `((n - 8) / 16).Prime`, and
`((n - 24) / 96).Prime`. -/
theorem eq_sixteen_and_prime_cofactors_of_not_dvd_16 {n A₀ : ℕ} (hn : 36036000 < n)
    (h360360 : 360360 ∣ n) (hA16 : 16 ≤ A₀) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (hnot16 : ¬ 16 ∣ n) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    A₀ = 16 ∧ n % 64 = 56 ∧ ((n - 8) / 16).Prime ∧ ((n - 24) / 96).Prime := by
  have h72 : 72 ∣ n := dvd_trans (by decide : 72 ∣ 360360) h360360
  have h24 : 24 ∣ n := dvd_trans (by decide : 24 ∣ 360360) h360360
  clear h360360
  have hA_eq16 : A₀ = 16 := by
    by_contra hne16
    exact hnot16 (hmin 16 (by decide) (by omega))
  obtain ⟨hmod64, hp8, _, _⟩ := prime_cofactor_sub_eight_of_not_dvd_16 hn h24 hnot16 h_all
  rcases prime_cofactor_8_and_24 h72 (by omega) h_all with ⟨h16, _, _⟩ | ⟨_, _, hp24⟩
  · exact False.elim (hnot16 h16)
  · exact ⟨hA_eq16, hmod64, hp8, hp24⟩

/-- **Forbidden Prime Factors of `n - 16` When `16 ∣ n`**:
If `36036000 < n`, `504 ∣ n`, `16 ∣ n`, `∀ m < n, m + (σ 0) m ≤ n + 2`, and `q` is a prime with
`7 ≤ q < (n - 16) / 256`, then `¬ q ∣ (n - 16)`. -/
theorem not_dvd_sub_sixteen_of_dvd_16 {n q : ℕ} (hn : 36036000 < n) (h504 : 504 ∣ n)
    (h16 : 16 ∣ n) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hq_lt : q < (n - 16) / 256) :
    ¬ q ∣ (n - 16) := by
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 504) h504
  have h7 : 7 ∣ n := dvd_trans (by decide : 7 ∣ 504) h504
  clear h504
  by_cases h32 : 32 ∣ (n - 16)
  · by_cases h64 : 64 ∣ (n - 16)
    · obtain ⟨a, ha_mem, hdvd, _, hp, _⟩ :=
        exists_prime_cofactor_sub_sixteen_of_dvd_64 hn h64 h_all
      clear h3 h7 h16 h32 h64
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem
      rcases ha_mem with rfl | rfl | rfl
      · change 64 ∣ (n - 16) at hdvd
        have heq : n - 16 = 64 * ((n - 16) / 64) := (Nat.mul_div_cancel' hdvd).symm
        exact not_dvd_of_prime_cofactor heq (by decide) hp hq hq7 (by omega)
      · change 128 ∣ (n - 16) at hdvd
        have heq : n - 16 = 128 * ((n - 16) / 128) := (Nat.mul_div_cancel' hdvd).symm
        exact not_dvd_of_prime_cofactor heq (by decide) hp hq hq7 (by omega)
      · change 256 ∣ (n - 16) at hdvd
        have heq : n - 16 = 256 * ((n - 16) / 256) := (Nat.mul_div_cancel' hdvd).symm
        exact not_dvd_of_prime_cofactor heq (by decide) hp hq hq7 (by omega)
    · clear h3 h16
      have h1 : 1 < (n - 16) / 32 := by omega
      have hlt : 32 * ((n - 16) / 32) < n := by omega
      have hcop2 : Nat.Coprime 2 ((n - 16) / 32) :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hcop32 : Nat.Coprime 32 ((n - 16) / 32) := hcop2.pow_left 5
      have hmod7 : ((n - 16) / 32) % 7 = 3 ∨ ((n - 16) / 32) % 7 = 5 ∨ ((n - 16) / 32) % 7 = 6 := by
        left; omega
      have htau : n + 3 ≤ 32 * ((n - 16) / 32) + 4 * (σ 0) 32 := by
        rw [sigma_zero_eq_card_divisors]
        have : (Nat.divisors 32).card = 6 := by decide
        omega
      have hp : ((n - 16) / 32).Prime :=
        prime_cofactor_of_mod_seven h1 hlt hcop32 hmod7 htau h_all
      clear h7 h64
      exact not_dvd_of_prime_cofactor (s := 32) (P := (n - 16) / 32)
        (by omega) (by decide) hp hq hq7 (by omega)
  · clear h7
    have h1 : 1 < n / 16 - 1 := by omega
    have hlt : 16 * (n / 16 - 1) < n := by omega
    have hcop2 : Nat.Coprime 2 (n / 16 - 1) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcop16 : Nat.Coprime 16 (n / 16 - 1) := hcop2.pow_left 4
    have hmod3 : (n / 16 - 1) % 3 = 2 ∨ (n / 16 - 1) % 4 = 3 := by left; omega
    have htau : n + 3 ≤ 16 * (n / 16 - 1) + 4 * (σ 0) 16 := by
      rw [sigma_zero_eq_card_divisors]
      have : (Nat.divisors 16).card = 5 := by decide
      omega
    have hp : (n / 16 - 1).Prime :=
      prime_cofactor_of_no_witness h1 hlt hcop16 hmod3 htau h_all
    clear h3 h32
    exact not_dvd_of_prime_cofactor (s := 16) (P := n / 16 - 1)
      (by omega) (by decide) hp hq hq7 (by omega)

/-- **Universal `S₁₄` Forbidden Prime Factor Theorem When `16 ∣ n`**:
If `36036000 < n`, `360360 ∣ n`, `16 ∣ n`, `∀ m < n, m + (σ 0) m ≤ n + 2`,
`k ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ)`, and `q` is a prime with
`7 ≤ q < (n - 24) / 256`, then `¬ q ∣ (n - k)`. -/
theorem not_dvd_sub_of_mem_S14_of_dvd_16 {n k q : ℕ} (hn : 36036000 < n)
    (h360360 : 360360 ∣ n) (h16 : 16 ∣ n) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hk : k ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ))
    (hq : q.Prime) (hq7 : 7 ≤ q) (hq_lt : q < (n - 24) / 256) :
    ¬ q ∣ (n - k) := by
  have h360 : 360 ∣ n := dvd_trans (by decide : 360 ∣ 360360) h360360
  have h504 : 504 ∣ n := dvd_trans (by decide : 504 ∣ 360360) h360360
  clear h360360
  rcases eq_or_ne k 16 with rfl | hne16
  · exact not_dvd_sub_sixteen_of_dvd_16 hn h504 h16 h_all hq hq7 (by omega)
  · have hk13 : k ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 20, 24] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
      · right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; right; right; right; left; rfl
      · exact False.elim (hne16 rfl)
      · right; right; right; right; right; right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; right; right; right; right; right; right; rfl
    exact not_dvd_sub_of_mem_S13 h360 (by omega) h_all hk13 hq hq7 (by omega)

/-- **Exact Modulo 17, 19, and 23 Residue Constraints When `16 ∣ n`**:
If `36036000 < n`, `360360 ∣ n`, `16 ∣ n`, and `∀ m < n, m + (σ 0) m ≤ n + 2`, then:
1. `n % 17 ∈ ([0, 11, 13, 14, 15] : List ℕ)`
2. `n % 19 ∈ ([0, 7, 11, 13, 14, 15, 17] : List ℕ)`
3. `n % 23 ∈ ([0, 7, 11, 13, 14, 15, 17, 19, 21, 22] : List ℕ)`. -/
theorem mod_17_19_23_of_dvd_16 {n : ℕ} (hn : 36036000 < n) (h360360 : 360360 ∣ n)
    (h16 : 16 ∣ n) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) :
    n % 17 ∈ ([0, 11, 13, 14, 15] : List ℕ) ∧
      n % 19 ∈ ([0, 7, 11, 13, 14, 15, 17] : List ℕ) ∧
      n % 23 ∈ ([0, 7, 11, 13, 14, 15, 17, 19, 21, 22] : List ℕ) := by
  have hmod : ∀ q : ℕ, q.Prime → 7 ≤ q → q ≤ 23 →
      ∀ k ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ), n % q ≠ k % q := by
    intro q hq hq7 hq23 k hk heq
    have hk_le : k ≤ 24 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    have hn_mod : q * (n / q) + n % q = n := Nat.div_add_mod n q
    have hk_mod : q * (k / q) + k % q = k := Nat.div_add_mod k q
    have hdvd : q ∣ (n - k) := by
      clear h360360 h16 h_all
      exact ⟨n / q - k / q, by rw [Nat.mul_sub_left_distrib]; omega⟩
    have hq_lt : q < (n - 24) / 256 := by
      clear h360360 h16 h_all
      omega
    exact not_dvd_sub_of_mem_S14_of_dvd_16 hn h360360 h16 h_all hk hq hq7 hq_lt hdvd
  clear h360360 h16 h_all
  refine ⟨?_, ?_, ?_⟩
  · have h17 := hmod 17 (by decide) (by decide) (by decide)
    have h1 := h17 1 (by decide); have h2 := h17 2 (by decide); have h3 := h17 3 (by decide)
    have h4 := h17 4 (by decide); have h5 := h17 5 (by decide); have h6 := h17 6 (by decide)
    have h8 := h17 8 (by decide); have h9 := h17 9 (by decide); have h10 := h17 10 (by decide)
    have h12 := h17 12 (by decide); have h16 := h17 16 (by decide); have h24 := h17 24 (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · have h19 := hmod 19 (by decide) (by decide) (by decide)
    have h1 := h19 1 (by decide); have h2 := h19 2 (by decide); have h3 := h19 3 (by decide)
    have h4 := h19 4 (by decide); have h5 := h19 5 (by decide); have h6 := h19 6 (by decide)
    have h8 := h19 8 (by decide); have h9 := h19 9 (by decide); have h10 := h19 10 (by decide)
    have h12 := h19 12 (by decide); have h16 := h19 16 (by decide); have h18 := h19 18 (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · have h23 := hmod 23 (by decide) (by decide) (by decide)
    have h1 := h23 1 (by decide); have h2 := h23 2 (by decide); have h3 := h23 3 (by decide)
    have h4 := h23 4 (by decide); have h5 := h23 5 (by decide); have h6 := h23 6 (by decide)
    have h8 := h23 8 (by decide); have h9 := h23 9 (by decide); have h10 := h23 10 (by decide)
    have h12 := h23 12 (by decide); have h16 := h23 16 (by decide); have h18 := h23 18 (by decide)
    have h20 := h23 20 (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- **Universal `S₁₄` Forbidden Divisor Interval Theorem (`256 < d < (n - 24) / 256`) When `16 ∣ n`**:
If `36036000 < n`, `360360 ∣ n`, `16 ∣ n`, `∀ m < n, m + (σ 0) m ≤ n + 2`, and `d` is any integer
with `256 < d < (n - 24) / 256`, then:
1. For every `k ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ)`, `¬ d ∣ (n - k)`.
2. `n % d ∉ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ)`. -/
theorem not_dvd_sub_of_mem_S14_interval_of_dvd_16 {n d : ℕ} (hn : 36036000 < n)
    (h360360 : 360360 ∣ n) (h16 : 16 ∣ n) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hd_gt : 256 < d) (hd_lt : d < (n - 24) / 256) :
    (∀ k ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ), ¬ d ∣ (n - k)) ∧
      n % d ∉ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ) := by
  have h360 : 360 ∣ n := dvd_trans (by decide : 360 ∣ 360360) h360360
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 360360) h360360
  have h7 : 7 ∣ n := dvd_trans (by decide : 7 ∣ 360360) h360360
  clear h360360
  have hnot_dvd :
      ∀ k ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24] : List ℕ), ¬ d ∣ (n - k) := by
    intro k hk
    rcases eq_or_ne k 16 with rfl | hne16
    · clear h360 hk
      by_cases h32 : 32 ∣ (n - 16)
      · by_cases h64 : 64 ∣ (n - 16)
        · obtain ⟨a, ha_mem, hdvd, _, hp, _⟩ :=
            exists_prime_cofactor_sub_sixteen_of_dvd_64 hn h64 h_all
          clear h3 h7 h16 h32 h64
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem
          rcases ha_mem with rfl | rfl | rfl
          · change 64 ∣ (n - 16) at hdvd
            have heq : n - 16 = 64 * ((n - 16) / 64) := (Nat.mul_div_cancel' hdvd).symm
            exact not_dvd_of_prime_cofactor_interval heq (by decide) (by omega) (by omega) hp
          · change 128 ∣ (n - 16) at hdvd
            have heq : n - 16 = 128 * ((n - 16) / 128) := (Nat.mul_div_cancel' hdvd).symm
            exact not_dvd_of_prime_cofactor_interval heq (by decide) (by omega) (by omega) hp
          · change 256 ∣ (n - 16) at hdvd
            have heq : n - 16 = 256 * ((n - 16) / 256) := (Nat.mul_div_cancel' hdvd).symm
            exact not_dvd_of_prime_cofactor_interval heq (by decide) (by omega) (by omega) hp
        · clear h3 h16
          have h1 : 1 < (n - 16) / 32 := by omega
          have hlt : 32 * ((n - 16) / 32) < n := by omega
          have hcop2 : Nat.Coprime 2 ((n - 16) / 32) :=
            Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
          have hcop32 : Nat.Coprime 32 ((n - 16) / 32) := hcop2.pow_left 5
          have hmod7 :
              ((n - 16) / 32) % 7 = 3 ∨ ((n - 16) / 32) % 7 = 5 ∨ ((n - 16) / 32) % 7 = 6 := by
            left; omega
          have htau : n + 3 ≤ 32 * ((n - 16) / 32) + 4 * (σ 0) 32 := by
            rw [sigma_zero_eq_card_divisors]
            have : (Nat.divisors 32).card = 6 := by decide
            omega
          have hp : ((n - 16) / 32).Prime :=
            prime_cofactor_of_mod_seven h1 hlt hcop32 hmod7 htau h_all
          clear h7 h64
          exact not_dvd_of_prime_cofactor_interval (s := 32) (P := (n - 16) / 32)
            (by omega) (by decide) (by omega) (by omega) hp
      · clear h7
        have h1 : 1 < n / 16 - 1 := by omega
        have hlt : 16 * (n / 16 - 1) < n := by omega
        have hcop2 : Nat.Coprime 2 (n / 16 - 1) :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        have hcop16 : Nat.Coprime 16 (n / 16 - 1) := hcop2.pow_left 4
        have hmod3 : (n / 16 - 1) % 3 = 2 ∨ (n / 16 - 1) % 4 = 3 := by left; omega
        have htau : n + 3 ≤ 16 * (n / 16 - 1) + 4 * (σ 0) 16 := by
          rw [sigma_zero_eq_card_divisors]
          have : (Nat.divisors 16).card = 5 := by decide
          omega
        have hp : (n / 16 - 1).Prime :=
          prime_cofactor_of_no_witness h1 hlt hcop16 hmod3 htau h_all
        clear h3 h32
        exact not_dvd_of_prime_cofactor_interval (s := 16) (P := n / 16 - 1)
          (by omega) (by decide) (by omega) (by omega) hp
    · clear h3 h7 h16
      have hk13 : k ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 18, 20, 24] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; left; rfl
        · right; right; right; left; rfl
        · right; right; right; right; left; rfl
        · right; right; right; right; right; left; rfl
        · right; right; right; right; right; right; left; rfl
        · right; right; right; right; right; right; right; left; rfl
        · right; right; right; right; right; right; right; right; left; rfl
        · right; right; right; right; right; right; right; right; right; left; rfl
        · exact False.elim (hne16 rfl)
        · right; right; right; right; right; right; right; right; right; right; left; rfl
        · right; right; right; right; right; right; right; right; right; right; right; left; rfl
        · right; right; right; right; right; right; right; right; right; right; right; right; rfl
      exact not_dvd_sub_of_mem_S13_interval h360 (by omega) h_all hk13 (by omega) (by omega)
  refine ⟨hnot_dvd, fun hmem => ?_⟩
  clear h360 h3 h7 h16 h_all
  have hk_le : n % d ≤ 24 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  have hdvd : d ∣ (n - n % d) := ⟨n / d, by have := Nat.div_add_mod n d; omega⟩
  exact hnot_dvd (n % d) hmem hdvd

/-- **Unconditional Elimination of `j₁ = 14` When `49 < A₀` (`49 ∣ n`)**:
If `28 < n`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, `49 < A₀`, and `¬ 2401 ∣ (n - 28) → 16 ≤ j₁`,
then `49 ∣ n`, `¬ 49 ∣ (n - 28)`, `¬ 2401 ∣ (n - 28)`, and `16 ≤ j₁`. -/
theorem sixteen_le_of_lt_49_min_non_divisor {n A₀ j₁ : ℕ} (hn : 28 < n)
    (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n) (h49_lt : 49 < A₀)
    (hj1_16 : ¬ 2401 ∣ (n - 28) → 16 ≤ j₁) :
    49 ∣ n ∧ ¬ 49 ∣ (n - 28) ∧ ¬ 2401 ∣ (n - 28) ∧ 16 ≤ j₁ := by
  have h49_n : 49 ∣ n := hmin 49 (by decide) h49_lt
  have hnot49 : ¬ 49 ∣ (n - 28) := by omega
  have hnot2401 : ¬ 2401 ∣ (n - 28) :=
    fun h => hnot49 (dvd_trans (by decide : 49 ∣ 2401) h)
  exact ⟨h49_n, hnot49, hnot2401, hj1_16 hnot2401⟩

/-- **Exact Divisor Count Locking at `j = 18` (`σ 0 (n / 2 - 18) = 24` and `σ 0 (n - 36) = 36`)**:
If `36 < n`, `16 ∣ n`, `7 ∣ n`, `∀ m < n, m + (σ 0) m ≤ n + 2`, and `21 ≤ (σ 0) (n / 2 - 18)`, then
`(σ 0) ((n - 36) / 4) = 12`, `(σ 0) (n / 2 - 18) = 24`, and `(σ 0) (n - 36) = 36`. -/
theorem sigma_zero_half_sub_eighteen_eq_of_witness {n : ℕ} (hn : 36 < n)
    (h16 : 16 ∣ n) (h7 : 7 ∣ n) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hwit : 21 ≤ (σ 0) (n / 2 - 18)) :
    (σ 0) ((n - 36) / 4) = 12 ∧ (σ 0) (n / 2 - 18) = 24 ∧ (σ 0) (n - 36) = 36 := by
  have hall36 := h_all (n - 36) (by omega)
  have htau36 : (σ 0) (n - 36) ≤ 38 := by omega
  clear h_all hall36
  set v := (n - 36) / 4
  have hv_odd : v % 2 = 1 := by omega
  have hcop4 : Nat.Coprime 4 v := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
  have hcop2 : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have heq4 : n - 36 = 4 * v := by omega
  have heq2 : n / 2 - 18 = 2 * v := by omega
  have h4_tau : (σ 0) 4 = 3 := by decide
  have h2_tau : (σ 0) 2 = 2 := by decide
  have hmod4 : v % 4 = 3 := by omega
  have heven : 2 ∣ (σ 0) v := even_sigma_zero_of_mod_three_or_four (Or.inr (Or.inr hmod4))
  rw [heq4, sigma_zero_mul_of_coprime hcop4, h4_tau] at htau36 ⊢
  rw [heq2, sigma_zero_mul_of_coprime hcop2, h2_tau] at hwit ⊢
  rcases heven with ⟨t, ht⟩
  omega

/-- **Exact Divisor Count Locking at `j = 16` (`σ 0 (n / 2 - 16) = 20` and `σ 0 (n - 32) = 24`)**:
If `32 < n`, `64 ∣ n`, `3 ∣ n`, `∀ m < n, m + (σ 0) m ≤ n + 2`, and `19 ≤ (σ 0) (n / 2 - 16)`, then
`(σ 0) ((n - 32) / 32) = 4`, `(σ 0) (n / 2 - 16) = 20`, and `(σ 0) (n - 32) = 24`. -/
theorem sigma_zero_half_sub_sixteen_eq_of_witness {n : ℕ} (hn : 32 < n)
    (h64 : 64 ∣ n) (h3 : 3 ∣ n) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hwit : 19 ≤ (σ 0) (n / 2 - 16)) :
    (σ 0) ((n - 32) / 32) = 4 ∧ (σ 0) (n / 2 - 16) = 20 ∧ (σ 0) (n - 32) = 24 := by
  have hall32 := h_all (n - 32) (by omega)
  have htau32 : (σ 0) (n - 32) ≤ 34 := by omega
  clear h_all hall32
  set v := (n - 32) / 32
  have hv_odd : v % 2 = 1 := by omega
  have hcop32 : Nat.Coprime 32 v := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 5
  have hcop16 : Nat.Coprime 16 v := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 4
  have heq32 : n - 32 = 32 * v := by omega
  have heq16 : n / 2 - 16 = 16 * v := by omega
  have h32_tau : (σ 0) 32 = 6 := by decide
  have h16_tau : (σ 0) 16 = 5 := by decide
  have hmod3 : v % 3 = 2 := by omega
  have heven : 2 ∣ (σ 0) v := even_sigma_zero_of_mod_three_or_four (Or.inl hmod3)
  rw [heq32, sigma_zero_mul_of_coprime hcop32, h32_tau] at htau32 ⊢
  rw [heq16, sigma_zero_mul_of_coprime hcop16, h16_tau] at hwit ⊢
  rcases heven with ⟨t, ht⟩
  omega

/-- **Exact Divisor Count Locking at `j = 24` (`σ 0 (n / 2 - 24) = 32` and `σ 0 (n - 48) = 40`)**:
If `48 < n`, `64 ∣ n`, `9 ∣ n`, `∀ m < n, m + (σ 0) m ≤ n + 2`, and `27 ≤ (σ 0) (n / 2 - 24)`, then
`(σ 0) ((n - 48) / 48) = 4`, `(σ 0) (n / 2 - 24) = 32`, and `(σ 0) (n - 48) = 40`. -/
theorem sigma_zero_half_sub_twentyfour_eq_of_witness {n : ℕ} (hn : 48 < n)
    (h64 : 64 ∣ n) (h9 : 9 ∣ n) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hwit : 27 ≤ (σ 0) (n / 2 - 24)) :
    (σ 0) ((n - 48) / 48) = 4 ∧ (σ 0) (n / 2 - 24) = 32 ∧ (σ 0) (n - 48) = 40 := by
  have hall48 := h_all (n - 48) (by omega)
  have htau48 : (σ 0) (n - 48) ≤ 50 := by omega
  clear h_all hall48
  set M := (n - 48) / 48
  have hcop2 : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop3 : Nat.Coprime 3 M := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by omega)
  have hcop48 : Nat.Coprime 48 M := (hcop2.pow_left 4).mul_left hcop3
  have hcop24 : Nat.Coprime 24 M := (hcop2.pow_left 3).mul_left hcop3
  have heq48 : n - 48 = 48 * M := by omega
  have heq24 : n / 2 - 24 = 24 * M := by omega
  have h48_tau : (σ 0) 48 = 10 := by decide
  have h24_tau : (σ 0) 24 = 8 := by decide
  have hmod4 : M % 4 = 3 := by omega
  have heven : 2 ∣ (σ 0) M := even_sigma_zero_of_mod_three_or_four (Or.inr (Or.inr hmod4))
  rw [heq48, sigma_zero_mul_of_coprime hcop48, h48_tau] at htau48 ⊢
  rw [heq24, sigma_zero_mul_of_coprime hcop24, h24_tau] at hwit ⊢
  rcases heven with ⟨t, ht⟩
  omega

/-- **Exact Divisor Count Locking at `j = 20` (`σ 0 (n / 2 - 20) = 24` and `σ 0 (n - 40) = 32`)**:
If `40 < n`, `32 ∣ n`, `25 ∣ n`, `∀ m < n, m + (σ 0) m ≤ n + 2`, and `23 ≤ (σ 0) (n / 2 - 20)`, then
`(σ 0) ((n - 40) / 40) = 4`, `(σ 0) (n / 2 - 20) = 24`, and `(σ 0) (n - 40) = 32`. -/
theorem sigma_zero_half_sub_twenty_eq_of_witness {n : ℕ} (hn : 40 < n)
    (h32 : 32 ∣ n) (h25 : 25 ∣ n) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hwit : 23 ≤ (σ 0) (n / 2 - 20)) :
    (σ 0) ((n - 40) / 40) = 4 ∧ (σ 0) (n / 2 - 20) = 24 ∧ (σ 0) (n - 40) = 32 := by
  have hall40 := h_all (n - 40) (by omega)
  have htau40 : (σ 0) (n - 40) ≤ 42 := by omega
  clear h_all hall40
  set M := (n - 40) / 40
  have hcop2 : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop5 : Nat.Coprime 5 M := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by omega)
  have hcop40 : Nat.Coprime 40 M := (hcop2.pow_left 3).mul_left hcop5
  have hcop20 : Nat.Coprime 20 M := (hcop2.pow_left 2).mul_left hcop5
  have heq40 : n - 40 = 40 * M := by omega
  have heq20 : n / 2 - 20 = 20 * M := by omega
  have h40_tau : (σ 0) 40 = 8 := by decide
  have h20_tau : (σ 0) 20 = 6 := by decide
  have hmod4 : M % 4 = 3 := by omega
  have heven : 2 ∣ (σ 0) M := even_sigma_zero_of_mod_three_or_four (Or.inr (Or.inr hmod4))
  rw [heq40, sigma_zero_mul_of_coprime hcop40, h40_tau] at htau40 ⊢
  rw [heq20, sigma_zero_mul_of_coprime hcop20, h20_tau] at hwit ⊢
  rcases heven with ⟨t, ht⟩
  omega

/-- **Exact Cofactor Divisor Count `(σ 0) ((n - 36) / 36) = 4` at `j = 18` When `27 ∣ n`**:
If `36 < n`, `16 ∣ n`, `27 ∣ n`, `∀ m < n, m + (σ 0) m ≤ n + 2`, and `21 ≤ (σ 0) (n / 2 - 18)`, then
`(σ 0) ((n - 36) / 36) = 4`, `(σ 0) (n / 2 - 18) = 24`, and `(σ 0) (n - 36) = 36`. -/
theorem sigma_zero_div_36_eq_of_witness_eighteen {n : ℕ} (hn : 36 < n)
    (h16 : 16 ∣ n) (h27 : 27 ∣ n) (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hwit : 21 ≤ (σ 0) (n / 2 - 18)) :
    (σ 0) ((n - 36) / 36) = 4 ∧ (σ 0) (n / 2 - 18) = 24 ∧ (σ 0) (n - 36) = 36 := by
  have hall36 := h_all (n - 36) (by omega)
  have htau36 : (σ 0) (n - 36) ≤ 38 := by omega
  clear h_all hall36
  set M := (n - 36) / 36
  have hcop2 : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hcop3 : Nat.Coprime 3 M := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by omega)
  have hcop36 : Nat.Coprime 36 M := (hcop2.pow_left 2).mul_left (hcop3.pow_left 2)
  have hcop18 : Nat.Coprime 18 M := hcop2.mul_left (hcop3.pow_left 2)
  have heq36 : n - 36 = 36 * M := by omega
  have heq18 : n / 2 - 18 = 18 * M := by omega
  have h36_tau : (σ 0) 36 = 9 := by decide
  have h18_tau : (σ 0) 18 = 6 := by decide
  have hmod4 : M % 4 = 3 := by omega
  have heven : 2 ∣ (σ 0) M := even_sigma_zero_of_mod_three_or_four (Or.inr (Or.inr hmod4))
  rw [heq36, sigma_zero_mul_of_coprime hcop36, h36_tau] at htau36 ⊢
  rw [heq18, sigma_zero_mul_of_coprime hcop18, h18_tau] at hwit ⊢
  rcases heven with ⟨t, ht⟩
  omega

/-- **Complete Semiprime Locking for `j₁ ≤ 24` When `64 < A₀` (`64 ∣ n`, `27 ∣ n`, `25 ∣ n`, `49 ∣ n`)**:
If `36036000 < n`, `360360 ∣ n`, `64 < A₀`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`,
`∀ m < n, m + (σ 0) m ≤ n + 2`, `16 ≤ j₁`, `j₁ ≤ 24`, `2 ∣ j₁`, `j₁ + 3 ≤ (σ 0) (n / 2 - j₁)`,
and `¬ 121 ∣ (n - 44)` (which holds automatically whenever `121 < A₀`), then:
`j₁ ∈ ([16, 18, 20, 24] : List ℕ)` and `(σ 0) ((n - 2 * j₁) / (2 * j₁)) = 4`. -/
theorem half_witness_le_24_classification_of_gt_64 {n A₀ j₁ : ℕ} (hn : 36036000 < n)
    (h360360 : 360360 ∣ n) (h64_lt : 64 < A₀) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hj1_ge16 : 16 ≤ j₁) (hj1_le24 : j₁ ≤ 24) (hj1_even : 2 ∣ j₁)
    (hwit : j₁ + 3 ≤ (σ 0) (n / 2 - j₁)) (hnot121 : ¬ 121 ∣ (n - 44)) :
    j₁ ∈ ([16, 18, 20, 24] : List ℕ) ∧ (σ 0) ((n - 2 * j₁) / (2 * j₁)) = 4 := by
  have h11 : 11 ∣ n := dvd_trans (by decide : 11 ∣ 360360) h360360
  clear h360360
  have hn32 : 32 < n := by clear h11 hnot121; omega
  have hn36 : 36 < n := by clear h11 hnot121; omega
  have hn40 : 40 < n := by clear h11 hnot121; omega
  have hn48 : 48 < n := by clear h11 hnot121; omega
  have h64 : 64 ∣ n := hmin 64 (by decide) h64_lt
  have h32 : 32 ∣ n := dvd_trans (by decide : 32 ∣ 64) h64
  have h16 : 16 ∣ n := dvd_trans (by decide : 16 ∣ 64) h64
  have h27 : 27 ∣ n := hmin 27 (by decide) (by clear h11 h64 h32 h16 hnot121; omega)
  have h9 : 9 ∣ n := dvd_trans (by decide : 9 ∣ 27) h27
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 27) h27
  have h25 : 25 ∣ n := hmin 25 (by decide) (by clear h11 h64 h32 h16 h27 h9 h3 hnot121; omega)
  clear hmin
  have hj_ne22 : j₁ ≠ 22 := by
    rintro rfl
    have hle24 := sigma_zero_half_sub_twentytwo_le hn h16 h3 h11 hnot121 h_all
    clear h11 h64 h32 h16 h27 h9 h3 h25 hnot121
    omega
  clear h11 hnot121
  rcases hj1_even with ⟨t, rfl⟩
  have ht_bounds : 8 ≤ t ∧ t ≤ 12 ∧ t ≠ 11 := by
    clear h64 h32 h16 h27 h9 h3 h25
    omega
  rcases ht_bounds with ⟨ht8, ht12, ht_ne11⟩
  interval_cases t
  · refine ⟨by decide, ?_⟩
    exact (sigma_zero_half_sub_sixteen_eq_of_witness hn32 h64 h3 h_all hwit).1
  · refine ⟨by decide, ?_⟩
    exact (sigma_zero_div_36_eq_of_witness_eighteen hn36 h16 h27 h_all hwit).1
  · refine ⟨by decide, ?_⟩
    exact (sigma_zero_half_sub_twenty_eq_of_witness hn40 h32 h25 h_all hwit).1
  · exact False.elim (ht_ne11 rfl)
  · refine ⟨by decide, ?_⟩
    exact (sigma_zero_half_sub_twentyfour_eq_of_witness hn48 h64 h9 h_all hwit).1

/-- **Unconditional Semiprime Classification for `j₁ ≤ 24` When `121 < A₀`**:
If `36036000 < n`, `360360 ∣ n`, `121 < A₀`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`,
`∀ m < n, m + (σ 0) m ≤ n + 2`, `16 ≤ j₁`, `j₁ ≤ 24`, `2 ∣ j₁`, and `j₁ + 3 ≤ (σ 0) (n / 2 - j₁)`,
then `121 ∣ n`, `¬ 121 ∣ (n - 44)`, `j₁ ∈ ([16, 18, 20, 24] : List ℕ)`, and
`(σ 0) ((n - 2 * j₁) / (2 * j₁)) = 4`. -/
theorem half_witness_le_24_classification_of_gt_121 {n A₀ j₁ : ℕ} (hn : 36036000 < n)
    (h360360 : 360360 ∣ n) (h121_lt : 121 < A₀) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2)
    (hj1_ge16 : 16 ≤ j₁) (hj1_le24 : j₁ ≤ 24) (hj1_even : 2 ∣ j₁)
    (hwit : j₁ + 3 ≤ (σ 0) (n / 2 - j₁)) :
    121 ∣ n ∧ ¬ 121 ∣ (n - 44) ∧
      j₁ ∈ ([16, 18, 20, 24] : List ℕ) ∧ (σ 0) ((n - 2 * j₁) / (2 * j₁)) = 4 := by
  have h121_n : 121 ∣ n := hmin 121 (by decide) h121_lt
  have hnot121 : ¬ 121 ∣ (n - 44) := by clear h360360; omega
  have h64_lt : 64 < A₀ := by clear h360360 h121_n hnot121; omega
  obtain ⟨hmem, htau4⟩ :=
    half_witness_le_24_classification_of_gt_64 hn h360360 h64_lt hmin h_all
      hj1_ge16 hj1_le24 hj1_even hwit hnot121
  exact ⟨h121_n, hnot121, hmem, htau4⟩

/-- **Complete Classification of `A₀` When `16 ∣ n` and `¬ 32 ∣ n`**:
If `36036000 < n`, `16 ≤ A₀`, `¬ A₀ ∣ n`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`,
`∀ m < n, m + (σ 0) m ≤ n + 2`, `16 ∣ n`, and `¬ 32 ∣ n`, then `17 ≤ A₀`, `A₀ ≤ 32`, and either
`A₀.Prime` or `(A₀ = 25 ∧ n % A₀ ∈ ([5, 10, 15, 20] : List ℕ)) ∨
  (A₀ = 27 ∧ (n % A₀ = 9 ∨ n % A₀ = 18)) ∨ (A₀ = 32 ∧ n % A₀ = 16)`. -/
theorem min_non_divisor_classification_of_not_dvd_32 {n A₀ : ℕ} (hn : 36036000 < n)
    (hA16 : 16 ≤ A₀) (hnot : ¬ A₀ ∣ n) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (h_all : ∀ m < n, m + (σ 0) m ≤ n + 2) (h16 : 16 ∣ n) (hnot32 : ¬ 32 ∣ n) :
    17 ≤ A₀ ∧ A₀ ≤ 32 ∧
      (A₀.Prime ∨
        (A₀ = 25 ∧ n % A₀ ∈ ([5, 10, 15, 20] : List ℕ)) ∨
        (A₀ = 27 ∧ (n % A₀ = 9 ∨ n % A₀ = 18)) ∨
        (A₀ = 32 ∧ n % A₀ = 16)) := by
  have hne16 : A₀ ≠ 16 := by
    rintro rfl
    exact hnot h16
  have hA17 : 17 ≤ A₀ := by clear h16 hnot32; omega
  have hA32 : A₀ ≤ 32 := by
    by_contra hgt32
    have hlt32 : 32 < A₀ := by clear h16 hnot32; omega
    exact hnot32 (hmin 32 (by decide) hlt32)
  refine ⟨hA17, hA32, ?_⟩
  by_cases hp : A₀.Prime
  · exact Or.inl hp
  · right
    rcases composite_min_non_divisor_le_32_classification hn hA16 hA32 hnot hmin h_all hp with
      ⟨rfl, _⟩ | h25 | h27 | h32
    · exact False.elim (hne16 rfl)
    · exact Or.inl h25
    · exact Or.inr (Or.inl h27)
    · exact Or.inr (Or.inr h32)

/-- **Upper Bound on `A₀` When `16 ∣ n` and `¬ 64 ∣ n`**:
If `16 ≤ A₀`, `¬ A₀ ∣ n`, `∀ d, 1 ≤ d → d < A₀ → d ∣ n`, `16 ∣ n`, and `¬ 64 ∣ n`,
then `17 ≤ A₀ ∧ A₀ ≤ 64 ∧ (A₀ = 64 → n % 64 = 32)`. -/
theorem min_non_divisor_le_64_of_not_dvd_64 {n A₀ : ℕ}
    (hA16 : 16 ≤ A₀) (hnot : ¬ A₀ ∣ n) (hmin : ∀ d, 1 ≤ d → d < A₀ → d ∣ n)
    (h16 : 16 ∣ n) (hnot64 : ¬ 64 ∣ n) :
    17 ≤ A₀ ∧ A₀ ≤ 64 ∧ (A₀ = 64 → n % 64 = 32) := by
  have hne16 : A₀ ≠ 16 := by
    rintro rfl
    exact hnot h16
  have hA17 : 17 ≤ A₀ := by clear h16 hnot64; omega
  have hA64 : A₀ ≤ 64 := by
    by_contra hgt64
    have hlt64 : 64 < A₀ := by clear h16 hnot64; omega
    exact hnot64 (hmin 64 (by decide) hlt64)
  refine ⟨hA17, hA64, ?_⟩
  rintro rfl
  have h32 : 32 ∣ n := hmin 32 (by decide) (by decide)
  omega

end Erdos647
