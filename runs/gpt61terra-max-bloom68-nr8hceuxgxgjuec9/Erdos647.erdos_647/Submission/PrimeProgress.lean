import Submission.Progress

/-!
# Prime and lower-bound consequences for Erdős problem 647

The six displayed primes and lower bounds below are necessary conditions
for a hypothetical witness of the *full* supremum inequality.  In
particular, they do not prove that a witness exists or does not exist.
No theorem from the unresolved `Submission.Spec` is used.
-/

open scoped ArithmeticFunction.sigma
open ArithmeticFunction
namespace Erdos647PrimeConsequence

theorem not_square_mod_four_three (m : ℕ) (hm : m % 4 = 3) :
    ∀ a : ℕ, a * a ≠ m := by
  intro a heq
  have hm' : (a * a) % 4 = 3 := by rw [heq]; exact hm
  rw [Nat.mul_mod] at hm'
  have ha : a % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 4 <;> norm_num [h] at hm'

theorem prime_of_small_tau_nonsquare (m : ℕ) (hm : 2 ≤ m)
    (hsq : ∀ a : ℕ, a * a ≠ m) (htau : σ 0 m ≤ 3) : m.Prime := by
  by_contra hnp
  obtain ⟨a, hadvd, ha2, halt⟩ := Nat.exists_dvd_of_not_prime2 hm hnp
  let b := m / a
  have hab : a * b = m := Nat.mul_div_cancel' hadvd
  have hb2 : 2 ≤ b := Nat.one_lt_div_of_mem_properDivisors
    (Nat.mem_properDivisors.mpr ⟨hadvd, halt⟩)
  have hblt : b < m := by nlinarith
  have hneq : a ≠ b := by
    intro heq
    apply hsq a
    simpa [heq] using hab
  have hm0 : m ≠ 0 := by omega
  have hbdiv : b ∣ m := by
    dsimp [b]
    exact Nat.div_dvd_of_dvd hadvd
  let S : Finset ℕ := {1,a,b,m}
  have hsub : S ⊆ m.divisors := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨hadvd, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨hbdiv, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hm0⟩
  have hcard : S.card = 4 := by
    dsimp [S]
    simp (disch := omega) [hneq, Finset.card_insert_eq_ite]
    split_ifs <;> omega
  have hfour : 4 ≤ σ 0 m := by
    rw [sigma_zero_apply, ← hcard]
    exact Finset.card_le_card hsub
  omega

theorem witness_predecessor_prime (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : (n - 1).Prime := by
  have hn4 := Erdos647Research.witness_four_dvd n hn h
  have hn4mod : n % 4 = 0 := Nat.mod_eq_zero_of_dvd hn4
  have hmod : (n - 1) % 4 = 3 := by omega
  have ht : σ 0 (n - 1) ≤ 3 := by
    have hh := (Erdos647Research.sup_iff_offsets n).mp h 1 (by decide) (by omega)
    omega
  exact prime_of_small_tau_nonsquare _ (by omega) (not_square_mod_four_three _ hmod) ht


/-- A number at least two with at most two divisors is prime. -/
theorem prime_of_small_tau (m : ℕ) (hm : 2 ≤ m) (htau : σ 0 m ≤ 2) : m.Prime := by
  by_contra hnp
  obtain ⟨a, hadvd, ha2, halt⟩ := Nat.exists_dvd_of_not_prime2 hm hnp
  have hm0 : m ≠ 0 := by omega
  have hsub : ({1,a,m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨hadvd, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, hm0⟩
  have hcard : ({1,a,m} : Finset ℕ).card = 3 := by
    simp (disch := omega) [Finset.card_insert_eq_ite]
    split_ifs <;> omega
  have hthree : 3 ≤ σ 0 m := by
    rw [sigma_zero_apply, ← hcard]
    exact Finset.card_le_card hsub
  omega

/-- A general forcing lemma for prime quotients at a given offset. -/
theorem prime_quotient_of_good_offset (n d : ℕ) (hd : 0 < d) (hdn : d ∣ n)
    (hcop : d.Coprime (n / d - 1)) (hnsize : 3 * d ≤ n)
    (hcritical : d + 2 < 3 * σ 0 d) (hgood : σ 0 (n - d) ≤ d + 2) :
    (n / d - 1).Prime := by
  have hq3 : 3 ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr hnsize
  have hq2 : 2 ≤ n / d - 1 := by omega
  have hfactor : n - d = d * (n / d - 1) := by
    calc
      n - d = d * (n / d) - d := by rw [Nat.mul_div_cancel' hdn]
      _ = d * (n / d - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hfactor, (isMultiplicative_sigma (k := 0)).map_mul_of_coprime hcop] at hgood
  have hpos : 0 < σ 0 d := sigma_pos 0 d (by omega)
  have hsmall : σ 0 (n / d - 1) ≤ 2 := by nlinarith
  exact prime_of_small_tau _ hq2 hsmall

lemma coprime_two_of_mod (q : ℕ) (hq : q % 2 = 1) : Nat.Coprime 2 q := by
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro hdiv
  have hz := Nat.mod_eq_zero_of_dvd hdiv
  omega

lemma coprime_three_of_mod (q : ℕ) (hq : q % 3 = 2) : Nat.Coprime 3 q := by
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro hdiv
  have hz := Nat.mod_eq_zero_of_dvd hdiv
  omega

/-- Five prime quotients forced by any witness. Together with
    `witness_predecessor_prime`, this is the six-form prime obstruction. -/
theorem witness_five_quotients_prime (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) :
    ∀ d ∈ ({2,3,4,6,12} : Finset ℕ), ((n - d) / d).Prime := by
  have h360 := Erdos647Research.witness_360_dvd n hn h
  have h72 : 72 ∣ n := dvd_trans (by decide : 72 ∣ 360) h360
  have hnmod : n % 72 = 0 := Nat.mod_eq_zero_of_dvd h72
  have hnlarge : 360 ≤ n := Nat.le_of_dvd (by omega) h360
  have hoff := (Erdos647Research.sup_iff_offsets n).mp h
  intro d hd
  have hcases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 12 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hd
  have hdn : d ∣ n := by
    apply dvd_trans _ h72
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
  have hdpos : 0 < d := by rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega
  have hdsize : 3 * d ≤ n := by rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega
  have hcrit : d + 2 < 3 * σ 0 d := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
  have hcop : d.Coprime (n / d - 1) := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact coprime_two_of_mod _ (by omega)
    · exact coprime_three_of_mod _ (by omega)
    · have htwo : Nat.Coprime 2 (n / 4 - 1) := coprime_two_of_mod _ (by omega)
      simpa using htwo.pow_left 2
    · have htwo : Nat.Coprime 2 (n / 6 - 1) := coprime_two_of_mod _ (by omega)
      have hthree : Nat.Coprime 3 (n / 6 - 1) := coprime_three_of_mod _ (by omega)
      simpa using htwo.mul_left hthree
    · have htwo : Nat.Coprime 2 (n / 12 - 1) := coprime_two_of_mod _ (by omega)
      have hthree : Nat.Coprime 3 (n / 12 - 1) := coprime_three_of_mod _ (by omega)
      simpa using (htwo.pow_left 2).mul_left hthree
  have hgood : σ 0 (n - d) ≤ d + 2 := hoff d hdpos (by omega)
  have hprime := prime_quotient_of_good_offset n d hdpos hdn hcop hdsize hcrit hgood
  have hfrac : (n - d) / d = n / d - 1 := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega
  rwa [hfrac]


theorem witness_six_primes (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) :
    (n - 1).Prime ∧ ((n - 2) / 2).Prime ∧ ((n - 3) / 3).Prime ∧
    ((n - 4) / 4).Prime ∧ ((n - 6) / 6).Prime ∧ ((n - 12) / 12).Prime := by
  have hp := witness_five_quotients_prime n hn h
  exact ⟨witness_predecessor_prime n hn h,
    hp 2 (by simp), hp 3 (by simp), hp 4 (by simp),
    hp 6 (by simp), hp 12 (by simp)⟩


/-- The first possible multiple of 360360 already fails at offset 1. -/
theorem witness_atleast_720720 (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 720720 ≤ n := by
  have hdiv := Erdos647More.witness_360360_dvd n hn h
  have hp := witness_predecessor_prime n hn h
  obtain ⟨k, rfl⟩ := hdiv
  have hkpos : 1 ≤ k := by nlinarith
  have hkne : k ≠ 1 := by
    intro hk
    subst k
    have hbad : ¬ Nat.Prime 360359 := Nat.not_prime_of_dvd_of_lt
      (m := 173) (by norm_num) (by norm_num) (by norm_num)
    apply hbad
    simpa using hp
  have hk2 : 2 ≤ k := by omega
  nlinarith


set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem first_eight_multipliers_fail_six (k : ℕ) (hklo : 1 ≤ k) (hkhi : k ≤ 8) :
    ¬ ((360360*k - 1).Prime ∧ ((360360*k - 2)/2).Prime ∧
      ((360360*k - 3)/3).Prime ∧ ((360360*k - 4)/4).Prime ∧
      ((360360*k - 6)/6).Prime ∧ ((360360*k - 12)/12).Prime) := by
  interval_cases k <;> norm_num

theorem witness_atleast_3243240 (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 3243240 ≤ n := by
  have hdiv := Erdos647More.witness_360360_dvd n hn h
  have hp := witness_six_primes n hn h
  obtain ⟨k, rfl⟩ := hdiv
  have hkpos : 1 ≤ k := by nlinarith
  have hk9 : 9 ≤ k := by
    by_contra hk
    have hkhi : k ≤ 8 := by omega
    exact first_eight_multipliers_fail_six k hkpos hkhi hp
  nlinarith


theorem bad_at_3243240 :
    ¬ ((⨆ m : Fin 3243240, (m : ℕ) + σ 0 m) ≤ 3243240 + 2) := by
  intro h
  let S : Finset ℕ := {1,5,37,47,185,235,1739,8695}
  have hS : ∀ a ∈ S, a ∣ 3243240 - 5 := by
    intro a ha
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hcard : S.card = 8 := by decide
  have h8 := Erdos647More.sigma_ge_of_divisors (3243240 - 5) S (by decide) hS
  rw [hcard] at h8
  have h5 := (Erdos647Research.sup_iff_offsets 3243240).mp h 5 (by decide) (by decide)
  omega

theorem witness_atleast_3603600 (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 3603600 ≤ n := by
  have hdiv := Erdos647More.witness_360360_dvd n hn h
  have hlow := witness_atleast_3243240 n hn h
  by_contra hh
  obtain ⟨k, rfl⟩ := hdiv
  have hk : k = 9 := by nlinarith
  subst k
  apply bad_at_3243240
  simpa using h


/-- In particular, the interval above 24 and below 3603600 contains no witness. -/
theorem no_solution_below_3603600 (n : ℕ) (hn : 24 < n) (hsmall : n < 3603600) :
    ¬ ((⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) := by
  intro h
  have hlarge := witness_atleast_3603600 n hn h
  omega

/-- A convenient summary of the proved necessary conditions, not a criterion
sufficient for the full supremum inequality. -/
theorem witness_necessary_conditions (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) :
    360360 ∣ n ∧ 3603600 ≤ n ∧
      (n - 1).Prime ∧ ((n - 2) / 2).Prime ∧ ((n - 3) / 3).Prime ∧
      ((n - 4) / 4).Prime ∧ ((n - 6) / 6).Prime ∧ ((n - 12) / 12).Prime := by
  exact ⟨Erdos647More.witness_360360_dvd n hn h,
    witness_atleast_3603600 n hn h, witness_six_primes n hn h⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- A concrete number satisfying all six prime requirements. -/
theorem near_miss_19099080_six_primes :
    (19099080 - 1 : ℕ).Prime ∧ ((19099080 - 2) / 2 : ℕ).Prime ∧
    ((19099080 - 3) / 3 : ℕ).Prime ∧ ((19099080 - 4) / 4 : ℕ).Prime ∧
    ((19099080 - 6) / 6 : ℕ).Prime ∧ ((19099080 - 12) / 12 : ℕ).Prime := by
  norm_num

/-- An eight-divisor certificate shows the near miss fails at offset five. -/
theorem near_miss_19099080_offset_five : 8 ≤ σ 0 (19099080 - 5) := by
  let S : Finset ℕ := {1, 5, 17, 25, 85, 425, 44939, 224695}
  have hS : ∀ a ∈ S, a ∣ 19099080 - 5 := by
    intro a ha
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hcard : S.card = 8 := by decide
  have h8 := Erdos647More.sigma_ge_of_divisors (19099080 - 5) S (by decide) hS
  rw [hcard] at h8
  exact h8

theorem near_miss_19099080_not_good :
    ¬ ((⨆ m : Fin 19099080, (m : ℕ) + σ 0 m) ≤ 19099080 + 2) := by
  intro h
  have h5 := (Erdos647Research.sup_iff_offsets 19099080).mp h 5 (by decide) (by decide)
  have h8 := near_miss_19099080_offset_five
  omega

/-- All the bundled necessary conditions can hold without the full bound:
`19099080` satisfies them, but fails the offset-five inequality. -/
theorem necessary_conditions_not_sufficient :
    ∃ n : ℕ, 24 < n ∧
      (360360 ∣ n ∧ 3603600 ≤ n ∧
        (n - 1).Prime ∧ ((n - 2) / 2).Prime ∧ ((n - 3) / 3).Prime ∧
        ((n - 4) / 4).Prime ∧ ((n - 6) / 6).Prime ∧ ((n - 12) / 12).Prime) ∧
      ¬ ((⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) := by
  refine ⟨19099080, by norm_num, ?_, near_miss_19099080_not_good⟩
  exact ⟨by norm_num, by norm_num, near_miss_19099080_six_primes⟩

end Erdos647PrimeConsequence
