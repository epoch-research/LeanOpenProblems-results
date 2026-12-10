import Submission.Reductions

/-!
# Progression obstructions for admissible ternary powers of two

The no-three-term-AP theorem below is unconditional and applies to all natural
exponents. Its arithmetic input is an integer-ratio geometric-progression
obstruction for ternary `{0,1}` integers that are units modulo three.

Eventual periodicity of the admissible exponents is only a hypothesis in the
finiteness corollary; it is not established here.
-/

namespace Erdos406

/-- Every ternary digit of an integer with digits in `{0,1}` is at most one,
including the zero digits past the end of its expansion. -/
theorem digits01_div_pow_mod_le_one {n : ℕ}
    (hn : Nat.digits 3 n ⊆ [0, 1]) (r : ℕ) : n / 3 ^ r % 3 ≤ 1 := by
  rw [← Nat.getD_digits n r (by decide : 2 ≤ 3)]
  by_cases hr : r < (Nat.digits 3 n).length
  · rw [List.getD_eq_getElem _ _ hr]
    have h := hn (List.getElem_mem hr)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

/-- A ternary `{0,1}` integer which is a unit modulo three is one modulo three. -/
theorem digits01_mod_three_eq_one {n : ℕ}
    (hn : Nat.digits 3 n ⊆ [0, 1]) (hunit : ¬3 ∣ n) : n % 3 = 1 := by
  have h := digits01_div_pow_mod_le_one hn 0
  simp only [pow_zero, Nat.div_one] at h
  have hne : n % 3 ≠ 0 := fun heq => hunit (Nat.dvd_of_mod_eq_zero heq)
  omega

private theorem mod_three_progression_obstruction (q t : ℕ) (ht : t % 3 ≠ 0) :
    ¬(q % 3 ≤ 1 ∧ (q + t) % 3 ≤ 1 ∧ (q + 2 * t) % 3 ≤ 1) := by
  rintro ⟨hq, hqt, hq2t⟩
  have hq' : q % 3 = 0 ∨ q % 3 = 1 := by omega
  have ht' : t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hq' with hq' | hq' <;> rcases ht' with ht' | ht' <;>
    simp_all [Nat.add_mod, Nat.mul_mod]

/-- No nonconstant three-term geometric progression with integer ratio,
all of whose terms are units modulo three, lies in the ternary `{0,1}` integers. -/
theorem digits01_no_geometric_progression (A R : ℕ)
    (hAunit : ¬3 ∣ A) (hRunit : ¬3 ∣ R) (hRgt : 1 < R) :
    ¬(Nat.digits 3 A ⊆ [0, 1] ∧
      Nat.digits 3 (A * R) ⊆ [0, 1] ∧
      Nat.digits 3 (A * R ^ 2) ⊆ [0, 1]) := by
  rintro ⟨hA, hB, hC⟩
  have hAmod := digits01_mod_three_eq_one hA hAunit
  have hBmod := digits01_mod_three_eq_one hB
    ((by decide : Nat.Prime 3).not_dvd_mul hAunit hRunit)
  have hRmod : R % 3 = 1 := by
    simpa [Nat.mul_mod, hAmod] using hBmod
  -- Factor R - 1 at its first nonzero ternary place.
  obtain ⟨r, u, hu, hfactor⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (show R - 1 ≠ 0 by omega) 3 (by decide)
  have hRform : R = 1 + 3 ^ r * u := by omega
  have hrpos : 0 < r := by
    by_contra hr
    have hrzero : r = 0 := by omega
    have huform : R = 1 + u := by simpa [hrzero] using hRform
    exact hu (Nat.dvd_of_mod_eq_zero (by omega))
  have hp : 0 < 3 ^ r := by positivity
  have hpmod : 3 ^ r % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
  have htmod : (A * u) % 3 ≠ 0 := by
    intro h
    exact ((by decide : Nat.Prime 3).not_dvd_mul hAunit hu)
      (Nat.dvd_of_mod_eq_zero h)
  -- At place r the quadratic error vanishes modulo three, leaving
  -- the three digits q, q + A*u, q + 2*A*u modulo three.
  have hBform : A * R = A + (A * u) * 3 ^ r := by rw [hRform]; ring
  have hCform : A * R ^ 2 = A + (2 * (A * u) + (A * u ^ 2) * 3 ^ r) * 3 ^ r := by
    rw [hRform]
    ring
  have hAdigit := digits01_div_pow_mod_le_one hA r
  have hBdigit := digits01_div_pow_mod_le_one hB r
  have hCdigit := digits01_div_pow_mod_le_one hC r
  rw [hBform, Nat.add_mul_div_right _ _ hp] at hBdigit
  rw [hCform, Nat.add_mul_div_right _ _ hp] at hCdigit
  have hCdigit' : (A / 3 ^ r + 2 * (A * u)) % 3 ≤ 1 := by
    simpa [← add_assoc, Nat.add_mod, Nat.mul_mod, hpmod] using hCdigit
  exact mod_three_progression_obstruction (A / 3 ^ r) (A * u) htmod
    ⟨hAdigit, hBdigit, hCdigit'⟩

/-- Globally, the admissible exponents have no nonconstant three-term
arithmetic progression. -/
theorem exponents_no_three_term_AP (a d : ℕ) (hd : 0 < d) :
    ¬(a ∈ exponents ∧ a + d ∈ exponents ∧ a + 2 * d ∈ exponents) := by
  have hunit (k : ℕ) : ¬3 ∣ 2 ^ k := by
    intro h
    exact (by decide : ¬3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
  have hRgt : 1 < 2 ^ d := Nat.one_lt_pow (by omega) (by decide)
  have h := digits01_no_geometric_progression (2 ^ a) (2 ^ d)
    (hunit a) (hunit d) hRgt
  simpa only [exponents, Set.mem_ofPred_eq, pow_add, pow_mul, mul_comm 2 d] using h

/-- If admissibility is periodic with positive period above `K`, then in fact
there are no admissible exponents at or above `K`. -/
theorem exponents_not_mem_of_tail_periodic (p K : ℕ) (hp : 0 < p)
    (hperiod : ∀ k : ℕ, K ≤ k → (k + p ∈ exponents ↔ k ∈ exponents)) :
    ∀ k : ℕ, K ≤ k → k ∉ exponents := by
  intro k hk hkE
  have hkpE : k + p ∈ exponents := (hperiod k hk).mpr hkE
  have hk2pE : k + 2 * p ∈ exponents := by
    simpa only [two_mul, add_assoc] using
      (hperiod (k + p) (by omega)).mpr hkpE
  exact exponents_no_three_term_AP k p hp ⟨hkE, hkpE, hk2pE⟩

/-- Eventual periodicity would suffice for finiteness. This theorem does not
assert that the admissible exponents are eventually periodic. -/
theorem solutions_finite_of_eventually_periodic
    (hperiod : ∃ p : ℕ, 0 < p ∧ ∃ K : ℕ,
      ∀ k : ℕ, K ≤ k → (k + p ∈ exponents ↔ k ∈ exponents)) :
    solutions.Finite := by
  obtain ⟨p, hp, K, hK⟩ := hperiod
  apply finite_iff_cutoff.mpr
  refine ⟨K, ?_⟩
  intro k hk
  by_contra hnot
  have hkE : k ∈ exponents := (digits01_iff_no_two (2 ^ k)).mpr hnot
  exact exponents_not_mem_of_tail_periodic p K hp hK k hk hkE

end Erdos406
