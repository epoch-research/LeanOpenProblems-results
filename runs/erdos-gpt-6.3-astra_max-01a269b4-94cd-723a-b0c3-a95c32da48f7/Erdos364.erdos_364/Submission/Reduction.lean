import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-! Exact reductions of the powerful triple problem to a cubic Diophantine equation. -/

open Nat

namespace Erdos364

lemma powerful_iff_prime {n : ℕ} :
    Powerful n ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n := by
  constructor
  · intro h p hp hd
    by_cases hn : n = 0
    · rw [hn]; exact dvd_zero _
    exact h p (mem_primeFactors.mpr ⟨hp, hd, hn⟩)
  · intro h p hp
    exact h p (mem_primeFactors.mp hp).1 (mem_primeFactors.mp hp).2.1

/-- Every exponent at least two is a sum of twos and threes. -/
lemma powerful_iff_cube_mul_square {n : ℕ} :
    Powerful n ↔ ∃ d t : ℕ, n = d ^ 3 * t ^ 2 := by
  constructor
  · intro h
    by_cases hn : n = 0
    · exact ⟨0, 0, hn⟩
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2),
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2 - n.factorization p % 2), ?_⟩
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine (prod_primeFactors_pow_factorization hn).trans ?_
    refine Finset.prod_congr rfl fun p hp => ?_
    have ht : 2 ≤ n.factorization p :=
      ((mem_primeFactors.mp hp).1.pow_dvd_iff_le_factorization hn).mp (h p hp)
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    omega
  · rintro ⟨d, t, rfl⟩
    refine powerful_iff_prime.mpr ?_
    intro p hp hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans
        (pow_dvd_pow d (by decide : 2 ≤ 3))) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _

lemma powerful_mul_iff {a b : ℕ} (hab : a.Coprime b) :
    Powerful (a * b) ↔ Powerful a ∧ Powerful b := by
  simp only [powerful_iff_prime]
  constructor
  · intro h
    constructor
    · intro p hp hpa
      exact ((hab.of_dvd_left hpa).pow_left 2).dvd_of_dvd_mul_right
        (h p hp (dvd_mul_of_dvd_left hpa b))
    · intro p hp hpb
      exact ((hab.symm.of_dvd_left hpb).pow_left 2).dvd_of_dvd_mul_left
        (h p hp (dvd_mul_of_dvd_right hpb a))
  · rintro ⟨ha, hb⟩ p hp h
    rcases hp.dvd_mul.mp h with h | h
    · exact dvd_mul_of_dvd_left (ha p hp h) _
    · exact dvd_mul_of_dvd_right (hb p hp h) _

lemma four_dvd_of_even_powerful {n : ℕ} (h : Powerful n) (he : 2 ∣ n) : 4 ∣ n :=
  powerful_iff_prime.mp h 2 prime_two he

lemma middle_four_dvd {n : ℕ} (h₀ : Powerful n) (h₁ : Powerful (n + 1))
    (h₂ : Powerful (n + 2)) : 4 ∣ n + 1 := by
  have := four_dvd_of_even_powerful h₀
  have := four_dvd_of_even_powerful h₂
  exact four_dvd_of_even_powerful h₁ (by omega)

/-- The input `4 ∣ n+1` makes the outside terms coprime, so a product criterion
    detects precisely when the three individual terms are powerful. -/
lemma triple_iff_cubic {n : ℕ} :
    Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) ↔
      4 ∣ n + 1 ∧ ∃ d t : ℕ, (n + 1) ^ 3 - (n + 1) = d ^ 3 * t ^ 2 := by
  have id : (n + 1) ^ 3 - (n + 1) = n * ((n + 1) * (n + 2)) := by
    apply Nat.sub_eq_of_eq_add
    ring
  rw [id, ← powerful_iff_cube_mul_square]
  have split (h : 4 ∣ n + 1) : Powerful (n * ((n + 1) * (n + 2))) ↔
      Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) := by
    have hc : n.Coprime (n + 2) := by
      rw [coprime_self_add_right, coprime_two_right]
      exact ⟨n / 2, by omega⟩
    have coprime_self_succ (m : ℕ) : m.Coprime (m + 1) := by
      rw [coprime_self_add_right]; simp
    rw [powerful_mul_iff ((coprime_self_succ n).mul_right hc),
      powerful_mul_iff (coprime_self_succ (n + 1))]
  constructor
  · intro h
    have h4 := middle_four_dvd h.1 h.2.1 h.2.2
    exact ⟨h4, (split h4).mpr h⟩
  · intro h
    exact (split h.1).mp h.2

lemma exists_triple_iff :
    (∃ n : ℕ, Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) ↔
      ∃ m : ℕ, 0 < m ∧ 4 ∣ m ∧ ∃ d t : ℕ, m ^ 3 - m = d ^ 3 * t ^ 2 := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, Nat.succ_pos _, triple_iff_cubic.mp hn⟩
  · rintro ⟨_ | n, h, hn⟩
    · exact False.elim (Nat.lt_irrefl 0 h)
    exact ⟨n, triple_iff_cubic.mpr hn⟩

end Erdos364
