import Mathlib

/-!
# Arbitrarily large finite prime antichains

For every natural number `k`, there is a set of exactly `k` primes, all at
least `3`, such that no member divides one less than another member
(including itself).

The extension step uses Dirichlet's theorem in the residue class `-1`
modulo twice the product of the old primes. Thus every old prime divides
`q + 1`, and cannot also divide `q - 1`. Choosing `q` larger than every old
prime handles divisibility in the other direction.
-/

set_option autoImplicit false

namespace PrimeAntichain

open scoped BigOperators

/-- A finite set of primes at least `3` admits a larger prime compatible
with every old member in both directions. -/
theorem exists_extension (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ P.sup id + 2 < q ∧
      ∀ p ∈ P, ¬ p ∣ q - 1 ∧ ¬ q ∣ p - 1 := by
  let D : ℕ := 2 * ∏ p ∈ P, p
  have hprod : 0 < ∏ p ∈ P, p :=
    Finset.prod_pos fun p hp => (hP p hp).1.pos
  have hD : 0 < D := mul_pos (by decide) hprod
  have hcoprime : (D - 1).Coprime D :=
    (Nat.coprime_self_sub_left hD).mpr (Nat.coprime_one_left D)
  obtain ⟨q, hq, hqprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (P.sup id + 2) hD.ne' hcoprime
  have hq3 : 3 ≤ q := by omega
  have hDdvd : D ∣ q + 1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    calc
      q + 1 ≡ D [MOD D] := by
        simpa only [Nat.sub_add_cancel hD] using hmod.add_right 1
      _ ≡ 0 [MOD D] := Nat.modulus_modEq_zero
  refine ⟨q, hqprime, hq3, hq, ?_⟩
  intro p hp
  have hp3 := (hP p hp).2
  have hple : p ≤ P.sup id := Finset.le_sup (f := id) hp
  have hpD : p ∣ D :=
    (Finset.dvd_prod_of_mem (fun x : ℕ => x) hp).trans (dvd_mul_left _ _)
  constructor
  · intro hdiv
    have hp2 : p ∣ 2 := by
      have hsub := Nat.dvd_sub (hpD.trans hDdvd) hdiv
      have heq : q + 1 - (q - 1) = 2 := by omega
      rwa [heq] at hsub
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hp2
    omega
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- There are prime antichains of every exact finite cardinality, with all
members at least `3`. The nondivisibility condition also includes `p = q`. -/
theorem exists_card (k : ℕ) :
    ∃ P : Finset ℕ, P.card = k ∧
      (∀ p ∈ P, p.Prime ∧ 3 ≤ p) ∧
      ∀ p ∈ P, ∀ q ∈ P, ¬ p ∣ q - 1 := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
      obtain ⟨P, hcard, hprime, havoid⟩ := ih
      obtain ⟨r, hrprime, hr3, hr, hcompat⟩ := exists_extension P hprime
      have hrnot : r ∉ P := by
        intro hmem
        have hle : r ≤ P.sup id := Finset.le_sup (f := id) hmem
        omega
      refine ⟨insert r P, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hrnot, hcard]
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨hrprime, hr3⟩
        · exact hprime p hp
      · intro p hp q hq
        rcases Finset.mem_insert.mp hp with rfl | hpP
        · rcases Finset.mem_insert.mp hq with rfl | hqP
          · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          · exact (hcompat q hqP).2
        · rcases Finset.mem_insert.mp hq with rfl | hqP
          · exact (hcompat p hpP).1
          · exact havoid p hpP q hqP

end PrimeAntichain
