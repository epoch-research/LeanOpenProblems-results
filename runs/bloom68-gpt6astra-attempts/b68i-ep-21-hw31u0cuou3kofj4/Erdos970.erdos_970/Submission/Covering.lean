/-
Copyright 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FormalConjecturesUtil

/-!
# A uniform bound for avoiding one residue at each of finitely many primes

For at most `k` distinct primes, nonconstant affine maps over the corresponding
prime fields are simultaneously nonzero at some natural number below `(k + 1)!`.
The proof removes a small prime by restricting to an arithmetic progression;
if all primes are large, a pigeonhole argument suffices.
-/

namespace PrimeCovering

/-- If every prime is at least `N` and there are fewer than `N` primes, some
number below `N` avoids all the zeros of the given nonconstant affine maps. -/
theorem exists_lt_avoiding_of_large_primes
    (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (N : ℕ) (hcard : S.card < N) (hlarge : ∀ p ∈ S, N ≤ p)
    (a b : (p : ℕ) → ZMod p) (hb : ∀ p ∈ S, b p ≠ 0) :
    ∃ i : ℕ, i < N ∧ ∀ p ∈ S, a p + b p * (i : ZMod p) ≠ 0 := by
  classical
  by_contra hn
  have h : ∀ i : Fin N, ∃ p : S, a p + b p * (i.val : ZMod p) = 0 := by
    intro i
    by_contra! hi
    exact hn ⟨i.val, i.isLt, fun p hp => hi ⟨p, hp⟩⟩
  choose f hf using h
  have hinj : Function.Injective f := by
    intro i j hij
    let : Fact (Nat.Prime (f i).val) := ⟨hprime _ (f i).property⟩
    have hj : a (f i) + b (f i) * (j.val : ZMod (f i)) = 0 := by
      exact Eq.mpr (congrArg (fun p : S => a p + b p * (j.val : ZMod p) = 0) hij) (hf j)
    have hcast : (i.val : ZMod (f i)) = (j.val : ZMod (f i)) :=
      mul_left_cancel₀ (hb _ (f i).property) (add_left_cancel ((hf i).trans hj.symm))
    have hmod := (ZMod.natCast_eq_natCast_iff' i.val j.val (f i).val).mp hcast
    apply Fin.ext
    simpa only [Nat.mod_eq_of_lt (i.isLt.trans_le (hlarge _ (f i).property)),
      Nat.mod_eq_of_lt (j.isLt.trans_le (hlarge _ (f i).property))] using hmod
  have hle := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega

/-- A uniform factorial bound for simultaneously avoiding zeros of nonconstant
affine maps over any set of at most `k` distinct prime fields. -/
theorem exists_lt_factorial_affine
    (k : ℕ) (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hcard : S.card ≤ k) (a b : (p : ℕ) → ZMod p)
    (hb : ∀ p ∈ S, b p ≠ 0) :
    ∃ i : ℕ, i < (k + 1).factorial ∧
      ∀ p ∈ S, a p + b p * (i : ZMod p) ≠ 0 := by
  classical
  induction k generalizing S a b with
  | zero =>
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst S
      exact ⟨0, by norm_num, by simp⟩
  | succ k ih =>
      by_cases hsmall : ∃ p ∈ S, p ≤ k + 2
      · obtain ⟨p, hp, hple⟩ := hsmall
        have hpprime := hprime p hp
        let : Fact (Nat.Prime p) := ⟨hpprime⟩
        obtain ⟨r, hr, hrgood⟩ :
            ∃ r : ℕ, r < p ∧ a p + b p * (r : ZMod p) ≠ 0 := by
          by_cases ha : a p = 0
          · exact ⟨1, hpprime.one_lt, by simpa [ha] using hb p hp⟩
          · exact ⟨0, hpprime.pos, by simpa using ha⟩
        have herase : (S.erase p).card ≤ k := by
          have := Finset.card_erase_add_one hp
          omega
        have hb' : ∀ q ∈ S.erase p, b q * (p : ZMod q) ≠ 0 := by
          intro q hq
          have hq' := Finset.mem_erase.mp hq
          have hqprime := hprime q hq'.2
          let : Fact (Nat.Prime q) := ⟨hqprime⟩
          apply mul_ne_zero (hb q hq'.2)
          rw [ne_eq, ZMod.natCast_eq_zero_iff]
          exact fun hd => hq'.1 ((Nat.prime_dvd_prime_iff_eq hqprime hpprime).mp hd)
        obtain ⟨i, hi, hgood⟩ := ih (S.erase p)
          (fun q hq => hprime q (Finset.mem_of_mem_erase hq)) herase
          (fun q => a q + b q * (r : ZMod q))
          (fun q => b q * (p : ZMod q)) hb'
        refine ⟨r + p * i, ?_, ?_⟩
        · calc
            r + p * i < p + p * i := Nat.add_lt_add_right hr _
            _ = p * (i + 1) := by ring
            _ ≤ p * (k + 1).factorial := Nat.mul_le_mul_left p hi
            _ ≤ (k + 2) * (k + 1).factorial := Nat.mul_le_mul_right _ hple
            _ = (k + 1 + 1).factorial := (Nat.factorial_succ (k + 1)).symm
        · intro q hq
          by_cases hqp : q = p
          · subst q
            simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
              add_zero] using hrgood
          · have hg := hgood q (Finset.mem_erase.mpr ⟨hqp, hq⟩)
            simpa only [Nat.cast_add, Nat.cast_mul, mul_add, mul_assoc, add_assoc] using hg
      · have hlarge : ∀ p ∈ S, k + 2 ≤ p := by
          intro p hp
          have : ¬ p ≤ k + 2 := fun hle => hsmall ⟨p, hp, hle⟩
          omega
        obtain ⟨i, hi, hgood⟩ := exists_lt_avoiding_of_large_primes S hprime
          (k + 2) (by omega) hlarge a b hb
        exact ⟨i, hi.trans_le (Nat.self_le_factorial (k + 2)), hgood⟩

/-- One arbitrary forbidden residue for each of at most `k` distinct natural
primes can be avoided by a natural number strictly below `(k + 1)!`. -/
theorem exists_lt_factorial_avoiding
    (k : ℕ) (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hcard : S.card ≤ k) (a : (p : S) → ZMod (p : ℕ)) :
    ∃ i : ℕ, i < (k + 1).factorial ∧
      ∀ p : S, (i : ZMod (p : ℕ)) ≠ a p := by
  classical
  let c : (p : ℕ) → ZMod p := fun p => if hp : p ∈ S then -a ⟨p, hp⟩ else 0
  have hb : ∀ p ∈ S, (1 : ZMod p) ≠ 0 := by
    intro p hp
    let : Fact (Nat.Prime p) := ⟨hprime p hp⟩
    exact one_ne_zero
  obtain ⟨i, hi, hgood⟩ := exists_lt_factorial_affine k S hprime hcard c (fun _ => 1) hb
  refine ⟨i, hi, ?_⟩
  intro p
  have hp := hgood p.val p.property
  apply Ne.symm
  simpa [c, p.property, neg_add_eq_zero] using hp

/-- Integer affine form of the uniform bound: if no prime in `S` divides `b`,
some `a + b * i` with `i < (k + 1)!` is divisible by none of those primes. -/
theorem exists_lt_factorial_not_dvd
    (k : ℕ) (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hcard : S.card ≤ k) (a b : ℤ) (hb : ∀ p ∈ S, ¬ (p : ℤ) ∣ b) :
    ∃ i : ℕ, i < (k + 1).factorial ∧
      ∀ p ∈ S, ¬ (p : ℤ) ∣ a + b * (i : ℤ) := by
  have hb' : ∀ p ∈ S, (b : ZMod p) ≠ 0 := by
    intro p hp
    simpa only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using hb p hp
  obtain ⟨i, hi, hgood⟩ := exists_lt_factorial_affine k S hprime hcard
    (fun p => (a : ZMod p)) (fun p => (b : ZMod p)) hb'
  refine ⟨i, hi, ?_⟩
  intro p hp
  simpa only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul,
    Int.cast_natCast] using hgood p hp

end PrimeCovering
