import Mathlib

/-!
# Pintz's finite removal of outside primes

This module proves the combinatorial step behind the passage from many
rough translations with at least two primes in a tuple to consecutive prime
endpoints.  The argument is fully finite: bad translations are removed by a
union bound, and then adjacent prime shifts are chosen by a finite minimum.
There is no unproved distribution estimate in this file.
-/

open Finset Set
open scoped BigOperators

namespace Maynard.CleanTuples

/-- Quantitative finite union bound for a family of bad events. -/
theorem card_le_clean_add_bad {α ι : Type*} [DecidableEq α] (A : Finset α)
    (B : Finset ι) (bad : ι → α → Prop) [∀ i, DecidablePred (bad i)] :
    A.card ≤ (A.filter (fun x => ∀ i ∈ B, ¬ bad i x)).card +
      ∑ i ∈ B, (A.filter (bad i)).card := by
  classical
  let C := A.filter (fun x => ∀ i ∈ B, ¬ bad i x)
  let D := B.biUnion (fun i => A.filter (bad i))
  have hsub : A ⊆ C ∪ D := by
    intro x hx
    by_cases hclean : ∀ i ∈ B, ¬ bad i x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hclean⟩)
    · push Not at hclean
      obtain ⟨i, hi, hbad⟩ := hclean
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hx, hbad⟩⟩
  calc
    A.card ≤ (C ∪ D).card := Finset.card_le_card hsub
    _ ≤ C.card + D.card := Finset.card_union_le _ _
    _ ≤ C.card + ∑ i ∈ B, (A.filter (bad i)).card := by
      exact Nat.add_le_add_left Finset.card_biUnion_le _

/-- If the number of candidates strictly exceeds the total bad-event count,
one candidate avoids every bad event. -/
theorem exists_avoiding_bad {α ι : Type*} [DecidableEq α] (A : Finset α)
    (B : Finset ι) (bad : ι → α → Prop) [∀ i, DecidablePred (bad i)]
    (hmargin : ∑ i ∈ B, (A.filter (bad i)).card < A.card) :
    ∃ x ∈ A, ∀ i ∈ B, ¬ bad i x := by
  classical
  have hbound := card_le_clean_add_bad A B bad
  have hc : 0 < (A.filter (fun x => ∀ i ∈ B, ¬ bad i x)).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
  exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

/-- The prime locations within a finite tuple at a given translation. -/
noncomputable def primeShifts (H : Finset ℕ) (n : ℕ) : Finset ℕ :=
  H.filter (fun h => (n + h).Prime)

/-- Given two ordered prime shifts and no outsider prime in the whole window,
the first prime shift above the lower one gives globally consecutive primes. -/
theorem clean_pair_of_ordered_prime_shifts (H : Finset ℕ) (n L a b : ℕ)
    (hH : ∀ h ∈ H, h ≤ L)
    (ha : a ∈ H) (hb : b ∈ H) (hab : a < b)
    (hpa : (n + a).Prime) (hpb : (n + b).Prime)
    (houtside : ∀ h : ℕ, h ≤ L → (n + h).Prime → h ∈ H) :
    ∃ x ∈ H, ∃ y ∈ H, x < y ∧ (n + x).Prime ∧ (n + y).Prime ∧
      ∀ r : ℕ, n + x < r → r < n + y → ¬ r.Prime := by
  classical
  let P := (primeShifts H n).filter (fun h => a < h)
  have hbP : b ∈ P := by
    simp [P, primeShifts, hb, hab, hpb]
  have hne : P.Nonempty := ⟨b, hbP⟩
  let y := P.min' hne
  have hyP : y ∈ P := Finset.min'_mem P hne
  have hy' := Finset.mem_filter.mp hyP
  have hyprime := Finset.mem_filter.mp hy'.1
  have hyH : y ∈ H := hyprime.1
  have hpy : (n + y).Prime := hyprime.2
  have hay : a < y := hy'.2
  refine ⟨a, ha, y, hyH, hay, hpa, hpy, ?_⟩
  intro r har hry hrprime
  let h := r - n
  have hnh : n + h = r := by dsimp [h]; omega
  have hah : a < h := by dsimp [h]; omega
  have hhy : h < y := by dsimp [h]; omega
  have hhL : h ≤ L := (Nat.le_of_lt hhy).trans (hH y hyH)
  have hpH : (n + h).Prime := by simpa [hnh] using hrprime
  have hhH : h ∈ H := houtside h hhL hpH
  have hhP : h ∈ P := by
    simp [P, primeShifts, hhH, hah, hpH]
  have hmin : y ≤ h := Finset.min'_le P h hhP
  omega

/-- Any tuple containing two prime shifts has consecutive prime endpoints in
the tuple if all other shifts in the window have been proved composite. -/
theorem clean_pair_of_two_prime_shifts (H : Finset ℕ) (n L : ℕ)
    (hH : ∀ h ∈ H, h ≤ L)
    (hcount : 2 ≤ (primeShifts H n).card)
    (houtside : ∀ h : ℕ, h ≤ L → (n + h).Prime → h ∈ H) :
    ∃ x ∈ H, ∃ y ∈ H, x < y ∧ (n + x).Prime ∧ (n + y).Prime ∧
      ∀ r : ℕ, n + x < r → r < n + y → ¬ r.Prime := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (primeShifts H n).card)
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact clean_pair_of_ordered_prime_shifts H n L a b hH ha'.1 hb'.1 hab
      ha'.2 hb'.2 houtside
  · exact clean_pair_of_ordered_prime_shifts H n L b a hH hb'.1 ha'.1 hba
      hb'.2 ha'.2 houtside

/-- Finite strong-tuple transference.  `A` may already be restricted by any
roughness or sieve condition.  Every outside position is counted separately;
if the union-bound loss is strictly smaller than `A.card`, a translation in
`A` contains a pair of consecutive primes from the tuple. -/
theorem consecutive_pair_of_sieve_budget (A H : Finset ℕ) (L : ℕ)
    (hH : ∀ h ∈ H, h ≤ L)
    (hsupply : ∀ n ∈ A, 2 ≤ (primeShifts H n).card)
    (hbudget : (∑ h ∈ Finset.range (L + 1) \ H,
      (A.filter (fun n => (n + h).Prime)).card) < A.card) :
    ∃ n ∈ A, ∃ x ∈ H, ∃ y ∈ H, x < y ∧
      (n + x).Prime ∧ (n + y).Prime ∧
      ∀ r : ℕ, n + x < r → r < n + y → ¬ r.Prime := by
  classical
  let B := Finset.range (L + 1) \ H
  obtain ⟨n, hnA, hnclean⟩ := exists_avoiding_bad A B
    (fun h n => (n + h).Prime) hbudget
  have houtside : ∀ h : ℕ, h ≤ L → (n + h).Prime → h ∈ H := by
    intro h hh hprime
    by_contra hnot
    have hhB : h ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
    exact hnclean h hhB hprime
  obtain ⟨x, hx, y, hy, hxy, hp, hq, hvoid⟩ :=
    clean_pair_of_two_prime_shifts H n L hH (hsupply n hnA) houtside
  exact ⟨n, hnA, x, hx, y, hy, hxy, hp, hq, hvoid⟩

#print axioms card_le_clean_add_bad
#print axioms exists_avoiding_bad
#print axioms clean_pair_of_ordered_prime_shifts
#print axioms clean_pair_of_two_prime_shifts
#print axioms consecutive_pair_of_sieve_budget

end Maynard.CleanTuples
