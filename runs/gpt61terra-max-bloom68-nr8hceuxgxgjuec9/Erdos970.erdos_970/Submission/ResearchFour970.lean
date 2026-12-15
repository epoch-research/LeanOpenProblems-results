import Submission.Research970
import Submission.Packing970
import Mathlib.Tactic

/-!
# An exact small value for Erdős 970

Every ten consecutive integers contain five pairwise-coprime values, giving
`jacobsthalFunction 4 = 10`.  This is an auxiliary small case, not an
asymptotic quadratic bound.  The construction is periodic modulo 210 because
common primes of two distinct values in the interval are at most 7.
-/

namespace Erdos970ResearchFour

open Erdos970 Erdos970Audit Erdos970Research Erdos970Packing

/-- The smallest even offset in a length-ten interval. -/
def evenOffset (a : ℕ) : ℕ := if a % 2 = 0 then 0 else 1

/-- The smallest odd offset in a length-ten interval. -/
def oddOffset (a : ℕ) : ℕ := if a % 2 = 0 then 1 else 0

/-- One of the five even positions avoiding 3, 5, and 7. -/
def chosenEven (a : ℕ) : ℕ :=
  let e := evenOffset a
  if (a + e).Coprime 105 then e
  else if (a + e + 2).Coprime 105 then e + 2
  else if (a + e + 4).Coprime 105 then e + 4
  else if (a + e + 6).Coprime 105 then e + 6
  else e + 8

/-- Four of the odd positions have no 3-conflict; the chosen even avoids
3, 5, and 7. -/
def offsets (a : ℕ) : Finset ℕ :=
  let b := oddOffset a
  {b, b + 2, b + 4, b + (if (a + b) % 3 = 0 then 8 else 6), chosenEven a}

/-- Kernel-checked finite verification of the explicit construction on the
210 possible patterns of prime divisibility below 10. -/
def finiteValid (a : ℕ) : Prop :=
  (offsets a).card = 5 ∧
    (∀ i ∈ offsets a, i < 10) ∧
    ∀ i ∈ offsets a, ∀ j ∈ offsets a, i ≠ j → (a + i).Coprime (a + j)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem finite_valid : ∀ a : Fin 210, finiteValid a.val := by
  unfold finiteValid
  decide

/-- Every prime that can witness a conflict inside ten positions divides 210. -/
theorem prime_lt_ten_dvd_210 (p : ℕ) (hp : p.Prime) (hlt : p < 10) : p ∣ 210 := by
  interval_cases p <;> norm_num [Nat.prime_def_lt] at *

/-- The finite pattern transports to an arbitrary natural starting value. -/
theorem ten_contains_five_pairwise (a : ℕ) :
    ∃ s : Finset ℕ, s.card = 5 ∧ (∀ i ∈ s, i < 10) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (a + i).Coprime (a + j) := by
  let r := a % 210
  have hr : r < 210 := Nat.mod_lt a (by decide)
  have hf : finiteValid r := finite_valid ⟨r, hr⟩
  rcases hf with ⟨hc, hlt, hpair⟩
  refine ⟨offsets r, hc, hlt, ?_⟩
  intro i hi j hj hij
  by_contra hbad
  obtain ⟨p, hp10, hp, hpi, hpj⟩ :=
    (conflict_iff_small_prime a 10 i j (hlt i hi) (hlt j hj) hij).mp hbad
  have hp210 := prime_lt_ten_dvd_210 p hp hp10
  have hm210 : a ≡ r [MOD 210] := (Nat.mod_modEq a 210).symm
  have hmp : a ≡ r [MOD p] := hm210.of_dvd hp210
  have hpi' : p ∣ r + i := ((hmp.add_right i).dvd_iff dvd_rfl).mp hpi
  have hpj' : p ∣ r + j := ((hmp.add_right j).dvd_iff dvd_rfl).mp hpj
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpi' hpj') (hpair i hi j hj hij)

/-- Ten positions suffice against any four distinct prime divisors. -/
theorem ten_is_bound_at_four : IsJacobsthalBound 4 10 := by
  apply (int_iff_nat_starts 4 10).mpr
  intro n hn hncard a
  obtain ⟨s, hs, hlt, hpair⟩ := ten_contains_five_pairwise a
  have hcount := card_packing_le_good_add_primeFactors n (ne_of_gt hn) s
    (fun i : ℕ => a + i) hpair
  have hpos : 0 < (s.filter fun i : ℕ => (a + i).Coprime n).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  have himem := Finset.mem_filter.mp hi
  exact ⟨i, hlt i himem.1, himem.2⟩

/-- The nine consecutive integers 2 through 10 all share a factor with 210. -/
theorem nine_not_bound_at_four : ¬ IsJacobsthalBound 4 9 := by
  intro h
  have hcard : (210 : ℕ).primeFactors.card ≤ 4 := by
    let s : Finset ℕ := {2, 3, 5, 7}
    have hs : ∀ p ∈ s, p.Prime := by
      intro p hp
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    have hprod : ∏ p ∈ s, p = 210 := by decide
    have hf := Nat.primeFactors_prod hs
    rw [hprod] at hf
    simp [hf, s]
  obtain ⟨i, hi, hc⟩ := (int_iff_nat_starts 4 9).mp h 210 (by decide) hcard 2
  interval_cases i <;> norm_num [Nat.Coprime] at hc

/-- The interval `[2,10]` gives the matching lower bound. -/
theorem function_four : jacobsthalFunction 4 = 10 := by
  have hu : jacobsthalFunction 4 ≤ 10 := Nat.sInf_le ten_is_bound_at_four
  apply le_antisymm hu
  by_contra h
  have hle : jacobsthalFunction 4 ≤ 9 := by omega
  exact nine_not_bound_at_four ((bound_iff_function_le 4 9).mpr hle)

#print axioms finite_valid
#print axioms prime_lt_ten_dvd_210
#print axioms ten_contains_five_pairwise
#print axioms ten_is_bound_at_four
#print axioms function_four

end Erdos970ResearchFour
