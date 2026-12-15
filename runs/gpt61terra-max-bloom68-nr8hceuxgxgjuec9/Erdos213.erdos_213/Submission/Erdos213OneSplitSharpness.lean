import Submission.Erdos213SplitRichFamily

/-! A genuine primitive characteristic-one four-point set whose only split
prime in any distance is 5. -/
namespace Erdos213OneSplitSharpness
open EuclideanGeometry Erdos213ParityResearch Erdos213GaussianSplit
open Erdos213PrimeRichFamily Erdos213SplitRichFamily
open scoped EuclideanGeometry

lemma split_prime_of_small_lengths (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : p ∣ 88 ∨ p ∣ 55 ∨ p ∣ 125 ∨ p ∣ 84) : p = 5 := by
  have hpbound : p ≤ 125 := by
    rcases h with h | h | h | h
    · have hh := Nat.le_of_dvd (by norm_num : 0 < 88) h; omega
    · have hh := Nat.le_of_dvd (by norm_num : 0 < 55) h; omega
    · exact Nat.le_of_dvd (by norm_num : 0 < 125) h
    · have hh := Nat.le_of_dvd (by norm_num : 0 < 84) h; omega
  interval_cases p <;> norm_num at *

lemma eleven_len_choices (i j : Fin 4) (hij : i ≠ j) :
    lenInt 11 i j = 88 ∨ lenInt 11 i j = 55 ∨
      lenInt 11 i j = 125 ∨ lenInt 11 i j = 84 := by
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> decide

lemma eleven_only_split_prime_on_indices (i j : Fin 4) (hij : i ≠ j)
    (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hdiv : (p : ℤ) ∣ lenInt 11 i j) : p = 5 := by
  have hc := eleven_len_choices i j hij
  apply split_prime_of_small_lengths p hp hp4
  rcases hc with h | h | h | h
  · rw [h] at hdiv
    left; exact_mod_cast hdiv
  · rw [h] at hdiv
    right; left; exact_mod_cast hdiv
  · rw [h] at hdiv
    right; right; left; exact_mod_cast hdiv
  · rw [h] at hdiv
    right; right; right; exact_mod_cast hdiv

/-- The parameter `t=11` yields distances `88,55,55,125,125,84`; the
configuration meets the original general-position conditions, is primitive,
has characteristic one, and every split prime in every edge is 5. -/
theorem genuine_four_with_one_split_prime :
    let S := Set.range (point (11 : ℝ))
    S.Finite ∧ S.ncard = 4 ∧ NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    DistanceIntegral S ∧ CharacteristicOne S ∧
    Nat.gcd (Nat.gcd (Nat.gcd 88 55) 125) 84 = 1 ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ p : ℕ,
      p.Prime → p % 4 = 1 → (p : ℤ) ∣ intDist a b → p = 5) ∧
    (5 : ℤ) ∣ intDist (point 11 0) (point 11 2) := by
  have ht : (4 : ℤ) < 11 := by norm_num
  have hconf := family_configuration 11 ht
  refine ⟨hconf.1,hconf.2.1,hconf.2.2.1,hconf.2.2.2.1,hconf.2.2.2.2,
    family_characteristic_one 11 ht, by norm_num, ?_, ?_⟩
  · intro a ha b hb hab p hp hp4 hdiv
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    have hij : i ≠ j := fun hh => hab (congrArg (point 11) hh)
    have hi : intDist (point (11 : ℝ) i) (point (11 : ℝ) j) = lenInt 11 i j := by
      simpa only [Int.cast_ofNat] using intDist_points 11 ht i j
    rw [hi] at hdiv
    exact eleven_only_split_prime_on_indices i j hij p hp hp4 hdiv
  · have hi : intDist (point (11 : ℝ) 0) (point (11 : ℝ) 2) = lenInt 11 0 2 := by
      simpa only [Int.cast_ofNat] using intDist_points 11 ht 0 2
    rw [hi]
    have hh : lenInt 11 0 2 = 55 := by decide
    rw [hh]
    norm_num

#print axioms split_prime_of_small_lengths
#print axioms eleven_only_split_prime_on_indices
#print axioms genuine_four_with_one_split_prime
end Erdos213OneSplitSharpness
