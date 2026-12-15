import Submission.PrimePower
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic

/-!
# Sums of two cubes with a prime factor larger than the cofactor

If a prime `p` divides `n` and `n < p²`, then the ordered representation
count is at most two. For positive `n` and `p ≥ 5`, the root sums are
divisors of the cofactor `B = n / p < p`. The projective label
`x = a/(a+b)` modulo `p` satisfies `x³+(1-x)³ = 3x²-3x+1 = 0`.
The nonzero quadratic has at most two roots.

Two representations with the same label have determinant `D = ad-bc`
divisible by both `p` and `g = gcd(a+b,c+d)`. These are coprime, and
`|D| ≤ (a+b)(c+d) ≤ gB < gp`, so `D = 0`. A fixed positive cube sum
then determines the ordered pair from its slope. The small values of `n`
(in particular `n = 0` and the cases `p = 2, 3`) are treated directly.

This file uses neither of the admitted conjecture declarations in `Spec`.
-/

open AdditiveCombinatorics Finset Polynomial

namespace Erdos829

/-- For a sum of two cubes at most eight, the first root is at most two. -/
private theorem root_le_two_of_cube_sum_le_eight {a b : ℕ}
    (h : a ^ 3 + b ^ 3 ≤ 8) : a ≤ 2 := by
  by_contra! ha
  have h3 : 3 ≤ a := by omega
  have hp := Nat.pow_le_pow_left h3 3
  norm_num at hp
  omega

/-- All root sums in a fiber at most eight agree, even at zero. -/
private theorem small_cube_root_sums_eq {n a b c d : ℕ} (hn : n ≤ 8)
    (hab : a ^ 3 + b ^ 3 = n) (hcd : c ^ 3 + d ^ 3 = n) :
    a + b = c + d := by
  have ha : a ≤ 2 := root_le_two_of_cube_sum_le_eight (by omega : a ^ 3 + b ^ 3 ≤ 8)
  have hb : b ≤ 2 := root_le_two_of_cube_sum_le_eight (by omega : b ^ 3 + a ^ 3 ≤ 8)
  have hc : c ≤ 2 := root_le_two_of_cube_sum_le_eight (by omega : c ^ 3 + d ^ 3 ≤ 8)
  have hd : d ≤ 2 := root_le_two_of_cube_sum_le_eight (by omega : d ^ 3 + c ^ 3 ≤ 8)
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    norm_num at * <;> omega

/-- The bound for small inputs; this includes the special input zero. -/
theorem sumRep_cubes_le_two_of_le_eight {n : ℕ} (hn : n ≤ 8) :
    sumRep cubes n ≤ 2 := by
  have hcard : (cubeRootSums n).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    obtain ⟨a, b, hab, rfl⟩ := mem_cubeRootSums_iff.mp hs
    obtain ⟨c, d, hcd, rfl⟩ := mem_cubeRootSums_iff.mp ht
    exact small_cube_root_sums_eq hn hab hcd
  calc
    sumRep cubes n ≤ 2 * (cubeRootSums n).card := sumRep_le_twice_card_cubeRootSums n
    _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hcard
    _ = 2 := by norm_num

/-- For a prime `p ≥ 5` and `n < p²`, the root sum is not divisible by `p`. -/
private theorem prime_not_dvd_root_sum {p n a b : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 0 < n) (hnp : n < p ^ 2)
    (hab : a ^ 3 + b ^ 3 = n) : ¬p ∣ a + b := by
  intro hdiv
  have hinterval := cube_sum_interval a b
  rw [hab] at hinterval
  have hpos : 0 < a + b := by
    by_contra! h
    have hzero : a + b = 0 := by omega
    rw [hzero] at hinterval
    norm_num at hinterval
    omega
  have hle : p ≤ a + b := Nat.le_of_dvd hpos hdiv
  have hpow : p ^ 3 ≤ (a + b) ^ 3 := Nat.pow_le_pow_left hle 3
  have hmul := Nat.mul_lt_mul_of_pos_left (show 4 < p by omega) (pow_pos hp.pos 2)
  nlinarith

/-- The cofactor is smaller than the prime, even without assuming `n > 0`. -/
private theorem cofactor_lt_prime {p n B : ℕ}
    (hB : n = p * B) (hnp : n < p ^ 2) : B < p := by
  by_contra! h
  have hmul := Nat.mul_le_mul_left p h
  nlinarith [hB]

/-- Under the large-prime hypothesis every root sum divides the cofactor. -/
private theorem root_sum_dvd_cofactor {p n B a b : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 0 < n) (hnp : n < p ^ 2)
    (hB : n = p * B) (hab : a ^ 3 + b ^ 3 = n) : a + b ∣ B := by
  have hpn : ¬ p ∣ a + b := prime_not_dvd_root_sum hp hp5 hn hnp hab
  have hcop : Nat.Coprime (a + b) p := ((hp.coprime_iff_not_dvd).mpr hpn).symm
  have hdiv : a + b ∣ p * B := by
    rw [← hB, ← hab]
    exact (show Odd 3 by decide).nat_add_dvd_pow_add_pow a b
  exact hcop.dvd_of_dvd_mul_left hdiv

/-- Projective coordinate `a/(a+b)` modulo the prime. -/
private noncomputable def largePrimeLabel (p a b : ℕ) : ZMod p :=
  (a : ZMod p) * (((a + b : ℕ) : ZMod p))⁻¹

/-- The projective coordinate of a representation satisfies the quadratic. -/
private theorem largePrimeLabel_root {p a b : ℕ} (hp : p.Prime)
    (hs : ¬ p ∣ a + b) (hdiv : p ∣ a ^ 3 + b ^ 3) :
    (3 : ZMod p) * (largePrimeLabel p a b) ^ 2 + (-3) * largePrimeLabel p a b + 1 = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hs0 : (((a + b : ℕ) : ZMod p)) ≠ 0 :=
    fun h => hs ((ZMod.natCast_eq_zero_iff (a + b) p).mp h)
  have hcubes : (a : ZMod p) ^ 3 + (b : ZMod p) ^ 3 = 0 := by
    have hh := (ZMod.natCast_eq_zero_iff (a ^ 3 + b ^ 3) p).mpr hdiv
    simpa only [Nat.cast_add, Nat.cast_pow] using hh
  have hone : 1 - largePrimeLabel p a b = (b : ZMod p) / ((a + b : ℕ) : ZMod p) := by
    simp only [largePrimeLabel, ← div_eq_mul_inv]
    have hh : (a : ZMod p) / ((a + b : ℕ) : ZMod p) +
        (b : ZMod p) / ((a + b : ℕ) : ZMod p) = 1 := by
      rw [← add_div, ← Nat.cast_add, div_self hs0]
    linear_combination -hh
  have hcube : (largePrimeLabel p a b) ^ 3 + (1 - largePrimeLabel p a b) ^ 3 = 0 := by
    rw [hone]
    simp only [largePrimeLabel, ← div_eq_mul_inv]
    rw [div_pow, div_pow, ← add_div, hcubes, zero_div]
  have hid : (3 : ZMod p) * (largePrimeLabel p a b) ^ 2 + (-3) * largePrimeLabel p a b + 1 =
      (largePrimeLabel p a b) ^ 3 + (1 - largePrimeLabel p a b) ^ 3 := by ring
  rwa [hid]

/-- Equal projective labels force `p` to divide the determinant. -/
private theorem largePrimeLabel_cross_dvd {p a b c d : ℕ} (hp : p.Prime)
    (hs : ¬ p ∣ a + b) (ht : ¬ p ∣ c + d)
    (h : largePrimeLabel p a b = largePrimeLabel p c d) :
    (p : ℤ) ∣ (a : ℤ) * d - (c : ℤ) * b := by
  let : Fact p.Prime := ⟨hp⟩
  have hs0 : (((a + b : ℕ) : ZMod p)) ≠ 0 :=
    fun h => hs ((ZMod.natCast_eq_zero_iff (a + b) p).mp h)
  have ht0 : (((c + d : ℕ) : ZMod p)) ≠ 0 :=
    fun h => ht ((ZMod.natCast_eq_zero_iff (c + d) p).mp h)
  have hdiv : (a : ZMod p) / ((a + b : ℕ) : ZMod p) =
      (c : ZMod p) / ((c + d : ℕ) : ZMod p) := by
    simpa only [largePrimeLabel, div_eq_mul_inv] using h
  have hcross := (div_eq_div_iff hs0 ht0).mp hdiv
  simp only [Nat.cast_add] at hcross
  have heq : (a : ZMod p) * d = (c : ZMod p) * b := by
    linear_combination hcross
  have hzero : (((a : ℤ) * d - (c : ℤ) * b : ℤ) : ZMod p) = 0 := by
    push_cast
    exact sub_eq_zero.mpr heq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero

/-- Root labels lie in a fixed set with at most two elements. -/
private theorem largePrimeLabel_card_bound {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ T : Finset (ZMod p), T.card ≤ 2 ∧
      ∀ a b : ℕ, ¬ p ∣ a + b → p ∣ a ^ 3 + b ^ 3 → largePrimeLabel p a b ∈ T := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro heq
    have hdiv : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp heq
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p)) hdiv
  let P : (ZMod p)[X] := C (3 : ZMod p) * X ^ 2 + C (-3) * X + C 1
  have hdeg : P.natDegree = 2 := Polynomial.natDegree_quadratic h3
  have hP : P ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
  refine ⟨P.roots.toFinset, ?_, ?_⟩
  · calc
      P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = 2 := hdeg
  · intro a b hs hdiv
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hP).mpr
    change P.eval (largePrimeLabel p a b) = 0
    simpa [P] using largePrimeLabel_root hp hs hdiv

/-- A small lcm forces an integer determinant divisible by `p` to vanish. -/
private theorem determinant_zero_of_cofactor_lt_prime {p B a b c d : ℕ}
    (hp : p.Prime) (hBpos : 0 < B) (hBp : B < p)
    (hs : a + b ∣ B) (ht : c + d ∣ B)
    (hpdet : (p : ℤ) ∣ (a : ℤ) * d - (c : ℤ) * b) :
    (a : ℤ) * d - (c : ℤ) * b = 0 := by
  let s := a + b
  let t := c + d
  let g := Nat.gcd s t
  have hspos : 0 < s := by
    by_contra! hh
    have hs0 : s = 0 := by omega
    change s ∣ B at hs
    rw [hs0] at hs
    have : B = 0 := Nat.eq_zero_of_zero_dvd hs
    omega
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left t hspos
  have hgB : g ∣ B := (Nat.gcd_dvd_left s t).trans hs
  have hgle : g ≤ B := Nat.le_of_dvd hBpos hgB
  have hcop : Nat.Coprime p g := (hp.coprime_iff_not_dvd).mpr
    (Nat.not_dvd_of_pos_of_lt hgpos (hgle.trans_lt hBp))
  have hgs : (g : ℤ) ∣ ((a : ℤ) + b) := by
    exact_mod_cast Nat.gcd_dvd_left s t
  have hgt : (g : ℤ) ∣ ((c : ℤ) + d) := by
    exact_mod_cast Nat.gcd_dvd_right s t
  have hgdet : (g : ℤ) ∣ (a : ℤ) * d - (c : ℤ) * b := by
    have hd := dvd_sub (dvd_mul_of_dvd_right hgt (a : ℤ))
      (dvd_mul_of_dvd_right hgs (c : ℤ))
    have hid : (a : ℤ) * (c + d) - (c : ℤ) * (a + b) =
        (a : ℤ) * d - (c : ℤ) * b := by ring
    rwa [hid] at hd
  have hdiv : ((p * g : ℕ) : ℤ) ∣ (a : ℤ) * d - (c : ℤ) * b := by
    have hi : IsCoprime (p : ℤ) (g : ℤ) := hcop.isCoprime
    simpa only [Nat.cast_mul] using hi.mul_dvd hpdet hgdet
  have hst : s * t ≤ g * B := by
    calc
      s * t = g * Nat.lcm s t := (Nat.gcd_mul_lcm s t).symm
      _ ≤ g * B := Nat.mul_le_mul_left g (Nat.le_of_dvd hBpos (Nat.lcm_dvd hs ht))
  have hlt : s * t < p * g := by
    calc
      s * t ≤ g * B := hst
      _ < g * p := Nat.mul_lt_mul_of_pos_left hBp hgpos
      _ = p * g := Nat.mul_comm _ _
  have hadn : a * d ≤ s * t := Nat.mul_le_mul (by dsimp [s]; omega) (by dsimp [t]; omega)
  have hcbn : c * b ≤ s * t := by
    have hc : c ≤ t := by dsimp [t]; omega
    have hb : b ≤ s := by dsimp [s]; omega
    have hh : c * b ≤ t * s := Nat.mul_le_mul hc hb
    simpa only [Nat.mul_comm t s] using hh
  have had : (a : ℤ) * d ≤ ((s * t : ℕ) : ℤ) := by exact_mod_cast hadn
  have hcb : (c : ℤ) * b ≤ ((s * t : ℕ) : ℤ) := by exact_mod_cast hcbn
  have hbound : ((s * t : ℕ) : ℤ) < ((p * g : ℕ) : ℤ) := by exact_mod_cast hlt
  have had0 : 0 ≤ (a : ℤ) * d := by positivity
  have hcb0 : 0 ≤ (c : ℤ) * b := by positivity
  by_cases h : 0 ≤ (a : ℤ) * d - (c : ℤ) * b
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt h (by linarith) hdiv
  · have hdneg : ((p * g : ℕ) : ℤ) ∣ -((a : ℤ) * d - (c : ℤ) * b) := dvd_neg.mpr hdiv
    have heq := Int.eq_zero_of_dvd_of_nonneg_of_lt
      (show 0 ≤ -((a : ℤ) * d - (c : ℤ) * b) by linarith)
      (show -((a : ℤ) * d - (c : ℤ) * b) < ((p * g : ℕ) : ℤ) by linarith) hdneg
    linarith

/-- In one positive cube-sum fiber, a slope determines the ordered pair. -/
private theorem equal_pair_of_equal_slope {n a b c d : ℕ} (hn : 0 < n)
    (hab : a ^ 3 + b ^ 3 = n) (hcd : c ^ 3 + d ^ 3 = n)
    (hcross : (a : ℤ) * d - (c : ℤ) * b = 0) : a = c ∧ b = d := by
  have hcrossn : a * d = c * b := by exact_mod_cast sub_eq_zero.mp hcross
  have hpow : a ^ 3 * d ^ 3 = c ^ 3 * b ^ 3 := by
    have hh := congrArg (fun x : ℕ => x ^ 3) hcrossn
    simpa only [mul_pow] using hh
  have hmul : a ^ 3 * n = c ^ 3 * n := by
    calc
      a ^ 3 * n = a ^ 3 * (c ^ 3 + d ^ 3) := by rw [hcd]
      _ = a ^ 3 * c ^ 3 + a ^ 3 * d ^ 3 := by ring
      _ = c ^ 3 * a ^ 3 + c ^ 3 * b ^ 3 := by rw [hpow]; ring
      _ = c ^ 3 * (a ^ 3 + b ^ 3) := by ring
      _ = c ^ 3 * n := by rw [hab]
  have hac : a = c := Nat.pow_left_injective (by decide : 3 ≠ 0)
    (Nat.eq_of_mul_eq_mul_right hn hmul)
  have hbd3 : b ^ 3 = d ^ 3 := by rw [hac] at hab; omega
  have hbd : b = d := Nat.pow_left_injective (by decide : 3 ≠ 0) hbd3
  exact ⟨hac, hbd⟩

/-- Equal labels in the same positive cube-sum fiber have the same roots. -/
private theorem largePrimeLabel_unique {p n B a b c d : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hn : 0 < n) (hnp : n < p ^ 2)
    (hB : n = p * B) (hBpos : 0 < B) (hBp : B < p)
    (hab : a ^ 3 + b ^ 3 = n) (hcd : c ^ 3 + d ^ 3 = n)
    (heq : largePrimeLabel p a b = largePrimeLabel p c d) : a = c ∧ b = d := by
  have hs : ¬ p ∣ a + b := prime_not_dvd_root_sum hp hp5 hn hnp hab
  have ht : ¬ p ∣ c + d := prime_not_dvd_root_sum hp hp5 hn hnp hcd
  have hsd : a + b ∣ B := root_sum_dvd_cofactor hp hp5 hn hnp hB hab
  have htd : c + d ∣ B := root_sum_dvd_cofactor hp hp5 hn hnp hB hcd
  have hdet := largePrimeLabel_cross_dvd hp hs ht heq
  have hzero := determinant_zero_of_cofactor_lt_prime hp hBpos hBp hsd htd hdet
  exact equal_pair_of_equal_slope hn hab hcd hzero

/-- Recover the actual roots and their cube sum from a representation. -/
private theorem roots_of_cube_representation {n : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ cubeRepresentations n) :
    (Nat.nthRoot 3 q.1) ^ 3 = q.1 ∧ (Nat.nthRoot 3 q.2) ^ 3 = q.2 ∧
      (Nat.nthRoot 3 q.1) ^ 3 + (Nat.nthRoot 3 q.2) ^ 3 = n := by
  have hq' := mem_cubeRepresentations.mp hq
  have hq1 := (Nat.exists_pow_eq_iff' (by decide : 3 ≠ 0)).mp hq'.2.1
  have hq2 := (Nat.exists_pow_eq_iff' (by decide : 3 ≠ 0)).mp hq'.2.2
  exact ⟨hq1, hq2, by rw [hq1, hq2]; exact hq'.1⟩

/-- If a prime factor `p` satisfies `n < p²`, there are at most two ordered
representations of `n` as a sum of two nonnegative cubes.  This also applies
at `n = 0`, where every prime divides `n`. -/
theorem sumRep_cubes_le_two_of_large_prime_factor {n p : ℕ}
    (hp : p.Prime) (hpn : p ∣ n) (hnp : n < p ^ 2) : sumRep cubes n ≤ 2 := by
  classical
  by_cases hn8 : n ≤ 8
  · exact sumRep_cubes_le_two_of_le_eight hn8
  have hn : 0 < n := by omega
  have hp5 : 5 ≤ p := by
    by_contra! hsmall
    have htwo := hp.two_le
    interval_cases p <;> norm_num at * <;> omega
  obtain ⟨B, hB⟩ := hpn
  have hBpos : 0 < B := by
    by_contra! h
    have h0 : B = 0 := by omega
    simp [h0] at hB
    omega
  have hBp : B < p := cofactor_lt_prime hB hnp
  obtain ⟨T, hT, hlabels⟩ := largePrimeLabel_card_bound hp hp5
  let f : ℕ × ℕ → ZMod p := fun q =>
    largePrimeLabel p (Nat.nthRoot 3 q.1) (Nat.nthRoot 3 q.2)
  have hcard : (cubeRepresentations n).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      obtain ⟨_, _, hqsum⟩ := roots_of_cube_representation hq
      change largePrimeLabel p (Nat.nthRoot 3 q.1) (Nat.nthRoot 3 q.2) ∈ T
      apply hlabels _ _ (prime_not_dvd_root_sum hp hp5 hn hnp hqsum)
      rw [hqsum, hB]
      exact dvd_mul_right p B
    · intro q hq r hr heq
      obtain ⟨hq1, hq2, hqsum⟩ := roots_of_cube_representation hq
      obtain ⟨hr1, hr2, hrsum⟩ := roots_of_cube_representation hr
      have heq' : largePrimeLabel p (Nat.nthRoot 3 q.1) (Nat.nthRoot 3 q.2) =
          largePrimeLabel p (Nat.nthRoot 3 r.1) (Nat.nthRoot 3 r.2) := heq
      obtain ⟨ha, hb⟩ := largePrimeLabel_unique hp hp5 hn hnp hB hBpos hBp hqsum hrsum heq'
      apply Prod.ext
      · calc
          q.1 = (Nat.nthRoot 3 q.1) ^ 3 := hq1.symm
          _ = (Nat.nthRoot 3 r.1) ^ 3 := by rw [ha]
          _ = r.1 := hr1
      · calc
          q.2 = (Nat.nthRoot 3 q.2) ^ 3 := hq2.symm
          _ = (Nat.nthRoot 3 r.2) ^ 3 := by rw [hb]
          _ = r.2 := hr2
  rw [sumRep_eq_card_cubeRepresentations]
  exact hcard.trans hT

-- The formal divisibility hypothesis also includes zero.
example : sumRep cubes 0 ≤ 2 := by
  apply sumRep_cubes_le_two_of_large_prime_factor (p := 2) <;> norm_num

-- The positive cases for the two small primes.
example : sumRep cubes 2 ≤ 2 := by
  apply sumRep_cubes_le_two_of_large_prime_factor (p := 2) <;> norm_num

example : sumRep cubes 3 ≤ 2 := by
  apply sumRep_cubes_le_two_of_large_prime_factor (p := 3) <;> norm_num

example : sumRep cubes 6 ≤ 2 := by
  apply sumRep_cubes_le_two_of_large_prime_factor (p := 3) <;> norm_num

-- The bound is sharp for 91 = 7 * 13 = 3³ + 4³, beyond prime powers.
example : sumRep cubes 91 = 2 := by
  have hUpper : sumRep cubes 91 ≤ 2 := by
    apply sumRep_cubes_le_two_of_large_prime_factor (p := 13) <;> norm_num
  have hLower : 2 ≤ sumRep cubes 91 := by
    rw [sumRep_eq_card_cubeRepresentations]
    have hsub : ({((27 : ℕ), (64 : ℕ)), (64, 27)} : Finset (ℕ × ℕ)) ⊆
        cubeRepresentations 91 := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · apply mem_cubeRepresentations.mpr
        exact ⟨by norm_num, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩⟩
      · apply mem_cubeRepresentations.mpr
        exact ⟨by norm_num, ⟨4, by norm_num⟩, ⟨3, by norm_num⟩⟩
    have h := Finset.card_le_card hsub
    norm_num at h
    exact h
  omega

end Erdos829
