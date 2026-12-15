import Submission.Necessary
import Submission.Elementary

/-!
# Inverse totients at powers of two

This file imports neither `Submission.Spec` nor either admitted statement.
The `fiberCount` used here has the same transparent set-cardinality
implementation as the specification's `g`.

A prime in a preimage of `2^s` is either 2 or a Fermat prime; every odd
prime factor occurs to exponent one.  The odd prime support determines a unique
binary weight at most `s`.  An even preimage is uniquely determined by this
weight; there is at most one additional, odd boundary preimage.  This proves
`fiberCount (2^s) ≤ s+2`, including `s=0`, and the weaker `2s+1` bound for
`s ≥ 1`.

We also prove an exact formula: admissible weights are those whose one-bits
all index prime Fermat numbers, and the possible odd preimage adds one at
the boundary.  The resulting finite count `powerTwoCount` is executable,
although its Fermat-number primality tests may be expensive.  Explicit
factors show that `F_5` through `F_11` are composite.
This gives the blockwise bound and `128 * fiberCount (2^s) ≤ s+4193`; the
latter is attained at `s=31`.  The first five Fermat numbers being prime also
gives the exact counts `s+2` for `s<32` and `32` for `32≤s<4096`.
None of these restricted-class results settles the general Erdős problem.
-/

namespace Erdos821.PowerTwoBound

open Finset

-- Numeric divisibility certificates for `F_9`, `F_10` and `F_11`.
set_option exponentiation.threshold 2048

/-- A prime with predecessor dividing a power of two, other than 2, is a
Fermat prime.  No assertion about infinitude of Fermat primes is used. -/
theorem prime_predecessor_fermat {s p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdiv : p - 1 ∣ 2 ^ s) : ∃ j : ℕ, p = 2 ^ (2 ^ j) + 1 := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hk0 : k ≠ 0 := by
    intro h
    simp [h] at hk
    have := hp.two_le
    omega
  have hpform : p = 2 ^ k + 1 := by
    have := hp.two_le
    omega
  have hprime : Nat.Prime ((2 : ℕ) ^ k + 1) := hpform ▸ hp
  obtain ⟨j, hj⟩ := Nat.pow_of_pow_add_prime Nat.one_lt_two hk0 hprime
  exact ⟨j, by simpa [hj] using hpform⟩

/-- The odd prime support of an input. -/
def oddSupport (m : ℕ) : Finset ℕ := m.primeFactors.erase 2

/-- A canonical index for a Fermat prime. -/
def fermatIndex (p : ℕ) : ℕ := Nat.log 2 (Nat.log 2 (p - 1))

/-- The set of Fermat-prime indices in the odd support. -/
def oddIndices (m : ℕ) : Finset ℕ := (oddSupport m).image fermatIndex

/-- The sum of the binary weights of the odd support. -/
def supportWeight (m : ℕ) : ℕ := ∑ j ∈ oddIndices m, 2 ^ j

@[simp] theorem fermatIndex_fermat (j : ℕ) :
    fermatIndex (2 ^ (2 ^ j) + 1) = j := by
  simp [fermatIndex, Nat.log_pow Nat.one_lt_two]

/-- A member of the odd support is recovered from its canonical index. -/
theorem odd_factor_eq_fermat {m s p : ℕ} (hm : Nat.totient m = 2 ^ s)
    (hp : p ∈ oddSupport m) : p = 2 ^ (2 ^ fermatIndex p) + 1 := by
  have hp' := Finset.mem_erase.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hp'.2
  have hpdiv : p - 1 ∣ 2 ^ s :=
    Erdos821Necessary.prime_predecessor_dvd_fibre hm hprime
      (Nat.dvd_of_mem_primeFactors hp'.2)
  obtain ⟨j, hj⟩ := prime_predecessor_fermat hprime hp'.1 hpdiv
  have hj' : fermatIndex p = j := by rw [hj, fermatIndex_fermat]
  simpa [hj'] using hj

/-- Canonical Fermat indices are injective on a fibre's odd support. -/
theorem fermatIndex_injOn {m s : ℕ} (hm : Nat.totient m = 2 ^ s) :
    Set.InjOn fermatIndex ↑(oddSupport m) := by
  intro p hp q hq heq
  calc
    p = 2 ^ (2 ^ fermatIndex p) + 1 := odd_factor_eq_fermat hm hp
    _ = 2 ^ (2 ^ fermatIndex q) + 1 := by rw [heq]
    _ = q := (odd_factor_eq_fermat hm hq).symm

/-- Equal index sets recover the odd supports, even across distinct inputs. -/
theorem oddSupport_eq_of_indices_eq {a b s : ℕ}
    (ha : Nat.totient a = 2 ^ s) (hb : Nat.totient b = 2 ^ s)
    (h : oddIndices a = oddIndices b) : oddSupport a = oddSupport b := by
  apply Finset.ext
  intro p
  constructor
  · intro hp
    have hip : fermatIndex p ∈ oddIndices a := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    rw [h] at hip
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hip
    have hpq : p = q := by
      calc
        p = 2 ^ (2 ^ fermatIndex p) + 1 := odd_factor_eq_fermat ha hp
        _ = 2 ^ (2 ^ fermatIndex q) + 1 := by rw [hqp]
        _ = q := (odd_factor_eq_fermat hb hq).symm
    simpa [hpq] using hq
  · intro hp
    have hip : fermatIndex p ∈ oddIndices b := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    rw [← h] at hip
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hip
    have hpq : p = q := by
      calc
        p = 2 ^ (2 ^ fermatIndex p) + 1 := odd_factor_eq_fermat hb hp
        _ = 2 ^ (2 ^ fermatIndex q) + 1 := by rw [hqp]
        _ = q := (odd_factor_eq_fermat ha hq).symm
    simpa [hpq] using hq

/-- The product of all predecessors is the power of two indexed by the
binary weight; the factor for 2, if present, is 1. -/
theorem pred_product_eq_pow_supportWeight {m s : ℕ} (hm : Nat.totient m = 2 ^ s) :
    (∏ p ∈ m.primeFactors, (p - 1)) = 2 ^ supportWeight m := by
  have herase : (∏ p ∈ oddSupport m, (p - 1)) =
      ∏ p ∈ m.primeFactors, (p - 1) := by
    exact Finset.prod_erase _ (by norm_num : (2 : ℕ) - 1 = 1)
  rw [← herase]
  unfold supportWeight oddIndices
  rw [Finset.sum_image (fermatIndex_injOn hm)]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro p hp
  rw [odd_factor_eq_fermat hm hp]
  simp

/-- The binary support weight cannot exceed the target exponent. -/
theorem supportWeight_le {m s : ℕ} (hm : Nat.totient m = 2 ^ s) :
    supportWeight m ≤ s := by
  have hd := Erdos821Necessary.pred_product_dvd_totient m
  rw [hm, pred_product_eq_pow_supportWeight hm] at hd
  exact (Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).mp hd

/-- If the input is odd, all of the target's 2-adic exponent is already
used by its odd prime predecessors. -/
theorem supportWeight_eq_of_odd {m s : ℕ} (hm : Nat.totient m = 2 ^ s)
    (hodd : ¬ 2 ∣ m) : supportWeight m = s := by
  let R : ℕ := ∏ p ∈ m.primeFactors, p
  have hR : R ∣ m := Nat.prod_primeFactors_dvd m
  have hquotm : m / R ∣ m := Nat.div_dvd_of_dvd hR
  have hquotphi : m / R ∣ Nat.totient m := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_right _ _
  have hcop : Nat.Coprime m (2 ^ s) := Nat.prime_two.coprime_pow_of_not_dvd hodd
  have hquot : m / R = 1 := Nat.eq_one_of_dvd_coprimes hcop hquotm (hm ▸ hquotphi)
  have hphi : Nat.totient m = ∏ p ∈ m.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    change (m / R) * _ = _
    rw [hquot, one_mul]
  rw [hm, pred_product_eq_pow_supportWeight hm] at hphi
  exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hphi).symm

/-- A support weight is a unique binary encoding of the odd support. -/
theorem oddSupport_eq_of_weight_eq {a b s : ℕ}
    (ha : Nat.totient a = 2 ^ s) (hb : Nat.totient b = 2 ^ s)
    (h : supportWeight a = supportWeight b) : oddSupport a = oddSupport b := by
  apply oddSupport_eq_of_indices_eq ha hb
  apply Finset.geomSum_injective (n := 2) (by norm_num)
  exact h

/-- If the weight and the presence of 2 agree, the inputs agree. -/
theorem eq_of_weight_and_two_dvd_iff {a b s : ℕ}
    (ha : Nat.totient a = 2 ^ s) (hb : Nat.totient b = 2 ^ s)
    (hw : supportWeight a = supportWeight b) (h2 : 2 ∣ a ↔ 2 ∣ b) : a = b := by
  apply Erdos821Necessary.same_totient_same_prime_support (ha.trans hb.symm)
  have hs := oddSupport_eq_of_weight_eq ha hb hw
  have ha0 : a ≠ 0 := by
    intro h
    have hzero : Nat.totient a = 0 := Nat.totient_eq_zero.mpr h
    exact (pow_ne_zero s (by norm_num : (2 : ℕ) ≠ 0)) (ha.symm.trans hzero)
  have hb0 : b ≠ 0 := by
    intro h
    have hzero : Nat.totient b = 0 := Nat.totient_eq_zero.mpr h
    exact (pow_ne_zero s (by norm_num : (2 : ℕ) ≠ 0)) (hb.symm.trans hzero)
  apply Finset.ext
  intro p
  by_cases hp : p = 2
  · subst p
    simpa [Nat.mem_primeFactors, Nat.prime_two, ha0, hb0] using h2
  · have hp' : p ∈ oddSupport a ↔ p ∈ oddSupport b := by rw [hs]
    simpa [oddSupport, hp] using hp'

/-- Even preimages are labeled by their binary weight; every odd preimage
gets the one extra label `s+1`. -/
def fibreCode (s m : ℕ) : ℕ := if 2 ∣ m then supportWeight m else s + 1

/-- The code takes values in an interval of `s+2` integers. -/
theorem fibreCode_lt {m s : ℕ} (hm : Nat.totient m = 2 ^ s) :
    fibreCode s m < s + 2 := by
  unfold fibreCode
  split_ifs
  · have := supportWeight_le hm
    omega
  · omega

/-- The code is injective on the entire fibre, including the odd boundary. -/
theorem fibreCode_injOn (s : ℕ) :
    Set.InjOn (fibreCode s) {m : ℕ | Nat.totient m = 2 ^ s} := by
  intro a ha b hb hab
  by_cases h2a : 2 ∣ a <;> by_cases h2b : 2 ∣ b
  · apply eq_of_weight_and_two_dvd_iff ha hb _ (by simp [h2a, h2b])
    simpa [fibreCode, h2a, h2b] using hab
  · have hle := supportWeight_le ha
    simp [fibreCode, h2a, h2b] at hab
    omega
  · have hle := supportWeight_le hb
    simp [fibreCode, h2a, h2b] at hab
    omega
  · apply eq_of_weight_and_two_dvd_iff ha hb _ (by simp [h2a, h2b])
    rw [supportWeight_eq_of_odd ha h2a, supportWeight_eq_of_odd hb h2b]

/-- For every `s ≥ 0`, the number of inputs of Euler's totient mapping to
`2^s` is at most `s+2`.  At `s=0`, this gives the sharp bound `2`. -/
theorem fiberCount_two_pow_le (s : ℕ) : Erdos821.fiberCount (2 ^ s) ≤ s + 2 := by
  have hmapping : Set.MapsTo (fibreCode s) {m : ℕ | Nat.totient m = 2 ^ s}
      (↑(Finset.range (s + 2)) : Set ℕ) := by
    intro m hm
    simpa using fibreCode_lt hm
  have h := Set.ncard_le_ncard_of_injOn (fibreCode s) hmapping
    (fibreCode_injOn s) (Finset.finite_toSet _)
  change Erdos821.fiberCount (2 ^ s) ≤ _ at h
  simpa using h

/-- The weaker bound quoted in the audit holds for all positive exponents. -/
theorem fiberCount_two_pow_le_two_mul (s : ℕ) (hs : 1 ≤ s) :
    Erdos821.fiberCount (2 ^ s) ≤ 2 * s + 1 := by
  have h := fiberCount_two_pow_le s
  omega


/-- No odd prime occurs to exponent two or higher in a preimage. -/
theorem odd_prime_sq_not_dvd {m s p : ℕ} (hm : Nat.totient m = 2 ^ s)
    (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ^ 2 ∣ m := by
  intro hsq
  have hphi : Nat.totient (p ^ 2) ∣ 2 ^ s := by
    simpa [hm] using Nat.totient_dvd_of_dvd hsq
  have hpdiv : p ∣ 2 ^ s := by
    apply dvd_trans _ hphi
    rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.totient_prime_pow_succ hp]
    simp only [pow_one]
    exact dvd_mul_right p (p - 1)
  have hpdivtwo : p ∣ 2 := hp.dvd_of_dvd_pow hpdiv
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpdivtwo)

/-- Every odd prime factor of a preimage has exponent exactly one. -/
theorem odd_prime_factorization_eq_one {m s p : ℕ}
    (hm : Nat.totient m = 2 ^ s) (hp : p.Prime) (hp2 : p ≠ 2) (hpm : p ∣ m) :
    m.factorization p = 1 := by
  have hm0 : m ≠ 0 := by
    intro h
    have hzero : Nat.totient m = 0 := Nat.totient_eq_zero.mpr h
    exact (pow_ne_zero s (by norm_num : (2 : ℕ) ≠ 0)) (hm.symm.trans hzero)
  have hlow : 1 ≤ m.factorization p := by
    apply (hp.pow_dvd_iff_le_factorization hm0).mp
    simpa using hpm
  have hhigh : ¬ 2 ≤ m.factorization p := by
    intro h
    exact odd_prime_sq_not_dvd hm hp hp2 ((hp.pow_dvd_iff_le_factorization hm0).mpr h)
  omega

/-- The endpoint `s=0`: the preimages of one are exactly 1 and 2. -/
theorem fiberCount_one : Erdos821.fiberCount 1 = 2 := by
  have hset : {m : ℕ | Nat.totient m = 1} = ({1, 2} : Set ℕ) := by
    ext m
    simp [Nat.totient_eq_one_iff]
  unfold Erdos821.fiberCount
  rw [hset, Set.ncard_pair (by norm_num : (1 : ℕ) ≠ 2)]

/-- The endpoint `s=1` has three preimages: 3, 4, and 6. -/
theorem fiberCount_two : Erdos821.fiberCount 2 = 3 := by
  let S : Finset ℕ := {3, 4, 6}
  have hsub : (↑S : Set ℕ) ⊆ {m : ℕ | Nat.totient m = 2} := by
    intro m hm
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have hcard : (↑S : Set ℕ).ncard = 3 := by
    rw [Set.ncard_coe_finset]
    decide
  have hlo := Set.ncard_le_ncard hsub (Erdos821.totient_fiber_finite 2)
  change (↑S : Set ℕ).ncard ≤ Erdos821.fiberCount 2 at hlo
  rw [hcard] at hlo
  have hhi := fiberCount_two_pow_le 1
  norm_num at hhi
  omega

/-- The boundary duplication at weight 4 is real: there are six preimages
of 16, not merely five eligible subsets. -/
theorem fiberCount_sixteen : Erdos821.fiberCount 16 = 6 := by
  let S : Finset ℕ := {17, 32, 34, 40, 48, 60}
  have hsub : (↑S : Set ℕ) ⊆ {m : ℕ | Nat.totient m = 16} := by
    intro m hm
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcard : (↑S : Set ℕ).ncard = 6 := by
    rw [Set.ncard_coe_finset]
    decide
  have hlo := Set.ncard_le_ncard hsub (Erdos821.totient_fiber_finite 16)
  change (↑S : Set ℕ).ncard ≤ Erdos821.fiberCount 16 at hlo
  rw [hcard] at hlo
  have hhi := fiberCount_two_pow_le 4
  norm_num at hhi
  omega


/-- A weight is admissible if each of its binary positions is a Fermat-prime index. -/
def admissibleWeight (t : ℕ) : Prop :=
  ∀ j ∈ t.bitIndices.toFinset, Nat.Prime (Nat.fermatNumber j)

/-- Admissibility is decidable by checking the finite set of binary indices. -/
instance admissibleWeightDecidable (t : ℕ) : Decidable (admissibleWeight t) := by
  unfold admissibleWeight
  infer_instance

/-- The admissible weights up to the target exponent. -/
def admissibleWeights (s : ℕ) : Finset ℕ :=
  (Finset.range (s + 1)).filter admissibleWeight

/-- Each admissible weight labels one even preimage. If the boundary weight
is admissible, there is one further, odd preimage. -/
def admissibleCodes (s : ℕ) : Finset ℕ :=
  if admissibleWeight s then insert (s + 1) (admissibleWeights s)
    else admissibleWeights s

theorem mem_admissibleCodes (s k : ℕ) : k ∈ admissibleCodes s ↔
    (k ≤ s ∧ admissibleWeight k) ∨ (k = s + 1 ∧ admissibleWeight s) := by
  classical
  by_cases hs : admissibleWeight s
  · simp [admissibleCodes, admissibleWeights, hs, or_comm]
  · simp [admissibleCodes, admissibleWeights, hs]

/-- A preimage's support weight has only Fermat-prime bits. -/
theorem supportWeight_admissible {m s : ℕ} (hm : Nat.totient m = 2 ^ s) :
    admissibleWeight (supportWeight m) := by
  intro j hj
  have hbits : (supportWeight m).bitIndices.toFinset = oddIndices m := by
    exact Finset.toFinset_bitIndices_sum_two_pow (oddIndices m)
  rw [hbits] at hj
  obtain ⟨p, hp, hj⟩ := Finset.mem_image.mp hj
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hform : p = Nat.fermatNumber j := by
    simpa [Nat.fermatNumber, hj] using odd_factor_eq_fermat hm hp
  simpa [← hform] using hprime

theorem fibreCode_mem_admissibleCodes {m s : ℕ} (hm : Nat.totient m = 2 ^ s) :
    fibreCode s m ∈ admissibleCodes s := by
  classical
  rw [mem_admissibleCodes]
  by_cases h2 : 2 ∣ m
  · left
    simp only [fibreCode, if_pos h2]
    exact ⟨supportWeight_le hm, supportWeight_admissible hm⟩
  · right
    refine ⟨by simp [fibreCode, h2], ?_⟩
    have hadm := supportWeight_admissible hm
    rwa [supportWeight_eq_of_odd hm h2] at hadm

/-- The product of the Fermat numbers at the one-bits of `t`. -/
def fermatProduct (t : ℕ) : ℕ := ∏ j ∈ t.bitIndices.toFinset, Nat.fermatNumber j

theorem odd_fermatProduct (t : ℕ) : Odd (fermatProduct t) := by
  unfold fermatProduct
  exact Finset.prod_induction Nat.fermatNumber Odd
    (fun _ _ ha hb => ha.mul hb) (by norm_num) (fun j _ => Nat.odd_fermatNumber j)

theorem fermatProduct_ne_zero (t : ℕ) : fermatProduct t ≠ 0 := by
  have h := odd_fermatProduct t
  intro heq
  rw [heq] at h
  exact (by norm_num : ¬ Odd (0 : ℕ)) h

/-- If all selected Fermat numbers are prime, the product's totient is `2^t`. -/
theorem totient_fermatProduct {t : ℕ} (hadm : admissibleWeight t) :
    Nat.totient (fermatProduct t) = 2 ^ t := by
  let T := t.bitIndices.toFinset
  let P := T.image Nat.fermatNumber
  have hp : ∀ p ∈ P, p.Prime := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact hadm j hj
  have hpos : 0 < P.prod id := by
    apply Finset.prod_pos
    intro p hp'
    exact (hp p hp').pos
  have hfac : (P.prod id).primeFactors = P := Nat.primeFactors_prod hp
  have hphi : Nat.totient (P.prod id) = P.prod (fun p => p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, hfac]
    change (P.prod id / P.prod id) * P.prod (fun p => p - 1) = _
    rw [Nat.div_self hpos, one_mul]
  have hproduct : P.prod id = fermatProduct t := by
    simp only [P, fermatProduct, Finset.prod_image Nat.fermatNumber_injective.injOn]
    rfl
  have hpred : P.prod (fun p => p - 1) = 2 ^ t := by
    dsimp [P]
    rw [Finset.prod_image Nat.fermatNumber_injective.injOn]
    simp only [Nat.fermatNumber, Nat.add_sub_cancel_right]
    dsimp [T]
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_toFinset_bitIndices_two_pow]
  rw [hproduct] at hphi
  exact hphi.trans hpred

/-- Multiplication by a nonzero power of two does not change the odd support. -/
theorem oddSupport_two_pow_mul (a m : ℕ) (ha : a ≠ 0) (hm : m ≠ 0) :
    oddSupport (2 ^ a * m) = oddSupport m := by
  unfold oddSupport
  rw [Nat.primeFactors_mul (pow_ne_zero a (by norm_num : (2 : ℕ) ≠ 0)) hm,
    Nat.primeFactors_prime_pow ha Nat.prime_two]
  ext p
  simp

theorem supportWeight_two_pow_mul (a m : ℕ) (ha : a ≠ 0) (hm : m ≠ 0) :
    supportWeight (2 ^ a * m) = supportWeight m := by
  unfold supportWeight oddIndices
  rw [oddSupport_two_pow_mul a m ha hm]

/-- Every admissible label is realized by an actual preimage. -/
theorem exists_preimage_of_mem_admissibleCodes {s k : ℕ}
    (hk : k ∈ admissibleCodes s) :
    ∃ m : ℕ, Nat.totient m = 2 ^ s ∧ fibreCode s m = k := by
  classical
  rcases (mem_admissibleCodes s k).mp hk with ⟨hks, hadm⟩ | ⟨hk, hadm⟩
  · let P := fermatProduct k
    let a := s - k + 1
    have ha : a ≠ 0 := by dsimp [a]; omega
    have hPphi : Nat.totient P = 2 ^ k := totient_fermatProduct hadm
    have hPodd : Odd P := odd_fermatProduct k
    have hP0 : P ≠ 0 := fermatProduct_ne_zero k
    have hcop : Nat.Coprime (2 ^ a) P := hPodd.coprime_two_left.pow_left a
    have hphi : Nat.totient (2 ^ a * P) = 2 ^ s := by
      rw [Nat.totient_mul hcop]
      dsimp [a]
      rw [Nat.totient_prime_pow_succ Nat.prime_two, hPphi]
      simp only [Nat.reduceSub, mul_one, ← pow_add, Nat.sub_add_cancel hks]
    have h2 : 2 ∣ 2 ^ a * P := by
      have h2p : 2 ∣ 2 ^ a := dvd_pow_self 2 ha
      exact dvd_mul_of_dvd_left h2p P
    refine ⟨2 ^ a * P, hphi, ?_⟩
    have hw : supportWeight (2 ^ a * P) = k := by
      rw [supportWeight_two_pow_mul a P ha hP0]
      exact supportWeight_eq_of_odd hPphi hPodd.not_two_dvd_nat
    simp [fibreCode, h2, hw]
  · refine ⟨fermatProduct s, totient_fermatProduct hadm, ?_⟩
    have hodd := (odd_fermatProduct s).not_two_dvd_nat
    simp [fibreCode, hodd, hk]

/-- A zero-or-one correction for the possible odd preimage. -/
def boundaryMultiplicity (s : ℕ) : ℕ :=
  if admissibleWeight s then 1 else 0

/-- An executable, finite exact count.  Testing primality of the very large
Fermat numbers involved can of course be expensive. -/
def powerTwoCount (s : ℕ) : ℕ := (admissibleWeights s).card + boundaryMultiplicity s

/-- The exact corrected counting formula: all eligible weights give one even
input, and an eligible boundary weight gives one additional odd input. -/
theorem fiberCount_two_pow_exact (s : ℕ) :
    Erdos821.fiberCount (2 ^ s) = (admissibleWeights s).card +
      boundaryMultiplicity s := by
  classical
  let F : Set ℕ := {m : ℕ | Nat.totient m = 2 ^ s}
  have hfin : F.Finite := Erdos821.totient_fiber_finite (2 ^ s)
  let M : Finset ℕ := hfin.toFinset
  have hmem : ∀ m, m ∈ M ↔ Nat.totient m = 2 ^ s := by
    intro m
    exact Set.Finite.mem_toFinset hfin
  have hinj : Set.InjOn (fibreCode s) ↑M := by
    intro a ha b hb hab
    exact fibreCode_injOn s ((hmem a).mp ha) ((hmem b).mp hb) hab
  have himage : M.image (fibreCode s) = admissibleCodes s := by
    ext k
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact fibreCode_mem_admissibleCodes ((hmem m).mp hm)
    · intro hk
      obtain ⟨m, hm, hcode⟩ := exists_preimage_of_mem_admissibleCodes hk
      exact ⟨m, (hmem m).mpr hm, hcode⟩
  have hM : M.card = Erdos821.fiberCount (2 ^ s) := by
    change hfin.toFinset.card = F.ncard
    exact (Set.ncard_eq_toFinset_card F hfin).symm
  have hnot : s + 1 ∉ admissibleWeights s := by
    simp [admissibleWeights]
  have hcount : (admissibleCodes s).card = (admissibleWeights s).card +
      boundaryMultiplicity s := by
    by_cases hs : admissibleWeight s
    · simp [admissibleCodes, boundaryMultiplicity, hs, hnot]
    · simp [admissibleCodes, boundaryMultiplicity, hs]
  calc
    Erdos821.fiberCount (2 ^ s) = M.card := hM.symm
    _ = (M.image (fibreCode s)).card := (Finset.card_image_of_injOn hinj).symm
    _ = (admissibleCodes s).card := by rw [himage]
    _ = _ := hcount

/-- The executable count equals the actual fibre multiplicity for every exponent. -/
theorem fiberCount_two_pow_eq_powerTwoCount (s : ℕ) :
    Erdos821.fiberCount (2 ^ s) = powerTwoCount s :=
  fiberCount_two_pow_exact s

/-- The first three known composite Fermat numbers eliminate three binary positions. -/
theorem fermat_five_not_prime : ¬ Nat.Prime (Nat.fermatNumber 5) := by
  intro hp
  have hd : 641 ∣ Nat.fermatNumber 5 := by norm_num [Nat.fermatNumber]
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> norm_num [Nat.fermatNumber] at h

theorem fermat_six_not_prime : ¬ Nat.Prime (Nat.fermatNumber 6) := by
  intro hp
  have hd : 274177 ∣ Nat.fermatNumber 6 := by norm_num [Nat.fermatNumber]
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> norm_num [Nat.fermatNumber] at h

theorem fermat_seven_not_prime : ¬ Nat.Prime (Nat.fermatNumber 7) := by
  intro hp
  have hd : 59649589127497217 ∣ Nat.fermatNumber 7 := by norm_num [Nat.fermatNumber]
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> norm_num [Nat.fermatNumber] at h

/-- A composite Fermat number has a zero bit in every admissible weight. -/
theorem admissible_testBit_false {t j : ℕ} (ht : admissibleWeight t)
    (hj : ¬ Nat.Prime (Nat.fermatNumber j)) : t.testBit j = false := by
  cases h : t.testBit j with
  | false => rfl
  | true =>
    have hm : j ∈ t.bitIndices.toFinset := by
      simpa using (Nat.mem_bitIndices.mpr h)
    exact False.elim (hj (ht j hm))

/-- Further explicit factors establish compositeness at indices 8 through 11. -/
theorem fermat_eight_not_prime : ¬ Nat.Prime (Nat.fermatNumber 8) := by
  intro hp
  have hd : 1238926361552897 ∣ Nat.fermatNumber 8 := by norm_num [Nat.fermatNumber]
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> norm_num [Nat.fermatNumber] at h

theorem fermat_nine_not_prime : ¬ Nat.Prime (Nat.fermatNumber 9) := by
  intro hp
  have hd : 2424833 ∣ Nat.fermatNumber 9 := by norm_num [Nat.fermatNumber]
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> norm_num [Nat.fermatNumber] at h

theorem fermat_ten_not_prime : ¬ Nat.Prime (Nat.fermatNumber 10) := by
  intro hp
  have hd : 45592577 ∣ Nat.fermatNumber 10 := by norm_num [Nat.fermatNumber]
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> norm_num [Nat.fermatNumber] at h

theorem fermat_eleven_not_prime : ¬ Nat.Prime (Nat.fermatNumber 11) := by
  intro hp
  have hd : 319489 ∣ Nat.fermatNumber 11 := by norm_num [Nat.fermatNumber]
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> norm_num [Nat.fermatNumber] at h

/-- The seven positions 5,...,11 cannot occur in an admissible weight. -/
theorem admissible_mod_4096_lt {t : ℕ} (ht : admissibleWeight t) : t % 4096 < 32 := by
  have h5 := admissible_testBit_false ht fermat_five_not_prime
  have h6 := admissible_testBit_false ht fermat_six_not_prime
  have h7 := admissible_testBit_false ht fermat_seven_not_prime
  have h8 := admissible_testBit_false ht fermat_eight_not_prime
  have h9 := admissible_testBit_false ht fermat_nine_not_prime
  have h10 := admissible_testBit_false ht fermat_ten_not_prime
  have h11 := admissible_testBit_false ht fermat_eleven_not_prime
  simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, decide_eq_false_iff_not] at h5 h6 h7 h8 h9 h10 h11
  omega

/-- A block compression valid for every actual support weight. -/
def compressWeight4096 (t : ℕ) : ℕ := 32 * (t / 4096) + t % 4096

theorem compressWeight4096_injective {a b : ℕ} (ha : a % 4096 < 32)
    (hb : b % 4096 < 32) (h : compressWeight4096 a = compressWeight4096 b) : a = b := by
  unfold compressWeight4096 at h
  omega

theorem compressWeight4096_le {s t : ℕ} (hts : t ≤ s) (ht : t % 4096 < 32) :
    compressWeight4096 t ≤ 32 * (s / 4096) + min (s % 4096) 31 := by
  unfold compressWeight4096
  omega

/-- Count admissible weights using the seven composite Fermat numbers. -/
theorem admissibleWeights_card_le_4096 (s : ℕ) :
    (admissibleWeights s).card ≤ 32 * (s / 4096) + min (s % 4096) 31 + 1 := by
  classical
  let N := 32 * (s / 4096) + min (s % 4096) 31
  have hm : ∀ t ∈ admissibleWeights s, compressWeight4096 t ∈ Finset.range (N + 1) := by
    intro t ht
    have ht' : t ≤ s ∧ admissibleWeight t := by
      simpa [admissibleWeights] using ht
    have := compressWeight4096_le ht'.1 (admissible_mod_4096_lt ht'.2)
    simp only [Finset.mem_range]
    dsimp [N]
    omega
  have hi : Set.InjOn compressWeight4096 ↑(admissibleWeights s) := by
    intro a ha b hb hab
    have ha' : admissibleWeight a := (Finset.mem_filter.mp ha).2
    have hb' : admissibleWeight b := (Finset.mem_filter.mp hb).2
    exact compressWeight4096_injective (admissible_mod_4096_lt ha')
      (admissible_mod_4096_lt hb') hab
  have h := Finset.card_le_card_of_injOn compressWeight4096 hm hi
  simpa [N] using h

/-- The known composite Fermat numbers give a blockwise upper bound. -/
theorem fiberCount_two_pow_le_compressed4096 (s : ℕ) :
    Erdos821.fiberCount (2 ^ s) ≤ 32 * (s / 4096) + min (s % 4096) 31 + 2 := by
  classical
  have h := admissibleWeights_card_le_4096 s
  have hb : boundaryMultiplicity s ≤ 1 := by
    unfold boundaryMultiplicity
    split_ifs <;> omega
  rw [fiberCount_two_pow_exact]
  omega

/-- In particular the bound is linear in the exponent with slope 1/128. -/
theorem fiberCount_two_pow_le_one_128th (s : ℕ) :
    128 * Erdos821.fiberCount (2 ^ s) ≤ s + 4193 := by
  have h := fiberCount_two_pow_le_compressed4096 s
  omega


/-- The first five Fermat numbers are prime. -/
theorem fermat_prime_of_lt_five {j : ℕ} (hj : j < 5) : Nat.Prime (Nat.fermatNumber j) := by
  interval_cases j <;> norm_num [Nat.fermatNumber]

/-- Every weight less than 32 is admissible. -/
theorem admissible_of_lt_32 {t : ℕ} (ht : t < 32) : admissibleWeight t := by
  intro j hj
  have hweight : 2 ^ j ≤ t := Nat.two_pow_le_of_mem_bitIndices (by simpa using hj)
  have hjlt : j < 5 := by
    by_contra h
    have hpow : (2 : ℕ) ^ 5 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hpow
    omega
  exact fermat_prime_of_lt_five hjlt

/-- Below weight 4096, the certified composite Fermat numbers force the
admissible weights to be exactly 0,...,31. -/
theorem admissible_iff_lt_32 {t : ℕ} (ht : t < 4096) :
    admissibleWeight t ↔ t < 32 := by
  constructor
  · intro h
    have hmod := admissible_mod_4096_lt h
    rwa [Nat.mod_eq_of_lt ht] at hmod
  · exact admissible_of_lt_32

/-- The bound `s+2` is attained for every `s` below 32. -/
theorem fiberCount_two_pow_eq_of_lt_32 (s : ℕ) (hs : s < 32) :
    Erdos821.fiberCount (2 ^ s) = s + 2 := by
  classical
  have hadm : admissibleWeight s := admissible_of_lt_32 hs
  have hW : admissibleWeights s = Finset.range (s + 1) := by
    unfold admissibleWeights
    apply Finset.filter_true_of_mem
    intro t ht
    apply admissible_of_lt_32
    simp only [Finset.mem_range] at ht
    omega
  rw [fiberCount_two_pow_exact, hW, Finset.card_range]
  simp [boundaryMultiplicity, hadm]

/-- From exponent 32 to 4095, the exact multiplicity is constantly 32. -/
theorem fiberCount_two_pow_eq_32 (s : ℕ) (hs : 32 ≤ s) (hs' : s < 4096) :
    Erdos821.fiberCount (2 ^ s) = 32 := by
  classical
  have hnot : ¬ admissibleWeight s := by
    intro hadm
    have := (admissible_iff_lt_32 hs').mp hadm
    omega
  have hW : admissibleWeights s = Finset.range 32 := by
    ext t
    simp only [admissibleWeights, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨ht, hadm⟩
      exact (admissible_iff_lt_32 (by omega)).mp hadm
    · intro ht
      exact ⟨by omega, admissible_of_lt_32 ht⟩
  rw [fiberCount_two_pow_exact, hW, Finset.card_range]
  simp [boundaryMultiplicity, hnot]


/-- The boundary correction vanishes in a forbidden residue block. -/
theorem fiberCount_two_pow_le_blocks (s : ℕ) :
    Erdos821.fiberCount (2 ^ s) ≤
      32 * (s / 4096) + min (s % 4096) 31 + 1 +
        (if s % 4096 < 32 then 1 else 0) := by
  classical
  have h := admissibleWeights_card_le_4096 s
  by_cases hs : s % 4096 < 32
  · have hb : boundaryMultiplicity s ≤ 1 := by
      unfold boundaryMultiplicity
      split_ifs <;> omega
    rw [fiberCount_two_pow_exact]
    simp only [if_pos hs]
    omega
  · have hnot : ¬ admissibleWeight s := by
      intro hadm
      exact hs (admissible_mod_4096_lt hadm)
    have hb : boundaryMultiplicity s = 0 := by simp [boundaryMultiplicity, hnot]
    rw [fiberCount_two_pow_exact, hb]
    simp only [if_neg hs, add_zero]
    omega

/-- A finite list with the correct count and totient values is the whole fibre. -/
theorem totient_fibre_eq_of_finset (S : Finset ℕ) (n : ℕ)
    (htot : ∀ m ∈ S, Nat.totient m = n) (hcard : Erdos821.fiberCount n = S.card) :
    {m : ℕ | Nat.totient m = n} = (↑S : Set ℕ) := by
  have hsub : (↑S : Set ℕ) ⊆ {m : ℕ | Nat.totient m = n} := by
    intro m hm
    exact htot m hm
  have hle : {m : ℕ | Nat.totient m = n}.ncard ≤ (↑S : Set ℕ).ncard := by
    rw [Set.ncard_coe_finset]
    exact hcard.le
  exact (Set.eq_of_subset_of_ncard_le hsub hle (Erdos821.totient_fiber_finite n)).symm

/-- The complete fibre over two, including the exceptional input 4. -/
theorem totient_fibre_two : {m : ℕ | Nat.totient m = 2} = ({3, 4, 6} : Set ℕ) := by
  let S : Finset ℕ := {3, 4, 6}
  have hS : ∀ m ∈ S, Nat.totient m = 2 := by
    intro m hm
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> decide
  have hc : Erdos821.fiberCount 2 = S.card := by rw [fiberCount_two]; decide
  simpa [S] using totient_fibre_eq_of_finset S 2 hS hc

/-- The complete fibre over 16, displaying both boundary preimages 17 and 34. -/
theorem totient_fibre_sixteen :
    {m : ℕ | Nat.totient m = 16} = ({17, 32, 34, 40, 48, 60} : Set ℕ) := by
  let S : Finset ℕ := {17, 32, 34, 40, 48, 60}
  have hS : ∀ m ∈ S, Nat.totient m = 16 := by
    intro m hm
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hc : Erdos821.fiberCount 16 = S.card := by rw [fiberCount_sixteen]; decide
  simpa [S] using totient_fibre_eq_of_finset S 16 hS hc

/-- The formula `2s+1` cannot include `s=0`: the actual count is 2. -/
theorem two_mul_bound_fails_at_zero :
    ¬ Erdos821.fiberCount (2 ^ 0) ≤ 2 * 0 + 1 := by
  norm_num [fiberCount_one]


/-- The intercept 4193 in the slope-1/128 bound is best possible: equality
holds at exponent 31. -/
theorem one_128th_bound_attained :
    128 * Erdos821.fiberCount (2 ^ 31) = 31 + 4193 := by
  rw [fiberCount_two_pow_eq_of_lt_32 31 (by norm_num)]

end Erdos821.PowerTwoBound

#print axioms Erdos821.PowerTwoBound.prime_predecessor_fermat
#print axioms Erdos821.PowerTwoBound.odd_prime_factorization_eq_one
#print axioms Erdos821.PowerTwoBound.fiberCount_two_pow_le
#print axioms Erdos821.PowerTwoBound.fiberCount_two_pow_le_two_mul
#print axioms Erdos821.PowerTwoBound.fiberCount_two_pow_exact
#print axioms Erdos821.PowerTwoBound.fiberCount_two_pow_eq_powerTwoCount
#print axioms Erdos821.PowerTwoBound.fiberCount_two_pow_le_blocks
#print axioms Erdos821.PowerTwoBound.fiberCount_two_pow_le_one_128th
#print axioms Erdos821.PowerTwoBound.one_128th_bound_attained
#print axioms Erdos821.PowerTwoBound.fiberCount_two_pow_eq_of_lt_32
#print axioms Erdos821.PowerTwoBound.fiberCount_two_pow_eq_32
#print axioms Erdos821.PowerTwoBound.fiberCount_one
#print axioms Erdos821.PowerTwoBound.fiberCount_two
#print axioms Erdos821.PowerTwoBound.fiberCount_sixteen
#print axioms Erdos821.PowerTwoBound.totient_fibre_two
#print axioms Erdos821.PowerTwoBound.totient_fibre_sixteen
#print axioms Erdos821.PowerTwoBound.two_mul_bound_fails_at_zero
