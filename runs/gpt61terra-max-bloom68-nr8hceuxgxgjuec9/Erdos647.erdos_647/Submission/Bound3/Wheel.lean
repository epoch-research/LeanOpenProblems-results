import Submission.Erdos647Bound

/-!
A kernel-checked periodic bit wheel for necessary prime conditions in Erdős 647.
All data are ordinary natural numbers and lists, not trusted computations.
-/

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

namespace Bound3

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def coeff (i : ℕ) : ℕ :=
  match i with
  | 0 => 360360
  | 1 => 180180
  | 2 => 120120
  | 3 => 90090
  | 4 => 60060
  | _ => 30030

def quotient (k i : ℕ) : ℕ := coeff i * k - 1

def SixPrimes (k : ℕ) : Prop := ∀ i, i < 6 → (quotient k i).Prime

theorem witness_six (k : ℕ) (hn : 24 < Erdos647Bound.M * k)
    (h : (⨆ m : Fin (Erdos647Bound.M * k), (m : ℕ) + σ 0 m) ≤
      Erdos647Bound.M * k + 2) : SixPrimes k := by
  obtain ⟨h1, h2, h3, h4, h6, h12⟩ :=
    Erdos647PrimeConsequence.witness_six_primes (Erdos647Bound.M * k) hn h
  have he2 : (Erdos647Bound.M * k - 2) / 2 = 180180 * k - 1 := by dsimp [Erdos647Bound.M]; omega
  have he3 : (Erdos647Bound.M * k - 3) / 3 = 120120 * k - 1 := by dsimp [Erdos647Bound.M]; omega
  have he4 : (Erdos647Bound.M * k - 4) / 4 = 90090 * k - 1 := by dsimp [Erdos647Bound.M]; omega
  have he6 : (Erdos647Bound.M * k - 6) / 6 = 60060 * k - 1 := by dsimp [Erdos647Bound.M]; omega
  have he12 : (Erdos647Bound.M * k - 12) / 12 = 30030 * k - 1 := by dsimp [Erdos647Bound.M]; omega
  intro i hi
  interval_cases i
  · simpa [quotient, coeff, Erdos647Bound.M] using h1
  · simpa [quotient, coeff, he2] using h2
  · simpa [quotient, coeff, he3] using h3
  · simpa [quotient, coeff, he4] using h4
  · simpa [quotient, coeff, he6] using h6
  · simpa [quotient, coeff, he12] using h12

/-- `period p a n` repeats the low `p` bits of `a`, exactly `n` times. -/
def period (p a n : ℕ) : ℕ :=
  a * ((2 ^ (p * n) - 1) / (2 ^ p - 1))

private theorem pow_base (p : ℕ) (hp : 0 < p) : 2 ≤ 2 ^ p := by
  have h := Nat.one_lt_two_pow (by omega : p ≠ 0)
  omega

theorem period_zero (p a : ℕ) : period p a 0 = 0 := by simp [period]

theorem period_succ (p a n : ℕ) (hp : 0 < p) :
    period p a (n + 1) = 2 ^ p * period p a n + a := by
  have hbase := pow_base p hp
  simp only [period, Nat.pow_mul, ← Nat.geomSum_eq hbase, geom_sum_succ]
  ring

/-- Soundness of the fast geometric-series implementation of the wheel. -/
theorem period_bit (p a n i : ℕ) (hp : 0 < p) (ha : a < 2 ^ p)
    (hi : i < p * n) : (period p a n).testBit i = a.testBit (i % p) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [period_succ p a n hp, Nat.testBit_two_pow_mul_add _ ha]
    by_cases hip : i < p
    · simp [hip, Nat.mod_eq_of_lt hip]
    · simp only [hip, if_false]
      have hsub : i - p < p * n := by simp only [Nat.mul_succ] at hi; omega
      rw [ih (i - p) hsub]
      have heq : (i - p) % p = i % p := by
        have heq' : i - p + p = i := Nat.sub_add_cancel (by omega)
        conv_rhs => rw [← heq']
        simp
      rw [heq]

/-- A wheel rule is an untrusted pair `(modulus, allowed low-bit mask)`. -/
abbrev Rule := ℕ × ℕ

/-- Check that each zero bit is justified by a quotient congruent to 0.
No primality of the modulus is assumed or needed. -/
def ruleCheck (rule : Rule) : Bool :=
  let (p, mask) := rule
  decide (1 < p ∧ p ≤ 1000 ∧ mask < 2 ^ p) &&
    (List.range p).all (fun r => mask.testBit r ||
      (List.range 6).any (fun i => (coeff i * r) % p == 1))

def rulesCheck (rs : List Rule) : Bool := rs.all ruleCheck

theorem rule_allowed (p mask k : ℕ) (hc : ruleCheck (p, mask) = true)
    (hk : 1 ≤ k) (hq : SixPrimes k) : mask.testBit (k % p) = true := by
  simp only [ruleCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hp, hpmax, _hmask⟩, hall⟩ := hc
  have hrange : k % p ∈ List.range p := List.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hr := (List.all_eq_true.mp hall) (k % p) hrange
  cases hbit : mask.testBit (k % p) with
  | true => rfl
  | false =>
    simp only [hbit, Bool.false_or] at hr
    obtain ⟨i, himem, hi⟩ := List.any_eq_true.mp hr
    have hi6 : i < 6 := List.mem_range.mp himem
    have himod : (coeff i * (k % p)) % p = 1 := of_decide_eq_true hi
    have hprod : (coeff i * k) % p = 1 := by
      calc
        (coeff i * k) % p = (coeff i * (k % p)) % p := by simp [Nat.mul_mod]
        _ = 1 := himod
    have hcongr : 1 ≡ coeff i * k [MOD p] := by
      dsimp [Nat.ModEq]
      rw [Nat.mod_eq_of_lt (by omega : 1 < p), hprod]
    have hdvd : p ∣ quotient k i := hcongr.dvd'
    have hlarge : p < quotient k i := by
      interval_cases i <;> simp [quotient, coeff] <;> omega
    have hprime := hq i hi6
    have hz := (Nat.dvd_prime hprime).mp hdvd
    omega

/-- One period is phase-shifted to the beginning of the block. -/
def segment (start width : ℕ) (rule : Rule) : ℕ :=
  let (p, mask) := rule
  period p mask (width / p + 2) >>> (start % p)

theorem segment_bit (start width i p mask : ℕ)
    (hp : 0 < p) (ha : mask < 2 ^ p) (hi : i < width) :
    (segment start width (p,mask)).testBit i = mask.testBit ((start + i) % p) := by
  simp only [segment, Nat.testBit_shiftRight]
  have hrem : start % p < p := Nat.mod_lt _ hp
  have hwd : width % p < p := Nat.mod_lt _ hp
  have hdiv := Nat.mod_add_div width p
  have hbound : start % p + i < p * (width / p + 2) := by
    simp only [Nat.mul_add]
    omega
  rw [period_bit _ _ _ _ hp ha hbound]
  congr 1
  simp [Nat.add_mod]

/-- A bit remains set only if every wheel rule allows it. -/
def wheel (start width : ℕ) (rs : List Rule) : ℕ :=
  rs.foldl (fun bits r => bits &&& segment start width r) (2 ^ width - 1)

theorem wheel_bit (start width i : ℕ) (rs : List Rule)
    (hc : rulesCheck rs = true) (hi : i < width) (hk : 1 ≤ start + i)
    (hq : SixPrimes (start + i)) : (wheel start width rs).testBit i = true := by
  have hbase : (2 ^ width - 1).testBit i = true := by
    simp [Nat.testBit_two_pow_sub_one, hi]
  have hall : ∀ r ∈ rs, ruleCheck r = true := List.all_eq_true.mp hc
  have hfold : ∀ (xs : List Rule) (bits : ℕ),
      (∀ r ∈ xs, ruleCheck r = true) → bits.testBit i = true →
      (xs.foldl (fun acc r => acc &&& segment start width r) bits).testBit i = true := by
    intro xs
    induction xs with
    | nil => simp
    | cons r xs ih =>
      intro bits hvalid hbits
      rcases r with ⟨p, mask⟩
      have hcheck : ruleCheck (p,mask) = true := hvalid _ (by simp)
      have hh : 1 < p ∧ p ≤ 1000 ∧ mask < 2 ^ p := by
        have hg := hcheck
        simp only [ruleCheck, Bool.and_eq_true, decide_eq_true_eq] at hg
        exact hg.1
      have hallow := rule_allowed p mask (start + i) hcheck hk hq
      have hsegment := segment_bit start width i p mask (by omega) hh.2.2 hi
      have hnext : (bits &&& segment start width (p,mask)).testBit i = true := by
        rw [Nat.testBit_land, hbits, hsegment, hallow]; rfl
      exact ih _ (by intro r hr; exact hvalid r (by simp [hr])) hnext
  exact hfold rs _ hall hbase

end Bound3
