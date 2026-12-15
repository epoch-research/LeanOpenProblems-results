import Submission.Bound3.Wheel

/-! Sound reflection for compressed lists of surviving wheel positions. -/

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

namespace Bound3
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- Either a proper factor of a forced prime form, or a list of too many
    distinct divisors of an offset. The latter requires no primality claims. -/
inductive Certificate where
  | factor (code : ℕ)
  | divisors (d : ℕ) (xs : List ℕ)
  deriving Repr

/-- A factor code encodes `6 * factor + quotientIndex`. -/
def certCheck (k : ℕ) : Certificate → Bool
  | .factor c =>
      decide (1 < c / 6 ∧ c / 6 < quotient k (c % 6) ∧
        quotient k (c % 6) % (c / 6) = 0)
  | .divisors d xs =>
      decide (1 ≤ d ∧ d ≤ 24 ∧ Erdos647Bound.M * k - d ≠ 0 ∧
        xs.Nodup ∧ d + 2 < xs.length) &&
      xs.all (fun a => (Erdos647Bound.M * k - d) % a == 0)

theorem cert_bad (k : ℕ) (c : Certificate) (hc : certCheck k c = true) :
    ¬ (SixPrimes k ∧ Erdos647Bound.Good24 (Erdos647Bound.M * k)) := by
  intro h
  rcases c with ⟨c⟩ | ⟨d, xs⟩
  · simp only [certCheck, decide_eq_true_eq] at hc
    have hi : c % 6 < 6 := Nat.mod_lt _ (by decide)
    have hp := h.1 (c % 6) hi
    have hdvd : c / 6 ∣ quotient k (c % 6) := Nat.dvd_of_mod_eq_zero hc.2.2
    have hcases := (Nat.dvd_prime hp).mp hdvd
    omega
  · simp only [certCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hdlo, hdhi, hm, hnodup, hlength⟩, hall⟩ := hc
    have hdvd : ∀ a ∈ xs.toFinset, a ∣ Erdos647Bound.M * k - d := by
      intro a ha
      have hmemb : a ∈ xs := List.mem_toFinset.mp ha
      have hmod : (Erdos647Bound.M * k - d) % a = 0 := by
        exact of_decide_eq_true ((List.all_eq_true.mp hall) a hmemb)
      exact Nat.dvd_of_mod_eq_zero hmod
    have hlarge := Erdos647More.sigma_ge_of_divisors
      (Erdos647Bound.M * k - d) xs.toFinset hm hdvd
    rw [List.toFinset_card_of_nodup hnodup] at hlarge
    have hsmall := h.2 d hdlo hdhi
    omega

/-- Each gap counts zero bits before the next set bit; the next gap starts
    after that set bit. This encoding is linear in the number of survivors. -/
abbrev Entry := ℕ × Certificate

def entriesBits : List Entry → ℕ
  | [] => 0
  | (gap, _) :: xs => (2 * entriesBits xs + 1) <<< gap

def entriesCheck : ℕ → List Entry → Bool
  | _, [] => true
  | base, (gap,c) :: xs =>
      certCheck (base + gap) c && entriesCheck (base + gap + 1) xs

/-- Every set bit in a checked sparse encoding carries a valid obstruction. -/
theorem entries_sound (base : ℕ) (xs : List Entry) (hc : entriesCheck base xs = true)
    (i : ℕ) (hbit : (entriesBits xs).testBit i = true) :
    ¬ (SixPrimes (base + i) ∧
      Erdos647Bound.Good24 (Erdos647Bound.M * (base + i))) := by
  induction xs generalizing base i with
  | nil => simp [entriesBits] at hbit
  | cons entry xs ih =>
    rcases entry with ⟨gap,c⟩
    simp only [entriesCheck, Bool.and_eq_true] at hc
    simp only [entriesBits, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at hbit
    obtain ⟨hge, hb⟩ := hbit
    have hbit' := hb
    rw [show 2 * entriesBits xs + 1 = 2 ^ 1 * entriesBits xs + 1 by norm_num,
      Nat.testBit_two_pow_mul_add _ (by norm_num : 1 < 2 ^ 1)] at hbit'
    by_cases heq : i = gap
    · subst i
      exact cert_bad (base + gap) c hc.1
    · have htail : (entriesBits xs).testBit (i - gap - 1) = true := by
        have hh : ¬ i - gap < 1 := by omega
        simpa [hh] using hbit'
      have heq' : base + i = base + gap + 1 + (i - gap - 1) := by omega
      rw [heq']
      exact ih (base + gap + 1) hc.2 (i - gap - 1) htail

/-- A block is excluded when its wheel bitmap equals a checked sparse list. -/
theorem block_sound (start width : ℕ) (rs : List Rule) (xs : List Entry)
    (hrules : rulesCheck rs = true) (hbits : wheel start width rs = entriesBits xs)
    (hxs : entriesCheck start xs = true) (k : ℕ) (hstart : 1 ≤ start)
    (hklo : start ≤ k) (hkhi : k < start + width)
    (hp : SixPrimes k) (hg : Erdos647Bound.Good24 (Erdos647Bound.M * k)) : False := by
  let i := k - start
  have hi : i < width := by dsimp [i]; omega
  have hki : start + i = k := by dsimp [i]; omega
  have hb : (wheel start width rs).testBit i = true := by
    apply wheel_bit start width i rs hrules hi (by omega)
    simpa only [hki] using hp
  rw [hbits] at hb
  have hbad := entries_sound start xs hxs i hb
  exact hbad ⟨by simpa only [hki] using hp, by simpa only [hki] using hg⟩

end Bound3
