import Submission.Spec
import Submission.PowerTwoBound

/-!
# The specified inverse totient count on powers of two

The local count used in `PowerTwoBound` is definitionally equal to the `g`
in the problem statement.  These corollaries expose its exact finite formula
and upper bounds directly for `g`.  They do not settle the conjecture, which
concerns arbitrary targets, and do not use either admitted theorem in `Spec`.
-/

namespace Erdos821

/-- The exact multiplicity of a power of two, expressed by Fermat-prime bits. -/
theorem g_two_pow_exact (s : ℕ) :
    g (2 ^ s) = PowerTwoBound.powerTwoCount s := by
  change fiberCount (2 ^ s) = PowerTwoBound.powerTwoCount s
  exact PowerTwoBound.fiberCount_two_pow_eq_powerTwoCount s

/-- Every power-of-two target has at most `s + 2` inverse totients. -/
theorem g_two_pow_le (s : ℕ) : g (2 ^ s) ≤ s + 2 := by
  change fiberCount (2 ^ s) ≤ s + 2
  exact PowerTwoBound.fiberCount_two_pow_le s

/-- Known composite Fermat numbers give a sharper global linear bound. -/
theorem g_two_pow_le_one_128th (s : ℕ) : 128 * g (2 ^ s) ≤ s + 4193 := by
  change 128 * fiberCount (2 ^ s) ≤ s + 4193
  exact PowerTwoBound.fiberCount_two_pow_le_one_128th s

/-- The elementary bound is attained throughout the first 32 exponents. -/
theorem g_two_pow_eq_of_lt_32 (s : ℕ) (hs : s < 32) : g (2 ^ s) = s + 2 := by
  change fiberCount (2 ^ s) = s + 2
  exact PowerTwoBound.fiberCount_two_pow_eq_of_lt_32 s hs

/-- The next 4064 exponents all have the same inverse-totient multiplicity. -/
theorem g_two_pow_eq_32 (s : ℕ) (hs : 32 ≤ s) (hs' : s < 4096) :
    g (2 ^ s) = 32 := by
  change fiberCount (2 ^ s) = 32
  exact PowerTwoBound.fiberCount_two_pow_eq_32 s hs hs'

end Erdos821

#print axioms Erdos821.g_two_pow_exact
#print axioms Erdos821.g_two_pow_le
#print axioms Erdos821.g_two_pow_le_one_128th
#print axioms Erdos821.g_two_pow_eq_of_lt_32
#print axioms Erdos821.g_two_pow_eq_32
