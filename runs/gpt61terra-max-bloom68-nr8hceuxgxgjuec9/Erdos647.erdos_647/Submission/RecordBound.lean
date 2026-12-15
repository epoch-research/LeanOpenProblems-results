import Submission.RecordProgress
import Submission.Bound3.Theorem

/-! A stronger lower bound for the exact weak-record reformulation. These
results are necessary conditions and equivalences, not a solution. -/

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

namespace Erdos647RecordBound
open Erdos647RecordProgress

/-- A qualifying weak record would have to lie beyond the verified finite range. -/
theorem record_size_bound (q : ℕ) (hbig : 11 < q)
    (hsg : (2*q+1).Prime) (hr : WeakSemiprimeRecord q) :
    5011709402699 ≤ q := by
  have hw := record_and_safe_prime_implies_good q hsg hr
  have hb := Bound3.exact_witness_lower_bound (2*q+2) (by omega) hw
  omega

/-- The negated conjecture is equivalent to excluding records only in the
verified necessary congruence class and beyond the verified numerical bound. -/
theorem no_witness_iff_very_large_predecessor :
    (¬ ∃ n > 24, (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n+2) ↔
      ∀ q > 11, q.Prime → (2*q+1).Prime → 180180 ∣ q+1 →
        5011709402699 ≤ q → ∃ m < 2*q, 2*q+4 < m + σ 0 m := by
  rw [no_witness_iff_sophie_has_larger_predecessor]
  constructor
  · intro h q hbig hq hsg _ _
    exact h q hbig hq hsg
  · intro h q hbig hq hsg
    apply (not_record_iff_larger_predecessor q hq hbig).mp
    intro hr
    have hdiv := (record_necessary_congruence_and_size q hbig hsg hr).1
    have hsize := record_size_bound q hbig hsg hr
    obtain ⟨m, hm, hbad⟩ := h q hbig hq hsg hdiv hsize
    have hbound := hr m (by omega)
    omega

end Erdos647RecordBound
