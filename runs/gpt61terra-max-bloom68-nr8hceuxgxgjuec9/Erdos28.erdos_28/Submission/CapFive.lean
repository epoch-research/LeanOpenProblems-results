import Submission.Six

/-!
A capped cofinite basis, if one exists, must have cap at least six.
This is a partial consequence and does not settle Erdős problem 28.
-/

open Set AdditiveCombinatorics
open scoped Pointwise

namespace Erdos28CapFive

/-- No cofinite basis can have ordered representation count eventually at most five. -/
theorem not_eventually_bounded_by_five (A : Set ℕ) (h : (A + A)ᶜ.Finite) (N : ℕ) :
    ¬ ∀ n ≥ N, sumRep A n ≤ 5 := by
  intro hcap
  obtain ⟨n, hn, hrep⟩ := Erdos28Six.cofinite_basis_six_arbitrarily_large A h N
  have hb := hcap n hn
  omega

/-- Every global ordered representation cap for a cofinite basis is at least six. -/
theorem global_cap_at_least_six (A : Set ℕ) (h : (A + A)ᶜ.Finite) (K : ℕ)
    (hcap : ∀ n, sumRep A n ≤ K) : 6 ≤ K := by
  obtain ⟨n, _, hrep⟩ := Erdos28Six.cofinite_basis_six_arbitrarily_large A h 0
  exact hrep.trans (hcap n)

#print axioms not_eventually_bounded_by_five
#print axioms global_cap_at_least_six

end Erdos28CapFive
