import Submission.BoseChebyshev
import Submission.BoseGeneralUpper
import Submission.BoseDifferences
import Submission.BoseExamples

/-!
# Collected Bose–Chowla and Erdős 241 consequences

These theorems use the `f` from the unmodified `Submission.Spec`, not either
of its conjecture declarations. The conditional theorem states its prime
number theorem premise explicitly; the other theorems below are unconditional.
-/

open Filter Finset Topology
open scoped Asymptotics

namespace BoseResults

/-- The requested theorem, in precisely the prime-power/triple form. -/
theorem prime_power_triple_bound {q : ℕ} (hq : IsPrimePow q) :
    q ≤ Erdos241.f (q^3 - 1) 3 :=
  BoseBound.bose_chowla_three hq

/-- Stronger cyclic formulation, including repetitions of summands. -/
theorem prime_power_triple_cyclic_set {q : ℕ} (hq : IsPrimePow q) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 (q^3 - 1) ∧ A.card = q ∧
      BoseLift.IsCyclicBr A (q^3 - 1) 3 :=
  BoseBound.exists_bose_set hq (by decide)

/-- Bose–Chowla works uniformly for every number of summands at least two. -/
theorem prime_power_general_bound {q r : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) :
    q ≤ Erdos241.f (q^r - 1) r :=
  BoseBound.bose_chowla_lower_bound hq hr

/-- On every positive input, the elementary Bertrand bound gives a strict
finite lower estimate. -/
theorem triple_all_inputs_lower {N : ℕ} (hN : 0 < N) :
    N < (2 * Erdos241.f N 3)^3 :=
  BoseAsymptotic.lt_twice_f_pow (by decide) hN

/-- The normalization appearing in the original conjecture. -/
noncomputable def tripleRatio (N : ℕ) : ℝ :=
  (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ) / 3)

/-- Three unconditional asymptotic estimates, without prime-gap assumptions. -/
theorem triple_limit_bounds :
    (5/6 : ℝ) ≤ Filter.liminf tripleRatio atTop ∧
    (1 : ℝ) ≤ Filter.limsup tripleRatio atTop ∧
    Filter.limsup tripleRatio atTop ≤ (6 : ℝ)^((1 : ℝ)/3) := by
  unfold tripleRatio
  constructor
  · simpa only [tripleRatio, BoseAsymptotic.scale, Nat.cast_ofNat] using
      (BoseChebyshev.liminf_ratio_ge_five_sixths (r := 3) (by decide))
  constructor
  · simpa only [tripleRatio, BoseAsymptotic.scale, Nat.cast_ofNat] using
      (BoseCounting.limsup_ratio_ge_one (r := 3) (by decide))
  · simpa only [tripleRatio, BoseAsymptotic.scale, BoseDifferences.upperConstant,
      Nat.cast_ofNat] using BoseDifferences.limsup_ratio_le_upperConstant

/-- The sharp lower-limit conclusion follows from the explicitly supplied
prime-number-theorem form `ψ(x) ~ x`; that premise is not proved in this project. -/
theorem triple_liminf_ge_one_of_psi_equiv
    (hψ : Chebyshev.psi ~[atTop] (id : ℝ → ℝ)) :
    (1 : ℝ) ≤ Filter.liminf tripleRatio atTop := by
  unfold tripleRatio
  simpa only [tripleRatio, BoseAsymptotic.scale, Nat.cast_ofNat] using
    (BosePrimeGap.liminf_ratio_ge_one_of_psi_equiv hψ (r := 3) (by decide))

/-- An example at a prime. -/
theorem prime_three_example : 3 ≤ Erdos241.f 26 3 := by
  simpa using (prime_power_triple_bound Nat.prime_three.isPrimePow)

/-- An example at a non-prime prime power. -/
theorem prime_power_four_example : 4 ≤ Erdos241.f 63 3 := by
  have hq : IsPrimePow 4 := by
    have hp : IsPrimePow ((2 : ℕ)^2) := Nat.prime_two.isPrimePow.pow (by decide)
    norm_num at hp ⊢
    exact hp
  simpa using (prime_power_triple_bound hq)

/-- A separately checked concrete exact value. -/
theorem exact_seven_example : Erdos241.f 7 3 = 3 := BoseExamples.f_seven_eq_three

#print axioms Erdos241.f
#print axioms prime_power_triple_bound
#print axioms prime_power_triple_cyclic_set
#print axioms prime_power_general_bound
#print axioms triple_all_inputs_lower
#print axioms triple_limit_bounds
#print axioms triple_liminf_ge_one_of_psi_equiv
#print axioms prime_three_example
#print axioms prime_power_four_example
#print axioms exact_seven_example

end BoseResults
