import Submission.Elementary371

/-!
# A checked finite-bias example for Erdős 371

These are exact finite computations with `Nat.maxPrimeFac`. They do not
prove or disprove the asymptotic density conjecture. They show that neither
fixed sign of the initial rise-minus-fall bias is a valid finite inequality.
No specification file is imported.
-/

namespace Erdos371FiniteBias

/-- At cutoff 10 the first 10 comparisons have 7 rises and 3 falls. -/
theorem positive_bias_at_ten :
    ((Finset.range 10).filter fun n => Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)).card = 7 ∧
    ((Finset.range 10).filter fun n => Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n).card = 3 := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- At cutoff 3895 the first 3895 comparisons have 1947 rises and 1948 falls. -/
theorem negative_bias_at_3895 :
    ((Finset.range 3895).filter fun n => Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)).card = 1947 ∧
    ((Finset.range 3895).filter fun n => Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n).card = 1948 := by
  have hr : ((Finset.range 3895).filter
      fun n => Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)).card = 1947 := by
    decide +kernel
  have hp := Erdos371Aux.maxPrimeFac_comparison_partition 3895
  constructor
  · exact hr
  · omega

/-- Both orientations of the label cycle `2,3,5` occur in actual
largest-prime-factor transitions. These are edges at different indices;
they do not by themselves say anything about their asymptotic frequencies. -/
theorem opposite_actual_label_cycles :
    Nat.maxPrimeFac 2 = 2 ∧ Nat.maxPrimeFac 3 = 3 ∧
    Nat.maxPrimeFac 4 = 2 ∧ Nat.maxPrimeFac 5 = 5 ∧ Nat.maxPrimeFac 6 = 3 ∧
    Nat.maxPrimeFac 9 = 3 ∧ Nat.maxPrimeFac 10 = 5 ∧
    Nat.maxPrimeFac 15 = 5 ∧ Nat.maxPrimeFac 16 = 2 := by
  decide +kernel

end Erdos371FiniteBias

#print axioms Erdos371FiniteBias.positive_bias_at_ten
#print axioms Erdos371FiniteBias.negative_bias_at_3895
#print axioms Erdos371FiniteBias.opposite_actual_label_cycles
