import Submission.SplitFanSharp
import Submission.SplitFanExamples
import Submission.SplitFanGeneralReal

/-!
# Split-fan extremal theorem

This is the entry point for the independent finite split-fan development.
The central results, all in `Erdos714SplitFan`, are:

* `sum_choose_commonDegree_le_eleven`: the exact `11 * n.choose 3` bound;
* `edge_polynomial`: an all-natural-number sharp-exponent upper estimate;
* `edge_real_bound`: the exact explicit constant from the note;
* `edge_polynomial_general` and `edge_real_bound_general`: the corresponding
  general-order estimates for weak split fans;
* `sharp_lower_bound`: a matching lower bound for every `n ≥ 16`, using the
  previously formalized quadratic norm-graph construction;
* `canonicalF3_has_inducedF3`, `canonicalF3_noK44` and
  `completeExample_no_inducedF3`: sanity checks on the configuration.

The upper bounds require both `K₄,₄`-freeness and absence of induced `F₃`,
or alternatively absence of a weak `F₃`.  This does not prove the unrestricted
Erdős 714 conjecture.  The note's independent supersaturation estimate and
pencil-transition theorem are not asserted here.
-/

#print axioms Erdos714SplitFan.fan_iff_induced
#print axioms Erdos714SplitFan.sum_choose_commonDegree_le_general
#print axioms Erdos714SplitFan.sum_choose_commonDegree_le_eleven
#print axioms Erdos714SplitFan.edgeCount_eq_card_incidence
#print axioms Erdos714SplitFan.edge_polynomial
#print axioms Erdos714SplitFan.edge_polynomial_general
#print axioms Erdos714SplitFan.edge_polynomial_general_induced
#print axioms Erdos714SplitFan.edge_real_bound_general
#print axioms Erdos714SplitFan.edge_real_bound_general_induced
#print axioms Erdos714SplitFan.edge_real_bound
#print axioms Erdos714SplitFan.sharp_lower_bound
#print axioms Erdos714SplitFan.sharp_two_sided
