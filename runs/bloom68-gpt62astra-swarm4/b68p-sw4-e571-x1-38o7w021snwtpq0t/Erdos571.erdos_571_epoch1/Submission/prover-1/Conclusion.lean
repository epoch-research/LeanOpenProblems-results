import Submission.SequenceReduction
import Submission.NoActiveCase
import Submission.WideLayout
import Submission.RegularForcing
import Submission.OddForcing

/-!
# The matching upper bound

Apply the path dichotomy to the same anchored caterpillar power used in the
lower bound. For wide links and for narrow odd links with even active length,
the respective embedding lemmas give a copy directly. The remaining two parity
cases construct the spine by iterating their one-row transitions.
-/

namespace Erdos571
open SimpleGraph SequenceReduction

private theorem inactiveForce : InactiveCase := by
  apply InactiveCase.of_eventual_dense
  intro n e hne m hm t ht S hb _hd hg _hn hD hpos hI Q hQ
  exact (no_active_dense hne hm ht S hb hpos hD (fun j hj hk L =>
    hI j (Finset.mem_Icc.mpr ⟨hj, hk⟩) L) hg Q hQ).mono (fun i hi => hi (S.G i) le_rfl)

private theorem activeForce : ActiveCase := by
  intro n e hne m hm t ht S hb hd hg hn hD j hj least
  by_cases special : m+1 < 2*j ∧ Odd (m+1) ∧ Even j
  · exact OddAcquire.contains hne ht S hb hd hn hD least (Finset.mem_Icc.mp hj).1
      (Finset.mem_Icc.mp hj).2 special.1 special.2.1 special.2.2
  apply contains_of_path_forces (j := j) hne hd hn hD
  · exact Pattern.ratCaterpillar_wideCase n e hne m hm t ht S hb hd hg hn hD j hj least
  · intro narrow evenK F
    exact OnLeast.on_refs (show EvenStepCase from SP.evenStepCase)
      n e hne m hm t ht S hb hd hg hn hD j hj least F narrow evenK
  · intro narrow oddK oddJ F
    exact OnLeast.on_refs (show SwitchCase from SP.switchCase)
      n e hne m hm t ht S hb hd hg hn hD j hj least F narrow oddK oddJ
  · intro narrow oddK evenJ
    exact (special ⟨narrow, oddK, evenJ⟩).elim

/-- Every positive power of the anchored target has the required extremal upper bound. -/
theorem anchoredUpper : AnchoredUpper := anchoredUpper_of_inactive_active inactiveForce activeForce

end Erdos571
