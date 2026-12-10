import Submission.SplitApexUpperRegular
import Submission.SplitApexUpperSingleton

/-!
# Sharp OPEN-PATH envelope upper transfer

The exact frozen `EnvelopeUpperTransfer`, conditional ONLY on the explicit
`EnvelopeBadPathLibrary` parameter. No library inhabitant is imported or used.
The case `n=0` is included in the same clean three-path/link argument. The
connected edgeless parent is handled separately by its literal one-arm graph.
-/
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex

/-- Complete sharp conversion from the frozen bad-admissible-path library to
the frozen ordinary connected-parent upper contract. All host-dependent
objects are chosen after the constants; there is no other unproved premise. -/
theorem envelope_upper_transfer (library : EnvelopeBadPathLibrary) : EnvelopeUpperTransfer := by
  intro V _ B σ hB β hβ0 hβ1 n hupper
  by_cases hedge : ∃ x y, B.Adj x y
  · obtain ⟨c,hc,hbound⟩ := Open.all_orders_of_upper B hβ0 hupper
    have h0 : (0:ℝ) ≤ β := by exact_mod_cast hβ0
    have h1 : (β:ℝ) < 1 := by exact_mod_cast hβ1
    have h := Open.envelope_upper_of_all_orders library B σ hB hedge n hc.le h0 h1 hbound
    simpa only [Upper,Rational.step,Rat.cast_div,Rat.cast_one,Rat.cast_sub,
      Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,Open.gamma] using h
  · let : Subsingleton V := Open.connected_edgeless_subsingleton hB hedge
    exact Open.singleton_upper σ n (Rational.step n β)

end Erdos571.SplitApex
