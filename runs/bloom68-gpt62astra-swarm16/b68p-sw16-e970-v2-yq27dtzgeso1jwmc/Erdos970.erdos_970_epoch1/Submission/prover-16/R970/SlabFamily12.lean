import Submission.R970.SlabScale12
import Submission.R970.SlabSeed12
import Submission.R970.SlabTerminal12

/-! # The unconditional phase-blind family on the original dyads

The seed and the macro-to-certified estimate are unconditional theorems, not
hypotheses on a `Config`. No residue labels or site estimates occur here.
-/
namespace Slab12

/-- Choose the proof fields of the marked configuration at the call site. -/
theorem familySupplyFor : FamilySupplyFor :=
  familySupplyFor_of_seed_steer seeded_mass certified_mass

/-- On each real dyad the family comes with its literal configuration. -/
theorem familySupply : FamilySupply := familySupplyFor.toFamilySupply

end Slab12
