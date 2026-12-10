import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairCoreParameters

/-!
# Verified reusable Boolean group repair

Public entry point for the proof development. The principal results are
`LatinRepairCore.group_repair`, `LatinRepairCore.boolean_group_repair`, and the
explicit constructions `LatinRepairCore.RepairInput.model` and
`LatinRepairCore.RepairInput.booleanModel`.

The independent exact-group theorem is
`LatinRepairCore.all_square_eq_one_of_card` (strict three-quarters threshold),
followed by `LatinRepairCore.card_power_two_of_squares`.

No original Erdős conjecture is asserted here. The conversion from an arbitrary
partial Latin square to `RepairInput` is deliberately outside this development.
-/
