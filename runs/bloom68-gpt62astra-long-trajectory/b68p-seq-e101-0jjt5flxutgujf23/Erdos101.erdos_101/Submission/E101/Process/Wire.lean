import Submission.E101.Process.WireMoment

/-! # Measurable enumeration and transport of wire names

Core entry point (namespace `E101.Process`, no dependency on `Valid`).

* `repEnum x : ℕ → Unit ⊕ Flag` emits exactly the first live flag of each
  used name, skipping the other ranks. `measurable_repEnum`,
  `NameLaw.existsUnique_repEnum`, `NameLaw.same_iff_repOf_eq` give the
  measurable enumeration, its specification, and a measurable index lookup.
* `h.shiftRepEquiv g : Rep (Code.shift g x) ≃ Rep x` moves from the new lab
  to the old one; `shiftRepEquiv_same`, `shiftRepEquiv_vel`, `shiftRepEquiv_off`
  describe the match. Translation of the flag *alone* need not be canonical.
* `wireSum_shift`, `wireStrip_shift` transport arbitrary nonnegative marks
  by matching on those representatives. `measurable_wireSum` and
  `measurable_wireStrip` take a measurable code map from any sample space
  and coordinatewise measurable marks on that space.
* `wireSum_eq_tsum_unitStrip`, `wireStrip_Ico_eq_sum_unitStrip`, and
  `wireStrip_Ico_eq_sum_vertical` give the infinite, finite, and rerooted
  versions of the `[k,k+1)` partition. `stripCount_eq_iSup_distinct`
  connects the open symmetric strip to the finite distinct-name budget.
* `lintegral_stripCount_eq`, `ae_locallyFinite_reps`, and `wireStrip_firstMoment`
  turn that budget into local finiteness and honest integrable observations.

Import `E101.Process.WireSource` separately for `Valid.nameLaw`, exact finite
source counts, and the `IsRootLawLimit` first-moment bound.

With `Code` and `EncodeWitness` compiled, from `kernel/`:
```
./build.sh E101/Process/Wire{Rep,Shift,Sum,Strip,Count,Moment} E101/Process/Wire
# Optional clients/audit also use the compiled Valid and OrbitLimit modules.
./build.sh E101/Process/Wire{Source,Audit}
```
-/
