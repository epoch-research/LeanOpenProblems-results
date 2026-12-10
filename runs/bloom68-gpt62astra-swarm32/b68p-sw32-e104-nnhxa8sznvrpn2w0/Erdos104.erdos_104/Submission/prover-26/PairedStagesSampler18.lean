import Submission.PairedStages104
import Submission.MarkedSampleAssist25

/-! # A single three-role sample of the true sites of paired stages -/

namespace Erdos104.PairedStages

open Filter MarkedSampler PairCapsAssist25

/-- On the original `n²` scale, sample both split endpoints and the whole hub pair
simultaneously. The three linear-disjointness conclusions concern the same true sample. -/
theorem Stages.sampleMarks (X : Stages) :
    ∃ T : SquareSample (hyperfilter ℕ) X.n (fun i => (X.m i).sites) (.of_forall X.positive),
      (∀ᶠ j : ℕ × P in T.val, j.2 ∈ (X.m j.1).sites) ∧
      DisjointRoles T (fun i q => split ((X.m i).a q)) (fun i q => split ((X.m i).b q)) ∧
      DisjointRoles T (fun i q => split ((X.m i).a q)) (fun i q => hub (X.m i).twin ((X.m i).c q)) ∧
      DisjointRoles T (fun i q => split ((X.m i).b q)) (fun i q => hub (X.m i).twin ((X.m i).c q)) :=
  PairCapsAssist25.sampleMarks (U := hyperfilter ℕ) X.m (fun i => (X.m i).sites) X.n
    (.of_forall X.positive) ⟨X.k, .of_forall X.mass⟩ (.of_forall fun _ => Finset.Subset.rfl)
    (.of_forall X.budget) (.of_forall X.proper) (fun _ => split) (fun _ => split)
    (fun i => hub (X.m i).twin)

end Erdos104.PairedStages
