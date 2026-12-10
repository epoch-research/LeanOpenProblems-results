import Submission.FiniteHue8
import Submission.RollWorld9

/-! # Filling the local field supply for the rolling schedule -/

namespace Erdos66.Roll
open Filter

/-- The finite prime-field construction supplies every round of the schedule, at the
absolute palette exponent four. No restriction on the length of subsequent rounds is needed. -/
theorem hueSupply9_four : hueSupply9 4 := by
  intro j
  filter_upwards [PrimeHue.eventually_hueOK_signed (k:=2^(j+1)) (m:=2^(j+j/2+2))
    (by positivity) (by positivity)] with p h hp _
  exact h hp

/-- Any admissible single stage demand is realized with the genuine signed, colored local factors. -/
theorem exists_world2 (pmin : ℕ → ℕ) (P : Test) (hP : P.admissible) :
    ∃ w : World9 4 pmin, w.sat P := exists_schedule9 4 pmin hueSupply9_four P hP

end Erdos66.Roll
