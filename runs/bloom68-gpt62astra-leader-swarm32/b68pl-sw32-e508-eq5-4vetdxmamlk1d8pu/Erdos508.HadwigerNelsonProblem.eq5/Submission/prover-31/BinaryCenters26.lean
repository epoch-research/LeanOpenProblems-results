import Submission.ShellTrans4
import Submission.ShellMarks26
import Submission.FixedI15

/-! Finiteness of binary-shell centers on bounded subsets. -/
namespace HN
open Set

private theorem arcBlock_of_open {U : Set ℂ} (hU : IsOpen U)
    (hu : ∀ {x y : ℂ}, x∈U → y∈U → ‖x-y‖≠1) : CirclePair.ArcBlock U := by
  apply CirclePair.arcBlock_of_sweep
  intro p a v he ht ha hb
  exact Erdos508.ShellTrans.no_transverse_same hU (fun hx hy => by simpa only [dist_eq_norm] using hu hx hy)
    he ht ha hb

/-- The set of centers for which two fixed closed hue supports cover the entire unit circle
has finite intersection with every bounded patch. -/
theorem finite_binary_centers {U V K : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hu : ∀ {x y : ℂ}, x∈U → y∈U → ‖x-y‖≠1) (hv : ∀ {x y : ℂ}, x∈V → y∈V → ‖x-y‖≠1)
    (hK : Bornology.IsBounded K) :
    (K ∩ {p : ℂ | ∀ θ : ℝ, p+(Circle.exp θ : ℂ) ∈ closure U ∪ closure V}).Finite :=
  CirclePair.centers_finite (@fixed15_three) (arcBlock_of_open hU hu) (arcBlock_of_open hV hv) hK

end HN
