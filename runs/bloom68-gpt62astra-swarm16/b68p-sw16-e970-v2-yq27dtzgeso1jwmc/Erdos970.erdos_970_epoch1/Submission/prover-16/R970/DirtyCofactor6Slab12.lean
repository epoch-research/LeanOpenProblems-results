import Submission.R970.DirtyCofactor6
import Submission.R970.DirtyCofactor6Inputs12
import Submission.R970.SlabDefs12

/-! # Direct cofactor bound on p12's original dyadic family
This is a consumer of the family, not an additional hypothesis on its tags.
-/
namespace Erdos970.DirtyCofactor6
open MarkedBox12 Filter

theorem eventually_slab44 (s : ℕ) : ∀ᶠ H : ℕ in atTop,
    ∀ {Cg Q : ℝ} {B : Config}, Slab12.Dims B s H Cg Q →
    ∀ {S : Finset (List ℕ)} {w W : ℝ}, B.Certified S w W →
    ∀ T ∈ B.tags S, ∀ P ∈ B.terms T, ∀ u ∈ grid B.η T.axes,
      (P:ℝ) * (u.prod:ℝ) ≤ (H:ℝ)^(44/100 : ℝ) := by
  filter_upwards [eventually_inputs07_nat s] with H useInputs
  intro Cg Q B dim S w W c T hT P hP u hu
  apply useInputs B.hi dim.upper.le P u
  simpa only [MarkedInputs, dim.size, dim.level] using c.cofactorInputs6 hT hP hu

end Erdos970.DirtyCofactor6
