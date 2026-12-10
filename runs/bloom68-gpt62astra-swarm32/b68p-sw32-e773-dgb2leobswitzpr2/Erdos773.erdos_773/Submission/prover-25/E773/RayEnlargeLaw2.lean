import Submission.E773.ZoomIteration2
import Submission.E773.RayZoom20

/-! # From prescribed rays to a cloud on the original piece

The ray and list hypotheses of the one-scale theorem are precisely the two
finite witness predicates in `EnlargeLaw`.
-/

namespace E773.Zoom2

/-- Discharge the one-scale enlargement with the actual affine-ray theorem. -/
theorem enlargeLaw : EnlargeLaw := @E773.Ray.enlarge_ray

/-- Prescribed rays on the two-by-two layer give a full-length cloud on `Z.pts`. -/
theorem full_cloud_of_prescribed {P l p B : ℕ} (Z : Piece (bigN l) p)
    (hp : 2 ≤ p) (hpB : p ≤ B) (hroom : B^zoomExponent ≤ l) (hNP : bigN l ≤ P)
    (hrays : PrescribedRays P l B (Z.layer 2 2)) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ B^zoomExponent ∧ ∃ α b : T,
      cloud P (bigN l) (B^zoomExponent) m α b Z.pts :=
  full_cloud_of_enlarge enlargeLaw Z hp hpB hroom hNP hrays

end E773.Zoom2
