import Submission.HNCat.Base

namespace HNCat
open Set Filter Topology

/-- A straight one-sided infinitesimal arm from o in direction d, contained in one closed support. -/
def Arm (M : OpenModel) (o : ℂ) (i : Digit) (d : ℂ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, o + (r:ℂ)*d ∈ supp M i

/-- Normalized angular units: one is sixty degrees, three is a projective half-turn. -/
noncomputable def turn (x : ℝ) := x*(Real.pi/3)

end HNCat
