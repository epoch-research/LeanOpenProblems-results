import Submission.HNCat.TriangleTrace
namespace HNCat
open Set Filter
open scoped Topology Real

/-- A punctured inner or outer collar at an angle of the unit rim, with only the two spare digits. -/
def Side (o : ℂ) (outside : Bool) : Set ℂ :=
  if outside then {x | 1 < dist x o} else {x | dist x o < 1}

def BinaryCollar (M : OpenModel) (o : ℂ) (l m : Digit) (t : ℝ) : Prop :=
  ∃ (U : Set ℂ) (d : Bool), IsOpen U ∧ circleMap o 1 t ∈ U ∧
    ∀ x ∈ U ∩ Side o d, M.col x ∈ ({l,m} : Set Digit)

/-- A nondegenerate connected arm of one pair seam meeting o. -/
def PairArm (M : OpenModel) (o : ℂ) (i j : Digit) : Prop :=
  ∃ C : Set ℂ, IsPreconnected C ∧ o ∈ C ∧ C ⊆ supp M i ∩ supp M j ∧ C.Nontrivial

abbrev StrictCrossing (M : OpenModel) : Prop :=
  ∀ {i : Digit} {C : Set ℂ} {a b y : ℂ}, IsPreconnected C → C ⊆ supp M i → a ∈ C → b ∈ C →
    dist a y < 1 → 1 < dist b y → y ∉ supp M i

abbrev BinaryActivity (M : OpenModel) : Prop :=
  ∀ {W : Set ℂ} {i j : Digit} {p q : ℂ}, IsOpen W → (∀ x ∈ W, M.col x ∈ ({i,j}:Set Digit)) →
    p ∈ W → q ∈ W → dist p q = 1 → ∀ᶠ x in 𝓝 p, M.col x = M.col p

abbrev NoJump (M : OpenModel) {o : ℂ} {l m : Digit} (T : TriangleTrace M o l m) (t : ℝ) : Prop :=
  ¬ (t ∈ closure (T.B false) ∧ t ∈ closure (T.B true))
end HNCat
