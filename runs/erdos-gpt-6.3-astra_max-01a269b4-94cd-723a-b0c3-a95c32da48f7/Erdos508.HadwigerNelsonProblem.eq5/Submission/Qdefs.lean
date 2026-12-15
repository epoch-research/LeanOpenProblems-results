import Submission.Wire

/-! The local alternatives at an angle in the case of four interfaces. -/

open Set Filter Topology
noncomputable section
namespace HN

/-- Locally, each side of a unit circle uses only two specified colors,
one of which is common to the two sides. -/
def Split (S : Cover) (x : ℂ) (t : ℝ) (e a c : C) : Prop :=
  ∃ b : Bool, ∀ᶠ z in 𝓝 (rim x t),
    (Side b z x → pal S z ⊆ {e,a}) ∧ (Side (!b) z x → pal S z ⊆ {e,c})

/-- An open interval on one side of `t` on the rim carries color `e`,
and the other carries both `a` and `c`. -/
def Swap (S : Cover) (x : ℂ) (t : ℝ) (e a c : C) : Prop :=
  ((∀ᶠ u in 𝓝[<] t, e ∈ pal S (rim x u)) ∧
    (∀ᶠ u in 𝓝[>] t, a ∈ pal S (rim x u) ∧ c ∈ pal S (rim x u))) ∨
  ((∀ᶠ u in 𝓝[>] t, e ∈ pal S (rim x u)) ∧
    (∀ᶠ u in 𝓝[<] t, a ∈ pal S (rim x u) ∧ c ∈ pal S (rim x u)))

end HN
