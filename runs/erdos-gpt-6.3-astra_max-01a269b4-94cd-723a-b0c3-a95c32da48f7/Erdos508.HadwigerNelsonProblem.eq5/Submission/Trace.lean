import Submission.Arc

/-! Palettes occurring on open arcs of a unit circle. -/
open Set Filter Topology
noncomputable section
namespace HN

def Binary (S : Cover) (x : ℂ) : Prop :=
  ∃ f : Set C → Bool, ∀ s t : ℝ, Patch S x s → Patch S x t →
    Disjoint (pal S (rim x s)) (pal S (rim x t)) →
    f (pal S (rim x s)) ≠ f (pal S (rim x t))

/-- If the same central colors recur arbitrarily close to x, arcs containing only
central colors cannot together see all the central colors at two distinct slopes. -/
def Clash (S : Cover) (x : ℂ) : Prop :=
  ∃ s t : ℝ, Patch S x s ∧ Patch S x (s+3) ∧ Patch S x t ∧ Patch S x (t+3) ∧
    (∀ u ∈ ({s,s+3,t,t+3} : Set ℝ), (pal S (rim x u)).ncard = 2 ∨
        ¬ pal S (rim x u) ⊆ pal S x) ∧
    ∀ i ∈ pal S x, ∃ u ∈ ({s,s+3,t,t+3} : Set ℝ),
      pal S (rim x u) ⊆ pal S x ∧ i ∈ pal S (rim x u)

end HN
