import Submission.Sat713
import Submission.Pack713

/-! Finite path profiles for compressing a near-critical host.  We leave the
relation of twins as a family of finsets, including the diagonal for sufficiently
large-degree vertices. -/
namespace Erdos713.Compress

open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (T : V → Finset V)

/-- Sum of the codegrees on a twin palette. -/
noncomputable def twinMass (x : V) : ℝ := ∑ y ∈ T x, (satCodeg G x y : ℝ)
/-- Second moment on the same palette. -/
noncomputable def twinSquare (x : V) : ℝ := ∑ y ∈ T x, (satCodeg G x y : ℝ) ^ 2
/-- Codegree outside the palette of the center `x` of a two-path. -/
def twinOff (x b c : V) : ℕ := ((G.neighborFinset b ∩ G.neighborFinset c) \ T x).card
/-- Number of paths with middle vertex `x`, distinct endpoints and more than `t`
common neighbors outside the palette. -/
noncomputable def twinLeak (t : ℝ) (x : V) : ℝ :=
  ∑ b ∈ G.neighborFinset x, ∑ c ∈ G.neighborFinset x,
    if b ≠ c ∧ t < (twinOff G T x b c : ℝ) then 1 else 0
/-- Twin-codegree contribution from degree outliers. -/
noncomputable def twinBad (d h : ℝ) (x : V) : ℝ :=
  ∑ y ∈ T x ∩ satDegreeOutliers G d h, (satCodeg G x y : ℝ)

/-- The local finite interface; its tolerances are chosen before the graph and all
cardinalities.  The scale relation and density lower bound are supplied separately. -/
structure TwinInputs (s d u : ℝ) : Prop where
  sym : ∀ x y, y ∈ T x ↔ x ∈ T y
  mem : ∀ x y, d / 2 ≤ (satCodeg G x y : ℝ) → y ∈ T x
  cap : ∀ x, twinMass G T x ≤ s * G.degree x + u^2 * s * d
  leak : (∑ x, twinLeak G T (u^2 * s) x) ≤ u^10 * s * (Fintype.card V : ℝ)^2
  tail : satTailMass G ((1 + u^10)*s) ≤ u^10 * s * (Fintype.card V : ℝ)^2

end Erdos713.Compress
