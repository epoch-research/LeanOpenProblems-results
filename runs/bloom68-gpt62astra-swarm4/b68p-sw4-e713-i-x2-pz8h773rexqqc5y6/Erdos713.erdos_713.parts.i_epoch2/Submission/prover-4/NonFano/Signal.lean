import Submission.NonFano.GroupWireBase

/-! # The three finite signals for the compiled forbidden graph

Each alias group uses the red branch and blue branches numbered 0 and 1. The
other blue branches, and the red branch of a line group, may be ignored in
restricting a uniform sample to the actual graph. -/

namespace NonFano.StarTest

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev joint (x y : V) := G.neighborFinset x ∩ G.neighborFinset y

/-- After the star center is used, the two internal alias demands can be fulfilled. -/
def Ready (s : Star 4 V) : Prop :=
  ∃ (f : Fin 5 ↪ V) (g : Fin 4 ↪ V),
    (∀ i j, f i ≠ g j) ∧
    (∀ i, f i ∈ (joint G s.red (s.blue 0)).erase s.center) ∧
    (∀ j, g j ∈ (joint G s.red (s.blue 1)).erase s.center)

/-- Only different groups are queried here. -/
def CrossRich (a : Sample 23 4 V) : Prop :=
  ∀ i j, i ≠ j → ∀ u, 9 ≤ ThickUI.codeg G (a i).red ((a j).blue u)

/-- In any graph free of the compiler graph, a separated sample cannot meet
all coarse cross demands and be ready at every alias. The quantified `Ready`
is deliberately also required at dummy aliases (the seven line groups). -/
def NoReadySample : Prop :=
  ∀ a : Sample 23 4 V, Separated G a → CrossRich G a → (∀ i, Ready G (a i)) → False

/-- The fixed-cutoff test, used independently in proving the excess bound. -/
def NoRichSample : Prop := ∀ a : Sample 23 4 V, Separated G a → Rich G a 10 → False

/-- Sum over ordered distinct pairs of the (natural number) excess above k. -/
def excess (k : ℕ) : ℕ := ∑ p : V × V,
  if p.1 ≠ p.2 then ThickUI.codeg G p.1 p.2 - k else 0

/-- L¹ codegree deviation off the diagonal. -/
noncomputable def dev (k : ℕ) : ℝ := ∑ p : V × V,
  if p.1 ≠ p.2 then |(ThickUI.codeg G p.1 p.2 : ℝ) - k| else 0

end NonFano.StarTest
