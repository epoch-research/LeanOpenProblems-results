import FormalConjecturesUtil

/-! Finite statistics for the directed cleaning and stability estimates. -/

open Finset SimpleGraph
open scoped Classical
namespace Wire713
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The common-neighbor multiplicity (including the diagonal). -/
def codeg (u v : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset v).card

/-- The heavy partners of `y` incident to `x`, including `y` itself on an arc. -/
def partners (M : ℕ) (y x : V) : Finset V :=
  (G.neighborFinset x).filter fun w ↦ w = y ∨ M < codeg G y w

/-- Ordered wedges, repetitions permitted, whose two-walk completions are not all partners. -/
def failedWedges (M : ℕ) : ℕ :=
  ∑ y, ∑ x ∈ G.neighborFinset y, ((G.neighborFinset y).filter fun z ↦
    ¬(G.neighborFinset x ∩ G.neighborFinset z ⊆ partners G M y x)).card

/-- Wedges usable at quality `A`: a lower codegree and one-sided inclusion. -/
def GoodWedge (M : ℕ) (A : ℝ) (y x z : V) : Prop :=
  A ≤ (codeg G x z : ℝ) ∧ G.neighborFinset x ∩ G.neighborFinset z ⊆ partners G M y x

/-- Number of ordered wedges failing at least one quality condition. -/
def missedWedges (M : ℕ) (A : ℝ) : ℕ :=
  ∑ y, ∑ x ∈ G.neighborFinset y, ((G.neighborFinset y).filter fun z ↦ ¬ GoodWedge G M A y x z).card

lemma codeg_comm (u v : V) : codeg G u v = codeg G v u := by simp only [codeg, inter_comm]

lemma partners_subset (M : ℕ) (y x : V) : partners G M y x ⊆ G.neighborFinset x := filter_subset ..

lemma mem_partners {M : ℕ} {y x w : V} : w ∈ partners G M y x ↔ G.Adj x w ∧ (w = y ∨ M < codeg G y w) := by
  simp [partners]

end
end Wire713
