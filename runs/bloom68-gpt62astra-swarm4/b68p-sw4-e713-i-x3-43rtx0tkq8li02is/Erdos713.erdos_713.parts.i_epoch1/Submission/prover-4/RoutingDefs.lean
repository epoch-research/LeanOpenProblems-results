import Submission.FanDefs

/-! Interfaces for routing a fan graph from large local sets. -/
namespace Erdos713.Routing
open Erdos713.Fan Finset SimpleGraph
set_option backward.isDefEq.respectTransparency false

abbrev Side (M : ℕ) := Option (Fin M)
abbrev Edge (M : ℕ) := {e : Side M × Side M // e.1 ≠ none ∨ e.2 ≠ none}
abbrev Piece (M m : ℕ) := Side M ⊕ (Side M ⊕ (Edge M × Fin m))

def ltg {M m} (i : Side M) : Piece M m := .inl i
def rtg {M m} (j : Side M) : Piece M m := .inr (.inl j)
def wtg {M m} (e : Edge M) (j : Fin m) : Piece M m := .inr (.inr (e,j))

/-- Two rooted stars extended to a clean complete bipartite grid of common-neighbor witnesses. -/
structure Patch {W : Type*} (H : SimpleGraph W) (M m : ℕ) (x p b : W) (Z : Finset W) where
  f : Piece M m ↪ W
  left0 : f (ltg none) = p
  right0 : f (rtg none) = b
  leftAdj : ∀ i, H.Adj x (f (ltg i))
  rightAdj : ∀ j, H.Adj x (f (rtg j))
  firstAdj : ∀ e k, H.Adj (f (ltg e.1.1)) (f (wtg e k))
  secondAdj : ∀ e k, H.Adj (f (rtg e.1.2)) (f (wtg e k))
  clean : ∀ i, i ≠ ltg none → i ≠ rtg none → f i ∉ Z

abbrev Bank {W : Type*} (H : SimpleGraph W) (M m K : ℕ) (x p b : W) : Prop :=
  ∀ Z : Finset W, Z.card ≤ K → Nonempty (Patch H M m x p b Z)

/-- Labels for a rectangle with one pivot in all column pools. Anchors of plain columns
are kept for uniformity, even though the final copy doesn't use them. -/
inductive Spot (A B : Type*)
  | crow (a : A) | ccol (b : B) | arow (a : A) | acol (b : B)
  | port (a : A) (b : B) | pivot
  deriving DecidableEq, Fintype

structure Layout {W : Type*} (A B : Type*) (X : Finset W) (p : W → W) (U : W → Finset W) where
  f : Spot A B ↪ W
  row_mem : ∀ i, f (.crow i) ∈ X
  col_mem : ∀ j, f (.ccol j) ∈ X
  row_anc : ∀ i, f (.arow i) = p (f (.crow i))
  col_anc : ∀ j, f (.acol j) = p (f (.ccol j))
  left_mem : ∀ i j, f (.port i j) ∈ U (f (.crow i))
  right_mem : ∀ i j, f (.port i j) ∈ U (f (.ccol j))
  piv_mem : ∀ j, f .pivot ∈ U (f (.ccol j))

noncomputable def Nbh {W : Type*} [Fintype W] (H : SimpleGraph W) (x : W) : Finset W := by
  classical exact H.neighborFinset x

@[simp] theorem mem_Nbh {W : Type*} [Fintype W] {H : SimpleGraph W} {x y : W} : y ∈ Nbh H x ↔ H.Adj x y := by
  classical exact H.mem_neighborFinset x y

/-- Grid with `M` free slots on each side. -/
def width (r : ℕ) := 3*r+4
/-- Generous fixed avoid budget for choosing private grids successively. -/
noncomputable def budget (r : ℕ) := Fintype.card (Spot Row (Col ⊕ Line)) +
  (Fintype.card OddSlot + Fintype.card (EvenSlot r) + 1) * Fintype.card (Piece (width r) (m r))

noncomputable def leaky {W : Type*} [Fintype W] (H : SimpleGraph W) (T : W → Finset W) (m : ℕ) (x : W) : Finset (W × W) := by
  classical exact ((Nbh H x) ×ˢ (Nbh H x)).filter (fun (a,b) ↦ a ≠ b ∧ m ≤ ((Nbh H a ∩ Nbh H b) \ T x).card)

end Erdos713.Routing
