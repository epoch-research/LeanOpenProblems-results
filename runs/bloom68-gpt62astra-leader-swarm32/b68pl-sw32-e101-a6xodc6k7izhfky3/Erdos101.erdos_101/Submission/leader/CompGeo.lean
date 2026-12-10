import Submission.GraphSplit21

/-! # A four-slot component adapter for the two-packet sign split

`Erdos101.CompGeo.component_split` works directly with a finite set of chosen edges,
slot labels, and coordinates on those labels. Vertices are *tagged supported labels*:
using the same label (or coordinates) in different slots does not identify the vertices.
The colors are finite indices of actual connected components. No finiteness hypothesis
on the ambient edge or label type is needed.
-/

namespace Erdos101.CompGeo

/-- Packet `k`, endpoint `j`, in the order red-left, red-right, blue-left, blue-right. -/
def slot : Bool → Bool → Fin 4
  | false, false => 0
  | false, true  => 1
  | true,  false => 2
  | true,  true  => 3

variable {A E C : Type*}

/-- The supported labels of color `I` in the individual slot `i`. -/
def cell [DecidableEq C] (S : Fin 4 → Finset A) (c : Fin 4 → A → C) (i : Fin 4) (I : C) :
    Finset A := (S i).filter fun a => c i a = I

/-- All conclusions use the *same* color map. In `extremes`, `k` is the side
with the two distinct colors; the strict inequalities are on the ordered slots of `!k`.
A hit is witnessed in *each* of the two slots. -/
structure Split [DecidableEq C] (S : Fin 4 → Finset A) (T : Finset E) (v : E → Fin 4 → A)
    (N K : ℕ) (c : Fin 4 → A → C) : Prop where
  same : ∀ e ∈ T, ∀ k, c (slot k false) (v e (slot k false)) = c (slot k true) (v e (slot k true))
  covers : ∀ i a, (cell S c i (c i a)).Nonempty
  large : ∀ k j I, (cell S c (slot k j) I).Nonempty → ∀ j', N ≤ K * (cell S c (slot k j') I).card
  extremes : ∃ (k : Bool) (I Jp Jn : C) (score : Fin 4 → A → ℝ),
    (∀ j, (cell S c (slot (!k) j) I).Nonempty) ∧
    (∀ j, (cell S c (slot k j) Jp).Nonempty) ∧
    (∀ j, (cell S c (slot k j) Jn).Nonempty) ∧ Jp ≠ Jn ∧
    ∀ e ∈ T, c (slot (!k) false) (v e (slot (!k) false)) = I →
      (c (slot k false) (v e (slot k false)) = Jp →
        score (slot (!k) false) (v e (slot (!k) false)) < score (slot (!k) true) (v e (slot (!k) true))) ∧
      (c (slot k false) (v e (slot k false)) = Jn →
        score (slot (!k) true) (v e (slot (!k) true)) < score (slot (!k) false) (v e (slot (!k) false)))









private abbrev Site (S : Fin 4 → Finset A) := (i : Fin 4) × ↥(S i)

































end Erdos101.CompGeo






