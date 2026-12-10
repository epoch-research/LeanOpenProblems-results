import Submission.D713DeckDefs

/-! Rectangles indexed by intermediate names and the desired short template. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type} {t : ℕ}
structure Beds (V : Type) (t : ℕ) where
  mid : Finset V
  X : V → Finset V
  Y : V → Finset V
  many : t^252 ≤ mid.card
  xlo : ∀ a ∈ mid, t^124 ≤ (X a).card
  ylo : ∀ a ∈ mid, t^125 ≤ (Y a).card
  xcap : ∀ a, (X a).card ≤ t^129
  ycap : ∀ a, (Y a).card ≤ t^129

def Beds.M (R : Beds V t) (x y : V) := R.mid.filter fun a ↦ x ∈ R.X a ∧ y ∈ R.Y a

structure Template (R : Beds V t) (T : V → Finset V) where
  x : Fin 7 ↪ V
  y : Fin 8 ↪ V
  a : (Fin 7 × Fin 8) ↪ V
  hit : ∀ i j, a (i,j) ∈ R.M (x i) (y j)
  sep : ∀ j k, j ≠ k → Disjoint (T (y j)) (T (y k))
end
end D713.Pack.Light
