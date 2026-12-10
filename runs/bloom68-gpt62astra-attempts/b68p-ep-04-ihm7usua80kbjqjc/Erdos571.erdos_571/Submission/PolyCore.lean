import Submission.Core

/-! # Polynomial tables for the lower construction

A vertex on either side of a host has `|B|` field coordinates. An edge
requires simultaneous zeros of `|A|` polynomials. The individual-variable
degree bound is the number of edges whose evaluations will be prescribed.
-/

namespace E571.Poly

open Fintype Finset

abbrev Mon (X Z : Type) [Fintype Z] := X → Fin (card Z + 1)
abbrev CF (A X Z : Type) [Fintype Z] := A × Mon X Z

def value {X Z L : Type} [Fintype X] [Fintype Z] [CommSemiring L] (m : Mon X Z) (x : X → L) : L :=
  ∏ i, x i ^ (m i).val

open scoped Classical in
noncomputable def test {A X Z L : Type} [Fintype X] [Fintype Z] [CommSemiring L]
    (c : CF A X Z → L) (a : A) (x : X → L) : L := ∑ m, c (a, m) * value m x

/-- The bipartite graph of a two-place relation. -/
def ofRel {U W : Type} (D : U → W → Prop) : SimpleGraph (U ⊕ W) where
  Adj x y := match x, y with
    | .inl u, .inr w | .inr w, .inl u => D u w
    | _, _ => False
  symm := ⟨by rintro (u|w) (v|z) h <;> exact h⟩
  loopless := ⟨by rintro (u|w) h <;> exact h⟩

noncomputable def host {A B Z L : Type} [Fintype B] [Fintype Z] [Field L]
    (c : CF A (B ⊕ B) Z → L) : SimpleGraph ((B → L) ⊕ (B → L)) :=
  ofRel (fun u v => ∀ a, test c a (Sum.elim u v) = 0)

end E571.Poly
