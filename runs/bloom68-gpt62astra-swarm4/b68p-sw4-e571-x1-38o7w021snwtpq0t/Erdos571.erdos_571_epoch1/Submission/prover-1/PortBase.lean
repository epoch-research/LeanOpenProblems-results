import Submission.Obstructions

/-! # Oriented placements of rooted pieces, and branch-join data -/

namespace Erdos571.Port
open SimpleGraph Finset Function Erdos571.Obstructions

variable {X V : Type*}

/-- Labels of a piece live in a common finite model; `roots` is consulted only on `verts`. -/
abbrev Part := Piece

abbrev Shape (P : Part X) (T : SimpleGraph X) := T.induce (P.verts : Set X)

/-- A placement obeying prescribed vertex shores. -/
abbrev Placement (T : SimpleGraph X) (P : Part X) (G : SimpleGraph V)
    (s : X → Bool) (c : V → Bool) := { f : Copy (Shape P T) G // ∀ x, c (f x) = s x }

/-- A copy of a disjoint rooted power in the prescribed orientation. -/
structure Bundle (T : SimpleGraph X) (P : Part X) (G : SimpleGraph V)
    (s : X → Bool) (c : V → Bool) (t : ℕ) where
  lay : Fin t → Placement T P G s c
  ker : ∀ i j (x y : P.verts), (lay i).val x = (lay j).val y ↔ x = y ∧ (i = j ∨ x.val ∈ P.roots)

/-- The entire tuple of pins in `f` admits a bundle at these host vertices. -/
def Ample {T : SimpleGraph X} {P : Part X} {G : SimpleGraph V} {s : X → Bool} {c : V → Bool}
    (A : ℕ) (f : Placement T P G s c) : Prop := ∃ b : Bundle T P G s c A,
      ∀ i (x : P.verts), x.val ∈ P.roots → (b.lay i).val x = f.val x

/-- Restriction along inclusion of labels, ignoring any difference of roots. -/
def cut {T : SimpleGraph X} {P Q : Part X} {G : SimpleGraph V} {s : X → Bool} {c : V → Bool}
    (h : Q.verts ⊆ P.verts) (f : Placement T P G s c) : Placement T Q G s c :=
  ⟨⟨⟨fun x ↦ f.val ⟨x.val,h x.prop⟩, fun {a b} hab ↦ f.val.toHom.map_adj (v := ⟨a.val,h a.prop⟩) (w := ⟨b.val,h b.prop⟩) hab⟩,
    fun {_ _} e ↦ Subtype.ext (congrArg (fun x : P.verts ↦ (x : X)) (f.val.injective e))⟩, fun x ↦ f.prop ⟨x.val,h x.prop⟩⟩

/-- Generic finite bookkeeping for cutting a piece B along its free core K and reattaching arms.
A port in K is an additional pin, but is a repeated private vertex in its corresponding arm.
The stem is its private neighbor in K, temporarily rebound as the arm's true anchor. -/
structure Join (T : SimpleGraph X) (s : X → Bool) (B K : Part X) (a : ℕ) where
  arm : Fin a → Part X
  port : Fin a ↪ X
  stem : Fin a ↪ X
  anchor : Fin a → X
  k_sub : K.verts ⊆ B.verts
  a_sub : ∀ i, (arm i).verts ⊆ B.verts
  cover : ∀ x ∈ B.verts, x ∈ K.verts ∨ ∃ i, x ∈ (arm i).verts
  edge_cover : ∀ x ∈ B.verts, ∀ y ∈ B.verts, T.Adj x y →
    (x ∈ K.verts ∧ y ∈ K.verts) ∨ ∃ i, x ∈ (arm i).verts ∧ y ∈ (arm i).verts
  meet : ∀ i x, (x ∈ K.verts ∧ x ∈ (arm i).verts) ↔ x = port i
  arm_disj : Pairwise (fun i j ↦ Disjoint (arm i).verts (arm j).verts)
  k_root : ∀ x ∈ K.verts, x ∈ K.roots ↔ x ∈ B.roots ∨ ∃ i, port i = x
  a_root : ∀ i x, x ∈ (arm i).verts → (x ∈ (arm i).roots ↔ x ∈ B.roots)
  port_free : ∀ i, port i ∉ B.roots
  stem_mem : ∀ i, stem i ∈ K.verts
  stem_unpinned : ∀ i, stem i ∉ K.roots
  stem_edge : ∀ i, T.Adj (stem i) (port i)
  anchor_mem : ∀ i, anchor i ∈ (arm i).verts
  anchor_root : ∀ i, anchor i ∈ (arm i).roots
  anchor_edge : ∀ i, T.Adj (anchor i) (port i)
  anchor_shore : ∀ i, s (anchor i) = s (stem i)

end Erdos571.Port
