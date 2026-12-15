import Submission.Pattern

/-! Padding the simultaneous sections between the joints. -/

namespace EP713
noncomputable section
open Finset
open scoped Classical
variable {V : Type}

/-- A list of vertices at one end of a section. -/
def bank (u : Occ → V) : Finset V := Finset.univ.image u

/-- The new points, centers and transversals inside a tile. -/
def Tile.core (a : Tile V) (k : ℕ) : Finset V :=
  (range k).image a.c ∪ ((range k).biUnion fun i => bank (a.t i)) ∪
    (Ioo 0 k).biUnion fun i => bank (a.p i)

@[simp] lemma Tile.mem_core {a : Tile V} {k : ℕ} {v : V} : v ∈ a.core k ↔ a.Inner k v := by
  simp only [core, bank, Inner, mem_union, mem_image, mem_range, mem_biUnion, mem_univ,
    true_and, mem_Ioo, or_assoc, and_assoc, ← exists_and_left]

/-- Orient the endpoints of a tile by a bit, which is false at its start. -/
def Tile.side (a : Tile V) (k : ℕ) (b : Bool) := if b then a.p k else a.p 0

/-- A simultaneous section able to avoid any bounded list of forbidden interior vertices. -/
def Robust (G : SimpleGraph V) (L M : V) (k B : ℕ) (u v : Occ → V) : Prop :=
  ∀ F : Finset V, F.card ≤ B →
    ∃ a : Tile V, a.Valid G L M k ∧ a.p 0 = u ∧ a.p k = v ∧ Disjoint (a.core k) F

/-- Tags of a directed arc are the four source coordinates and all interior vertices. -/
def Tile.tags (a : Tile V) (k : ℕ) (b : Bool) := bank (a.side k b) ∪ a.core k

end
end EP713
