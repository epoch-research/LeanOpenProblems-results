import Submission.HTTrain713

/-! Reverse the template (including the internal two vertices of each 3-path) to
obtain the transposed mask without assuming any symmetry of the matrix itself. -/
namespace HTMaskLift713
open HTTrain713

def mirrorCore {b} : Core b → Core b
  | .l i => .r i | .r i => .l i
  | .p i j => .w j i | .w i j => .p j i

def mirror {b h} (x : Place b h) : Place b h := (mirrorCore x.1,x.2)

@[simp] theorem mirror_twice {b h} (x : Place b h) : mirror (mirror x) = x := by
  rcases x with ⟨c,t⟩; cases c <;> rfl

@[simp] theorem mirror_left {b h} (x : Place b h) : left (mirror x) = !left x := by
  rcases x with ⟨c,t⟩; cases c <;> cases t <;> rfl

private theorem mirrorCore_step {b} {c d : Core b} (hs : CoreStep c d) :
    CoreStep (mirrorCore d) (mirrorCore c) := by cases hs <;> constructor

theorem mirror_step {b h} {l r : Place b h} (hs : step l r) : step (mirror r) (mirror l) := by
  rcases hs with ⟨hl,hr,hc⟩ | ⟨he, hn⟩
  · exact Or.inl ⟨hr,hl,mirrorCore_step hc⟩
  · exact Or.inr ⟨congrArg mirrorCore he.symm, hn.symm⟩

def mirrorRow {b h} (x : Row b h) : Col b h := ⟨mirror x.1, by simp [x.2]⟩
def mirrorCol {b h} (x : Col b h) : Row b h := ⟨mirror x.1, by simp [x.2]⟩

private theorem mirror_inj {b h} : Function.Injective (@mirror b h) := by
  intro x y h
  simpa using congrArg mirror h

/-- A sorted copy of the reverse matrix at exactly the original b and h. -/
def transpose {b h : ℕ} {A B V : Type*} {S : A → B → Prop} {G : SimpleGraph V}
    (T : MaskCopy (b := b) (h := h) S G) : MaskCopy (b := b) (h := h) (fun y x => S x y) G where
  lo z := T.ro (mirrorRow z.1, z.2)
  ro z := T.lo (mirrorCol z.1, z.2)
  lo_inj := by
    intro p q he
    have eq := Prod.mk.inj (T.ro_inj he)
    exact Prod.ext (Subtype.ext (mirror_inj (congrArg Subtype.val eq.1))) eq.2
  ro_inj := by
    intro p q he
    have eq := Prod.mk.inj (T.lo_inj he)
    exact Prod.ext (Subtype.ext (mirror_inj (congrArg Subtype.val eq.1))) eq.2
  disjoint := fun p q => (T.disjoint _ _).symm
  adjacent := fun l r i j hs he => (T.adjacent (mirrorCol r) (mirrorRow l) j i (mirror_step hs) he).symm

end HTMaskLift713
