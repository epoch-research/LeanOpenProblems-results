import Mathlib

namespace HNTop

/-- Rescaled coordinates on a closed square. -/
abbrev Square := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1

/-- The parity of a (0,1) transition. -/
def weight (a b : Fin 3) : ZMod 2 :=
  if a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 then 1 else 0

/-- Bottom side excludes label 2, left excludes 1, right excludes 0, top has label 2. -/
structure SideOK (x : Square) (i : Fin 3) : Prop where
  bottom : x.2.val = 0 → i ≠ 2
  left : x.1.val = 0 → i ≠ 1
  right : x.1.val = 1 → i ≠ 0
  top : x.2.val = 1 → i = 2

def OnBoundary (x : Square) : Prop := x.1.val = 0 ∨ x.1.val = 1 ∨ x.2.val = 0 ∨ x.2.val = 1

variable {I : Type*}

def HasTriple (F : I → Set Square) (x : Square) : Prop :=
  ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ x ∈ F a ∧ x ∈ F b ∧ x ∈ F c

def IsClean (F : I → Set Square) (a b : I) (x : Square) : Prop :=
  x ∈ F a ∧ x ∈ F b ∧ ∀ i, x ∈ F i → i = a ∨ i = b

noncomputable def cleanLink (F : I → Set Square) (x : Square) : SimpleGraph I where
  Adj a b := a ≠ b ∧ x ∈ closure {y | IsClean F a b y}
  symm.symm := by
    intro a b h
    refine ⟨Ne.symm h.1, closure_mono ?_ h.2⟩
    intro y hy
    exact ⟨hy.2.1, hy.1, fun i hi ↦ (hy.2.2 i hi).symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

end HNTop
