import Submission.Upper.LocalDefs

/-! # A lost degree choice in a sequential exposure

All witnesses in a fiber are decoded by the actual exposed values. To encode
a spoiled witness, omit one neighbor index: its value is already known,
either as a forbidden name or from a preceding position. -/

namespace Erdos571.Local.Middle
open Finset

/-- Bounded menus indexed by previously determined anchors. The result
avoids both a fixed blacklist and repetitions *within the new exposure*. -/
theorem fresh_read {I V : Type*} [Fintype I] {L D : ℕ} (value anchor : I → Fin (L+1) → V)
    (menu : V → Finset V) (width : ∀ z, (menu z).card ≤ D)
    (legal : ∀ u i, value u i ∈ menu (anchor u i))
    (known : ∀ u v i, (∀ j < i, value u j = value v j) → anchor u i = anchor v i)
    (determines : Function.Injective value) (T : Finset V)
    (mass : (L+1)*(T.card+(L+1))*D^L < Fintype.card I) :
    ∃ u, Function.Injective (value u) ∧ ∀ i, value u i ∉ T := by
  classical
  let name (z : V) : menu z ↪ Fin D := Classical.choice <|
    Function.Embedding.nonempty_of_card_le (by simpa using width z)
  let code (u : I) (i : Fin (L+1)) := name (anchor u i) ⟨value u i,legal u i⟩
  have decode {a b : V} (u : menu a) (v : menu b) (h : a = b) (e : name a u = name b v) : u.val = v.val := by
    subst b; exact congrArg Subtype.val ((name a).injective e)
  let Tag := T ⊕ Fin (L+1)
  let hit (u : I) (i : Fin (L+1)) : Tag → Prop
    | .inl z => value u i = z.val
    | .inr j => j < i ∧ value u i = value u j
  by_contra! bad
  have spoil (u : I) : ∃ i s, hit u i s := by
    by_cases h : Function.Injective (value u)
    · obtain ⟨i,hi⟩ := bad u h
      exact ⟨i,.inl ⟨_,hi⟩,rfl⟩
    · simp only [Function.Injective,not_forall] at h
      obtain ⟨i,j,e,ne⟩ := h
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact ⟨j,.inr i,lt,e.symm⟩
      · exact ⟨i,.inr j,gt,e⟩
  choose idx tag htag using spoil
  let pack (u : I) : Fin (L+1) × Tag × (Fin L → Fin D) :=
    (idx u,tag u,code u ∘ (idx u).succAbove)
  have unique : Function.Injective pack := by
    intro u v eq
    obtain ⟨ei,et,ec⟩ := (show idx u = idx v ∧ tag u = tag v ∧
      code u ∘ (idx u).succAbove = code v ∘ (idx v).succAbove by simpa [pack] using eq)
    rw [← ei] at ec
    have hv := htag v
    rw [← ei,← et] at hv
    apply determines; funext i
    induction i using Fin.strong_induction_on with
    | h i ih =>
      by_cases he : i = idx u
      · subst i
        have hu := htag u
        cases h : tag u with
        | inl z => rw [h] at hu hv; exact hu.trans hv.symm
        | inr j => rw [h] at hu hv; exact hu.2.trans ((ih j hu.1).trans hv.2.symm)
      · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
        exact decode _ _ (known u v _ ih) (congrFun ec j)
  have small := Fintype.card_le_of_injective _ unique
  simp only [Tag,Fintype.card_prod,Fintype.card_sum,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at small
  exact mass.not_ge (small.trans_eq (Nat.mul_assoc ..).symm)

end Erdos571.Local.Middle
