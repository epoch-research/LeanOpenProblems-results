import Submission.Proof66.Work66.Model
import Submission.Proof66.Work66.RadixPair

/-! Bridge between compact slot digits and the guard transfer count. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Slot
open E66.Radix Erdos66.SlotGuard
open scoped Classical

noncomputable def wordPack (s : E66.Slot) : Word s.p s.S ≃ Fin s.size :=
  ((Equiv.refl _).prodCongr (((Equiv.refl _).prodCongr (pack s.p s.S)).trans (pack s.S _))).trans
    ((pack s.p _).trans (finCongr (by simp [size, Nat.mul_assoc])))

lemma wordPack_symm_x (s : E66.Slot) (a : Fin s.size) : (s.wordPack.symm a).1.val=s.x a := rfl
lemma wordPack_symm_gx (s : E66.Slot) (a : Fin s.size) : (s.wordPack.symm a).2.1.val=s.gx a := rfl
lemma wordPack_symm_y (s : E66.Slot) (a : Fin s.size) : (s.wordPack.symm a).2.2.1.val=s.y a := rfl
lemma wordPack_symm_gy (s : E66.Slot) (a : Fin s.size) : (s.wordPack.symm a).2.2.2.val=s.gy a := by
  change a.val/s.p/s.S/s.p = a.val/s.p/s.S/s.p % s.S
  rw [Nat.mod_eq_of_lt]
  exact (s.wordPack.symm a).2.2.2.isLt

abbrev dataPred (s : E66.Slot) (active : Prop) (j : ℕ) : Fin s.p → Fin s.p → Prop :=
  fun x y => active → y.val = s.val j x.val

abbrev lowPred (s : E66.Slot) (active : Prop) (j : ℕ) : Fin s.size → Prop :=
  fun z => active → s.mask j z

lemma lowPred_iff (s : E66.Slot) (A : Prop) (j : ℕ) (z : Fin s.size) :
    s.lowPred A j z ↔ s.dataPred A j (s.wordPack.symm z).1 (s.wordPack.symm z).2.2.1 := Iff.rfl

lemma lowPred_pack (s : E66.Slot) (A : Prop) (j : ℕ) (z : Word s.p s.S) :
    s.lowPred A j (s.wordPack z) ↔ s.dataPred A j z.1 z.2.2.1 := by
  rw [lowPred_iff,Equiv.symm_apply_apply]

noncomputable def solEquiv (s : E66.Slot) (A B : Prop) (j h : ℕ) (t : Fin s.size) (c d : Bit) :
    PairSol (s.lowPred A j) (s.lowPred B h) t c d ≃
    Sol (s.dataPred A j) (s.dataPred B h) (s.wordPack.symm t) c d where
  toFun z := ⟨(s.wordPack.symm z.val.1,s.wordPack.symm z.val.2),z.property.1,z.property.2.1,by
    have h₁ (x : Fin s.size) : wordVal (s.wordPack.symm x) = x.val := calc
      _ = (s.wordPack (s.wordPack.symm x)).val := rfl
      _ = _ := by simp
    rw [h₁,h₁,h₁]; exact z.property.2.2⟩
  invFun z := ⟨(s.wordPack z.val.1,s.wordPack z.val.2),(s.lowPred_pack ..).2 z.property.1,(s.lowPred_pack ..).2 z.property.2.1,by
    have h₁ : wordVal (s.wordPack.symm t) = t.val := calc
      _ = (s.wordPack (s.wordPack.symm t)).val := rfl
      _ = _ := by simp
    change wordVal z.val.1 + wordVal z.val.2 + c.val = t.val + wordBase s.p s.S * d.val
    exact z.property.2.2.trans (congrArg (· + wordBase s.p s.S * d.val) h₁)⟩
  left_inv _ := Subtype.ext <| Prod.ext (Equiv.apply_symm_apply ..) (Equiv.apply_symm_apply ..)
  right_inv _ := Subtype.ext <| Prod.ext (Equiv.symm_apply_apply ..) (Equiv.symm_apply_apply ..)

lemma slotCnt_eq (s : E66.Slot) (A B : Prop) (j h : ℕ) (t : Fin s.size) (c d : Bit) :
    cnt (s.lowPred A j) (s.lowPred B h) t c d = Fintype.card (Sol (s.dataPred A j) (s.dataPred B h) (s.wordPack.symm t) c d) := by
  unfold cnt; simp only [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (s.solEquiv ..)

end E66.Slot
