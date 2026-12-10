import Submission.CtPairData

/-! At each outside middle order its true links and pair consecutive entries. Only a possible
last odd entry remains. No identifications of endpoint incidences are made. -/
namespace EG.Ct
open Finset
open scoped Classical
noncomputable section
variable {A O : Type} [Fintype A] [Fintype O]
structure Pairs (E : Finset (A × O)) where
  W : Type
  [fw : Fintype W]
  tip : W → Bool → A
  mid : W → O
  rem : Finset (A × O)
  rem_sub : rem ⊆ E
  rem_inj : (rem : Set (A × O)).InjOn Prod.snd
  inj : Function.Injective (fun wt : W × Bool => (tip wt.1 wt.2,mid wt.1))
  spec : ∀ e, (e ∈ E ∧ e ∉ rem) ↔ ∃ w t, (tip w t,mid w) = e
attribute [instance] Pairs.fw

private def bit (t : Bool) : ℕ := if t then 1 else 0
private theorem bit_le (t : Bool) : bit t ≤ 1 := by cases t <;> decide

/-- Reading these indexed pairs backwards recovers the unique contributing outside row and
its position. This also covers rows of size zero or one. -/
theorem pairs (E : Finset (A × O)) : Nonempty (Pairs E) := by
  classical
  let R (o : O) := {a : A // (a,o) ∈ E}
  let m (o : O) := Fintype.card (R o)
  let W := Σ o : O, Fin (m o/2)
  let idx (w : W) (t : Bool) : Fin (m w.1) := ⟨2*w.2.val+bit t,by have := w.2.isLt; have := bit_le t; omega⟩
  let p (w : W) (t : Bool) : R w.1 := (Fintype.equivFin _).symm (idx w t)
  let l (wt : W × Bool) := ((p wt.1 wt.2).val,wt.1.1)
  have inj : Function.Injective l := by
    rintro ⟨⟨o,i⟩,t⟩ ⟨⟨u,j⟩,v⟩ eq
    obtain rfl : o = u := congrArg Prod.snd eq
    have eq' : p ⟨o,i⟩ t = p ⟨o,j⟩ v := Subtype.ext (congrArg Prod.fst eq)
    have ii := congrArg Fin.val ((Fintype.equivFin (R o)).symm.injective eq')
    change 2*i.val + bit t = 2*j.val + bit v at ii
    cases t <;> cases v <;> simp only [bit,Bool.false_eq_true,if_false,if_true] at ii <;>
      first | omega | (congr 2; exact Fin.ext (by omega))
  let rem := E.filter (fun e => ¬∃ wt, l wt = e)
  have rem_last (o : O) (a : R o) (hr : (a.val,o) ∈ rem) : ((Fintype.equivFin (R o)) a).val = m o - 1 := by
    let i := (Fintype.equivFin (R o)) a
    by_contra hn
    have hi : i.val < m o := i.isLt
    change i.val ≠ m o - 1 at hn
    let w : W := ⟨o,⟨i.val/2,by omega⟩⟩
    let t := decide (i.val % 2 = 1)
    have eq : idx w t = i := Fin.ext (by dsimp [idx,w,t,bit]; split_ifs <;> simp_all <;> omega)
    have pa : p w t = a := by change (Fintype.equivFin (R o)).symm (idx w t) = a; rw [eq]; simp [i]
    exact (mem_filter.mp hr).2 ⟨(w,t),Prod.ext (congrArg Subtype.val pa) rfl⟩
  refine ⟨⟨W,fun w t => (p w t).val,Sigma.fst,rem,filter_subset ..,?_,inj,?_⟩⟩
  · rintro ⟨a,o⟩ ha ⟨b,u⟩ hb eq; change o=u at eq; subst u
    let a' : R o := ⟨a,(mem_filter.mp ha).1⟩; let b' : R o := ⟨b,(mem_filter.mp hb).1⟩
    exact Prod.ext (congrArg Subtype.val ((Fintype.equivFin (R o)).injective
      (Fin.ext ((rem_last o a' ha).trans (rem_last o b' hb).symm)))) rfl
  · intro e; constructor
    · rintro ⟨he,hn⟩; obtain ⟨⟨w,t⟩,hh⟩ := not_not.mp (fun h => hn (mem_filter.mpr ⟨he,h⟩))
      exact ⟨w,t,hh⟩
    · rintro ⟨w,t,rfl⟩; exact ⟨(p w t).property,fun h => (mem_filter.mp h).2 ⟨(w,t),rfl⟩⟩
end
end EG.Ct
