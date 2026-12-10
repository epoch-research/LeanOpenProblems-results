import Submission.CKOE
import Submission.LowerRooted

/-! # Reindexing the slots of an anchored-subdivision power -/

open Function SimpleGraph

namespace Erdos571.CK

/-- Each oriented edge of each petal gives an oriented edge of the old power;
at least one endpoint is in the interior and distinguishes the petal index. -/
def petalOE {R I J : Type*} (T : SimpleGraph (R ⊕ I)) (c : (R ⊕ I) → Bool)
    (hr : ∀ r s, ¬ T.Adj (.inl r) (.inl s)) :
    J × OE T c ↪ OE (Rooted.power T J) (c ∘ Rooted.fold) where
  toFun := fun p => ⟨(Rooted.petal p.1 p.2.val.1, Rooted.petal p.1 p.2.val.2),
    (Rooted.petalCopy T p.1).toHom.map_adj p.2.prop.1,
    by simpa only [Function.comp_apply,Rooted.fold_petal] using p.2.prop.2.1,
    by simpa only [Function.comp_apply,Rooted.fold_petal] using p.2.prop.2.2⟩
  inj' := by
    rintro ⟨j,e⟩ ⟨k,f⟩ h
    have hL : Rooted.petal j e.val.1 = Rooted.petal k f.val.1 :=
      congrArg (fun x : OE _ _ => x.val.1) h
    have hR : Rooted.petal j e.val.2 = Rooted.petal k f.val.2 :=
      congrArg (fun x : OE _ _ => x.val.2) h
    have hL' : e.val.1 = f.val.1 := by simpa only [Rooted.fold_petal] using congrArg Rooted.fold hL
    have hR' : e.val.2 = f.val.2 := by simpa only [Rooted.fold_petal] using congrArg Rooted.fold hR
    have he : e = f := Subtype.ext (Prod.ext hL' hR')
    subst f
    apply congrArg (fun z => (z,e))
    rcases e with ⟨⟨x|i,y|i'⟩,he⟩
    · exact (hr x y he.1).elim
    · exact congrArg Prod.fst (Sum.inr.inj hR)
    · exact congrArg Prod.fst (Sum.inr.inj hL)
    · exact congrArg Prod.fst (Sum.inr.inj hL)

/-- The vertices of the power of the transformed template have three kinds:
old-power vertices, occupied anchors, and powered edge interior slots. -/
def gatherSlots {R I J A E E' U P : Type*} (s : A ↪ P) (g : J × E ↪ E') :
    ((R ⊕ A) ⊕ (J × (I ⊕ E × U))) ↪ ((R ⊕ J × I) ⊕ P ⊕ E' × U) where
  toFun
  | .inl (.inl r) => .inl (.inl r)
  | .inl (.inr a) => .inr (.inl (s a))
  | .inr (j,.inl i) => .inl (.inr (j,i))
  | .inr (j,.inr (e,u)) => .inr (.inr (g (j,e), u))
  inj' := by
    rintro ((r|a)|⟨j,i|⟨e,u⟩⟩) ((r'|a')|⟨j',i'|⟨e',u'⟩⟩) <;>
      (simp [s.injective.eq_iff, g.injective.eq_iff]; try tauto)

end Erdos571.CK
