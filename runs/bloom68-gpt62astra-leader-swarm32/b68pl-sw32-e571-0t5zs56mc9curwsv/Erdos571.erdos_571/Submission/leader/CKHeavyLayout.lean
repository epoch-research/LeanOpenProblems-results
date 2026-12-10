import Submission.CKAnchor
import Submission.CKHeavyJoin

/-! Reindexing the disjoint vertices of the heavy-case construction into an anchor model. -/
namespace Erdos571.CK
open SimpleGraph Function HeavyJoin

abbrev HeavyLayoutV {U : Type*} (H : SimpleGraph U) (c : U→Bool) (s r:ℕ) :=
  (Unit ⊕ {u : U // c u = false}) ⊕ ((Unit ⊕ ({u : U // c u = true} ⊕ (OE H c × Fin r))) ⊕ (OE H c × Fin s))

private def sortSite {A B L R : Type*} : ((L ⊕ R) ⊕ ((Unit ⊕ Unit) ⊕ (A ⊕ B))) ↪
    ((Unit ⊕ L) ⊕ ((Unit ⊕ (R ⊕ B)) ⊕ A)) where
  toFun
    | .inl (.inl a) => .inl (.inr a)
    | .inl (.inr b) => .inr (.inl (.inr (.inl b)))
    | .inr (.inl (.inl a)) => .inl (.inl a)
    | .inr (.inl (.inr b)) => .inr (.inl (.inl b))
    | .inr (.inr (.inl a)) => .inr (.inr a)
    | .inr (.inr (.inr b)) => .inr (.inl (.inr (.inr b)))
  inj' := by rintro ((_|_)|((_|_)|(_|_))) ((_|_)|((_|_)|(_|_))) h <;> simp_all

private def oldSite {U : Type*} (c : U→Bool) : U ↪ {u : U // c u = false} ⊕ {u : U // c u = true} where
  toFun u := if h : c u = false then .inl ⟨u,h⟩ else .inr ⟨u,by simpa using h⟩
  inj' := by intro u v huv; dsimp at huv; split_ifs at huv with h1 h2 h2 <;> simp_all

private def capSite : Bool ↪ Unit ⊕ Unit where
  toFun
    | false => .inl ()
    | true => .inr ()
  inj' := by rintro (_|_) (_|_) h <;> simp_all

private def heavyTag {U : Type*} (H : SimpleGraph U) (c : U→Bool) (s r : ℕ) :
    AnchorV H c (s+r) ↪ HeavyLayoutV H c s r :=
  let ins : OE H c × Fin (s+r) ↪ (OE H c × Fin s) ⊕ (OE H c × Fin r) := ⟨fun t => routeSite t.1 t.2, routeSite_inj⟩
  ((oldSite c).sumMap (capSite.sumMap ins)).trans sortSite

private lemma heavyTag_left {U : Type*} (H : SimpleGraph U) (c : U → Bool) (s r : ℕ)
    (u : U) (h : c u = false) : heavyTag H c s r (.inl u) = .inl (.inr ⟨u,h⟩) := by
  have ht : oldSite c u = .inl ⟨u,h⟩ := by
    change (if h : c u = false then _ else _) = _
    rw [dif_pos h]
  change sortSite (.inl (oldSite c u)) = _
  rw [ht]; rfl

private lemma heavyTag_right {U : Type*} (H : SimpleGraph U) (c : U → Bool) (s r : ℕ)
    (u : U) (h : c u = true) : heavyTag H c s r (.inl u) = .inr (.inl (.inr (.inl ⟨u,h⟩))) := by
  have ht : oldSite c u = .inr ⟨u,h⟩ := by
    change (if h : c u = false then _ else _) = _
    rw [dif_neg (by simp [h])]
  change sortSite (.inl (oldSite c u)) = _
  rw [ht]; rfl

/-- Build an anchored subdivision from a left link and a reversed tail on each edge,
assuming the anchor/old/interior labels have already been chosen jointly injectively. -/
def heavy_layout {U V : Type*} (H : SimpleGraph U) (c : U→Bool) (G : SimpleGraph V) (s r:ℕ)
    (b : HeavyLayoutV H c s r ↪ V) (p : OE H c → Fin (s+2) → V) (q : OE H c → Fin (r+1) → V)
    (hleft : ∀ u : {u : U // c u = false}, G.Adj (b (.inl (.inl ()))) (b (.inl (.inr u))))
    (hright : ∀ u : {u : U // c u = true}, G.Adj (b (.inr (.inl (.inl ())))) (b (.inr (.inl (.inr (.inl u))))))
    (hp0 : ∀ e, p e 0 = b (.inl (.inr ⟨e.val.1, e.2.2.1⟩)))
    (hq0 : ∀ e, q e 0 = b (.inr (.inl (.inr (.inl ⟨e.val.2, e.2.2.2⟩)))))
    (hgl : ∀ e, p e (Fin.last (s+1)) = q e (Fin.last r))
    (hpi : ∀ e (i : Fin s), p e i.castSucc.succ = b (.inr (.inr (e,i))))
    (hqi : ∀ e (i : Fin r), q e i.succ = b (.inr (.inl (.inr (.inr (e,i))))))
    (hpstep : ∀ e (i:Fin (s+1)), G.Adj (p e i.castSucc) (p e i.succ))
    (hqstep : ∀ e (i:Fin r), G.Adj (q e i.castSucc) (q e i.succ)) : AnchorModel H c (s+r) G := by
  refine ⟨(heavyTag H c s r).trans b, ?_, ?_⟩
  · intro u
    cases hc : c u with
    | false =>
      exact (show G.Adj (b (heavyTag H c s r (.inl u))) (b (.inl (.inl ()))) from by
        rw [heavyTag_left _ _ _ _ _ hc]; exact (hleft ⟨u,hc⟩).symm)
    | true =>
      exact (show G.Adj (b (heavyTag H c s r (.inl u))) (b (.inr (.inl (.inl ())))) from by
        rw [heavyTag_right _ _ _ _ _ hc]; exact (hright ⟨u,hc⟩).symm)
  · intro e i
    have hpt (j : Fin (s+r+2)) : b (heavyTag H c s r (apos e j)) = route (p e) (q e) j := by
      refine Fin.cases ?_ (fun w => ?_) j
      · rw [apos_zero, heavyTag_left _ _ _ _ _ e.2.2.1, route_zero, hp0]
      · refine Fin.lastCases ?_ (fun u => ?_) w
        · rw [Fin.succ_last, apos_last, heavyTag_right _ _ _ _ _ e.2.2.2, route_last _ _ (hgl e), hq0]
        · rw [apos_interior, route_interior p q hgl]
          change b (sortSite (.inr (.inr (routeSite (s:=s) (r:=r) e u)))) = _
          cases hr : routeSite (s:=s) (r:=r) e u with
          | inl a => exact (hpi a.1 a.2).symm
          | inr a => exact (hqi a.1 a.2).symm
    simpa only [Function.Embedding.trans_apply,hpt] using route_step (p e) (q e) (hgl e) (hpstep e) (hqstep e) i
end Erdos571.CK
