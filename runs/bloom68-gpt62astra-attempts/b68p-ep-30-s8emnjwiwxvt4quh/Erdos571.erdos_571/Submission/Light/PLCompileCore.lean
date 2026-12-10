import Submission.Light.PLFringe
import Submission.Light.PLTrimCount

/-! # Assemble the PS pin geometry, movable PR reservoir and PG reference counts -/
namespace PP.PL.Shape
open Finset
noncomputable section
open Classical
local instance compileCoreFunDecEq {α β : Type} : DecidableEq (α→β) := fun _ _ => propDecidable _
local instance compileCoreProdDecEq {α β : Type} : DecidableEq (α×β) := fun _ _ => propDecidable _
variable {T : Page} {P : Pin T} (B : Shape P) {h : T.lo< T.hi} {K t : ℕ} {w : Host K} {S : Finset (Restr B.foot w)}

def Fill (t : ℕ) (w : Host K) (S : Finset (Restr B.foot w)) := ∀ r∈S, ∀ bd : Pos→Fin w.n,
  (∀ x (hx : x∈B.I.full), x∈B.I.O → r (B.source x hx)=bd x) →
  (B.I.bigMiddle B.pos).Restores w.G t bd (B.frame.values (B.frame.restrict r))

lemma peel (t : ℕ) (R : (w : Host K)→Finset (Restr B.foot w)→Prop)
    (mk : ∀ w S, Backed B.foot w S → B.Fill t w S → R w S) : Peel B.foot h K R := by
  let D := B.I.bigMiddle B.pos
  let J := D.budget t+B.foot.dom.card
  apply movable_peel B.foot B.odd.movable J J _ (fun w _ hx => B.offCount (backed (h := h) B.pos Subset.rfl) hx)
  intro w C sub fl mo; have H := backed B.pos sub; apply mk w C H
  intro r hr bd cut
  exact B.odd.lift H (le_rfl : D.budget t+B.foot.dom.card≤ J) fl mo hr bd _
    (fun x hx ho => (B.ref_src r x hx).trans (cut x hx ho)) (fun x hx hX => (B.ref_src r x hx).trans (B.root_value r hX).symm)

lemma countQ (H : Backed B.foot w S) : (S.image B.frame.restrict).card≤ w.n*(K*w.d)^(B.Q.card-1) := by
  apply H.keyCount B.qsub ⟨_,B.I.model_base B.pinBase⟩ (B.I.model_linked B.hk B.Qn (fun _ => B.qLe))
  intro r _ s _ eq; funext x; exact eq x.val.val (B.box_mem.mp x.prop)
lemma countPinned (H : Backed B.foot w S) (z : B.frame.Q) (v : Fin w.n) : (slice S (fun x => x z.val) v).card≤(K*w.d)^B.foot.f :=
  H.atPosCount (B.I.model_linked B.hk B.N (fun r _ => B.nLe r)) _ _

lemma noPeel (no : B.I.O=∅) : Peel B.foot h K (NoCutState (B.I.bigMiddle B.pos) B.foot t) := by
  apply B.peel t; intro w S H fill ne; obtain ⟨p,hp⟩ := ne
  have hh := B.frame.geom H (mem_image_of_mem B.frame.restrict hp)
  exact ⟨_,hh.1,hh.2.1,fill p hp _ (by simp [no])⟩

lemma soloPeel (r : Ray) (hr : r∈B.I.rays) (hc : cut r) (only : ∀ p∈B.I.rays, cut p → p=r)
    (contact : ∀ x∈B.I.full, x∈B.I.O → x=B.I.endp r) (ct : B.foot.f=B.Q.card-1+B.extras.card+1) :
    Peel B.foot h K (fun w S => Nonempty (OneState (B.I.bigMiddle B.pos) B.foot t (B.Q.card-1) B.extras.card w S)) := by
  let F := B.fringe (fun _ : Unit => r) (fun _ => hr) (fun p hp cut => ⟨(),(only p hp cut).symm⟩)
  apply B.peel t; intro w S H fill
  apply state_one H B.frame F (B.port hr hc) (B.port_ne hr hc) (B.port_touch hr hc) (B.countQ H)
  · intro v; rw [← ct]; exact B.countPinned H _ _
  · intro p hp; apply fill p hp; intro x hx ho; obtain rfl := contact x hx ho
    exact congrArg p (B.src_end hr)

lemma dualPeel (hl : B.I.lc) (hr : B.I.rc) (ct : B.foot.f=B.Q.card-1+B.extras.card+2) :
    Peel B.foot h K (fun w S => Nonempty (TwoState (B.I.bigMiddle B.pos) B.foot (B.I.a-1) t (B.Q.card-1) B.extras.card w S)) := by
  let idx (z : Bool) : Ray := if z then .right else .left
  have left := B.I.rLeft.mpr hl; have right := B.I.rRight.mpr hr
  let F := B.fringe idx (fun z => by cases z <;> first | exact left | exact right) (fun p _ cc => cc.elim (fun h => ⟨false,h.symm⟩) (fun h => ⟨true,h.symm⟩))
  have lc : cut .left := Or.inl rfl; have rc : cut .right := Or.inr rfl
  apply B.peel t; intro w S H fill
  apply state_two H B.frame F (B.port left lc) (B.port right rc) (B.port_ne left lc) (B.port_ne right rc) (B.ports_distinct left right lc rc (by decide))
    (B.port_touch left lc) (B.port_touch right rc) (B.countQ H)
  · intro v; rw [← ct]; exact B.countPinned H _ _
  · intro v; rw [← ct]; exact B.countPinned H _ _
  · intro p hp; apply fill p hp; intro x hx ho; rcases B.I.fullCut B.pos hx ho with ⟨_,e⟩|⟨_,e⟩
    · subst x; rw [if_pos rfl]; exact congrArg p (B.src_end left)
    · have hn : Pos.hub B.I.b≠.hub (B.I.a-1) := by have := B.I.pos; simp; omega
      subst x; rw [if_neg hn]; exact congrArg p (B.src_end right)

end
end PP.PL.Shape
