import Submission.HighRoutes
import Submission.ApexCycle
import Submission.ApexGraph

/-! Robust ports force a copy of the two-apex subdivision: reserve all named terminals and
use finite avoidance to draw the old edges with disjoint interiors. -/

open SimpleGraph Function
open Fintype (card)
namespace Erdos571
namespace HighLift
variable {V X Y : Type*} [Fintype X] [Fintype Y] {G : SimpleGraph V}
open scoped Classical in
lemma routeWitness (R : X → Y → Prop) {k h M : ℕ} (P : Apex.Ports G (k+1) h M)
    (hx : card X ≤ h) (hy : card Y ≤ h)
    (hM : card X + card Y + 2 + card (Step.Edge R) * k ≤ M) :
    ∃ (t : (X ⊕ Y) ⊕ Bool ↪ V)
      (p : ∀ e : Step.Edge R, Route G (k+1) (t (.inl (.inl e.1.1))) (t (.inl (.inr e.1.2)))),
      (∀ w, G.Adj (t (.inr w.isLeft)) (t (.inl w))) ∧
      Injective (fun ei : Step.Edge R × Fin k => (p ei.1).val ei.2.castSucc.succ) ∧
      ∀ e (i : Fin k) w, (p e).val i.castSucc.succ ≠ t w := by
  classical
  let l : X ↪ Fin h := (Embedding.nonempty_of_card_le (by simpa using hx)).some
  let r : Y ↪ Fin h := (Embedding.nonempty_of_card_le (by simpa using hy)).some
  let t : (X ⊕ Y) ⊕ Bool ↪ V := ⟨termFn P.zL P.zR (P.left ∘ l) (P.right ∘ r),
    injective_termFn P.ne_anchors (P.injL.comp l.injective) (P.injR.comp r.injective)
      (fun i j => P.ne_lr (l i) (r j)) (fun i => ⟨P.left_ne_L _,P.left_ne_R _⟩)
      (fun j => ⟨P.right_ne_L _,P.right_ne_R _⟩)⟩
  have hM' : card ((X ⊕ Y) ⊕ Bool) + card (Step.Edge R) * k ≤ M := by simpa using hM
  obtain ⟨p, hpi, hpd⟩ := chooseRoutes (G := G) (k := k) t
    (fun e : Step.Edge R => .inl (.inl e.1.1)) (fun e => .inl (.inr e.1.2)) hM'
    (fun e Z hZ => P.rich (l _) (r _) Z hZ)
  refine ⟨t,p,?_,hpi,hpd⟩
  rintro (i|j)
  · exact P.adjL _
  · exact P.adjR _

open scoped Classical in
lemma contained_of_ports (R : X → Y → Prop) {k h M : ℕ} (P : Apex.Ports G (k+1) h M)
    (hx : card X ≤ h) (hy : card Y ≤ h)
    (hM : card X + card Y + 2 + card (Step.Edge R) * k ≤ M) : Step.graph R k ⊑ G := by
  classical
  obtain ⟨t,p,hA,hI,hF⟩ := routeWitness R P hx hy hM
  first
    | exact Step.contained_of_routes t p hA hI hF
    | exact Step.contained_of_routes t (fun e => (p e).1) (fun e => (p e).2.1)
        (fun e => (p e).2.2.1) (fun e => (p e).2.2.2) hA hI hF

end HighLift
end Erdos571
