import Submission.Upper.FourPeel
import Submission.Upper.MiddleGreedy

/-! Walk by two hubs at a time. A block stores the incoming source, the
sink, and a compatible outgoing source. Only the last two centers are new.
This reserves simultaneous slot pools even for an internal sink. -/

namespace Erdos571.Local.Four
open Finset Batch Pool Hub

variable {V : Type} {R : V → V → Finset V} {g : ℕ} {T : Finset (V × V)}

structure Block (V : Type) where
  back : V
  sink : V
  src : V

open Classical in
def Active (R : V → V → Finset V) (g : ℕ) (T : Finset (V × V)) (b : Block V) :=
  (b.sink,b.back) ∈ T ∧ (b.sink,b.src) ∈ T ∧ g ≤ (R b.sink b.back ∩ R b.sink b.src).card

def Block.value (b : Block V) (j : Bool) := if j then b.src else b.sink

private lemma advance (C : Firm R g T) {e : V × V} (he : e ∈ T) (F : Finset V) (room : F.card+1 < g) :
    ∃ z : Block V, Active R g T z ∧ z.back = e.2 ∧ Function.Injective z.value ∧ ∀ j, z.value j ∉ F := by
  classical
  let S := binAt T Prod.snd e.2
  have injS : Set.InjOn (Prod.fst : V × V → V) (↑S : Set (V × V)) := by
    intro p hp q hq eq; exact Prod.ext eq ((mem_bin.mp (show p ∈ S from hp)).2.trans (mem_bin.mp (show q ∈ S from hq)).2.symm)
  obtain ⟨w,hw,wfresh⟩ := exists_mem_notMem_of_card_lt_card (show F.card < (S.image Prod.fst).card by
    rw [card_image_of_injOn injS]; exact (show F.card < g by omega).trans_le (C.source _ he))
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
  let K := nbr T (Compatible R g) p
  have injK : Set.InjOn (Prod.snd : V × V → V) (↑K : Set (V × V)) := by
    intro r hr z hz eq; exact Prod.ext ((mem_nbr.mp (show r ∈ K from hr)).2.1.symm.trans (mem_nbr.mp (show z ∈ K from hz)).2.1) eq
  have fee := card_insert_le p.1 F
  obtain ⟨v,hv,free⟩ := exists_mem_notMem_of_card_lt_card (show (insert p.1 F).card < (K.image Prod.snd).card by
    rw [card_image_of_injOn injK]; exact (fee.trans_lt room).trans_le (C.sink _ (mem_bin.mp hp).1))
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv; obtain ⟨hq,rel⟩ := mem_nbr.mp hq
  simp only [mem_insert,not_or] at free
  let z : Block V := ⟨p.2,p.1,q.2⟩
  refine ⟨z,⟨(mem_bin.mp hp).1,?_,?_⟩,(mem_bin.mp hp).2,?_,?_⟩
  · change (p.1,q.2) ∈ T; rw [rel.1]; exact hq
  · change g ≤ (R p.1 p.2 ∩ R p.1 q.2).card; simpa only [← rel.1] using rel.2.2
  · intro i j eq; cases i <;> cases j <;> simp_all [z,Block.value]
  · rintro (_|_); exact wfresh; exact free.2

private def par {h : ℕ} : Hubs h → Option (Hubs h) := Fin.cases none (fun j ↦ some j.castSucc)

/-- Enough fresh blocks for an entire path. Read the centers in the order
`sink₀, source₀, sink₁, source₁, ...` and truncate at the required length. -/
theorem alternating_blocks (C : Firm R g T) (nn : T.Nonempty) (h : ℕ) (room : (h+1)*2+1 < g) :
    ∃ f : Hubs h → Block V, (∀ i, Active R g T (f i)) ∧
      (∀ j : Fin h, (f j.succ).back = (f j.castSucc).src) ∧
      Function.Injective (fun p : Hubs h × Bool ↦ (f p.1).value p.2) := by
  classical
  obtain ⟨e,he⟩ := nn; obtain ⟨z,hz,_,_,_⟩ := advance C he ∅ (by simp; omega)
  have earlier (i p : Hubs h) (hp : par i = some p) : p.val < i.val := by
    induction i using Fin.cases with
    | zero => simp [par] at hp
    | succ j => simp [par] at hp; subst p; exact j.castSucc_lt_succ
  obtain ⟨f,ok,link,inj⟩ := Middle.greedy_blocks (N := Hubs h) par Fin.val earlier Block.value (Active R g T)
    (fun p q ↦ q.back = p.src) ⟨z,hz⟩ (fun b hb F size ↦ advance C hb.2.1 F (by simp only [Fintype.card_fin,Fintype.card_bool] at size; omega))
  exact ⟨f,ok,fun j ↦ link _ _ (by simp [par]),inj⟩

end Erdos571.Local.Four
