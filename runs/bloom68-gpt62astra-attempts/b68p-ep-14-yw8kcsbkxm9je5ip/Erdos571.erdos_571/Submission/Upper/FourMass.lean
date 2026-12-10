import Submission.Upper.FourRays

/-! Build each incidence list before discarding a thin ray. Its witnessing
leaves need only neighbor the ray and be three-rich to both lists. This
symmetric definition is allowed even though the crossing filter is not
symmetric. -/

namespace Erdos571.Local.Four
open Finset SimpleGraph Batch Bounce Pool

open Classical in
theorem ray_mass {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D L B g s Q : ℕ}
    {cut : ℕ → ℕ} (bd : Counts cut 2 L) (deg : ∀ v, G.degree v ≤ D) (room : 4*Q+1 < s)
    (x : V) (U E A : V → Finset V) (hA : ∀ w, A w ⊆ G.neighborFinset w)
    (cross : ∀ b z, z ∉ E b → (nbr (U b) G.Adj z).card ≤ B) (F : Finset (Double G))
    (read : ∀ e ∈ F, Twin cut x e ∧ leaf e.1 ∈ U (ray e.1) ∧ ray e.2 ∉ E (ray e.1) ∧
      (A (center e.1)).card = g ∧ (A (center e.2)).card = g ∧
      ∀ v ∈ A (center e.1) ∪ A (center e.2), RichEnds G 3 s v (leaf e.1)) :
    ∃ Z : Rays G D g Q, F.card ≤ 2*((L*L)*(4*Q))*D^3 + B*(2*squareMass Z.centers Z.rays) := by
  classical
  let W := (G.neighborFinset x).filter fun z ↦ g ≤ (A z).card
  let Y (w b u : V) := (G.neighborFinset b).filter fun y ↦ ∀ v ∈ A w ∪ A u, RichEnds G 3 s v y
  let R (w u : V) := (G.neighborFinset w).filter fun b ↦ 4*Q < (Y w b u).card
  have nW : W.card ≤ D := (card_le_card (filter_subset ..)).trans (deg x)
  let Z : Rays G D g Q := ⟨W,nW,A,hA,fun _ hw ↦ (mem_filter.mp hw).2,R,fun _ _ ↦ filter_subset ..,
    fun w u b hb v hv ne ↦ lift_last (Y w b u) (mem_filter.mp hb).2 room
      (fun _ hy ↦ ((G.mem_neighborFinset ..).mp (mem_filter.mp hy).1).symm)
      (fun _ hy ↦ (mem_filter.mp hy).2 v (mem_union.mpr hv)) ne⟩
  let ok (e : Double G) := ray e.1 ∈ R (center e.1) (center e.2)
  let P := F.filter ok
  let H := P.filter (fun e ↦ ok e.swap)
  let bad := F.filter fun e ↦ ¬ok e
  let bad' := P.filter fun e ↦ ¬ok e.swap
  have atW {e : Double G} (he : e ∈ F) : center e.1 ∈ W ∧ center e.2 ∈ W := by
    obtain ⟨ht,_,_,hm,hn,_⟩ := read e he
    exact ⟨mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr (ht.first ▸ (center_adj e.1).symm),hm.ge⟩,
      mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr (ht.second ▸ (center_adj e.2).symm),hn.ge⟩⟩
  have mark {e : Double G} (he : e ∈ F) : leaf e.1 ∈ Y (center e.1) (ray e.1) (center e.2) ∧
      leaf e.2 ∈ Y (center e.2) (ray e.2) (center e.1) := by
    obtain ⟨ht,_,_,_,_,rich⟩ := read e he
    refine ⟨mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr (leaf_adj e.1).symm,rich⟩,
      mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr (leaf_adj e.2).symm,?_⟩⟩
    rw [← ht.shared,union_comm]; exact rich
  have small {e : Double G} (hn : ¬ok e) : (Y (center e.1) (ray e.1) (center e.2)).card ≤ 4*Q :=
    le_of_not_gt fun h ↦ hn (mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr (ray_adj e.1).symm,h⟩)
  have loss := thin_cost bd deg bad (fun e he ↦ (read e (mem_filter.mp he).1).1) W nW (fun _ he ↦ atW (mem_filter.mp he).1) Y
    (fun _ he ↦ ⟨(mark (mem_filter.mp he).1).1,small (mem_filter.mp he).2⟩)
  have rev {e : Double G} (he : e ∈ bad'.image Prod.swap) : e.swap ∈ F ∧ ¬ok e := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    exact ⟨(mem_filter.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  have loss' := thin_cost bd deg (bad'.image Prod.swap) (fun e he ↦ (read _ (rev he).1).1.swap) W nW
    (fun _ he ↦ (atW (rev he).1).symm) Y (fun _ he ↦ ⟨(mark (rev he).1).2,small (rev he).2⟩)
  rw [card_image_of_injective _ Prod.swap_injective] at loss'
  have memF {e : Double G} (he : e ∈ H) : e ∈ F := (mem_filter.mp (mem_filter.mp he).1).1
  have keep := cross_cost H (fun e he ↦ (read e (memF he)).1) W R U E cross (fun e he ↦
    ⟨(atW (memF he)).1,(atW (memF he)).2,(mem_filter.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2,
      (read e (memF he)).2.1,(read e (memF he)).2.2.1⟩)
  have eq : P.card+bad.card=F.card := card_filter_add_card_filter_not ok
  have eq' : H.card+bad'.card=P.card := card_filter_add_card_filter_not _
  refine ⟨Z,?_⟩; change F.card ≤ _ + B*(2*squareMass W R)
  rw [Nat.mul_assoc 2]; omega

end Erdos571.Local.Four
