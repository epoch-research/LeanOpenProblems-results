import Submission.Light.PLRayModel
import Submission.Light.PLMarked

/-! # Every full page edge belongs to an exterior, the base, or one ray -/
namespace PP.PL.Block
open Finset
noncomputable section
open Classical
variable {T : Page} (I : Block T)

def OnRay (e : Pos×Pos) (r : Ray) := ∃ s< T.k, e=(I.rp r s,I.rp r (s+1)) ∨ e=(I.rp r (s+1),I.rp r s)
lemma edgeSplit {e} (he : e∈T.edges) : e∈I.outside ∨ e∈I.base.edges ∨ ∃ r∈I.rays,I.OnRay e r := by
  have ha := I.lo; have hb := I.hi; have hab := I.pos
  have parts {l} (hl : l∈T.links) : l∈I.L.links ∨ l∈I.R.links ∨ l∈I.base.links ∨ ∃ r∈I.rays,I.link r=l := by
    cases l with
    | arm i j =>
      by_cases h : i< I.a
      · apply Or.inl; simp_all [L,Page.sub,Page.hubs]
      by_cases e : I.b ≤ i
      · apply Or.inr (Or.inl ?_); simp_all [R,Page.sub,Page.hubs]
      exact Or.inr (Or.inr (Or.inr ⟨.arm i j,(I.rArm ..).mpr ⟨mem_Ico.mpr ⟨by change I.a ≤ i; omega,by change i< I.b; omega⟩,((has_arm ..).mp hl).2⟩,rfl⟩))
    | spine i =>
      by_cases h : i=I.a-1 ∧ I.lc
      · exact Or.inr (Or.inr (Or.inr ⟨.left,I.rLeft.mpr h.2,congrArg Link.spine h.1.symm⟩))
      by_cases hr : i=I.b-1 ∧ I.rc
      · exact Or.inr (Or.inr (Or.inr ⟨.right,I.rRight.mpr hr.2,congrArg Link.spine hr.1.symm⟩))
      apply (show (_∨_∨_) → _ from fun hh => hh.imp_right (fun h => h.imp_right Or.inl)); simp_all [base,L,R,C,Page.sub,lc,rc]; omega
  have ed (U : Page) {l : Link} (hl : l∈U.links) {s : ℕ} (hs : s< U.k) : (l.atPos U.k s,l.atPos U.k (s+1))∈U.edges :=
    mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_image_of_mem _ (mem_range.mpr hs)⟩)
  rcases mem_union.mp he with eh|eh
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp eh
    have ed (U : Page) (h : i∈U.hubs) : (Pos.hub i,Pos.direct i)∈U.edges := mem_union_left _ (mem_image_of_mem _ h)
    have hh : i∈I.L.hubs ∨ i∈I.R.hubs ∨ i∈I.base.hubs := by simp_all [base,L,R,C,Page.sub,Page.hubs]; omega
    rcases hh with h|h|h; exacts [Or.inl (mem_union_left _ (ed _ h)),Or.inl (mem_union_right _ (ed _ h)),Or.inr (Or.inl (ed _ h))]
  · obtain ⟨l,hl,h₁⟩ := mem_biUnion.mp eh; obtain ⟨s,hs,rfl⟩ := mem_image.mp h₁
    rcases parts hl with h|h|h|⟨r,hr,rfl⟩
    · exact Or.inl (mem_union_left _ (ed I.L h (mem_range.mp hs)))
    · exact Or.inl (mem_union_right _ (ed I.R h (mem_range.mp hs)))
    · exact Or.inr (Or.inl (ed I.base h (mem_range.mp hs)))
    · apply Or.inr; apply Or.inr; refine ⟨r,hr,?_⟩; have lt := mem_range.mp hs
      by_cases rev : r=.left
      · refine ⟨T.k-(s+1),by omega,Or.inr ?_⟩; simp only [rp,rev,if_true,show T.k-(T.k-(s+1)+1)=s by omega,show T.k-(T.k-(s+1))=s+1 by omega]
      · exact ⟨s,lt,Or.inl (by simp [rp,rev])⟩

def full := I.model (fun _ => T.k)
def innerEdges := T.edges.filter (·∉I.outside)
lemma outer_ends {e} (he : e∈I.outside) : e.1∈I.O ∧ e.2∈I.O := by
  rcases mem_union.mp he with h|h <;> first | exact ⟨mem_union_left _ (edge_ends h).1,mem_union_left _ (edge_ends h).2⟩ | exact ⟨mem_union_right _ (edge_ends h).1,mem_union_right _ (edge_ends h).2⟩
lemma inner_split {e} (he : e∈I.innerEdges) : e∈I.base.edges ∨ ∃ r∈I.rays,I.OnRay e r := (I.edgeSplit (mem_filter.mp he).1).resolve_left (mem_filter.mp he).2
lemma inner_ends (hk : 0< T.k) {e} (he : e∈I.innerEdges) : e.1∈I.full ∧ e.2∈I.full := by
  rcases I.inner_split he with h|⟨r,hr,s,hs,e|e⟩
  · exact ⟨I.model_base (edge_ends h).1,I.model_base (edge_ends h).2⟩
  · subst e; exact ⟨I.model_ray hk hr hs.le,I.model_ray hk hr hs⟩
  · subst e; exact ⟨I.model_ray hk hr hs,I.model_ray hk hr hs.le⟩
lemma baseSub : I.base.vertices⊆T.vertices := by
  have := I.lo; have := I.hi; intro x hx; cases x with
  | hub i | direct i | tip i j => simp_all [base,C,Page.sub,Page.hubs] <;> omega
  | mid l s => cases l <;> simp_all [base,C,Page.sub,Page.hubs] <;> omega
lemma fullSub : I.full⊆T.vertices := by
  intro p hp; rcases I.inModel.mp hp with h|⟨r,hr,s,_,hs,rfl⟩; exacts [I.baseSub h,I.rpV hr hs]
lemma base_not_ext {x} (hx : x∈I.base.vertices) : x∉I.O := by
  have := I.pos; cases x with
  | hub i | direct i | tip i j => simp_all [base,O,L,R,C,Page.sub,Page.hubs] <;> omega
  | mid l s => cases l <;> simp_all [base,O,L,R,C,Page.sub,Page.hubs] <;> omega
lemma ray_ext {r} (hr : r∈I.rays) {s} (hs : 0< s) (ht : s≤ T.k) (ext : I.rp r s∈I.O) : s=T.k ∧ (r=.left ∨ r=.right) := by
  have := I.pos; have := I.lo; have := I.hi; have hk : 0< T.k := by omega
  by_cases eq : s=T.k
  · refine ⟨eq,?_⟩; rw [eq,I.endRay hk hr] at ext; cases r <;> simp_all [endp,O,L,R,C,Page.sub,Page.hubs] <;> omega
  · rw [I.midRay hs (by omega)] at ext; cases r <;> simp_all [link,O,L,R,C,Page.sub,Page.hubs,lc,rc] <;> omega
lemma ext_ray {r} (hr : r∈I.rays) (h : r=.left ∨ r=.right) : I.endp r∈I.O := by
  have := I.pos; have := I.lo; have := I.hi; rcases h with rfl|rfl <;> simp_all [endp,O,L,R,C,Page.sub,Page.hubs,lc,rc] <;> omega
lemma fullCut (hk : 0< T.k) {x} (hx : x∈I.full) (ho : x∈I.O) : (I.lc ∧ x=.hub (I.a-1)) ∨ (I.rc ∧ x=.hub I.b) := by
  rcases I.inModel.mp hx with b|⟨r,hr,s,hs,hs',rfl⟩
  · exact (I.base_not_ext b ho).elim
  obtain ⟨rfl,h⟩ := I.ray_ext hr hs hs' ho; rw [I.endRay hk hr]
  rcases h with rfl|rfl; exacts [Or.inl ⟨I.rLeft.mp hr,rfl⟩,Or.inr ⟨I.rRight.mp hr,rfl⟩]

def bigMiddle (hk : 0< T.k) : Middle T where
  O := I.O; X := I.X; M := I.full; inside := I.innerEdges; outside := I.outside
  apart := I.apart; rootX _ := I.xRoot; pin := .direct I.a; pinX := I.pinX; pinT := I.pinT
  allRoot := I.rootCover
  edges := by intro e he; by_cases ho : e∈I.outside; exacts [mem_union_left _ ho,mem_union_right _ (mem_filter.mpr ⟨he,ho⟩)]
  outer _ := I.outer_ends; inner _ := I.inner_ends hk
  cover := by
    intro x hx; obtain ⟨e,he,hx⟩ := vertex_incident hk hx
    by_cases ho : e∈I.outside
    · have H := I.outer_ends ho; apply mem_union_left; rcases hx with rfl|rfl <;> tauto
    · have H := I.inner_ends hk (e := e) (mem_filter.mpr ⟨he,ho⟩); apply mem_union_right; rcases hx with rfl|rfl <;> tauto

end
end PP.PL.Block
