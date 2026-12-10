import Submission.Light.PLGraft
import Submission.Light.PLStart

/-! # Terminal-piece geometry and its packing constructor -/
namespace PP.PL
open Finset
noncomputable section
open Classical

structure Tail (T U : Page) where
  g : ℕ
  l : ℕ
  pos : ℕ → Pos
  gU : g∈U.hubs
  gT : g∈T.hubs
  len : 0 < l
  start : pos 0=.hub g
  inj : ∀ i ≤ l, ∀ j ≤ l, pos i=pos j → i=j
  outside : ∀ i, 0 < i → i ≤ l → pos i∉U.vertices
  roots : ∀ i ≤ l, (pos i).Root ↔ i=l
  verts : ∀ x∈T.vertices, x∈U.vertices ∨ ∃ i ≤ l, pos i=x
  edges : ∀ e∈T.edges, (e∈U.edges ∧ e.1∈U.vertices ∧ e.2∈U.vertices) ∨
    ∃ s < l, e=(pos s,pos (s+1))

structure Segment {V : Type} (G : SimpleGraph V) (l : ℕ) (x y : V) (F : Finset V) where
  p : ℕ → V
  start : p 0=x
  stop : p l=y
  edge : ∀ i < l, G.Adj (p i) (p (i+1))
  inj : ∀ i ≤ l, ∀ j ≤ l, p i=p j → i=j
  fresh : ∀ i, 0 < i → i < l → p i∉F

variable {T U : Page} (D : Tail T U)

def Tail.A := U.vertices ∪ {D.pos D.l}
def Tail.M := (range (D.l+1)).image D.pos

private def Tail.idx (p : Pos) := if h : ∃ i≤D.l, D.pos i=p then h.choose else 0
private theorem Tail.idx_pos {s : ℕ} (hs : s≤D.l) : D.idx (D.pos s)=s := by
  have ex : ∃ i≤D.l, D.pos i=D.pos s := ⟨s,hs,rfl⟩
  simp only [Tail.idx,dif_pos ex]; exact D.inj _ ex.choose_spec.1 s hs ex.choose_spec.2

lemma hub_vertex {S : Page} {g : ℕ} (hg : g∈S.hubs) : Pos.hub g∈S.vertices :=
  mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hg))

/-- The same g is used for orientation, attachment, and the private-leaf port;
no assumption that g is the first hub of U. Paths may be based on different
references sharing a suffix, with only their *realizations* made disjoint. -/
theorem Tail.glue (hk : 0<T.k) {V : Type} {G : SimpleGraph V} {col : V→Bool} {t : ℕ} {b : Bool}
    (hc : Proper G col) (f : Fin t → Pos → V) (hf : Fits U t G f) (y : V)
    (hav : ∀ i x, x∈U.vertices → f i x ≠ y)
    (hc' : ∀ i, col (f i (.hub D.g))=flipN (depth T (.hub D.g)) b)
    (path : ∀ i (F : Finset V), F.card ≤ t*(D.A.card+T.vertices.card)+D.A.card →
      Nonempty (Segment G D.l (f i (.hub D.g)) y F)) : Oriented T t G col b := by
  let root := D.pos D.l
  let A := D.A
  let M := D.M
  let val := join U.vertices f (fun _ _ => y)
  have nr : root∉U.vertices := D.outside _ D.len le_rfl
  have hv x (hx : x∈U.vertices) : x∈A := mem_union_left _ hx
  have hroot : root∈A := mem_union_right _ (mem_singleton_self _)
  have old i x (hx : x∈U.vertices) : val i x=f i x := if_pos hx
  have last i : val i root=y := if_neg nr
  have inner s (hs : s≤D.l) : D.pos s∈M := mem_image_of_mem _ (mem_range.mpr (by omega))
  have indices x (hx : x∈M) : ∃ s≤D.l, D.pos s=x := by obtain ⟨s,hs,rfl⟩ := mem_image.mp hx; exact ⟨s,Nat.lt_succ_iff.mp (mem_range.mp hs),rfl⟩
  have hgU := hub_vertex D.gU
  apply graft hk hc A M val
  · exact honest_join hf.2 (honest_roots (fun p hp => (mem_singleton.mp hp) ▸ ((D.roots _ le_rfl).mpr rfl)) (by intro x hx p hp _; simp only [mem_coe,mem_singleton] at hx hp; exact hx.trans hp.symm))
      (disjoint_singleton_right.mpr nr) (fun i _ x hx _ _ => hav i x hx)
  · intro x hx; rcases D.verts x hx with h|⟨s,hs,rfl⟩
    · exact mem_union_left _ (hv _ h)
    · exact mem_union_right _ (inner _ hs)
  · intro x hx hr; rcases D.verts x hx with h|⟨s,hs,rfl⟩
    · exact hv _ h
    · exact (D.roots s hs |>.mp hr) ▸ hroot
  · exact ⟨.hub D.g,hub_vertex D.gT,hv _ hgU,fun i => (congrArg col (old i _ hgU)).trans (hc' i)⟩
  intro i F hF
  obtain ⟨p⟩ := path i F hF
  let g x := p.p (D.idx x)
  have atp s (hs : s≤D.l) : g (D.pos s)=p.p s := congrArg p.p (D.idx_pos hs)
  refine ⟨g,?_,?_,?_,?_⟩
  · intro x hx y hy he; obtain ⟨a,ha,rfl⟩ := indices x hx; obtain ⟨b,hb,rfl⟩ := indices y hy
    rw [atp _ ha,atp _ hb] at he; exact congrArg D.pos (p.inj _ ha _ hb he)
  · intro x hx hA; obtain ⟨s,hs,rfl⟩ := indices x hx
    rcases mem_union.mp hA with hu|hr
    · have he : s=0 := by by_contra! h; exact D.outside s (by omega) hs hu
      subst s; rw [atp _ hs,D.start,old _ _ hgU,p.start]
    · have h : D.pos s=root := mem_singleton.mp hr
      have he := D.inj s hs _ le_rfl h
      subst s; rw [atp _ le_rfl,p.stop,last]
  · intro x hx hA; obtain ⟨s,hs,rfl⟩ := indices x hx
    rw [atp _ hs]; apply p.fresh
    · by_contra! h; exact hA (by rw [show s=0 by omega,D.start]; exact hv _ hgU)
    · by_contra! h; exact hA ((show s=D.l by omega) ▸ hroot)
  · intro e he; rcases D.edges e he with ⟨he,h1,h2⟩|⟨s,hs,rfl⟩
    · exact Or.inl ⟨hv _ h1,hv _ h2,by rw [old _ _ h1,old _ _ h2]; exact hf.1 i e he⟩
    · exact Or.inr ⟨inner _ hs.le,inner _ hs,by change G.Adj (g _) (g _); rw [atp _ hs.le,atp _ hs]; exact p.edge s hs⟩

end
end PP.PL
