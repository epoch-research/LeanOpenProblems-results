import Submission.Light.PLRows
import Submission.Light.PLTint

/-! # The canonical growing order for the full labelled page -/
namespace PP.PL
open Finset
noncomputable section
open Classical

def parent (T : Page) : Pos→Pos
  | .hub i => (Link.spine (i-1)).atPos T.k (T.k-1)
  | .direct i => .hub i
  | .tip i j => (Link.arm i j).atPos T.k (T.k-1)
  | .mid l s => l.atPos T.k (s-1)

lemma edge_parent {T : Page} (hk : 2≤T.k) {e : Pos×Pos} (he : e∈T.edges) :
    parent T e.2=e.1 ∧ e.2≠.hub T.lo := by
  rcases mem_union.mp he with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h; simp [parent]
  · obtain ⟨l,hl,hh⟩ := mem_biUnion.mp h; obtain ⟨s,hs,rfl⟩ := mem_image.mp hh; have h := mem_range.mp hs
    by_cases he : s+1=T.k
    · have eq : s=T.k-1 := by omega
      simp only [he,at_last l (by omega : 0<T.k)]
      cases l with
      | arm i j => simp [parent,eq]
      | spine i => have hh := (has_spine ..).mp hl; simp [parent,eq]; omega
    · have hh : l.atPos T.k (s+1)=.mid l (s+1) := by simp [Link.atPos,he]
      simp [hh,parent]

lemma parent_earlier {T : Page} (hk : 2≤T.k) {x : Pos} (hv : x∈T.vertices) (hn : x≠.hub T.lo) :
    parent T x∈T.vertices ∧ depth T (parent T x)<depth T x := by
  have hk1 : T.k-1≠0 := by omega
  have hk2 : T.k-1≠T.k := by omega
  cases x with
  | hub i =>
    have hi := mem_Ico.mp ((has_hub ..).mp hv); have he : i≠T.lo := by simpa using hn
    have hl : Link.spine (i-1)∈T.links := (has_spine ..).mpr ⟨by omega,by omega⟩
    refine ⟨page_at_pos hl (Nat.sub_le ..),?_⟩
    simp only [parent,Link.atPos,if_neg hk1,if_neg hk2,depth,hubDepth]
    rw [show i-T.lo=(i-1-T.lo)+1 by omega,Nat.succ_mul]; omega
  | direct i => simpa [parent,depth] using hv
  | tip i j =>
    have hl := (has_arm T i j).mpr ((has_tip ..).mp hv)
    exact ⟨page_at_pos hl (Nat.sub_le ..),by simp [parent,Link.atPos,hk1,hk2,depth]; omega⟩
  | mid l s =>
    obtain ⟨hl,hs,hs'⟩ := (has_mid ..).mp hv
    refine ⟨page_at_pos hl (by omega : s-1≤T.k),?_⟩
    cases l <;> by_cases he : s-1=0 <;> simp [parent,Link.atPos,he,show s-1≠T.k by omega,depth] <;> omega

lemma card_links (T : Page) : T.links.card=T.p := by
  let A := (Ico T.lo (T.hi-1)).image Link.spine
  let B i := (range (T.m i)).image (Link.arm i)
  have he : Disjoint A (T.hubs.biUnion B) := disjoint_left.mpr (by
    intro x hx hy; obtain ⟨_,_,rfl⟩ := mem_image.mp hx; obtain ⟨_,_,hh⟩ := mem_biUnion.mp hy; obtain ⟨_,_,he⟩ := mem_image.mp hh; cases he)
  have hd : (T.hubs:Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hn; apply disjoint_left.mpr; intro x hx hy; obtain ⟨_,_,rfl⟩ := mem_image.mp hx; obtain ⟨_,_,he⟩ := mem_image.mp hy; exact hn (Link.arm.inj he).1.symm
  have ha : A.card=T.hi-1-T.lo := by dsimp [A]; rw [card_image_of_injective _ (fun _ _ h => Link.spine.inj h),Nat.card_Ico]
  have hb i : (B i).card=T.m i := by dsimp [B]; rw [card_image_of_injective _ (fun _ _ h => (Link.arm.inj h).2),card_range]
  change (A∪T.hubs.biUnion B).card=_; rw [card_union_of_disjoint he,card_biUnion hd,ha,Page.p]; simp_rw [hb]; omega

lemma size_page {T : Page} (ht : T.lo<T.hi) (hk : 0<T.k) : T.vertices.card=T.e+1 := by
  have he : Disjoint T.roots T.interiors := disjoint_left.mpr (by
    intro x hx hy; have h := memroots_root hx; cases x <;> simp_all [Page.interiors])
  let A := T.hubs.image Pos.hub
  let B l := (Ico 1 T.k).image (Pos.mid l)
  have he' : Disjoint A (T.links.biUnion B) := disjoint_left.mpr (by
    intro x hx hy; obtain ⟨_,_,rfl⟩ := mem_image.mp hx; obtain ⟨_,_,hh⟩ := mem_biUnion.mp hy; obtain ⟨_,_,he⟩ := mem_image.mp hh; cases he)
  have hd : (T.links:Set Link).PairwiseDisjoint B := by
    intro i _ j _ hn; apply disjoint_left.mpr; intro x hx hy; obtain ⟨_,_,rfl⟩ := mem_image.mp hx; obtain ⟨_,_,he⟩ := mem_image.mp hy; exact hn (Pos.mid.inj he).1.symm
  have ha : A.card=T.hi-T.lo := by dsimp [A]; rw [card_image_of_injective _ (fun _ _ h => Pos.hub.inj h),Page.hubs,Nat.card_Ico]
  have hb l : (B l).card=T.k-1 := by dsimp [B]; rw [card_image_of_injective _ (fun _ _ h => (Pos.mid.inj h).2),Nat.card_Ico]
  rw [Page.vertices,card_union_of_disjoint he,card_roots T ht]; change _+(A∪T.links.biUnion B).card=_
  rw [card_union_of_disjoint he',card_biUnion hd,ha,Page.e]; simp_rw [hb]; rw [sum_const,nsmul_eq_mul,card_links]
  have H := congrArg (T.p*·) (Nat.sub_add_cancel (show 1≤T.k from hk)); nlinarith only [H]

end
end PP.PL
