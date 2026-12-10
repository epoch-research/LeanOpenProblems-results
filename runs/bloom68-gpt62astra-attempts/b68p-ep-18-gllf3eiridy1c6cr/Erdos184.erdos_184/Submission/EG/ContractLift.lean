import Submission.EG.ContractVisit

/-! Expanding one branch in an arbitrary quotient cover. The only extra edges
are those of the simultaneous routes for the pieces that visit this branch. -/

namespace EG.Contract
open Finset

theorem expand_one {S g Y : Vs} {B J : Ed} {p d k : ℕ} {a : ℕ → ℕ}
    (hd : Disjoint S g) (hp : p ∈ g) (hB : On S B) (hY : Y ⊆ S)
    (ha : ∀ y ∈ Y, a y ∈ g) (hcap : ∀ x ∈ g, (Y.filter fun y => a y = x).card ≤ d)
    (route : Routable g (inside J g) d) (cover : Covers (B ∪ star Y (fun _ => p)) k) :
    ∃ used ⊆ inside J g, Covers ((B ∪ star Y a) ∪ used) k := by
  classical
  obtain ⟨D,hpiece,hapart,hunion,hk⟩ := cover
  have sub (c) (hc : c ∈ D) : c ⊆ B ∪ star Y (fun _ => p) :=
    hunion ▸ subset_biUnion_of_mem id hc
  have hn : p ∉ S := fun h => disjoint_left.mp hd h hp
  let I := D.filter (Visits p Y)
  have visiting (c) (hc : c ∈ I) := cut_visit hn hB hY (hpiece c (mem_filter.mp hc).1)
    (sub c (mem_filter.mp hc).1) (mem_filter.mp hc).2
  choose! u v t cut using visiting
  have ihd : (I : Set Ed).PairwiseDisjoint id := by
    intro c hc j hj hne
    exact hapart (mem_filter.mp hc).1 (mem_filter.mp hj).1 hne
  obtain ⟨q,hq,hdis⟩ := route I (fun c => a (v c)) (fun c => a (u c))
    (fun c hc => ⟨ha _ (cut c hc).right,ha _ (cut c hc).left⟩)
    (fun x hx => (visit_load cut ihd a x).trans (hcap x hx))
  -- A nonvisiting piece (in particular a singleton) receives no internal edges.
  let join (c : Ed) : Ed := if c ∈ I then pedges (q c) else ∅
  have jsub (c : Ed) : join c ⊆ inside J g := by
    by_cases hi : c ∈ I
    · simpa only [join,if_pos hi] using (hq c hi).2.2.2.2
    · simp [join,hi]
  have jdis : (D : Set Ed).PairwiseDisjoint join := by
    intro c hc j hj hn
    change Disjoint (join c) (join j)
    by_cases h : c ∈ I <;> by_cases h' : j ∈ I <;> simp [join,h,h']
    exact hdis h h' hn
  have pieces (c) (hc : c ∈ D) : Piece (c.image (pull p a) ∪ join c) := by
    by_cases hi : c ∈ I
    · simpa only [join,if_pos hi] using (cut c hi).splice a hd hn hB (hq c hi)
    · have hv : ¬ Visits p Y c := fun h => hi (mem_filter.mpr ⟨hc,h⟩)
      simpa only [join,if_neg hi,union_empty] using no_visit_piece a hn hB (hpiece c hc) (sub c hc) hv
  -- Physical representatives belong to a pool disjoint from all route edges.
  have psub (c) (hc : c ∈ D) : c.image (pull p a) ⊆ B ∪ star Y a :=
    image_pull_all (Y := Y) a hn hB ▸ image_subset_image (sub c hc)
  have pdis : (D : Set Ed).PairwiseDisjoint (fun c => c.image (pull p a)) := by
    intro c hc j hj hne
    refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    obtain ⟨f',hf',heq⟩ := mem_image.mp he'
    have hff := injOn_pull hd hp hY ha hB (sub j hj hf') (sub c hc hf) heq
    exact disjoint_left.mp (hapart hc hj hne) hf (hff ▸ hf')
  have sep : Disjoint (B ∪ star Y a) (inside J g) := disjoint_pool hd hY hB
  have dis : (D : Set Ed).PairwiseDisjoint (fun c => c.image (pull p a) ∪ join c) := by
    intro c hc j hj hne
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨pdis hc hj hne,sep.mono (psub c hc) (jsub j)⟩,
      disjoint_union_right.mpr ⟨sep.symm.mono (jsub c) (psub j hj),jdis hc hj hne⟩⟩
  have phys : D.biUnion (fun c => c.image (pull p a)) = B ∪ star Y a := calc
    _ = (D.biUnion id).image (pull p a) := biUnion_image.symm
    _ = _ := by rw [hunion,image_pull_all a hn hB]
  refine ⟨D.biUnion join,biUnion_subset.mpr (fun c _ => jsub c),?_⟩
  have lift := (covers_of_pieces D _ pieces dis).mono hk
  rwa [biUnion_union,phys] at lift

end EG.Contract
