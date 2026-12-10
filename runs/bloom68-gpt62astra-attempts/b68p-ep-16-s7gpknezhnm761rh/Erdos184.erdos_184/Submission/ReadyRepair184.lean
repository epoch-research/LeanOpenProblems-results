import Submission.ReadyFamily184
import Submission.RoughBand184

/-! Pair the repair graph across disjoint active sides. All centers belong to
the already excluded side; only vertices of the other side can become ends. -/
namespace EG184.Readying
set_option linter.style.openClassical false
open scoped Classical
open RoughBuild (Cross pair_path)
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P}

private theorem repair_one {L R : Finset V} {M : Finset (Sym2 V)} (d : Disjoint L R)
    (hL : L ⊆ active J B.Z P.col) (hR : R ⊆ active J B.Z P.col)
    (sub : M ⊆ mainEdges F) (cross : ∀ x y, s(x,y) ∈ M → Cross L R x y)
    (p : List V) (simpP : p.Nodup) (len : 2 ≤ p.length) (edge : edgeListSet p ⊆ M) :
    ∃ (D : Family F) (K : Finset (Sym2 V)),
      (∀ q ∈ D.rs, ∀ x ∈ q.anchors, x ∈ L) ∧ K ∪ ink D.rs = edgeListSet p ∧ D.rs.length ≤ 1 ∧ K.card ≤ 2 := by
  classical
  obtain ⟨q,K,flag,hword,start,mem,eq,few⟩ := pair_path (some false) (.inr d) cross p len edge
  by_cases hr : q.run = []
  · have emp : q.edges = ∅ := by simp [Ribbon.edges,Ribbon.word,hr,edgeListSet,lineEdges]
    exact ⟨⟨[],by simp,by simp⟩,K,by simp,by simpa [emp] using eq.symm,by simp,few⟩
  have anc : ∀ x ∈ q.anchors, x ∈ L := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact start
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx; exact (mem _ hv).2
  have all : ∀ x ∈ q.word, x ∈ active J B.Z P.col := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx
    · exact hL start
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h.elim (fun e => e ▸ hR (mem a ha).1) (fun e => e ▸ hL (mem a ha).2)
  have good : RibbonOK F q := by
    refine ⟨hr,hword.nodup simpP,fun x hx => hL (anc x hx),fun e he => sub (edge (eq ▸ Finset.mem_union_left _ he)),?_,by simp [flag]⟩
    intro g _ x hx
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp (all x hx)
    refine ⟨(Finset.mem_sdiff.mp hm).2,?_⟩; rw [hc]; cases g <;> decide
  exact ⟨⟨[q],by simpa using good,by simp⟩,K,by simpa using anc,by simpa [Finset.union_comm] using eq.symm,by simp,few⟩

/-- A linear family for exactly the residual graph, not for the entire
induced bipartite graph. This keeps the repair edge-disjoint from pass one. -/
theorem repair_family {L R : Finset V} (M : Finset (Sym2 V)) (d : Disjoint L R)
    (hL : L ⊆ active J B.Z P.col) (hR : R ⊆ active J B.Z P.col)
    (sub : M ⊆ mainEdges F) (cross : ∀ x y, s(x,y) ∈ M → Cross L R x y) :
    ∃ (D : Family F) (K : Finset (Sym2 V)),
      (∀ q ∈ D.rs, ∀ x ∈ q.anchors, x ∈ L) ∧ K ∪ ink D.rs = M ∧ D.rs.length ≤ 2*J.U.card ∧ K.card ≤ 4*J.U.card := by
  classical
  have onM : On M J.U := fun x y he => J.onE x y (RoughBuild.main_sub F (sub he))
  obtain ⟨ps,hp,hd,heq,hl⟩ := linear_paths_two J.U M onM
  have part (p : List V) (h : p ∈ ps) : edgeListSet p ⊆ M := by
    intro e he; rw [← heq]; exact Finset.mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem h),he⟩
  have one := fun p h => repair_one d hL hR sub cross p (hp p h).1 (hp p h).2.1 (part p h)
  rw [← heq]
  clear part heq hp onM
  suffices aux : ∃ (D : Family F) (K : Finset (Sym2 V)), (∀ q ∈ D.rs, ∀ x ∈ q.anchors, x ∈ L) ∧
      K ∪ ink D.rs = used (ps.map edgeListSet) ∧ D.rs.length ≤ ps.length ∧ K.card ≤ 2*ps.length by
    obtain ⟨D,K,a,e,l,n⟩ := aux
    -- The target edge set is restored from the original path partition.
    exact ⟨D,K,a,e,l.trans hl,by omega⟩
  induction ps with
  | nil => exact ⟨⟨[],by simp,by simp⟩,∅,by simp,by simp [used],by simp,by simp⟩
  | cons p ps ih =>
    rw [List.map_cons,List.pairwise_cons] at hd
    have dE : Disjoint (edgeListSet p) (used (ps.map edgeListSet)) := by
      apply Finset.disjoint_left.mpr; intro e he hm
      obtain ⟨s,hs,hes⟩ := Finset.mem_biUnion.mp hm
      exact Finset.disjoint_left.mp (hd.1 s (List.mem_toFinset.mp hs)) he hes
    obtain ⟨A,K,aA,eA,lA,nA⟩ := one p List.mem_cons_self
    obtain ⟨C,E,aC,eC,lC,nC⟩ := ih hd.2 (by simp only [List.length_cons] at hl; omega) (fun q hq => one q (by simp [hq]))
    have dq := disj_append A.disj C.disj (dE.mono (eA ▸ Finset.subset_union_right) (eC ▸ Finset.subset_union_right))
    refine ⟨⟨A.rs++C.rs,fun q h => (List.mem_append.mp h).elim (A.good q) (C.good q),dq⟩,K∪E,?_,?_,?_,?_⟩
    · intro q h; exact (List.mem_append.mp h).elim (aA q) (aC q)
    · change _ ∪ ink (_ ++ _) = _; rw [ink_append]
      rw [show used ((p::ps).map edgeListSet) = edgeListSet p ∪ used (ps.map edgeListSet) by simp [used],← eA,← eC]; ac_rfl
    · change (A.rs++C.rs).length ≤ _; simp only [List.length_append,List.length_cons]; omega
    · have := Finset.card_union_le K E; simp only [List.length_cons]; omega

end EG184.Readying
