import Submission.EG184.Pure184Allocate
import Submission.EG184.Boost184

/-! Filling the physical templates in one host, then paying only for the
singleton inventory and a subgraph of the cheap bank. -/
open SimpleGraph
open scoped Classical
namespace EG184Work.Pure184
open CycleJobs184 LinkSupply184
variable {V J : Type*} [Fintype V] [Fintype J] {g : ℕ}

theorem split_cost {G H : SimpleGraph V} (h : H ≤ G) : cost G ≤ cost (G \ H) + cost H := by
  simpa only [sdiff_bot] using (Boost184.cost_sdiff_trans (G := G) (H := H) (R := ⊥) bot_le h)

theorem paid_batch (R F : SimpleGraph V) (bankSep : Disjoint R.edgeSet F.edgeSet)
    (P : J → Pattern V) (f : V → Fin g) (E : J → Finset (Sym2 V)) (L : Finset (Sym2 V))
    {K ℓ σ r C : ℕ} (fits : ∀ j, (P j).Fits f (hot F r) (E j) K)
    (sep : Pairwise fun i j ↦ Disjoint (E i) (E j)) (sub : ∀ j, E j ⊆ F.edgeFinset)
    (cover : F.edgeFinset ⊆ (Finset.univ.biUnion E) ∪ L)
    (a : Allocation R (req P f) (target P (hot F r)) ℓ σ (2*r)) (cheap : ∀ J ≤ R, cost J ≤ C) :
    cost (F ⊔ R) ≤ Fintype.card J + L.card + C := by
  classical
  let G := F ⊔ R
  have hR : R ≤ G := le_sup_right
  have hF : F ≤ G := le_sup_left
  let q := req P f
  let path (j : J) (i : (P j).gaps) := (a.path ⟨j,i⟩).mapLe hR
  have he (j : J) (i : (P j).gaps) : (path j i).edgeSet = (a.path ⟨j,i⟩).edgeSet := Walk.edgeSet_mapLe_eq_edgeSet ..
  have hs (j : J) (i : (P j).gaps) : (path j i).support = (a.path ⟨j,i⟩).support := Walk.support_mapLe_eq_support ..
  have interior' (j : J) (i : (P j).gaps) {v : V} (hv : v ∈ CycleJobs184.interior (path j i)) : v ∈ a.interior ⟨j,i⟩ := by
    apply a.mem_interior.mpr; refine ⟨hs j i ▸ hv.1,fun hm ↦ ?_⟩
    exact (Request.mem_ends.mp hm).elim hv.2.1 hv.2.2
  let fill (j : J) : Filling G (P j).T (P j).gaps := {
    ordinary := fun i ↦ hF (mem_edgeFinset.mp (sub j (((fits j).ordinary _).mp ⟨i.val,i.prop,rfl⟩)))
    route := path j
    simple := fun i ↦ (a.good ⟨j,i⟩).simple.mapLe hR
    avoid := fun i ↦ Set.disjoint_left.mpr fun v hv ⟨t,ht⟩ ↦
      Finset.disjoint_left.mp (a.avoids ⟨j,i⟩) (interior' j i hv)
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,ht⟩))
    separate := fun i k hn ↦ Set.disjoint_left.mpr fun v hv hw ↦
      Finset.disjoint_left.mp (a.interior_disjoint (i := ⟨j,i⟩) (j := ⟨j,k⟩) (fun eq ↦ hn (Sigma.mk.inj_iff.mp eq).2.eq) rfl)
        (interior' j i hv) (List.mem_toFinset.mpr (hs j k ▸ hw.1)) }
  let job (j : J) : Job G := ⟨(P j).T,(fill j).leg,(fill j).privateLegs, .inl (by
    rw [← length_cyclicWalk]; exact (fits j).three.trans (arity_le_length (P j).T.two_le _))⟩
  have used (j : J) (e : Sym2 V) : e ∈ (job j).used ↔ e ∈ E j ∨ ∃ i : (P j).gaps, e ∈ (a.path ⟨j,i⟩).edges := by
    change e ∈ (⋃ i, ((fill j).leg i).edgeSet) ↔ _
    rw [(fill j).iUnion_edgeSet_leg,Filling.used,Set.mem_union, Set.mem_iUnion]
    have ord := (fits j).ordinary e
    constructor
    · rintro (⟨i,hi⟩|⟨i,hi⟩)
      · exact .inr ⟨i, (he j i ▸ hi : e ∈ (a.path ⟨j,i⟩).edgeSet)⟩
      · exact .inl (ord.mp ⟨i,i.prop,hi⟩)
    · rintro (ho|⟨i,hi⟩)
      · obtain ⟨t,ht,eq⟩ := ord.mpr ho; exact .inr ⟨⟨t,ht⟩,eq⟩
      · exact .inl ⟨i, (he j i).symm ▸ (hi : e ∈ (a.path ⟨j,i⟩).edgeSet)⟩
  have separate : Pairwise fun i j ↦ Disjoint (job i).used (job j).used := by
    intro i j ne; apply Set.disjoint_left.mpr; intro e hi hj
    rcases (used i e).mp hi with hE | ⟨u,hu⟩ <;> rcases (used j e).mp hj with hE' | ⟨w,hw⟩
    · exact Finset.disjoint_left.mp (sep ne) hE hE'
    · exact Set.disjoint_left.mp bankSep ((a.path ⟨j,w⟩).edges_subset_edgeSet hw) (mem_edgeFinset.mp (sub i hE))
    · exact Set.disjoint_left.mp bankSep ((a.path ⟨i,u⟩).edges_subset_edgeSet hu) (mem_edgeFinset.mp (sub j hE'))
    · exact List.disjoint_left.mp (a.edge_disjoint (fun eq ↦ ne (congrArg Sigma.fst eq))) hu hw
  let Z := G.deleteEdges (⋃ j, (job j).used)
  have pack : cost G ≤ Fintype.card J + cost Z := cost_le_jobs_add_cost_deleteEdges job separate
  let W := Z ⊓ R
  have small : (Z \ W).edgeFinset ⊆ L := by
    intro e hm
    obtain ⟨hz,hw⟩ := (edgeSet_sdiff Z W ▸ mem_edgeFinset.mp hm : e ∈ Z.edgeSet \ W.edgeSet)
    have hz' : e ∈ G.edgeSet \ ⋃ j, (job j).used := (edgeSet_deleteEdges ..) ▸ hz
    have notR : e ∉ R.edgeSet := fun hr ↦ hw ((edgeSet_inf Z R).symm ▸ (And.intro hz hr : e ∈ Z.edgeSet ∩ R.edgeSet))
    have hf : e ∈ F.edgeSet := ((edgeSet_sup F R ▸ hz'.1) : e ∈ F.edgeSet ∪ R.edgeSet).resolve_right notR
    rcases Finset.mem_union.mp (cover (mem_edgeFinset.mpr hf)) with h|h
    · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
      exact (hz'.2 (Set.mem_iUnion.mpr ⟨j,(used j e).mpr (.inl hj)⟩)).elim
    · exact h
  have h := split_cost (show W ≤ Z from inf_le_left)
  have hsmall := (cost_le_card_edgeFinset (Z \ W)).trans (Finset.card_le_card small)
  have hcheap := cheap W inf_le_right
  dsimp only [G] at pack; omega

end EG184Work.Pure184
