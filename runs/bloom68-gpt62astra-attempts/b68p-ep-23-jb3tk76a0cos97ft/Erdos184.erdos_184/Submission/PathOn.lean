import Submission.Layout

/-! Linear path partition of a prescribed edge set, charging only the chosen vertex set. -/
noncomputable section
open scoped Classical
open SimpleGraph ErdosGallaiPathPartition
namespace EG
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem paths_on (U : Finset V) (E : ES V) (he : ∀ e ∈ E, e ∈ G.edgeSet)
    (hu : ∀ e ∈ E, ∀ x ∈ e, x ∈ U) :
    ∃ P : Finset (PathPiece G), (∀ p ∈ P, p.edgeSet.Nonempty) ∧
      (P : Set (PathPiece G)).PairwiseDisjoint PathPiece.edgeSet ∧ P.biUnion PathE = E ∧
      (∀ p ∈ P, ∀ x ∈ p.walk.support, x ∈ U) ∧ P.card ≤ 2 * U.card := by
  let K := fromEdgeSet (E : Set (Sym2 V))
  let J := K.induce (U : Set V)
  let f : J →g G := ⟨Subtype.val, fun {x y} h => he s((x:V),(y:V)) h.1⟩
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨D, hn, hd, hc, hb⟩ := exists_path_partition J
  let g (p : PathPiece J) : PathPiece G := ⟨_, _, p.walk.map f, p.isPath.map hf⟩
  have hg (p : PathPiece J) : (g p).edgeSet = Sym2.map f '' p.edgeSet := p.walk.edgeSet_map f
  refine ⟨D.image g, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨p,hdp,rfl⟩ := Finset.mem_image.mp hp
    rw [hg]; exact (hn p hdp).image _
  · intro p hp q hq hne
    obtain ⟨p,hdp,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q,hdq,rfl⟩ := Finset.mem_image.mp hq
    change Disjoint (g p).edgeSet (g q).edgeSet
    rw [hg,hg]
    exact (Set.disjoint_image_iff (Sym2.map.injective hf)).mpr (hd hdp hdq (fun h => hne (congrArg g h)))
  · ext e
    constructor
    · intro h
      obtain ⟨p, hp, hep⟩ := Finset.mem_biUnion.mp h
      obtain ⟨p,hdp,rfl⟩ := Finset.mem_image.mp hp
      have : e ∈ (g p).edgeSet := List.mem_toFinset.mp hep
      rw [hg] at this
      obtain ⟨v, hv, rfl⟩ := this
      have hJ := p.walk.edges_subset_edgeSet hv
      induction v using Sym2.ind with | h x y => exact hJ.1
    · induction e using Sym2.ind with | h x y =>
      intro h
      let a : U := ⟨x,hu _ h x (by simp)⟩
      let b : U := ⟨y,hu _ h y (by simp)⟩
      have hxy : G.Adj x y := he _ h
      have hm : s(a,b) ∈ J.edgeSet := ⟨h, hxy.ne⟩
      rw [← hc] at hm
      obtain ⟨p,hp,hpp⟩ := Set.mem_iUnion₂.mp hm
      refine Finset.mem_biUnion.mpr ⟨g p, Finset.mem_image_of_mem _ hp, List.mem_toFinset.mpr ?_⟩
      change s(x,y) ∈ (g p).edgeSet
      rw [hg]
      exact ⟨_, hpp, rfl⟩
  · intro p hp
    obtain ⟨p,hdp,rfl⟩ := Finset.mem_image.mp hp
    intro x hx
    change x ∈ (p.walk.map f).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact t.property
  · simpa using Finset.card_image_le.trans hb
end EG
