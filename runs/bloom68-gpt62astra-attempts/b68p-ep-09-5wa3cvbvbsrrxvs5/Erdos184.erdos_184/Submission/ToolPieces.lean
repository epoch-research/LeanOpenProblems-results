import Submission.Cost
import Submission.Classification

/-! Exact, unordered edge blocks for the minimum cycle/single-edge cost. -/
namespace EG
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V I : Type*} {G H : SimpleGraph V} {T : Finset (Sym2 V)}

/-- A single actual edge, or exactly the edges of a vertex-simple cycle. Chords
of the cycle in the ambient graph are not purchased. -/
def PointPiece (G : SimpleGraph V) (T : Finset (Sym2 V)) : Prop :=
  (∃ e ∈ G.edgeSet, T = {e}) ∨ ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ T = p.edges.toFinset

theorem PointPiece.subset (h : PointPiece G T) : (T : Set (Sym2 V)) ⊆ G.edgeSet := by
  rcases h with ⟨e,he,rfl⟩ | ⟨v,p,_,rfl⟩
  · simpa using he
  · exact fun _ he ↦ p.edges_subset_edgeSet (List.mem_toFinset.mp he)

theorem PointPiece.nonempty (h : PointPiece G T) : T.Nonempty := by
  rcases h with ⟨_,_,rfl⟩ | ⟨v,p,hp,rfl⟩
  · exact singleton_nonempty _
  · exact ⟨s(v,p.snd),List.mem_toFinset.mpr (p.mem_edges_toSubgraph.mp (p.toSubgraph_adj_snd hp.not_nil))⟩

/-- Changing the ambient graph is valid if *the whole block* survives. -/
theorem PointPiece.transfer (h : PointPiece G T) (sub : ↑T ⊆ H.edgeSet) : PointPiece H T := by
  rcases h with ⟨e,_,rfl⟩ | ⟨v,p,hp,rfl⟩
  · exact Or.inl ⟨e,sub (mem_singleton_self e),rfl⟩
  · let hE : ∀ e ∈ p.edges, e ∈ H.edgeSet := fun _ he ↦ sub (List.mem_toFinset.mpr he)
    exact Or.inr ⟨v,p.transfer H hE,hp.transfer _,by rw [Walk.edges_transfer]⟩

theorem PointPiece.mono (h : PointPiece G T) (sub : G ≤ H) : PointPiece H T :=
  h.transfer (h.subset.trans (edgeSet_mono sub))

variable [Fintype V]

theorem pointPiece_iff_subgraph : PointPiece G T ↔
    ∃ K : G.Subgraph, E184Base.IsCycleOrEdge K.coe ∧ K.edgeSet = ↑T := by
  constructor
  · rintro (⟨e,he,rfl⟩ | ⟨v,p,hp,rfl⟩)
    · induction e using Sym2.ind with
      | h a b =>
        have eq := edgeSet_subgraphOfAdj he
        exact ⟨_, (Audit184.piece_iff_ambient_cycle_or_edge _).2 (Or.inr ⟨_,eq⟩), by simpa using eq⟩
    · exact ⟨_,(Audit184.piece_iff_ambient_cycle_or_edge _).2 (Or.inl ⟨v,p,hp,rfl⟩),
        by rw [Walk.edgeSet_toSubgraph,List.coe_toFinset]; rfl⟩
  · rintro ⟨K,hK,eq⟩
    rcases (Audit184.piece_iff_ambient_cycle_or_edge _).1 hK with ⟨v,p,hp,rfl⟩ | ⟨e,he⟩
    · exact Or.inr ⟨v,p,hp,coe_injective (by rw [← eq, Walk.edgeSet_toSubgraph,List.coe_toFinset]; rfl)⟩
    · exact Or.inl ⟨e,K.edgeSet_subset (by simp [he]),coe_injective (by simp [← eq, he])⟩

/-- Purchase an indexed exact partition; the index type need not be `Fin k`. -/
theorem q_le_of_pointPieces [Fintype I] (T : I → Finset (Sym2 V)) (legal : ∀ i, PointPiece G (T i))
    (hd : Pairwise (fun i j ↦ Disjoint (T i) (T j))) (cover : univ.biUnion T = G.edgeFinset) :
    q G ≤ Fintype.card I := by
  classical
  choose K ok ed using fun i ↦ pointPiece_iff_subgraph.mp (legal i)
  refine q_le_of_fits ⟨univ.image K,?_,(Audit184.decomposition_iff_unique _).2 ?_,?_⟩
  · rintro P hP; obtain ⟨i,_,rfl⟩ := mem_image.mp hP; exact ok i
  · intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (cover ▸ mem_edgeFinset.mpr he)
    refine ⟨K i, ⟨mem_image_of_mem _ (mem_univ _), (ed i).symm ▸ hi⟩, ?_⟩
    rintro P ⟨hP,heP⟩; obtain ⟨j,_,rfl⟩ := mem_image.mp hP
    exact congrArg K (by_contra fun h ↦ disjoint_left.mp (hd h) (show e ∈ (↑(T j) : Set _) from (ed j) ▸ heP) hi)
  · exact_mod_cast (card_image_le.trans_eq card_univ : (univ.image K).card ≤ Fintype.card I)

/-- `q` is exactly the minimum number of disjoint valid unordered edge-finsets
with union the entire edge finset. -/
theorem q_le_iff_pointPieces {k : ℕ} : q G ≤ k ↔ ∃ P : Finset (Finset (Sym2 V)),
    P.card ≤ k ∧ (∀ T ∈ P, PointPiece G T) ∧ (P : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧
    P.biUnion id = G.edgeFinset := by
  classical
  constructor
  · intro hk
    obtain ⟨D,ok,dec,size⟩ := fits_q G
    let t (K : G.Subgraph) := K.edgeSet.toFinset
    have ed (K : G.Subgraph) : (↑(t K) : Set _) = K.edgeSet := Set.coe_toFinset _
    refine ⟨D.image t,card_image_le.trans ((show D.card ≤ q G by exact_mod_cast size).trans hk),?_,?_,?_⟩
    · intro T hT; obtain ⟨K,hK,rfl⟩ := mem_image.mp hT
      exact pointPiece_iff_subgraph.mpr ⟨K,ok K hK,(ed K).symm⟩
    · intro T hT U hU hne
      obtain ⟨K,hK,rfl⟩ := mem_image.mp hT; obtain ⟨L,hL,rfl⟩ := mem_image.mp hU
      exact disjoint_left.mpr fun e he he' ↦ Set.disjoint_left.mp (dec.1 hK hL (fun h ↦ hne (congrArg t h)))
        (Set.mem_toFinset.mp he) (Set.mem_toFinset.mp he')
    · ext e; simp only [mem_biUnion, mem_image, id_eq, mem_edgeFinset]
      constructor
      · rintro ⟨_,⟨K,_,rfl⟩,he⟩; exact K.edgeSet_subset ((ed K) ▸ he)
      · intro he
        obtain ⟨K,⟨hK,heK⟩,_⟩ := (Audit184.decomposition_iff_unique _).mp dec e he
        exact ⟨t K,⟨K,hK,rfl⟩,Set.mem_toFinset.mpr heK⟩
  · rintro ⟨P,size,legal,hd,cover⟩
    have h := q_le_of_pointPieces (G := G) (fun i : P ↦ i.val) (fun i ↦ legal _ i.property)
      (fun i j hij ↦ hd i.property j.property (fun h ↦ hij (Subtype.ext h))) (by
        change P.attach.biUnion (fun i ↦ id i.val) = _
        rwa [attach_biUnion])
    exact (by simpa using h : q G ≤ P.card).trans size

/-- A cost-minimizing partition, given by its edge blocks. -/
theorem exists_pointPieces (G : SimpleGraph V) : ∃ P : Finset (Finset (Sym2 V)),
    P.card = q G ∧ (∀ T ∈ P, PointPiece G T) ∧ (P : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧
    P.biUnion id = G.edgeFinset := by
  obtain ⟨P,sz,ok,sep,cov⟩ := q_le_iff_pointPieces.mp (le_refl (q G))
  exact ⟨P,sz.antisymm (q_le_iff_pointPieces.mpr ⟨P,le_rfl,ok,sep,cov⟩),ok,sep,cov⟩

/-- Subadditivity for an edge-disjoint graph union on a common vertex type. -/
theorem q_add {K L : SimpleGraph V} (h : Disjoint K L) : q (K ⊔ L) ≤ q K + q L := by
  simpa only [h.sup_sdiff_cancel_left] using (q_split (le_sup_left : K ≤ K ⊔ L))

/-- Buy the indicated disjoint pieces now and leave their exact relative complement. -/
theorem q_purchase [Fintype I] (T : I → Finset (Sym2 V)) (legal : ∀ i, PointPiece G (T i))
    (hd : Pairwise (fun i j ↦ Disjoint (T i) (T j))) :
    q G ≤ Fintype.card I + q (G.deleteEdges (univ.biUnion T)) := by
  classical
  let E := univ.biUnion T
  let K := fromEdgeSet (E : Set (Sym2 V))
  have sub : ↑E ⊆ G.edgeSet := by
    intro e he; obtain ⟨i,_,hi⟩ := mem_biUnion.mp he; exact (legal i).subset hi
  have eK : K.edgeSet = ↑E := by
    dsimp only [K]; rw [edgeSet_fromEdgeSet,sdiff_eq_left]; exact Set.disjoint_left.mpr fun _ he ↦
      G.edgeSet_subset_compl_diagSet (sub he)
  have ok (i : I) := (legal i).transfer (H := K) (eK.symm ▸ (show ↑(T i) ⊆ (E : Set (Sym2 V)) from
    fun e he ↦ mem_biUnion.mpr ⟨i,mem_univ i,he⟩))
  have cost := q_le_of_pointPieces T ok hd (Finset.coe_injective (by rw [coe_edgeFinset,eK]))
  exact (q_split (show K ≤ G from edgeSet_subset_edgeSet.mp (eK.symm ▸ sub))).trans (Nat.add_le_add_right cost _)

end
end EG
