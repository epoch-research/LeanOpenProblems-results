import Submission.CtCost

/-! Exact edge-set witnesses with optional empty rows. All nonempty rows transfer to the
graph actually being paid, so ambient unused edges or chords do not enter any part. -/
namespace EG.Ct
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype V] [Fintype I]

def Legal (G : SimpleGraph V) (E : Set (Sym2 V)) :=
  E = ∅ ∨ (∃ e, E = {e}) ∨ ∃ v, ∃ p : G.Walk v v, p.IsCycle ∧ E = p.edgeSet

private theorem make_piece {G H : SimpleGraph V} {E : Set (Sym2 V)} (h : Legal G E)
    (hn : E.Nonempty) (sub : E ⊆ H.edgeSet) :
    ∃ T : H.Subgraph, E184Base.IsCycleOrEdge T.coe ∧ T.edgeSet = E := by
  rcases h with rfl|⟨e,rfl⟩|⟨v,p,hp,rfl⟩
  · exact (Set.not_nonempty_empty hn).elim
  · have he := sub (Set.mem_singleton e)
    induction e using Sym2.ind with
    | h x y =>
      let T := H.subgraphOfAdj he
      have ht : T.edgeSet = {s(x,y)} := edgeSet_subgraphOfAdj he
      exact ⟨T,(Audit184.piece_iff_ambient_cycle_or_edge T).2 (Or.inr ⟨_,ht⟩),ht⟩
  · let q := p.transfer H sub
    exact ⟨q.toSubgraph,(Audit184.piece_iff_ambient_cycle_or_edge _).2 (Or.inl ⟨v,q,hp.transfer _,rfl⟩),
      by ext e; rw [Walk.edgeSet_toSubgraph]; change e ∈ q.edges ↔ e ∈ p.edges; rw [show q.edges = p.edges from Walk.edges_transfer p _]⟩

theorem price {G H : SimpleGraph V} (S : I → Set (Sym2 V)) (legal : ∀ i, Legal G (S i))
    (cover : ∀ e, e ∈ H.edgeSet ↔ ∃ i, e ∈ S i)
    (uniq : ∀ i j e, e ∈ S i → e ∈ S j → i=j) : q H ≤ Fintype.card I := by
  classical
  let J := {i : I // (S i).Nonempty}
  have ex (j : J) := make_piece (H := H) (legal j.val) j.property (fun e he => (cover e).2 ⟨j.val,he⟩)
  let T (j : J) := (ex j).choose
  have ed (j : J) : (T j).edgeSet = S j.val := (ex j).choose_spec.2
  refine q_le_of_fits ⟨univ.image T,?_,(Audit184.decomposition_iff_unique _).2 ?_,?_⟩
  · rintro P hP; obtain ⟨j,_,rfl⟩ := mem_image.mp hP; exact (ex j).choose_spec.1
  · intro e he; obtain ⟨i,hi⟩ := (cover e).1 he; let j : J := ⟨i,e,hi⟩
    refine ⟨T j,⟨mem_image_of_mem _ (mem_univ _),ed j ▸ hi⟩,?_⟩
    rintro P ⟨hP,heP⟩; obtain ⟨k,_,rfl⟩ := mem_image.mp hP
    exact congrArg T (Subtype.ext (uniq k.val j.val e (ed k ▸ heP) hi))
  · exact_mod_cast (card_image_le.trans (by simpa using Fintype.card_subtype_le (fun i => (S i).Nonempty)) : (univ.image T).card ≤ Fintype.card I)
end
end EG.Ct
