import Submission.Within
import Submission.Transport
import Submission.Greedy

/-! Exact bounded payment for a routed family of paired links. -/
namespace EGWithin.Plan
open SimpleGraph EGSpokes EGCyclePacking
open scoped Classical

variable {V : Type*} {S : Finset (V × V)} (P : Plan S) {G : SimpleGraph V}

/-- The walk connectors together with the used two-spoke edges give exactly
one piece per nonempty color. The graph `H` constructed here contains none
of the unpaired links, as long as links are correctly oriented across `C`. -/
theorem realize [Fintype V] (C : Finset V)
    (hlinks : ∀ z ∈ S, z.1 ∈ C ∧ z.2 ∉ C ∧ G.Adj z.1 z.2)
    (r : ∀ i : P.Site, G.Walk (P.src i) (P.dst i))
    (hr : ∀ i, (r i).IsPath)
    (hrd : ∀ i j, P.batch i = P.batch j → i ≠ j → (r i).support.Disjoint (r j).support)
    (hdis : Pairwise fun i j ↦ Disjoint (r i).edgeSet (r j).edgeSet)
    (hin : ∀ i v, v ∈ (r i).support → v ∈ C) :
    ∃ H : SimpleGraph V, H ≤ G ∧ Bounded H P.k ∧ ∀ e, e ∈ H.edgeSet ↔
      (∃ z ∈ S \ P.Q.rem, e = s(z.1,z.2)) ∨ ∃ i : P.Site, e ∈ (r i).edges := by
  classical
  let live (i : P.Site) (e : Sym2 V) : Prop := (∃ z ∈ (P.packet i).edges, e = s(z.1,z.2)) ∨ e ∈ (r i).edges
  have inS (i : P.Site) {z : V × V} (hz : z ∈ (P.packet i).edges) : z ∈ S := P.Q.sub _ (P.packet_mem i) hz
  have no_cross {z : V×V} (hz : z ∈ S) (i : P.Site) : s(z.1,z.2) ∉ (r i).edges := fun h ↦
    (hlinks z hz).2.1 (hin i _ ((r i).snd_mem_support_of_mem_edges h))
  have cross_inj {z w : V × V} (hz : z ∈ S) (hw : w ∈ S) (eq : s(z.1,z.2) = s(w.1,w.2)) : z=w := by
    rcases Sym2.eq_iff.mp eq with h | h
    · exact Prod.ext h.1 h.2
    · exact False.elim ((hlinks w hw).2.1 (h.1 ▸ (hlinks z hz).1))
  have live_unique {i j e} (ha : live i e) (hb : live j e) : i=j := by
    rcases ha with ⟨z,hz,rz⟩ | ha <;> rcases hb with ⟨w,hw,rw'⟩ | hb
    · have he := cross_inj (inS i hz) (inS j hw) (rz.symm.trans rw')
      exact P.packet_injective (P.Q.unique_of_edge (P.packet_mem i) (P.packet_mem j) hz (he ▸ hw))
    · exact False.elim (no_cross (inS i hz) _ (rz ▸ hb))
    · exact False.elim (no_cross (inS j hw) _ (rw' ▸ ha))
    · by_contra hn
      exact Set.disjoint_left.mp (hdis hn) ha hb
  have hjob (j : Fin P.k) : ∃ H : SimpleGraph V, H ≤ G ∧ Bounded H 1 ∧
      ∀ e, e ∈ H.edgeSet ↔ ∃ i : P.Site, P.batch i = j ∧ live i e := by
    by_cases h : (P.group j).Nonempty
    · obtain ⟨v,g,hg,hmem⟩ := P.cycle G (fun z hz ↦ (hlinks z hz).2.2) h r hr hrd
          (fun i l _ he ↦ (hlinks _ (P.mem_edge_left i)).2.1 (hin l _ he))
      refine ⟨g.toSubgraph.spanningCoe,g.toSubgraph.spanningCoe_le,
        EGGreedy.bounded_piece g.toSubgraph (cycle_good hg),fun e ↦ ?_⟩
      rw [Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph, hmem]
      congr! 2 with i
      simp [live,Spoke.edges,or_assoc]
    · refine ⟨⊥,bot_le,?_,?_⟩
      · exact ⟨∅,by simp,by simp [IsDecomposition],by simp⟩
      · intro e
        simp only [edgeSet_bot,Set.mem_empty_iff_false,false_iff]
        rintro ⟨i,hi,_⟩; exact h ⟨P.packet i, Finset.mem_filter.mpr ⟨P.packet_mem _,(P.col_packet i).trans hi⟩⟩
  choose K hle hk hmem using hjob
  let H := Finset.univ.sup K
  have hd (a b : Fin P.k) (hne : a ≠ b) : Disjoint (K a) (K b) := by
    apply disjoint_edgeSet.mp
    refine Set.disjoint_left.mpr (fun e he hf ↦ ?_)
    obtain ⟨i,hi,he⟩ := (hmem a e).mp he
    obtain ⟨j,hj,hf⟩ := (hmem b e).mp hf
    exact hne (hi.symm.trans ((congrArg P.batch (live_unique he hf)).trans hj))
  refine ⟨H,Finset.sup_le (fun i _ ↦ hle i),?_,?_⟩
  · simpa [H] using Bounded.finset_sup Finset.univ K (fun _ ↦ 1) (fun i _ ↦ hk i)
       (fun a _ b _ h ↦ hd a b h)
  · intro e
    have hH : e ∈ H.edgeSet ↔ ∃ i, live i e := by
      have help (t : Finset (Fin P.k)) : e ∈ (t.sup K).edgeSet ↔ ∃ j∈t, e∈(K j).edgeSet := by
        induction t using Finset.induction_on with
        | empty => simp
        | insert x s hx ih => simp [Finset.sup_insert,edgeSet_sup,ih]
      rw [show H=Finset.univ.sup K from rfl, help]; simp only [Finset.mem_univ,true_and,hmem]
      exact ⟨fun ⟨_,i,_,h⟩ ↦ ⟨i,h⟩,fun ⟨i,h⟩ ↦ ⟨_,i,rfl,h⟩⟩
    rw [hH]
    constructor
    · rintro ⟨i,⟨z,hz,he⟩ | href⟩
      · have hx := inS i hz
        refine Or.inl ⟨z,Finset.mem_sdiff.mpr ⟨hx,?_⟩,he⟩
        intro hrem
        exact (Finset.mem_sdiff.mp hrem).2 (Finset.mem_biUnion.mpr ⟨P.packet i,P.packet_mem i,hz⟩)
      · exact Or.inr ⟨i,href⟩
    · rintro (⟨z,hz,he⟩|⟨i,hi⟩)
      · obtain ⟨hz,hused⟩ := Finset.mem_sdiff.mp hz
        have hpair : z ∈ P.Q.packets.biUnion Spoke.edges := by by_contra hn; exact hused (Finset.mem_sdiff.mpr ⟨hz,hn⟩)
        obtain ⟨p,hp,hz'⟩ := Finset.mem_biUnion.mp hpair
        let i := P.packetEquiv.symm ⟨p,hp⟩
        have hi : P.packet i = p := congrArg Subtype.val (P.packetEquiv.apply_symm_apply ⟨p,hp⟩)
        exact ⟨i,Or.inl ⟨z,hi ▸ hz',he⟩⟩
      · exact ⟨i,Or.inr hi⟩
end EGWithin.Plan
