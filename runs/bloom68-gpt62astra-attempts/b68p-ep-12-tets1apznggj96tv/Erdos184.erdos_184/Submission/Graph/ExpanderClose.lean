import Submission.Graph.ExpanderTrim
import Submission.Graph.SparseInduct

/-! # Closing a family of bank-avoiding paths

Use the return paths in exactly the order of the requests. A different bank
may be used for each path; freshness of all the return edges is global.
-/

namespace CyclePartition.Expander

open Finset Routes

private theorem closed_legal {Q : Vertices} {R : Edges} (p : Segment) (m : List ℕ)
    (hn : p.verts.Nodup) (hout : ∀ v ∈ p.verts, v ∉ p.bank)
    (hr : IsRoute R (Q ∩ p.bank) p.y p.x m) :
    Legal (p.edges ∪ pathEdges (p.y :: (m ++ [p.x]))) := by
  have hm := (List.nodup_cons.mp hr.simple).2.of_append_left
  have hnd : (p.verts ++ m).Nodup := List.nodup_append.mpr ⟨hn,hm,by
    rintro v hv _ hz rfl
    exact hout v hv (mem_inter.mp (hr.internal _ hz)).2⟩
  have hcycle : cycleEdges p.x (p.m ++ p.y :: m) = p.edges ∪ pathEdges (p.y :: (m ++ [p.x])) := by
    simpa only [Segment.edges, Segment.verts, cycleEdges, List.cons_append, List.append_assoc] using
      edges_glue (p.x :: p.m) p.y (m ++ [p.x])
  by_cases hl : 2 ≤ (p.m ++ p.y :: m).length
  · exact Or.inr ⟨p.x, p.m ++ p.y :: m, by simpa [Segment.verts, List.append_assoc] using hnd, hl, hcycle.symm⟩
  · simp only [List.length_append, List.length_cons] at hl
    have h₁ : p.m = [] := List.length_eq_zero_iff.mp (by omega)
    have h₂ : m = [] := List.length_eq_zero_iff.mp (by omega)
    exact Or.inl (by simp [Segment.edges, Segment.verts, h₁, h₂, pathEdges, Sym2.eq_swap (a := p.y) (b := p.x)])

private theorem legal_one {A : Edges} (h : Legal A) : Bound A 1 :=
  ⟨[A], by simp [Splits], by simpa, by simp⟩

private theorem disj_tail {α : Type*} {f : α → Edges} {p : α} {l : List α}
    (hd : (p :: l).Pairwise fun a b => Disjoint (f a) (f b)) : Disjoint (f p) (gather f l) := by
  refine disjoint_left.mpr fun {e} he hm => ?_
  obtain ⟨q,hq,h⟩ := mem_gather.mp hm
  exact disjoint_left.mp ((List.pairwise_cons.mp hd).1 q hq) he h

private theorem close_pairs {Q : Vertices} {R : Edges} {ss : List Segment} {ps : List Routed}
    (align : List.Forall₂ (fun p r => p.req R Q = r.req) ss ps)
    (hs : ∀ p ∈ ss, p.verts.Nodup ∧ ∀ v ∈ p.verts, v ∉ p.bank)
    (hr : ∀ r ∈ ps, IsRoute r.req.reserve r.req.inside r.req.x r.req.y r.middle)
    (ds : ss.Pairwise fun a b => Disjoint a.edges b.edges)
    (dr : ps.Pairwise fun a b => Disjoint a.edges b.edges)
    (dc : Disjoint (gather Segment.edges ss) (gather Routed.edges ps)) :
    Bound (gather Segment.edges ss ∪ gather Routed.edges ps) ss.length := by
  induction align with
  | nil => simpa using sparse_bound_edges ∅
  | @cons p r ss ps heq _ ih =>
    have h1 := disj_tail ds
    have h2 := disj_tail dr
    simp only [gather_cons, disjoint_union_left, disjoint_union_right] at dc
    have ht := ih (fun z hz => hs z (.tail _ hz)) (fun z hz => hr z (.tail _ hz))
      (List.pairwise_cons.mp ds).2 (List.pairwise_cons.mp dr).2 dc.2.2
    have hlegal : Legal (p.edges ∪ r.edges) := by
      have hh := hr r (.head _)
      rw [← heq] at hh
      obtain ⟨hn,ho⟩ := hs p (.head _)
      unfold Routed.edges
      rw [← heq]
      exact closed_legal p r.middle hn ho hh
    have hd : Disjoint (p.edges ∪ r.edges) (gather Segment.edges ss ∪ gather Routed.edges ps) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨h1,dc.2.1⟩,
        disjoint_union_right.mpr ⟨dc.1.2.symm,h2⟩⟩
    simpa only [gather_cons, union_assoc, union_left_comm, union_comm, List.length_cons, Nat.add_comm] using
      sparse_bound_union hd (legal_one hlegal) ht

/-- The occupied subset of the reserve is returned explicitly so that its
complement can subsequently use the hereditary sparse theorem. -/
theorem close_batch {Q : Vertices} {R : Edges} {ss : List Segment} {ps : List Routed} {L T : ℕ}
    (b : Batch (ss.map (Segment.req R Q)) ps L T)
    (hs : ∀ p ∈ ss, p.verts.Nodup ∧ ∀ v ∈ p.verts, v ∉ p.bank)
    (ds : ss.Pairwise fun a b => Disjoint a.edges b.edges)
    (dc : Disjoint (gather Segment.edges ss) R) :
    ∃ U ⊆ R, Bound (gather Segment.edges ss ∪ U) ss.length := by
  have hu : gather Routed.edges ps ⊆ R := by
    intro e he
    obtain ⟨r,hr,her⟩ := mem_gather.mp he
    have hm : r.req ∈ ss.map (Segment.req R Q) := b.requests ▸ List.mem_map_of_mem hr
    obtain ⟨p,_,heq⟩ := List.mem_map.mp hm
    have h := (b.paths r hr).1.edges her
    rwa [← heq] at h
  refine ⟨_, hu, close_pairs (R := R) (Q := Q) ?_ hs (fun r hr => (b.paths r hr).1) ds b.disjoint (dc.mono_right hu)⟩
  have hh : List.Forall₂ Eq (ss.map (Segment.req R Q)) (ps.map Routed.req) := by
    rw [List.forall₂_eq_eq_eq]; exact b.requests.symm
  exact List.forall₂_map_left_iff.mp (List.forall₂_map_right_iff.mp hh)

end CyclePartition.Expander
