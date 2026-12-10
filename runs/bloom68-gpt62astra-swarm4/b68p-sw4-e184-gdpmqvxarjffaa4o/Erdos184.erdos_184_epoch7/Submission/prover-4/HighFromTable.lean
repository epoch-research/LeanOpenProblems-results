import Submission.HighTableDefs
import Submission.HighClosure

/-! # Closing the main path partition from a table of terminal routes -/

namespace EG.High

open Finset SimpleGraph

/-- Combining two row families preserves disjointness when edges of different
families cannot coincide, even at different indices. -/
private theorem disjoint_union_rows {I E : Type*} [DecidableEq E] (X Y : I → Finset E)
    (hX : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hY : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hXY : ∀ i j, Disjoint (X i) (Y j)) :
    ∀ i j, i ≠ j → Disjoint (X i ∪ Y i) (X j ∪ Y j) := by
  intro i j hij
  exact Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨hX i j hij, hXY i j⟩,
      Finset.disjoint_union_right.mpr ⟨(hXY j i).symm, hY i j hij⟩⟩

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {K : Type v}
  {G H goal : SimpleGraph V} {D : PathPartition H} {lab : V → K} {L : Finset K}
  {S R T : Finset V} {N : V → Finset V} {r B : ℕ} {ports : PortSystem S R N B}
  {lift : Lifts ports D.path} {plan : LinkPlan lab D.path} {U : Finset (Sym2 V)}
  {t : ℕ} {St : ℕ → Finset (Sym2 V) → Prop}

/-- Close each primary path using its own links, assigned ports, and table routes.
The state advances by exactly the table's update; links and reserved ports are
accounted for separately in the location bound. -/
theorem MainReady.closeTable (h : MainReady G H goal D lab L S R T N r B ports lift plan U)
    (A : TermTable G D.path lab R T (fun i => terms (plan.link i) (lift.a i) (lift.b i)) U t St) :
    Nonempty (MainResult H goal lab R T ports.reserved U t St) := by
  let moved (i : Fin D.n) := portEdges (D.path i) (lift.a i) (lift.b i)
  let aux (i : Fin D.n) := plan.link i ∪ (moved i ∪ A.routes i)
  have memAux {i e} : e ∈ aux i ↔ e ∈ plan.link i ∨ e ∈ moved i ∨ e ∈ A.routes i := by
    simp only [aux, mem_union]
  have primary (i) {e} (he : e ∈ pe (D.path i)) : e ∈ H.edgeSet :=
    (D.edge_mem e).mpr ⟨i, mem_pe.mp he⟩
  have fresh (i) {e} (he : e ∈ A.routes i) : e ∉ U := Finset.disjoint_left.mp (A.clear i) he
  have auxOK (i) {e} (he : e ∈ aux i) : e ∈ goal.edgeSet ∧ e ∉ H.edgeSet := by
    rcases memAux.mp he with hl | hp | hr
    · obtain ⟨hg, hn, _⟩ := h.link_ok i e hl
      exact ⟨hg, hn⟩
    · obtain ⟨hg, hn, _⟩ := h.ports_ok e (lift.subset_reserved i hp)
      exact ⟨hg, hn⟩
    · exact h.local_ok e (A.graph i hr) (fresh i hr) (A.localEdge i e hr)
  -- Real auxiliary edges survive `fromEdgeSet`, which discards the diagonal.
  have hcon (i) : (fromEdgeSet (↑(aux i) : Set (Sym2 V))).Reachable
      (D.path i).start (D.path i).stop := by
    let F := fromEdgeSet (↑(aux i) : Set (Sym2 V))
    have edge {e} (he : e ∈ aux i) : e ∈ F.edgeSet := by
      rw [edgeSet_fromEdgeSet]
      exact ⟨he, goal.not_isDiag_of_mem_edgeSet (auxOK i he).1⟩
    obtain ⟨hs, ht⟩ := lift.reachable i F (fun _ he => edge (memAux.mpr (.inr (.inl he))))
    obtain ⟨ha, hb⟩ := lift.labels lab h.port_label i
    apply reachable_of_label_routes lab (D.path i) F (lift.a i) (lift.b i) (plan.link i)
      ha hb hs ht (plan.labels i) (fun _ he => edge (memAux.mpr (.inl he)))
    have inc : (↑(A.routes i) : Set (Sym2 V)) ⊆ ↑(aux i) :=
      fun _ he => memAux.mpr (.inr (.inr he))
    exact fun x hx y hy hxy => Reachable.mono (fromEdgeSet_mono inc) (A.reach i x hx y hy hxy)
  -- Links live in R; ports meet the primary support only at the two old ends.
  have hsep (i) : Disjoint (interior (D.path i)) (feet (aux i)) := by
    simp only [aux, feet_union, Finset.disjoint_union_right]
    refine ⟨?_, ?_, A.interior i⟩
    · apply Finset.disjoint_left.mpr
      intro x hx hfeet
      obtain ⟨e, hl, hxe⟩ := mem_feet_iff.mp hfeet
      exact h.no_active i x (mem_interior.mp hx).1 ((h.link_ok i e hl).2.2.2 x hxe)
    · apply Finset.disjoint_left.mpr
      intro x hx hfeet
      obtain ⟨hs, ha, hb⟩ := mem_interior.mp hx
      rcases mem_union.mp (lift.feet_subset i hfeet) with hend | hR
      · simp [ha, hb] at hend
      · exact h.no_active i x hs hR
  -- Edge kinds are separated by primary membership, label diagonality,
  -- and finally freshness (ports are in U, table routes avoid U).
  have primary_aux (i j) : Disjoint (pe (D.path i)) (aux j) :=
    Finset.disjoint_left.mpr fun _ hp he => (auxOK j he).2 (primary i hp)
  have monoEdge (i) {e} (he : e ∈ moved i ∪ A.routes i) : (Sym2.map lab e).IsDiag := by
    rcases mem_union.mp he with hp | hr
    · obtain ⟨x, hx, y, hy, rfl⟩ := PortSystem.mem_reserved.mp (lift.subset_reserved i hp)
      exact Sym2.mk_isDiag_iff.mpr (h.port_label x hx y (ports.subset_N x hy)).symm
    · exact (A.localEdge i e hr).1
  have hpair : ∀ i j, i ≠ j → Disjoint (pe (D.path i) ∪ aux i) (pe (D.path j) ∪ aux j) := by
    refine disjoint_union_rows _ _ ?_ ?_ primary_aux
    · intro i j hij
      exact Finset.disjoint_left.mpr fun _ hi hj =>
        hij (D.edge_unique (mem_pe.mp hi) (mem_pe.mp hj))
    · refine disjoint_union_rows plan.link _ (fun _ _ hij => plan.disj hij) ?_ ?_
      · refine disjoint_union_rows moved A.routes (fun _ _ hij => lift.disj hij) A.pairwise ?_
        intro i j
        exact (A.clear j).symm.mono_left fun e he => (h.ports_ok e (lift.subset_reserved i he)).2.2
      · intro i j
        exact Finset.disjoint_left.mpr fun e hl he => (h.link_ok i e hl).2.2.1 (monoEdge j he)
  have hG (i) : (↑(pe (D.path i) ∪ aux i) : Set (Sym2 V)) ⊆ goal.edgeSet := by
    intro e he
    rcases mem_union.mp he with hp | ha
    · exact edgeSet_mono h.prim_le (primary i hp)
    · exact (auxOK i ha).1
  obtain ⟨P, hP, hcount, covers, withinRows⟩ := exists_packing_of_reachable_of_decidableEq
    goal D.path aux D.nontrivial hcon (fun i => primary_aux i i) hsep hG hpair
  refine ⟨{ P := P
            used := U ∪ univ.biUnion A.routes
            state := A.state
            old_subset := subset_union_left
            packing := hP
            count := hcount.trans (by simpa only [Fintype.card_fin] using D.count_le)
            covers := ?_
            locates := ?_ }⟩
  · intro e he
    obtain ⟨i, hi⟩ := (D.edge_mem e).mp he
    exact covers i (mem_pe.mpr hi)
  · intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp (withinRows he)
    rcases mem_union.mp hi with hp | haux
    · exact .inl (primary i hp)
    · rcases memAux.mp haux with hl | hp | hr
      · exact .inr (.inr (.inl (h.link_ok i e hl).2.2))
      · exact .inr (.inl (lift.subset_reserved i hp))
      · refine .inr (.inr (.inr ⟨?_, A.localEdge i e hr⟩))
        exact mem_sdiff.mpr
          ⟨mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, hr⟩), fresh i hr⟩

end EG.High

/-- info: 'EG.High.MainReady.closeTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EG.High.MainReady.closeTable
