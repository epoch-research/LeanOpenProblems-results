import Submission.Graph.FoldLiftRoute

/-! # Lifting an edge partition across a fold

Each quotient singleton is pulled back to its original edge. For each cycle
we traverse the lifted forward edges in order, filling each split visit by
one short route. The blocks concatenate to one simple cycle. The same batch
of used edges and internal visits is maintained over the entire partition.
-/

namespace CyclePartition
namespace FoldLift

open Finset Routes Expander

private theorem block_glue (b : Block) (l : List ℕ) :
    pathEdges (b.nodes ++ l) = b.edges ∪ pathEdges (b.turn.y :: l) := by
  by_cases he : b.turn.x = b.turn.y
  · simp [Block.nodes,Block.tail,Block.edges,he,pathEdges]
  · simpa only [Block.edges,Block.nodes,Block.tail,if_neg he,List.cons_append,List.append_assoc,
      List.nil_append] using edges_glue (b.turn.x :: b.middle) b.turn.y l

private theorem spans_glue (x : ℕ) (bs : List Block) (y : ℕ) :
    pathEdges (x :: (bs.flatMap Block.nodes ++ [y])) = spans x (bs.map Block.turn) y ∪ gather Block.edges bs := by
  induction bs generalizing x with
  | nil => simp [spans,pathEdges]
  | cons b bs ih =>
    have he : pathEdges (x :: ((b :: bs).flatMap Block.nodes ++ [y])) =
        insert s(x,b.turn.x) (pathEdges (b.nodes ++ (bs.flatMap Block.nodes ++ [y]))) := by
      simp [Block.nodes,pathEdges,List.append_assoc]
    rw [he,block_glue,ih]
    ext e
    simp [spans,or_left_comm,or_comm,or_assoc]

private theorem block_count (bs : List Block) : bs.length ≤ (bs.flatMap Block.nodes).length := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons,List.length_append,Block.nodes,List.length_cons]
    omega

/-- Identity of the edge sets, including the closing edge, and legality of
one lifted piece. No further splitting of a routed cycle is necessary. -/
private theorem assembled {f c bs} (g : Good f c) (ht : bs.map Block.turn = c.turns)
    (hn : (bs.flatMap Block.nodes).Nodup) : Legal (c.edges ∪ gather Block.edges bs) := by
  cases c with
  | single e =>
    have he := List.map_eq_nil_iff.mp ht
    simp [he,Piece.edges,Legal]
  | cycle a vs =>
    obtain ⟨b,bs,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp ht
    have hl : 2 ≤ (bs.map Block.turn).length := g.long
    have hc := block_count bs
    rw [List.length_map] at hl
    refine Or.inr ⟨b.turn.x,b.tail ++ bs.flatMap Block.nodes,hn,by rw [List.length_append]; omega,?_⟩
    change spans b.turn.y (bs.map Block.turn) b.turn.x ∪ (b.edges ∪ gather Block.edges bs) =
      pathEdges ((b.nodes ++ bs.flatMap Block.nodes) ++ [b.turn.x])
    rw [List.append_assoc,block_glue,spans_glue,union_left_comm]

private theorem cons_legal {A B : Edges} {j : ℕ} (hd : Disjoint A B) (ha : Legal A) (hb : Bound B j) :
    Bound (A ∪ B) (j+1) := by
  obtain ⟨ls,spl,leg,hlen⟩ := hb
  refine ⟨A :: ls, ⟨List.pairwise_cons.mpr ⟨?_,spl.1⟩,?_⟩, List.forall_mem_cons.mpr ⟨ha,leg⟩,
    Nat.succ_le_succ hlen⟩
  · exact fun P hP => hd.mono_right fun e he => (spl.2 e).mpr ⟨P,hP,he⟩
  · intro e
    simp only [mem_union,spl.2 e,List.exists_mem_cons_iff]

/-- Iterate the one-cycle builder. The global batch gives freshness across
cycles, while each invocation of `fill` starts its local exclusions afresh. -/
theorem realize {S Q F f d R s M p T L} (fold : FoldMap S Q F f d) (hex : Expands Q R s)
    (dis : Disjoint R F) (hp : (Q.image f).card ≤ p) (room : SpliceRoom Q s M p d T L)
    (cs : List Piece) (good : ∀ c ∈ cs, Good f c ∧ c.edges ⊆ F)
    (hd : cs.Pairwise fun a b => Disjoint a.edges b.edges) (fit : Fits M d (familyOrders R Q cs)) :
    ∃ ps, Batch (familyOrders R Q cs) ps L T ∧ used ps ⊆ R ∧
      Bound (gather Piece.edges cs ∪ used ps) cs.length := by
  induction cs with
  | nil =>
    refine ⟨[], ⟨rfl, by simp,.nil,by simp [internalLoad,visits]⟩, empty_subset _, ?_⟩
    exact ⟨[], by simp [Splits,used],by simp,le_rfl⟩
  | cons c cs ih =>
    obtain ⟨hc,sub⟩ := good c (.head _)
    obtain ⟨ht,hd'⟩ := List.pairwise_cons.mp hd
    obtain ⟨ps,b,hu,hb⟩ := ih (fun v hv => good v (.tail _ hv)) hd' fit.right
    obtain ⟨bs,K,next,B⟩ := fill hex room b ((portSet_card hc.distinct).trans (Nat.mul_le_mul_left 2 hp))
      c.turns fit ((orders_local hc fold sub R).trans hp) hc.distinct hc.same
      (fun v hv => (hc.ports fold sub hv).2.2) (fun v hv _ hz hq => port_mem hv (hc.same v hv) hz hq)
    have hF : gather Piece.edges cs ⊆ F := by
      intro e he
      obtain ⟨v,hv,hev⟩ := mem_gather.mp he
      exact (good v (.tail _ hv)).2 hev
    have hcF : Disjoint c.edges (gather Piece.edges cs) := by
      refine disjoint_left.mpr fun {e} he hm => ?_
      obtain ⟨v,hv,hev⟩ := mem_gather.mp hm
      exact disjoint_left.mp (ht v hv) he hev
    have hfresh : Disjoint (c.edges ∪ gather Block.edges bs) (gather Piece.edges cs ∪ used ps) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hcF,dis.symm.mono sub hu⟩,
        disjoint_union_right.mpr ⟨dis.mono B.reserve hF,B.fresh⟩⟩
    refine ⟨next,B.batch,B.occupied ▸ union_subset B.reserve hu,?_⟩
    rw [B.occupied,gather_cons]
    simpa only [union_assoc,union_left_comm,union_comm,List.length_cons] using
      cons_legal hfresh (assembled hc B.turns B.simple) hb

end FoldLift

-- Keep the named host assumption `hr` in the fold interface. The full-part
-- router only inspects edges inside `Q`, so it does not need this assumption.
set_option linter.unusedVariables false in
open Routes FoldLift in
/-- Lift a singleton/simple-cycle partition from the quotient, preserving its
piece budget. Only edges in `R` are added, and their degree is at most `2*T+d`.
Forward edges with *both* endpoints in `Q` are allowed. -/
theorem fold_lift {S Q F f d} (fold : FoldMap S Q F f d) {R : Edges} (hr : On Q R)
    (dis : Disjoint R F) {s : ℝ} (hex : Expands Q R s) {M p T L : ℕ}
    (hm : (touching Q F).card ≤ M) (hp : (Q.image f).card ≤ p)
    (room : SpliceRoom Q s M p d T L) {j : ℕ} (h : Bound (F.image (Sym2.map f)) j) :
    ∃ U ⊆ R, Bound (F ∪ U) j ∧ ∀ x, (Routes.incident U x).card ≤ 2*T+d := by
  obtain ⟨cs,hc,hd,hF,n⟩ := prepare fold h
  have bill := family_bill fold cs R hc hd
  rw [hF] at bill
  have fit : Fits M d (familyOrders R Q cs) := ⟨bill.number.trans (Nat.mul_le_mul_left 2 hm),bill.load_le fold⟩
  obtain ⟨ps,b,hu,hb⟩ := realize fold hex dis hp room cs hc hd fit
  rw [hF] at hb
  obtain ⟨ls,spl,leg,hlen⟩ := hb
  exact ⟨used ps,hu,⟨ls,spl,leg,hlen.trans n⟩,b.degree_le fit.load⟩

end CyclePartition
