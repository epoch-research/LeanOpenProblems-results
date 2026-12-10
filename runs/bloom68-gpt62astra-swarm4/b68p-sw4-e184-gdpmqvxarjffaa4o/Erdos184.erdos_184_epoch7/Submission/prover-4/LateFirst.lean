import Submission.LateScope
import Submission.HighFromPool
import Submission.HighMakeTable
import Submission.HighFromTable

/-! # First main round of the local elimination -/

namespace EG.High
open Finset SimpleGraph

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {κ : Type v}
  {G : SimpleGraph V} {lab : V → κ} {L : Finset κ} {r : ℕ}
  {d : Pools.Data G lab L (r^400) (r^416)} {S A R₀ R₁ : Finset V}
  {St : ℕ → Finset (Sym2 V) → Prop} {lo star : Finset (Finset (Sym2 V))}

/-- Close the residual `S`-to-`A` primary paths through `R₁`. The ports booked for
later remain protected, but neither endpoint is lifted in this round. -/
theorem runFirst (h : LatePalette G lab L r d S A R₀ R₁ St)
    (e : EarlySpend G lab S R₀ R₁ r St lo star) : Nonempty (FirstStage d A e) := by
  let M := e.ports.reserved
  let G₁ := mainScope d S A (lo ∪ star) M
  let goal₁ := G.deleteEdges (packed (lo ∪ star))
  let U₀ := e.used ∪ M
  let D := pathPartition G₁
  have sides (q : Sym2 V) (hq : q ∈ G₁.edgeSet) : ∃ x ∈ S, ∃ y ∈ A, q = s(x,y) := by
    simp only [G₁, mem_mainScope] at hq
    exact hq.2.1
  have noR (q : Sym2 V) (hq : q ∈ G₁.edgeSet) (z : V) (hz : z ∈ q) : z ∉ R₁ := by
    obtain ⟨x, hx, y, hy, rfl⟩ := sides q hq
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact disjoint_left.mp h.sel₁ hx
    · exact disjoint_left.mp h.first_side hy
  have labels := D.forall_support_of_edges (P := fun z => lab z ∈ L) (by
    intro q hq
    simp only [G₁, mem_mainScope] at hq
    exact hq.2.2.2.2.1)
  obtain ⟨plan, realLink, load⟩ := exists_linkPlan_fromPool d D h.scale h.size h.parts labels
    (by
      intro q hq hnd
      simp only [G₁, mem_mainScope] at hq
      exact hq.2.2.2.2.2.resolve_left hnd)
    (by
      intro q hq
      obtain ⟨x, hx, y, _, rfl⟩ := sides q hq
      exact ⟨x, hx, Sym2.mem_mk_left x y⟩)
    h.primaryMass (h.reserveMass R₁ (by simp))
  have goal_mem {q : Sym2 V} : q ∈ goal₁.edgeSet ↔ q ∈ G.edgeSet ∧ q ∉ packed (lo ∪ star) := by
    simp only [goal₁, edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe]
  have prev {q : Sym2 V} : q ∈ packed (lo ∪ star) ↔ q ∈ packed lo ∨ q ∈ packed star := by
    simp only [packed, union_biUnion, mem_union]
  let N : V → Finset V := fun _ => ∅
  let ports₁ := PortSystem.empty R₁ N 0
  let lift := Lifts.identity ports₁ D.path D.ends_le
  have ready : MainReady G G₁ goal₁ D lab L ∅ R₁ univ N r 0 ports₁ lift plan U₀ := by
    refine { scale := h.scale, size := h.size, parts := h.parts, support_label := labels,
             no_active := D.forall_support_of_edges noR, prim_le := ?_, port_label := by simp,
             term_a := fun _ => mem_univ _, term_b := fun _ => mem_univ _, b_le := Nat.zero_le _,
             link_load := load, link_ok := ?_, ports_ok := by simp, local_ok := ?_ }
    · apply edgeSet_subset_edgeSet.mp
      intro q hq
      simp only [G₁, mem_mainScope] at hq
      exact goal_mem.mpr ⟨hq.1, hq.2.2.1⟩
    · intro i q hq
      obtain ⟨hg, cross⟩ := realLink i q hq
      have hz := q.out_fst_mem
      have hR := cross.2 _ hz
      refine ⟨goal_mem.mpr ⟨hg, fun hp => ?_⟩, fun hprim => noR q hprim _ hz hR, cross⟩
      rcases prev.mp hp with hlo | hs
      · exact (e.low_avoid q hlo _ hz).2 hR
      · rcases e.star_owner q hs with ⟨⟨w, hw, hwS⟩, _⟩ | ⟨_, hd⟩
        · exact disjoint_left.mp h.sel₁ hwS (cross.2 w hw)
        · exact cross.1 hd
    · intro q hg fresh loc
      obtain ⟨z, hz, hR⟩ := loc.2.1
      refine ⟨goal_mem.mpr ⟨hg, fun hp => ?_⟩, fun hprim => noR q hprim z hz hR⟩
      rcases prev.mp hp with hlo | hs
      · exact (e.low_avoid q hlo z hz).2 hR
      · rcases e.star_owner q hs with ⟨_, hnd⟩ | ⟨hu, _⟩
        · exact hnd loc.1
        · exact fresh (mem_union_left M hu)
  obtain ⟨table⟩ := ready.routeTerms h.route₁ (by decide : 2 ≤ 10) e.booked
  simpa only [PortSystem.reserved_empty] using ready.closeTable table

end EG.High

/-- info: 'EG.High.runFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EG.High.runFirst
