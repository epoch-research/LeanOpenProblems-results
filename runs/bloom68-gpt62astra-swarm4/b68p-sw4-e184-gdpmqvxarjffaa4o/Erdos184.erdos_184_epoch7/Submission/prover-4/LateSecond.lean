import Submission.LateScope
import Submission.HighFromPool
import Submission.HighMakeTable
import Submission.HighFromTable

/-! # Second main round of the local elimination -/

namespace EG.High
open Finset SimpleGraph

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {κ : Type v}
  {G : SimpleGraph V} {lab : V → κ} {L : Finset κ} {r : ℕ}
  {d : Pools.Data G lab L (r^400) (r^416)} {S A R₀ R₁ : Finset V}
  {St : ℕ → Finset (Sym2 V) → Prop} {lo star : Finset (Finset (Sym2 V))}

/-- Close the residual `S`-to-`R₁` paths through `R₀`, lifting their selected
ends along the ports booked before the first main round. -/
theorem runSecond (h : LatePalette G lab L r d S A R₀ R₁ St)
    (e : EarlySpend G lab S R₀ R₁ r St lo star) (f : FirstStage d A e) :
    Nonempty (SecondStage d A e f) := by
  let M := e.ports.reserved
  let prev := lo ∪ star ∪ f.P
  let H₂ := mainScope d S R₁ prev M
  let goal₂ := G.deleteEdges (packed prev)
  let D := pathPartition H₂
  let lift := e.ports.lifts D.path D.nontrivial D.ends_le
  let Touch (B : Finset V) (q : Sym2 V) := ∃ z ∈ q, z ∈ B
  have ends (q : Sym2 V) (hq : q ∈ H₂.edgeSet) : ∃ x ∈ S, ∃ y ∈ R₁, q = s(x,y) :=
    (mem_mainScope.mp hq).2.1
  have primTouch (q : Sym2 V) (hq : q ∈ H₂.edgeSet) : Touch S q := by
    obtain ⟨x, hx, y, _, rfl⟩ := ends q hq
    exact ⟨x, Sym2.mem_mk_left x y, hx⟩
  have noR (q : Sym2 V) (hq : q ∈ H₂.edgeSet) (z : V) (hz : z ∈ q) : z ∉ R₀ := by
    obtain ⟨x, hx, y, hy, rfl⟩ := ends q hq
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact disjoint_left.mp h.sel₀ hx
    · exact disjoint_left.mp h.sides.symm hy
  have labels := D.forall_support_of_edges (P := fun z => lab z ∈ L) (by
    intro q hq
    exact (mem_mainScope.mp hq).2.2.2.2.1)
  obtain ⟨plan, realLink, load⟩ := exists_linkPlan_fromPool d D h.scale h.size h.parts labels
    (fun _ hq hnd => (mem_mainScope.mp hq).2.2.2.2.2.resolve_left hnd)
    (by
      intro q hq
      obtain ⟨z, hz, hs⟩ := primTouch q hq
      exact ⟨z, hs, hz⟩)
    h.primaryMass (h.reserveMass R₀ (by simp))

  -- The first phase used no ports. Its primary edges avoid the reservation;
  -- its other edges touch R₁ and are either cross-label or already on the blacklist.
  have first_owner (q : Sym2 V) (hq : q ∈ packed f.P) :
      (Touch S q ∧ q ∉ M) ∨ (Touch R₁ q ∧ (¬(Sym2.map lab q).IsDiag ∨ q ∈ f.used)) := by
    rcases f.locates q hq with hp | hm | cross | ⟨hu, loc⟩
    · have hs := mem_mainScope.mp hp
      obtain ⟨x, hx, y, _, rfl⟩ := hs.2.1
      exact .inl ⟨⟨x, Sym2.mem_mk_left x y, hx⟩, hs.2.2.2.1⟩
    · exact (notMem_empty q hm).elim
    · exact .inr ⟨⟨_, q.out_fst_mem, cross.2 _ q.out_fst_mem⟩, .inl cross.1⟩
    · exact .inr ⟨loc.2.1, .inr (mem_sdiff.mp hu).1⟩
  have goal_mem {q : Sym2 V} : q ∈ goal₂.edgeSet ↔ q ∈ G.edgeSet ∧ q ∉ packed prev := by
    simp only [goal₂, edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe]
  -- All three kinds of auxiliary edge touch R₀, so none can have a low owner.
  have survives {q : Sym2 V} (hg : q ∈ G.edgeSet) (ht : Touch R₀ q)
      (hs : q ∉ packed star) (hf : q ∉ packed f.P) : q ∈ goal₂.edgeSet := by
    refine goal_mem.mpr ⟨hg, fun hp => ?_⟩
    simp only [prev, packed, union_biUnion, mem_union] at hp
    rcases hp with (hlo | hstar) | hfirst
    · obtain ⟨z, hz, hzR⟩ := ht
      exact (e.low_avoid q hlo z hz).1 hzR
    · exact hs hstar
    · exact hf hfirst
  have missStar {q : Sym2 V} (hd : (Sym2.map lab q).IsDiag) (fresh : q ∉ e.used) :
      q ∉ packed star := fun hs =>
    (e.star_owner q hs).elim (fun a => a.2 hd) (fun a => fresh a.1)
  have old : e.used ⊆ f.used := fun _ hu => f.old_subset (mem_union_left M hu)

  have ready : MainReady G H₂ goal₂ D lab L S R₀ (univ \ S) (availablePorts G lab R₀ e.used)
      r (r^100) e.ports lift plan f.used := by
    refine { scale := h.scale, size := h.size, parts := h.parts, support_label := labels,
             no_active := D.forall_support_of_edges noR, prim_le := ?_,
             port_label := fun _ _ _ hy => (mem_availablePorts.mp hy).2.2.1.symm,
             term_a := fun i => mem_sdiff.mpr ⟨mem_univ _, lift.lift_notMem (i, false)⟩,
             term_b := fun i => mem_sdiff.mpr ⟨mem_univ _, lift.lift_notMem (i, true)⟩,
             b_le := Nat.pow_le_pow_right (by have := h.scale; omega) (by decide),
             link_load := load, link_ok := ?_, ports_ok := ?_, local_ok := ?_ }
    · apply edgeSet_subset_edgeSet.mp
      intro q hq
      have hp := mem_mainScope.mp hq
      exact goal_mem.mpr ⟨hp.1, hp.2.2.1⟩
    · intro i q hlink
      obtain ⟨hg, cross⟩ := realLink i q hlink
      have noS : ¬ Touch S q := fun ⟨z, hz, hs⟩ => disjoint_left.mp h.sel₀ hs (cross.2 z hz)
      have no₁ : ¬ Touch R₁ q := fun ⟨z, hz, h₁⟩ => disjoint_left.mp h.sides (cross.2 z hz) h₁
      have h₀ : Touch R₀ q := ⟨_, q.out_fst_mem, cross.2 _ q.out_fst_mem⟩
      refine ⟨survives hg h₀ ?_ ?_, fun hp => noS (primTouch q hp), cross⟩
      · exact fun hs => (e.star_owner q hs).elim (fun a => noS a.1) (fun a => cross.1 a.2)
      · exact fun hf => (first_owner q hf).elim (fun a => noS a.1) (fun a => no₁ a.1)
    · intro q hm
      obtain ⟨hg, fresh, hd, x, hx, y, hy, rfl⟩ := e.ports.reserved_spec hm
      have no₁ : ¬ Touch R₁ s(x,y) := by
        rintro ⟨z, hz, h₁⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact disjoint_left.mp h.sel₁ hx h₁
        · exact disjoint_left.mp h.sides hy h₁
      refine ⟨survives hg ⟨y, Sym2.mem_mk_right x y, hy⟩ (missStar hd fresh) ?_,
        fun hp => (mem_mainScope.mp hp).2.2.2.1 hm, f.old_subset (mem_union_right _ hm)⟩
      exact fun hf => (first_owner _ hf).elim (fun a => a.2 hm) (fun a => no₁ a.1)
    · intro q hg fresh loc
      have noS : ¬ Touch S q := by
        rintro ⟨z, hz, hs⟩
        rcases loc.2.2 z hz with h₀ | ht
        · exact disjoint_left.mp h.sel₀ hs h₀
        · exact (mem_sdiff.mp ht).2 hs
      refine ⟨survives hg loc.2.1 (missStar loc.1 (fun hu => fresh (old hu))) ?_,
        fun hp => noS (primTouch q hp)⟩
      intro hf
      rcases first_owner q hf with ⟨hs, _⟩ | ⟨_, hnd | hu⟩
      · exact noS hs
      · exact hnd loc.1
      · exact fresh hu
  obtain ⟨table⟩ := ready.routeTerms h.route₀ (by decide : 3 ≤ 10) f.state
  exact ready.closeTable table

end EG.High

/-- info: 'EG.High.runSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EG.High.runSecond
