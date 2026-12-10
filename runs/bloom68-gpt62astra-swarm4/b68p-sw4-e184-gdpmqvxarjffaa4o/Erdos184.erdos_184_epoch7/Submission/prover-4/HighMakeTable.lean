import Submission.HighTableDefs
import Submission.HighClosure

/-! # Routing the equal-label terminal pairs in a main phase -/

namespace EG.High

open Finset SimpleGraph

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {K : Type v}
variable {G H goal : SimpleGraph V} {D : PathPartition H} {lab : V → K} {L : Finset K}
  {S R T : Finset V} {N : V → Finset V} {r B : ℕ} {ports : PortSystem S R N B}
  {lift : Lifts ports D.path} {plan : LinkPlan lab D.path} {U : Finset (Sym2 V)}

namespace MainReady

private noncomputable abbrev terminals (plan : LinkPlan lab D.path) (lift : Lifts ports D.path)
    (i : Fin D.n) : Finset V := terms (plan.link i) (lift.a i) (lift.b i)

private theorem absorb {a r : ℕ} (ha : a ≤ r) (n : ℕ) : a * r^n ≤ r^(n+1) := by
  rw [pow_succ']; exact Nat.mul_le_mul_right _ ha

variable (h : MainReady G H goal D lab L S R T N r B ports lift plan U)
include h

/-- A terminal outside the reservoir is an exposed, unchanged end of this path. -/
private theorem terminal_info (i : Fin D.n) {x : V} (hx : x ∈ terminals plan lift i) :
    lab x ∈ L ∧ (x ∈ R ∨ x ∈ T ∧ (x = (D.path i).start ∨ x = (D.path i).stop)) := by
  rcases mem_terms.mp hx with rfl | rfl | hfoot
  · constructor
    · rw [(lift.labels lab h.port_label i).1]
      exact h.support_label i _ (D.path i).walk.start_mem_support
    · by_cases hs : (D.path i).start ∈ S
      · exact .inl (ports.subset_R _ (lift.a_mem i hs))
      · exact .inr ⟨h.term_a i, .inl (lift.a_fixed i hs)⟩
  · constructor
    · rw [(lift.labels lab h.port_label i).2]
      exact h.support_label i _ (D.path i).walk.end_mem_support
    · by_cases hs : (D.path i).stop ∈ S
      · exact .inl (ports.subset_R _ (lift.b_mem i hs))
      · exact .inr ⟨h.term_b i, .inr (lift.b_fixed i hs)⟩
  · obtain ⟨e, he, hxe⟩ := mem_feet_iff.mp hfoot
    have ht : Sym2.map lab e ∈ crossTypes lab (D.path i) := by
      classical
      rw [← plan.labels i]
      exact mem_image_of_mem _ he
    have hsym := crossTypes_subset_sym2 lab (D.path i) L (h.support_label i) ht
    exact ⟨mem_sym2_iff.mp hsym _ (Sym2.mem_map.mpr ⟨x, hxe, rfl⟩),
      .inl ((h.link_ok i e he).2.2.2 x hxe)⟩

set_option exponentiation.threshold 1040 in
/-- Capacities for the actual job subtype used as the batch index. -/
private theorem job_bounds :
    Fintype.card ↥(jobs lab (terminals plan lift)) ≤ r^1038 ∧
    ∀ x, (univ.filter fun j : ↥(jobs lab (terminals plan lift)) =>
      j.val.2.1 = x ∨ j.val.2.2 = x).card ≤ r^680 := by
  let ter := terminals plan lift
  have hr := h.scale
  have hpos : 0 < r := by omega
  have hK (i : Fin D.n) : (ter i).card ≤ r^15 := calc
    _ ≤ 2 * (r^7)^2 + 2 := plan.card_terms_le i _ _ L (h.support_label i) h.parts
    _ = 2 * r^14 + 2 := by rw [← Nat.pow_mul]
    _ ≤ 4 * r^14 := by have := Nat.one_le_pow 14 r hpos; omega
    _ ≤ r^15 := absorb (by omega) 14
  -- At a given vertex the paths contributing terminals come from just two sources:
  -- those with an incident link, and those with one of the two lifted ends there.
  have hD (x : V) : (univ.filter fun i => x ∈ ter i).card ≤ r^631 := by
    let F := univ.filter fun i => x ∈ feet (plan.link i)
    let E := univ.filter fun i => lift.a i = x ∨ lift.b i = x
    have cover : (univ.filter fun i => x ∈ ter i) ⊆ F ∪ E := by
      intro i hi
      rcases mem_terms.mp (mem_filter.mp hi).2 with ha | hb | hf
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, .inl ha.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, .inr hb.symm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hf⟩)
    calc
      _ ≤ (F ∪ E).card := card_le_card cover
      _ ≤ F.card + E.card := card_union_le ..
      _ ≤ r^630 + (B+3) := Nat.add_le_add (h.link_load x) (lift.ends_le x)
      _ ≤ 5 * r^630 := by
        have := h.b_le.trans (Nat.pow_le_pow_right hpos (show 150 ≤ 630 by decide))
        have := Nat.one_le_pow 630 r hpos
        omega
      _ ≤ r^631 := absorb (by omega) 630
  constructor
  · have hn : Fintype.card (Fin D.n) ≤ r^1002 := by
      rw [Fintype.card_fin]
      exact D.count_le.trans ((Nat.mul_le_mul_left _ h.size).trans (absorb (by omega) 1001))
    calc
      _ = (jobs lab ter).card := Fintype.card_coe _
      _ ≤ Fintype.card (Fin D.n) * (r^15)^2 := card_jobs lab ter hK
      _ ≤ r^1002 * (r^15)^2 := Nat.mul_le_mul_right _ hn
      _ = r^(1002 + 15*2) := by rw [Nat.pow_add, Nat.pow_mul]
      _ ≤ r^1038 := Nat.pow_le_pow_right hpos (by decide)
  · intro x
    calc
      _ ≤ ((jobs lab ter).filter fun j => j.2.1 = x ∨ j.2.2 = x).card := by
        apply card_le_card_of_injOn Subtype.val
        · intro j hj
          exact mem_filter.mpr ⟨j.property, (mem_filter.mp hj).2⟩
        · exact Subtype.val_injective.injOn
      _ ≤ 2 * r^15 * r^631 := card_jobs_endpoint lab ter hK hD x
      _ ≤ r^(15+1) * r^631 := Nat.mul_le_mul_right _ (absorb (by omega) 15)
      _ = r^(15+1+631) := (Nat.pow_add ..).symm
      _ ≤ r^680 := Nat.pow_le_pow_right hpos (by decide)

/-- Route the ordered pairs of distinct equal-label terminals in one batch, then
regroup the resulting edge sets by their primary path. -/
theorem routeTerms {t : ℕ} {St : ℕ → Finset (Sym2 V) → Prop}
    (hroute : BatchOracle.{u,v,u} G lab L R r St) (ht : t ≤ 10) (hU : St t U) :
    Nonempty (TermTable G D.path lab R T (fun i => terms (plan.link i) (lift.a i) (lift.b i))
      U t St) := by
  let ter := terminals plan lift
  let J := ↥(jobs lab ter)
  let src (j : J) := j.val.2.1
  let dst (j : J) := j.val.2.2
  have spec (j : J) : src j ∈ ter j.val.1 ∧ dst j ∈ ter j.val.1 ∧
      lab (src j) = lab (dst j) ∧ src j ≠ dst j := mem_jobs.mp j.property
  obtain ⟨hcount, hload⟩ := h.job_bounds
  obtain ⟨A, hconn, hgraph, hmono, hfeet, hclear, hdis, hstate⟩ :=
    hroute (J := J) src dst (fun _ => ∅) t U ht hU hcount hload (by simp)
      (fun j => (h.terminal_info _ (spec j).1).1) (fun j => (spec j).2.2.1)
  have zone (j : J) {z : V} (hz : z ∈ feet (A j)) :
      z ∈ R ∨ z ∈ T ∧ (z = (D.path j.val.1).start ∨ z = (D.path j.val.1).stop) := by
    rcases hfeet j z hz with rfl | rfl | hR
    · exact (h.terminal_info _ (spec j).1).2
    · exact (h.terminal_info _ (spec j).2.1).2
    · exact .inl (mem_sdiff.mp hR).1
  let routes (i : Fin D.n) := (univ.filter fun j : J => j.val.1 = i).biUnion A
  have route_mem {i : Fin D.n} {e : Sym2 V} :
      e ∈ routes i ↔ ∃ j : J, j.val.1 = i ∧ e ∈ A j := by simp [routes]
  have sub (j : J) : A j ⊆ routes j.val.1 := fun _ he => route_mem.mpr ⟨j, rfl, he⟩
  have grouped : univ.biUnion routes = univ.biUnion A := by
    ext e
    constructor
    · intro he
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
      obtain ⟨j, _, hj⟩ := route_mem.mp hi
      exact mem_biUnion.mpr ⟨j, mem_univ _, hj⟩
    · intro he
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨j.val.1, mem_univ _, sub j hj⟩
  refine ⟨{ routes := routes, state := ?_, reach := ?_, graph := ?_, localEdge := ?_,
            clear := ?_, pairwise := ?_, interior := ?_ }⟩
  · rw [grouped]; exact hstate
  · intro i x hx y hy hxy
    by_cases he : x = y
    · subst y; exact Reachable.rfl
    · let j : J := ⟨(i, x, y), mem_jobs.mpr ⟨hx, hy, hxy, he⟩⟩
      exact Reachable.mono (fromEdgeSet_mono (coe_subset.mpr (sub j))) (hconn j)
  · intro i e he
    obtain ⟨j, _, hj⟩ := route_mem.mp he
    exact hgraph j hj
  · intro i e he
    obtain ⟨j, _, hj⟩ := route_mem.mp he
    obtain ⟨hd, hR⟩ := hmono j e hj
    exact ⟨hd, hR, fun z hz => (zone j (mem_feet_of_mem hj hz)).imp_right And.left⟩
  · intro i
    refine disjoint_left.mpr fun e he heU => ?_
    obtain ⟨j, _, hj⟩ := route_mem.mp he
    exact disjoint_left.mp (hclear j) hj heU
  · intro i k hik
    refine disjoint_left.mpr fun e hei hek => ?_
    obtain ⟨j, hji, hj⟩ := route_mem.mp hei
    obtain ⟨l, hlk, hl⟩ := route_mem.mp hek
    have hjl : j ≠ l := by rintro rfl; exact hik (hji.symm.trans hlk)
    exact disjoint_left.mp (hdis j l hjl) hj hl
  · intro i
    refine disjoint_left.mpr fun z hz hzr => ?_
    obtain ⟨hs, hstart, hstop⟩ := mem_interior.mp hz
    obtain ⟨e, he, hze⟩ := mem_feet_iff.mp hzr
    obtain ⟨j, hji, hj⟩ := route_mem.mp he
    have hzloc := zone j (mem_feet_of_mem hj hze)
    rw [hji] at hzloc
    rcases hzloc with hR | ⟨_, ha | hb⟩
    · exact h.no_active i z hs hR
    · exact hstart ha
    · exact hstop hb

end MainReady
end EG.High

/-- info: 'EG.High.MainReady.routeTerms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EG.High.MainReady.routeTerms
