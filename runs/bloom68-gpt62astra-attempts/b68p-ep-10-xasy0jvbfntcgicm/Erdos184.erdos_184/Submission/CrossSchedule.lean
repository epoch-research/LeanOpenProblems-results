import Submission.CrossScheduleBatches

/-! # A schedule for terminal edges across blocks

The items are the fibers of a single label on *undirected* physical edges.
Each fiber is a capped matching with fixed source and target blocks, so the
matching purchase applies with price two.
-/

open SimpleGraph Finset Function
namespace EGSolve.Pool
open Hierarchy (Q K classSize)

variable {V : Type*} {G H : SimpleGraph V} {U R : Finset V} {P : Finset (Finset V)}

namespace CrossSchedule

/-- Enumerating a fiber changes neither its edge set nor its price. -/
theorem Batching.schedule [Fintype V] {J : Type*} [Fintype J] {cap D : ℕ}
    (b : Batching H P cap J) (incl : H ≤ G) (outside : ∀ e : H.edgeSet, src e ∉ R ∧ dst e ∉ R)
    (buy : CanBuyMatching G R P D cap) : ∃ S : Schedule G R D H,
      S.m = Fintype.card J ∧ (∑ i, S.price i) = 2*S.m := by
  classical
  let F (j : J) := {e // b.label e = j}
  let one (e : H.edgeSet) := edge (src e) (dst e)
  let item (j : J) := ⨆ a : F j, one a.val
  have edges (e : H.edgeSet) : (one e).edgeSet = {e.val} := by
    simp only [one, edgeSet_edge_of_ne (ends_adj e).ne, mk_ends]
  have mem_item (j : J) (p : Sym2 V) : p ∈ (item j).edgeSet ↔
      ∃ e : H.edgeSet, b.label e = j ∧ e.val = p := by
    simp only [item, edgeSet_iSup, Set.mem_iUnion, edges, Set.mem_singleton_iff]
    exact ⟨fun ⟨a, h⟩ => ⟨a.val, a.prop, h.symm⟩, fun ⟨e, hj, he⟩ => ⟨⟨e, hj⟩, he.symm⟩⟩
  have separate : Pairwise fun j k => Disjoint (item j) (item k) := by
    intro j k hjk
    apply SimpleGraph.disjoint_edgeSet.mp
    apply Set.disjoint_left.mpr
    intro p hp hq
    obtain ⟨e, he, rfl⟩ := (mem_item j p).mp hp
    obtain ⟨f, hf, hfe⟩ := (mem_item k e.val).mp hq
    obtain rfl : f = e := Subtype.ext hfe
    exact hjk (he.symm.trans hf)
  have total : (⨆ j, item j) = H := by
    apply SimpleGraph.edgeSet_injective
    ext p
    rw [edgeSet_iSup, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨e, _, rfl⟩ := (mem_item j p).mp hj
      exact e.prop
    · intro hp
      let e : H.edgeSet := ⟨p, hp⟩
      exact ⟨b.label e, (mem_item _ _).mpr ⟨e, rfl, rfl⟩⟩
  have purchase (j : J) : Buy G R D (item j) 2 := by
    let enum := (Fintype.equivFin (F j)).symm
    let e (i : Fin (Fintype.card (F j))) : H.edgeSet := (enum i).val
    have union_eq : (⨆ i, edge (src (e i)) (dst (e i))) = item j :=
      enum.iSup_comp (g := fun a : F j => one a.val)
    rw [← union_eq]
    apply buy (Fintype.card (F j)) (by simpa only [F, Nat.card_eq_fintype_card] using b.fits j)
      (fun i => src (e i)) (fun i => dst (e i)) (fun i => incl (ends_adj (e i)))
    · obtain ⟨B, hB, C, hC, loc⟩ := b.blocks j
      refine ⟨B, hB, C, hC, fun i => ?_⟩
      have h := loc (e i) (enum i).prop
      exact ⟨h.1, h.2, outside (e i)⟩
    · intro i k h
      have ne : e i ≠ e k := fun eq => h (enum.injective (Subtype.ext eq))
      exact b.matching ne ((enum i).prop.trans (enum k).prop.symm)
  let enum := (Fintype.equivFin J).symm
  refine ⟨{ m := Fintype.card J
            item := fun i => item (enum i)
            price := fun _ => 2
            disj := fun _ _ h => separate (enum.injective.ne h)
            total := enum.iSup_comp.trans total
            buy := fun i => purchase (enum i) }, rfl, ?_⟩
  simp [Nat.mul_comm]

/-- Count the entire product of possible labels; no surjectivity assumption
on the label assignment is needed. -/
theorem card_classes {n old D : ℕ} (sc : Hierarchy.Scales n) (r : Hierarchy.RankBounds n old D)
    (count : P.card ≤ 2*Q n) :
    Fintype.card (Classes P ((2*Q n)*old) (4000000*(Q n)^5)) ≤ (Q n)^14*old := by
  let q := Q n
  have hq : 10^9 ≤ q := sc.q_large
  have hpos : 0 < q := by omega
  have ho : 0 < old := (pow_pos hpos 20).trans_le r.old_ge
  have hqo : 0 < q*old := Nat.mul_pos hpos ho
  have colors : 2*((2*q)*old) + 1 ≤ 5*q*old := by
    calc _ = 4*(q*old) + 1 := by ring
         _ ≤ 5*(q*old) := by omega
         _ = _ := by ring
  change Fintype.card (Classes P ((2*q)*old) (4000000*q^5)) ≤ q^14*old
  simp only [Classes, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  calc _ ≤ ((2*q)*(2*q))*((5*q*old)*(4000000*q^5)) :=
             Nat.mul_le_mul (Nat.mul_le_mul count count) (Nat.mul_le_mul_right _ colors)
       _ = (80000000*q^8)*old := by ring
       _ ≤ (q*q^8)*old := by gcongr; omega
       _ = q^9*old := by ring
       _ ≤ q^14*old := Nat.mul_le_mul_right _ (pow_right_mono₀ hpos (by decide : 9 ≤ 14))

end CrossSchedule

/-- Buy every inter-block edge between sampled terminals, exactly once. -/
theorem across_schedule [Fintype V] {n d old D : ℕ} (hn : Fintype.card V = n)
    (sc : Hierarchy.Scales n) (r : Hierarchy.RankBounds n old D)
    (b : Hierarchy.Blocks G U (Q n) d (K n) old D P) (buy : CanBuyMatching G R P D (classSize n)) :
    ∃ S : Schedule G R D (across G (Sampling.terminals U P R) P),
      S.m ≤ (Q n)^14*old ∧ (∑ i, S.price i) ≤ 2*S.m := by
  classical
  let T := Sampling.terminals U P R
  let A := across G T P
  have sub : A ≤ Hierarchy.crossGraph G P := fun _ _ h => h.1
  have degree : A.maxDegree ≤ (2*Q n)*old := (maxDegree_mono sub).trans b.cross_maxDegree
  obtain ⟨batch⟩ := CrossSchedule.batches (G := G) (T := T) (P := P) degree (hn.le.trans sc.capacity_bounds.2.2)
  have avoid (e : A.edgeSet) : CrossSchedule.src e ∉ R ∧ CrossSchedule.dst e ∉ R := by
    have h := CrossSchedule.ends_adj e
    exact ⟨(mem_sdiff.mp h.2.1).2, (mem_sdiff.mp h.2.2).2⟩
  obtain ⟨S, hm, hprice⟩ := batch.schedule (sub.trans (Hierarchy.crossGraph_le G P)) avoid buy
  exact ⟨S, hm.le.trans (CrossSchedule.card_classes sc r b.count), hprice.le⟩

alias cross_schedule := across_schedule

end EGSolve.Pool
