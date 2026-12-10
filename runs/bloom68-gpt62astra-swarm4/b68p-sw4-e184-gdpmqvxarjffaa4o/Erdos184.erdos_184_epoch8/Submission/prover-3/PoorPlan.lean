import Submission.PoorSplit
import Submission.EarPack

/-!
# A bounded-load plan for poor edges

High-high edges and the odd spoke of each `(high vertex, low block)` label are paid directly.
Low-low edges are tagged by ordered pairs of blocks; two-spoke ears are tagged just by their low
block. Inside such a tag, the midpoint load is bounded by the size of that particular block.
`PoorSplit.joint_count` charges both families' endpoints to the original incidences only once.
-/

namespace EG
open Finset EarExtract PoorSplit
variable {V : Type*} [DecidableEq V] {S : Finset V}

/-- Treat already paid lists as a plan with no requests or endpoint load. -/
private theorem paidOnly {C : Type*} (K : C → Finset V) (R : ℕ) {M : Multiset (Sym2 V)} {k : ℕ}
    (h : Part M k) : ∃ p : EarPlan V C, p.OK K R ∧ p.edges = M ∧ p.cost ≤ k ∧ p.jobs = 0 ∧
      ∀ x, p.load x = 0 := by
  obtain ⟨W, hW, he, hc⟩ := h
  exact ⟨⟨[], W⟩, ⟨by simp, by simp, hW⟩, by simpa [EarPlan.edges] using he,
    by simpa [EarPlan.cost] using hc, rfl, fun _ => rfl⟩

omit [DecidableEq V] in
private theorem singlePart (B : Finset (Sym2 V)) (hn : ∀ e ∈ B, ¬e.IsDiag) :
    Part B.val B.card := by
  refine ⟨B.toList.map (fun e => (single e).word), ?_, ?_, by simp⟩
  · intro l hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
    refine Or.inl ⟨e.out.1, e.out.2, rfl, fun hd => hn e (mem_toList.mp he) ?_⟩
    exact e.out_eq ▸ Sym2.mk_isDiag_iff.mpr hd
  · rw [List.flatMap_map]
    change (↑(B.toList.flatMap fun e => (single e).edges) : Multiset (Sym2 V)) = _
    simp

/-- The `Sym2.out` orientation fixes an ordered pair of parts. The tag is formed only on
attached input edges, so no default vertex or default block is needed. -/
private theorem packLowLow (P : Finpartition S) (B : Finset (Sym2 V)) {R : ℕ} (hR : 0 < R)
    (hOn : On S B) (hload : ∀ x, (B.filter (x ∈ ·)).card ≤ R) :
    ∃ p : EarPlan V ↥P.parts, p.OK Subtype.val R ∧ p.edges = B.val ∧
      p.cost ≤ 4 * (P.parts.card ^ 2 * (2 * R + 1) + B.card / R) ∧ p.jobs ≤ B.card ∧
      ∀ x, p.load x ≤ (B.filter (x ∈ ·)).card := by
  let tag (e : ↥B) : ↥P.parts × ↥P.parts :=
    (⟨P.part e.val.out.1, P.part_mem.mpr ((hOn _ e.property).2 _ (Sym2.out_fst_mem _))⟩,
     ⟨P.part e.val.out.2, P.part_mem.mpr ((hOn _ e.property).2 _ (Sym2.out_snd_mem _))⟩)
  have hL (x : V) : EarColor.load B (fun e => (single e).support) x ≤ R := by
    rw [EarColor.load_eq_endLoad B single (fun j _ => by simp), EarColor.endLoad]
    simpa only [single_ends] using hload x
  have hconf (e : Sym2 V) : (EarColor.conflicts B (fun j => (single j).support) e).card ≤ 2 * R + 1 :=
    EarColor.segment_conflicts_le B single e (by simp) (hL _) (hL _) (fun _ hv => by simp at hv)
  obtain ⟨p, hp, he, hk, hn, hl⟩ := EarPlan.packInstance
    (Subtype.val : ↥P.parts → Finset V) B.attach (fun e => single e.val) univ tag
    Prod.fst Prod.snd (fun _ => 2 * R + 1) R hR (fun _ _ => Nat.succ_pos _) (fun _ _ => mem_univ _)
    (fun e _ => ⟨(single_short _).mpr (hOn _ e.property).1,
      P.mem_part ((hOn _ e.property).2 _ (Sym2.out_fst_mem _)),
      P.mem_part ((hOn _ e.property).2 _ (Sym2.out_snd_mem _))⟩) (by
      intro t _ e _
      exact (card_le_card_of_injOn Subtype.val (fun j hj =>
        EarColor.mem_conflicts.mpr ⟨j.property, (EarColor.mem_conflicts.mp hj).2⟩)
        Subtype.val_injective.injOn).trans (hconf e))
  refine ⟨p, hp, he.trans ((sum_attach B (fun e => (↑(single e).edges : Multiset (Sym2 V)))).trans
    (sum_single_edges B)), by simpa [pow_two] using hk, hn.trans_eq card_attach, ?_⟩
  intro x
  apply (hl x).trans_eq
  calc
    endCount B.attach (fun e => single e.val) x = endCount B single x := by
      simp only [endCount, card_filter]
      exact congrArg₂ (· + ·) (sum_attach B (fun e => if (single e).src = x then 1 else 0))
        (sum_attach B (fun e => if (single e).dst = x then 1 else 0))
    _ = _ := endCount_single B (fun e he => (hOn e he).1) x

/-- Inside a low-block tag, each high midpoint can occur only for one label. This is the
reason for paying the *sum* of block sizes, rather than `number of blocks × max block size`. -/
private theorem highLow_conflicts (P : Finpartition S) (H : Finset V) (E : Finset (Sym2 V)) {R : ℕ}
    (hEnd : ∀ x, endCount (indices univ (ports P H E)) (ear hub (ports P H E)) x ≤ R)
    (t : ↥P.parts) (i : Index (ports P H E)) :
    let N := ports P H E
    let Jt := EarPlan.classSet (indices univ N) (fun j => j.1.2) t
    (EarColor.conflicts Jt (fun j => (ear hub N j).support) i).card ≤ 2 * R + 1 + t.val.card := by
  let I : Finset (Label P H) := univ
  let N := ports P H E
  let J := indices I N
  let A := ear hub N
  let Jt := EarPlan.classSet J (fun j => j.1.2) t
  have low (j : Index N) : (A j).src ∉ H ∧ (A j).dst ∉ H :=
    ⟨(mem_filter.mp (endpoints_mem hub N j).1).2.1, (mem_filter.mp (endpoints_mem hub N j).2).2.1⟩
  have end_bound (v : V) (hv : v ∉ H) : EarColor.load Jt (fun j => (A j).support) v ≤ R := by
    rw [EarColor.load_eq_endLoad Jt A (fun j _ hj => by
      have eq : v = hub j.1 := by simpa only [A, ear_mid, List.mem_singleton] using hj
      exact hv (eq ▸ j.1.1.property)), EarColor.endLoad]
    apply le_trans _ (hEnd v)
    rw [endCount_eq_either J A v (fun j _ => endpoints_ne hub N j)]
    exact card_le_card fun j hj => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hj).1).1, (mem_filter.mp hj).2⟩
  have mid_bound (h : ↥H) : EarColor.load Jt (fun j => (A j).support) h.val ≤ t.val.card := by
    rw [EarColor.load_eq_midLoad Jt A (fun j _ =>
      ⟨fun eq => (low j).1 (eq ▸ h.property), fun eq => (low j).2 (eq ▸ h.property)⟩), EarColor.midLoad]
    let q : Label P H := (h, t)
    calc
      _ ≤ (J.filter (fun j => j.1 = q)).card := by
        apply card_le_card
        intro j hj
        obtain ⟨hjC, hv⟩ := mem_filter.mp hj
        obtain ⟨hjJ, ht⟩ := mem_filter.mp hjC
        have eq : h.val = j.1.1.val := by simpa only [A, hub, ear_mid, List.mem_singleton] using hv
        exact mem_filter.mpr ⟨hjJ, Prod.ext (Subtype.ext eq.symm) ht⟩
      _ = (N q).card / 2 := card_label N (mem_univ q)
      _ ≤ t.val.card := (Nat.div_le_self ..).trans (card_filter_le ..)
  apply (EarColor.segment_conflicts_le Jt A i (by simp [A]) (end_bound _ (low i).1)
    (end_bound _ (low i).2) (M := t.val.card) ?_).trans (by omega)
  intro v hv
  obtain rfl : v = hub i.1 := by simpa only [A, ear_mid, List.mem_singleton] using hv
  exact mid_bound i.1.1

/-- Pack the paired high-low edges and pay the unpaired spokes, at most one per label. -/
private theorem packHighLow (P : Finpartition S) (H : Finset V) (E : Finset (Sym2 V)) {R : ℕ}
    (hR : 0 < R) (hEnd : ∀ x, endCount (indices univ (ports P H E)) (ear hub (ports P H E)) x ≤ R) :
    let N := ports P H E
    let J := indices univ N
    ∃ p : EarPlan V ↥P.parts, p.OK Subtype.val R ∧ p.edges = spokes univ hub N ∧
      p.cost ≤ H.card * P.parts.card + 4 * (P.parts.card * (2 * R + 1) + S.card + J.card / R) ∧
      p.jobs ≤ J.card ∧ ∀ x, p.load x ≤ endCount J (ear hub N) x := by
  let I : Finset (Label P H) := univ
  let N := ports P H E
  let J := indices I N
  let A := ear hub N
  let K : ↥P.parts → Finset V := Subtype.val
  let tag (j : Index N) : ↥P.parts := j.1.2
  obtain ⟨p, hp, he, hk, hn, hl⟩ := EarPlan.packInstance K J A univ tag id id
    (fun t => 2 * R + 1 + t.val.card) R hR (fun _ _ => Nat.add_pos_left (Nat.succ_pos _) _) (fun _ _ => mem_univ _)
    (fun j _ => ⟨ear_short hub N j (hub_not_port _), (mem_filter.mp (endpoints_mem hub N j).1).1,
      (mem_filter.mp (endpoints_mem hub N j).2).1⟩) (fun t _ i _ => highLow_conflicts P H E hEnd t i)
  obtain ⟨q, hq, hqe, hqk, hqn, hql⟩ := paidOnly K R (part_leftEdges I hub N (fun i _ => hub_not_port i))
  have hsum : (∑ t : ↥P.parts, (2 * R + 1 + t.val.card)) = P.parts.card * (2 * R + 1) + S.card := by
    rw [sum_add_distrib, sum_coe_sort P.parts Finset.card, P.sum_card_parts]; simp
  have hleft : (leftLabels I N).card ≤ H.card * P.parts.card :=
    (card_le_card (leftLabels_subset I N)).trans_eq (by simp [I, Label])
  refine ⟨p.append q, hp.append hq, ?_, ?_, ?_, ?_⟩
  · rw [EarPlan.edges_append, he, hqe, edges_partition]
  · rw [hsum] at hk
    rw [EarPlan.cost_append, Nat.add_comm]
    exact Nat.add_le_add (hqk.trans hleft) hk
  · simpa only [EarPlan.jobs_append, hqn, add_zero] using hn
  · intro x
    simpa only [EarPlan.load_append, hql, add_zero] using hl x

/-- The core estimate for any designated set of hubs. All vertices of `S` not in `H` must have
low incident-edge count. The sharper job and floor charges use the total number of original
edges, rather than twice that number. -/
theorem poorPlanOfLowDegree (P : Finpartition S) (H : Finset V) (E0 : Finset (Sym2 V)) {R : ℕ}
    (hOn : On S E0) (hR : 0 < R) (hLow : ∀ x ∈ S \ H, (E0.filter (x ∈ ·)).card ≤ R) :
    let t := P.parts.card
    ∃ p : EarPlan V ↥P.parts, p.OK Subtype.val R ∧ p.edges = E0.val ∧
      p.cost ≤ H.card ^ 2 + H.card * t + 4 * ((t ^ 2 + t) * (2 * R + 1) + S.card + E0.card / R) ∧
      p.jobs ≤ E0.card ∧ ∀ x, p.load x ≤ R := by
  let A := inside E0 H
  let B := inside E0 (S \ H)
  let M := mixed S H E0
  let I : Finset (Label P H) := univ
  let N := ports P H E0
  let J := indices I N
  let t := P.parts.card
  have joint (x : V) : (B.filter (x ∈ ·)).card + endCount J (ear hub N) x ≤ R :=
    joint_count P H E0 hOn hLow x
  obtain ⟨a, ha, ea, ka, na, la⟩ := paidOnly (Subtype.val : ↥P.parts → Finset V) R
    (singlePart A (fun e he => (hOn e (inside_subset E0 H he)).1))
  obtain ⟨b, hb, eb, kb, nb, lb⟩ := packLowLow P B hR (fun e he => hOn e (inside_subset E0 _ he))
    (fun x => (Nat.le_add_right ..).trans (joint x))
  obtain ⟨c, hc, ec, kc, nc, lc⟩ := packHighLow P H E0 hR (fun x => (Nat.le_add_left ..).trans (joint x))
  have hs : spokes I hub N = M.val := spokes_eq_mixed P H E0 hOn
  have hledger : A.val + B.val + M.val = E0.val := ledger S H E0
  have hJ : J.card ≤ M.card := (card_indices_le I hub N).trans_eq (congrArg Multiset.card hs)
  have hcard := congrArg Multiset.card hledger
  simp only [Multiset.card_add] at hcard
  change A.card + B.card + M.card = E0.card at hcard
  have hcount : B.card + J.card ≤ E0.card := by omega
  have hfloor := (Nat.div_add_div_le_add_div (x := B.card) (y := J.card) (z := R)).trans (Nat.div_le_div_right hcount)
  have hpaid := ka.trans (inside_card E0 H)
  refine ⟨(a.append b).append c, (ha.append hb).append hc, ?_, ?_, ?_, ?_⟩
  · rw [EarPlan.edges_append, EarPlan.edges_append, ea, eb, ec]
    exact (congrArg (A.val + B.val + ·) hs).trans hledger
  · change b.cost ≤ 4 * (t ^ 2 * (2 * R + 1) + B.card / R) at kb
    change c.cost ≤ H.card * t + 4 * (t * (2 * R + 1) + S.card + J.card / R) at kc
    simp only [EarPlan.cost_append]
    change a.cost + b.cost + c.cost ≤ H.card ^ 2 + H.card * t +
      4 * ((t ^ 2 + t) * (2 * R + 1) + S.card + E0.card / R)
    rw [Nat.add_mul]
    omega
  · simpa only [EarPlan.jobs_append, na, zero_add] using (Nat.add_le_add nb nc).trans hcount
  · intro x
    simpa only [EarPlan.load_append, la, zero_add] using (Nat.add_le_add (lb x) (lc x)).trans (joint x)

/-- Plan the entire input edge set at capacity `R`, choosing `H` by the strict degree
threshold. `poorHigh_card S E0 R` bounds the size of this same `H`. -/
theorem poorPlan (P : Finpartition S) (E0 : Finset (Sym2 V)) {R : ℕ} (hOn : On S E0) (hR : 0 < R) :
    let H := S.filter (fun x => R < (E0.filter (x ∈ ·)).card)
    let t := P.parts.card
    ∃ p : EarPlan V ↥P.parts, p.OK Subtype.val R ∧ p.edges = E0.val ∧
      p.cost ≤ H.card ^ 2 + H.card * t + 4 * ((t ^ 2 + t) * (2 * R + 1) + S.card + (2 * E0.card) / R) ∧
      p.jobs ≤ 2 * E0.card ∧ ∀ x, p.load x ≤ R := by
  let H := S.filter (fun x => R < (E0.filter (x ∈ ·)).card)
  have hLow (x : V) (hx : x ∈ S \ H) : (E0.filter (x ∈ ·)).card ≤ R :=
    le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)
  obtain ⟨p, hp, he, hk, hn, hl⟩ := poorPlanOfLowDegree P H E0 hOn hR hLow
  have h2 : E0.card ≤ 2 * E0.card := by omega
  exact ⟨p, hp, he, hk.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (Nat.div_le_div_right h2) _)) _), hn.trans h2, hl⟩

end EG
