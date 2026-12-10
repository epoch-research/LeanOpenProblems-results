import Submission.E184.DenseSetup
import Submission.E184.DenseInputs
import Submission.E184.CloseBatches
import Submission.E184.DenseLedger
import Submission.E184.StairCost

/-! # Dense step for the cycle decomposition

Assemble the sampled client basin and its robust connector, close all non-deferred
batches, and certify the residual matching router as a bank.
-/

namespace Erdos184.EG

open SimpleGraph Erdos184.Router Erdos184.Router.Dyadic Erdos184.RouterBatch
open scoped Classical

private theorem dense_cleanup {x b r m t : ℕ} (hpart : x + b + r = t)
    (hfr : b ≤ H*x) (hm : 100*m ≤ x) : b+m ≤ 2*(H+1)*(t-r-(b+m)) := by
  let c := x - m
  have hx : c + m = x := Nat.sub_add_cancel (show m ≤ x by omega)
  have h2 : x ≤ 2*c := by omega
  have hc : t-r-(b+m) = c := by omega
  rw [hc]
  calc
    b + m ≤ H*x + x := Nat.add_le_add hfr (by omega)
    _ = (H+1)*x := by ring
    _ ≤ (H+1)*(2*c) := Nat.mul_le_mul_left _ h2
    _ = 2*(H+1)*c := by ring

set_option maxHeartbeats 1800000 in
private theorem dense_of_setup {V : Type*} [LinearOrder V] {U : Finset V} {E : ESet V} {t : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hE : On E U)
    (haE : ∀ a b, G.Adj a b ↔ s(a,b) ∈ E)
    (d : DenseSetup G U t) (level : ℕ) :
    Nonempty (DenseOut E U level (first t) 3 (2*(H+1))) := by
  classical
  let C : GatewayCore G d.X d.relay d.core d.rank (coreK t) d.s :=
    ⟨d.core_sub, d.relay_sub, d.degree, d.cut, d.gate⟩
  let Int := within E d.clean
  have hInt : On Int d.clean := fun e he => ⟨(hE e (mem_within.mp he).1).1, (mem_within.mp he).2⟩
  obtain ⟨P, hpath, hV, hdis, hcov, hend, hsize⟩ := hInt.exists_stair_paths
  let arr := mkDenseInputs (f := d.row) (h := batchSize t d.i) (S_int := Int)
    (d.disjoint_XR.symm.mono_right d.clean_sub)
    (fun r _ => Finset.filter_subset (G.Adj r) d.clean) d.row_card_le d.col_card_le
    d.round.batch_pos hpath hV hdis hcov hend
  have hP := hsize.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card d.clean_sub))
  have hcomp := (d.round.pathBatch_count d.volume_le).trans d.first_le
  have hcount : Fintype.card arr.Batch ≤ 3*d.X.card := arr.hcount.trans (by omega)
  have apos : 0 < aout t d.i := Nat.two_pow_pos _
  have spos : 0 < sigma t d.i := Nat.two_pow_pos _
  have hvol : t ≤ t*aout t d.i := Nat.le_mul_of_pos_right _ apos
  have hslots : Fintype.card (BatchSlot arr.nn) ≤ 3*(t*aout t d.i) := by
    have h := arr.hslots
    have h' := Nat.add_le_add hP d.volume_le
    have hX := d.X_card_le.trans hvol
    exact h.trans (by omega)
  have loaded : 6+sigma t d.i +sigma t d.i ≤ d.s := by change _ ≤ 100*_; omega
  have smallF := d.route_budgets (F := 0) (n := Fintype.card (BatchSlot arr.nn))
    (cost_le_useBudget (by omega) (by omega))
  simp only [Nat.zero_add] at smallF
  have hs := d.route_threshold
  have bcap (b : arr.Batch) : (arr.nn b + 1)*(D t+1) ≤ d.s :=
    (Nat.mul_le_mul_right _ (arr.hbatch b)).trans d.batch_support
  obtain ⟨used, hused, _, paid, hu, hdeg⟩ := closeBatches C hs.1 hs.2.1 arr.a arr.z arr.mid
    (fun i ↦ d.clean_sub_nonrelay (arr.ha i)) (fun i ↦ d.clean_sub_nonrelay (arr.hz i))
    arr.hn (fun i v hv => ((Finset.mem_union.mp (arr.hmem i v hv)).elim
        (fun hc => (d.mem_clean.mp hc).2.1) (fun hr hvr => Finset.disjoint_left.mp d.disjoint_XR (d.relay_sub hvr) hr)))
    arr.hvs arr.hes (fun i => d.route_length _ _ (d.clean_sub (arr.hz i)) (d.clean_sub (arr.ha _)))
    bcap (fun v _ => (arr.hload v).trans (by omega)) smallF.1 smallF.2
  let g (v : V) := paired (d.row v)
  let rows := deferRows d.R d.row g
  let gate := deferGate d.row g
  have hrR : rows ⊆ d.R := Finset.filter_subset ..
  have hgClean (v : V) (hv : v ∈ rows) : gate v ∈ d.clean :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (deferGate_mem hv)).1).1
  have rowsCnt := (Finset.card_le_card hrR).trans (d.R_card_le.trans hvol)
  have uCost : used.card ≤ 512*(t*aout t d.i*D t) :=
    hu.trans (by calc Fintype.card (BatchSlot arr.nn)*D t ≤ (3*(t*aout t d.i))*D t := Nat.mul_le_mul_right _ hslots
                   _ ≤ 512*(t*aout t d.i*D t) := by rw [Nat.mul_assoc]; omega)
  have bigF := d.route_budgets (F := used.card) (n := rows.card) (cost_le_useBudget uCost (by omega))
  have hl (v) (hv : v ∈ d.X \ d.relay) : usedAt used v + (rows.filter (fun r => gate r=v)).card ≤ d.s := by
    exact (Nat.add_le_add ((hdeg v (Finset.mem_sdiff.mp hv).2).trans (arr.hload v))
      ((card_deferGate_le d.row g d.R v).trans (d.col_card_le v))).trans loaded
  have oneCap : D t+1 ≤ d.s :=
    (Nat.le_mul_of_pos_left _ d.round.batch_pos).trans d.batch_support
  let bank := gatewayBank C level rows gate used hs.1 hs.2.1 (d.disjoint_XR.symm.mono_left hrR)
      (fun r hr => d.clean_sub_nonrelay (hgClean r hr))
      (fun a ha b hb => d.route_length _ _ (d.clean_sub (hgClean a ha)) (d.clean_sub (hgClean b hb)))
      oneCap hl bigF.1 bigF.2
  have hpool : relayPool G d.X d.relay ⊆ E := by
    intro e he
    induction e using Sym2.ind with | _ x y => exact (haE x y).mp (relayPool_sub_edgeSet _ _ he)
  have hbranches : d.exceptional.card ≤ 2*(H+1)*(U.card-d.R.card-d.exceptional.card) := by
    rw [d.exceptional_card, d.block_card]
    exact dense_cleanup d.partition_card d.fringe_le d.marked_le
  have eq_base : baseUnion arr.a arr.z arr.mid = within E d.clean ∪ rowEdges d.R g := arr.hcover
  exact makeDenseOut bank hE d.first_le d.X_sub d.R_sub (Finset.union_subset d.B_sub (d.marked_sub.trans d.X_sub))
    d.disjoint_XR (Finset.disjoint_union_left.mpr ⟨d.disjoint_BR, d.disjoint_XR.mono_left d.marked_sub⟩)
    d.clean_sub d.outside_exceptional hbranches hrR (f := d.row) (g := g)
    (fun _ hr => deferGate_mem hr) (fun r hr _ hc => deferGate_covers hr hc (card_leftover_le_one (d.row r)))
    (fun r _ c => Finset.mem_filter.trans (and_congr_right fun _ => (G.adj_comm r c).trans (haE c r)))
    (fun r _ => paired_subset (d.row r)) rfl hused hpool (relayPool_on d.relay_sub)
    (fun e he => by obtain ⟨x, hx, hxR⟩ := relayPool_hits he
                    exact ⟨_, hx, fun hC => (d.mem_clean.mp hC).2.1 hxR⟩)
    (eq_base ▸ paid.mono hcount)

/-- Dense alternative: one large, retireable block is available with a simultaneous
router for all possible future matchings, at uniform absolute cost. -/
theorem denseBlockP3 {V : Type*} [dec : DecidableEq V]
    (E : ESet V) (U Q : Finset V) (hE : On E U) (ht : Large U.card)
    (hQ : Q.Nonempty) (hsub : Q ⊆ U)
    (hdeg : ∀ v ∈ Q, δ U.card ≤ (Q.filter fun w => s(v,w) ∈ E).card) (level : ℕ) :
    Nonempty (DenseOut E U level (first U.card) 3 (2*(H+1))) := by
  classical
  let o : LinearOrder V := linearOrderOfSTO WellOrderingRel
  have horder : dec = o.toDecidableEq := Subsingleton.elim _ _
  subst dec
  let G : SimpleGraph V := fromEdgeSet (E : Set (Sym2 V))
  have ha (a b : V) : G.Adj a b ↔ s(a,b) ∈ E := by
    change (_ ∧ a ≠ b) ↔ _
    refine ⟨And.left, fun he ↦ ⟨he, ?_⟩⟩
    exact fun h ↦ (hE _ he).1 (Sym2.mk_isDiag_iff.mpr h)
  obtain ⟨d⟩ := exists_denseSetup (exists_robust_core G) ht U Q rfl hsub hQ
    (fun v hv => by simpa only [Client.degIn, ha] using hdeg v hv)
  exact dense_of_setup hE ha d level

end Erdos184.EG
