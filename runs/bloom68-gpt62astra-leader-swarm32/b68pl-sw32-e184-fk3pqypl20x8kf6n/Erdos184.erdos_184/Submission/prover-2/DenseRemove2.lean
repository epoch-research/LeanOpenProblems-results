import Submission.FinalStep
import Submission.BulkPrepared
import Submission.PortalPrepared
import Submission.DenseDispatch
import Submission.ResidualDispatch
import Submission.GrayPack
import Submission.DenseState
import Submission.DenseWitnessInputs

/-! # Contracting one expanding core and lifting its optimum -/

namespace Erdos184.DenseRemove2
open SimpleGraph Finset DensePartition PortalPair DenseBudget DenseAssembly _root_.Erdos184.Partition SizeRecursion
open scoped Classical
universe u

private lemma inKernel {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (C H : Finset V) {l r : I → V} (p : ∀ i,G.Walk (l i) (r i))
    (hin : ∀ i z, z ∈ (p i).support → z ∈ C\H) :
    (⋃ i, (p i).edgeSet) ⊆ (kernel G C).edgeSet := by
  apply Set.iUnion_subset
  intro i e
  induction e using Sym2.ind with
  | h x y =>
    intro he
    exact (kernel_adj G C x y).2 ⟨(p i).edges_subset_edgeSet he,
      (mem_sdiff.mp (hin i x ((p i).fst_mem_support_of_mem_edges he))).1,
      (mem_sdiff.mp (hin i y ((p i).snd_mem_support_of_mem_edges he))).1⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem remove {V : Type u} [Fintype V] [dV : DecidableEq V] (G : SimpleGraph V) [dA : DecidableRel G.Adj]
    {M : ℕ} (w : DenseSeed.Witness G M 100 2002 64) :
    ∃ R : GraphState.{u}, 2*R.order +w.core.card ≤ 2*Fintype.card V ∧
      best G ≤ best R.graph + (100*(M+1)+1000)*w.core.card := by
  classical
  have hd : dV = Classical.decEq V := Subsingleton.elim _ _
  subst dV
  have ha : dA = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim _ _
  subst dA
  let C := w.core
  let E := C ∪ w.grey
  let H := DenseInputs.H G C w.grey w.A
  let q := Fintype.card V
  let Q := scale q w.A
  let cross := links G C E H
  have pre := DenseInputs.ofWitness w
  obtain ⟨B : Single cross⟩ := PortalPair.exists_pairing (fun _ : ↥(C\H : Finset V) ↦ ()) cross
  let vert := splitVert C H
  have hL : 0 < Q 10 := scale_pos pre.room (by decide : 10 ≤ 100)
  obtain ⟨bulk⟩ := BulkPost.prepare_bulk B G vert (links_adj G) (d:=Q 20) hL
    (fun x ↦ by convert! pre.outer_load x using 2 <;> congr 1)
    (fun c ↦ by convert! pre.inner_load c using 2 <;> congr 1)
  obtain ⟨ps⟩ := PortalPrep.preparePortal G B pre.ce_sub (d:=Q 20)
    (fun c ↦ by convert! pre.inner_load c using 2 <;> congr 1)
  have hbr (i : B.sticks) : bulk.src i ∈ C\H ∧ bulk.dst i ∈ C\H := by
    obtain ⟨c,hs⟩ := bulk.src_core i
    obtain ⟨e,ht⟩ := bulk.dst_core i
    exact ⟨hs.symm ▸ c.2, ht.symm ▸ e.2⟩
  have hpor (v : V) : (univ.filter fun i : Fin ps.count ↦ v=ps.src i ∨ v=ps.dst i).card ≤ Q 20 := by
    rw [Finset.filter_or]; exact (Finset.card_union_le ..).trans (ps.load v)
  have hM : Fintype.card B.sticks + Fintype.card (Fin ps.count) ≤ 2*cross.card+q := by
    simp only [Fintype.card_coe,Fintype.card_fin]
    have := B.card_identity; have := ps.count_le; change _ ≤ 2*cross.card + Fintype.card V; omega
  obtain ⟨⟨W⟩, _⟩ := DenseDispatch.simultaneous G C H bulk.src bulk.dst ps.src ps.dst bulk.f bulk.avoid
      (q:=q) (k:=w.s) (m:=cross.card) le_rfl pre.room pre.q1_le w.size_bound w.expand pre.mass hM
      pre.heavy_card (fun i ↦ by convert! bulk.batch_cap i using 2 <;> congr 1)
      bulk.ban_cap bulk.end_cap hpor hbr (fun i ↦ ⟨ps.src_core i, ps.dst_core i⟩)
  have old := ps.finish W.spoke W.spoke_path W.spoke_in W.spoke_disjoint
  have stick := bulk.finish W.bulk W.bulk_path (fun i z hz ↦ ⟨⟨z, W.bulk_in i z hz⟩,rfl⟩)
    (fun i j hij ↦ Finset.disjoint_left.mpr (fun e he h' ↦
      Set.disjoint_left.mp (W.bulk_disjoint hij) (List.mem_toFinset.mp he) (List.mem_toFinset.mp h')))
    W.bulk_avoid W.bin_sep
  have inside := ResidualCore.residualPack_dispatch w W
  have grayP := GrayPack.pack_budget G pre.ce_sub pre.gray_card
  let R := DensePortal.compressed G B
  refine ⟨state R, pre.shrink_portal, ?_⟩
  change best G ≤ best R + _
  obtain ⟨hU,hW,hK,hG⟩ := wire_bulk_partition G pre.ce_sub pre.hc_sub B
  obtain ⟨hag,hak⟩ := Set.disjoint_union_right.mp hK
  have hSep : Disjoint (⋃ i,(W.spoke i).edgeSet) (⋃ i,(W.bulk i).edgeSet) := by
    rw [← Dispatch.coe_uses, ← Dispatch.coe_uses]; exact Finset.disjoint_coe.mpr W.sep.symm
  have hcost := Pack.combineCoreParts (G:=G) _ _ _ _ _ _
    (by simpa [Set.union_assoc] using hU) (hak.symm.union_right hG.symm) hag.symm hW
    (inKernel C H W.spoke W.spoke_in) (inKernel C H W.bulk W.bulk_in) hSep old (by
      convert! stick using 2
      ext e; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_biUnion]; rfl) grayP inside
  apply (best_le_iff.mpr hcost).trans
  have h1 : B.sticks.card ≤ cross.card := by have := B.card_identity; omega
  have h2 : 3 * Q 20 + B.sticks.card / Q 10 + 1 ≤ C.card :=
    (by gcongr : 3 * Q 20 + B.sticks.card / Q 10 + 1 ≤ 3 * Q 20 + cross.card / Q 10 + 1) |>.trans pre.bins_core
  change best R + (3*Q 20+B.sticks.card/Q 10+1) + (2*(1+M))*C.card + 7*C.card ≤ _
  try dsimp only [C] at *
  nlinarith only [h2, Nat.zero_le (M*C.card), Nat.zero_le C.card]

end Erdos184.DenseRemove2
