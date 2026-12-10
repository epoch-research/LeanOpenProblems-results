import Submission.OuterPart15
import Submission.MatchedPart15
import Submission.PartInner

/-! # Contracting one dense host

The three demands on the reservoir (closing inner paths, connecting paired
spokes, and lifting proxy cycles) are scheduled together. The recursive
budget of the proxy plus the local payment fit the original graph's budget.
-/

namespace EG15
open Finset SimpleGraph EGJobs EGScale EGScale.Scale EGPackGlue EGLocalEdges
open scoped Classical
universe u

private theorem pay_host {V : Type u} [Fintype V] {G : SimpleGraph V} {A coef : ℕ}
    (t : EGHost.Data G univ A) (hc : 2 * EGDenseAllowance.K A ≤ coef)
    (ih : EGDirect.Smaller.{u} coef (Fintype.card V)) :
    EGCyclePacking.Bounded G (EGOverlap.allowance coef (Fintype.card V)) := by
  classical
  let n := Fintype.card V
  let C := t.B \ t.Z
  let S := links G C t.lowExt
  let bound := D n t.L
  have hs : Scale n t.L := ⟨t.large, t.room⟩
  have hp : 0 < bound := hs.posTier (by decide : 32 ≤ 256)
  have hlink := link_bounds G t.B t.lowExt bound _ t.forward_bound
  have hrow : ∀ v, EGSpokes.rowDegree S v ≤ bound := hlink.2
  have hm : S.card ≤ n * tier n t.L 256 := hlink.1
  obtain ⟨w,hk,hcap⟩ := EGWithin.exists_plan S C (fun z hz ↦ (mem_links.mp hz).1) hp le_rfl hrow
  obtain ⟨U,hu,hlog,o⟩ := t.router
  let d := shell G t.B t.Z t.X U w.Q.rem Finset.sdiff_subset
  obtain ⟨I,instI,ki,pi,hki,li,ci,ii⟩ := EG8.inner_part G d hu
  obtain ⟨pw,lw,cw,iw⟩ := matched_part t hu w hrow hcap
  obtain ⟨J,instJ,kq,pq,hkq,lq,cq,iq⟩ := outer_part t hu w ih
  have hjobs := limits_triple li lw lq hp
  have hbn : C.card ≤ t.B.card := card_le_card sdiff_subset
  have hcn : C.card ≤ n := C.card_le_univ
  have hn : 4*d.C.card + S.card + n ≤ 32*(n + S.card) := by change 4*C.card + S.card + n ≤ _; omega
  have he : 8+4*bound ≤ 32*(bound+1) := by omega
  have hb : bound ≤ 32*(bound+1) := by omega
  obtain ⟨p⟩ := t.schedule o ((pi.jobs.sum pw.jobs).sum pq.jobs) hm hn he hb hjobs
    ((ci.sum cw).sum cq) ((ii.sum iw).sum iq)
  let r := Fintype.card (Option ↥(univ \ C))
  have hr : r + C.card ≤ n + 1 := by
    dsimp only [r]
    rw [Fintype.card_option,Fintype.card_coe]
    have hcc := card_sdiff_add_card_eq_card (Finset.subset_univ C)
    change _ + C.card = n at hcc
    omega
  have hki' : ki ≤ 4*t.B.card := hki.trans (Nat.mul_le_mul_left _ hbn)
  have hkw : w.k ≤ 2*t.B.card + 2*bound + 1 := by omega
  exact EG8.triplePay_allowance pi pw pq p t.X_subset hu t.Z_subset (hs.smallD t.block_large)
    hp t.busy_le_D t.X_bound hlog hr hki' hkw hkq hc

/-- The dense branch of the order induction holds with a uniform constant. -/
theorem denseStep : ∃ K N : ℕ, EGDirect.DenseStep.{u} K N := by
  classical
  obtain ⟨N,A,hex⟩ := EGHost.exists_data.{u}
  refine ⟨EGDenseAllowance.K A, N, ?_⟩
  intro V _ G coef hc _ hn hd ih
  obtain ⟨t⟩ := hex G univ hn hd
  exact pay_host t hc ih

end EG15
