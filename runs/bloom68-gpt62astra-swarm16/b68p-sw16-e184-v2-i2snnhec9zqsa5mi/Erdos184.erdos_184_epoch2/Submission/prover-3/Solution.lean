import Submission.ThreeJobs
import Submission.PartInner
import Submission.PartProxy
import Submission.WithinJobs
import Submission.DirectInduct

/-! # Dense contraction: the local routed packs and the recursive proxy graph -/

open Finset SimpleGraph EGShell EGHost EGJobs EG8 EGPackGlue EGLocalEdges EGScale EGScale.Scale
open scoped Classical
namespace EGSolve
universe u
variable {V : Type u} [Fintype V]

/-- Pay the matched (non-singleton) spokes at the healthy boundary by calling
one cycle constructor for each conflict-free batch. -/
private noncomputable def spokePart (G : SimpleGraph V) (U B Z X : Finset V)
    (w : EGWithin.Plan (links G (B \ Z) ((univ \ B) \ X))) (hU : U ⊆ B \ Z) :
    let d := shell G B Z X U w.Q.rem (by exact Finset.sdiff_subset)
    Part G d d.matched w.Site (Fin w.k) w.k := by
  intro d
  let K := reserveGraph G (B \ Z) U
  refine ⟨w.jobs, ?_⟩
  intro q
  have hlinks : ∀ e∈d.S, e.1 ∈ d.C ∧ e.2 ∉ d.C ∧ G.Adj e.1 e.2 := by
    rintro ⟨a,b⟩ he
    exact ⟨(d.sides he).1,(d.sides he).2,(mem_links.mp he).2.2⟩
  obtain ⟨H,hHG,hpay,hedge⟩ := w.pay_schedule d.C hlinks (q.mapLe (reserve_le ..)) hU
  refine ⟨of_matched d q.path hHG hpay ?_⟩
  intro e
  refine (hedge e).trans ?_
  apply or_congr
  · rfl
  · apply exists_congr; intro j
    change e ∈ ((q.path j).mapLe _).edges ↔ e ∈ (q.path j).edges
    rw [Walk.edges_mapLe_eq_edges]

private theorem hostBound (G : SimpleGraph V) {A coef : ℕ} (t : EGHost.Data G univ A)
    (hc : 2 * EGDenseAllowance.K A ≤ coef) (ih : EGDirect.Smaller.{u} coef (Fintype.card V)) :
    EGCyclePacking.Bounded G (EGOverlap.allowance coef (Fintype.card V)) := by
  classical
  let S := (univ : Finset V)
  let C := t.B \ t.Z
  let d := D S.card t.L
  let W := links G C t.lowExt
  have hs : Scale S.card t.L := ⟨t.large,t.room⟩
  have hd : 0 < d := hs.posTier (by decide)
  have hb : 128*d ≤ t.B.card := hs.smallD t.block_large
  obtain ⟨hm,hrow⟩ := link_bounds G t.B t.lowExt d _ t.forward_bound
  change W.card ≤ S.card * tier S.card t.L 256 at hm
  change ∀v, EGSpokes.rowDegree W v ≤ d at hrow
  have hstart (e : V×V) (he : e∈W) : e.1∈C := (mem_links.mp he).1
  obtain ⟨w,hk,hcap⟩ := EGWithin.exists_plan W C hstart hd le_rfl hrow
  obtain ⟨U,hUC,hUcost,o⟩ := t.router
  let z := shell G t.B t.Z t.X U w.Q.rem (by exact Finset.sdiff_subset)
  have hcz : C.card + t.Z.card = t.B.card := Finset.card_sdiff_add_card_eq_card t.Z_subset
  have hcb : C.card ≤ t.B.card := by omega
  let pw := spokePart G U t.B t.Z t.X w hUC
  have he : pw.jobs = w.jobs := by rfl
  have hwp : Limits pw.jobs W.card (2*d) d 0 := he ▸ w.jobs_limits hrow hcap
  have hwc : pw.jobs.Compatible := he ▸ w.jobs_compatible
  have hwt : pw.jobs.Inside (C : Set V) := he ▸ w.jobs_inside hstart
  obtain ⟨I,instI,i,pi,hpi,hil,hic,hit⟩ := inner_part G z hUC
  letI : Fintype I := instI
  let Y := S \ C
  have hrc : (Y.card+1) + C.card = Fintype.card V+1 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
    rw [Finset.card_univ] at h
    change (Y.card + C.card = Fintype.card V) at h
    omega
  have hz : t.Z.card ≤ d := t.busy_le_D
  have hr : Y.card+1 < Fintype.card V := (EGDenseAllowance.shrink hcz hb hd hz hrc.le).2
  have ht (e : V×V) (he : e ∈ z.T) : G.Adj e.1 e.2 := (mem_links.mp (z.sub he)).2.2
  have hr' : Fintype.card (Option ↥(univ \ z.C)) = Y.card+1 := by
    rw [Fintype.card_option, Fintype.card_coe]
    rfl
  have hrT (v : V) : (z.T.filter fun e ↦ e.1 = v).card ≤ d :=
    (Finset.card_le_card (Finset.filter_subset_filter _ z.sub)).trans (hrow v)
  obtain ⟨Q,instQ,q,pq,hpq,hql,hqc,hqt⟩ := proxy_part G z hUC d coef ht (fun _ _ _ ↦ w.Q.sparse) hrT (hr'.trans_lt hr) ih
  letI : Fintype Q := instQ
  obtain ⟨ps⟩ := t.schedule_triple o hm (show 4*z.C.card ≤ 4*t.B.card from Nat.mul_le_mul_left _ hcb)
    le_rfl (by simpa only [Finset.card_univ] using (le_refl (Fintype.card V))) hil hwp hql hic hwc hqc hit hwt hqt
  apply triplePay_allowance pi pw pq ps t.X_subset hUC t.Z_subset hb hd hz t.X_bound (by simpa [S] using hUcost) hrc.le
  · exact hpi.trans (Nat.mul_le_mul_left _ hcb)
  · change w.k ≤ 2*t.B.card+2*d+1; omega
  · simpa only [hr'] using hpq
  · exact hc

/-- Uniformly over all orders and all vertex types in this universe, the dense
branch required by the recursive allowance. -/
theorem denseStep : ∃ K N, EGDirect.DenseStep.{u} K N := by
  classical
  obtain ⟨N,A,host⟩ := EGHost.exists_data.{u}
  refine ⟨EGDenseAllowance.K A, N, ?_⟩
  intro V _ G C hc _ hN hDense ih
  obtain ⟨t⟩ := host G Finset.univ (by simpa using hN) (by simpa only [Finset.card_univ, EGDirect.Dense] using hDense)
  exact hostBound G t hc ih
end EGSolve
