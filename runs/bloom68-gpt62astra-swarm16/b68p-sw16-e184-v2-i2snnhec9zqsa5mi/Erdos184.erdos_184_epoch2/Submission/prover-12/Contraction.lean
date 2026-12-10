import Submission.DirectInduct
import Submission.PartInner
import Submission.PartProxy
import Submission.HostSchedule
import Submission.WithinJobs

/-! # A single dense contraction

Choose one large shell, and work in its nonbusy part `C`. Pair outbound
links at their targets leaving at most one per target. The single links
become the spokes of a smaller graph with one proxy for `C`. Apply the
induction hypothesis there. A simultaneous schedule then pays for the
three disjoint base families: the internal edges, the paired links, and
that proxy decomposition. The remaining cuts and the residual graph on
the reservoir fit in the allowance released by shrinking the vertex set.
-/
namespace EGContraction

open SimpleGraph Finset EGCyclePacking EGSpokes EGScale EGScale.Scale
open EGJobs EGLocalEdges EGShell EGPackGlue
open scoped Classical
universe u

/-- Turn a large dense host into a one-step contraction bound. -/
theorem contract {V : Type u} [Fintype V] (G : SimpleGraph V) {A coef : ℕ}
    (t : EGHost.Data G univ A) (hc : 2 * EGDenseAllowance.K A ≤ coef)
    (ih : EGDirect.Smaller.{u} coef (Fintype.card V)) :
    Bounded G (EGOverlap.allowance coef (Fintype.card V)) := by
  classical
  let n := (univ : Finset V).card
  let D' := D n t.L
  let C := t.B \ t.Z
  let S := links G C t.lowExt
  have scale : Scale n t.L := ⟨t.large, t.room⟩
  have hd : 0 < D' := scale.posTier (by decide)
  have hsmall : 128 * D' ≤ t.B.card := scale.smallD t.block_large
  have hz : t.Z.card ≤ D' := t.busy_le_D
  have hsum : C.card + t.Z.card = t.B.card := card_sdiff_add_card_eq_card t.Z_subset
  have hCsize : C.card ≤ t.B.card := by omega
  obtain ⟨hcount, hrow⟩ := link_bounds G t.B t.lowExt D' _ t.forward_bound
  have hcut (e : V × V) (he : e ∈ S) : e.1 ∈ C ∧ e.2 ∉ C ∧ G.Adj e.1 e.2 := by
    obtain ⟨ha, hy, he⟩ := mem_links.mp he
    exact ⟨ha, fun hb ↦ (mem_sdiff.mp (mem_sdiff.mp hy).1).2 (mem_sdiff.mp hb).1, he⟩
  obtain ⟨P,hk,hcap⟩ := EGWithin.exists_plan S C (fun e he ↦ (hcut e he).1) hd le_rfl hrow
  obtain ⟨U,hUC,hcost,oracle⟩ := t.router
  have ht : P.Q.rem ⊆ S := sdiff_subset
  let d := shell G t.B t.Z t.X U P.Q.rem ht
  let pw : EG8.Part G d d.matched P.Site (Fin P.k) P.k := {
    jobs := P.jobs
    pay p := by
      obtain ⟨H,hHG,hb,he⟩ := P.pay_schedule C hcut (p.mapLe (reserve_le G C U)) hUC
      refine ⟨of_matched d p.path hHG hb ?_⟩
      intro e
      apply (he e).trans
      apply or_congr_right
      apply exists_congr
      intro i
      change e ∈ ((p.path i).mapLe (reserve_le G C U)).edges ↔ e ∈ (p.path i).edges
      exact (Walk.edges_mapLe_eq_edges (reserve_le G C U) (p.path i)) ▸ Iff.rfl }
  obtain ⟨I, instI, kI, pi, hki, hli, hci, hii⟩ := EG8.inner_part G d hUC
  let r := Fintype.card (Option ↥(univ \ d.C))
  have hrc : r + C.card ≤ Fintype.card V + 1 := by
    have e := card_sdiff_add_card_eq_card (subset_univ d.C)
    change r + d.C.card ≤ Fintype.card V + 1
    simp only [r,Fintype.card_option,Fintype.card_coe] at *
    rw [card_univ] at e
    omega
  have hrs : r < Fintype.card V := by omega
  have hT : ∀ e ∈ d.T, G.Adj e.1 e.2 := fun e he ↦ (hcut e (ht he)).2.2
  have hun : ∀ a b x, (a,x) ∈ d.T → (b,x) ∈ d.T → a=b := fun _ _ _ ↦ P.Q.sparse
  have hrowT (v : V) : (d.T.filter (fun e ↦ e.1 = v)).card ≤ D' :=
    (card_le_card (filter_subset_filter _ ht)).trans (hrow v)
  obtain ⟨J, instJ, kQ, pq, hkq, hlq, hcq, hiq⟩ := EG8.proxy_part G d hUC D' coef hT hun hrowT hrs ih
  have hlw : Limits pw.jobs S.card (2*D') D' 0 := P.jobs_limits hrow hcap
  have hiw : pw.jobs.Inside (d.C : Set V) := P.jobs_inside fun e he ↦ (hcut e he).1
  have hlim := limits_triple hli hlw hlq hd
  have htot : 4*d.C.card + S.card + Fintype.card V ≤ 32*(n+S.card) := by
    have hcn : d.C.card ≤ n := d.C.card_le_univ
    change 4*d.C.card + S.card + n ≤ 32*(n+S.card)
    omega
  obtain ⟨p⟩ := t.schedule oracle _ (m:=S.card) hcount htot
    (show 8+4*D' ≤ 32*(D'+1) by omega) (show D' ≤ 32*(D'+1) by omega) hlim
    ((hci.sum P.jobs_compatible).sum hcq) ((hii.sum hiw).sum hiq)
  exact EG8.triplePay_allowance pi pw pq p t.X_subset hUC t.Z_subset hsmall hd hz t.X_bound
    hcost hrc (by change kI ≤ 4 * t.B.card; change kI ≤ 4*C.card at hki; omega)
    (by omega) hkq hc

/-- The extraction constants are fixed before the graph is supplied. -/
theorem dense_step : ∃ K N : ℕ, EGDirect.DenseStep.{u} K N := by
  classical
  obtain ⟨N, A, host⟩ := EGHost.exists_data.{u}
  refine ⟨EGDenseAllowance.K A, N, ?_⟩
  intro V _ G coef hcoef _ hn hd ih
  obtain ⟨t⟩ := host G univ hn hd
  exact contract G t hcoef ih

end EGContraction
