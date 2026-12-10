import Submission.ScaleSpec
import Submission.BlockExist
import Submission.RobustMinority
import Submission.MinorityJobs
import Submission.RouteAlloc
import Submission.RouteSchedule
import Submission.RouteAssembly
import Submission.RoutePack

/-! Covering the induced graph on a positive-fraction minority in the local core. -/
namespace Erdos184.Retirement

open SimpleGraph Finset
open scoped Classical
universe u

/-- Use one routed cycle for each nonempty path furnished by the bounded-load partition.
All unused induced edges are charged once as singleton edges. -/
theorem minority_at_scale : MinorityAtScale.{u} := by
  intro V _ _ G L S hL hlo hhi hdeg hS
  classical
  obtain ⟨b⟩ := Blocks.exists_robustData G L (by omega) hhi hdeg
  obtain ⟨label,A,hAS,h64,hl,hA,hAR,⟨ports⟩⟩ := Retire.select_robust G S b hL hlo hhi hS
  obtain ⟨F,hFG,hF,k,hk,p,hp,hs,hloc⟩ := Retire.minority_jobs G A
  let x (j : Fin k) := (p j).1
  let y (j : Fin k) := (p j).2.1
  let w (j : Fin k) : G.Walk (x j) (y j) := (p j).2.2.val
  have hdis : Pairwise fun i j ↦ Disjoint (w i).edgeSet (w j).edgeSet :=
    fun i j hij ↦ hp.2.1 (Set.mem_univ i) (Set.mem_univ j) hij
  have hJ : Fintype.card (Fin k) ≤ 4 * Fintype.card V := by rw [Fintype.card_fin]; omega
  have hI : Fintype.card (↑b.parts) ≤ L^4 := by simpa using b.count
  obtain ⟨d,hinj,hm⟩ := RouteAlloc.exists_routes ports hA hl hJ w hs hdis
  have hxy (v : V) : RouteSchedule.endpointLoad univ x y v ≤ 10 := by
    rw [RouteSchedule.endpointLoad_eq]
    change (univ.filter (fun i ↦ (p i).1 = v)).card + (univ.filter (fun i ↦ (p i).2.1 = v)).card ≤ 10
    rw [← PathLoads.startLoad_eq_card_filter, ← PathLoads.endLoad_eq_card_filter]
    exact (hloc v).2.2.trans (by decide)
  obtain ⟨c,hc,hd⟩ := RouteSchedule.exists_connectors d ports hinj hm
    (fun j ↦ hs j _ (w j).start_mem_support) (fun j ↦ hs j _ (w j).end_mem_support)
    hAR (fun i ↦ b.router i.val i.property) (by omega) hhi hI hJ hxy
  have hDD (i j : b.parts) (hne : i ≠ j) : Disjoint i.val j.val :=
    b.disj i.property j.property (fun h ↦ hne (Subtype.ext h))
  choose q hq he using fun j ↦ (d j).assembleCycle (w j) (p j).2.2.property (hp.1 j) (hs j)
    hAR hDD (fun i ↦ c ⟨j,i⟩) (fun i ↦ (hc ⟨j,i⟩).isPath) (fun i ↦ (hc ⟨j,i⟩).length_of_ne)
    (fun i ↦ (hc ⟨j,i⟩).interior)
  have data : RoutePack.Inputs w d c := ⟨hAR,hs,hdis,hinj,fun a ↦ (hc a).isPath,
    fun a ↦ (hc a).length_of_ne, fun a v hv hx hy ↦ ((hc a).interior v hv hx hy).2,hd⟩
  obtain ⟨H,hHG,hAH,hbound⟩ := data.exists_cover_of_partition F hFG hp.2.2 hq he
  refine ⟨A,H,hAS,h64,hHG,hAH,?_⟩
  rw [Fintype.card_fin] at hbound
  omega

end Erdos184.Retirement
