import Submission.ScaleSpec
import Submission.BlockExist
import Submission.RobustMinority
import Submission.MinorityJobs
import Submission.RouteAlloc
import Submission.RouteSchedule
import Submission.RouteAssembly
import Submission.RoutePack

/-! # The local retirement step

Inside the selected minority the bounded-load path partition gives disjoint jobs. Each job
traces a path of blocks; outside the minority, stocked interfaces and the protected reservoirs
close that path into one simple cycle. Unused edges of the surrounding graph are not charged.
-/
namespace Erdos184.Retirement
open SimpleGraph Finset
universe u

/-- Cover the edges induced by a substantial fraction of the eligible vertices using at most
linearly many disjoint cycles and leftover single edges, at the common integer scale. -/
theorem minority_at_scale : MinorityAtScale.{u} := by
  classical
  intro V _ _ G L S hL hlo hhi hmin hS
  obtain ⟨b⟩ := Blocks.exists_robustData G L (by omega) hhi hmin
  obtain ⟨label, A, hAS, hsize, hlabel, hInD, hAR, ⟨port⟩⟩ :=
    Retire.select_robust G S b hL hlo hhi hS
  obtain ⟨F, hFH, hF, k, hk, pieces, hpart, hpA, hload⟩ := Retire.minority_jobs G A
  let x (j : Fin k) := (pieces j).1
  let y (j : Fin k) := (pieces j).2.1
  let p (j : Fin k) : G.Walk (x j) (y j) := (pieces j).2.2.val
  have hpair : Pairwise fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet :=
    fun _ _ h ↦ hpart.2.1 (Set.mem_univ _) (Set.mem_univ _) h
  have hJ : Fintype.card (Fin k) ≤ 4 * Fintype.card V := by rw [Fintype.card_fin]; omega
  obtain ⟨d, hi, hm⟩ := RouteAlloc.exists_routes port hInD hlabel hJ p hpA hpair
  have hx (j) : x j ∈ A := hpA j _ (p j).start_mem_support
  have hy (j) : y j ∈ A := hpA j _ (p j).end_mem_support
  have hI : Fintype.card b.parts ≤ L^4 := by simpa using b.count
  have heload (v) : RouteSchedule.endpointLoad univ x y v ≤ 10 := by
    rw [RouteSchedule.endpointLoad_eq, ← PathLoads.startLoad_eq_card_filter pieces v,
      ← PathLoads.endLoad_eq_card_filter pieces v]
    exact (hload v).2.2.trans (by decide)
  obtain ⟨c, hc, hd⟩ := RouteSchedule.exists_connectors d port hi hm hx hy hAR
    (fun i ↦ b.router i.val i.prop) (by omega) hhi hI hJ heload
  have hD (i j : b.parts) (hij : i ≠ j) : Disjoint i.val j.val :=
    b.disj i.property j.property (fun h ↦ hij (Subtype.ext h))
  have has (j : Fin k) : ∃ q : G.Walk (x j) (x j), q.IsCycle ∧
      q.edgeSet = RoutePack.jobEdges p d c j :=
    (d j).assembleCycle (p j) (pieces j).2.2.property (hpart.1 j) (hpA j) hAR hD
      (fun i ↦ c ⟨j,i⟩) (fun i ↦ (hc ⟨j,i⟩).isPath)
      (fun i ↦ (hc ⟨j,i⟩).length_of_ne) (fun i ↦ (hc ⟨j,i⟩).interior)
  choose q hq he using has
  have data : RoutePack.Inputs p d c :=
    ⟨hAR, hpA, hpair, hi, fun a ↦ (hc a).isPath, fun a ↦ (hc a).length_of_ne,
      fun a v hv hu hw ↦ ((hc a).interior v hv hu hw).2, hd⟩
  obtain ⟨H, hHG, hAH, hcost⟩ := data.exists_cover_of_partition F hFH hpart.2.2 hq he
  refine ⟨A, H, hAS, hsize, hHG, hAH, ?_⟩
  rw [Fintype.card_fin] at hcost
  omega

end Erdos184.Retirement
