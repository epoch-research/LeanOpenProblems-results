import Submission.WithinPay
import Submission.Jobs

/-! # Scheduling and paying the jobs of a two-spoke plan -/

namespace EGWithin.Plan

open EGJobs EGSpokes EGCyclePacking SimpleGraph

variable {V : Type*} {S : Finset (V × V)} (P : Plan S)

/-- Keep the plan's sites and batches as indices. The outside centers need no
mask: all connector vertices will lie inside the block. -/
noncomputable def jobs : Family V P.Site (Fin P.k) where
  src := P.src
  dst := P.dst
  batch := P.batch
  mask := fun _ ↦ ∅

/-- Each end separately has load at most `D`; summing both incidences gives `2 * D`. -/
theorem jobs_limits {D cap : ℕ} (hD : ∀ v, rowDegree S v ≤ D)
    (hcap : ∀ j, (P.group j).card ≤ cap) : Limits P.jobs S.card (2 * D) cap 0 := by
  classical
  refine ⟨P.card_site.le.trans P.Q.card_packets_le, ?_, ?_, fun _ ↦ by simp [jobs]⟩
  · intro v
    simp only [Family.load, Finset.sum_add_distrib, ← Finset.card_filter, two_mul]
    exact add_le_add ((P.src_load v).trans (hD v)) ((P.dst_load v).trans (hD v))
  · intro j
    refine le_trans (le_of_eq ?_) ((P.batch_load j).trans (hcap j))
    rw [Family.batchCard, Finset.card_filter]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    by_cases h : P.batch i = j <;> simp [jobs, h]

/-- The source is a row of this packet, the destination a row of the next one. -/
theorem jobs_inside {C : Set V} (hC : ∀ e ∈ S, e.1 ∈ C) : P.jobs.Inside C := by
  intro i
  exact ⟨hC _ (P.mem_edge_right i), hC _ (P.mem_edge_left (P.next i)),
    Finset.notMem_empty _, Finset.notMem_empty _⟩

theorem jobs_compatible : P.jobs.Compatible := by
  classical
  intro i j hn hb
  simpa only [jobs, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, not_or, and_assoc] using
    P.disjoint_endpoints (i := i) (j := j) hb hn

variable {G : SimpleGraph V} {U : Set V}

/-- A scheduled connector stays in the block, including both terminals. -/
theorem schedule_support {C : Set V} (p : Schedule G P.jobs U) (hin : P.jobs.Inside C)
    (hU : U ⊆ C) (i : P.Site) (x : V) (hx : x ∈ (p.path i).support) : x ∈ C := by
  rcases p.uses i x hx with rfl | rfl | h
  · exact (hin i).1
  · exact (hin i).2.1
  · exact hU h

open scoped Classical in
/-- Pay exactly the paired spokes and the scheduled connector edges, with at
most one cycle per batch. Unpaired spokes are not included. -/
theorem pay_schedule [Fintype V] (C : Finset V)
    (hlinks : ∀ z ∈ S, z.1 ∈ C ∧ z.2 ∉ C ∧ G.Adj z.1 z.2)
    (p : Schedule G P.jobs U) (hU : U ⊆ (C : Set V)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ Bounded H P.k ∧ ∀ e, e ∈ H.edgeSet ↔
      (∃ z ∈ S \ P.Q.rem, e = s(z.1,z.2)) ∨ ∃ i : P.Site, e ∈ (p.path i).edges := by
  have hin : P.jobs.Inside (C : Set V) := P.jobs_inside (fun z hz ↦ (hlinks z hz).1)
  exact P.realize C hlinks p.path p.isPath (fun _ _ hb hn ↦ p.disjSameBatch hn hb)
    p.disjEdges (P.schedule_support p hin hU)

end EGWithin.Plan
