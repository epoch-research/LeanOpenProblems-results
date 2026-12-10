import Submission.HostSchedule
import Submission.TriplePay
import Submission.WithinJobs

/-! # Paying the matched spokes of a shell -/

namespace EG15

open Finset EGJobs EGPackGlue EGShell EGLocalEdges EGScale.Scale

universe u

open scoped Classical in
/-- The two-spoke plan pays for the matched links and exactly the reserve edges
used by its schedule, with the plan's original site and batch indices. -/
theorem matched_part {V : Type u} [Fintype V] {G : SimpleGraph V} {A : ℕ}
    (t : EGHost.Data G Finset.univ A) {U : Finset V} (hU : U ⊆ t.B \ t.Z)
    (w : EGWithin.Plan (links G (t.B \ t.Z) t.lowExt))
    (hrow : ∀ v, EGSpokes.rowDegree (links G (t.B \ t.Z) t.lowExt) v ≤ D (Fintype.card V) t.L)
    (hcap : ∀ j, (w.group j).card ≤ D (Fintype.card V) t.L) :
    let d := shell G t.B t.Z t.X U w.Q.rem Finset.sdiff_subset
    ∃ pw : EG8.Part G d d.matched w.Site (Fin w.k) w.k,
      Limits pw.jobs (links G (t.B \ t.Z) t.lowExt).card (2 * D (Fintype.card V) t.L)
          (D (Fintype.card V) t.L) 0 ∧ pw.jobs.Compatible ∧ pw.jobs.Inside (d.C : Set V) := by
  intro d
  have hcut (z : V × V) (hz : z ∈ links G (t.B \ t.Z) t.lowExt) :
      z.1 ∈ d.C ∧ z.2 ∉ d.C ∧ G.Adj z.1 z.2 := by
    obtain ⟨hin, hout⟩ := d.sides (a := z.1) (b := z.2) hz
    exact ⟨hin, hout, (mem_links.mp hz).2.2⟩
  let pw : EG8.Part G d d.matched w.Site (Fin w.k) w.k := {
    jobs := w.jobs
    pay p := by
      obtain ⟨H, hHG, hb, he⟩ :=
        w.pay_schedule d.C hcut (p.mapLe (reserve_le G d.C d.U)) hU
      refine ⟨of_matched d p.path hHG hb ?_⟩
      simp only [Schedule.mapLe, SimpleGraph.Walk.edges_mapLe_eq_edges] at he
      exact he }
  exact ⟨pw, w.jobs_limits hrow hcap, w.jobs_compatible, w.jobs_inside fun z hz ↦ (hcut z hz).1⟩

end EG15
