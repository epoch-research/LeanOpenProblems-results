import Submission.JourneyDefs
import Submission.JourneySeal184Accounts

/-! # Sealing a clean path with its return itinerary -/

namespace EG184.Routing

open JourneySeal

variable {V I : Type*} [Fintype I]

/-- A journey gives one ready job. For any solution to its requests, the core runs
and exterior links form a simple return path with exactly the budgeted edges. -/
theorem job_of_journey {C : I → Finset V} {F : Finset (Sym2 V)} {lab : V → Label}
    {cp : Colored V} {r : List (Halt I V)} (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hc : Clean F lab cp) (hj : Journey C lab cp r) :
    ∃ j : Job I V, Ready C lab j ∧ j.raw = wordEdges cp.2 + wordSum (linkWords r) ∧
      j.tips ≤ ends cp.2 + (linkWords r).bind ends := by
  classical
  refine ⟨makeJob cp r, ⟨?_, ?_⟩, rfl, tips_le hj⟩
  · intro i x y hxy
    obtain ⟨h, hh, rfl, rfl, rfl, hne⟩ := halt_of_request hj.distinct hxy
    exact ⟨(hj.in_core h hh).1, (hj.in_core h hh).2, (hj.nonroute h hh).1, (hj.nonroute h hh).2, hne⟩
  · intro w hw
    have hr (h : Halt I V) (hh : h ∈ r) : Local C lab cp.1 h.idx h.enter h.exit (coreRun w h) := by
      by_cases he : h.enter = h.exit
      · rw [coreRun, if_pos he]
        refine ⟨⟨List.nodup_singleton _, rfl, congrArg some he⟩, ?_, ?_⟩
        · intro z hz
          exact List.mem_singleton.mp hz ▸ (hj.in_core h hh).1
        · intro z hz ha
          exact (ha (List.mem_singleton.mp hz)).elim
      · rw [coreRun, if_neg he]
        apply hw h.idx h.enter h.exit
        change request r h.idx = _
        rw [request_at hj.distinct hh, ticket, if_neg he]
    have hb (h : Halt I V) (hh : h ∈ r) := (hr h hh).1
    obtain ⟨hstart, hend⟩ := walk_terminals hb
    obtain ⟨D, hD, hg, hcard⟩ := close_words hc.1 (walk_nodup hd hj hr)
      (hstart.trans hj.beginAt) (hend.trans hj.endAt) (by
        intro z hz hp
        rcases walk_color hr hj.colored z hz with h | h | h
        · exact Or.inl (h.trans hstart.symm)
        · exact Or.inr (h.trans hend.symm)
        · exact (hc.2.2 z hp h).elim)
    refine ⟨D, ?_, hg, hcard⟩
    change wordSum D = (wordEdges cp.2 + wordSum (linkWords r)) + _
    rw [hD, walk_edges hb, drawn_eq cp hj.distinct w]
    ac_rfl

end EG184.Routing
