import Submission.CandidateHall
import Submission.CandidateOrient
import Submission.CandidateNumerics

/-! # Oriented internal parent candidate lists

All candidates are actual neighbors in the unpaid graph. The construction
does not spend edges or require any upper bound on the graph's degrees.
-/
namespace EG
noncomputable section
open Finset Hierarchy

/-- Under an absolute order threshold, each parent sender has `listSize L`
distinct internal neighbors available, `listCap L` bounds each incoming load,
and the same undirected candidate is never offered in opposite directions. -/
theorem parent_candidates {V : Type*} [Fintype V] [DecidableEq V]
    {E F : Edges V} {S : Finset V}
    (w : Cluster E S (logOrder S.card)) (hn : candidateThreshold ≤ S.card)
    (honF : On F (w.C ∪ w.Y))
    (hcutF : Cut F w.C (kappa (logOrder S.card)) ((w.s : ℝ) / 4)) :
    ∃ p : V → Finset V,
      (∀ x ∈ w.C, p x ⊆ nb F w.C x ∧ listSize (logOrder S.card) ≤ (p x).card) ∧
      (∀ u ∈ w.C, (w.C.filter fun x => u ∈ p x).card ≤ listCap (logOrder S.card)) ∧
      ∀ x ∈ w.C, ∀ y ∈ p x, x ∉ p y := by
  classical
  let L := logOrder S.card
  obtain ⟨horder, hslots, hrounds, hbudget⟩ := Candidate.bounds_at_threshold hn w.scale_lo
  have ho : 2 ≤ w.C.card := by exact_mod_cast (horder.trans w.parent_large : (2:ℝ) ≤ w.C.card)
  have hnsub (x : V) (_ : x ∈ w.C) : nb F w.C x ⊆ w.C := filter_subset ..
  obtain ⟨d, hd, hcap⟩ := Candidate.proposal_lists w.C (nb F w.C) ho hnsub hcutF hslots
    (2*listSize L) hrounds
  obtain ⟨p, hp, hdir⟩ := Candidate.orient_lists w.C d (listSize L) (fun x hx => (hd x hx).2.ge)
    (fun x hx => (hd x hx).1.trans (hnsub x hx)) (fun x hx y hy =>
      (honF x y (mem_filter.mp ((hd x hx).1 hy)).2).2.2)
  refine ⟨p, fun x hx => ⟨(hp x hx).1.trans (hd x hx).1, (hp x hx).2.ge⟩, ?_, hdir⟩
  intro u _
  calc (w.C.filter fun x => u ∈ p x).card ≤ (w.C.filter fun x => u ∈ d x).card :=
           card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
             (hp x (mem_filter.mp hx).1).1 (mem_filter.mp hx).2⟩
       _ ≤ _ := (hcap u).trans hbudget

end
end EG
