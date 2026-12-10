import Submission.EG.RouteDefs
import Submission.EG.Split
import Submission.EG.Pieces
import Submission.EG.TrackCycleGlue
import Submission.EG.TrackCycleTours

/-! # From balanced nice tracks to a linear number of simple cycles -/

namespace EG184
open SimpleGraph
open scoped Classical
universe u

/-- Four increasing colors on each track give reverse width at most sixteen.
Splitting at repeated vertices therefore needs at most 31 cycles per input track. -/
theorem track_cycle_bound {V : Type u} [Fintype V] (G : SimpleGraph V) (x : V → ℕ)
    (F : Multiset (Track V)) (nice : ∀ t ∈ F, t.Nice x)
    (cov : (arcsOf F).map (fun e => s(e.1,e.2)) = G.edgeFinset.val)
    (bal : ∀ v, startN F v = endN F v) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      IsDecomposition G D ∧ D.card ≤ 31 * F.card := by
  classical
  obtain ⟨T,L,hn,ha,hswitch⟩ := TrackCycle.initial G x F nice cov bal
  have cost := (TrackCycle.total_le_switches x T.tail L T.next).trans (Nat.mul_le_mul_left _ hswitch)
  obtain ⟨q,hq,hs,hnum⟩ := TrackCycle.simple_of_tracks x T.tail T.head L T.next T.continuous hn ha
  let T' : Tours G := { T with next := q, continuous := hq }
  obtain ⟨D,good,dec,hD⟩ := simple_pieces T' hs
  change D.card ≤ (orbitFamily q).card at hD
  exact ⟨D,good,dec,by omega⟩

/-- A balanced edge partition into nice tracks admits a cycle partition of uniformly
bounded cardinality times the number of tracks, including singleton placeholders. -/
theorem track_cycle : ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (x : V → ℕ)
    (F : Multiset (Track V)), (∀ t ∈ F, t.Nice x) →
    (arcsOf F).map (fun e => s(e.1,e.2)) = G.edgeFinset.val →
    (∀ v, startN F v = endN F v) →
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      IsDecomposition G D ∧ D.card ≤ C * F.card :=
  ⟨31, fun G x F => track_cycle_bound G x F⟩

end EG184
