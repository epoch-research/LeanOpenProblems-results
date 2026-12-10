import Submission.EG184.Jobs
import Submission.EG184.Expand
import Submission.EG184.BulkSchedule

/-!
# Bulk payment for boundary jobs

`bulk_payment` pays for all main edges and exactly the used connector edges. Each
job closes to one simple cycle in the complete graph on `V`; only the connectors
are required to lie in `G`, and their union lies inside the light region `S \ D`.
-/

open SimpleGraph

namespace EG184

variable {V : Type*} [Fintype V]

open Classical in
/-- Join each job in its cyclic order by fresh short paths in the light region.
Across jobs only the connector edges must be disjoint; the main edges are counted
with their original multiplicities. -/
theorem bulk_payment {G : SimpleGraph V} {S D : Finset V} {R : ℕ} (js : List (Job V)) :
    let n := Fintype.card V
    let T := n / R^10
    let L := S \ D
    100 ≤ R → R^200 ≤ n → ExpOn G S ((n : ℝ)/(R : ℝ)^2) → D.card*R^70 ≤ 2*n →
    (∀ j ∈ js, j.Fits L) → (∀ j ∈ js, j.segs.length ≤ T) →
    jobSize js * R^80 ≤ 2*n^2 → (∀ v, (jobEnds js).count v ≤ 2*T) →
    ∃ U : SimpleGraph V, U ≤ G ∧ (∀ x y, U.Adj x y → x ∈ L ∧ y ∈ L) ∧
      U.maxDegree ≤ 4*T ∧ cost (jobEdges js + U.edgeFinset.val) ≤ js.length := by
  classical
  let n := Fintype.card V
  let T := n / R^10
  let L := S \ D
  let M := 4*R^2
  dsimp only
  intro hR hn hex hD hfit hlen hN hend
  have route : Bulk.CanRoute G L T M (jobSize js) := Bulk.canRoute_of_expansion hR hn hex hD hN
  have live (j) (hj : j ∈ js) : Bulk.Live j L T M := Bulk.live_of_fits (hfit j hj) (hlen j hj)
  let s := Bulk.Ledger.initial G L T M (jobSize js) (jobEnds js) hend
  obtain ⟨u,d,hu,hpaid⟩ := Bulk.schedule route js live s
  have empty : s.used.edgeFinset = ∅ := by
    ext z; simp [mem_edgeFinset, show s.used = ⊥ from rfl]
  have heq : u.used.edgeFinset.val = d := by simpa only [empty, Finset.empty_val, zero_add] using hu
  exact ⟨u.used, u.sub, u.inside, u.maxDeg, heq ▸ hpaid⟩

end EG184
