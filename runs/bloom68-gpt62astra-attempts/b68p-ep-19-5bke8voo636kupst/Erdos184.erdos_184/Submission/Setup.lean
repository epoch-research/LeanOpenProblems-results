import Submission.Routing
import Submission.Packets
import Submission.Cost

/-! # Edge cuts, parity portals, and routing budgets -/

namespace EG
open Finset

/-- Original edges with one end in `O` and the other in `L`. -/
def boundary (E : Edges) (O L : Vert) : Edges :=
  (((O ×ˢ L).image (fun p => s(p.1, p.2))) ∩ E)

def starEdges (B : Vert) (f : ℕ → ℕ) : Edges := B.image (fun b => s(b, f b))

noncomputable def singlesAt (E : Edges) (L : Vert) (b : ℕ) : Vert :=
  (Packets.pair_neighbors E L b).single

noncomputable def oddCenters (E : Edges) (O L : Vert) : Vert := by
  classical exact O.filter fun b => (singlesAt E L b).Nonempty

noncomputable def oddLabel (E : Edges) (L : Vert) (b : ℕ) : ℕ := by
  classical exact if h : (singlesAt E L b).Nonempty then (singlesAt E L b).min' h else 0

/-- Replace the low vertices by a portal `z`, retaining just the odd incidences. -/
noncomputable def collapse (E : Edges) (O L : Vert) (z : ℕ) : Edges :=
  inside E O ∪ starEdges (oddCenters E O L) (fun _ => z)

/-- Parameters sufficient for one pass of routing in `A` with forbidden set `H`.
The initial cut density in a three-pass procedure will be at least `2*a`. -/
structure ClusterBudget (A H : Vert) (a : ℝ) (D B : ℕ) : Prop where
  apos : 0 < a
  power : 2000 ≤ a * A.card
  posB : 0 < B
  degB : D ≤ B
  degS : D ≤ A.card
  rw_bound : (D : ℝ) + H.card + 2 * B + B * (routingLength a : ℝ) ≤ a * A.card / 16
  total_bound : ((A.card : ℝ) * D) * routingLength a ≤ (a * A.card) ^ 2 / 100000

/-- A sparse upper bound inherited by restrictions to smaller supports. -/
def Sparsity (S : Vert) (R : Edges) : Prop :=
  ∀ A ⊆ S, ((inside R A).card : ℝ) ≤ 6000 * (A.card : ℝ) ^ (1.9995 : ℝ)

end EG
