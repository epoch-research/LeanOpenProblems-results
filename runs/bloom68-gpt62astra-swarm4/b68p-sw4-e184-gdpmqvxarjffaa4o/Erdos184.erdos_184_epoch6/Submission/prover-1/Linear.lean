import Submission.Prep
import Submission.SemiPrepared
import Submission.BipPack
import Submission.ClosePorts
import Submission.RouterCompat
import Submission.Scale
import Submission.Outer

/-!
# A linear cycle-and-edge packing

Use the semidense routing construction to cover all edges incident to at least half the
marked vertices. The weighted Pósa reduction then charges each step either to deleted
vertices or to a bounded per-vertex degree potential.
-/

namespace EG184

open SimpleGraph

universe u

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1100 in
open scoped Classical in
private theorem semidense : ∃ n₀ : ℕ, SemiLocal.{u} 22 n₀ := by
  obtain ⟨n₀, hs⟩ := exists_scale (2^1000)
  refine ⟨n₀, ?_⟩
  intro V hV hdec G A hn hsize hdeg
  obtain ⟨r, hr, hlo, hhi⟩ := hs (Fintype.card V) hn
  obtain ⟨P⟩ := Erdos184.Semi.prepared_exists G A r hr hlo hhi hsize hdeg
  have hr' : 10000 ≤ r := (by decide : 10000 ≤ 2^14).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 14 ≤ 1000)).trans hr)
  obtain ⟨D,L,h,hD,hL,hflat,hcap,hload⟩ := preprocess (bip_pack G) P hr' hlo hhi
  obtain ⟨N,hN,hinc,hlen⟩ := close_port_batches G P.B D (portOracle_of_router P.router) (bip_pack G)
    (by omega) h.pack h.disjointBatch h.cycleLabel hflat hcap (fun v _ => hload v) L h.paid h.separate h.total
  exact ⟨P.B, P.hB, P.big, N, hN, hinc, by omega⟩

open scoped Classical in
/-- Pack all edges of an arbitrary finite graph with a uniform linear bound on the pieces. -/
theorem linear_pack : ∃ K : ℝ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ∃ L : List (Piece G), IsPack L ∧ covered L = G.edgeFinset ∧
      (L.length : ℝ) ≤ K * Fintype.card V := by
  obtain ⟨n₀, h⟩ := semidense.{u}
  exact localReduction 22 n₀ h

end EG184
