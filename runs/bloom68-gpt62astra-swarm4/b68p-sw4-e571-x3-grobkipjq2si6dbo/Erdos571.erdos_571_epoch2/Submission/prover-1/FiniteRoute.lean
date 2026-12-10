import Submission.RLThreshold
import Submission.RLRich

/-! # Finite short-pole routing from the extremal mass bound -/

namespace Erdos571.PathCount

open Finset SimpleGraph

/-- The finite input to `ShortPoleScale.regular_of_nat_mass`: the constants
are chosen before the host graph, for every positive route length. -/
theorem finiteRoute {U : Type*} [Fintype U] (H : SimpleGraph U) (side : U → Bool)
    (hpre : H.Preconnected) (hs : ∀ ⦃u v⦄, H.Adj u v → side u ≠ side v) (L : ℕ) (hL : 0 < L) :
    ∀ K : ℕ, 1 ≤ K → ∃ A d₀ : ℕ,
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
        0 < Fintype.card V → d₀ ≤ d → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K * d) →
        (∀ m ≤ 2 * K * d, Fintype.card V ^ 2 * A * extremalNumber m H < Fintype.card V * d ^ (L + 2)) →
        Nonempty (RLRoute H side L G) := by
  classical
  refine route_of_budget_mass H side hpre (fun _ _ h => hs h) L hL ?_
  intro j K T P hj hjL hK
  obtain ⟨B, hPB, d₀, hr⟩ := rich_route H side (fun _ _ h => hs h) L j K T
    (pathCap P (j - 1)) P hj hjL hK
  refine ⟨B, hPB, d₀, ?_⟩
  intro V _ _ G _ d hd hD hno
  let F := univ.filter (fun p : Trace G j =>
    Rich G B j (first p) (last p) ∧ Clean P (seg p 1 (j - 1) (by omega)))
  change T * F.card ≤ Fintype.card V * d ^ j
  apply le_of_not_gt
  intro hmass
  apply hno
  exact hr G hd le_rfl hD F (Clean P)
    (RLReservoir.cap_of_ends (Clean P) (clean_ends_card_le (G := G) (j - 1) P)) hmass.le
    (fun _ hp => (mem_filter.mp hp).2.1) (fun _ hp => (mem_filter.mp hp).2.2)

end Erdos571.PathCount
