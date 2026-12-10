import Submission.RoutingHierarchy
import Submission.RoutingCount
import Submission.LightRoute

namespace Erdos571
open scoped Classical
/-- Dense almost-regular graphs route either a large biclique, or a dense graph
in two first neighborhoods. -/
theorem routing (k s K : ℕ) (hK : 0 < K) :
    ∃ C d₀ : ℕ, 0 < C ∧ ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), d₀ ≤ d → BetweenDegrees G d (K*d) → ∃ R : Router G k,
        FullRouter R s ∨ (R.X.card + R.Y.card ≤ 2*K*d ∧ d^(k+3) ≤ C * Fintype.card V * R.links.card) := by
  let n := k+3
  -- Pay for all length–position pairs, the degree ratio, and the required good fraction.
  let budget := (n+1)^2 * K^n * 2^(n+1)
  let A := 2*budget
  have hA : 0 < A := by dsimp [A, budget]; positivity
  obtain ⟨L, d₁, hL, heavyOrFew⟩ := Routing.hierarchy k s K A hK hA k le_rfl
  obtain ⟨C, hC, light⟩ := light_router k K L hK hL
  refine ⟨C, max d₁ (2*n), hC, ?_⟩
  intro V _ _ G dec d hd hG
  -- The degree estimates in PathCounts use the classical adjacency decision.
  have e : dec = (fun u v => Classical.propDecidable (G.Adj u v)) := Subsingleton.elim ..
  subst dec
  rcases heavyOrFew G d ((le_max_left ..).trans hd) hG with ⟨R, hR⟩ | ⟨S, hb, hfew⟩
  · exact ⟨R, Or.inl hR⟩
  · have hd' : 2*n ≤ d := (le_max_right ..).trans hd
    have good := Routing.many_good hG hK hd' (show budget ≤ A by dsimp [A]; omega) hfew
    obtain ⟨R, hR⟩ := light G d (by dsimp [n] at hd'; omega) hG S hb (by
      -- Same filtered paths, possibly with different decidability instances.
      convert good using 1
      congr)
    exact ⟨R, Or.inr hR⟩
end Erdos571
