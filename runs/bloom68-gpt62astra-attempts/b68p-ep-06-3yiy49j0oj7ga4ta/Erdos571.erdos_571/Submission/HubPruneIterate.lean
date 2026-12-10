import Submission.HubPruneSimple
import Submission.HubPruneWindows

/-! Sequential choice of the heavy thresholds and pruning at lengths `2,...,m+1`.
All thresholds are chosen before the host graph is quantified. -/

namespace Hub
variable {I E : Type}

/-- Exactly the `heavy_sparse` interface specialized to a diagram and a
subdivision parameter. In particular this is a hypothesis, not an axiom. -/
abbrev HeavySparseFor (D : Diagram I E) (m : ℕ) : Prop :=
  ∀ (j L C : ℕ), 2 ≤ j → j ≤ m+1 →
    ∃ M Δ₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      Δ₀ ≤ Δ → (∀ v, G.degree v ≤ Δ) → G.IsBipartite → ¬ Nonempty (Placement G D m) →
      ∀ F : Family V, Valid F G → Hered F → Bounded F j L →
        C * (bad F j M).card ≤ Fintype.card V * Δ^j

namespace Prune

/-- After `s` rounds all positive lengths up to `s+1` are bounded. Each round
charges at most `(n+1)*|V|*Δ^n` in units of `C` times the deleted path count. -/
theorem prune_through (D : Diagram I E) (m C n : ℕ) (heavy : HeavySparseFor D m)
    (hn : m+1 ≤ n) (s : ℕ) (hs : s ≤ m) :
    ∃ L Δ₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      Δ₀ ≤ Δ → (∀ v, G.degree v ≤ Δ) → G.IsBipartite → ¬ Nonempty (Placement G D m) →
      ∃ F : Family V, Valid F G ∧ Hered F ∧ Bounded F (s+2) L ∧
        C*(simplePaths G n).card ≤ C*(F n).card + s*((n+1)*(Fintype.card V * Δ^n)) := by
  induction s with
  | zero =>
    refine ⟨1,0,?_⟩
    intro V _ G _ Δ _ _ _ _
    exact ⟨simplePaths G, valid_simplePaths G, hered_simplePaths G, bounded_two _, by simp⟩
  | succ s ih =>
    obtain ⟨L,Δ₁,prev⟩ := ih (by omega)
    obtain ⟨M,Δ₂,sparse⟩ := heavy (s+2) L C (by omega) (by omega)
    refine ⟨max L M,max Δ₁ Δ₂,?_⟩
    intro V _ G _ Δ hΔ hdeg hbip hno
    obtain ⟨F,hv,hh,hb,hcard⟩ := prev G Δ ((le_max_left ..).trans hΔ) hdeg hbip hno
    let B := bad F (s+2) M
    have hB := sparse G Δ ((le_max_right ..).trans hΔ) hdeg hbip hno F hv hh hb
    have charge := charge_avoidWindows G hdeg hv (n := n) (by omega : s+2 ≤ n) B hB
    refine ⟨avoidWindows F B, valid_avoidWindows hv B, hered_avoidWindows hh B,
      bounded_avoid_bad hb M,?_⟩
    rw [Nat.succ_mul]
    omega

end Prune
end Hub
