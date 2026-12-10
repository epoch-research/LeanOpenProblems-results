import Submission.HubPruneIterate

/-! Many light paths from the heavy-sparsity interface. This module does not
import the proof of heavy sparsity or the reservoir construction. -/

namespace Hub

/-- If `X/B` is the greedy lower bound, scale the heavy-sparsity budget
before pruning so that at least `X/(2*B)` paths survive. No division is used. -/
private theorem retain_half (B T X a f : ℕ) (lo : X ≤ B*a)
    (hi : (2*(T+1)*B)*a ≤ (2*(T+1)*B)*f + T*X) : X ≤ (2*B)*f := by
  have scaled : (2*(T+1))*X ≤ (2*(T+1)*B)*a := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*(T+1)) lo
  have h : (T+1)*X ≤ (T+1)*((2*B)*f) := by nlinarith only [scaled.trans hi]
  exact Nat.le_of_mul_le_mul_left h (by omega)

/-- The many-light-path conclusion, conditional only on `heavy_sparse D m`.
Here `m` counts inserted vertices; the paths being counted have `m+3` edges. -/
theorem many_light_of_heavy_sparse {I E : Type} [Fintype I] [Fintype E] (D : Diagram I E)
    (m K : ℕ) (heavy : HeavySparseFor D m) :
    ∃ L d₀ c : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      d₀ ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → G.IsBipartite →
      ¬ Nonempty (Placement G D m) → ∃ F : Family V, Valid F G ∧ Hered F ∧ Bounded F (m+2) L ∧
        Fintype.card V * d^(m+3) ≤ c*(F (m+3)).card := by
  let t := m+3
  let A := max K 1
  let B := 2^t
  let T := m*(t+1)*A^t
  let C := 2*(T+1)*B
  obtain ⟨L,Δ₀,rounds⟩ := Prune.prune_through D m C t heavy (by dsimp [t]; omega) m le_rfl
  refine ⟨L,max Δ₀ (2*t),2*B,?_⟩
  intro V _ G _ d hd hdeg hbip hno
  have ht : 2*t ≤ d := (le_max_right ..).trans hd
  have hdA : d ≤ A*d := by simpa [A] using Nat.mul_le_mul_right d (le_max_right K 1)
  have hΔ : Δ₀ ≤ A*d := ((le_max_left ..).trans hd).trans hdA
  have hg (v : V) : G.degree v ≤ A*d := (hdeg v).2.trans (Nat.mul_le_mul_right d (le_max_left K 1))
  obtain ⟨F,hv,hh,hb,hcount⟩ := rounds G (A*d) hΔ hg hbip hno
  refine ⟨F,hv,hh,hb,?_⟩
  have initial : Fintype.card V * d^t ≤ B*(simplePaths G t).card := calc
    _ ≤ Fintype.card V * (2*(d-t))^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = B*(Fintype.card V*(d-t)^t) := by dsimp [B]; rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left B (card_simplePaths_ge G (fun v => (hdeg v).1) t)
  have loss : m*((t+1)*(Fintype.card V*(A*d)^t)) = T*(Fintype.card V*d^t) := by
    dsimp [T]; rw [mul_pow]; ring
  rw [loss] at hcount
  exact retain_half B T _ _ _ initial hcount

end Hub
