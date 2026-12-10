import Submission.ResidualBallsFE21
import Submission.QuotStage28

/-! # Conditional near-Moore quotient from residual and fine cap estimates -/

namespace Erdos713.ConditionalQuot21
open Finset Filter

open Classical in
abbrev DegBound {n : ℕ} (K : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v, (G.degree v : ℝ) ≤ K * Real.sqrt n

abbrev A {m : ℕ} (hm3 : 3 ≤ m) (K : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  (WPeak.F m hm3).Free G ∧ DegBound K G

/-- The single tolerance used by the distinct-wedge to raw-ball conversion. -/
abbrev ResidualOne {m : ℕ} (hm3 : 3 ≤ m) (K : ℝ) : Prop :=
  ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (WPeak.F m hm3).Free G → DegBound K G →
    ∃ T : Fin n → Finset (Fin n), (∀ a, a ∈ T a) ∧ (∀ a z, z ∈ T a → a ∈ T z) ∧
      (∀ a, #(T a) ≤ b) ∧ (#(BundleCap.residualWedges G T 4) : ℝ) ≤ 1 * (n : ℝ)^2

abbrev FineCap {m : ℕ} (hm3 : 3 ≤ m) (K : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (WPeak.F m hm3).Free G → DegBound K G → (QuotTail.tailMass G.Adj (4*m+4) : ℝ) ≤ ρ*(n : ℝ)^2

open Classical in
/-- No residual or cap estimate is asserted here. The host threshold may depend on `N₀`. -/
theorem eventual_quotient {ξ η K : ℝ} (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1/1000) (hη : 4000*ξ ≤ η)
    {m : ℕ} (hm : 25 ≤ m) {hm3 : 3 ≤ m} (ht : 50 ≤ CapBallsFE.densityTol ξ * ((4*m : ℕ) : ℝ))
    (N₀ : ℕ) (res : ResidualOne hm3 K) (cap : FineCap hm3 K) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), A hm3 K n G →
      (1-CapBallsFE.densityTol ξ)*n*Real.sqrt (((4*m : ℕ) : ℝ)*n) ≤ 2*(#G.edgeFinset : ℝ) →
      ∃ (C : Finset (Fin n)) (Q : C → C → Prop), N₀ ≤ C.card ∧ 0 < C.card ∧
        (9/10:ℝ)*n ≤ (4*m:ℕ)*(C.card:ℝ) ∧ ((4*m:ℕ):ℝ)*C.card ≤ (11/10:ℝ)*n ∧
        (1-η)*C.card*Real.sqrt C.card ≤ QuotTail.edgeMass Q univ univ ∧
        (QuotTail.tailMass Q 1 : ℝ) ≤ η*C.card^2 ∧ (QuotTail.tailMass (Function.swap Q) 1 : ℝ) ≤ η*C.card^2 ∧
        ¬ClanLift.Hosted (@WPattern.Inc m) Q := by
  obtain ⟨b, hr⟩ := res
  have balls := ResidualBridge.eventual_ballData (K := K) (WPeak.F m hm3) (PortGraph.bipartite _ _)
    (A hm3 K) hξ hξ₁ (4*m) (4*m+4) 4 ht (by omega) (by omega) (by decide)
    (Eventually.of_forall fun _ _ h ↦ h.1) (Eventually.of_forall fun _ _ h ↦ h.2)
    ⟨b, hr.mono fun _ hn G h ↦ by simpa only [one_mul] using hn G h.1 h.2⟩
    (fun ρ hρ ↦ (cap ρ hρ).mono fun _ hn G h ↦ hn G h.1 h.2)
  filter_upwards [balls, QuotStage28.eventual_quotient hξ hξ₁ hη m hm (hm3 := hm3) (4*m+4) N₀ (by omega),
    cap η (by linarith)] with n hb hq hc G hA hflags
  exact hq G hA.1 hflags (hb G hA hflags) (hc G hA.1 hA.2)

end Erdos713.ConditionalQuot21
