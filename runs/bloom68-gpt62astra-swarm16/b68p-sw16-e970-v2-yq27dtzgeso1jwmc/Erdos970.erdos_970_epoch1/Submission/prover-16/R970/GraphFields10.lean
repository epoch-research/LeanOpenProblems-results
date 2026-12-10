import Mathlib

/-! # Data projected directly from one original rough dyad and its complete prime-terminal axis -/
namespace Erdos970.GraphFields10
open Finset Real

structure Fields (s H : ℕ) (Q R : ℝ) (m : ℕ) (ps : Finset ℕ) (gs : Finset (List ℕ)) : Prop where
  terms : ∀ P, P ∈ ps ↔ P.Prime ∧ 11*R/10 ≤ (P:ℝ) ∧ (P:ℝ) ≤ 9*R/5
  each : ∀ P ∈ ps, ∀ u ∈ gs, let d := m*P*u.prod
    u.length ≤ s+1 ∧ (∀ q ∈ u, log (q : ℝ) ≤ (log H)^(0.08:ℝ)) ∧
    (H:ℝ)/(2*Q) ≤ d ∧ (d:ℝ) ≤ H/Q ∧ Squarefree d ∧ ∀ p, p.Prime → p ∣ d → Q^(0.8:ℝ) < (p:ℝ)

end Erdos970.GraphFields10
