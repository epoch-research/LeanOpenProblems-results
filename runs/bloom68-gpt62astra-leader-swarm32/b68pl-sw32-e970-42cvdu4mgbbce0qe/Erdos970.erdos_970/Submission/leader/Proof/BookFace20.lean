import FormalConjecturesUtil
import Submission.Proof.PeriodGate2

/-! Exact finite handoff after host incidence extraction on natural rough vertices. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.HostArm20
open Finset

structure Feed (δ : ℝ) (w N Q U : ℕ) (C r : ℕ→ℤ) (h : ℚ)
    (D E : Finset ℕ) (S : Finset (ℕ×ℕ)) : Prop where
  dlive : D.Nonempty
  elive : E.Nonempty
  dsub : D ⊆ Icc 1 (2*N)
  card : (N:ℝ)*(∏p∈w.primesLE, (1-(p:ℝ)⁻¹))/2 ≤ D.card
  rough : ∀d∈D,∀p∈w.primesLE, ¬p∣d
  compat : ∀d∈D,∀p, p.Prime → p∣d → (p:ℤ)∣C d-r p
  sub : S ⊆ D ×ˢ E
  dense : δ * D.card * E.card ≤ S.card
  hosted : ∀x∈S, ∃(a:ℤ)(u q:ℕ), 0<u ∧ u≤U ∧ h=Rat.divInt a u ∧ 0<q ∧ q≤Q ∧ q∣x.1 ∧
    ((x.1/q:ℕ):ℤ) ∣ u*C x.1-a

end Erdos970.HostArm20
