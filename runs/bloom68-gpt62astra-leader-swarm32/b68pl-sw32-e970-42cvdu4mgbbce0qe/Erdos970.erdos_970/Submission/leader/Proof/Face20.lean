import FormalConjecturesUtil
import Submission.Proof.RealNat11

/-! Finite one-sided Selberg square, restricted to the full safe base and squarefree extra support. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Host20
open Finset Real

/-- Type of an actual survivor count and of its signed high/high error. The order
in `Cross` is interval origin/length, dropped anchor/common CRT lift, extension
support, safe base radius, lower large-pair threshold, enlarged radius. -/
abbrev Count := ℤ → ℕ → Finset ℕ → (ℕ → ℤ) → ℕ
abbrev Cross := ℤ → ℕ → ℤ → ℤ → Finset ℕ → ℕ → ℕ → ℕ → ℝ

def Front (S : Count) (E : Cross) : Prop := ∃ K > (0:ℝ), ∀ {L P : Finset ℕ} {B X R H : ℕ},
    L ⊆ Ioc B R → (∀d∈L, Squarefree d ∧ ∀p∈d.primeFactors, p ≤ B) → B.primesLE ⊆ P →
    1≤B → B≤R → 1≤X → X≤R → (B:ℝ)^2≤H → (R:ℝ)*X*(1+log ((R:ℝ)/X))≤H →
    ∀ (a drop b : ℤ) (r : ℕ → ℤ), (∀ p∈P, Int.ModEq p b (r p)) → ∀ A T : ℝ,
    0≤A → 0<T → T+K+A+1 ≤ log (B+1:ℝ) + ∑ d∈L, (d.totient:ℝ)⁻¹ →
    T*(T+K+A+1) ≤ H → E a H drop b L B X R ≤ A*H → (S a H P r:ℝ) ≤ H/T

end Erdos970.Host20
