import Submission.Proof.Work13.ProbePhysical
import Submission.Proof.BVComplete30

/-! # A signed interval hole for a selected family with small off-center mass -/

set_option autoImplicit false

namespace Probe19
open Finset Filter

/-- Physical interval distribution supplies every fixed logarithmic probe exponent. -/
theorem bvAt (K : ℕ) : ∀ᶠ X : ℕ in atTop, Erdos970.RationalProbe.BVAt K X :=
  (BVComplete30.eventual_thetaIoc 2 K K (α := 1/100) (by norm_num)).mono
    (fun X hv => Probe13.bvAt_of_physical K X hv)

/-- The threshold is chosen before the signed origin, selected primes, and reduced center. -/
theorem eventually_hole (K : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/10000000) :
    ∃ ν > (0:ℝ), ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (P : Finset ℕ) (u : ℤ) (v : ℕ),
      (∀ p ∈ P, p.Prime) → (P.card:ℝ) ≤ Real.sqrt X → 0 < v → IsCoprime u (v:ℤ) →
      (v:ℝ) ≤ Real.log X ^ K → |(u:ℝ)| ≤ (X:ℝ)*Real.log X ^ K →
      JacobJoin3.selectedOff a X A u v P ≤ ν →
      ∃ n ∈ Ioc 0 (X:ℤ), ∀ p ∈ P, ¬ n ≡ -A [ZMOD (p:ℤ)] :=
  Probe13.hole_of_bvAt K ha ha' (bvAt (K+1))

end Probe19
