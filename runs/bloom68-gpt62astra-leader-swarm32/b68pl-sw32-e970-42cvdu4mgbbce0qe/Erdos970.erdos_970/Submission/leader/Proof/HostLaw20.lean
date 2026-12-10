import FormalConjecturesUtil
import Submission.Proof.PivotClock13

/-! A single-band host arm input, independent of Selberg support or CRT line tests. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.HostArm20
open Finset Filter
noncomputable section
open scoped Classical

/-- For the canonical reduced host this condition already excludes denominator primes. -/
def Good (h : ℚ) (r : ℕ→ℤ) (p : ℕ) : Prop := (p:ℤ) ∣ h.den * r p - h.num

/-- A single macroscopic bad arm (no need to be an interval) with the
reference density of the ambient natural rough vertices. -/
structure Dense (δ : ℝ) (w N G : ℕ) (D : Finset ℕ) (h : ℚ) (r : ℕ→ℤ) : Prop where
  sub : D ⊆ Icc 1 (2*N)
  card : δ*(N:ℝ)*(∏ p ∈ w.primesLE, (1-(p:ℝ)⁻¹)) ≤ D.card
  rough : ∀d∈D,∀p∈w.primesLE, ¬ p ∣ d
  avoids : ∀d∈D,∀p, p.Prime → G<p → ¬Good h r p → ¬p∣d

/-- At a fixed exponent shelf, the complete set of actually matched primes. -/
def band (Y l a : ℝ) (h : ℚ) (r : ℕ → ℤ) :=
  (Nat.primesLE ⌊Y^a⌋₊).filter fun (p:ℕ) ↦ Y^l<(p:ℝ) ∧ Good h r p

/-- The occurrence of two such bands is deduced from repeated application
of the single macroscopic band law. -/
def ArmLaw : Prop := ∀ δ κ a : ℝ, 0<δ → 0<κ → 0<a → a<κ/10 →
  ∃ l ∈ Set.Ioo 0 a, ∀ᶠ Y:ℝ in atTop, ∀ (w N G:ℕ) (D:Finset ℕ) (h:ℚ) (r:ℕ→ℤ),
   (w:ℝ) ≤ Y^l → (G:ℝ) ≤ Y^l → Y^κ ≤ N → Dense δ w N G D h r →
   1 ≤ ∑p∈band Y l a h r,(p:ℝ)⁻¹

end
end Erdos970.HostArm20
