import Submission.VW.Defs

/-! Geometric and divisibility conditions for lifting an ordinary progression to field digits. -/
namespace VW

def Graded (B : Finset ℝ) (k N R : ℕ) : Prop :=
  ∀ {x y : ℝ}, 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → cut B x = cut B y → ∀ m : ℤ,
    |x-y| ≤ max (1/(2*(N:ℝ))) (|x - (m:ℝ)/(R:ℝ)|/(2*(k:ℝ)))

def AffineOn {h p k : ℕ} (X : Fin k → Fin h → ZMod p) (S : Set (Fin k))
    (V : Fin h → ZMod p) : Prop := ∃ C : Fin h → ZMod p,
  ∀ t ∈ S, ∀ i, X t i = C i + (t.val : ZMod p) * V i

/-- Divisibility after absorbing all small factors of a return length into the scale. -/
def Saturates (k r L : ℕ) : Prop :=
  ∀ s u : ℕ, 0 < s → s ≤ k → 0 < u → u ≤ r → ∀ b : ℤ,
    (s:ℤ) ∣ (u:ℤ)*L*b → (s:ℤ) ∣ (L:ℤ)*b

end VW
