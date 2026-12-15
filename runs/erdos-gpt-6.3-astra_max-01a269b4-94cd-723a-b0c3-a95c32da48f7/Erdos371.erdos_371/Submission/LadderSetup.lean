import Submission.Setup

/-!
# The short-interval criterion and notation for the prime ladder
-/
noncomputable section
namespace ET
open Real Filter Finset

/-- Short-interval energy criterion for a function stable at small primes.
The hypothesis on individual values concerns just the given twist on this dyad. -/
def EnergyCriterion : Prop :=
  ∀ (a c ε : ℝ) (q : ℕ), 0 < a → 0 < c → 0 < ε → 0 < q →
  ∃ h : ℝ, 1 ≤ h ∧ ∀ᶠ N : ℝ in atTop, ∀ f : ℕ → ℝ,
    OneBounded f → Stable (N^a) f → ∀ z : ℂ, ‖z‖ = 1 → z^q = 1 →
    (∀ t ∈ freqs N, ‖scaled N (dyad N) (twist f z) t‖ ≤ N^(-c)) →
    (∑ t ∈ freqs (N/h), ‖scaled N (dyad N) (twist f z) t‖^2) ≤ ε

/-- Uniformity at every fixed dilate of the original range. -/
def SmoothTones : Prop :=
  ∀ a ε : ℝ, 0 < a → 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∀ C : ℕ, 0 < C →
    ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, (X:ℝ)^a ≤ y →
    NoToneOn (Ioc 0 (C*X)) (C*X:ℕ) ε τ (centered X y)

/-- The primes used in the shift average. -/
def shifts (v : ℝ) := primes (exp (v^2)) (exp (v^3))

namespace MR

/-- Large values of a prime polynomial at scale `L` mean values above
`P^(-c/2 + 1/√L)`. -/
def cut (c L P : ℝ) := exp ((1/√L - c/2) * log P)

lemma cut_pos (c L P : ℝ) : 0 < cut c L P := exp_pos _

/-- The cost of amplifying a short prime polynomial is offset by the improvement
in the large-value threshold between two successive rungs. -/
def Gains (c L : ℝ) : Prop :=
  (∀ P : ℝ, exp L ≤ P → (cut c L P)^2 * L^90 ≤ 1) ∧
  (∀ P Y : ℝ, exp L ≤ P → P ≤ exp (L^2) → exp (L^3) ≤ Y → Y ≤ exp (L^12) →
     ∃ k : ℕ, (k:ℝ) ≤ L^12 ∧ Y ≤ P^k ∧
     (cut c (L^4) Y)^2 * (4+2*(k:ℝ))^(2*k) * L^400 ≤ (cut c L P)^(2*k))

/-- `S` costs very little energy for every possible next short polynomial,
as long as the corresponding prime factor has a small value. -/
def Cheap (D c N L : ℝ) (S : Finset ℤ) : Prop :=
  ∀ Y : ℝ, exp L ≤ Y → Y ≤ exp (L^2) →
  ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) →
  (cut c L Y)^2 * (∑ t ∈ S, ‖scaled (N/Y) (dyad (N/Y)) g t‖^2) * L^90 ≤ D

def Bad {L : ℝ} {m : ℕ} (c : ℝ) (b : Fin m → Bin L) (t : ℤ) : Prop :=
  ∃ i, cut c L (b i).P < ‖(b i).poly t‖

def AmpBound (D : ℝ) : Prop :=
  ∀ {L : ℝ}, 2 ≤ L → ∀ (b : Bin L) (k : ℕ), (k:ℝ) ≤ L^12 →
    ∀ M T : ℝ, 1 ≤ M → 0 ≤ T → T ≤ M * b.P^k → ∀ s : Finset ℕ,
      (∀ n ∈ s, M ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*M) → ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) →
      (∑ t ∈ freqs T, ‖(b.poly t)^k * scaled M s g t‖^2) ≤ D * (4+2*(k:ℝ))^(2*k)

end MR
end ET
