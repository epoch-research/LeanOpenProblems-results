import Submission.ClipAtomPair
import Submission.FrameForm
import Submission.SlowBudget

/-!
# Interfaces for the genuine signed frame expectation

`Q a b c d` observes the physical words in order `(a,b,d,c)`. Thus the two pairs
which may be estimated by their absolute-root marginals are the first and fourth
physical slots and the second and third physical slots. The inverse test is always
on four 1-bounded words, in the ordinary physical order.
-/

namespace Erdos773.Terminal
open Filter Clip
noncomputable section

abbrev Word (n : ℕ) := Fin n → ℝ
abbrev Words (n : ℕ) := Fin 4 → Word n
abbrev Forms (N : ℕ → ℕ) := (k : ℕ) → FourForm (Fin (N k))
abbrev Model (n : ℕ) := List (ℝ × terminalAtoms n)

/-- The scalar count on physical slots `P₁,P₂,P₃,P₄`. -/
def physical {n : ℕ} (Q : FourForm (Fin n)) (w : Words n) : ℝ := Q (w 0) (w 1) (w 3) (w 2)

def RuleAt {n : ℕ} (Q : FourForm (Fin n)) (S B : ℝ) : Prop :=
  ∀ w : Words n, (∀ i x, |w i x| ≤ 1) → ∀ j : Fin 4,
    (∀ a b c, |atomMean (w j) a b c| ≤ 1/B) → |physical Q w| ≤ 1/S

/-- Given a slow inverse size for the target four-count, one may choose a slow
inverse size for the correlation threshold. This does not require a power-type
bound for the latter as a function of the former. -/
def Inverse {N : ℕ → ℕ} (Q : Forms N) : Prop :=
  ∀ S, Slow N S → ∃ B, Slow N B ∧ ∀ᶠ k : ℕ in atTop, RuleAt (Q k) (S k) (B k)

/-- The two free slots have bounded joint measure relative to the uniform product. -/
def MarginalsAt {n : ℕ} (Q : FourForm (Fin n)) (K : ℝ) : Prop :=
  ∀ f : Word n, (∀ x, |f x| ≤ 1) → ∀ a b : Word n,
    let rhs := K * l1 Finset.univ (DenseRoots.uniformWeight n) a *
      l1 Finset.univ (DenseRoots.uniformWeight n) b
    |oddPair Q f a b| ≤ rhs ∧ |evenPair Q f a b| ≤ rhs

def Marginals {N : ℕ → ℕ} (Q : Forms N) : Prop :=
  ∃ K, Slow N K ∧ ∀ᶠ k : ℕ in atTop, MarginalsAt (Q k) (K k)

/-- A single comparison for real atom lists of slow total variation. The input
score is the unnormalized pair of parity products on the true signed interval. -/
def StructuredPositive {N : ℕ → ℕ} (Q : Forms N) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ A B : ℕ → ℝ, Slow N A → Slow N B →
    ∀ᶠ k : ℕ in atTop, ∀ l m : Model (N k), coeffMass l ≤ B k → coeffMass m ≤ B k →
      ((N k : ℝ) / A k)^2 ≤ parityScore (synthesis l) (synthesis m) →
      1/(C * A k ^ 4) ≤ Q k (synthesis l) (synthesis m) (synthesis l) (synthesis m)

/-- A genuine norm law has zero diagonal on every clean root indicator. -/
def CleanZero {N : ℕ → ℕ} (Q : Forms N) : Prop :=
  ∀ R : ℕ → Finset ℕ, DenseRoots.IsDenseRoots N R → ∀ᶠ k : ℕ in atTop,
    let f := DenseRoots.f N R k
    Q k f f f f = 0

/-- The literal positive statement. No use of its theorem declaration. -/
abbrev Target : Prop := ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  (n : ℝ) ^ (1 - ε) ≤ (DenseRoots.squareMax n : ℝ)

end
end Erdos773.Terminal
