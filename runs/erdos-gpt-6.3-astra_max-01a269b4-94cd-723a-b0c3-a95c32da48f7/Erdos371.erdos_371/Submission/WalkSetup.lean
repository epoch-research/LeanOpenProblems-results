import Submission.Setup

/-!
# Centered divisibility matrices

The vertices have integer coordinates. A transition carries a label `p`, and
its coefficient is multiplied by the centered indicator of divisibility by `p`
at its departure point. To see the effect of moving the origin `x`, we keep
the weights and the centered indicators separate.
-/

noncomputable section
namespace ET
open Finset

/-- The period of tests involving the primes in `P`. -/
def period (P : Finset ℕ) := ∏ p ∈ P, p

theorem period_pos {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) : 0 < period P :=
  prod_pos fun p h ↦ (hp p h).pos

theorem dvd_period {P : Finset ℕ} {p : ℕ} (h : p ∈ P) : p ∣ period P :=
  dvd_prod_of_mem (fun r ↦ r) h

/-- The centered divisibility sign. -/
def mark (p n : ℕ) : ℝ := (if p ∣ n then 1 else 0) - 1 / (p:ℝ)

namespace Walk

/-- A history records prime labels and the residues of the departure vertices. -/
abbrev History := List (ℕ × ℕ)

def Valid (P : Finset ℕ) (l : History) : Prop := ∀ a ∈ l, a.1 ∈ P ∧ a.2 < a.1

def signs (l : History) (x : ℕ) : ℝ :=
  (l.map (fun a ↦ mark a.1 (x + a.2))).prod

def labels (l : History) := l.toFinset.image Prod.fst

/-- A factor `1/H` for a new prime and `1/p` for a new residue at p. -/
def fee (H : ℝ) (l : History) : ℝ :=
  (1/H)^(labels l).card * ∏ a ∈ l.toFinset, 1 / (a.1:ℝ)

def potential (P : Finset ℕ) (l : History) (i : ℕ) : ℝ :=
  1 + ∑ p ∈ P, if (p, i%p) ∈ l then (1:ℝ) else 0

variable {V : Type*}

/-- The signed transition matrix, with `x` the origin. -/
def kernel (P : Finset ℕ) (pos : V → ℕ) (w : V → ℕ → V → ℝ) (x : ℕ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ ∑ p ∈ P, w i p j * mark p (x + pos i)

def Balanced (μ : V → ℝ) (A : Matrix V V ℝ) : Prop :=
  ∀ i j, μ i * A i j = μ j * A j i

variable [Fintype V]

/-- Control on transitions with a prescribed prime label. For a different
prime `s`, no one residue of the arrival coordinate has much mass. -/
structure Rows (P : Finset ℕ) (pos : V → ℕ) (w : V → ℕ → V → ℝ) (B : ℝ) (L : ℕ) : Prop where
  nonneg : ∀ i p, p ∈ P → ∀ j, 0 ≤ w i p j
  row : ∀ i p, p ∈ P → (∑ j, w i p j) ≤ B
  spread : ∀ i p, p ∈ P → ∀ s ∈ P, s ≠ p → ∀ a : ℕ,
    (L:ℝ) * (∑ j with pos j % s = a, w i p j) ≤ B

def bil (μ : V → ℝ) (A : Matrix V V ℝ) (f g : V → ℝ) : ℝ :=
  ∑ i, ∑ j, μ i * f i * A i j * g j

end Walk
end ET

namespace ET

/-- Chinese remainder factorization of complete means of products. -/
def ProductMeans : Prop :=
  ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → ∀ f : ℕ → ℕ → ℝ,
    (∀ p ∈ P, Function.Periodic (f p) p) →
    avg (period P) (fun x ↦ ∏ p ∈ P, f p x) = ∏ p ∈ P, avg p (f p)

end ET
