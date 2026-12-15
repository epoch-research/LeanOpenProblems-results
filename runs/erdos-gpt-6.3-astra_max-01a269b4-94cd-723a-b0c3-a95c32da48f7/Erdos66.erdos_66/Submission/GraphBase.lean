import Submission.LawBase

/-! Weighted counts on a random induced subgraph. We work with directed
weights, so a representation with its first summand in an earlier block can
be counted twice without reversing the edge. -/
namespace Erdos66
open Finset Real Filter
noncomputable section

variable {V : Type}

def bit (b : Bool) : ℝ := if b then 1 else 0

def draw (ω : V → Bool) (v : V) := bit (ω v)

def linSum (s : Finset V) (w x : V → ℝ) : ℝ := ∑ i ∈ s, w i * x i

def quadSum (s t : Finset V) (g : V → V → ℕ) (x : V → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, (g i j : ℝ) * x i * x j

/-- Sparse sampling with small neighborhoods. -/
structure GraphOK (b : ℕ) (β : ℝ) (W : ℕ) (s t : Finset V) (p : V → ℝ)
    (g : V → V → ℕ) : Prop where
  sizeL : (s.card : ℝ) ≤ exp (10 * β * b)
  sizeR : (t.card : ℝ) ≤ exp (10 * β * b)
  probL : ∀ i ∈ s, p i ∈ Set.Icc 0 (exp (-(β * b) / 3))
  probR : ∀ j ∈ t, p j ∈ Set.Icc 0 (exp (-(β * b) / 3))
  weight : ∀ i ∈ s, ∀ j ∈ t, g i j ≤ W
  row : ∀ i ∈ s, ((t.filter fun j ↦ g i j ≠ 0).card : ℝ) ≤ exp (β*b/8)
  col : ∀ j ∈ t, ((s.filter fun i ↦ g i j ≠ 0).card : ℝ) ≤ exp (β*b/8)

/-- The parameters can be chosen either for moderate deviations (small λ)
or for a fixed positive error with a very small mean (large λ). -/
structure TailSetup (β ε Z U lam : ℝ) (K W : ℕ) : Prop where
  beta : 0 < β
  eps : 0 < ε
  z : 0 < Z
  u : 0 < U
  lambda : 0 < lam
  k : 0 < K
  w : 0 < W
  cap : 100 * (Z + β) ≤ K * β
  speed : 1000 * Z ≤ lam * ε
  tilt : lam * (K:ℝ) * W * exp (lam * K * W) * U ≤ ε / 1000

def LinearTail : Prop := ∀ {V : Type} (μ : Law (V → Bool)) (s : Finset V)
    (w p : V → ℝ) (W t lam : ℝ),
  μ.Indep s (Law.bern p) → (∀ i ∈ s, p i ∈ Set.Icc 0 1) → (∀ i ∈ s, w i ∈ Set.Icc 0 W) →
  0 ≤ W → 0 < t → 0 < lam →
  μ.prob (fun ω ↦ t < |linSum s w (draw ω) - linSum s w p|) ≤
    2 * exp (-lam*t + lam^2 * W * exp (lam*W) * linSum s w p)

def BipTail : Prop := ∀ {β ε Z U lam : ℝ} {K W : ℕ}, TailSetup β ε Z U lam K W →
  ∀ᶠ b : ℕ in atTop, ∀ {V : Type} (μ : Law (V → Bool)) (s t : Finset V)
      (p : V → ℝ) (g : V → V → ℕ),
    Disjoint s t → μ.Indep s (Law.bern p) → μ.Indep t (Law.bern p) →
    GraphOK b β W s t p g → quadSum s t g p ≤ U * b →
    μ.prob (fun ω ↦ ε*b/8 < |quadSum s t g (draw ω) - quadSum s t g p|) ≤ exp (-(2*Z*b))

def GraphTail : Prop := ∀ {β ε Z U lam : ℝ} {K W : ℕ}, TailSetup β ε Z U lam K W →
  ∀ᶠ b : ℕ in atTop, ∀ {V : Type} (μ : Law (V → Bool)) (s : Finset V)
      (p : V → ℝ) (g : V → V → ℕ),
    μ.Indep s (Law.bern p) → GraphOK b β W s s p g →
    (∀ i ∈ s, g i i = 0) → quadSum s s g p ≤ U * b →
    μ.prob (fun ω ↦ ε*b < |quadSum s s g (draw ω) - quadSum s s g p|) ≤ exp (-(Z*b))

end
end Erdos66
