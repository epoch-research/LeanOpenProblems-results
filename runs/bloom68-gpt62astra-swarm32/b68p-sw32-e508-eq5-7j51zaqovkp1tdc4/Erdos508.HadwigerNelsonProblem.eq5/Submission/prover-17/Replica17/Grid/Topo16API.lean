import Submission.Replica17.Grid.Topo16Grid
import Submission.Replica17.Grid.Topo16Flux

/-! # Specifications for the square-mesh carrier proof -/
namespace Topo16
open Set

/-- The planar window and its interior core. -/
def sq (R : ℝ) : Set ℂ := {z | |z.re| ≤ R ∧ |z.im| ≤ R}
def sqo (R : ℝ) : Set ℂ := {z | |z.re| < R ∧ |z.im| < R}

/-- The nontrivial edge-component link. D is restricted to the square window. -/
noncomputable def armLink {V : Type*} (Q : Set ℂ) (G : ℂ → SimpleGraph V) (p : ℂ) : SimpleGraph V where
  Adj a b := ∃ y ∈ connectedComponentIn (Q ∩ {x | (G x).Adj a b}) p, y ≠ p
  symm := by
    constructor
    intro a b
    have he : {x | (G x).Adj a b} = {x | (G x).Adj b a} :=
      Set.ext fun x => (G x).adj_comm a b
    simp only [he, imp_self]
  loopless := by
    constructor
    intro a
    simp [connectedComponentIn]

/-- Finite chain and incidence data needed to localize discrete charges.
`base` is the lower left corner; the top/right boundaries use the adjacent inner face.
The lower-left convention applies uniformly even when `N = 1`. -/
structure Mesh (V : Type*) [Fintype V] (Q safe : Set ℂ) (G : ℂ → SimpleGraph V) (δ : ℝ) where
  N : ℕ
  base : ℕ → ℕ → ℂ
  H : ℕ → ℕ → Curr V
  W : ℕ → ℕ → Curr V
  mem : ∀ i < N, ∀ j < N, base i j ∈ Q
  closed : ∀ i < N, ∀ j < N, ClosedFlow (Topo16Grid.curl H W i j)
  total_ne : Topo16Grid.total N (Topo16Grid.curl H W) ≠ 0
  nearH : ∀ i < N, ∀ j ≤ N, ∀ a b, H i j a b ≠ 0 → ∃ z ∈ Q, (G z).Adj a b ∧
    dist (base i j) z < δ ∧ dist (base i (j-1)) z < δ
  nearW : ∀ i ≤ N, ∀ j < N, ∀ a b, W i j a b ≠ 0 → ∃ z ∈ Q, (G z).Adj a b ∧
    dist (base i j) z < δ ∧ dist (base (i-1) j) z < δ
  out_bottom : ∀ i < N, ∃ z ∉ safe, dist (base i 0) z ≤ δ
  out_top : ∀ i < N, ∃ z ∉ safe, dist (base i (N-1)) z ≤ δ
  out_left : ∀ j < N, ∃ z ∉ safe, dist (base 0 j) z ≤ δ
  out_right : ∀ j < N, ∃ z ∉ safe, dist (base (N-1) j) z ≤ δ

end Topo16
