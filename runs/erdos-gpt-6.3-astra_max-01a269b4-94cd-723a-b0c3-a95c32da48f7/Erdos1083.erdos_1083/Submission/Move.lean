import Submission.Generic
/-! # Cell moves and extremality -/
noncomputable section
namespace Erdos1083
open Filter

variable {E X Y : Type}

def count (s : Finset E) : ℝ := s.card

open scoped Classical in
def occ (a : E → X) (s : Finset E) : ℝ := (s.image a).card

/-- A subgraph with prescribed losses for the edges and shrinkage of both endpoints. -/
structure Saves (a : E → X) (b : E → Y) (s t : Finset E)
    (D δ : ℝ) (w i j : ℕ) : Prop where
  sub : t ⊆ s
  edges : count s ≤ D ^ w * D ^ δ * count t
  left : D ^ w * occ a t ≤ D ^ i * D ^ δ * occ a s
  right : D ^ w * occ b t ≤ D ^ j * D ^ δ * occ b s

/-- Cell selection, uniform on sets of positive relative size in a band around a generic edge. -/
def Move (a : E → X) (b : E → Y) (U : Ultrafilter ℕ) (s : ℕ → Finset E)
    (V : Ultrafilter (ℕ × E)) (w i j : ℕ) : Prop :=
  ∃ S ∈ (V : Filter (ℕ × E)), ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
    ∀ c : ℝ, 0 < c → ∀ᶠ n in (U : Filter ℕ), ∀ t : Finset E, t ⊆ s n →
      (∀ e ∈ t, (n,e) ∈ S) → c * count (s n) ≤ count t → t.Nonempty →
      ∃ u, Saves a b t u ((2:ℝ) ^ k) δ w i j

/-- Near-maximality at a sequence of unbounded scales. -/
structure Extremal (a : E → X) (b : E → Y) (U : Ultrafilter ℕ) (s : ℕ → Finset E)
    (L : ℕ → ℝ) (A B : ℕ) (ε : ℝ) : Prop where
  pos : 0 < ε
  lim : Tendsto L (U : Filter ℕ) atTop
  size : ∀ᶠ n in (U : Filter ℕ), (s n).Nonempty ∧ occ a (s n) ≤ L n ^ A ∧ occ b (s n) ≤ L n ^ B
  bound : ∀ D : ℝ, 1 < D → ∀ᶠ n in (U : Filter ℕ), ∀ t : Finset E, t ⊆ s n →
    occ a t ≤ (L n / D) ^ A → occ b t ≤ (L n / D) ^ B →
    count t * D ^ ((A : ℝ) + B - 1 + ε) ≤ 4 * count (s n)

end Erdos1083
