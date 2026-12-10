import Submission.E713.PrismAEDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset SimpleGraph Filter Topology
open scoped Classical
namespace Erdos713Partial.Prism
variable {V : Type} [Fintype V]
abbrev pairs (V : Type) [Fintype V] := (univ : Finset V).offDiag
abbrev code (G : SimpleGraph V) (p : V × V) : ℕ := Nat.card (G.commonNeighbors p.1 p.2)
abbrev Dmax (G : SimpleGraph V) : ℕ := univ.sup (fun v ↦ G.degree v)
abbrev umax (G : SimpleGraph V) : ℕ := (pairs V).sup (code G)
def low (G : SimpleGraph V) (q : V × V) (a : ℕ) : ℕ :=
  (((G.commonNeighbors q.1 q.2).toFinset.offDiag).filter (fun p ↦ code G p ≤ a)).card
/-- Counts are ordered on both axes; hence the subtracted term is d, not d/2. -/
def flux (G : SimpleGraph V) (a : ℕ) : ℕ := ∑ q ∈ pairs V, if 4 ≤ code G q then low G q a - code G q else 0

def FluxBound : Prop := ∃ K : ℝ, 0 < K ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V), J.Free G →
  ∀ a : ℕ, 2 ≤ a → (flux G a : ℝ) ≤ K*a*(Nat.card V*(Dmax G : ℝ)*(umax G : ℝ) +
    (Nat.card V : ℝ)^(3/2+1/32 : ℝ) * Real.sqrt ((Dmax G : ℝ)*(umax G : ℝ)))

def Thin (hs : Hosts) : Prop := ∀ᶠ i in atTop, (hs.D i : ℝ) ≤ (hs.n i : ℝ)^(1/2+1/100 : ℝ)
def Capped (hs : Hosts) : Prop := ∀ᶠ i in atTop, (umax (hs.G i) : ℝ) ≤ 2*(hs.n i : ℝ)^(1/3 : ℝ)

def Prunes : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), J.Free G →
  (Dmax G : ℝ) ≤ (n:ℝ)^(1/2+1/100 : ℝ) → ∃ G' : SimpleGraph (Fin n), G' ≤ G ∧ (umax G' : ℝ) ≤ 2*(n:ℝ)^(1/3:ℝ) ∧
    (G.edgeFinset.card : ℝ) ≤ G'.edgeFinset.card + ε*(n:ℝ)^(3/2 : ℝ)

def Boundary (hs : Hosts) : Prop :=
  UA (fun i (p : Fin (hs.n i) × Fin (hs.n i)) ↦ p.1 ≠ p.2 ∧ code (hs.G i) p = 3) ∧
  Tendsto (fun i ↦ ((∑ q ∈ pairs (Fin (hs.n i)), if 4 ≤ code (hs.G i) q then low (hs.G i) q 3 else 0 : ℕ) : ℝ) /
    (hs.n i : ℝ)^2) atTop (𝓝 0)

end Erdos713Partial.Prism
