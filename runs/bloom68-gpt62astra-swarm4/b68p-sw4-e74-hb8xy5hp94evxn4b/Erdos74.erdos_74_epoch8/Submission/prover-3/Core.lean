import FormalConjecturesUtil

/-! # Local bipartite edge defects, domination, and the repair radii -/

open SimpleGraph
namespace E74
variable {V : Type*}

/-- `F` hits all monochromatic edges in the finite region `S`. -/
def Hit (G : SimpleGraph V) (S : Finset V) (F : Finset (Sym2 V)) : Prop :=
  ∃ c : V → Fin 2, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → s(x,y) ∉ F → c x ≠ c y

/-- Every vertex of `S` is within `R` steps, staying in `S`, of a center in `X`. -/
def Dom (G : SimpleGraph V) (S X : Finset V) (R : ℕ) : Prop :=
  ∀ v ∈ S, ∃ x ∈ X, ∃ p : G.Walk v x, p.length ≤ R ∧ ∀ z ∈ p.support, z ∈ S

/-- Size of the ball needed to repair a bicoloring with at most `t` bad edges. -/
def rad : ℕ → ℕ
  | 0 => 0
  | t+1 => (2*t+1)*(rad t+1)

/-- The edge-bound compression result needed for gluing. -/
def Good (G : SimpleGraph V) : Prop :=
  ∀ (t : ℕ) (S X : Finset V), X ⊆ S → X.card ≤ 2*(t+1) → Dom G S X (rad (t+1)) →
    ∃ F : Finset (Sym2 V), F.card ≤ t ∧ Hit G S F

end E74
