import Submission.EGBase

/-! Interfaces for the finite-graph density-reduction argument. -/
open scoped Classical
namespace EG.CFS
variable {V : Type*} [DecidableEq V]

noncomputable def ind (E : Finset (Sym2 V)) (X : Finset V) :=
  E.filter (fun e ↦ e.toFinset ⊆ X)
noncomputable def cut (E : Finset (Sym2 V)) (A B : Finset V) :=
  E.filter (fun e ↦ ∃ x ∈ A, ∃ y ∈ B, e = s(x,y))
noncomputable def nbr (E : Finset (Sym2 V)) (x : V) (X : Finset V) := X.filter (adj E x)
def Robust (E : Finset (Sym2 V)) (X : Finset V) (h : ℕ) :=
  ∀ A ⊆ X, h * min A.card (X\A).card ≤ (cut E A (X\A)).card

def Reduces (E : Finset (Sym2 V)) (c m : ℕ) :=
  ∃ G ⊆ E, cost G ≤ c ∧ (E\G).card ≤ m

/-- The doubled terminal list represents a nonempty open path from x to y. -/
def line (x y : V) (i : List V) := x :: (i ++ [y])
/-- Short connectors avoiding a forbidden set of vertices and a bounded-degree used graph. -/
def Router (E : Finset (Sym2 V)) (X B : Finset V) (r : ℕ) : Prop :=
  ∀ (F : Finset (Sym2 V)), (∀ z : V, deg F z ≤ r^70) →
  ∀ (Z : Finset V), Z.card ≤ r^70 →
  ∀ x ∈ X\B, ∀ y ∈ X\B, x ≠ y →
  ∃ i : List V, i.toFinset ⊆ B\Z ∧ i.length ≤ r^6 ∧
    (line x y i).Nodup ∧ pathEdges (line x y i) ⊆ E\F

/-- A mixed paths-and-cheap-pieces theorem, parametrized by the universal constant. -/
def Mixed (V : Type*) [DecidableEq V] (K : ℕ) : Prop :=
  ∀ (E : Finset (Sym2 V)) (X : Finset V), simple E → verts E ⊆ X →
  ∃ G ⊆ E, cost G ≤ K*X.card ∧
  ∃ (P : Finset (List V)), P.card ≤ K*X.card ∧
    (∀ l ∈ P, l.Nodup ∧ 2 ≤ l.length) ∧
    ((P : Set (List V)).PairwiseDisjoint pathEdges) ∧ P.biUnion pathEdges = E\G

/-- Uniform vertex-order input, at the integer scale n≤r^100. -/
def VertexInput (V : Type*) [DecidableEq V] (K r₀ : ℕ) : Prop :=
  ∀ (r : ℕ), r₀ ≤ r → ∀ (E : Finset (Sym2 V)) (X : Finset V),
  simple E → verts E ⊆ X → X.card ≤ r^100 →
    Reduces E (K*X.card) (K*X.card*r^99)

def Sampler (V : Type*) [DecidableEq V] (r : ℕ) : Prop :=
  ∀ (X : Finset V) (A : Finset (Finset V)), X.card ≤ r^100 → A.card ≤ r^301 →
  (∀ U ∈ A, U ⊆ X ∧ r^93 ≤ U.card) →
  ∃ B ⊆ X, B.card ≤ r^95 ∧ ∀ U ∈ A, r^81 ≤ (U ∩ B).card

def RoutingInput (V : Type*) [DecidableEq V] (r : ℕ) : Prop :=
  ∀ (E : Finset (Sym2 V)) (X : Finset V), simple E → verts E ⊆ X →
  2 ≤ X.card → X.card ≤ r^100 → Robust E X (r^98) →
  ∃ B ⊆ X, r*B.card ≤ X.card ∧ Router E X B r

def RobustReduction (V : Type*) [DecidableEq V] (r K : ℕ) : Prop :=
  ∀ (E : Finset (Sym2 V)) (X : Finset V), simple E → verts E ⊆ X →
  2 ≤ X.card → X.card ≤ r^100 → Robust E X (r^98) →
    Reduces E (K*X.card) (K*X.card*r^99)

end EG.CFS
