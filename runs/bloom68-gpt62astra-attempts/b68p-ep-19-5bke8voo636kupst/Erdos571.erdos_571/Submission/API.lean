import Submission.Basic
/-! Shared certificates for the extremal-number construction. -/
namespace TuranReal
open Fintype SimpleGraph Finset Vec
open scoped Classical

/-- An explicit packing of labeled petals. Extra edges and vertices of F are allowed. -/
structure Flower (F : Shape) (r a b t : ℕ) where
  roots : Fin r → F.V
  petals : (Fin t × Fin a) ↪ F.V
  edges : (Fin t × Fin b) → F.E
  distinct : Function.Injective (fun i => (F.src (edges i), F.dst (edges i)))
  local_src : ∀ i e, (∃ u, F.src (edges (i,e)) = roots u) ∨ ∃ u, F.src (edges (i,e)) = petals (i,u)
  local_dst : ∀ i e, (∃ u, F.dst (edges (i,e)) = roots u) ∨ ∃ u, F.dst (edges (i,e)) = petals (i,u)

def shapeGraph (F : Shape) : SimpleGraph F.V := SimpleGraph.fromRel (fun u v => ∃ e, F.src e = u ∧ F.dst e = v)

/-- A path of length j whose interior avoids the reserved vertices. -/
def Link {V : Type} (G : SimpleGraph V) (j : ℕ) (x y : V) (S : Finset V) : Prop :=
  ∃ p : Vec V j, Function.Injective p ∧ Walk G p ∧ atN p 0 = x ∧ atN p j = y ∧
    ∀ i, 0 < i → i < j → atN p i ∉ S

def Rich (F : Shape) {V : Type} (G : SimpleGraph V) (j M : ℕ) : Prop :=
  ∃ (w : V) (x : F.V ↪ V) (Y Z : Finset V), Y.Nonempty ∧ Z.Nonempty ∧
    (∀ v, G.Adj w (x v)) ∧
    (∀ y ∈ Y, M ≤ (Z.filter (G.Adj y)).card) ∧
    (∀ z ∈ Z, M ≤ (Y.filter (G.Adj z)).card) ∧
    (∀ v y, y ∈ Y → ∀ S : Finset V, S.card ≤ M → Link G j (x v) y S)

/-- All proper pieces of a collection have bounded multiplicities over their endpoints. -/
def Smaller {V : Type} {j : ℕ} (A : Finset (Vec V j)) (D : ℕ) : Prop :=
  ∀ s m, 0 < m → m < j → s+m ≤ j → Bounded A s m D

def HeavyEstimate (F : Shape) (h : ℕ) : Prop := ∀ j, 2 ≤ j → j ≤ h+1 → ∀ K D U : ℕ,
  ∃ L : ℕ, D ≤ L ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    0 < Fintype.card V → L ≤ d → (∀ v, G.degree v ≤ K*d) → ¬ Routes F h G →
    ∀ A : Finset (Vec V j), Partite A → (∀ p ∈ A, Walk G p) → Smaller A D →
    (∀ p ∈ A, L < (fiber A (atN p 0) (atN p j)).card) → U*A.card < Fintype.card V*d^j

/-- On an almost regular host all the short segments can be simultaneously made tame. -/
def CleanSupply (F : Shape) (h : ℕ) : Prop := ∀ K : ℕ, ∃ B L d₀ : ℕ, ∀ (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), 0 < Fintype.card V → d₀ ≤ d →
    (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) → ¬ Routes F h G →
    ∃ S : Finset (Vec V (h+3)), Partite S ∧ (∀ p ∈ S, Walk G p) ∧
      Fintype.card V*d^(h+3) ≤ B*S.card ∧
      ∀ s m, 0 < m → m ≤ h+1 → s+m ≤ h+3 → Bounded S s m L

def RegularForces (F : Shape) (h : ℕ) (ε : ℝ) : Prop := ∀ K : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    0 < Fintype.card V → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
    C*(Fintype.card V : ℝ)^ε ≤ (d : ℝ) → Routes F h G

def Transfer (F : Shape) (h : ℕ) (ε : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj], C * (Fintype.card V : ℝ)^(1+ε) < (G.edgeFinset.card : ℝ) → Routes F h G

end TuranReal
