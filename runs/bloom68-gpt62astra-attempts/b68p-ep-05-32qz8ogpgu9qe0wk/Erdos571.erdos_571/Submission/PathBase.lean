import Submission.Common

/-! Path-family interfaces for counting in an almost regular host. -/
namespace Ex571
open SimpleGraph Finset
noncomputable section
open scoped Classical

def Paths {V : Type} (G : SimpleGraph V) (j : ℕ) (A : Finset (List V)) : Prop :=
  ∀ p ∈ A, p.length = j+1 ∧ p.Nodup ∧ p.IsChain G.Adj

def Seg {V : Type} (i l : ℕ) (p : List V) := (p.drop i).take (l+1)
def Fiber {V : Type} (A : Finset (List V)) (x y : V) := A.filter (fun p => p.head? = some x ∧ p.getLast? = some y)
def SegBound {V : Type} (A : Finset (List V)) (j m B : ℕ) : Prop :=
  ∀ i l : ℕ, 1 ≤ l → i+l ≤ j → l ≤ m → ∀ x y : V, (Fiber (A.image (Seg i l)) x y).card ≤ B

def Rich {V : Type} (A : Finset (List V)) (M : ℕ) : Prop :=
  ∀ p ∈ A, ∀ x y : V, p.head? = some x → p.getLast? = some y → M ≤ (Fiber A x y).card

def Bicaps {V : Type} (G : SimpleGraph V) (k h : ℕ) : Prop :=
  ∃ H : Caps G k, H.L.card = h ∧ H.R.card = h ∧ H.E = H.L ×ˢ H.R

/-- All vertices in X neighbor w.  Between Y and Z there is large minimum degree,
and all X-Y pairs support many of the paths in A. -/
def Reservoir {V : Type} (G : SimpleGraph V) (A : Finset (List V)) (h M S : ℕ) : Prop :=
  ∃ (w : V) (X Y Z : Finset V), X.card = h ∧ (∀ x ∈ X, G.Adj w x) ∧
    Y.Nonempty ∧ Z.Nonempty ∧ Disjoint Y Z ∧
    (∀ y ∈ Y, S ≤ (Z.filter (G.Adj y)).card) ∧
    (∀ z ∈ Z, S ≤ (Y.filter (G.Adj z)).card) ∧
    ∀ x ∈ X, ∀ y ∈ Y, M ≤ (Fiber A x y).card

def ReservoirLemma : Prop := ∀ j K Z B h m S : ℕ, 2 ≤ j →
  ∃ M D : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) (d : ℕ),
    Proper G c → D ≤ d → (∀ x, G.degree x ≤ K*d) → ∀ A : Finset (List V), Paths G j A →
    SegBound A j (j-1) B → Rich A M → Fintype.card V * d^j < Z * A.card → Reservoir G A h m S

def ReservoirEmbed : Prop := ∀ k j B h : ℕ, 2 ≤ j → j ≤ k → ∃ m S : ℕ,
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (A : Finset (List V)), Paths G j A →
    SegBound A j (j-1) B → Reservoir G A h m S → Bicaps G k h

/-- The rich path lemma, as a proposition to allow independent module development. -/
def HeavyLemma : Prop := ∀ k j K Z B h : ℕ, 2 ≤ j → j ≤ k →
  ∃ M D : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Bool) (d : ℕ),
    Proper G c → D ≤ d → (∀ x, G.degree x ≤ K*d) → ∀ A : Finset (List V), Paths G j A →
    SegBound A j (j-1) B → Rich A M → Fintype.card V * d^j < Z * A.card → Bicaps G k h

/-- The sparse-fiber case: extract edge-disjoint interior models in a shadow. -/
def LightLemma : Prop := ∀ k B : ℕ, 1 ≤ k → ∃ Q : ℕ, ∀ {V : Type} [Fintype V]
    (G : SimpleGraph V) (Δ : ℕ), (∀ x, G.degree x ≤ Δ) → ∀ A : Finset (List V),
    A.Nonempty → Paths G (k+2) A → SegBound A (k+2) k B →
    ∃ H : Caps G k, H.L.card + H.R.card ≤ 2*Δ ∧ A.card ≤ Q * (Fintype.card V)^2 * H.E.card

/-- Almost regular reduction on a subgraph, with an embedding into the original host. -/
def RegularLemma : Prop := ∀ v : ℝ, 0 < v → v < 1 → ∃ K : ℕ, ∀ P : ℝ, ∃ C : ℝ, 0 < C ∧
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), C * (Fintype.card V : ℝ)^(1+v) < G.edgeFinset.card →
    ∃ (W : Type) (fW : Fintype W) (J : SimpleGraph W) (f : J.Copy G) (d : ℕ),
      Nonempty W ∧ P * (Fintype.card W : ℝ)^v < d ∧ (∀ w, d ≤ J.degree w ∧ J.degree w ≤ K*d)

end
end Ex571
