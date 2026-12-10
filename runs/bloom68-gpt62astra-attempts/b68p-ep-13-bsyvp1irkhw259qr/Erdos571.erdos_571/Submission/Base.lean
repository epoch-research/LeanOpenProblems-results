import Mathlib

namespace T571

open SimpleGraph Finset
open scoped Classical Sym2

/-- A finite graph described by a list of incidences, with a specified two-colouring. -/
structure Diagram where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  src : E → V
  dst : E → V
  col : V → Bool
  proper : ∀ e, col (src e) ≠ col (dst e)

attribute [instance] Diagram.fv Diagram.fe

def Diagram.Simple (D : Diagram) := Function.Injective (fun e : D.E ↦ s(D.src e, D.dst e))

def Diagram.Fits (D : Diagram) {X : Type} (G : SimpleGraph X) (c : X → Bool) :=
  ∃ f : D.V ↪ X, (∀ e, G.Adj (f (D.src e)) (f (D.dst e))) ∧
    ∃ u : Bool, ∀ v, c (f v) = (D.col v ^^ u)

def Proper {X : Type} (G : SimpleGraph X) (c : X → Bool) :=
  ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y

noncomputable def ec {X : Type} [Fintype X] (G : SimpleGraph X) : ℕ := G.edgeFinset.card

def Upper (D : Diagram) (δ : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ (X : Type) [Fintype X] (G : SimpleGraph X) (c : X → Bool), Proper G c → ¬ D.Fits G c →
    (ec G : ℝ) ≤ C * (Fintype.card X : ℝ) ^ (1 + δ)

/-- Disjoint variable packets, each carrying b distinct edge constraints about a bounded root set. -/
def Packets (D : ℕ → Diagram) (a b : ℕ) : Prop := ∃ r : ℕ, ∀ t : ℕ,
  ∃ (R : Finset (D t).V) (S : Fin t → Finset (D t).V) (L : Fin t → Finset (D t).E),
    R.card ≤ r ∧ (∀ i, (S i).card = a) ∧ (∀ i, (L i).card = b) ∧
    (∀ i, Disjoint R (S i)) ∧ Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
    Pairwise (fun i j ↦ Disjoint (L i) (L j)) ∧
    ∀ i, ∀ e ∈ L i, (D t).src e ∈ R ∪ S i ∧ (D t).dst e ∈ R ∪ S i

/-- Underlying ordinary unordered simple graph. -/
def Diagram.graph (D : Diagram) : SimpleGraph D.V where
  Adj x y := ∃ e, (D.src e = x ∧ D.dst e = y) ∨ (D.src e = y ∧ D.dst e = x)
  symm.symm x y := fun ⟨e,h⟩ ↦ ⟨e, h.symm⟩
  loopless.irrefl x := by
    rintro ⟨e,h⟩
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> exact D.proper e (by rw [ha,hb])

end T571

namespace T571
open scoped Classical
noncomputable def Almost {X : Type} [Fintype X] (G : SimpleGraph X) (d K : ℕ) :=
  ∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d

def RegularUpper (D : Diagram) (δ : ℝ) : Prop := ∀ K : ℕ, ∃ C d₀ : ℕ,
  ∀ (X : Type) [Fintype X] [Nonempty X] (G : SimpleGraph X) (c : X → Bool) (d : ℕ),
    Proper G c → Almost G d K → d₀ ≤ d → ¬ D.Fits G c →
      (d : ℝ) ≤ C * (Fintype.card X : ℝ) ^ δ
end T571
