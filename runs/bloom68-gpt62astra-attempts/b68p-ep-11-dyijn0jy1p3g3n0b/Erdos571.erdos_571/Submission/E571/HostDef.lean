import Submission.E571.Dimension
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace Erdos571.Host
open Dimension MvPolynomial

abbrev Vertex (b : ℕ) (K : Type*) := Bool × (Fin b → K)
abbrev Sig (a b : ℕ) := Fin b ⊕ Fin (b-a)
abbrev CIdx (a b d : ℕ) := Fin a × Powers (Sig a b) d

def hidden {a b : ℕ} (hab : a ≤ b) (i : Fin a) : Fin b := i.castLE hab

def visible {a b : ℕ} (i : Fin (b-a)) : Fin b := ⟨a+i, by have := i.isLt; omega⟩

def input {a b : ℕ} {K : Type*} (x y : Fin b → K) : Sig a b → K := Sum.elim x (y ∘ visible)

noncomputable def Fits {a b d : ℕ} {K : Type*} [Field K] (hab : a ≤ b)
    (c : CIdx a b d → K) (x y : Fin b → K) : Prop :=
  ∀ i : Fin a, eval (input (a := a) x y) (polyOfCoeffs (fun m => c (i,m))) = y (hidden hab i)

noncomputable def graph {a b d : ℕ} {K : Type*} [Field K] (hab : a ≤ b) (c : CIdx a b d → K) :
    SimpleGraph (Vertex b K) where
  Adj v w := (v.1 = false ∧ w.1 = true ∧ Fits hab c v.2 w.2) ∨
             (w.1 = false ∧ v.1 = true ∧ Fits hab c w.2 v.2)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by intro x h; rcases h with ⟨h₁,h₂,_⟩|⟨h₁,h₂,_⟩ <;> simp_all⟩

end Erdos571.Host
