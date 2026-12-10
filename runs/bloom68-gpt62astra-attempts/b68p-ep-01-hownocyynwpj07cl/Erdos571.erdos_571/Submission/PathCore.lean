import Submission.Core

/-! Finite words on vertices, used to count and route paths. -/
open SimpleGraph
namespace Erdos571.Work
abbrev Word (W : Type) (j : ℕ) := Fin (j+1) → W
variable {W : Type} {j : ℕ}
def Route (G : SimpleGraph W) (p : Word W j) : Prop :=
  Function.Injective p ∧ ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)
def slice (p : Word W j) (b l : ℕ) (h : b+l ≤ j) : Word W l :=
  fun i => p ⟨b+i.val, by omega⟩
def firstV (p : Word W j) : W := p 0
def lastV (p : Word W j) : W := p (Fin.last j)

def vertexSet (p : Word W j) : Set W := Set.range p
def innerSet (p : Word W j) : Set W := {v | ∃ i : Fin (j+1), 0 < i.val ∧ i.val < j ∧ p i = v}

noncomputable def tailsAt (S : Finset (Word W j)) (a b c : W) (hj : 0 < j) : Finset (Word W j) := by
  classical exact S.filter fun p => firstV p = a ∧ p ⟨1,by omega⟩ = b ∧ lastV p = c
noncomputable def endsAt (S : Finset (Word W j)) (a c : W) : Finset (Word W j) := by
  classical exact S.filter fun p => firstV p = a ∧ lastV p = c
noncomputable def hitAt (S : Finset (Word W j)) (a b c : W) (i : Fin (j+1)) : Finset (Word W j) := by
  classical exact (endsAt S a c).filter fun p => p i = b
noncomputable def richPaths (S : Finset (Word W j)) (T : ℕ) : Finset (Word W j) := by
  classical exact S.filter fun p => T < (endsAt S (firstV p) (lastV p)).card

/-- A broom has h children with h arms of s edges at each child. -/
abbrev BroomV (h s : ℕ) := Unit ⊕ (Fin h ⊕ (Fin h × Fin h × Fin s))
abbrev center (h s : ℕ) : BroomV h s := .inl ()
abbrev child {h : ℕ} (s : ℕ) (i : Fin h) : BroomV h s := .inr (.inl i)
def armPt {h s : ℕ} (i l : Fin h) : Fin (s+1) → BroomV h s :=
  Fin.cases (child s i) (fun t => .inr (.inr (i,l,t)))

structure Broom {G : SimpleGraph W} (h s : ℕ) (Y Z : Finset W) where
  f : BroomV h s ↪ W
  avoid : ∀ v, f v ∉ Z
  attach : ∀ i, G.Adj (f (center h s)) (f (child s i))
  steps : ∀ i l (t : Fin s), G.Adj (f (armPt i l t.castSucc)) (f (armPt i l t.succ))
  terminal : ∀ i l : Fin h, f (armPt (s:=s) i l (Fin.last s)) ∈ Y

end Erdos571.Work
