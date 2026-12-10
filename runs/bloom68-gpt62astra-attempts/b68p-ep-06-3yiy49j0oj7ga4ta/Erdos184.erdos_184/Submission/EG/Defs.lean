import Mathlib

/-! Combinatorial edge partitions on a specified finite vertex set. -/
namespace EG
open scoped Classical

abbrev Edges (V : Type*) := Finset (Sym2 V)
variable {V : Type*} [DecidableEq V]

def On (E : Edges V) (S : Finset V) : Prop :=
  ∀ x y, s(x,y) ∈ E → x ∈ S ∧ y ∈ S ∧ x ≠ y

def induced (E : Edges V) (S : Finset V) : Edges V := E ∩ S.sym2

def adjIn (E : Edges V) (x : V) (S : Finset V) : Finset V := S.filter fun y => s(x,y) ∈ E

def cut (E : Edges V) (A B : Finset V) : ℕ := ∑ x ∈ A, (adjIn E x B).card

def Expands (E : Edges V) (S : Finset V) (g : ℝ) : Prop :=
  ∀ A ⊆ S, g * (min A.card (S \ A).card : ℕ) ≤ (cut E A (S \ A) : ℝ)

def pathEdges (l : List V) : Edges V := (List.zipWith (fun x y => s(x,y)) l l.tail).toFinset

def cycEdges (l : List V) : Edges V := pathEdges (l ++ l.take 1)

def Piece (P : Edges V) : Prop :=
  (∃ x y : V, x ≠ y ∧ P = {s(x,y)}) ∨ (∃ l : List V, l.Nodup ∧ 3 ≤ l.length ∧ P = cycEdges l)

def Decomp (E : Edges V) (k : ℕ) : Prop :=
  ∃ D : Finset (Edges V), (∀ P ∈ D, Piece P) ∧ (D : Set (Edges V)).PairwiseDisjoint id ∧
    D.biUnion id = E ∧ D.card ≤ k

def priced (E : Edges V) (b : ℝ) : Prop := ∃ k : ℕ, Decomp E k ∧ (k : ℝ) ≤ b

/-- Common exponent and potential for the size induction. -/
noncomputable def eps : ℝ := 1/100000
noncomputable def potential (n : ℕ) : ℝ := n - (1/2 : ℝ) * (n : ℝ)^(1-eps/8)

def HerSparse (E : Edges V) (S : Finset V) (n0 : ℕ) : Prop :=
  ∀ A ⊆ S, n0 ≤ A.card → ((induced E A).card : ℝ) ≤ (A.card : ℝ)^(2-eps)

end EG
