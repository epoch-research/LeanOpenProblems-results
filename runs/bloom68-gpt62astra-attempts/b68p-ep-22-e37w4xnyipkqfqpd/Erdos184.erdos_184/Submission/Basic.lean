import Submission.Witness

namespace EG
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

abbrev Edges (V : Type*) := Finset (Sym2 V)
/-- The vertices and loop-free edge condition in one predicate. -/
def On (E : Edges V) (S : Finset V) : Prop :=
  ∀ x y, s(x,y) ∈ E → x ∈ S ∧ y ∈ S ∧ x ≠ y

def nb (E : Edges V) (S : Finset V) (x : V) : Finset V :=
  S.filter fun y => s(x,y) ∈ E

abbrev sz := @ElementaryBucketSampling.sz
abbrev Cut (E : Edges V) (S : Finset V) (α t : ℝ) :=
  ElementaryBucketSampling.CutOn (nb E S) S α t

def pedges (l : List V) : Edges V :=
  (l.zipWith (fun x y => s(x,y)) l.tail).toFinset

def PathIn (E : Edges V) (S : Finset V) (x y : V) (l : List V) : Prop :=
  l.head? = some x ∧ l.getLast? = some y ∧ l.Nodup ∧ l.toFinset ⊆ S ∧ pedges l ⊆ E

def Good (P : Edges V) : Prop :=
  P.card = 1 ∨ ∃ (x : V) (l : List V), (x::l).Nodup ∧ 2 ≤ l.length ∧
    P = pedges (x :: (l ++ [x]))

def Parts (E : Edges V) (k : ℝ) : Prop :=
  ∃ D : Finset (Edges V), (∀ P ∈ D, Good P) ∧ (D:Set (Edges V)).PairwiseDisjoint id ∧
    D.biUnion id = E ∧ (D.card : ℝ) ≤ k

def Router (E : Edges V) (Q : Finset V) (D : ℕ) : Prop :=
  ∀ (I : Finset ℕ) (a b : ℕ → V), (∀ i ∈ I, a i ∈ Q ∧ b i ∈ Q) →
    (∀ x ∈ Q, (I.filter fun i => a i = x).card + (I.filter fun i => b i = x).card ≤ D) →
    ∃ f : ℕ → List V, (∀ i ∈ I, PathIn E Q (a i) (b i) (f i)) ∧
      (I : Set ℕ).PairwiseDisjoint (fun i => pedges (f i))

end
end EG
