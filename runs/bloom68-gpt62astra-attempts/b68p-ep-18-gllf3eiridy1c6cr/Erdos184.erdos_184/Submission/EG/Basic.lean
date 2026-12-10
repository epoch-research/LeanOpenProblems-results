import FormalConjecturesUtil

/-! Finite edge sets on a common supply of labels, so that cutting, gluing and changing
labels do not introduce dependent graph or vertex types into the recursion. -/
namespace EG
open scoped Classical
abbrev Vs := Finset ℕ
abbrev Ed := Finset (Sym2 ℕ)

def On (V : Vs) (E : Ed) : Prop :=
  ∀ x y : ℕ, s(x,y) ∈ E → x ∈ V ∧ y ∈ V ∧ x ≠ y

noncomputable def cross (E : Ed) (X Y : Vs) : Ed :=
  E.filter fun e => ∃ x ∈ X, ∃ y ∈ Y, e = s(x,y)

noncomputable def inside (E : Ed) (X : Vs) : Ed := cross E X X
noncomputable def nbr (E : Ed) (V : Vs) (x : ℕ) : Vs := V.filter fun y => s(x,y) ∈ E

/-- Robust vertex/edge expansion; `b` is the denominator of the forbidden fraction. -/
def Robust (V : Vs) (E : Ed) (b s : ℕ) : Prop :=
  ∀ S ⊆ V, 0 < S.card → 2 * S.card ≤ V.card → ∀ Z ⊆ V \ S,
    b * Z.card < S.card → s * S.card ≤ (cross E S (V \ (S ∪ Z))).card

/-- Binary size parameter for the thresholds. -/
def lg (n : ℕ) := n.log2 + 1

def pedges : List ℕ → Ed
  | [] | [_] => ∅
  | x::y::l => insert s(x,y) (pedges (y::l))

def IsPath (V : Vs) (E : Ed) (x y : ℕ) (l : List ℕ) : Prop :=
  l.head? = some x ∧ l.getLast? = some y ∧ l.Nodup ∧ l.toFinset ⊆ V ∧ pedges l ⊆ E

def Piece (e : Ed) : Prop := e.card = 1 ∨ ∃ (x : ℕ) (l : List ℕ),
    (x::l).Nodup ∧ 2 ≤ l.length ∧ e = pedges ((x::l) ++ [x])

/-- An upper bound, represented by a finite edge partition. -/
def Covers (E : Ed) (k : ℕ) : Prop := ∃ D : Finset Ed,
  (∀ e ∈ D, Piece e) ∧ (D : Set Ed).PairwiseDisjoint id ∧ D.biUnion id = E ∧ D.card ≤ k

/-- `i` indexes the demands; this lets the same ordered pair occur with multiplicity. -/
def Load {ι : Type*} (I : Finset ι) (x y : ι → ℕ) (v : ℕ) : ℕ :=
  open scoped Classical in (I.filter fun i => x i = v).card + (I.filter fun i => y i = v).card

def Routes {ι : Type*} (V : Vs) (E : Ed) (I : Finset ι) (x y : ι → ℕ) : Prop :=
  ∃ l : ι → List ℕ, (∀ i ∈ I, IsPath V E (x i) (y i) (l i)) ∧
    (I : Set ι).PairwiseDisjoint (fun i => pedges (l i))

/-- An indexed edge-disjoint list of simple paths with few terminal occurrences. -/
def PathPartition (V : Vs) (E : Ed) : Prop :=
  ∃ I : Finset ℕ, ∃ x y : ℕ → ℕ, ∃ l : ℕ → List ℕ,
    (∀ i ∈ I, IsPath V E (x i) (y i) (l i) ∧ x i ≠ y i) ∧
    (I : Set ℕ).PairwiseDisjoint (fun i => pedges (l i)) ∧
    I.biUnion (fun i => pedges (l i)) = E ∧ I.card ≤ V.card ∧ ∀ v, Load I x y v ≤ 2

end EG
