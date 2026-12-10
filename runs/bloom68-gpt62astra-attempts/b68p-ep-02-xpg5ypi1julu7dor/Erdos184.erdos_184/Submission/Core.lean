import FormalConjecturesUtil

/-! Finite-edge formulation used in the proof. Vertices are labels in `ℕ`. -/
namespace EG
open scoped Classical

abbrev Edges := Finset (Sym2 ℕ)
abbrev Arcs := Finset (ℕ × ℕ)
def On (E : Edges) (V : Finset ℕ) : Prop := ∀ x y, s(x,y) ∈ E → x ∈ V ∧ y ∈ V ∧ x ≠ y

def links : List ℕ → List (Sym2 ℕ)
  | x :: y :: t => s(x,y) :: links (y :: t)
  | _ => []

inductive Pay : Edges → ℕ → Prop where
  | empty : Pay ∅ 0
  | edge (x y : ℕ) (hne : x ≠ y) : Pay {s(x,y)} 1
  | cycle (x : ℕ) (t : List ℕ) (hn : (x :: t).Nodup) (hl : 2 ≤ t.length) :
      Pay (links ((x :: t) ++ [x])).toFinset 1
  | add {A B : Edges} {k l : ℕ} (disj : Disjoint A B) (ha : Pay A k) (hb : Pay B l) :
      Pay (A ∪ B) (k+l)
  | weaken {A : Edges} {k l : ℕ} (ha : Pay A k) (le : k ≤ l) : Pay A l

def ends (a : ℕ × ℕ) : Sym2 ℕ := s(a.1,a.2)
def outN (A : Arcs) (x : ℕ) := (A.filter fun e => e.1 = x).image Prod.snd

def Orients (A : Arcs) (E : Edges) (T : Finset ℕ) : Prop :=
  (∀ x y, (x,y) ∈ A → x ∈ T ∧ y ∈ T ∧ s(x,y) ∈ E ∧ (y,x) ∉ A) ∧
  ∀ x ∈ T, ∀ y ∈ T, s(x,y) ∈ E → (x,y) ∈ A ∨ (y,x) ∈ A

structure Lists (V : Finset ℕ) (E : Edges) where
  T : Finset ℕ
  d : ℕ → ℕ
  opts : ℕ → Finset ℕ
  A : Arcs
  sub : T ⊆ V
  ori : Orients A E T
  supply : ∀ x ∈ T, ∀ y ∈ opts x, y ∈ V ∧ s(x,y) ∈ E ∧ d y = d x

structure Prepared (V : Finset ℕ) (E : Edges) extends Lists V E where
  large : V.card ≤ 8 * T.card
  avail : ∀ x ∈ T, (opts x).card = d x
  load : ∀ x ∈ T, (outN A x).card ≤ 16 * d x

structure Targets (V : Finset ℕ) (E : Edges) extends Lists V E where
  large : V.card ≤ 16384 * T.card
  avail : ∀ x ∈ T, 7 * d x ≤ 8 * (opts x).card
  blue : ∀ x ∈ T, Disjoint (opts x) T
  load : ∀ x ∈ T, 8 * (outN A x).card ≤ d x

structure Rod where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, Repr
namespace Rod

def verts (p : Rod) : Finset ℕ := {p.a,p.b,p.c}
def tips (p : Rod) : Finset ℕ := {p.a,p.c}
def arcs (p : Rod) : Arcs := {(p.a,p.b),(p.c,p.b)}
def edges (p : Rod) : Edges := {s(p.a,p.b),s(p.c,p.b)}
def level (p : Rod) (d : ℕ → ℕ) := min (d p.a) (d p.c)
end Rod

def rodEdges (P : Finset Rod) : Edges := P.biUnion Rod.edges
def loadAt (P : Finset Rod) (x : ℕ) : ℕ := (P.filter fun p => x ∈ p.tips).card

structure Placed {V E} (t : Targets V E) where
  R : Finset ℕ
  P : Finset Rod
  slot : Rod → ℕ
  sub : R ⊆ t.T
  large : t.T.card ≤ 2 * R.card
  valid : ∀ p ∈ P, p.arcs ⊆ t.A ∧ p.a ≠ p.c
  fresh : (P : Set Rod).PairwiseDisjoint Rod.arcs
  bounded : ∀ p ∈ P, 6 * p.level t.d ≤ slot p ∧ slot p < 12 * p.level t.d
  sep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → slot p = slot q → Disjoint p.verts q.verts
  leftover : ((t.A.filter (fun e => e.1 ∈ R ∧ e.2 ∈ R)) \ P.biUnion Rod.arcs).card ≤ V.card

-- A one-slot routing step, including its cost certificate.
structure Step (P : Finset Rod) (d : ℕ → ℕ) (opts : ℕ → Finset ℕ) (j : ℕ) where
  Q : Finset Rod
  sub : Q ⊆ P
  nonempty : Q.Nonempty
  spend : ℕ → Finset ℕ
  spend_sub : ∀ x, spend x ⊆ opts x
  spend_le : ∀ x, (spend x).card ≤ 2
  spend_at : ∀ x, (spend x).Nonempty → ∃ p ∈ Q, x ∈ p.tips
  F : Edges
  covers : rodEdges Q ⊆ F
  uses : ∀ e ∈ F, e ∈ rodEdges Q ∨ ∃ x y, y ∈ spend x ∧ s(x,y) = e
  k : ℕ
  paid : Pay F k
  charge : (k = 1 ∧ j ≤ 48 * Q.card) ∨
    (k ≤ 3 ∧ ∃ x, (∃ p ∈ Q, x ∈ p.tips) ∧ ∃ S ⊆ opts x, d x ≤ 4*S.card ∧
       ∀ p ∈ P \ Q, ∀ z ∈ p.tips, Disjoint S (opts z))

end EG
