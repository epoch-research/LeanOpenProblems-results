import Submission.EGBipartite

/-! Local descriptions of partially settled edge sets, and paths available for joining. -/
namespace EG

noncomputable def logSize (n : ℕ) : ℝ := 1 + Real.log n

def Dense (n m : ℕ) : Prop := (n : ℝ)^2 ≤ m * (logSize n)^4

def weight (V : Finset ℕ) : ℕ := V.card - 1

structure Patch (V : Finset ℕ) (E : Edges) where
  mark : Finset ℕ
  used : Edges
  price : ℕ
  kids : List (Finset ℕ)
  mark_sub : mark ⊆ V
  used_sub : used ⊆ E
  paid : Cost used.val price
  kids_sub : ∀ S ∈ kids, S ⊆ V
  covers : ∀ x y, s(x,y) ∈ E → s(x,y) ∈ used ∨ x ∈ mark ∨ y ∈ mark ∨ ∃ S ∈ kids, x ∈ S ∧ y ∈ S

def DenseSteps : Prop := ∃ C N₀ : ℕ, ∀ (V : Finset ℕ) (E : Edges), Valid V E →
  N₀ ≤ V.card → Dense V.card E.card → ∃ (p : Patch V E) (t : ℕ), 0 < t ∧
    (p.kids.map weight).sum + t ≤ weight V ∧ p.price ≤ C * t ∧ 8 * p.mark.card ≤ t

def SparseSteps : Prop := ∃ C N₀ : ℕ, ∀ (V : Finset ℕ) (E : Edges), Valid V E →
  N₀ ≤ V.card → ¬Dense V.card E.card → ∃ p : Patch V E,
    (∀ S ∈ p.kids, 3*S.card ≤ 2*V.card) ∧ (p.kids.map weight).sum ≤ weight V ∧
    (p.price : ℝ) * (logSize V.card)^2 ≤ C * (V.card : ℝ) ∧
    100 * (p.mark.card : ℝ) * (logSize V.card)^2 ≤ V.card

structure Leg where
  a : ℕ
  mid : List ℕ
  b : ℕ
  deriving DecidableEq

def Leg.word (l : Leg) : List ℕ := l.a :: (l.mid ++ [l.b])
def Leg.edges (l : Leg) : List Edge := chainEdges l.word
def Leg.ends (l : Leg) : List ℕ := [l.a,l.b]

abbrev Batches := List (List Leg)
def jobEdges (bs : Batches) : Multiset Edge := ↑(bs.flatten.flatMap Leg.edges)
def jobEnds (bs : Batches) : List ℕ := bs.flatten.flatMap Leg.ends

def BatchOK (P W : Finset ℕ) (ls : List Leg) : Prop :=
  (ls.flatMap Leg.word).Nodup ∧ ∀ l ∈ ls, l.a ∈ W ∧ l.b ∈ W ∧ ∀ v ∈ l.word, v ∉ P

def crossing (E : Edges) (W H : Finset ℕ) : Edges :=
  open scoped Classical in E.filter (fun e => ∃ x ∈ W, ∃ y ∈ H, e = s(x,y))

/-- A small reservoir P next to a large set W. An exceptional outside set H
can absorb a dense bipartite boundary; the remaining boundary is diffuse. -/
structure Spot (V : Finset ℕ) (E : Edges) (A : ℕ) where
  P : Finset ℕ
  W : Finset ℕ
  H : Finset ℕ
  q : ℕ
  Psub : P ⊆ V
  Wsub : W ⊆ V
  Hsub : H ⊆ V
  PW : Disjoint P W
  HW : Disjoint H W
  HP : Disjoint H P
  qlarge : 10^6 ≤ q
  room : q^1000 ≤ V.card
  Wlarge : V.card ≤ q * W.card
  Psmall : 1000*P.card ≤ W.card
  Hsmall : H.card ≤ A*W.card
  expand : Expands E P ((V.card : ℝ) / q)
  nbrs : ∀ x ∈ W, V.card ≤ q * (neigh E x P).card
  diffuse : cutSize E W (V \ (P ∪ W ∪ H)) * q^30 ≤ V.card^2

end EG
