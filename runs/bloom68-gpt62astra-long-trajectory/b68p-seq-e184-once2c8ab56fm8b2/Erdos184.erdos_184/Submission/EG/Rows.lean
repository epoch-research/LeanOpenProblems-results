import Submission.EG.Basic

/-! Templates for simple cycles: disjoint oriented path segments, with consecutive
ends in a common class. The missing links will run through a reserved vertex set. -/

namespace EG

abbrev Row := List (List ℕ)

def Joined (f : ℕ → ℕ) (r : Row) : Prop :=
  (r ++ r.take 1).IsChain fun p q => f (p.getLastD 0) = f (q.headD 0)

def unitEdges (rs : List Row) : Edges := (rs.flatten.map edgesOf).foldr (· ∪ ·) ∅

def endsList (l : List ℕ) : List ℕ := l.head?.toList ++ l.getLast?.toList

def rowLoad (rs : List Row) (v : ℕ) : ℕ := (rs.flatten.flatMap endsList).count v

structure RowsOK (rs : List Row) (T : Finset ℕ) (f : ℕ → ℕ) (E : Edges) (m d : ℕ) : Prop where
  valid : ∀ r ∈ rs, r ≠ [] ∧ r.flatten.Nodup ∧ Joined f r ∧ r.length ≤ m ∧
    ∀ p ∈ r, 2 ≤ p.length ∧ p.toFinset ⊆ T
  disj : (rs.flatten.map edgesOf).Pairwise Disjoint
  sub : unitEdges rs ⊆ E
  load : ∀ v, rowLoad rs v ≤ d

def between (f : ℕ → ℕ) (i j : ℕ) (E : Edges) : Edges :=
  E.filter fun e => edge (f e.1) (f e.2) = edge i j

/-- Class pairs which have many private supply edges among the reserved ports. -/
def coarse (M : ℕ) (f : ℕ → ℕ) (R : Finset ℕ) (E : Edges) : SimpleGraph ℕ where
  Adj i j := i ≠ j ∧ M ≤ (between f i j (inside R E)).card
  symm := ⟨fun i j h => ⟨Ne.symm h.1, by simpa only [between, edge_comm j i] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end EG
