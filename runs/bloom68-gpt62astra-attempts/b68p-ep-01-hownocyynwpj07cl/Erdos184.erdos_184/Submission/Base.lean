import FormalConjecturesUtil

/-! Finite edge sets on natural-number labels and certificates for their decomposition. -/

namespace EG184

abbrev Edge := Sym2 ℕ
abbrev Edges := Finset Edge

/-- A finite loopless edge set supported on `V`. -/
def On (E : Edges) (V : Finset ℕ) : Prop :=
  ∀ x y : ℕ, s(x,y) ∈ E → x ∈ V ∧ y ∈ V ∧ x ≠ y

noncomputable def nb (E : Edges) (v : ℕ) : Finset ℕ :=
  open scoped Classical in (E.biUnion Sym2.toFinset).filter (fun w => s(v,w) ∈ E)
noncomputable def deg (E : Edges) (v : ℕ) := (nb E v).card

@[simp] lemma mem_nb {E : Edges} {v w : ℕ} : w ∈ nb E v ↔ s(v,w) ∈ E := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  exact Finset.mem_biUnion.mpr ⟨_,h,by simp⟩

def pathEdges : List ℕ → Edges
  | x :: y :: l => insert s(x,y) (pathEdges (y :: l))
  | _ => ∅

def cycleEdges (l : List ℕ) : Edges := pathEdges (l ++ l.take 1)

inductive Sol : Edges → ℕ → Prop
  | empty : Sol ∅ 0
  | edge (x y : ℕ) (hne : x ≠ y) : Sol {s(x,y)} 1
  | cycle (l : List ℕ) (hd : l.Nodup) (hl : 3 ≤ l.length) : Sol (cycleEdges l) 1
  | join {A B : Edges} {a b : ℕ} (h : Disjoint A B) (ha : Sol A a) (hb : Sol B b) :
      Sol (A ∪ B) (a + b)
  | mono {E : Edges} {a b : ℕ} (h : a ≤ b) (ha : Sol E a) : Sol E b

/-- Bounded path decomposition, with a bound also on the number of paths terminating at a vertex. -/
structure PathPack (E : Edges) (V : Finset ℕ) (k : ℕ) where
  paths : Finset (List ℕ)
  card_le : paths.card ≤ k * V.card
  simple : ∀ p ∈ paths, p.Nodup
  nontriv : ∀ p ∈ paths, 2 ≤ p.length
  supported : ∀ p ∈ paths, p.toFinset ⊆ V
  cover : paths.biUnion pathEdges = E
  disj : (paths : Set (List ℕ)).PairwiseDisjoint pathEdges
  ends : ∀ x, (paths.filter (fun p => p.head? = some x ∨ p.getLast? = some x)).card ≤ k

/-- A graph carried by a bipartite cut. -/
def Bip (E : Edges) (V : Finset ℕ) : Prop := ∃ S : Finset ℕ, S ⊆ V ∧
  ∀ x y : ℕ, s(x,y) ∈ E → (x ∈ S ↔ y ∉ S)

end EG184
