import FormalConjecturesUtil

/-! # Simple paths as vertex words and their edge and endpoint multisets -/

namespace EGPath
variable {V : Type*}
/-- Undirected edge multiset of a word of vertices. -/
def edgeBag : List V → Multiset (Sym2 V)
  | a :: b :: t => {s(a,b)} + edgeBag (b::t)
  | _ => 0

/-- Both end occurrences, including twice the vertex in a singleton path. -/
def endBag (p : List V) : Multiset V := ↑(p.head?.toList ++ p.getLast?.toList)

def merge (u : V) (a b : List V) := a.reverse ++ u :: b

def headBag (a : List V) : Multiset V := ↑a.head?.toList

def flip (c : Bool) (a : List V) := if c then a.reverse else a

def Simple (l : List V) := l ≠ [] ∧ l.Nodup

def edgeSum {I : Type*} [Fintype I] (p : I → List V) := ∑ i, edgeBag (p i)

def endSum {I : Type*} [Fintype I] (p : I → List V) := ∑ i, endBag (p i)

def points {I : Type*} [Fintype I] (x : I → V) : Multiset V := ∑ i, {x i}

def spokes {I : Type*} [Fintype I] (u : V) (x : I → V) : Multiset (Sym2 V) :=
  ∑ i, {s(u,x i)}

def Wing {A : Type*} (a : A → Bool → List V) := {z : A × Bool // a z.1 z.2 ≠ []}
noncomputable instance {A : Type*} [Fintype A] (a : A → Bool → List V) : Fintype (Wing a) :=
  open scoped Classical in show Fintype {z : A × Bool // a z.1 z.2 ≠ []} from inferInstance

def near {A : Type*} {a : A → Bool → List V} (z : Wing a) : V :=
  (a z.1.1 z.1.2).head z.2

def far {A : Type*} {a : A → Bool → List V} (z : Wing a) : V :=
  (a z.1.1 z.1.2).getLast z.2

def changed {A : Type*} {a : A → Bool → List V} (f : Wing a → Bool) (z : Wing a) :=
  if f z then far z else near z

noncomputable def flipWing {A : Type*} (a : A → Bool → List V) (f : Wing a → Bool) (i : A) (b : Bool) :=
  open scoped Classical in if h : a i b ≠ [] then flip (f ⟨(i,b),h⟩) (a i b) else []

def hits {A : Type*} (u : V) (a : A → Bool → List V) (i : A) := merge u (a i false) (a i true)

/-- Nontrivial vertex-simple walk for the public path-decomposition interface. -/
structure Path (G : SimpleGraph V) where
  x : V
  y : V
  w : G.Walk x y
  isPath : w.IsPath
  ne : x ≠ y

/-- Pivot positivity is not needed; only the labels of its neighbors need old ends. -/
def CanInsertAt (I V : Type*) [Fintype I] : Prop := ∀ (p : I → List V) (u v : V),
  (∀ i, Simple (p i)) → (edgeSum p).Nodup → u ≠ v → s(u,v) ∉ edgeSum p →
  (∀ x, x ≠ u → x ∈ endSum p) → ∃ q : I → List V, (∀ i, Simple (q i)) ∧
    edgeSum q = {s(u,v)} + edgeSum p ∧ endSum q + {v} = endSum p + {u}
end EGPath
