import Submission.ClusterDefs

/-! Requests for internally routed paths, and their exact edge accounts. -/
namespace EG184.Routing
universe u v
variable {V : Type u} {I : Type v}

abbrev wordEdges (p : List V) : Multiset (Sym2 V) := (edges p : Multiset _)
abbrev wordSum (D : Multiset (List V)) := D.bind wordEdges
abbrev Colored (V : Type u) := Col × List V
abbrev coloredSum (P : Multiset (Colored V)) := P.bind (fun cp ↦ wordEdges cp.2)

/-- Terminals as a multiset, for counting demands. -/
def ends (p : List V) : Multiset V := (p.head?.toList ++ p.getLast?.toList : List V)
abbrev coloredEnds (P : Multiset (Colored V)) := P.bind (fun cp ↦ ends cp.2)

/-- A retained main path is nontrivial and avoids its index. -/
def Clean (E : Finset (Sym2 V)) (lab : V → Label) (cp : Colored V) : Prop :=
  path cp.2 ∧ footprint cp.2 ⊆ E ∧ ∀ x ∈ cp.2, (lab x).1 ≠ cp.1

/-- Including `none` when the path is empty avoids arbitrary default vertices. -/
def terminalIn (S : Finset V) (p : List V) : Prop :=
  (∀ x ∈ p.head?, x ∈ S) ∧ (∀ y ∈ p.getLast?, y ∈ S)

/-- At most one request in each core in a single job. -/
structure Job (I : Type v) (V : Type u) where
  col : Col
  raw : Multiset (Sym2 V)
  req : I → Option (V × V)

variable [Fintype I]

def Job.tips (j : Job I V) : Multiset V := ∑ i, match j.req i with
  | none => 0
  | some (x,y) => {x} + {y}

def Job.drawn (j : Job I V) (w : I → List V) : Multiset (Sym2 V) := ∑ i, match j.req i with
  | none => 0
  | some _ => wordEdges (w i)

abbrev labor (J : Multiset (Job I V)) := J.bind Job.raw
abbrev bills (J : Multiset (Job I V)) := J.bind Job.tips

def Local (C : I → Finset V) (lab : V → Label) (c : Col) (i : I) (x y : V) (p : List V) : Prop :=
  between p x y ∧ (∀ z ∈ p, z ∈ C i) ∧ (∀ z ∈ p, z ≠ x → z ≠ y → lab z = (c,true))

structure Ready (C : I → Finset V) (lab : V → Label) (j : Job I V) : Prop where
  terminals : ∀ i x y, j.req i = some (x,y) →
    x ∈ C i ∧ y ∈ C i ∧ lab x ≠ (j.col,true) ∧ lab y ≠ (j.col,true) ∧ x ≠ y
  assemble : ∀ w : I → List V, (∀ i x y, j.req i = some (x,y) → Local C lab j.col i x y (w i)) →
    ∃ D : Multiset (List V), wordSum D = j.raw + j.drawn w ∧ (∀ p ∈ D, good p) ∧ D.card ≤ 2

open scoped Classical in
/-- Available outside the reserved pools, the capped channels and failed-test exceptions. -/
noncomputable def mainNet (E : Finset (Sym2 V)) (C : I → Finset V) (H : I → Col → Finset (Sym2 V))
    (B : Batch I V) (bad : Finset V) :=
  incident E (scope C) \ ((poolEdges H ∪ batchEdges B) ∪ incident E bad)

end EG184.Routing
