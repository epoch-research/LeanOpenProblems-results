import FormalConjecturesUtil

namespace EG

abbrev ES (V : Type*) := Finset (Sym2 V)

variable {V : Type*}

def links : List V → List (Sym2 V)
  | a :: b :: rest => s(a,b) :: links (b :: rest)
  | _ => []

def ring : List V → List (Sym2 V)
  | [] => []
  | a :: l => links ((a :: l) ++ [a])

variable [DecidableEq V]

/-- A derivation of an edge partition with at most the given number of pieces. -/
inductive Part : ES V → ℕ → Prop where
  | empty : Part ∅ 0
  | edge (a b : V) (h : a ≠ b) : Part {s(a,b)} 1
  | cycle (w : List V) (hn : w.Nodup) (hl : 3 ≤ w.length) : Part (ring w).toFinset 1
  | union {E F : ES V} {k l : ℕ} : Disjoint E F → Part E k → Part F l → Part (E ∪ F) (k+l)
  | weaken {E : ES V} {k l : ℕ} : Part E k → k ≤ l → Part E l

/-- Simple edges supported on a supplied vertex set. -/
def Good (U : Finset V) (E : ES V) : Prop :=
  ∀ a b : V, s(a,b) ∈ E → a ≠ b ∧ a ∈ U ∧ b ∈ U

def nb (U : Finset V) (E : ES V) (v : V) : Finset V :=
  U.filter (fun x => s(v,x) ∈ E)

def deg (E : ES V) (v : V) : ℕ := (E.filter (fun e => v ∈ e)).card

/-- Edge set internal to a set. -/
def inside (E : ES V) (S : Finset V) : ES V := E.filter fun e => (e : Sym2 V).toFinset ⊆ S

def cuts (U : Finset V) (E : ES V) : Prop :=
  ∃ S : Finset V, S ⊆ U ∧ ∀ a b : V, s(a,b) ∈ E → (a ∈ S ↔ b ∉ S)

/-- Descent count on circular vertex words. -/
def desc [LinearOrder V] (w : List V) : ℕ :=
  (w.zip (w.rotateLeft 2)).countP fun p => decide (p.2 < p.1)

end EG
