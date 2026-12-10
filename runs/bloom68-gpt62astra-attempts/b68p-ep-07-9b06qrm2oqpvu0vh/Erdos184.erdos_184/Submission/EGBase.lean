import FormalConjecturesUtil

/-! # Certificates for partitions of finite edge sets

A certificate is built from single edges and simple cycles by taking unions of
disjoint edge sets. Its numerical index bounds the total number of pieces.
-/

namespace EG

/-- The undirected edges traversed by a cyclic list of vertices. -/
def ring {V : Type*} [DecidableEq V] (l : List V) : Finset (Sym2 V) :=
  ((l.zip (l.rotate 1)).map (fun ab ↦ s(ab.1, ab.2))).toFinset

/-- A certificate with a (not necessarily tight) upper bound on the piece count. -/
inductive Pack {V : Type*} [DecidableEq V] : Finset (Sym2 V) → ℕ → Prop
  | empty : Pack ∅ 0
  | one (e : Sym2 V) : Pack {e} 1
  | cycle (l : List V) (hn : l.Nodup) (hl : 3 ≤ l.length) : Pack (ring l) 1
  | join {E F : Finset (Sym2 V)} {a b : ℕ} (p : Pack E a) (q : Pack F b)
      (h : Disjoint E F) : Pack (E ∪ F) (a+b)
  | mono {E : Finset (Sym2 V)} {a b : ℕ} (p : Pack E a) (h : a ≤ b) : Pack E b

variable {V : Type*} [DecidableEq V]

/-- Every edge is a non-loop and both its endpoints are in the given support. -/
def On (E : Finset (Sym2 V)) (S : Finset V) : Prop :=
  ∀ x y : V, s(x,y) ∈ E → x ∈ S ∧ y ∈ S ∧ x ≠ y

/-- Edges have one end on each shore. The shore sets need not exhaust `V`. -/
def Across (E : Finset (Sym2 V)) (A B : Finset V) : Prop :=
  ∀ x y : V, s(x,y) ∈ E → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)

theorem Pack.singles (E : Finset (Sym2 V)) : Pack E E.card := by
  induction E using Finset.induction_on with
  | empty => simpa using (Pack.empty (V := V))
  | insert e E he ih =>
    simpa [he, Nat.add_comm] using (Pack.one e).join ih (by simpa using he)

end EG
