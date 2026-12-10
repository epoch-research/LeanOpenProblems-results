import FormalConjecturesUtil

/-! Finite edge sets and certificates for exact cycle/edge partitions. -/
namespace EG
open SimpleGraph
abbrev Ed (V : Type*) := Finset (Sym2 V)

variable {V : Type*} [DecidableEq V]

/-- Consecutive unoriented edges (without automatically closing the list). -/
def links : List V → List (Sym2 V)
  | a :: b :: l => s(a,b) :: links (b::l)
  | _ => []

def ed (l : List V) : Ed V := (links l).toFinset

def Circuit (E : Ed V) : Prop := ∃ (a : V) (l : List V),
  (a :: l).Nodup ∧ 2 ≤ l.length ∧ E = ed ((a :: l) ++ [a])

/-- `Pay E k` certifies that `E` is exactly partitioned for a cost of at most `k`. -/
inductive Pay : Ed V → ℕ → Prop
  | empty : Pay ∅ 0
  | one (e : Sym2 V) : Pay {e} 1
  | cycle {E} (h : Circuit E) : Pay E 1
  | add {E F : Ed V} {a b} : Pay E a → Pay F b → Disjoint E F → Pay (E ∪ F) (a+b)
  | mono {E : Ed V} {a b} : Pay E a → a ≤ b → Pay E b

def On (E : Ed V) (S : Finset V) : Prop := ∀ a b : V, s(a,b) ∈ E → a ∈ S ∧ b ∈ S

def Simple (E : Ed V) : Prop := ∀ a : V, s(a,a) ∉ E

def nbr [Fintype V] (E : Ed V) (x : V) : Finset V := Finset.univ.filter (fun y => s(x,y) ∈ E)

/-- `k` counts only paid pieces; the remaining pieces are simple paths on the listed vertices. -/
inductive Paths : Ed V → ℕ → List (List V) → Prop
  | paid {E k} : Pay E k → Paths E k []
  | cons {E k P} (l : List V) : l.Nodup → 2 ≤ l.length → Disjoint (ed l) E →
      Paths E k P → Paths (ed l ∪ E) k (l :: P)

theorem Pay.singles (E : Ed V) : Pay E E.card := by
  induction E using Finset.induction_on with
  | empty => simpa using (Pay.empty (V := V))
  | @insert e E h ih =>
    simpa [Finset.card_insert_of_notMem h, Nat.add_comm] using
      (Pay.add (Pay.one e) ih (Finset.disjoint_singleton_left.mpr h))

theorem Pay.union_sdiff {E F : Ed V} {k h : ℕ} (hs : F ⊆ E) (p : Pay F k)
    (q : Pay (E \ F) h) : Pay E (k+h) := by
  convert p.add q Finset.disjoint_sdiff using 1
  exact (Finset.union_sdiff_of_subset hs).symm

end EG
