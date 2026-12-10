import FormalConjecturesUtil

/-! Decorated tree arrangements for the Erdős–Sós edge bound. -/

noncomputable section
open scoped BigOperators Classical

namespace Queue548
open SimpleGraph
universe u v
variable {A : Type u} {V : Type v}

/-- Number of non-parent ports of a vertex of a nontrivial tree. -/
def slots (T : SimpleGraph A) (p : A) : ℕ := (T.neighborSet p).ncard - 1

/-- The inventory of a decorated injection. -/
def inventory [Fintype A] (T : SimpleGraph A) (f : A → V)
    (skip : (p : A) → Fin (slots T p) → List V) (U Z : List V) : Multiset V :=
  (∑ p, ({f p} : Multiset V)) + (∑ p, ∑ i, (skip p i : Multiset V)) +
    (U : Multiset V) + (Z : Multiset V)

/-- An embedding with a list of skipped non-neighbors at each port and two reserves. -/
@[ext] structure Arr [Fintype A] [Fintype V] (T : SimpleGraph A) (G : SimpleGraph V) where
  f : T.Copy G
  skip : (p : A) → Fin (slots T p) → List V
  U : List V
  Z : List V
  notAdj : ∀ (p : A) i, ∀ w ∈ skip p i, ¬G.Adj (f p) w
  inv : inventory T f skip U Z = Finset.univ.val

/-- The first reserve has no candidate for extending at `p`. -/
def Bad [Fintype A] [Fintype V] {T : SimpleGraph A} {G : SimpleGraph V}
    (p : A) (s : Arr T G) : Prop := ∀ w ∈ s.U, ¬G.Adj (s.f p) w

/-- Linearly ordered permutation of the whole host. -/
abbrev Word (V : Type v) [Fintype V] := {L : List V // (L : Multiset V) = Finset.univ.val}

/-- A rooted order of the tree vertices, with all parents available during decoding. -/
structure Rooting (T : SimpleGraph A) (r : A) where
  dad : A → A
  kids : List A
  nodup : kids.Nodup
  mem_kids : ∀ z : A, z ∈ kids ↔ z ≠ r
  edge : ∀ z : A, z ≠ r → T.Adj (dad z) z
  earlier : ∀ z : A, z ≠ r → dad z = r ∨ kids.idxOf (dad z) < kids.idxOf z
  card_children : ∀ p : A, Nat.card {z : A // z ≠ r ∧ dad z = p} =
    slots T p + (if p = r then 1 else 0)

end Queue548
