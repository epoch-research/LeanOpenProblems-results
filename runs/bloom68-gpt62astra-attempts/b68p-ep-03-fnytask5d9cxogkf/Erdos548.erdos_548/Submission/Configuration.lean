import FormalConjecturesUtil

/-! # Ordered configurations for growing a tree in a host graph

The bins at a role contain vertices that have been tested against the image of that role and
rejected. Each bin is itself ordered. The free list supplies any subsequent tests. In the
two-list count there is also a reserve list, not used by the tests. The multiset identity
accounts for every host vertex exactly once, whether occupied, rejected, free, or in reserve.
-/

namespace Erdos548.Count

variable {R V : Type*} [Fintype R] [Fintype V] [Inhabited V]

/-- Data of a configuration on `S`, with `q v` rejection bins at `v`. -/
@[ext]
structure Config (T : SimpleGraph R) (G : SimpleGraph V) (S : Finset R) (q : R → ℕ)
    (two : Bool) where
  img : R → V
  bins : R → List (List V)
  free : List V
  rest : List V
  inactive : ∀ v, v ∉ S → img v = default
  lengths : ∀ v, (bins v).length = q v
  closed : two = false → rest = []
  adj : ∀ v ∈ S, ∀ w ∈ S, T.Adj v w → G.Adj (img v) (img w)
  avoid : ∀ v, ∀ l ∈ bins v, ∀ a ∈ l, ¬ G.Adj (img v) a
  full : S.val.map img + (∑ v, ((bins v).flatten : Multiset V)) +
    (free : Multiset V) + (rest : Multiset V) = Finset.univ.val

/-- The current free list contains a possible extension at `p`. -/
def Hit {T : SimpleGraph R} {G : SimpleGraph V} {S : Finset R} {q : R → ℕ} {two : Bool}
    (c : Config T G S q two) (p : R) : Prop := ∃ a ∈ c.free, G.Adj (c.img p) a

/-- One additional rejection bin at `p`. -/
def bump [DecidableEq R] (q : R → ℕ) (p : R) : R → ℕ := Function.update q p (q p + 1)

end Erdos548.Count
