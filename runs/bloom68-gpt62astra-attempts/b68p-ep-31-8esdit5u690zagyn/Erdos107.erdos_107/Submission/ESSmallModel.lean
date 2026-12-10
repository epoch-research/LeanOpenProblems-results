import Mathlib.Data.Finset.Sort

/-! # The rooted rank-three signotope problem

Only entries `s i j k` for `i < j < k` are read. In lexicographic order on
triples of a quadruple, a packet has at most one change of sign. Of its eight
possible words the four of the form `aabb` certify a convex quadruple.
-/

namespace ES107Small

abbrev Table (N : ℕ) := Fin N → Fin N → Fin N → Bool

/-- The eight words `0000,0001,0011,0111,1111,1110,1100,1000`. -/
def Packet (a b c d : Bool) : Prop :=
  (a = b ∧ c = d) ∨ (a ≠ d ∧ b = c)

def Signotope {N : ℕ} (s : Table N) : Prop :=
  ∀ i j k l, i < j → j < k → k < l →
    Packet (s i j k) (s i j l) (s i k l) (s j k l)

/-- The labels start with an extreme point, then go in angular order from it. -/
def Rooted {N : ℕ} (s : Table N) : Prop :=
  ∀ i j k, i.val = 0 → i < j → j < k → s i j k = true

/-- Every four labels of `S` give a packet of the convex kind. -/
def GoodOn {N : ℕ} (s : Table N) (S : Finset (Fin N)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, i < j → j < k → k < l →
    s i j k = s i j l ∧ s i k l = s j k l

/-- A purely finite sufficient condition for the geometric upper bound. -/
def ForcesPolygon (n N : ℕ) : Prop := ∀ s : Table N, Signotope s → Rooted s →
  ∃ S : Finset (Fin N), S.card = n ∧ GoodOn s S

end ES107Small
