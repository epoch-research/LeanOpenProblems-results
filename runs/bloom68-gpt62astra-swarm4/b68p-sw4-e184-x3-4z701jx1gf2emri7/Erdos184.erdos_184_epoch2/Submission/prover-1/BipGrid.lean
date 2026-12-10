import Submission.BipRealize

namespace Erdos184.Bip
variable {A B I : Type*}

/-- Multiset of grid edges represented by an alternating closed trail. -/
def gridEdges (L : List (A × B)) : Multiset (A × B) :=
  (L : Multiset _) + (cyclicGridBlue L : Multiset _)

/-- A simple alternating grid cycle. -/
def gridSimple (L : List (A × B)) : Prop :=
  2 ≤ L.length ∧ (L.map Prod.fst).Nodup ∧ (L.map Prod.snd).Nodup

/-- The local descent in running order, evaluated either on the row rank or column rank. -/
def stepCost {α : Type*} [LT α] [DecidableLT α] (x y : α) : ℕ := if y < x then 1 else 0

/-- Winding on one of the two bipartite classes. -/
def loopCost {α : Type*} [LT α] [DecidableLT α] (L : List α) : ℕ :=
  (List.zipWith stepCost L (L.rotate 1)).sum

/-- Number of descents on the alternating closed trail, counting both particle classes. -/
def gridWind [LinearOrder A] [LinearOrder B] (L : List (A × B)) : ℕ :=
  loopCost (L.map Prod.fst) + loopCost (L.map Prod.snd)
end Erdos184.Bip
