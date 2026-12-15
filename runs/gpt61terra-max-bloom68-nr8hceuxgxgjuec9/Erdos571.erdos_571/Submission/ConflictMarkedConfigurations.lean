import Submission.ConflictMarkedWalkMoment

/-!
# Marked-walk configurations are counted exactly

The weighted incidence sum is the cardinality of a concrete type of
triples: a marked edge, a short walk joining its first endpoint to an
auxiliary vertex, and a long walk joining its second endpoint to that
vertex and conflicting with the marked edge.  Walks may repeat vertices.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571ConflictWalkAverage

open E571ConflictIncidence

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A short walk together with the marked edge condition. -/
abbrev MarkedShort (l : ℕ) (xyz : V × V × V) :=
  {w : KWalk G l // G.Adj xyz.1 xyz.2.1 ∧ endpoints G l w = (xyz.1,xyz.2.2)}

/-- A long walk which starts at the second marked endpoint, ends at the
same auxiliary vertex, and conflicts with the marked edge. -/
abbrev MarkedLong (RE : Sym2 V → Sym2 V → Prop) (k : ℕ) (xyz : V × V × V) :=
  {w : KWalk G k // endpoints G k w = (xyz.2.1,xyz.2.2) ∧
    G.Adj xyz.1 xyz.2.1 ∧ conflictsWalk G RE k xyz.1 xyz.2.1 w}

/-- A concrete marked edge and two walks closing it. -/
abbrev MarkedConfigurations (RE : Sym2 V → Sym2 V → Prop) (l k : ℕ) :=
  Σ xyz : V × V × V, MarkedShort G l xyz × MarkedLong G RE k xyz

/-- The short-walk cardinality equals the eligible first weight. -/
theorem card_markedShort (l : ℕ) (xyz : V × V × V) :
    Fintype.card (MarkedShort G l xyz) =
      eligibleWeight (fun x z => (fromToWalks G l x z).card) G.Adj xyz := by
  classical
  rcases xyz with ⟨x,y,z⟩
  have hc := Fintype.card_subtype
    (fun w : KWalk G l => G.Adj x y ∧ endpoints G l w = (x,z))
  by_cases hxy : G.Adj x y
  · have hset : ((univ : Finset (KWalk G l)).filter
        fun w => G.Adj x y ∧ endpoints G l w = (x,z)) = fromToWalks G l x z := by
      ext w
      simp [fromToWalks, hxy]
    calc
      Fintype.card (MarkedShort G l (x,y,z)) =
          ((univ : Finset (KWalk G l)).filter
            fun w => G.Adj x y ∧ endpoints G l w = (x,z)).card := by convert! hc
      _ = (fromToWalks G l x z).card := congrArg Finset.card hset
      _ = eligibleWeight (fun a c => (fromToWalks G l a c).card) G.Adj (x,y,z) := by
        simp [eligibleWeight, hxy]
  · have hset : ((univ : Finset (KWalk G l)).filter
        fun w => G.Adj x y ∧ endpoints G l w = (x,z)) = ∅ := by
      ext w
      simp [hxy]
    calc
      Fintype.card (MarkedShort G l (x,y,z)) =
          ((univ : Finset (KWalk G l)).filter
            fun w => G.Adj x y ∧ endpoints G l w = (x,z)).card := by convert! hc
      _ = 0 := by rw [hset]; rfl
      _ = eligibleWeight (fun a c => (fromToWalks G l a c).card) G.Adj (x,y,z) := by
        simp [eligibleWeight, hxy]

/-- The long-walk cardinality equals the eligible conflict incidence. -/
theorem card_markedLong (RE : Sym2 V → Sym2 V → Prop) (k : ℕ) (xyz : V × V × V) :
    Fintype.card (MarkedLong G RE k xyz) =
      eligibleIncidence (fromToWalks G k) G.Adj (conflictsWalk G RE k) xyz := by
  classical
  rcases xyz with ⟨x,y,z⟩
  have hc := Fintype.card_subtype (fun w : KWalk G k =>
    endpoints G k w = (y,z) ∧ G.Adj x y ∧ conflictsWalk G RE k x y w)
  have hset : ((univ : Finset (KWalk G k)).filter fun w =>
      endpoints G k w = (y,z) ∧ G.Adj x y ∧ conflictsWalk G RE k x y w) =
      (fromToWalks G k y z).filter (fun w => G.Adj x y ∧ conflictsWalk G RE k x y w) := by
    ext w
    simp [fromToWalks]
  calc
    Fintype.card (MarkedLong G RE k (x,y,z)) =
        ((univ : Finset (KWalk G k)).filter fun w =>
          endpoints G k w = (y,z) ∧ G.Adj x y ∧ conflictsWalk G RE k x y w).card := by convert! hc
    _ = ((fromToWalks G k y z).filter
          (fun w => G.Adj x y ∧ conflictsWalk G RE k x y w)).card := congrArg Finset.card hset
    _ = eligibleIncidence (fromToWalks G k) G.Adj (conflictsWalk G RE k) (x,y,z) := by
      unfold eligibleIncidence incidenceCount
      congr 1
      ext w
      simp

/-- The abstract weighted incidence sum is exactly the number of concrete
marked-walk configurations. -/
theorem markedBadWalks_eq_config_card (RE : Sym2 V → Sym2 V → Prop) (l k : ℕ) :
    markedBadWalks G RE l k = Fintype.card (MarkedConfigurations G RE l k) := by
  classical
  rw [Fintype.card_sigma]
  unfold markedBadWalks weightedIncidence
  apply Finset.sum_congr rfl
  intro xyz hxyz
  rw [Fintype.card_prod]
  rw [card_markedShort, card_markedLong]

end E571ConflictWalkAverage
