import Submission.ConflictIncidenceMoment
import Submission.ConflictWalkAveraging

/-!
# A local-conflict moment bound for marked paired walks

A marked edge `xy`, an `l`-walk from `x` to `z`, and a `k`-walk from `y`
to `z` form a closed walk of length `l+k+1`.  We count those triples for
which the marked edge conflicts with an edge of the `k`-walk.  A
Cauchy--Schwarz/second-moment argument controls this count using only the
local conflict bound and a maximum-degree bound.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571ConflictWalkAverage

open E571EdgeConflict E571ConflictFiberAverage E571ConflictIncidence

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The physical edge used at a given step of a homomorphic walk. -/
def walkEdge (k : ℕ) (w : KWalk G k) (j : Fin k) : Sym2 V :=
  s(w.val ⟨j.val, by have := j.isLt; omega⟩,
    w.val ⟨j.val+1, by have := j.isLt; omega⟩)

/-- Every step of a graph walk is a physical host edge. -/
theorem walkEdge_mem (k : ℕ) (w : KWalk G k) (j : Fin k) : walkEdge G k w j ∈ G.edgeSet := by
  apply (G.mem_edgeSet).mpr
  apply w.property
  rw [pathGraph_adj]
  left
  rfl

/-- The marked physical edge conflicts with some edge of a given walk.
The relation is applied in the order shown; no symmetry is assumed. -/
def conflictsWalk (RE : Sym2 V → Sym2 V → Prop) (k : ℕ) (x y : V) (w : KWalk G k) : Prop :=
  ∃ j : Fin k, RE (walkEdge G k w j) s(x,y)

/-- For a fixed `k`-walk and center `y`, at most `k*q` neighbors `x`
have a marked edge conflicting with one of the walk's edges. -/
theorem card_walk_conflict_neighbors_le (RE : Sym2 V → Sym2 V → Prop) (q : ℕ)
    (hlocal : LocallyBounded G RE q) (k : ℕ) (w : KWalk G k) (y : V) :
    ((univ : Finset V).filter fun x => G.Adj x y ∧ conflictsWalk G RE k x y w).card ≤ k*q := by
  classical
  let B (j : Fin k) : Finset V :=
    (G.neighborFinset y).filter fun x => RE (walkEdge G k w j) s(y,x)
  have hB (j : Fin k) : (B j).card ≤ q := hlocal (walkEdge G k w j) (walkEdge_mem G k w j) y
  have hsub : ((univ : Finset V).filter fun x => G.Adj x y ∧ conflictsWalk G RE k x y w) ⊆
      (univ : Finset (Fin k)).biUnion B := by
    intro x hx
    obtain ⟨_, hadj, j, hrel⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact (G.mem_neighborFinset y x).mpr hadj.symm
    · rw [show s(y,x) = s(x,y) from Sym2.eq_swap]
      exact hrel
  have hU := Finset.card_biUnion_le_card_mul (univ : Finset (Fin k)) B q (fun j _ => hB j)
  calc
    _ ≤ ((univ : Finset (Fin k)).biUnion B).card := Finset.card_le_card hsub
    _ ≤ k*q := by simpa only [Finset.card_univ, Fintype.card_fin] using hU

/-- The finite set of `k`-walks with the specified ordered endpoints. -/
noncomputable def fromToWalks (k : ℕ) (x y : V) : Finset (KWalk G k) :=
  univ.filter fun w => endpoints G k w = (x,y)

/-- Its cardinality is exactly the cardinality of the corresponding fiber. -/
theorem card_fromToWalks (k : ℕ) (x y : V) :
    (fromToWalks G k x y).card = Fintype.card (Fiber (endpoints G k) (x,y)) := by
  classical
  have h := (Fintype.card_subtype (fun w : KWalk G k => endpoints G k w = (x,y))).symm
  convert! h

private theorem card_instance_independent {α : Type*} (i j : Fintype α) :
    @Fintype.card α i = @Fintype.card α j := by
  have h : i = j := Subsingleton.elim _ _
  cases h
  rfl

set_option maxHeartbeats 1000000 in
/-- The squared endpoint-fiber sizes sum to the paired-walk count. -/
theorem sum_fromToWalks_sq (k : ℕ) :
    (∑ x : V, ∑ y : V, (fromToWalks G k x y).card^2) = totalPairedWalks G k := by
  classical
  unfold totalPairedWalks totalPairs
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [card_fromToWalks]
  congr 1
  apply card_instance_independent

/-- Number of marked edge / two-walk triples for which the marked edge
conflicts with an edge of the `k`-walk.  The auxiliary `l`-walk joins the
other two endpoints. -/
noncomputable def markedBadWalks (RE : Sym2 V → Sym2 V → Prop) (l k : ℕ) : ℕ :=
  weightedIncidence (fun x z => (fromToWalks G l x z).card) (fromToWalks G k)
    G.Adj (conflictsWalk G RE k)

/-- Main local-conflict marked-walk estimate.  Here `D` is only a bound on
host vertex degrees; the relation itself is only locally `q`-bounded.
The two factors on the right are actual equal-endpoint walk-pair counts. -/
theorem markedBadWalks_sq_le (RE : Sym2 V → Sym2 V → Prop) (q D l k : ℕ)
    (hlocal : LocallyBounded G RE q) (hmax : ∀ v, G.degree v ≤ D) :
    (markedBadWalks G RE l k)^2 ≤
      D*(k*q) * totalPairedWalks G l * totalPairedWalks G k := by
  classical
  let A : V → V → ℕ := fun x z => (fromToWalks G l x z).card
  let P : V → V → Finset (KWalk G k) := fromToWalks G k
  let C := conflictsWalk G RE k
  have hdeg (x : V) : ((univ : Finset V).filter (G.Adj x)).card ≤ D := by
    have heq : ((univ : Finset V).filter (G.Adj x)) = G.neighborFinset x := by
      ext y
      simp [G.mem_neighborFinset]
    rw [heq, G.card_neighborFinset_eq_degree]
    exact hmax x
  have hconf (y z : V) (w : KWalk G k) (hw : w ∈ P y z) :
      ((univ : Finset V).filter fun x => G.Adj x y ∧ C x y w).card ≤ k*q := by
    convert! card_walk_conflict_neighbors_le G RE q hlocal k w y
  have hm : (weightedIncidence A P G.Adj C)^2 ≤
      D*(k*q) * (∑ x : V, ∑ z : V, (A x z)^2) *
        (∑ y : V, ∑ z : V, (P y z).card^2) := by
    apply weightedIncidence_sq_le A P G.Adj C D (k*q)
    · intro x
      convert! hdeg x
    · intro y z w hw
      convert! hconf y z w hw
  change (markedBadWalks G RE l k)^2 ≤
    D*(k*q) * (∑ x : V, ∑ z : V, (fromToWalks G l x z).card^2) *
      (∑ y : V, ∑ z : V, (fromToWalks G k y z).card^2) at hm
  rw [sum_fromToWalks_sq G l, sum_fromToWalks_sq G k] at hm
  exact hm

end E571ConflictWalkAverage
