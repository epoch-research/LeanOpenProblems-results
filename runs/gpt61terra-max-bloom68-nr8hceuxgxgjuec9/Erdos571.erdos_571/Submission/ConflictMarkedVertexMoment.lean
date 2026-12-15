import Submission.ConflictMarkedConfigurations
import Submission.VertexEdgeConflict

/-!
# Local vertex-conflict and collision moments for marked walks

A marked vertex is bad if it repeats, or conflicts with, any vertex of a
walk on the other side of a marked host edge.  At a fixed host neighbor
center there are at most `(k+1)*(q+1)` such marked vertices.  The resulting
second-moment bound simultaneously counts vertex conflicts and collisions,
and uses only local vertex-conflict boundedness.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571ConflictWalkAverage

open E571VertexEdgeConflict E571ConflictIncidence

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The marked vertex either equals a vertex of the walk or is in the
specified vertex-conflict relation with one. -/
def vertexHitsWalk (RV : V → V → Prop) (k : ℕ) (x : V) (w : KWalk G k) : Prop :=
  ∃ j : Fin (k+1), w.val j = x ∨ RV (w.val j) x

/-- At any fixed center, at most `(k+1)*(q+1)` neighbors hit a fixed
`k`-walk.  The `+1` accounts for equality, separately from conflicts. -/
theorem card_walk_vertex_hit_neighbors_le (RV : V → V → Prop) (q : ℕ)
    (hlocal : LocallyVertexBounded G RV q) (k : ℕ) (w : KWalk G k) (y : V) :
    ((univ : Finset V).filter fun x => G.Adj x y ∧ vertexHitsWalk G RV k x w).card ≤
      (k+1)*(q+1) := by
  classical
  let B (j : Fin (k+1)) : Finset V :=
    {w.val j} ∪ (G.neighborFinset y).filter (RV (w.val j))
  have hB (j : Fin (k+1)) : (B j).card ≤ q+1 := by
    have hb := Finset.card_union_le ({w.val j} : Finset V)
      ((G.neighborFinset y).filter (RV (w.val j)))
    have hc := hlocal (w.val j) y
    simp only [Finset.card_singleton] at hb
    change (({w.val j} : Finset V) ∪ (G.neighborFinset y).filter (RV (w.val j))).card ≤ q+1
    omega
  have hsub : ((univ : Finset V).filter fun x => G.Adj x y ∧ vertexHitsWalk G RV k x w) ⊆
      (univ : Finset (Fin (k+1))).biUnion B := by
    intro x hx
    obtain ⟨_, hadj, j, hhit⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rcases hhit with heq | hrel
    · simp [B, ← heq]
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y x).mpr hadj.symm, hrel⟩
  have hU := Finset.card_biUnion_le_card_mul (univ : Finset (Fin (k+1))) B (q+1)
    (fun j _ => hB j)
  calc
    _ ≤ ((univ : Finset (Fin (k+1))).biUnion B).card := Finset.card_le_card hsub
    _ ≤ (k+1)*(q+1) := by simpa only [Finset.card_univ, Fintype.card_fin] using hU

/-- Weighted number of marked-edge / two-walk configurations with a
vertex conflict or collision between the first endpoint and long walk. -/
noncomputable def markedVertexWalks (RV : V → V → Prop) (l k : ℕ) : ℕ :=
  weightedIncidence (fun x z => (fromToWalks G l x z).card) (fromToWalks G k)
    G.Adj (fun x _y w => vertexHitsWalk G RV k x w)

/-- The local vertex-hit count has the same two-walk second-moment
control as the edge-conflict count. -/
theorem markedVertexWalks_sq_le (RV : V → V → Prop) (q D l k : ℕ)
    (hlocal : LocallyVertexBounded G RV q) (hmax : ∀ v, G.degree v ≤ D) :
    (markedVertexWalks G RV l k)^2 ≤
      D*((k+1)*(q+1)) * totalPairedWalks G l * totalPairedWalks G k := by
  classical
  let A : V → V → ℕ := fun x z => (fromToWalks G l x z).card
  let P : V → V → Finset (KWalk G k) := fromToWalks G k
  let C : V → V → KWalk G k → Prop := fun x _ w => vertexHitsWalk G RV k x w
  have hdeg (x : V) : ((univ : Finset V).filter (G.Adj x)).card ≤ D := by
    have heq : ((univ : Finset V).filter (G.Adj x)) = G.neighborFinset x := by
      ext y
      simp [G.mem_neighborFinset]
    rw [heq, G.card_neighborFinset_eq_degree]
    exact hmax x
  have hconf (y z : V) (w : KWalk G k) (hw : w ∈ P y z) :
      ((univ : Finset V).filter fun x => G.Adj x y ∧ C x y w).card ≤ (k+1)*(q+1) := by
    convert! card_walk_vertex_hit_neighbors_le G RV q hlocal k w y
  have hm : (weightedIncidence A P G.Adj C)^2 ≤
      D*((k+1)*(q+1)) * (∑ x : V, ∑ z : V, (A x z)^2) *
        (∑ y : V, ∑ z : V, (P y z).card^2) := by
    apply weightedIncidence_sq_le A P G.Adj C D ((k+1)*(q+1))
    · intro x
      convert! hdeg x
    · intro y z w hw
      convert! hconf y z w hw
  change (markedVertexWalks G RV l k)^2 ≤
    D*((k+1)*(q+1)) * (∑ x : V, ∑ z : V, (fromToWalks G l x z).card^2) *
      (∑ y : V, ∑ z : V, (fromToWalks G k y z).card^2) at hm
  rw [sum_fromToWalks_sq G l, sum_fromToWalks_sq G k] at hm
  exact hm

/-- The long walk of a concrete vertex-marked configuration. -/
abbrev VertexMarkedLong (RV : V → V → Prop) (k : ℕ) (xyz : V × V × V) :=
  {w : KWalk G k // endpoints G k w = (xyz.2.1,xyz.2.2) ∧
    G.Adj xyz.1 xyz.2.1 ∧ vertexHitsWalk G RV k xyz.1 w}

/-- A concrete marked edge with its short walk and vertex-hitting long walk. -/
abbrev VertexMarkedConfigurations (RV : V → V → Prop) (l k : ℕ) :=
  Σ xyz : V × V × V, MarkedShort G l xyz × VertexMarkedLong G RV k xyz

/-- The long-configuration cardinality equals its incidence weight. -/
theorem card_vertexMarkedLong (RV : V → V → Prop) (k : ℕ) (xyz : V × V × V) :
    Fintype.card (VertexMarkedLong G RV k xyz) =
      eligibleIncidence (fromToWalks G k) G.Adj (fun x _y w => vertexHitsWalk G RV k x w) xyz := by
  classical
  rcases xyz with ⟨x,y,z⟩
  have hc := Fintype.card_subtype (fun w : KWalk G k =>
    endpoints G k w = (y,z) ∧ G.Adj x y ∧ vertexHitsWalk G RV k x w)
  have hset : ((univ : Finset (KWalk G k)).filter fun w =>
      endpoints G k w = (y,z) ∧ G.Adj x y ∧ vertexHitsWalk G RV k x w) =
      (fromToWalks G k y z).filter (fun w => G.Adj x y ∧ vertexHitsWalk G RV k x w) := by
    ext w
    simp [fromToWalks]
  calc
    Fintype.card (VertexMarkedLong G RV k (x,y,z)) =
        ((univ : Finset (KWalk G k)).filter fun w =>
          endpoints G k w = (y,z) ∧ G.Adj x y ∧ vertexHitsWalk G RV k x w).card := by convert! hc
    _ = ((fromToWalks G k y z).filter
          (fun w => G.Adj x y ∧ vertexHitsWalk G RV k x w)).card := congrArg Finset.card hset
    _ = eligibleIncidence (fromToWalks G k) G.Adj
          (fun x _y w => vertexHitsWalk G RV k x w) (x,y,z) := by
      unfold eligibleIncidence incidenceCount
      congr 1
      ext w
      simp

/-- The weighted vertex-hit sum is exactly the concrete configuration
count, including all repeated-vertex walks. -/
theorem markedVertexWalks_eq_config_card (RV : V → V → Prop) (l k : ℕ) :
    markedVertexWalks G RV l k = Fintype.card (VertexMarkedConfigurations G RV l k) := by
  classical
  rw [Fintype.card_sigma]
  unfold markedVertexWalks weightedIncidence
  apply Finset.sum_congr rfl
  intro xyz hxyz
  rw [Fintype.card_prod]
  rw [card_markedShort, card_vertexMarkedLong]

end E571ConflictWalkAverage
