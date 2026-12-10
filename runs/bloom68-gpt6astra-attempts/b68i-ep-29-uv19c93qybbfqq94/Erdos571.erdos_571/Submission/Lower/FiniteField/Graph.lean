import Submission.Lower.Generic.Polynomials
import Submission.Rooted.Power

/-!
# Polynomial bipartite graphs

The vertices are two labelled copies of `K^b`. An unordered edge is represented
exactly once by its full, part-oriented endpoint tuple, subject to the `a`
polynomial equations. This representation keeps the edge-counting model and the
ordinary simple graph definitionally aligned.
-/

noncomputable section

namespace Submission.Lower.FiniteField

open Erdos571.Rooted
open Submission.Lower.Generic
open scoped BigOperators

variable (F : Graph) {K : Type*} [Field K]

abbrev Vertex := Bool × (Fin F.b → K)

/-- All `a` endpoint polynomials vanish. -/
def EdgeCondition (coeff : Coeff F → K) (z : EndpointCoord F → K) : Prop :=
  ∀ i, polynomialValue F coeff i z = 0

/-- Coordinates of an edge whose first vertex is in the `false` part. -/
def pairPoint (x y : Fin F.b → K) : EndpointCoord F → K :=
  fun j => if j.1 then y j.2 else x j.2

omit [Field K] in
@[simp] theorem pairPoint_false (x y : Fin F.b → K) (j : Fin F.b) :
    pairPoint F x y (false, j) = x j := rfl

omit [Field K] in
@[simp] theorem pairPoint_true (x y : Fin F.b → K) (j : Fin F.b) :
    pairPoint F x y (true, j) = y j := rfl

/-- Distinct tuples yield distinct unordered simple edges. -/
def incidence (coeff : Coeff F → K) :
    Incidence (Vertex F (K := K)) {z : EndpointCoord F → K // EdgeCondition F coeff z} where
  left z := (false, fun j => z.val (false, j))
  right z := (true, fun j => z.val (true, j))
  ne _ h := Bool.false_ne_true (congrArg Prod.fst h)
  unique := by
    intro z w h
    rcases h with ⟨hl, hr⟩ | ⟨hl, _⟩
    · apply Subtype.ext
      funext ⟨s, j⟩
      cases s
      · exact congrFun (congrArg Prod.snd hl) j
      · exact congrFun (congrArg Prod.snd hr) j
    · exact (Bool.false_ne_true (congrArg Prod.fst hl)).elim

/-- The genuine simple bipartite polynomial graph. -/
def graph (coeff : Coeff F → K) : SimpleGraph (Vertex F (K := K)) :=
  (incidence F coeff).graph

theorem graph_bipartite (coeff : Coeff F → K) : (graph F coeff).IsBipartite :=
  (incidence F coeff).bipartite Prod.fst (fun _ => Bool.false_ne_true)

theorem adj_parts {coeff : Coeff F → K} {u v : Vertex F (K := K)}
    (h : (graph F coeff).Adj u v) : u.1 ≠ v.1 := by
  rcases h with ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [incidence]

/-- The ordered-edge equations are exactly adjacency between the two parts. -/
theorem oriented_adj_iff (coeff : Coeff F → K) (x y : Fin F.b → K) :
    (graph F coeff).Adj (false, x) (true, y) ↔
      EdgeCondition F coeff (pairPoint F x y) := by
  constructor
  · rintro ⟨z, ⟨hl, hr⟩ | ⟨hl, _⟩⟩
    · have hz : pairPoint F x y = z.val := by
        funext ⟨s, j⟩
        cases s
        · exact congrFun (congrArg Prod.snd hl) j
        · exact congrFun (congrArg Prod.snd hr) j
      exact hz.symm ▸ z.property
    · exact (Bool.false_ne_true (congrArg Prod.fst hl)).elim
  · intro h
    exact ⟨⟨pairPoint F x y, h⟩, Or.inl ⟨rfl, rfl⟩⟩

theorem equations_of_adj {coeff : Coeff F → K} {u v : Vertex F (K := K)}
    (hu : u.1 = false) (hv : v.1 = true) (h : (graph F coeff).Adj u v) :
    EdgeCondition F coeff (pairPoint F u.2 v.2) := by
  have eu : u = (false, u.2) := Prod.ext hu rfl
  have ev : v = (true, v.2) := Prod.ext hv rfl
  rw [eu, ev] at h
  exact (oriented_adj_iff F coeff u.2 v.2).mp h

omit [Field K] in
@[simp] theorem card_vertex [Fintype K] :
    Fintype.card (Vertex F (K := K)) = 2 * Fintype.card K ^ F.b := by
  simp [Vertex]

open Classical in
/-- No factor of two is lost: each vanishing endpoint tuple is one unordered edge. -/
theorem card_edges [Fintype K] (coeff : Coeff F → K) :
    (graph F coeff).edgeFinset.card =
      Fintype.card {z : EndpointCoord F → K // EdgeCondition F coeff z} := by
  classical
  exact (incidence F coeff).card_edgeFinset

/-- Reverse the two parts of an explicit rooted bipartition. -/
def flip (color : F.Bicoloring) : F.Bicoloring where
  side v := !(color.side v)
  proper e := by simpa using color.proper e

@[simp] theorem flip_side (color : F.Bicoloring) (v : F.Vertex) :
    (flip F color).side v = !(color.side v) := rfl

theorem proper_side (color : F.Bicoloring) {u v : F.Vertex}
    (h : F.toSimpleGraph.Adj u v) : color.side u ≠ color.side v := by
  rcases h with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact color.proper e
  · exact (color.proper e).symm

theorem endpoint_adj (color : F.Bicoloring) (e : F.Edge) :
    F.toSimpleGraph.Adj (endpoint F color e false) (endpoint F color e true) := by
  have h := color.proper e
  cases hl : color.side (F.ends.left e) <;>
    cases hr : color.side (F.ends.right e) <;>
    simp_all [endpoint]
  · exact F.ends.left_adj_right e
  · exact (F.ends.left_adj_right e).symm

/-- Proper Boolean colorings of a connected graph have only two orientations. -/
theorem connected_bool_orientation {W : Type*} {H : SimpleGraph W}
    (hH : H.Connected) (a b : W → Bool)
    (ha : ∀ ⦃x y⦄, H.Adj x y → a x ≠ a y)
    (hb : ∀ ⦃x y⦄, H.Adj x y → b x ≠ b y) :
    (∀ w, b w = a w) ∨ (∀ w, b w = !(a w)) := by
  let z : W := Classical.choice hH.nonempty
  have propagate {x y : W} (p : H.Walk x y) : (b x = a x ↔ b y = a y) := by
    induction p with
    | nil => rfl
    | @cons x y z h p ih =>
      have hx := ha h
      have hy := hb h
      have he : (b x = a x ↔ b y = a y) := by
        cases hax : a x <;> cases hay : a y <;> cases hbx : b x <;> cases hby : b y <;>
          simp_all
      exact he.trans ih
  by_cases hz : b z = a z
  · exact Or.inl fun w => (propagate (Classical.choice (hH z w))).mp hz
  · refine Or.inr fun w => ?_
    have hn : b w ≠ a w := fun he => hz ((propagate (Classical.choice (hH z w))).mpr he)
    cases ha : a w <;> cases hb : b w <;> simp_all

end Submission.Lower.FiniteField
