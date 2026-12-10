import FormalConjecturesUtil

/-!
# Affine incidence graphs for the two-by-two forbidden bipartite graph

Points `(x,y)` and nonvertical lines `(a,b)` form the two parts; incidence is
`y = a*x + b`. Over a finite field of cardinality `q`, the graph has `2*q^2`
vertices and `q^3` edges, and has no copy of the complete bipartite graph with
two vertices in each part.
-/

namespace Erdos714BaseCase

open SimpleGraph

/-- Every rectangle of adjacencies has a repeated vertex on one side. -/
def HasNoRectangle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c d : V⦄, G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d →
    a = b ∨ c = d

/-- The rectangle condition excludes even non-induced copies of `K₂,₂`. -/
theorem HasNoRectangle.free {V : Type*} {G : SimpleGraph V}
    (h : HasNoRectangle G) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free G := by
  rintro ⟨f⟩
  have hf (i j : Fin 2) : G.Adj (f (.inl i)) (f (.inr j)) :=
    f.toHom.map_rel (by simp [completeBipartiteGraph])
  rcases h (hf 0 0) (hf 0 1) (hf 1 0) (hf 1 1) with heq | heq
  · have := f.injective heq
    simp at this
  · have := f.injective heq
    simp at this

namespace AffineIncidence

variable (K : Type*) [Field K]

/-- The two copies of the affine plane represent points and nonvertical lines. -/
abbrev Vertex := (K × K) ⊕ (K × K)

/-- Incidence between points and nonvertical affine lines. -/
def graph : SimpleGraph (Vertex K) where
  Adj v w := match v, w with
    | .inl p, .inr l => p.2 = l.1 * p.1 + l.2
    | .inr l, .inl p => p.2 = l.1 * p.1 + l.2
    | _, _ => False
  symm.symm := by rintro (p | l) (p' | l') <;> simp
  loopless.irrefl := by rintro (p | l) <;> simp

instance [DecidableEq K] : DecidableRel (graph K).Adj := by
  intro v w
  cases v <;> cases w <;> dsimp [graph] <;> infer_instance

variable {K}

/-- Two distinct points cannot lie on two distinct nonvertical lines. -/
theorem incidence_rectangle (p q l m : K × K)
    (hpl : p.2 = l.1 * p.1 + l.2) (hpm : p.2 = m.1 * p.1 + m.2)
    (hql : q.2 = l.1 * q.1 + l.2) (hqm : q.2 = m.1 * q.1 + m.2) :
    p = q ∨ l = m := by
  have hm : (l.1 - m.1) * (p.1 - q.1) = 0 := by
    linear_combination -hpl + hpm + hql - hqm
  rcases mul_eq_zero.mp hm with h | h
  · right
    have hfst : l.1 = m.1 := sub_eq_zero.mp h
    apply Prod.ext hfst
    rw [hfst] at hpl
    linear_combination -hpl + hpm
  · left
    have hfst : p.1 = q.1 := sub_eq_zero.mp h
    apply Prod.ext hfst
    rw [hfst] at hpl
    linear_combination hpl - hql

variable (K)

/-- This excludes rectangles in either orientation of the bipartition. -/
theorem noRectangle : HasNoRectangle (graph K) := by
  intro a b c d hac had hbc hbd
  rcases a with a | a <;> rcases b with b | b <;>
    rcases c with c | c <;> rcases d with d | d
  all_goals simp only [graph] at hac had hbc hbd
  · rcases incidence_rectangle a b c d hac had hbc hbd with h | h
    · exact Or.inl (congrArg Sum.inl h)
    · exact Or.inr (congrArg Sum.inr h)
  · rcases incidence_rectangle c d a b hac hbc had hbd with h | h
    · exact Or.inr (congrArg Sum.inl h)
    · exact Or.inl (congrArg Sum.inr h)

theorem free : (completeBipartiteGraph (Fin 2) (Fin 2)).Free (graph K) :=
  (noRectangle K).free

/-- A point has one incident line for every slope. -/
def pointNeighborsEquiv (p : K × K) : (graph K).neighborSet (.inl p) ≃ K where
  toFun v := match v.1 with
    | .inl _ => 0
    | .inr l => l.1
  invFun a := ⟨.inr (a, p.2 - a * p.1), by
    change p.2 = a * p.1 + (p.2 - a * p.1)
    ring⟩
  left_inv := by
    rintro ⟨p' | l, h⟩
    · exact h.elim
    · apply Subtype.ext
      change Sum.inr (l.1, p.2 - l.1 * p.1) = Sum.inr l
      congr 1
      apply Prod.ext
      · rfl
      · change p.2 = l.1 * p.1 + l.2 at h
        dsimp
        linear_combination h
  right_inv := by intro a; rfl

/-- A nonvertical line has one incident point for every first coordinate. -/
def lineNeighborsEquiv (l : K × K) : (graph K).neighborSet (.inr l) ≃ K where
  toFun v := match v.1 with
    | .inl p => p.1
    | .inr _ => 0
  invFun x := ⟨.inl (x, l.1 * x + l.2), rfl⟩
  left_inv := by
    rintro ⟨p | l', h⟩
    · apply Subtype.ext
      change Sum.inl (p.1, l.1 * p.1 + l.2) = Sum.inl p
      congr 1
      apply Prod.ext
      · rfl
      · change p.2 = l.1 * p.1 + l.2 at h
        exact h.symm
    · exact h.elim
  right_inv := by intro x; rfl

variable [Fintype K] [DecidableEq K]

omit [Field K] [DecidableEq K] in
/-- There are `q²` points and `q²` lines. -/
theorem card_vertex : Fintype.card (Vertex K) = 2 * Fintype.card K ^ 2 := by
  simp [Vertex, sq, two_mul]

/-- Every vertex has degree `q`. -/
theorem degree_eq (v : Vertex K) : (graph K).degree v = Fintype.card K := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  cases v with
  | inl p => exact Fintype.card_congr (pointNeighborsEquiv K p)
  | inr l => exact Fintype.card_congr (lineNeighborsEquiv K l)

/-- The degree-sum formula gives exactly `q³` edges. -/
theorem card_edges : (graph K).edgeFinset.card = Fintype.card K ^ 3 := by
  have h := (graph K).sum_degrees_eq_twice_card_edges
  simp only [degree_eq, Finset.sum_const, Finset.card_univ, card_vertex,
    nsmul_eq_mul] at h
  nlinarith

end AffineIncidence

end Erdos714BaseCase
