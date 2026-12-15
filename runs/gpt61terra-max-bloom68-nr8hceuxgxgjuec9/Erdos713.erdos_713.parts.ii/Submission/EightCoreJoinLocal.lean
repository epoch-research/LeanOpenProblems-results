import Submission.EightCoreExamples

/-!
# A rooted local obstruction for the join of a six-vertex path

In a bipartite host, for each edge `uv` the graph between the other neighbors
of `v` and the other neighbors of `u` must be `P6`-free if the host is
`JoinP6`-free. This is a proved local statement, not a presumed extremal
upper bound.
-/
open SimpleGraph Filter Asymptotics
open scoped BigOperators
namespace Erdos713EightCoreJoin
open Erdos713EightCore

/-- A finite six-vertex path is a tree. -/
theorem path6_isAcyclic : (pathGraph 6).IsAcyclic := by
  let : DecidableRel (pathGraph 6).Adj := fun x y =>
    decidable_of_iff (x.val + 1 = y.val ∨ y.val + 1 = x.val) pathGraph_adj.symm
  have hedge : (pathGraph 6).edgeFinset.card = 5 := by decide
  have hc : Nat.card (pathGraph 6).edgeSet + 1 = Nat.card (Fin 6) := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge,
      Nat.card_eq_fintype_card]
    decide
  exact ((isTree_iff_connected_and_card).mpr ⟨pathGraph_connected 5, hc⟩).isAcyclic

/-- The two root vertices and a six-vertex path, with the indicated cross
adjacencies, form a non-induced copy of the join of `K₁,₁` with `P₆`. -/
theorem joinP6_contained_of_rooted_path {V : Type*} (G : SimpleGraph V)
    (u v : V) (p : Fin 6 → V) (hp : Function.Injective p)
    (huv : G.Adj u v) (hpu : ∀ i, p i ≠ u) (hpv : ∀ i, p i ≠ v)
    (h0 : G.Adj (p 0) v) (h2 : G.Adj (p 2) v) (h4 : G.Adj (p 4) v)
    (h1 : G.Adj u (p 1)) (h3 : G.Adj u (p 3)) (h5 : G.Adj u (p 5))
    (h01 : G.Adj (p 0) (p 1)) (h12 : G.Adj (p 1) (p 2))
    (h23 : G.Adj (p 2) (p 3)) (h34 : G.Adj (p 3) (p 4))
    (h45 : G.Adj (p 4) (p 5)) : JoinP6 ⊑ G := by
  classical
  have hpair (i j : Fin 6) (hij : i ≠ j) : p i ≠ p j := fun he => hij (hp he)
  have hU0 := hpu 0
  have hV0 := hpv 0
  have hU1 := hpu 1
  have hV1 := hpv 1
  have hU2 := hpu 2
  have hV2 := hpv 2
  have hU3 := hpu 3
  have hV3 := hpv 3
  have hU4 := hpu 4
  have hV4 := hpv 4
  have hU5 := hpu 5
  have hV5 := hpv 5
  have hP01 := hpair 0 1 (by decide)
  have hP02 := hpair 0 2 (by decide)
  have hP03 := hpair 0 3 (by decide)
  have hP04 := hpair 0 4 (by decide)
  have hP05 := hpair 0 5 (by decide)
  have hP12 := hpair 1 2 (by decide)
  have hP13 := hpair 1 3 (by decide)
  have hP14 := hpair 1 4 (by decide)
  have hP15 := hpair 1 5 (by decide)
  have hP23 := hpair 2 3 (by decide)
  have hP24 := hpair 2 4 (by decide)
  have hP25 := hpair 2 5 (by decide)
  have hP34 := hpair 3 4 (by decide)
  have hP35 := hpair 3 5 (by decide)
  have hP45 := hpair 4 5 (by decide)
  have hUV := huv.ne
  let f : Fin 4 ⊕ Fin 4 → V := Sum.elim ![u, p 0, p 2, p 4] ![v, p 3, p 5, p 1]
  have hf : Function.Injective f := by
    intro x y he
    cases x with
    | inl i =>
      cases y with
      | inl j => fin_cases i <;> fin_cases j <;> simp_all [f] <;>
          first | exact hpu 0 rfl | exact hpu 2 rfl | exact hpu 4 rfl
      | inr j => fin_cases i <;> fin_cases j <;> simp_all [f]
    | inr i =>
      cases y with
      | inl j => fin_cases i <;> fin_cases j <;> simp_all [f]
      | inr j => fin_cases i <;> fin_cases j <;> simp_all [f] <;>
          first | exact hpv 3 rfl | exact hpv 5 rfl | exact hpv 1 rfl
  let hom : JoinP6 →g G := {
    toFun := f
    map_rel' := by
      intro x y hxy
      cases x with
      | inl i =>
        cases y with
        | inl j => exact False.elim hxy
        | inr j =>
          fin_cases i <;> fin_cases j <;>
            first
            | exact False.elim ((by decide : ¬ JoinP6.Adj _ _) hxy)
            | simpa [f] using huv
            | simpa [f] using h0
            | simpa [f] using h2
            | simpa [f] using h4
            | simpa [f] using h1
            | simpa [f] using h3
            | simpa [f] using h5
            | simpa [f] using h01
            | simpa [f] using h12.symm
            | simpa [f] using h23
            | simpa [f] using h34.symm
            | simpa [f] using h45
      | inr j =>
        cases y with
        | inl i =>
          have hyx := hxy.symm
          fin_cases i <;> fin_cases j <;>
            first
            | exact False.elim ((by decide : ¬ JoinP6.Adj _ _) hyx)
            | simpa [f] using huv.symm
            | simpa [f] using h0.symm
            | simpa [f] using h2.symm
            | simpa [f] using h4.symm
            | simpa [f] using h1.symm
            | simpa [f] using h3.symm
            | simpa [f] using h5.symm
            | simpa [f] using h01.symm
            | simpa [f] using h12
            | simpa [f] using h23.symm
            | simpa [f] using h34
            | simpa [f] using h45.symm
        | inr i => exact False.elim hxy
  }
  exact ⟨⟨hom, hf⟩⟩


/-- The two root-excluded neighborhoods. -/
def linkLeft {V : Type*} (G : SimpleGraph V) (u v : V) : Set V :=
  {x | G.Adj v x ∧ x ≠ u}

def linkRight {V : Type*} (G : SimpleGraph V) (u v : V) : Set V :=
  {y | G.Adj u y ∧ y ≠ v}

/-- The bipartite graph between the root-excluded neighborhoods. -/
def linkGraph {V : Type*} (G : SimpleGraph V) (u v : V) :
    SimpleGraph (linkLeft G u v ⊕ linkRight G u v) where
  Adj x y := match x, y with
    | .inl a, .inr b => G.Adj a.val b.val
    | .inr b, .inl a => G.Adj b.val a.val
    | _, _ => False
  symm.symm := by
    intro x y h
    cases x <;> cases y <;> simp_all [G.adj_comm]
  loopless.irrefl := by
    intro x
    cases x <;> simp

def linkVal {V : Type*} (G : SimpleGraph V) (u v : V) :
    linkLeft G u v ⊕ linkRight G u v → V := Sum.elim Subtype.val Subtype.val

/-- For an edge of a bipartite graph the two local vertex classes are
actually disjoint. -/
theorem linkVal_injective {V : Type*} (G : SimpleGraph V) (u v : V)
    (hbip : G.IsBipartite) (huv : G.Adj u v) : Function.Injective (linkVal G u v) := by
  intro x y h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (Subtype.ext h)
    | inr y =>
      have huv' : G.Adj u x.val := by
        change x.val = y.val at h
        rw [h]
        exact y.property.1
      exact (Erdos713SixVertex.bipartite_not_adj_of_common_neighbor G hbip huv'
        x.property.1 huv).elim
  | inr x =>
    cases y with
    | inl y =>
      have huv' : G.Adj u y.val := by
        change x.val = y.val at h
        rw [← h]
        exact x.property.1
      exact (Erdos713SixVertex.bipartite_not_adj_of_common_neighbor G hbip huv'
        y.property.1 huv).elim
    | inr y => exact congrArg Sum.inr (Subtype.ext h)

/-- The local graph is an ordinary subgraph of the host when its two sides
are disjoint. -/
def linkHom {V : Type*} (G : SimpleGraph V) (u v : V) : linkGraph G u v →g G where
  toFun := linkVal G u v
  map_rel' := by
    intro x y h
    cases x <;> cases y <;> simp_all [linkGraph, linkVal]

/-- A local vertex never equals either root. -/
theorem linkVal_ne_leftRoot {V : Type*} (G : SimpleGraph V) (u v : V)
    (x : linkLeft G u v ⊕ linkRight G u v) : linkVal G u v x ≠ u := by
  cases x with
  | inl x => exact x.property.2
  | inr x => exact x.property.1.ne'

theorem linkVal_ne_rightRoot {V : Type*} (G : SimpleGraph V) (u v : V)
    (x : linkLeft G u v ⊕ linkRight G u v) : linkVal G u v x ≠ v := by
  cases x with
  | inl x => exact x.property.1.ne'
  | inr x => exact x.property.2

theorem link_adj_opposite {V : Type*} (G : SimpleGraph V) (u v : V)
    {x y : linkLeft G u v ⊕ linkRight G u v} (h : (linkGraph G u v).Adj x y) :
    x.isLeft ≠ y.isLeft := by
  cases x <;> cases y <;> simp_all [linkGraph]

theorem link_left_root {V : Type*} (G : SimpleGraph V) (u v : V)
    (x : linkLeft G u v ⊕ linkRight G u v) (hx : x.isLeft = true) :
    G.Adj (linkVal G u v x) v := by
  cases x with
  | inl x => exact x.property.1.symm
  | inr x => simp at hx

theorem link_right_root {V : Type*} (G : SimpleGraph V) (u v : V)
    (x : linkLeft G u v ⊕ linkRight G u v) (hx : x.isLeft = false) :
    G.Adj u (linkVal G u v x) := by
  cases x with
  | inl x => simp at hx
  | inr x => exact x.property.1

/-- In a `JoinP6`-free bipartite host the local graph of every edge is
`P6`-free. -/
theorem linkGraph_path6_free {V : Type*} (G : SimpleGraph V) (u v : V)
    (hbip : G.IsBipartite) (huv : G.Adj u v) (hfree : JoinP6.Free G) :
    (pathGraph 6).Free (linkGraph G u v) := by
  let : DecidableRel (pathGraph 6).Adj := fun x y =>
    decidable_of_iff (x.val + 1 = y.val ∨ y.val + 1 = x.val) pathGraph_adj.symm
  intro ⟨f⟩
  let p : Fin 6 → V := (linkVal G u v) ∘ f
  have hp : Function.Injective p := (linkVal_injective G u v hbip huv).comp f.injective
  have hpu (i : Fin 6) : p i ≠ u := linkVal_ne_leftRoot G u v (f i)
  have hpv (i : Fin 6) : p i ≠ v := linkVal_ne_rightRoot G u v (f i)
  have hedge (i j : Fin 6) (hij : (pathGraph 6).Adj i j) : G.Adj (p i) (p j) :=
    (linkHom G u v).map_adj (f.toHom.map_adj hij)
  have h01 := hedge 0 1 (by decide)
  have h12 := hedge 1 2 (by decide)
  have h23 := hedge 2 3 (by decide)
  have h34 := hedge 3 4 (by decide)
  have h45 := hedge 4 5 (by decide)
  have hs01 := link_adj_opposite G u v (f.toHom.map_adj (by decide : (pathGraph 6).Adj 0 1))
  have hs12 := link_adj_opposite G u v (f.toHom.map_adj (by decide : (pathGraph 6).Adj 1 2))
  have hs23 := link_adj_opposite G u v (f.toHom.map_adj (by decide : (pathGraph 6).Adj 2 3))
  have hs34 := link_adj_opposite G u v (f.toHom.map_adj (by decide : (pathGraph 6).Adj 3 4))
  have hs45 := link_adj_opposite G u v (f.toHom.map_adj (by decide : (pathGraph 6).Adj 4 5))
  have horient :
      ((f 0).isLeft = true ∧ (f 1).isLeft = false ∧ (f 2).isLeft = true ∧
        (f 3).isLeft = false ∧ (f 4).isLeft = true ∧ (f 5).isLeft = false) ∨
      ((f 0).isLeft = false ∧ (f 1).isLeft = true ∧ (f 2).isLeft = false ∧
        (f 3).isLeft = true ∧ (f 4).isLeft = false ∧ (f 5).isLeft = true) := by
    cases h0 : (f 0).isLeft <;> cases h1 : (f 1).isLeft <;>
      cases h2 : (f 2).isLeft <;> cases h3 : (f 3).isLeft <;>
      cases h4 : (f 4).isLeft <;> cases h5 : (f 5).isLeft <;> simp_all
  rcases horient with ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩ |
      ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩
  · apply hfree
    exact joinP6_contained_of_rooted_path G u v p hp huv hpu hpv
      (link_left_root G u v (f 0) ha0) (link_left_root G u v (f 2) ha2)
      (link_left_root G u v (f 4) ha4) (link_right_root G u v (f 1) ha1)
      (link_right_root G u v (f 3) ha3) (link_right_root G u v (f 5) ha5)
      h01 h12 h23 h34 h45
  · apply hfree
    exact joinP6_contained_of_rooted_path G v u p hp huv.symm hpv hpu
      (link_right_root G u v (f 0) ha0).symm (link_right_root G u v (f 2) ha2).symm
      (link_right_root G u v (f 4) ha4).symm (link_left_root G u v (f 1) ha1).symm
      (link_left_root G u v (f 3) ha3).symm (link_left_root G u v (f 5) ha5).symm
      h01 h12 h23 h34 h45

open scoped Classical in
/-- The local root graph has at most four edges per local vertex. -/
theorem linkGraph_edge_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V)
    (hbip : G.IsBipartite) (huv : G.Adj u v) (hfree : JoinP6.Free G) :
    (linkGraph G u v).edgeFinset.card ≤
      4 * (Fintype.card (linkLeft G u v) + Fintype.card (linkRight G u v)) := by
  classical
  have h := card_edgeFinset_le_extremalNumber (linkGraph_path6_free G u v hbip huv hfree)
  have hforest := Erdos713Forest.forest_extremal_le 6 (pathGraph 6) (by decide)
    path6_isAcyclic (Fintype.card (linkLeft G u v ⊕ linkRight G u v))
  simp only [Fintype.card_sum] at h hforest
  omega

#print axioms path6_isAcyclic
#print axioms joinP6_contained_of_rooted_path
#print axioms linkGraph_path6_free
#print axioms linkGraph_edge_bound
end Erdos713EightCoreJoin
