import Submission.RootedPowerLower
import Submission.CanonicalTree

/-!
# Endpoint-rooted paths and their theta powers

For `k ≥ 2`, the pattern is the canonical balanced tree with `k-1`
nonroots and two roots.  We identify it explicitly with the ordinary path
on `k+1` vertices.  Its disjoint rooted power is the union of `p` labelled
paths, with exactly the two endpoints shared.  There is no extremal upper
bound in this file.
-/

open Finset SimpleGraph
open scoped Classical
open E571CanonicalGraph E571CanonicalTree

namespace E571ThetaFamily

/-- The path has `k-1` internal vertices and two labelled endpoints. -/
abbrev PathVertex (k : ℕ) := E571CanonicalGraph.Vertex (k-1) 1

/-- The vertices that are copied independently in the rooted power. -/
noncomputable def interior (k : ℕ) : Finset (PathVertex k) :=
  E571CanonicalGraph.nonroots (k-1) 1

/-- The left endpoint of the path. -/
def left (k : ℕ) : PathVertex k := Sum.inr (Sum.inl 0)

/-- The right endpoint of the path. -/
def right (k : ℕ) : PathVertex k := Sum.inr (Sum.inr ())

/-- The rooted tree, with the unique marked leaf attached to the first core
vertex and the special leaf to the last core vertex. -/
noncomputable def path (k : ℕ) (hk : 2 ≤ k) : SimpleGraph (PathVertex k) :=
  E571CanonicalGraph.graph
    (E571CanonicalTree.floorParent (a := k-1) (k := 1) (by omega) (by decide))

@[simp] theorem interior_card (k : ℕ) : (interior k).card = k-1 := by
  simp [interior]

@[simp] theorem inl_mem_interior (k : ℕ) (i : Fin (k-1)) :
    (Sum.inl i : PathVertex k) ∈ interior k := by
  simp [interior, E571CanonicalGraph.nonroots, coreSet]

@[simp] theorem inr_not_mem_interior (k : ℕ) (r : Fin 1 ⊕ Unit) :
    (Sum.inr r : PathVertex k) ∉ interior k := by
  simp [interior, E571CanonicalGraph.nonroots, coreSet]

@[simp] theorem left_not_mem_interior (k : ℕ) : left k ∉ interior k := by
  simp [left]

@[simp] theorem right_not_mem_interior (k : ℕ) : right k ∉ interior k := by
  simp [right]

theorem root_iff (k : ℕ) (w : PathVertex k) :
    w ∉ interior k ↔ w = left k ∨ w = right k := by
  cases w with
  | inl i => simp [left, right]
  | inr r =>
    cases r with
    | inl j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [left]
    | inr u =>
      cases u
      simp [right]

theorem left_ne_right (k : ℕ) : left k ≠ right k := by simp [left, right]

/-- The explicit position of each canonical-tree vertex on the path. -/
def pathLabel (k : ℕ) (hk : 2 ≤ k) : PathVertex k → Fin (k+1)
  | .inl i => ⟨i.val+1, by have := i.isLt; omega⟩
  | .inr (.inl _) => ⟨0, by omega⟩
  | .inr (.inr _) => ⟨k, by omega⟩

@[simp] theorem pathLabel_interior (k : ℕ) (hk : 2 ≤ k) (i : Fin (k-1)) :
    (pathLabel k hk (Sum.inl i)).val = i.val+1 := rfl

@[simp] theorem pathLabel_left (k : ℕ) (hk : 2 ≤ k) :
    (pathLabel k hk (left k)).val = 0 := rfl

@[simp] theorem pathLabel_right (k : ℕ) (hk : 2 ≤ k) :
    (pathLabel k hk (right k)).val = k := rfl

theorem pathLabel_injective (k : ℕ) (hk : 2 ≤ k) : Function.Injective (pathLabel k hk) := by
  intro x y h
  have hv := congrArg Fin.val h
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      apply congrArg Sum.inl
      apply Fin.ext
      dsimp [pathLabel] at hv
      omega
    | inr r =>
      cases r with
      | inl j => dsimp [pathLabel] at hv; omega
      | inr u =>
        have hi := i.isLt
        dsimp [pathLabel] at hv
        omega
  | inr r =>
    cases y with
    | inl j =>
      cases r with
      | inl i => dsimp [pathLabel] at hv; omega
      | inr u =>
        have hj := j.isLt
        dsimp [pathLabel] at hv
        omega
    | inr s =>
      cases r with
      | inl i =>
        cases s with
        | inl j =>
          have hij : i = j := Subsingleton.elim _ _
          subst j
          rfl
        | inr u => dsimp [pathLabel] at hv; omega
      | inr u =>
        cases s with
        | inl j => dsimp [pathLabel] at hv; omega
        | inr v => cases u; cases v; rfl

theorem pathLabel_surjective (k : ℕ) (hk : 2 ≤ k) : Function.Surjective (pathLabel k hk) := by
  intro x
  by_cases hx0 : x.val = 0
  · refine ⟨left k, Fin.ext ?_⟩
    simpa using hx0.symm
  · by_cases hxk : x.val = k
    · refine ⟨right k, Fin.ext ?_⟩
      simpa using hxk.symm
    · let i : Fin (k-1) := ⟨x.val-1, by have := x.isLt; omega⟩
      refine ⟨Sum.inl i, Fin.ext ?_⟩
      change (x.val-1)+1 = x.val
      omega

/-- The underlying bijection between canonical tree vertices and positions. -/
noncomputable def pathEquiv (k : ℕ) (hk : 2 ≤ k) : PathVertex k ≃ Fin (k+1) :=
  Equiv.ofBijective (pathLabel k hk) ⟨pathLabel_injective k hk, pathLabel_surjective k hk⟩

@[simp] theorem pathEquiv_apply (k : ℕ) (hk : 2 ≤ k) (w : PathVertex k) :
    pathEquiv k hk w = pathLabel k hk w := rfl

/-- The canonical tree is the ordinary path, not just a tree of the same size. -/
noncomputable def pathIso (k : ℕ) (hk : 2 ≤ k) :
    path k hk ≃g SimpleGraph.pathGraph (k+1) where
  toEquiv := pathEquiv k hk
  map_rel_iff' := by
    intro x y
    simp only [pathEquiv_apply, SimpleGraph.pathGraph_adj, path]
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        rw [E571CanonicalGraph.core_adj_iff]
        simp only [SimpleGraph.pathGraph_adj, pathLabel_interior]
        omega
      | inr r =>
        rw [SimpleGraph.adj_comm, E571CanonicalGraph.root_adj_iff (by omega) _ r]
        cases r with
        | inl j =>
          have hj : j = 0 := Subsingleton.elim _ _
          subst j
          simp only [E571CanonicalGraph.rootParent, Sum.inl.injEq, Fin.ext_iff, pathLabel, Fin.val_mk,
            E571CanonicalTree.floorParent_val, E571CanonicalArithmetic.position, Fin.val_zero,
            Nat.zero_mul, Nat.zero_div]
          omega
        | inr u =>
          cases u
          simp only [E571CanonicalGraph.rootParent, E571CanonicalGraph.last,
            Sum.inl.injEq, Fin.ext_iff, pathLabel, Fin.val_mk]
          have hi := i.isLt
          omega
    | inr r =>
      cases y with
      | inl j =>
        rw [E571CanonicalGraph.root_adj_iff (by omega) _ r]
        cases r with
        | inl i =>
          have hi : i = 0 := Subsingleton.elim _ _
          subst i
          simp only [E571CanonicalGraph.rootParent, Sum.inl.injEq, Fin.ext_iff, pathLabel, Fin.val_mk,
            E571CanonicalTree.floorParent_val, E571CanonicalArithmetic.position, Fin.val_zero,
            Nat.zero_mul, Nat.zero_div]
          omega
        | inr u =>
          cases u
          simp only [E571CanonicalGraph.rootParent, E571CanonicalGraph.last,
            Sum.inl.injEq, Fin.ext_iff, pathLabel, Fin.val_mk]
          have hj := j.isLt
          omega
      | inr s =>
        rw [E571CanonicalGraph.root_adj_iff (by omega) _ r]
        cases r with
        | inl i =>
          cases s with
          | inl j => simp [pathLabel]
          | inr u => cases u; simp [pathLabel]; omega
        | inr u =>
          cases s with
          | inl j => cases u; simp [pathLabel]; omega
          | inr v => cases u; cases v; simp [pathLabel]

/-- Root positions are exactly the two endpoints of the standard path. -/
theorem root_iff_label (k : ℕ) (hk : 2 ≤ k) (w : PathVertex k) :
    w ∉ interior k ↔ (pathEquiv k hk w).val = 0 ∨ (pathEquiv k hk w).val = k := by
  rw [root_iff]
  constructor
  · rintro (rfl | rfl)
    · left; rfl
    · right; rfl
  · rintro (h | h)
    · left
      apply (pathEquiv k hk).injective
      apply Fin.ext
      simpa [left, pathLabel] using h
    · right
      apply (pathEquiv k hk).injective
      apply Fin.ext
      simpa [right, pathLabel] using h

/-- The rooted path has exactly `k` edges. -/
theorem path_edge_count (k : ℕ) (hk : 2 ≤ k) : (path k hk).edgeFinset.card = k := by
  change (E571CanonicalGraph.graph (E571CanonicalTree.floorParent
    (a := k-1) (k := 1) (by omega) (by decide))).edgeFinset.card = k
  rw [E571CanonicalGraph.edge_count]
  omega

theorem path_isTree (k : ℕ) (hk : 2 ≤ k) : (path k hk).IsTree :=
  E571CanonicalGraph.isTree (by omega) _

theorem path_no_isolated (k : ℕ) (hk : 2 ≤ k) :
    ∀ w, ∃ w', (path k hk).Adj w w' := by
  have hc : 1 < Fintype.card (PathVertex k) := by
    simp only [PathVertex, E571CanonicalGraph.vertex_count]
    omega
  let : Nontrivial (PathVertex k) := Fintype.one_lt_card_iff_nontrivial.mp hc
  exact (path_isTree k hk).connected.preconnected.exists_adj_of_nontrivial

theorem path_bipartite (k : ℕ) (hk : 2 ≤ k) : (path k hk).IsBipartite :=
  (path_isTree k hk).isBipartite

/-- Balance for *every* subset of the actual interior vertices, as required
by the general finite-field lower bound. -/
theorem path_balanced (k : ℕ) (hk : 2 ≤ k) :
    E571Greedy.BalancedDensity (path k hk) (interior k) := by
  intro S hS
  let A : Finset (Fin (k-1)) := univ.filter fun i => (Sum.inl i : PathVertex k) ∈ S
  have hAS : coreSet (k := 1) A = S := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp (by assumption : i ∈ A)).2
    · intro v hv
      have hv' := hS hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv'
      refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩
  have hc : A.card = S.card := by rw [← hAS, coreSet_card]
  have hb := E571CanonicalTree.core_balance (a := k-1) (k := 1)
    (by omega) (by decide) A
  rw [hAS, hc] at hb
  rw [path_edge_count, interior_card]
  have h : k-1+1 = k := by omega
  simpa only [h, path] using hb

/-- The disjoint rooted path power: this is the single theta graph, not a
family of overlapping copies. -/
abbrev ThetaVertex (k p : ℕ) := E571RootedPower.Vertex (interior k) p

noncomputable def theta (k : ℕ) (hk : 2 ≤ k) (p : ℕ) : SimpleGraph (ThetaVertex k p) :=
  E571RootedPower.graph (path k hk) (interior k) p

/-- A theta graph has two terminals and `p(k-1)` internal vertices. -/
theorem theta_vertex_count (k : ℕ) (hk : 2 ≤ k) (p : ℕ) :
    Fintype.card (ThetaVertex k p) = 2 + p*(k-1) := by
  rw [E571RootedPower.vertex_card, interior_card]
  have hc : Fintype.card (PathVertex k) = k+1 := by
    simpa using Fintype.card_congr (pathEquiv k hk)
  rw [hc]
  omega

/-- A bijective labelling by the exact displayed number of vertices. -/
noncomputable def thetaFinEquiv (k : ℕ) (hk : 2 ≤ k) (p : ℕ) :
    ThetaVertex k p ≃ Fin (2 + p*(k-1)) :=
  Fintype.equivFinOfCardEq (theta_vertex_count k hk p)

/-- The same graph on `Fin (2+p(k-1))`. -/
noncomputable def thetaFin (k : ℕ) (hk : 2 ≤ k) (p : ℕ) :
    SimpleGraph (Fin (2 + p*(k-1))) :=
  (theta k hk p).map (thetaFinEquiv k hk p).toEmbedding

noncomputable def thetaFinIso (k : ℕ) (hk : 2 ≤ k) (p : ℕ) :
    theta k hk p ≃g thetaFin k hk p :=
  SimpleGraph.Iso.map (thetaFinEquiv k hk p) (theta k hk p)

/-- Position `j` in the `i`th path, using the ordinary standard-path labels. -/
noncomputable def thread (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (i : Fin p) :
    Fin (k+1) ↪ ThetaVertex k p :=
  (pathEquiv k hk).symm.toEmbedding.trans (E571RootedPower.vertexCopy (interior k) p i)

@[simp] theorem thread_label (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (i : Fin p)
    (w : PathVertex k) :
    thread k hk p i (pathEquiv k hk w) =
      E571RootedPower.vertexCopy (interior k) p i w := by
  simp only [thread, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply]

/-- The graph has *exactly* the edges in the `p` standard paths. -/
theorem theta_adj_iff (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (x y : ThetaVertex k p) :
    (theta k hk p).Adj x y ↔
      ∃ (i : Fin p) (u v : Fin (k+1)), (SimpleGraph.pathGraph (k+1)).Adj u v ∧
        thread k hk p i u = x ∧ thread k hk p i v = y := by
  constructor
  · rintro ⟨i, a, b, hab, rfl, rfl⟩
    exact ⟨i, pathEquiv k hk a, pathEquiv k hk b, (pathIso k hk).toHom.map_adj hab,
      thread_label k hk p i a, thread_label k hk p i b⟩
  · rintro ⟨i, u, v, huv, rfl, rfl⟩
    refine ⟨i, (pathEquiv k hk).symm u, (pathEquiv k hk).symm v, ?_, ?_, ?_⟩
    · exact (pathIso k hk).symm.toHom.map_adj huv
    · simp [thread]
    · simp [thread]

/-- Distinct threads intersect at exactly their common endpoints; within a
thread positions are injective.  This is an exact equality criterion, not
merely a disjointness assertion. -/
theorem thread_eq_iff (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (i j : Fin p)
    (u v : Fin (k+1)) :
    thread k hk p i u = thread k hk p j v ↔
      u = v ∧ ((u.val = 0 ∨ u.val = k) ∨ i = j) := by
  change E571RootedPower.vertexCopy (interior k) p i ((pathEquiv k hk).symm u) =
      E571RootedPower.vertexCopy (interior k) p j ((pathEquiv k hk).symm v) ↔ _
  rw [E571RootedPower.vertexCopy_eq_iff]
  constructor
  · rintro ⟨huv, h⟩
    have huv' : u = v := (pathEquiv k hk).symm.injective huv
    refine ⟨huv', ?_⟩
    rcases h with h | h
    · left
      have hh := (root_iff_label k hk ((pathEquiv k hk).symm u)).mp h
      simpa using hh
    · exact Or.inr h
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rcases h with h | h
    · left
      apply (root_iff_label k hk ((pathEquiv k hk).symm u)).mpr
      simpa using h
    · exact Or.inr h

/-- All threads have the same first endpoint. -/
theorem thread_first_eq (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (i j : Fin p) :
    thread k hk p i ⟨0, by omega⟩ = thread k hk p j ⟨0, by omega⟩ := by
  apply (thread_eq_iff k hk p i j _ _).mpr
  exact ⟨rfl, Or.inl (Or.inl rfl)⟩

/-- All threads have the same last endpoint. -/
theorem thread_last_eq (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (i j : Fin p) :
    thread k hk p i ⟨k, by omega⟩ = thread k hk p j ⟨k, by omega⟩ := by
  apply (thread_eq_iff k hk p i j _ _).mpr
  exact ⟨rfl, Or.inl (Or.inr rfl)⟩

/-- The common endpoints are distinct. -/
theorem thread_first_ne_last (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (i j : Fin p) :
    thread k hk p i ⟨0, by omega⟩ ≠ thread k hk p j ⟨k, by omega⟩ := by
  intro h
  have hh := ((thread_eq_iff k hk p i j _ _).mp h).1
  have hh' := congrArg Fin.val hh
  simp only [Fin.val_mk] at hh'
  omega

/-- Every vertex belongs to one of the displayed paths when `p > 0`. -/
theorem theta_vertices_covered (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (x : ThetaVertex k p) : ∃ i u, thread k hk p i u = x := by
  obtain ⟨i, w, hw⟩ := E571RootedPower.vertexCopy_covers (interior k) p hp x
  exact ⟨i, pathEquiv k hk w, (thread_label k hk p i w).trans hw⟩

/-- Each thread is an ordinary non-induced path copy. -/
noncomputable def threadCopy (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (i : Fin p) :
    (SimpleGraph.pathGraph (k+1)).Copy (theta k hk p) where
  toHom := ⟨thread k hk p i, by
    intro u v huv
    exact (theta_adj_iff k hk p _ _).mpr ⟨i, u, v, huv, rfl, rfl⟩⟩
  injective' := (thread k hk p i).injective

theorem theta_bipartite (k : ℕ) (hk : 2 ≤ k) (p : ℕ) :
    (theta k hk p).IsBipartite :=
  E571RootedPower.graph_bipartite _ _ _ (path_bipartite k hk)

theorem thetaFin_bipartite (k : ℕ) (hk : 2 ≤ k) (p : ℕ) :
    (thetaFin k hk p).IsBipartite :=
  (theta_bipartite k hk p).map (thetaFinEquiv k hk p).toEmbedding

end E571ThetaFamily
