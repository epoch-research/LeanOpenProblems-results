import Mathlib

/-!
# Independent two-clone lift of a simple path

This file formalizes the elementary lift of a path used in the paired-twin
argument.  It does not use, or claim to resolve, the Erdős 184 conjecture.
-/

open SimpleGraph

namespace Erdos184.TwoClonePathLift

/-- The independent two-clone blowup: there are no edges inside a clone pair. -/
def blowup {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun x => G.loopless.irrefl x.1⟩

/-- The two ends of the path use the clone with label `t`; at internal
interfaces the two lifted edges are parallel when `t = false` and crossing
when `t = true`.  All other clone vertices at the ends are isolated. -/
def piece (L : ℕ) (t : Bool) : SimpleGraph (Fin (L + 1) × Bool) where
  Adj x y :=
    (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) ∧
    ((x.1.val = 0 ∨ x.1.val = L) → x.2 = t) ∧
    ((y.1.val = 0 ∨ y.1.val = L) → y.2 = t) ∧
    (0 < x.1.val ∧ x.1.val < L ∧ 0 < y.1.val ∧ y.1.val < L →
      (x.2 = y.2 ↔ t = false))
  symm := ⟨by
    intro x y h
    rcases h with ⟨h, hx, hy, hi⟩
    refine ⟨h.symm, hy, hx, ?_⟩
    intro h'
    have hh := hi ⟨h'.2.2.1, h'.2.2.2, h'.1, h'.2.1⟩
    simpa only [eq_comm] using hh⟩
  loopless := ⟨by
    intro x h
    rcases h.1 with h | h <;> omega⟩

/-- Active vertices are all interior clones, together with one clone at each end. -/
def Active (L : ℕ) (t : Bool) (x : Fin (L + 1) × Bool) : Prop :=
  (x.1.val = 0 ∨ x.1.val = L) → x.2 = t

lemma piece_adj_active {L : ℕ} {t : Bool} {x y : Fin (L + 1) × Bool}
    (h : (piece L t).Adj x y) : Active L t x ∧ Active L t y :=
  ⟨h.2.1, h.2.2.1⟩

lemma piece_le (L : ℕ) (t : Bool) : piece L t ≤ blowup (pathGraph (L + 1)) := by
  intro x y h
  exact pathGraph_adj.mpr h.1

/-- For a path with at least two edges, the two strand graphs are an exact
partition of the blowup: every lifted edge gets exactly one label. -/
theorem pieces_partition (L : ℕ) (hL : 2 ≤ L) :
    piece L false ⊔ piece L true = blowup (pathGraph (L + 1)) ∧
      Disjoint (piece L false) (piece L true) := by
  constructor
  · ext x y
    rcases x with ⟨⟨i, hi⟩, a⟩
    rcases y with ⟨⟨j, hj⟩, b⟩
    cases a <;> cases b <;>
      simp only [sup_adj, piece, blowup, pathGraph_adj, Bool.false_eq_true,
        Bool.true_eq_false, iff_false, iff_true, not_false_eq_true, not_true_eq_false] <;>
      grind
  · rw [disjoint_iff_inf_le]
    intro x y hh
    have h0 := hh.1
    have h1 := hh.2
    change False
    rcases x with ⟨⟨i, hi⟩, a⟩
    rcases y with ⟨⟨j, hj⟩, b⟩
    cases a <;> cases b <;>
      simp only [piece, Bool.false_eq_true, Bool.true_eq_false, iff_false, iff_true,
        not_false_eq_true, not_true_eq_false] at h0 h1 <;> grind

/-- At either end, the selected clone has both clones of its unique
neighbouring bag as neighbours. -/
lemma neighbors_at_left (L : ℕ) (hL : 2 ≤ L) (t : Bool)
    (x : Fin (L + 1) × Bool) (hx : x.1.val = 0) (ha : Active L t x) :
    (piece L t).neighborSet x =
      {((⟨1, by omega⟩ : Fin (L + 1)), false),
       ((⟨1, by omega⟩ : Fin (L + 1)), true)} := by
  ext y
  rcases x with ⟨⟨i, hi⟩, b⟩
  rcases y with ⟨⟨j, hj⟩, c⟩
  cases t <;> cases b <;> cases c <;>
    simp [piece, Active, SimpleGraph.neighborSet, Fin.ext_iff, -Fin.val_eq_zero_iff] at * <;> grind

lemma neighbors_at_right (L : ℕ) (hL : 2 ≤ L) (t : Bool)
    (x : Fin (L + 1) × Bool) (hx : x.1.val = L) (ha : Active L t x) :
    (piece L t).neighborSet x =
      {((⟨L - 1, by omega⟩ : Fin (L + 1)), false),
       ((⟨L - 1, by omega⟩ : Fin (L + 1)), true)} := by
  ext y
  rcases x with ⟨⟨i, hi⟩, b⟩
  rcases y with ⟨⟨j, hj⟩, c⟩
  cases t <;> cases b <;> cases c <;>
    simp [piece, Active, SimpleGraph.neighborSet, Fin.ext_iff, -Fin.val_eq_zero_iff] at * <;> grind

/-- At an interior bag there is exactly one chosen neighbour in each
adjacent bag. -/
lemma neighbors_at_interior (L : ℕ) (hL : 2 ≤ L) (t : Bool)
    (x : Fin (L + 1) × Bool) (h0 : 0 < x.1.val) (h1 : x.1.val < L) :
    (piece L t).neighborSet x =
      {((⟨x.1.val - 1, by omega⟩ : Fin (L + 1)),
          if x.1.val = 1 then t else Bool.xor x.2 t),
       ((⟨x.1.val + 1, by omega⟩ : Fin (L + 1)),
          if x.1.val + 1 = L then t else Bool.xor x.2 t)} := by
  ext y
  rcases x with ⟨⟨i, hi⟩, b⟩
  rcases y with ⟨⟨j, hj⟩, c⟩
  cases t <;> cases b <;> cases c <;>
    simp [piece, SimpleGraph.neighborSet, Fin.ext_iff, -Fin.val_eq_zero_iff] at * <;> grind

/-- Each strand graph is a union of disjoint simple cycles and isolates. -/
lemma piece_isCycles (L : ℕ) (hL : 2 ≤ L) (t : Bool) : (piece L t).IsCycles := by
  intro x hx
  obtain ⟨y, hy⟩ := hx
  have ha : Active L t x := (piece_adj_active hy).1
  by_cases h0 : x.1.val = 0
  · rw [neighbors_at_left L hL t x h0 ha]
    apply Set.ncard_pair
    simp
  · by_cases h1 : x.1.val = L
    · rw [neighbors_at_right L hL t x h1 ha]
      apply Set.ncard_pair
      simp
    · have hx0 : 0 < x.1.val := by omega
      have hx1 : x.1.val < L := by have := x.1.isLt; omega
      rw [neighbors_at_interior L hL t x hx0 hx1]
      apply Set.ncard_pair
      intro he
      have hh := congrArg (fun z : Fin (L + 1) × Bool => z.1.val) he
      simp only at hh
      omega

/-- Every active clone away from the left end has a neighbour one bag to
its left.  This also establishes connectedness of the active support. -/
lemma exists_adj_prev (L : ℕ) (hL : 2 ≤ L) (t : Bool)
    (x : Fin (L + 1) × Bool) (ha : Active L t x) (hx : 0 < x.1.val) :
    ∃ y, (piece L t).Adj x y ∧ y.1.val + 1 = x.1.val := by
  let y : Fin (L + 1) × Bool :=
    (⟨x.1.val - 1, by have := x.1.isLt; omega⟩,
      if x.1.val = L then false else if x.1.val = 1 then t else Bool.xor x.2 t)
  refine ⟨y, ?_, ?_⟩
  · rcases x with ⟨⟨i, hi⟩, b⟩
    cases t <;> cases b <;>
      simp [y, piece, Active, -Fin.val_eq_zero_iff] at * <;> grind
  · dsimp [y]
    omega

/-- The distinguished left endpoint of the strand graph. -/
def root (L : ℕ) (t : Bool) : Fin (L + 1) × Bool := (⟨0, by omega⟩, t)

lemma active_reachable_root (L : ℕ) (hL : 2 ≤ L) (t : Bool)
    (x : Fin (L + 1) × Bool) (ha : Active L t x) :
    (piece L t).Reachable x (root L t) := by
  have aux : ∀ n : ℕ, ∀ x : Fin (L + 1) × Bool, x.1.val = n → Active L t x →
      (piece L t).Reachable x (root L t) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx ha
      by_cases hn : n = 0
      · have h0 : x.1.val = 0 := by omega
        have hc : x.2 = t := ha (Or.inl h0)
        have heq : x = root L t := by
          apply Prod.ext
          · apply Fin.ext
            simpa [root] using h0
          · simpa [root] using hc
        rw [heq]
      · have hp : 0 < x.1.val := by omega
        obtain ⟨y, hxy, hy⟩ := exists_adj_prev L hL t x ha hp
        have hyr := ih y.1.val (by omega) y rfl (piece_adj_active hxy).2
        exact hxy.reachable.trans hyr
  exact aux x.1.val x rfl ha

/-- Each of the two explicit strand graphs is exactly the edge set of a
single simple cycle (the two unused end clones are isolated). -/
theorem piece_single_cycle (L : ℕ) (hL : 2 ≤ L) (t : Bool) :
    ∃ c : (piece L t).Walk (root L t) (root L t),
      c.IsCycle ∧ c.edgeSet = (piece L t).edgeSet := by
  classical
  have hc := piece_isCycles L hL t
  have hn : ((piece L t).neighborSet (root L t)).Nonempty := by
    have ha : Active L t (root L t) := by simp [Active, root]
    rw [neighbors_at_left L hL t (root L t) rfl ha]
    exact Set.insert_nonempty _ _
  obtain ⟨c, hcycle, hv⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (ConnectedComponent.connectedComponentMk_mem (G := piece L t) (v := root L t)) hn
  refine ⟨c, hcycle, ?_⟩
  rw [← Walk.edgeSet_toSubgraph]
  ext e
  induction e using Sym2.ind with
  | h x y =>
    rw [Subgraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    constructor
    · intro h
      exact h.adj_sub
    · intro h
      have hxa : Active L t x := (piece_adj_active h).1
      have hxr := active_reachable_root L hL t x hxa
      have hmem : x ∈ c.toSubgraph.verts := by
        rw [hv, ConnectedComponent.mem_supp_iff]
        exact ConnectedComponent.sound hxr
      exact (hcycle.adj_toSubgraph_iff_of_isCycles hc hmem y).mpr h

/-- For every path with `L ≥ 2` edges, its independent two-clone blowup is
partitioned *exactly* into two edge-disjoint simple cycles.  The walks are in
the blowup graph itself; equality and disjointness concern unordered edges. -/
theorem path_blowup_two_cycles (L : ℕ) (hL : 2 ≤ L) :
    ∃ (c0 : (blowup (pathGraph (L + 1))).Walk (root L false) (root L false))
      (c1 : (blowup (pathGraph (L + 1))).Walk (root L true) (root L true)),
      c0.IsCycle ∧ c1.IsCycle ∧ Disjoint c0.edgeSet c1.edgeSet ∧
      c0.edgeSet ∪ c1.edgeSet = (blowup (pathGraph (L + 1))).edgeSet := by
  obtain ⟨c0, hc0, he0⟩ := piece_single_cycle L hL false
  obtain ⟨c1, hc1, he1⟩ := piece_single_cycle L hL true
  refine ⟨c0.mapLe (piece_le L false), c1.mapLe (piece_le L true),
    hc0.mapLe _, hc1.mapLe _, ?_, ?_⟩
  · rw [Walk.edgeSet_mapLe_eq_edgeSet, Walk.edgeSet_mapLe_eq_edgeSet, he0, he1]
    exact disjoint_edgeSet.mpr (pieces_partition L hL).2
  · rw [Walk.edgeSet_mapLe_eq_edgeSet, Walk.edgeSet_mapLe_eq_edgeSet, he0, he1,
      ← edgeSet_sup, (pieces_partition L hL).1]

/-- A graph homomorphism lifts to a homomorphism on independent two-clone
blowups, preserving clone labels. -/
def blowupHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) : blowup G →g blowup H where
  toFun x := (f x.1, x.2)
  map_rel' := by
    intro x y h
    exact f.map_adj h

lemma blowupHom_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) : Function.Injective (blowupHom f) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  have he := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  exact Prod.ext (hf he) hb

/-- The path construction works inside *any* graph containing an injective
copy of the source path.  The union is exactly the lift of the path's edges,
not the potentially larger blowup of the ambient graph. -/
theorem lifted_injective_path (L : ℕ) (hL : 2 ≤ L)
    {V : Type*} (G : SimpleGraph V) (f : pathGraph (L + 1) →g G)
    (hf : Function.Injective f) :
    ∃ (c0 : (blowup G).Walk (blowupHom f (root L false)) (blowupHom f (root L false)))
      (c1 : (blowup G).Walk (blowupHom f (root L true)) (blowupHom f (root L true))),
      c0.IsCycle ∧ c1.IsCycle ∧ Disjoint c0.edgeSet c1.edgeSet ∧
      c0.edgeSet ∪ c1.edgeSet =
        Sym2.map (blowupHom f) '' (blowup (pathGraph (L + 1))).edgeSet := by
  obtain ⟨c0, c1, hc0, hc1, hd, he⟩ := path_blowup_two_cycles L hL
  refine ⟨c0.map (blowupHom f), c1.map (blowupHom f),
    hc0.map (blowupHom_injective f hf), hc1.map (blowupHom_injective f hf), ?_, ?_⟩
  · rw [Walk.edgeSet_map, Walk.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective (blowupHom_injective f hf)) hd
  · rw [Walk.edgeSet_map, Walk.edgeSet_map, ← Set.image_union, he]

/-- The two-clone blowup of a one-edge path is one four-cycle. -/
theorem one_edge_blowup_cycle :
    ∃ (v : Fin 2 × Bool) (c : (blowup (pathGraph 2)).Walk v v),
      c.IsCycle ∧ c.edgeSet = (blowup (pathGraph 2)).edgeSet ∧ c.length = 4 := by
  classical
  let B := blowup (pathGraph 2)
  let a : Fin 2 × Bool := (0, false)
  let b : Fin 2 × Bool := (1, false)
  let c : Fin 2 × Bool := (0, true)
  let d : Fin 2 × Bool := (1, true)
  have hab : B.Adj a b := by simp [B, blowup, pathGraph_adj, a, b]
  have hbc : B.Adj b c := by simp [B, blowup, pathGraph_adj, b, c]
  have hcd : B.Adj c d := by simp [B, blowup, pathGraph_adj, c, d]
  have hda : B.Adj d a := by simp [B, blowup, pathGraph_adj, d, a]
  let w : B.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw : w.IsCycle := by
    dsimp [w]
    rw [Walk.cons_isCycle_iff]
    constructor
    · apply Walk.IsPath.mk'
      simp [Walk.support_cons, Walk.support_nil, a, b, c, d]
    · simp [Walk.edges_cons, Walk.edges_nil, a, b, c, d]
  refine ⟨a, w, hw, ?_, by simp [w]⟩
  ext e
  induction e using Sym2.ind with
  | h x y =>
    change s(x, y) ∈ w.edges ↔ B.Adj x y
    simp only [w, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    rcases x with ⟨i, x⟩
    rcases y with ⟨j, y⟩
    fin_cases i <;> fin_cases j <;> cases x <;> cases y <;>
      simp [B, blowup, pathGraph_adj, a, b, c, d]

/-- Specialization to any simple path walk in an arbitrary ambient graph.
The right-hand side is the image of the canonical path-blowup edge set,
so additional ambient edges are not included. -/
theorem lifted_simple_path {V : Type*} (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    ∃ (c0 : (blowup G).Walk (blowupHom p.pathGraphHom (root p.length false))
                              (blowupHom p.pathGraphHom (root p.length false)))
      (c1 : (blowup G).Walk (blowupHom p.pathGraphHom (root p.length true))
                              (blowupHom p.pathGraphHom (root p.length true))),
      c0.IsCycle ∧ c1.IsCycle ∧ Disjoint c0.edgeSet c1.edgeSet ∧
      c0.edgeSet ∪ c1.edgeSet =
        Sym2.map (blowupHom p.pathGraphHom) ''
          (blowup (pathGraph (p.length + 1))).edgeSet := by
  classical
  have hf : Function.Injective p.pathGraphHom := by
    exact hp.pathGraphCopy.injective
  exact lifted_injective_path p.length hlen G p.pathGraphHom hf

/-- The canonical path's lifted edge image is precisely the two-clone
blowup of the walk's own subgraph (ambient chords are excluded). -/
theorem simple_path_lift_edge_image {V : Type*} (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) :
    Sym2.map (blowupHom p.pathGraphHom) ''
      (blowup (pathGraph (p.length + 1))).edgeSet =
      (blowup p.toSubgraph.spanningCoe).edgeSet := by
  classical
  ext e
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | h x y =>
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
      have he' : (pathGraph (p.length + 1)).Adj x.1 y.1 := he
      have h := p.pathGraphHomToSubgraph.map_adj he'
      exact h
  · intro he
    induction e using Sym2.ind with
    | h x y =>
      rcases x with ⟨x, a⟩
      rcases y with ⟨y, b⟩
      have hxy : p.toSubgraph.Adj x y := he
      obtain ⟨i, hi⟩ := EquivLike.surjective hp.pathGraphIsoToSubgraph ⟨x, hxy.fst_mem⟩
      obtain ⟨j, hj⟩ := EquivLike.surjective hp.pathGraphIsoToSubgraph ⟨y, hxy.snd_mem⟩
      have hadj : (pathGraph (p.length + 1)).Adj i j := by
        apply hp.pathGraphIsoToSubgraph.map_adj_iff.mp
        rw [hi, hj]
        exact hxy
      have hxi : p.pathGraphHom i = x := congrArg Subtype.val hi
      have hyj : p.pathGraphHom j = y := congrArg Subtype.val hj
      refine ⟨s((i, a), (j, b)), ?_, ?_⟩
      · exact hadj
      · change s((p.pathGraphHom i, a), (p.pathGraphHom j, b)) = s((x, a), (y, b))
        rw [hxi, hyj]

/-- A simple path with at least two edges lifts to two edge-disjoint simple
cycles whose union is exactly the blowup of its path subgraph. -/
theorem simple_path_two_cycle_partition {V : Type*} (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    ∃ (x0 x1 : V × Bool) (c0 : (blowup G).Walk x0 x0)
      (c1 : (blowup G).Walk x1 x1),
      c0.IsCycle ∧ c1.IsCycle ∧ Disjoint c0.edgeSet c1.edgeSet ∧
      c0.edgeSet ∪ c1.edgeSet = (blowup p.toSubgraph.spanningCoe).edgeSet := by
  obtain ⟨c0, c1, hc0, hc1, hd, he⟩ := lifted_simple_path G p hp hlen
  refine ⟨_, _, c0, c1, hc0, hc1, hd, ?_⟩
  rw [he, simple_path_lift_edge_image G p hp]

/-- A one-edge simple path in an arbitrary graph lifts to a four-cycle
covering exactly its four clone edges. -/
theorem simple_path_one_cycle_partition {V : Type*} (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hlen : p.length = 1) :
    ∃ (x : V × Bool) (c : (blowup G).Walk x x),
      c.IsCycle ∧ c.length = 4 ∧
      c.edgeSet = (blowup p.toSubgraph.spanningCoe).edgeSet := by
  classical
  have hcopy : ∃ (w : Fin (p.length + 1) × Bool)
      (c : (blowup (pathGraph (p.length + 1))).Walk w w),
      c.IsCycle ∧ c.edgeSet = (blowup (pathGraph (p.length + 1))).edgeSet ∧ c.length = 4 := by
    rw [hlen]
    exact one_edge_blowup_cycle
  obtain ⟨w, c, hc, he, hl⟩ := hcopy
  have hf : Function.Injective p.pathGraphHom := hp.pathGraphCopy.injective
  refine ⟨_, c.map (blowupHom p.pathGraphHom), hc.map (blowupHom_injective _ hf), ?_, ?_⟩
  · simpa using hl
  · rw [Walk.edgeSet_map, he, simple_path_lift_edge_image G p hp]

/-- Every nonempty simple path lifts to either one or two edge-disjoint
simple cycles, with no lost, repeated, or extraneous edges. -/
theorem simple_path_lift_at_most_two {V : Type*} (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hlen : 0 < p.length) :
    (∃ (x : V × Bool) (c : (blowup G).Walk x x),
      c.IsCycle ∧ c.edgeSet = (blowup p.toSubgraph.spanningCoe).edgeSet) ∨
    (∃ (x0 x1 : V × Bool) (c0 : (blowup G).Walk x0 x0)
      (c1 : (blowup G).Walk x1 x1),
      c0.IsCycle ∧ c1.IsCycle ∧ Disjoint c0.edgeSet c1.edgeSet ∧
      c0.edgeSet ∪ c1.edgeSet = (blowup p.toSubgraph.spanningCoe).edgeSet) := by
  by_cases h : p.length = 1
  · obtain ⟨x, c, hc, _, he⟩ := simple_path_one_cycle_partition G p hp h
    exact Or.inl ⟨x, c, hc, he⟩
  · exact Or.inr (simple_path_two_cycle_partition G p hp (by omega))

/-- Independent clone blowup commutes with arbitrary unions of graphs. -/
theorem blowup_iSup {V : Type*} {ι : Sort*} (F : ι → SimpleGraph V) :
    blowup (⨆ i, F i) = ⨆ i, blowup (F i) := by
  ext x y
  simp [blowup, iSup_adj]

/-- Distinct source pieces are edge-disjoint exactly when their blowups are. -/
theorem blowup_disjoint_iff {V : Type*} (G H : SimpleGraph V) :
    Disjoint (blowup G) (blowup H) ↔ Disjoint G H := by
  rw [disjoint_iff_inf_le, disjoint_iff_inf_le]
  constructor
  · intro h x y hxy
    exact @h (x, false) (y, false) hxy
  · intro h x y hxy
    exact @h x.1 y.1 hxy

/-- In particular, disjoint source walks have disjoint lifted edge sets. -/
theorem disjoint_walk_blowups {V : Type*} (G : SimpleGraph V) {u v x y : V}
    (p : G.Walk u v) (q : G.Walk x y) (h : Disjoint p.edgeSet q.edgeSet) :
    Disjoint (blowup p.toSubgraph.spanningCoe).edgeSet
      (blowup q.toSubgraph.spanningCoe).edgeSet := by
  apply disjoint_edgeSet.mpr
  apply (blowup_disjoint_iff _ _).mpr
  apply disjoint_edgeSet.mp
  simpa [Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph] using h

/-- A zero-edge path contributes no lifted edges. -/
theorem simple_path_zero_lift {V : Type*} (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hlen : p.length = 0) :
    (blowup p.toSubgraph.spanningCoe).edgeSet = ∅ := by
  classical
  rw [← simple_path_lift_edge_image G p hp]
  have hbot : blowup (pathGraph (p.length + 1)) = ⊥ := by
    rw [hlen]
    ext x y
    rcases x with ⟨x, a⟩
    rcases y with ⟨y, b⟩
    fin_cases x
    fin_cases y
    simp [blowup, pathGraph_adj]
  have hs : (blowup (pathGraph (p.length + 1))).edgeSet = ∅ := by
    rw [hbot, edgeSet_bot]
  simp only [hs, Set.image_empty]

open scoped Classical in
/-- The subgraph of a simple cycle walk is connected and 2-regular, so it
is a cycle piece in the graph-level formulation. -/
theorem cycle_walk_connected_two_regular {V : Type*} [Fintype V] (G : SimpleGraph V)
    {x : V} (c : G.Walk x x) (hc : c.IsCycle) :
    c.toSubgraph.coe.Connected ∧ c.toSubgraph.coe.IsRegularOfDegree 2 := by
  refine ⟨c.toSubgraph_connected.coe, ?_⟩
  intro v
  rw [Subgraph.coe_degree, Subgraph.degree]
  have h := hc.ncard_neighborSet_toSubgraph_eq_two (c.mem_verts_toSubgraph.mp v.property)
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using h

open scoped Classical in
/-- Graph-level version: for a source path of at least two edges, its
blowup is partitioned into two connected 2-regular subgraphs of the ambient
blowup, with exactly the path-blowup edges. -/
theorem simple_path_two_regular_pieces {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    ∃ H0 H1 : (blowup G).Subgraph,
      (H0.coe.Connected ∧ H0.coe.IsRegularOfDegree 2) ∧
      (H1.coe.Connected ∧ H1.coe.IsRegularOfDegree 2) ∧
      Disjoint H0.edgeSet H1.edgeSet ∧
      H0.edgeSet ∪ H1.edgeSet = (blowup p.toSubgraph.spanningCoe).edgeSet := by
  obtain ⟨x0, x1, c0, c1, hc0, hc1, hd, he⟩ :=
    simple_path_two_cycle_partition G p hp hlen
  refine ⟨c0.toSubgraph, c1.toSubgraph,
    cycle_walk_connected_two_regular _ c0 hc0,
    cycle_walk_connected_two_regular _ c1 hc1, ?_, ?_⟩
  · simpa only [Walk.edgeSet_toSubgraph] using hd
  · simpa only [Walk.edgeSet_toSubgraph] using he

open scoped Classical in
/-- Graph-level version for the single-edge source path. -/
theorem simple_path_one_regular_piece {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : p.length = 1) :
    ∃ H : (blowup G).Subgraph,
      (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      H.edgeSet = (blowup p.toSubgraph.spanningCoe).edgeSet := by
  obtain ⟨x, c, hc, hl, he⟩ := simple_path_one_cycle_partition G p hp hlen
  exact ⟨c.toSubgraph, cycle_walk_connected_two_regular _ c hc,
    by simpa only [Walk.edgeSet_toSubgraph] using he⟩

end Erdos184.TwoClonePathLift

#print axioms Erdos184.TwoClonePathLift.path_blowup_two_cycles
#print axioms Erdos184.TwoClonePathLift.lifted_injective_path
#print axioms Erdos184.TwoClonePathLift.one_edge_blowup_cycle
#print axioms Erdos184.TwoClonePathLift.simple_path_one_cycle_partition
#print axioms Erdos184.TwoClonePathLift.simple_path_two_cycle_partition
#print axioms Erdos184.TwoClonePathLift.simple_path_lift_at_most_two

#print axioms Erdos184.TwoClonePathLift.simple_path_two_regular_pieces
#print axioms Erdos184.TwoClonePathLift.simple_path_one_regular_piece
#print axioms Erdos184.TwoClonePathLift.simple_path_zero_lift
#print axioms Erdos184.TwoClonePathLift.disjoint_walk_blowups
#print axioms Erdos184.TwoClonePathLift.blowup_iSup
