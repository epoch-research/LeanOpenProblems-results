import FormalConjecturesUtil

/-!
# Finite rooted graphs and their powers

The vertices of a rooted graph are `R ⊕ U`, with roots in `R` and nonroots in `U`.
Only independence of the roots is built into the structure. Finiteness, a chosen
bipartition, and connectedness are separate assumptions.

The `t`-th power has vertices `R ⊕ (Fin t × U)`: the roots are shared, while
nonroots in different copies are distinct and nonadjacent. Containment statements
use ordinary, not necessarily induced, `SimpleGraph.IsContained`.
-/

namespace Erdos571Proof

/-- A graph with specified, independent roots. No coloring or connectedness data
is required to construct a rooted graph. -/
structure RootedGraph (R U : Type*) where
  graph : SimpleGraph (R ⊕ U)
  root_independent : ∀ r s : R, ¬ graph.Adj (Sum.inl r) (Sum.inl s)

namespace RootedGraph

open SimpleGraph

variable {R U : Type*} (F : RootedGraph R U)

@[ext]
theorem ext {F H : RootedGraph R U} (h : F.graph = H.graph) : F = H := by
  cases F
  cases H
  cases h
  rfl

@[simp]
theorem not_adj_roots (r s : R) : ¬ F.graph.Adj (Sum.inl r) (Sum.inl s) :=
  F.root_independent r s

/-- Root independence ensures that every edge has a nonroot endpoint. -/
theorem edge_has_nonroot {e : Sym2 (R ⊕ U)} (he : e ∈ F.graph.edgeSet) :
    ∃ u : U, Sum.inr u ∈ e := by
  rcases e with ⟨r | u, s | v⟩
  · exact (F.root_independent r s he).elim
  · exact ⟨v, Sym2.mem_mk_right _ _⟩
  · exact ⟨u, Sym2.mem_mk_left _ _⟩
  · exact ⟨u, Sym2.mem_mk_left _ _⟩

/-- Adjacency in the rooted power, before packaging it as a simple graph. -/
def powerAdj (t : ℕ) : (R ⊕ (Fin t × U)) → (R ⊕ (Fin t × U)) → Prop
  | .inl _, .inl _ => False
  | .inl r, .inr (_, u) => F.graph.Adj (.inl r) (.inr u)
  | .inr (_, u), .inl r => F.graph.Adj (.inr u) (.inl r)
  | .inr (i, u), .inr (j, v) => i = j ∧ F.graph.Adj (.inr u) (.inr v)

/-- The union of `t` labelled copies of `F`, identifying their roots only. -/
def power (t : ℕ) : RootedGraph R (Fin t × U) where
  graph := {
    Adj := F.powerAdj t
    symm := ⟨by
      rintro (r | ⟨i, u⟩) (s | ⟨j, v⟩) h
      · exact h
      · exact h.symm
      · exact h.symm
      · exact ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨by
      rintro (r | ⟨i, u⟩) h
      · exact h
      · exact F.graph.loopless.irrefl (.inr u) h.2⟩ }
  root_independent := fun _ _ h => h

@[simp]
theorem power_adj_inl_inl (t : ℕ) (r s : R) :
    ¬ (F.power t).graph.Adj (.inl r) (.inl s) := fun h => h

@[simp]
theorem power_adj_inl_inr (t : ℕ) (r : R) (i : Fin t) (u : U) :
    (F.power t).graph.Adj (.inl r) (.inr (i, u)) ↔
      F.graph.Adj (.inl r) (.inr u) := Iff.rfl

@[simp]
theorem power_adj_inr_inl (t : ℕ) (i : Fin t) (u : U) (r : R) :
    (F.power t).graph.Adj (.inr (i, u)) (.inl r) ↔
      F.graph.Adj (.inr u) (.inl r) := Iff.rfl

@[simp]
theorem power_adj_inr_inr (t : ℕ) (i j : Fin t) (u v : U) :
    (F.power t).graph.Adj (.inr (i, u)) (.inr (j, v)) ↔
      i = j ∧ F.graph.Adj (.inr u) (.inr v) := Iff.rfl

instance powerDecidableAdj [DecidableRel F.graph.Adj] (t : ℕ) :
    DecidableRel (F.power t).graph.Adj := by
  intro x y
  cases x <;> cases y <;> dsimp [power, powerAdj] <;> infer_instance

/-- The vertex map of the `i`-th canonical copy. -/
def copyVertex {t : ℕ} (i : Fin t) : R ⊕ U → R ⊕ (Fin t × U)
  | .inl r => .inl r
  | .inr u => .inr (i, u)

@[simp]
theorem copyVertex_inl {t : ℕ} (i : Fin t) (r : R) :
    copyVertex (U := U) i (.inl r) = .inl r := rfl

@[simp]
theorem copyVertex_inr {t : ℕ} (i : Fin t) (u : U) :
    copyVertex (R := R) i (.inr u) = .inr (i, u) := rfl

theorem copyVertex_injective {t : ℕ} (i : Fin t) :
    Function.Injective (copyVertex (R := R) (U := U) i) := by
  rintro (r | u) (s | v) h <;> simp_all [copyVertex]

/-- A canonical copy is even an induced embedding. Ordinary copies below do not
require the host containment to be induced. -/
def powerEmbedding {t : ℕ} (i : Fin t) : F.graph ↪g (F.power t).graph where
  toFun := copyVertex i
  inj' := copyVertex_injective i
  map_rel_iff' := by
    rintro (r | u) (s | v) <;> simp

@[simp]
theorem powerEmbedding_apply {t : ℕ} (i : Fin t) (x : R ⊕ U) :
    F.powerEmbedding i x = copyVertex i x := rfl

/-- The `i`-th ordinary copy of `F` in its power. -/
def powerCopy {t : ℕ} (i : Fin t) : SimpleGraph.Copy F.graph (F.power t).graph :=
  (F.powerEmbedding i).toCopy

@[simp]
theorem powerCopy_apply {t : ℕ} (i : Fin t) (x : R ⊕ U) :
    F.powerCopy i x = copyVertex i x := rfl

/-- Forget the copy index. This is a homomorphism, not in general an embedding. -/
def powerProjection (t : ℕ) : (F.power t).graph →g F.graph where
  toFun := Sum.map id Prod.snd
  map_rel' := by
    rintro (r | ⟨i, u⟩) (s | ⟨j, v⟩) h
    · exact h.elim
    · exact h
    · exact h
    · exact h.2

@[simp]
theorem powerProjection_inl (t : ℕ) (r : R) :
    F.powerProjection t (.inl r) = .inl r := rfl

@[simp]
theorem powerProjection_inr (t : ℕ) (i : Fin t) (u : U) :
    F.powerProjection t (.inr (i, u)) = .inr u := rfl

@[simp]
theorem powerProjection_copyVertex {t : ℕ} (i : Fin t) (x : R ⊕ U) :
    F.powerProjection t (copyVertex i x) = x := by
  cases x <;> rfl

/-- Relabelling copy indices by an injection gives an induced embedding of powers. -/
def powerMap {s t : ℕ} (f : Fin s ↪ Fin t) :
    (F.power s).graph ↪g (F.power t).graph where
  toFun := Sum.map id (Prod.map f id)
  inj' := by
    rintro (r | ⟨i, u⟩) (q | ⟨j, v⟩) h <;> simp_all [f.injective.eq_iff]
  map_rel_iff' := by
    intro x y
    change (F.power t).graph.Adj (Sum.map id (Prod.map f id) x)
      (Sum.map id (Prod.map f id) y) ↔ (F.power s).graph.Adj x y
    rcases x with r | ⟨i, u⟩ <;> rcases y with q | ⟨j, v⟩ <;>
      simp [f.injective.eq_iff]

@[simp]
theorem powerMap_inl {s t : ℕ} (f : Fin s ↪ Fin t) (r : R) :
    F.powerMap f (.inl r) = .inl r := rfl

@[simp]
theorem powerMap_inr {s t : ℕ} (f : Fin s ↪ Fin t) (i : Fin s) (u : U) :
    F.powerMap f (.inr (i, u)) = .inr (f i, u) := rfl

/-- Powers are monotone for ordinary graph containment. -/
theorem power_isContained {s t : ℕ} (h : s ≤ t) :
    (F.power s).graph.IsContained (F.power t).graph :=
  ⟨(F.powerMap (Fin.castLEEmb h)).toCopy⟩

/-- Every positive power contains the original graph. -/
theorem isContained_power {t : ℕ} (ht : 0 < t) : F.graph.IsContained (F.power t).graph :=
  ⟨F.powerCopy ⟨0, ht⟩⟩

/-- Map a copy index and a base edge to the corresponding unordered power edge. -/
def powerEdge (t : ℕ) (p : Fin t × F.graph.edgeSet) : (F.power t).graph.edgeSet :=
  (F.powerCopy p.1).mapEdgeSet p.2

@[simp]
theorem powerEdge_val (t : ℕ) (i : Fin t) (e : F.graph.edgeSet) :
    (F.powerEdge t (i, e)).val = Sym2.map (copyVertex i) e.val := rfl

/-- Different copies have disjoint edge sets, since every base edge meets a nonroot. -/
theorem powerEdge_injective (t : ℕ) : Function.Injective (F.powerEdge t) := by
  rintro ⟨i, e⟩ ⟨j, e'⟩ h
  have heq := congrArg Subtype.val h
  change Sym2.map (copyVertex i) e.val = Sym2.map (copyVertex j) e'.val at heq
  obtain ⟨u, hu⟩ := F.edge_has_nonroot e.property
  have hui : Sum.inr (i, u) ∈ Sym2.map (copyVertex (R := R) i) e.val :=
    Sym2.mem_map.mpr ⟨.inr u, hu, rfl⟩
  rw [heq] at hui
  obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hui
  have hij : i = j := by
    cases x with
    | inl r => simp [copyVertex] at hx
    | inr v => exact (congrArg Prod.fst (Sum.inr.inj hx)).symm
  subst j
  exact congrArg (Prod.mk i) ((F.powerCopy i).mapEdgeSet.injective h)

/-- Every power edge belongs to a canonical copy. -/
theorem powerEdge_surjective (t : ℕ) : Function.Surjective (F.powerEdge t) := by
  rintro ⟨e, he⟩
  rcases e with ⟨r | ⟨i, u⟩, s | ⟨j, v⟩⟩
  · exact he.elim
  · exact ⟨(j, ⟨s(Sum.inl r, Sum.inr v), he⟩), rfl⟩
  · exact ⟨(i, ⟨s(Sum.inr u, Sum.inl s), he⟩), rfl⟩
  · change i = j ∧ F.graph.Adj (.inr u) (.inr v) at he
    obtain ⟨hij, hbase⟩ := he
    subst j
    exact ⟨(i, ⟨s(Sum.inr u, Sum.inr v), hbase⟩), rfl⟩

/-- The exact edge decomposition of a rooted power, valid even without finiteness. -/
noncomputable def powerEdgeEquiv (t : ℕ) :
    (Fin t × F.graph.edgeSet) ≃ (F.power t).graph.edgeSet :=
  Equiv.ofBijective (F.powerEdge t) ⟨F.powerEdge_injective t, F.powerEdge_surjective t⟩

@[simp]
theorem powerEdgeEquiv_apply (t : ℕ) (p : Fin t × F.graph.edgeSet) :
    F.powerEdgeEquiv t p = F.powerEdge t p := rfl

/-- In `edgeFinset` form, the exact edge count needs only finite edge sets. -/
theorem card_edgeFinset_power (t : ℕ) [Fintype F.graph.edgeSet]
    [Fintype (F.power t).graph.edgeSet] :
    (F.power t).graph.edgeFinset.card = t * F.graph.edgeFinset.card := by
  calc
    (F.power t).graph.edgeFinset.card = Fintype.card (Fin t × F.graph.edgeSet) :=
      SimpleGraph.edgeFinset_card.trans
        (Fintype.card_congr (F.powerEdgeEquiv t).symm)
    _ = t * F.graph.edgeFinset.card := by
      rw [Fintype.card_prod, Fintype.card_fin, SimpleGraph.card_edgeSet]

/-- The zeroth power has roots only and no edges. -/
@[simp]
theorem power_zero_graph : (F.power 0).graph = ⊥ := by
  ext x y
  rcases x with r | ⟨i, u⟩
  · rcases y with s | ⟨j, v⟩
    · simp
    · exact Fin.elim0 j
  · exact Fin.elim0 i

/-- The first power is canonically isomorphic to the base graph. -/
def powerOneIso : (F.power 1).graph ≃g F.graph where
  toFun := F.powerProjection 1
  invFun := copyVertex 0
  left_inv := by
    rintro (r | ⟨i, u⟩)
    · rfl
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
  right_inv := F.powerProjection_copyVertex 0
  map_rel_iff' := by
    intro x y
    change F.graph.Adj (F.powerProjection 1 x) (F.powerProjection 1 y) ↔
      (F.power 1).graph.Adj x y
    rcases x with r | ⟨i, u⟩ <;> rcases y with s | ⟨j, v⟩ <;> simp
    exact fun _ => Subsingleton.elim _ _

/-- A chosen Boolean bipartition, kept separate from `RootedGraph`. -/
abbrev Bicoloring := F.graph.Coloring Bool

/-- Convert an explicit Boolean bipartition to the `Fin 2` coloring used by
Mathlib's definition of bipartiteness. -/
def bicoloringToFin (c : F.Bicoloring) : F.graph.Coloring (Fin 2) :=
  F.graph.recolorOfEquiv finTwoEquiv.symm c

/-- Convert a Mathlib two-coloring to a Boolean bipartition. -/
def finColoringToBool (c : F.graph.Coloring (Fin 2)) : F.Bicoloring :=
  F.graph.recolorOfEquiv finTwoEquiv c

theorem isBipartite_iff_nonempty_bicoloring :
    F.graph.IsBipartite ↔ Nonempty F.Bicoloring :=
  ⟨fun ⟨c⟩ => ⟨F.finColoringToBool c⟩, fun ⟨c⟩ => ⟨F.bicoloringToFin c⟩⟩

/-- Pull any coloring back along the projection; roots retain their colors in
all copies. In particular this applies to both `Bool` and `Fin 2`. -/
def powerColoring {C : Type*} (c : F.graph.Coloring C) (t : ℕ) :
    (F.power t).graph.Coloring C := c.comp (F.powerProjection t)

@[simp]
theorem powerColoring_inl {C : Type*} (c : F.graph.Coloring C) (t : ℕ) (r : R) :
    F.powerColoring c t (.inl r) = c (.inl r) := rfl

@[simp]
theorem powerColoring_inr {C : Type*} (c : F.graph.Coloring C) (t : ℕ)
    (i : Fin t) (u : U) :
    F.powerColoring c t (.inr (i, u)) = c (.inr u) := rfl

@[simp]
theorem powerColoring_copyVertex {C : Type*} (c : F.graph.Coloring C) {t : ℕ}
    (i : Fin t) (x : R ⊕ U) : F.powerColoring c t (copyVertex i x) = c x := by
  cases x <;> rfl

theorem power_colorable (t : ℕ) {n : ℕ} (h : F.graph.Colorable n) :
    (F.power t).graph.Colorable n := ⟨F.powerColoring h.some t⟩

/-- Every power of a bipartite rooted graph is bipartite, including the zeroth. -/
theorem power_isBipartite (t : ℕ) (h : F.graph.IsBipartite) :
    (F.power t).graph.IsBipartite := F.power_colorable t h

theorem power_isBipartite_iff {t : ℕ} (ht : 0 < t) :
    (F.power t).graph.IsBipartite ↔ F.graph.IsBipartite :=
  ⟨fun h => h.of_hom (F.powerCopy ⟨0, ht⟩).toHom, F.power_isBipartite t⟩

/-- Positive powers of a connected graph with at least one root are connected.
No nonemptiness assumption on `U` is necessary. -/
theorem power_connected [Nonempty R] {t : ℕ} (ht : 0 < t) (h : F.graph.Connected) :
    (F.power t).graph.Connected := by
  obtain ⟨r⟩ := ‹Nonempty R›
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨Sum.inl r, ?_⟩
  rintro (s | ⟨i, u⟩)
  · exact (h (.inl r) (.inl s)).map (F.powerCopy ⟨0, ht⟩).toHom
  · exact (h (.inl r) (.inr u)).map (F.powerCopy i).toHom

/-- Adjacent vertices lie on opposite sides of a chosen Boolean bipartition. -/
theorem adj_color_cases (c : F.Bicoloring) {x y : R ⊕ U} (h : F.graph.Adj x y) :
    (c x = false ∧ c y = true) ∨ (c x = true ∧ c y = false) := by
  have hne := c.valid h
  cases hx : c x <;> cases hy : c y <;> simp_all

/-- An edge oriented from the `false` side to the `true` side. The roots need not
all belong to the same side of the bipartition. -/
def OrientedEdge (c : F.Bicoloring) :=
  {p : (R ⊕ U) × (R ⊕ U) // F.graph.Adj p.1 p.2 ∧ c p.1 = false ∧ c p.2 = true}

/-- Forget the orientation of a bipartite edge. -/
def unorientEdge (c : F.Bicoloring) (e : F.OrientedEdge c) : F.graph.edgeSet :=
  ⟨s(e.val.1, e.val.2), e.property.1⟩

theorem unorientEdge_injective (c : F.Bicoloring) :
    Function.Injective (F.unorientEdge c) := by
  rintro ⟨⟨x, y⟩, hxy, hx, hy⟩ ⟨⟨z, w⟩, hzw, hz, hw⟩ heq
  have heq' := Sym2.eq_iff.mp (congrArg Subtype.val heq)
  rcases heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · have : false = true := hx.symm.trans hw
    cases this

theorem unorientEdge_surjective (c : F.Bicoloring) :
    Function.Surjective (F.unorientEdge c) := by
  rintro ⟨⟨x, y⟩, h⟩
  rcases F.adj_color_cases c h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨⟨(x, y), h, hx, hy⟩, rfl⟩
  · refine ⟨⟨(y, x), h.symm, hy, hx⟩, ?_⟩
    apply Subtype.ext
    exact Sym2.eq_swap

/-- Each unordered edge has exactly one orientation from `false` to `true`.
Use the inverse equivalence to choose ordered endpoints of an unordered edge. -/
noncomputable def orientedEdgeEquiv (c : F.Bicoloring) :
    F.OrientedEdge c ≃ F.graph.edgeSet :=
  Equiv.ofBijective (F.unorientEdge c)
    ⟨F.unorientEdge_injective c, F.unorientEdge_surjective c⟩

@[simp]
theorem orientedEdgeEquiv_apply (c : F.Bicoloring) (e : F.OrientedEdge c) :
    F.orientedEdgeEquiv c e = F.unorientEdge c e := rfl

/-- The number of unordered edges. `Nat.card` avoids exposing a choice of
`DecidableRel` in the finite counting API. -/
noncomputable def edgeCount [Fintype R] [Fintype U] : ℕ := Nat.card F.graph.edgeSet

section Finite

variable [Fintype R] [Fintype U]

/-- The number of vertices in the base graph. -/
@[simp]
theorem card_vertices : Fintype.card (R ⊕ U) = Fintype.card R + Fintype.card U :=
  Fintype.card_sum

/-- Roots are counted once, and nonroots once per copy. This also holds for `t = 0`. -/
@[simp]
theorem card_power_vertices (t : ℕ) :
    Fintype.card (R ⊕ (Fin t × U)) = Fintype.card R + t * Fintype.card U := by
  simp

/-- The instance-independent count agrees with Mathlib's edge finset count. -/
theorem edgeCount_eq_card_edgeFinset [Fintype F.graph.edgeSet] :
    F.edgeCount = F.graph.edgeFinset.card := by
  rw [edgeCount, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]

@[simp]
theorem edgeCount_power (t : ℕ) : (F.power t).edgeCount = t * F.edgeCount := by
  unfold edgeCount
  rw [← Nat.card_congr (F.powerEdgeEquiv t), Nat.card_prod, Nat.card_fin]

/-- Unordered edges meeting `S` in at least one nonroot endpoint. An edge with
both endpoints in `S` occurs only once. -/
noncomputable def incidentEdges (S : Finset U) : Finset (Sym2 (R ⊕ U)) := by
  classical
  exact F.graph.edgeFinset.filter (fun e => ∃ u ∈ S, Sum.inr u ∈ e)

@[simp]
theorem mem_incidentEdges (S : Finset U) (e : Sym2 (R ⊕ U)) :
    e ∈ F.incidentEdges S ↔ e ∈ F.graph.edgeSet ∧ ∃ u ∈ S, Sum.inr u ∈ e := by
  classical
  simp [incidentEdges]

/-- The number of edges with a nonroot endpoint in `S`. -/
noncomputable def incidentCount (S : Finset U) : ℕ := (F.incidentEdges S).card

theorem incidentEdges_subset_edgeFinset (S : Finset U) [Fintype F.graph.edgeSet] :
    F.incidentEdges S ⊆ F.graph.edgeFinset := by
  intro e he
  exact SimpleGraph.mem_edgeFinset.mpr ((F.mem_incidentEdges S e).mp he).1

@[simp]
theorem incidentEdges_empty : F.incidentEdges ∅ = ∅ := by
  classical
  ext e
  simp

@[simp]
theorem incidentCount_empty : F.incidentCount ∅ = 0 := by
  simp [incidentCount]

/-- Every base edge meets the full nonroot set, by root independence. -/
@[simp]
theorem incidentEdges_univ [Fintype F.graph.edgeSet] :
    F.incidentEdges Finset.univ = F.graph.edgeFinset := by
  classical
  ext e
  simp only [mem_incidentEdges, SimpleGraph.mem_edgeFinset]
  constructor
  · exact And.left
  · intro he
    obtain ⟨u, hu⟩ := F.edge_has_nonroot he
    exact ⟨he, u, Finset.mem_univ u, hu⟩

@[simp]
theorem incidentCount_univ : F.incidentCount Finset.univ = F.edgeCount := by
  classical
  rw [incidentCount, F.incidentEdges_univ, F.edgeCount_eq_card_edgeFinset]

theorem incidentEdges_mono {S T : Finset U} (h : S ⊆ T) :
    F.incidentEdges S ⊆ F.incidentEdges T := by
  intro e he
  obtain ⟨he, u, hu, hue⟩ := (F.mem_incidentEdges S e).mp he
  exact (F.mem_incidentEdges T e).mpr ⟨he, u, h hu, hue⟩

theorem incidentCount_mono {S T : Finset U} (h : S ⊆ T) :
    F.incidentCount S ≤ F.incidentCount T :=
  Finset.card_le_card (F.incidentEdges_mono h)

theorem incidentCount_le_edgeCount (S : Finset U) : F.incidentCount S ≤ F.edgeCount := by
  classical
  rw [F.edgeCount_eq_card_edgeFinset]
  exact Finset.card_le_card (F.incidentEdges_subset_edgeFinset S)

/-- Balancedness without division: every nonroot subset meets at least the
proportional number of edges. The empty subset is permitted and gives `0 ≤ 0`.
Nonemptiness and positive density are intentionally separate assumptions. -/
def Balanced : Prop :=
  ∀ S : Finset U, F.edgeCount * S.card ≤ Fintype.card U * F.incidentCount S

theorem balanced_iff_nonempty : F.Balanced ↔
    ∀ S : Finset U, S.Nonempty →
      F.edgeCount * S.card ≤ Fintype.card U * F.incidentCount S := by
  constructor
  · exact fun h S _ => h S
  · intro h S
    by_cases hS : S.Nonempty
    · exact h S hS
    · have hS' : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      simp [hS']

/-- A nonempty subset of a balanced graph of positive density meets an edge. -/
theorem Balanced.incident_pos {F : RootedGraph R U} (h : F.Balanced)
    (he : 0 < F.edgeCount) {S : Finset U} (hS : S.Nonempty) :
    0 < F.incidentCount S := by
  have hprod : 0 < F.edgeCount * S.card := Nat.mul_pos he (Finset.card_pos.mpr hS)
  exact Nat.pos_of_mul_pos_left (lt_of_lt_of_le hprod (h S))

/-- With both a root and a nonroot, connectedness forces a positive edge count. -/
theorem edgeCount_pos_of_connected [Nonempty R] [Nonempty U] (h : F.graph.Connected) :
    0 < F.edgeCount := by
  classical
  obtain ⟨r⟩ := ‹Nonempty R›
  obtain ⟨u⟩ := ‹Nonempty U›
  rw [F.edgeCount_eq_card_edgeFinset, Finset.card_pos, SimpleGraph.edgeFinset_nonempty]
  intro hbot
  have hr := h (.inl r) (.inr u)
  rw [hbot, SimpleGraph.reachable_bot] at hr
  cases hr

end Finite

end RootedGraph
end Erdos571Proof
