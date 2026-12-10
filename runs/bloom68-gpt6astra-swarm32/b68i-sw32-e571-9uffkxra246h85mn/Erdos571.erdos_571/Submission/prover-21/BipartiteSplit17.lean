import FormalConjecturesUtil

/-!
# Relabel a rooted bipartite graph by its two color classes

This is a purely isomorphic change of vertex type.  It preserves all finite counts,
connectivity, independent roots and fractional incidence allocations.
-/

open Function Finset SimpleGraph

namespace Erdos571.BipartiteSplit

variable {V : Type*}

abbrev Left (c : V → Fin 2) := {v : V // c v = 0}
abbrev Right (c : V → Fin 2) := {v : V // c v = 1}
abbrev Vertex (c : V → Fin 2) := Left c ⊕ Right c

def original (c : V → Fin 2) : Vertex c → V := Sum.elim Subtype.val Subtype.val

@[simp] theorem original_left (c : V → Fin 2) (v : Left c) :
    original c (.inl v) = v := rfl

@[simp] theorem original_right (c : V → Fin 2) (v : Right c) :
    original c (.inr v) = v := rfl

theorem original_injective (c : V → Fin 2) : Injective (original c) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · have hc : (0 : Fin 2) = 1 := a.property.symm.trans ((congrArg c h).trans b.property)
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) hc)
  · have hc : (1 : Fin 2) = 0 := a.property.symm.trans ((congrArg c h).trans b.property)
    exact False.elim ((by decide : (1 : Fin 2) ≠ 0) hc)
  · exact congrArg Sum.inr (Subtype.ext h)

theorem original_surjective (c : V → Fin 2) : Surjective (original c) := by
  intro v
  by_cases h : c v = 0
  · exact ⟨.inl ⟨v, h⟩, rfl⟩
  · have h' : c v = 1 := by omega
    exact ⟨.inr ⟨v, h'⟩, rfl⟩

noncomputable def equiv (c : V → Fin 2) : Vertex c ≃ V :=
  Equiv.ofBijective (original c) ⟨original_injective c, original_surjective c⟩

@[simp] theorem equiv_apply (c : V → Fin 2) (v : Vertex c) :
    equiv c v = original c v := rfl

def graph (G : SimpleGraph V) (c : V → Fin 2) : SimpleGraph (Vertex c) :=
  G.comap (original c)

noncomputable def iso (G : SimpleGraph V) (c : V → Fin 2) : graph G c ≃g G :=
  SimpleGraph.Iso.comap (equiv c) G

@[simp] theorem iso_apply (G : SimpleGraph V) (c : V → Fin 2) (v : Vertex c) :
    iso G c v = original c v := rfl

theorem no_left_edges (G : SimpleGraph V) (c : V → Fin 2)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (a b : Left c) :
    ¬ (graph G c).Adj (.inl a) (.inl b) := by
  intro hab
  exact hc a b hab (a.property.trans b.property.symm)

theorem no_right_edges (G : SimpleGraph V) (c : V → Fin 2)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (a b : Right c) :
    ¬ (graph G c).Adj (.inr a) (.inr b) := by
  intro hab
  exact hc a b hab (a.property.trans b.property.symm)

def roots (R : Set V) (c : V → Fin 2) : Set (Vertex c) := original c ⁻¹' R

@[simp] theorem mem_roots (R : Set V) (c : V → Fin 2) (v : Vertex c) :
    v ∈ roots R c ↔ original c v ∈ R := Iff.rfl

noncomputable def rootsEquiv (R : Set V) (c : V → Fin 2) : roots R c ≃ R :=
  (equiv c).subtypeEquivOfSubtype

noncomputable def nonrootsEquiv (R : Set V) (c : V → Fin 2) :
    {v : Vertex c // v ∉ roots R c} ≃ {v : V // v ∉ R} :=
  (equiv c).subtypeEquiv (p := fun v => v ∉ roots R c) (q := fun v => v ∉ R)
    (fun _ => Iff.rfl)

@[simp] theorem rootsEquiv_val (R : Set V) (c : V → Fin 2) (v : roots R c) :
    (rootsEquiv R c v).val = original c v.val := rfl

@[simp] theorem nonrootsEquiv_val (R : Set V) (c : V → Fin 2)
    (v : {v : Vertex c // v ∉ roots R c}) :
    (nonrootsEquiv R c v).val = original c v.val := rfl

theorem roots_nonempty_iff (R : Set V) (c : V → Fin 2) :
    (roots R c).Nonempty ↔ R.Nonempty := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨original c v, hv⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := original_surjective c v
    exact ⟨u, hv⟩

theorem roots_independent (G : SimpleGraph V) (R : Set V) (c : V → Fin 2)
    (hR : G.IsIndepSet R) : (graph G c).IsIndepSet (roots R c) := by
  intro u hu v hv huv hadj
  exact hR hu hv (fun h => huv (original_injective c h)) hadj

theorem connected_iff (G : SimpleGraph V) (c : V → Fin 2) :
    (graph G c).Connected ↔ G.Connected := (iso G c).connected_iff

theorem preconnected_iff (G : SimpleGraph V) (c : V → Fin 2) :
    (graph G c).Preconnected ↔ G.Preconnected := (iso G c).preconnected_iff

theorem isTree_iff (G : SimpleGraph V) (c : V → Fin 2) :
    (graph G c).IsTree ↔ G.IsTree := (iso G c).isTree_iff

theorem no_isolated (G : SimpleGraph V) (c : V → Fin 2)
    (hG : ∀ v, ∃ w, G.Adj v w) : ∀ v, ∃ w, (graph G c).Adj v w := by
  intro v
  obtain ⟨w, hw⟩ := hG (original c v)
  obtain ⟨u, rfl⟩ := original_surjective c w
  exact ⟨u, hw⟩

open scoped Classical in
theorem card_vertex [Fintype V] (c : V → Fin 2) :
    Fintype.card (Vertex c) = Fintype.card V := Fintype.card_congr (equiv c)

open scoped Classical in
theorem card_roots [Fintype V] (R : Set V) (c : V → Fin 2) :
    Fintype.card (roots R c) = Fintype.card R := Fintype.card_congr (rootsEquiv R c)

open scoped Classical in
theorem card_nonroots [Fintype V] (R : Set V) (c : V → Fin 2) :
    Fintype.card {v : Vertex c // v ∉ roots R c} = Fintype.card {v : V // v ∉ R} :=
  Fintype.card_congr (nonrootsEquiv R c)

open scoped Classical in
theorem card_edges [Fintype V] (G : SimpleGraph V) (c : V → Fin 2) :
    Fintype.card (graph G c).edgeSet = Fintype.card G.edgeSet :=
  Fintype.card_congr (iso G c).mapEdgeSet

open scoped Classical in
theorem card_edgeFinset [Fintype V] (G : SimpleGraph V) (c : V → Fin 2) :
    (graph G c).edgeFinset.card = G.edgeFinset.card := (iso G c).card_edgeFinset_eq

theorem extremalNumber_eq (G : SimpleGraph V) (c : V → Fin 2) (n : ℕ) :
    extremalNumber n (graph G c) = extremalNumber n G :=
  extremalNumber_congr rfl (iso G c)

/-- Nonroots in each color class become actual nonroot vertices in each summand. -/
theorem nonroot_left (R : Set V) (c : V → Fin 2)
    (h : ∃ v ∉ R, c v = 0) : ∃ a : Left c, (Sum.inl a : Vertex c) ∉ roots R c := by
  obtain ⟨v, hv, hc⟩ := h
  exact ⟨⟨v, hc⟩, hv⟩

theorem nonroot_right (R : Set V) (c : V → Fin 2)
    (h : ∃ v ∉ R, c v = 1) : ∃ b : Right c, (Sum.inr b : Vertex c) ∉ roots R c := by
  obtain ⟨v, hv, hc⟩ := h
  exact ⟨⟨v, hc⟩, hv⟩

/-- Edge incidence is unchanged under the relabeling. -/
theorem mem_edge_iff (G : SimpleGraph V) (c : V → Fin 2)
    (v : Vertex c) (e : (graph G c).edgeSet) :
    original c v ∈ ((iso G c).mapEdgeSet e : Sym2 V) ↔ v ∈ (e : Sym2 (Vertex c)) := by
  change original c v ∈ Sym2.map (original c) (e : Sym2 (Vertex c)) ↔ _
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨u, hu, huv⟩
    exact original_injective c huv ▸ hu
  · intro hv
    exact ⟨v, hv, rfl⟩

/-- Pull an incidence allocation back through the graph isomorphism. -/
noncomputable def allocation (G : SimpleGraph V) (R : Set V) (c : V → Fin 2)
    (w : {v : V // v ∉ R} → G.edgeSet → ℚ) :
    {v : Vertex c // v ∉ roots R c} → (graph G c).edgeSet → ℚ :=
  fun u e => w (nonrootsEquiv R c u) ((iso G c).mapEdgeSet e)

theorem allocation_nonneg (G : SimpleGraph V) (R : Set V) (c : V → Fin 2)
    (w : {v : V // v ∉ R} → G.edgeSet → ℚ) (hw : ∀ u e, 0 ≤ w u e) :
    ∀ u e, 0 ≤ allocation G R c w u e := fun _ _ => hw _ _

theorem allocation_supported (G : SimpleGraph V) (R : Set V) (c : V → Fin 2)
    (w : {v : V // v ∉ R} → G.edgeSet → ℚ)
    (hw : ∀ u e, w u e ≠ 0 → u.val ∈ (e : Sym2 V)) :
    ∀ u e, allocation G R c w u e ≠ 0 → u.val ∈ (e : Sym2 (Vertex c)) := by
  intro u e h
  exact (mem_edge_iff G c u.val e).mp (hw _ _ h)

open scoped Classical in
theorem allocation_column [Fintype V] (G : SimpleGraph V) (R : Set V) (c : V → Fin 2)
    (w : {v : V // v ∉ R} → G.edgeSet → ℚ)
    (hw : ∀ e, ∑ u, w u e = 1) :
    ∀ e, ∑ u, allocation G R c w u e = 1 := by
  intro e
  unfold allocation
  rw [(nonrootsEquiv R c).sum_comp (fun u => w u ((iso G c).mapEdgeSet e))]
  exact hw _

open scoped Classical in
theorem allocation_row [Fintype V] (G : SimpleGraph V) (R : Set V) (c : V → Fin 2)
    (w : {v : V // v ∉ R} → G.edgeSet → ℚ) (ρ : ℚ)
    (hw : ∀ u, ∑ e, w u e = ρ) :
    ∀ u, ∑ e, allocation G R c w u e = ρ := by
  intro u
  unfold allocation
  rw [(iso G c).mapEdgeSet.sum_comp]
  exact hw _

end Erdos571.BipartiteSplit
