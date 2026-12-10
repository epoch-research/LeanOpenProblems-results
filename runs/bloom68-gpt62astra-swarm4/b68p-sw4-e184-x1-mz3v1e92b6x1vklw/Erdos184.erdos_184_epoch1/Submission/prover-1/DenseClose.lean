import Submission.DenseTypes
import Submission.ClientClose

/-!
# Closing the client paths of a dense sample

The leftover client graph and the internal edges omitted at sampling together
cost at most `5 * Fintype.card V` singles. The routed paths and the remaining
cut are then paid for by `EG.Close.close_of_edge_count` on the original graph.
-/

open SimpleGraph Finset

namespace EGDense

variable {V : Type*} {G : SimpleGraph V}

theorem PathItem.length_pos (p : PathItem G) : 0 < p.walk.length :=
  Nat.pos_of_ne_zero fun h ↦ p.different (Walk.eq_of_length_eq_zero h)

variable [Fintype V]

/-- Adjacency of the spanning graph restricted to edges internal to `S`. -/
theorem inside_adj {S : Finset V} {x y : V} :
    (inside G S).Adj x y ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S := by
  constructor
  · intro h
    exact ⟨h.1.1, Sym2.forall_mem_pair.mp h.1.2⟩
  · rintro ⟨h, hS⟩
    exact ⟨⟨h, Sym2.forall_mem_pair.mpr hS⟩, h.ne⟩

theorem inside_le (G : SimpleGraph V) (S : Finset V) : inside G S ≤ G :=
  fun _ _ h ↦ (inside_adj.mp h).1

variable {b : ℕ} {C : CellData G b} {F : FanData G b C} {T : Finset V}

theorem Sample.client_le (s : Sample G b C F T) : s.client ≤ G :=
  s.le_inside.trans (inside_le G s.S)

/-- A nonempty walk using only client edges is supported in the sample, even
if the walk is given in a different ambient graph. -/
theorem Sample.mem_of_mem_walk_support (s : Sample G b C F T) {J : SimpleGraph V} {x y v : V}
    (w : J.Walk x y) (hpos : 0 < w.length) (he : w.edgeSet ⊆ s.client.edgeSet)
    (hv : v ∈ w.support) : v ∈ s.S := by
  have hn : ¬w.Nil := fun h ↦ hpos.ne' h.length_eq_zero
  obtain ⟨e, hwe, hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hn).mp hv
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hve
  exact (inside_adj.mp (s.le_inside (he hwe))).2.1

/-- In particular, both ends and all interior vertices of a client path are sampled. -/
theorem Sample.mem_of_mem_path_support (s : Sample G b C F T) (p : PathItem s.client)
    {v : V} (hv : v ∈ p.walk.support) : v ∈ s.S :=
  s.mem_of_mem_walk_support p.walk p.length_pos p.walk.edges_subset_edgeSet hv

open scoped Classical in
/-- Given ambient connectors for an edge-disjoint client path cover up to `H`,
retain the marked vertices `T ∩ s.S` and saturate them in a graph of linear cost.
There is no need to assume that the leftover graph is disjoint from the paths. -/
theorem close_of_connectors {ι : Type*} [Fintype ι] (s : Sample G b C F T)
    (p : ι → PathItem s.client) (q : ∀ i, G.Walk (p i).src (p i).dst)
    (hqPath : ∀ i, (q i).IsPath) (hqLong : ∀ i, 2 ≤ (q i).length)
    (hqOutside : ∀ i v, v ∈ (q i).support → v ∈ s.S → v = (p i).src ∨ v = (p i).dst)
    (hqDisj : Pairwise fun i j ↦ Disjoint (q i).edgeSet (q j).edgeSet)
    (hpDisj : Pairwise fun i j ↦ Disjoint (p i).walk.edgeSet (p j).walk.edgeSet)
    (hcard : Fintype.card ι ≤ 8 * Fintype.card V)
    (H : SimpleGraph V) (hH : H ≤ s.client) (hTiny : H.edgeFinset.card ≤ 4 * Fintype.card V)
    (hCover : ∀ ⦃x y⦄, s.client.Adj x y → H.Adj x y ∨ ∃ i, s(x,y) ∈ (p i).walk.edgeSet) :
    ∃ (P : SimpleGraph V) (X : Finset V), P ≤ G ∧ X ⊆ T ∧ T.card ≤ 200 * X.card ∧
      (∀ x ∈ X, ∀ y, G.Adj x y → P.Adj x y) ∧ EG.Fits P (16 * Fintype.card V) := by
  classical
  let w (i : ι) := (p i).walk.mapLe s.client_le
  have hwEdges (i : ι) : (w i).edgeSet = (p i).walk.edgeSet := Walk.edgeSet_mapLe_eq_edgeSet ..
  have routed : EG.Close.Routed (s.S : Set V) w q := by
    refine ⟨fun i ↦ (p i).path.mapLe s.client_le, hqPath, hqLong, ?_, hqOutside, ?_, hqDisj⟩
    · intro i v hv
      apply s.mem_of_mem_walk_support (w i) _ _ hv
      · simpa only [w, Walk.length_mapLe] using (p i).length_pos
      · rw [hwEdges]; exact (p i).walk.edges_subset_edgeSet
    · simpa only [hwEdges] using hpDisj
  let K := H ⊔ (inside G s.S \ s.client)
  have hKG : K ≤ G := sup_le (hH.trans s.client_le) (sdiff_le.trans (inside_le G s.S))
  have hK : K.edgeFinset.card ≤ 5 * Fintype.card V := by
    calc
      K.edgeFinset.card = (H.edgeFinset ∪ ((inside G s.S).edgeFinset \ s.client.edgeFinset)).card := by
        simp only [K, edgeFinset_sup, edgeFinset_sdiff]
      _ ≤ H.edgeFinset.card + ((inside G s.S).edgeFinset \ s.client.edgeFinset).card := card_union_le ..
      _ ≤ _ := by have := s.omitted; omega
  have internal : ∀ x ∈ (s.S : Set V), ∀ y ∈ (s.S : Set V), G.Adj x y →
      K.Adj x y ∨ ∃ i, s(x,y) ∈ (w i).edgeSet := by
    intro x hx y hy hxy
    by_cases hc : s.client.Adj x y
    · rcases hCover hc with hh | ⟨i, hi⟩
      · exact Or.inl (Or.inl hh)
      · exact Or.inr ⟨i, by rwa [hwEdges]⟩
    · exact Or.inl (Or.inr ⟨inside_adj.mpr ⟨hxy, hx, hy⟩, hc⟩)
  obtain ⟨P, hPG, hsat, hfit⟩ := EG.Close.close_of_edge_count (s.S : Set V) w q routed hKG hK internal
  exact ⟨P, T ∩ s.S, hPG, inter_subset_left, s.marked,
    fun x hx ↦ hsat x (mem_inter.mp hx).2, EG.Close.fits_mono hfit (by omega)⟩

end EGDense
