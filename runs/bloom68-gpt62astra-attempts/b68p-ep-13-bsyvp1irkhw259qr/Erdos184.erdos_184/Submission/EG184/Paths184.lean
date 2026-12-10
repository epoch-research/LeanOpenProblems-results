import Submission.EG184.Paths184Trails

/-!
# A linear edge partition into simple paths

For a finite simple graph on `n` vertices, `EG184Work.exists_path_partition`
gives an exact edge partition into at most `2 * n` **nonempty simple paths**.
Every vertex is an endpoint of at most four paths. No cycles or trimmed edges
are needed for these (non-sharp) constants. `EG184Work.exists_indexed_path_partition`
gives explicit `Fin k`-indexed walks and unique edge ownership. `EG184Work.exists_path_decomposition`
packages the same linear bound using `SimpleGraph.IsDecomposition`.

The proof uses spare path starts and prefix reversals (`Paths184Exchange`),
with longest trails used only to order the edge insertions (`Paths184Trails`).
It does not assume the sharp paths-and-cycles theorem of Lovász.
-/

open SimpleGraph
open scoped Classical

namespace EG184Work
namespace PathPartition

variable {V : Type*} {G : SimpleGraph V}

/-- A family of nonempty simple paths whose undirected edge sets partition `E`.
Simplicity is the field `Part.simple` of each bundled walk. -/
structure ExactOn (E : Set (Sym2 V)) (D : Finset (Part G)) : Prop where
  positive : ∀ P ∈ D, 0 < P.walk.length
  disjoint : (D : Set (Part G)).PairwiseDisjoint fun P ↦ P.walk.toSubgraph.edgeSet
  cover : (⋃ P ∈ D, P.walk.toSubgraph.edgeSet) = E

/-- Distinct paths in an edge-nodup system have disjoint edge sets, regardless
of their orientations. -/
private theorem separate {D : Multiset (Part G)} (hn : (edges D).Nodup) {A B : Part G}
    (hA : A ∈ D) (hB : B ∈ D) (hab : A ≠ B) :
    Disjoint A.walk.toSubgraph.edgeSet B.walk.toSubgraph.edgeSet := by
  obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem hA
  have hb : B ∈ S := (Multiset.mem_cons.mp hB).resolve_left hab.symm
  rw [edges_cons] at hn
  apply Set.disjoint_left.mpr
  intro e ha he
  exact Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hn)
    (A.walk.mem_edges_toSubgraph.mp ha : e ∈ A.es)
    (Multiset.mem_bind.mpr ⟨B, hb, B.walk.mem_edges_toSubgraph.mp he⟩)

/-- The start/finish fibers of a subfamily have size at most two if the
corresponding multiset of endpoints consists of two sets. -/
private theorem fiber_le_two {α : Type*} (f : α → V) {F : Finset α} {D : Multiset α}
    (hF : F.val ≤ D) {S T : Finset V} (h : D.map f = S.val + T.val) (v : V) :
    (F.filter fun P ↦ f P = v).card ≤ 2 := by
  classical
  have hc := Multiset.count_le_of_le v (Multiset.map_le_map (f := f) hF)
  rw [h, Multiset.count_add, Multiset.count_map] at hc
  have h1 := Multiset.nodup_iff_count_le_one.mp S.nodup v
  have h2 := Multiset.nodup_iff_count_le_one.mp T.nodup v
  suffices (F.filter fun P ↦ v = f P).card ≤ 2 by simpa only [eq_comm] using this
  change (F.val.filter fun P ↦ v = f P).card ≤ 2
  omega

/-- Version for any prescribed finite subset of the host's edges, keeping the
orientations. At most two paths start at a given vertex and at most two finish
there. -/
theorem exists_on [Fintype V] (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ F : Finset (Part G), ExactOn (E : Set (Sym2 V)) F ∧ F.card ≤ 2 * Fintype.card V ∧
      ∀ v : V, (F.filter fun P ↦ P.start = v).card ≤ 2 ∧
        (F.filter fun P ↦ P.finish = v).card ≤ 2 := by
  classical
  obtain ⟨D, S, T, hD, hS, hT, _, _⟩ := system G E hE
  let F := D.toFinset.filter fun P ↦ 0 < P.walk.length
  have hmem {P : Part G} : P ∈ F ↔ P ∈ D ∧ 0 < P.walk.length := by simp [F]
  have hF : F.val ≤ D := (Finset.val_le_iff.mpr (Finset.filter_subset ..)).trans
    (Multiset.dedup_le D)
  have hn : (edges D).Nodup := hD ▸ E.nodup
  refine ⟨F, ⟨fun _ hP ↦ (hmem.mp hP).2, ?_, ?_⟩, ?_, ?_⟩
  · intro A ha B hb hab
    exact separate hn (hmem.mp ha).1 (hmem.mp hb).1 hab
  · ext e
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe]
    constructor
    · rintro ⟨P, hP, he⟩
      have hd : e ∈ edges D := Multiset.mem_bind.mpr
        ⟨P, (hmem.mp hP).1, P.walk.mem_edges_toSubgraph.mp he⟩
      rw [hD] at hd
      exact hd
    · intro he
      have hd : e ∈ edges D := hD ▸ he
      obtain ⟨P, hP, hp⟩ := Multiset.mem_bind.mp hd
      change e ∈ P.walk.edges at hp
      exact ⟨P, hmem.mpr ⟨hP, P.walk.length_edges ▸ List.length_pos_of_mem hp⟩,
        P.walk.mem_edges_toSubgraph.mpr hp⟩
  · have hcard := congrArg Multiset.card hS
    simp only [starts, Multiset.card_map, Multiset.card_add, Finset.card_val, Finset.card_univ]
      at hcard
    have hle : F.card ≤ D.card := Multiset.card_le_card hF
    have := S.card_le_univ
    omega
  · intro v
    exact ⟨fiber_le_two _ hF hS v, fiber_le_two _ hF hT v⟩

/-- Forgetting the orientations of the path traces gives an edge decomposition
in the sense used by `CyclePack184`. -/
theorem ExactOn.toDecomposition {D : Finset (Part G)} (hD : ExactOn G.edgeSet D) :
    IsDecomposition G (D.image fun P ↦ P.walk.toSubgraph) := by
  classical
  constructor
  · intro H hH K hK hne
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hK
    exact hD.disjoint hP hQ (ne_of_apply_ne (fun P : Part G ↦ P.walk.toSubgraph) hne)
  · change (⋃ H ∈ (↑(D.image fun P ↦ P.walk.toSubgraph) : Set G.Subgraph), H.edgeSet) = _
    rw [Finset.coe_image, Set.biUnion_image]
    exact hD.cover

end PathPartition

open PathPartition

variable {V : Type*} [Fintype V]

/-- **Linear path partition, with sparse ends.** The paths are all simple and
nonempty; their traces are pairwise edge-disjoint and cover exactly `G.edgeSet`.
This is the loose linear version of the path-and-cycle lemma: all pieces here
are paths, and no vertex is an endpoint of more than four of them. -/
theorem exists_path_partition (G : SimpleGraph V) :
    ∃ D : Finset (Part G), ExactOn G.edgeSet D ∧ D.card ≤ 2 * Fintype.card V ∧
      ∀ v : V, (D.filter fun P ↦ P.start = v ∨ P.finish = v).card ≤ 4 := by
  classical
  obtain ⟨D, hD, hcard, hends⟩ := exists_on G G.edgeFinset (by simp)
  refine ⟨D, by simpa only [coe_edgeFinset] using hD, hcard, fun v ↦ ?_⟩
  rw [Finset.filter_or]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add (hends v).1 (hends v).2)

/-- Indexed form for routing: every ambient edge has exactly one owner, and the
endpoint cap is a bound on the number of *indices*, not just distinct traces. -/
theorem exists_indexed_path_partition (G : SimpleGraph V) :
    ∃ (k : ℕ) (a b : Fin k → V) (p : ∀ i, G.Walk (a i) (b i)),
      k ≤ 2 * Fintype.card V ∧ (∀ i, (p i).IsPath ∧ 0 < (p i).length) ∧
      (∀ e : Sym2 V, e ∈ G.edgeSet ↔ ∃! i : Fin k, e ∈ (p i).edges) ∧
      ∀ v : V, (Finset.univ.filter fun i ↦ a i = v ∨ b i = v).card ≤ 4 := by
  classical
  obtain ⟨D, hD, hcard, hends⟩ := exists_path_partition G
  let Q (i : Fin D.card) : Part G := (D.equivFin.symm i).val
  have hm (i) : Q i ∈ D := (D.equivFin.symm i).property
  have hinj : Function.Injective Q := Subtype.val_injective.comp D.equivFin.symm.injective
  refine ⟨D.card, fun i ↦ (Q i).start, fun i ↦ (Q i).finish, fun i ↦ (Q i).walk, hcard,
    fun i ↦ ⟨(Q i).simple, hD.positive _ (hm i)⟩, ?_, ?_⟩
  · intro e
    constructor
    · intro he
      rw [← hD.cover] at he
      obtain ⟨P, hP, heP⟩ := Set.mem_iUnion₂.mp he
      let i := D.equivFin ⟨P, hP⟩
      have hi : Q i = P := by simp [Q, i]
      have hei : e ∈ (Q i).walk.toSubgraph.edgeSet := by rwa [hi]
      refine ⟨i, (Q i).walk.mem_edges_toSubgraph.mp hei, fun j hj ↦ ?_⟩
      apply hinj
      by_contra h
      exact Set.disjoint_left.mp (hD.disjoint (hm j) (hm i) h)
        ((Q j).walk.mem_edges_toSubgraph.mpr hj) hei
    · rintro ⟨i, hi, _⟩; exact (Q i).walk.edges_subset_edgeSet hi
  · intro v
    apply le_trans _ (hends v)
    exact Finset.card_le_card_of_injOn Q
      (fun i hi ↦ Finset.mem_filter.mpr ⟨hm i, (Finset.mem_filter.mp hi).2⟩) hinj.injOn

/-- Subgraph API: the pieces of an `IsDecomposition` with linear cardinality
are exactly traces of nonempty `Walk.IsPath` walks in the original graph. -/
theorem exists_path_decomposition (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, IsDecomposition G D ∧ D.card ≤ 2 * Fintype.card V ∧
      ∀ H ∈ D, ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ 0 < p.length ∧ p.toSubgraph = H := by
  classical
  obtain ⟨F, hF, hcard, _⟩ := exists_path_partition G
  refine ⟨_, hF.toDecomposition, Finset.card_image_le.trans hcard, ?_⟩
  intro H hH
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hH
  exact ⟨_, _, P.walk, P.simple, hF.positive P hP, rfl⟩


end EG184Work
