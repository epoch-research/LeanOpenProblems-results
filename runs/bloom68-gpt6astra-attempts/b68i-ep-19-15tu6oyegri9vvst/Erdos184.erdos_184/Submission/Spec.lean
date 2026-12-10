import FormalConjecturesUtil
import Submission.ParityForest

/-!
# Erdős Problem 184

*References:*
- [erdosproblems.com/184](https://www.erdosproblems.com/184)
- [BM22] Bucić, M. and Montgomery, R., Towards the Erdős-Gallai Cycle Decomposition Conjecture.
  arXiv:2211.07689 (2022).
- [CFS14] Conlon, David and Fox, Jacob and Sudakov, Benny, Cycle packing. Random Structures
  Algorithms (2014), 608-626.
- [EGP66] Erdős, Paul and Goodman, A. W. and Pósa, Lajos, The representation of a graph by set
  intersections. Canadian J. Math. (1966), 106-112.
- [Er71] Erdős, P., Some unsolved problems in graph theory and combinatorial analysis. Combinatorial
  Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97-109.
-/

open Filter SimpleGraph

namespace Erdos184

/--
A graph $H$ is a cycle or an edge if it is connected and 2-regular, or if it has exactly one edge.
-/
def IsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

private def edgePiece {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) : G.Subgraph where
  verts := Set.univ
  Adj a b := s(a, b) = e.val
  adj_sub {a b} h := by
    rw [← G.mem_edgeSet, h]
    exact e.property
  edge_vert := by simp
  symm := ⟨by intro a b h; simpa only [Sym2.eq_swap] using h⟩

private lemma edgePiece_edgeSet {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    (edgePiece G e).edgeSet = {e.val} := by
  ext x
  induction x using Sym2.ind with | h a b =>
  rfl

private lemma edgePiece_injective {V : Type*} (G : SimpleGraph V) :
    Function.Injective (edgePiece G) := by
  intro a b h
  apply Subtype.ext
  have he := congrArg Subgraph.edgeSet h
  exact Set.singleton_injective (by simpa only [edgePiece_edgeSet] using he)

open scoped Classical in
lemma coe_card_edges_eq_ncard {V : Type*} {G : SimpleGraph V}
    (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  classical
  rw [edgeFinset, ← Set.ncard_eq_toFinset_card' H.coe.edgeSet]
  rw [← H.image_coe_edgeSet_coe]
  exact (Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective)).symm

open scoped Classical in
lemma exists_edge_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
      D.card = G.edgeFinset.card := by
  classical
  let D : Finset G.Subgraph := Finset.univ.image (edgePiece G)
  refine ⟨D, ?_, ?_, ?_⟩
  · intro H hH
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
    apply Or.inr
    rw [coe_card_edges_eq_ncard, edgePiece_edgeSet, Set.ncard_singleton]
  · constructor
    · intro H hH K hK hne
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hK
      change Disjoint (edgePiece G e).edgeSet (edgePiece G f).edgeSet
      rw [edgePiece_edgeSet, edgePiece_edgeSet, Set.disjoint_left]
      intro x hx hy
      have hef : e = f := Subtype.ext ((Set.mem_singleton_iff.mp hx).symm.trans
        (Set.mem_singleton_iff.mp hy))
      exact hne (congrArg (edgePiece G) hef)
    · ext e
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨H, hH, he⟩
        exact H.edgeSet_subset he
      · intro he
        exact ⟨edgePiece G ⟨e, he⟩, Finset.mem_image.mpr
          ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩, by rw [edgePiece_edgeSet]; simp⟩
  · rw [Finset.card_image_of_injective _ (edgePiece_injective G)]
    simpa only [Finset.card_univ] using G.card_edgeSet

open scoped Classical in
lemma exists_quadratic_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
      D.card ≤ (Fintype.card V)^2 := by
  obtain ⟨D, hD, hd, hc⟩ := exists_edge_partition G
  exact ⟨D, hD, hd, hc.le.trans (G.card_edgeFinset_le_card_choose_two.trans
    (Nat.choose_le_pow _ _))⟩

open scoped Classical in
/-- A numerical upper bound for a cycle-and-edge partition of a given graph. -/
def HasPartitionBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (b : ℝ) : Prop :=
  ∃ D : Finset G.Subgraph,
    (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧ (D.card : ℝ) ≤ b

universe u

/-- A graph-independent bound, at the specified universe level. -/
def UniformPartitionBound (f : ℕ → ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    HasPartitionBound G (f (Fintype.card V))

/-- Finite exceptional orders can be absorbed into a single linear constant. -/
theorem asymptotic_bound_iff_uniform_linear :
    (∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      UniformPartitionBound.{u} f) ↔
    (∃ C : ℝ, 0 ≤ C ∧ UniformPartitionBound.{u} (fun n ↦ C * (n : ℝ))) := by
  classical
  constructor
  · rintro ⟨f, hf, hb⟩
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hf
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc
    refine ⟨max 0 c + (N : ℝ), by positivity, ?_⟩
    intro V hV hEq G
    by_cases hn : N ≤ Fintype.card V
    · obtain ⟨D, hD, hd, hcard⟩ := hb G
      refine ⟨D, hD, hd, hcard.trans ?_⟩
      calc
        f (Fintype.card V) ≤ |f (Fintype.card V)| := le_abs_self _
        _ ≤ c * (Fintype.card V : ℝ) := by
          simpa only [Real.norm_eq_abs, Nat.abs_cast] using hN _ hn
        _ ≤ (max 0 c + (N : ℝ)) * (Fintype.card V : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact (le_max_right 0 c).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    · obtain ⟨D, hD, hd, hcard⟩ := exists_quadratic_partition G
      refine ⟨D, hD, hd, ?_⟩
      have hsmall : (Fintype.card V : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hn))
      calc
        (D.card : ℝ) ≤ (Fintype.card V : ℝ)^2 := by exact_mod_cast hcard
        _ ≤ (N : ℝ) * (Fintype.card V : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
        _ ≤ (max 0 c + (N : ℝ)) * (Fintype.card V : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact le_add_of_nonneg_left (le_max_left 0 c)
  · rintro ⟨C, _, hC⟩
    exact ⟨fun n ↦ C * (n : ℝ), Asymptotics.isBigO_const_mul_self _ _ _, hC⟩

open scoped Classical in
/-- An unbounded family of lower bounds would disprove the asymptotic assertion. -/
theorem not_asymptotic_bound_of_unbounded
    (h : ∀ k : ℕ, ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V), ∀ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) → IsDecomposition G D →
        (k : ℝ) * (Fintype.card V : ℝ) < (D.card : ℝ)) :
    ¬ (∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      UniformPartitionBound.{u} f) := by
  classical
  intro hf
  obtain ⟨C, _, hC⟩ := asymptotic_bound_iff_uniform_linear.mp hf
  obtain ⟨k, hk⟩ := exists_nat_ge C
  obtain ⟨V, hV, hEq, G, hG⟩ := h k
  let := hV
  let := hEq
  obtain ⟨D, hD, hd, hcard⟩ := hC G
  have hlo := hG D hD hd
  have hmul := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  exact (not_lt_of_ge (hcard.trans hmul)) hlo


section EvenDegreeReduction

private def liftPiece {V : Type*} {F G : SimpleGraph V} (h : F ≤ G)
    (H : F.Subgraph) : G.Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub ha := h (H.adj_sub ha)
  edge_vert := H.edge_vert
  symm := H.symm

private lemma liftPiece_edgeSet {V : Type*} {F G : SimpleGraph V} (h : F ≤ G)
    (H : F.Subgraph) : (liftPiece h H).edgeSet = H.edgeSet := rfl

private lemma liftPiece_coe {V : Type*} {F G : SimpleGraph V} (h : F ≤ G)
    (H : F.Subgraph) : (liftPiece h H).coe = H.coe := rfl

open scoped Classical in
/-- Bounds add when two edge-disjoint spanning subgraphs are united. -/
lemma HasPartitionBound.sup {V : Type*} [Fintype V] [DecidableEq V]
    {F G : SimpleGraph V} {a b : ℝ} (hFG : Disjoint F G)
    (hF : HasPartitionBound F a) (hG : HasPartitionBound G b) :
    HasPartitionBound (F ⊔ G) (a + b) := by
  classical
  obtain ⟨D, hD, hd, hDa⟩ := hF
  obtain ⟨E, hE, he, hEb⟩ := hG
  let i : F.Subgraph → (F ⊔ G).Subgraph := liftPiece le_sup_left
  let j : G.Subgraph → (F ⊔ G).Subgraph := liftPiece le_sup_right
  let D' := D.image i
  let E' := E.image j
  have hD' : ∀ H ∈ D', IsCycleOrEdge H.coe := by
    intro H hH
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hH
    exact hD K hK
  have hE' : ∀ H ∈ E', IsCycleOrEdge H.coe := by
    intro H hH
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hH
    exact hE K hK
  have hd' : Set.PairwiseDisjoint (D' : Set (F ⊔ G).Subgraph) Subgraph.edgeSet := by
    intro H hH K hK hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hK
    exact hd.1 hA hB (fun h => hne (congrArg i h))
  have he' : Set.PairwiseDisjoint (E' : Set (F ⊔ G).Subgraph) Subgraph.edgeSet := by
    intro H hH K hK hne
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hK
    exact he.1 hA hB (fun h => hne (congrArg j h))
  have hcross : ∀ H ∈ D', ∀ K ∈ E', Disjoint H.edgeSet K.edgeSet := by
    intro H hH K hK
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hK
    exact ((disjoint_edgeSet.mpr hFG).mono A.edgeSet_subset B.edgeSet_subset)
  refine ⟨D' ∪ E', ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_union.mp hH with hH | hH
    · exact hD' H hH
    · exact hE' H hH
  · intro H hH K hK hne
    rcases Finset.mem_union.mp hH with hH | hH <;>
      rcases Finset.mem_union.mp hK with hK | hK
    · exact hd' hH hK hne
    · exact hcross H hH K hK
    · exact (hcross K hK H hH).symm
    · exact he' hH hK hne
  · ext e
    simp only [Set.mem_iUnion, edgeSet_sup, Set.mem_union]
    constructor
    · rintro ⟨H, hH, heH⟩
      rcases Finset.mem_union.mp hH with hH | hH
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
        exact Or.inl (A.edgeSet_subset heH)
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hH
        exact Or.inr (B.edgeSet_subset heH)
    · intro hh
      rcases hh with hf | hg
      · rw [← hd.2] at hf
        obtain ⟨A, hA, heA⟩ := Set.mem_iUnion₂.mp hf
        exact ⟨i A, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨A, hA, rfl⟩), heA⟩
      · rw [← he.2] at hg
        obtain ⟨B, hB, heB⟩ := Set.mem_iUnion₂.mp hg
        exact ⟨j B, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨B, hB, rfl⟩), heB⟩
  · have hc : (D' ∪ E').card ≤ D.card + E.card :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le))
    have hcr : ((D' ∪ E').card : ℝ) ≤ (D.card : ℝ) + (E.card : ℝ) := by
      exact_mod_cast hc
    exact hcr.trans (add_le_add hDa hEb)


open scoped Classical in
/-- The linear-bound problem can be restricted to graphs of even degree. -/
theorem uniform_linear_bound_of_even
    {C : ℝ} (hC : ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), (∀ v, Even (G.degree v)) →
        HasPartitionBound G (C * (Fintype.card V : ℝ))) :
    UniformPartitionBound.{u} (fun n ↦ (C + 1) * (n : ℝ)) := by
  classical
  intro V hV hEq G
  obtain ⟨F, hFG, hcard, heven⟩ := ParityForest.exists_parity_correction G
  have hR : HasPartitionBound (G \ F) (C * (Fintype.card V : ℝ)) := by
    apply hC
    convert! heven
  obtain ⟨E, hE, hd, hc⟩ := exists_edge_partition F
  have hF : HasPartitionBound F (Fintype.card V : ℝ) := by
    refine ⟨E, hE, hd, ?_⟩
    exact_mod_cast hc.le.trans hcard
  have hsum := HasPartitionBound.sup disjoint_sdiff_self_left hR hF
  rw [sdiff_sup_cancel hFG] at hsum
  convert hsum using 1
  ring


open scoped Classical in
/-- The asymptotic conjecture is equivalent to its uniform version for even-degree graphs. -/
theorem asymptotic_bound_iff_even :
    (∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      UniformPartitionBound.{u} f) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), (∀ v, Even (G.degree v)) →
        HasPartitionBound G (C * (Fintype.card V : ℝ))) := by
  classical
  constructor
  · intro h
    obtain ⟨C, hC, hb⟩ := asymptotic_bound_iff_uniform_linear.mp h
    exact ⟨C, hC, fun G _ => hb G⟩
  · rintro ⟨C, hC, hb⟩
    apply asymptotic_bound_iff_uniform_linear.mpr
    exact ⟨C + 1, by linarith, uniform_linear_bound_of_even hb⟩

end EvenDegreeReduction


open scoped Classical in
/--
Any graph on $n$ vertices can be decomposed into $O(n)$ many edge-disjoint cycles and edges.
-/
theorem erdos_184 :
    ∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ (D : Finset G.Subgraph),
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V) := by
  sorry

end Erdos184

theorem Erdos184.erdos_184.disproof : ¬ (type_of% @Erdos184.erdos_184) := sorry
