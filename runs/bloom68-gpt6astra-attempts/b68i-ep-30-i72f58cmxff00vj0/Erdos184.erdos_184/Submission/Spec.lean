import FormalConjecturesUtil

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

section DecompositionHelpers

variable {V : Type*}

/-- Passing to the graph on a subgraph's own vertices preserves its edge count. -/
lemma subgraph_coe_edgeFinset_card [Fintype V] {G : SimpleGraph V} (H : G.Subgraph) :
    (open scoped Classical in H.coe.edgeFinset.card) = H.edgeSet.ncard := by
  classical
  rw [← H.image_coe_edgeSet_coe]
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  exact (Set.ncard_eq_toFinset_card' _).symm

/-- The subgraph consisting of one edge and its endpoints. -/
def singleEdgePiece (G : SimpleGraph V) (e : G.edgeSet) : G.Subgraph where
  verts := {v | v ∈ (e : Sym2 V)}
  Adj a b := (e : Sym2 V) = s(a, b)
  adj_sub h := by
    rw [← G.mem_edgeSet, ← h]
    exact e.property
  edge_vert h := by
    change _ ∈ (e : Sym2 V)
    rw [h]
    exact Sym2.mem_mk_left _ _
  symm.symm _ _ h := h.trans Sym2.eq_swap

lemma singleEdgePiece_edgeSet (G : SimpleGraph V) (e : G.edgeSet) :
    (singleEdgePiece G e).edgeSet = {e.val} := by
  ext x
  induction x using Sym2.ind with | h a b =>
    simp [singleEdgePiece, eq_comm]

open scoped Classical in
lemma singleEdgePiece_coe_edgeFinset_card [Fintype V] (G : SimpleGraph V) (e : G.edgeSet) :
    (singleEdgePiece G e).coe.edgeFinset.card = 1 := by
  rw [subgraph_coe_edgeFinset_card, singleEdgePiece_edgeSet, Set.ncard_singleton]

open scoped Classical in
/-- Every finite graph has a decomposition into single edges, with the elementary edge bound. -/
lemma exists_single_edge_decomposition [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧ IsDecomposition G D ∧
      D.card ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≤ (Fintype.card V).choose 2 := by
  classical
  let D := Finset.univ.image (singleEdgePiece G)
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_, card_edgeFinset_le_card_choose_two⟩
  · intro H hH
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
    exact singleEdgePiece_coe_edgeFinset_card G e
  · intro H hH K hK hne
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp hK
    change Disjoint (singleEdgePiece G e).edgeSet (singleEdgePiece G e').edgeSet
    rw [singleEdgePiece_edgeSet, singleEdgePiece_edgeSet, Set.disjoint_singleton]
    intro heq
    exact hne (congrArg (singleEdgePiece G) (Subtype.ext heq))
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨H, hH, heH⟩
      exact H.edgeSet_subset heH
    · intro he
      refine ⟨singleEdgePiece G ⟨e, he⟩,
        Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [singleEdgePiece_edgeSet]
      rfl
  · calc D.card ≤ Finset.univ.card := Finset.card_image_le
         _ = G.edgeFinset.card := by rw [Finset.card_univ, card_edgeSet]

open scoped Classical in
lemma exists_decomposition_card_le_choose_two [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
      D.card ≤ (Fintype.card V).choose 2 := by
  obtain ⟨D, hD, hd, hc, he⟩ := exists_single_edge_decomposition G
  exact ⟨D, fun H hH ↦ Or.inr (hD H hH), hd, hc.trans he⟩

lemma empty_decomposition_of_card_eq_zero [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V = 0) : IsDecomposition G (∅ : Finset G.Subgraph) := by
  have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
  have hG : G = ⊥ := Subsingleton.elim _ _
  subst G
  simp [IsDecomposition]

end DecompositionHelpers

section AsymptoticHelpers

universe u

open scoped Classical in
/-- The original asymptotic assertion is equivalent to a uniform natural-number linear bound.
The singleton decomposition handles the finitely many exceptions to the asymptotic estimate. -/
lemma bigO_decomposition_iff_uniform_nat_bound :
    (∃ f : ℕ → ℝ,
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ (D : Finset G.Subgraph),
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V)) ↔
    ∃ C : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
        D.card ≤ C * Fintype.card V := by
  classical
  constructor
  · rintro ⟨f, hf, hdec⟩
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hf
    obtain ⟨N, hN⟩ := eventually_atTop.mp hc
    obtain ⟨K, hK⟩ := exists_nat_ge c
    refine ⟨max K (N.choose 2), ?_⟩
    intro V _ _ G
    by_cases hzero : Fintype.card V = 0
    · exact ⟨∅, by simp, empty_decomposition_of_card_eq_zero G hzero, by simp⟩
    by_cases hlarge : N ≤ Fintype.card V
    · obtain ⟨D, hD, hd, hcard⟩ := hdec G
      refine ⟨D, hD, hd, ?_⟩
      have hC : c ≤ (max K (N.choose 2) : ℕ) :=
        hK.trans (by exact_mod_cast le_max_left K (N.choose 2))
      have hbound : (D.card : ℝ) ≤ (max K (N.choose 2) : ℕ) * (Fintype.card V : ℝ) := by
        calc
          (D.card : ℝ) ≤ f (Fintype.card V) := hcard
          _ ≤ ‖f (Fintype.card V)‖ := le_abs_self _
          _ ≤ c * (Fintype.card V : ℝ) := by
            simpa only [Real.norm_natCast] using hN (Fintype.card V) hlarge
          _ ≤ (max K (N.choose 2) : ℕ) * (Fintype.card V : ℝ) :=
            mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
      exact_mod_cast hbound
    · obtain ⟨D, hD, hd, hcard⟩ := exists_decomposition_card_le_choose_two G
      refine ⟨D, hD, hd, hcard.trans ?_⟩
      calc
        (Fintype.card V).choose 2 ≤ N.choose 2 :=
          Nat.choose_le_choose 2 (le_of_not_ge hlarge)
        _ ≤ max K (N.choose 2) := le_max_right _ _
        _ ≤ max K (N.choose 2) * Fintype.card V :=
          Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hzero)
  · rintro ⟨C, hC⟩
    refine ⟨fun n ↦ (C * n : ℕ), ?_, ?_⟩
    · apply Asymptotics.isBigO_iff.mpr
      refine ⟨(C : ℝ), Filter.Eventually.of_forall fun n ↦ ?_⟩
      simp [Nat.cast_mul]
    · intro V _ _ G
      obtain ⟨D, hD, hd, hcard⟩ := hC G
      exact ⟨D, hD, hd, Nat.cast_le.mpr hcard⟩

open scoped Classical in
/-- Failure of a uniform linear bound requires graphs beating every proposed constant. -/
lemma not_uniform_nat_bound_iff :
    (¬ ∃ C : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
        D.card ≤ C * Fintype.card V) ↔
    ∀ C : ℕ, ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      ∀ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) → IsDecomposition G D →
        C * Fintype.card V < D.card := by
  classical
  push Not
  rfl

/-- A uniform half-size recurrence has a uniform linear bound. -/
lemma linear_bound_of_half_recurrence (p : ℕ → ℕ) (A : ℕ)
    (hzero : p 0 = 0)
    (hstep : ∀ n, 0 < n → p n ≤ A * n + p (n / 2)) :
    ∀ n, p n ≤ 2 * A * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, hzero]
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hhalf : n / 2 < n := Nat.div_lt_self hpos (by omega)
    have hi := ih (n / 2) hhalf
    have hs := hstep n hpos
    have hm : 2 * (n / 2) ≤ n := by omega
    nlinarith [Nat.mul_le_mul_left A hm]

end AsymptoticHelpers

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
