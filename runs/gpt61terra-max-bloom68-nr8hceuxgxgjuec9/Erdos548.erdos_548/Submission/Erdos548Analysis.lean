import Mathlib

/-!
Independent analysis of the Erdős 548 specification.  This file intentionally does
not import `Submission.Spec` and does not use the conjecture (or its disproof).
The two propositions below repeat the relevant hypotheses verbatim, apart from
changing `+ 1 ≤` to the usual strict bound in `StrictStatement`.
-/

open SimpleGraph

namespace Erdos548Analysis

/-- The type of the statement in `Submission/Spec.lean`, written out independently. -/
def FormalStatement : Prop :=
  ∀ (n k : ℕ), k + 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)),
      ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ) →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → T.IsContained G

/-- The more usual pointwise hypothesis: strictly more than `(k-1)n/2` edges. -/
def StrictStatement : Prop :=
  ∀ (n k : ℕ), k + 1 ≤ n →
    ∀ (G : SimpleGraph (Fin n)),
      ((k : ℚ) - 1) / 2 * n < (G.edgeSet.ncard : ℚ) →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → T.IsContained G

/-- The strict inequality can differ from the `+1` inequality only when the
integer `2m - (k-1)n` is exactly 1. Integer subtraction is important at k=0. -/
theorem threshold_gap_iff_slack_one (n k m : ℕ) :
    (((k : ℚ) - 1) / 2 * n < (m : ℚ) ∧
      ¬ (((k : ℚ) - 1) / 2 * n + 1 ≤ (m : ℚ))) ↔
    2 * (m : ℤ) = ((k : ℤ) - 1) * n + 1 := by
  constructor
  · rintro ⟨hstrict, hnotformal⟩
    have hleftQ : ((k : ℚ) - 1) * n < 2 * (m : ℚ) := by linarith
    have hrightQ : 2 * (m : ℚ) < ((k : ℚ) - 1) * n + 2 := by
      have := lt_of_not_ge hnotformal
      linarith
    have hleft : ((k : ℤ) - 1) * n < 2 * (m : ℤ) := by exact_mod_cast hleftQ
    have hright : 2 * (m : ℤ) < ((k : ℤ) - 1) * n + 2 := by exact_mod_cast hrightQ
    omega
  · intro h
    have hQ : 2 * (m : ℚ) = ((k : ℚ) - 1) * n + 1 := by exact_mod_cast h
    constructor <;> linarith

/-- Any threshold gap requires odd `n` and even `k`. -/
theorem threshold_gap_parity (n k m : ℕ)
    (h : ((k : ℚ) - 1) / 2 * n < (m : ℚ) ∧
      ¬ (((k : ℚ) - 1) / 2 * n + 1 ≤ (m : ℚ))) : Odd n ∧ Even k := by
  have heq := (threshold_gap_iff_slack_one n k m).mp h
  have hp : Odd (((k : ℤ) - 1) * (n : ℤ)) := by
    rw [Int.odd_iff]
    omega
  obtain ⟨hk, hn⟩ := Int.odd_mul.mp hp
  have hn' : Odd n := (Int.odd_coe_nat n).mp hn
  have hk' : Even (k : ℤ) := by
    rw [Int.odd_iff] at hk
    rw [Int.even_iff]
    omega
  exact ⟨hn', (Int.even_coe_nat k).mp hk'⟩

/-- Mathlib's tree on `Fin (k+1)` has exactly `k` unordered edges. -/
theorem tree_has_k_edges (k : ℕ) (T : SimpleGraph (Fin (k + 1)))
    (hT : T.IsTree) : T.edgeSet.ncard = k := by
  classical
  have h := hT.card_edgeFinset
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at h
  simp only [Fintype.card_fin] at h
  omega

/-- The path on three vertices, described as a star. -/
def p3 : SimpleGraph (Fin 3) := starGraph (0 : Fin 3)

lemma p3_tree : p3.IsTree := isTree_starGraph _

lemma p3_edges : p3.edgeSet.ncard = 2 := by
  classical
  have h := p3_tree.card_edgeFinset
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at h
  simp only [Fintype.card_fin] at h
  omega

/-- The conventional strict bound holds, but the stated `+ 1` bound does not.
The graph actually contains the tree; this is NOT a counterexample to the conjecture. -/
theorem pointwise_threshold_gap :
    p3.IsTree ∧
    ((2 : ℚ) - 1) / 2 * 3 < (p3.edgeSet.ncard : ℚ) ∧
    ¬ (((2 : ℚ) - 1) / 2 * 3 + 1 ≤ (p3.edgeSet.ncard : ℚ)) ∧
    p3.IsContained p3 := by
  rw [p3_edges]
  exact ⟨p3_tree, by norm_num, by norm_num, SimpleGraph.IsContained.refl p3⟩

/-- A path is contained in a triangle non-induced, but not induced. -/
theorem p3_in_k3_noninduced :
    p3.IsContained (⊤ : SimpleGraph (Fin 3)) ∧
    ¬ p3.IsIndContained (⊤ : SimpleGraph (Fin 3)) := by
  constructor
  · exact SimpleGraph.IsContained.of_le le_top
  · rintro ⟨f⟩
    have hn : (1 : Fin 3) ≠ 2 := by decide
    have hf : f 1 ≠ f 2 := fun heq => hn (f.injective heq)
    have hG : (⊤ : SimpleGraph (Fin 3)).Adj (f 1) (f 2) := (top_adj _ _).2 hf
    have hT : p3.Adj 1 2 := f.map_rel_iff.mp hG
    simp [p3] at hT

lemma k3_edges : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
  classical
  rw [← Set.fintypeCard_eq_ncard, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  norm_num

/-- The triangle and path satisfy all original hypotheses, but refute only the
incorrectly strengthened *induced-containment* conclusion, not the actual one. -/
theorem false_if_induced :
    2 + 1 ≤ 3 ∧ p3.IsTree ∧
    ((2 : ℚ) - 1) / 2 * 3 + 1 ≤ ((⊤ : SimpleGraph (Fin 3)).edgeSet.ncard : ℚ) ∧
    p3.IsContained (⊤ : SimpleGraph (Fin 3)) ∧
    ¬ p3.IsIndContained (⊤ : SimpleGraph (Fin 3)) := by
  have h := p3_in_k3_noninduced
  rw [k3_edges]
  exact ⟨by norm_num, p3_tree, by norm_num, h.1, h.2⟩

/-- For k=0, every possible tree (indeed every graph) on one vertex is contained
in any graph on at least one vertex, independently of the edge inequality. -/
theorem singleton_always_contained (n : ℕ) (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin 1)) : T.IsContained G := by
  have heq : T = ⊥ := Subsingleton.elim _ _
  subst T
  apply bot_isContained_iff_card_le.mpr
  simpa using hn

/-- Folding the two copies of a graph is a graph homomorphism. -/
def foldHom {V : Type} (G : SimpleGraph V) : G ⊕g G →g G where
  toFun := Sum.elim id id
  map_rel' {x y} h := by
    cases x <;> cases y <;> simp_all

/-- A connected graph contained in two disjoint identical graphs is contained
in one copy: all vertices of its image lie in one summand. -/
lemma contained_sum_self {V W : Type} (T : SimpleGraph W) (G : SimpleGraph V)
    (hT : T.Preconnected) (h : T.IsContained (G ⊕g G)) : T.IsContained G := by
  obtain ⟨f⟩ := h
  refine ⟨⟨(foldHom G).comp f.toHom, ?_⟩⟩
  intro a b hab
  apply f.injective
  have hr : (G ⊕g G).Reachable (f a) (f b) := (hT a b).map f.toHom
  change Sum.elim id id (f a) = Sum.elim id id (f b) at hab
  cases ha : f a with
  | inl x =>
    cases hb : f b with
    | inl y => simpa [ha, hb] using hab
    | inr y =>
      exact (not_reachable_sum_inl_inr x y (by simpa [ha, hb] using hr)).elim
  | inr x =>
    cases hb : f b with
    | inl y =>
      exact (not_reachable_sum_inl_inr y x (by simpa [ha, hb] using hr.symm)).elim
    | inr y => simpa [ha, hb] using hab

/-- Two disjoint copies, relabelled on `Fin (n+n)`. -/
def doubleGraph {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin (n+n)) :=
  (G ⊕g G).map (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n+n))

lemma doubleGraph_edges {n : ℕ} (G : SimpleGraph (Fin n)) :
    (doubleGraph G).edgeSet.ncard = 2 * G.edgeSet.ncard := by
  classical
  have hsum := Fintype.card_congr (edgeSetSumEquiv (G := G) (H := G))
  simp only [Fintype.card_sum, Set.fintypeCard_eq_ncard] at hsum
  have hiso := Fintype.card_congr
    (Iso.map (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n+n)) (G ⊕g G)).mapEdgeSet
  simp only [Set.fintypeCard_eq_ncard] at hiso
  change (G ⊕g G).edgeSet.ncard = (doubleGraph G).edgeSet.ncard at hiso
  omega

/-- Although the bounds differ pointwise, the universally quantified strict
version follows from the stated version by passing to two disjoint copies. -/
theorem formal_implies_strict (hformal : FormalStatement) : StrictStatement := by
  intro n k hk G hG T hT
  have hInt : ((k : ℤ) - 1) * (n : ℤ) < 2 * (G.edgeSet.ncard : ℤ) := by
    have hRat : ((k : ℚ) - 1) * (n : ℚ) < 2 * (G.edgeSet.ncard : ℚ) := by
      linarith
    exact_mod_cast hRat
  have hInt' : ((k : ℤ) - 1) * (n : ℤ) + 1 ≤ 2 * (G.edgeSet.ncard : ℤ) := by
    omega
  have hRat' : ((k : ℚ) - 1) * (n : ℚ) + 1 ≤ 2 * (G.edgeSet.ncard : ℚ) := by
    exact_mod_cast hInt'
  have hk2 : k + 1 ≤ n + n := by omega
  have hG2 : ((k : ℚ) - 1) / 2 * (n + n : ℕ) + 1 ≤
      ((doubleGraph G).edgeSet.ncard : ℚ) := by
    rw [doubleGraph_edges]
    push_cast
    linarith
  have hcopy := hformal (n+n) k hk2 (doubleGraph G) hG2 T hT
  have hcopy' : T.IsContained (G ⊕g G) := by
    apply (isContained_congr_right
      (Iso.map (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n+n)) (G ⊕g G))).mpr
    exact hcopy
  exact contained_sum_self T G hT.connected.preconnected hcopy'

/-- Conversely the strict inequality is immediate from the `+ 1` inequality. -/
theorem strict_implies_formal (hstrict : StrictStatement) : FormalStatement := by
  intro n k hk G hG T hT
  apply hstrict n k hk G _ T hT
  linarith

theorem formal_iff_strict : FormalStatement ↔ StrictStatement :=
  ⟨formal_implies_strict, strict_implies_formal⟩

/-- At n=1, the k=0 edge bound is impossible because the unique graph has no edges. -/
theorem k0_n1_bound_impossible (G : SimpleGraph (Fin 1)) :
    ¬ (((0 : ℚ) - 1) / 2 * 1 + 1 ≤ (G.edgeSet.ncard : ℚ)) := by
  have hG : G = ⊥ := Subsingleton.elim _ _
  subst G
  norm_num

/-- At n≥2, the k=0 edge bound is automatic. -/
theorem k0_bound_automatic (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    ((0 : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ) := by
  have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hncard : (0 : ℚ) ≤ (G.edgeSet.ncard : ℚ) := Nat.cast_nonneg _
  linarith

/-- If the host has an edge, then it contains every simple graph on two
vertices; no tree assumption is necessary. -/
theorem edge_contains_any_two_vertex_graph (n : ℕ) (G : SimpleGraph (Fin n))
    (hpos : 0 < G.edgeSet.ncard) (T : SimpleGraph (Fin 2)) : T.IsContained G := by
  obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he
    let f : Fin 2 → Fin n := fun i => if i = 0 then u else v
    have hf : Function.Injective f := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [f, hadj.ne]
    refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f, hadj.symm]

/-- The k=1 case is true: the edge bound forces an edge. -/
theorem k1_case (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : ((1 : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin 2)) : T.IsContained G := by
  apply edge_contains_any_two_vertex_graph n G _ T
  norm_num at hG
  omega

/-! ### An independent proof of the k=2 boundary case

A tree on three vertices is a subgraph of a star.  If the host has
more than n/2 edges, the handshaking lemma gives a vertex with at least two
distinct neighbours.  Consequently the host contains every three-vertex tree.
-/

lemma fin3_not_top {T : SimpleGraph (Fin 3)} (hT : T.IsTree) : T ≠ ⊤ := by
  intro h
  subst T
  have hcard := hT.card_edgeFinset
  rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hcard
  norm_num at hcard

lemma fin3_tree_le_star (T : SimpleGraph (Fin 3)) (hT : T.IsTree) :
    ∃ r : Fin 3, T ≤ starGraph r := by
  classical
  have hne := fin3_not_top hT
  by_cases h12 : T.Adj 1 2
  · by_cases h02 : T.Adj 0 2
    · have h01 : ¬T.Adj 0 1 := by
        intro h01
        have h10 := h01.symm
        have h20 := h02.symm
        have h21 := h12.symm
        apply hne
        ext x y
        fin_cases x <;> fin_cases y <;> simp_all
      have h10 : ¬T.Adj 1 0 := fun h => h01 h.symm
      refine ⟨2, ?_⟩
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [starGraph_adj]
    · have h20 : ¬T.Adj 2 0 := fun h => h02 h.symm
      refine ⟨1, ?_⟩
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [starGraph_adj]
  · have h21 : ¬T.Adj 2 1 := fun h => h12 h.symm
    refine ⟨0, ?_⟩
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [starGraph_adj]


def starGraph_rename {V : Type} (e : V ≃ V) (r s : V) (hrs : e r = s) :
    starGraph r ≃g starGraph s where
  __ := e
  map_rel_iff' := by
    intro x y
    simp only [starGraph_adj]
    rw [← hrs, e.injective.ne_iff, e.injective.eq_iff, e.injective.eq_iff]

lemma star3_contained {V : Type} (G : SimpleGraph V) (c a b : V)
    (hca : G.Adj c a) (hcb : G.Adj c b) (hab : a ≠ b) (r : Fin 3) :
    (starGraph r).IsContained G := by
  classical
  let f : Fin 3 → V := fun i => if i = 0 then c else if i = 1 then a else b
  have hf : Function.Injective f := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [f, hca.ne, hcb.ne]
  have hstar : (starGraph (0 : Fin 3)).IsContained G := by
    refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [starGraph_adj, f, hca.symm, hcb.symm]
  have hiso : starGraph r ≃g starGraph (0 : Fin 3) :=
    starGraph_rename (Equiv.swap r 0) r 0 (Equiv.swap_apply_left r 0)
  exact hiso.isContained.trans hstar


lemma exists_degree_ge_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmass : n < 2 * G.edgeSet.ncard) : ∃ v : Fin n, 1 < G.degree v := by
  classical
  by_contra hall
  push Not at hall
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at hsum
  have hle : (∑ v : Fin n, G.degree v) ≤ n := by
    calc
      (∑ v : Fin n, G.degree v) ≤ ∑ _v : Fin n, 1 := by
        apply Finset.sum_le_sum
        intro v hv
        exact hall v
      _ = n := by simp
  omega

/-- A version of the k=2 case with the *weaker* strict bound. -/
theorem k2_strict_case (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : ((2 : ℚ) - 1) / 2 * n < (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin 3)) (hT : T.IsTree) : T.IsContained G := by
  classical
  have hmassQ : (n : ℚ) < 2 * (G.edgeSet.ncard : ℚ) := by linarith
  have hmass : n < 2 * G.edgeSet.ncard := by exact_mod_cast hmassQ
  obtain ⟨c, hc⟩ := exists_degree_ge_two G hmass
  have hcard : 1 < (G.neighborFinset c).card := by simpa using hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  rw [G.mem_neighborFinset] at ha hb
  obtain ⟨r, hr⟩ := fin3_tree_le_star T hT
  exact (star3_contained G c a b ha hb hab r).mono_left hr


/-- The actual k=2 `+1` hypothesis is stronger than the strict hypothesis. -/
theorem k2_formal_case (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : ((2 : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin 3)) (hT : T.IsTree) : T.IsContained G := by
  apply k2_strict_case n G _ T hT
  linarith

#print axioms threshold_gap_iff_slack_one
#print axioms threshold_gap_parity
#print axioms tree_has_k_edges
#print axioms pointwise_threshold_gap
#print axioms false_if_induced
#print axioms singleton_always_contained
#print axioms formal_iff_strict
#print axioms k0_n1_bound_impossible
#print axioms k0_bound_automatic
#print axioms k1_case
#print axioms k2_strict_case
#print axioms k2_formal_case

end Erdos548Analysis
