import FormalConjecturesUtil

/-!
# Bounded finite certificates for edge hitting sets

This file is independent of `Submission.Spec`.  A depth-`t`, branching-at-most-`B`
search tree gives at most `∑ j < t, B^j` constraints witnessing that no hitting set
of size `< t` exists.  Constraint supports then give a bound on the vertices of
the witness.  No finiteness assumption on the ambient types is needed.
-/

namespace Erdos74.HitSets

open scoped BigOperators

universe u v w

variable {ι : Type u} {α : Type v} {V : Type w}

private lemma sum_powers_succ (B t : ℕ) :
    (∑ j ∈ Finset.range (t + 1), B ^ j) =
      1 + B * ∑ j ∈ Finset.range t, B ^ j := by
  rw [Finset.sum_range_succ']
  simp only [pow_succ', ← Finset.mul_sum, pow_zero, add_comm]

/-- If every set of fewer than `t` elements misses a constraint in `F`, a
subfamily of at most `∑ j < t, B^j` constraints already has this property.
The family and the ambient type may be infinite.  Empty constraints are allowed. -/
theorem finite_certificate
    (edges : ι → Finset α) (F : Set ι) (B t : ℕ)
    (hB : ∀ i ∈ F, (edges i).card ≤ B)
    (hbad : ∀ Z : Finset α, Z.card < t →
      ∃ i ∈ F, Disjoint (edges i) Z) :
    ∃ C : Finset ι, (↑C : Set ι) ⊆ F ∧
      C.card ≤ ∑ j ∈ Finset.range t, B ^ j ∧
      ∀ Z : Finset α, Z.card < t → ∃ i ∈ C, Disjoint (edges i) Z := by
  classical
  induction t generalizing F with
  | zero =>
      exact ⟨∅, by simp, by simp, fun Z hZ ↦ (Nat.not_lt_zero _ hZ).elim⟩
  | succ t ih =>
      obtain ⟨i, hi, _⟩ := hbad ∅ (by simp)
      have hrec (a : α) :
          ∃ C : Finset ι, (↑C : Set ι) ⊆ {i ∈ F | a ∉ edges i} ∧
            C.card ≤ ∑ j ∈ Finset.range t, B ^ j ∧
            ∀ Z : Finset α, Z.card < t → ∃ i ∈ C, Disjoint (edges i) Z := by
        apply ih
        · intro j hj
          exact hB j hj.1
        · intro Z hZ
          obtain ⟨j, hj, hd⟩ := hbad (insert a Z)
            ((Finset.card_insert_le a Z).trans_lt (by omega))
          have hd' := Finset.disjoint_insert_right.mp hd
          exact ⟨j, ⟨hj, hd'.1⟩, hd'.2⟩
      choose C hCsub hCcard hCbad using hrec
      refine ⟨insert i ((edges i).biUnion C), ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · obtain ⟨a, _, hja⟩ := Finset.mem_biUnion.mp hj
          exact (hCsub a hja).1
      · calc
          (insert i ((edges i).biUnion C)).card ≤
              ((edges i).biUnion C).card + 1 := Finset.card_insert_le _ _
          _ ≤ (edges i).card * (∑ j ∈ Finset.range t, B ^ j) + 1 := by
            gcongr
            exact Finset.card_biUnion_le_card_mul _ _ _ (fun a _ ↦ hCcard a)
          _ ≤ B * (∑ j ∈ Finset.range t, B ^ j) + 1 := by
            gcongr
            exact hB i hi
          _ = ∑ j ∈ Finset.range (t + 1), B ^ j := by
            rw [sum_powers_succ]
            omega
      · intro Z hZ
        by_cases hd : Disjoint (edges i) Z
        · exact ⟨i, Finset.mem_insert_self _ _, hd⟩
        · obtain ⟨a, hai, haZ⟩ := Finset.not_disjoint_iff.mp hd
          have hcard : (Z.erase a).card < t := by
            rw [Finset.card_erase_of_mem haZ]
            have := Finset.card_pos.mpr ⟨a, haZ⟩
            omega
          obtain ⟨j, hj, hjd⟩ := hCbad a (Z.erase a) hcard
          refine ⟨j, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, hai, hj⟩), ?_⟩
          apply Finset.disjoint_left.mpr
          intro b hbj hbZ
          have hba : b ≠ a := by
            intro h
            subst b
            exact (hCsub a hj).2 hbj
          exact Finset.disjoint_left.mp hjd hbj (Finset.mem_erase.mpr ⟨hba, hbZ⟩)

/-- The certificate can simultaneously record vertex supports.  Its union has
at most `L * ∑ j < t, B^j` vertices. -/
theorem finite_certificate_with_support [DecidableEq V]
    (edges : ι → Finset α) (support : ι → Finset V) (F : Set ι) (B L t : ℕ)
    (hB : ∀ i ∈ F, (edges i).card ≤ B)
    (hL : ∀ i ∈ F, (support i).card ≤ L)
    (hbad : ∀ Z : Finset α, Z.card < t →
      ∃ i ∈ F, Disjoint (edges i) Z) :
    ∃ C : Finset ι, (↑C : Set ι) ⊆ F ∧
      C.card ≤ ∑ j ∈ Finset.range t, B ^ j ∧
      (C.biUnion support).card ≤ L * ∑ j ∈ Finset.range t, B ^ j ∧
      ∀ Z : Finset α, Z.card < t → ∃ i ∈ C, Disjoint (edges i) Z := by
  classical
  obtain ⟨C, hCF, hCcard, hCbad⟩ := finite_certificate edges F B t hB hbad
  refine ⟨C, hCF, hCcard, ?_, hCbad⟩
  calc
    (C.biUnion support).card ≤ C.card * L :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun i hi ↦ hL i (hCF hi))
    _ ≤ (∑ j ∈ Finset.range t, B ^ j) * L := Nat.mul_le_mul_right L hCcard
    _ = L * ∑ j ∈ Finset.range t, B ^ j := Nat.mul_comm _ _

/-- Local hitting sets on vertex sets up to the certificate bound imply one
hitting set for the entire family.  The chosen hitting set has fewer than `t`
elements, not just a bound depending on the number of constraints. -/
theorem exists_hitting_set_of_local
    (edges : ι → Finset α) (support : ι → Finset V) (F : Set ι) (B L t : ℕ)
    (hB : ∀ i ∈ F, (edges i).card ≤ B)
    (hL : ∀ i ∈ F, (support i).card ≤ L)
    (hlocal : ∀ W : Finset V,
      W.card ≤ L * ∑ j ∈ Finset.range t, B ^ j →
      ∃ Z : Finset α, Z.card < t ∧
        ∀ i ∈ F, support i ⊆ W → ¬ Disjoint (edges i) Z) :
    ∃ Z : Finset α, Z.card < t ∧ ∀ i ∈ F, ¬ Disjoint (edges i) Z := by
  classical
  by_contra! hbad
  obtain ⟨C, hCF, _, hW, hCbad⟩ :=
    finite_certificate_with_support edges support F B L t hB hL hbad
  obtain ⟨Z, hZ, hhits⟩ := hlocal (C.biUnion support) hW
  obtain ⟨i, hi, hd⟩ := hCbad Z hZ
  exact hhits i (hCF hi) (Finset.subset_biUnion_of_mem support hi) hd

/-- All induced subgraphs on at most `L` vertices are bipartite. -/
def LocalBip (G : _root_.SimpleGraph V) (L : ℕ) : Prop :=
  ∀ s : Finset V, s.card ≤ L → (G.induce (s : Set V)).IsBipartite

/-- The edges of `G` with both endpoints in a given finite vertex set, represented
in the ambient edge type rather than in the subtype of vertices. -/
noncomputable def edgesOn (G : _root_.SimpleGraph V) (s : Finset V) : Finset (Sym2 V) := by
  classical
  exact s.sym2.filter (· ∈ G.edgeSet)

@[simp]
theorem mk_mem_edgesOn (G : _root_.SimpleGraph V) (s : Finset V) (a b : V) :
    s(a, b) ∈ edgesOn G s ↔ a ∈ s ∧ b ∈ s ∧ G.Adj a b := by
  classical
  simp [edgesOn, and_assoc]

theorem card_edgesOn_le_square (G : _root_.SimpleGraph V) (s : Finset V) :
    (edgesOn G s).card ≤ s.card ^ 2 := by
  classical
  calc
    (edgesOn G s).card ≤ s.sym2.card := Finset.card_filter_le _ _
    _ ≤ (s ×ˢ s).card := by
      rw [Finset.sym2_eq_image]
      exact Finset.card_image_le
    _ = s.card ^ 2 := by rw [Finset.card_product, pow_two]

theorem disjoint_edgesOn_deleteEdges (G : _root_.SimpleGraph V)
    (s : Finset V) (Z : Finset (Sym2 V)) :
    Disjoint (edgesOn (G.deleteEdges (Z : Set (Sym2 V))) s) Z := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he heZ
  simp only [edgesOn, Finset.mem_filter, SimpleGraph.edgeSet_deleteEdges,
    Set.mem_sdiff, Finset.mem_coe] at he
  exact he.2.2 heZ

/-- If a deletion set misses all edges of `H` on `s`, bipartiteness of a larger
deleted induced graph implies bipartiteness of `H` on `s`. -/
theorem isBipartite_induce_of_disjoint
    (G H : _root_.SimpleGraph V) (s W : Finset V) (Z : Finset (Sym2 V))
    (hsub : s ⊆ W) (hHG : H ≤ G) (hd : Disjoint (edgesOn H s) Z)
    (hb : ((G.deleteEdges (Z : Set (Sym2 V))).induce (W : Set V)).IsBipartite) :
    (H.induce (s : Set V)).IsBipartite := by
  classical
  refine SimpleGraph.Colorable.of_hom
    { toFun := fun x ↦ ⟨x.1, hsub x.2⟩
      map_rel' := ?_ } hb
  intro a b hab
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨hHG hab, ?_⟩
  intro he
  exact Finset.disjoint_left.mp hd
    ((mk_mem_edgesOn H s a b).mpr ⟨a.2, b.2, hab⟩) he

/-- A local edge-bipartization budget on sets of at most
`L * ∑ j < t, (L^2)^j` vertices produces a global deletion set of fewer than `t`
edges after which every induced subgraph on at most `L` vertices is bipartite.

This holds for arbitrary, not necessarily finite, vertex types.  Constraints
include *all partially deleted* nonbipartite induced graphs; using only the
original induced graphs would not suffice. -/
theorem exists_deleteEdges_localBip
    (G : _root_.SimpleGraph V) (L t : ℕ)
    (hbudget : ∀ W : Finset V,
      W.card ≤ L * ∑ j ∈ Finset.range t, (L ^ 2) ^ j →
      ∃ Z : Finset (Sym2 V), Z.card < t ∧
        ((G.deleteEdges (Z : Set (Sym2 V))).induce (W : Set V)).IsBipartite) :
    ∃ Z : Finset (Sym2 V), Z.card < t ∧
      LocalBip (G.deleteEdges (Z : Set (Sym2 V))) L := by
  classical
  let F : Set (Finset V × Finset (Sym2 V)) :=
    {p | p.1.card ≤ L ∧
      ¬ ((G.deleteEdges (p.2 : Set (Sym2 V))).induce (p.1 : Set V)).IsBipartite}
  let edges : (Finset V × Finset (Sym2 V)) → Finset (Sym2 V) :=
    fun p ↦ edgesOn (G.deleteEdges (p.2 : Set (Sym2 V))) p.1
  have hB : ∀ p ∈ F, (edges p).card ≤ L ^ 2 := by
    intro p hp
    exact (card_edgesOn_le_square _ _).trans (Nat.pow_le_pow_left hp.1 2)
  obtain ⟨Z, hZ, hhits⟩ := exists_hitting_set_of_local edges Prod.fst F (L ^ 2) L t
    hB (fun _ hp ↦ hp.1) (by
      intro W hW
      obtain ⟨Z, hZ, hb⟩ := hbudget W hW
      refine ⟨Z, hZ, ?_⟩
      intro p hp hsub hd
      exact hp.2 (isBipartite_induce_of_disjoint G _ p.1 W Z hsub
        (SimpleGraph.deleteEdges_le _) hd hb))
  refine ⟨Z, hZ, ?_⟩
  intro s hs
  by_contra hb
  exact hhits (s, Z) ⟨hs, hb⟩ (disjoint_edgesOn_deleteEdges G s Z)

/-- The contraposition of `exists_deleteEdges_localBip`: failure of a global
local-bipartiteness transversal has a small induced witness whose bipartization
requires at least `t` edge deletions. -/
theorem exists_small_bad_of_no_localBip
    (G : _root_.SimpleGraph V) (L t : ℕ)
    (hbad : ∀ Z : Finset (Sym2 V), Z.card < t →
      ¬ LocalBip (G.deleteEdges (Z : Set (Sym2 V))) L) :
    ∃ W : Finset V, W.card ≤ L * ∑ j ∈ Finset.range t, (L ^ 2) ^ j ∧
      ∀ Z : Finset (Sym2 V), Z.card < t →
        ¬ ((G.deleteEdges (Z : Set (Sym2 V))).induce (W : Set V)).IsBipartite := by
  classical
  by_contra! h
  obtain ⟨Z, hZ, hb⟩ := exists_deleteEdges_localBip G L t h
  exact hbad Z hZ hb

/-- A convenient generous polynomial-exponential upper bound for the exact
search-tree vertex bound.  This includes the cases `L = 0` and `t = 0`. -/
theorem certificate_bound_le (L t : ℕ) :
    L * (∑ j ∈ Finset.range t, (L ^ 2) ^ j) ≤ t * (L + 1) ^ (2 * t + 1) := by
  have hpow : ∀ j ∈ Finset.range t, (L ^ 2) ^ j ≤ (L + 1) ^ (2 * t) := by
    intro j hj
    calc
      (L ^ 2) ^ j = L ^ (2 * j) := (pow_mul _ _ _).symm
      _ ≤ (L + 1) ^ (2 * j) := Nat.pow_le_pow_left (Nat.le_succ L) _
      _ ≤ (L + 1) ^ (2 * t) :=
        Nat.pow_le_pow_right (Nat.succ_pos L)
          (Nat.mul_le_mul_left 2 (Nat.le_of_lt (Finset.mem_range.mp hj)))
  have hsum : (∑ j ∈ Finset.range t, (L ^ 2) ^ j) ≤ t * (L + 1) ^ (2 * t) := by
    simpa using Finset.sum_le_card_nsmul (Finset.range t) (fun j ↦ (L ^ 2) ^ j)
      ((L + 1) ^ (2 * t)) hpow
  calc
    L * (∑ j ∈ Finset.range t, (L ^ 2) ^ j) ≤ L * (t * (L + 1) ^ (2 * t)) :=
      Nat.mul_le_mul_left L hsum
    _ ≤ (L + 1) * (t * (L + 1) ^ (2 * t)) :=
      Nat.mul_le_mul_right _ (Nat.le_succ L)
    _ = t * (L + 1) ^ (2 * t + 1) := by rw [pow_succ]; ring

/-- The graph local-to-global theorem with the larger bound
`t * (L + 1)^(2*t + 1)`, convenient for defining a hereditary budget. -/
theorem exists_deleteEdges_localBip_of_generous_bound
    (G : _root_.SimpleGraph V) (L t : ℕ)
    (hbudget : ∀ W : Finset V,
      W.card ≤ t * (L + 1) ^ (2 * t + 1) →
      ∃ Z : Finset (Sym2 V), Z.card < t ∧
        ((G.deleteEdges (Z : Set (Sym2 V))).induce (W : Set V)).IsBipartite) :
    ∃ Z : Finset (Sym2 V), Z.card < t ∧
      LocalBip (G.deleteEdges (Z : Set (Sym2 V))) L :=
  exists_deleteEdges_localBip G L t (fun W hW ↦
    hbudget W (hW.trans (certificate_bound_le L t)))

/-- Integration interface for a budget stated with `SimpleGraph.Subgraph`,
ambient edge sets, and `Set.ncard`.  Edge-set finiteness follows from the finite
vertex set; it need not be supplied separately.  One can take
`N = t * (L + 1)^(2*t + 1)` using `certificate_bound_le`.

No minimum-distance definitions or results from `Submission.Spec` are needed. -/
theorem exists_deleteEdges_localBip_of_subgraph_budget
    (G : _root_.SimpleGraph V) (L t N : ℕ)
    (hN : L * (∑ j ∈ Finset.range t, (L ^ 2) ^ j) ≤ N)
    (hbudget : ∀ A : G.Subgraph, A.verts.Finite → A.verts.ncard ≤ N →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧
        (A.deleteEdges E).coe.IsBipartite ∧ E.ncard < t) :
    ∃ Z : Finset (Sym2 V), Z.card < t ∧
      LocalBip (G.deleteEdges (Z : Set (Sym2 V))) L := by
  classical
  apply exists_deleteEdges_localBip G L t
  intro W hW
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (W : Set V)
  have hA : A.verts.Finite := W.finite_toSet
  obtain ⟨E, hE, hb, hcard⟩ := hbudget A hA (by
    simpa only [A, SimpleGraph.Subgraph.induce_verts, Set.ncard_coe_finset]
      using hW.trans hN)
  have hEf : E.Finite := by
    let := hA.to_subtype
    apply Set.Finite.subset (s := A.edgeSet) ?_ hE
    rw [← A.image_coe_edgeSet_coe]
    exact (Set.toFinite A.coe.edgeSet).image _
  refine ⟨hEf.toFinset, ?_, ?_⟩
  · rwa [← Set.ncard_eq_toFinset_card E hEf]
  · rw [hEf.coe_toFinset]
    refine SimpleGraph.Colorable.of_hom
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        map_rel' := ?_ } hb
    intro a b hab
    have hab' := SimpleGraph.deleteEdges_adj.mp hab
    exact ⟨⟨a.2, b.2, hab'.1⟩, hab'.2⟩

end Erdos74.HitSets
