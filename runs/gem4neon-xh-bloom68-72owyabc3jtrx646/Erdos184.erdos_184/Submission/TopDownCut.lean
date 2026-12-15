import Submission.Basic
import Submission.Potential
import Submission.CutDense

/-!
# Virtual Cut Count, Top-Down Cut Decomposition, and Asymptotic `Filter.Eventually` Helpers

This module provides:
1. `virtCut G A C X`: the virtual cut count between `X` and `A \ X`, summing direct edges
   `cutEdges G X (A \ X)` and edge-disjoint 2-paths `∑ w ∈ C, min |N(w) ∩ X| |N(w) ∩ (A \ X)|`.
2. `top_down_cut_decomp`: recursive top-down cut decomposition partitioning blocks `B : Fin k → Finset V`
   and external vertices `W` into clusters `(I_a, W_a)` such that every nontrivial block-bipartition
   within each cluster has `virtCut ≥ Δ_cut`, while total cut-away edges (`F_light ⊔ J_away`) are
   bounded by `(k - 1) * Δ_cut`.
3. `Filter.Eventually` asymptotic lemmas for `log2(m + 2)^a / m^b → 0` and
   `exp(C * log2(m + 2)^a - c * m^b / log2(m + 2)^d) → 0` as `m → ∞`.
-/

namespace Erdos184

open SimpleGraph Filter

section VirtualCut

open Classical in
/-- Virtual cut count of a bipartition `(X, A \ X)` of `A` through an auxiliary set `C` in `G`:
direct edges between `X` and `A \ X` plus the maximum number of edge-disjoint length-2 paths
through vertices of `C`. -/
noncomputable def virtCut {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A C X : Finset V) : ℕ :=
  cutEdges G X (A \ X) +
    ∑ w ∈ C, min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ (A \ X)).card

open Classical in
lemma virtCut_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A C X : Finset V) (hX : X ⊆ A) :
    virtCut G A C (A \ X) = virtCut G A C X := by
  unfold virtCut
  have hss : A \ (A \ X) = X := Finset.sdiff_sdiff_eq_self hX
  rw [hss, cutEdges_comm]
  congr 1
  refine Finset.sum_congr rfl fun w _ => min_comm _ _

open Classical in
lemma virtCut_mono_graph {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (A C X : Finset V) :
    virtCut G₁ A C X ≤ virtCut G₂ A C X := by
  unfold virtCut
  have h1 : cutEdges G₁ X (A \ X) ≤ cutEdges G₂ X (A \ X) := cutEdges_mono_graph hle X (A \ X)
  have h2 : ∑ w ∈ C, min (G₁.neighborFinset w ∩ X).card (G₁.neighborFinset w ∩ (A \ X)).card ≤
      ∑ w ∈ C, min (G₂.neighborFinset w ∩ X).card (G₂.neighborFinset w ∩ (A \ X)).card := by
    refine Finset.sum_le_sum fun w _ => min_le_min ?_ ?_
    · refine Finset.card_le_card fun u hu => ?_
      rw [Finset.mem_inter, mem_neighborFinset] at hu ⊢
      exact ⟨hle hu.1, hu.2⟩
    · refine Finset.card_le_card fun u hu => ?_
      rw [Finset.mem_inter, mem_neighborFinset] at hu ⊢
      exact ⟨hle hu.1, hu.2⟩
  omega

open Classical in
/-- Removing edges `G_del ≤ G` decreases `virtCut` by at most `G_del.edgeFinset.card`. -/
lemma virtCut_le_add_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} (hG' : G' ≤ G) {A C X : Finset V} (hAC : Disjoint A C) (hX : X ⊆ A) :
    virtCut G A C X ≤ virtCut G' A C X + (G \ G').edgeFinset.card := by
  set D := G \ G'
  have hsup : G' ⊔ D = G := sup_sdiff_cancel_right hG'
  -- Bound direct cut edges: `cutEdges G X Y ≤ cutEdges G' X Y + cutEdges D X Y`.
  have hcut : cutEdges G X (A \ X) ≤ cutEdges G' X (A \ X) + cutEdges D X (A \ X) := by
    have hdisj : Disjoint X (A \ X) := Finset.disjoint_sdiff
    rw [cutEdges_eq_bipSubgraph_edgeFinset_card G hdisj,
        cutEdges_eq_bipSubgraph_edgeFinset_card G' hdisj,
        cutEdges_eq_bipSubgraph_edgeFinset_card D hdisj]
    have hsub : (bipSubgraph G (X : Set V) ((A \ X : Finset V) : Set V)).edgeFinset ⊆
        (bipSubgraph G' (X : Set V) ((A \ X : Finset V) : Set V)).edgeFinset ∪
        (bipSubgraph D (X : Set V) ((A \ X : Finset V) : Set V)).edgeFinset := by
      intro e he
      rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, bipSubgraph] at he ⊢
        rcases he with ⟨huv, hside⟩
        by_cases h' : G'.Adj u v
        · exact Or.inl ⟨h', hside⟩
        · exact Or.inr ⟨⟨huv, h'⟩, hside⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Bound 2-path terms: for each `w ∈ C`,
  -- `min |N_G(w) ∩ X| |N_G(w) ∩ Y| ≤ min |N_{G'}(w) ∩ X| |N_{G'}(w) ∩ Y| + |N_D(w) ∩ A|`.
  have h2path : ∀ w ∈ C,
      min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ (A \ X)).card ≤
      min (G'.neighborFinset w ∩ X).card (G'.neighborFinset w ∩ (A \ X)).card +
        (D.neighborFinset w ∩ A).card := by
    intro w _
    have hX_split : (G.neighborFinset w ∩ X).card ≤
        (G'.neighborFinset w ∩ X).card + (D.neighborFinset w ∩ X).card := by
      have hsub : G.neighborFinset w ∩ X ⊆ (G'.neighborFinset w ∩ X) ∪ (D.neighborFinset w ∩ X) := by
        intro u hu
        rw [Finset.mem_inter, mem_neighborFinset] at hu
        rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter, mem_neighborFinset,
          mem_neighborFinset]
        by_cases h' : G'.Adj w u
        · exact Or.inl ⟨h', hu.2⟩
        · exact Or.inr ⟨⟨hu.1, h'⟩, hu.2⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hY_split : (G.neighborFinset w ∩ (A \ X)).card ≤
        (G'.neighborFinset w ∩ (A \ X)).card + (D.neighborFinset w ∩ (A \ X)).card := by
      have hsub : G.neighborFinset w ∩ (A \ X) ⊆
          (G'.neighborFinset w ∩ (A \ X)) ∪ (D.neighborFinset w ∩ (A \ X)) := by
        intro u hu
        rw [Finset.mem_inter, mem_neighborFinset] at hu
        rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter, mem_neighborFinset,
          mem_neighborFinset]
        by_cases h' : G'.Adj w u
        · exact Or.inl ⟨h', hu.2⟩
        · exact Or.inr ⟨⟨hu.1, h'⟩, hu.2⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hDX : (D.neighborFinset w ∩ X).card ≤ (D.neighborFinset w ∩ A).card :=
      Finset.card_le_card fun u hu => Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hu).1, hX (Finset.mem_inter.mp hu).2⟩
    have hDY : (D.neighborFinset w ∩ (A \ X)).card ≤ (D.neighborFinset w ∩ A).card :=
      Finset.card_le_card fun u hu => Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hu).1, Finset.sdiff_subset (Finset.mem_inter.mp hu).2⟩
    omega
  have hsum2 : ∑ w ∈ C, min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ (A \ X)).card ≤
      (∑ w ∈ C, min (G'.neighborFinset w ∩ X).card (G'.neighborFinset w ∩ (A \ X)).card) +
      cutEdges D C A := by
    have h1 := Finset.sum_le_sum h2path
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ w ∈ C, (D.neighborFinset w ∩ A).card = cutEdges D C A := by
      convert (cutEdges_eq_sum D C A).symm
    omega
  -- `cutEdges D X (A \ X) + cutEdges D C A ≤ D.edgeFinset.card` since the two edge sets are disjoint!
  have hdisj_XY : Disjoint X (A \ X) := Finset.disjoint_sdiff
  have hdisj_CA : Disjoint C A := hAC.symm
  have hsum_D : cutEdges D X (A \ X) + cutEdges D C A ≤ (G \ G').edgeFinset.card := by
    rw [cutEdges_eq_bipSubgraph_edgeFinset_card D hdisj_XY,
        cutEdges_eq_bipSubgraph_edgeFinset_card D hdisj_CA]
    set E₁ := (bipSubgraph D (X : Set V) ((A \ X : Finset V) : Set V)).edgeFinset
    set E₂ := (bipSubgraph D (C : Set V) (A : Set V)).edgeFinset
    have hdisjE : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [SimpleGraph.mem_edgeFinset] at he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, bipSubgraph] at he1 he2
        rcases he1.2 with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
        · have huA : u ∈ A := hX huX
          have hvA : v ∈ A := (Finset.mem_sdiff.mp hvY).1
          rcases he2.2 with ⟨huC, _⟩ | ⟨_, hvC⟩
          · exact Finset.disjoint_left.mp hAC huA huC
          · exact Finset.disjoint_left.mp hAC hvA hvC
        · have huA : u ∈ A := (Finset.mem_sdiff.mp huY).1
          have hvA : v ∈ A := hX hvX
          rcases he2.2 with ⟨huC, _⟩ | ⟨_, hvC⟩
          · exact Finset.disjoint_left.mp hAC huA huC
          · exact Finset.disjoint_left.mp hAC hvA hvC
    have hsub : E₁ ∪ E₂ ⊆ (G \ G').edgeFinset := by
      intro e he
      rw [Finset.mem_union] at he
      rw [SimpleGraph.mem_edgeFinset]
      rcases he with h1 | h2
      · rw [SimpleGraph.mem_edgeFinset] at h1
        induction e using Sym2.ind with | _ u v => exact h1.1
      · rw [SimpleGraph.mem_edgeFinset] at h2
        induction e using Sym2.ind with | _ u v => exact h2.1
    rw [← Finset.card_union_of_disjoint hdisjE]
    exact Finset.card_le_card hsub
  unfold virtCut
  omega

open Classical in
/-- Moving a single vertex `v ∈ A` across the cut `(X, A \ X)` changes `virtCut` by at most
`A.card + C.card`. -/
lemma virtCut_insert_sdiff_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A C X : Finset V} (hX : X ⊆ A) {v : V} (hv : v ∈ A) :
    (virtCut G A C X : ℤ) - (virtCut G A C (insert v X) : ℤ) ≤ (A.card + C.card : ℤ) ∧
    (virtCut G A C (insert v X) : ℤ) - (virtCut G A C X : ℤ) ≤ (A.card + C.card : ℤ) := by
  by_cases hvX : v ∈ X
  · rw [Finset.insert_eq_of_mem hvX]; simp; omega
  have hY : A \ X = insert v (A \ insert v X) := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · intro ⟨huA, huX⟩
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr ⟨huA, fun h => by rcases h with rfl | h' <;> tauto⟩
    · rintro (rfl | ⟨huA, hu⟩)
      · exact ⟨hv, hvX⟩
      · exact ⟨huA, fun h => hu (Or.inr h)⟩
  set Y' := A \ insert v X
  have hvY' : v ∉ Y' := by simp [Y']
  -- Direct cut edges change by at most `A.card`.
  have hcut_diff :
      (cutEdges G X (A \ X) : ℤ) - (cutEdges G (insert v X) Y' : ℤ) ≤ (A.card : ℤ) ∧
      (cutEdges G (insert v X) Y' : ℤ) - (cutEdges G X (A \ X) : ℤ) ≤ (A.card : ℤ) := by
    have h1 : cutEdges G X (A \ X) = cutEdges G X Y' + cutEdges G X {v} := by
      rw [hY, ← Finset.union_singleton, cutEdges_union_right G (by simp [hvY'])]
    have h2 : cutEdges G (insert v X) Y' = cutEdges G X Y' + cutEdges G {v} Y' := by
      rw [← Finset.union_singleton, cutEdges_union_left G (by simp [hvX])]
    have h3 : cutEdges G X {v} ≤ A.card := by
      rw [cutEdges_comm, cutEdges_singleton_left]
      exact (Finset.card_le_card (Finset.inter_subset_right)).trans (Finset.card_le_card hX)
    have h4 : cutEdges G {v} Y' ≤ A.card := by
      rw [cutEdges_singleton_left]
      exact (Finset.card_le_card (Finset.inter_subset_right)).trans
        (Finset.card_le_card Finset.sdiff_subset)
    omega
  -- Each `w ∈ C` term changes by at most `1`.
  have h2_diff : ∀ w ∈ C,
      ((min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ (A \ X)).card : ℕ) : ℤ) -
      ((min (G.neighborFinset w ∩ insert v X).card (G.neighborFinset w ∩ Y').card : ℕ) : ℤ) ≤ 1 ∧
      ((min (G.neighborFinset w ∩ insert v X).card (G.neighborFinset w ∩ Y').card : ℕ) : ℤ) -
      ((min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ (A \ X)).card : ℕ) : ℤ) ≤ 1 := by
    intro w _
    have ha1 : (G.neighborFinset w ∩ X).card ≤ (G.neighborFinset w ∩ insert v X).card :=
      Finset.card_le_card fun u hu => Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hu).1, Finset.subset_insert v X (Finset.mem_inter.mp hu).2⟩
    have ha2 : (G.neighborFinset w ∩ insert v X).card ≤ (G.neighborFinset w ∩ X).card + 1 := by
      have hsub : G.neighborFinset w ∩ insert v X ⊆ insert v (G.neighborFinset w ∩ X) := by
        intro u hu; simp only [Finset.mem_inter, Finset.mem_insert] at hu ⊢
        rcases hu.2 with rfl | huX
        · exact Or.inl rfl
        · exact Or.inr ⟨hu.1, huX⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hb1 : (G.neighborFinset w ∩ Y').card ≤ (G.neighborFinset w ∩ (A \ X)).card := by
      rw [hY]
      exact Finset.card_le_card fun u hu => Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hu).1, Finset.subset_insert v Y' (Finset.mem_inter.mp hu).2⟩
    have hb2 : (G.neighborFinset w ∩ (A \ X)).card ≤ (G.neighborFinset w ∩ Y').card + 1 := by
      rw [hY]
      have hsub : G.neighborFinset w ∩ insert v Y' ⊆ insert v (G.neighborFinset w ∩ Y') := by
        intro u hu; simp only [Finset.mem_inter, Finset.mem_insert] at hu ⊢
        rcases hu.2 with rfl | huY
        · exact Or.inl rfl
        · exact Or.inr ⟨hu.1, huY⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  have hsum1 :
      (∑ w ∈ C, ((min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ (A \ X)).card : ℕ) : ℤ)) -
      (∑ w ∈ C, ((min (G.neighborFinset w ∩ insert v X).card (G.neighborFinset w ∩ Y').card : ℕ) : ℤ)) ≤
      (C.card : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ w ∈ C, (((min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ (A \ X)).card : ℕ) : ℤ) -
            ((min (G.neighborFinset w ∩ insert v X).card (G.neighborFinset w ∩ Y').card : ℕ) : ℤ))
        ≤ ∑ _w ∈ C, (1 : ℤ) := Finset.sum_le_sum fun w hw => (h2_diff w hw).1
      _ = (C.card : ℤ) := by simp
  have hsum2 :
      (∑ w ∈ C, ((min (G.neighborFinset w ∩ insert v X).card (G.neighborFinset w ∩ Y').card : ℕ) : ℤ)) -
      (∑ w ∈ C, ((min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ (A \ X)).card : ℕ) : ℤ)) ≤
      (C.card : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ w ∈ C, (((min (G.neighborFinset w ∩ insert v X).card (G.neighborFinset w ∩ Y').card : ℕ) : ℤ) -
            ((min (G.neighborFinset w ∩ X).card (G.neighborFinset w ∩ (A \ X)).card : ℕ) : ℤ))
        ≤ ∑ _w ∈ C, (1 : ℤ) := Finset.sum_le_sum fun w hw => (h2_diff w hw).2
      _ = (C.card : ℤ) := by simp
  unfold virtCut
  simp only [Nat.cast_add, Nat.cast_sum]
  dsimp only [Y'] at hcut_diff hsum1 hsum2
  omega

open Classical in
/-- Lipschitz bound on `virtCut` under symmetric difference: for any `X, X' ⊆ A`,
`virtCut G A C X' ≤ virtCut G A C X + (A.card + C.card) * ((X \ X').card + (X' \ X).card)`. -/
lemma virtCut_symmDiff_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A C X X' : Finset V} (hX : X ⊆ A) (hX' : X' ⊆ A) :
    virtCut G A C X' ≤ virtCut G A C X + (A.card + C.card) * ((X \ X').card + (X' \ X).card) := by
  -- Step 1: Move from `X` up to `X ∪ X'` by inserting elements of `X' \ X`.
  have hstep_ins : ∀ (D : Finset V) (Y : Finset V), Y ⊆ A → D ⊆ A → Disjoint Y D →
      (virtCut G A C Y : ℤ) - (virtCut G A C (Y ∪ D) : ℤ) ≤ ((A.card + C.card) * D.card : ℤ) ∧
      (virtCut G A C (Y ∪ D) : ℤ) - (virtCut G A C Y : ℤ) ≤ ((A.card + C.card) * D.card : ℤ) := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro Y _ _ _; simp
    | @insert v D hv ih =>
      intro Y hY hD hdisj
      have hvA : v ∈ A := hD (Finset.mem_insert_self v D)
      have hD' : D ⊆ A := (Finset.subset_insert v D).trans hD
      have hdisj' : Disjoint (insert v Y) D := by
        rw [Finset.disjoint_insert_left]
        exact ⟨hv, (Finset.disjoint_insert_right.mp hdisj).2⟩
      have hY' : insert v Y ⊆ A := Finset.insert_subset_iff.mpr ⟨hvA, hY⟩
      have h1 := virtCut_insert_sdiff_bound G (C := C) hY hvA
      have h2 := ih (insert v Y) hY' hD' hdisj'
      have hun : Y ∪ insert v D = insert v Y ∪ D := by ext u; simp [or_comm]
      rw [hun, Finset.card_insert_of_notMem hv]
      push_cast
      constructor <;> nlinarith
  have hU1 := hstep_ins (X' \ X) X hX (Finset.sdiff_subset.trans hX') Finset.disjoint_sdiff
  have hU2 := hstep_ins (X \ X') X' hX' (Finset.sdiff_subset.trans hX) Finset.disjoint_sdiff
  have heq_union : X ∪ (X' \ X) = X' ∪ (X \ X') := by ext u; simp; tauto
  rw [heq_union] at hU1
  have hZ : (virtCut G A C X' : ℤ) ≤
      (virtCut G A C X : ℤ) + ((A.card + C.card) * ((X \ X').card + (X' \ X).card) : ℤ) := by
    nlinarith [hU1.2, hU2.1]
  exact_mod_cast hZ

end VirtualCut

section TopDownCutDecomposition

open Classical in
/-- Auxiliary recursive step for top-down cut decomposition on a subset of blocks `I ⊆ Fin k`
and an external vertex set `W_cur` disjoint from `I.biUnion B`. -/
private lemma top_down_cut_decomp_aux {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {B : Fin k → Finset V} (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (Δ_cut : ℕ) :
    ∀ (n : ℕ) (I : Finset (Fin k)) (W_cur : Finset V) (F J : SimpleGraph V),
      I.card = n → I.Nonempty →
      Disjoint (I.biUnion B) W_cur →
      (∀ u v, F.Adj u v → u ∈ I.biUnion B ∧ v ∈ I.biUnion B) →
      (∀ u v, J.Adj u v →
        (u ∈ I.biUnion B ∧ v ∈ W_cur) ∨ (u ∈ W_cur ∧ v ∈ I.biUnion B)) →
      ∃ (clusters : List (Finset (Fin k) × Finset V))
        (F_light J_away : SimpleGraph V),
        -- Partition of `I` and `W_cur` into nonempty block-clusters and pairwise disjoint `W`-parts
        (∀ cl ∈ clusters, cl.1.Nonempty ∧ cl.1 ⊆ I ∧ cl.2 ⊆ W_cur) ∧
        clusters.Pairwise (fun c₁ c₂ => Disjoint c₁.1 c₂.1 ∧ Disjoint c₁.2 c₂.2) ∧
        (∀ i ∈ I, ∃ cl ∈ clusters, i ∈ cl.1) ∧
        (∀ w ∈ W_cur, ∃ cl ∈ clusters, w ∈ cl.2) ∧
        -- Edge partition of `F` and `J`
        F_light ≤ F ∧ J_away ≤ J ∧
        (∀ u v, (F \ F_light).Adj u v ↔
          F.Adj u v ∧ ∃ cl ∈ clusters, u ∈ cl.1.biUnion B ∧ v ∈ cl.1.biUnion B) ∧
        (∀ u v, (J \ J_away).Adj u v ↔
          J.Adj u v ∧ ∃ cl ∈ clusters,
            (u ∈ cl.1.biUnion B ∧ v ∈ cl.2) ∨ (u ∈ cl.2 ∧ v ∈ cl.1.biUnion B)) ∧
        -- Cut-away edge budget
        F_light.edgeFinset.card + J_away.edgeFinset.card ≤ (n - 1) * Δ_cut ∧
        -- Cluster virtual cut lower bound for every nontrivial block-bipartition
        (∀ cl ∈ clusters, ∀ S : Finset (Fin k), S ⊆ cl.1 → S.Nonempty → S ≠ cl.1 →
          Δ_cut ≤ virtCut ((F \ F_light) ⊔ (J \ J_away)) (cl.1.biUnion B) cl.2 (S.biUnion B)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro I W_cur F J hI_card hI_ne hIW_disj hF_supp hJ_supp
    set U_I := I.biUnion B
    by_cases hgood : ∀ S : Finset (Fin k), S ⊆ I → S.Nonempty → S ≠ I →
        Δ_cut ≤ virtCut (F ⊔ J) U_I W_cur (S.biUnion B)
    · -- Base case: `(I, W_cur)` is already well-connected; return single cluster.
      refine ⟨[(I, W_cur)], ⊥, ⊥, ?_, ?_, ?_, ?_, bot_le, bot_le, ?_, ?_, ?_, ?_⟩
      · intro cl hcl; rw [List.mem_singleton.mp hcl]; exact ⟨hI_ne, le_rfl, le_rfl⟩
      · simp
      · intro i hi; exact ⟨(I, W_cur), List.mem_singleton_self _, hi⟩
      · intro w hw; exact ⟨(I, W_cur), List.mem_singleton_self _, hw⟩
      · intro u v
        simp only [sdiff_bot, List.mem_singleton, exists_eq_left]
        exact ⟨fun h => ⟨h, hF_supp u v h⟩, fun h => h.1⟩
      · intro u v
        simp only [sdiff_bot, List.mem_singleton, exists_eq_left]
        exact ⟨fun h => ⟨h, hJ_supp u v h⟩, fun h => h.1⟩
      · have hbot : ∀ {inst : Fintype (⊥ : SimpleGraph V).edgeSet},
            (@SimpleGraph.edgeFinset V ⊥ inst).card = 0 := by
          intro inst
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he; rw [SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with | _ u v => exact he
        exact le_trans (Nat.add_le_add (le_of_eq hbot) (le_of_eq hbot)) (Nat.zero_le _)
      · intro cl hcl S hSI hSne hSneq
        rcases List.mem_singleton.mp hcl with rfl
        simp only [sdiff_bot]
        exact hgood S hSI hSne hSneq
    · -- Recursive step: split `(I, W_cur)` along a sparse block-cut `(S, T)`.
      push Not at hgood
      obtain ⟨S, hSI, hSne, hSneq, hlt⟩ := hgood
      set T : Finset (Fin k) := I \ S
      have hTne : T.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hTe
        exact hSneq (Finset.Subset.antisymm hSI (Finset.sdiff_eq_empty_iff_subset.mp hTe))
      have hST_disj : Disjoint S T := Finset.disjoint_sdiff
      have hST_union : S ∪ T = I := Finset.union_sdiff_of_subset hSI
      have hScard_lt : S.card < n := by
        have hsum : S.card + T.card = I.card := by
          rw [← Finset.card_union_of_disjoint hST_disj, hST_union]
        have hTpos : 0 < T.card := Finset.card_pos.mpr hTne
        omega
      have hTcard_lt : T.card < n := by
        have hsum : S.card + T.card = I.card := by
          rw [← Finset.card_union_of_disjoint hST_disj, hST_union]
        have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
        omega
      set U_S := S.biUnion B
      set U_T := T.biUnion B
      have hU_disj : Disjoint U_S U_T := by
        rw [Finset.disjoint_left]
        intro v hvS hvT
        rcases Finset.mem_biUnion.mp hvS with ⟨i, hiS, hvi⟩
        rcases Finset.mem_biUnion.mp hvT with ⟨j, hjT, hvj⟩
        have hij : i ≠ j := fun h => Finset.disjoint_left.mp hST_disj hiS (h ▸ hjT)
        exact Finset.disjoint_left.mp (hB_disj hij) hvi hvj
      have hU_union : U_S ∪ U_T = U_I := by
        dsimp only [U_S, U_T, U_I]
        rw [← Finset.union_biUnion, hST_union]
      have hU_sdiff : U_I \ U_S = U_T := by
        rw [← hU_union, Finset.union_sdiff_cancel_left hU_disj]
      -- Partition `W_cur` by majority neighborhood side.
      set W_S : Finset V :=
        W_cur.filter (fun w => (J.neighborFinset w ∩ U_T).card ≤ (J.neighborFinset w ∩ U_S).card)
      set W_T : Finset V := W_cur \ W_S
      have hWS_sub : W_S ⊆ W_cur := Finset.filter_subset _ _
      have hWT_sub : W_T ⊆ W_cur := Finset.sdiff_subset
      have hW_disj : Disjoint W_S W_T := Finset.disjoint_sdiff
      have hW_union : W_S ∪ W_T = W_cur := Finset.union_sdiff_of_subset hWS_sub
      -- Split `F` and `J` into cross-cut pieces and two recursive subproblems.
      set F_S : SimpleGraph V := inducedSubgraph F (U_S : Set V)
      set F_T : SimpleGraph V := inducedSubgraph F (U_T : Set V)
      set F_cut : SimpleGraph V := bipSubgraph F (U_S : Set V) (U_T : Set V)
      set J_S : SimpleGraph V := bipSubgraph J (U_S : Set V) (W_S : Set V)
      set J_T : SimpleGraph V := bipSubgraph J (U_T : Set V) (W_T : Set V)
      set J_cut : SimpleGraph V :=
        bipSubgraph J (U_S : Set V) (W_T : Set V) ⊔ bipSubgraph J (U_T : Set V) (W_S : Set V)
      -- Count `F_cut.edgeFinset.card + J_cut.edgeFinset.card = virtCut (F ⊔ J) U_I W_cur U_S`.
      have hcut_count : F_cut.edgeFinset.card + J_cut.edgeFinset.card =
          virtCut (F ⊔ J) U_I W_cur U_S := by
        have hF_eq : F_cut.edgeFinset.card = cutEdges (F ⊔ J) U_S U_T := by
          rw [← cutEdges_eq_bipSubgraph_edgeFinset_card F hU_disj]
          rw [cutEdges_eq_sum F U_S U_T, cutEdges_eq_sum (F ⊔ J) U_S U_T]
          refine Finset.sum_congr rfl fun u hu => ?_
          congr 1; ext v
          simp only [Finset.mem_inter, mem_neighborFinset, sup_adj]
          constructor
          · intro ⟨h, hv⟩; exact ⟨Or.inl h, hv⟩
          · rintro ⟨h | h, hv⟩
            · exact ⟨h, hv⟩
            · exfalso
              have hvU : v ∈ U_I := by rw [← hU_union]; exact Finset.mem_union_right _ hv
              have huU : u ∈ U_I := by rw [← hU_union]; exact Finset.mem_union_left _ hu
              rcases hJ_supp u v h with ⟨_, hvW⟩ | ⟨huW, _⟩
              · exact Finset.disjoint_left.mp hIW_disj hvU hvW
              · exact Finset.disjoint_left.mp hIW_disj huU huW
        have hJ_disj_pieces :
            ∀ u v, (bipSubgraph J (U_S : Set V) (W_T : Set V)).Adj u v →
              ¬ (bipSubgraph J (U_T : Set V) (W_S : Set V)).Adj u v := by
          intro u v h1 h2
          rcases h1.2 with ⟨huS, hvWT⟩ | ⟨huWT, hvS⟩
          · rcases h2.2 with ⟨huT, _⟩ | ⟨huWS, _⟩
            · exact Finset.disjoint_left.mp hU_disj huS huT
            · exact Finset.disjoint_left.mp hIW_disj (hU_union ▸ Finset.mem_union_left _ huS)
                (hWS_sub huWS)
          · rcases h2.2 with ⟨huT, _⟩ | ⟨huWS, _⟩
            · exact Finset.disjoint_left.mp hIW_disj (hU_union ▸ Finset.mem_union_right _ huT)
                (hWT_sub huWT)
            · exact Finset.disjoint_left.mp hW_disj huWS huWT
        have hJ_card : J_cut.edgeFinset.card =
            (bipSubgraph J (U_S : Set V) (W_T : Set V)).edgeFinset.card +
            (bipSubgraph J (U_T : Set V) (W_S : Set V)).edgeFinset.card := by
          have hun : J_cut.edgeFinset =
              (bipSubgraph J (U_S : Set V) (W_T : Set V)).edgeFinset ∪
              (bipSubgraph J (U_T : Set V) (W_S : Set V)).edgeFinset := by
            ext e
            simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
            induction e using Sym2.ind with | _ u v => simp [J_cut]
          have hdisjE : Disjoint (bipSubgraph J (U_S : Set V) (W_T : Set V)).edgeFinset
              (bipSubgraph J (U_T : Set V) (W_S : Set V)).edgeFinset := by
            rw [Finset.disjoint_left]
            intro e h1 h2
            rw [SimpleGraph.mem_edgeFinset] at h1 h2
            induction e using Sym2.ind with
            | _ u v => exact hJ_disj_pieces u v h1 h2
          rw [hun, Finset.card_union_of_disjoint hdisjE]
        have hU_S_WT : Disjoint U_S W_T :=
          hIW_disj.mono (hU_union ▸ Finset.subset_union_left) hWT_sub
        have hU_T_WS : Disjoint U_T W_S :=
          hIW_disj.mono (hU_union ▸ Finset.subset_union_right) hWS_sub
        have hJ_sum : J_cut.edgeFinset.card =
            ∑ w ∈ W_cur, min ((F ⊔ J).neighborFinset w ∩ U_S).card
              ((F ⊔ J).neighborFinset w ∩ U_T).card := by
          rw [hJ_card, ← cutEdges_eq_bipSubgraph_edgeFinset_card J hU_S_WT,
              ← cutEdges_eq_bipSubgraph_edgeFinset_card J hU_T_WS,
              cutEdges_comm J U_S W_T, cutEdges_comm J U_T W_S,
              cutEdges_eq_sum J W_T U_S, cutEdges_eq_sum J W_S U_T]
          have hFJ_nbr : ∀ w ∈ W_cur, (F ⊔ J).neighborFinset w = J.neighborFinset w := by
            intro w hw
            ext u
            simp only [mem_neighborFinset, sup_adj]
            constructor
            · rintro (hF | hJ)
              · exfalso
                exact Finset.disjoint_left.mp hIW_disj (hF_supp w u hF).1 hw
              · exact hJ
            · exact Or.inr
          rw [← hW_union, Finset.sum_union hW_disj, add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun w hw => ?_
            rw [hFJ_nbr w (hWS_sub hw)]
            have hle := (Finset.mem_filter.mp hw).2
            exact (min_eq_right hle).symm
          · refine Finset.sum_congr rfl fun w hw => ?_
            rw [hFJ_nbr w (hWT_sub hw)]
            have hnot : ¬ (J.neighborFinset w ∩ U_T).card ≤ (J.neighborFinset w ∩ U_S).card := by
              intro hle
              exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw).1, hle⟩)
            exact (min_eq_left (by omega)).symm
        unfold virtCut
        rw [hU_sdiff, hF_eq, hJ_sum]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        congr 2 <;> (congr 1; ext u; simp [mem_neighborFinset])
      -- Apply IH to `(S, W_S)` and `(T, W_T)`.
      have hSW_disj : Disjoint U_S W_S :=
        hIW_disj.mono (hU_union ▸ Finset.subset_union_left) hWS_sub
      have hTW_disj : Disjoint U_T W_T :=
        hIW_disj.mono (hU_union ▸ Finset.subset_union_right) hWT_sub
      obtain ⟨clS, FlS, JaS, hclS_sub, hclS_pw, hclS_I, hclS_W, hFlS_le, hJaS_le,
          hFS_rem, hJS_rem, hbudS, hcutS⟩ :=
        ih S.card hScard_lt S W_S F_S J_S rfl hSne hSW_disj
          (fun _ _ h => ⟨h.1, h.2.1⟩)
          (fun _ _ h => by
            rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩)
      obtain ⟨clT, FlT, JaT, hclT_sub, hclT_pw, hclT_I, hclT_W, hFlT_le, hJaT_le,
          hFT_rem, hJT_rem, hbudT, hcutT⟩ :=
        ih T.card hTcard_lt T W_T F_T J_T rfl hTne hTW_disj
          (fun _ _ h => ⟨h.1, h.2.1⟩)
          (fun _ _ h => by
            rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩)
      let Fl : SimpleGraph V := F_cut ⊔ FlS ⊔ FlT
      let Ja : SimpleGraph V := J_cut ⊔ JaS ⊔ JaT
      have hFl_le : Fl ≤ F := by
        refine sup_le (sup_le (fun _ _ h => h.1) (le_trans hFlS_le (fun _ _ h => h.2.2)))
          (le_trans hFlT_le (fun _ _ h => h.2.2))
      have hJa_le : Ja ≤ J := by
        refine sup_le (sup_le (sup_le (fun _ _ h => h.1) (fun _ _ h => h.1))
          (le_trans hJaS_le (fun _ _ h => h.1)))
          (le_trans hJaT_le (fun _ _ h => h.1))
      -- Helper: `F \ Fl` splits cleanly across `S` and `T`.
      have hF_rem_iff : ∀ u v, (F \ Fl).Adj u v ↔
          (F_S \ FlS).Adj u v ∨ (F_T \ FlT).Adj u v := by
        intro u v
        simp only [sdiff_adj, Fl, sup_adj]
        constructor
        · intro ⟨hFuv, hnot⟩
          push Not at hnot
          rcases hnot with ⟨⟨hnotCut, hnotS⟩, hnotT⟩
          rcases hF_supp u v hFuv with ⟨huU, hvU⟩
          rw [← hU_union, Finset.mem_union] at huU hvU
          rcases huU with huS | huT <;> rcases hvU with hvS | hvT
          · exact Or.inl ⟨⟨huS, hvS, hFuv⟩, hnotS⟩
          · exact False.elim (hnotCut ⟨hFuv, Or.inl ⟨huS, hvT⟩⟩)
          · exact False.elim (hnotCut ⟨hFuv, Or.inr ⟨huT, hvS⟩⟩)
          · exact Or.inr ⟨⟨huT, hvT, hFuv⟩, hnotT⟩
        · rintro (⟨⟨huS, hvS, hFuv⟩, hnotS⟩ | ⟨⟨huT, hvT, hFuv⟩, hnotT⟩)
          · refine ⟨hFuv, fun h => ?_⟩
            rcases h with (hcut' | hFlS') | hFlT'
            · rcases hcut'.2 with ⟨_, hvT⟩ | ⟨huT, _⟩
              · exact Finset.disjoint_left.mp hU_disj hvS hvT
              · exact Finset.disjoint_left.mp hU_disj huS huT
            · exact hnotS hFlS'
            · exact Finset.disjoint_left.mp hU_disj huS (hFlT_le hFlT').1
          · refine ⟨hFuv, fun h => ?_⟩
            rcases h with (hcut' | hFlS') | hFlT'
            · rcases hcut'.2 with ⟨huS, _⟩ | ⟨_, hvS⟩
              · exact Finset.disjoint_left.mp hU_disj huS huT
              · exact Finset.disjoint_left.mp hU_disj hvS hvT
            · exact Finset.disjoint_left.mp hU_disj (hFlS_le hFlS').1 huT
            · exact hnotT hFlT'
      have hJ_rem_iff : ∀ u v, (J \ Ja).Adj u v ↔
          (J_S \ JaS).Adj u v ∨ (J_T \ JaT).Adj u v := by
        intro u v
        simp only [sdiff_adj, Ja, sup_adj]
        constructor
        · intro ⟨hJuv, hnot⟩
          push Not at hnot
          rcases hnot with ⟨⟨hnotCut, hnotS⟩, hnotT⟩
          have hnotCut1 : ¬ (bipSubgraph J (U_S : Set V) (W_T : Set V)).Adj u v := fun h => hnotCut (Or.inl h)
          have hnotCut2 : ¬ (bipSubgraph J (U_T : Set V) (W_S : Set V)).Adj u v := fun h => hnotCut (Or.inr h)
          rcases hJ_supp u v hJuv with ⟨huU, hvW⟩ | ⟨huW, hvU⟩
          · rw [← hU_union, Finset.mem_union] at huU
            rw [← hW_union, Finset.mem_union] at hvW
            rcases huU with huS | huT <;> rcases hvW with hvWS | hvWT
            · exact Or.inl ⟨⟨hJuv, Or.inl ⟨huS, hvWS⟩⟩, hnotS⟩
            · exact False.elim (hnotCut1 ⟨hJuv, Or.inl ⟨huS, hvWT⟩⟩)
            · exact False.elim (hnotCut2 ⟨hJuv, Or.inl ⟨huT, hvWS⟩⟩)
            · exact Or.inr ⟨⟨hJuv, Or.inl ⟨huT, hvWT⟩⟩, hnotT⟩
          · rw [← hW_union, Finset.mem_union] at huW
            rw [← hU_union, Finset.mem_union] at hvU
            rcases huW with huWS | huWT <;> rcases hvU with hvS | hvT
            · exact Or.inl ⟨⟨hJuv, Or.inr ⟨huWS, hvS⟩⟩, hnotS⟩
            · exact False.elim (hnotCut2 ⟨hJuv, Or.inr ⟨huWS, hvT⟩⟩)
            · exact False.elim (hnotCut1 ⟨hJuv, Or.inr ⟨huWT, hvS⟩⟩)
            · exact Or.inr ⟨⟨hJuv, Or.inr ⟨huWT, hvT⟩⟩, hnotT⟩
        · rintro (⟨hJS, hnotS⟩ | ⟨hJT, hnotT⟩)
          · refine ⟨hJS.1, fun h => ?_⟩
            rcases h with ((h1 | h2) | hJaS') | hJaT'
            · rcases hJS.2 with ⟨huS, hvWS⟩ | ⟨huWS, hvS⟩
              · rcases h1.2 with ⟨_, hvWT⟩ | ⟨huWT, _⟩
                · exact Finset.disjoint_left.mp hW_disj hvWS hvWT
                · exact Finset.disjoint_left.mp hIW_disj (hU_union ▸ Finset.mem_union_left _ huS) (hWT_sub huWT)
              · rcases h1.2 with ⟨huS, _⟩ | ⟨huWT, _⟩
                · exact Finset.disjoint_left.mp hIW_disj (hU_union ▸ Finset.mem_union_left _ huS) (hWS_sub huWS)
                · exact Finset.disjoint_left.mp hW_disj huWS huWT
            · rcases hJS.2 with ⟨huS, hvWS⟩ | ⟨huWS, hvS⟩
              · rcases h2.2 with ⟨huT, _⟩ | ⟨huWS', _⟩
                · exact Finset.disjoint_left.mp hU_disj huS huT
                · exact Finset.disjoint_left.mp hIW_disj (hU_union ▸ Finset.mem_union_left _ huS) (hWS_sub huWS')
              · rcases h2.2 with ⟨huT, _⟩ | ⟨_, hvT⟩
                · exact Finset.disjoint_left.mp hIW_disj (hU_union ▸ Finset.mem_union_right _ huT) (hWS_sub huWS)
                · exact Finset.disjoint_left.mp hU_disj hvS hvT
            · exact hnotS hJaS'
            · have hJT' := hJaT_le hJaT'
              rcases hJS.2 with ⟨huS, hvWS⟩ | ⟨huWS, hvS⟩
              · rcases hJT'.2 with ⟨huT, _⟩ | ⟨huWT, _⟩
                · exact Finset.disjoint_left.mp hU_disj huS huT
                · exact Finset.disjoint_left.mp hIW_disj (hU_union ▸ Finset.mem_union_left _ huS) (hWT_sub huWT)
              · rcases hJT'.2 with ⟨huT, _⟩ | ⟨huWT, _⟩
                · exact Finset.disjoint_left.mp hIW_disj (hU_union ▸ Finset.mem_union_right _ huT) (hWS_sub huWS)
                · exact Finset.disjoint_left.mp hW_disj huWS huWT
          · refine ⟨hJT.1, fun h => ?_⟩
            rcases h with ((h1 | h2) | hJaS') | hJaT'
            · rcases hJT.2 with ⟨huT, hvWT⟩ | ⟨huWT, hvT⟩
              · rcases h1.2 with ⟨huS, _⟩ | ⟨huWT', _⟩
                · exact Finset.disjoint_left.mp hU_disj huS huT
                · exact Finset.disjoint_left.mp hIW_disj (hU_union ▸ Finset.mem_union_right _ huT) (hWT_sub huWT')
              · rcases h1.2 with ⟨huS, _⟩ | ⟨_, hvS⟩
                · exact Finset.disjoint_left.mp hIW_disj (hU_union ▸ Finset.mem_union_left _ huS) (hWT_sub huWT)
                · exact Finset.disjoint_left.mp hU_disj hvS hvT
            · rcases hJT.2 with ⟨huT, hvWT⟩ | ⟨huWT, hvT⟩
              · rcases h2.2 with ⟨_, hvWS⟩ | ⟨huWS, _⟩
                · exact Finset.disjoint_left.mp hW_disj hvWS hvWT
                · exact Finset.disjoint_left.mp hIW_disj (hU_union ▸ Finset.mem_union_right _ huT) (hWS_sub huWS)
              · rcases h2.2 with ⟨huT', _⟩ | ⟨huWS, _⟩
                · exact Finset.disjoint_left.mp hIW_disj (hU_union ▸ Finset.mem_union_right _ huT') (hWT_sub huWT)
                · exact Finset.disjoint_left.mp hW_disj huWS huWT
            · have hJS' := hJaS_le hJaS'
              rcases hJT.2 with ⟨huT, hvWT⟩ | ⟨huWT, hvT⟩
              · rcases hJS'.2 with ⟨huS, _⟩ | ⟨huWS, _⟩
                · exact Finset.disjoint_left.mp hU_disj huS huT
                · exact Finset.disjoint_left.mp hIW_disj (hU_union ▸ Finset.mem_union_right _ huT) (hWS_sub huWS)
              · rcases hJS'.2 with ⟨huS, _⟩ | ⟨huWS, _⟩
                · exact Finset.disjoint_left.mp hIW_disj (hU_union ▸ Finset.mem_union_left _ huS) (hWT_sub huWT)
                · exact Finset.disjoint_left.mp hW_disj huWS huWT
            · exact hnotT hJaT'
      refine ⟨clS ++ clT, Fl, Ja, ?_, ?_, ?_, ?_, hFl_le, hJa_le, ?_, ?_, ?_, ?_⟩
      · intro cl hcl
        rcases List.mem_append.mp hcl with h1 | h2
        · rcases hclS_sub cl h1 with ⟨hne, hI', hW'⟩
          exact ⟨hne, hI'.trans hSI, hW'.trans hWS_sub⟩
        · rcases hclT_sub cl h2 with ⟨hne, hI', hW'⟩
          exact ⟨hne, hI'.trans Finset.sdiff_subset, hW'.trans hWT_sub⟩
      · rw [List.pairwise_append]
        refine ⟨hclS_pw, hclT_pw, fun c₁ hc₁ c₂ hc₂ => ?_⟩
        exact ⟨hST_disj.mono (hclS_sub c₁ hc₁).2.1 (hclT_sub c₂ hc₂).2.1,
               hW_disj.mono (hclS_sub c₁ hc₁).2.2 (hclT_sub c₂ hc₂).2.2⟩
      · intro i hi
        rw [← hST_union, Finset.mem_union] at hi
        rcases hi with hiS | hiT
        · rcases hclS_I i hiS with ⟨cl, hcl, hmem⟩
          exact ⟨cl, List.mem_append_left _ hcl, hmem⟩
        · rcases hclT_I i hiT with ⟨cl, hcl, hmem⟩
          exact ⟨cl, List.mem_append_right _ hcl, hmem⟩
      · intro w hw
        rw [← hW_union, Finset.mem_union] at hw
        rcases hw with hwS | hwT
        · rcases hclS_W w hwS with ⟨cl, hcl, hmem⟩
          exact ⟨cl, List.mem_append_left _ hcl, hmem⟩
        · rcases hclT_W w hwT with ⟨cl, hcl, hmem⟩
          exact ⟨cl, List.mem_append_right _ hcl, hmem⟩
      · intro u v
        rw [hF_rem_iff, hFS_rem, hFT_rem]
        constructor
        · rintro (⟨h1, cl, hcl, hu, hv⟩ | ⟨h2, cl, hcl, hu, hv⟩)
          · exact ⟨h1.2.2, cl, List.mem_append_left _ hcl, hu, hv⟩
          · exact ⟨h2.2.2, cl, List.mem_append_right _ hcl, hu, hv⟩
        · rintro ⟨hFuv, cl, hcl, hu, hv⟩
          rcases List.mem_append.mp hcl with h1 | h2
          · have huS : u ∈ U_S := Finset.biUnion_subset_biUnion_of_subset_left B (hclS_sub cl h1).2.1 hu
            have hvS : v ∈ U_S := Finset.biUnion_subset_biUnion_of_subset_left B (hclS_sub cl h1).2.1 hv
            exact Or.inl ⟨⟨huS, hvS, hFuv⟩, cl, h1, hu, hv⟩
          · have huT : u ∈ U_T := Finset.biUnion_subset_biUnion_of_subset_left B (hclT_sub cl h2).2.1 hu
            have hvT : v ∈ U_T := Finset.biUnion_subset_biUnion_of_subset_left B (hclT_sub cl h2).2.1 hv
            exact Or.inr ⟨⟨huT, hvT, hFuv⟩, cl, h2, hu, hv⟩
      · intro u v
        rw [hJ_rem_iff, hJS_rem, hJT_rem]
        constructor
        · rintro (⟨h1, cl, hcl, hside⟩ | ⟨h2, cl, hcl, hside⟩)
          · exact ⟨h1.1, cl, List.mem_append_left _ hcl, hside⟩
          · exact ⟨h2.1, cl, List.mem_append_right _ hcl, hside⟩
        · rintro ⟨hJuv, cl, hcl, hside⟩
          rcases List.mem_append.mp hcl with h1 | h2
          · refine Or.inl ⟨⟨hJuv, ?_⟩, cl, h1, hside⟩
            rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact Or.inl ⟨Finset.biUnion_subset_biUnion_of_subset_left B (hclS_sub cl h1).2.1 hu,
                (hclS_sub cl h1).2.2 hv⟩
            · exact Or.inr ⟨(hclS_sub cl h1).2.2 hu,
                Finset.biUnion_subset_biUnion_of_subset_left B (hclS_sub cl h1).2.1 hv⟩
          · refine Or.inr ⟨⟨hJuv, ?_⟩, cl, h2, hside⟩
            rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact Or.inl ⟨Finset.biUnion_subset_biUnion_of_subset_left B (hclT_sub cl h2).2.1 hu,
                (hclT_sub cl h2).2.2 hv⟩
            · exact Or.inr ⟨(hclT_sub cl h2).2.2 hu,
                Finset.biUnion_subset_biUnion_of_subset_left B (hclT_sub cl h2).2.1 hv⟩
      · -- Edge budget: `|E(Fl)| + |E(Ja)| ≤ (|E(F_cut)| + |E(J_cut)|) + (S-1)Δ + (T-1)Δ ≤ (n-1)Δ`.
        have hFl_card : ∀ {inst : Fintype Fl.edgeSet},
            (@SimpleGraph.edgeFinset V Fl inst).card ≤
              F_cut.edgeFinset.card + FlS.edgeFinset.card + FlT.edgeFinset.card := by
          intro inst
          have hsub : @SimpleGraph.edgeFinset V Fl inst ⊆
              F_cut.edgeFinset ∪ FlS.edgeFinset ∪ FlT.edgeFinset := by
            intro e he
            rw [SimpleGraph.mem_edgeFinset] at he
            simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
            induction e using Sym2.ind with | _ u v => exact he
          exact (Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have hJa_card : ∀ {inst : Fintype Ja.edgeSet},
            (@SimpleGraph.edgeFinset V Ja inst).card ≤
              J_cut.edgeFinset.card + JaS.edgeFinset.card + JaT.edgeFinset.card := by
          intro inst
          have hsub : @SimpleGraph.edgeFinset V Ja inst ⊆
              J_cut.edgeFinset ∪ JaS.edgeFinset ∪ JaT.edgeFinset := by
            intro e he
            rw [SimpleGraph.mem_edgeFinset] at he
            simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
            induction e using Sym2.ind with | _ u v => exact he
          exact (Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have hST_sum : S.card + T.card = n := by
          rw [← Finset.card_union_of_disjoint hST_disj, hST_union, hI_card]
        have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr hSne
        have hTpos : 1 ≤ T.card := Finset.one_le_card.mpr hTne
        have hmul : (S.card - 1) * Δ_cut + (T.card - 1) * Δ_cut + Δ_cut = (n - 1) * Δ_cut := by
          have : (S.card - 1) + (T.card - 1) + 1 = n - 1 := by omega
          calc (S.card - 1) * Δ_cut + (T.card - 1) * Δ_cut + Δ_cut
              = ((S.card - 1) + (T.card - 1) + 1) * Δ_cut := by ring
            _ = (n - 1) * Δ_cut := by rw [this]
        refine le_trans (Nat.add_le_add hFl_card hJa_card) ?_
        have hFcut_le : F_cut.edgeFinset.card + J_cut.edgeFinset.card ≤ Δ_cut := by
          have h : F_cut.edgeFinset.card + J_cut.edgeFinset.card < Δ_cut := by
            convert hcut_count.symm ▸ hlt using 2
          omega
        have hS_le : FlS.edgeFinset.card + JaS.edgeFinset.card ≤ (S.card - 1) * Δ_cut := by
          convert hbudS using 2
        have hT_le : FlT.edgeFinset.card + JaT.edgeFinset.card ≤ (T.card - 1) * Δ_cut := by
          convert hbudT using 2
        omega
      · -- Cluster virtual cut lower bound: `(F \ Fl) ⊔ (J \ Ja)` dominates `(F_S \ FlS) ⊔ (J_S \ JaS)` and `T`!
        intro cl hcl S' hS'cl hS'ne hS'neq
        rcases List.mem_append.mp hcl with h1 | h2
        · have hle : (F_S \ FlS) ⊔ (J_S \ JaS) ≤ (F \ Fl) ⊔ (J \ Ja) := by
            intro u v huv
            rcases huv with hF' | hJ'
            · exact Or.inl ((hF_rem_iff u v).mpr (Or.inl hF'))
            · exact Or.inr ((hJ_rem_iff u v).mpr (Or.inl hJ'))
          exact le_trans (hcutS cl h1 S' hS'cl hS'ne hS'neq) (virtCut_mono_graph hle _ _ _)
        · have hle : (F_T \ FlT) ⊔ (J_T \ JaT) ≤ (F \ Fl) ⊔ (J \ Ja) := by
            intro u v huv
            rcases huv with hF' | hJ'
            · exact Or.inl ((hF_rem_iff u v).mpr (Or.inr hF'))
            · exact Or.inr ((hJ_rem_iff u v).mpr (Or.inr hJ'))
          exact le_trans (hcutT cl h2 S' hS'cl hS'ne hS'neq) (virtCut_mono_graph hle _ _ _)

open Classical in
/-- **Top-Down Cut Decomposition**:
Given `k ≥ 1` pairwise disjoint blocks `B : Fin k → Finset V`, external vertices `W` disjoint from
`V_core = ⋃ i, B i`, a graph `F` on `V_core`, and a bipartite graph `J` between `V_core` and `W`,
partitions `(Fin k, W)` into clusters `(I_a, W_a)` and splits `F = F_light ⊔ F_rem`,
`J = J_away ⊔ J_rem` such that:
- `F_light.edgeFinset.card + J_away.edgeFinset.card ≤ (k - 1) * Δ_cut`,
- Every edge of `F_rem` stays within a single cluster `I_a.biUnion B`,
- Every edge of `J_rem` connects `I_a.biUnion B` to `W_a` for the same cluster,
- For every cluster `(I_a, W_a)` and every nontrivial bipartition `S ⊂ I_a`,
  `Δ_cut ≤ virtCut (F_rem ⊔ J_rem) (I_a.biUnion B) W_a (S.biUnion B)`. -/
theorem top_down_cut_decomp {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 0 < k)
    {B : Fin k → Finset V} (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    {W : Finset V} (hBW : Disjoint (Finset.univ.biUnion B) W)
    {F J : SimpleGraph V}
    (hF_supp : ∀ u v, F.Adj u v → u ∈ Finset.univ.biUnion B ∧ v ∈ Finset.univ.biUnion B)
    (hJ_supp : ∀ u v, J.Adj u v →
      (u ∈ Finset.univ.biUnion B ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ Finset.univ.biUnion B))
    (Δ_cut : ℕ) :
    ∃ (clusters : List (Finset (Fin k) × Finset V))
      (F_light J_away : SimpleGraph V),
      (∀ cl ∈ clusters, cl.1.Nonempty ∧ cl.2 ⊆ W) ∧
      clusters.Pairwise (fun c₁ c₂ => Disjoint c₁.1 c₂.1 ∧ Disjoint c₁.2 c₂.2) ∧
      (∀ i : Fin k, ∃ cl ∈ clusters, i ∈ cl.1) ∧
      (∀ w ∈ W, ∃ cl ∈ clusters, w ∈ cl.2) ∧
      F_light ≤ F ∧ J_away ≤ J ∧
      (∀ u v, (F \ F_light).Adj u v ↔
        F.Adj u v ∧ ∃ cl ∈ clusters, u ∈ cl.1.biUnion B ∧ v ∈ cl.1.biUnion B) ∧
      (∀ u v, (J \ J_away).Adj u v ↔
        J.Adj u v ∧ ∃ cl ∈ clusters,
          (u ∈ cl.1.biUnion B ∧ v ∈ cl.2) ∨ (u ∈ cl.2 ∧ v ∈ cl.1.biUnion B)) ∧
      F_light.edgeFinset.card + J_away.edgeFinset.card ≤ (k - 1) * Δ_cut ∧
      (∀ cl ∈ clusters, ∀ S : Finset (Fin k), S ⊆ cl.1 → S.Nonempty → S ≠ cl.1 →
        Δ_cut ≤ virtCut ((F \ F_light) ⊔ (J \ J_away)) (cl.1.biUnion B) cl.2 (S.biUnion B)) := by
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨clusters, Fl, Ja, hsub, hpw, hI, hW, hFl, hJa, hFr, hJr, hbud, hcut⟩ :=
    top_down_cut_decomp_aux hB_disj Δ_cut k Finset.univ W F J (by simp) huniv_ne hBW hF_supp hJ_supp
  exact ⟨clusters, Fl, Ja, fun cl hcl => ⟨(hsub cl hcl).1, (hsub cl hcl).2.2⟩,
    hpw, fun i => hI i (Finset.mem_univ i), hW, hFl, hJa, hFr, hJr, hbud, hcut⟩

end TopDownCutDecomposition

section Asymptotics

/-- `log2(m + 2)^a / m^b → 0` as `m → ∞` for any `a : ℝ` and `b > 0`. -/
lemma tendsto_log2_rpow_div_rpow (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun m : ℕ => (log2 ((m : ℝ) + 2)) ^ a / (m : ℝ) ^ b) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ a / x ^ b) atTop (nhds 0) := by
    have hlo := isLittleO_log_rpow_rpow_atTop a hb
    exact hlo.tendsto_div_nhds_zero
  have hshift : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun m : ℕ => (Real.log ((m : ℝ) + 2)) ^ a / ((m : ℝ) + 2) ^ b) atTop (nhds 0) :=
    h1.comp hshift
  -- Compare `((m + 2) / m)^b → 1` and `(1 / log 2)^a`.
  have hratio : Tendsto (fun m : ℕ => (((m : ℝ) + 2) / (m : ℝ)) ^ b) atTop (nhds 1) := by
    have hbase : Tendsto (fun m : ℕ => ((m : ℝ) + 2) / (m : ℝ)) atTop (nhds 1) := by
      have hdiv : Tendsto (fun m : ℕ => (2 : ℝ) / (m : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hadd := hdiv.const_add (1 : ℝ)
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      field_simp
    have hcont : ContinuousAt (fun t : ℝ => t ^ b) 1 :=
      Real.continuousAt_rpow_const 1 b (Or.inl one_ne_zero)
    simpa [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hbase
  have hconst : Tendsto (fun m : ℕ =>
      (Real.log 2) ^ (-a) * (((Real.log ((m : ℝ) + 2)) ^ a / ((m : ℝ) + 2) ^ b) *
        (((m : ℝ) + 2) / (m : ℝ)) ^ b)) atTop (nhds 0) := by
    have := (h2.mul hratio).const_mul ((Real.log 2) ^ (-a))
    simpa using this
  refine hconst.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogm_pos : 0 < Real.log ((m : ℝ) + 2) := Real.log_pos (by linarith)
  unfold log2
  rw [Real.div_rpow (le_of_lt hlogm_pos) (le_of_lt hlog2_pos),
      Real.div_rpow (by linarith) (le_of_lt hm_pos),
      Real.rpow_neg (le_of_lt hlog2_pos)]
  have hne : ((m : ℝ) + 2) ^ b ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by linarith) _)
  field_simp

/-- Eventually `C * log2(m + 2)^a < m^b` for any `C, a : ℝ` and `b > 0`. -/
lemma eventually_const_mul_log2_rpow_lt_rpow (C a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, C * (log2 ((m : ℝ) + 2)) ^ a < (m : ℝ) ^ b := by
  have ht := (tendsto_log2_rpow_div_rpow a hb).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop (0 : ℕ)] with m hm hpos
  have hmb : 0 < (m : ℝ) ^ b := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpos) b
  have : C * (log2 ((m : ℝ) + 2)) ^ a / (m : ℝ) ^ b < 1 := by simpa [mul_div_assoc] using hm
  rwa [div_lt_one hmb] at this

/-- Eventually `C * m^p * log2(m + 2)^a < c * m^q / log2(m + 2)^d` whenever `p < q` and `c > 0`. -/
lemma eventually_rpow_log2_lt {C c : ℝ} (hc : 0 < c) {p q : ℝ} (hpq : p < q) (a d : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      C * (m : ℝ) ^ p * (log2 ((m : ℝ) + 2)) ^ a < c * (m : ℝ) ^ q / (log2 ((m : ℝ) + 2)) ^ d := by
  filter_upwards [eventually_const_mul_log2_rpow_lt_rpow (C / c) (a + d) (sub_pos.mpr hpq),
      eventually_gt_atTop (0 : ℕ)] with m hm hmpos
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmpos
  have hlog : 0 < log2 ((m : ℝ) + 2) := log2_pos (by linarith)
  have hmp : 0 < (m : ℝ) ^ p := Real.rpow_pos_of_pos hmR p
  have hld : 0 < (log2 ((m : ℝ) + 2)) ^ d := Real.rpow_pos_of_pos hlog d
  rw [lt_div_iff₀ hld]
  have h1 : C * (log2 ((m : ℝ) + 2)) ^ (a + d) < c * (m : ℝ) ^ (q - p) := by
    have := mul_lt_mul_of_pos_left hm hc
    rwa [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hc)] at this
  have h2 := mul_lt_mul_of_pos_right h1 hmp
  rw [Real.rpow_add hlog] at h2
  have h3 : (m : ℝ) ^ (q - p) * (m : ℝ) ^ p = (m : ℝ) ^ q := by
    rw [← Real.rpow_add hmR, sub_add_cancel]
  nlinarith

/-- Eventually `exp(C * log2(m + 2)^a - c * m^b / log2(m + 2)^d) < ε` whenever `b > 0`, `c > 0`, `ε > 0`. -/
lemma eventually_exp_sub_lt {C c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (a d : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop,
      Real.exp (C * (log2 ((m : ℝ) + 2)) ^ a - c * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d) < ε := by
  have h1 := eventually_const_mul_log2_rpow_lt_rpow (2 * max 0 C / c) (a + d) hb
  have h2 := eventually_const_mul_log2_rpow_lt_rpow (2 * max 0 (-Real.log ε + 1) / c) d hb
  filter_upwards [h1, h2, eventually_gt_atTop (0 : ℕ)] with m hm1 hm2 hmpos
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmpos
  have hlog : 0 < log2 ((m : ℝ) + 2) := log2_pos (by linarith)
  have hld : 0 < (log2 ((m : ℝ) + 2)) ^ d := Real.rpow_pos_of_pos hlog d
  have hpart1 : C * (log2 ((m : ℝ) + 2)) ^ a ≤ (c / 2) * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d := by
    rw [le_div_iff₀ hld]
    have hC : C * (log2 ((m : ℝ) + 2)) ^ (a + d) ≤ max 0 C * (log2 ((m : ℝ) + 2)) ^ (a + d) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.rpow_pos_of_pos hlog _))
    have hm1' : 2 * max 0 C * (log2 ((m : ℝ) + 2)) ^ (a + d) < c * (m : ℝ) ^ b := by
      have := mul_lt_mul_of_pos_left hm1 hc
      rwa [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hc)] at this
    rw [Real.rpow_add hlog] at hC hm1'
    linarith
  have hpart2 : -Real.log ε + 1 ≤ (c / 2) * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d := by
    rw [le_div_iff₀ hld]
    have hE : (-Real.log ε + 1) * (log2 ((m : ℝ) + 2)) ^ d ≤
        max 0 (-Real.log ε + 1) * (log2 ((m : ℝ) + 2)) ^ d :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt hld)
    have hm2' : 2 * max 0 (-Real.log ε + 1) * (log2 ((m : ℝ) + 2)) ^ d < c * (m : ℝ) ^ b := by
      have := mul_lt_mul_of_pos_left hm2 hc
      rwa [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hc)] at this
    linarith
  have hexp_lt : C * (log2 ((m : ℝ) + 2)) ^ a - c * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d < Real.log ε := by
    have hhalf : c * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d =
        (c / 2) * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d +
        (c / 2) * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d := by ring
    linarith
  calc Real.exp (C * (log2 ((m : ℝ) + 2)) ^ a - c * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d)
      < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr hexp_lt
    _ = ε := Real.exp_log hε

/-- Eventually `(m : ℝ)^p * Real.exp (C * log2(m + 2)^a - c * m^b / log2(m + 2)^d) < ε`
whenever `b > 0`, `c > 0`, `ε > 0`. -/
lemma eventually_rpow_mul_exp_sub_lt {C c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (p a d : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ p *
        Real.exp (C * (log2 ((m : ℝ) + 2)) ^ a - c * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d) < ε := by
  have hlogm : ∀ᶠ m : ℕ in atTop,
      |p| * Real.log (m : ℝ) ≤ (c / 2) * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d := by
    have h := eventually_const_mul_log2_rpow_lt_rpow (2 * |p| * Real.log 2 / c) (1 + d) hb
    filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with m hm hm1
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log 2 * log2 ((m : ℝ) + 2) := by
      unfold log2
      rw [mul_div_cancel₀ _ (ne_of_gt hlog2p)]
      exact Real.log_le_log hmR (by linarith)
    have hlog : 0 < log2 ((m : ℝ) + 2) := log2_pos (by linarith)
    have hld : 0 < (log2 ((m : ℝ) + 2)) ^ d := Real.rpow_pos_of_pos hlog d
    rw [le_div_iff₀ hld]
    have hm' : 2 * |p| * Real.log 2 * (log2 ((m : ℝ) + 2)) ^ (1 + d) < c * (m : ℝ) ^ b := by
      have := mul_lt_mul_of_pos_left hm hc
      rwa [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hc)] at this
    rw [Real.rpow_add hlog, Real.rpow_one] at hm'
    have hmul : |p| * Real.log (m : ℝ) * (log2 ((m : ℝ) + 2)) ^ d ≤
        |p| * (Real.log 2 * log2 ((m : ℝ) + 2)) * (log2 ((m : ℝ) + 2)) ^ d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogm_le (abs_nonneg p)) (le_of_lt hld)
    linarith
  have hexp := eventually_exp_sub_lt (C := C) (c := c / 2) (ε := ε) (by linarith) hε a d hb
  filter_upwards [hlogm, hexp, eventually_ge_atTop (1 : ℕ)] with m hlm he hm1
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (m : ℝ) ^ p = Real.exp (p * Real.log (m : ℝ)) := by
    rw [Real.rpow_def_of_pos hmR, mul_comm]
  rw [hpow, ← Real.exp_add]
  have hp_le : p * Real.log (m : ℝ) ≤ |p| * Real.log (m : ℝ) := by
    have hnn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    exact mul_le_mul_of_nonneg_right (le_abs_self p) hnn
  have hle_arg : p * Real.log (m : ℝ) +
      (C * (log2 ((m : ℝ) + 2)) ^ a - c * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d) ≤
      C * (log2 ((m : ℝ) + 2)) ^ a - (c / 2) * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d := by
    have hhalf : c * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d =
        (c / 2) * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d +
        (c / 2) * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d := by ring
    linarith
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr hle_arg) he

end Asymptotics

end Erdos184
