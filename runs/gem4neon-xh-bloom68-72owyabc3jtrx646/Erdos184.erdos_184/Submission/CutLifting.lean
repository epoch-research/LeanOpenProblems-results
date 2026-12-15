import Submission.Basic
import Submission.PathDecomp
import Submission.CutDense
import Submission.ProbTools

/-!
# Cut-Lifting, Rainbow Cut-Lifting, and Balanced 2-Split Absorption

Provides core graph-theoretic and probabilistic lifting/absorption machinery for Erdős Problem 184:
- `cutDense_after_sparse_deletion`: cut-density persistence after sparse degree/edge deletion
- `short_path_between_any_two`: short internally-avoiding paths between any two vertices of `Z`
- `exists_balanced_cutDense_split`: balanced cut-dense 2-split via `prob_cut_density_inheritance`
- `two_split_high_degree_absorption_of_split` and `two_split_high_degree_absorption`:
  2-split bipartite high-degree absorption into cycles and single edges
- `greedy_link_coloring` and `random_link_chunking`: conflict coloring and Hoeffding chunking
- `exists_parity_fixing_forest` and `exists_euler_trail_decomp`: multigraph parity-fixing and
  minimal Eulerian closed-trail decompositions
- `lift_one_chunk`, `lift_links`, `cut_lifting_cross_block`, and `rainbow_cut_lifting_bipartite`:
  lifting sparse cross-block and rainbow bipartite subgraphs into cycles inside cut-dense blocks
-/

open SimpleGraph Finset

namespace Erdos184

/- ## Section 1: Sparse Deletion Persistence and Short Paths Between Any Two Vertices -/

section SparseDeletionAndShortPaths

lemma edgeSet_fromEdgeSet_of_nodiag {V : Type*} {E : Set (Sym2 V)}
    (hnd : ∀ e ∈ E, ¬ e.IsDiag) :
    (SimpleGraph.fromEdgeSet E).edgeSet = E := by
  ext e
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
  exact ⟨fun h => h.1, fun h => ⟨h, hnd e h⟩⟩

lemma disjoint_iff_forall_not_adj {V : Type*} {G₁ G₂ : SimpleGraph V} :
    Disjoint G₁ G₂ ↔ ∀ u v, G₁.Adj u v → ¬ G₂.Adj u v := by
  rw [disjoint_iff]
  constructor
  · intro h u v h1 h2
    have : (G₁ ⊓ G₂).Adj u v := ⟨h1, h2⟩
    rw [h] at this
    exact this
  · intro h
    ext u v
    simp only [inf_adj, bot_adj, iff_false, not_and]
    exact h u v

lemma degree_sup_of_disjoint {V : Type*} {G₁ G₂ : SimpleGraph V} (v : V)
    {i : Fintype ((G₁ ⊔ G₂).neighborSet v)} [Fintype (G₁.neighborSet v)] [Fintype (G₂.neighborSet v)]
    (h : Disjoint G₁ G₂) :
    (@SimpleGraph.degree V (G₁ ⊔ G₂) v i) = G₁.degree v + G₂.degree v := by
  classical
  simp only [SimpleGraph.degree]
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext w
    simp only [Finset.mem_union, mem_neighborFinset, sup_adj]
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [mem_neighborFinset] at hw1 hw2
    exact disjoint_iff_forall_not_adj.mp h v w hw1 hw2

lemma edgeFinset_card_sup_of_disjoint {V : Type*} {G₁ G₂ : SimpleGraph V}
    {i : Fintype (G₁ ⊔ G₂).edgeSet} [Fintype G₁.edgeSet] [Fintype G₂.edgeSet]
    (h : Disjoint G₁ G₂) :
    (@SimpleGraph.edgeFinset V (G₁ ⊔ G₂) i).card = G₁.edgeFinset.card + G₂.edgeFinset.card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_union, mem_edgeFinset, edgeSet_sup, Set.mem_union]
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rw [mem_edgeFinset] at he1 he2
    induction e using Sym2.ind with
    | _ x y => exact disjoint_iff_forall_not_adj.mp h x y he1 he2

open Classical in
/-- Equality of vertex degrees across equal graphs regardless of `Fintype` instances. -/
private lemma degree_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ = G₂) (v : V)
    {i₁ : Fintype (G₁.neighborSet v)} [i₂ : Fintype (G₂.neighborSet v)] :
    @SimpleGraph.degree V G₁ v i₁ = @SimpleGraph.degree V G₂ v i₂ := by
  subst h; congr 1; exact Subsingleton.elim _ _

open Classical in
/-- Equality of edge counts across equal graphs regardless of `Fintype` instances. -/
private lemma edgeFinset_card_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ = G₂) {i₁ : Fintype G₁.edgeSet} [i₂ : Fintype G₂.edgeSet] :
    (@SimpleGraph.edgeFinset V G₁ i₁).card = (@SimpleGraph.edgeFinset V G₂ i₂).card := by
  subst h; congr 1; ext e; simp [mem_edgeFinset]

open Classical in
/-- Degree splitting along `H' ≤ H` restricted to a vertex subset `B`. -/
lemma neighborFinset_inter_sdiff_add {V : Type*} [Fintype V] [DecidableEq V]
    {H H' : SimpleGraph V} (hH' : H' ≤ H) (v : V) (B : Finset V) :
    (H'.neighborFinset v ∩ B).card + ((H \ H').neighborFinset v ∩ B).card =
      (H.neighborFinset v ∩ B).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset, sdiff_adj]
    constructor
    · rintro (⟨h1, hB⟩ | ⟨⟨h1, _⟩, hB⟩)
      · exact ⟨hH' h1, hB⟩
      · exact ⟨h1, hB⟩
    · rintro ⟨h1, hB⟩
      by_cases h2 : H'.Adj v w
      · exact Or.inl ⟨h2, hB⟩
      · exact Or.inr ⟨⟨h1, h2⟩, hB⟩
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_inter, mem_neighborFinset, sdiff_adj] at hw1 hw2
    exact hw2.1.2 hw1.1

/-- Cut-edge splitting along `H' ≤ H`. -/
lemma cutEdges_sdiff_add {V : Type*} [Fintype V] [DecidableEq V]
    {H H' : SimpleGraph V} (hH' : H' ≤ H) (A C : Finset V) :
    cutEdges H' A C + cutEdges (H \ H') A C = cutEdges H A C := by
  classical
  rw [cutEdges_eq_sum, cutEdges_eq_sum, cutEdges_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  convert neighborFinset_inter_sdiff_add hH' v C

open Classical in
/-- Disjoint cut edges inside `B` are bounded by the edge count of `inducedSubgraph G B`. -/
lemma cutEdges_le_induced_edgeFinset_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A C B : Finset V}
    (hA : A ⊆ B) (hC : C ⊆ B) (hdisj : Disjoint A C) :
    cutEdges G A C ≤ (inducedSubgraph G (B : Set V)).edgeFinset.card := by
  rw [cutEdges_eq_bipSubgraph_edgeFinset_card G hdisj]
  refine Finset.card_le_card ?_
  intro e he
  rw [mem_edgeFinset] at he ⊢
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet] at he ⊢
    rcases he with ⟨hadj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact ⟨hA (Finset.mem_coe.mp hu), hC (Finset.mem_coe.mp hv), hadj⟩
    · exact ⟨hC (Finset.mem_coe.mp hu), hA (Finset.mem_coe.mp hv), hadj⟩

open Classical in
/-- Cut-density and minimum degree persist after sparse degree and edge deletion inside `B`. -/
theorem cutDense_after_sparse_deletion {V : Type*} [Fintype V] [DecidableEq V]
    {H H' : SimpleGraph V} {B : Finset V} {d γ δ_deg d_new : ℝ}
    (hH' : H' ≤ H)
    (_hd : 0 < d) (hγ : 0 < γ)
    (hcd : IsCutDense H B d)
    (hdeg : ∀ v ∈ B, γ * (B.card : ℝ) ≤ ((H.neighborFinset v ∩ B).card : ℝ))
    (_hδ0 : 0 ≤ δ_deg) (hδ : δ_deg ≤ γ / 4)
    (_hd_new_pos : 0 < d_new) (hd_new_le_d : d_new ≤ d) (hd_new_le_γ : d_new ≤ γ / 2)
    (hdel_deg : ∀ v ∈ B, (((H \ H').neighborFinset v ∩ B).card : ℝ) ≤ δ_deg * (B.card : ℝ))
    (hdel_edges : ((inducedSubgraph (H \ H') (B : Set V)).edgeFinset.card : ℝ) ≤
      (d - d_new) * (γ / 4) ^ 2 * (B.card : ℝ) ^ 2) :
    IsCutDense H' B d_new ∧
      ∀ v ∈ B, (γ - δ_deg) * (B.card : ℝ) ≤ ((H'.neighborFinset v ∩ B).card : ℝ) := by
  have hdeg' : ∀ v ∈ B, (γ - δ_deg) * (B.card : ℝ) ≤ ((H'.neighborFinset v ∩ B).card : ℝ) := by
    intro v hv
    have hsplit : ((H'.neighborFinset v ∩ B).card : ℝ) +
        (((H \ H').neighborFinset v ∩ B).card : ℝ) = ((H.neighborFinset v ∩ B).card : ℝ) := by
      exact_mod_cast neighborFinset_inter_sdiff_add hH' v B
    linarith [hdeg v hv, hdel_deg v hv]
  refine ⟨?_, hdeg'⟩
  have hsmall : ∀ X Y : Finset V, X ⊆ B → Y ⊆ B → Disjoint X Y → X ∪ Y = B →
      (X.card : ℝ) ≤ γ / 4 * (B.card : ℝ) →
      d_new * (X.card : ℝ) * (Y.card : ℝ) ≤ (cutEdges H' X Y : ℝ) := by
    intro X Y hX hY hdisj hunion hX_small
    have hsum : ∑ _v ∈ X, (d_new * (Y.card : ℝ)) ≤
        ∑ v ∈ X, ((H'.neighborFinset v ∩ Y).card : ℝ) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hvB : v ∈ B := hX hv
      have hsplit : ((H'.neighborFinset v ∩ B).card : ℝ) =
          ((H'.neighborFinset v ∩ X).card : ℝ) + ((H'.neighborFinset v ∩ Y).card : ℝ) := by
        have := neighborFinset_inter_union H' v hdisj
        rw [hunion] at this
        exact_mod_cast this
      have hXle : ((H'.neighborFinset v ∩ X).card : ℝ) ≤ (X.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
      have hYle : (Y.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hY)
      have hBnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
      have hYnn : (0 : ℝ) ≤ (Y.card : ℝ) := Nat.cast_nonneg _
      have h1 : (γ / 2) * (B.card : ℝ) ≤ ((H'.neighborFinset v ∩ Y).card : ℝ) := by
        nlinarith [hdeg' v hvB]
      have h2 : d_new * (Y.card : ℝ) ≤ (γ / 2) * (B.card : ℝ) := by
        calc d_new * (Y.card : ℝ) ≤ (γ / 2) * (Y.card : ℝ) := by gcongr
          _ ≤ (γ / 2) * (B.card : ℝ) := by gcongr
      linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcut_eq : (cutEdges H' X Y : ℝ) = ∑ v ∈ X, ((H'.neighborFinset v ∩ Y).card : ℝ) := by
      rw [cutEdges_eq_sum]
      push_cast
      rfl
    linarith
  intro A hA
  set C := B \ A
  have hC : C ⊆ B := Finset.sdiff_subset
  have hdisj : Disjoint A C := Finset.disjoint_sdiff
  have hunion : A ∪ C = B := Finset.union_sdiff_of_subset hA
  by_cases hAs : (A.card : ℝ) ≤ γ / 4 * (B.card : ℝ)
  · exact hsmall A C hA hC hdisj hunion hAs
  · by_cases hCs : (C.card : ℝ) ≤ γ / 4 * (B.card : ℝ)
    · have h1 := hsmall C A hC hA hdisj.symm (by rw [Finset.union_comm]; exact hunion) hCs
      rw [cutEdges_comm H' C A] at h1
      linarith
    · push Not at hAs hCs
      have hprod : (γ / 4) ^ 2 * (B.card : ℝ) ^ 2 ≤ (A.card : ℝ) * (C.card : ℝ) := by
        have hpos : (0 : ℝ) ≤ γ / 4 * (B.card : ℝ) := by positivity
        nlinarith
      have hcut_split : (cutEdges H' A C : ℝ) + (cutEdges (H \ H') A C : ℝ) =
          (cutEdges H A C : ℝ) := by
        exact_mod_cast cutEdges_sdiff_add hH' A C
      have hcut_del : (cutEdges (H \ H') A C : ℝ) ≤
          ((inducedSubgraph (H \ H') (B : Set V)).edgeFinset.card : ℝ) :=
        Nat.cast_le.mpr (cutEdges_le_induced_edgeFinset_card (H \ H') hA hC hdisj)
      have hcut_H : d * (A.card : ℝ) * (C.card : ℝ) ≤ (cutEdges H A C : ℝ) := hcd A hA
      have hdiff_nn : 0 ≤ d - d_new := sub_nonneg.mpr hd_new_le_d
      have hdel_le : (cutEdges (H \ H') A C : ℝ) ≤ (d - d_new) * ((A.card : ℝ) * (C.card : ℝ)) := by
        calc (cutEdges (H \ H') A C : ℝ)
            ≤ ((inducedSubgraph (H \ H') (B : Set V)).edgeFinset.card : ℝ) := hcut_del
          _ ≤ (d - d_new) * (γ / 4) ^ 2 * (B.card : ℝ) ^ 2 := hdel_edges
          _ = (d - d_new) * ((γ / 4) ^ 2 * (B.card : ℝ) ^ 2) := by ring
          _ ≤ (d - d_new) * ((A.card : ℝ) * (C.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hprod hdiff_nn
      linarith

open Classical in
/-- Short path between any two distinct vertices `a, b ∈ Z ⊆ B`, with all internal vertices in
`B \ Z`, of length at most `6 / γ + 3` and at least `3`. -/
theorem short_path_between_any_two {V : Type*} [Fintype V] [DecidableEq V]
    {H H' : SimpleGraph V} {B Z : Finset V} {d γ : ℝ} {a b : V}
    (hH' : H' ≤ H)
    (hd : 0 < d) (hγ : 0 < γ)
    (hcd : IsCutDense H B d)
    (hdeg : ∀ v ∈ B, γ * (B.card : ℝ) ≤ ((H.neighborFinset v ∩ B).card : ℝ))
    (hZ : Z ⊆ B) (ha : a ∈ Z) (hb : b ∈ Z) (hab : a ≠ b)
    (hZ_card : (Z.card : ℝ) < d * γ / 32 * (B.card : ℝ))
    (hE_del : ((inducedSubgraph (H \ H') (B : Set V)).edgeFinset.card : ℝ) <
      d * γ ^ 2 / 64 * (B.card : ℝ) ^ 2)
    (hdeg_del : ∀ w ∈ B \ Z, (((H \ H').neighborFinset w ∩ B).card : ℝ) ≤
      γ / 4 * (B.card : ℝ))
    (hdeg_a : (((H \ H').neighborFinset a ∩ B).card : ℝ) ≤ γ / 2 * (B.card : ℝ))
    (hdeg_b : (((H \ H').neighborFinset b ∩ B).card : ℝ) ≤ γ / 2 * (B.card : ℝ))
    (hZ_small : (Z.card : ℝ) + 1 < γ / 2 * (B.card : ℝ)) :
    ∃ p : List V, p.Nodup ∧ p.IsChain H'.Adj ∧ 3 ≤ p.length ∧
      p.head? = some a ∧ p.getLast? = some b ∧
      (p.length : ℝ) ≤ 6 / γ + 3 ∧
      ∀ x ∈ p, x ≠ a → x ≠ b → x ∈ B \ Z := by
  have haB : a ∈ B := hZ ha
  have hbB : b ∈ B := hZ hb
  -- Available neighbors for a in (H'.neighborFinset a ∩ B) \ Z
  have hdeg_a' : γ / 2 * (B.card : ℝ) ≤ ((H'.neighborFinset a ∩ B).card : ℝ) := by
    have hsplit : ((H'.neighborFinset a ∩ B).card : ℝ) +
        (((H \ H').neighborFinset a ∩ B).card : ℝ) = ((H.neighborFinset a ∩ B).card : ℝ) := by
      exact_mod_cast neighborFinset_inter_sdiff_add hH' a B
    linarith [hdeg a haB]
  have ha'_ne : ((H'.neighborFinset a ∩ B) \ Z).Nonempty := by
    refine Finset.card_pos.mp ?_
    have hsub : H'.neighborFinset a ∩ B ⊆ ((H'.neighborFinset a ∩ B) \ Z) ∪ Z := by
      intro x hx
      by_cases hxZ : x ∈ Z
      · exact Finset.mem_union_right _ hxZ
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxZ⟩)
    have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcardR : ((H'.neighborFinset a ∩ B).card : ℝ) ≤
        (((H'.neighborFinset a ∩ B) \ Z).card : ℝ) + (Z.card : ℝ) := by
      exact_mod_cast hcard
    have hposR : (0 : ℝ) < (((H'.neighborFinset a ∩ B) \ Z).card : ℝ) := by linarith
    exact_mod_cast hposR
  obtain ⟨a', ha'⟩ := ha'_ne
  have ha'_adj : H'.Adj a a' :=
    (mem_neighborFinset H' a a').mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha').1).1
  have ha'_BZ : a' ∈ B \ Z :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp ha').1).2,
      (Finset.mem_sdiff.mp ha').2⟩
  -- Available neighbors for b in (H'.neighborFinset b ∩ B) \ insert a' Z
  have hdeg_b' : γ / 2 * (B.card : ℝ) ≤ ((H'.neighborFinset b ∩ B).card : ℝ) := by
    have hsplit : ((H'.neighborFinset b ∩ B).card : ℝ) +
        (((H \ H').neighborFinset b ∩ B).card : ℝ) = ((H.neighborFinset b ∩ B).card : ℝ) := by
      exact_mod_cast neighborFinset_inter_sdiff_add hH' b B
    linarith [hdeg b hbB]
  have hb'_ne : ((H'.neighborFinset b ∩ B) \ insert a' Z).Nonempty := by
    refine Finset.card_pos.mp ?_
    have hsub : H'.neighborFinset b ∩ B ⊆
        ((H'.neighborFinset b ∩ B) \ insert a' Z) ∪ insert a' Z := by
      intro x hx
      by_cases hxZ : x ∈ insert a' Z
      · exact Finset.mem_union_right _ hxZ
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxZ⟩)
    have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hins : (insert a' Z).card ≤ Z.card + 1 := Finset.card_insert_le a' Z
    have hcardR : ((H'.neighborFinset b ∩ B).card : ℝ) ≤
        (((H'.neighborFinset b ∩ B) \ insert a' Z).card : ℝ) + ((Z.card : ℝ) + 1) := by
      have : (H'.neighborFinset b ∩ B).card ≤
          ((H'.neighborFinset b ∩ B) \ insert a' Z).card + (Z.card + 1) := by omega
      exact_mod_cast this
    have hposR : (0 : ℝ) < (((H'.neighborFinset b ∩ B) \ insert a' Z).card : ℝ) := by linarith
    exact_mod_cast hposR
  obtain ⟨b', hb'⟩ := hb'_ne
  have hb'_adj : H'.Adj b b' :=
    (mem_neighborFinset H' b b').mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb').1).1
  have hb'_not_ins : b' ∉ insert a' Z := (Finset.mem_sdiff.mp hb').2
  have hb'_BZ : b' ∈ B \ Z :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hb').1).2,
      fun h => hb'_not_ins (Finset.mem_insert_of_mem h)⟩
  -- Apply short_diameter_after_deletion between a' and b'
  obtain ⟨q, hq_nd, hq_ch, hq_BZ, hq_head, hq_last, hq_len⟩ :=
    short_diameter_after_deletion hH' hd hγ hcd hdeg hZ hZ_card hE_del hdeg_del a' ha'_BZ b' hb'_BZ
  have hq_ne : q ≠ [] := by
    intro h; rw [h] at hq_head; simp at hq_head
  have hq_len_pos : 1 ≤ q.length := List.length_pos_of_ne_nil hq_ne
  have ha_not_q : a ∉ q := fun h => (Finset.mem_sdiff.mp (hq_BZ a h)).2 ha
  have hb_not_q : b ∉ q := fun h => (Finset.mem_sdiff.mp (hq_BZ b h)).2 hb
  refine ⟨a :: (q ++ [b]), ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨ha_not_q, hab⟩
    · rw [List.nodup_append]
      refine ⟨hq_nd, List.nodup_singleton b, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton.mp hy] at hxy
      exact hb_not_q (hxy ▸ hx)
  · have hq_head_eq : q.head hq_ne = a' := by
      have := List.head?_eq_some_head hq_ne
      rw [hq_head] at this
      exact (Option.some.inj this).symm
    have hqb_ch : (q ++ [b]).IsChain H'.Adj := by
      rw [List.isChain_append]
      refine ⟨hq_ch, List.isChain_singleton b, ?_⟩
      intro x hx y hy
      simp only [hq_last, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy
      exact hb'_adj.symm
    have hqb_ne : q ++ [b] ≠ [] := by simp
    have hqb_head : (q ++ [b]).head hqb_ne = a' := by
      rw [List.head_append_of_ne_nil hq_ne, hq_head_eq]
    cases hqb : q ++ [b] with
    | nil => exact False.elim (hqb_ne hqb)
    | cons y ys =>
      rw [List.isChain_cons_cons]
      have hy : y = a' := by
        have := congrArg (fun l => l.head?) hqb
        simp only [List.head?_eq_some_head hqb_ne, hqb_head, List.head?_cons, Option.some.injEq] at this
        exact this.symm
      subst hy
      exact ⟨ha'_adj, hqb ▸ hqb_ch⟩
  · simp only [List.length_cons, List.length_append]
    omega
  · rw [List.getLast?_cons_of_ne_nil (by simp)]
    simp
  · simp only [List.length_cons, List.length_append, List.length_nil, zero_add, Nat.cast_add,
      Nat.cast_one]
    linarith
  · intro x hx hxa hxb
    simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | (hxq | rfl)
    · exact False.elim (hxa rfl)
    · exact hq_BZ x hxq
    · exact False.elim (hxb rfl)

end SparseDeletionAndShortPaths

/- ## Section 2: Balanced Cut-Dense 2-Split and 2-Split High-Degree Absorption -/

section TwoSplitAbsorption

/-- Explicit union-bound expression for failure of a balanced cut-dense 2-split of a `d`-cut-dense
block of size `N` and relative minimum degree `γ`. -/
noncomputable def fail_prob_2split (N : ℕ) (d γ : ℝ) : ℝ :=
  let p : ℝ := 1 / 2
  let ε := p ^ 2 * d ^ 2 / 100
  let k_max : ℕ := Nat.ceil (1 / ε ^ 2)
  let D : ℕ := 2 * k_max + 1
  let τ := ε ^ 2 * d ^ 2 / 400
  let M : ℕ := Nat.ceil (12 * (D : ℝ) / τ)
  2 * ((N : ℝ) * Real.exp (-p * d * ((N : ℝ) - 1) / 32) +
       2 * Real.exp (-p * (N : ℝ) / 48) +
       ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 * Real.exp (-p ^ 2 * τ ^ 2 * (N : ℝ) / (2 * (D : ℝ)))) +
  2 * Real.exp (-(N : ℝ) / 96) +
  2 * (N : ℝ) * Real.exp (-γ * (N : ℝ) / 64)

/-- Flip symmetry for the symmetric `Bernoulli(1/2)` product distribution. -/
private lemma bernProb_half_prob_flip {ι : Type*} [Fintype ι]
    (h0 : ∀ _ : ι, (0 : ℝ) ≤ 1 / 2) (h1 : ∀ _ : ι, (1 / 2 : ℝ) ≤ 1)
    (E : (ι → Bool) → Prop) :
    (bernProb ι (fun _ => 1 / 2) h0 h1).prob (fun ω => E (fun x => !(ω x))) =
      (bernProb ι (fun _ => 1 / 2) h0 h1).prob E := by
  classical
  set P := bernProb ι (fun _ => 1 / 2) h0 h1
  have hwt : ∀ ω : ι → Bool, P.weight (fun x => !(ω x)) = P.weight ω := by
    intro ω
    unfold ProdProb.weight
    refine Finset.prod_congr rfl fun i _ => ?_
    cases ω i <;> norm_num [P, bernProb]
  unfold ProdProb.prob
  refine Finset.sum_bij (fun ω _ => fun x => !(ω x)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hω
  · intro ω₁ _ ω₂ _ h
    funext x
    have hx := congrFun h x
    cases h1 : ω₁ x <;> cases h2 : ω₂ x <;> simp [h1, h2] at hx ⊢
  · intro ω hω
    refine ⟨fun x => !(ω x), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      simpa using hω
    · funext x; simp
  · intro ω _
    exact (hwt ω).symm

open Classical in
/-- Existence of a balanced cut-dense 2-split `B = B₁ ⊔ B₂` preserving cut-density `d / 4` and
both internal and cross degrees `≥ (3 / 8) γ |B|`. -/
theorem exists_balanced_cutDense_split {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {B : Finset V} {d γ : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (_hγ : 0 < γ) (_hγ1 : γ ≤ 1)
    (hcd : IsCutDense H B d)
    (hdeg : ∀ v ∈ B, γ * (B.card : ℝ) ≤ ((H.neighborFinset v ∩ B).card : ℝ))
    (hN10 : 10 ≤ B.card) (hNd : 25 / d ≤ (B.card : ℝ))
    (hfail : fail_prob_2split B.card d γ < 1) :
    ∃ B₁ B₂ : Finset V,
      Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = B ∧
      (3 / 8 : ℝ) * (B.card : ℝ) ≤ (B₁.card : ℝ) ∧ (B₁.card : ℝ) ≤ (5 / 8 : ℝ) * (B.card : ℝ) ∧
      (3 / 8 : ℝ) * (B.card : ℝ) ≤ (B₂.card : ℝ) ∧ (B₂.card : ℝ) ≤ (5 / 8 : ℝ) * (B.card : ℝ) ∧
      IsCutDense H B₁ (d / 4) ∧ IsCutDense H B₂ (d / 4) ∧
      (∀ v ∈ B, (3 / 8 : ℝ) * γ * (B.card : ℝ) ≤ ((H.neighborFinset v ∩ B₁).card : ℝ)) ∧
      (∀ v ∈ B, (3 / 8 : ℝ) * γ * (B.card : ℝ) ≤ ((H.neighborFinset v ∩ B₂).card : ℝ)) := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let P := bernProb B (fun _ => (1 / 2 : ℝ)) (fun _ => le_of_lt hp) (fun _ => hp1)
  let B1 : (B → Bool) → Finset V := fun ω =>
    B.filter (fun v => if h : v ∈ B then ω ⟨v, h⟩ = true else false)
  let B2 : (B → Bool) → Finset V := fun ω =>
    B.filter (fun v => if h : v ∈ B then ω ⟨v, h⟩ = false else false)
  have hB2_eq_flip : ∀ ω, B2 ω = B1 (fun x => !(ω x)) := by
    intro ω; ext v
    simp only [B1, B2, Finset.mem_filter]
    constructor <;> rintro ⟨hv, h⟩ <;> refine ⟨hv, ?_⟩
    · simp only [dif_pos hv] at h ⊢; simp [h]
    · simp only [dif_pos hv] at h ⊢; cases hω : ω ⟨v, hv⟩ <;> simp [hω] at h ⊢
  -- 1. Cut-density failure on B1 and B2
  have hcd1 := prob_cut_density_inheritance H B d (1 / 2) hd hd1 hp hp1 hcd hN10 hNd
  have hcd2 : P.prob (fun ω => ¬ IsCutDense H (B2 ω) (d / 4)) =
      P.prob (fun ω => ¬ IsCutDense H (B1 ω) (d / 4)) := by
    have heq : (fun ω => ¬ IsCutDense H (B2 ω) (d / 4)) =
        (fun ω => ¬ IsCutDense H (B1 (fun x => !(ω x))) (d / 4)) := by
      funext ω; rw [hB2_eq_flip ω]
    rw [heq]
    exact bernProb_half_prob_flip _ _ (fun ω => ¬ IsCutDense H (B1 ω) (d / 4))
  -- 2. Size deviation of B1
  let Xsize : B → Bool → ℝ := fun _ b => if b = true then 1 else 0
  have hXsize_sum : ∀ ω : B → Bool, ∑ i : B, Xsize i (ω i) = ((B1 ω).card : ℝ) := by
    intro ω
    have hbij : (B1 ω).card = (Finset.univ.filter (fun i : B => ω i = true)).card := by
      refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvB, htrue⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [dif_pos hvB] using htrue
      · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨i.1, ?_, by simp⟩
        simp only [B1, Finset.mem_filter]
        exact ⟨i.2, by simp [hi]⟩
    rw [hbij, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [Xsize]; split_ifs <;> simp
  have hμsize : ∑ i : B, ∑ b : Bool, P.pmf i b * Xsize i b = (1 / 2 : ℝ) * (B.card : ℝ) := by
    have hterm : ∀ i : B, ∑ b : Bool, P.pmf i b * Xsize i b = (1 / 2 : ℝ) := fun i => by
      simp [P, bernProb, Xsize]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  have hXsize01 : ∀ i : B, ∀ b : Bool, 0 ≤ Xsize i b ∧ Xsize i b ≤ 1 := fun _ b => by
    dsimp [Xsize]; split_ifs <;> norm_num
  have hsize_lo : P.prob (fun ω => ((B1 ω).card : ℝ) < (3 / 8 : ℝ) * (B.card : ℝ)) ≤
      Real.exp (-(B.card : ℝ) / 96) := by
    have hch := P.chernoff_lower Xsize hXsize01 (δ := 1 / 4) (by norm_num) (by norm_num)
    rw [hμsize] at hch
    calc P.prob (fun ω => ((B1 ω).card : ℝ) < (3 / 8 : ℝ) * (B.card : ℝ))
        ≤ P.prob (fun ω => ∑ i : B, Xsize i (ω i) ≤ (1 - 1 / 4) * ((1 / 2 : ℝ) * (B.card : ℝ))) := by
          refine P.prob_mono fun ω hω => ?_
          rw [hXsize_sum ω]; linarith
      _ ≤ Real.exp (-(1 / 4 : ℝ) ^ 2 * ((1 / 2 : ℝ) * (B.card : ℝ)) / 2) := hch
      _ ≤ Real.exp (-(B.card : ℝ) / 96) := by
          apply Real.exp_le_exp.mpr
          have hBnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
          linarith
  have hsize_hi : P.prob (fun ω => (5 / 8 : ℝ) * (B.card : ℝ) < ((B1 ω).card : ℝ)) ≤
      Real.exp (-(B.card : ℝ) / 96) := by
    have hch := P.chernoff_upper Xsize hXsize01 (δ := 1 / 4) (by norm_num) (by norm_num)
    rw [hμsize] at hch
    calc P.prob (fun ω => (5 / 8 : ℝ) * (B.card : ℝ) < ((B1 ω).card : ℝ))
        ≤ P.prob (fun ω => (1 + 1 / 4) * ((1 / 2 : ℝ) * (B.card : ℝ)) ≤ ∑ i : B, Xsize i (ω i)) := by
          refine P.prob_mono fun ω hω => ?_
          rw [hXsize_sum ω]; linarith
      _ ≤ Real.exp (-(1 / 4 : ℝ) ^ 2 * ((1 / 2 : ℝ) * (B.card : ℝ)) / 3) := hch
      _ = Real.exp (-(B.card : ℝ) / 96) := by congr 1; ring
  -- 3. Degree lower tail for every v ∈ B into B1 and B2
  have hdeg1_single : ∀ v ∈ B,
      P.prob (fun ω => ((H.neighborFinset v ∩ B1 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ)) ≤
        Real.exp (-γ * (B.card : ℝ) / 64) := by
    intro v hv
    let Xv : B → Bool → ℝ := fun u b => if H.Adj v u.1 ∧ b = true then 1 else 0
    have hXv01 : ∀ u : B, ∀ b : Bool, 0 ≤ Xv u b ∧ Xv u b ≤ 1 := fun _ _ => by
      dsimp [Xv]; split_ifs <;> norm_num
    have hXv_sum : ∀ ω : B → Bool, ∑ u : B, Xv u (ω u) = ((H.neighborFinset v ∩ B1 ω).card : ℝ) := by
      intro ω
      have hbij : (H.neighborFinset v ∩ B1 ω).card =
          (Finset.univ.filter (fun u : B => H.Adj v u.1 ∧ ω u = true)).card := by
        refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).1⟩)
          ?_ ?_ ?_
        · intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hadj, hB1⟩
          rcases Finset.mem_filter.mp hB1 with ⟨hwB, htrue⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(mem_neighborFinset H v w).mp hadj, by simpa [dif_pos hwB] using htrue⟩
        · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨u.1, ?_, by simp⟩
          rw [Finset.mem_inter, mem_neighborFinset]
          exact ⟨hu.1, Finset.mem_filter.mpr ⟨u.2, by simp [hu.2]⟩⟩
      rw [hbij, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp [Xv]; split_ifs <;> simp
    have hμv : ∑ u : B, ∑ b : Bool, P.pmf u b * Xv u b =
        (1 / 2 : ℝ) * ((H.neighborFinset v ∩ B).card : ℝ) := by
      have hterm : ∀ u : B, ∑ b : Bool, P.pmf u b * Xv u b =
          if H.Adj v u.1 then (1 / 2 : ℝ) else 0 := fun u => by
        by_cases hadj : H.Adj v u.1 <;> simp [P, bernProb, Xv, hadj]
      simp_rw [hterm]
      have hbij : (H.neighborFinset v ∩ B).card =
          (Finset.univ.filter (fun u : B => H.Adj v u.1)).card := by
        refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_inter.mp hw).2⟩) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (mem_neighborFinset H v w).mp (Finset.mem_inter.mp hw).1
        · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact ⟨u.1, Finset.mem_inter.mpr ⟨(mem_neighborFinset H v u.1).mpr hu, u.2⟩, by simp⟩
      rw [hbij, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    have hμv_ge : (1 / 2 : ℝ) * γ * (B.card : ℝ) ≤
        ∑ u : B, ∑ b : Bool, P.pmf u b * Xv u b := by
      rw [hμv]; linarith [hdeg v hv]
    have hch := P.chernoff_lower Xv hXv01 (δ := 1 / 4) (by norm_num) (by norm_num)
    calc P.prob (fun ω => ((H.neighborFinset v ∩ B1 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ))
        ≤ P.prob (fun ω => ∑ u : B, Xv u (ω u) ≤
            (1 - 1 / 4) * (∑ u : B, ∑ b : Bool, P.pmf u b * Xv u b)) := by
          refine P.prob_mono fun ω hω => ?_
          rw [hXv_sum ω]; linarith
      _ ≤ Real.exp (-(1 / 4 : ℝ) ^ 2 * (∑ u : B, ∑ b : Bool, P.pmf u b * Xv u b) / 2) := hch
      _ ≤ Real.exp (-γ * (B.card : ℝ) / 64) := by
          apply Real.exp_le_exp.mpr
          linarith
  have hdeg1_all : P.prob (fun ω => ∃ v ∈ B,
      ((H.neighborFinset v ∩ B1 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ)) ≤
      (B.card : ℝ) * Real.exp (-γ * (B.card : ℝ) / 64) := by
    calc P.prob (fun ω => ∃ v ∈ B,
            ((H.neighborFinset v ∩ B1 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ))
        ≤ ∑ v ∈ B, P.prob (fun ω =>
            ((H.neighborFinset v ∩ B1 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ)) :=
          P.prob_exists_finset_le B _
      _ ≤ ∑ _v ∈ B, Real.exp (-γ * (B.card : ℝ) / 64) := Finset.sum_le_sum hdeg1_single
      _ = (B.card : ℝ) * Real.exp (-γ * (B.card : ℝ) / 64) := by simp
  have hdeg2_all : P.prob (fun ω => ∃ v ∈ B,
      ((H.neighborFinset v ∩ B2 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ)) =
      P.prob (fun ω => ∃ v ∈ B,
      ((H.neighborFinset v ∩ B1 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ)) := by
    have heq : (fun ω => ∃ v ∈ B,
        ((H.neighborFinset v ∩ B2 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ)) =
        (fun ω => ∃ v ∈ B,
        ((H.neighborFinset v ∩ B1 (fun x => !(ω x))).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ)) := by
      funext ω; simp_rw [hB2_eq_flip ω]
    rw [heq]
    exact bernProb_half_prob_flip (ι := B) _ _
      (fun ω => ∃ v ∈ B, ((H.neighborFinset v ∩ B1 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ))
  -- 4. Union bound
  let Ebad : (B → Bool) → Prop := fun ω =>
    ((¬ IsCutDense H (B1 ω) (d / 4)) ∨ (¬ IsCutDense H (B2 ω) (d / 4))) ∨
    ((((B1 ω).card : ℝ) < (3 / 8 : ℝ) * (B.card : ℝ)) ∨
      ((5 / 8 : ℝ) * (B.card : ℝ) < ((B1 ω).card : ℝ))) ∨
    ((∃ v ∈ B, ((H.neighborFinset v ∩ B1 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ)) ∨
     (∃ v ∈ B, ((H.neighborFinset v ∩ B2 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ)))
  have hEbad_lt : P.prob Ebad < 1 := by
    have h1 := P.prob_or_le
      (fun ω => (¬ IsCutDense H (B1 ω) (d / 4)) ∨ (¬ IsCutDense H (B2 ω) (d / 4)))
      (fun ω => ((((B1 ω).card : ℝ) < (3 / 8 : ℝ) * (B.card : ℝ)) ∨
          ((5 / 8 : ℝ) * (B.card : ℝ) < ((B1 ω).card : ℝ))) ∨
        ((∃ v ∈ B, ((H.neighborFinset v ∩ B1 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ)) ∨
         (∃ v ∈ B, ((H.neighborFinset v ∩ B2 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ))))
    have h2 := P.prob_or_le
      (fun ω => (((B1 ω).card : ℝ) < (3 / 8 : ℝ) * (B.card : ℝ)) ∨
        ((5 / 8 : ℝ) * (B.card : ℝ) < ((B1 ω).card : ℝ)))
      (fun ω => (∃ v ∈ B, ((H.neighborFinset v ∩ B1 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ)) ∨
        (∃ v ∈ B, ((H.neighborFinset v ∩ B2 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ)))
    have h3 := P.prob_or_le
      (fun ω => ¬ IsCutDense H (B1 ω) (d / 4)) (fun ω => ¬ IsCutDense H (B2 ω) (d / 4))
    have h4 := P.prob_or_le
      (fun ω => ((B1 ω).card : ℝ) < (3 / 8 : ℝ) * (B.card : ℝ))
      (fun ω => (5 / 8 : ℝ) * (B.card : ℝ) < ((B1 ω).card : ℝ))
    have h5 := P.prob_or_le
      (fun ω => ∃ v ∈ B, ((H.neighborFinset v ∩ B1 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ))
      (fun ω => ∃ v ∈ B, ((H.neighborFinset v ∩ B2 ω).card : ℝ) < (3 / 8 : ℝ) * γ * (B.card : ℝ))
    dsimp only [fail_prob_2split] at hfail
    dsimp only at hcd1
    linarith
  obtain ⟨ω, hω⟩ := P.exists_not_of_prob_lt_one hEbad_lt
  dsimp only [Ebad] at hω
  push Not at hω
  rcases hω with ⟨⟨hcd1', hcd2'⟩, ⟨hsz1_lo, hsz1_hi⟩, ⟨hdeg1', hdeg2'⟩⟩
  have hdisj : Disjoint (B1 ω) (B2 ω) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_filter.mp hv1 with ⟨hvB, ht⟩
    rcases Finset.mem_filter.mp hv2 with ⟨_, hf⟩
    simp only [dif_pos hvB] at ht hf
    rw [ht] at hf; simp at hf
  have hunion : B1 ω ∪ B2 ω = B := by
    ext v
    simp only [B1, B2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      cases hval : ω ⟨v, hv⟩
      · right; exact ⟨hv, by simp [dif_pos hv, hval]⟩
      · left; exact ⟨hv, by simp [dif_pos hv, hval]⟩
  have hcard_sum : ((B1 ω).card : ℝ) + ((B2 ω).card : ℝ) = (B.card : ℝ) := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion] at this
    exact_mod_cast this.symm
  refine ⟨B1 ω, B2 ω, hdisj, hunion, hsz1_lo, hsz1_hi, by linarith, by linarith,
    hcd1', hcd2', hdeg1', hdeg2'⟩

/-- Trim endpoints of a bipartite path so both endpoints lie in `B_s` (or return length `≤ 1`). -/
private def trimBipPath {V : Type*} [DecidableEq V] (B_s : Finset V) (p : List V) : List V :=
  let p1 := match p with
    | a :: t => if a ∈ B_s then a :: t else t
    | [] => []
  match p1.reverse with
  | b :: t => if b ∈ B_s then p1 else t.reverse
  | [] => []

private lemma isChain_sublist_prefix_suffix {V : Type*} {R : V → V → Prop} {l : List V}
    (hc : l.IsChain R) :
    l.tail.IsChain R ∧ l.dropLast.IsChain R := by
  constructor
  · cases l with
    | nil => simp
    | cons a t =>
      cases t with
      | nil => simp
      | cons b t' => exact (List.isChain_cons_cons.mp hc).2
  · cases l with
    | nil => simp
    | cons a t =>
      have h := List.dropLast_append_getLast (List.cons_ne_nil a t)
      rw [← h, List.isChain_append] at hc
      exact hc.1

private lemma getElem_listEdges {V : Type*} (l : List V) (k : ℕ) (hk : k < (listEdges l).length) :
    (listEdges l)[k] =
      s(l[k]'(by have := listEdges_length l; omega),
        l[k + 1]'(by have := listEdges_length l; omega)) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases t with
    | nil => simp at hk
    | cons b t' =>
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [listEdges_cons_cons, List.getElem_cons_succ]
        exact ih k' (by simpa using hk)

private lemma trimBipPath_props {V : Type*} [DecidableEq V]
    {F_s : SimpleGraph V} {B_s X : Finset V}
    (hdisj : Disjoint B_s X)
    (hbip : ∀ u v, F_s.Adj u v → (u ∈ B_s ∧ v ∈ X) ∨ (u ∈ X ∧ v ∈ B_s))
    {p : List V} (hlen : 2 ≤ p.length) (hnd : p.Nodup) (hch : p.IsChain F_s.Adj) :
    let q := trimBipPath B_s p
    q.Nodup ∧ q.IsChain F_s.Adj ∧ (∀ x ∈ q, x ∈ p) ∧
    (∀ x ∈ q, x ∈ B_s ∪ X) ∧
    (∀ e ∈ listEdges q, e ∈ listEdges p) ∧
    ((listEdges p).toFinset \ (listEdges q).toFinset).card ≤ 2 ∧
    (q.length ≤ 1 ∨ (3 ≤ q.length ∧ ∀ h : q ≠ [], q.head h ∈ B_s ∧ q.getLast h ∈ B_s)) := by
  cases hp : p with
  | nil => simp [hp] at hlen
  | cons a t =>
    cases ht : t with
    | nil => simp [hp, ht] at hlen
    | cons b t' =>
      subst hp ht
      have hab : F_s.Adj a b := (List.isChain_cons_cons.mp hch).1
      have ht_ch : (b :: t').IsChain F_s.Adj := (List.isChain_cons_cons.mp hch).2
      have hmem_BX : ∀ x ∈ a :: b :: t', x ∈ B_s ∪ X := by
        intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        by_cases hi0 : i + 1 < (a :: b :: t').length
        · have hadj := List.isChain_iff_getElem.mp hch i hi0
          rcases hbip _ _ hadj with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ h1
        · have hi1 : i - 1 + 1 < (a :: b :: t').length := by simp at hi ⊢; omega
          have hadj := List.isChain_iff_getElem.mp hch (i - 1) hi1
          have hget : (a :: b :: t')[i - 1 + 1]'hi1 = (a :: b :: t')[i]'hi := by
            congr 1; simp at hi ⊢; omega
          rw [hget] at hadj
          rcases hbip _ _ hadj with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Finset.mem_union_right _ h2
          · exact Finset.mem_union_left _ h2
      -- Step 1: p1
      let p1 : List V := if a ∈ B_s then a :: b :: t' else b :: t'
      have hp1_ne : p1 ≠ [] := by
        dsimp [p1]; split_ifs <;> simp
      have hp1_head : p1.head hp1_ne ∈ B_s := by
        dsimp [p1]
        split_ifs with haB
        · simpa using haB
        · rcases hbip a b hab with ⟨haB', _⟩ | ⟨_, hbB⟩
          · exact False.elim (haB haB')
          · simpa using hbB
      have hp1_nd : p1.Nodup := by
        dsimp [p1]; split_ifs
        · exact hnd
        · exact (List.nodup_cons.mp hnd).2
      have hp1_ch : p1.IsChain F_s.Adj := by
        dsimp [p1]; split_ifs
        · exact hch
        · exact ht_ch
      have hp1_sub : ∀ x ∈ p1, x ∈ a :: b :: t' := by
        intro x hx; dsimp [p1] at hx; split_ifs at hx
        · exact hx
        · exact List.mem_cons_of_mem a hx
      have hp1_edges_sub : ∀ e ∈ listEdges p1, e ∈ listEdges (a :: b :: t') := by
        intro e he; dsimp [p1] at he; split_ifs at he
        · exact he
        · exact List.mem_cons_of_mem _ he
      have hp1_diff : ((listEdges (a :: b :: t')).toFinset \ (listEdges p1).toFinset).card ≤ 1 := by
        dsimp [p1]; split_ifs
        · simp
        · have hsub : (listEdges (a :: b :: t')).toFinset \ (listEdges (b :: t')).toFinset ⊆
              {s(a, b)} := by
            intro e he
            rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
            simp only [listEdges_cons_cons, List.toFinset_cons, Finset.mem_insert] at he1
            rcases he1 with rfl | he1
            · exact Finset.mem_singleton_self _
            · exact False.elim (he2 he1)
          exact le_trans (Finset.card_le_card hsub) (by simp)
      -- Step 2: p2 from p1.reverse
      have hp1r_ne : p1.reverse ≠ [] := by simp [hp1_ne]
      cases hp1r : p1.reverse with
      | nil => exact False.elim (hp1r_ne hp1r)
      | cons z zs =>
        have htrim_eq : trimBipPath B_s (a :: b :: t') = if z ∈ B_s then p1 else zs.reverse := by
          unfold trimBipPath
          change (match p1.reverse with | b :: t => if b ∈ B_s then p1 else t.reverse | [] => []) = _
          rw [hp1r]
        dsimp only
        rw [htrim_eq]
        have hp1_eq : p1 = zs.reverse ++ [z] := by
          have := congrArg List.reverse hp1r
          simpa using this
        by_cases hzB : z ∈ B_s
        · rw [if_pos hzB]
          refine ⟨hp1_nd, hp1_ch, hp1_sub, fun x hx => hmem_BX x (hp1_sub x hx), hp1_edges_sub,
            by omega, ?_⟩
          by_cases hlen1 : p1.length ≤ 1
          · exact Or.inl hlen1
          · right
            have hgl : p1.getLast hp1_ne = z := by
              rw [← List.head_reverse hp1r_ne]; simp [hp1r]
            have hne2 : p1.length ≠ 2 := by
              intro h2
              cases hp1' : p1 with
              | nil => simp [hp1'] at h2
              | cons u us =>
                cases us with
                | nil => simp [hp1'] at h2
                | cons v vs =>
                  cases vs with
                  | nil =>
                    have huv : F_s.Adj u v := (List.isChain_cons_cons.mp (hp1' ▸ hp1_ch)).1
                    have huB : u ∈ B_s := by simpa [hp1'] using hp1_head
                    have hvB : v ∈ B_s := by
                      have : v = z := by simpa [hp1'] using hgl
                      rw [this]; exact hzB
                    rcases hbip u v huv with ⟨_, hvX⟩ | ⟨huX, _⟩
                    · exact Finset.disjoint_left.mp hdisj hvB hvX
                    · exact Finset.disjoint_left.mp hdisj huB huX
                  | cons _ _ => simp [hp1'] at h2
            refine ⟨by omega, fun h => ?_⟩
            exact ⟨by simpa using hp1_head, by simpa [hgl] using hzB⟩
        · rw [if_neg hzB]
          have hzs_ne : zs ≠ [] := by
            intro hnil
            have : p1 = [z] := by simp [hp1_eq, hnil]
            have : z ∈ B_s := by simpa [this] using hp1_head
            exact hzB this
          have hq_ne : zs.reverse ≠ [] := by simp [hzs_ne]
          have hq_sub_p1 : ∀ x ∈ zs.reverse, x ∈ p1 := fun x hx => by
            rw [hp1_eq]; exact List.mem_append_left _ hx
          have hq_nd : zs.reverse.Nodup := by
            rw [hp1_eq, List.nodup_append] at hp1_nd; exact hp1_nd.1
          have hq_ch : zs.reverse.IsChain F_s.Adj := by
            rw [hp1_eq, List.isChain_append] at hp1_ch; exact hp1_ch.1
          have hq_edges_p1 : listEdges p1 = listEdges zs.reverse ++ [s(zs.reverse.getLast hq_ne, z)] := by
            rw [hp1_eq, listEdges_append_singleton _ hq_ne z]
          have hq_edges_sub : ∀ e ∈ listEdges zs.reverse, e ∈ listEdges (a :: b :: t') := fun e he =>
            hp1_edges_sub e (by rw [hq_edges_p1]; exact List.mem_append_left _ he)
          have hdiff2 : ((listEdges (a :: b :: t')).toFinset \ (listEdges zs.reverse).toFinset).card ≤ 2 := by
            have hsub : (listEdges (a :: b :: t')).toFinset \ (listEdges zs.reverse).toFinset ⊆
                ((listEdges (a :: b :: t')).toFinset \ (listEdges p1).toFinset) ∪
                {s(zs.reverse.getLast hq_ne, z)} := by
              intro e he
              rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
              by_cases hep1 : e ∈ (listEdges p1).toFinset
              · rw [hq_edges_p1, List.toFinset_append, Finset.mem_union] at hep1
                rcases hep1 with hep1 | hep1
                · exact False.elim (he2 hep1)
                · exact Finset.mem_union_right _ (by simpa using hep1)
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he1, hep1⟩)
            calc ((listEdges (a :: b :: t')).toFinset \ (listEdges zs.reverse).toFinset).card
                ≤ (((listEdges (a :: b :: t')).toFinset \ (listEdges p1).toFinset) ∪
                    {s(zs.reverse.getLast hq_ne, z)}).card := Finset.card_le_card hsub
              _ ≤ ((listEdges (a :: b :: t')).toFinset \ (listEdges p1).toFinset).card +
                    ({s(zs.reverse.getLast hq_ne, z)} : Finset (Sym2 V)).card :=
                  Finset.card_union_le _ _
              _ ≤ 1 + 1 := add_le_add hp1_diff (by simp)
              _ = 2 := rfl
          have hq_head : zs.reverse.head hq_ne ∈ B_s := by
            have : p1.head hp1_ne = zs.reverse.head hq_ne := by
              have h1 : (zs.reverse ++ [z]).head (by simp) = zs.reverse.head hq_ne :=
                List.head_append_of_ne_nil hq_ne
              simpa [hp1_eq] using h1
            rw [← this]; exact hp1_head
          have hq_last_adj : F_s.Adj (zs.reverse.getLast hq_ne) z := by
            rw [hp1_eq, List.isChain_append] at hp1_ch
            exact hp1_ch.2.2 _ (List.getLast?_eq_some_getLast hq_ne) _ rfl
          have hq_last : zs.reverse.getLast hq_ne ∈ B_s := by
            rcases hbip _ _ hq_last_adj with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1
            · exact False.elim (hzB h2)
          refine ⟨hq_nd, hq_ch, fun x hx => hp1_sub x (hq_sub_p1 x hx),
            fun x hx => hmem_BX x (hp1_sub x (hq_sub_p1 x hx)), hq_edges_sub, hdiff2, ?_⟩
          by_cases hlen1 : zs.reverse.length ≤ 1
          · exact Or.inl hlen1
          · right
            have hne2 : zs.reverse.length ≠ 2 := by
              intro h2
              cases hq' : zs.reverse with
              | nil => simp [hq'] at h2
              | cons u us =>
                cases us with
                | nil => simp [hq'] at h2
                | cons v vs =>
                  cases vs with
                  | nil =>
                    have huv : F_s.Adj u v := (List.isChain_cons_cons.mp (hq' ▸ hq_ch)).1
                    have huB : u ∈ B_s := by simpa [hq'] using hq_head
                    have hvB : v ∈ B_s := by simpa [hq'] using hq_last
                    rcases hbip u v huv with ⟨_, hvX⟩ | ⟨huX, _⟩
                    · exact Finset.disjoint_left.mp hdisj hvB hvX
                    · exact Finset.disjoint_left.mp hdisj huB huX
                  | cons _ _ => simp [hq'] at h2
            exact ⟨by omega, fun _ => ⟨hq_head, hq_last⟩⟩

open Classical in
/-- Trim a path decomposition of a bipartite graph `F_s` between `B_s` and `X` into at most
`2 * P_s.card` leftover edges plus a path decomposition `Q_s` (`Q_s.card ≤ P_s.card`) whose paths
all have length `≥ 3` and both endpoints in `B_s`. -/
private lemma trim_bipartite_path_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {F_s : SimpleGraph V} {B_s X : Finset V} {P_s : Finset (List V)}
    (hdisj : Disjoint B_s X)
    (hbip : ∀ u v, F_s.Adj u v → (u ∈ B_s ∧ v ∈ X) ∨ (u ∈ X ∧ v ∈ B_s))
    (hP : IsPathDecomp F_s P_s) :
    ∃ F_rem F_trim : SimpleGraph V, ∃ Q_s : Finset (List V),
      Disjoint F_rem F_trim ∧ F_rem ⊔ F_trim = F_s ∧
      F_rem.edgeFinset.card ≤ 2 * P_s.card ∧
      IsPathDecomp F_trim Q_s ∧ Q_s.card ≤ P_s.card ∧
      ∀ q ∈ Q_s, 3 ≤ q.length ∧ (∀ h : q ≠ [], q.head h ∈ B_s ∧ q.getLast h ∈ B_s) ∧
        (∀ x ∈ q, x ∈ B_s ∪ X) := by
  let Q_s : Finset (List V) := (P_s.image (trimBipPath B_s)).filter (fun q => 3 ≤ q.length)
  have hQ_card : Q_s.card ≤ P_s.card :=
    le_trans (Finset.card_filter_le _ _) Finset.card_image_le
  -- Every q ∈ Q_s comes from a unique p ∈ P_s
  have htrim_edge_sub : ∀ p ∈ P_s, ∀ e ∈ listEdges (trimBipPath B_s p), e ∈ listEdges p := by
    intro p hp
    rcases hP.1 p hp with ⟨hlen, hnd, hch⟩
    exact (trimBipPath_props hdisj hbip hlen hnd hch).2.2.2.2.1
  have hQ_props : ∀ q ∈ Q_s, 3 ≤ q.length ∧ q.Nodup ∧ q.IsChain F_s.Adj ∧
      (∀ h : q ≠ [], q.head h ∈ B_s ∧ q.getLast h ∈ B_s) ∧ (∀ x ∈ q, x ∈ B_s ∪ X) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_img, hlen3⟩
    rcases Finset.mem_image.mp hq_img with ⟨p, hp, rfl⟩
    rcases hP.1 p hp with ⟨hlen, hnd, hch⟩
    have hp_props := trimBipPath_props hdisj hbip hlen hnd hch
    rcases hp_props.2.2.2.2.2.2 with hle1 | ⟨_, hends⟩
    · omega
    · exact ⟨hlen3, hp_props.1, hp_props.2.1, hends, hp_props.2.2.2.1⟩
  -- Pairwise disjointness of Q_s edge sets
  have hQ_pd : Set.PairwiseDisjoint (Q_s : Set (List V)) (fun q => {e | e ∈ listEdges q}) := by
    intro q₁ hq₁ q₂ hq₂ hne
    rcases Finset.mem_filter.mp hq₁ with ⟨hq₁_img, _⟩
    rcases Finset.mem_filter.mp hq₂ with ⟨hq₂_img, _⟩
    rcases Finset.mem_image.mp hq₁_img with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hq₂_img with ⟨p₂, hp₂, rfl⟩
    have hp_ne : p₁ ≠ p₂ := fun h => hne (by rw [h])
    rw [Function.onFun, Set.disjoint_left]
    intro e he₁ he₂
    exact Set.disjoint_left.mp (hP.2.1 hp₁ hp₂ hp_ne)
      (htrim_edge_sub p₁ hp₁ e he₁) (htrim_edge_sub p₂ hp₂ e he₂)
  let F_trim : SimpleGraph V := SimpleGraph.fromEdgeSet (⋃ q ∈ Q_s, {e | e ∈ listEdges q})
  have hF_trim_edgeSet : F_trim.edgeSet = ⋃ q ∈ Q_s, {e | e ∈ listEdges q} := by
    refine edgeSet_fromEdgeSet_of_nodiag fun e he hdiag => ?_
    rcases Set.mem_iUnion₂.mp he with ⟨q, hq, heq⟩
    have hch := (hQ_props q hq).2.2.1
    have heF : e ∈ F_s.edgeSet := listEdges_subset_of_isChain hch e heq
    exact F_s.not_isDiag_of_mem_edgeSet heF hdiag
  have hF_trim_le : F_trim ≤ F_s := by
    intro u v huv
    have he : s(u, v) ∈ F_trim.edgeSet := huv
    rw [hF_trim_edgeSet] at he
    rcases Set.mem_iUnion₂.mp he with ⟨q, hq, heq⟩
    exact listEdges_subset_of_isChain (hQ_props q hq).2.2.1 _ heq
  let F_rem : SimpleGraph V := F_s \ F_trim
  have hdisj_F : Disjoint F_rem F_trim := by
    rw [disjoint_iff]
    ext u v
    simp only [inf_adj, sdiff_adj, bot_adj, F_rem]
    tauto
  have hsup_F : F_rem ⊔ F_trim = F_s := by
    ext u v
    simp only [sup_adj, sdiff_adj, F_rem]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact hF_trim_le h2
    · intro h
      by_cases h2 : F_trim.Adj u v
      · exact Or.inr h2
      · exact Or.inl ⟨h, h2⟩
  have hQ_decomp : IsPathDecomp F_trim Q_s := by
    refine ⟨fun q hq => ?_, hQ_pd, hF_trim_edgeSet.symm⟩
    have hqp := hQ_props q hq
    refine ⟨by omega, hqp.2.1, ?_⟩
    rw [isChain_iff_listEdges_subset]
    intro e he
    rw [hF_trim_edgeSet]
    exact Set.mem_iUnion₂.mpr ⟨q, hq, he⟩
  have hrem_card : F_rem.edgeFinset.card ≤ 2 * P_s.card := by
    have hsub : F_rem.edgeFinset ⊆
        P_s.biUnion (fun p => (listEdges p).toFinset \ (listEdges (trimBipPath B_s p)).toFinset) := by
      intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet] at he
        rcases he with ⟨heF, henot⟩
        have heU : s(u, v) ∈ ⋃ p ∈ P_s, {e | e ∈ listEdges p} := by
          rw [hP.2.2]; exact heF
        rcases Set.mem_iUnion₂.mp heU with ⟨p, hp, hep⟩
        refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hep, ?_⟩⟩
        intro hmem_trim
        rw [List.mem_toFinset] at hmem_trim
        rcases hP.1 p hp with ⟨hlen, hnd, hch⟩
        have hprops := trimBipPath_props hdisj hbip hlen hnd hch
        rcases hprops.2.2.2.2.2.2 with hle1 | ⟨hlen3, _⟩
        · have hnil : listEdges (trimBipPath B_s p) = [] := by
            have := listEdges_length (trimBipPath B_s p)
            exact List.eq_nil_of_length_eq_zero (by omega)
          rw [hnil] at hmem_trim
          simp at hmem_trim
        · have hq_mem : trimBipPath B_s p ∈ Q_s :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, hlen3⟩
          have : s(u, v) ∈ F_trim.edgeSet := by
            rw [hF_trim_edgeSet]
            exact Set.mem_iUnion₂.mpr ⟨trimBipPath B_s p, hq_mem, hmem_trim⟩
          exact henot this
    calc F_rem.edgeFinset.card
        ≤ (P_s.biUnion (fun p =>
            (listEdges p).toFinset \ (listEdges (trimBipPath B_s p)).toFinset)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P_s, ((listEdges p).toFinset \ (listEdges (trimBipPath B_s p)).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P_s, 2 := Finset.sum_le_sum fun p hp => by
          rcases hP.1 p hp with ⟨hlen, hnd, hch⟩
          exact (trimBipPath_props hdisj hbip hlen hnd hch).2.2.2.2.2.1
      _ = 2 * P_s.card := by simp [mul_comm]
  refine ⟨F_rem, F_trim, Q_s, hdisj_F, hsup_F, by convert hrem_card, hQ_decomp, hQ_card,
    fun q hq => ?_⟩
  have hqp := hQ_props q hq
  exact ⟨hqp.1, hqp.2.2.2.1, hqp.2.2.2.2⟩

open Classical in
/-- Degree of a vertex in the graph formed by a single simple path `r` (of length ≥ 2) plus two
bridge edges `s(v, v')` and `s(u', u)` where `u, v ∉ r` and `u ≠ v`, `r.head = v'`, `r.getLast = u'`. -/
private lemma bridge_path_graph_props {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} {r : List V} (hr_len : 2 ≤ r.length) (hr_nd : r.Nodup)
    (huv : u ≠ v) (hu_r : u ∉ r) (hv_r : v ∉ r) :
    let hne : r ≠ [] := by intro h; simp [h] at hr_len
    let v' := r.head hne
    let u' := r.getLast hne
    let E : Set (Sym2 V) := {e | e ∈ listEdges r} ∪ {s(v, v'), s(u', u)}
    let G := SimpleGraph.fromEdgeSet E
    G.edgeSet = E ∧
    G.edgeFinset.card = r.length + 1 ∧
    (∀ w : V, G.degree w =
      if w = u ∨ w = v then 1 else if w ∈ r then 2 else 0) := by
  intro hne v' u' E G
  have hv'_mem : v' ∈ r := List.head_mem hne
  have hu'_mem : u' ∈ r := List.getLast_mem hne
  have hv_ne_v' : v ≠ v' := fun h => hv_r (h ▸ hv'_mem)
  have hu'_ne_u : u' ≠ u := fun h => hu_r (h ▸ hu'_mem)
  have hE_nodiag : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he hdiag
    rcases he with her | (rfl | rfl)
    · rcases mem_listEdges_iff.mp her with ⟨i, hi, rfl⟩
      rw [Sym2.mk_isDiag_iff] at hdiag
      have hinj := List.nodup_iff_injective_getElem.mp hr_nd
      have := congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) hdiag)
      dsimp at this; omega
    · exact hv_ne_v' (Sym2.mk_isDiag_iff.mp hdiag)
    · exact hu'_ne_u (Sym2.mk_isDiag_iff.mp hdiag)
  have hG_edgeSet : G.edgeSet = E := edgeSet_fromEdgeSet_of_nodiag hE_nodiag
  -- Count edges: listEdges r has length r.length - 1 and is Nodup, and disjoint from {s(v,v'), s(u',u)}
  have hle_nd : (listEdges r).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hlen_e : (listEdges r).length = r.length - 1 := listEdges_length r
    have heqi := getElem_listEdges r i hi
    have heqj := getElem_listEdges r j hj
    dsimp only at heq
    rw [heqi, heqj, Sym2.eq_iff] at heq
    have hinj := List.nodup_iff_injective_getElem.mp hr_nd
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hij := congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) h1)
      exact Fin.ext (by simpa using hij)
    · have h1' := congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) h1)
      have h2' := congrArg Fin.val (hinj (a₁ := ⟨i + 1, by omega⟩) (a₂ := ⟨j, by omega⟩) h2)
      dsimp at h1' h2'; omega
  have hbr_ne : s(v, v') ≠ s(u', u) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hv_r (h1 ▸ hu'_mem)
    · exact huv h1.symm
  have hv_br_not_r : s(v, v') ∉ listEdges r := fun h => hv_r (listEdges_mem_verts h).1
  have hu_br_not_r : s(u', u) ∉ listEdges r := fun h => hu_r (listEdges_mem_verts h).2
  have hG_edgeFinset : G.edgeFinset = (listEdges r).toFinset ∪ {s(v, v'), s(u', u)} := by
    ext e
    simp only [mem_edgeFinset, hG_edgeSet, E, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_union, List.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton]
  have hG_card : G.edgeFinset.card = r.length + 1 := by
    rw [hG_edgeFinset, Finset.card_union_of_disjoint, List.toFinset_card_of_nodup hle_nd,
      listEdges_length, Finset.card_pair hbr_ne]
    · omega
    · rw [Finset.disjoint_right]
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simpa using hv_br_not_r
      · simpa using hu_br_not_r
  -- Degree calculation via extended simple path p_ext = v :: (r ++ [u])
  let p_ext : List V := v :: (r ++ [u])
  have hp_ext_len : 4 ≤ p_ext.length := by
    simp only [p_ext, List.length_cons, List.length_append]; omega
  have hp_ext_nd : p_ext.Nodup := by
    rw [List.nodup_cons]
    refine ⟨by simp [hv_r, huv.symm], ?_⟩
    rw [List.nodup_append]
    refine ⟨hr_nd, List.nodup_singleton u, fun x hx y hy hxy => ?_⟩
    rw [List.mem_singleton.mp hy] at hxy
    exact hu_r (hxy ▸ hx)
  have hp_ext_edges : listEdges p_ext = s(v, v') :: (listEdges r ++ [s(u', u)]) := by
    have hru : listEdges (r ++ [u]) = listEdges r ++ [s(u', u)] := listEdges_append_singleton r hne u
    cases hr_eq : r with
    | nil => exact False.elim (hne hr_eq)
    | cons a t =>
      have hav' : a = v' := by simp [v', hr_eq]
      subst hav'
      simp only [p_ext, hr_eq]
      change s(v, v') :: listEdges ((v' :: t) ++ [u]) = s(v, v') :: (listEdges (v' :: t) ++ [s(u', u)])
      congr 1
      simpa [hr_eq] using hru
  have hP_ext : IsPathDecomp G {p_ext} := by
    refine ⟨?_, by simp, ?_⟩
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      refine ⟨by omega, hp_ext_nd, ?_⟩
      rw [isChain_iff_listEdges_subset]
      intro e he
      rw [hp_ext_edges, List.mem_cons, List.mem_append, List.mem_singleton] at he
      rw [hG_edgeSet]
      rcases he with rfl | (h | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inr rfl)
    · ext e
      simp only [Set.mem_iUnion, Finset.mem_singleton, exists_prop, exists_eq_left,
        Set.mem_ofPred_eq, hp_ext_edges, List.mem_cons, List.mem_append,
        hG_edgeSet, E, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  refine ⟨hG_edgeSet, hG_card, fun w => ?_⟩
  have hdeg := degree_eq_endMult_add_twice_internal hP_ext w
  have hp_ext_head : p_ext.head? = some v := rfl
  have hp_ext_last : p_ext.getLast? = some u := by
    simp only [p_ext, List.getLast?_cons_of_ne_nil (by simp : r ++ [u] ≠ []), List.getLast?_concat]
  have hisEnd : isEndpoint p_ext w ↔ w = u ∨ w = v := by
    simp only [isEndpoint, hp_ext_head, hp_ext_last, Option.some.injEq, eq_comm]
    tauto
  have hmem_p_ext : w ∈ p_ext ↔ w = u ∨ w = v ∨ w ∈ r := by
    simp only [p_ext, List.mem_cons, List.mem_append]
    tauto
  have hcalc : endMult {p_ext} w +
      2 * (({p_ext} : Finset (List V)).filter (fun p => w ∈ p ∧ ¬ isEndpoint p w)).card =
      if w = u ∨ w = v then 1 else if w ∈ r then 2 else 0 := by
    unfold endMult
    by_cases huv_w : w = u ∨ w = v
    · have hend : isEndpoint p_ext w := hisEnd.mpr huv_w
      rw [if_pos huv_w, Finset.filter_singleton, if_pos hend, Finset.filter_singleton,
        if_neg (by tauto)]
      simp
    · have hnotend : ¬ isEndpoint p_ext w := fun h => huv_w (hisEnd.mp h)
      rw [if_neg huv_w, Finset.filter_singleton, if_neg hnotend]
      by_cases hwr : w ∈ r
      · have hmem : w ∈ p_ext := hmem_p_ext.mpr (Or.inr (Or.inr hwr))
        rw [if_pos hwr, Finset.filter_singleton, if_pos ⟨hmem, hnotend⟩]
        simp
      · have hnotmem : w ∉ p_ext := fun h => by
          rcases hmem_p_ext.mp h with h1 | h2 | h3
          · exact huv_w (Or.inl h1)
          · exact huv_w (Or.inr h2)
          · exact hwr h3
        rw [if_neg hwr, Finset.filter_singleton, if_neg (by tauto)]
        simp
  convert hdeg.trans hcalc

open Classical in
/-- Close one half of trimmed bipartite paths `Q` (all with endpoints in `B_src` and internal
vertices in `B_src ∪ X`) into edge-disjoint simple cycles using bridges `B_src ↔ B_dst` and short
paths inside `B_dst`, disjoint from `H_prev` (which has zero edges inside `B_dst`). -/
private lemma absorb_one_half {V : Type*} [Fintype V] [DecidableEq V]
    {H F_src H_prev : SimpleGraph V} {B_src B_dst X : Finset V} {Q : Finset (List V)}
    {d γ η prev_deg_bound bridge_deg : ℝ} {M_p : ℕ}
    (hdisj_BB : Disjoint B_src B_dst) (hdisj_srcX : Disjoint B_src X) (hdisj_dstX : Disjoint B_dst X)
    (hd : 0 < d) (hγ : 0 < γ) (hη : 0 < η) (hη_le : η ≤ γ / 8)
    (hcd_dst : IsCutDense H B_dst (d / 4))
    (hdeg_dst : ∀ w ∈ B_dst, (γ / 2) * (B_dst.card : ℝ) ≤ ((H.neighborFinset w ∩ B_dst).card : ℝ))
    (hbridge : ∀ u ∈ B_src, bridge_deg ≤ ((H.neighborFinset u ∩ B_dst).card : ℝ))
    (hH_prev_le : H_prev ≤ inducedSubgraph H ((B_src ∪ B_dst : Finset V) : Set V))
    (hH_prev_no_dst : ∀ x ∈ B_dst, ∀ y ∈ B_dst, ¬ H_prev.Adj x y)
    (hH_prev_deg : ∀ u ∈ B_src, (H_prev.degree u : ℝ) ≤ prev_deg_bound)
    (hQ : IsPathDecomp F_src Q)
    (hQ_card : Q.card ≤ M_p)
    (hQ_props : ∀ q ∈ Q, 3 ≤ q.length ∧ (∀ h : q ≠ [], q.head h ∈ B_src ∧ q.getLast h ∈ B_src) ∧
      (∀ x ∈ q, x ∈ B_src ∪ X))
    (hQ_endMult : ∀ u ∈ B_src, endMult Q u ≤ X.card)
    (hF_bip : ∀ u v, F_src.Adj u v → (u ∈ B_src ∧ v ∈ X) ∨ (u ∈ X ∧ v ∈ B_src))
    (hB_dst_pos : 0 < B_dst.card)
    (hBudget1 : 2 * (M_p : ℝ) * (12 / γ + 3) / (η * (B_dst.card : ℝ)) <
      (d / 4) * (γ / 2) / 32 * (B_dst.card : ℝ))
    (hBudget2 : (M_p : ℝ) * (12 / γ + 3) < (d / 4) * (γ / 2) ^ 2 / 64 * (B_dst.card : ℝ) ^ 2)
    (hBudget3 : prev_deg_bound + (X.card : ℝ) + (d / 4) * (γ / 2) / 32 * (B_dst.card : ℝ) + 2 <
      bridge_deg) :
    ∃ H_add : SimpleGraph V,
      H_add ≤ inducedSubgraph H ((B_src ∪ B_dst : Finset V) : Set V) ∧
      Disjoint H_add H_prev ∧
      (∀ x ∈ B_src, ∀ y ∈ B_src, ¬ H_add.Adj x y) ∧
      HasCycleEdgeDecomp (F_src ⊔ H_add) Q.card ∧
      (H_add.edgeFinset.card : ℝ) ≤ (Q.card : ℝ) * (12 / γ + 2) ∧
      (∀ u ∈ B_src, H_add.degree u ≤ endMult Q u) ∧
      (∀ w ∈ B_dst, (H_add.degree w : ℝ) ≤ η * (B_dst.card : ℝ) + 2) := by
  -- Prove by induction on subsets S ⊆ Q
  suffices hgen : ∀ S : Finset (List V), S ⊆ Q →
      let F_S := SimpleGraph.fromEdgeSet (⋃ q ∈ S, {e | e ∈ listEdges q})
      ∃ H_add : SimpleGraph V,
        H_add ≤ inducedSubgraph H ((B_src ∪ B_dst : Finset V) : Set V) ∧
        Disjoint H_add H_prev ∧
        (∀ x ∈ B_src, ∀ y ∈ B_src, ¬ H_add.Adj x y) ∧
        HasCycleEdgeDecomp (F_S ⊔ H_add) S.card ∧
        (H_add.edgeFinset.card : ℝ) ≤ (S.card : ℝ) * (12 / γ + 2) ∧
        (∀ u ∈ B_src, H_add.degree u ≤ endMult S u) ∧
        (∀ w ∈ B_dst, (H_add.degree w : ℝ) ≤ η * (B_dst.card : ℝ) + 2) by
    obtain ⟨H_add, h1, h2, h3, h4, h5, h6, h7⟩ := hgen Q Finset.Subset.rfl
    have hFQ : SimpleGraph.fromEdgeSet (⋃ q ∈ Q, {e | e ∈ listEdges q}) = F_src := by
      rw [hQ.2.2, SimpleGraph.fromEdgeSet_edgeSet]
    rw [hFQ] at h4
    exact ⟨H_add, h1, h2, h3, h4, h5, h6, h7⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨⊥, bot_le, disjoint_bot_left, fun _ _ _ _ h => h, ?_, by simp, by simp, fun w _ => by
      simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_bot, Finset.card_empty, Nat.cast_zero]
      have : (0 : ℝ) ≤ η * (B_dst.card : ℝ) := by positivity
      linarith⟩
    have hbot : SimpleGraph.fromEdgeSet (⋃ q ∈ (∅ : Finset (List V)), {e | e ∈ listEdges q}) = ⊥ := by
      simp
    rw [hbot, bot_sup_eq]
    exact hasCycleEdgeDecomp_bot
  | @insert q S hqS ih =>
    intro hsub
    have hS_sub : S ⊆ Q := Finset.Subset.trans (Finset.subset_insert q S) hsub
    have hqQ : q ∈ Q := hsub (Finset.mem_insert_self q S)
    obtain ⟨H_add, hH_le, hH_disj_prev, hH_no_src, hH_decomp, hH_edges, hH_deg_src, hH_deg_dst⟩ :=
      ih hS_sub
    set F_S := SimpleGraph.fromEdgeSet (⋃ p ∈ S, {e | e ∈ listEdges p})
    set F_ins := SimpleGraph.fromEdgeSet (⋃ p ∈ insert q S, {e | e ∈ listEdges p})
    set F_q := SimpleGraph.fromEdgeSet {e | e ∈ listEdges q}
    rcases hQ_props q hqQ with ⟨hq_len, hq_ends, hq_verts⟩
    rcases hQ.1 q hqQ with ⟨_, hq_nd, hq_ch⟩
    have hq_ne : q ≠ [] := by intro h; simp [h] at hq_len
    set u := q.head hq_ne
    set v := q.getLast hq_ne
    have hu_src : u ∈ B_src := (hq_ends hq_ne).1
    have hv_src : v ∈ B_src := (hq_ends hq_ne).2
    have huv : u ≠ v := head_ne_getLast_of_nodup (by omega) hq_nd
    -- Bad vertices in B_dst
    set G_used := H_prev ⊔ H_add
    have hG_le_H : G_used ≤ H := sup_le (le_trans hH_prev_le (inducedSubgraph_le H _))
      (le_trans hH_le (inducedSubgraph_le H _))
    set Z_bad : Finset V := B_dst.filter (fun w => η * (B_dst.card : ℝ) ≤ (H_add.degree w : ℝ))
    have hZ_sub : Z_bad ⊆ B_dst := Finset.filter_subset _ _
    have hS_le_Mp : (S.card : ℝ) ≤ (M_p : ℝ) := by
      have : S.card ≤ Q.card := Finset.card_le_card hS_sub
      exact_mod_cast le_trans this hQ_card
    have hH_edges_Mp : (H_add.edgeFinset.card : ℝ) ≤ (M_p : ℝ) * (12 / γ + 3) := by
      have hpos : (0 : ℝ) ≤ 12 / γ + 2 := by positivity
      calc (H_add.edgeFinset.card : ℝ)
          ≤ (S.card : ℝ) * (12 / γ + 2) := hH_edges
        _ ≤ (M_p : ℝ) * (12 / γ + 2) := by gcongr
        _ ≤ (M_p : ℝ) * (12 / γ + 3) := by
            have : (0 : ℝ) ≤ (M_p : ℝ) := Nat.cast_nonneg _
            linarith
    have hZ_card : (Z_bad.card : ℝ) < (d / 4) * (γ / 2) / 32 * (B_dst.card : ℝ) := by
      have hB_posR : (0 : ℝ) < (B_dst.card : ℝ) := Nat.cast_pos.mpr hB_dst_pos
      have hηB_pos : 0 < η * (B_dst.card : ℝ) := by positivity
      have hsum : (Z_bad.card : ℝ) * (η * (B_dst.card : ℝ)) ≤
          2 * (H_add.edgeFinset.card : ℝ) := by
        calc (Z_bad.card : ℝ) * (η * (B_dst.card : ℝ))
            = ∑ _w ∈ Z_bad, (η * (B_dst.card : ℝ)) := by simp
          _ ≤ ∑ w ∈ Z_bad, (H_add.degree w : ℝ) :=
              Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
          _ ≤ ∑ w : V, (H_add.degree w : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
                Nat.cast_nonneg _
          _ = 2 * (H_add.edgeFinset.card : ℝ) := by
              have := SimpleGraph.sum_degrees_eq_twice_card_edges H_add
              exact_mod_cast this
      have hdiv : (Z_bad.card : ℝ) ≤ 2 * (M_p : ℝ) * (12 / γ + 3) / (η * (B_dst.card : ℝ)) := by
        rw [le_div_iff₀ hηB_pos]
        linarith
      exact lt_of_le_of_lt hdiv hBudget1
    -- H \ (H \ G_used) = G_used since G_used ≤ H
    have hsdiff_eq : H \ (H \ G_used) = G_used := by
      ext x y
      simp only [sdiff_adj]
      exact ⟨fun ⟨hx, hn⟩ => by by_contra h; exact hn ⟨hx, h⟩,
        fun h => ⟨hG_le_H h, fun h' => h'.2 h⟩⟩
    -- Inside B_dst, G_used equals H_add (since H_prev has no edges inside B_dst)
    have hG_dst_eq : inducedSubgraph G_used (B_dst : Set V) =
        inducedSubgraph H_add (B_dst : Set V) := by
      ext x y
      simp only [inducedSubgraph, G_used, sup_adj, Finset.mem_coe]
      constructor
      · rintro ⟨hx, hy, hp | ha⟩
        · exact False.elim (hH_prev_no_dst x hx y hy hp)
        · exact ⟨hx, hy, ha⟩
      · rintro ⟨hx, hy, ha⟩
        exact ⟨hx, hy, Or.inr ha⟩
    have hE_del : ((inducedSubgraph (H \ (H \ G_used)) (B_dst : Set V)).edgeFinset.card : ℝ) <
        (d / 4) * (γ / 2) ^ 2 / 64 * (B_dst.card : ℝ) ^ 2 := by
      have hsub : (inducedSubgraph (H \ (H \ G_used)) (B_dst : Set V)).edgeFinset ⊆
          H_add.edgeFinset := by
        intro e he
        rw [mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet] at he ⊢
          rcases he with ⟨hxB, hyB, h1, h2⟩
          have hGxy : G_used.Adj x y := by by_contra h; exact h2 ⟨h1, h⟩
          rcases hGxy with hp | ha
          · exact False.elim (hH_prev_no_dst x hxB y hyB hp)
          · exact ha
      have hleR : ((inducedSubgraph (H \ (H \ G_used)) (B_dst : Set V)).edgeFinset.card : ℝ) ≤
          (H_add.edgeFinset.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      linarith
    have hdeg_del : ∀ w ∈ B_dst \ Z_bad,
        (((H \ (H \ G_used)).neighborFinset w ∩ B_dst).card : ℝ) ≤
          (γ / 2) / 4 * (B_dst.card : ℝ) := by
      intro w hw
      have hwB : w ∈ B_dst := (Finset.mem_sdiff.mp hw).1
      have hw_notZ : w ∉ Z_bad := (Finset.mem_sdiff.mp hw).2
      have hlt : (H_add.degree w : ℝ) < η * (B_dst.card : ℝ) := by
        simp only [Z_bad, Finset.mem_filter, not_and, not_le] at hw_notZ
        exact hw_notZ hwB
      have hsub : (H \ (H \ G_used)).neighborFinset w ∩ B_dst ⊆ H_add.neighborFinset w := by
        intro y hy
        rcases Finset.mem_inter.mp hy with ⟨hyG, hyB⟩
        rw [mem_neighborFinset] at hyG ⊢
        have hGwy : G_used.Adj w y := by by_contra h; exact hyG.2 ⟨hyG.1, h⟩
        rcases hGwy with hp | ha
        · exact False.elim (hH_prev_no_dst w hwB y hyB hp)
        · exact ha
      have hle : (((H \ (H \ G_used)).neighborFinset w ∩ B_dst).card : ℝ) ≤ (H_add.degree w : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hBnn : (0 : ℝ) ≤ (B_dst.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    -- Pick available bridge neighbors u' for u and v' for v in B_dst \ Z_bad with v' ≠ u'
    have hdeg_G_src : ∀ x ∈ B_src, (G_used.degree x : ℝ) ≤ prev_deg_bound + (X.card : ℝ) := by
      intro x hx
      have hsub : G_used.neighborFinset x ⊆ H_prev.neighborFinset x ∪ H_add.neighborFinset x := by
        intro y hy
        rw [mem_neighborFinset] at hy
        rcases hy with hp | ha
        · exact Finset.mem_union_left _ ((mem_neighborFinset H_prev x y).mpr hp)
        · exact Finset.mem_union_right _ ((mem_neighborFinset H_add x y).mpr ha)
      have hcard : G_used.degree x ≤ H_prev.degree x + H_add.degree x :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hend : endMult S x ≤ endMult Q x :=
        Finset.card_le_card (Finset.filter_subset_filter _ hS_sub)
      have hadd_le : H_add.degree x ≤ X.card :=
        le_trans (hH_deg_src x hx) (le_trans hend (hQ_endMult x hx))
      have hcardR : (G_used.degree x : ℝ) ≤ (H_prev.degree x : ℝ) + (H_add.degree x : ℝ) := by
        exact_mod_cast hcard
      have haddR : (H_add.degree x : ℝ) ≤ (X.card : ℝ) := Nat.cast_le.mpr hadd_le
      linarith [hH_prev_deg x hx]
    have havail_gt2 : ∀ x ∈ B_src,
        2 < (((H \ G_used).neighborFinset x ∩ (B_dst \ Z_bad)).card : ℝ) := by
      intro x hx
      have hsplit_nat : ((H \ G_used).neighborFinset x ∩ B_dst).card +
          (G_used.neighborFinset x ∩ B_dst).card = (H.neighborFinset x ∩ B_dst).card := by
        have h1 := neighborFinset_inter_sdiff_add hG_le_H x B_dst
        rw [add_comm] at h1
        convert h1
      have hsplit : (((H \ G_used).neighborFinset x ∩ B_dst).card : ℝ) +
          ((G_used.neighborFinset x ∩ B_dst).card : ℝ) =
          ((H.neighborFinset x ∩ B_dst).card : ℝ) := by exact_mod_cast hsplit_nat
      have hG_le_deg : ((G_used.neighborFinset x ∩ B_dst).card : ℝ) ≤ (G_used.degree x : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
      have hsub : (H \ G_used).neighborFinset x ∩ B_dst ⊆
          ((H \ G_used).neighborFinset x ∩ (B_dst \ Z_bad)) ∪ Z_bad := by
        intro y hy
        rcases Finset.mem_inter.mp hy with ⟨hy1, hy2⟩
        by_cases hyZ : y ∈ Z_bad
        · exact Finset.mem_union_right _ hyZ
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy1, Finset.mem_sdiff.mpr ⟨hy2, hyZ⟩⟩)
      have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hcardR : (((H \ G_used).neighborFinset x ∩ B_dst).card : ℝ) ≤
          (((H \ G_used).neighborFinset x ∩ (B_dst \ Z_bad)).card : ℝ) + (Z_bad.card : ℝ) := by
        exact_mod_cast hcard
      linarith [hbridge x hx, hdeg_G_src x hx]
    have hu'_ex : ((H \ G_used).neighborFinset u ∩ (B_dst \ Z_bad)).Nonempty := by
      refine Finset.card_pos.mp ?_
      have := havail_gt2 u hu_src
      have hpos : (0 : ℝ) < (((H \ G_used).neighborFinset u ∩ (B_dst \ Z_bad)).card : ℝ) := by
        linarith
      exact_mod_cast hpos
    obtain ⟨u', hu'⟩ := hu'_ex
    have hu'_adj : (H \ G_used).Adj u u' :=
      (mem_neighborFinset (H \ G_used) u u').mp (Finset.mem_inter.mp hu').1
    have hu'_BZ : u' ∈ B_dst \ Z_bad := (Finset.mem_inter.mp hu').2
    have hv'_ex : (((H \ G_used).neighborFinset v ∩ (B_dst \ Z_bad)).erase u').Nonempty := by
      refine Finset.card_pos.mp ?_
      have hlt := havail_gt2 v hv_src
      have hgt2 : 2 < ((H \ G_used).neighborFinset v ∩ (B_dst \ Z_bad)).card := by
        exact_mod_cast hlt
      by_cases hm : u' ∈ (H \ G_used).neighborFinset v ∩ (B_dst \ Z_bad)
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    obtain ⟨v', hv'⟩ := hv'_ex
    have hv'_ne_u' : v' ≠ u' := (Finset.mem_erase.mp hv').1
    have hv'_mem := (Finset.mem_erase.mp hv').2
    have hv'_adj : (H \ G_used).Adj v v' :=
      (mem_neighborFinset (H \ G_used) v v').mp (Finset.mem_inter.mp hv'_mem).1
    have hv'_BZ : v' ∈ B_dst \ Z_bad := (Finset.mem_inter.mp hv'_mem).2
    -- Find short path r in (H \ G_used)[B_dst \ Z_bad] from v' to u'
    obtain ⟨r, hr_nd, hr_ch, hr_BZ, hr_head, hr_last, hr_len⟩ :=
      short_diameter_after_deletion (G := H) (G' := H \ G_used) (B := B_dst) (Z := Z_bad)
        (d := d / 4) (γ := γ / 2)
        sdiff_le (by linarith) (by linarith) hcd_dst hdeg_dst hZ_sub hZ_card
        (by convert hE_del) (fun w hw => by convert hdeg_del w hw)
        v' hv'_BZ u' hu'_BZ
    have hr_ne : r ≠ [] := by intro h; rw [h] at hr_head; simp at hr_head
    have hr_head_eq : r.head hr_ne = v' := by
      have := List.head?_eq_some_head hr_ne
      rw [hr_head] at this; exact (Option.some.inj this).symm
    have hr_last_eq : r.getLast hr_ne = u' := by
      have := List.getLast?_eq_some_getLast hr_ne
      rw [hr_last] at this; exact (Option.some.inj this).symm
    have hr_len_ge2 : 2 ≤ r.length := by
      cases hr_eq : r with
      | nil => exact False.elim (hr_ne hr_eq)
      | cons a t =>
        cases t with
        | nil =>
          have h1 : a = v' := by simpa [hr_eq] using hr_head_eq
          have h2 : a = u' := by simpa [hr_eq] using hr_last_eq
          exact False.elim (hv'_ne_u' (h1.symm.trans h2))
        | cons _ _ => simp
    -- Disjointness between q (in B_src ∪ X) and r (in B_dst \ Z_bad)
    have hqr_disj : ∀ x ∈ q, x ∉ r := by
      intro x hxq hxr
      have hx1 : x ∈ B_src ∪ X := hq_verts x hxq
      have hx2 : x ∈ B_dst := (Finset.mem_sdiff.mp (hr_BZ x hxr)).1
      rcases Finset.mem_union.mp hx1 with hxs | hxx
      · exact Finset.disjoint_left.mp hdisj_BB hxs hx2
      · exact Finset.disjoint_left.mp hdisj_dstX hx2 hxx
    have hu_not_r : u ∉ r := hqr_disj u (List.head_mem hq_ne)
    have hv_not_r : v ∉ r := hqr_disj v (List.getLast_mem hq_ne)
    -- Define ΔH = graph of r plus two bridges s(v, v'), s(u', u)
    set E_add : Set (Sym2 V) := {e | e ∈ listEdges r} ∪ {s(v, v'), s(u', u)}
    set ΔH : SimpleGraph V := SimpleGraph.fromEdgeSet E_add
    have hΔH_props := bridge_path_graph_props hr_len_ge2 hr_nd huv hu_not_r hv_not_r
    dsimp only at hΔH_props
    rw [hr_head_eq, hr_last_eq] at hΔH_props
    have hΔH_edgeSet : ΔH.edgeSet = E_add := hΔH_props.1
    have hΔH_card : ΔH.edgeFinset.card = r.length + 1 := hΔH_props.2.1
    have hΔH_deg : ∀ w : V, ΔH.degree w =
        if w = u ∨ w = v then 1 else if w ∈ r then 2 else 0 := hΔH_props.2.2
    have hΔH_le_avail : ΔH ≤ H \ G_used := by
      intro x y hxy
      have he : s(x, y) ∈ E_add := by
        have : s(x, y) ∈ ΔH.edgeSet := hxy
        rwa [hΔH_edgeSet] at this
      rcases he with her | heq
      · exact listEdges_subset_of_isChain hr_ch _ her
      · rcases heq with heq | heq
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hv'_adj
          · exact hv'_adj.symm
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu'_adj.symm
          · exact hu'_adj
    have hΔH_le_H : ΔH ≤ inducedSubgraph H ((B_src ∪ B_dst : Finset V) : Set V) := by
      intro x y hxy
      have he : s(x, y) ∈ E_add := by
        have : s(x, y) ∈ ΔH.edgeSet := hxy
        rwa [hΔH_edgeSet] at this
      have hHxy : H.Adj x y := (hΔH_le_avail hxy).1
      rcases he with her | heq
      · have hverts := listEdges_mem_verts her
        exact ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp (hr_BZ x hverts.1)).1,
               Finset.mem_union_right _ (Finset.mem_sdiff.mp (hr_BZ y hverts.2)).1, hHxy⟩
      · rcases heq with heq | heq
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Finset.mem_union_left _ hv_src,
                   Finset.mem_union_right _ (Finset.mem_sdiff.mp hv'_BZ).1, hHxy⟩
          · exact ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hv'_BZ).1,
                   Finset.mem_union_left _ hv_src, hHxy⟩
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hu'_BZ).1,
                   Finset.mem_union_left _ hu_src, hHxy⟩
          · exact ⟨Finset.mem_union_left _ hu_src,
                   Finset.mem_union_right _ (Finset.mem_sdiff.mp hu'_BZ).1, hHxy⟩
    have hΔH_disj_G : Disjoint ΔH G_used :=
      disjoint_iff_forall_not_adj.mpr fun x y h1 h2 => (hΔH_le_avail h1).2 h2
    have hΔH_disj_prev : Disjoint ΔH H_prev := hΔH_disj_G.mono_right le_sup_left
    have hΔH_disj_add : Disjoint ΔH H_add := hΔH_disj_G.mono_right le_sup_right
    have hΔH_no_src : ∀ x ∈ B_src, ∀ y ∈ B_src, ¬ ΔH.Adj x y := by
      intro x hx y hy hxy
      have he : s(x, y) ∈ E_add := by
        have : s(x, y) ∈ ΔH.edgeSet := hxy
        rwa [hΔH_edgeSet] at this
      rcases he with her | heq
      · exact Finset.disjoint_left.mp hdisj_BB hx
          (Finset.mem_sdiff.mp (hr_BZ x (listEdges_mem_verts her).1)).1
      · rcases heq with heq | heq
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact Finset.disjoint_left.mp hdisj_BB hy (Finset.mem_sdiff.mp hv'_BZ).1
          · exact Finset.disjoint_left.mp hdisj_BB hx (Finset.mem_sdiff.mp hv'_BZ).1
        · rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact Finset.disjoint_left.mp hdisj_BB hx (Finset.mem_sdiff.mp hu'_BZ).1
          · exact Finset.disjoint_left.mp hdisj_BB hy (Finset.mem_sdiff.mp hu'_BZ).1
    -- Build the cycle F_q ⊔ ΔH from c = q ++ r
    have hF_q_edgeSet : F_q.edgeSet = {e | e ∈ listEdges q} :=
      edgeSet_fromEdgeSet_of_nodiag fun e he hdiag =>
        F_src.not_isDiag_of_mem_edgeSet (listEdges_subset_of_isChain hq_ch e he) hdiag
    have hcyc_decomp : HasCycleEdgeDecomp (F_q ⊔ ΔH) 1 := by
      let c : List V := q ++ r
      have hc_len : 3 ≤ c.length := by simp only [c, List.length_append]; omega
      have hc_ne : c ≠ [] := by intro h; simp [h] at hc_len
      have hc_nd : c.Nodup := by
        rw [List.nodup_append]
        exact ⟨hq_nd, hr_nd, fun x hx y hy hxy => hqr_disj x hx (hxy ▸ hy)⟩
      have hq_ch' : q.IsChain (F_q ⊔ ΔH).Adj := by
        rw [isChain_iff_listEdges_subset]
        intro e he
        rw [SimpleGraph.edgeSet_sup, hF_q_edgeSet]
        exact Or.inl he
      have hr_ch' : r.IsChain (F_q ⊔ ΔH).Adj := by
        rw [isChain_iff_listEdges_subset]
        intro e he
        rw [SimpleGraph.edgeSet_sup, hΔH_edgeSet]
        exact Or.inr (Or.inl he)
      have hc_ch : c.IsChain (F_q ⊔ ΔH).Adj := by
        rw [List.isChain_append]
        refine ⟨hq_ch', hr_ch', fun x hx y hy => ?_⟩
        simp only [List.getLast?_eq_some_getLast hq_ne, Option.mem_def, Option.some.injEq] at hx
        simp only [hr_head, Option.mem_def, Option.some.injEq] at hy
        subst hx; subst hy
        right
        change s(v, v') ∈ ΔH.edgeSet
        rw [hΔH_edgeSet]; exact Or.inr (Or.inl rfl)
      have hc_head : c.head hc_ne = u := List.head_append_of_ne_nil hq_ne
      have hc_last : c.getLast hc_ne = u' := by
        rw [List.getLast_append_of_ne_nil _ hr_ne, hr_last_eq]
      have hclose : (F_q ⊔ ΔH).Adj (c.getLast hc_ne) (c.head hc_ne) := by
        rw [hc_head, hc_last]
        right
        change s(u', u) ∈ ΔH.edgeSet
        rw [hΔH_edgeSet]; exact Or.inr (Or.inr rfl)
      let C := cycleSubgraphOfList (F_q ⊔ ΔH) c hc_ne hc_ch hclose
      refine ⟨{C}, ?_, ⟨by simp, ?_⟩, by simp⟩
      · intro K hK
        rw [Finset.mem_singleton.mp hK]
        exact cycleSubgraphOfList_isCycleOrEdge (F_q ⊔ ΔH) hc_ne hc_ch hc_nd hc_len hclose
      · have hle_c : listEdges c = listEdges q ++ s(v, v') :: listEdges r := by
          have hr_eq : r = v' :: r.tail := by
            cases hreq : r with
            | nil => exact False.elim (hr_ne hreq)
            | cons a t =>
              have : a = v' := by simpa [hreq] using hr_head_eq
              simp [this]
          calc listEdges (q ++ r) = listEdges (q ++ v' :: r.tail) := by rw [← hr_eq]
            _ = listEdges (q ++ [v']) ++ listEdges (v' :: r.tail) := listEdges_append_cons _ _ _
            _ = (listEdges q ++ [s(v, v')]) ++ listEdges r := by
                rw [listEdges_append_singleton q hq_ne v', ← hr_eq]
            _ = listEdges q ++ s(v, v') :: listEdges r := by simp
        have hce : C.edgeSet = (F_q ⊔ ΔH).edgeSet := by
          rw [cycleSubgraphOfList_edgeSet, hc_head, hc_last, SimpleGraph.edgeSet_sup,
            hF_q_edgeSet, hΔH_edgeSet]
          ext e
          simp only [Set.mem_union, Set.mem_ofPred_eq, hle_c, List.mem_append, List.mem_cons,
            Set.mem_singleton_iff, E_add, Set.mem_insert_iff]
          constructor
          · rintro ((hqe | (rfl | hre)) | rfl)
            · exact Or.inl hqe
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl hre)
            · exact Or.inr (Or.inr (Or.inr rfl))
          · rintro (hqe | (hre | (rfl | rfl)))
            · exact Or.inl (Or.inl hqe)
            · exact Or.inl (Or.inr (Or.inr hre))
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inr rfl
        simp [hce]
    -- Combine F_S ⊔ H_add with F_q ⊔ ΔH
    have hF_S_edgeSet : F_S.edgeSet = ⋃ p ∈ S, {e | e ∈ listEdges p} :=
      edgeSet_fromEdgeSet_of_nodiag fun e he hdiag => by
        rcases Set.mem_iUnion₂.mp he with ⟨p, hpS, hep⟩
        exact F_src.not_isDiag_of_mem_edgeSet
          (listEdges_subset_of_isChain (hQ.1 p (hS_sub hpS)).2.2 e hep) hdiag
    have hF_ins_eq : F_ins = F_S ⊔ F_q := by
      ext x y
      change s(x, y) ∈ F_ins.edgeSet ↔ s(x, y) ∈ (F_S ⊔ F_q).edgeSet
      rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet,
        SimpleGraph.edgeSet_fromEdgeSet, SimpleGraph.edgeSet_fromEdgeSet]
      simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_insert, exists_prop, Set.mem_union]
      constructor
      · rintro ⟨⟨p, rfl | hpS, hep⟩, hnd'⟩
        · exact Or.inr ⟨hep, hnd'⟩
        · exact Or.inl ⟨⟨p, hpS, hep⟩, hnd'⟩
      · rintro (⟨⟨p, hpS, hep⟩, hnd'⟩ | ⟨hep, hnd'⟩)
        · exact ⟨⟨p, Or.inr hpS, hep⟩, hnd'⟩
        · exact ⟨⟨q, Or.inl rfl, hep⟩, hnd'⟩
    have hF_S_disj_F_q : Disjoint F_S F_q := by
      refine disjoint_iff_forall_not_adj.mpr fun x y h1 h2 => ?_
      have he1 : s(x, y) ∈ ⋃ p ∈ S, {e | e ∈ listEdges p} := by
        have : s(x, y) ∈ F_S.edgeSet := h1
        rwa [hF_S_edgeSet] at this
      have he2 : s(x, y) ∈ listEdges q := by
        have : s(x, y) ∈ F_q.edgeSet := h2
        rwa [hF_q_edgeSet] at this
      rcases Set.mem_iUnion₂.mp he1 with ⟨p, hpS, hep⟩
      have hne : p ≠ q := fun h => hqS (h ▸ hpS)
      exact Set.disjoint_left.mp (hQ.2.1 (hS_sub hpS) hqQ hne) hep he2
    have hF_S_disj_ΔH : Disjoint F_S ΔH := by
      refine disjoint_iff_forall_not_adj.mpr fun x y h1 h2 => ?_
      have he1 : s(x, y) ∈ ⋃ p ∈ S, {e | e ∈ listEdges p} := by
        have : s(x, y) ∈ F_S.edgeSet := h1
        rwa [hF_S_edgeSet] at this
      rcases Set.mem_iUnion₂.mp he1 with ⟨p, hpS, hep⟩
      have heF : s(x, y) ∈ F_src.edgeSet := listEdges_subset_of_isChain (hQ.1 p (hS_sub hpS)).2.2 _ hep
      have hHxy := hΔH_le_H h2
      rcases hF_bip x y heF with ⟨_, hyX⟩ | ⟨hxX, _⟩
      · rcases Finset.mem_union.mp hHxy.2.1 with hy1 | hy2
        · exact Finset.disjoint_left.mp hdisj_srcX hy1 hyX
        · exact Finset.disjoint_left.mp hdisj_dstX hy2 hyX
      · rcases Finset.mem_union.mp hHxy.1 with hx1 | hx2
        · exact Finset.disjoint_left.mp hdisj_srcX hx1 hxX
        · exact Finset.disjoint_left.mp hdisj_dstX hx2 hxX
    have hF_q_disj_H_add : Disjoint F_q H_add := by
      refine disjoint_iff_forall_not_adj.mpr fun x y h1 h2 => ?_
      have heq : s(x, y) ∈ listEdges q := by
        have : s(x, y) ∈ F_q.edgeSet := h1
        rwa [hF_q_edgeSet] at this
      have heF : s(x, y) ∈ F_src.edgeSet := listEdges_subset_of_isChain hq_ch _ heq
      have hHxy := hH_le h2
      rcases hF_bip x y heF with ⟨_, hyX⟩ | ⟨hxX, _⟩
      · rcases Finset.mem_union.mp hHxy.2.1 with hy1 | hy2
        · exact Finset.disjoint_left.mp hdisj_srcX hy1 hyX
        · exact Finset.disjoint_left.mp hdisj_dstX hy2 hyX
      · rcases Finset.mem_union.mp hHxy.1 with hx1 | hx2
        · exact Finset.disjoint_left.mp hdisj_srcX hx1 hxX
        · exact Finset.disjoint_left.mp hdisj_dstX hx2 hxX
    have hdisj_blocks : Disjoint (F_S ⊔ H_add) (F_q ⊔ ΔH) :=
      disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr ⟨hF_S_disj_F_q, hF_S_disj_ΔH⟩,
        disjoint_sup_right.mpr ⟨hF_q_disj_H_add.symm, hΔH_disj_add.symm⟩⟩
    have hsup_eq : F_ins ⊔ (H_add ⊔ ΔH) = (F_S ⊔ H_add) ⊔ (F_q ⊔ ΔH) := by
      rw [hF_ins_eq]
      ac_rfl
    refine ⟨H_add ⊔ ΔH, sup_le hH_le hΔH_le_H, disjoint_sup_left.mpr ⟨hH_disj_prev, hΔH_disj_prev⟩,
      fun x hx y hy hxy => hxy.elim (hH_no_src x hx y hy) (hΔH_no_src x hx y hy), ?_, ?_, ?_, ?_⟩
    · rw [hsup_eq, Finset.card_insert_of_notMem hqS]
      exact hasCycleEdgeDecomp_sup hdisj_blocks hH_decomp hcyc_decomp
    · rw [Finset.card_insert_of_notMem hqS, edgeFinset_card_sup_of_disjoint hΔH_disj_add.symm, hΔH_card]
      have hlen_bound : (r.length : ℝ) + 1 ≤ 12 / γ + 2 := by
        have h6 : 6 / (γ / 2) = 12 / γ := by ring
        linarith
      push_cast
      linarith
    · intro x hx
      rw [degree_sup_of_disjoint x hΔH_disj_add.symm, hΔH_deg x, endMult_insert_of_notMem hqS x]
      have hx_not_r : x ∉ r := fun hxr =>
        Finset.disjoint_left.mp hdisj_BB hx (Finset.mem_sdiff.mp (hr_BZ x hxr)).1
      have hend_iff : isEndpoint q x ↔ x = u ∨ x = v := by
        rw [isEndpoint_iff_of_ne_nil hq_ne]
      simp only [hx_not_r, ↓reduceIte, hend_iff]
      have := hH_deg_src x hx
      split_ifs <;> omega
    · intro w hw
      rw [degree_sup_of_disjoint w hΔH_disj_add.symm, hΔH_deg w]
      have hne_u : w ≠ u := fun h => Finset.disjoint_left.mp hdisj_BB hu_src (h ▸ hw)
      have hne_v : w ≠ v := fun h => Finset.disjoint_left.mp hdisj_BB hv_src (h ▸ hw)
      have hnot_uv : ¬ (w = u ∨ w = v) := by tauto
      simp only [hnot_uv, ↓reduceIte]
      by_cases hwr : w ∈ r
      · simp only [hwr, ↓reduceIte]
        have hw_notZ : w ∉ Z_bad := (Finset.mem_sdiff.mp (hr_BZ w hwr)).2
        have hlt : (H_add.degree w : ℝ) < η * (B_dst.card : ℝ) := by
          simp only [Z_bad, Finset.mem_filter, not_and, not_le] at hw_notZ
          exact hw_notZ hw
        push_cast
        linarith
      · simp only [hwr, ↓reduceIte, add_zero]
        exact hH_deg_dst w hw

open Classical in
/-- Deterministic 2-split high-degree absorption given a balanced cut-dense 2-split `B = B₁ ⊔ B₂`. -/
theorem two_split_high_degree_absorption_of_split {V : Type*} [Fintype V] [DecidableEq V]
    {H F : SimpleGraph V} {B B₁ B₂ X : Finset V} {d γ η : ℝ}
    (hBX : Disjoint B X)
    (hF_bip : ∀ u v, F.Adj u v → (u ∈ B ∧ v ∈ X) ∨ (u ∈ X ∧ v ∈ B))
    (hd : 0 < d) (_hd1 : d ≤ 1) (hγ : 0 < γ) (_hγ1 : γ ≤ 1)
    (hη : 0 < η) (hη_le : η ≤ γ / 8)
    (hdisj12 : Disjoint B₁ B₂) (hunion12 : B₁ ∪ B₂ = B)
    (hB1_lo : (3 / 8 : ℝ) * (B.card : ℝ) ≤ (B₁.card : ℝ))
    (hB1_hi : (B₁.card : ℝ) ≤ (5 / 8 : ℝ) * (B.card : ℝ))
    (hB2_lo : (3 / 8 : ℝ) * (B.card : ℝ) ≤ (B₂.card : ℝ))
    (hB2_hi : (B₂.card : ℝ) ≤ (5 / 8 : ℝ) * (B.card : ℝ))
    (hcd1 : IsCutDense H B₁ (d / 4)) (hcd2 : IsCutDense H B₂ (d / 4))
    (hdeg1 : ∀ v ∈ B, (3 / 8 : ℝ) * γ * (B.card : ℝ) ≤ ((H.neighborFinset v ∩ B₁).card : ℝ))
    (hdeg2 : ∀ v ∈ B, (3 / 8 : ℝ) * γ * (B.card : ℝ) ≤ ((H.neighborFinset v ∩ B₂).card : ℝ))
    (hBudget1 : 2 * ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) /
        (η * (3 / 8 * (B.card : ℝ))) <
      (d / 4) * (γ / 2) / 32 * (3 / 8 * (B.card : ℝ)))
    (hBudget2 : ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) <
      (d / 4) * (γ / 2) ^ 2 / 64 * (3 / 8 * (B.card : ℝ)) ^ 2)
    (hBudget3 : η * (5 / 8 * (B.card : ℝ)) + 2 + (X.card : ℝ) +
        (d / 4) * (γ / 2) / 32 * (5 / 8 * (B.card : ℝ)) + 2 <
      (3 / 8 : ℝ) * γ * (B.card : ℝ)) :
    ∃ H_used : SimpleGraph V,
      H_used ≤ inducedSubgraph H (B : Set V) ∧
      HasCycleEdgeDecomp (F ⊔ H_used) (3 * (B.card + 2 * X.card)) ∧
      (H_used.edgeFinset.card : ℝ) ≤ ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) ∧
      ∀ v ∈ B, (H_used.degree v : ℝ) ≤ (X.card : ℝ) + η * (5 / 8 * (B.card : ℝ)) + 2 := by
  have hB1_sub : B₁ ⊆ B := hunion12 ▸ Finset.subset_union_left
  have hB2_sub : B₂ ⊆ B := hunion12 ▸ Finset.subset_union_right
  have hdisj1X : Disjoint B₁ X := hBX.mono_left hB1_sub
  have hdisj2X : Disjoint B₂ X := hBX.mono_left hB2_sub
  -- Positivity of B.card, B₁.card, B₂.card from hBudget3
  have hB_posR : (0 : ℝ) < (B.card : ℝ) := by
    by_contra hle
    push Not at hle
    have h0 : (B.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0] at hBudget3
    have hXnn : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hB1_pos : 0 < B₁.card := by
    have : (0 : ℝ) < (B₁.card : ℝ) := by linarith
    exact_mod_cast this
  have hB2_pos : 0 < B₂.card := by
    have : (0 : ℝ) < (B₂.card : ℝ) := by linarith
    exact_mod_cast this
  -- Split F = F₁ ⊔ F₂
  let F₁ := bipSubgraph F (B₁ : Set V) (X : Set V)
  let F₂ := bipSubgraph F (B₂ : Set V) (X : Set V)
  have hF_disj : Disjoint F₁ F₂ := by
    refine disjoint_iff_forall_not_adj.mpr fun u v h1 h2 => ?_
    rcases h1.2 with ⟨hu1, hvX⟩ | ⟨huX, hv1⟩ <;> rcases h2.2 with ⟨hu2, hvX'⟩ | ⟨huX', hv2⟩
    · exact Finset.disjoint_left.mp hdisj12 hu1 hu2
    · exact Finset.disjoint_left.mp hdisj1X hu1 huX'
    · exact Finset.disjoint_left.mp hdisj1X hv1 hvX'
    · exact Finset.disjoint_left.mp hdisj12 hv1 hv2
  have hF_sup : F₁ ⊔ F₂ = F := by
    ext u v
    simp only [sup_adj, F₁, F₂, bipSubgraph, Finset.mem_coe]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases hF_bip u v h with ⟨huB, hvX⟩ | ⟨huX, hvB⟩
      · rcases Finset.mem_union.mp (hunion12.symm ▸ huB) with hu1 | hu2
        · exact Or.inl ⟨h, Or.inl ⟨hu1, hvX⟩⟩
        · exact Or.inr ⟨h, Or.inl ⟨hu2, hvX⟩⟩
      · rcases Finset.mem_union.mp (hunion12.symm ▸ hvB) with hv1 | hv2
        · exact Or.inl ⟨h, Or.inr ⟨huX, hv1⟩⟩
        · exact Or.inr ⟨h, Or.inr ⟨huX, hv2⟩⟩
  have hF1_supp : ∀ u v, F₁.Adj u v → u ∈ B₁ ∪ X ∧ v ∈ B₁ ∪ X := by
    intro u v ⟨_, h⟩
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ hv⟩
    · exact ⟨Finset.mem_union_right _ hu, Finset.mem_union_left _ hv⟩
  have hF2_supp : ∀ u v, F₂.Adj u v → u ∈ B₂ ∪ X ∧ v ∈ B₂ ∪ X := by
    intro u v ⟨_, h⟩
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ hv⟩
    · exact ⟨Finset.mem_union_right _ hu, Finset.mem_union_left _ hv⟩
  obtain ⟨P₁, hP₁, hP₁_card⟩ := exists_path_decomp_supported F₁ (B₁ ∪ X) hF1_supp
  obtain ⟨P₂, hP₂, hP₂_card⟩ := exists_path_decomp_supported F₂ (B₂ ∪ X) hF2_supp
  have hB12_card : B₁.card + B₂.card = B.card := by
    rw [← Finset.card_union_of_disjoint hdisj12, hunion12]
  have hP₁_card' : P₁.card ≤ B₁.card + X.card := by
    rwa [Finset.card_union_of_disjoint hdisj1X] at hP₁_card
  have hP₂_card' : P₂.card ≤ B₂.card + X.card := by
    rwa [Finset.card_union_of_disjoint hdisj2X] at hP₂_card
  -- Trim P₁ and P₂
  have hF1_bip_adj : ∀ u v, F₁.Adj u v → (u ∈ B₁ ∧ v ∈ X) ∨ (u ∈ X ∧ v ∈ B₁) := fun _ _ h => h.2
  have hF2_bip_adj : ∀ u v, F₂.Adj u v → (u ∈ B₂ ∧ v ∈ X) ∨ (u ∈ X ∧ v ∈ B₂) := fun _ _ h => h.2
  obtain ⟨F₁_rem, F₁_trim, Q₁, hF1_disj, hF1_sup, hF1_rem_card, hQ₁, hQ₁_card, hQ₁_props⟩ :=
    trim_bipartite_path_decomp hdisj1X hF1_bip_adj hP₁
  obtain ⟨F₂_rem, F₂_trim, Q₂, hF2_disj, hF2_sup, hF2_rem_card, hQ₂, hQ₂_card, hQ₂_props⟩ :=
    trim_bipartite_path_decomp hdisj2X hF2_bip_adj hP₂
  have hQ₁_le_Mp : Q₁.card ≤ B.card + 2 * X.card := by omega
  have hQ₂_le_Mp : Q₂.card ≤ B.card + 2 * X.card := by omega
  have hF1_trim_bip : ∀ u v, F₁_trim.Adj u v → (u ∈ B₁ ∧ v ∈ X) ∨ (u ∈ X ∧ v ∈ B₁) := by
    intro u v huv
    have : F₁.Adj u v := by rw [← hF1_sup]; exact Or.inr huv
    exact this.2
  have hF2_trim_bip : ∀ u v, F₂_trim.Adj u v → (u ∈ B₂ ∧ v ∈ X) ∨ (u ∈ X ∧ v ∈ B₂) := by
    intro u v huv
    have : F₂.Adj u v := by rw [← hF2_sup]; exact Or.inr huv
    exact this.2
  have hQ₁_em : ∀ u ∈ B₁, endMult Q₁ u ≤ X.card := by
    intro u hu
    calc endMult Q₁ u ≤ F₁_trim.degree u := endMult_le_degree hQ₁ u
      _ ≤ X.card := Finset.card_le_card fun w hw => by
          rw [mem_neighborFinset] at hw
          rcases hF1_trim_bip u w hw with ⟨_, hwX⟩ | ⟨huX, _⟩
          · exact hwX
          · exact False.elim (Finset.disjoint_left.mp hdisj1X hu huX)
  have hQ₂_em : ∀ u ∈ B₂, endMult Q₂ u ≤ X.card := by
    intro u hu
    calc endMult Q₂ u ≤ F₂_trim.degree u := endMult_le_degree hQ₂ u
      _ ≤ X.card := Finset.card_le_card fun w hw => by
          rw [mem_neighborFinset] at hw
          rcases hF2_trim_bip u w hw with ⟨_, hwX⟩ | ⟨huX, _⟩
          · exact hwX
          · exact False.elim (Finset.disjoint_left.mp hdisj2X hu huX)
  -- Internal min-degrees on B₁ and B₂
  have hdeg_int1 : ∀ w ∈ B₁, (γ / 2) * (B₁.card : ℝ) ≤ ((H.neighborFinset w ∩ B₁).card : ℝ) := by
    intro w hw
    have h1 := hdeg1 w (hB1_sub hw)
    nlinarith
  have hdeg_int2 : ∀ w ∈ B₂, (γ / 2) * (B₂.card : ℝ) ≤ ((H.neighborFinset w ∩ B₂).card : ℝ) := by
    intro w hw
    have h1 := hdeg2 w (hB2_sub hw)
    nlinarith
  -- Budget comparisons for B₂ and B₁
  have hBud1_B2 : 2 * ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) / (η * (B₂.card : ℝ)) <
      (d / 4) * (γ / 2) / 32 * (B₂.card : ℝ) := by
    have hnum_nn : 0 ≤ 2 * ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) := by positivity
    have hden_pos : 0 < η * (3 / 8 * (B.card : ℝ)) := by positivity
    have hden_le : η * (3 / 8 * (B.card : ℝ)) ≤ η * (B₂.card : ℝ) := by gcongr
    have h1 : 2 * ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) / (η * (B₂.card : ℝ)) ≤
        2 * ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) / (η * (3 / 8 * (B.card : ℝ))) :=
      div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
    have h2 : (d / 4) * (γ / 2) / 32 * (3 / 8 * (B.card : ℝ)) ≤
        (d / 4) * (γ / 2) / 32 * (B₂.card : ℝ) := by gcongr
    linarith
  have hBud2_B2 : ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) <
      (d / 4) * (γ / 2) ^ 2 / 64 * (B₂.card : ℝ) ^ 2 := by
    have h1 : (3 / 8 * (B.card : ℝ)) ^ 2 ≤ (B₂.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB2_lo 2
    have h2 : (d / 4) * (γ / 2) ^ 2 / 64 * (3 / 8 * (B.card : ℝ)) ^ 2 ≤
        (d / 4) * (γ / 2) ^ 2 / 64 * (B₂.card : ℝ) ^ 2 := by gcongr
    exact lt_of_lt_of_le hBudget2 h2
  have hBud3_B2 : (0 : ℝ) + (X.card : ℝ) + (d / 4) * (γ / 2) / 32 * (B₂.card : ℝ) + 2 <
      (3 / 8 : ℝ) * γ * (B.card : ℝ) := by
    have h1 : (d / 4) * (γ / 2) / 32 * (B₂.card : ℝ) ≤
        (d / 4) * (γ / 2) / 32 * (5 / 8 * (B.card : ℝ)) := by gcongr
    have h2 : 0 ≤ η * (5 / 8 * (B.card : ℝ)) := by positivity
    linarith [hBudget3, h1, h2]
  -- Half 1: absorb Q₁ into B₂
  obtain ⟨H₁_add, hH1_le, _, hH1_no1, hH1_decomp, hH1_edges, hH1_deg1, hH1_deg2⟩ :=
    absorb_one_half (H := H) (F_src := F₁_trim) (H_prev := ⊥)
      (B_src := B₁) (B_dst := B₂) (X := X) (Q := Q₁)
      (d := d) (γ := γ) (η := η) (prev_deg_bound := 0)
      (bridge_deg := (3 / 8 : ℝ) * γ * (B.card : ℝ)) (M_p := B.card + 2 * X.card)
      hdisj12 hdisj1X hdisj2X hd hγ hη hη_le hcd2 hdeg_int2
      (fun u hu => hdeg2 u (hB1_sub hu)) bot_le (fun _ _ _ _ h => h)
      (fun _ _ => by simp [SimpleGraph.degree]) hQ₁ hQ₁_le_Mp hQ₁_props hQ₁_em hF1_trim_bip
      hB2_pos hBud1_B2 hBud2_B2 hBud3_B2
  -- Budget comparisons for B₁
  have hBud1_B1 : 2 * ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) / (η * (B₁.card : ℝ)) <
      (d / 4) * (γ / 2) / 32 * (B₁.card : ℝ) := by
    have hnum_nn : 0 ≤ 2 * ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) := by positivity
    have hden_pos : 0 < η * (3 / 8 * (B.card : ℝ)) := by positivity
    have hden_le : η * (3 / 8 * (B.card : ℝ)) ≤ η * (B₁.card : ℝ) := by gcongr
    have h1 : 2 * ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) / (η * (B₁.card : ℝ)) ≤
        2 * ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) / (η * (3 / 8 * (B.card : ℝ))) :=
      div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
    have h2 : (d / 4) * (γ / 2) / 32 * (3 / 8 * (B.card : ℝ)) ≤
        (d / 4) * (γ / 2) / 32 * (B₁.card : ℝ) := by gcongr
    linarith [hBudget1, h1, h2]
  have hBud2_B1 : ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) <
      (d / 4) * (γ / 2) ^ 2 / 64 * (B₁.card : ℝ) ^ 2 := by
    have h1 : (3 / 8 * (B.card : ℝ)) ^ 2 ≤ (B₁.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB1_lo 2
    have h2 : (d / 4) * (γ / 2) ^ 2 / 64 * (3 / 8 * (B.card : ℝ)) ^ 2 ≤
        (d / 4) * (γ / 2) ^ 2 / 64 * (B₁.card : ℝ) ^ 2 := by gcongr
    exact lt_of_lt_of_le hBudget2 h2
  have hBud3_B1 : (η * (5 / 8 * (B.card : ℝ)) + 2) + (X.card : ℝ) +
      (d / 4) * (γ / 2) / 32 * (B₁.card : ℝ) + 2 < (3 / 8 : ℝ) * γ * (B.card : ℝ) := by
    have h1 : (d / 4) * (γ / 2) / 32 * (B₁.card : ℝ) ≤
        (d / 4) * (γ / 2) / 32 * (5 / 8 * (B.card : ℝ)) := by gcongr
    linarith [hBudget3, h1]
  have hH1_le' : H₁_add ≤ inducedSubgraph H ((B₂ ∪ B₁ : Finset V) : Set V) := by
    rwa [Finset.union_comm]
  have hH1_deg2' : ∀ u ∈ B₂, (H₁_add.degree u : ℝ) ≤ η * (5 / 8 * (B.card : ℝ)) + 2 := by
    intro u hu
    exact le_trans (hH1_deg2 u hu)
      (add_le_add (mul_le_mul_of_nonneg_left hB2_hi (le_of_lt hη)) le_rfl)
  -- Half 2: absorb Q₂ into B₁, disjoint from H₁_add
  obtain ⟨H₂_add, hH2_le, hH2_disj1, _, hH2_decomp, hH2_edges, hH2_deg2, hH2_deg1⟩ :=
    absorb_one_half (H := H) (F_src := F₂_trim) (H_prev := H₁_add)
      (B_src := B₂) (B_dst := B₁) (X := X) (Q := Q₂)
      (d := d) (γ := γ) (η := η) (prev_deg_bound := η * (5 / 8 * (B.card : ℝ)) + 2)
      (bridge_deg := (3 / 8 : ℝ) * γ * (B.card : ℝ)) (M_p := B.card + 2 * X.card)
      hdisj12.symm hdisj2X hdisj1X hd hγ hη hη_le hcd1 hdeg_int1
      (fun u hu => hdeg1 u (hB2_sub hu)) hH1_le' hH1_no1 hH1_deg2'
      hQ₂ hQ₂_le_Mp hQ₂_props hQ₂_em hF2_trim_bip
      hB1_pos hBud1_B1 hBud2_B1 hBud3_B1
  -- Combine H_used = H₁_add ⊔ H₂_add
  let H_used := H₁_add ⊔ H₂_add
  have hH1_leB : H₁_add ≤ inducedSubgraph H (B : Set V) := by rwa [hunion12] at hH1_le
  have hH2_leB : H₂_add ≤ inducedSubgraph H (B : Set V) := by
    rw [Finset.union_comm, hunion12] at hH2_le; exact hH2_le
  have hH_used_le : H_used ≤ inducedSubgraph H (B : Set V) := sup_le hH1_leB hH2_leB
  -- Disjointness between any subgraph of F and any subgraph of inducedSubgraph H B
  have hdisj_FB : ∀ A₁ A₂ : SimpleGraph V, A₁ ≤ F → A₂ ≤ inducedSubgraph H (B : Set V) →
      Disjoint A₁ A₂ := by
    intro A₁ A₂ hA1 hA2
    refine disjoint_iff_forall_not_adj.mpr fun u v h1 h2 => ?_
    have hB := hA2 h2
    rcases hF_bip u v (hA1 h1) with ⟨_, hvX⟩ | ⟨huX, _⟩
    · exact Finset.disjoint_left.mp hBX hB.2.1 hvX
    · exact Finset.disjoint_left.mp hBX hB.1 huX
  have hF1_le : F₁ ≤ F := bipSubgraph_le _ _ _
  have hF2_le : F₂ ≤ F := bipSubgraph_le _ _ _
  have hF1_rem_le : F₁_rem ≤ F₁ := by rw [← hF1_sup]; exact le_sup_left
  have hF1_trim_le : F₁_trim ≤ F₁ := by rw [← hF1_sup]; exact le_sup_right
  have hF2_rem_le : F₂_rem ≤ F₂ := by rw [← hF2_sup]; exact le_sup_left
  have hF2_trim_le : F₂_trim ≤ F₂ := by rw [← hF2_sup]; exact le_sup_right
  -- Cycle-edge decomposition of F ⊔ H_used
  have hdecomp1 : HasCycleEdgeDecomp (F₁_rem ⊔ (F₁_trim ⊔ H₁_add)) (F₁_rem.edgeFinset.card + Q₁.card) :=
    hasCycleEdgeDecomp_sup
      (disjoint_sup_right.mpr ⟨hF1_disj, hdisj_FB _ _ (le_trans hF1_rem_le hF1_le) hH1_leB⟩)
      (hasCycleEdgeDecomp_of_edgeFinset_card F₁_rem) hH1_decomp
  have hdecomp2 : HasCycleEdgeDecomp (F₂_rem ⊔ (F₂_trim ⊔ H₂_add)) (F₂_rem.edgeFinset.card + Q₂.card) :=
    hasCycleEdgeDecomp_sup
      (disjoint_sup_right.mpr ⟨hF2_disj, hdisj_FB _ _ (le_trans hF2_rem_le hF2_le) hH2_leB⟩)
      (hasCycleEdgeDecomp_of_edgeFinset_card F₂_rem) hH2_decomp
  have hdisj_halves : Disjoint (F₁_rem ⊔ (F₁_trim ⊔ H₁_add)) (F₂_rem ⊔ (F₂_trim ⊔ H₂_add)) := by
    have hF1_eq : F₁_rem ⊔ (F₁_trim ⊔ H₁_add) = F₁ ⊔ H₁_add := by rw [← sup_assoc, hF1_sup]
    have hF2_eq : F₂_rem ⊔ (F₂_trim ⊔ H₂_add) = F₂ ⊔ H₂_add := by rw [← sup_assoc, hF2_sup]
    rw [hF1_eq, hF2_eq]
    exact disjoint_sup_left.mpr
      ⟨disjoint_sup_right.mpr ⟨hF_disj, hdisj_FB _ _ hF1_le hH2_leB⟩,
       disjoint_sup_right.mpr ⟨(hdisj_FB _ _ hF2_le hH1_leB).symm, hH2_disj1.symm⟩⟩
  have hdecomp_all : HasCycleEdgeDecomp (F ⊔ H_used) (3 * (B.card + 2 * X.card)) := by
    have hcomb := hasCycleEdgeDecomp_sup hdisj_halves hdecomp1 hdecomp2
    have hF1_eq : F₁_rem ⊔ (F₁_trim ⊔ H₁_add) = F₁ ⊔ H₁_add := by rw [← sup_assoc, hF1_sup]
    have hF2_eq : F₂_rem ⊔ (F₂_trim ⊔ H₂_add) = F₂ ⊔ H₂_add := by rw [← sup_assoc, hF2_sup]
    have hgraph_eq : (F₁_rem ⊔ (F₁_trim ⊔ H₁_add)) ⊔ (F₂_rem ⊔ (F₂_trim ⊔ H₂_add)) = F ⊔ H_used := by
      rw [hF1_eq, hF2_eq]
      change (F₁ ⊔ H₁_add) ⊔ (F₂ ⊔ H₂_add) = F ⊔ (H₁_add ⊔ H₂_add)
      rw [← hF_sup]
      ac_rfl
    rw [hgraph_eq] at hcomb
    refine hcomb.mono ?_
    omega
  refine ⟨H_used, hH_used_le, hdecomp_all, ?_, ?_⟩
  · -- Edge count of H_used
    have hQsum : (Q₁.card : ℝ) + (Q₂.card : ℝ) ≤ ((B.card + 2 * X.card : ℕ) : ℝ) := by
      have : Q₁.card + Q₂.card ≤ B.card + 2 * X.card := by omega
      exact_mod_cast this
    dsimp only [H_used]
    rw [edgeFinset_card_sup_of_disjoint hH2_disj1.symm, Nat.cast_add]
    calc (H₁_add.edgeFinset.card : ℝ) + (H₂_add.edgeFinset.card : ℝ)
        ≤ (Q₁.card : ℝ) * (12 / γ + 2) + (Q₂.card : ℝ) * (12 / γ + 2) :=
          add_le_add hH1_edges hH2_edges
      _ = ((Q₁.card : ℝ) + (Q₂.card : ℝ)) * (12 / γ + 2) := (add_mul _ _ _).symm
      _ ≤ ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 2) :=
          mul_le_mul_of_nonneg_right hQsum (by positivity)
      _ ≤ ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) :=
          mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)
  · -- Degree bound for every v ∈ B
    intro v hv
    dsimp only [H_used]
    rw [degree_sup_of_disjoint v hH2_disj1.symm, Nat.cast_add]
    rcases Finset.mem_union.mp (hunion12.symm ▸ hv) with hv1 | hv2
    · have h1 : (H₁_add.degree v : ℝ) ≤ (X.card : ℝ) :=
        Nat.cast_le.mpr (le_trans (hH1_deg1 v hv1) (hQ₁_em v hv1))
      have h2 : (H₂_add.degree v : ℝ) ≤ η * (5 / 8 * (B.card : ℝ)) + 2 :=
        le_trans (hH2_deg1 v hv1) (add_le_add (mul_le_mul_of_nonneg_left hB1_hi (le_of_lt hη)) le_rfl)
      rw [add_assoc]
      exact add_le_add h1 h2
    · have h1 : (H₁_add.degree v : ℝ) ≤ η * (5 / 8 * (B.card : ℝ)) + 2 :=
        le_trans (hH1_deg2 v hv2) (add_le_add (mul_le_mul_of_nonneg_left hB2_hi (le_of_lt hη)) le_rfl)
      have h2 : (H₂_add.degree v : ℝ) ≤ (X.card : ℝ) :=
        Nat.cast_le.mpr (le_trans (hH2_deg2 v hv2) (hQ₂_em v hv2))
      rw [add_comm (H₁_add.degree v : ℝ), add_assoc]
      exact add_le_add h2 h1

open Classical in
/-- Combined 2-split high-degree absorption: finds a balanced cut-dense 2-split via
`exists_balanced_cutDense_split` and absorbs the bipartite graph `F` between `B` and `X` into
at most `3 * (|B| + 2 |X|)` cycles and single edges using a sparse subgraph `H_used ≤ H[B]`. -/
theorem two_split_high_degree_absorption {V : Type*} [Fintype V] [DecidableEq V]
    {H F : SimpleGraph V} {B X : Finset V} {d γ η : ℝ}
    (hBX : Disjoint B X)
    (hF_bip : ∀ u v, F.Adj u v → (u ∈ B ∧ v ∈ X) ∨ (u ∈ X ∧ v ∈ B))
    (hd : 0 < d) (hd1 : d ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hη : 0 < η) (hη_le : η ≤ γ / 8)
    (hcd : IsCutDense H B d)
    (hdeg : ∀ v ∈ B, γ * (B.card : ℝ) ≤ ((H.neighborFinset v ∩ B).card : ℝ))
    (hN10 : 10 ≤ B.card) (hNd : 25 / d ≤ (B.card : ℝ))
    (hfail : fail_prob_2split B.card d γ < 1)
    (hBudget1 : 2 * ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) /
        (η * (3 / 8 * (B.card : ℝ))) <
      (d / 4) * (γ / 2) / 32 * (3 / 8 * (B.card : ℝ)))
    (hBudget2 : ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) <
      (d / 4) * (γ / 2) ^ 2 / 64 * (3 / 8 * (B.card : ℝ)) ^ 2)
    (hBudget3 : η * (5 / 8 * (B.card : ℝ)) + 2 + (X.card : ℝ) +
        (d / 4) * (γ / 2) / 32 * (5 / 8 * (B.card : ℝ)) + 2 <
      (3 / 8 : ℝ) * γ * (B.card : ℝ)) :
    ∃ H_used : SimpleGraph V,
      H_used ≤ inducedSubgraph H (B : Set V) ∧
      HasCycleEdgeDecomp (F ⊔ H_used) (3 * (B.card + 2 * X.card)) ∧
      (H_used.edgeFinset.card : ℝ) ≤ ((B.card + 2 * X.card : ℕ) : ℝ) * (12 / γ + 3) ∧
      ∀ v ∈ B, (H_used.degree v : ℝ) ≤ (X.card : ℝ) + η * (5 / 8 * (B.card : ℝ)) + 2 := by
  obtain ⟨B₁, B₂, hdisj, hunion, h1lo, h1hi, h2lo, h2hi, hcd1, hcd2, hdeg1, hdeg2⟩ :=
    exists_balanced_cutDense_split hd hd1 hγ hγ1 hcd hdeg hN10 hNd hfail
  exact two_split_high_degree_absorption_of_split hBX hF_bip hd hd1 hγ hγ1 hη hη_le
    hdisj hunion h1lo h1hi h2lo h2hi hcd1 hcd2 hdeg1 hdeg2 hBudget1 hBudget2 hBudget3

end TwoSplitAbsorption

/- ## Section 3: Valid Links, Greedy Conflict Coloring, and Random Chunking -/

section LinksAndChunking

/-- A valid 1-edge or 2-edge link with distinct endpoints in `⋃ i, B i` and optional
middle vertex in `W`. -/
def IsValidLink {V : Type*} [DecidableEq V] {k : ℕ} (B : Fin k → Finset V) (W : Finset V)
    (ℓ : List V) : Prop :=
  ℓ.Nodup ∧
  ((∃ u v, ℓ = [u, v] ∧ u ∈ Finset.univ.biUnion B ∧ v ∈ Finset.univ.biUnion B) ∨
   (∃ u w v, ℓ = [u, w, v] ∧ u ∈ Finset.univ.biUnion B ∧ w ∈ W ∧ v ∈ Finset.univ.biUnion B))

/-- Graph formed by the union of edges of a finite collection of links `ℒ`. -/
def linksGraph {V : Type*} (ℒ : Finset (List V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (⋃ ℓ ∈ ℒ, {e : Sym2 V | e ∈ listEdges ℓ})

lemma isValidLink_length_bounds {V : Type*} [DecidableEq V] {k : ℕ} {B : Fin k → Finset V}
    {W : Finset V} {ℓ : List V} (h : IsValidLink B W ℓ) : 2 ≤ ℓ.length ∧ ℓ.length ≤ 3 := by
  rcases h.2 with ⟨u, v, rfl, _, _⟩ | ⟨u, w, v, rfl, _, _, _⟩ <;> simp

lemma isValidLink_ne_nil {V : Type*} [DecidableEq V] {k : ℕ} {B : Fin k → Finset V}
    {W : Finset V} {ℓ : List V} (h : IsValidLink B W ℓ) : ℓ ≠ [] := by
  have hlen := (isValidLink_length_bounds h).1
  intro hnil; rw [hnil] at hlen; simp at hlen

lemma isValidLink_ends_mem_core {V : Type*} [DecidableEq V] {k : ℕ} {B : Fin k → Finset V}
    {W : Finset V} {ℓ : List V} (h : IsValidLink B W ℓ) (hne : ℓ ≠ []) :
    ℓ.head hne ∈ Finset.univ.biUnion B ∧ ℓ.getLast hne ∈ Finset.univ.biUnion B := by
  rcases h.2 with ⟨u, v, rfl, hu, hv⟩ | ⟨u, w, v, rfl, hu, _, hv⟩ <;> simp [hu, hv]

lemma isValidLink_head_ne_last {V : Type*} [DecidableEq V] {k : ℕ} {B : Fin k → Finset V}
    {W : Finset V} {ℓ : List V} (h : IsValidLink B W ℓ) (hne : ℓ ≠ []) :
    ℓ.head hne ≠ ℓ.getLast hne := by
  rcases h with ⟨hnd, ⟨u, v, rfl, _, _⟩ | ⟨u, w, v, rfl, _, _, _⟩⟩ <;>
    simp_all [List.nodup_cons]

lemma isValidLink_mem_core_iff_isEndpoint {V : Type*} [DecidableEq V] {k : ℕ}
    {B : Fin k → Finset V} {W : Finset V}
    (hBW : Disjoint (Finset.univ.biUnion B) W)
    {ℓ : List V} (h : IsValidLink B W ℓ) (x : V) :
    (x ∈ ℓ ∧ x ∈ Finset.univ.biUnion B) ↔ isEndpoint ℓ x := by
  rcases h.2 with ⟨u, v, rfl, hu, hv⟩ | ⟨u, w, v, rfl, hu, hw, hv⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, isEndpoint, List.head?_cons,
      List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]
    constructor
    · rintro ⟨rfl | rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hu⟩
      · exact ⟨Or.inr rfl, hv⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, isEndpoint, List.head?_cons,
      List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]
    constructor
    · rintro ⟨rfl | rfl | rfl, hx⟩
      · exact Or.inl rfl
      · exact False.elim (Finset.disjoint_left.mp hBW hx hw)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hu⟩
      · exact ⟨Or.inr (Or.inr rfl), hv⟩

lemma isValidLink_reverse {V : Type*} [DecidableEq V] {k : ℕ} {B : Fin k → Finset V}
    {W : Finset V} {ℓ : List V} (h : IsValidLink B W ℓ) : IsValidLink B W ℓ.reverse := by
  refine ⟨List.nodup_reverse.mpr h.1, ?_⟩
  rcases h.2 with ⟨u, v, rfl, hu, hv⟩ | ⟨u, w, v, rfl, hu, hw, hv⟩
  · exact Or.inl ⟨v, u, rfl, hv, hu⟩
  · exact Or.inr ⟨v, w, u, rfl, hv, hw, hu⟩

lemma linksGraph_edgeSet {V : Type*} {ℒ : Finset (List V)}
    (hnd : ∀ ℓ ∈ ℒ, ℓ.Nodup) :
    (linksGraph ℒ).edgeSet = ⋃ ℓ ∈ ℒ, {e : Sym2 V | e ∈ listEdges ℓ} := by
  apply edgeSet_fromEdgeSet_of_nodiag
  intro e he
  rcases Set.mem_iUnion₂.mp he with ⟨ℓ, hℓ, heℓ⟩
  rcases mem_listEdges_iff.mp heℓ with ⟨i, hi, rfl⟩
  rw [Sym2.mk_isDiag_iff]
  intro hEq
  have hinj := List.nodup_iff_injective_getElem.mp (hnd ℓ hℓ)
  have hidx := congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) hEq)
  dsimp at hidx
  omega

lemma linksGraph_empty {V : Type*} : linksGraph (∅ : Finset (List V)) = ⊥ := by
  ext u v
  simp [linksGraph]

lemma linksGraph_union {V : Type*} [DecidableEq V] (ℒ₁ ℒ₂ : Finset (List V)) :
    linksGraph (ℒ₁ ∪ ℒ₂) = linksGraph ℒ₁ ⊔ linksGraph ℒ₂ := by
  ext u v
  simp only [linksGraph, fromEdgeSet_adj, sup_adj, Set.mem_iUnion, Set.mem_ofPred_eq,
    Finset.mem_union]
  constructor
  · rintro ⟨⟨ℓ, h1 | h2, he⟩, hne⟩
    · exact Or.inl ⟨⟨ℓ, h1, he⟩, hne⟩
    · exact Or.inr ⟨⟨ℓ, h2, he⟩, hne⟩
  · rintro (⟨⟨ℓ, h1, he⟩, hne⟩ | ⟨⟨ℓ, h2, he⟩, hne⟩)
    · exact ⟨⟨ℓ, Or.inl h1, he⟩, hne⟩
    · exact ⟨⟨ℓ, Or.inr h2, he⟩, hne⟩

lemma linksGraph_mono {V : Type*} {ℒ₁ ℒ₂ : Finset (List V)} (h : ℒ₁ ⊆ ℒ₂) :
    linksGraph ℒ₁ ≤ linksGraph ℒ₂ := by
  intro u v huv
  simp only [linksGraph, fromEdgeSet_adj, Set.mem_iUnion, Set.mem_ofPred_eq] at huv ⊢
  rcases huv with ⟨⟨ℓ, hℓ, he⟩, hne⟩
  exact ⟨⟨ℓ, h hℓ, he⟩, hne⟩

lemma linksGraph_disjoint_of_edge_disjoint {V : Type*} [DecidableEq V]
    {ℒ₁ ℒ₂ : Finset (List V)}
    (hdisj : ∀ ℓ₁ ∈ ℒ₁, ∀ ℓ₂ ∈ ℒ₂, Disjoint (listEdges ℓ₁).toFinset (listEdges ℓ₂).toFinset) :
    Disjoint (linksGraph ℒ₁) (linksGraph ℒ₂) := by
  refine disjoint_iff_forall_not_adj.mpr fun u v h1 h2 => ?_
  simp only [linksGraph, fromEdgeSet_adj, Set.mem_iUnion, Set.mem_ofPred_eq] at h1 h2
  rcases h1 with ⟨⟨ℓ₁, hℓ₁, he₁⟩, _⟩
  rcases h2 with ⟨⟨ℓ₂, hℓ₂, he₂⟩, _⟩
  exact Finset.disjoint_left.mp (hdisj ℓ₁ hℓ₁ ℓ₂ hℓ₂)
    (List.mem_toFinset.mpr he₁) (List.mem_toFinset.mpr he₂)

open Classical in
lemma linksGraph_edgeFinset_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} {B : Fin k → Finset V} {W : Finset V} {ℒ : Finset (List V)}
    (hvalid : ∀ ℓ ∈ ℒ, IsValidLink B W ℓ) :
    (linksGraph ℒ).edgeFinset.card ≤ 2 * ℒ.card := by
  have hsub : (linksGraph ℒ).edgeFinset ⊆ ℒ.biUnion (fun ℓ => (listEdges ℓ).toFinset) := by
    intro e he
    rw [mem_edgeFinset, linksGraph_edgeSet (fun ℓ hℓ => (hvalid ℓ hℓ).1)] at he
    rcases Set.mem_iUnion₂.mp he with ⟨ℓ, hℓ, heℓ⟩
    exact Finset.mem_biUnion.mpr ⟨ℓ, hℓ, List.mem_toFinset.mpr heℓ⟩
  calc (linksGraph ℒ).edgeFinset.card
      ≤ (ℒ.biUnion (fun ℓ => (listEdges ℓ).toFinset)).card := Finset.card_le_card hsub
    _ ≤ ∑ ℓ ∈ ℒ, (listEdges ℓ).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _ℓ ∈ ℒ, 2 := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hlen := (isValidLink_length_bounds (hvalid ℓ hℓ)).2
        have h1 : (listEdges ℓ).toFinset.card ≤ (listEdges ℓ).length := List.toFinset_card_le _
        rw [listEdges_length] at h1
        omega
    _ = 2 * ℒ.card := by simp [mul_comm]

open Classical in
/-- **Greedy conflict coloring of links**: if `V_core = ⋃ i, B i` is disjoint from `W`, every
vertex in `V_core` is an endpoint of at most `Δ` links, and every vertex in `W` lies in at most
`Δ` links, then `ℒ` can be properly colored with `3 * Δ + 1` colors so that every color class is
pairwise vertex-disjoint. -/
theorem greedy_link_coloring {V : Type*} [DecidableEq V] {k : ℕ}
    {B : Fin k → Finset V} {W : Finset V} {ℒ : Finset (List V)} {Δ : ℕ}
    (hBW : Disjoint (Finset.univ.biUnion B) W)
    (hvalid : ∀ ℓ ∈ ℒ, IsValidLink B W ℓ)
    (hdeg_core : ∀ v ∈ Finset.univ.biUnion B, (ℒ.filter (fun ℓ => isEndpoint ℓ v)).card ≤ Δ)
    (hdeg_W : ∀ w ∈ W, (ℒ.filter (fun ℓ => w ∈ ℓ)).card ≤ Δ) :
    ∃ col : List V → Fin (3 * Δ + 1),
      ∀ ℓ₁ ∈ ℒ, ∀ ℓ₂ ∈ ℒ, ℓ₁ ≠ ℓ₂ → col ℓ₁ = col ℓ₂ → ∀ x, x ∈ ℓ₁ → x ∉ ℓ₂ := by
  suffices h : ∀ S : Finset (List V), S ⊆ ℒ →
      ∃ col : List V → Fin (3 * Δ + 1),
        ∀ ℓ₁ ∈ S, ∀ ℓ₂ ∈ S, ℓ₁ ≠ ℓ₂ → col ℓ₁ = col ℓ₂ → ∀ x, x ∈ ℓ₁ → x ∉ ℓ₂ by
    exact h ℒ Finset.Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
  | @insert ℓ S hℓS ih =>
    intro hsub
    have hS_sub : S ⊆ ℒ := (Finset.subset_insert ℓ S).trans hsub
    have hℓL : ℓ ∈ ℒ := hsub (Finset.mem_insert_self ℓ S)
    obtain ⟨col, hcol⟩ := ih hS_sub
    let conflicts : Finset (List V) := S.filter (fun ℓ' => ∃ x, x ∈ ℓ ∧ x ∈ ℓ')
    have hconf_card : conflicts.card ≤ 3 * Δ := by
      rcases (hvalid ℓ hℓL).2 with ⟨u, v, hℓ_eq, hu, hv⟩ | ⟨u, w, v, hℓ_eq, hu, hw, hv⟩
      · have hcf_sub : conflicts ⊆
            (ℒ.filter (fun ℓ' => isEndpoint ℓ' u)) ∪ (ℒ.filter (fun ℓ' => isEndpoint ℓ' v)) := by
          intro ℓ' hℓ'
          simp only [conflicts, Finset.mem_filter] at hℓ'
          rcases hℓ' with ⟨hℓ'S, x, hxℓ, hxℓ'⟩
          have hℓ'L : ℓ' ∈ ℒ := hS_sub hℓ'S
          rw [hℓ_eq, List.mem_cons, List.mem_singleton] at hxℓ
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases hxℓ with hxu | hxv
          · rw [hxu] at hxℓ'
            exact Or.inl ⟨hℓ'L, (isValidLink_mem_core_iff_isEndpoint hBW (hvalid ℓ' hℓ'L) u).mp ⟨hxℓ', hu⟩⟩
          · rw [hxv] at hxℓ'
            exact Or.inr ⟨hℓ'L, (isValidLink_mem_core_iff_isEndpoint hBW (hvalid ℓ' hℓ'L) v).mp ⟨hxℓ', hv⟩⟩
        calc conflicts.card
            ≤ ((ℒ.filter (fun ℓ' => isEndpoint ℓ' u)) ∪
                (ℒ.filter (fun ℓ' => isEndpoint ℓ' v))).card := Finset.card_le_card hcf_sub
          _ ≤ (ℒ.filter (fun ℓ' => isEndpoint ℓ' u)).card +
                (ℒ.filter (fun ℓ' => isEndpoint ℓ' v)).card := Finset.card_union_le _ _
          _ ≤ Δ + Δ := add_le_add (hdeg_core u hu) (hdeg_core v hv)
          _ ≤ 3 * Δ := by omega
      · have hcf_sub : conflicts ⊆
            (ℒ.filter (fun ℓ' => isEndpoint ℓ' u)) ∪
            (ℒ.filter (fun ℓ' => isEndpoint ℓ' v)) ∪
            (ℒ.filter (fun ℓ' => w ∈ ℓ')) := by
          intro ℓ' hℓ'
          simp only [conflicts, Finset.mem_filter] at hℓ'
          rcases hℓ' with ⟨hℓ'S, x, hxℓ, hxℓ'⟩
          have hℓ'L : ℓ' ∈ ℒ := hS_sub hℓ'S
          rw [hℓ_eq, List.mem_cons, List.mem_cons, List.mem_singleton] at hxℓ
          simp only [Finset.mem_union, Finset.mem_filter]
          rcases hxℓ with hxu | hxw | hxv
          · rw [hxu] at hxℓ'
            exact Or.inl (Or.inl ⟨hℓ'L,
              (isValidLink_mem_core_iff_isEndpoint hBW (hvalid ℓ' hℓ'L) u).mp ⟨hxℓ', hu⟩⟩)
          · rw [hxw] at hxℓ'
            exact Or.inr ⟨hℓ'L, hxℓ'⟩
          · rw [hxv] at hxℓ'
            exact Or.inl (Or.inr ⟨hℓ'L,
              (isValidLink_mem_core_iff_isEndpoint hBW (hvalid ℓ' hℓ'L) v).mp ⟨hxℓ', hv⟩⟩)
        calc conflicts.card
            ≤ ((ℒ.filter (fun ℓ' => isEndpoint ℓ' u)) ∪
                (ℒ.filter (fun ℓ' => isEndpoint ℓ' v)) ∪
                (ℒ.filter (fun ℓ' => w ∈ ℓ'))).card := Finset.card_le_card hcf_sub
          _ ≤ ((ℒ.filter (fun ℓ' => isEndpoint ℓ' u)) ∪
                (ℒ.filter (fun ℓ' => isEndpoint ℓ' v))).card +
                (ℒ.filter (fun ℓ' => w ∈ ℓ')).card := Finset.card_union_le _ _
          _ ≤ (ℒ.filter (fun ℓ' => isEndpoint ℓ' u)).card +
                (ℒ.filter (fun ℓ' => isEndpoint ℓ' v)).card +
                (ℒ.filter (fun ℓ' => w ∈ ℓ')).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ Δ + Δ + Δ :=
              Nat.add_le_add (Nat.add_le_add (hdeg_core u hu) (hdeg_core v hv)) (hdeg_W w hw)
          _ = 3 * Δ := by omega
    let used : Finset (Fin (3 * Δ + 1)) := conflicts.image col
    have hused_lt : used.card < (Finset.univ : Finset (Fin (3 * Δ + 1))).card := by
      have h1 : used.card ≤ conflicts.card := Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    have hne_avail : ((Finset.univ : Finset (Fin (3 * Δ + 1))) \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub_u : (Finset.univ : Finset (Fin (3 * Δ + 1))) ⊆ used :=
        Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub_u
      omega
    obtain ⟨c, hc⟩ := hne_avail
    have hc_not_used : c ∉ used := (Finset.mem_sdiff.mp hc).2
    refine ⟨fun p => if p = ℓ then c else col p, ?_⟩
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne hceq x hx₁ hx₂
    rcases Finset.mem_insert.mp hℓ₁ with h1eq | hℓ₁S <;>
      rcases Finset.mem_insert.mp hℓ₂ with h2eq | hℓ₂S
    · exact hne (h1eq.trans h2eq.symm)
    · have hne2 : ℓ₂ ≠ ℓ := fun h => hℓS (h ▸ hℓ₂S)
      rw [h1eq] at hceq hx₁
      simp only [↓reduceIte, hne2] at hceq
      apply hc_not_used
      refine Finset.mem_image.mpr ⟨ℓ₂, ?_, hceq.symm⟩
      exact Finset.mem_filter.mpr ⟨hℓ₂S, x, hx₁, hx₂⟩
    · have hne1 : ℓ₁ ≠ ℓ := fun h => hℓS (h ▸ hℓ₁S)
      rw [h2eq] at hceq hx₂
      simp only [hne1, ↓reduceIte] at hceq
      apply hc_not_used
      refine Finset.mem_image.mpr ⟨ℓ₁, ?_, hceq⟩
      exact Finset.mem_filter.mpr ⟨hℓ₁S, x, hx₂, hx₁⟩
    · have hne1 : ℓ₁ ≠ ℓ := fun h => hℓS (h ▸ hℓ₁S)
      have hne2 : ℓ₂ ≠ ℓ := fun h => hℓS (h ▸ hℓ₂S)
      simp only [hne1, hne2, ↓reduceIte] at hceq
      exact hcol ℓ₁ hℓ₁S ℓ₂ hℓ₂S hne hceq x hx₁ hx₂

open Classical in
/-- **Random link chunking**: a pairwise vertex-disjoint matching `M` of valid links can be
partitioned into `q_split` chunks such that every chunk touches strictly fewer than `α * |B i|`
vertices of every block `B i`, whenever `2 / α ≤ q_split` and the Hoeffding union bound
`k * q_split * exp(-α^2 * N_min / 4) < 1` holds. -/
theorem random_link_chunking {V : Type*} [DecidableEq V] {k : ℕ}
    {B : Fin k → Finset V} {W : Finset V} {M : Finset (List V)}
    {α N_min : ℝ} {q_split : ℕ}
    (hBW : Disjoint (Finset.univ.biUnion B) W)
    (hM_valid : ∀ ℓ ∈ M, IsValidLink B W ℓ)
    (hM_vdisj : ∀ ℓ₁ ∈ M, ∀ ℓ₂ ∈ M, ℓ₁ ≠ ℓ₂ → ∀ x, x ∈ ℓ₁ → x ∉ ℓ₂)
    (hα : 0 < α) (hq : 0 < q_split) (hq_ge : 2 / α ≤ (q_split : ℝ))
    (hN_min : 0 < N_min) (hB_size : ∀ i : Fin k, N_min ≤ ((B i).card : ℝ))
    (hunion : (k : ℝ) * (q_split : ℝ) * Real.exp (-α ^ 2 * N_min / 4) < 1) :
    ∃ chunk : List V → Fin q_split,
      ∀ (i : Fin k) (r : Fin q_split),
        (((M.filter (fun ℓ => chunk ℓ = r)).biUnion (fun ℓ => ℓ.toFinset ∩ B i)).card : ℝ) <
          α * ((B i).card : ℝ) := by
  let P := unifFinProb {ℓ // ℓ ∈ M} q_split hq
  let w : Fin k → {ℓ // ℓ ∈ M} → ℝ := fun i ℓ => ((ℓ.1.toFinset ∩ B i).card : ℝ)
  have hw_nonneg : ∀ i ℓ, 0 ≤ w i ℓ := fun _ _ => Nat.cast_nonneg _
  have hw_le2 : ∀ i ℓ, w i ℓ ≤ 2 := by
    intro i ⟨ℓ, hℓM⟩
    dsimp only [w]
    have hsub : ℓ.toFinset ∩ B i ⊆ {ℓ.head (isValidLink_ne_nil (hM_valid ℓ hℓM)),
        ℓ.getLast (isValidLink_ne_nil (hM_valid ℓ hℓM))} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxℓ, hxBi⟩
      have hxcore : x ∈ Finset.univ.biUnion B := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxBi⟩
      have hend : isEndpoint ℓ x :=
        (isValidLink_mem_core_iff_isEndpoint hBW (hM_valid ℓ hℓM) x).mp ⟨List.mem_toFinset.mp hxℓ, hxcore⟩
      rw [isEndpoint_iff_of_ne_nil (isValidLink_ne_nil (hM_valid ℓ hℓM))] at hend
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hend
    have hcard : (ℓ.toFinset ∩ B i).card ≤ 2 :=
      le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    exact_mod_cast hcard
  have hw_sum_le : ∀ i : Fin k, ∑ ℓ : {ℓ // ℓ ∈ M}, w i ℓ ≤ ((B i).card : ℝ) := by
    intro i
    have hsum_nat : ∑ ℓ ∈ M, (ℓ.toFinset ∩ B i).card ≤ (B i).card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card ?_
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨ℓ, _, hxℓ⟩
        exact (Finset.mem_inter.mp hxℓ).2
      · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hM_vdisj ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne x
          (List.mem_toFinset.mp (Finset.mem_inter.mp hx1).1)
          (List.mem_toFinset.mp (Finset.mem_inter.mp hx2).1)
    have hattach : (∑ ℓ : {ℓ // ℓ ∈ M}, w i ℓ) = ((∑ ℓ ∈ M, (ℓ.toFinset ∩ B i).card : ℕ) : ℝ) := by
      rw [Nat.cast_sum, ← Finset.sum_coe_sort M (fun ℓ => ((ℓ.toFinset ∩ B i).card : ℝ))]
    rw [hattach]
    exact_mod_cast hsum_nat
  let X : Fin k → Fin q_split → {ℓ // ℓ ∈ M} → Fin q_split → ℝ :=
    fun i r ℓ c => if c = r then w i ℓ else 0
  let bad : Fin k × Fin q_split → ({ℓ // ℓ ∈ M} → Fin q_split) → Prop :=
    fun p ω => α * ((B p.1).card : ℝ) ≤ ∑ ℓ : {ℓ // ℓ ∈ M}, X p.1 p.2 ℓ (ω ℓ)
  have hbad_prob : ∀ p : Fin k × Fin q_split,
      P.prob (bad p) ≤ Real.exp (-α ^ 2 * N_min / 4) := by
    rintro ⟨i, r⟩
    have hBi_pos : 0 < ((B i).card : ℝ) := lt_of_lt_of_le hN_min (hB_size i)
    set V_i : ℝ := ∑ ℓ : {ℓ // ℓ ∈ M}, (w i ℓ - 0) ^ 2
    have hV_nonneg : 0 ≤ V_i := Finset.sum_nonneg fun ℓ _ => sq_nonneg _
    rcases eq_or_lt_of_le hV_nonneg with hV0 | hV_pos
    · have hw0 : ∀ ℓ : {ℓ // ℓ ∈ M}, w i ℓ = 0 := by
        intro ℓ
        have hsq0 : (w i ℓ - 0) ^ 2 = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w i j - 0))).mp hV0.symm
          exact this ℓ (Finset.mem_univ ℓ)
        nlinarith
      have hfalse : ∀ ω, ¬ bad (i, r) ω := by
        intro ω hω
        have hsum0 : ∑ ℓ : {ℓ // ℓ ∈ M}, X i r ℓ (ω ℓ) = 0 := by
          refine Finset.sum_eq_zero fun ℓ _ => ?_
          simp [X, hw0 ℓ]
        dsimp only [bad] at hω
        rw [hsum0] at hω
        have : 0 < α * ((B i).card : ℝ) := mul_pos hα hBi_pos
        linarith
      have hprob0 : P.prob (bad (i, r)) ≤ 0 := by
        calc P.prob (bad (i, r))
            ≤ P.prob (fun _ => False) := P.prob_mono hfalse
          _ = 0 := P.prob_false
      exact le_trans hprob0 (le_of_lt (Real.exp_pos _))
    · have hX_bounds : ∀ (ℓ : {ℓ // ℓ ∈ M}) (c : Fin q_split),
          (0 : ℝ) ≤ X i r ℓ c ∧ X i r ℓ c ≤ w i ℓ := by
        intro ℓ c
        dsimp only [X]
        split_ifs
        · exact ⟨hw_nonneg i ℓ, le_rfl⟩
        · exact ⟨le_rfl, hw_nonneg i ℓ⟩
      have hq_posR : (0 : ℝ) < (q_split : ℝ) := Nat.cast_pos.mpr hq
      have hμ_eq : (∑ ℓ : {ℓ // ℓ ∈ M}, ∑ c : Fin q_split, P.pmf ℓ c * X i r ℓ c) =
          (∑ ℓ : {ℓ // ℓ ∈ M}, w i ℓ) / (q_split : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        have hinner : (∑ c : Fin q_split, P.pmf ℓ c * X i r ℓ c) =
            ∑ c : Fin q_split, if c = r then (1 / (q_split : ℝ)) * w i ℓ else 0 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          dsimp only [P, unifFinProb, X]
          split_ifs <;> ring
        rw [hinner, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      have hμ_le : (∑ ℓ : {ℓ // ℓ ∈ M}, ∑ c : Fin q_split, P.pmf ℓ c * X i r ℓ c) ≤
          (α / 2) * ((B i).card : ℝ) := by
        rw [hμ_eq, div_le_iff₀ hq_posR]
        have h1 : 2 ≤ α * (q_split : ℝ) := by
          have := (div_le_iff₀ hα).mp hq_ge
          linarith
        calc ∑ ℓ : {ℓ // ℓ ∈ M}, w i ℓ
            ≤ ((B i).card : ℝ) := hw_sum_le i
          _ = (1 / 2) * 2 * ((B i).card : ℝ) := by ring
          _ ≤ (1 / 2) * (α * (q_split : ℝ)) * ((B i).card : ℝ) := by
              have : (0 : ℝ) ≤ (B i).card := Nat.cast_nonneg _
              nlinarith
          _ = (α / 2) * ((B i).card : ℝ) * (q_split : ℝ) := by ring
      have hV_le : V_i ≤ 2 * ((B i).card : ℝ) := by
        calc V_i = ∑ ℓ : {ℓ // ℓ ∈ M}, (w i ℓ) ^ 2 := by
              refine Finset.sum_congr rfl fun ℓ _ => by ring
          _ ≤ ∑ ℓ : {ℓ // ℓ ∈ M}, 2 * w i ℓ := by
              refine Finset.sum_le_sum fun ℓ _ => ?_
              have h0 := hw_nonneg i ℓ
              have h2 := hw_le2 i ℓ
              nlinarith
          _ = 2 * ∑ ℓ : {ℓ // ℓ ∈ M}, w i ℓ := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * ((B i).card : ℝ) := mul_le_mul_of_nonneg_left (hw_sum_le i) (by norm_num)
      set t : ℝ := (α / 2) * ((B i).card : ℝ)
      have ht_nn : 0 ≤ t := by positivity
      have hhoeff := P.hoeffding_upper (X i r) (fun _ => 0) (w i) hX_bounds ht_nn hV_pos
      dsimp only at hhoeff
      have hmono : P.prob (bad (i, r)) ≤
          P.prob (fun ω =>
            (∑ ℓ : {ℓ // ℓ ∈ M}, ∑ c : Fin q_split, P.pmf ℓ c * X i r ℓ c) + t ≤
              ∑ ℓ : {ℓ // ℓ ∈ M}, X i r ℓ (ω ℓ)) := by
        refine P.prob_mono fun ω hω => ?_
        dsimp only [bad] at hω
        have h2t : t + t = α * ((B i).card : ℝ) := by dsimp only [t]; ring
        linarith [hω, hμ_le, h2t]
      have hexp_le : -2 * t ^ 2 / V_i ≤ -α ^ 2 * N_min / 4 := by
        have hstep1 : α ^ 2 * N_min / 4 ≤ 2 * t ^ 2 / V_i := by
          have hnum : 2 * t ^ 2 = α ^ 2 * ((B i).card : ℝ) ^ 2 / 2 := by dsimp [t]; ring
          rw [hnum, le_div_iff₀ hV_pos]
          have hBi_ge := hB_size i
          have h1 : α ^ 2 * N_min / 4 * V_i ≤ α ^ 2 * N_min / 4 * (2 * ((B i).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hV_le (by positivity)
          have h2 : α ^ 2 * N_min / 4 * (2 * ((B i).card : ℝ)) ≤
              α ^ 2 * ((B i).card : ℝ) ^ 2 / 2 := by
            have : α ^ 2 * N_min * ((B i).card : ℝ) ≤ α ^ 2 * ((B i).card : ℝ) * ((B i).card : ℝ) := by
              gcongr
            linarith
          linarith
        have hneg : -2 * t ^ 2 / V_i = -(2 * t ^ 2 / V_i) := by ring
        linarith
      exact le_trans (le_trans hmono hhoeff) (Real.exp_le_exp.mpr hexp_le)
  have hprob_any : P.prob (fun ω => ∃ p ∈ (Finset.univ : Finset (Fin k × Fin q_split)), bad p ω) < 1 := by
    calc P.prob (fun ω => ∃ p ∈ (Finset.univ : Finset (Fin k × Fin q_split)), bad p ω)
        ≤ ∑ p ∈ (Finset.univ : Finset (Fin k × Fin q_split)), P.prob (bad p) :=
          P.prob_exists_finset_le _ _
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin k × Fin q_split)), Real.exp (-α ^ 2 * N_min / 4) :=
          Finset.sum_le_sum fun p _ => hbad_prob p
      _ = (k : ℝ) * (q_split : ℝ) * Real.exp (-α ^ 2 * N_min / 4) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
      _ < 1 := hunion
  obtain ⟨ω, hω⟩ := P.exists_not_of_prob_lt_one hprob_any
  refine ⟨fun ℓ => if h : ℓ ∈ M then ω ⟨ℓ, h⟩ else ⟨0, hq⟩, ?_⟩
  intro i r
  have hnotbad : ¬ bad (i, r) ω := fun hb => hω ⟨(i, r), Finset.mem_univ _, hb⟩
  dsimp only [bad] at hnotbad
  push Not at hnotbad
  have hcard_eq :
      (((M.filter (fun ℓ => (if h : ℓ ∈ M then ω ⟨ℓ, h⟩ else ⟨0, hq⟩) = r)).biUnion
          (fun ℓ => ℓ.toFinset ∩ B i)).card : ℝ) =
        ∑ ℓ : {ℓ // ℓ ∈ M}, X i r ℓ (ω ℓ) := by
    have hbiu :
        ((M.filter (fun ℓ => (if h : ℓ ∈ M then ω ⟨ℓ, h⟩ else ⟨0, hq⟩) = r)).biUnion
          (fun ℓ => ℓ.toFinset ∩ B i)).card =
        ∑ ℓ ∈ M.filter (fun ℓ => (if h : ℓ ∈ M then ω ⟨ℓ, h⟩ else ⟨0, hq⟩) = r),
          (ℓ.toFinset ∩ B i).card := by
      refine Finset.card_biUnion ?_
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hM_vdisj ℓ₁ (Finset.mem_filter.mp hℓ₁).1 ℓ₂ (Finset.mem_filter.mp hℓ₂).1 hne x
        (List.mem_toFinset.mp (Finset.mem_inter.mp hx1).1)
        (List.mem_toFinset.mp (Finset.mem_inter.mp hx2).1)
    rw [hbiu, Nat.cast_sum, Finset.sum_filter,
      ← Finset.sum_coe_sort M (fun ℓ =>
        if (if h : ℓ ∈ M then ω ⟨ℓ, h⟩ else ⟨0, hq⟩) = r then ((ℓ.toFinset ∩ B i).card : ℝ) else 0)]
    refine Finset.sum_congr rfl fun ⟨ℓ, hℓM⟩ _ => ?_
    simp [X, w, hℓM]
  rw [hcard_eq]
  exact hnotbad

end LinksAndChunking

/- ## Section 4: Parity-Fixing Forest and Minimal Eulerian Closed-Trail Decomposition -/

section ParityAndEulerTrails

/-- Block-degree of block `i : Fin k` in a finite set of cross-block links `E` with endpoint map
`ep : ι → Fin k × Fin k`. -/
def blockDeg {ι : Type*} [DecidableEq ι] {k : ℕ} (E : Finset ι) (ep : ι → Fin k × Fin k)
    (i : Fin k) : ℕ :=
  (E.filter (fun e => (ep e).1 = i)).card + (E.filter (fun e => (ep e).2 = i)).card

lemma blockDeg_empty {ι : Type*} [DecidableEq ι] {k : ℕ} (ep : ι → Fin k × Fin k) (i : Fin k) :
    blockDeg (∅ : Finset ι) ep i = 0 := by
  simp [blockDeg]

lemma blockDeg_singleton {ι : Type*} [DecidableEq ι] {k : ℕ} (e : ι)
    (ep : ι → Fin k × Fin k) (i : Fin k) :
    blockDeg ({e} : Finset ι) ep i =
      (if (ep e).1 = i then 1 else 0) + (if (ep e).2 = i then 1 else 0) := by
  simp only [blockDeg, Finset.filter_singleton]
  split_ifs <;> simp

lemma blockDeg_union_of_disjoint {ι : Type*} [DecidableEq ι] {k : ℕ}
    {E₁ E₂ : Finset ι} (hdisj : Disjoint E₁ E₂) (ep : ι → Fin k × Fin k) (i : Fin k) :
    blockDeg (E₁ ∪ E₂) ep i = blockDeg E₁ ep i + blockDeg E₂ ep i := by
  simp only [blockDeg, Finset.filter_union]
  have hd1 : Disjoint (E₁.filter (fun e => (ep e).1 = i)) (E₂.filter (fun e => (ep e).1 = i)) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hd2 : Disjoint (E₁.filter (fun e => (ep e).2 = i)) (E₂.filter (fun e => (ep e).2 = i)) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
  omega

lemma blockDeg_sdiff_add {ι : Type*} [DecidableEq ι] {k : ℕ}
    {E C : Finset ι} (hCE : C ⊆ E) (ep : ι → Fin k × Fin k) (i : Fin k) :
    blockDeg (E \ C) ep i + blockDeg C ep i = blockDeg E ep i := by
  rw [← blockDeg_union_of_disjoint disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hCE]

lemma blockDeg_eq_filter_or {ι : Type*} [DecidableEq ι] {k : ℕ}
    {E : Finset ι} {ep : ι → Fin k × Fin k}
    (hloopless : ∀ e ∈ E, (ep e).1 ≠ (ep e).2) (i : Fin k) :
    blockDeg E ep i = (E.filter (fun e => (ep e).1 = i ∨ (ep e).2 = i)).card := by
  simp only [blockDeg]
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hloopless e h1.1 (h1.2.trans h2.2.symm)

open Classical in
/-- Degree of a vertex in the simple cycle graph built from a nodup list `S` of length `≥ 3`. -/
private lemma cycleGraph_degree {V : Type*} [Fintype V] [DecidableEq V]
    {S : List V} (hnd : S.Nodup) (hlen : 3 ≤ S.length) (hne : S ≠ []) :
    let E_cyc : Set (Sym2 V) := {e | e ∈ listEdges S} ∪ {s(S.getLast hne, S.head hne)}
    let G := SimpleGraph.fromEdgeSet E_cyc
    G.edgeSet = E_cyc ∧ ∀ x : V, G.degree x = if x ∈ S then 2 else 0 := by
  intro E_cyc G
  have hhead_ne_last : S.head hne ≠ S.getLast hne := by
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    rw [List.head_eq_getElem_zero hne, List.getLast_eq_getElem hne]
    intro hEq
    have hidx := congrArg Fin.val (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨S.length - 1, by omega⟩) hEq)
    dsimp at hidx
    omega
  have hnodiag : ∀ e ∈ E_cyc, ¬ e.IsDiag := by
    intro e he
    rcases he with he | rfl
    · rcases mem_listEdges_iff.mp he with ⟨i, hi, rfl⟩
      rw [Sym2.mk_isDiag_iff]
      intro hEq
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hidx := congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) hEq)
      dsimp at hidx; omega
    · rw [Sym2.mk_isDiag_iff]
      exact hhead_ne_last.symm
  have hG_edgeSet : G.edgeSet = E_cyc := edgeSet_fromEdgeSet_of_nodiag hnodiag
  refine ⟨hG_edgeSet, ?_⟩
  let F_S := SimpleGraph.fromEdgeSet {e | e ∈ listEdges S}
  let K_cl := SimpleGraph.fromEdgeSet ({s(S.getLast hne, S.head hne)} : Set (Sym2 V))
  have hF_edge : F_S.edgeSet = {e | e ∈ listEdges S} :=
    edgeSet_fromEdgeSet_of_nodiag fun e he => hnodiag e (Or.inl he)
  have hK_edge : K_cl.edgeSet = {s(S.getLast hne, S.head hne)} :=
    edgeSet_fromEdgeSet_of_nodiag fun e he => hnodiag e (Or.inr he)
  have hclose_not_in : s(S.getLast hne, S.head hne) ∉ listEdges S := by
    intro hmem
    rcases mem_listEdges_iff.mp hmem with ⟨i, hi, hpair⟩
    rw [List.head_eq_getElem_zero hne, List.getLast_eq_getElem hne, Sym2.eq_iff] at hpair
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    rcases hpair with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have h1 := congrArg Fin.val (hinj (a₁ := ⟨S.length - 1, by omega⟩) (a₂ := ⟨i, by omega⟩) hA)
      dsimp at h1; omega
    · have h1 := congrArg Fin.val (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨i, by omega⟩) hB)
      have h2 := congrArg Fin.val (hinj (a₁ := ⟨S.length - 1, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) hA)
      dsimp at h1 h2; omega
  have hdisj : Disjoint F_S K_cl := by
    refine disjoint_iff_forall_not_adj.mpr fun a b h1 h2 => ?_
    have h1' : s(a, b) ∈ F_S.edgeSet := h1
    have h2' : s(a, b) ∈ K_cl.edgeSet := h2
    rw [hF_edge] at h1'
    rw [hK_edge, Set.mem_singleton_iff] at h2'
    exact hclose_not_in (h2' ▸ h1')
  have hG_eq : G = F_S ⊔ K_cl := by
    apply SimpleGraph.edgeSet_inj.mp
    rw [edgeSet_sup, hG_edgeSet, hF_edge, hK_edge]
  have hPD : IsPathDecomp F_S {S} := by
    refine ⟨?_, by simp, ?_⟩
    · intro p hp
      rw [Finset.mem_singleton.mp hp]
      refine ⟨by omega, hnd, ?_⟩
      rw [isChain_iff_listEdges_subset]
      intro e he
      rw [hF_edge]
      exact he
    · ext e
      simp [hF_edge]
  have hK_deg : ∀ x : V, K_cl.degree x = if x = S.head hne ∨ x = S.getLast hne then 1 else 0 := by
    intro x
    have hnbr : K_cl.neighborFinset x =
        if x = S.head hne then {S.getLast hne}
        else if x = S.getLast hne then {S.head hne} else ∅ := by
      ext y
      simp only [mem_neighborFinset, ← mem_edgeSet, hK_edge, Set.mem_singleton_iff, Sym2.eq_iff]
      split_ifs with h1 h2
      · subst h1
        simp only [Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun ha => False.elim (hhead_ne_last ha.1)) (fun hb => hb.2),
          fun hy => Or.inr ⟨trivial, hy⟩⟩
      · subst h2
        simp only [Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun ha => ha.2) (fun hb => False.elim (hhead_ne_last hb.1.symm)),
          fun hy => Or.inl ⟨trivial, hy⟩⟩
      · simp only [Finset.notMem_empty, iff_false, not_or, not_and]
        exact ⟨fun h _ => h2 h, fun h _ => h1 h⟩
    simp only [SimpleGraph.degree, hnbr]
    split_ifs <;> simp_all
  intro x
  have hG_deg_eq : G.degree x = (F_S ⊔ K_cl).degree x := by
    simp only [SimpleGraph.degree]
    congr 1
    ext y
    simp only [mem_neighborFinset, hG_eq]
  have hF_deg_eq : F_S.degree x = endMult {S} x +
      2 * (({S} : Finset (List V)).filter (fun p => x ∈ p ∧ ¬ isEndpoint p x)).card := by
    convert degree_eq_endMult_add_twice_internal hPD x
  rw [hG_deg_eq, degree_sup_of_disjoint x hdisj, hF_deg_eq, hK_deg x]
  simp only [endMult, Finset.filter_singleton, isEndpoint_iff_of_ne_nil hne]
  by_cases hxh : x = S.head hne ∨ x = S.getLast hne
  · have hxS : x ∈ S := by
      rcases hxh with rfl | rfl
      · exact List.head_mem hne
      · exact List.getLast_mem hne
    simp [hxh, hxS]
  · by_cases hxS : x ∈ S
    · simp [hxh, hxS]
    · simp [hxh, hxS]

open Classical in
/-- Any nonempty set `D` of loopless links supported on `U ⊆ Fin k` with `|U| ≤ |D|` contains a
nonempty subset `C ⊆ D` in which every block has even degree. -/
private lemma exists_nonempty_even_subset_of_card_ge {ι : Type*} [DecidableEq ι] {k : ℕ}
    (U : Finset (Fin k)) (D : Finset ι) (ep : ι → Fin k × Fin k)
    (hloopless : ∀ e ∈ D, (ep e).1 ≠ (ep e).2)
    (hsupp : ∀ e ∈ D, (ep e).1 ∈ U ∧ (ep e).2 ∈ U)
    (hcard : U.card ≤ D.card)
    (hD_ne : D.Nonempty) :
    ∃ C ⊆ D, C.Nonempty ∧ ∀ i : Fin k, Even (blockDeg C ep i) := by
  induction hn : U.card using Nat.strong_induction_on generalizing U D with
  | h n ih =>
    have hU_ge2 : 2 ≤ U.card := by
      obtain ⟨e₀, he₀⟩ := hD_ne
      have h1 := (hsupp e₀ he₀).1
      have h2 := (hsupp e₀ he₀).2
      have hne := hloopless e₀ he₀
      have hpair : ({(ep e₀).1, (ep e₀).2} : Finset (Fin k)) ⊆ U := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h1
        · exact Finset.mem_singleton.mp hx ▸ h2
      have hpc : ({(ep e₀).1, (ep e₀).2} : Finset (Fin k)).card = 2 :=
        Finset.card_pair hne
      exact hpc ▸ Finset.card_le_card hpair
    by_cases hlow : ∃ u ∈ U, blockDeg D ep u ≤ 1
    · rcases hlow with ⟨u, huU, hdu⟩
      let U' : Finset (Fin k) := U.erase u
      let D' : Finset ι := D.filter (fun e => (ep e).1 ≠ u ∧ (ep e).2 ≠ u)
      have hU'_card : U'.card = U.card - 1 := Finset.card_erase_of_mem huU
      have hrem_eq : D \ D' = D.filter (fun e => (ep e).1 = u ∨ (ep e).2 = u) := by
        ext e
        simp only [D', Finset.mem_sdiff, Finset.mem_filter]
        tauto
      have hrem_card : (D \ D').card ≤ 1 := by
        rw [hrem_eq, ← blockDeg_eq_filter_or hloopless u]
        exact hdu
      have hD'_sub : D' ⊆ D := Finset.filter_subset _ _
      have hD_split : D'.card + (D \ D').card = D.card := by
        rw [add_comm, ← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
          Finset.sdiff_union_of_subset hD'_sub]
      have hcard' : U'.card ≤ D'.card := by omega
      have hD'_ne : D'.Nonempty := by
        rw [← Finset.card_pos]; omega
      have hsupp' : ∀ e ∈ D', (ep e).1 ∈ U' ∧ (ep e).2 ∈ U' := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heD, h1, h2⟩
        exact ⟨Finset.mem_erase.mpr ⟨h1, (hsupp e heD).1⟩,
          Finset.mem_erase.mpr ⟨h2, (hsupp e heD).2⟩⟩
      obtain ⟨C, hCD', hCne, hCeven⟩ := ih U'.card (by omega) U' D'
        (fun e he => hloopless e (hD'_sub he)) hsupp' hcard' hD'_ne rfl
      exact ⟨C, hCD'.trans hD'_sub, hCne, hCeven⟩
    · push Not at hlow
      -- Every u ∈ U has blockDeg D ep u ≥ 2.
      by_cases hpar : ∃ e₁ ∈ D, ∃ e₂ ∈ D, e₁ ≠ e₂ ∧
          s((ep e₁).1, (ep e₁).2) = s((ep e₂).1, (ep e₂).2)
      · rcases hpar with ⟨e₁, he₁, e₂, he₂, hne12, hsym⟩
        refine ⟨{e₁, e₂}, ?_, ⟨e₁, Finset.mem_insert_self _ _⟩, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | he
          · exact he₁
          · exact Finset.mem_singleton.mp he ▸ he₂
        · intro i
          have hdisj : Disjoint ({e₁} : Finset ι) {e₂} := Finset.disjoint_singleton.mpr hne12
          have hpair : ({e₁, e₂} : Finset ι) = {e₁} ∪ {e₂} := rfl
          rw [hpair, blockDeg_union_of_disjoint hdisj]
          have heq_deg : blockDeg ({e₁} : Finset ι) ep i = blockDeg ({e₂} : Finset ι) ep i := by
            rw [blockDeg_singleton, blockDeg_singleton]
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · rw [hA, hB]
            · rw [hA, hB]; omega
          rw [heq_deg]
          exact ⟨blockDeg ({e₂} : Finset ι) ep i, by omega⟩
      · -- No parallel edges: simple graph on U with min degree ≥ 2.
        push Not at hpar
        let adj : Fin k → Fin k → Prop :=
          fun a b => ∃ e ∈ D, s((ep e).1, (ep e).2) = s(a, b)
        have hadj_symm : ∀ a b, adj a b → adj b a := by
          intro a b ⟨e, he, h⟩
          exact ⟨e, he, h.trans Sym2.eq_swap⟩
        have hadj_ne : ∀ a b, adj a b → a ≠ b := by
          intro a b ⟨e, he, h⟩ hab
          subst hab
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hloopless e he (h1.trans h2.symm)
          · exact hloopless e he (h1.trans h2.symm)
        have hadj_mem : ∀ a b, adj a b → a ∈ U ∧ b ∈ U := by
          intro a b ⟨e, he, h⟩
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ (hsupp e he).1, h2 ▸ (hsupp e he).2⟩
          · exact ⟨h2 ▸ (hsupp e he).2, h1 ▸ (hsupp e he).1⟩
        have hnbr_ge2 : ∀ u ∈ U, 2 ≤ (U.filter (fun v => adj u v)).card := by
          intro u huU
          let inc := D.filter (fun e => (ep e).1 = u ∨ (ep e).2 = u)
          have hinc_card : inc.card = blockDeg D ep u := (blockDeg_eq_filter_or hloopless u).symm
          let f : ι → Fin k := fun e => if (ep e).1 = u then (ep e).2 else (ep e).1
          have hf_maps : ∀ e ∈ inc, f e ∈ U.filter (fun v => adj u v) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heD, h1 | h2⟩
            · refine Finset.mem_filter.mpr ⟨?_, e, heD, ?_⟩
              · simp [f, h1, (hsupp e heD).2]
              · simp [f, h1]
            · have h1ne : (ep e).1 ≠ u := fun h => hloopless e heD (h.trans h2.symm)
              refine Finset.mem_filter.mpr ⟨?_, e, heD, ?_⟩
              · simp [f, h1ne, (hsupp e heD).1]
              · simp [f, h1ne, h2, Sym2.eq_swap]
          have hf_inj : Set.InjOn f (inc : Set ι) := by
            intro e₁ he₁ e₂ he₂ hfeq
            by_contra hne
            apply hpar e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne
            have hs1 : s((ep e₁).1, (ep e₁).2) = s(u, f e₁) := by
              rcases (Finset.mem_filter.mp he₁).2 with h1 | h2
              · simp [f, h1]
              · have h1ne : (ep e₁).1 ≠ u :=
                  fun h => hloopless e₁ (Finset.mem_filter.mp he₁).1 (h.trans h2.symm)
                simp [f, h1ne, h2, Sym2.eq_swap]
            have hs2 : s((ep e₂).1, (ep e₂).2) = s(u, f e₂) := by
              rcases (Finset.mem_filter.mp he₂).2 with h1 | h2
              · simp [f, h1]
              · have h1ne : (ep e₂).1 ≠ u :=
                  fun h => hloopless e₂ (Finset.mem_filter.mp he₂).1 (h.trans h2.symm)
                simp [f, h1ne, h2, Sym2.eq_swap]
            rw [hs1, hs2, hfeq]
          have hle : inc.card ≤ (U.filter (fun v => adj u v)).card :=
            Finset.card_le_card_of_injOn f hf_maps hf_inj
          have hge2 := hlow u huU
          omega
        -- Take a maximum-length nodup chain in U.
        let valid : List (Fin k) → Prop :=
          fun L => L ≠ [] ∧ L.Nodup ∧ L.IsChain adj ∧ ∀ x ∈ L, x ∈ U
        have hex_len : ∃ m, ∃ L, valid L ∧ L.length = m := by
          obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
          exact ⟨1, [u₀], ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _,
            fun x hx => List.mem_singleton.mp hx ▸ hu₀⟩, rfl⟩
        have hlen_le : ∀ L, valid L → L.length ≤ U.card := by
          intro L ⟨_, hnd, _, hU⟩
          calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
            _ ≤ U.card := Finset.card_le_card (fun x hx => hU x (List.mem_toFinset.mp hx))
        let m_max := Nat.findGreatest (fun m => ∃ L, valid L ∧ L.length = m) U.card
        have hm_spec : ∃ L, valid L ∧ L.length = m_max := by
          obtain ⟨m₀, L₀, hL₀, hm₀⟩ := hex_len
          have hm0_le : m₀ ≤ U.card := hm₀ ▸ hlen_le L₀ hL₀
          exact Nat.findGreatest_spec (P := fun m => ∃ L, valid L ∧ L.length = m) (m := m₀)
            hm0_le ⟨L₀, hL₀, hm₀⟩
        have hm_max : ∀ L, valid L → L.length ≤ m_max := by
          intro L hL
          exact Nat.le_findGreatest (hlen_le L hL) ⟨L, hL, rfl⟩
        obtain ⟨L, ⟨hL_ne, hL_nd, hL_ch, hL_U⟩, hL_len_eq⟩ := hm_spec
        let v := L.getLast hL_ne
        have hvU : v ∈ U := hL_U v (List.getLast_mem hL_ne)
        have hL_ge2 : 2 ≤ L.length := by
          by_contra hlt
          have hlen1 : L.length = 1 := by
            have : 0 < L.length := List.length_pos_iff.mpr hL_ne
            omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp
            (show 0 < (U.filter (fun w => adj v w)).card by have := hnbr_ge2 v hvU; omega)
          rcases Finset.mem_filter.mp hw with ⟨hwU, hvw⟩
          have hL_eq : L = [v] := by
            cases L with
            | nil => exact False.elim (hL_ne rfl)
            | cons a t =>
              cases t with
              | nil => simp [v]
              | cons _ _ => simp at hlen1
          have hvalid2 : valid [v, w] := by
            refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
            · simp [hadj_ne v w hvw]
            · simp [hvw]
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hvU
              · exact List.mem_singleton.mp hx ▸ hwU
          have hle := hm_max [v, w] hvalid2
          simp at hle
          omega
        let p := L[L.length - 2]'(by omega)
        have hnbr_gt1 : 1 ≤ ((U.filter (fun w => adj v w)).erase p).card := by
          have h1 := hnbr_ge2 v hvU
          have h2 := Finset.card_erase_le (s := U.filter (fun w => adj v w)) (a := p)
          by_cases hp : p ∈ U.filter (fun w => adj v w)
          · rw [Finset.card_erase_of_mem hp]; omega
          · rw [Finset.erase_eq_of_notMem hp]; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((U.filter (fun w => adj v w)).erase p).card)
        have hw_ne_p : w ≠ p := (Finset.mem_erase.mp hw).1
        rcases Finset.mem_filter.mp (Finset.mem_erase.mp hw).2 with ⟨hwU, hvw⟩
        have hw_in_L : w ∈ L := by
          by_contra hw_not
          have hvalid_ext : valid (L ++ [w]) := by
            refine ⟨by simp, ?_, ?_, ?_⟩
            · rw [List.nodup_append]
              refine ⟨hL_nd, List.nodup_singleton w, fun x hx y hy hxy => ?_⟩
              rw [List.mem_singleton.mp hy] at hxy
              exact hw_not (hxy ▸ hx)
            · rw [List.isChain_append]
              refine ⟨hL_ch, List.isChain_singleton w, fun x hx y hy => ?_⟩
              rw [List.getLast?_eq_some_getLast hL_ne, Option.mem_def, Option.some.injEq] at hx
              rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
              rw [← hx, ← hy]
              exact hvw
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hL_U x hx
              · exact List.mem_singleton.mp hx ▸ hwU
          have hle := hm_max (L ++ [w]) hvalid_ext
          simp at hle
          omega
        obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hw_in_L
        have hj_ne_last : j ≠ L.length - 1 := by
          intro hEq
          have hv_eq : v = L[L.length - 1]'(by omega) := List.getLast_eq_getElem hL_ne
          have hvw_eq : v = w := by rw [hv_eq, ← hj_eq]; congr 1; exact hEq.symm
          exact hadj_ne v w hvw hvw_eq
        have hj_ne_pred : j ≠ L.length - 2 := by
          intro hEq
          apply hw_ne_p
          rw [← hj_eq]; dsimp only [p]; congr 1
        have hj_le : j + 2 ≤ L.length - 1 := by omega
        let S : List (Fin k) := L.drop j
        have hS_len : 3 ≤ S.length := by simp [S]; omega
        have hS_ne : S ≠ [] := by intro h; rw [h] at hS_len; simp at hS_len
        have hS_nd : S.Nodup := hL_nd.sublist (List.drop_sublist j L)
        have hS_ch : S.IsChain adj := by
          have hsplit := List.take_append_drop j L
          rw [← hsplit, List.isChain_append] at hL_ch
          exact hL_ch.2.1
        have hS_head : S.head hS_ne = w := by
          rw [List.head_eq_getElem_zero hS_ne]
          simp [S, hj_eq]
        have hS_last : S.getLast hS_ne = v := by
          dsimp only [v]
          rw [List.getLast_eq_getElem hS_ne, List.getLast_eq_getElem hL_ne]
          simp only [S, List.getElem_drop, List.length_drop]
          congr 1; omega
        let E_cyc : Set (Sym2 (Fin k)) := {e | e ∈ listEdges S} ∪ {s(S.getLast hS_ne, S.head hS_ne)}
        let G_S := SimpleGraph.fromEdgeSet E_cyc
        obtain ⟨hGS_edge, hGS_deg⟩ := cycleGraph_degree hS_nd hS_len hS_ne
        have hE_cyc_adj : ∀ a b : Fin k, G_S.Adj a b → adj a b := by
          intro a b hab
          have he : s(a, b) ∈ G_S.edgeSet := hab
          rw [hGS_edge] at he
          rcases he with he | he
          · rcases mem_listEdges_iff.mp he with ⟨t, ht, hpair⟩
            have hchain := List.isChain_iff_getElem.mp hS_ch t ht
            rw [Sym2.eq_iff] at hpair
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hchain
            · exact hadj_symm _ _ hchain
          · rw [Set.mem_singleton_iff, hS_last, hS_head, Sym2.eq_iff] at he
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hvw
            · exact hadj_symm _ _ hvw
        let C : Finset ι := D.filter (fun e => s((ep e).1, (ep e).2) ∈ G_S.edgeFinset)
        have hC_deg : ∀ i : Fin k, blockDeg C ep i = G_S.degree i := by
          intro i
          rw [blockDeg_eq_filter_or (fun e he => hloopless e (Finset.mem_filter.mp he).1) i]
          simp only [SimpleGraph.degree]
          let f : ι → Fin k := fun e => if (ep e).1 = i then (ep e).2 else (ep e).1
          refine Finset.card_bij (fun e _ => f e) ?_ ?_ ?_
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heC, h1 | h2⟩
            · rcases Finset.mem_filter.mp heC with ⟨_, heG⟩
              rw [mem_edgeFinset] at heG
              rw [mem_neighborFinset]
              simpa [f, h1] using heG
            · rcases Finset.mem_filter.mp heC with ⟨heD, heG⟩
              have h1ne : (ep e).1 ≠ i := fun h => hloopless e heD (h.trans h2.symm)
              rw [mem_edgeFinset] at heG
              rw [mem_neighborFinset]
              have : G_S.Adj (ep e).1 i := h2 ▸ heG
              simpa [f, h1ne] using this.symm
          · intro e₁ he₁ e₂ he₂ hfeq
            by_contra hne
            have h1C := (Finset.mem_filter.mp he₁).1
            have h2C := (Finset.mem_filter.mp he₂).1
            have h1D := (Finset.mem_filter.mp h1C).1
            have h2D := (Finset.mem_filter.mp h2C).1
            apply hpar e₁ h1D e₂ h2D hne
            have hs1 : s((ep e₁).1, (ep e₁).2) = s(i, f e₁) := by
              rcases (Finset.mem_filter.mp he₁).2 with h1 | h2
              · simp [f, h1]
              · have h1ne : (ep e₁).1 ≠ i := fun h => hloopless e₁ h1D (h.trans h2.symm)
                simp [f, h1ne, h2, Sym2.eq_swap]
            have hs2 : s((ep e₂).1, (ep e₂).2) = s(i, f e₂) := by
              rcases (Finset.mem_filter.mp he₂).2 with h1 | h2
              · simp [f, h1]
              · have h1ne : (ep e₂).1 ≠ i := fun h => hloopless e₂ h2D (h.trans h2.symm)
                simp [f, h1ne, h2, Sym2.eq_swap]
            rw [hs1, hs2, hfeq]
          · intro y hy
            rw [mem_neighborFinset] at hy
            obtain ⟨e, heD, he_eq⟩ := hE_cyc_adj i y hy
            refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heD, ?_⟩, ?_⟩, ?_⟩
            · rw [mem_edgeFinset, he_eq]; exact hy
            · rw [Sym2.eq_iff] at he_eq
              rcases he_eq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Or.inl h1
              · exact Or.inr h2
            · rw [Sym2.eq_iff] at he_eq
              rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp [f, h1, h2]
              · have h1ne : (ep e).1 ≠ i := fun h => hloopless e heD (h.trans h2.symm)
                dsimp only [f]
                rw [if_neg h1ne, h1]
        refine ⟨C, Finset.filter_subset _ _, ?_, ?_⟩
        · have hpos : 0 < blockDeg C ep w := by
            rw [hC_deg w, hGS_deg w]
            have hwS : w ∈ S := hS_head ▸ List.head_mem hS_ne
            simp [hwS]
          rw [blockDeg_eq_filter_or (fun e he => hloopless e (Finset.mem_filter.mp he).1) w] at hpos
          obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
          exact ⟨e, (Finset.mem_filter.mp he).1⟩
        · intro i
          rw [hC_deg i, hGS_deg i]
          split_ifs
          · exact ⟨1, rfl⟩
          · exact ⟨0, rfl⟩

open Classical in
/-- **Minimal parity-fixing forest**: for any finite set of loopless cross-block links `E` on
`Fin k`, there exists a subset `D ⊆ E` of cardinality at most `k` (strictly `< k` if `0 < k`)
such that every block `i : Fin k` has even degree in `E \ D`. -/
theorem exists_parity_fixing_forest {ι : Type*} [DecidableEq ι] {k : ℕ}
    (E : Finset ι) (ep : ι → Fin k × Fin k)
    (hloopless : ∀ e ∈ E, (ep e).1 ≠ (ep e).2) :
    ∃ D ⊆ E, D.card ≤ k ∧ (0 < k → D.card < k) ∧
      ∀ i : Fin k, Even (blockDeg (E \ D) ep i) := by
  let good : Finset ι → Prop := fun D => D ⊆ E ∧ ∀ i : Fin k, Even (blockDeg (E \ D) ep i)
  have hex : ∃ n, ∃ D, good D ∧ D.card = n :=
    ⟨E.card, E, ⟨Finset.Subset.rfl, fun i => by simp [blockDeg]⟩, rfl⟩
  let m := Nat.find hex
  obtain ⟨D, ⟨hDE, hDeven⟩, hDcard⟩ := Nat.find_spec hex
  have hmin : ∀ D', good D' → D.card ≤ D'.card := by
    intro D' hD'
    rw [hDcard]
    exact Nat.find_min' hex ⟨D', hD', rfl⟩
  have hlt_or_zero : D.card ≤ k ∧ (0 < k → D.card < k) := by
    by_cases hk : k = 0
    · subst hk
      have hD0 : D = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        exact Fin.elim0 (ep e).1
      simp [hD0]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      suffices hlt : D.card < k by exact ⟨le_of_lt hlt, fun _ => hlt⟩
      by_contra hge
      push Not at hge
      have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
      have hUcard : (Finset.univ : Finset (Fin k)).card ≤ D.card := by simp; omega
      obtain ⟨C, hCD, hCne, hCeven⟩ := exists_nonempty_even_subset_of_card_ge
        Finset.univ D ep (fun e he => hloopless e (hDE he))
        (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩) hUcard hD_ne
      let D' := D \ C
      have hD'_good : good D' := by
        refine ⟨Finset.sdiff_subset.trans hDE, fun i => ?_⟩
        have hEq : E \ D' = (E \ D) ∪ C := by
          ext e
          simp only [D', Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨heE, hnot⟩
            by_cases heD : e ∈ D
            · exact Or.inr (by tauto)
            · exact Or.inl ⟨heE, heD⟩
          · rintro (⟨heE, heD⟩ | heC)
            · exact ⟨heE, fun h => heD h.1⟩
            · exact ⟨hDE (hCD heC), fun h => h.2 heC⟩
        have hdisj : Disjoint (E \ D) C := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          exact (Finset.mem_sdiff.mp he1).2 (hCD he2)
        rw [hEq, blockDeg_union_of_disjoint hdisj]
        exact (hDeven i).add (hCeven i)
      have hlt' : D'.card < D.card := by
        have hsplit : D'.card + C.card = D.card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
            Finset.sdiff_union_of_subset hCD]
        have hCpos : 0 < C.card := Finset.card_pos.mpr hCne
        omega
      have hge' := hmin D' hD'_good
      omega
  exact ⟨D, hDE, hlt_or_zero.1, hlt_or_zero.2, hDeven⟩

/-- Start block of an oriented cross-block link `(e, dir)`. -/
def orientSrc {ι : Type*} {k : ℕ} (ep : ι → Fin k × Fin k) (o : ι × Bool) : Fin k :=
  if o.2 then (ep o.1).1 else (ep o.1).2

/-- End block of an oriented cross-block link `(e, dir)`. -/
def orientDst {ι : Type*} {k : ℕ} (ep : ι → Fin k × Fin k) (o : ι × Bool) : Fin k :=
  if o.2 then (ep o.1).2 else (ep o.1).1

/-- A nonempty closed Eulerian trail of distinct oriented links in `Fin k`. -/
def IsClosedTrail {ι : Type*} {k : ℕ} (ep : ι → Fin k × Fin k) (t : List (ι × Bool)) : Prop :=
  t ≠ [] ∧
  (t.map Prod.fst).Nodup ∧
  t.IsChain (fun o₁ o₂ => orientDst ep o₁ = orientSrc ep o₂) ∧
  ∀ h : t ≠ [], orientDst ep (t.getLast h) = orientSrc ep (t.head h)

/-- A link-disjoint decomposition of `E` into nonempty closed trails. -/
def IsClosedTrailDecomp {ι : Type*} [DecidableEq ι] {k : ℕ}
    (E : Finset ι) (ep : ι → Fin k × Fin k) (𝒯 : List (List (ι × Bool))) : Prop :=
  (∀ t ∈ 𝒯, IsClosedTrail ep t) ∧
  ((𝒯.flatten).map Prod.fst).Nodup ∧
  ((𝒯.flatten).map Prod.fst).toFinset = E

private lemma trail_blockDeg_mod_two {ι : Type*} [DecidableEq ι] {k : ℕ}
    (ep : ι → Fin k × Fin k) :
    ∀ (p : List (ι × Bool)) (hp : p ≠ []),
      (p.map Prod.fst).Nodup →
      (∀ o ∈ p, (ep o.1).1 ≠ (ep o.1).2) →
      p.IsChain (fun o₁ o₂ => orientDst ep o₁ = orientSrc ep o₂) →
      ∀ x : Fin k,
        blockDeg (p.map Prod.fst).toFinset ep x % 2 =
          ((if x = orientSrc ep (p.head hp) then 1 else 0) +
           (if x = orientDst ep (p.getLast hp) then 1 else 0)) % 2 := by
  intro p
  induction p with
  | nil => intro hp; exact False.elim (hp rfl)
  | cons o₁ t ih =>
    intro _ hnd hloop hch x
    cases t with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, blockDeg_singleton, List.head_cons, List.getLast_singleton]
      cases hdir : o₁.2 <;> simp [orientSrc, orientDst, hdir, eq_comm]
      omega
    | cons o₂ t' =>
      have ht_ne : o₂ :: t' ≠ [] := List.cons_ne_nil _ _
      rw [List.map_cons, List.nodup_cons] at hnd
      rw [List.isChain_cons_cons] at hch
      have ih' := ih ht_ne hnd.2 (fun o ho => hloop o (List.mem_cons_of_mem _ ho)) hch.2 x
      have hdisj : Disjoint ({o₁.1} : Finset ι) ((o₂ :: t').map Prod.fst).toFinset := by
        rw [Finset.disjoint_singleton_left, List.mem_toFinset]
        exact hnd.1
      have hto : ((o₁ :: o₂ :: t').map Prod.fst).toFinset =
          {o₁.1} ∪ ((o₂ :: t').map Prod.fst).toFinset := by
        ext e; simp; tauto
      rw [hto, blockDeg_union_of_disjoint hdisj, blockDeg_singleton]
      have ho1_eq :
          (if (ep o₁.1).1 = x then 1 else 0) + (if (ep o₁.1).2 = x then 1 else 0) =
          (if x = orientSrc ep o₁ then 1 else 0) + (if x = orientDst ep o₁ then 1 else 0) := by
        cases hdir : o₁.2 <;> simp [orientSrc, orientDst, hdir, eq_comm]
        omega
      rw [ho1_eq]
      have hmid : orientDst ep o₁ = orientSrc ep ((o₂ :: t').head ht_ne) := hch.1
      have hlast : (o₁ :: o₂ :: t').getLast (List.cons_ne_nil _ _) = (o₂ :: t').getLast ht_ne :=
        List.getLast_cons ht_ne
      simp only [List.head_cons, hlast]
      rw [hmid]
      by_cases h1 : x = orientSrc ep o₁ <;>
        by_cases h2 : x = orientSrc ep ((o₂ :: t').head ht_ne) <;>
        by_cases h3 : x = orientDst ep ((o₂ :: t').getLast ht_ne) <;>
        simp only [h1, h2, h3, ↓reduceIte] at ih' ⊢ <;> omega

private lemma isClosedTrail_rotate {ι : Type*} {k : ℕ} {ep : ι → Fin k × Fin k}
    {t : List (ι × Bool)} (ht : IsClosedTrail ep t) {j : ℕ} (hj : j < t.length) :
    IsClosedTrail ep (t.rotate j) ∧
    (t.rotate j).head (by simp [ht.1]) = t[j] := by
  rcases ht with ⟨ht_ne, ht_nd, ht_ch, ht_close⟩
  have hrot_eq : t.rotate j = t.drop j ++ t.take j := by
    rw [List.rotate_eq_drop_append_take (le_of_lt hj)]
  have hrot_ne : t.rotate j ≠ [] := by simp [ht_ne]
  have hdrop_ne : t.drop j ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have hhead : (t.rotate j).head hrot_ne = t[j] := by
    rw [List.head_eq_getElem_zero hrot_ne]
    simp [List.getElem_rotate, Nat.mod_eq_of_lt hj]
  refine ⟨⟨hrot_ne, ?_, ?_, ?_⟩, hhead⟩
  · exact ((List.rotate_perm t j).map Prod.fst).nodup_iff.mpr ht_nd
  · rw [hrot_eq, List.isChain_append]
    have hsplit : t.take j ++ t.drop j = t := List.take_append_drop j t
    have hch_split := List.isChain_append.mp (hsplit ▸ ht_ch)
    refine ⟨hch_split.2.1, hch_split.1, fun x hx y hy => ?_⟩
    have htake_ne : t.take j ≠ [] := by
      intro hnil; rw [hnil] at hy; simp at hy
    rw [List.getLast?_eq_some_getLast hdrop_ne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head htake_ne, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]
    have h1 : (t.drop j).getLast hdrop_ne = t.getLast ht_ne := by
      rw [List.getLast_eq_getElem hdrop_ne, List.getLast_eq_getElem ht_ne, List.getElem_drop]
      congr 1; simp; omega
    have h2 : (t.take j).head htake_ne = t.head ht_ne := by
      rw [List.head_eq_getElem_zero htake_ne, List.head_eq_getElem_zero ht_ne, List.getElem_take]
    rw [h1, h2]
    exact ht_close ht_ne
  · intro hne
    rw [hhead]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [List.rotate_zero]
      rw [← List.head_eq_getElem_zero ht_ne]
      exact ht_close ht_ne
    · have htake_ne : t.take j ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [List.length_take, Nat.min_eq_left (le_of_lt hj), List.length_nil] at this
        omega
      have hlast : (t.rotate j).getLast hne = t[j - 1]'(by omega) := by
        simp only [hrot_eq]
        rw [List.getLast_append_of_ne_nil _ htake_ne, List.getLast_eq_getElem htake_ne,
          List.getElem_take]
        congr 1
        simp only [List.length_take]
        omega
      rw [hlast]
      have hch_get := List.isChain_iff_getElem.mp ht_ch (j - 1) (by omega)
      have hidx : j - 1 + 1 = j := by omega
      simpa [hidx] using hch_get

private lemma list_split_two_indices {α : Type*} (L : List α) {a b : ℕ}
    (hab : a < b) (hb : b < L.length) :
    ∃ L₁ L₂ L₃ : List α,
      L = L₁ ++ L[a] :: (L₂ ++ L[b] :: L₃) := by
  have ha : a < L.length := lt_trans hab hb
  have h1 : L = L.take a ++ L[a] :: L.drop (a + 1) := by
    have h := (List.take_append_drop a L).symm
    rw [List.drop_eq_getElem_cons ha] at h
    exact h
  let R := L.drop (a + 1)
  have hba : b - (a + 1) < R.length := by simp [R]; omega
  have hR : R = R.take (b - (a + 1)) ++ R[b - (a + 1)] :: R.drop (b - (a + 1) + 1) := by
    have h := (List.take_append_drop (b - (a + 1)) R).symm
    rw [List.drop_eq_getElem_cons hba] at h
    exact h
  have hRb : R[b - (a + 1)] = L[b] := by
    simp only [R, List.getElem_drop]
    congr 1; omega
  rw [hRb] at hR
  exact ⟨L.take a, R.take (b - (a + 1)), R.drop (b - (a + 1) + 1),
    h1.trans (congrArg (L.take a ++ L[a] :: ·) hR)⟩

open Classical in
/-- **Minimal Eulerian closed-trail decomposition**: any finite set `E` of loopless cross-block
links in which every block `i : Fin k` has even degree decomposes into at most `k` link-disjoint
nonempty closed trails. -/
theorem exists_euler_trail_decomp {ι : Type*} [DecidableEq ι] {k : ℕ}
    (E : Finset ι) (ep : ι → Fin k × Fin k)
    (hloopless : ∀ e ∈ E, (ep e).1 ≠ (ep e).2)
    (heven : ∀ i : Fin k, Even (blockDeg E ep i)) :
    ∃ 𝒯 : List (List (ι × Bool)),
      IsClosedTrailDecomp E ep 𝒯 ∧ 𝒯.length ≤ k := by
  -- Step 1: Existence of SOME closed-trail decomposition by strong induction on E.card.
  have hex_decomp : ∀ (S : Finset ι),
      (∀ e ∈ S, (ep e).1 ≠ (ep e).2) →
      (∀ i : Fin k, Even (blockDeg S ep i)) →
      ∃ 𝒯 : List (List (ι × Bool)), IsClosedTrailDecomp S ep 𝒯 := by
    intro S
    induction hn : S.card using Nat.strong_induction_on generalizing S with
    | h n ih =>
      intro hS_loop hS_even
      by_cases hS_empty : S = ∅
      · subst hS_empty
        exact ⟨[], by simp [IsClosedTrailDecomp]⟩
      · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
        -- Find a maximum-length trail in S
        let validTrail : List (ι × Bool) → Prop :=
          fun p => p ≠ [] ∧ (p.map Prod.fst).Nodup ∧
            (∀ o ∈ p, o.1 ∈ S) ∧
            p.IsChain (fun o₁ o₂ => orientDst ep o₁ = orientSrc ep o₂)
        have hlen_le : ∀ p, validTrail p → p.length ≤ S.card := by
          intro p ⟨_, hnd, hmem, _⟩
          calc p.length = (p.map Prod.fst).length := (List.length_map _).symm
            _ = (p.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
            _ ≤ S.card := Finset.card_le_card fun e he => by
                rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨o, ho, rfl⟩
                exact hmem o ho
        obtain ⟨e₀, he₀⟩ := hS_ne
        have hex1 : validTrail [(e₀, true)] :=
          ⟨List.cons_ne_nil _ _, by simp, fun o ho => List.mem_singleton.mp ho ▸ he₀,
            List.isChain_singleton _⟩
        let m_max := Nat.findGreatest (fun m => ∃ p, validTrail p ∧ p.length = m) S.card
        have hm_spec : ∃ p, validTrail p ∧ p.length = m_max := by
          have h1_le : 1 ≤ S.card := by simpa using hlen_le [(e₀, true)] hex1
          exact Nat.findGreatest_spec (P := fun m => ∃ p, validTrail p ∧ p.length = m) (m := 1)
            h1_le ⟨[(e₀, true)], hex1, rfl⟩
        have hm_max : ∀ p, validTrail p → p.length ≤ m_max :=
          fun p hp => Nat.le_findGreatest (hlen_le p hp) ⟨p, hp, rfl⟩
        obtain ⟨p, ⟨hp_ne, hp_nd, hp_mem, hp_ch⟩, hp_len⟩ := hm_spec
        let P_set : Finset ι := (p.map Prod.fst).toFinset
        have hP_sub : P_set ⊆ S := by
          intro e he
          rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨o, ho, rfl⟩
          exact hp_mem o ho
        let u := orientSrc ep (p.head hp_ne)
        let v := orientDst ep (p.getLast hp_ne)
        have hpar_p := trail_blockDeg_mod_two ep p hp_ne hp_nd
          (fun o ho => hS_loop o.1 (hp_mem o ho)) hp_ch
        have huv : v = u := by
          by_contra hne
          have hodd_P : blockDeg P_set ep v % 2 = 1 := by
            have := hpar_p v
            simp [u, v, hne] at this
            exact this
          have hadd := blockDeg_sdiff_add hP_sub ep v
          have heven_S : blockDeg S ep v % 2 = 0 := Nat.even_iff.mp (hS_even v)
          have hpos_rem : 0 < blockDeg (S \ P_set) ep v := by omega
          rw [blockDeg_eq_filter_or (fun e he => hS_loop e (Finset.mem_sdiff.mp he).1) v] at hpos_rem
          obtain ⟨e, he⟩ := Finset.card_pos.mp hpos_rem
          rcases Finset.mem_filter.mp he with ⟨he_diff, h1 | h2⟩
          · rcases Finset.mem_sdiff.mp he_diff with ⟨heS, henotP⟩
            have hnot_map : e ∉ p.map Prod.fst := fun h => henotP (List.mem_toFinset.mpr h)
            have hvalid_ext : validTrail (p ++ [(e, true)]) := by
              refine ⟨by simp, ?_, ?_, ?_⟩
              · rw [List.map_append, List.nodup_append]
                refine ⟨hp_nd, by simp, fun x hx y hy hxy => ?_⟩
                simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
                rw [hy] at hxy
                exact hnot_map (hxy ▸ hx)
              · intro o ho
                rcases List.mem_append.mp ho with ho | ho
                · exact hp_mem o ho
                · rw [List.mem_singleton.mp ho]; exact heS
              · rw [List.isChain_append]
                refine ⟨hp_ch, List.isChain_singleton _, fun x hx y hy => ?_⟩
                rw [List.getLast?_eq_some_getLast hp_ne, Option.mem_def, Option.some.injEq] at hx
                rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
                rw [← hx, ← hy]
                simp [orientSrc, v, h1]
            have hle := hm_max (p ++ [(e, true)]) hvalid_ext
            simp at hle
            omega
          · rcases Finset.mem_sdiff.mp he_diff with ⟨heS, henotP⟩
            have hnot_map : e ∉ p.map Prod.fst := fun h => henotP (List.mem_toFinset.mpr h)
            have hvalid_ext : validTrail (p ++ [(e, false)]) := by
              refine ⟨by simp, ?_, ?_, ?_⟩
              · rw [List.map_append, List.nodup_append]
                refine ⟨hp_nd, by simp, fun x hx y hy hxy => ?_⟩
                simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
                rw [hy] at hxy
                exact hnot_map (hxy ▸ hx)
              · intro o ho
                rcases List.mem_append.mp ho with ho | ho
                · exact hp_mem o ho
                · rw [List.mem_singleton.mp ho]; exact heS
              · rw [List.isChain_append]
                refine ⟨hp_ch, List.isChain_singleton _, fun x hx y hy => ?_⟩
                rw [List.getLast?_eq_some_getLast hp_ne, Option.mem_def, Option.some.injEq] at hx
                rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
                rw [← hx, ← hy]
                simp [orientSrc, v, h2]
            have hle := hm_max (p ++ [(e, false)]) hvalid_ext
            simp at hle
            omega
        have hp_closed : IsClosedTrail ep p := ⟨hp_ne, hp_nd, hp_ch, fun _ => huv⟩
        have hP_even : ∀ i : Fin k, Even (blockDeg P_set ep i) := by
          intro i
          rw [Nat.even_iff]
          have := hpar_p i
          change blockDeg P_set ep i % 2 = ((if i = u then 1 else 0) + (if i = v then 1 else 0)) % 2 at this
          rw [huv] at this
          split_ifs at this <;> omega
        have hrem_even : ∀ i : Fin k, Even (blockDeg (S \ P_set) ep i) := by
          intro i
          rw [Nat.even_iff]
          have h1 := blockDeg_sdiff_add hP_sub ep i
          have h2 := Nat.even_iff.mp (hS_even i)
          have h3 := Nat.even_iff.mp (hP_even i)
          omega
        have hP_pos : 0 < P_set.card := by
          rw [List.toFinset_card_of_nodup hp_nd, List.length_map]
          exact List.length_pos_iff.mpr hp_ne
        have hrem_lt : (S \ P_set).card < n := by
          have hsplit : (S \ P_set).card + P_set.card = S.card := by
            rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
              Finset.sdiff_union_of_subset hP_sub]
          omega
        obtain ⟨𝒯', h𝒯'⟩ := ih (S \ P_set).card hrem_lt (S \ P_set) rfl
          (fun e he => hS_loop e (Finset.mem_sdiff.mp he).1) hrem_even
        refine ⟨p :: 𝒯', ?_, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hp_closed
          · exact h𝒯'.1 t ht'
        · simp only [List.flatten_cons, List.map_append, List.nodup_append]
          refine ⟨hp_nd, h𝒯'.2.1, fun x hx y hy hxy => ?_⟩
          subst hxy
          have hy_rem : x ∈ S \ P_set := by
            rw [← h𝒯'.2.2]
            exact List.mem_toFinset.mpr hy
          exact (Finset.mem_sdiff.mp hy_rem).2 (List.mem_toFinset.mpr hx)
        · simp only [List.flatten_cons, List.map_append, List.toFinset_append, h𝒯'.2.2]
          exact Finset.union_sdiff_of_subset hP_sub
  -- Step 2: Take a decomposition of minimum length 𝒯.length and show its block sets are disjoint.
  have hex_len : ∃ m, ∃ 𝒯, IsClosedTrailDecomp E ep 𝒯 ∧ 𝒯.length = m := by
    obtain ⟨𝒯, h𝒯⟩ := hex_decomp E hloopless heven
    exact ⟨𝒯.length, 𝒯, h𝒯, rfl⟩
  let m := Nat.find hex_len
  obtain ⟨𝒯, h𝒯, h𝒯_len⟩ := Nat.find_spec hex_len
  have hmin : ∀ 𝒯', IsClosedTrailDecomp E ep 𝒯' → 𝒯.length ≤ 𝒯'.length := by
    intro 𝒯' h𝒯'
    rw [h𝒯_len]
    exact Nat.find_min' hex_len ⟨𝒯', h𝒯', rfl⟩
  let blocksOf : List (ι × Bool) → Finset (Fin k) := fun t => (t.map (orientSrc ep)).toFinset
  have hblocks_disj_lt : ∀ a b : Fin 𝒯.length, a.1 < b.1 →
      Disjoint (blocksOf 𝒯[a.1]) (blocksOf 𝒯[b.1]) := by
    intro a b hlt
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rcases List.mem_map.mp (List.mem_toFinset.mp hxa) with ⟨oa, hoa, hsrc_a⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hxb) with ⟨ob, hob, hsrc_b⟩
    obtain ⟨ja, hja, hja_eq⟩ := List.getElem_of_mem hoa
    obtain ⟨jb, hjb, hjb_eq⟩ := List.getElem_of_mem hob
    obtain ⟨L₁, L₂, L₃, hsplit⟩ := list_split_two_indices 𝒯 hlt b.2
    let t₁ := 𝒯[a.1]
    let t₂ := 𝒯[b.1]
    have ht₁_mem : t₁ ∈ 𝒯 := List.getElem_mem a.2
    have ht₂_mem : t₂ ∈ 𝒯 := List.getElem_mem b.2
    have ht₁_cl : IsClosedTrail ep t₁ := h𝒯.1 t₁ ht₁_mem
    have ht₂_cl : IsClosedTrail ep t₂ := h𝒯.1 t₂ ht₂_mem
    obtain ⟨hrot1_cl, hrot1_head⟩ := isClosedTrail_rotate ht₁_cl hja
    obtain ⟨hrot2_cl, hrot2_head⟩ := isClosedTrail_rotate ht₂_cl hjb
    let rot₁ := t₁.rotate ja
    let rot₂ := t₂.rotate jb
    have hrot1_ne : rot₁ ≠ [] := hrot1_cl.1
    have hrot2_ne : rot₂ ≠ [] := hrot2_cl.1
    have hrot1_src : orientSrc ep (rot₁.head hrot1_ne) = x := by
      rw [hrot1_head, hja_eq]; exact hsrc_a
    have hrot2_src : orientSrc ep (rot₂.head hrot2_ne) = x := by
      rw [hrot2_head, hjb_eq]; exact hsrc_b
    let 𝒯' : List (List (ι × Bool)) := (rot₁ ++ rot₂) :: (L₁ ++ L₂ ++ L₃)
    have hperm_flat : 𝒯'.flatten.Perm 𝒯.flatten := by
      have h1 : 𝒯.flatten = L₁.flatten ++ t₁ ++ L₂.flatten ++ t₂ ++ L₃.flatten := by
        conv_lhs => rw [hsplit]
        dsimp only [t₁, t₂]
        simp [List.append_assoc]
      have h2 : 𝒯'.flatten = rot₁ ++ rot₂ ++ L₁.flatten ++ L₂.flatten ++ L₃.flatten := by
        simp [𝒯', List.append_assoc]
      rw [h1, h2]
      have hp1 : rot₁.Perm t₁ := List.rotate_perm t₁ ja
      have hp2 : rot₂.Perm t₂ := List.rotate_perm t₂ jb
      have hstep1 : (rot₁ ++ rot₂ ++ L₁.flatten ++ L₂.flatten ++ L₃.flatten).Perm
          (t₁ ++ t₂ ++ L₁.flatten ++ L₂.flatten ++ L₃.flatten) :=
        ((((hp1.append hp2).append_right _).append_right _).append_right _)
      have hstep2 : (t₁ ++ t₂ ++ L₁.flatten ++ L₂.flatten ++ L₃.flatten).Perm
          (L₁.flatten ++ t₁ ++ L₂.flatten ++ t₂ ++ L₃.flatten) := by
        have hA : (t₂ ++ (L₁.flatten ++ L₂.flatten)).Perm ((L₁.flatten ++ L₂.flatten) ++ t₂) :=
          List.perm_append_comm
        have hA' : (t₂ ++ L₁.flatten ++ L₂.flatten ++ L₃.flatten).Perm
            (L₁.flatten ++ L₂.flatten ++ t₂ ++ L₃.flatten) := by
          simpa [List.append_assoc] using hA.append_right L₃.flatten
        have hB : (t₁ ++ (t₂ ++ L₁.flatten ++ L₂.flatten ++ L₃.flatten)).Perm
            (t₁ ++ (L₁.flatten ++ L₂.flatten ++ t₂ ++ L₃.flatten)) := hA'.append_left t₁
        have hC : (t₁ ++ (L₁.flatten ++ (L₂.flatten ++ (t₂ ++ L₃.flatten)))).Perm
            (L₁.flatten ++ (t₁ ++ (L₂.flatten ++ (t₂ ++ L₃.flatten)))) :=
          List.perm_append_comm_assoc t₁ L₁.flatten _
        simpa [List.append_assoc] using hB.trans (by simpa [List.append_assoc] using hC)
      exact hstep1.trans hstep2
    have hnd_flat' : (𝒯'.flatten.map Prod.fst).Nodup :=
      (hperm_flat.map Prod.fst).nodup_iff.mpr h𝒯.2.1
    have hmerged_nd : ((rot₁ ++ rot₂).map Prod.fst).Nodup := by
      have hsub := hnd_flat'
      dsimp only [𝒯'] at hsub
      rw [List.flatten_cons, List.map_append, List.nodup_append] at hsub
      exact hsub.1
    have hmerged_cl : IsClosedTrail ep (rot₁ ++ rot₂) := by
      refine ⟨by simp [hrot1_ne], hmerged_nd, ?_, ?_⟩
      · rw [List.isChain_append]
        refine ⟨hrot1_cl.2.2.1, hrot2_cl.2.2.1, fun o₁ ho₁ o₂ ho₂ => ?_⟩
        rw [List.getLast?_eq_some_getLast hrot1_ne, Option.mem_def, Option.some.injEq] at ho₁
        rw [List.head?_eq_some_head hrot2_ne, Option.mem_def, Option.some.injEq] at ho₂
        rw [← ho₁, ← ho₂, hrot1_cl.2.2.2 hrot1_ne, hrot1_src, hrot2_src]
      · intro hne
        rw [List.getLast_append_of_ne_nil _ hrot2_ne, List.head_append_of_ne_nil hrot1_ne,
          hrot2_cl.2.2.2 hrot2_ne, hrot2_src, hrot1_src]
    have h𝒯'_decomp : IsClosedTrailDecomp E ep 𝒯' := by
      refine ⟨?_, hnd_flat', ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hmerged_cl
        · have ht_in : t ∈ 𝒯 := by
            rw [hsplit]
            simp only [List.mem_append, List.mem_cons] at ht' ⊢
            tauto
          exact h𝒯.1 t ht_in
      · rw [← h𝒯.2.2]
        ext e
        simp only [List.mem_toFinset]
        exact (hperm_flat.map Prod.fst).mem_iff
    have hlen' : 𝒯'.length < 𝒯.length := by
      have hlen_split : 𝒯.length = L₁.length + L₂.length + L₃.length + 2 := by
        conv_lhs => rw [hsplit]
        simp; omega
      simp [𝒯']; omega
    have hge := hmin 𝒯' h𝒯'_decomp
    omega
  have hblocks_disj : Pairwise (fun a b : Fin 𝒯.length =>
      Disjoint (blocksOf 𝒯[a.1]) (blocksOf 𝒯[b.1])) := by
    intro a b hab
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact hblocks_disj_lt a b hlt
    · exact False.elim (hab (Fin.ext heq))
    · exact (hblocks_disj_lt b a hgt).symm
  have hlen_le_k : 𝒯.length ≤ k := by
    calc 𝒯.length = ∑ _a : Fin 𝒯.length, 1 := by simp
      _ ≤ ∑ a : Fin 𝒯.length, (blocksOf 𝒯[a.1]).card := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hne : 𝒯[a.1] ≠ [] := (h𝒯.1 𝒯[a.1] (List.getElem_mem a.2)).1
          have hmem : orientSrc ep (𝒯[a.1].head hne) ∈ blocksOf 𝒯[a.1] :=
            List.mem_toFinset.mpr (List.mem_map_of_mem (List.head_mem hne))
          exact Finset.card_pos.mpr ⟨_, hmem⟩
      _ = ((Finset.univ : Finset (Fin 𝒯.length)).biUnion (fun a => blocksOf 𝒯[a.1])).card :=
          (Finset.card_biUnion (fun a _ b _ hab => hblocks_disj hab)).symm
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp
  exact ⟨𝒯, h𝒯, hlen_le_k⟩

end ParityAndEulerTrails

/- ## Section 5: Cut-Lifting and Rainbow Cut-Lifting -/

section CutLifting

open Classical in
/-- Given pairwise disjoint blocks `B : Fin k → Finset V` and a vertex `v ∈ ⋃ i, B i`,
return the unique block index `i : Fin k` with `v ∈ B i`. -/
noncomputable def blockOf {V : Type*} [DecidableEq V] {k : ℕ}
    (B : Fin k → Finset V) (v : V) (hv : v ∈ Finset.univ.biUnion B) : Fin k :=
  (Finset.mem_biUnion.mp hv).choose

lemma mem_blockOf {V : Type*} [DecidableEq V] {k : ℕ}
    {B : Fin k → Finset V} {v : V} (hv : v ∈ Finset.univ.biUnion B) :
    v ∈ B (blockOf B v hv) :=
  (Finset.mem_biUnion.mp hv).choose_spec.2

lemma blockOf_eq_of_mem {V : Type*} [DecidableEq V] {k : ℕ}
    {B : Fin k → Finset V} (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    {v : V} (hv : v ∈ Finset.univ.biUnion B) {i : Fin k} (hvi : v ∈ B i) :
    blockOf B v hv = i := by
  by_contra hne
  exact Finset.disjoint_left.mp (hB_disj hne) (mem_blockOf hv) hvi

lemma list_eq_head_append_int_append_last {V : Type*} {p : List V} {a b : V}
    (hlen : 3 ≤ p.length) (hhead : p.head? = some a) (hlast : p.getLast? = some b) :
    p = a :: (p.tail.dropLast ++ [b]) ∧
    (p.tail.dropLast).length = p.length - 2 ∧
    p.tail.dropLast ≠ [] := by
  cases p with
  | nil => simp at hlen
  | cons x t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have ht_len : 2 ≤ t.length := by simp at hlen; omega
    have ht_ne : t ≠ [] := by intro h; rw [h] at ht_len; simp at ht_len
    have hlast_t : t.getLast? = some b := by
      cases t with
      | nil => exact False.elim (ht_ne rfl)
      | cons y t' => simpa using hlast
    have ht_last_eq : t.getLast ht_ne = b := by
      rw [List.getLast?_eq_some_getLast ht_ne, Option.some.injEq] at hlast_t
      exact hlast_t
    have ht_eq : t.dropLast ++ [b] = t := by
      rw [← ht_last_eq]
      exact List.dropLast_append_getLast ht_ne
    have htdl_len : t.dropLast.length = (x :: t).length - 2 := by
      simp only [List.length_dropLast, List.length_cons]
      omega
    have htdl_ne : t.dropLast ≠ [] := by
      intro h; rw [h] at htdl_len; simp at htdl_len; omega
    refine ⟨?_, htdl_len, htdl_ne⟩
    · simp only [List.tail_cons, ht_eq]

open Classical in
/-- Edge set, edge count, and vertex degrees of the path graph built from a nodup list `p`
of length `≥ 3` with endpoints `a` and `b`. -/
private lemma pathGraph_props {V : Type*} [Fintype V] [DecidableEq V]
    {p : List V} {a b : V}
    (hnd : p.Nodup) (hlen : 3 ≤ p.length)
    (hhead : p.head? = some a) (hlast : p.getLast? = some b) :
    let P := SimpleGraph.fromEdgeSet {e : Sym2 V | e ∈ listEdges p}
    P.edgeSet = {e : Sym2 V | e ∈ listEdges p} ∧
    P.edgeFinset.card = p.length - 1 ∧
    (∀ x : V, P.degree x =
      if x = a ∨ x = b then 1 else if x ∈ p.tail.dropLast then 2 else 0) ∧
    (∀ x ∈ p.tail.dropLast, x ∈ p ∧ x ≠ a ∧ x ≠ b) := by
  intro P
  obtain ⟨hp_eq, hdl_len, _⟩ := list_eq_head_append_int_append_last hlen hhead hlast
  have hp_ne : p ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hhead_eq : p.head hp_ne = a := by
    rw [List.head?_eq_some_head hp_ne, Option.some.injEq] at hhead; exact hhead
  have hlast_eq : p.getLast hp_ne = b := by
    rw [List.getLast?_eq_some_getLast hp_ne, Option.some.injEq] at hlast; exact hlast
  have hnodiag : ∀ e ∈ ({e : Sym2 V | e ∈ listEdges p} : Set (Sym2 V)), ¬ e.IsDiag := by
    intro e he
    rcases mem_listEdges_iff.mp he with ⟨i, hi, rfl⟩
    rw [Sym2.mk_isDiag_iff]
    intro hEq
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hidx := congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, hi⟩) hEq)
    dsimp at hidx; omega
  have hP_edge : P.edgeSet = {e : Sym2 V | e ∈ listEdges p} :=
    edgeSet_fromEdgeSet_of_nodiag hnodiag
  have hPD : IsPathDecomp P {p} := by
    refine ⟨?_, by simp, ?_⟩
    · intro q hq
      rw [Finset.mem_singleton.mp hq]
      refine ⟨by omega, hnd, ?_⟩
      rw [isChain_iff_listEdges_subset]
      intro e he
      rw [hP_edge]
      exact he
    · ext e; simp [hP_edge]
  have hP_card : P.edgeFinset.card = p.length - 1 := by
    have hch : p.IsChain P.Adj := isChain_iff_listEdges_subset.mpr fun e he => by
      rw [hP_edge]; exact he
    have hwalk := walkOfList_isPath (G := P) hp_ne hch hnd
    have hle_nd : (listEdges p).Nodup := by
      rw [← walkOfList_edges p hp_ne hch]
      exact hwalk.edges_nodup
    have hfin : P.edgeFinset = (listEdges p).toFinset := by
      ext e
      simp only [mem_edgeFinset, hP_edge, Set.mem_ofPred_eq, List.mem_toFinset]
    rw [hfin, List.toFinset_card_of_nodup hle_nd, listEdges_length]
  have hint_props : ∀ x ∈ p.tail.dropLast, x ∈ p ∧ x ≠ a ∧ x ≠ b := by
    intro x hx
    have hp_nd' : (a :: (p.tail.dropLast ++ [b])).Nodup := hp_eq ▸ hnd
    rw [List.nodup_cons, List.nodup_append] at hp_nd'
    refine ⟨?_, ?_, ?_⟩
    · rw [hp_eq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    · intro hxa; subst hxa
      exact hp_nd'.1 (List.mem_append_left _ hx)
    · intro hxb; subst hxb
      exact hp_nd'.2.2.2 x hx x (List.mem_singleton.mpr rfl) rfl
  have hint_iff : ∀ x, (x ∈ p ∧ ¬ (x = a ∨ x = b)) ↔ x ∈ p.tail.dropLast := by
    intro x
    constructor
    · rintro ⟨hxp, hnot⟩
      rw [hp_eq, List.mem_cons, List.mem_append, List.mem_singleton] at hxp
      tauto
    · intro hx
      have h := hint_props x hx
      exact ⟨h.1, fun h1 => h1.elim h.2.1 h.2.2⟩
  refine ⟨hP_edge, hP_card, ?_, hint_props⟩
  intro x
  have hdeg := degree_eq_endMult_add_twice_internal hPD x
  simp only [endMult, Finset.filter_singleton, isEndpoint_iff_of_ne_nil hp_ne, hhead_eq,
    hlast_eq] at hdeg
  have hdeg' : P.degree x =
      (if x = a ∨ x = b then ({p} : Finset (List V)) else ∅).card +
        2 * (if x ∈ p ∧ ¬ (x = a ∨ x = b) then ({p} : Finset (List V)) else ∅).card := by
    convert hdeg
  rw [hdeg']
  by_cases h1 : x = a ∨ x = b
  · simp [h1]
  · by_cases h2 : x ∈ p.tail.dropLast
    · have h2' : x ∈ p ∧ ¬ (x = a ∨ x = b) := (hint_iff x).mpr h2
      simp [h1, h2, h2'.1]
    · have hx_not_p : x ∉ p := fun hp => h2 ((hint_iff x).mp ⟨hp, h1⟩)
      simp [h1, h2, hx_not_p]

/-- Auxiliary lemma: `listEdges` of a concatenation of link-and-internal-path segments matches
the union of all link edges and lifting-path edges. -/
private lemma listEdges_concat_link_segments {V : Type*}
    (seq : List (List V)) (hseq_ne : seq ≠ [])
    (hseq_len : ∀ t : Fin seq.length, 2 ≤ seq[t.1].length)
    (paths : Fin seq.length → List V)
    (hp_len : ∀ t : Fin seq.length, 3 ≤ (paths t).length)
    (hp_head : ∀ t : Fin seq.length,
      (paths t).head? = some (seq[t.1].getLast (by
        have := hseq_len t; intro h; rw [h] at this; simp at this)))
    (hp_last : ∀ t : Fin seq.length,
      (paths t).getLast? =
        some ((seq[(t.1 + 1) % seq.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hseq_ne))).head (by
          have := hseq_len ⟨(t.1 + 1) % seq.length, Nat.mod_lt _ (List.length_pos_iff.mpr hseq_ne)⟩
          intro h; rw [h] at this; simp at this))) :
    let seg : Fin seq.length → List V := fun t => seq[t.1] ++ (paths t).tail.dropLast
    let C : List V := (List.finRange seq.length).flatMap seg
    ∃ (hC_ne : C ≠ []),
      C.head hC_ne = (seq[0]'(List.length_pos_iff.mpr hseq_ne)).head (by
        have := hseq_len ⟨0, List.length_pos_iff.mpr hseq_ne⟩
        intro h; rw [h] at this; simp at this) ∧
      {e : Sym2 V | e ∈ listEdges C} ∪ {s(C.getLast hC_ne, C.head hC_ne)} =
        (⋃ t : Fin seq.length, {e : Sym2 V | e ∈ listEdges seq[t.1]}) ∪
        (⋃ t : Fin seq.length, {e : Sym2 V | e ∈ listEdges (paths t)}) := by
  intro seg C
  have hs_pos : 0 < seq.length := List.length_pos_iff.mpr hseq_ne
  have hseq_t_ne : ∀ t : Fin seq.length, seq[t.1] ≠ [] := fun t => by
    have := hseq_len t; intro h; rw [h] at this; simp at this
  have hseg_eq : ∀ t : Fin seq.length,
      paths t = seq[t.1].getLast (hseq_t_ne t) ::
        ((paths t).tail.dropLast ++
          [(seq[(t.1 + 1) % seq.length]'(Nat.mod_lt _ hs_pos)).head
            (hseq_t_ne ⟨(t.1 + 1) % seq.length, Nat.mod_lt _ hs_pos⟩)]) ∧
      (paths t).tail.dropLast ≠ [] := by
    intro t
    obtain ⟨heq, _, hne⟩ := list_eq_head_append_int_append_last (hp_len t) (hp_head t) (hp_last t)
    exact ⟨heq, hne⟩
  have hseg_edges : ∀ t : Fin seq.length,
      let int_t := (paths t).tail.dropLast
      let hne_int : int_t ≠ [] := (hseg_eq t).2
      let b_t := (seq[(t.1 + 1) % seq.length]'(Nat.mod_lt _ hs_pos)).head
        (hseq_t_ne ⟨(t.1 + 1) % seq.length, Nat.mod_lt _ hs_pos⟩)
      listEdges (seg t) ++ [s(int_t.getLast hne_int, b_t)] =
        listEdges seq[t.1] ++ listEdges (paths t) := by
    intro t
    dsimp only [seg]
    set int_t := (paths t).tail.dropLast
    set hne_int : int_t ≠ [] := (hseg_eq t).2
    set a_t := seq[t.1].getLast (hseq_t_ne t)
    set b_t := (seq[(t.1 + 1) % seq.length]'(Nat.mod_lt _ hs_pos)).head
      (hseq_t_ne ⟨(t.1 + 1) % seq.length, Nat.mod_lt _ hs_pos⟩)
    have hpt_eq : paths t = a_t :: (int_t ++ [b_t]) := (hseg_eq t).1
    rcases List.exists_cons_of_ne_nil hne_int with ⟨x, xs, hint⟩
    have h1 : listEdges (seq[t.1] ++ int_t) =
        listEdges seq[t.1] ++ s(a_t, int_t.head hne_int) :: listEdges int_t := by
      simp only [hint, List.head_cons]
      rw [listEdges_append_cons, listEdges_append_singleton seq[t.1] (hseq_t_ne t) x]
      simp [a_t]
    have h2 : listEdges (paths t) =
        s(a_t, int_t.head hne_int) :: (listEdges int_t ++ [s(int_t.getLast hne_int, b_t)]) := by
      rw [hpt_eq]
      simp only [hint, List.cons_append, listEdges_cons_cons, List.head_cons]
      congr 1
      exact listEdges_append_singleton (x :: xs) (List.cons_ne_nil _ _) b_t
    dsimp only [int_t, b_t] at h1 h2 ⊢
    rw [h1, h2]
    simp only [List.append_assoc, List.cons_append]
  -- Build prefix induction for m ∈ {1, ..., seq.length}
  let pref : (m : ℕ) → List V := fun m => ((List.finRange seq.length).take m).flatMap seg
  have hpref : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm_le : m ≤ seq.length),
      ∃ (hm_ne : pref m ≠ []),
        (pref m).head hm_ne = (seq[0]'hs_pos).head (hseq_t_ne ⟨0, hs_pos⟩) ∧
        (pref m).getLast hm_ne =
          ((paths ⟨m - 1, by omega⟩).tail.dropLast).getLast (hseg_eq ⟨m - 1, by omega⟩).2 ∧
        listEdges (pref m) ++
          [s((pref m).getLast hm_ne,
             (seq[m % seq.length]'(Nat.mod_lt _ hs_pos)).head
               (hseq_t_ne ⟨m % seq.length, Nat.mod_lt _ hs_pos⟩))] =
          ((List.finRange seq.length).take m).flatMap
            (fun t => listEdges seq[t.1] ++ listEdges (paths t)) := by
    intro m hm1 hm_le
    induction m with
    | zero => omega
    | succ r ih =>
      have hr_lt : r < seq.length := by omega
      have htake_succ : (List.finRange seq.length).take (r + 1) =
          (List.finRange seq.length).take r ++ [⟨r, hr_lt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]
        simp
      by_cases hr0 : r = 0
      · subst hr0
        have hpref1 : pref 1 = seg ⟨0, hs_pos⟩ := by
          simp [pref, htake_succ]
        have hseg0_ne : seg ⟨0, hs_pos⟩ ≠ [] := by
          simp [seg, hseq_t_ne ⟨0, hs_pos⟩]
        refine ⟨hpref1 ▸ hseg0_ne, ?_, ?_, ?_⟩
        · simp only [hpref1, seg]
          rw [List.head_append_of_ne_nil (hseq_t_ne ⟨0, hs_pos⟩)]
        · simp only [hpref1, seg]
          exact List.getLast_append_of_ne_nil _ (hseg_eq ⟨0, hs_pos⟩).2
        · simp only [hpref1, htake_succ, List.take_zero, List.nil_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil]
          have hlast_eq : (seg ⟨0, hs_pos⟩).getLast hseg0_ne =
              ((paths ⟨0, hs_pos⟩).tail.dropLast).getLast (hseg_eq ⟨0, hs_pos⟩).2 :=
            List.getLast_append_of_ne_nil _ (hseg_eq ⟨0, hs_pos⟩).2
          rw [hlast_eq]
          exact hseg_edges ⟨0, hs_pos⟩
      · have hr_ge1 : 1 ≤ r := by omega
        obtain ⟨hpr_ne, hpr_head, hpr_last, hpr_edges⟩ := ih hr_ge1 (by omega)
        have hpref_succ : pref (r + 1) = pref r ++ seg ⟨r, hr_lt⟩ := by
          simp [pref, htake_succ, List.flatMap_append]
        have hseg_r_ne : seg ⟨r, hr_lt⟩ ≠ [] := by
          simp [seg, hseq_t_ne ⟨r, hr_lt⟩]
        have hsucc_ne : pref (r + 1) ≠ [] := by
          rw [hpref_succ]; simp [hpr_ne]
        refine ⟨hsucc_ne, ?_, ?_, ?_⟩
        · simp only [hpref_succ]
          rw [List.head_append_of_ne_nil hpr_ne, hpr_head]
        · simp only [hpref_succ]
          rw [List.getLast_append_of_ne_nil _ hseg_r_ne]
          exact List.getLast_append_of_ne_nil _ (hseg_eq ⟨r, hr_lt⟩).2
        · have hmod_r : r % seq.length = r := Nat.mod_eq_of_lt hr_lt
          have hjoin_edges : listEdges (pref r ++ seg ⟨r, hr_lt⟩) =
              listEdges (pref r) ++
                [s((pref r).getLast hpr_ne, seq[r].head (hseq_t_ne ⟨r, hr_lt⟩))] ++
                listEdges (seg ⟨r, hr_lt⟩) := by
            have hsegr_head : (seg ⟨r, hr_lt⟩).head hseg_r_ne = seq[r].head (hseq_t_ne ⟨r, hr_lt⟩) :=
              List.head_append_of_ne_nil (hseq_t_ne ⟨r, hr_lt⟩)
            cases hsr : seg ⟨r, hr_lt⟩ with
            | nil => exact False.elim (hseg_r_ne hsr)
            | cons y ys =>
              have hy : y = seq[r].head (hseq_t_ne ⟨r, hr_lt⟩) := by
                have := hsegr_head; simp [hsr] at this; exact this
              subst hy
              rw [listEdges_append_cons, listEdges_append_singleton (pref r) hpr_ne _]
          have hlast_succ : (pref (r + 1)).getLast hsucc_ne =
              ((paths ⟨r, hr_lt⟩).tail.dropLast).getLast (hseg_eq ⟨r, hr_lt⟩).2 := by
            simp only [hpref_succ]
            rw [List.getLast_append_of_ne_nil _ hseg_r_ne]
            exact List.getLast_append_of_ne_nil _ (hseg_eq ⟨r, hr_lt⟩).2
          rw [hlast_succ, hpref_succ, hjoin_edges, List.append_assoc,
            hseg_edges ⟨r, hr_lt⟩, ← List.append_assoc]
          have hpr_edges' : listEdges (pref r) ++
              [s((pref r).getLast hpr_ne, seq[r].head (hseq_t_ne ⟨r, hr_lt⟩))] =
              ((List.finRange seq.length).take r).flatMap
                (fun t => listEdges seq[t.1] ++ listEdges (paths t)) := by
            simpa [hmod_r] using hpr_edges
          rw [hpr_edges', htake_succ, List.flatMap_append]
          simp
  obtain ⟨hC_ne', hC_head', _, hC_edges'⟩ := hpref seq.length (by omega) le_rfl
  have htake_all : (List.finRange seq.length).take seq.length = List.finRange seq.length :=
    List.take_of_length_le (by simp)
  have hC_eq : pref seq.length = C := by
    simp [pref, C, htake_all]
  have hC_ne : C ≠ [] := hC_eq ▸ hC_ne'
  refine ⟨hC_ne, ?_, ?_⟩
  · simpa [hC_eq] using hC_head'
  · have hC_edges_list : listEdges C ++ [s(C.getLast hC_ne, C.head hC_ne)] =
        (List.finRange seq.length).flatMap (fun t => listEdges seq[t.1] ++ listEdges (paths t)) := by
      have hhead_eq : C.head hC_ne = (seq[0]'hs_pos).head (hseq_t_ne ⟨0, hs_pos⟩) := by
        simpa [hC_eq] using hC_head'
      rw [hhead_eq]
      have hmod0 : seq.length % seq.length = 0 := Nat.mod_self _
      simpa [hC_eq, hmod0, htake_all] using hC_edges'
    ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_iUnion]
    have hmem : e ∈ listEdges C ∨ e = s(C.getLast hC_ne, C.head hC_ne) ↔
        e ∈ listEdges C ++ [s(C.getLast hC_ne, C.head hC_ne)] := by
      simp
    rw [hmem, hC_edges_list, List.mem_flatMap]
    constructor
    · rintro ⟨t, _, ht⟩
      rcases List.mem_append.mp ht with h1 | h2
      · exact Or.inl ⟨t, h1⟩
      · exact Or.inr ⟨t, h2⟩
    · rintro (⟨t, h1⟩ | ⟨t, h2⟩)
      · exact ⟨t, List.mem_finRange t, List.mem_append_left _ h1⟩
      · exact ⟨t, List.mem_finRange t, List.mem_append_right _ h2⟩

open Classical in
/-- Deterministic cycle assembly: given a nonempty cyclic sequence of pairwise vertex-disjoint
links `seq` and internally disjoint lifting paths `paths` connecting consecutive link endpoints,
the union `F_seq ⊔ H_cyc` forms a single simple cycle (`HasCycleEdgeDecomp _ 1`). -/
private lemma cycle_from_links_and_paths {V : Type*} [Fintype V]
    {seq : List (List V)} (hseq_ne : seq ≠ [])
    {paths : Fin seq.length → List V}
    {F_seq H_cyc : SimpleGraph V}
    (hseq_nd : ∀ t : Fin seq.length, seq[t.1].Nodup)
    (hseq_len : ∀ t : Fin seq.length, 2 ≤ seq[t.1].length)
    (hseq_disj : ∀ t₁ t₂ : Fin seq.length, t₁ ≠ t₂ → ∀ x ∈ seq[t₁.1], x ∉ seq[t₂.1])
    (hp_nd : ∀ t : Fin seq.length, (paths t).Nodup)
    (hp_len : ∀ t : Fin seq.length, 3 ≤ (paths t).length)
    (hp_head : ∀ t : Fin seq.length,
      (paths t).head? = some (seq[t.1].getLast (by
        have := hseq_len t; intro h; rw [h] at this; simp at this)))
    (hp_last : ∀ t : Fin seq.length,
      (paths t).getLast? =
        some ((seq[(t.1 + 1) % seq.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hseq_ne))).head (by
          have := hseq_len ⟨(t.1 + 1) % seq.length, Nat.mod_lt _ (List.length_pos_iff.mpr hseq_ne)⟩
          intro h; rw [h] at this; simp at this)))
    (hint_disj_seq : ∀ t₁ t₂ : Fin seq.length, ∀ x ∈ (paths t₁).tail.dropLast, x ∉ seq[t₂.1])
    (hint_disj_int : ∀ t₁ t₂ : Fin seq.length, t₁ ≠ t₂ →
      ∀ x ∈ (paths t₁).tail.dropLast, x ∉ (paths t₂).tail.dropLast)
    (hF_edge : F_seq.edgeSet = ⋃ t : Fin seq.length, {e : Sym2 V | e ∈ listEdges seq[t.1]})
    (hH_edge : H_cyc.edgeSet = ⋃ t : Fin seq.length, {e : Sym2 V | e ∈ listEdges (paths t)}) :
    HasCycleEdgeDecomp (F_seq ⊔ H_cyc) 1 := by
  let seg : Fin seq.length → List V := fun t => seq[t.1] ++ (paths t).tail.dropLast
  let C : List V := (List.finRange seq.length).flatMap seg
  obtain ⟨hC_ne, _, hC_edges⟩ :=
    listEdges_concat_link_segments seq hseq_ne hseq_len paths hp_len hp_head hp_last
  have hseg_nd : ∀ t : Fin seq.length, (seg t).Nodup := by
    intro t
    rw [List.nodup_append]
    refine ⟨hseq_nd t, ((hp_nd t).sublist (List.tail_sublist _)).sublist (List.dropLast_sublist _),
      fun x hx y hy hxy => hint_disj_seq t t y hy (hxy ▸ hx)⟩
  have hseg_disj : ∀ t₁ t₂ : Fin seq.length, t₁ ≠ t₂ → ∀ x ∈ seg t₁, x ∉ seg t₂ := by
    intro t₁ t₂ hne x hx1 hx2
    rcases List.mem_append.mp hx1 with h1 | h1 <;> rcases List.mem_append.mp hx2 with h2 | h2
    · exact hseq_disj t₁ t₂ hne x h1 h2
    · exact hint_disj_seq t₂ t₁ x h2 h1
    · exact hint_disj_seq t₁ t₂ x h1 h2
    · exact hint_disj_int t₁ t₂ hne x h1 h2
  have hC_nd : C.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun t _ => hseg_nd t, ?_⟩
    exact (List.nodup_finRange seq.length).imp_of_mem fun _ _ hne =>
      fun x hx1 hx2 => hseg_disj _ _ hne x hx1 hx2
  have hC_len : 3 ≤ C.length := by
    have hs_pos : 0 < seq.length := List.length_pos_iff.mpr hseq_ne
    have h0_mem : (⟨0, hs_pos⟩ : Fin seq.length) ∈ List.finRange seq.length := List.mem_finRange _
    have hle : (seg ⟨0, hs_pos⟩).length ≤ C.length := by
      have hsub : seg ⟨0, hs_pos⟩ ⊆ C := fun x hx =>
        List.mem_flatMap.mpr ⟨⟨0, hs_pos⟩, h0_mem, hx⟩
      calc (seg ⟨0, hs_pos⟩).length
          = (seg ⟨0, hs_pos⟩).toFinset.card := (List.toFinset_card_of_nodup (hseg_nd _)).symm
        _ ≤ C.toFinset.card := Finset.card_le_card fun x hx =>
            List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
        _ = C.length := List.toFinset_card_of_nodup hC_nd
    have hlen0 : 3 ≤ (seg ⟨0, hs_pos⟩).length := by
      have h1 := hseq_len ⟨0, hs_pos⟩
      dsimp at h1
      have h2 := (list_eq_head_append_int_append_last (hp_len ⟨0, hs_pos⟩)
        (hp_head ⟨0, hs_pos⟩) (hp_last ⟨0, hs_pos⟩)).2.1
      have h3 := hp_len ⟨0, hs_pos⟩
      simp only [seg, List.length_append]
      omega
    omega
  have hG_edge : (F_seq ⊔ H_cyc).edgeSet =
      {e : Sym2 V | e ∈ listEdges C} ∪ {s(C.getLast hC_ne, C.head hC_ne)} := by
    rw [edgeSet_sup, hF_edge, hH_edge, hC_edges]
  have hC_ch : C.IsChain (F_seq ⊔ H_cyc).Adj := by
    rw [isChain_iff_listEdges_subset]
    intro e he
    rw [hG_edge]
    exact Or.inl he
  have hC_close : (F_seq ⊔ H_cyc).Adj (C.getLast hC_ne) (C.head hC_ne) := by
    change s(C.getLast hC_ne, C.head hC_ne) ∈ (F_seq ⊔ H_cyc).edgeSet
    rw [hG_edge]
    exact Or.inr rfl
  let cyc := cycleSubgraphOfList (F_seq ⊔ H_cyc) C hC_ne hC_ch hC_close
  refine ⟨{cyc}, ?_, ⟨by simp, ?_⟩, by simp⟩
  · intro K hK
    rw [Finset.mem_singleton.mp hK]
    exact cycleSubgraphOfList_isCycleOrEdge (F_seq ⊔ H_cyc) hC_ne hC_ch hC_nd hC_len hC_close
  · ext e
    simp only [Set.mem_iUnion, Finset.mem_singleton, exists_prop, exists_eq_left, cyc,
      cycleSubgraphOfList_edgeSet, hG_edge]

/-- A cyclic sequence of valid links whose consecutive endpoints lie in a common block `B i`. -/
def IsValidLinkCycle' {V : Type*} [DecidableEq V] {k : ℕ}
    (B : Fin k → Finset V) (W : Finset V) (seq : List (List V)) : Prop :=
  seq ≠ [] ∧
  (∀ ℓ ∈ seq, IsValidLink B W ℓ) ∧
  (∀ (t : Fin seq.length) (h1 : seq[t.1] ≠ [])
     (h2 : seq[(t.1 + 1) % seq.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) t.2)) ≠ []),
    ∃ i : Fin k, seq[t.1].getLast h1 ∈ B i ∧
      (seq[(t.1 + 1) % seq.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) t.2))).head h2 ∈ B i)

open Classical in
/-- Single-pair lifting step: given two unused endpoints `a ≠ b` in `Z_forbid i₀`, finds a short
simple path `p` in `(H \ (H_prev ⊔ ΔH_cur))[B i₀]` whose internal vertices avoid
`Z_forbid i₀ ∪ U_cur i₀` and the high-degree set `Z_bad`, preserving all sparsity, edge-count,
and degree invariants for `ΔH_cur ⊔ P`. -/
private lemma lift_single_pair {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {H H_prev ΔH_cur : SimpleGraph V} {B : Fin k → Finset V}
    {Z_forbid U_cur : Fin k → Finset V} {ends_cur : Finset V}
    {i₀ : Fin k} {a b : V}
    {d γ η N_min : ℝ} {Δ : ℕ}
    (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hd : 0 < d) (hd1 : d ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η) (hη_le : η ≤ γ / 4)
    (hN_min : 0 < N_min) (hB_size : ∀ i : Fin k, N_min ≤ ((B i).card : ℝ))
    (hcd : ∀ i : Fin k, IsCutDense H (B i) d)
    (hdeg_H : ∀ i : Fin k, ∀ v ∈ B i, γ * ((B i).card : ℝ) ≤ ((H.neighborFinset v ∩ B i).card : ℝ))
    (hZ_sub : ∀ i : Fin k, Z_forbid i ⊆ B i)
    (hZ_forbid : ∀ i : Fin k, ((Z_forbid i).card : ℝ) < d * γ ^ 2 / 320 * ((B i).card : ℝ))
    (hH_prev_le : H_prev ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V))
    (hH_prev_deg : ∀ i : Fin k, ∀ v ∈ B i,
      (H_prev.degree v : ℝ) ≤ η * ((B i).card : ℝ) + 2 + (Δ : ℝ))
    (hH_prev_edges : ∀ i : Fin k,
      ((inducedSubgraph H_prev (B i : Set V)).edgeFinset.card : ℝ) +
        ((Z_forbid i).card : ℝ) / 2 * (6 / γ + 2) ≤
        (Δ : ℝ) * ((B i).card : ℝ) / 2 * (6 / γ + 2))
    (hBudget_Z : (Δ : ℝ) * (6 / γ + 2) / η < d * γ / 64 * N_min)
    (hBudget_deg : (Δ : ℝ) + 2 ≤ γ / 4 * N_min)
    (hΔH_le : ΔH_cur ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V))
    (hΔH_disj : Disjoint ΔH_cur H_prev)
    (hU_sub : ∀ i : Fin k, U_cur i ⊆ B i \ Z_forbid i)
    (hends_sub : ends_cur ⊆ Finset.univ.biUnion Z_forbid)
    (hU_card : ∀ i : Fin k, ((U_cur i).card : ℝ) ≤ ((ends_cur ∩ B i).card : ℝ) / 2 * (6 / γ + 1))
    (hΔH_edges : ∀ i : Fin k,
      ((inducedSubgraph ΔH_cur (B i : Set V)).edgeFinset.card : ℝ) ≤
        ((ends_cur ∩ B i).card : ℝ) / 2 * (6 / γ + 2))
    (hΔH_deg : ∀ i : Fin k, ∀ v ∈ B i,
      (v ∈ Z_forbid i → (v ∈ ends_cur → ΔH_cur.degree v ≤ 1) ∧ (v ∉ ends_cur → ΔH_cur.degree v = 0)) ∧
      (v ∉ Z_forbid i →
        (v ∈ U_cur i → ΔH_cur.degree v = 2 ∧ (H_prev.degree v : ℝ) < η * ((B i).card : ℝ)) ∧
        (v ∉ U_cur i → ΔH_cur.degree v = 0)))
    (ha_Z : a ∈ Z_forbid i₀) (hb_Z : b ∈ Z_forbid i₀) (hab : a ≠ b)
    (ha_not_ends : a ∉ ends_cur) (hb_not_ends : b ∉ ends_cur) :
    let ends_next : Finset V := ends_cur ∪ {a, b}
    ∃ p : List V,
      let P := SimpleGraph.fromEdgeSet {e : Sym2 V | e ∈ listEdges p}
      let U_next : Fin k → Finset V :=
        fun i => if i = i₀ then U_cur i ∪ p.tail.dropLast.toFinset else U_cur i
      p.Nodup ∧ 3 ≤ p.length ∧ p.head? = some a ∧ p.getLast? = some b ∧
      P.edgeSet = {e : Sym2 V | e ∈ listEdges p} ∧
      P ≤ inducedSubgraph H (B i₀ : Set V) ∧
      Disjoint P (H_prev ⊔ ΔH_cur) ∧
      (P.edgeFinset.card : ℝ) ≤ 6 / γ + 2 ∧
      (∀ x ∈ p.tail.dropLast, x ∈ B i₀ \ (Z_forbid i₀ ∪ U_cur i₀)) ∧
      (∀ i : Fin k, U_cur i ⊆ U_next i ∧ U_next i ⊆ B i \ Z_forbid i) ∧
      (∀ i : Fin k, ((U_next i).card : ℝ) ≤ ((ends_next ∩ B i).card : ℝ) / 2 * (6 / γ + 1)) ∧
      (∀ i : Fin k,
        ((inducedSubgraph (ΔH_cur ⊔ P) (B i : Set V)).edgeFinset.card : ℝ) ≤
          ((ends_next ∩ B i).card : ℝ) / 2 * (6 / γ + 2)) ∧
      (∀ i : Fin k, ∀ v ∈ B i,
        (v ∈ Z_forbid i → (v ∈ ends_next → (ΔH_cur ⊔ P).degree v ≤ 1) ∧
          (v ∉ ends_next → (ΔH_cur ⊔ P).degree v = 0)) ∧
        (v ∉ Z_forbid i →
          (v ∈ U_next i → (ΔH_cur ⊔ P).degree v = 2 ∧ (H_prev.degree v : ℝ) < η * ((B i).card : ℝ)) ∧
          (v ∉ U_next i → (ΔH_cur ⊔ P).degree v = 0))) := by
  intro ends_next
  have ha_B : a ∈ B i₀ := hZ_sub i₀ ha_Z
  have hb_B : b ∈ B i₀ := hZ_sub i₀ hb_Z
  have hends_Bi_sub : ends_cur ∩ B i₀ ⊆ Z_forbid i₀ := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxe, hxB⟩
    rcases Finset.mem_biUnion.mp (hends_sub hxe) with ⟨j, _, hxZj⟩
    have hji : j = i₀ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hB_disj hne) (hZ_sub j hxZj) hxB
    exact hji ▸ hxZj
  have hends_next_Bi_card : (ends_next ∩ B i₀).card = (ends_cur ∩ B i₀).card + 2 := by
    have heq : ends_next ∩ B i₀ = (ends_cur ∩ B i₀) ∪ {a, b} := by
      ext x
      simp only [ends_next, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | (rfl | rfl), hxB⟩
        · exact Or.inl ⟨h1, hxB⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (⟨h1, hxB⟩ | (rfl | rfl))
        · exact ⟨Or.inl h1, hxB⟩
        · exact ⟨Or.inr (Or.inl rfl), ha_B⟩
        · exact ⟨Or.inr (Or.inr rfl), hb_B⟩
    have hdisj : Disjoint (ends_cur ∩ B i₀) {a, b} := by
      rw [Finset.disjoint_right]
      intro x hx hmem
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha_not_ends (Finset.mem_inter.mp hmem).1
      · exact hb_not_ends ((Finset.mem_singleton.mp hx) ▸ (Finset.mem_inter.mp hmem).1)
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_pair hab]
  -- Neighbors of any subgraph of ⨆ i, H[B i] stay inside the same block B i₀
  let G_cur : SimpleGraph V := H_prev ⊔ ΔH_cur
  have hG_cur_le_iSup : G_cur ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V) :=
    sup_le hH_prev_le hΔH_le
  have hG_cur_le_H : G_cur ≤ H := le_trans hG_cur_le_iSup (iSup_le fun i => inducedSubgraph_le H _)
  have hG_nbr_sub : ∀ w ∈ B i₀, G_cur.neighborFinset w ⊆ B i₀ := by
    intro w hw y hy
    rw [mem_neighborFinset] at hy
    have hadj := hG_cur_le_iSup hy
    rw [SimpleGraph.iSup_adj] at hadj
    rcases hadj with ⟨j, hwj, hyj, _⟩
    have hji : j = i₀ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hB_disj hne) hwj hw
    exact hji ▸ hyj
  let Z_bad : Finset V := (B i₀).filter (fun w => η * ((B i₀).card : ℝ) ≤ (G_cur.degree w : ℝ))
  let Z : Finset V := Z_forbid i₀ ∪ U_cur i₀ ∪ Z_bad
  have hZ_sub_Bi : Z ⊆ B i₀ :=
    Finset.union_subset (Finset.union_subset (hZ_sub i₀) ((hU_sub i₀).trans Finset.sdiff_subset))
      (Finset.filter_subset _ _)
  have hBi_pos : 0 < ((B i₀).card : ℝ) := lt_of_lt_of_le hN_min (hB_size i₀)
  have hG_cur_edges_Bi : ((inducedSubgraph G_cur (B i₀ : Set V)).edgeFinset.card : ℝ) ≤
      (Δ : ℝ) * ((B i₀).card : ℝ) / 2 * (6 / γ + 2) := by
    have hdisj_ind : Disjoint (inducedSubgraph H_prev (B i₀ : Set V))
        (inducedSubgraph ΔH_cur (B i₀ : Set V)) :=
      disjoint_iff_forall_not_adj.mpr fun x y h1 h2 =>
        disjoint_iff_forall_not_adj.mp hΔH_disj.symm x y h1.2.2 h2.2.2
    have hind_eq : inducedSubgraph G_cur (B i₀ : Set V) =
        inducedSubgraph H_prev (B i₀ : Set V) ⊔ inducedSubgraph ΔH_cur (B i₀ : Set V) := by
      ext x y; simp only [inducedSubgraph, G_cur, sup_adj]; tauto
    have hcard_eq : (inducedSubgraph G_cur (B i₀ : Set V)).edgeFinset.card =
        (inducedSubgraph H_prev (B i₀ : Set V)).edgeFinset.card +
          (inducedSubgraph ΔH_cur (B i₀ : Set V)).edgeFinset.card := by
      have h1 : (inducedSubgraph G_cur (B i₀ : Set V)).edgeFinset.card =
          (inducedSubgraph H_prev (B i₀ : Set V) ⊔
            inducedSubgraph ΔH_cur (B i₀ : Set V)).edgeFinset.card := by
        congr 1; ext e; simp [mem_edgeFinset, hind_eq]
      rw [h1, edgeFinset_card_sup_of_disjoint hdisj_ind]
    have hends_le : ((ends_cur ∩ B i₀).card : ℝ) ≤ ((Z_forbid i₀).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hends_Bi_sub
    have h62_nn : (0 : ℝ) ≤ 6 / γ + 2 := by positivity
    have hstep : ((ends_cur ∩ B i₀).card : ℝ) / 2 * (6 / γ + 2) ≤
        ((Z_forbid i₀).card : ℝ) / 2 * (6 / γ + 2) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hends_le (by norm_num)) h62_nn
    rw [hcard_eq, Nat.cast_add]
    linarith [hΔH_edges i₀, hH_prev_edges i₀, hstep]
  have hZ_bad_card : (Z_bad.card : ℝ) < d * γ / 64 * ((B i₀).card : ℝ) := by
    have hsum_deg : ∑ w ∈ B i₀, G_cur.degree w =
        2 * (inducedSubgraph G_cur (B i₀ : Set V)).edgeFinset.card := by
      have hhand := (inducedSubgraph G_cur (B i₀ : Set V)).sum_degrees_eq_twice_card_edges
      have hzero : ∀ w : V, w ∉ B i₀ → (inducedSubgraph G_cur (B i₀ : Set V)).degree w = 0 := by
        intro w hw
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_neighborFinset] at hy
        exact hw hy.1
      have hsum_Bi : ∑ w ∈ B i₀, (inducedSubgraph G_cur (B i₀ : Set V)).degree w =
          ∑ w : V, (inducedSubgraph G_cur (B i₀ : Set V)).degree w :=
        Finset.sum_subset (Finset.subset_univ _) fun w _ hw => hzero w hw
      have hdeg_eq : ∀ w ∈ B i₀,
          G_cur.degree w = (inducedSubgraph G_cur (B i₀ : Set V)).degree w := by
        intro w hw
        simp only [SimpleGraph.degree]
        congr 1; ext y
        simp only [mem_neighborFinset]
        exact ⟨fun h => ⟨hw, hG_nbr_sub w hw ((mem_neighborFinset G_cur w y).mpr h), h⟩,
          fun h => h.2.2⟩
      rw [Finset.sum_congr rfl hdeg_eq, hsum_Bi, hhand]
    have hlow : (Z_bad.card : ℝ) * (η * ((B i₀).card : ℝ)) ≤
        2 * ((inducedSubgraph G_cur (B i₀ : Set V)).edgeFinset.card : ℝ) := by
      calc (Z_bad.card : ℝ) * (η * ((B i₀).card : ℝ))
          = ∑ _w ∈ Z_bad, (η * ((B i₀).card : ℝ)) := by simp
        _ ≤ ∑ w ∈ Z_bad, (G_cur.degree w : ℝ) :=
            Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2
        _ ≤ ∑ w ∈ B i₀, (G_cur.degree w : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
        _ = 2 * ((inducedSubgraph G_cur (B i₀ : Set V)).edgeFinset.card : ℝ) := by
            exact_mod_cast hsum_deg
    have hZ_le : (Z_bad.card : ℝ) ≤ (Δ : ℝ) * (6 / γ + 2) / η := by
      rw [le_div_iff₀ hη]
      have h1 : (Z_bad.card : ℝ) * η * ((B i₀).card : ℝ) ≤
          (Δ : ℝ) * (6 / γ + 2) * ((B i₀).card : ℝ) := by
        linarith [hlow, hG_cur_edges_Bi]
      exact le_of_mul_le_mul_right h1 hBi_pos
    have hN_le : d * γ / 64 * N_min ≤ d * γ / 64 * ((B i₀).card : ℝ) :=
      mul_le_mul_of_nonneg_left (hB_size i₀) (by positivity)
    linarith [hZ_le, hBudget_Z, hN_le]
  have hZU_card : ((Z_forbid i₀ ∪ U_cur i₀).card : ℝ) < d * γ / 64 * ((B i₀).card : ℝ) := by
    have hends_le : ((ends_cur ∩ B i₀).card : ℝ) ≤ ((Z_forbid i₀).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hends_Bi_sub
    have h61_nn : (0 : ℝ) ≤ 6 / γ + 1 := by positivity
    have hU_le : ((U_cur i₀).card : ℝ) ≤ ((Z_forbid i₀).card : ℝ) / 2 * (6 / γ + 1) :=
      le_trans (hU_card i₀)
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hends_le (by norm_num)) h61_nn)
    have hcard_union : ((Z_forbid i₀ ∪ U_cur i₀).card : ℝ) ≤
        ((Z_forbid i₀).card : ℝ) + ((U_cur i₀).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have h61_le : 6 / γ + 1 ≤ 7 / γ := by
      have h1g : 1 ≤ 1 / γ := (one_le_div hγ).mpr hγ1
      have h7g : 6 / γ + 1 / γ = 7 / γ := by ring
      linarith
    have h2 : ((Z_forbid i₀).card : ℝ) / 2 * (6 / γ + 1) ≤
        ((Z_forbid i₀).card : ℝ) / 2 * (7 / γ) :=
      mul_le_mul_of_nonneg_left h61_le (by positivity)
    have h3 : ((Z_forbid i₀).card : ℝ) + ((Z_forbid i₀).card : ℝ) / 2 * (7 / γ) =
        ((Z_forbid i₀).card : ℝ) * (1 + 7 / (2 * γ)) := by ring
    have hfactor_pos : 0 < 1 + 7 / (2 * γ) := by positivity
    have hstrict : ((Z_forbid i₀).card : ℝ) * (1 + 7 / (2 * γ)) <
        (d * γ ^ 2 / 320 * ((B i₀).card : ℝ)) * (1 + 7 / (2 * γ)) :=
      mul_lt_mul_of_pos_right (hZ_forbid i₀) hfactor_pos
    have hprod_eq : (d * γ ^ 2 / 320 * ((B i₀).card : ℝ)) * (1 + 7 / (2 * γ)) =
        d * γ * ((B i₀).card : ℝ) * (γ / 320 + 7 / 640) := by
      field_simp; ring
    have hcoef : γ / 320 + 7 / 640 ≤ 1 / 64 := by linarith
    have hprod_le : d * γ * ((B i₀).card : ℝ) * (γ / 320 + 7 / 640) ≤
        d * γ * ((B i₀).card : ℝ) * (1 / 64) :=
      mul_le_mul_of_nonneg_left hcoef (by positivity)
    linarith
  have hZ_card : (Z.card : ℝ) < d * γ / 32 * ((B i₀).card : ℝ) := by
    have hcu : (Z.card : ℝ) ≤ ((Z_forbid i₀ ∪ U_cur i₀).card : ℝ) + (Z_bad.card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    linarith
  have hZ_small : (Z.card : ℝ) + 1 < γ / 2 * ((B i₀).card : ℝ) := by
    have h1 : d * (γ / 32 * ((B i₀).card : ℝ)) ≤ 1 * (γ / 32 * ((B i₀).card : ℝ)) :=
      mul_le_mul_of_nonneg_right hd1 (by positivity)
    have hΔ0 : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
    have h3 : γ / 4 * N_min ≤ γ / 4 * ((B i₀).card : ℝ) :=
      mul_le_mul_of_nonneg_left (hB_size i₀) (by positivity)
    linarith [hBudget_deg, hΔ0, h3, h1, hZ_card]
  have hsdiff_eq : H \ (H \ G_cur) = G_cur := by
    ext x y
    simp only [sdiff_adj]
    exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1, hn⟩, fun h => ⟨hG_cur_le_H h, fun hn => hn.2 h⟩⟩
  have hE_del : ((inducedSubgraph (H \ (H \ G_cur)) (B i₀ : Set V)).edgeFinset.card : ℝ) <
      d * γ ^ 2 / 64 * ((B i₀).card : ℝ) ^ 2 := by
    have heq_card : (inducedSubgraph (H \ (H \ G_cur)) (B i₀ : Set V)).edgeFinset.card =
        (inducedSubgraph G_cur (B i₀ : Set V)).edgeFinset.card := by
      congr 1; ext e; simp [mem_edgeFinset, hsdiff_eq]
    rw [heq_card]
    have h1 : (Δ : ℝ) * (6 / γ + 2) < η * (d * γ / 64 * N_min) := by
      have := (div_lt_iff₀ hη).mp hBudget_Z
      linarith
    have hscale : (Δ : ℝ) * (6 / γ + 2) * (((B i₀).card : ℝ) / 2) <
        (η * (d * γ / 64 * N_min)) * (((B i₀).card : ℝ) / 2) :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    have h3a : η * (d * γ / 64 * N_min) ≤ (γ / 4) * (d * γ / 64 * ((B i₀).card : ℝ)) :=
      mul_le_mul hη_le (mul_le_mul_of_nonneg_left (hB_size i₀) (by positivity))
        (by positivity) (by positivity)
    have h3 : (η * (d * γ / 64 * N_min)) * (((B i₀).card : ℝ) / 2) ≤
        ((γ / 4) * (d * γ / 64 * ((B i₀).card : ℝ))) * (((B i₀).card : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right h3a (by positivity)
    have h4 : ((γ / 4) * (d * γ / 64 * ((B i₀).card : ℝ))) * (((B i₀).card : ℝ) / 2) =
        (1 / 8) * (d * γ ^ 2 / 64 * ((B i₀).card : ℝ) ^ 2) := by ring
    have h5 : 0 ≤ d * γ ^ 2 / 64 * ((B i₀).card : ℝ) ^ 2 := by positivity
    linarith [hG_cur_edges_Bi, hscale, h3, h4, h5]
  have hdeg_del_fn : ∀ w ∈ B i₀,
      (((H \ (H \ G_cur)).neighborFinset w ∩ B i₀).card : ℝ) = (G_cur.degree w : ℝ) := by
    intro w hw
    have h1 : (H \ (H \ G_cur)).neighborFinset w ∩ B i₀ = G_cur.neighborFinset w ∩ B i₀ := by
      ext y; simp only [Finset.mem_inter, mem_neighborFinset]; rw [hsdiff_eq]
    rw [h1, Finset.inter_eq_left.mpr (hG_nbr_sub w hw)]
    rfl
  have hηB : η * ((B i₀).card : ℝ) ≤ γ / 4 * ((B i₀).card : ℝ) :=
    mul_le_mul_of_nonneg_right hη_le (by positivity)
  have hΔ2B : (Δ : ℝ) + 2 ≤ γ / 4 * ((B i₀).card : ℝ) :=
    le_trans hBudget_deg (mul_le_mul_of_nonneg_left (hB_size i₀) (by positivity))
  have hdeg_del : ∀ w ∈ B i₀ \ Z,
      (((H \ (H \ G_cur)).neighborFinset w ∩ B i₀).card : ℝ) ≤ γ / 4 * ((B i₀).card : ℝ) := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwB, hwZ⟩
    rw [hdeg_del_fn w hwB]
    have hw_not_bad : w ∉ Z_bad := fun h => hwZ (Finset.mem_union_right _ h)
    have hlt : (G_cur.degree w : ℝ) < η * ((B i₀).card : ℝ) := by
      simp only [Z_bad, Finset.mem_filter, not_and, not_le] at hw_not_bad
      exact hw_not_bad hwB
    linarith
  have hdeg_a : (((H \ (H \ G_cur)).neighborFinset a ∩ B i₀).card : ℝ) ≤ γ / 2 * ((B i₀).card : ℝ) := by
    rw [hdeg_del_fn a ha_B]
    have hΔa0 : ΔH_cur.degree a = 0 := ((hΔH_deg i₀ a ha_B).1 ha_Z).2 ha_not_ends
    have hGa : G_cur.degree a = H_prev.degree a := by
      dsimp only [G_cur]
      rw [degree_sup_of_disjoint a hΔH_disj.symm, hΔa0, add_zero]
    rw [hGa]
    linarith [hH_prev_deg i₀ a ha_B, hηB, hΔ2B]
  have hdeg_b : (((H \ (H \ G_cur)).neighborFinset b ∩ B i₀).card : ℝ) ≤ γ / 2 * ((B i₀).card : ℝ) := by
    rw [hdeg_del_fn b hb_B]
    have hΔb0 : ΔH_cur.degree b = 0 := ((hΔH_deg i₀ b hb_B).1 hb_Z).2 hb_not_ends
    have hGb : G_cur.degree b = H_prev.degree b := by
      dsimp only [G_cur]
      rw [degree_sup_of_disjoint b hΔH_disj.symm, hΔb0, add_zero]
    rw [hGb]
    linarith [hH_prev_deg i₀ b hb_B, hηB, hΔ2B]
  -- Apply short_path_between_any_two!
  obtain ⟨p, hp_nd, hp_ch, hp_len3, hp_head, hp_last, hp_len_bd, hp_int⟩ :=
    short_path_between_any_two (H := H) (H' := H \ G_cur) (B := B i₀) (Z := Z)
      (d := d) (γ := γ) (a := a) (b := b)
      sdiff_le hd hγ (hcd i₀) (hdeg_H i₀) hZ_sub_Bi
      (Finset.mem_union_left _ (Finset.mem_union_left _ ha_Z))
      (Finset.mem_union_left _ (Finset.mem_union_left _ hb_Z))
      hab hZ_card (by convert hE_del) (by convert hdeg_del) (by convert hdeg_a) (by convert hdeg_b)
      hZ_small
  let P := SimpleGraph.fromEdgeSet {e : Sym2 V | e ∈ listEdges p}
  obtain ⟨hP_edge, hP_card, hP_deg, hp_int_props⟩ := pathGraph_props hp_nd hp_len3 hp_head hp_last
  have hp_verts_Bi : ∀ x ∈ p, x ∈ B i₀ := by
    intro x hx
    by_cases hxa : x = a
    · exact hxa ▸ ha_B
    · by_cases hxb : x = b
      · exact hxb ▸ hb_B
      · exact (Finset.mem_sdiff.mp (hp_int x hx hxa hxb)).1
  have hP_le_avail : P ≤ H \ G_cur := by
    intro x y hxy
    have he : s(x, y) ∈ P.edgeSet := hxy
    rw [hP_edge] at he
    exact listEdges_subset_of_isChain hp_ch _ he
  have hP_le_Bi : P ≤ inducedSubgraph H (B i₀ : Set V) := by
    intro x y hxy
    have he : s(x, y) ∈ P.edgeSet := hxy
    rw [hP_edge] at he
    rcases mem_listEdges_iff.mp he with ⟨idx, hidx, hpair⟩
    have h1 : p[idx]'(by omega) ∈ B i₀ := hp_verts_Bi _ (List.getElem_mem _)
    have h2 : p[idx + 1]'hidx ∈ B i₀ := hp_verts_Bi _ (List.getElem_mem _)
    rw [Sym2.eq_iff] at hpair
    have hadjH : H.Adj x y := (hP_le_avail hxy).1
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2, hadjH⟩
    · exact ⟨h2, h1, hadjH⟩
  have hP_disj_G : Disjoint P (H_prev ⊔ ΔH_cur) :=
    disjoint_iff_forall_not_adj.mpr fun x y h1 h2 => (hP_le_avail h1).2 h2
  have hP_disj_ΔH : Disjoint P ΔH_cur := (disjoint_sup_right.mp hP_disj_G).2
  have hint_BZ : ∀ x ∈ p.tail.dropLast, x ∈ B i₀ \ Z := fun x hx =>
    let h := hp_int_props x hx; hp_int x h.1 h.2.1 h.2.2
  have hint_disj_U : Disjoint (U_cur i₀) p.tail.dropLast.toFinset := by
    rw [Finset.disjoint_right]
    intro x hx hU
    have hnotZ := (Finset.mem_sdiff.mp (hint_BZ x (List.mem_toFinset.mp hx))).2
    exact hnotZ (Finset.mem_union_left _ (Finset.mem_union_right _ hU))
  have hP_card_le : (P.edgeFinset.card : ℝ) ≤ 6 / γ + 2 := by
    rw [hP_card]
    have h1 : (p.length - 1 : ℕ) + 1 = p.length := by omega
    have h2 : ((p.length - 1 : ℕ) : ℝ) + 1 = (p.length : ℝ) := by exact_mod_cast h1
    linarith
  have hends_other : ∀ i : Fin k, i ≠ i₀ → ends_next ∩ B i = ends_cur ∩ B i := by
    intro i hi
    ext x
    simp only [ends_next, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun h => ⟨Or.inl h.1, h.2⟩⟩
    rintro ⟨h1 | (rfl | rfl), hxB⟩
    · exact ⟨h1, hxB⟩
    · exact False.elim (Finset.disjoint_left.mp (hB_disj hi) hxB ha_B)
    · exact False.elim (Finset.disjoint_left.mp (hB_disj hi) hxB hb_B)
  refine ⟨p, hp_nd, hp_len3, hp_head, hp_last, hP_edge, hP_le_Bi, hP_disj_G, hP_card_le,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxBZ := hint_BZ x hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxBZ).1,
      fun h => (Finset.mem_sdiff.mp hxBZ).2 (Finset.mem_union_left _ h)⟩
  · intro i
    dsimp only
    split_ifs with hi
    · subst i
      refine ⟨Finset.subset_union_left, Finset.union_subset (hU_sub i₀) ?_⟩
      intro x hx
      have hxBZ := hint_BZ x (List.mem_toFinset.mp hx)
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxBZ).1,
        fun h => (Finset.mem_sdiff.mp hxBZ).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
    · exact ⟨Finset.Subset.rfl, hU_sub i⟩
  · intro i
    dsimp only
    split_ifs with hi
    · subst i
      rw [Finset.card_union_of_disjoint hint_disj_U, Nat.cast_add, hends_next_Bi_card, Nat.cast_add]
      have hint_card : (p.tail.dropLast.toFinset.card : ℝ) ≤ 6 / γ + 1 := by
        have h1 : p.tail.dropLast.toFinset.card ≤ p.tail.dropLast.length := List.toFinset_card_le _
        have h2 := (list_eq_head_append_int_append_last hp_len3 hp_head hp_last).2.1
        have h3 : (p.length - 2 : ℕ) + 2 = p.length := by omega
        have h4 : ((p.length - 2 : ℕ) : ℝ) + 2 = (p.length : ℝ) := by exact_mod_cast h3
        have h5 : (p.tail.dropLast.toFinset.card : ℝ) ≤ ((p.length - 2 : ℕ) : ℝ) := by
          exact_mod_cast (h2 ▸ h1)
        linarith
      have hcalc : (((ends_cur ∩ B i₀).card : ℝ) + (2 : ℕ)) / 2 * (6 / γ + 1) =
          ((ends_cur ∩ B i₀).card : ℝ) / 2 * (6 / γ + 1) + (6 / γ + 1) := by push_cast; ring
      rw [hcalc]
      linarith [hU_card i₀, hint_card]
    · rw [hends_other i hi]
      exact hU_card i
  · intro i
    have hind_eq : inducedSubgraph (ΔH_cur ⊔ P) (B i : Set V) =
        inducedSubgraph ΔH_cur (B i : Set V) ⊔ inducedSubgraph P (B i : Set V) := by
      ext x y; simp only [inducedSubgraph, sup_adj]; tauto
    have hdisj_i : Disjoint (inducedSubgraph ΔH_cur (B i : Set V))
        (inducedSubgraph P (B i : Set V)) :=
      disjoint_iff_forall_not_adj.mpr fun x y h1 h2 =>
        disjoint_iff_forall_not_adj.mp hP_disj_ΔH.symm x y h1.2.2 h2.2.2
    have hcard_i : (inducedSubgraph (ΔH_cur ⊔ P) (B i : Set V)).edgeFinset.card =
        (inducedSubgraph ΔH_cur (B i : Set V)).edgeFinset.card +
          (inducedSubgraph P (B i : Set V)).edgeFinset.card := by
      rw [edgeFinset_card_eq_of_eq hind_eq, edgeFinset_card_sup_of_disjoint hdisj_i]
    rw [hcard_i, Nat.cast_add]
    by_cases hi : i = i₀
    · subst i
      have hP_le_card : ((inducedSubgraph P (B i₀ : Set V)).edgeFinset.card : ℝ) ≤ 6 / γ + 2 := by
        have hsub : (inducedSubgraph P (B i₀ : Set V)).edgeFinset ⊆ P.edgeFinset := by
          intro e he; rw [mem_edgeFinset] at he ⊢; exact edgeSet_mono (inducedSubgraph_le P _) he
        have hle : ((inducedSubgraph P (B i₀ : Set V)).edgeFinset.card : ℝ) ≤ (P.edgeFinset.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        linarith [hP_card_le]
      rw [hends_next_Bi_card, Nat.cast_add]
      have hcalc : (((ends_cur ∩ B i₀).card : ℝ) + (2 : ℕ)) / 2 * (6 / γ + 2) =
          ((ends_cur ∩ B i₀).card : ℝ) / 2 * (6 / γ + 2) + (6 / γ + 2) := by push_cast; ring
      rw [hcalc]
      linarith [hΔH_edges i₀, hP_le_card]
    · have hP_empty : inducedSubgraph P (B i : Set V) = ⊥ := by
        ext x y
        simp only [inducedSubgraph, bot_adj, iff_false, not_and]
        intro hx _ hxy
        exact Finset.disjoint_left.mp (hB_disj hi) hx (hP_le_Bi hxy).1
      have hP0 : (inducedSubgraph P (B i : Set V)).edgeFinset.card = 0 := by
        rw [edgeFinset_card_eq_of_eq hP_empty]; simp
      rw [hP0, Nat.cast_zero, add_zero, hends_other i hi]
      exact hΔH_edges i
  · intro i v hv
    rw [degree_sup_of_disjoint v hP_disj_ΔH.symm, hP_deg v]
    have hold := hΔH_deg i v hv
    by_cases hi : i = i₀
    · subst i
      constructor
      · intro hvZ
        have hv_not_int : v ∉ p.tail.dropLast := fun h =>
          (Finset.mem_sdiff.mp (hint_BZ v h)).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hvZ))
        simp only [hv_not_int, ↓reduceIte]
        constructor
        · intro hve
          rcases Finset.mem_union.mp hve with h1 | h2
          · have hv_ne_ab : ¬ (v = a ∨ v = b) := by
              rintro (rfl | rfl)
              · exact ha_not_ends h1
              · exact hb_not_ends h1
            simp only [hv_ne_ab, ↓reduceIte, add_zero]
            exact (hold.1 hvZ).1 h1
          · have hv_eq_ab : v = a ∨ v = b := by
              rcases Finset.mem_insert.mp h2 with rfl | h2
              · exact Or.inl rfl
              · exact Or.inr (Finset.mem_singleton.mp h2)
            have hv_not_r : v ∉ ends_cur := by
              rcases hv_eq_ab with rfl | rfl
              · exact ha_not_ends
              · exact hb_not_ends
            simp only [hv_eq_ab, ↓reduceIte, (hold.1 hvZ).2 hv_not_r, zero_add, le_refl]
        · intro hv_not_e
          have hv_not_r : v ∉ ends_cur := fun h => hv_not_e (Finset.mem_union_left _ h)
          have hv_ne_ab : ¬ (v = a ∨ v = b) := by
            rintro (rfl | rfl)
            · exact hv_not_e (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
            · exact hv_not_e (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          simp only [hv_ne_ab, ↓reduceIte, (hold.1 hvZ).2 hv_not_r]
      · intro hvnotZ
        have hv_ne_ab : ¬ (v = a ∨ v = b) := by
          rintro (rfl | rfl)
          · exact hvnotZ ha_Z
          · exact hvnotZ hb_Z
        simp only [hv_ne_ab, ↓reduceIte]
        constructor
        · intro hvU
          rcases Finset.mem_union.mp hvU with hU | hint_v
          · have hv_not_int : v ∉ p.tail.dropLast := fun h =>
              (Finset.mem_sdiff.mp (hint_BZ v h)).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hU))
            simp only [hv_not_int, ↓reduceIte, add_zero]
            exact (hold.2 hvnotZ).1 hU
          · have hv_int : v ∈ p.tail.dropLast := List.mem_toFinset.mp hint_v
            have hv_not_U : v ∉ U_cur i₀ := fun h =>
              Finset.disjoint_left.mp hint_disj_U h hint_v
            have hv_not_bad : v ∉ Z_bad := fun h =>
              (Finset.mem_sdiff.mp (hint_BZ v hv_int)).2 (Finset.mem_union_right _ h)
            have hΔ0 : ΔH_cur.degree v = 0 := (hold.2 hvnotZ).2 hv_not_U
            have hG_eq : G_cur.degree v = H_prev.degree v := by
              dsimp only [G_cur]
              rw [degree_sup_of_disjoint v hΔH_disj.symm, hΔ0, add_zero]
            have hlt : (H_prev.degree v : ℝ) < η * ((B i₀).card : ℝ) := by
              rw [← hG_eq]
              simp only [Z_bad, Finset.mem_filter, not_and, not_le] at hv_not_bad
              exact hv_not_bad hv
            simp only [hv_int, ↓reduceIte, hΔ0, zero_add]
            exact ⟨trivial, hlt⟩
        · intro hvnotU
          have hv_not_U : v ∉ U_cur i₀ := fun h => hvnotU (Finset.mem_union_left _ h)
          have hv_not_int : v ∉ p.tail.dropLast := fun h =>
            hvnotU (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
          simp only [hv_not_int, ↓reduceIte, (hold.2 hvnotZ).2 hv_not_U, add_zero]
    · have hv_ne_ab : ¬ (v = a ∨ v = b) := by
        rintro (rfl | rfl)
        · exact Finset.disjoint_left.mp (hB_disj hi) hv ha_B
        · exact Finset.disjoint_left.mp (hB_disj hi) hv hb_B
      have hv_not_int : v ∉ p.tail.dropLast := fun h =>
        Finset.disjoint_left.mp (hB_disj hi) hv (Finset.mem_sdiff.mp (hint_BZ v h)).1
      have hv_ends_iff : v ∈ ends_next ↔ v ∈ ends_cur := by
        simp only [ends_next, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.elim id (fun h2 => False.elim (hv_ne_ab h2)), Or.inl⟩
      simp only [hv_ne_ab, hv_not_int, ↓reduceIte, add_zero, hv_ends_iff, if_neg hi]
      exact hold

open Classical in
/-- Lift ONE cyclic sequence of pairwise vertex-disjoint links into a single simple cycle,
extending `ΔH₀`, `U₀`, and `ends₀` while preserving all sparsity and degree invariants. -/
private lemma lift_one_cycle {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {H H_prev ΔH₀ : SimpleGraph V} {B : Fin k → Finset V} {W : Finset V}
    {Z_forbid U₀ : Fin k → Finset V} {ends₀ : Finset V}
    {seq : List (List V)}
    {d γ η N_min : ℝ} {Δ : ℕ}
    (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hd : 0 < d) (hd1 : d ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η) (hη_le : η ≤ γ / 4)
    (hN_min : 0 < N_min) (hB_size : ∀ i : Fin k, N_min ≤ ((B i).card : ℝ))
    (hcd : ∀ i : Fin k, IsCutDense H (B i) d)
    (hdeg_H : ∀ i : Fin k, ∀ v ∈ B i, γ * ((B i).card : ℝ) ≤ ((H.neighborFinset v ∩ B i).card : ℝ))
    (hZ_sub : ∀ i : Fin k, Z_forbid i ⊆ B i)
    (hZ_forbid : ∀ i : Fin k, ((Z_forbid i).card : ℝ) < d * γ ^ 2 / 320 * ((B i).card : ℝ))
    (hH_prev_le : H_prev ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V))
    (hH_prev_deg : ∀ i : Fin k, ∀ v ∈ B i,
      (H_prev.degree v : ℝ) ≤ η * ((B i).card : ℝ) + 2 + (Δ : ℝ))
    (hH_prev_edges : ∀ i : Fin k,
      ((inducedSubgraph H_prev (B i : Set V)).edgeFinset.card : ℝ) +
        ((Z_forbid i).card : ℝ) / 2 * (6 / γ + 2) ≤
        (Δ : ℝ) * ((B i).card : ℝ) / 2 * (6 / γ + 2))
    (hBudget_Z : (Δ : ℝ) * (6 / γ + 2) / η < d * γ / 64 * N_min)
    (hBudget_deg : (Δ : ℝ) + 2 ≤ γ / 4 * N_min)
    (hseq_cyc : IsValidLinkCycle' B W seq)
    (hseq_vdisj : ∀ t₁ t₂ : Fin seq.length, t₁ ≠ t₂ → ∀ x ∈ seq[t₁.1], x ∉ seq[t₂.1])
    (hseq_in_Z : ∀ ℓ ∈ seq, ∀ i : Fin k, ∀ x ∈ ℓ, x ∈ B i → x ∈ Z_forbid i)
    (hseq_disj_ends : ∀ ℓ ∈ seq, ∀ x ∈ ℓ, x ∉ ends₀)
    (_hseq_disj_H : Disjoint (SimpleGraph.fromEdgeSet (⋃ t : Fin seq.length, {e | e ∈ listEdges seq[t.1]}))
      (⨆ i : Fin k, inducedSubgraph H (B i : Set V)))
    (hΔH₀_le : ΔH₀ ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V))
    (hΔH₀_disj : Disjoint ΔH₀ H_prev)
    (hU₀_sub : ∀ i : Fin k, U₀ i ⊆ B i \ Z_forbid i)
    (hends₀_sub : ends₀ ⊆ Finset.univ.biUnion Z_forbid)
    (hU₀_card : ∀ i : Fin k, ((U₀ i).card : ℝ) ≤ ((ends₀ ∩ B i).card : ℝ) / 2 * (6 / γ + 1))
    (hΔH₀_edges : ∀ i : Fin k,
      ((inducedSubgraph ΔH₀ (B i : Set V)).edgeFinset.card : ℝ) ≤
        ((ends₀ ∩ B i).card : ℝ) / 2 * (6 / γ + 2))
    (hΔH₀_deg : ∀ i : Fin k, ∀ v ∈ B i,
      (v ∈ Z_forbid i → (v ∈ ends₀ → ΔH₀.degree v ≤ 1) ∧ (v ∉ ends₀ → ΔH₀.degree v = 0)) ∧
      (v ∉ Z_forbid i →
        (v ∈ U₀ i → ΔH₀.degree v = 2 ∧ (H_prev.degree v : ℝ) < η * ((B i).card : ℝ)) ∧
        (v ∉ U₀ i → ΔH₀.degree v = 0))) :
    let F_seq := SimpleGraph.fromEdgeSet (⋃ t : Fin seq.length, {e : Sym2 V | e ∈ listEdges seq[t.1]})
    ∃ (H_cyc : SimpleGraph V) (U₁ : Fin k → Finset V) (ends₁ : Finset V),
      H_cyc ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V) ∧
      Disjoint H_cyc (H_prev ⊔ ΔH₀) ∧
      HasCycleEdgeDecomp (F_seq ⊔ H_cyc) 1 ∧
      (H_cyc.edgeFinset.card : ℝ) ≤ (seq.length : ℝ) * (6 / γ + 2) ∧
      (∀ i : Fin k, U₀ i ⊆ U₁ i ∧ U₁ i ⊆ B i \ Z_forbid i) ∧
      ends₀ ⊆ ends₁ ∧
      ends₁ ⊆ ends₀ ∪ seq.toFinset.biUnion (fun ℓ => ℓ.toFinset ∩ Finset.univ.biUnion B) ∧
      ends₁ ⊆ Finset.univ.biUnion Z_forbid ∧
      (∀ i : Fin k, ((U₁ i).card : ℝ) ≤ ((ends₁ ∩ B i).card : ℝ) / 2 * (6 / γ + 1)) ∧
      (∀ i : Fin k,
        ((inducedSubgraph (ΔH₀ ⊔ H_cyc) (B i : Set V)).edgeFinset.card : ℝ) ≤
          ((ends₁ ∩ B i).card : ℝ) / 2 * (6 / γ + 2)) ∧
      (∀ i : Fin k, ∀ v ∈ B i,
        (v ∈ Z_forbid i → (v ∈ ends₁ → (ΔH₀ ⊔ H_cyc).degree v ≤ 1) ∧
          (v ∉ ends₁ → (ΔH₀ ⊔ H_cyc).degree v = 0)) ∧
        (v ∉ Z_forbid i →
          (v ∈ U₁ i → (ΔH₀ ⊔ H_cyc).degree v = 2 ∧ (H_prev.degree v : ℝ) < η * ((B i).card : ℝ)) ∧
          (v ∉ U₁ i → (ΔH₀ ⊔ H_cyc).degree v = 0))) := by
  intro F_seq
  rcases hseq_cyc with ⟨hseq_ne, hseq_valid, hseq_match⟩
  have hs_pos : 0 < seq.length := List.length_pos_iff.mpr hseq_ne
  have hseq_t_ne : ∀ t : Fin seq.length, seq[t.1] ≠ [] := fun t =>
    isValidLink_ne_nil (hseq_valid _ (List.getElem_mem t.2))
  have hseq_t_len : ∀ t : Fin seq.length, 2 ≤ seq[t.1].length := fun t =>
    (isValidLink_length_bounds (hseq_valid _ (List.getElem_mem t.2))).1
  have hseq_t_nd : ∀ t : Fin seq.length, seq[t.1].Nodup := fun t =>
    (hseq_valid _ (List.getElem_mem t.2)).1
  let a_pt : Fin seq.length → V := fun t => seq[t.1].getLast (hseq_t_ne t)
  let b_pt : Fin seq.length → V := fun t =>
    (seq[(t.1 + 1) % seq.length]'(Nat.mod_lt _ hs_pos)).head
      (hseq_t_ne ⟨(t.1 + 1) % seq.length, Nat.mod_lt _ hs_pos⟩)
  let blk : Fin seq.length → Fin k := fun t =>
    (hseq_match t (hseq_t_ne t) (hseq_t_ne ⟨(t.1 + 1) % seq.length, Nat.mod_lt _ hs_pos⟩)).choose
  have hblk_a : ∀ t : Fin seq.length, a_pt t ∈ B (blk t) := fun t =>
    (hseq_match t (hseq_t_ne t) (hseq_t_ne ⟨(t.1 + 1) % seq.length, Nat.mod_lt _ hs_pos⟩)).choose_spec.1
  have hblk_b : ∀ t : Fin seq.length, b_pt t ∈ B (blk t) := fun t =>
    (hseq_match t (hseq_t_ne t) (hseq_t_ne ⟨(t.1 + 1) % seq.length, Nat.mod_lt _ hs_pos⟩)).choose_spec.2
  have ha_in_Z : ∀ t : Fin seq.length, a_pt t ∈ Z_forbid (blk t) := fun t =>
    hseq_in_Z seq[t.1] (List.getElem_mem t.2) (blk t) (a_pt t) (List.getLast_mem (hseq_t_ne t)) (hblk_a t)
  have hb_in_Z : ∀ t : Fin seq.length, b_pt t ∈ Z_forbid (blk t) := fun t =>
    hseq_in_Z (seq[(t.1 + 1) % seq.length]'(Nat.mod_lt _ hs_pos))
      (List.getElem_mem (Nat.mod_lt _ hs_pos)) (blk t) (b_pt t) (List.head_mem _) (hblk_b t)
  have hget_congr : ∀ {i j : ℕ} (hi : i < seq.length) (hj : j < seq.length),
      i = j → seq[i]'hi = seq[j]'hj := by
    rintro i j hi hj rfl; rfl
  have hab_ne : ∀ t : Fin seq.length, a_pt t ≠ b_pt t := by
    intro t
    by_cases hlen1 : seq.length = 1
    · have hne := isValidLink_head_ne_last (hseq_valid seq[t.1] (List.getElem_mem t.2)) (hseq_t_ne t)
      have hidx_eq : (t.1 + 1) % seq.length = t.1 := by
        have ht0 : t.1 = 0 := by omega
        simp [ht0, hlen1]
      have hbeq : b_pt t = seq[t.1].head (hseq_t_ne t) := by
        dsimp only [b_pt]
        congr 1
        exact hget_congr _ _ hidx_eq
      intro heq
      exact hne (hbeq.symm.trans heq.symm)
    · have hnxt_ne : (⟨(t.1 + 1) % seq.length, Nat.mod_lt _ hs_pos⟩ : Fin seq.length) ≠ t := by
        intro hEq
        have hval := congrArg Fin.val hEq
        dsimp at hval
        by_cases hlast : t.1 + 1 < seq.length
        · rw [Nat.mod_eq_of_lt hlast] at hval; omega
        · have : t.1 + 1 = seq.length := by omega
          rw [this, Nat.mod_self] at hval; omega
      intro heq
      exact hseq_vdisj t ⟨(t.1 + 1) % seq.length, Nat.mod_lt _ hs_pos⟩ hnxt_ne.symm
        (a_pt t) (List.getLast_mem _) (heq ▸ List.head_mem _)
  have hpts_disj : ∀ t₁ t₂ : Fin seq.length, t₁ ≠ t₂ →
      a_pt t₁ ≠ a_pt t₂ ∧ b_pt t₁ ≠ b_pt t₂ ∧ a_pt t₁ ≠ b_pt t₂ := by
    intro t₁ t₂ hne
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact hseq_vdisj t₁ t₂ hne (a_pt t₁) (List.getLast_mem _) (h ▸ List.getLast_mem _)
    · intro h
      have hnxt_ne : (⟨(t₁.1 + 1) % seq.length, Nat.mod_lt _ hs_pos⟩ : Fin seq.length) ≠
          ⟨(t₂.1 + 1) % seq.length, Nat.mod_lt _ hs_pos⟩ := by
        intro hEq
        have hv := congrArg Fin.val hEq
        dsimp at hv
        apply hne
        apply Fin.ext
        by_cases h1 : t₁.1 + 1 < seq.length <;> by_cases h2 : t₂.1 + 1 < seq.length
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
        · have : t₂.1 + 1 = seq.length := by omega
          rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hv; omega
        · have : t₁.1 + 1 = seq.length := by omega
          rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
        · omega
      exact hseq_vdisj _ _ hnxt_ne (b_pt t₁) (List.head_mem _) (h ▸ List.head_mem _)
    · intro h
      by_cases hsame : t₁.1 = (t₂.1 + 1) % seq.length
      · have hne_hl := isValidLink_head_ne_last (hseq_valid seq[t₁.1] (List.getElem_mem t₁.2)) (hseq_t_ne t₁)
        have hbeq : b_pt t₂ = seq[t₁.1].head (hseq_t_ne t₁) := by
          dsimp only [b_pt]
          congr 1
          exact hget_congr _ _ hsame.symm
        exact hne_hl (hbeq.symm.trans h.symm)
      · have hne' : t₁ ≠ ⟨(t₂.1 + 1) % seq.length, Nat.mod_lt _ hs_pos⟩ :=
          fun hEq => hsame (congrArg Fin.val hEq)
        exact hseq_vdisj t₁ _ hne' (a_pt t₁) (List.getLast_mem _) (h ▸ List.head_mem _)
  -- Induction on m ≤ seq.length building lifting paths for t < m via lift_single_pair
  have hbuild : ∀ (m : ℕ), m ≤ seq.length →
      ∃ (H_m : SimpleGraph V) (U_m : Fin k → Finset V) (ends_m : Finset V)
        (paths_m : ∀ t : Fin seq.length, t.1 < m → List V),
        H_m ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V) ∧
        Disjoint H_m (H_prev ⊔ ΔH₀) ∧
        H_m.edgeSet = ⋃ (t : Fin seq.length) (ht : t.1 < m), {e | e ∈ listEdges (paths_m t ht)} ∧
        (H_m.edgeFinset.card : ℝ) ≤ (m : ℝ) * (6 / γ + 2) ∧
        (∀ (t : Fin seq.length) (ht : t.1 < m),
          (paths_m t ht).Nodup ∧ 3 ≤ (paths_m t ht).length ∧
          (paths_m t ht).head? = some (a_pt t) ∧
          (paths_m t ht).getLast? = some (b_pt t) ∧
          (∀ x ∈ (paths_m t ht).tail.dropLast, x ∈ U_m (blk t)) ∧
          (∀ (t' : Fin seq.length) (ht' : t'.1 < m), t ≠ t' →
            ∀ x ∈ (paths_m t ht).tail.dropLast, x ∉ (paths_m t' ht').tail.dropLast)) ∧
        (∀ i : Fin k, U₀ i ⊆ U_m i ∧ U_m i ⊆ B i \ Z_forbid i) ∧
        ends_m = ends₀ ∪ ((List.finRange seq.length).take m).toFinset.biUnion (fun t => {a_pt t, b_pt t}) ∧
        (∀ i : Fin k, ((U_m i).card : ℝ) ≤ ((ends_m ∩ B i).card : ℝ) / 2 * (6 / γ + 1)) ∧
        (∀ i : Fin k,
          ((inducedSubgraph (ΔH₀ ⊔ H_m) (B i : Set V)).edgeFinset.card : ℝ) ≤
            ((ends_m ∩ B i).card : ℝ) / 2 * (6 / γ + 2)) ∧
        (∀ i : Fin k, ∀ v ∈ B i,
          (v ∈ Z_forbid i → (v ∈ ends_m → (ΔH₀ ⊔ H_m).degree v ≤ 1) ∧
            (v ∉ ends_m → (ΔH₀ ⊔ H_m).degree v = 0)) ∧
          (v ∉ Z_forbid i →
            (v ∈ U_m i → (ΔH₀ ⊔ H_m).degree v = 2 ∧ (H_prev.degree v : ℝ) < η * ((B i).card : ℝ)) ∧
            (v ∉ U_m i → (ΔH₀ ⊔ H_m).degree v = 0))) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨⊥, U₀, ends₀, fun _ ht => False.elim (Nat.not_lt_zero _ ht),
        bot_le, disjoint_bot_left, by simp, by simp, fun _ ht => False.elim (Nat.not_lt_zero _ ht),
        fun i => ⟨Finset.Subset.rfl, hU₀_sub i⟩, by simp, hU₀_card, ?_, ?_⟩
      · intro i
        rw [edgeFinset_card_eq_of_eq (congrArg (fun G => inducedSubgraph G (B i : Set V)) (sup_bot_eq ΔH₀))]
        exact hΔH₀_edges i
      · intro i v hv
        rw [degree_eq_of_eq (sup_bot_eq ΔH₀) v]
        exact hΔH₀_deg i v hv
    | succ r ih =>
      intro hr_le
      have hr_lt : r < seq.length := by omega
      obtain ⟨H_r, U_r, ends_r, paths_r, hHr_le, hHr_disj, hHr_edge, hHr_card, hpr,
        hUr_sub, hends_r_eq, hUr_card, hΔHr_edges, hΔHr_deg⟩ := ih (by omega)
      let t₀ : Fin seq.length := ⟨r, hr_lt⟩
      let i₀ : Fin k := blk t₀
      let a := a_pt t₀
      let b := b_pt t₀
      have hmem_take_lt : ∀ t' ∈ ((List.finRange seq.length).take r).toFinset, t'.1 < r := by
        intro t' ht'
        obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp ht')
        have hj_r : j < r := by simp [List.length_take] at hj; omega
        have hval : t'.1 = j := by
          rw [← hj_eq, List.getElem_take, List.getElem_finRange]
          rfl
        omega
      have ha_not_ends : a ∉ ends_r := by
        rw [hends_r_eq, Finset.mem_union]
        rintro (h1 | h2)
        · exact hseq_disj_ends seq[r] (List.getElem_mem hr_lt) a (List.getLast_mem _) h1
        · rcases Finset.mem_biUnion.mp h2 with ⟨t', ht', hat'⟩
          have ht'_lt := hmem_take_lt t' ht'
          have hne : t₀ ≠ t' := fun h => by have := congrArg Fin.val h; dsimp [t₀] at this; omega
          rcases Finset.mem_insert.mp hat' with hEq | hEq
          · exact (hpts_disj t₀ t' hne).1 hEq
          · exact (hpts_disj t₀ t' hne).2.2 (Finset.mem_singleton.mp hEq)
      have hb_not_ends : b ∉ ends_r := by
        rw [hends_r_eq, Finset.mem_union]
        rintro (h1 | h2)
        · exact hseq_disj_ends (seq[(r + 1) % seq.length]'(Nat.mod_lt _ hs_pos))
            (List.getElem_mem (Nat.mod_lt _ hs_pos)) b (List.head_mem _) h1
        · rcases Finset.mem_biUnion.mp h2 with ⟨t', ht', hbt'⟩
          have ht'_lt := hmem_take_lt t' ht'
          have hne : t₀ ≠ t' := fun h => by have := congrArg Fin.val h; dsimp [t₀] at this; omega
          rcases Finset.mem_insert.mp hbt' with hEq | hEq
          · exact (hpts_disj t' t₀ hne.symm).2.2 hEq.symm
          · exact (hpts_disj t₀ t' hne).2.1 (Finset.mem_singleton.mp hEq)
      have hends_r_sub_Z : ends_r ⊆ Finset.univ.biUnion Z_forbid := by
        rw [hends_r_eq]
        refine Finset.union_subset hends₀_sub ?_
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨t', _, hxt'⟩
        rcases Finset.mem_insert.mp hxt' with rfl | hxt'
        · exact Finset.mem_biUnion.mpr ⟨blk t', Finset.mem_univ _, ha_in_Z t'⟩
        · rw [Finset.mem_singleton.mp hxt']
          exact Finset.mem_biUnion.mpr ⟨blk t', Finset.mem_univ _, hb_in_Z t'⟩
      have hΔHr_disj_prev : Disjoint (ΔH₀ ⊔ H_r) H_prev :=
        disjoint_sup_left.mpr ⟨hΔH₀_disj, (disjoint_sup_right.mp hHr_disj).1⟩
      -- Invoke lift_single_pair!
      obtain ⟨p, hp_nd, hp_len3, hp_head, hp_last, hP_edge, hP_le_Bi, hP_disj_all, hP_card_le,
        hp_int_avoid, hU_next_sub, hU_next_card, hΔH_next_edges, hΔH_next_deg⟩ :=
        lift_single_pair (ΔH_cur := ΔH₀ ⊔ H_r) hB_disj hd hd1 hγ hγ1 hη hη_le hN_min hB_size
          hcd hdeg_H hZ_sub hZ_forbid hH_prev_le hH_prev_deg hH_prev_edges hBudget_Z hBudget_deg
          (sup_le hΔH₀_le hHr_le) hΔHr_disj_prev (fun i => (hUr_sub i).2) hends_r_sub_Z
          hUr_card (by convert hΔHr_edges) (by convert hΔHr_deg)
          (ha_in_Z t₀) (hb_in_Z t₀) (hab_ne t₀) ha_not_ends hb_not_ends
      let P := SimpleGraph.fromEdgeSet {e : Sym2 V | e ∈ listEdges p}
      let U_succ : Fin k → Finset V :=
        fun i => if i = i₀ then U_r i ∪ p.tail.dropLast.toFinset else U_r i
      let ends_succ : Finset V := ends_r ∪ {a, b}
      let paths_succ : ∀ t : Fin seq.length, t.1 < r + 1 → List V :=
        fun t ht => if h : t.1 < r then paths_r t h else p
      have hP_le_iSup : P ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V) :=
        le_trans hP_le_Bi (le_iSup (fun i => inducedSubgraph H (B i : Set V)) i₀)
      have hP_disj_prev0 : Disjoint P (H_prev ⊔ ΔH₀) :=
        disjoint_sup_right.mpr ⟨(disjoint_sup_right.mp hP_disj_all).1,
          (disjoint_sup_right.mp (disjoint_sup_right.mp hP_disj_all).2).1⟩
      have hP_disj_Hr : Disjoint P H_r :=
        (disjoint_sup_right.mp (disjoint_sup_right.mp hP_disj_all).2).2
      have hends_succ_eq : ends_succ =
          ends₀ ∪ ((List.finRange seq.length).take (r + 1)).toFinset.biUnion (fun t => {a_pt t, b_pt t}) := by
        have htake : (List.finRange seq.length).take (r + 1) =
            (List.finRange seq.length).take r ++ [t₀] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp [t₀]
        have hto : ((List.finRange seq.length).take (r + 1)).toFinset =
            ((List.finRange seq.length).take r).toFinset ∪ {t₀} := by
          rw [htake, List.toFinset_append]
          simp
        rw [hto, Finset.union_biUnion, Finset.singleton_biUnion]
        dsimp only [ends_succ, a, b]
        rw [hends_r_eq, Finset.union_assoc]
      have hassoc : ΔH₀ ⊔ (H_r ⊔ P) = (ΔH₀ ⊔ H_r) ⊔ P := (sup_assoc _ _ _).symm
      refine ⟨H_r ⊔ P, U_succ, ends_succ, paths_succ,
        sup_le hHr_le hP_le_iSup,
        disjoint_sup_left.mpr ⟨hHr_disj, hP_disj_prev0⟩, ?_, ?_, ?_,
        fun i => ⟨(hUr_sub i).1.trans (hU_next_sub i).1, (hU_next_sub i).2⟩,
        hends_succ_eq, hU_next_card, ?_, ?_⟩
      · rw [edgeSet_sup, hHr_edge, hP_edge]
        ext e
        simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨t, ht, he⟩ | he)
          · exact ⟨t, by omega, by simpa [paths_succ, ht] using he⟩
          · exact ⟨t₀, by dsimp [t₀]; omega, by simpa [paths_succ, t₀] using he⟩
        · rintro ⟨t, ht, he⟩
          by_cases htr : t.1 < r
          · exact Or.inl ⟨t, htr, by simpa [paths_succ, htr] using he⟩
          · exact Or.inr (by simpa [paths_succ, htr] using he)
      · rw [edgeFinset_card_sup_of_disjoint hP_disj_Hr.symm, Nat.cast_add]
        push_cast
        linarith [hHr_card, hP_card_le]
      · intro t ht
        by_cases htr : t.1 < r
        · simp only [paths_succ, dif_pos htr]
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpr t htr
          refine ⟨h1, h2, h3, h4, fun x hx => (hU_next_sub (blk t)).1 (h5 x hx), ?_⟩
          intro t' ht' hne x hx hx'
          by_cases ht'r : t'.1 < r
          · simp only [dif_pos ht'r] at hx'
            exact h6 t' ht'r hne x hx hx'
          · simp only [dif_neg ht'r] at hx'
            have hxU := h5 x hx
            have hxAv := hp_int_avoid x hx'
            by_cases hblk_eq : blk t = i₀
            · rw [hblk_eq] at hxU
              exact (Finset.mem_sdiff.mp hxAv).2 (Finset.mem_union_right _ hxU)
            · exact Finset.disjoint_left.mp (hB_disj hblk_eq)
                (Finset.mem_sdiff.mp ((hUr_sub (blk t)).2 hxU)).1 (Finset.mem_sdiff.mp hxAv).1
        · have ht_eq : t = t₀ := Fin.ext (by dsimp [t₀]; omega)
          subst ht_eq
          simp only [paths_succ, dif_neg htr]
          refine ⟨hp_nd, hp_len3, hp_head, hp_last, ?_, ?_⟩
          · intro x hx
            dsimp only [U_succ, i₀]
            rw [if_pos rfl]
            exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
          · intro t' ht' hne x hx hx'
            have ht'r : t'.1 < r := by
              have : t'.1 ≠ r := fun h => hne (Fin.ext (by dsimp [t₀]; omega))
              omega
            simp only [dif_pos ht'r] at hx'
            have hxU := (hpr t' ht'r).2.2.2.2.1 x hx'
            have hxAv := hp_int_avoid x hx
            by_cases hblk_eq : blk t' = i₀
            · rw [hblk_eq] at hxU
              exact (Finset.mem_sdiff.mp hxAv).2 (Finset.mem_union_right _ hxU)
            · exact Finset.disjoint_left.mp (hB_disj hblk_eq)
                (Finset.mem_sdiff.mp ((hUr_sub (blk t')).2 hxU)).1 (Finset.mem_sdiff.mp hxAv).1
      · intro i
        rw [edgeFinset_card_eq_of_eq (congrArg (fun G => inducedSubgraph G (B i : Set V)) hassoc)]
        exact hΔH_next_edges i
      · intro i v hv
        rw [degree_eq_of_eq (i₂ := Fintype.ofFinite _) hassoc v]
        convert hΔH_next_deg i v hv
  -- Instantiate hbuild at m = seq.length and assemble the single simple cycle
  obtain ⟨H_cyc, U₁, ends₁, paths_all, hH_le, hH_disj, hH_edge, hH_card, hp_all,
    hU₁_sub, hends₁_eq, hU₁_card, hΔH_edges, hΔH_deg⟩ := hbuild seq.length le_rfl
  let paths : Fin seq.length → List V := fun t => paths_all t t.2
  have hF_edge : F_seq.edgeSet = ⋃ t : Fin seq.length, {e : Sym2 V | e ∈ listEdges seq[t.1]} := by
    apply edgeSet_fromEdgeSet_of_nodiag
    intro e he
    rcases Set.mem_iUnion.mp he with ⟨t, het⟩
    rcases mem_listEdges_iff.mp het with ⟨j, hj, rfl⟩
    rw [Sym2.mk_isDiag_iff]
    intro hEq
    have hinj := List.nodup_iff_injective_getElem.mp (hseq_t_nd t)
    have hidx := congrArg Fin.val (hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨j + 1, hj⟩) hEq)
    dsimp at hidx; omega
  have hH_edge' : H_cyc.edgeSet = ⋃ t : Fin seq.length, {e : Sym2 V | e ∈ listEdges (paths t)} := by
    rw [hH_edge]
    ext e
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, paths]
    exact ⟨fun ⟨t, _, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨t, t.2, h⟩⟩
  have hcyc_decomp : HasCycleEdgeDecomp (F_seq ⊔ H_cyc) 1 := by
    refine cycle_from_links_and_paths hseq_ne hseq_t_nd hseq_t_len hseq_vdisj
      (fun t => (hp_all t t.2).1)
      (fun t => (hp_all t t.2).2.1)
      (fun t => (hp_all t t.2).2.2.1)
      (fun t => (hp_all t t.2).2.2.2.1)
      ?_ ?_ hF_edge hH_edge'
    · intro t₁ t₂ x hx hx2
      have hxU := (hp_all t₁ t₁.2).2.2.2.2.1 x hx
      have hxBZ := (hU₁_sub (blk t₁)).2 hxU
      have hxB := (Finset.mem_sdiff.mp hxBZ).1
      have hxnotZ := (Finset.mem_sdiff.mp hxBZ).2
      exact hxnotZ (hseq_in_Z seq[t₂.1] (List.getElem_mem t₂.2) (blk t₁) x hx2 hxB)
    · intro t₁ t₂ hne x hx1 hx2
      exact (hp_all t₁ t₁.2).2.2.2.2.2 t₂ t₂.2 hne x hx1 hx2
  have hends_sub1 : ends₀ ⊆ ends₁ := by rw [hends₁_eq]; exact Finset.subset_union_left
  have hends_sub2 : ends₁ ⊆ ends₀ ∪ seq.toFinset.biUnion (fun ℓ => ℓ.toFinset ∩ Finset.univ.biUnion B) := by
    rw [hends₁_eq]
    refine Finset.union_subset_union_right ?_
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨t, _, hxt⟩
    rcases Finset.mem_insert.mp hxt with rfl | hxt
    · refine Finset.mem_biUnion.mpr ⟨seq[t.1], List.mem_toFinset.mpr (List.getElem_mem t.2),
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.getLast_mem _),
          Finset.mem_biUnion.mpr ⟨blk t, Finset.mem_univ _, hblk_a t⟩⟩⟩
    · rw [Finset.mem_singleton.mp hxt]
      refine Finset.mem_biUnion.mpr ⟨seq[(t.1 + 1) % seq.length]'(Nat.mod_lt _ hs_pos),
        List.mem_toFinset.mpr (List.getElem_mem (Nat.mod_lt _ hs_pos)),
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.head_mem _),
          Finset.mem_biUnion.mpr ⟨blk t, Finset.mem_univ _, hblk_b t⟩⟩⟩
  have hends_sub_Z : ends₁ ⊆ Finset.univ.biUnion Z_forbid := by
    rw [hends₁_eq]
    refine Finset.union_subset hends₀_sub ?_
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨t, _, hxt⟩
    rcases Finset.mem_insert.mp hxt with rfl | hxt
    · exact Finset.mem_biUnion.mpr ⟨blk t, Finset.mem_univ _, ha_in_Z t⟩
    · rw [Finset.mem_singleton.mp hxt]
      exact Finset.mem_biUnion.mpr ⟨blk t, Finset.mem_univ _, hb_in_Z t⟩
  exact ⟨H_cyc, U₁, ends₁, hH_le, hH_disj, hcyc_decomp, hH_card, hU₁_sub,
    hends_sub1, hends_sub2, hends_sub_Z, hU₁_card, hΔH_edges, hΔH_deg⟩

open Classical in
/-- Lift a list `𝒞` of pairwise vertex-disjoint valid link-cycles into at most `𝒞.length`
simple cycles. -/
private lemma lift_link_cycles {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {H H_prev : SimpleGraph V} {B : Fin k → Finset V} {W : Finset V}
    {Z_forbid : Fin k → Finset V} {𝒞 : List (List (List V))}
    {d γ η N_min : ℝ} {Δ : ℕ}
    (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hd : 0 < d) (hd1 : d ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η) (hη_le : η ≤ γ / 4)
    (hN_min : 0 < N_min) (hB_size : ∀ i : Fin k, N_min ≤ ((B i).card : ℝ))
    (hcd : ∀ i : Fin k, IsCutDense H (B i) d)
    (hdeg_H : ∀ i : Fin k, ∀ v ∈ B i, γ * ((B i).card : ℝ) ≤ ((H.neighborFinset v ∩ B i).card : ℝ))
    (hZ_sub : ∀ i : Fin k, Z_forbid i ⊆ B i)
    (hZ_forbid : ∀ i : Fin k, ((Z_forbid i).card : ℝ) < d * γ ^ 2 / 320 * ((B i).card : ℝ))
    (hH_prev_le : H_prev ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V))
    (hH_prev_deg : ∀ i : Fin k, ∀ v ∈ B i,
      (H_prev.degree v : ℝ) ≤ η * ((B i).card : ℝ) + 2 + (Δ : ℝ))
    (hH_prev_edges : ∀ i : Fin k,
      ((inducedSubgraph H_prev (B i : Set V)).edgeFinset.card : ℝ) +
        ((Z_forbid i).card : ℝ) / 2 * (6 / γ + 2) ≤
        (Δ : ℝ) * ((B i).card : ℝ) / 2 * (6 / γ + 2))
    (hBudget_Z : (Δ : ℝ) * (6 / γ + 2) / η < d * γ / 64 * N_min)
    (hBudget_deg : (Δ : ℝ) + 2 ≤ γ / 4 * N_min)
    (h𝒞_cyc : ∀ seq ∈ 𝒞, IsValidLinkCycle' B W seq)
    (h𝒞_vdisj : ∀ a b : Fin 𝒞.flatten.length, a ≠ b →
      ∀ x ∈ 𝒞.flatten[a.1], x ∉ 𝒞.flatten[b.1])
    (h𝒞_in_Z : ∀ ℓ ∈ 𝒞.flatten, ∀ i : Fin k, ∀ x ∈ ℓ, x ∈ B i → x ∈ Z_forbid i)
    (h𝒞_disj_H : Disjoint (linksGraph 𝒞.flatten.toFinset)
      (⨆ i : Fin k, inducedSubgraph H (B i : Set V))) :
    ∃ ΔH : SimpleGraph V,
      ΔH ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V) ∧
      Disjoint ΔH H_prev ∧
      HasCycleEdgeDecomp (linksGraph 𝒞.flatten.toFinset ⊔ ΔH) 𝒞.length ∧
      (ΔH.edgeFinset.card : ℝ) ≤ (𝒞.flatten.length : ℝ) * (6 / γ + 2) ∧
      (∀ i : Fin k,
        ((inducedSubgraph ΔH (B i : Set V)).edgeFinset.card : ℝ) ≤
          ((Z_forbid i).card : ℝ) / 2 * (6 / γ + 2)) ∧
      (∀ i : Fin k, ∀ v ∈ B i,
        (v ∈ Z_forbid i → ΔH.degree v ≤ 1) ∧
        (v ∉ Z_forbid i →
          ΔH.degree v = 0 ∨ (ΔH.degree v = 2 ∧ (H_prev.degree v : ℝ) < η * ((B i).card : ℝ)))) := by
  -- Prove stronger invariant tracking U and ends across induction on 𝒞
  suffices h : ∃ (ΔH : SimpleGraph V) (U : Fin k → Finset V) (ends : Finset V),
      ΔH ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V) ∧
      Disjoint ΔH H_prev ∧
      HasCycleEdgeDecomp (linksGraph 𝒞.flatten.toFinset ⊔ ΔH) 𝒞.length ∧
      (ΔH.edgeFinset.card : ℝ) ≤ (𝒞.flatten.length : ℝ) * (6 / γ + 2) ∧
      (∀ i : Fin k, U i ⊆ B i \ Z_forbid i) ∧
      ends ⊆ 𝒞.flatten.toFinset.biUnion (fun ℓ => ℓ.toFinset ∩ Finset.univ.biUnion B) ∧
      ends ⊆ Finset.univ.biUnion Z_forbid ∧
      (∀ i : Fin k, ((U i).card : ℝ) ≤ ((ends ∩ B i).card : ℝ) / 2 * (6 / γ + 1)) ∧
      (∀ i : Fin k,
        ((inducedSubgraph ΔH (B i : Set V)).edgeFinset.card : ℝ) ≤
          ((ends ∩ B i).card : ℝ) / 2 * (6 / γ + 2)) ∧
      (∀ i : Fin k, ∀ v ∈ B i,
        (v ∈ Z_forbid i → (v ∈ ends → ΔH.degree v ≤ 1) ∧ (v ∉ ends → ΔH.degree v = 0)) ∧
        (v ∉ Z_forbid i →
          (v ∈ U i → ΔH.degree v = 2 ∧ (H_prev.degree v : ℝ) < η * ((B i).card : ℝ)) ∧
          (v ∉ U i → ΔH.degree v = 0))) by
    obtain ⟨ΔH, U, ends, h1, h2, h3, h4, _, _, hends_Z, _, h6, h7⟩ := h
    refine ⟨ΔH, h1, h2, h3, h4, ?_, ?_⟩
    · intro i
      have hsub : ends ∩ B i ⊆ Z_forbid i := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxe, hxB⟩
        rcases Finset.mem_biUnion.mp (hends_Z hxe) with ⟨j, _, hxZj⟩
        have hji : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hB_disj hne) (hZ_sub j hxZj) hxB
        exact hji ▸ hxZj
      have hle : ((ends ∩ B i).card : ℝ) ≤ ((Z_forbid i).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h62 : (0 : ℝ) ≤ 6 / γ + 2 := by positivity
      exact le_trans (h6 i) (by gcongr)
    · intro i v hv
      refine ⟨fun hvZ => ?_, fun hvnotZ => ?_⟩
      · by_cases hve : v ∈ ends
        · exact ((h7 i v hv).1 hvZ).1 hve
        · rw [((h7 i v hv).1 hvZ).2 hve]; omega
      · by_cases hvU : v ∈ U i
        · exact Or.inr (((h7 i v hv).2 hvnotZ).1 hvU)
        · exact Or.inl (((h7 i v hv).2 hvnotZ).2 hvU)
  induction 𝒞 with
  | nil =>
    refine ⟨⊥, fun _ => ∅, ∅, bot_le, disjoint_bot_left, ?_, by simp,
      fun _ => Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _,
      fun _ => by simp, ?_, fun _ _ _ => by simp⟩
    · simp [linksGraph_empty, hasCycleEdgeDecomp_bot]
    · intro i
      have hbot : inducedSubgraph (⊥ : SimpleGraph V) (B i : Set V) = ⊥ := by
        ext x y; simp [inducedSubgraph]
      rw [edgeFinset_card_eq_of_eq hbot]; simp
  | cons seq rest ih =>
    have hrest_cyc : ∀ s ∈ rest, IsValidLinkCycle' B W s := fun s hs =>
      h𝒞_cyc s (List.mem_cons_of_mem _ hs)
    have hseq_cyc : IsValidLinkCycle' B W seq := h𝒞_cyc seq (List.mem_cons_self ..)
    have hflat_eq : (seq :: rest).flatten = seq ++ rest.flatten := List.flatten_cons
    have hrest_vdisj : ∀ a b : Fin rest.flatten.length, a ≠ b →
        ∀ x ∈ rest.flatten[a.1], x ∉ rest.flatten[b.1] := by
      intro a b hne x hx1 hx2
      have ha2 := a.2
      have hb2 := b.2
      let a' : Fin (seq :: rest).flatten.length :=
        ⟨seq.length + a.1, by rw [hflat_eq, List.length_append]; omega⟩
      let b' : Fin (seq :: rest).flatten.length :=
        ⟨seq.length + b.1, by rw [hflat_eq, List.length_append]; omega⟩
      have hne' : a' ≠ b' := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [a', b'] at this; omega))
      have ha_eq : (seq :: rest).flatten[a'.1] = rest.flatten[a.1] := by
        simp only [hflat_eq, a', List.getElem_append_right (Nat.le_add_right _ _)]
        congr 1; omega
      have hb_eq : (seq :: rest).flatten[b'.1] = rest.flatten[b.1] := by
        simp only [hflat_eq, b', List.getElem_append_right (Nat.le_add_right _ _)]
        congr 1; omega
      exact h𝒞_vdisj a' b' hne' x (ha_eq ▸ hx1) (hb_eq ▸ hx2)
    have hseq_vdisj : ∀ a b : Fin seq.length, a ≠ b → ∀ x ∈ seq[a.1], x ∉ seq[b.1] := by
      intro a b hne x hx1 hx2
      have ha2 := a.2
      have hb2 := b.2
      let a' : Fin (seq :: rest).flatten.length :=
        ⟨a.1, by rw [hflat_eq, List.length_append]; omega⟩
      let b' : Fin (seq :: rest).flatten.length :=
        ⟨b.1, by rw [hflat_eq, List.length_append]; omega⟩
      have hne' : a' ≠ b' := fun h => by
        have hv := congrArg Fin.val h
        dsimp [a', b'] at hv
        exact hne (Fin.ext hv)
      have ha_eq : (seq :: rest).flatten[a'.1] = seq[a.1] := by
        simp only [hflat_eq, a', List.getElem_append_left a.2]
      have hb_eq : (seq :: rest).flatten[b'.1] = seq[b.1] := by
        simp only [hflat_eq, b', List.getElem_append_left b.2]
      exact h𝒞_vdisj a' b' hne' x (ha_eq ▸ hx1) (hb_eq ▸ hx2)
    have hcross_vdisj : ∀ ℓ₁ ∈ seq, ∀ ℓ₂ ∈ rest.flatten, ∀ x ∈ ℓ₁, x ∉ ℓ₂ := by
      intro ℓ₁ h1 ℓ₂ h2 x hx1 hx2
      obtain ⟨j₁, hj₁, rfl⟩ := List.getElem_of_mem h1
      obtain ⟨j₂, hj₂, rfl⟩ := List.getElem_of_mem h2
      let a' : Fin (seq :: rest).flatten.length :=
        ⟨j₁, by rw [hflat_eq, List.length_append]; omega⟩
      let b' : Fin (seq :: rest).flatten.length :=
        ⟨seq.length + j₂, by rw [hflat_eq, List.length_append]; omega⟩
      have hne' : a' ≠ b' := fun h => by have := congrArg Fin.val h; dsimp [a', b'] at this; omega
      have ha_eq : (seq :: rest).flatten[a'.1] = seq[j₁] := by
        simp only [hflat_eq, a', List.getElem_append_left hj₁]
      have hb_eq : (seq :: rest).flatten[b'.1] = rest.flatten[j₂] := by
        simp only [hflat_eq, b', List.getElem_append_right (Nat.le_add_right _ _)]
        congr 1; omega
      exact h𝒞_vdisj a' b' hne' x (ha_eq ▸ hx1) (hb_eq ▸ hx2)
    have hrest_in_Z : ∀ ℓ ∈ rest.flatten, ∀ i : Fin k, ∀ x ∈ ℓ, x ∈ B i → x ∈ Z_forbid i :=
      fun ℓ hℓ => h𝒞_in_Z ℓ (hflat_eq ▸ List.mem_append_right _ hℓ)
    have hseq_in_Z : ∀ ℓ ∈ seq, ∀ i : Fin k, ∀ x ∈ ℓ, x ∈ B i → x ∈ Z_forbid i :=
      fun ℓ hℓ => h𝒞_in_Z ℓ (hflat_eq ▸ List.mem_append_left _ hℓ)
    have htoFin_split : (seq :: rest).flatten.toFinset = seq.toFinset ∪ rest.flatten.toFinset := by
      rw [hflat_eq, List.toFinset_append]
    have hrest_disj_H : Disjoint (linksGraph rest.flatten.toFinset)
        (⨆ i : Fin k, inducedSubgraph H (B i : Set V)) :=
      h𝒞_disj_H.mono_left (linksGraph_mono (htoFin_split ▸ Finset.subset_union_right))
    obtain ⟨ΔH₀, U₀, ends₀, hΔH₀_le, hΔH₀_disj, hΔH₀_decomp, hΔH₀_card, hU₀_sub,
      hends₀_in_rest, hends₀_Z, hU₀_card, hΔH₀_edges, hΔH₀_deg⟩ :=
      ih hrest_cyc hrest_vdisj hrest_in_Z hrest_disj_H
    have hseq_disj_ends : ∀ ℓ ∈ seq, ∀ x ∈ ℓ, x ∉ ends₀ := by
      intro ℓ hℓ x hx hxe
      rcases Finset.mem_biUnion.mp (hends₀_in_rest hxe) with ⟨ℓ₂, hℓ₂, hx₂⟩
      exact hcross_vdisj ℓ hℓ ℓ₂ (List.mem_toFinset.mp hℓ₂) x hx
        (List.mem_toFinset.mp (Finset.mem_inter.mp hx₂).1)
    let F_seq := SimpleGraph.fromEdgeSet (⋃ t : Fin seq.length, {e : Sym2 V | e ∈ listEdges seq[t.1]})
    have hF_seq_eq : F_seq = linksGraph seq.toFinset := by
      ext u v
      simp only [F_seq, linksGraph, fromEdgeSet_adj, Set.mem_iUnion, Set.mem_ofPred_eq,
        List.mem_toFinset]
      constructor
      · rintro ⟨⟨t, he⟩, hne⟩
        exact ⟨⟨seq[t.1], List.getElem_mem t.2, he⟩, hne⟩
      · rintro ⟨⟨ℓ, hℓ, he⟩, hne⟩
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hℓ
        exact ⟨⟨⟨t, ht⟩, he⟩, hne⟩
    have hseq_disj_H : Disjoint F_seq (⨆ i : Fin k, inducedSubgraph H (B i : Set V)) := by
      rw [hF_seq_eq]
      exact h𝒞_disj_H.mono_left (linksGraph_mono (htoFin_split ▸ Finset.subset_union_left))
    obtain ⟨H_cyc, U₁, ends₁, hHcyc_le, hHcyc_disj, hHcyc_decomp, hHcyc_card, hU₁_sub,
      _, hends₁_sub, hends₁_Z, hU₁_card, hΔH₁_edges, hΔH₁_deg⟩ :=
      lift_one_cycle hB_disj hd hd1 hγ hγ1 hη hη_le hN_min hB_size hcd hdeg_H
        hZ_sub hZ_forbid hH_prev_le hH_prev_deg hH_prev_edges hBudget_Z hBudget_deg
        hseq_cyc hseq_vdisj hseq_in_Z hseq_disj_ends hseq_disj_H
        hΔH₀_le hΔH₀_disj hU₀_sub hends₀_Z hU₀_card hΔH₀_edges hΔH₀_deg
    have hHcyc_disj_prev : Disjoint H_cyc H_prev := (disjoint_sup_right.mp hHcyc_disj).1
    have hHcyc_disj_ΔH₀ : Disjoint H_cyc ΔH₀ := (disjoint_sup_right.mp hHcyc_disj).2
    have hFseq_disj_Frest : Disjoint (linksGraph seq.toFinset) (linksGraph rest.flatten.toFinset) := by
      refine linksGraph_disjoint_of_edge_disjoint fun ℓ₁ h1 ℓ₂ h2 => ?_
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases mem_listEdges_iff.mp (List.mem_toFinset.mp he1) with ⟨j₁, hj₁, rfl⟩
      rcases mem_listEdges_iff.mp (List.mem_toFinset.mp he2) with ⟨j₂, hj₂, hpair⟩
      rw [Sym2.eq_iff] at hpair
      have h1' := List.mem_toFinset.mp h1
      have h2' := List.mem_toFinset.mp h2
      have hm1 : ℓ₁[j₁]'(by omega) ∈ ℓ₁ := List.getElem_mem _
      have hm2a : ℓ₂[j₂]'(by omega) ∈ ℓ₂ := List.getElem_mem _
      have hm2b : ℓ₂[j₂ + 1]'hj₂ ∈ ℓ₂ := List.getElem_mem _
      rcases hpair with ⟨hA, _⟩ | ⟨hA, _⟩
      · exact hcross_vdisj ℓ₁ h1' ℓ₂ h2' _ hm1 (hA ▸ hm2a)
      · exact hcross_vdisj ℓ₁ h1' ℓ₂ h2' _ hm1 (hA ▸ hm2b)
    have hFseq_disj_ΔH₀ : Disjoint (linksGraph seq.toFinset) ΔH₀ :=
      (hF_seq_eq ▸ hseq_disj_H).mono_right hΔH₀_le
    have hFrest_disj_Hcyc : Disjoint (linksGraph rest.flatten.toFinset) H_cyc :=
      hrest_disj_H.mono_right hHcyc_le
    have hdisj_all : Disjoint (linksGraph seq.toFinset ⊔ H_cyc)
        (linksGraph rest.flatten.toFinset ⊔ ΔH₀) :=
      disjoint_sup_left.mpr
        ⟨disjoint_sup_right.mpr ⟨hFseq_disj_Frest, hFseq_disj_ΔH₀⟩,
         disjoint_sup_right.mpr ⟨hFrest_disj_Hcyc.symm, hHcyc_disj_ΔH₀⟩⟩
    have hsup_eq : linksGraph (seq :: rest).flatten.toFinset ⊔ (ΔH₀ ⊔ H_cyc) =
        (linksGraph seq.toFinset ⊔ H_cyc) ⊔ (linksGraph rest.flatten.toFinset ⊔ ΔH₀) := by
      rw [htoFin_split, linksGraph_union]
      ac_rfl
    refine ⟨ΔH₀ ⊔ H_cyc, U₁, ends₁, sup_le hΔH₀_le hHcyc_le,
      disjoint_sup_left.mpr ⟨hΔH₀_disj, hHcyc_disj_prev⟩, ?_, ?_,
      fun i => (hU₁_sub i).2, ?_, hends₁_Z, hU₁_card, by convert hΔH₁_edges, by convert hΔH₁_deg⟩
    · rw [hsup_eq, List.length_cons, Nat.add_comm]
      change HasCycleEdgeDecomp (F_seq ⊔ H_cyc) 1 at hHcyc_decomp
      rw [hF_seq_eq] at hHcyc_decomp
      exact hasCycleEdgeDecomp_sup hdisj_all hHcyc_decomp hΔH₀_decomp
    · rw [edgeFinset_card_sup_of_disjoint hHcyc_disj_ΔH₀.symm, hflat_eq, List.length_append,
        Nat.cast_add, Nat.cast_add]
      linarith [hΔH₀_card, hHcyc_card]
    · refine hends₁_sub.trans ?_
      rw [htoFin_split, Finset.union_biUnion]
      exact Finset.union_subset (hends₀_in_rest.trans Finset.subset_union_right)
        Finset.subset_union_left

open Classical in
/-- **Lifting one vertex-disjoint chunk `M`**: partitions `M` into intra-block and cross-block
links, extracts a parity-fixing forest `D` (`≤ k` links, `≤ 2k` single edges) and `≤ k` Eulerian
closed trails on `M_cross \ D`, lifts all intra-block and cross-block cycles using at most `2k`
simple cycles, giving `HasCycleEdgeDecomp (linksGraph M ⊔ ΔH) (4 * k)` with full edge and degree
control. -/
theorem lift_one_chunk {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {H H_prev : SimpleGraph V} {B : Fin k → Finset V} {W : Finset V} {M : Finset (List V)}
    {d γ η N_min : ℝ} {Δ : ℕ}
    (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hd : 0 < d) (hd1 : d ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η) (hη_le : η ≤ γ / 4)
    (hN_min : 0 < N_min) (hB_size : ∀ i : Fin k, N_min ≤ ((B i).card : ℝ))
    (hcd : ∀ i : Fin k, IsCutDense H (B i) d)
    (hdeg_H : ∀ i : Fin k, ∀ v ∈ B i, γ * ((B i).card : ℝ) ≤ ((H.neighborFinset v ∩ B i).card : ℝ))
    (hM_valid : ∀ ℓ ∈ M, IsValidLink B W ℓ)
    (hM_vdisj : ∀ ℓ₁ ∈ M, ∀ ℓ₂ ∈ M, ℓ₁ ≠ ℓ₂ → ∀ x ∈ ℓ₁, x ∉ ℓ₂)
    (hM_disj_H : Disjoint (linksGraph M) (⨆ i : Fin k, inducedSubgraph H (B i : Set V)))
    (hZ_forbid : ∀ i : Fin k,
      ((M.biUnion (fun ℓ => ℓ.toFinset ∩ B i)).card : ℝ) < d * γ ^ 2 / 320 * ((B i).card : ℝ))
    (hH_prev_le : H_prev ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V))
    (hH_prev_deg : ∀ i : Fin k, ∀ v ∈ B i,
      (H_prev.degree v : ℝ) ≤ η * ((B i).card : ℝ) + 2 + (Δ : ℝ))
    (hH_prev_edges : ∀ i : Fin k,
      ((inducedSubgraph H_prev (B i : Set V)).edgeFinset.card : ℝ) +
        ((M.biUnion (fun ℓ => ℓ.toFinset ∩ B i)).card : ℝ) / 2 * (6 / γ + 2) ≤
        (Δ : ℝ) * ((B i).card : ℝ) / 2 * (6 / γ + 2))
    (hBudget_Z : (Δ : ℝ) * (6 / γ + 2) / η < d * γ / 64 * N_min)
    (hBudget_deg : (Δ : ℝ) + 2 ≤ γ / 4 * N_min) :
    let Z_forbid : Fin k → Finset V := fun i => M.biUnion (fun ℓ => ℓ.toFinset ∩ B i)
    ∃ ΔH : SimpleGraph V,
      ΔH ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V) ∧
      Disjoint ΔH H_prev ∧
      HasCycleEdgeDecomp (linksGraph M ⊔ ΔH) (4 * k) ∧
      (ΔH.edgeFinset.card : ℝ) ≤ (M.card : ℝ) * (6 / γ + 2) ∧
      (∀ i : Fin k,
        ((inducedSubgraph ΔH (B i : Set V)).edgeFinset.card : ℝ) ≤
          ((Z_forbid i).card : ℝ) / 2 * (6 / γ + 2)) ∧
      (∀ i : Fin k, ∀ v ∈ B i,
        (v ∈ Z_forbid i → ΔH.degree v ≤ 1) ∧
        (v ∉ Z_forbid i →
          ΔH.degree v = 0 ∨ (ΔH.degree v = 2 ∧ (H_prev.degree v : ℝ) < η * ((B i).card : ℝ)))) := by
  intro Z_forbid
  by_cases hk : k = 0
  · subst hk
    have hM0 : M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      have hcore := (isValidLink_ends_mem_core (hM_valid ℓ hℓ) (isValidLink_ne_nil (hM_valid ℓ hℓ))).1
      rcases Finset.mem_biUnion.mp hcore with ⟨i, _, _⟩
      exact Fin.elim0 i
    subst hM0
    refine ⟨⊥, bot_le, disjoint_bot_left, ?_, by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    simp [linksGraph_empty, hasCycleEdgeDecomp_bot]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    let i₀_def : Fin k := ⟨0, hk_pos⟩
    -- Block-endpoint map for links in M
    let ep : List V → Fin k × Fin k := fun ℓ =>
      if h : ℓ ∈ M then
        let hv := isValidLink_ends_mem_core (hM_valid ℓ h) (isValidLink_ne_nil (hM_valid ℓ h))
        (blockOf B (ℓ.head (isValidLink_ne_nil (hM_valid ℓ h))) hv.1,
         blockOf B (ℓ.getLast (isValidLink_ne_nil (hM_valid ℓ h))) hv.2)
      else (i₀_def, i₀_def)
    have hep_mem : ∀ ℓ (h : ℓ ∈ M),
        ℓ.head (isValidLink_ne_nil (hM_valid ℓ h)) ∈ B (ep ℓ).1 ∧
        ℓ.getLast (isValidLink_ne_nil (hM_valid ℓ h)) ∈ B (ep ℓ).2 := by
      intro ℓ h
      simp only [ep, dif_pos h]
      exact ⟨mem_blockOf _, mem_blockOf _⟩
    let M_intra : Finset (List V) := M.filter (fun ℓ => (ep ℓ).1 = (ep ℓ).2)
    let M_cross : Finset (List V) := M.filter (fun ℓ => (ep ℓ).1 ≠ (ep ℓ).2)
    have hM_split : M_intra ∪ M_cross = M := by
      ext ℓ; simp only [M_intra, M_cross, Finset.mem_union, Finset.mem_filter]; tauto
    have hM_disj_ic : Disjoint M_intra M_cross := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    -- Parity-fixing forest D and Euler closed-trail decomposition 𝒯 on M_cross
    have hcross_loop : ∀ ℓ ∈ M_cross, (ep ℓ).1 ≠ (ep ℓ).2 :=
      fun ℓ h => (Finset.mem_filter.mp h).2
    obtain ⟨D, hD_sub, hD_card, _, hDeven⟩ :=
      exists_parity_fixing_forest M_cross ep hcross_loop
    obtain ⟨𝒯, h𝒯, h𝒯_len⟩ :=
      exists_euler_trail_decomp (M_cross \ D) ep
        (fun ℓ h => hcross_loop ℓ (Finset.mem_sdiff.mp h).1) hDeven
    -- Convert intra-block links and cross-block trails into cyclic link sequences
    let M_intra_i : Fin k → Finset (List V) := fun i => M_intra.filter (fun ℓ => (ep ℓ).1 = i)
    let 𝒞_intra : List (List (List V)) :=
      (List.finRange k).filterMap (fun i => if (M_intra_i i).Nonempty then some (M_intra_i i).toList else none)
    let orientLink : List V × Bool → List V := fun o => if o.2 then o.1 else o.1.reverse
    let 𝒞_cross : List (List (List V)) := 𝒯.map (fun t => t.map orientLink)
    let 𝒞 : List (List (List V)) := 𝒞_intra ++ 𝒞_cross
    have h𝒞_len : 𝒞.length ≤ 2 * k := by
      have h1 : 𝒞_intra.length ≤ k := by
        calc 𝒞_intra.length ≤ (List.finRange k).length := List.length_filterMap_le _ _
          _ = k := List.length_finRange
      have h2 : 𝒞_cross.length ≤ k := by simpa [𝒞_cross] using h𝒯_len
      simp only [𝒞, List.length_append]
      omega
    -- Track the underlying unoriented link list: every element of 𝒞.flatten comes from a distinct link in M \ D
    let baseList : List (List V) := 𝒞_intra.flatten ++ (𝒯.flatten).map Prod.fst
    have hbase_nodup : baseList.Nodup := by
      rw [List.nodup_append]
      have hintra_nd : 𝒞_intra.flatten.Nodup := by
        rw [List.nodup_flatten]
        refine ⟨?_, ?_⟩
        · intro s hs
          rcases List.mem_filterMap.mp hs with ⟨i, _, hi⟩
          by_cases hne : (M_intra_i i).Nonempty
          · simp only [hne, ↓reduceIte, Option.some.injEq] at hi
            subst hi
            exact Finset.nodup_toList _
          · simp only [hne, ↓reduceIte, reduceCtorEq] at hi
        · -- Pairwise disjointness among distinct intra-block lists
          have hfm_pw : ∀ (L : List (Fin k)), L.Nodup →
              (L.filterMap (fun i =>
                if (M_intra_i i).Nonempty then some (M_intra_i i).toList else none)).Pairwise
                List.Disjoint := by
            intro L hL
            induction L with
            | nil => simp
            | cons i is ih =>
              rw [List.nodup_cons] at hL
              simp only [List.filterMap_cons]
              by_cases hne : (M_intra_i i).Nonempty
              · simp only [hne, ↓reduceIte, List.pairwise_cons]
                refine ⟨?_, ih hL.2⟩
                intro s hs ℓ h1 h2
                rcases List.mem_filterMap.mp hs with ⟨j, hj, hjeq⟩
                by_cases hnej : (M_intra_i j).Nonempty
                · simp only [hnej, ↓reduceIte, Option.some.injEq] at hjeq
                  subst hjeq
                  rw [Finset.mem_toList] at h1 h2
                  have he1 := (Finset.mem_filter.mp h1).2
                  have he2 := (Finset.mem_filter.mp h2).2
                  exact hL.1 ((he1.symm.trans he2) ▸ hj)
                · simp only [hnej, ↓reduceIte, reduceCtorEq] at hjeq
              · simp only [hne, ↓reduceIte]
                exact ih hL.2
          exact hfm_pw (List.finRange k) (List.nodup_finRange k)
      refine ⟨hintra_nd, h𝒯.2.1, fun ℓ₁ h1 ℓ₂ h2 hEq => ?_⟩
      subst hEq
      rcases List.mem_flatten.mp h1 with ⟨s, hs, hℓs⟩
      rcases List.mem_filterMap.mp hs with ⟨i, _, hi⟩
      by_cases hne : (M_intra_i i).Nonempty
      · simp only [hne, ↓reduceIte, Option.some.injEq] at hi
        subst hi
        have hℓ_intra : ℓ₁ ∈ M_intra := (Finset.mem_filter.mp (Finset.mem_toList.mp hℓs)).1
        have hℓ_cross : ℓ₁ ∈ M_cross \ D := by
          rw [← h𝒯.2.2, List.mem_toFinset]; exact h2
        exact Finset.disjoint_left.mp hM_disj_ic hℓ_intra (Finset.mem_sdiff.mp hℓ_cross).1
      · simp only [hne, ↓reduceIte, reduceCtorEq] at hi
    have hbase_toFinset : baseList.toFinset = M \ D := by
      have hintra_toFin : 𝒞_intra.flatten.toFinset = M_intra := by
        ext ℓ
        simp only [List.mem_toFinset, List.mem_flatten, 𝒞_intra, List.mem_filterMap,
          List.mem_finRange, true_and]
        constructor
        · rintro ⟨s, ⟨i, hi⟩, hℓs⟩
          by_cases hne : (M_intra_i i).Nonempty
          · simp only [hne, ↓reduceIte, Option.some.injEq] at hi
            subst hi
            exact (Finset.mem_filter.mp (Finset.mem_toList.mp hℓs)).1
          · simp only [hne, ↓reduceIte, reduceCtorEq] at hi
        · intro hℓ
          have hmem : ℓ ∈ M_intra_i (ep ℓ).1 := Finset.mem_filter.mpr ⟨hℓ, rfl⟩
          refine ⟨(M_intra_i (ep ℓ).1).toList, ⟨(ep ℓ).1, ?_⟩, Finset.mem_toList.mpr hmem⟩
          rw [if_pos ⟨ℓ, hmem⟩]
      rw [List.toFinset_append, hintra_toFin, h𝒯.2.2]
      ext ℓ
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (h1 | ⟨h2, hnD⟩)
        · exact ⟨(Finset.mem_filter.mp h1).1, fun hD =>
            Finset.disjoint_left.mp hM_disj_ic h1 (hD_sub hD)⟩
        · exact ⟨(Finset.mem_filter.mp h2).1, hnD⟩
      · rintro ⟨hM, hnD⟩
        rcases Finset.mem_union.mp (hM_split.symm ▸ hM) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨h2, hnD⟩
    -- Correspondence between 𝒞.flatten and baseList: same length, at index idx, 𝒞.flatten[idx] is baseList[idx] or its reverse!
    have h𝒞_cross_flat : 𝒞_cross.flatten = (𝒯.flatten).map orientLink := by
      have hfm : ∀ (L : List (List (List V × Bool))),
          (L.map (fun t => t.map orientLink)).flatten = L.flatten.map orientLink := by
        intro L
        induction L with
        | nil => rfl
        | cons t ts ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
      exact hfm 𝒯
    have h𝒞_flat_eq : 𝒞.flatten = 𝒞_intra.flatten ++ (𝒯.flatten).map orientLink := by
      rw [show 𝒞 = 𝒞_intra ++ 𝒞_cross from rfl, List.flatten_append, h𝒞_cross_flat]
    have h𝒞_flat_len : 𝒞.flatten.length = baseList.length := by
      rw [h𝒞_flat_eq]
      simp only [baseList, List.length_append, List.length_map]
    have h𝒞_flat_rel : ∀ (idx : ℕ) (hidx : idx < 𝒞.flatten.length),
        𝒞.flatten[idx] = baseList[idx]'(h𝒞_flat_len ▸ hidx) ∨
        𝒞.flatten[idx] = (baseList[idx]'(h𝒞_flat_len ▸ hidx)).reverse := by
      intro idx hidx
      simp only [h𝒞_flat_eq, baseList]
      by_cases hlt : idx < 𝒞_intra.flatten.length
      · left
        rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
      · have hge : 𝒞_intra.flatten.length ≤ idx := by omega
        rw [List.getElem_append_right hge, List.getElem_append_right hge,
          List.getElem_map, List.getElem_map]
        dsimp only [orientLink]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
    have h𝒞_vdisj : ∀ a b : Fin 𝒞.flatten.length, a ≠ b →
        ∀ x ∈ 𝒞.flatten[a.1], x ∉ 𝒞.flatten[b.1] := by
      intro a b hne x hx1 hx2
      have ha_mem : baseList[a.1]'(h𝒞_flat_len ▸ a.2) ∈ M := by
        have : baseList[a.1]'(h𝒞_flat_len ▸ a.2) ∈ M \ D := by
          rw [← hbase_toFinset, List.mem_toFinset]; exact List.getElem_mem _
        exact (Finset.mem_sdiff.mp this).1
      have hb_mem : baseList[b.1]'(h𝒞_flat_len ▸ b.2) ∈ M := by
        have : baseList[b.1]'(h𝒞_flat_len ▸ b.2) ∈ M \ D := by
          rw [← hbase_toFinset, List.mem_toFinset]; exact List.getElem_mem _
        exact (Finset.mem_sdiff.mp this).1
      have hab_base_ne : baseList[a.1]'(h𝒞_flat_len ▸ a.2) ≠ baseList[b.1]'(h𝒞_flat_len ▸ b.2) := by
        intro hEq
        have hinj := List.nodup_iff_injective_getElem.mp hbase_nodup
        have hidx := congrArg Fin.val
          (hinj (a₁ := ⟨a.1, h𝒞_flat_len ▸ a.2⟩) (a₂ := ⟨b.1, h𝒞_flat_len ▸ b.2⟩) hEq)
        dsimp at hidx
        exact hne (Fin.ext hidx)
      have hx1' : x ∈ baseList[a.1]'(h𝒞_flat_len ▸ a.2) := by
        rcases h𝒞_flat_rel a.1 a.2 with h | h <;> rw [h] at hx1
        · exact hx1
        · exact List.mem_reverse.mp hx1
      have hx2' : x ∈ baseList[b.1]'(h𝒞_flat_len ▸ b.2) := by
        rcases h𝒞_flat_rel b.1 b.2 with h | h <;> rw [h] at hx2
        · exact hx2
        · exact List.mem_reverse.mp hx2
      exact hM_vdisj _ ha_mem _ hb_mem hab_base_ne x hx1' hx2'
    have h𝒞_in_Z : ∀ ℓ ∈ 𝒞.flatten, ∀ i : Fin k, ∀ x ∈ ℓ, x ∈ B i → x ∈ Z_forbid i := by
      intro ℓ hℓ i x hx hxB
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hℓ
      have hbase_mem : baseList[idx]'(h𝒞_flat_len ▸ hidx) ∈ M := by
        have : baseList[idx]'(h𝒞_flat_len ▸ hidx) ∈ M \ D := by
          rw [← hbase_toFinset, List.mem_toFinset]; exact List.getElem_mem _
        exact (Finset.mem_sdiff.mp this).1
      have hx' : x ∈ baseList[idx]'(h𝒞_flat_len ▸ hidx) := by
        rcases h𝒞_flat_rel idx hidx with h | h <;> rw [h] at hx
        · exact hx
        · exact List.mem_reverse.mp hx
      exact Finset.mem_biUnion.mpr ⟨_, hbase_mem, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx', hxB⟩⟩
    -- linksGraph 𝒞.flatten.toFinset = linksGraph (M \ D)
    have h𝒞_graph_eq : linksGraph 𝒞.flatten.toFinset = linksGraph (M \ D) := by
      rw [← hbase_toFinset]
      ext u v
      simp only [linksGraph, fromEdgeSet_adj, Set.mem_iUnion, Set.mem_ofPred_eq, List.mem_toFinset]
      constructor
      · rintro ⟨⟨ℓ, hℓ, he⟩, hne⟩
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hℓ
        refine ⟨⟨baseList[idx]'(h𝒞_flat_len ▸ hidx), List.getElem_mem _, ?_⟩, hne⟩
        rcases h𝒞_flat_rel idx hidx with h | h <;> rw [h] at he
        · exact he
        · rw [listEdges_reverse, List.mem_reverse] at he; exact he
      · rintro ⟨⟨ℓ, hℓ, he⟩, hne⟩
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hℓ
        refine ⟨⟨𝒞.flatten[idx]'(h𝒞_flat_len.symm ▸ hidx), List.getElem_mem _, ?_⟩, hne⟩
        rcases h𝒞_flat_rel idx (h𝒞_flat_len.symm ▸ hidx) with h | h <;> rw [h]
        · exact he
        · rw [listEdges_reverse, List.mem_reverse]; exact he
    have h𝒞_disj_H : Disjoint (linksGraph 𝒞.flatten.toFinset)
        (⨆ i : Fin k, inducedSubgraph H (B i : Set V)) := by
      rw [h𝒞_graph_eq]
      exact hM_disj_H.mono_left (linksGraph_mono Finset.sdiff_subset)
    -- Every seq ∈ 𝒞 satisfies IsValidLinkCycle' B W seq
    have h𝒞_cyc : ∀ seq ∈ 𝒞, IsValidLinkCycle' B W seq := by
      intro seq hseq
      rcases List.mem_append.mp hseq with h1 | h2
      · rcases List.mem_filterMap.mp h1 with ⟨i, _, hi⟩
        by_cases hne : (M_intra_i i).Nonempty
        · simp only [hne, ↓reduceIte, Option.some.injEq] at hi
          subst hi
          have hseq_ne : (M_intra_i i).toList ≠ [] := by
            intro h
            have := congrArg List.length h
            simp only [Finset.length_toList, List.length_nil] at this
            exact (Finset.card_pos.mpr hne).ne' this
          refine ⟨hseq_ne, ?_, ?_⟩
          · intro ℓ hℓ
            exact hM_valid ℓ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hℓ)).1).1
          · intro t h1ne h2ne
            refine ⟨i, ?_, ?_⟩
            · have hmem := Finset.mem_toList.mp (List.getElem_mem t.2)
              have h1 := (Finset.mem_filter.mp hmem).1
              have hepi := (Finset.mem_filter.mp hmem).2
              have heq := (Finset.mem_filter.mp h1).2
              have hM := (Finset.mem_filter.mp h1).1
              have h2 := (hep_mem _ hM).2
              rwa [← heq, hepi] at h2
            · have hmem := Finset.mem_toList.mp
                (List.getElem_mem (Nat.mod_lt (t.1 + 1) (Nat.lt_of_le_of_lt (Nat.zero_le _) t.2)))
              have h1 := (Finset.mem_filter.mp hmem).1
              have hepi := (Finset.mem_filter.mp hmem).2
              have hM := (Finset.mem_filter.mp h1).1
              have h2 := (hep_mem _ hM).1
              rwa [hepi] at h2
        · simp only [hne, ↓reduceIte, reduceCtorEq] at hi
      · rcases List.mem_map.mp h2 with ⟨t, ht𝒯, rfl⟩
        obtain ⟨ht_ne, _, ht_ch, ht_close⟩ := h𝒯.1 t ht𝒯
        have ho_in_M : ∀ o ∈ t, o.1 ∈ M := fun o ho => by
          have : o.1 ∈ M_cross \ D := by
            rw [← h𝒯.2.2, List.mem_toFinset]
            exact List.mem_map.mpr ⟨o, List.mem_flatten.mpr ⟨t, ht𝒯, ho⟩, rfl⟩
          exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp this).1).1
        have horient_head : ∀ o ∈ t, ∀ (hne : orientLink o ≠ []),
            (orientLink o).head hne ∈ B (orientSrc ep o) := by
          intro o ho hne
          have hM := ho_in_M o ho
          have hmem := hep_mem o.1 hM
          cases hd_o : o.2
          · simp only [orientLink, orientSrc, hd_o, Bool.false_eq_true, ↓reduceIte]
            rw [List.head_reverse]
            exact hmem.2
          · simp only [orientLink, orientSrc, hd_o, ↓reduceIte]
            exact hmem.1
        have horient_last : ∀ o ∈ t, ∀ (hne : orientLink o ≠ []),
            (orientLink o).getLast hne ∈ B (orientDst ep o) := by
          intro o ho hne
          have hM := ho_in_M o ho
          have hmem := hep_mem o.1 hM
          cases hd_o : o.2
          · simp only [orientLink, orientDst, hd_o, Bool.false_eq_true, ↓reduceIte]
            rw [List.getLast_reverse]
            exact hmem.1
          · simp only [orientLink, orientDst, hd_o, ↓reduceIte]
            exact hmem.2
        refine ⟨by simp [ht_ne], ?_, ?_⟩
        · intro ℓ hℓ
          rcases List.mem_map.mp hℓ with ⟨o, ho, rfl⟩
          dsimp only [orientLink]
          split_ifs
          · exact hM_valid o.1 (ho_in_M o ho)
          · exact isValidLink_reverse (hM_valid o.1 (ho_in_M o ho))
        · intro idx h1ne h2ne
          have hlen_t : (t.map orientLink).length = t.length := List.length_map _
          have hidx_t : idx.1 < t.length := hlen_t ▸ idx.2
          let o₁ := t[idx.1]'hidx_t
          let o₂ := t[(idx.1 + 1) % t.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hidx_t))
          have hmatch : orientDst ep o₁ = orientSrc ep o₂ := by
            by_cases hlast : idx.1 + 1 < t.length
            · have hmod : (idx.1 + 1) % t.length = idx.1 + 1 := Nat.mod_eq_of_lt hlast
              have hch := List.isChain_iff_getElem.mp ht_ch idx.1 hlast
              simpa [o₁, o₂, hmod] using hch
            · have heq : idx.1 + 1 = t.length := by omega
              have hmod : (idx.1 + 1) % t.length = 0 := by rw [heq, Nat.mod_self]
              have ho1_eq : o₁ = t.getLast ht_ne := by
                rw [List.getLast_eq_getElem ht_ne]; dsimp [o₁]; congr 1; omega
              have ho2_eq : o₂ = t.head ht_ne := by
                rw [List.head_eq_getElem_zero ht_ne]; simp [o₂, hmod]
              rw [ho1_eq, ho2_eq]
              exact ht_close ht_ne
          refine ⟨orientDst ep o₁, ?_, ?_⟩
          · have h1 := horient_last o₁ (List.getElem_mem hidx_t) (by simpa [o₁] using h1ne)
            simpa [o₁] using h1
          · rw [hmatch]
            have h2 := horient_head o₂ (List.getElem_mem _) (by simpa [o₂, hlen_t] using h2ne)
            simpa [o₂, hlen_t] using h2
    -- Lift all cycles in 𝒞!
    have hZ_sub : ∀ i : Fin k, Z_forbid i ⊆ B i := fun i x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨ℓ, _, hℓ⟩
      exact (Finset.mem_inter.mp hℓ).2
    obtain ⟨ΔH, hΔH_le, hΔH_disj, hΔH_decomp, hΔH_card, hΔH_edges, hΔH_deg⟩ :=
      lift_link_cycles hB_disj hd hd1 hγ hγ1 hη hη_le hN_min hB_size hcd hdeg_H
        hZ_sub hZ_forbid hH_prev_le hH_prev_deg hH_prev_edges hBudget_Z hBudget_deg
        h𝒞_cyc h𝒞_vdisj h𝒞_in_Z h𝒞_disj_H
    -- Combine linksGraph D (≤ 2k single edges) with linksGraph (M \ D) ⊔ ΔH (≤ 2k cycles)!
    have hD_sub_M : D ⊆ M := hD_sub.trans (Finset.filter_subset _ _)
    have hM_eq_union : M = D ∪ (M \ D) := (Finset.union_sdiff_of_subset hD_sub_M).symm
    have hD_disj_MD : Disjoint (linksGraph D) (linksGraph (M \ D)) := by
      refine linksGraph_disjoint_of_edge_disjoint fun ℓ₁ h1 ℓ₂ h2 => ?_
      have hne : ℓ₁ ≠ ℓ₂ := fun h => (Finset.mem_sdiff.mp h2).2 (h ▸ h1)
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases mem_listEdges_iff.mp (List.mem_toFinset.mp he1) with ⟨j₁, hj₁, rfl⟩
      rcases mem_listEdges_iff.mp (List.mem_toFinset.mp he2) with ⟨j₂, hj₂, hpair⟩
      rw [Sym2.eq_iff] at hpair
      have hm1 : ℓ₁[j₁]'(by omega) ∈ ℓ₁ := List.getElem_mem _
      have hm2a : ℓ₂[j₂]'(by omega) ∈ ℓ₂ := List.getElem_mem _
      have hm2b : ℓ₂[j₂ + 1]'hj₂ ∈ ℓ₂ := List.getElem_mem _
      rcases hpair with ⟨hA, _⟩ | ⟨hA, _⟩
      · exact hM_vdisj ℓ₁ (hD_sub_M h1) ℓ₂ (Finset.mem_sdiff.mp h2).1 hne _ hm1 (hA ▸ hm2a)
      · exact hM_vdisj ℓ₁ (hD_sub_M h1) ℓ₂ (Finset.mem_sdiff.mp h2).1 hne _ hm1 (hA ▸ hm2b)
    have hD_disj_ΔH : Disjoint (linksGraph D) ΔH :=
      (hM_disj_H.mono_left (linksGraph_mono hD_sub_M)).mono_right hΔH_le
    have hD_decomp : HasCycleEdgeDecomp (linksGraph D) (2 * k) := by
      refine (hasCycleEdgeDecomp_of_edgeFinset_card (linksGraph D)).mono ?_
      have h1 := linksGraph_edgeFinset_card_le (fun ℓ h => hM_valid ℓ (hD_sub_M h))
      omega
    have hfull_decomp : HasCycleEdgeDecomp (linksGraph M ⊔ ΔH) (4 * k) := by
      have hsup : linksGraph M ⊔ ΔH = linksGraph D ⊔ (linksGraph (M \ D) ⊔ ΔH) := by
        conv_lhs => rw [hM_eq_union, linksGraph_union]
        rw [sup_assoc]
      rw [hsup]
      rw [h𝒞_graph_eq] at hΔH_decomp
      have hcomb := hasCycleEdgeDecomp_sup (disjoint_sup_right.mpr ⟨hD_disj_MD, hD_disj_ΔH⟩)
        hD_decomp hΔH_decomp
      refine hcomb.mono ?_
      omega
    have hflat_le_M : (𝒞.flatten.length : ℝ) ≤ (M.card : ℝ) := by
      have h1 : 𝒞.flatten.length = (M \ D).card := by
        rw [h𝒞_flat_len, ← hbase_toFinset, List.toFinset_card_of_nodup hbase_nodup]
      have h2 : (M \ D).card ≤ M.card := Finset.card_le_card Finset.sdiff_subset
      exact_mod_cast (h1 ▸ h2)
    have hΔH_card' : (ΔH.edgeFinset.card : ℝ) ≤ (M.card : ℝ) * (6 / γ + 2) := by
      have h62 : (0 : ℝ) ≤ 6 / γ + 2 := by positivity
      exact le_trans hΔH_card (mul_le_mul_of_nonneg_right hflat_le_M h62)
    exact ⟨ΔH, hΔH_le, hΔH_disj, hfull_decomp, hΔH_card', hΔH_edges, hΔH_deg⟩

open Classical in
/-- **Main Link-Lifting Theorem (`lift_links`)**:
Given a collection `ℒ` of valid edge-disjoint 1-edge or 2-edge links with endpoint degree `≤ Δ`
in `V_core = ⋃ i, B i` and middle-vertex degree `≤ Δ` in `W`, colors `ℒ` into `3 * Δ + 1`
vertex-disjoint matchings, randomly partitions each matching into
`q_split = Nat.ceil (2 / (d * γ ^ 2 / 320))` sparse chunks, and iteratively lifts every chunk
using `lift_one_chunk`. -/
theorem lift_links {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {H : SimpleGraph V} {B : Fin k → Finset V} {W : Finset V} {ℒ : Finset (List V)}
    {d γ η N_min : ℝ} {Δ : ℕ}
    (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hBW : Disjoint (Finset.univ.biUnion B) W)
    (hd : 0 < d) (hd1 : d ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η) (hη_le : η ≤ γ / 4)
    (hN_min : 0 < N_min) (hB_size : ∀ i : Fin k, N_min ≤ ((B i).card : ℝ))
    (hcd : ∀ i : Fin k, IsCutDense H (B i) d)
    (hdeg_H : ∀ i : Fin k, ∀ v ∈ B i, γ * ((B i).card : ℝ) ≤ ((H.neighborFinset v ∩ B i).card : ℝ))
    (hℒ_valid : ∀ ℓ ∈ ℒ, IsValidLink B W ℓ)
    (hℒ_edisj : ∀ ℓ₁ ∈ ℒ, ∀ ℓ₂ ∈ ℒ, ℓ₁ ≠ ℓ₂ →
      Disjoint (listEdges ℓ₁).toFinset (listEdges ℓ₂).toFinset)
    (hℒ_disj_H : Disjoint (linksGraph ℒ) (⨆ i : Fin k, inducedSubgraph H (B i : Set V)))
    (hdeg_core : ∀ v ∈ Finset.univ.biUnion B, (ℒ.filter (fun ℓ => isEndpoint ℓ v)).card ≤ Δ)
    (hdeg_W : ∀ w ∈ W, (ℒ.filter (fun ℓ => w ∈ ℓ)).card ≤ Δ)
    (hBudget_chunk : (k : ℝ) * ((Nat.ceil (2 / (d * γ ^ 2 / 320)) : ℕ) : ℝ) *
      Real.exp (-(d * γ ^ 2 / 320) ^ 2 * N_min / 4) < 1)
    (hBudget_Z : (Δ : ℝ) * (6 / γ + 2) / η < d * γ / 64 * N_min)
    (hBudget_deg : (Δ : ℝ) + 2 ≤ γ / 4 * N_min) :
    let q_split := Nat.ceil (2 / (d * γ ^ 2 / 320))
    ∃ H_used : SimpleGraph V,
      H_used ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V) ∧
      HasCycleEdgeDecomp (linksGraph ℒ ⊔ H_used) (4 * k * (3 * Δ + 1) * q_split) ∧
      (H_used.edgeFinset.card : ℝ) ≤ (ℒ.card : ℝ) * (6 / γ + 2) ∧
      (∀ i : Fin k, ∀ v ∈ B i, (H_used.degree v : ℝ) ≤ η * ((B i).card : ℝ) + 2 + (Δ : ℝ)) := by
  intro q_split
  let α : ℝ := d * γ ^ 2 / 320
  have hα : 0 < α := by positivity
  have hq_ge : 2 / α ≤ (q_split : ℝ) := Nat.le_ceil (2 / α)
  have hq_pos : 0 < q_split := by
    have hpos_r : (0 : ℝ) < (q_split : ℝ) := lt_of_lt_of_le (by positivity) hq_ge
    exact_mod_cast hpos_r
  -- Step 1: Greedy conflict coloring into 3*Δ + 1 vertex-disjoint matchings
  obtain ⟨col, hcol⟩ := greedy_link_coloring hBW hℒ_valid hdeg_core hdeg_W
  -- Step 2: Randomly chunk each matching into q_split sparse chunks
  have hchunks : ∀ c : Fin (3 * Δ + 1),
      ∃ chunk : List V → Fin q_split,
        ∀ (i : Fin k) (r : Fin q_split),
          ((((ℒ.filter (fun ℓ => col ℓ = c)).filter (fun ℓ => chunk ℓ = r)).biUnion
            (fun ℓ => ℓ.toFinset ∩ B i)).card : ℝ) < α * ((B i).card : ℝ) := by
    intro c
    let M_c := ℒ.filter (fun ℓ => col ℓ = c)
    refine random_link_chunking hBW
      (fun ℓ hℓ => hℒ_valid ℓ (Finset.mem_filter.mp hℓ).1)
      (fun ℓ₁ h1 ℓ₂ h2 hne =>
        hcol ℓ₁ (Finset.mem_filter.mp h1).1 ℓ₂ (Finset.mem_filter.mp h2).1 hne
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
      hα hq_pos hq_ge hN_min hB_size hBudget_chunk
  let chunkFn : Fin (3 * Δ + 1) → List V → Fin q_split := fun c => (hchunks c).choose
  let chunkOf : Fin (3 * Δ + 1) × Fin q_split → Finset (List V) := fun cr =>
    (ℒ.filter (fun ℓ => col ℓ = cr.1)).filter (fun ℓ => chunkFn cr.1 ℓ = cr.2)
  have hchunk_sub : ∀ cr, chunkOf cr ⊆ ℒ := fun cr =>
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hchunk_vdisj : ∀ cr, ∀ ℓ₁ ∈ chunkOf cr, ∀ ℓ₂ ∈ chunkOf cr, ℓ₁ ≠ ℓ₂ →
      ∀ x ∈ ℓ₁, x ∉ ℓ₂ := by
    intro cr ℓ₁ h1 ℓ₂ h2 hne
    have h1' := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
    have h2' := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
    exact hcol ℓ₁ h1'.1 ℓ₂ h2'.1 hne (h1'.2.trans h2'.2.symm)
  have hchunk_sparse : ∀ cr (i : Fin k),
      (((chunkOf cr).biUnion (fun ℓ => ℓ.toFinset ∩ B i)).card : ℝ) < α * ((B i).card : ℝ) :=
    fun cr i => (hchunks cr.1).choose_spec i cr.2
  have hchunk_pw_disj : Pairwise (fun cr₁ cr₂ => Disjoint (chunkOf cr₁) (chunkOf cr₂)) := by
    intro cr₁ cr₂ hne
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    have h1a := Finset.mem_filter.mp h1
    have h1b := Finset.mem_filter.mp h1a.1
    have h2a := Finset.mem_filter.mp h2
    have h2b := Finset.mem_filter.mp h2a.1
    have hc : cr₁.1 = cr₂.1 := h1b.2.symm.trans h2b.2
    have hr : cr₁.2 = cr₂.2 := by
      have h1r := h1a.2
      rw [hc] at h1r
      exact h1r.symm.trans h2a.2
    exact hne (Prod.ext hc hr)
  -- Helper relating Z_forbid i and endpoint filter cardinalities for a vertex-disjoint chunk
  have hchunk_Z_deg : ∀ cr (i : Fin k),
      let M := chunkOf cr
      let Z_i := M.biUnion (fun ℓ => ℓ.toFinset ∩ B i)
      (∀ v ∈ B i,
        (v ∈ Z_i → (M.filter (fun ℓ => isEndpoint ℓ v)).card = 1) ∧
        (v ∉ Z_i → (M.filter (fun ℓ => isEndpoint ℓ v)).card = 0)) ∧
      ((Z_i.card : ℝ) = ∑ v ∈ B i, ((M.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ)) := by
    intro cr i M Z_i
    have hpt : ∀ v ∈ B i,
        (v ∈ Z_i → (M.filter (fun ℓ => isEndpoint ℓ v)).card = 1) ∧
        (v ∉ Z_i → (M.filter (fun ℓ => isEndpoint ℓ v)).card = 0) := by
      intro v hvB
      have hvcore : v ∈ Finset.univ.biUnion B := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvB⟩
      constructor
      · intro hvZ
        rcases Finset.mem_biUnion.mp hvZ with ⟨ℓ, hℓM, hvℓB⟩
        have hvℓ : v ∈ ℓ := List.mem_toFinset.mp (Finset.mem_inter.mp hvℓB).1
        have hend : isEndpoint ℓ v :=
          (isValidLink_mem_core_iff_isEndpoint hBW (hℒ_valid ℓ (hchunk_sub cr hℓM)) v).mp ⟨hvℓ, hvcore⟩
        have hfilt : M.filter (fun ℓ' => isEndpoint ℓ' v) = {ℓ} := by
          ext ℓ'
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hℓ'M, hend'⟩
            by_contra hne
            have hvℓ' : v ∈ ℓ' :=
              ((isValidLink_mem_core_iff_isEndpoint hBW (hℒ_valid ℓ' (hchunk_sub cr hℓ'M)) v).mpr hend').1
            exact hchunk_vdisj cr ℓ hℓM ℓ' hℓ'M (Ne.symm hne) v hvℓ hvℓ'
          · rintro rfl
            exact ⟨hℓM, hend⟩
        rw [hfilt, Finset.card_singleton]
      · intro hvnotZ
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro ℓ hℓ
        rcases Finset.mem_filter.mp hℓ with ⟨hℓM, hend⟩
        have hvℓ : v ∈ ℓ :=
          ((isValidLink_mem_core_iff_isEndpoint hBW (hℒ_valid ℓ (hchunk_sub cr hℓM)) v).mpr hend).1
        exact hvnotZ (Finset.mem_biUnion.mpr ⟨ℓ, hℓM, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hvℓ, hvB⟩⟩)
    refine ⟨hpt, ?_⟩
    have hZ_sub : Z_i ⊆ B i := fun x hx => by
      rcases Finset.mem_biUnion.mp hx with ⟨ℓ, _, hℓ⟩
      exact (Finset.mem_inter.mp hℓ).2
    have hsum_nat : Z_i.card = ∑ v ∈ B i, (M.filter (fun ℓ => isEndpoint ℓ v)).card := by
      have h1 : Z_i.card = ∑ v ∈ B i, if v ∈ Z_i then 1 else 0 := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hZ_sub]
        simp
      rw [h1]
      refine Finset.sum_congr rfl fun v hv => ?_
      by_cases hvZ : v ∈ Z_i
      · simp only [hvZ, ↓reduceIte]; exact ((hpt v hv).1 hvZ).symm
      · simp only [hvZ, ↓reduceIte]; exact ((hpt v hv).2 hvZ).symm
    exact_mod_cast hsum_nat
  -- Step 3: Induct over any nodup list L of chunk indices
  have hlind : ∀ (L : List (Fin (3 * Δ + 1) × Fin q_split)), L.Nodup →
      let ℒ_L : Finset (List V) := L.toFinset.biUnion chunkOf
      ∃ H_L : SimpleGraph V,
        H_L ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V) ∧
        HasCycleEdgeDecomp (linksGraph ℒ_L ⊔ H_L) (4 * k * L.length) ∧
        (H_L.edgeFinset.card : ℝ) ≤ (ℒ_L.card : ℝ) * (6 / γ + 2) ∧
        (∀ i : Fin k,
          ((inducedSubgraph H_L (B i : Set V)).edgeFinset.card : ℝ) ≤
            (∑ v ∈ B i, ((ℒ_L.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ)) / 2 * (6 / γ + 2)) ∧
        (∀ i : Fin k, ∀ v ∈ B i,
          (H_L.degree v : ℝ) ≤
            η * ((B i).card : ℝ) + 2 + ((ℒ_L.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ)) := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨⊥, bot_le, ?_, by simp, ?_, ?_⟩
      · simp [linksGraph_empty, hasCycleEdgeDecomp_bot]
      · intro i
        have hbot : inducedSubgraph (⊥ : SimpleGraph V) (B i : Set V) = ⊥ := by
          ext x y; simp [inducedSubgraph]
        rw [edgeFinset_card_eq_of_eq hbot]; simp
      · intro i v _
        have hηB : 0 ≤ η * ((B i).card : ℝ) := by positivity
        have hbot0 : (⊥ : SimpleGraph V).degree v = 0 := by simp
        have hnn : (0 : ℝ) ≤
            ((((List.nil : List (Fin (3 * Δ + 1) × Fin q_split)).toFinset.biUnion chunkOf).filter
              (fun ℓ => isEndpoint ℓ v)).card : ℝ) := Nat.cast_nonneg _
        rw [degree_eq_of_eq (rfl : (⊥ : SimpleGraph V) = ⊥) v, hbot0, Nat.cast_zero]
        linarith
    | cons cr rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨hcr_not_rest, hrest_nd⟩ := hnd
      obtain ⟨H_rest, hH_le, hH_decomp, hH_card, hH_edges, hH_deg⟩ := ih hrest_nd
      let M := chunkOf cr
      let ℒ_rest := rest.toFinset.biUnion chunkOf
      let ℒ_new := (cr :: rest).toFinset.biUnion chunkOf
      have hℒ_new_eq : ℒ_new = M ∪ ℒ_rest := by
        simp only [ℒ_new, M, ℒ_rest, List.toFinset_cons, Finset.biUnion_insert]
      have hM_disj_rest : Disjoint M ℒ_rest := by
        rw [Finset.disjoint_right]
        intro ℓ hℓr hℓM
        rcases Finset.mem_biUnion.mp hℓr with ⟨cr', hcr', hℓ'⟩
        have hne : cr ≠ cr' := fun h => hcr_not_rest (h ▸ List.mem_toFinset.mp hcr')
        exact Finset.disjoint_left.mp (hchunk_pw_disj hne) hℓM hℓ'
      have hℒ_new_sub : ℒ_new ⊆ ℒ := by
        rw [hℒ_new_eq]
        refine Finset.union_subset (hchunk_sub cr) ?_
        intro ℓ hℓ
        rcases Finset.mem_biUnion.mp hℓ with ⟨cr', _, hℓ'⟩
        exact hchunk_sub cr' hℓ'
      have hℒ_rest_sub : ℒ_rest ⊆ ℒ :=
        (hℒ_new_eq ▸ Finset.subset_union_right).trans hℒ_new_sub
      have hfilt_add : ∀ v : V,
          (ℒ_new.filter (fun ℓ => isEndpoint ℓ v)).card =
            (M.filter (fun ℓ => isEndpoint ℓ v)).card +
              (ℒ_rest.filter (fun ℓ => isEndpoint ℓ v)).card := by
        intro v
        rw [hℒ_new_eq, Finset.filter_union,
          Finset.card_union_of_disjoint (hM_disj_rest.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have hH_prev_deg : ∀ i : Fin k, ∀ v ∈ B i,
          (H_rest.degree v : ℝ) ≤ η * ((B i).card : ℝ) + 2 + (Δ : ℝ) := by
        intro i v hv
        have hvcore : v ∈ Finset.univ.biUnion B := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
        have hle : ((ℒ_rest.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ) ≤ (Δ : ℝ) := by
          exact_mod_cast le_trans
            (Finset.card_le_card (Finset.filter_subset_filter _ hℒ_rest_sub))
            (hdeg_core v hvcore)
        linarith [hH_deg i v hv]
      have hH_prev_edges : ∀ i : Fin k,
          ((inducedSubgraph H_rest (B i : Set V)).edgeFinset.card : ℝ) +
            ((M.biUnion (fun ℓ => ℓ.toFinset ∩ B i)).card : ℝ) / 2 * (6 / γ + 2) ≤
            (Δ : ℝ) * ((B i).card : ℝ) / 2 * (6 / γ + 2) := by
        intro i
        have hZeq := (hchunk_Z_deg cr i).2
        have hsum_le : ∑ v ∈ B i, ((ℒ_rest.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ) +
            ∑ v ∈ B i, ((M.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ) ≤
            (Δ : ℝ) * ((B i).card : ℝ) := by
          rw [← Finset.sum_add_distrib]
          calc ∑ v ∈ B i, (((ℒ_rest.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ) +
                ((M.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ))
              = ∑ v ∈ B i, ((ℒ_new.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ) := by
                  refine Finset.sum_congr rfl fun v _ => ?_
                  rw [hfilt_add v, Nat.cast_add]; ring
            _ ≤ ∑ _v ∈ B i, (Δ : ℝ) := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvcore : v ∈ Finset.univ.biUnion B :=
                    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
                  exact_mod_cast le_trans
                    (Finset.card_le_card (Finset.filter_subset_filter _ hℒ_new_sub))
                    (hdeg_core v hvcore)
            _ = (Δ : ℝ) * ((B i).card : ℝ) := by simp [mul_comm]
        have h62_nn : (0 : ℝ) ≤ 6 / γ + 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hsum_le (by norm_num : (0 : ℝ) ≤ 2)) h62_nn
        have h1 := hH_edges i
        rw [hZeq]
        linarith
      -- Apply lift_one_chunk to M on top of H_rest!
      obtain ⟨ΔH, hΔH_le, hΔH_disj, hΔH_decomp, hΔH_card, hΔH_edges, hΔH_deg⟩ :=
        lift_one_chunk (M := M) (H_prev := H_rest) hB_disj hd hd1 hγ hγ1 hη hη_le
          hN_min hB_size hcd hdeg_H
          (fun ℓ hℓ => hℒ_valid ℓ (hchunk_sub cr hℓ))
          (hchunk_vdisj cr)
          (hℒ_disj_H.mono_left (linksGraph_mono (hchunk_sub cr)))
          (hchunk_sparse cr) hH_le hH_prev_deg hH_prev_edges hBudget_Z hBudget_deg
      refine ⟨H_rest ⊔ ΔH, sup_le hH_le hΔH_le, ?_, ?_, ?_, ?_⟩
      · -- HasCycleEdgeDecomp
        have hM_disj_Grest : Disjoint (linksGraph M) (linksGraph ℒ_rest) := by
          refine linksGraph_disjoint_of_edge_disjoint fun ℓ₁ h1 ℓ₂ h2 => ?_
          have hne : ℓ₁ ≠ ℓ₂ := fun h => Finset.disjoint_left.mp hM_disj_rest h1 (h ▸ h2)
          exact hℒ_edisj ℓ₁ (hchunk_sub cr h1) ℓ₂ (hℒ_rest_sub h2) hne
        have hM_disj_Hrest : Disjoint (linksGraph M) H_rest :=
          (hℒ_disj_H.mono_left (linksGraph_mono (hchunk_sub cr))).mono_right hH_le
        have hΔH_disj_Grest : Disjoint ΔH (linksGraph ℒ_rest) :=
          ((hℒ_disj_H.mono_left (linksGraph_mono hℒ_rest_sub)).mono_right hΔH_le).symm
        have hdisj_all : Disjoint (linksGraph M ⊔ ΔH) (linksGraph ℒ_rest ⊔ H_rest) :=
          disjoint_sup_left.mpr
            ⟨disjoint_sup_right.mpr ⟨hM_disj_Grest, hM_disj_Hrest⟩,
             disjoint_sup_right.mpr ⟨hΔH_disj_Grest, hΔH_disj⟩⟩
        have hsup_eq : linksGraph ℒ_new ⊔ (H_rest ⊔ ΔH) =
            (linksGraph M ⊔ ΔH) ⊔ (linksGraph ℒ_rest ⊔ H_rest) := by
          rw [hℒ_new_eq, linksGraph_union]; ac_rfl
        have hcomb := hasCycleEdgeDecomp_sup hdisj_all hΔH_decomp hH_decomp
        change HasCycleEdgeDecomp (linksGraph ℒ_new ⊔ (H_rest ⊔ ΔH)) (4 * k * (rest.length + 1))
        rw [hsup_eq]
        refine hcomb.mono ?_
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      · -- Total edge count
        rw [edgeFinset_card_sup_of_disjoint hΔH_disj.symm, Nat.cast_add]
        have hcard_new : (ℒ_new.card : ℝ) = (M.card : ℝ) + (ℒ_rest.card : ℝ) := by
          rw [hℒ_new_eq, Finset.card_union_of_disjoint hM_disj_rest, Nat.cast_add]
        change (H_rest.edgeFinset.card : ℝ) + (ΔH.edgeFinset.card : ℝ) ≤ (ℒ_new.card : ℝ) * (6 / γ + 2)
        rw [hcard_new]
        linarith [hH_card, hΔH_card]
      · -- Per-block edge count
        intro i
        have hind_eq : inducedSubgraph (H_rest ⊔ ΔH) (B i : Set V) =
            inducedSubgraph H_rest (B i : Set V) ⊔ inducedSubgraph ΔH (B i : Set V) := by
          ext x y; simp only [inducedSubgraph, sup_adj]; tauto
        have hdisj_i : Disjoint (inducedSubgraph H_rest (B i : Set V))
            (inducedSubgraph ΔH (B i : Set V)) :=
          disjoint_iff_forall_not_adj.mpr fun x y h1 h2 =>
            disjoint_iff_forall_not_adj.mp hΔH_disj.symm x y h1.2.2 h2.2.2
        rw [edgeFinset_card_eq_of_eq hind_eq, edgeFinset_card_sup_of_disjoint hdisj_i, Nat.cast_add]
        have hZeq := (hchunk_Z_deg cr i).2
        have hsum_eq : ∑ v ∈ B i, ((ℒ_new.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ) =
            ∑ v ∈ B i, ((ℒ_rest.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ) +
              ((M.biUnion (fun ℓ => ℓ.toFinset ∩ B i)).card : ℝ) := by
          rw [hZeq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [hfilt_add v, Nat.cast_add]; ring
        change ((inducedSubgraph H_rest (B i : Set V)).edgeFinset.card : ℝ) +
            ((inducedSubgraph ΔH (B i : Set V)).edgeFinset.card : ℝ) ≤
          (∑ v ∈ B i, ((ℒ_new.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ)) / 2 * (6 / γ + 2)
        rw [hsum_eq]
        linarith [hH_edges i, hΔH_edges i]
      · -- Vertex degree bound
        intro i v hv
        rw [degree_sup_of_disjoint v hΔH_disj.symm, Nat.cast_add]
        change (H_rest.degree v : ℝ) + (ΔH.degree v : ℝ) ≤
          η * ((B i).card : ℝ) + 2 + ((ℒ_new.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ)
        rw [hfilt_add v, Nat.cast_add]
        by_cases hvZ : v ∈ M.biUnion (fun ℓ => ℓ.toFinset ∩ B i)
        · have hM1 : (M.filter (fun ℓ => isEndpoint ℓ v)).card = 1 :=
            ((hchunk_Z_deg cr i).1 v hv).1 hvZ
          have hΔ1 : (ΔH.degree v : ℝ) ≤ 1 := by exact_mod_cast (hΔH_deg i v hv).1 hvZ
          rw [hM1, Nat.cast_one]
          linarith [hH_deg i v hv, hΔ1]
        · have hM0 : (M.filter (fun ℓ => isEndpoint ℓ v)).card = 0 :=
            ((hchunk_Z_deg cr i).1 v hv).2 hvZ
          rw [hM0, Nat.cast_zero, zero_add]
          rcases (hΔH_deg i v hv).2 hvZ with h0 | ⟨h2, hlt⟩
          · rw [h0, Nat.cast_zero, add_zero]
            exact hH_deg i v hv
          · rw [h2]
            have hnn : (0 : ℝ) ≤ ((ℒ_rest.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ) :=
              Nat.cast_nonneg _
            push_cast
            linarith
  -- Step 4: Apply hlind to allPairs = univ.toList
  let allPairs : List (Fin (3 * Δ + 1) × Fin q_split) := Finset.univ.toList
  have hall_len : allPairs.length = (3 * Δ + 1) * q_split := by
    simp [allPairs, Finset.length_toList, Fintype.card_prod]
  have hall_eq : allPairs.toFinset.biUnion chunkOf = ℒ := by
    ext ℓ
    simp only [Finset.mem_biUnion, List.mem_toFinset, allPairs, Finset.mem_toList,
      Finset.mem_univ, true_and, chunkOf, Finset.mem_filter]
    constructor
    · rintro ⟨_, ⟨hℓ, _⟩, _⟩; exact hℓ
    · intro hℓ; exact ⟨(col ℓ, chunkFn (col ℓ) ℓ), ⟨hℓ, rfl⟩, rfl⟩
  obtain ⟨H_used, hH_le, hH_decomp, hH_card, _, hH_deg⟩ := hlind allPairs (Finset.nodup_toList _)
  rw [hall_eq, hall_len, ← Nat.mul_assoc] at hH_decomp
  rw [hall_eq] at hH_card hH_deg
  refine ⟨H_used, hH_le, hH_decomp, hH_card, fun i v hv => ?_⟩
  have hvcore : v ∈ Finset.univ.biUnion B := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
  have hle : ((ℒ.filter (fun ℓ => isEndpoint ℓ v)).card : ℝ) ≤ (Δ : ℝ) := by
    exact_mod_cast hdeg_core v hvcore
  linarith [hH_deg i v hv]

open Classical in
/-- **Cross-Block Cut-Lifting (`cut_lifting_cross_block`)**:
Lifts any cross-block graph `F` (every edge connects two distinct blocks `B i`, `B j`) of
max degree `≤ Δ` and at most `E_max` edges using edges of `⨆ i, H[B i]`, decomposing
`F ⊔ H_used` into at most `4 * k * (3 * Δ + 1) * Nat.ceil (2 / (d * γ ^ 2 / 320))` simple cycles
and edges. -/
theorem cut_lifting_cross_block {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {H F : SimpleGraph V} {B : Fin k → Finset V}
    {d γ η N_min : ℝ} {Δ E_max : ℕ}
    (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hd : 0 < d) (hd1 : d ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η) (hη_le : η ≤ γ / 4)
    (hN_min : 0 < N_min) (hB_size : ∀ i : Fin k, N_min ≤ ((B i).card : ℝ))
    (hcd : ∀ i : Fin k, IsCutDense H (B i) d)
    (hdeg_H : ∀ i : Fin k, ∀ v ∈ B i, γ * ((B i).card : ℝ) ≤ ((H.neighborFinset v ∩ B i).card : ℝ))
    (hF_cross : ∀ u v, F.Adj u v → ∃ i j : Fin k, i ≠ j ∧ u ∈ B i ∧ v ∈ B j)
    (hF_deg : ∀ v : V, F.degree v ≤ Δ)
    (hF_edges : F.edgeFinset.card ≤ E_max)
    (hBudget_chunk : (k : ℝ) * ((Nat.ceil (2 / (d * γ ^ 2 / 320)) : ℕ) : ℝ) *
      Real.exp (-(d * γ ^ 2 / 320) ^ 2 * N_min / 4) < 1)
    (hBudget_Z : (Δ : ℝ) * (6 / γ + 2) / η < d * γ / 64 * N_min)
    (hBudget_deg : (Δ : ℝ) + 2 ≤ γ / 4 * N_min) :
    let q_split := Nat.ceil (2 / (d * γ ^ 2 / 320))
    ∃ H_used : SimpleGraph V,
      H_used ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V) ∧
      HasCycleEdgeDecomp (F ⊔ H_used) (4 * k * (3 * Δ + 1) * q_split) ∧
      (H_used.edgeFinset.card : ℝ) ≤ (E_max : ℝ) * (6 / γ + 2) ∧
      (∀ i : Fin k, ∀ v ∈ B i, (H_used.degree v : ℝ) ≤ η * ((B i).card : ℝ) + 2 + (Δ : ℝ)) := by
  intro q_split
  let edgeToLink : Sym2 V → List V := fun e => [(Quot.out e).1, (Quot.out e).2]
  have hedge_mk : ∀ e : Sym2 V, s((Quot.out e).1, (Quot.out e).2) = e := by
    intro e
    change Quot.mk (Sym2.Rel V) ((Quot.out e).1, (Quot.out e).2) = e
    rw [Prod.mk.eta]
    exact Quot.out_eq e
  have hedge_list : ∀ e : Sym2 V, listEdges (edgeToLink e) = [e] := by
    intro e
    simp only [edgeToLink, listEdges_cons_cons, listEdges_singleton, hedge_mk]
  have hedge_inj : Function.Injective edgeToLink := by
    intro e₁ e₂ h
    have h1 : listEdges (edgeToLink e₁) = listEdges (edgeToLink e₂) := congrArg listEdges h
    rw [hedge_list, hedge_list] at h1
    exact List.cons.inj h1 |>.1
  let ℒ : Finset (List V) := F.edgeFinset.image edgeToLink
  have hℒ_card : ℒ.card = F.edgeFinset.card := Finset.card_image_of_injective _ hedge_inj
  have hℒ_valid : ∀ ℓ ∈ ℒ, IsValidLink B ∅ ℓ := by
    intro ℓ hℓ
    rcases Finset.mem_image.mp hℓ with ⟨e, he, rfl⟩
    have hadj : F.Adj (Quot.out e).1 (Quot.out e).2 := by
      have hm : e ∈ F.edgeSet := mem_edgeFinset.mp he
      rw [← hedge_mk e] at hm
      exact hm
    rcases hF_cross _ _ hadj with ⟨i, j, _, hi, hj⟩
    refine ⟨?_, Or.inl ⟨(Quot.out e).1, (Quot.out e).2, rfl,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩,
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩⟩⟩
    simp [edgeToLink, F.ne_of_adj hadj]
  have hℒ_edisj : ∀ ℓ₁ ∈ ℒ, ∀ ℓ₂ ∈ ℒ, ℓ₁ ≠ ℓ₂ →
      Disjoint (listEdges ℓ₁).toFinset (listEdges ℓ₂).toFinset := by
    intro ℓ₁ h1 ℓ₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨e₂, _, rfl⟩
    have he_ne : e₁ ≠ e₂ := fun h => hne (congrArg edgeToLink h)
    rw [hedge_list, hedge_list]
    simp [he_ne]
  have hℒ_graph : linksGraph ℒ = F := by
    ext u v
    simp only [linksGraph, fromEdgeSet_adj, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨ℓ, hℓ, he⟩, _⟩
      rcases Finset.mem_image.mp hℓ with ⟨e, hFe, rfl⟩
      rw [hedge_list, List.mem_singleton] at he
      have hm : e ∈ F.edgeSet := mem_edgeFinset.mp hFe
      rw [← he] at hm
      exact hm
    · intro huv
      refine ⟨⟨edgeToLink s(u, v),
        Finset.mem_image.mpr ⟨s(u, v), mem_edgeFinset.mpr huv, rfl⟩, ?_⟩, F.ne_of_adj huv⟩
      rw [hedge_list]
      exact List.mem_singleton.mpr rfl
  have hℒ_disj_H : Disjoint (linksGraph ℒ) (⨆ i : Fin k, inducedSubgraph H (B i : Set V)) := by
    rw [hℒ_graph]
    refine disjoint_iff_forall_not_adj.mpr fun u v hF hH => ?_
    rcases hF_cross u v hF with ⟨i, j, hij, hui, hvj⟩
    rw [SimpleGraph.iSup_adj] at hH
    rcases hH with ⟨m, hum, hvm, _⟩
    have him : i = m := by
      by_contra hne
      exact Finset.disjoint_left.mp (hB_disj hne) hui hum
    have hjm : j = m := by
      by_contra hne
      exact Finset.disjoint_left.mp (hB_disj hne) hvj hvm
    exact hij (him.trans hjm.symm)
  have hdeg_core : ∀ v ∈ Finset.univ.biUnion B, (ℒ.filter (fun ℓ => isEndpoint ℓ v)).card ≤ Δ := by
    intro v _
    let other : List V → V := fun ℓ =>
      match ℓ with
      | [a, b] => if a = v then b else a
      | _ => v
    have hle : (ℒ.filter (fun ℓ => isEndpoint ℓ v)).card ≤ (F.neighborFinset v).card := by
      refine Finset.card_le_card_of_injOn other ?_ ?_
      · intro ℓ hℓ
        rcases Finset.mem_filter.mp hℓ with ⟨hℓL, hend⟩
        rcases Finset.mem_image.mp hℓL with ⟨e, hFe, rfl⟩
        have hadj : F.Adj (Quot.out e).1 (Quot.out e).2 := by
          have hm : e ∈ F.edgeSet := mem_edgeFinset.mp hFe
          rw [← hedge_mk e] at hm
          exact hm
        have hmem : v = (Quot.out e).1 ∨ v = (Quot.out e).2 := by
          simp only [isEndpoint, edgeToLink, List.head?_cons, List.getLast?_cons_cons,
            List.getLast?_singleton, Option.some.injEq] at hend
          exact hend.imp Eq.symm Eq.symm
        simp only [Finset.mem_coe, mem_neighborFinset, other, edgeToLink]
        split_ifs with h1
        · rwa [h1] at hadj
        · rcases hmem with h | h
          · exact False.elim (h1 h.symm)
          · rw [h]; exact hadj.symm
      · intro ℓ₁ h1 ℓ₂ h2 heq
        rcases Finset.mem_filter.mp h1 with ⟨h1L, hend1⟩
        rcases Finset.mem_filter.mp h2 with ⟨h2L, hend2⟩
        rcases Finset.mem_image.mp h1L with ⟨e₁, _, rfl⟩
        rcases Finset.mem_image.mp h2L with ⟨e₂, _, rfl⟩
        have hm1 : v = (Quot.out e₁).1 ∨ v = (Quot.out e₁).2 := by
          simp only [isEndpoint, edgeToLink, List.head?_cons, List.getLast?_cons_cons,
            List.getLast?_singleton, Option.some.injEq] at hend1
          exact hend1.imp Eq.symm Eq.symm
        have hm2 : v = (Quot.out e₂).1 ∨ v = (Quot.out e₂).2 := by
          simp only [isEndpoint, edgeToLink, List.head?_cons, List.getLast?_cons_cons,
            List.getLast?_singleton, Option.some.injEq] at hend2
          exact hend2.imp Eq.symm Eq.symm
        have hs1 : e₁ = s(v, other (edgeToLink e₁)) := by
          conv_lhs => rw [← hedge_mk e₁]
          simp only [other, edgeToLink]
          split_ifs with ha
          · rw [ha]
          · rcases hm1 with h | h
            · exact False.elim (ha h.symm)
            · rw [h, Sym2.eq_swap]
        have hs2 : e₂ = s(v, other (edgeToLink e₂)) := by
          conv_lhs => rw [← hedge_mk e₂]
          simp only [other, edgeToLink]
          split_ifs with ha
          · rw [ha]
          · rcases hm2 with h | h
            · exact False.elim (ha h.symm)
            · rw [h, Sym2.eq_swap]
        have he12 : e₁ = e₂ := by rw [hs1, hs2, heq]
        rw [he12]
    exact le_trans hle (hF_deg v)
  obtain ⟨H_used, hH_le, hH_decomp, hH_card, hH_deg⟩ :=
    lift_links hB_disj (Finset.disjoint_empty_right _) hd hd1 hγ hγ1 hη hη_le
      hN_min hB_size hcd hdeg_H hℒ_valid hℒ_edisj hℒ_disj_H hdeg_core
      (fun w hw => False.elim (Finset.notMem_empty w hw))
      hBudget_chunk hBudget_Z hBudget_deg
  rw [hℒ_graph] at hH_decomp
  have hE_le : (ℒ.card : ℝ) ≤ (E_max : ℝ) := by exact_mod_cast (hℒ_card ▸ hF_edges)
  have h62_nn : (0 : ℝ) ≤ 6 / γ + 2 := by positivity
  exact ⟨H_used, hH_le, hH_decomp, le_trans hH_card (mul_le_mul_of_nonneg_right hE_le h62_nn), hH_deg⟩

/-- Pair up a list of neighbors of `w` into 3-vertex links `[u, w, v]` plus at most one leftover
neighbor. -/
private def pairUp {V : Type*} (w : V) : List V → List (List V) × Option V
  | [] => ([], none)
  | [u] => ([], some u)
  | u :: v :: rest =>
    let res := pairUp w rest
    ([u, w, v] :: res.1, res.2)

/-- Structural, disjointness, and edge-partition properties of `pairUp w xs`. -/
private lemma pairUp_props {V : Type*} (w : V) :
    ∀ xs : List V, xs.Nodup → w ∉ xs →
      let P := (pairUp w xs).1
      let rem := (pairUp w xs).2
      (∀ ℓ ∈ P, ∃ u v, ℓ = [u, w, v] ∧ u ∈ xs ∧ v ∈ xs ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) ∧
      P.Nodup ∧
      (∀ ℓ₁ ∈ P, ∀ ℓ₂ ∈ P, ℓ₁ ≠ ℓ₂ → ∀ x, x ∈ ℓ₁ → x ∈ ℓ₂ → x = w) ∧
      (∀ u, rem = some u → u ∈ xs ∧ ∀ ℓ ∈ P, u ∉ ℓ) ∧
      (∀ e : Sym2 V,
        ((∃ ℓ ∈ P, e ∈ listEdges ℓ) ∨ (∃ u, rem = some u ∧ e = s(u, w))) ↔
          ∃ u ∈ xs, e = s(u, w)) ∧
      2 * P.length ≤ xs.length := by
  intro xs
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    intro hnd hw_not
    match xs with
    | [] =>
      simp [pairUp]
    | [u] =>
      simp [pairUp]
    | u :: v :: rest =>
      have hnd_u : u ∉ v :: rest ∧ (v :: rest).Nodup := List.nodup_cons.mp hnd
      have hnd_v : v ∉ rest ∧ rest.Nodup := List.nodup_cons.mp hnd_u.2
      have huv : u ≠ v := fun h => hnd_u.1 (h ▸ List.mem_cons_self ..)
      have hu_rest : u ∉ rest := fun h => hnd_u.1 (List.mem_cons_of_mem _ h)
      have hv_rest : v ∉ rest := hnd_v.1
      have huw : u ≠ w := fun h => hw_not (h ▸ List.mem_cons_self ..)
      have hvw : v ≠ w := fun h => hw_not (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hw_rest : w ∉ rest := fun h => hw_not (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      have hlen_lt : rest.length < n := by rw [← hn]; simp
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih rest.length hlen_lt rest rfl hnd_v.2 hw_rest
      dsimp only [pairUp]
      have hnot_in_rest : ∀ ℓ ∈ (pairUp w rest).1, u ∉ ℓ ∧ v ∉ ℓ := by
        intro ℓ hℓ
        rcases h1 ℓ hℓ with ⟨a, b, rfl, ha, hb, _, _, _⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨fun h => hu_rest (h ▸ ha), huw, fun h => hu_rest (h ▸ hb)⟩,
          ⟨fun h => hv_rest (h ▸ ha), hvw, fun h => hv_rest (h ▸ hb)⟩⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ℓ hℓ
        rcases List.mem_cons.mp hℓ with rfl | hℓ'
        · exact ⟨u, v, rfl, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
            huv, huw, hvw⟩
        · rcases h1 ℓ hℓ' with ⟨a, b, rfl, ha, hb, hab, haw, hbw⟩
          exact ⟨a, b, rfl, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha),
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), hab, haw, hbw⟩
      · rw [List.nodup_cons]
        refine ⟨fun hmem => (hnot_in_rest [u, w, v] hmem).1 (List.mem_cons_self ..), h2⟩
      · intro ℓ₁ hℓ1 ℓ₂ hℓ2 hne x hx1 hx2
        rcases List.mem_cons.mp hℓ1 with rfl | hℓ1' <;> rcases List.mem_cons.mp hℓ2 with rfl | hℓ2'
        · exact False.elim (hne rfl)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
          rcases hx1 with rfl | rfl | rfl
          · exact False.elim ((hnot_in_rest ℓ₂ hℓ2').1 hx2)
          · rfl
          · exact False.elim ((hnot_in_rest ℓ₂ hℓ2').2 hx2)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
          rcases hx2 with rfl | rfl | rfl
          · exact False.elim ((hnot_in_rest ℓ₁ hℓ1').1 hx1)
          · rfl
          · exact False.elim ((hnot_in_rest ℓ₁ hℓ1').2 hx1)
        · exact h3 ℓ₁ hℓ1' ℓ₂ hℓ2' hne x hx1 hx2
      · intro a ha
        obtain ⟨ha_rest, ha_not⟩ := h4 a ha
        refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha_rest), fun ℓ hℓ => ?_⟩
        rcases List.mem_cons.mp hℓ with rfl | hℓ'
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => hu_rest (h ▸ ha_rest), fun h => hw_rest (h ▸ ha_rest),
            fun h => hv_rest (h ▸ ha_rest)⟩
        · exact ha_not ℓ hℓ'
      · intro e
        constructor
        · rintro (⟨ℓ, hℓ, he⟩ | ⟨a, ha, rfl⟩)
          · rcases List.mem_cons.mp hℓ with rfl | hℓ'
            · simp only [listEdges_cons_cons, listEdges_singleton, List.mem_cons,
                List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl
              · exact ⟨u, List.mem_cons_self .., rfl⟩
              · exact ⟨v, List.mem_cons_of_mem _ (List.mem_cons_self ..), Sym2.eq_swap⟩
            · rcases (h5 e).mp (Or.inl ⟨ℓ, hℓ', he⟩) with ⟨a, ha, rfl⟩
              exact ⟨a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha), rfl⟩
          · rcases (h5 s(a, w)).mp (Or.inr ⟨a, ha, rfl⟩) with ⟨b, hb, heq⟩
            exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), heq⟩
        · rintro ⟨a, ha, rfl⟩
          rcases List.mem_cons.mp ha with hEq | ha'
          · rw [hEq]
            exact Or.inl ⟨[u, w, v], List.mem_cons_self .., by simp [listEdges]⟩
          · rcases List.mem_cons.mp ha' with hEq | ha''
            · rw [hEq]
              exact Or.inl ⟨[u, w, v], List.mem_cons_self .., by simp [listEdges, Sym2.eq_swap]⟩
            · rcases (h5 s(a, w)).mpr ⟨a, ha'', rfl⟩ with ⟨ℓ, hℓ, he⟩ | hrem
              · exact Or.inl ⟨ℓ, List.mem_cons_of_mem _ hℓ, he⟩
              · exact Or.inr hrem
      · rw [← hn]
        simp only [List.length_cons] at h6 ⊢
        omega

open Classical in
/-- **Rainbow Cut-Lifting for Bipartite Graphs (`rainbow_cut_lifting_bipartite`)**:
Given a bipartite graph `L` between `V_core = ⋃ i, B i` and `W` (`Disjoint V_core W`) with
degrees `≤ Δ` on both sides and at most `E_max` edges, pairs up the edges at each `w ∈ W` into
`⌊deg_L(w) / 2⌋` 3-vertex links `[u, w, v]` plus at most `1` leftover single edge per `w ∈ W`,
and lifts all links via `lift_links`. -/
theorem rainbow_cut_lifting_bipartite {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {H L : SimpleGraph V} {B : Fin k → Finset V} {W : Finset V}
    {d γ η N_min : ℝ} {Δ E_max : ℕ}
    (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hBW : Disjoint (Finset.univ.biUnion B) W)
    (hd : 0 < d) (hd1 : d ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η) (hη_le : η ≤ γ / 4)
    (hN_min : 0 < N_min) (hB_size : ∀ i : Fin k, N_min ≤ ((B i).card : ℝ))
    (hcd : ∀ i : Fin k, IsCutDense H (B i) d)
    (hdeg_H : ∀ i : Fin k, ∀ v ∈ B i, γ * ((B i).card : ℝ) ≤ ((H.neighborFinset v ∩ B i).card : ℝ))
    (hL_bip : ∀ u v, L.Adj u v →
      (u ∈ Finset.univ.biUnion B ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ Finset.univ.biUnion B))
    (hL_deg_core : ∀ v ∈ Finset.univ.biUnion B, L.degree v ≤ Δ)
    (hL_deg_W : ∀ w ∈ W, L.degree w ≤ Δ)
    (hL_edges : L.edgeFinset.card ≤ E_max)
    (hBudget_chunk : (k : ℝ) * ((Nat.ceil (2 / (d * γ ^ 2 / 320)) : ℕ) : ℝ) *
      Real.exp (-(d * γ ^ 2 / 320) ^ 2 * N_min / 4) < 1)
    (hBudget_Z : (Δ : ℝ) * (6 / γ + 2) / η < d * γ / 64 * N_min)
    (hBudget_deg : (Δ : ℝ) + 2 ≤ γ / 4 * N_min) :
    let q_split := Nat.ceil (2 / (d * γ ^ 2 / 320))
    ∃ H_used : SimpleGraph V,
      H_used ≤ ⨆ i : Fin k, inducedSubgraph H (B i : Set V) ∧
      HasCycleEdgeDecomp (L ⊔ H_used) (W.card + 4 * k * (3 * Δ + 1) * q_split) ∧
      (H_used.edgeFinset.card : ℝ) ≤ (E_max : ℝ) / 2 * (6 / γ + 2) ∧
      (∀ i : Fin k, ∀ v ∈ B i, (H_used.degree v : ℝ) ≤ η * ((B i).card : ℝ) + 2 + (Δ : ℝ)) := by
  intro q_split
  let V_core := Finset.univ.biUnion B
  let xs : V → List V := fun w => (L.neighborFinset w).toList
  have hxs_nd : ∀ w, (xs w).Nodup := fun w => Finset.nodup_toList _
  have hxs_not_w : ∀ w, w ∉ xs w := fun w hw =>
    L.ne_of_adj ((mem_neighborFinset L w w).mp (Finset.mem_toList.mp hw)) rfl
  have hxs_core : ∀ w ∈ W, ∀ u ∈ xs w, u ∈ V_core := by
    intro w hw u hu
    have hadj : L.Adj w u := (mem_neighborFinset L w u).mp (Finset.mem_toList.mp hu)
    rcases hL_bip w u hadj with ⟨hwc, _⟩ | ⟨_, huc⟩
    · exact False.elim (Finset.disjoint_left.mp hBW hwc hw)
    · exact huc
  let ℒ_w : V → Finset (List V) := fun w => (pairUp w (xs w)).1.toFinset
  let ℒ : Finset (List V) := W.biUnion ℒ_w
  let E_left_fin : Finset (Sym2 V) :=
    W.biUnion (fun w => match (pairUp w (xs w)).2 with | none => ∅ | some u => {s(u, w)})
  let L_left : SimpleGraph V := SimpleGraph.fromEdgeSet (E_left_fin : Set (Sym2 V))
  have hL_left_nodiag : ∀ e ∈ (E_left_fin : Set (Sym2 V)), ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨w, _, hw⟩
    cases hrem : (pairUp w (xs w)).2 with
    | none => simp [hrem] at hw
    | some u =>
      simp only [hrem, Finset.mem_singleton] at hw
      subst hw
      rw [Sym2.mk_isDiag_iff]
      have hu_in := ((pairUp_props w (xs w) (hxs_nd w) (hxs_not_w w)).2.2.2.1 u hrem).1
      exact fun h => hxs_not_w w (h ▸ hu_in)
  have hL_left_edgeSet : L_left.edgeSet = (E_left_fin : Set (Sym2 V)) :=
    edgeSet_fromEdgeSet_of_nodiag hL_left_nodiag
  have hL_left_card : L_left.edgeFinset.card ≤ W.card := by
    have hfin : L_left.edgeFinset = E_left_fin := by
      ext e; simp [mem_edgeFinset, hL_left_edgeSet]
    rw [hfin]
    calc E_left_fin.card
        ≤ ∑ w ∈ W, (match (pairUp w (xs w)).2 with | none => (∅ : Finset (Sym2 V)) | some u => {s(u, w)}).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ W, 1 := by
          refine Finset.sum_le_sum fun w _ => ?_
          cases (pairUp w (xs w)).2 <;> simp
      _ = W.card := by simp
  -- Every ℓ ∈ ℒ_w w has form [u, w, v] with u, v ∈ V_core, u ≠ v
  have hℒw_form : ∀ w ∈ W, ∀ ℓ ∈ ℒ_w w,
      ∃ u v, ℓ = [u, w, v] ∧ u ∈ V_core ∧ v ∈ V_core ∧ L.Adj u w ∧ L.Adj v w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
    intro w hw ℓ hℓ
    have hprops := pairUp_props w (xs w) (hxs_nd w) (hxs_not_w w)
    rcases hprops.1 ℓ (List.mem_toFinset.mp hℓ) with ⟨u, v, rfl, hu, hv, huv, huw, hvw⟩
    exact ⟨u, v, rfl, hxs_core w hw u hu, hxs_core w hw v hv,
      ((mem_neighborFinset L w u).mp (Finset.mem_toList.mp hu)).symm,
      ((mem_neighborFinset L w v).mp (Finset.mem_toList.mp hv)).symm, huv, huw, hvw⟩
  have hℒ_valid : ∀ ℓ ∈ ℒ, IsValidLink B W ℓ := by
    intro ℓ hℓ
    rcases Finset.mem_biUnion.mp hℓ with ⟨w, hw, hℓw⟩
    rcases hℒw_form w hw ℓ hℓw with ⟨u, v, rfl, hu, hv, _, _, huv, huw, hvw⟩
    refine ⟨?_, Or.inr ⟨u, w, v, rfl, hu, hw, hv⟩⟩
    simp [List.nodup_cons, huv, huw, hvw.symm]
  -- Every edge of a link ℓ ∈ ℒ_w w has w as its unique W-endpoint
  have hℒ_edge_W : ∀ w ∈ W, ∀ ℓ ∈ ℒ_w w, ∀ e ∈ listEdges ℓ,
      ∃ u ∈ V_core, e = s(u, w) ∧ L.Adj u w := by
    intro w hw ℓ hℓ e he
    rcases hℒw_form w hw ℓ hℓ with ⟨u, v, rfl, hu, hv, hadju, hadjv, _, _, _⟩
    simp only [listEdges_cons_cons, listEdges_singleton, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨u, hu, rfl, hadju⟩
    · exact ⟨v, hv, Sym2.eq_swap, hadjv⟩
  have hpair_W_eq : ∀ {u₁ u₂ w₁ w₂ : V},
      u₁ ∈ V_core → u₂ ∈ V_core → w₁ ∈ W → w₂ ∈ W → s(u₁, w₁) = s(u₂, w₂) → u₁ = u₂ ∧ w₁ = w₂ := by
    intro u₁ u₂ w₁ w₂ hu1 hu2 hw1 hw2 hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exact False.elim (Finset.disjoint_left.mp hBW hu1 (h1 ▸ hw2))
  -- Edge-disjointness of ℒ
  have hℒ_edisj : ∀ ℓ₁ ∈ ℒ, ∀ ℓ₂ ∈ ℒ, ℓ₁ ≠ ℓ₂ →
      Disjoint (listEdges ℓ₁).toFinset (listEdges ℓ₂).toFinset := by
    intro ℓ₁ h1 ℓ₂ h2 hne
    rcases Finset.mem_biUnion.mp h1 with ⟨w₁, hw1, hℓ1⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨w₂, hw2, hℓ2⟩
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases hℒ_edge_W w₁ hw1 ℓ₁ hℓ1 e (List.mem_toFinset.mp he1) with ⟨u₁, hu1, heq1, _⟩
    rcases hℒ_edge_W w₂ hw2 ℓ₂ hℓ2 e (List.mem_toFinset.mp he2) with ⟨u₂, hu2, heq2, _⟩
    obtain ⟨hu12, hw12⟩ := hpair_W_eq hu1 hu2 hw1 hw2 (heq1.symm.trans heq2)
    subst hw12; subst hu12
    have hprops := pairUp_props w₁ (xs w₁) (hxs_nd w₁) (hxs_not_w w₁)
    have hu_in_1 : u₁ ∈ ℓ₁ := by
      rcases hℒw_form w₁ hw1 ℓ₁ hℓ1 with ⟨a, b, rfl, ha, hb, _, _, _, _, _⟩
      have he1' := List.mem_toFinset.mp he1
      simp only [listEdges_cons_cons, listEdges_singleton, List.mem_cons, List.not_mem_nil, or_false] at he1'
      rcases he1' with hA | hA
      · have := (hpair_W_eq hu1 ha hw1 hw1 (heq1.symm.trans hA)).1
        subst this; exact List.mem_cons_self ..
      · have := (hpair_W_eq hu1 hb hw1 hw1 (heq1.symm.trans (hA.trans Sym2.eq_swap))).1
        subst this; simp
    have hu_in_2 : u₁ ∈ ℓ₂ := by
      rcases hℒw_form w₁ hw1 ℓ₂ hℓ2 with ⟨a, b, rfl, ha, hb, _, _, _, _, _⟩
      have he2' := List.mem_toFinset.mp he2
      simp only [listEdges_cons_cons, listEdges_singleton, List.mem_cons, List.not_mem_nil, or_false] at he2'
      rcases he2' with hA | hA
      · have := (hpair_W_eq hu1 ha hw1 hw1 (heq2.symm.trans hA)).1
        subst this; exact List.mem_cons_self ..
      · have := (hpair_W_eq hu1 hb hw1 hw1 (heq2.symm.trans (hA.trans Sym2.eq_swap))).1
        subst this; simp
    have huw : u₁ = w₁ := hprops.2.2.1 ℓ₁ (List.mem_toFinset.mp hℓ1) ℓ₂ (List.mem_toFinset.mp hℓ2) hne u₁ hu_in_1 hu_in_2
    exact Finset.disjoint_left.mp hBW hu1 (huw ▸ hw1)
  -- Partition L = linksGraph ℒ ⊔ L_left with Disjoint (linksGraph ℒ) L_left
  have hL_split : L = linksGraph ℒ ⊔ L_left := by
    ext x y
    simp only [sup_adj, linksGraph, fromEdgeSet_adj, Set.mem_iUnion, Set.mem_ofPred_eq]
    have hLleft_adj : L_left.Adj x y ↔ s(x, y) ∈ E_left_fin := by
      change s(x, y) ∈ L_left.edgeSet ↔ s(x, y) ∈ E_left_fin
      rw [hL_left_edgeSet]; rfl
    rw [hLleft_adj]
    constructor
    · intro hxy
      rcases hL_bip x y hxy with ⟨hxc, hyW⟩ | ⟨hxW, hyc⟩
      · have hx_in : x ∈ xs y := Finset.mem_toList.mpr ((mem_neighborFinset L y x).mpr hxy.symm)
        have hprops := pairUp_props y (xs y) (hxs_nd y) (hxs_not_w y)
        rcases (hprops.2.2.2.2.1 s(x, y)).mpr ⟨x, hx_in, rfl⟩ with ⟨ℓ, hℓ, he⟩ | ⟨u, hrem, heq⟩
        · exact Or.inl ⟨⟨ℓ, Finset.mem_biUnion.mpr ⟨y, hyW, List.mem_toFinset.mpr hℓ⟩, he⟩, L.ne_of_adj hxy⟩
        · refine Or.inr (Finset.mem_biUnion.mpr ⟨y, hyW, ?_⟩)
          simp only [hrem, Finset.mem_singleton, heq]
      · have hy_in : y ∈ xs x := Finset.mem_toList.mpr ((mem_neighborFinset L x y).mpr hxy)
        have hprops := pairUp_props x (xs x) (hxs_nd x) (hxs_not_w x)
        rcases (hprops.2.2.2.2.1 s(x, y)).mpr ⟨y, hy_in, Sym2.eq_swap⟩ with ⟨ℓ, hℓ, he⟩ | ⟨u, hrem, heq⟩
        · exact Or.inl ⟨⟨ℓ, Finset.mem_biUnion.mpr ⟨x, hxW, List.mem_toFinset.mpr hℓ⟩, he⟩, L.ne_of_adj hxy⟩
        · refine Or.inr (Finset.mem_biUnion.mpr ⟨x, hxW, ?_⟩)
          simp only [hrem, Finset.mem_singleton, heq]
    · rintro (⟨⟨ℓ, hℓ, he⟩, _⟩ | hleft)
      · rcases Finset.mem_biUnion.mp hℓ with ⟨w, hw, hℓw⟩
        rcases hℒ_edge_W w hw ℓ hℓw s(x, y) he with ⟨u, _, heq, hadj⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
      · rcases Finset.mem_biUnion.mp hleft with ⟨w, _, hw⟩
        cases hrem : (pairUp w (xs w)).2 with
        | none => simp [hrem] at hw
        | some u =>
          simp only [hrem, Finset.mem_singleton] at hw
          have hu_in := ((pairUp_props w (xs w) (hxs_nd w) (hxs_not_w w)).2.2.2.1 u hrem).1
          have hadj : L.Adj u w := ((mem_neighborFinset L w u).mp (Finset.mem_toList.mp hu_in)).symm
          rw [Sym2.eq_iff] at hw
          rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj
          · exact hadj.symm
  have hℒ_disj_Lleft : Disjoint (linksGraph ℒ) L_left := by
    refine disjoint_iff_forall_not_adj.mpr fun x y h1 h2 => ?_
    have h1' : ∃ ℓ ∈ ℒ, s(x, y) ∈ listEdges ℓ := by
      simp only [linksGraph, fromEdgeSet_adj, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at h1
      exact h1.1
    have h2' : s(x, y) ∈ E_left_fin := by
      change s(x, y) ∈ L_left.edgeSet at h2
      rwa [hL_left_edgeSet] at h2
    rcases h1' with ⟨ℓ, hℓ, he⟩
    rcases Finset.mem_biUnion.mp hℓ with ⟨w₁, hw1, hℓ1⟩
    rcases hℒ_edge_W w₁ hw1 ℓ hℓ1 s(x, y) he with ⟨u₁, hu1, heq1, _⟩
    rcases Finset.mem_biUnion.mp h2' with ⟨w₂, hw2, hrem_mem⟩
    cases hrem : (pairUp w₂ (xs w₂)).2 with
    | none => simp [hrem] at hrem_mem
    | some u₂ =>
      simp only [hrem, Finset.mem_singleton] at hrem_mem
      have hu2_in := ((pairUp_props w₂ (xs w₂) (hxs_nd w₂) (hxs_not_w w₂)).2.2.2.1 u₂ hrem).1
      have hu2_core : u₂ ∈ V_core := hxs_core w₂ hw2 u₂ hu2_in
      obtain ⟨hu12, hw12⟩ := hpair_W_eq hu1 hu2_core hw1 hw2 (heq1.symm.trans hrem_mem)
      subst hw12; subst hu12
      have hu_in_ℓ : u₁ ∈ ℓ := by
        rcases hℒw_form w₁ hw1 ℓ hℓ1 with ⟨a, b, rfl, ha, hb, _, _, _, _, _⟩
        simp only [listEdges_cons_cons, listEdges_singleton, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with hA | hA
        · have := (hpair_W_eq hu1 ha hw1 hw1 (heq1.symm.trans hA)).1
          subst this; exact List.mem_cons_self ..
        · have := (hpair_W_eq hu1 hb hw1 hw1 (heq1.symm.trans (hA.trans Sym2.eq_swap))).1
          subst this; simp
      exact ((pairUp_props w₁ (xs w₁) (hxs_nd w₁) (hxs_not_w w₁)).2.2.2.1 u₁ hrem).2
        ℓ (List.mem_toFinset.mp hℓ1) hu_in_ℓ
  have hL_disj_H : Disjoint L (⨆ i : Fin k, inducedSubgraph H (B i : Set V)) := by
    refine disjoint_iff_forall_not_adj.mpr fun u v hL hH => ?_
    rw [SimpleGraph.iSup_adj] at hH
    rcases hH with ⟨i, hui, hvi, _⟩
    have huc : u ∈ V_core := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hui⟩
    have hvc : v ∈ V_core := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩
    rcases hL_bip u v hL with ⟨_, hvW⟩ | ⟨huW, _⟩
    · exact Finset.disjoint_left.mp hBW hvc hvW
    · exact Finset.disjoint_left.mp hBW huc huW
  have hℒ_disj_H : Disjoint (linksGraph ℒ) (⨆ i : Fin k, inducedSubgraph H (B i : Set V)) :=
    hL_disj_H.mono_left (hL_split.symm ▸ le_sup_left)
  -- Degree bounds on ℒ for V_core and W
  have hdeg_core : ∀ v ∈ V_core, (ℒ.filter (fun ℓ => isEndpoint ℓ v)).card ≤ Δ := by
    intro v hv
    let midOf : List V → V := fun ℓ => ℓ[1]?.getD v
    have hle : (ℒ.filter (fun ℓ => isEndpoint ℓ v)).card ≤ (L.neighborFinset v).card := by
      refine Finset.card_le_card_of_injOn midOf ?_ ?_
      · intro ℓ hℓ
        rcases Finset.mem_filter.mp hℓ with ⟨hℓL, hend⟩
        rcases Finset.mem_biUnion.mp hℓL with ⟨w, hw, hℓw⟩
        rcases hℒw_form w hw ℓ hℓw with ⟨a, b, rfl, _, _, hadja, hadjb, _, _, _⟩
        simp only [isEndpoint, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
          Option.some.injEq] at hend
        simp only [Finset.mem_coe, mem_neighborFinset, midOf, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some]
        rcases hend with rfl | rfl
        · exact hadja
        · exact hadjb
      · intro ℓ₁ h1 ℓ₂ h2 heq
        rcases Finset.mem_filter.mp h1 with ⟨h1L, hend1⟩
        rcases Finset.mem_filter.mp h2 with ⟨h2L, hend2⟩
        rcases Finset.mem_biUnion.mp h1L with ⟨w₁, hw1, hℓ1⟩
        rcases Finset.mem_biUnion.mp h2L with ⟨w₂, hw2, hℓ2⟩
        rcases hℒw_form w₁ hw1 ℓ₁ hℓ1 with ⟨a₁, b₁, h1eq, _, _, _, _, _, _, _⟩
        rcases hℒw_form w₂ hw2 ℓ₂ hℓ2 with ⟨a₂, b₂, h2eq, _, _, _, _, _, _, _⟩
        have hw12 : w₁ = w₂ := by simpa [midOf, h1eq, h2eq] using heq
        subst hw12
        by_contra hne
        have hv1 : v ∈ ℓ₁ :=
          ((isValidLink_mem_core_iff_isEndpoint hBW (hℒ_valid ℓ₁ h1L) v).mpr hend1).1
        have hv2 : v ∈ ℓ₂ :=
          ((isValidLink_mem_core_iff_isEndpoint hBW (hℒ_valid ℓ₂ h2L) v).mpr hend2).1
        have hvw : v = w₁ :=
          (pairUp_props w₁ (xs w₁) (hxs_nd w₁) (hxs_not_w w₁)).2.2.1
            ℓ₁ (List.mem_toFinset.mp hℓ1) ℓ₂ (List.mem_toFinset.mp hℓ2) hne v hv1 hv2
        exact Finset.disjoint_left.mp hBW hv (hvw ▸ hw1)
    exact le_trans hle (hL_deg_core v hv)
  have hdeg_W : ∀ w ∈ W, (ℒ.filter (fun ℓ => w ∈ ℓ)).card ≤ Δ := by
    intro w hw
    have hsub : ℒ.filter (fun ℓ => w ∈ ℓ) ⊆ ℒ_w w := by
      intro ℓ hℓ
      rcases Finset.mem_filter.mp hℓ with ⟨hℓL, hwℓ⟩
      rcases Finset.mem_biUnion.mp hℓL with ⟨w', hw', hℓw'⟩
      rcases hℒw_form w' hw' ℓ hℓw' with ⟨a, b, rfl, ha, hb, _, _, _, _, _⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwℓ
      rcases hwℓ with rfl | rfl | rfl
      · exact False.elim (Finset.disjoint_left.mp hBW ha hw)
      · exact hℓw'
      · exact False.elim (Finset.disjoint_left.mp hBW hb hw)
    have h1 : (ℒ_w w).card ≤ (pairUp w (xs w)).1.length := List.toFinset_card_le _
    have h2 : 2 * (pairUp w (xs w)).1.length ≤ (xs w).length :=
      (pairUp_props w (xs w) (hxs_nd w) (hxs_not_w w)).2.2.2.2.2
    have h3 : (xs w).length = L.degree w := Finset.length_toList _
    have h4 : L.degree w ≤ Δ := hL_deg_W w hw
    have h0 := Finset.card_le_card hsub
    omega
  -- Total link count bound: 2 * ℒ.card ≤ L.edgeFinset.card ≤ E_max
  have hℒ_card_2 : 2 * ℒ.card ≤ E_max := by
    have hcard_each : ∀ ℓ ∈ ℒ, (listEdges ℓ).toFinset.card = 2 := by
      intro ℓ hℓ
      rcases Finset.mem_biUnion.mp hℓ with ⟨w, hw, hℓw⟩
      rcases hℒw_form w hw ℓ hℓw with ⟨u, v, rfl, _, _, _, _, huv, huw, _⟩
      simp only [listEdges_cons_cons, listEdges_singleton, List.toFinset_cons, List.toFinset_nil]
      refine Finset.card_pair fun hEq => ?_
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huw h1
      · exact huv h1
    have hbi_sub : ℒ.biUnion (fun ℓ => (listEdges ℓ).toFinset) ⊆ L.edgeFinset := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨ℓ, hℓ, heℓ⟩
      rcases Finset.mem_biUnion.mp hℓ with ⟨w, hw, hℓw⟩
      rcases hℒ_edge_W w hw ℓ hℓw e (List.mem_toFinset.mp heℓ) with ⟨u, _, rfl, hadj⟩
      exact mem_edgeFinset.mpr hadj
    have hbi_card : (ℒ.biUnion (fun ℓ => (listEdges ℓ).toFinset)).card = 2 * ℒ.card := by
      rw [Finset.card_biUnion (fun ℓ₁ h1 ℓ₂ h2 hne => hℒ_edisj ℓ₁ h1 ℓ₂ h2 hne)]
      rw [Finset.sum_congr rfl hcard_each]
      simp [mul_comm]
    calc 2 * ℒ.card = (ℒ.biUnion (fun ℓ => (listEdges ℓ).toFinset)).card := hbi_card.symm
      _ ≤ L.edgeFinset.card := Finset.card_le_card hbi_sub
      _ ≤ E_max := hL_edges
  -- Call lift_links!
  obtain ⟨H_used, hH_le, hH_decomp, hH_card, hH_deg⟩ :=
    lift_links hB_disj hBW hd hd1 hγ hγ1 hη hη_le hN_min hB_size hcd hdeg_H
      hℒ_valid hℒ_edisj hℒ_disj_H hdeg_core hdeg_W hBudget_chunk hBudget_Z hBudget_deg
  have hLleft_decomp : HasCycleEdgeDecomp L_left W.card :=
    (hasCycleEdgeDecomp_of_edgeFinset_card L_left).mono (by convert hL_left_card)
  have hLleft_disj_Hused : Disjoint L_left H_used :=
    (hL_disj_H.mono_left (hL_split.symm ▸ le_sup_right)).mono_right hH_le
  have hfull_decomp : HasCycleEdgeDecomp (L ⊔ H_used) (W.card + 4 * k * (3 * Δ + 1) * q_split) := by
    have hsup : L ⊔ H_used = L_left ⊔ (linksGraph ℒ ⊔ H_used) := by
      rw [hL_split]; ac_rfl
    rw [hsup]
    exact hasCycleEdgeDecomp_sup (disjoint_sup_right.mpr ⟨hℒ_disj_Lleft.symm, hLleft_disj_Hused⟩)
      hLleft_decomp hH_decomp
  have hℒ_le_half : (ℒ.card : ℝ) ≤ (E_max : ℝ) / 2 := by
    have hcast : (2 : ℝ) * (ℒ.card : ℝ) ≤ (E_max : ℝ) := by exact_mod_cast hℒ_card_2
    linarith
  have h62_nn : (0 : ℝ) ≤ 6 / γ + 2 := by positivity
  exact ⟨H_used, hH_le, hfull_decomp, le_trans hH_card (mul_le_mul_of_nonneg_right hℒ_le_half h62_nn),
    hH_deg⟩

end CutLifting

end Erdos184
