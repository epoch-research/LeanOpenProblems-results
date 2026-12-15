import FormalConjecturesUtil

/-!
# Bipartite Cut Infrastructure for Erdős Problem 23

This module develops the elementary cut and bipartition lemmas for simple graphs:
1. Characterization of bipartite subgraphs induced by vertex cuts `L : Finset V`.
2. Exact monochromatic edge count identities (`card_monoEdges_add_sum_degree`).
3. The Two-Independent-Set Cut Lemma (`card_monoEdges_union_indep`).
4. The Greedy Extension Lemma (`exists_cut_le_of_disjoint_indep`):
   `2 * mono(G, L) + e(A, B) ≤ m` for any disjoint independent sets `A, B`.
5. The 5-Vertex Induction Lemma for reducing the vertex count by 5.
-/

open SimpleGraph Finset BigOperators

namespace Erdos23

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The spanning bipartite subgraph of `G` consisting of edges crossing the cut `(L, V \ L)`. -/
def bipartiteSubgraph (G : SimpleGraph V) (L : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u ∈ L ↔ v ∉ L)
  symm := ⟨fun _ _ ⟨hadj, hmem⟩ => ⟨G.symm.symm _ _ hadj, by tauto⟩⟩
  loopless := ⟨fun u ⟨hadj, _⟩ => G.loopless.irrefl u hadj⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) :
    DecidableRel (bipartiteSubgraph G L).Adj := by
  intro u v
  dsimp [bipartiteSubgraph]
  infer_instance

omit [Fintype V] in
lemma bipartiteSubgraph_le (G : SimpleGraph V) (L : Finset V) :
    bipartiteSubgraph G L ≤ G :=
  fun _ _ h => h.1

omit [Fintype V] in
lemma bipartiteSubgraph_isBipartite (G : SimpleGraph V) (L : Finset V) :
    (bipartiteSubgraph G L).IsBipartite := by
  refine ⟨Coloring.mk (fun v => if v ∈ L then (0 : Fin 2) else 1) ?_⟩
  intro u v hadj
  rcases hadj with ⟨_, hmem⟩
  by_cases hu : u ∈ L
  · have hv : v ∉ L := hmem.mp hu
    simp [hu, hv]
  · have hv : v ∈ L := not_not.mp (hmem.not.mp hu)
    simp [hu, hv]

/-- Number of ordered adjacent pairs `(u, v)` with `u ∈ A` and `v ∈ B`. -/
def cutPairs (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ u ∈ A, (G.neighborFinset u ∩ B).card

lemma cutPairs_eq_sum_filter (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    cutPairs G A B = ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
  unfold cutPairs
  refine sum_congr rfl fun u _ => ?_
  rw [sum_boole, Nat.cast_id]
  congr 1
  ext v
  simp [mem_neighborFinset, and_comm]

lemma cutPairs_comm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    cutPairs G A B = cutPairs G B A := by
  rw [cutPairs_eq_sum_filter, cutPairs_eq_sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  simp only [G.adj_comm]

lemma cutPairs_empty_left (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    cutPairs G ∅ B = 0 := by
  simp [cutPairs]

lemma cutPairs_empty_right (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    cutPairs G A ∅ = 0 := by
  simp [cutPairs]

lemma cutPairs_insert_left (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) {w : V} (hw : w ∉ A) :
    cutPairs G (insert w A) B = cutPairs G A B + (G.neighborFinset w ∩ B).card := by
  unfold cutPairs
  rw [sum_insert hw, add_comm]

lemma cutPairs_insert_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) {w : V} (hw : w ∉ B) :
    cutPairs G A (insert w B) = cutPairs G A B + (G.neighborFinset w ∩ A).card := by
  rw [cutPairs_comm G A (insert w B), cutPairs_insert_left G B A hw, cutPairs_comm G B A]

lemma cutPairs_union_left (G : SimpleGraph V) [DecidableRel G.Adj]
    {A₁ A₂ : Finset V} (B : Finset V) (hdisj : Disjoint A₁ A₂) :
    cutPairs G (A₁ ∪ A₂) B = cutPairs G A₁ B + cutPairs G A₂ B := by
  unfold cutPairs
  rw [sum_union hdisj]

lemma cutPairs_union_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) {B₁ B₂ : Finset V} (hdisj : Disjoint B₁ B₂) :
    cutPairs G A (B₁ ∪ B₂) = cutPairs G A B₁ + cutPairs G A B₂ := by
  rw [cutPairs_comm G A (B₁ ∪ B₂), cutPairs_union_left G A hdisj,
      cutPairs_comm G B₁ A, cutPairs_comm G B₂ A]

lemma neighborFinset_inter_union_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) (u : V) :
    (G.neighborFinset u ∩ L).card + (G.neighborFinset u ∩ (univ \ L)).card = G.degree u := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext v
    simp only [mem_union, mem_inter, mem_neighborFinset, mem_sdiff, mem_univ, true_and]
    tauto
  · exact disjoint_iff_ne.mpr fun x hx y hy hxy => by
      subst hxy
      exact (mem_sdiff.mp (mem_inter.mp hy).2).2 (mem_inter.mp hx).2

lemma cutPairs_self_insert (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {w : V} (hw : w ∉ S) :
    cutPairs G (insert w S) (insert w S) =
      cutPairs G S S + 2 * (G.neighborFinset w ∩ S).card := by
  have hdisj : Disjoint ({w} : Finset V) S := disjoint_singleton_left.mpr hw
  have h1 : insert w S = {w} ∪ S := by ext x; simp
  rw [h1, cutPairs_union_left G _ hdisj, cutPairs_union_right G {w} hdisj,
      cutPairs_union_right G S hdisj]
  have hww : cutPairs G {w} {w} = 0 := by
    simp [cutPairs]
  have hSw : cutPairs G S {w} = (G.neighborFinset w ∩ S).card := by
    rw [cutPairs_comm]
    simp [cutPairs]
  have hwS : cutPairs G {w} S = (G.neighborFinset w ∩ S).card := by
    simp [cutPairs]
  omega

lemma neighborFinset_bipartiteSubgraph_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) {u : V} (hu : u ∈ L) :
    (bipartiteSubgraph G L).neighborFinset u = G.neighborFinset u ∩ (univ \ L) := by
  ext v
  simp only [mem_neighborFinset, mem_inter, mem_sdiff, mem_univ, true_and]
  change G.Adj u v ∧ (u ∈ L ↔ v ∉ L) ↔ G.Adj u v ∧ v ∉ L
  simp [hu]

lemma neighborFinset_bipartiteSubgraph_of_not_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) {u : V} (hu : u ∉ L) :
    (bipartiteSubgraph G L).neighborFinset u = G.neighborFinset u ∩ L := by
  ext v
  simp only [mem_neighborFinset, mem_inter]
  change G.Adj u v ∧ (u ∈ L ↔ v ∉ L) ↔ G.Adj u v ∧ v ∈ L
  simp [hu]

lemma card_edgeFinset_bipartiteSubgraph (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) :
    (bipartiteSubgraph G L).edgeFinset.card = cutPairs G L (univ \ L) := by
  have hsum := (bipartiteSubgraph G L).sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v : V, (bipartiteSubgraph G L).degree v =
      ∑ u ∈ L, (bipartiteSubgraph G L).degree u +
      ∑ u ∈ univ \ L, (bipartiteSubgraph G L).degree u := by
    rw [← sum_union disjoint_sdiff_self_right]
    congr 1
    ext v
    simp
  have hL : ∑ u ∈ L, (bipartiteSubgraph G L).degree u = cutPairs G L (univ \ L) := by
    unfold cutPairs
    refine sum_congr rfl fun u hu => ?_
    rw [← card_neighborFinset_eq_degree, neighborFinset_bipartiteSubgraph_of_mem G L hu]
  have hR : ∑ u ∈ univ \ L, (bipartiteSubgraph G L).degree u = cutPairs G (univ \ L) L := by
    unfold cutPairs
    refine sum_congr rfl fun u hu => ?_
    have hunot : u ∉ L := (mem_sdiff.mp hu).2
    rw [← card_neighborFinset_eq_degree, neighborFinset_bipartiteSubgraph_of_not_mem G L hunot]
  rw [cutPairs_comm G (univ \ L) L] at hR
  omega

/-- Number of monochromatic edges of `G` under the vertex cut `(L, V \ L)`. -/
def monoEdges (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) : ℕ :=
  (G.edgeFinset \ (bipartiteSubgraph G L).edgeFinset).card

lemma monoEdges_add_cutPairs (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) :
    monoEdges G L + cutPairs G L (univ \ L) = G.edgeFinset.card := by
  unfold monoEdges
  rw [← card_edgeFinset_bipartiteSubgraph G L]
  apply card_sdiff_add_card_eq_card
  exact edgeFinset_mono (bipartiteSubgraph_le G L)

/-- Fundamental cut identity: for any `L : Finset V`,
`monoEdges G L + ∑ u ∈ L, G.degree u = G.edgeFinset.card + cutPairs G L L`. -/
theorem monoEdges_add_sum_degree (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) :
    monoEdges G L + ∑ u ∈ L, G.degree u = G.edgeFinset.card + cutPairs G L L := by
  have h1 := monoEdges_add_cutPairs G L
  have h2 : ∑ u ∈ L, G.degree u = cutPairs G L L + cutPairs G L (univ \ L) := by
    unfold cutPairs
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    exact (neighborFinset_inter_union_compl G L u).symm
  omega

lemma two_mul_monoEdges_eq (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) :
    2 * monoEdges G L = cutPairs G L L + cutPairs G (univ \ L) (univ \ L) := by
  have h1 := monoEdges_add_cutPairs G L
  have h2 := G.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v : V, G.degree v = ∑ u ∈ L, G.degree u + ∑ u ∈ univ \ L, G.degree u := by
    rw [← sum_union disjoint_sdiff_self_right]
    congr 1; ext v; simp
  have hL : ∑ u ∈ L, G.degree u = cutPairs G L L + cutPairs G L (univ \ L) := by
    unfold cutPairs; rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ => (neighborFinset_inter_union_compl G L u).symm
  have hR : ∑ u ∈ univ \ L, G.degree u = cutPairs G (univ \ L) L + cutPairs G (univ \ L) (univ \ L) := by
    unfold cutPairs; rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ => (neighborFinset_inter_union_compl G L u).symm
  rw [cutPairs_comm G (univ \ L) L] at hR
  omega

/-- A `Finset V` is independent in `G` iff `cutPairs G A A = 0`. -/
def IsIndepFinset (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v

lemma cutPairs_self_eq_zero_of_isIndepFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    {A : Finset V} (hA : IsIndepFinset G A) :
    cutPairs G A A = 0 := by
  rw [cutPairs_eq_sum_filter]
  apply sum_eq_zero
  intro u hu
  apply sum_eq_zero
  intro v hv
  simp [hA u hu v hv]

lemma isIndepFinset_neighborFinset_of_cliqueFree_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    IsIndepFinset G (G.neighborFinset v) := by
  intro x hx y hy hxy
  rw [mem_neighborFinset] at hx hy
  have hvx : v ≠ x := G.ne_of_adj hx
  have hvy : v ≠ y := G.ne_of_adj hy
  have hxy' : x ≠ y := G.ne_of_adj hxy
  apply hcf {v, x, y}
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hx
    · exact hy
    · exact G.symm.symm _ _ hx
    · exact (hab rfl).elim
    · exact hxy
    · exact G.symm.symm _ _ hy
    · exact G.symm.symm _ _ hxy
    · exact (hab rfl).elim
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hxy']
    · simp [hvx, hvy]

omit [Fintype V] [DecidableEq V] in
lemma isIndepFinset_subset (G : SimpleGraph V) {A B : Finset V}
    (hA : IsIndepFinset G A) (hBA : B ⊆ A) :
    IsIndepFinset G B :=
  fun u hu v hv => hA u (hBA hu) v (hBA hv)

/-- **Two-Independent-Set Cut Lemma**: For any two disjoint independent sets `A, B ⊆ V(G)`,
the cut `L = A ∪ B` satisfies
`monoEdges G (A ∪ B) + ∑ y ∈ A, G.degree y + ∑ x ∈ B, G.degree x = G.edgeFinset.card + 2 * cutPairs G A B`. -/
theorem monoEdges_union_indep (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : IsIndepFinset G A) (hB : IsIndepFinset G B) :
    monoEdges G (A ∪ B) + (∑ y ∈ A, G.degree y) + (∑ x ∈ B, G.degree x) =
      G.edgeFinset.card + 2 * cutPairs G A B := by
  have h1 := monoEdges_add_sum_degree G (A ∪ B)
  rw [sum_union hdisj] at h1
  have h2 : cutPairs G (A ∪ B) (A ∪ B) = 2 * cutPairs G A B := by
    rw [cutPairs_union_left G (A ∪ B) hdisj,
        cutPairs_union_right G A hdisj,
        cutPairs_union_right G B hdisj,
        cutPairs_self_eq_zero_of_isIndepFinset G hA,
        cutPairs_self_eq_zero_of_isIndepFinset G hB,
        cutPairs_comm G B A]
    omega
  omega

/-- Auxiliary greedy extension lemma: given disjoint `L₀, R₀` and a remaining set `S` disjoint
from `L₀ ∪ R₀`, we can partition `S` to extend `(L₀, R₀)` to `(L, R)` with `L ∪ R = L₀ ∪ R₀ ∪ S`
such that `cutPairs G L L + cutPairs G R R - (cutPairs G L₀ L₀ + cutPairs G R₀ R₀) ≤ 2 * (cutPairs G L R - cutPairs G L₀ R₀)`. -/
lemma exists_greedy_extension (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (S L₀ R₀ : Finset V), Disjoint L₀ R₀ → Disjoint S (L₀ ∪ R₀) →
      ∃ L R : Finset V, Disjoint L R ∧ L ∪ R = L₀ ∪ R₀ ∪ S ∧
        cutPairs G L L + cutPairs G R R + 2 * cutPairs G L₀ R₀ ≤
          cutPairs G L₀ L₀ + cutPairs G R₀ R₀ + 2 * cutPairs G L R := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro L₀ R₀ hdisj _
    refine ⟨L₀, R₀, hdisj, by simp, le_rfl⟩
  | @insert w S hw ih =>
    intro L₀ R₀ hdisj hSdisj
    have hwLR : w ∉ L₀ ∪ R₀ := fun h =>
      Finset.disjoint_left.mp hSdisj (mem_insert_self w S) h
    have hwL₀ : w ∉ L₀ := fun h => hwLR (mem_union_left R₀ h)
    have hwR₀ : w ∉ R₀ := fun h => hwLR (mem_union_right L₀ h)
    have hSdisj' : Disjoint S (L₀ ∪ R₀) :=
       Disjoint.mono_left (subset_insert w S) hSdisj
    by_cases hle : (G.neighborFinset w ∩ L₀).card ≤ (G.neighborFinset w ∩ R₀).card
    · -- Place w in L₀
      have hdisj' : Disjoint (insert w L₀) R₀ :=
        disjoint_insert_left.mpr ⟨hwR₀, hdisj⟩
      have hSdisj'' : Disjoint S (insert w L₀ ∪ R₀) := by
        rw [insert_union]
        exact disjoint_insert_right.mpr ⟨hw, hSdisj'⟩
      rcases ih (insert w L₀) R₀ hdisj' hSdisj'' with ⟨L, R, hLR, hunion, hineq⟩
      refine ⟨L, R, hLR, ?_, ?_⟩
      · rw [hunion]; ext x; simp [or_comm, or_left_comm]
      · have hLL := cutPairs_self_insert G L₀ hwL₀
        have hLR₀ := cutPairs_insert_left G L₀ R₀ hwL₀
        omega
    · -- Place w in R₀
      have hdisj' : Disjoint L₀ (insert w R₀) :=
        disjoint_insert_right.mpr ⟨hwL₀, hdisj⟩
      have hSdisj'' : Disjoint S (L₀ ∪ insert w R₀) := by
        rw [union_insert]
        exact disjoint_insert_right.mpr ⟨hw, hSdisj'⟩
      rcases ih L₀ (insert w R₀) hdisj' hSdisj'' with ⟨L, R, hLR, hunion, hineq⟩
      refine ⟨L, R, hLR, ?_, ?_⟩
      · rw [hunion]; ext x; simp [or_comm, or_left_comm]
      · have hRR := cutPairs_self_insert G R₀ hwR₀
        have hLR₀ := cutPairs_insert_right G L₀ R₀ hwR₀
        omega

/-- **Greedy Extension Lemma**: For any two disjoint independent sets `A, B ⊆ V(G)`,
there exists a cut `L : Finset V` such that
`2 * monoEdges G L + cutPairs G A B ≤ G.edgeFinset.card`. -/
theorem exists_cut_le_of_disjoint_indep (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : IsIndepFinset G A) (hB : IsIndepFinset G B) :
    ∃ L : Finset V, 2 * monoEdges G L + cutPairs G A B ≤ G.edgeFinset.card := by
  have hSdisj : Disjoint (univ \ (A ∪ B)) (A ∪ B) := sdiff_disjoint
  rcases exists_greedy_extension G (univ \ (A ∪ B)) A B hdisj hSdisj with
    ⟨L, R, hLR, hunion, hineq⟩
  have huniv : L ∪ R = univ := by
    rw [hunion, union_sdiff_of_subset (subset_univ (A ∪ B))]
  have hR_eq : R = univ \ L := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and]
    constructor
    · intro hxR hxL
      exact Finset.disjoint_left.mp hLR hxL hxR
    · intro hxL
      have hx : x ∈ L ∪ R := by rw [huniv]; exact mem_univ x
      rcases mem_union.mp hx with h | h
      · exact (hxL h).elim
      · exact h
  subst hR_eq
  rw [cutPairs_self_eq_zero_of_isIndepFinset G hA,
      cutPairs_self_eq_zero_of_isIndepFinset G hB] at hineq
  have hmono := two_mul_monoEdges_eq G L
  have hsum := monoEdges_add_cutPairs G L
  refine ⟨L, ?_⟩
  omega

/-- Combined `(1, 4)` bound: for any two disjoint independent sets `A, B ⊆ V(G)`,
there exists a cut `L : Finset V` such that
`5 * monoEdges G L + (∑ y ∈ A, G.degree y) + (∑ x ∈ B, G.degree x) ≤ 3 * G.edgeFinset.card`. -/
theorem exists_cut_five_mul_le_of_disjoint_indep (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA : IsIndepFinset G A) (hB : IsIndepFinset G B) :
    ∃ L : Finset V,
      5 * monoEdges G L + (∑ y ∈ A, G.degree y) + (∑ x ∈ B, G.degree x) ≤
        3 * G.edgeFinset.card := by
  have h1 := monoEdges_union_indep G hdisj hA hB
  rcases exists_cut_le_of_disjoint_indep G hdisj hA hB with ⟨L', h2⟩
  by_cases hle : monoEdges G (A ∪ B) ≤ monoEdges G L'
  · refine ⟨A ∪ B, ?_⟩
    omega
  · refine ⟨L', ?_⟩
    omega

/-- **First Refined Cut Identity (`L₁`) in `ℕ`**:
Given disjoint independent sets `A₀, B₀`, let
`B₁ = B₀.filter (fun x => 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x)`.
Then in `ℕ` (where `-` is truncated subtraction `max(0, ·)`):
`monoEdges G (A₀ ∪ B₁) + (∑ y ∈ A₀, G.degree y) + (∑ x ∈ B₀, (G.degree x - 2 * (G.neighborFinset x ∩ A₀).card)) = G.edgeFinset.card`. -/
theorem monoEdges_refined_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {A₀ B₀ : Finset V} (hdisj : Disjoint A₀ B₀)
    (hA₀ : IsIndepFinset G A₀) (hB₀ : IsIndepFinset G B₀) :
    let B₁ := B₀.filter (fun x => 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x)
    monoEdges G (A₀ ∪ B₁) + (∑ y ∈ A₀, G.degree y) +
      (∑ x ∈ B₀, (G.degree x - 2 * (G.neighborFinset x ∩ A₀).card)) = G.edgeFinset.card := by
  intro B₁
  have hB₁_sub : B₁ ⊆ B₀ := filter_subset _ B₀
  have hdisj₁ : Disjoint A₀ B₁ := Disjoint.mono_right hB₁_sub hdisj
  have hB₁ : IsIndepFinset G B₁ := isIndepFinset_subset G hB₀ hB₁_sub
  have h1 := monoEdges_union_indep G hdisj₁ hA₀ hB₁
  rw [cutPairs_comm G A₀ B₁] at h1
  have hB_sum : ∑ x ∈ B₀, (G.degree x - 2 * (G.neighborFinset x ∩ A₀).card) +
      2 * cutPairs G B₁ A₀ = ∑ x ∈ B₁, G.degree x := by
    unfold cutPairs
    rw [← sum_filter_add_sum_filter_not B₀ (fun x => 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x)]
    have hnot : ∑ x ∈ B₀.filter (fun x => ¬ 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x),
        (G.degree x - 2 * (G.neighborFinset x ∩ A₀).card) = 0 := by
      apply sum_eq_zero
      intro x hx
      have hlt : ¬ 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x := (mem_filter.mp hx).2
      omega
    rw [hnot, add_zero, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hle : 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x := (mem_filter.mp hx).2
    omega
  omega

/-- **Second Refined Cut Identity (`L₂`) in `ℕ`**:
Given disjoint independent sets `A₀, B₀`, let
`B₁ = B₀.filter (fun x => 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x)` and
`A₁ = A₀.filter (fun y => 2 * (G.neighborFinset y ∩ B₁).card ≤ G.degree y)`.
Then in `ℕ` (where `-` is truncated subtraction `max(0, ·)`):
`monoEdges G (A₁ ∪ B₁) + (∑ y ∈ A₀, G.degree y) + (∑ x ∈ B₀, (G.degree x - 2 * (G.neighborFinset x ∩ A₀).card)) + (∑ y ∈ A₀, (2 * (G.neighborFinset y ∩ B₁).card - G.degree y)) = G.edgeFinset.card`. -/
theorem monoEdges_refined_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {A₀ B₀ : Finset V} (hdisj : Disjoint A₀ B₀)
    (hA₀ : IsIndepFinset G A₀) (hB₀ : IsIndepFinset G B₀) :
    let B₁ := B₀.filter (fun x => 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x)
    let A₁ := A₀.filter (fun y => 2 * (G.neighborFinset y ∩ B₁).card ≤ G.degree y)
    monoEdges G (A₁ ∪ B₁) + (∑ y ∈ A₀, G.degree y) +
      (∑ x ∈ B₀, (G.degree x - 2 * (G.neighborFinset x ∩ A₀).card)) +
      (∑ y ∈ A₀, (2 * (G.neighborFinset y ∩ B₁).card - G.degree y)) = G.edgeFinset.card := by
  intro B₁ A₁
  have hB₁_sub : B₁ ⊆ B₀ := filter_subset _ B₀
  have hA₁_sub : A₁ ⊆ A₀ := filter_subset _ A₀
  have hdisj₁ : Disjoint A₀ B₁ := Disjoint.mono_right hB₁_sub hdisj
  have hdisj₂ : Disjoint A₁ B₁ := Disjoint.mono_left hA₁_sub hdisj₁
  have hB₁ : IsIndepFinset G B₁ := isIndepFinset_subset G hB₀ hB₁_sub
  have hA₁ : IsIndepFinset G A₁ := isIndepFinset_subset G hA₀ hA₁_sub
  have h1 := monoEdges_union_indep G hdisj₂ hA₁ hB₁
  have hB_sum : ∑ x ∈ B₀, (G.degree x - 2 * (G.neighborFinset x ∩ A₀).card) +
      2 * cutPairs G A₀ B₁ = ∑ x ∈ B₁, G.degree x := by
    rw [cutPairs_comm G A₀ B₁]
    unfold cutPairs
    rw [← sum_filter_add_sum_filter_not B₀ (fun x => 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x)]
    have hnot : ∑ x ∈ B₀.filter (fun x => ¬ 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x),
        (G.degree x - 2 * (G.neighborFinset x ∩ A₀).card) = 0 := by
      apply sum_eq_zero
      intro x hx
      have hlt : ¬ 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x := (mem_filter.mp hx).2
      omega
    rw [hnot, add_zero, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hle : 2 * (G.neighborFinset x ∩ A₀).card ≤ G.degree x := (mem_filter.mp hx).2
    omega
  have hA_sum : (∑ y ∈ A₀, G.degree y) +
      (∑ y ∈ A₀, (2 * (G.neighborFinset y ∩ B₁).card - G.degree y)) +
      2 * cutPairs G A₁ B₁ =
      (∑ y ∈ A₁, G.degree y) + 2 * cutPairs G A₀ B₁ := by
    unfold cutPairs
    rw [← sum_add_distrib,
        ← sum_filter_add_sum_filter_not A₀ (fun y => 2 * (G.neighborFinset y ∩ B₁).card ≤ G.degree y),
        ← sum_filter_add_sum_filter_not A₀ (fun y => 2 * (G.neighborFinset y ∩ B₁).card ≤ G.degree y)
          (fun y => (G.neighborFinset y ∩ B₁).card)]
    have hA₁_eq : ∑ y ∈ A₁, (G.degree y + (2 * (G.neighborFinset y ∩ B₁).card - G.degree y)) =
        ∑ y ∈ A₁, G.degree y := by
      refine sum_congr rfl fun y hy => ?_
      have hle : 2 * (G.neighborFinset y ∩ B₁).card ≤ G.degree y := (mem_filter.mp hy).2
      omega
    have hA₁_not : ∑ y ∈ A₀.filter (fun y => ¬ 2 * (G.neighborFinset y ∩ B₁).card ≤ G.degree y),
        (G.degree y + (2 * (G.neighborFinset y ∩ B₁).card - G.degree y)) =
        2 * ∑ y ∈ A₀.filter (fun y => ¬ 2 * (G.neighborFinset y ∩ B₁).card ≤ G.degree y),
          (G.neighborFinset y ∩ B₁).card := by
      rw [mul_sum]
      refine sum_congr rfl fun y hy => ?_
      have hlt : ¬ 2 * (G.neighborFinset y ∩ B₁).card ≤ G.degree y := (mem_filter.mp hy).2
      omega
    change (∑ x ∈ A₁, (G.degree x + (2 * (G.neighborFinset x ∩ B₁).card - G.degree x)) +
      ∑ x ∈ A₀.filter (fun y => ¬ 2 * (G.neighborFinset y ∩ B₁).card ≤ G.degree y),
        (G.degree x + (2 * (G.neighborFinset x ∩ B₁).card - G.degree x))) +
      2 * ∑ u ∈ A₁, (G.neighborFinset u ∩ B₁).card =
      (∑ y ∈ A₁, G.degree y) +
      2 * (∑ x ∈ A₁, (G.neighborFinset x ∩ B₁).card +
        ∑ x ∈ A₀.filter (fun y => ¬ 2 * (G.neighborFinset y ∩ B₁).card ≤ G.degree y),
          (G.neighborFinset x ∩ B₁).card)
    rw [hA₁_eq, hA₁_not]
    omega
  omega

/-- **1-Vertex Neighborhood Cut Identity**:
In a triangle-free graph `G`, for every vertex `v : V`,
`monoEdges G (G.neighborFinset v) + ∑ u ∈ G.neighborFinset v, G.degree u = G.edgeFinset.card`. -/
theorem monoEdges_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (v : V) :
    monoEdges G (G.neighborFinset v) + ∑ u ∈ G.neighborFinset v, G.degree u =
      G.edgeFinset.card := by
  have h1 := monoEdges_add_sum_degree G (G.neighborFinset v)
  have hindep := isIndepFinset_neighborFinset_of_cliqueFree_three G hcf v
  rw [cutPairs_self_eq_zero_of_isIndepFinset G hindep, add_zero] at h1
  exact h1

open scoped Classical in
/-- Equivalence between finding a bipartite subgraph deleting at most `K` edges and
finding a vertex cut `L : Finset V` with `monoEdges G L ≤ K`. -/
theorem exists_bipartite_le_iff_exists_cut (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) :
    (∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ K) ↔
      ∃ L : Finset V, monoEdges G L ≤ K := by
  constructor
  · rintro ⟨H, hle, ⟨c⟩, hcard⟩
    let L := univ.filter (fun v : V => c v = 0)
    refine ⟨L, le_trans ?_ hcard⟩
    unfold monoEdges
    convert card_le_card (sdiff_subset_sdiff (Subset.rfl) ?_)
    intro e he
    rw [mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at he ⊢
      refine ⟨hle he, ?_⟩
      have hne : c u ≠ c v := c.valid he
      simp only [L, mem_filter, mem_univ, true_and]
      constructor
      · intro hu hv
        exact hne (hu.trans hv.symm)
      · intro hnot
        have hu : c u = 0 ∨ c u = 1 := by omega
        have hv : c v = 0 ∨ c v = 1 := by omega
        omega
  · rintro ⟨L, hL⟩
    refine ⟨bipartiteSubgraph G L, bipartiteSubgraph_le G L,
      bipartiteSubgraph_isBipartite G L, ?_⟩
    unfold monoEdges at hL
    convert hL

/-- **Subset Bipartition Extension Lemma**:
Given a partition of `S` into `S₀` and `T` (`Disjoint S₀ T`), a bipartition `(L₀, R₀)` of `S₀`,
and a bipartition `(A, B)` of `T`, one of the two combined cuts `(L₀ ∪ A, R₀ ∪ B)` or `(L₀ ∪ B, R₀ ∪ A)`
satisfies:
`cutPairs G L L + cutPairs G R R + 2 * cutPairs G A B ≤ (cutPairs G L₀ L₀ + cutPairs G R₀ R₀) + cutPairs G T (S₀ ∪ T)`. -/
theorem exists_bipartition_subset_extension (G : SimpleGraph V) [DecidableRel G.Adj]
    {S₀ T L₀ R₀ A B : Finset V}
    (hST : Disjoint S₀ T)
    (hLR₀ : Disjoint L₀ R₀) (hS₀ : L₀ ∪ R₀ = S₀)
    (hAB : Disjoint A B) (hT : A ∪ B = T) :
    ∃ L R : Finset V, Disjoint L R ∧ L ∪ R = S₀ ∪ T ∧
      cutPairs G L L + cutPairs G R R + 2 * cutPairs G A B ≤
        (cutPairs G L₀ L₀ + cutPairs G R₀ R₀) + cutPairs G T (S₀ ∪ T) := by
  have hL₀_sub : L₀ ⊆ S₀ := by rw [← hS₀]; exact subset_union_left
  have hR₀_sub : R₀ ⊆ S₀ := by rw [← hS₀]; exact subset_union_right
  have hA_sub : A ⊆ T := by rw [← hT]; exact subset_union_left
  have hB_sub : B ⊆ T := by rw [← hT]; exact subset_union_right
  have hL₀A : Disjoint L₀ A := Disjoint.mono hL₀_sub hA_sub hST
  have hL₀B : Disjoint L₀ B := Disjoint.mono hL₀_sub hB_sub hST
  have hR₀A : Disjoint R₀ A := Disjoint.mono hR₀_sub hA_sub hST
  have hR₀B : Disjoint R₀ B := Disjoint.mono hR₀_sub hB_sub hST
  have h1 : cutPairs G (L₀ ∪ A) (L₀ ∪ A) =
      cutPairs G L₀ L₀ + cutPairs G A A + 2 * cutPairs G A L₀ := by
    rw [cutPairs_union_left G _ hL₀A, cutPairs_union_right G L₀ hL₀A,
        cutPairs_union_right G A hL₀A, cutPairs_comm G L₀ A]
    omega
  have h2 : cutPairs G (R₀ ∪ B) (R₀ ∪ B) =
      cutPairs G R₀ R₀ + cutPairs G B B + 2 * cutPairs G B R₀ := by
    rw [cutPairs_union_left G _ hR₀B, cutPairs_union_right G R₀ hR₀B,
        cutPairs_union_right G B hR₀B, cutPairs_comm G R₀ B]
    omega
  have h3 : cutPairs G (L₀ ∪ B) (L₀ ∪ B) =
      cutPairs G L₀ L₀ + cutPairs G B B + 2 * cutPairs G B L₀ := by
    rw [cutPairs_union_left G _ hL₀B, cutPairs_union_right G L₀ hL₀B,
        cutPairs_union_right G B hL₀B, cutPairs_comm G L₀ B]
    omega
  have h4 : cutPairs G (R₀ ∪ A) (R₀ ∪ A) =
      cutPairs G R₀ R₀ + cutPairs G A A + 2 * cutPairs G A R₀ := by
    rw [cutPairs_union_left G _ hR₀A, cutPairs_union_right G R₀ hR₀A,
        cutPairs_union_right G A hR₀A, cutPairs_comm G R₀ A]
    omega
  have hTS : cutPairs G T (S₀ ∪ T) =
      cutPairs G A L₀ + cutPairs G A R₀ + cutPairs G B L₀ + cutPairs G B R₀ +
      cutPairs G A A + cutPairs G B B + 2 * cutPairs G A B := by
    rw [cutPairs_union_right G T hST, ← hT,
        cutPairs_union_left G S₀ hAB, ← hS₀,
        cutPairs_union_right G A hLR₀, cutPairs_union_right G B hLR₀,
        cutPairs_union_left G (A ∪ B) hAB,
        cutPairs_union_right G A hAB, cutPairs_union_right G B hAB,
        cutPairs_comm G B A]
    omega
  by_cases hle : cutPairs G A L₀ + cutPairs G B R₀ ≤ cutPairs G B L₀ + cutPairs G A R₀
  · refine ⟨L₀ ∪ A, R₀ ∪ B, ?_, ?_, ?_⟩
    · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨hLR₀, hL₀B⟩, ⟨hR₀A.symm, hAB⟩⟩
    · rw [← hS₀, ← hT]; ext x; simp only [mem_union]; tauto
    · omega
  · refine ⟨L₀ ∪ B, R₀ ∪ A, ?_, ?_, ?_⟩
    · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨hLR₀, hL₀A⟩, ⟨hR₀B.symm, hAB.symm⟩⟩
    · rw [← hS₀, ← hT]; ext x; simp only [mem_union]; tauto
    · omega

/-- **Universal Independent-Set Swap Identity (`monoEdges_swap_indep`)**:
For any cut `L : Finset V` and any independent sets `A ⊆ L` and `B ⊆ univ \ L`,
swapping `A` and `B` across the cut `(L, univ \ L)` satisfies the exact identity:
`monoEdges G ((L \ A) ∪ B) + cutPairs G A L + cutPairs G B (univ \ L) + 2 * cutPairs G A B =
  monoEdges G L + cutPairs G A (univ \ L) + cutPairs G B L`. -/
theorem monoEdges_swap_indep (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset V) {A B : Finset V} (hAL : A ⊆ L) (hBR : B ⊆ univ \ L)
    (hA : IsIndepFinset G A) (hB : IsIndepFinset G B) :
    monoEdges G ((L \ A) ∪ B) + cutPairs G A L + cutPairs G B (univ \ L) + 2 * cutPairs G A B =
      monoEdges G L + cutPairs G A (univ \ L) + cutPairs G B L := by
  let L₀ := L \ A
  let R₀ := (univ \ L) \ B
  have hL₀A : Disjoint L₀ A := sdiff_disjoint
  have hR₀B : Disjoint R₀ B := sdiff_disjoint
  have hLR : Disjoint L (univ \ L) := disjoint_sdiff_self_right
  have hAB : Disjoint A B := Disjoint.mono hAL hBR hLR
  have hL₀B : Disjoint L₀ B := Disjoint.mono sdiff_subset hBR hLR
  have hR₀A : Disjoint R₀ A := Disjoint.mono sdiff_subset hAL hLR.symm
  have hL_eq : L₀ ∪ A = L := sdiff_union_of_subset hAL
  have hR_eq : R₀ ∪ B = univ \ L := sdiff_union_of_subset hBR
  have h_compl_swap : univ \ ((L \ A) ∪ B) = R₀ ∪ A := by
    ext x
    have hxL : x ∈ A → x ∈ L := fun h => hAL h
    have hxB : x ∈ B → x ∉ L := fun h => (mem_sdiff.mp (hBR h)).2
    simp only [R₀, mem_sdiff, mem_univ, true_and, mem_union]
    tauto
  have h_mono1 := two_mul_monoEdges_eq G L
  have h_mono2 := two_mul_monoEdges_eq G ((L \ A) ∪ B)
  rw [h_compl_swap] at h_mono2
  have h1 : cutPairs G L L = cutPairs G L₀ L₀ + 2 * cutPairs G A L₀ := by
    rw [← hL_eq, cutPairs_union_left G _ hL₀A, cutPairs_union_right G L₀ hL₀A,
        cutPairs_union_right G A hL₀A, cutPairs_self_eq_zero_of_isIndepFinset G hA,
        cutPairs_comm G L₀ A]
    omega
  have h2 : cutPairs G (univ \ L) (univ \ L) = cutPairs G R₀ R₀ + 2 * cutPairs G B R₀ := by
    rw [← hR_eq, cutPairs_union_left G _ hR₀B, cutPairs_union_right G R₀ hR₀B,
        cutPairs_union_right G B hR₀B, cutPairs_self_eq_zero_of_isIndepFinset G hB,
        cutPairs_comm G R₀ B]
    omega
  have h3 : cutPairs G (L₀ ∪ B) (L₀ ∪ B) = cutPairs G L₀ L₀ + 2 * cutPairs G B L₀ := by
    rw [cutPairs_union_left G _ hL₀B, cutPairs_union_right G L₀ hL₀B,
        cutPairs_union_right G B hL₀B, cutPairs_self_eq_zero_of_isIndepFinset G hB,
        cutPairs_comm G L₀ B]
    omega
  have h4 : cutPairs G (R₀ ∪ A) (R₀ ∪ A) = cutPairs G R₀ R₀ + 2 * cutPairs G A R₀ := by
    rw [cutPairs_union_left G _ hR₀A, cutPairs_union_right G R₀ hR₀A,
        cutPairs_union_right G A hR₀A, cutPairs_self_eq_zero_of_isIndepFinset G hA,
        cutPairs_comm G R₀ A]
    omega
  have hAL_cut : cutPairs G A L = cutPairs G A L₀ := by
    rw [← hL_eq, cutPairs_union_right G A hL₀A, cutPairs_self_eq_zero_of_isIndepFinset G hA, add_zero]
  have hBR_cut : cutPairs G B (univ \ L) = cutPairs G B R₀ := by
    rw [← hR_eq, cutPairs_union_right G B hR₀B, cutPairs_self_eq_zero_of_isIndepFinset G hB, add_zero]
  have hAR_cut : cutPairs G A (univ \ L) = cutPairs G A R₀ + cutPairs G A B := by
    rw [← hR_eq, cutPairs_union_right G A hR₀B]
  have hBL_cut : cutPairs G B L = cutPairs G B L₀ + cutPairs G A B := by
    rw [← hL_eq, cutPairs_union_right G B hL₀A, cutPairs_comm G B A]
  change 2 * monoEdges G ((L \ A) ∪ B) =
    cutPairs G (L₀ ∪ B) (L₀ ∪ B) + cutPairs G (R₀ ∪ A) (R₀ ∪ A) at h_mono2
  omega

lemma cutPairs_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (S₀ : Finset V) (A' B' : Finset S₀) :
    let e : S₀ ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    cutPairs (G.induce (S₀ : Set V)) A' B' = cutPairs G (A'.map e) (B'.map e) := by
  intro e
  rw [cutPairs_eq_sum_filter, cutPairs_eq_sum_filter, sum_map]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_map]
  rfl

omit [Fintype V] [DecidableEq V] in
lemma cliqueFree_induce (G : SimpleGraph V) {k : ℕ} (hcf : G.CliqueFree k) (S₀ : Finset V) :
    (G.induce (S₀ : Set V)).CliqueFree k := by
  intro t ⟨hclique, hcard⟩
  let e : S₀ ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  apply hcf (t.map e)
  refine ⟨?_, by rw [card_map, hcard]⟩
  intro x hx y hy hxy
  rcases mem_map.mp (mem_coe.mp hx) with ⟨x', hx', rfl⟩
  rcases mem_map.mp (mem_coe.mp hy) with ⟨y', hy', rfl⟩
  exact hclique (mem_coe.mpr hx') (mem_coe.mpr hy') (fun h => hxy (congrArg e h))

/-- **Subgraph Extension Reduction**:
Given a subset `T : Finset V` partitioned into `A ∪ B = T` (`Disjoint A B`), and a cut `L'` of
the induced subgraph `G.induce (univ \ T)`, there exists a global cut `L : Finset V` of `G` such that:
`2 * monoEdges G L + 2 * cutPairs G A B ≤ 2 * monoEdges (G.induce (univ \ T)) L' + ∑ v ∈ T, G.degree v`. -/
theorem exists_cut_extension_of_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    {T A B : Finset V} (hAB : Disjoint A B) (hT : A ∪ B = T)
    (L' : Finset ( ↑(univ \ T : Finset V) )) :
    ∃ L : Finset V,
      2 * monoEdges G L + 2 * cutPairs G A B ≤
        2 * monoEdges (G.induce (↑(univ \ T) : Set V)) L' + ∑ v ∈ T, G.degree v := by
  let S₀ : Finset V := univ \ T
  let e : S₀ ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let L₀ : Finset V := L'.map e
  let R₀ : Finset V := (univ \ L').map e
  have hST : Disjoint S₀ T := sdiff_disjoint
  have hLR₀ : Disjoint L₀ R₀ := by
    rw [disjoint_map]
    exact disjoint_sdiff_self_right
  have hS₀ : L₀ ∪ R₀ = S₀ := by
    ext x
    simp only [L₀, R₀, mem_union, mem_map, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro (⟨⟨y, hy⟩, _, rfl⟩ | ⟨⟨y, hy⟩, _, rfl⟩) <;> exact hy
    · intro hx
      by_cases h : (⟨x, hx⟩ : S₀) ∈ L'
      · left; exact ⟨⟨x, hx⟩, h, rfl⟩
      · right; exact ⟨⟨x, hx⟩, h, rfl⟩
  have hmono₀ := two_mul_monoEdges_eq (G.induce (S₀ : Set V)) L'
  rw [cutPairs_induce G S₀ L' L', cutPairs_induce G S₀ (univ \ L') (univ \ L')] at hmono₀
  change 2 * monoEdges (G.induce (↑(univ \ T) : Set V)) L' =
    cutPairs G L₀ L₀ + cutPairs G R₀ R₀ at hmono₀
  rcases exists_bipartition_subset_extension G hST hLR₀ hS₀ hAB hT with
    ⟨L, R, hLR, hunion, hineq⟩
  have huniv : S₀ ∪ T = univ := sdiff_union_of_subset (subset_univ T)
  rw [huniv] at hunion hineq
  have hR_eq : R = univ \ L := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and]
    constructor
    · intro hxR hxL; exact Finset.disjoint_left.mp hLR hxL hxR
    · intro hxL
      have hx : x ∈ L ∪ R := by rw [hunion]; exact mem_univ x
      rcases mem_union.mp hx with h | h
      · exact (hxL h).elim
      · exact h
  subst hR_eq
  have hmono := two_mul_monoEdges_eq G L
  have hT_deg : cutPairs G T univ = ∑ v ∈ T, G.degree v := by
    unfold cutPairs
    refine sum_congr rfl fun v _ => ?_
    rw [inter_univ, card_neighborFinset_eq_degree]
  rw [← hmono, ← hmono₀, hT_deg] at hineq
  exact ⟨L, hineq⟩

end Erdos23
