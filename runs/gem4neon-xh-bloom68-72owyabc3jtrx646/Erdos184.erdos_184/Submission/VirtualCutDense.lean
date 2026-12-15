import Submission.Basic
import Submission.Potential
import Submission.WeightedPosa
import Submission.CutDense
import Submission.CutLifting
import Submission.TopDownCut
import Submission.ClusterDecomp
import Submission.LargeParams

/-!
# Virtual Cut-Density Decomposition and Proof of Erdős Problem 184

This module integrates all components of the proof of Erdős Problem 184 (Erdős–Gallai cycle
decomposition up to a multiplicative constant):
1. Graph decomposition and counting helpers (`exists_packing_of_decomp_le`,
   `bip_sum_degrees_left`, `bip_sum_degrees_right`, `filter_high_deg_card_mul_le`,
   `hasCycleEdgeDecomp_list_foldr`).
2. Reusable 2-split high-degree cleanup step (`cleanup_step_two_split`).
3. Cross-block and bipartite cut-lifting cleanup steps (`cleanup_step_cross_block`,
   `cleanup_step_bipartite`).
4. Large-`m` core subgraph decomposition (`core_subgraph_decomp`): partitions a high-minimum-degree
   core into cut-dense blocks, applies top-down virtual-cut clustering, absorbs high-degree and
   low-degree bad edges in 4 sequential cleanup steps, and decomposes each remaining virtual-cut-dense
   cluster via `decompose_one_cluster`.
5. Global potential-function induction (`erdos_184_proved`): every finite simple graph on `n`
   vertices admits a decomposition into at most `K * n` edge-disjoint cycles and single edges.
-/

open SimpleGraph Finset

namespace Erdos184

/- ## Section 1: Graph Decomposition & Counting Helpers -/

section Helpers

/-- Lift a cycle-edge decomposition of a subgraph `H_cov ≤ G` to a cycle-edge packing inside `G`
covering the exact same edge set and of size at most `K`. -/
lemma exists_packing_of_decomp_le {V : Type*} [Fintype V] {G H_cov : SimpleGraph V} {K : ℕ}
    (hle : H_cov ≤ G) (hdec : HasCycleEdgeDecomp H_cov K) :
    ∃ D : Finset G.Subgraph,
      IsCycleEdgePacking G D ∧
      (⋃ H ∈ D, H.edgeSet) = H_cov.edgeSet ∧
      D.card ≤ K := by
  classical
  rcases hdec with ⟨D₀, hvalid₀, ⟨hpd₀, hu₀⟩, hcard₀⟩
  let D : Finset G.Subgraph := D₀.image (liftLESubgraph hle)
  refine ⟨D, ⟨?_, ?_⟩, ?_, Finset.card_image_le.trans hcard₀⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨H₀, hH₀, rfl⟩
    exact liftLESubgraph_isCycleOrEdge hle (hvalid₀ H₀ hH₀)
  · intro H₁ hH₁ H₂ hH₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hH₁) with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hH₂) with ⟨B, hB, rfl⟩
    have hAB : A ≠ B := fun h => hne (by rw [h])
    change Disjoint (liftLESubgraph hle A).edgeSet (liftLESubgraph hle B).edgeSet
    rw [liftLESubgraph_edgeSet, liftLESubgraph_edgeSet]
    exact hpd₀ hA hB hAB
  · ext e
    simp only [Set.mem_iUnion, exists_prop, D]
    constructor
    · rintro ⟨H, hH, he⟩
      rcases Finset.mem_image.mp hH with ⟨A, hA, rfl⟩
      rw [← hu₀]
      exact Set.mem_biUnion hA he
    · intro he
      rw [← hu₀] at he
      rcases Set.mem_iUnion₂.mp he with ⟨A, hA, heA⟩
      exact ⟨liftLESubgraph hle A, Finset.mem_image_of_mem _ hA, heA⟩

private lemma edgeFinset_card_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ = G₂) [i₁ : Fintype G₁.edgeSet] [i₂ : Fintype G₂.edgeSet] :
    (@SimpleGraph.edgeFinset V G₁ i₁).card = (@SimpleGraph.edgeFinset V G₂ i₂).card := by
  subst h
  rw [Subsingleton.elim i₁ i₂]

/-- In a bipartite graph between disjoint sets `A` and `B`, the sum of degrees over `A`
equals the total number of edges. -/
lemma bip_sum_degrees_left {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [∀ v, Fintype (L.neighborSet v)] [Fintype L.edgeSet]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hbip : ∀ u v, L.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    ∑ v ∈ A, L.degree v = L.edgeFinset.card := by
  have hbip_eq : bipSubgraph L (A : Set V) (B : Set V) = L := by
    ext u v
    change (L.Adj u v ∧ ((u ∈ (A : Set V) ∧ v ∈ (B : Set V)) ∨
      (u ∈ (B : Set V) ∧ v ∈ (A : Set V)))) ↔ L.Adj u v
    constructor
    · exact fun h => h.1
    · intro huv
      exact ⟨huv, hbip u v huv⟩
  have hsum_cut : ∑ v ∈ A, L.degree v = cutEdges L A B := by
    rw [cutEdges_eq_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [SimpleGraph.degree]
    congr 1
    ext w
    simp only [Finset.mem_inter, mem_neighborFinset]
    constructor
    · intro hvw
      refine ⟨hvw, ?_⟩
      rcases hbip v w hvw with ⟨_, hwB⟩ | ⟨hvB, _⟩
      · exact hwB
      · exact False.elim (Finset.disjoint_left.mp hdisj hv hvB)
    · exact fun h => h.1
  calc ∑ v ∈ A, L.degree v
      = cutEdges L A B := hsum_cut
    _ = (open Classical in (bipSubgraph L (A : Set V) (B : Set V)).edgeFinset.card) :=
        cutEdges_eq_bipSubgraph_edgeFinset_card L hdisj
    _ = L.edgeFinset.card :=
        @edgeFinset_card_eq_of_eq _ _ _ _ hbip_eq (open Classical in inferInstance) _

/-- In a bipartite graph between disjoint sets `A` and `B`, the sum of degrees over `B`
equals the total number of edges. -/
lemma bip_sum_degrees_right {V : Type*} [Fintype V] [DecidableEq V]
    {L : SimpleGraph V} [∀ v, Fintype (L.neighborSet v)] [Fintype L.edgeSet]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hbip : ∀ u v, L.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    ∑ w ∈ B, L.degree w = L.edgeFinset.card :=
  bip_sum_degrees_left hdisj.symm (fun u v h => (hbip u v h).symm)

/-- Markov-style counting bound for vertices of degree strictly exceeding `Δ` inside `A`. -/
lemma filter_high_deg_card_mul_le {V : Type*} [Fintype V]
    (L : SimpleGraph V) [∀ v, Fintype (L.neighborSet v)] (A : Finset V) (Δ : ℕ) :
    (A.filter (fun v => Δ < L.degree v)).card * Δ ≤ ∑ v ∈ A, L.degree v := by
  calc (A.filter (fun v => Δ < L.degree v)).card * Δ
      = ∑ _v ∈ A.filter (fun v => Δ < L.degree v), Δ := by simp
    _ ≤ ∑ v ∈ A.filter (fun v => Δ < L.degree v), L.degree v :=
        Finset.sum_le_sum fun v hv => le_of_lt (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v ∈ A, L.degree v :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Adjacency characterization for folding a list of graphs under `⊔`. -/
private lemma foldr_sup_adj {α V : Type*} (L : List α) (g : α → SimpleGraph V) (u v : V) :
    (L.foldr (fun x acc => g x ⊔ acc) ⊥).Adj u v ↔ ∃ x ∈ L, (g x).Adj u v := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, sup_adj, List.mem_cons, exists_eq_or_imp, ih]

/-- Combine cycle-edge decompositions along a list of pairwise edge-disjoint graphs. -/
lemma hasCycleEdgeDecomp_list_foldr {α V : Type*} [Fintype V]
    (L : List α) (g : α → SimpleGraph V) (b : α → ℕ)
    (hpw : L.Pairwise (fun x y => Disjoint (g x) (g y)))
    (h : ∀ x ∈ L, HasCycleEdgeDecomp (g x) (b x)) :
    HasCycleEdgeDecomp (L.foldr (fun x acc => g x ⊔ acc) ⊥) (L.map b).sum := by
  induction L with
  | nil =>
    simpa using hasCycleEdgeDecomp_bot
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    have hdisj : Disjoint (g a) (t.foldr (fun x acc => g x ⊔ acc) ⊥) := by
      rw [disjoint_iff_forall_not_adj]
      intro u v ha ht
      rcases (foldr_sup_adj t g u v).mp ht with ⟨x, hx, hgx⟩
      exact disjoint_iff_forall_not_adj.mp (hpw.1 x hx) u v ha hgx
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact hasCycleEdgeDecomp_sup hdisj (h a (List.mem_cons_self ..))
      (ih hpw.2 (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private lemma edgeFinset_card_le_of_le {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) {i₁ : Fintype G₁.edgeSet} {i₂ : Fintype G₂.edgeSet} :
    (@SimpleGraph.edgeFinset V G₁ i₁).card ≤ (@SimpleGraph.edgeFinset V G₂ i₂).card := by
  refine Finset.card_le_card fun e he => ?_
  rw [mem_edgeFinset] at he ⊢
  exact edgeSet_mono hle he

private lemma degree_le_of_le {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (v : V)
    {i₁ : Fintype (G₁.neighborSet v)} {i₂ : Fintype (G₂.neighborSet v)} :
    (@SimpleGraph.degree V G₁ v i₁) ≤ (@SimpleGraph.degree V G₂ v i₂) := by
  simp only [SimpleGraph.degree]
  refine Finset.card_le_card fun w hw => ?_
  rw [mem_neighborFinset] at hw ⊢
  exact hle hw

private lemma list_pairwise_eq_of_not_rel {α : Type*} {R : α → α → Prop}
    (hsym : ∀ x y, R x y → R y x) {L : List α} (hpw : L.Pairwise R)
    {x y : α} (hx : x ∈ L) (hy : y ∈ L) (hnot : ¬ R x y) : x = y := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact False.elim (hnot (hpw.1 y hy'))
    · exact False.elim (hnot (hsym _ _ (hpw.1 x hx')))
    · exact ih hpw.2 hx' hy'

private lemma list_sum_card_le_of_pairwise_disjoint {α V : Type*} [DecidableEq V]
    {L : List α} {f : α → Finset V} {U : Finset V}
    (hpw : L.Pairwise (fun x y => Disjoint (f x) (f y)))
    (hsub : ∀ x ∈ L, f x ⊆ U) :
    (L.map (fun x => (f x).card)).sum ≤ U.card := by
  induction L generalizing U with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    have ha : f a ⊆ U := hsub a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, f x ⊆ U \ f a := fun x hx =>
      Finset.subset_sdiff.mpr ⟨hsub x (List.mem_cons_of_mem _ hx), (hpw.1 x hx).symm⟩
    have hih := ih hpw.2 ht
    have hcard : (U \ f a).card + (f a).card = U.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset ha]
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma sdiff_sdiff_eq_self_of_le {V : Type*} {G H : SimpleGraph V} (hle : H ≤ G) :
    G \ (G \ H) = H := by
  ext u v
  simp only [sdiff_adj]
  constructor
  · rintro ⟨hG, hnot⟩
    by_contra hH
    exact hnot ⟨hG, hH⟩
  · intro hH
    exact ⟨hle hH, fun h => h.2 hH⟩

open Classical in
/-- Wrapper around `cutDense_after_sparse_deletion` specialized to deleting a subgraph `H_del ≤ H`. -/
private lemma cutDense_after_sdiff_deletion {V : Type*} [Fintype V] [DecidableEq V]
    {H H_del : SimpleGraph V} {B : Finset V} {d γ δ_deg d_new : ℝ}
    (hH_del : H_del ≤ H)
    (hd : 0 < d) (hγ : 0 < γ)
    (hcd : IsCutDense H B d)
    (hdeg : ∀ v ∈ B, γ * (B.card : ℝ) ≤ ((H.neighborFinset v ∩ B).card : ℝ))
    (hδ0 : 0 ≤ δ_deg) (hδ : δ_deg ≤ γ / 4)
    (hd_new_pos : 0 < d_new) (hd_new_le_d : d_new ≤ d) (hd_new_le_γ : d_new ≤ γ / 2)
    (hdel_deg : ∀ v ∈ B, ((H_del.neighborFinset v ∩ B).card : ℝ) ≤ δ_deg * (B.card : ℝ))
    (hdel_edges : ((inducedSubgraph H_del (B : Set V)).edgeFinset.card : ℝ) ≤
      (d - d_new) * (γ / 4) ^ 2 * (B.card : ℝ) ^ 2) :
    IsCutDense (H \ H_del) B d_new ∧
      ∀ v ∈ B, (γ - δ_deg) * (B.card : ℝ) ≤ (((H \ H_del).neighborFinset v ∩ B).card : ℝ) := by
  have hsdiff : H \ (H \ H_del) = H_del := sdiff_sdiff_eq_self_of_le hH_del
  have hdeg' : ∀ v ∈ B, (((H \ (H \ H_del)).neighborFinset v ∩ B).card : ℝ) ≤ δ_deg * (B.card : ℝ) := by
    intro v hv
    have hcard : ((H \ (H \ H_del)).neighborFinset v ∩ B).card = (H_del.neighborFinset v ∩ B).card := by
      congr 1
      ext w
      simp only [Finset.mem_inter, mem_neighborFinset, hsdiff]
    rw [hcard]
    exact hdel_deg v hv
  have hedges' : ((inducedSubgraph (H \ (H \ H_del)) (B : Set V)).edgeFinset.card : ℝ) ≤
      (d - d_new) * (γ / 4) ^ 2 * (B.card : ℝ) ^ 2 := by
    have hind : inducedSubgraph (H \ (H \ H_del)) (B : Set V) = inducedSubgraph H_del (B : Set V) := by
      rw [hsdiff]
    have hcard : (inducedSubgraph (H \ (H \ H_del)) (B : Set V)).edgeFinset.card =
        (inducedSubgraph H_del (B : Set V)).edgeFinset.card := edgeFinset_card_eq_of_eq hind
    rw [hcard]
    exact hdel_edges
  have hres := cutDense_after_sparse_deletion (H := H) (H' := H \ H_del) sdiff_le hd hγ hcd hdeg
    hδ0 hδ hd_new_pos hd_new_le_d hd_new_le_γ (by convert hdeg') (by convert hedges')
  refine ⟨hres.1, fun v hv => ?_⟩
  convert hres.2 v hv

private lemma dZero_pos_of_ok {m : ℕ} (hp : AllLargeParamsOk m) : 0 < dZero m := by
  unfold dZero
  have := hp.hcPrime_pos
  positivity

private lemma γZero_pos_of_ok {m : ℕ} (hp : AllLargeParamsOk m) : 0 < γZero m := by
  unfold γZero
  linarith [hp.hcPrime_pos]

private lemma dZero_le_γZero_div_40 {m : ℕ} (hp : AllLargeParamsOk m) :
    dZero m ≤ γZero m / 40 := by
  unfold dZero γZero
  have hc0 : 0 < cPrime m := hp.hcPrime_pos
  have hc1 : cPrime m ≤ 1 := hp.hcPrime_le
  have hpow : (cPrime m) ^ 4 ≤ cPrime m := by
    have h1 : (cPrime m) ^ 4 = cPrime m * (cPrime m) ^ 3 := by ring
    have h2 : (cPrime m) ^ 3 ≤ 1 := by
      have : (cPrime m) ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hc0) hc1 3
      simpa using this
    nlinarith
  linarith

private lemma dZero_le_one {m : ℕ} (hp : AllLargeParamsOk m) : dZero m ≤ 1 := by
  have h1 := dZero_le_γZero_div_40 hp
  have h2 : γZero m ≤ 1 / 2 := by unfold γZero; linarith [hp.hcPrime_le]
  linarith

private lemma γZero_le_one {m : ℕ} (hp : AllLargeParamsOk m) : γZero m ≤ 1 := by
  unfold γZero
  linarith [hp.hcPrime_le]

end Helpers

/- ## Section 2: Reusable High-Degree 2-Split Cleanup Helper -/

section CleanupTwoSplit

open Classical in
/-- Reusable high-degree 2-split cleanup step: absorbs a pairwise-disjoint family `F_i` of
bipartite graphs between cut-dense blocks `B i` and small vertex sets `X_i` (`|X_i| ≤ 3 m^(197/200)`)
using sparse subgraphs inside each `B i`, decomposing `(⨆ i, F_i i) ⊔ H_used` into at most `4 * m`
cycles and edges while dropping block cut-density by `(1/8) * d₀(m)` and relative minimum degree
by `(1/16) * γ₀(m)`. -/
lemma cleanup_step_two_split {V : Type*} [Fintype V] [DecidableEq V] {k m : ℕ}
    {B : Fin k → Finset V} {H_cur : SimpleGraph V} {d γ : ℝ}
    (hp : AllLargeParamsOk m)
    (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hd_lo : (7 / 8 : ℝ) * dZero m ≤ d) (hd_hi : d ≤ dZero m)
    (hγ_lo : (15 / 16 : ℝ) * γZero m ≤ γ) (hγ_hi : γ ≤ γZero m)
    (hfail : ∀ N : ℕ, nMin m ≤ (N : ℝ) → (N : ℝ) ≤ (m : ℝ) → fail_prob_2split N d γ < 1)
    (hk_le : k ≤ kMax m)
    (hVcore_le : (Finset.univ.biUnion B).card ≤ m)
    (hB_size : ∀ i : Fin k, nMin m ≤ ((B i).card : ℝ))
    (hcd : ∀ i : Fin k, IsCutDense H_cur (B i) d)
    (hdeg : ∀ i : Fin k, ∀ v ∈ B i, γ * ((B i).card : ℝ) ≤ ((H_cur.neighborFinset v ∩ B i).card : ℝ))
    {F_i : Fin k → SimpleGraph V} {X_i : Fin k → Finset V}
    (hBX : ∀ i : Fin k, Disjoint (B i) (X_i i))
    (hF_bip : ∀ i : Fin k, ∀ u v, (F_i i).Adj u v →
      (u ∈ B i ∧ v ∈ X_i i) ∨ (u ∈ X_i i ∧ v ∈ B i))
    (hF_disj : Pairwise (fun i j => Disjoint (F_i i) (F_i j)))
    (hF_disj_H : ∀ i : Fin k, Disjoint (F_i i) (⨆ j : Fin k, inducedSubgraph H_cur (B j : Set V)))
    (hX_card : ∀ i : Fin k, ((X_i i).card : ℝ) ≤ 3 * (m : ℝ) ^ ((197 : ℝ) / 200)) :
    ∃ H_used : SimpleGraph V,
      H_used ≤ ⨆ i : Fin k, inducedSubgraph H_cur (B i : Set V) ∧
      HasCycleEdgeDecomp ((⨆ i : Fin k, F_i i) ⊔ H_used) (4 * m) ∧
      (∀ i : Fin k, IsCutDense (H_cur \ H_used) (B i) (d - (1 / 8 : ℝ) * dZero m)) ∧
      (∀ i : Fin k, ∀ v ∈ B i,
        (γ - (1 / 16 : ℝ) * γZero m) * ((B i).card : ℝ) ≤
          (((H_cur \ H_used).neighborFinset v ∩ B i).card : ℝ)) := by
  have hd0_pos : 0 < dZero m := dZero_pos_of_ok hp
  have hγ0_pos : 0 < γZero m := γZero_pos_of_ok hp
  have hd_pos : 0 < d := by linarith
  have hd_le1 : d ≤ 1 := le_trans hd_hi (dZero_le_one hp)
  have hγ_pos : 0 < γ := by linarith
  have hγ_le1 : γ ≤ 1 := le_trans hγ_hi (γZero_le_one hp)
  have hη_pos : 0 < ηStep m := by unfold ηStep; linarith
  have hη_le : ηStep m ≤ γ / 8 := by unfold ηStep; linarith
  have hnMin_pos : 0 < nMin m := by linarith [hp.hnMin_ge10]
  have hγ_div_le : 12 / γ + 3 ≤ 12 / ((15 / 16 : ℝ) * γZero m) + 3 := by
    have h1 : 12 / γ ≤ 12 / ((15 / 16 : ℝ) * γZero m) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hγ_lo
    linarith
  have hB_le_m : ∀ i : Fin k, ((B i).card : ℝ) ≤ (m : ℝ) := fun i =>
    Nat.cast_le.mpr (le_trans (Finset.card_le_card (Finset.subset_biUnion_of_mem B (Finset.mem_univ i)))
      hVcore_le)
  have hX_le_B : ∀ i : Fin k, ((X_i i).card : ℝ) ≤ ((B i).card : ℝ) := fun i =>
    le_trans (hX_card i) (le_trans hp.hX_le_nMin (hB_size i))
  have hBX_le_3B : ∀ i : Fin k, (((B i).card + 2 * (X_i i).card : ℕ) : ℝ) ≤ 3 * ((B i).card : ℝ) := by
    intro i
    push_cast
    linarith [hX_le_B i]
  have hBX_le_3m : ∀ i : Fin k, (((B i).card + 2 * (X_i i).card : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
    intro i
    linarith [hBX_le_3B i, hB_le_m i]
  -- Apply `two_split_high_degree_absorption` on each block `i : Fin k`.
  have hex_i : ∀ i : Fin k,
      ∃ H_i : SimpleGraph V,
        H_i ≤ inducedSubgraph H_cur (B i : Set V) ∧
        HasCycleEdgeDecomp (F_i i ⊔ H_i) (3 * ((B i).card + 2 * (X_i i).card)) ∧
        (H_i.edgeFinset.card : ℝ) ≤ (((B i).card + 2 * (X_i i).card : ℕ) : ℝ) * (12 / γ + 3) ∧
        ∀ v ∈ B i, (H_i.degree v : ℝ) ≤ ((X_i i).card : ℝ) + ηStep m * (5 / 8 * ((B i).card : ℝ)) + 2 := by
    intro i
    have hBi_pos : (0 : ℝ) < ((B i).card : ℝ) := lt_of_lt_of_le hnMin_pos (hB_size i)
    have hN10 : 10 ≤ (B i).card := by
      have : (10 : ℝ) ≤ ((B i).card : ℝ) := le_trans hp.hnMin_ge10 (hB_size i)
      exact_mod_cast this
    have hNd : 25 / d ≤ ((B i).card : ℝ) := by
      have hd_ge_b : dBlock m ≤ d := by unfold dBlock; linarith
      have hd_b_pos : 0 < dBlock m := by unfold dBlock; positivity
      calc 25 / d ≤ 25 / dBlock m := div_le_div_of_nonneg_left (by norm_num) hd_b_pos hd_ge_b
        _ ≤ nMin m := hp.hnMin_ge_d
        _ ≤ ((B i).card : ℝ) := hB_size i
    have hBudget1 : 2 * (((B i).card + 2 * (X_i i).card : ℕ) : ℝ) * (12 / γ + 3) /
        (ηStep m * (3 / 8 * ((B i).card : ℝ))) <
        (d / 4) * (γ / 2) / 32 * (3 / 8 * ((B i).card : ℝ)) := by
      have hLHS : 2 * (((B i).card + 2 * (X_i i).card : ℕ) : ℝ) * (12 / γ + 3) /
          (ηStep m * (3 / 8 * ((B i).card : ℝ))) ≤
          6 * (12 / ((15 / 16 : ℝ) * γZero m) + 3) / (ηStep m * (3 / 8 : ℝ)) := by
        have hnum : 2 * (((B i).card + 2 * (X_i i).card : ℕ) : ℝ) * (12 / γ + 3) ≤
            (6 * (12 / ((15 / 16 : ℝ) * γZero m) + 3)) * ((B i).card : ℝ) := by
          have h1 : 2 * (((B i).card + 2 * (X_i i).card : ℕ) : ℝ) ≤ 6 * ((B i).card : ℝ) := by
            linarith [hBX_le_3B i]
          have h2 : 0 ≤ 12 / γ + 3 := by positivity
          have h3 : 2 * (((B i).card + 2 * (X_i i).card : ℕ) : ℝ) * (12 / γ + 3) ≤
              (6 * ((B i).card : ℝ)) * (12 / ((15 / 16 : ℝ) * γZero m) + 3) :=
            mul_le_mul h1 hγ_div_le h2 (by positivity)
          linarith
        have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ ηStep m * (3 / 8 * ((B i).card : ℝ)) by positivity)
        have hcancel : (6 * (12 / ((15 / 16 : ℝ) * γZero m) + 3)) * ((B i).card : ℝ) /
            (ηStep m * (3 / 8 * ((B i).card : ℝ))) =
            6 * (12 / ((15 / 16 : ℝ) * γZero m) + 3) / (ηStep m * (3 / 8 : ℝ)) := by
          have hBne : ((B i).card : ℝ) ≠ 0 := ne_of_gt hBi_pos
          field_simp [hBne]
        linarith
      have hRHS : ((7 / 8 : ℝ) * dZero m / 4) * (((15 / 16 : ℝ) * γZero m) / 2) / 32 *
          (3 / 8 : ℝ) * nMin m ≤ (d / 4) * (γ / 2) / 32 * (3 / 8 * ((B i).card : ℝ)) := by
        have h1 : (7 / 8 : ℝ) * dZero m / 4 ≤ d / 4 := by linarith
        have h2 : ((15 / 16 : ℝ) * γZero m) / 2 ≤ γ / 2 := by linarith
        have h3 : ((7 / 8 : ℝ) * dZero m / 4) * (((15 / 16 : ℝ) * γZero m) / 2) ≤
            (d / 4) * (γ / 2) := mul_le_mul h1 h2 (by positivity) (by positivity)
        have h4 : ((7 / 8 : ℝ) * dZero m / 4) * (((15 / 16 : ℝ) * γZero m) / 2) / 32 *
            (3 / 8 : ℝ) ≤ (d / 4) * (γ / 2) / 32 * (3 / 8 : ℝ) := by linarith
        have h5 : ((7 / 8 : ℝ) * dZero m / 4) * (((15 / 16 : ℝ) * γZero m) / 2) / 32 *
            (3 / 8 : ℝ) * nMin m ≤ (d / 4) * (γ / 2) / 32 * (3 / 8 : ℝ) * ((B i).card : ℝ) :=
          mul_le_mul h4 (hB_size i) (le_of_lt hnMin_pos) (by positivity)
        linarith
      exact lt_of_le_of_lt hLHS (lt_of_lt_of_le hp.h2s_B1 hRHS)
    have hBudget2 : (((B i).card + 2 * (X_i i).card : ℕ) : ℝ) * (12 / γ + 3) <
        (d / 4) * (γ / 2) ^ 2 / 64 * (3 / 8 * ((B i).card : ℝ)) ^ 2 := by
      have hLHS : (((B i).card + 2 * (X_i i).card : ℕ) : ℝ) * (12 / γ + 3) ≤
          3 * (m : ℝ) * (12 / ((15 / 16 : ℝ) * γZero m) + 3) :=
        mul_le_mul (hBX_le_3m i) hγ_div_le (by positivity) (by positivity)
      have hRHS : ((7 / 8 : ℝ) * dZero m / 4) * (((15 / 16 : ℝ) * γZero m) / 2) ^ 2 / 64 *
          (3 / 8 * nMin m) ^ 2 ≤ (d / 4) * (γ / 2) ^ 2 / 64 * (3 / 8 * ((B i).card : ℝ)) ^ 2 := by
        gcongr
        exact hB_size i
      exact lt_of_le_of_lt hLHS (lt_of_lt_of_le hp.h2s_B2 hRHS)
    have hBudget3 : ηStep m * (5 / 8 * ((B i).card : ℝ)) + 2 + ((X_i i).card : ℝ) +
        (d / 4) * (γ / 2) / 32 * (5 / 8 * ((B i).card : ℝ)) + 2 <
        (3 / 8 : ℝ) * γ * ((B i).card : ℝ) := by
      have h1 : ηStep m * (5 / 8 * ((B i).card : ℝ)) ≤ (1 / 16 : ℝ) * γ * ((B i).card : ℝ) := by
        have hη_b : ηStep m * (5 / 8 : ℝ) ≤ (1 / 16 : ℝ) * γ := by unfold ηStep; linarith
        nlinarith
      have h2 : (d / 4) * (γ / 2) / 32 * (5 / 8 * ((B i).card : ℝ)) ≤
          (1 / 16 : ℝ) * γ * ((B i).card : ℝ) := by
        have hd_b : (d / 4) * (γ / 2) / 32 * (5 / 8 : ℝ) ≤ (1 / 16 : ℝ) * γ := by nlinarith
        nlinarith
      have h3 : ((X_i i).card : ℝ) + 4 < (1 / 4 : ℝ) * γ * ((B i).card : ℝ) := by
        have h3a : ((X_i i).card : ℝ) + 4 ≤ 3 * (m : ℝ) ^ ((197 : ℝ) / 200) + 4 := by
          linarith [hX_card i]
        have h3b : (1 / 4 : ℝ) * ((15 / 16 : ℝ) * γZero m) * nMin m ≤
            (1 / 4 : ℝ) * γ * ((B i).card : ℝ) := by
          have : (1 / 4 : ℝ) * ((15 / 16 : ℝ) * γZero m) ≤ (1 / 4 : ℝ) * γ := by linarith
          exact mul_le_mul this (hB_size i) (le_of_lt hnMin_pos) (by positivity)
        exact lt_of_le_of_lt h3a (lt_of_lt_of_le hp.h2s_B3 h3b)
      linarith
    exact two_split_high_degree_absorption (hBX i) (hF_bip i) hd_pos hd_le1 hγ_pos hγ_le1
      hη_pos hη_le (hcd i) (hdeg i) hN10 hNd (hfail (B i).card (hB_size i) (hB_le_m i))
      hBudget1 hBudget2 hBudget3
  choose H_i hH_le hH_dec hH_edges hH_deg using hex_i
  let H_used : SimpleGraph V := ⨆ i : Fin k, H_i i
  have hH_used_le_sup : H_used ≤ ⨆ i : Fin k, inducedSubgraph H_cur (B i : Set V) := by
    intro u v huv
    rw [iSup_adj] at huv ⊢
    rcases huv with ⟨i, hi⟩
    exact ⟨i, hH_le i hi⟩
  have hH_used_le_cur : H_used ≤ H_cur := by
    intro u v huv
    have h1 := hH_used_le_sup huv
    rw [iSup_adj] at h1
    rcases h1 with ⟨i, hi⟩
    exact hi.2.2
  -- Combine decompositions of `F_i i ⊔ H_i i` across `i : Fin k`.
  have hdecomp : HasCycleEdgeDecomp ((⨆ i : Fin k, F_i i) ⊔ H_used) (4 * m) := by
    have hEq : ((⨆ i : Fin k, F_i i) ⊔ H_used) =
        ⨆ i ∈ (Finset.univ : Finset (Fin k)), (F_i i ⊔ H_i i) := by
      ext u v
      simp only [sup_adj, iSup_adj, Finset.mem_univ, iSup_pos, H_used]
      constructor
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact ⟨i, Or.inl hi⟩
        · exact ⟨i, Or.inr hi⟩
      · rintro ⟨i, hi | hi⟩
        · exact Or.inl ⟨i, hi⟩
        · exact Or.inr ⟨i, hi⟩
    have hpd : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k))
        (fun i => F_i i ⊔ H_i i) := by
      intro i _ j _ hij
      rw [Function.onFun, disjoint_iff_forall_not_adj]
      intro u v h1 h2
      rcases h1 with hFi | hHi <;> rcases h2 with hFj | hHj
      · exact disjoint_iff_forall_not_adj.mp (hF_disj hij) u v hFi hFj
      · exact disjoint_iff_forall_not_adj.mp (hF_disj_H i) u v hFi
          (iSup_adj.mpr ⟨j, hH_le j hHj⟩)
      · exact disjoint_iff_forall_not_adj.mp (hF_disj_H j) u v hFj
          (iSup_adj.mpr ⟨i, hH_le i hHi⟩)
      · exact Finset.disjoint_left.mp (hB_disj hij) (hH_le i hHi).1 (hH_le j hHj).1
    have hbi := hasCycleEdgeDecomp_biSup (Finset.univ : Finset (Fin k))
      (fun i => F_i i ⊔ H_i i) (fun i => 3 * ((B i).card + 2 * (X_i i).card))
      hpd (fun i _ => hH_dec i)
    rw [← hEq] at hbi
    refine hbi.mono ?_
    have hsumB : ∑ i : Fin k, (B i).card = (Finset.univ.biUnion B).card := by
      rw [Finset.card_biUnion]
      intro i _ j _ hij
      exact hB_disj hij
    have hsum_real : ((∑ i : Fin k, 3 * ((B i).card + 2 * (X_i i).card) : ℕ) : ℝ) ≤ ((4 * m : ℕ) : ℝ) := by
      have hsplit : (∑ i : Fin k, 3 * ((B i).card + 2 * (X_i i).card) : ℕ) =
          3 * (∑ i : Fin k, (B i).card) + 6 * (∑ i : Fin k, (X_i i).card) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← mul_assoc]
        ring
      rw [hsplit, hsumB]
      push_cast
      have hXsum : 6 * ∑ i : Fin k, ((X_i i).card : ℝ) ≤ (m : ℝ) := by
        calc 6 * ∑ i : Fin k, ((X_i i).card : ℝ)
            ≤ 6 * ∑ _i : Fin k, (3 * (m : ℝ) ^ ((197 : ℝ) / 200)) := by
              gcongr with i _
              exact hX_card i
          _ = 6 * (k : ℝ) * (3 * (m : ℝ) ^ ((197 : ℝ) / 200)) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          _ ≤ 6 * (kMax m : ℝ) * (3 * (m : ℝ) ^ ((197 : ℝ) / 200)) := by
              gcongr
          _ ≤ (m : ℝ) := hp.h2s_cyc
      have hVcR : ((Finset.univ.biUnion B).card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hVcore_le
      linarith
    exact_mod_cast hsum_real
  -- Apply `cutDense_after_sdiff_deletion` to each block `B i`.
  have hpost : ∀ i : Fin k,
      IsCutDense (H_cur \ H_used) (B i) (d - (1 / 8 : ℝ) * dZero m) ∧
      ∀ v ∈ B i, (γ - (1 / 16 : ℝ) * γZero m) * ((B i).card : ℝ) ≤
        (((H_cur \ H_used).neighborFinset v ∩ B i).card : ℝ) := by
    intro i
    have hind_eq : inducedSubgraph H_used (B i : Set V) = H_i i := by
      ext u v
      change (u ∈ (B i : Set V) ∧ v ∈ (B i : Set V) ∧ H_used.Adj u v) ↔ (H_i i).Adj u v
      constructor
      · rintro ⟨hu, _, huv⟩
        rw [iSup_adj] at huv
        rcases huv with ⟨j, hj⟩
        have hij : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hB_disj hne) (hH_le j hj).1 hu
        subst hij
        exact hj
      · intro huv
        exact ⟨(hH_le i huv).1, (hH_le i huv).2.1, iSup_adj.mpr ⟨i, huv⟩⟩
    have hdel_deg : ∀ v ∈ B i,
        ((H_used.neighborFinset v ∩ B i).card : ℝ) ≤
          ((1 / 16 : ℝ) * γZero m) * ((B i).card : ℝ) := by
      intro v hv
      have hcard_le : (H_used.neighborFinset v ∩ B i).card ≤ (H_i i).degree v := by
        rw [SimpleGraph.degree]
        refine Finset.card_le_card fun w hw => ?_
        rw [Finset.mem_inter, mem_neighborFinset] at hw
        rw [mem_neighborFinset]
        have huv := hw.1
        rw [iSup_adj] at huv
        rcases huv with ⟨j, hj⟩
        have hij : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hB_disj hne) (hH_le j hj).1 hv
        subst hij
        exact hj
      have h1 : ((H_used.neighborFinset v ∩ B i).card : ℝ) ≤
          ((X_i i).card : ℝ) + ηStep m * (5 / 8 * ((B i).card : ℝ)) + 2 :=
        le_trans (Nat.cast_le.mpr hcard_le) (hH_deg i v hv)
      have h2 : ((X_i i).card : ℝ) + 2 ≤ (γZero m / 32) * ((B i).card : ℝ) := by
        calc ((X_i i).card : ℝ) + 2
            ≤ 3 * (m : ℝ) ^ ((197 : ℝ) / 200) + 2 := by linarith [hX_card i]
          _ ≤ (γZero m / 32) * nMin m := hp.hdel_deg_all
          _ ≤ (γZero m / 32) * ((B i).card : ℝ) := by gcongr; exact hB_size i
      have h3 : ηStep m * (5 / 8 * ((B i).card : ℝ)) ≤ (γZero m / 32) * ((B i).card : ℝ) := by
        unfold ηStep
        have hBi_nn : (0 : ℝ) ≤ ((B i).card : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    have hdel_edges : ((inducedSubgraph H_used (B i : Set V)).edgeFinset.card : ℝ) ≤
        (d - (d - (1 / 8 : ℝ) * dZero m)) * (γ / 4) ^ 2 * ((B i).card : ℝ) ^ 2 := by
      have hEq : (inducedSubgraph H_used (B i : Set V)).edgeFinset.card =
          (H_i i).edgeFinset.card := edgeFinset_card_eq_of_eq hind_eq
      rw [hEq]
      calc ((H_i i).edgeFinset.card : ℝ)
          ≤ (((B i).card + 2 * (X_i i).card : ℕ) : ℝ) * (12 / γ + 3) := hH_edges i
        _ ≤ 3 * (m : ℝ) * (12 / ((15 / 16 : ℝ) * γZero m) + 3) :=
            mul_le_mul (hBX_le_3m i) hγ_div_le (by positivity) (by positivity)
        _ ≤ ((1 / 8 : ℝ) * dZero m) * (((15 / 16 : ℝ) * γZero m) / 4) ^ 2 * (nMin m) ^ 2 :=
            hp.hdel_edge_2s
        _ ≤ (d - (d - (1 / 8 : ℝ) * dZero m)) * (γ / 4) ^ 2 * ((B i).card : ℝ) ^ 2 := by
            have hsub : d - (d - (1 / 8 : ℝ) * dZero m) = (1 / 8 : ℝ) * dZero m := by ring
            rw [hsub]
            gcongr
            exact hB_size i
    exact cutDense_after_sdiff_deletion hH_used_le_cur hd_pos hγ_pos (hcd i) (hdeg i)
      (by positivity) (by linarith) (by linarith) (by linarith)
      (by linarith [dZero_le_γZero_div_40 hp]) hdel_deg hdel_edges
  exact ⟨H_used, hH_used_le_sup, hdecomp, fun i => (hpost i).1, fun i => (hpost i).2⟩

end CleanupTwoSplit

/- ## Section 3: Cross-Block & Bipartite Cut-Lifting Cleanup Helpers -/

section CleanupCutLifting

open Classical in
/-- Cross-block cut-lifting cleanup step (Step 3): lifts low-degree cross-block edges `F_low`
at parameters `d = (6/8) * d₀(m)`, `γ = (14/16) * γ₀(m)`, decomposing `F_low ⊔ H_used` into
at most `m` cycles and edges while leaving `(5/8) * d₀(m)` cut-density and `(13/16) * γ₀(m)`
relative minimum degree. -/
lemma cleanup_step_cross_block {V : Type*} [Fintype V] [DecidableEq V] {k m : ℕ}
    {B : Fin k → Finset V} {H₂ F_low : SimpleGraph V}
    (hp : AllLargeParamsOk m)
    (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hk_le : k ≤ kMax m)
    (hB_size : ∀ i : Fin k, nMin m ≤ ((B i).card : ℝ))
    (hcd : ∀ i : Fin k, IsCutDense H₂ (B i) ((6 / 8 : ℝ) * dZero m))
    (hdeg : ∀ i : Fin k, ∀ v ∈ B i,
      ((14 / 16 : ℝ) * γZero m) * ((B i).card : ℝ) ≤ ((H₂.neighborFinset v ∩ B i).card : ℝ))
    (hF_cross : ∀ u v, F_low.Adj u v → ∃ i j : Fin k, i ≠ j ∧ u ∈ B i ∧ v ∈ B j)
    (hF_deg : ∀ v : V, F_low.degree v ≤ ΔHi m)
    (hF_edges : F_low.edgeFinset.card ≤ EBadMax m) :
    ∃ H_used : SimpleGraph V,
      H_used ≤ ⨆ i : Fin k, inducedSubgraph H₂ (B i : Set V) ∧
      HasCycleEdgeDecomp (F_low ⊔ H_used) m ∧
      (∀ i : Fin k, IsCutDense (H₂ \ H_used) (B i) ((5 / 8 : ℝ) * dZero m)) ∧
      (∀ i : Fin k, ∀ v ∈ B i,
        ((13 / 16 : ℝ) * γZero m) * ((B i).card : ℝ) ≤
          (((H₂ \ H_used).neighborFinset v ∩ B i).card : ℝ)) := by
  have hd0_pos : 0 < dZero m := dZero_pos_of_ok hp
  have hγ0_pos : 0 < γZero m := γZero_pos_of_ok hp
  set d : ℝ := (6 / 8 : ℝ) * dZero m
  set γ : ℝ := (14 / 16 : ℝ) * γZero m
  have hd_pos : 0 < d := by positivity
  have hd_le1 : d ≤ 1 := by dsimp only [d]; linarith [dZero_le_one hp]
  have hγ_pos : 0 < γ := by positivity
  have hγ_le1 : γ ≤ 1 := by dsimp only [γ]; linarith [γZero_le_one hp]
  have hη_pos : 0 < ηStep m := by unfold ηStep; positivity
  have hη_le : ηStep m ≤ γ / 4 := by unfold ηStep; dsimp only [γ]; linarith
  have hnMin_pos : 0 < nMin m := by linarith [hp.hnMin_ge10]
  have hBudget_chunk : (k : ℝ) * ((Nat.ceil (2 / (d * γ ^ 2 / 320)) : ℕ) : ℝ) *
      Real.exp (-(d * γ ^ 2 / 320) ^ 2 * nMin m / 4) < 1 := by
    have hle : (k : ℝ) * ((Nat.ceil (2 / (d * γ ^ 2 / 320)) : ℕ) : ℝ) *
        Real.exp (-(d * γ ^ 2 / 320) ^ 2 * nMin m / 4) ≤
        (kMax m : ℝ) * ((Nat.ceil (2 / (d * γ ^ 2 / 320)) : ℕ) : ℝ) *
        Real.exp (-(d * γ ^ 2 / 320) ^ 2 * nMin m / 4) := by
      gcongr
    exact lt_of_le_of_lt hle hp.hcl_chunk_3
  have hBudget_Z : (ΔHi m : ℝ) * (6 / γ + 2) / ηStep m < d * γ / 64 * nMin m := by
    have hLHS : (ΔHi m : ℝ) * (6 / γ + 2) / ηStep m ≤
        (ΔHi m : ℝ) * (6 / ((13 / 16 : ℝ) * γZero m) + 2) / ηStep m := by
      have hdiv : 6 / γ ≤ 6 / ((13 / 16 : ℝ) * γZero m) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by dsimp only [γ]; linarith)
      gcongr
    have hRHS : ((5 / 8 : ℝ) * dZero m) * ((13 / 16 : ℝ) * γZero m) / 64 * nMin m ≤
        d * γ / 64 * nMin m := by
      have hd_le : (5 / 8 : ℝ) * dZero m ≤ d := by dsimp only [d]; linarith
      have hγ_le : (13 / 16 : ℝ) * γZero m ≤ γ := by dsimp only [γ]; linarith
      gcongr
    exact lt_of_le_of_lt hLHS (lt_of_lt_of_le hp.hcl_Z hRHS)
  have hBudget_deg : (ΔHi m : ℝ) + 2 ≤ γ / 4 * nMin m := by
    have hRHS : ((13 / 16 : ℝ) * γZero m) / 4 * nMin m ≤ γ / 4 * nMin m := by
      have hγ_le : (13 / 16 : ℝ) * γZero m ≤ γ := by dsimp only [γ]; linarith
      gcongr
    exact le_trans hp.hcl_deg hRHS
  obtain ⟨H_used, hH_le, hH_dec, hH_edges, hH_deg⟩ :=
    cut_lifting_cross_block hB_disj hd_pos hd_le1 hγ_pos hγ_le1 hη_pos hη_le hnMin_pos hB_size
      hcd hdeg hF_cross hF_deg hF_edges hBudget_chunk hBudget_Z hBudget_deg
  have hH_le_H₂ : H_used ≤ H₂ := by
    intro u v huv
    have h1 := hH_le huv
    rw [iSup_adj] at h1
    rcases h1 with ⟨i, hi⟩
    exact hi.2.2
  have hdecomp : HasCycleEdgeDecomp (F_low ⊔ H_used) m := by
    refine hH_dec.mono ?_
    have hq_le : Nat.ceil (2 / (d * γ ^ 2 / 320)) ≤
        Nat.ceil (2 / (((5 / 8 : ℝ) * dZero m) * ((13 / 16 : ℝ) * γZero m) ^ 2 / 320)) := by
      refine Nat.ceil_mono ?_
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have hd_le : (5 / 8 : ℝ) * dZero m ≤ d := by dsimp only [d]; linarith
      have hγ_le : (13 / 16 : ℝ) * γZero m ≤ γ := by dsimp only [γ]; linarith
      gcongr
    have hreal : ((4 * k * (3 * ΔHi m + 1) * Nat.ceil (2 / (d * γ ^ 2 / 320)) : ℕ) : ℝ) ≤ (m : ℝ) := by
      push_cast
      calc 4 * (k : ℝ) * (3 * (ΔHi m : ℝ) + 1) * ((Nat.ceil (2 / (d * γ ^ 2 / 320)) : ℕ) : ℝ)
          ≤ 4 * (kMax m : ℝ) * (3 * (ΔHi m : ℝ) + 1) *
            ((Nat.ceil (2 / (((5 / 8 : ℝ) * dZero m) * ((13 / 16 : ℝ) * γZero m) ^ 2 / 320)) : ℕ) : ℝ) := by
            gcongr
        _ ≤ (m : ℝ) := hp.hcl_cyc
    exact_mod_cast hreal
  have hpost : ∀ i : Fin k,
      IsCutDense (H₂ \ H_used) (B i) ((5 / 8 : ℝ) * dZero m) ∧
      ∀ v ∈ B i, ((13 / 16 : ℝ) * γZero m) * ((B i).card : ℝ) ≤
        (((H₂ \ H_used).neighborFinset v ∩ B i).card : ℝ) := by
    intro i
    have hdel_deg : ∀ v ∈ B i,
        ((H_used.neighborFinset v ∩ B i).card : ℝ) ≤
          ((1 / 16 : ℝ) * γZero m) * ((B i).card : ℝ) := by
      intro v hv
      have hcard_le : (H_used.neighborFinset v ∩ B i).card ≤ H_used.degree v := by
        rw [SimpleGraph.degree]
        exact Finset.card_le_card Finset.inter_subset_left
      have h1 : ((H_used.neighborFinset v ∩ B i).card : ℝ) ≤
          ηStep m * ((B i).card : ℝ) + 2 + (ΔHi m : ℝ) :=
        le_trans (Nat.cast_le.mpr hcard_le) (hH_deg i v hv)
      have hΔ_le : (ΔHi m : ℝ) ≤ (m : ℝ) ^ ((197 : ℝ) / 200) := by
        unfold ΔHi
        exact Nat.floor_le (by positivity)
      have h2 : (ΔHi m : ℝ) + 2 ≤ (γZero m / 32) * ((B i).card : ℝ) := by
        calc (ΔHi m : ℝ) + 2
            ≤ 3 * (m : ℝ) ^ ((197 : ℝ) / 200) + 2 := by
              have hnn : (0 : ℝ) ≤ (m : ℝ) ^ ((197 : ℝ) / 200) := by positivity
              linarith
          _ ≤ (γZero m / 32) * nMin m := hp.hdel_deg_all
          _ ≤ (γZero m / 32) * ((B i).card : ℝ) := by gcongr; exact hB_size i
      unfold ηStep at h1
      linarith
    have hdel_edges : ((inducedSubgraph H_used (B i : Set V)).edgeFinset.card : ℝ) ≤
        (d - (5 / 8 : ℝ) * dZero m) * (γ / 4) ^ 2 * ((B i).card : ℝ) ^ 2 := by
      have hcard_le : (inducedSubgraph H_used (B i : Set V)).edgeFinset.card ≤
          H_used.edgeFinset.card := edgeFinset_card_le_of_le (inducedSubgraph_le _ _)
      calc ((inducedSubgraph H_used (B i : Set V)).edgeFinset.card : ℝ)
          ≤ (H_used.edgeFinset.card : ℝ) := Nat.cast_le.mpr hcard_le
        _ ≤ (EBadMax m : ℝ) * (6 / γ + 2) := hH_edges
        _ ≤ (EBadMax m : ℝ) * (6 / ((13 / 16 : ℝ) * γZero m) + 2) := by
            have hdiv : 6 / γ ≤ 6 / ((13 / 16 : ℝ) * γZero m) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by dsimp only [γ]; linarith)
            gcongr
        _ ≤ ((1 / 8 : ℝ) * dZero m) * (((13 / 16 : ℝ) * γZero m) / 4) ^ 2 * (nMin m) ^ 2 :=
            hp.hdel_edge_cl
        _ ≤ (d - (5 / 8 : ℝ) * dZero m) * (γ / 4) ^ 2 * ((B i).card : ℝ) ^ 2 := by
            have hd_eq : d - (5 / 8 : ℝ) * dZero m = (1 / 8 : ℝ) * dZero m := by dsimp only [d]; ring
            have hγ_le : (13 / 16 : ℝ) * γZero m ≤ γ := by dsimp only [γ]; linarith
            rw [hd_eq]
            gcongr
            exact hB_size i
    have hres := cutDense_after_sdiff_deletion hH_le_H₂ hd_pos hγ_pos (hcd i) (hdeg i)
      (by positivity) (by dsimp only [γ]; linarith) (by positivity) (by dsimp only [d]; linarith)
      (by dsimp only [γ]; linarith [dZero_le_γZero_div_40 hp]) hdel_deg hdel_edges
    refine ⟨hres.1, fun v hv => ?_⟩
    have hγ_eq : γ - (1 / 16 : ℝ) * γZero m = (13 / 16 : ℝ) * γZero m := by dsimp only [γ]; ring
    have h2 := hres.2 v hv
    rwa [hγ_eq] at h2
  exact ⟨H_used, hH_le, hdecomp, fun i => (hpost i).1, fun i => (hpost i).2⟩

open Classical in
/-- Bipartite rainbow cut-lifting cleanup step (Step 4): lifts low-degree bipartite edges `J_low`
between `⋃ i, B i` and `W` at parameters `d = (5/8) * d₀(m)`, `γ = (13/16) * γ₀(m)`, decomposing
`J_low ⊔ H_used` into at most `2 * m` cycles and edges while leaving `dBlock m` cut-density and
`γBlock m` relative minimum degree inside every block `B i`. -/
lemma cleanup_step_bipartite {V : Type*} [Fintype V] [DecidableEq V] {k m : ℕ}
    {B : Fin k → Finset V} {W : Finset V} {H₃ J_low : SimpleGraph V}
    (hp : AllLargeParamsOk m)
    (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hBW : Disjoint (Finset.univ.biUnion B) W)
    (hk_le : k ≤ kMax m)
    (hW_le : W.card ≤ m)
    (hB_size : ∀ i : Fin k, nMin m ≤ ((B i).card : ℝ))
    (hcd : ∀ i : Fin k, IsCutDense H₃ (B i) ((5 / 8 : ℝ) * dZero m))
    (hdeg : ∀ i : Fin k, ∀ v ∈ B i,
      ((13 / 16 : ℝ) * γZero m) * ((B i).card : ℝ) ≤ ((H₃.neighborFinset v ∩ B i).card : ℝ))
    (hJ_bip : ∀ u v, J_low.Adj u v →
      (u ∈ Finset.univ.biUnion B ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ Finset.univ.biUnion B))
    (hJ_deg_core : ∀ v ∈ Finset.univ.biUnion B, J_low.degree v ≤ ΔHi m)
    (hJ_deg_W : ∀ w ∈ W, J_low.degree w ≤ ΔHi m)
    (hJ_edges : J_low.edgeFinset.card ≤ EBadMax m) :
    ∃ H_used : SimpleGraph V,
      H_used ≤ ⨆ i : Fin k, inducedSubgraph H₃ (B i : Set V) ∧
      HasCycleEdgeDecomp (J_low ⊔ H_used) (2 * m) ∧
      (∀ i : Fin k, IsCutDense (H₃ \ H_used) (B i) (dBlock m)) ∧
      (∀ i : Fin k, ∀ v ∈ B i,
        γBlock m * ((B i).card : ℝ) ≤ (((H₃ \ H_used).neighborFinset v ∩ B i).card : ℝ)) := by
  have hd0_pos : 0 < dZero m := dZero_pos_of_ok hp
  have hγ0_pos : 0 < γZero m := γZero_pos_of_ok hp
  set d : ℝ := (5 / 8 : ℝ) * dZero m
  set γ : ℝ := (13 / 16 : ℝ) * γZero m
  have hd_pos : 0 < d := by positivity
  have hd_le1 : d ≤ 1 := by dsimp only [d]; linarith [dZero_le_one hp]
  have hγ_pos : 0 < γ := by positivity
  have hγ_le1 : γ ≤ 1 := by dsimp only [γ]; linarith [γZero_le_one hp]
  have hη_pos : 0 < ηStep m := by unfold ηStep; positivity
  have hη_le : ηStep m ≤ γ / 4 := by unfold ηStep; dsimp only [γ]; linarith
  have hnMin_pos : 0 < nMin m := by linarith [hp.hnMin_ge10]
  have hBudget_chunk : (k : ℝ) * ((Nat.ceil (2 / (d * γ ^ 2 / 320)) : ℕ) : ℝ) *
      Real.exp (-(d * γ ^ 2 / 320) ^ 2 * nMin m / 4) < 1 := by
    have hle : (k : ℝ) * ((Nat.ceil (2 / (d * γ ^ 2 / 320)) : ℕ) : ℝ) *
        Real.exp (-(d * γ ^ 2 / 320) ^ 2 * nMin m / 4) ≤
        (kMax m : ℝ) * ((Nat.ceil (2 / (d * γ ^ 2 / 320)) : ℕ) : ℝ) *
        Real.exp (-(d * γ ^ 2 / 320) ^ 2 * nMin m / 4) := by
      gcongr
    exact lt_of_le_of_lt hle hp.hcl_chunk_4
  obtain ⟨H_used, hH_le, hH_dec, hH_edges, hH_deg⟩ :=
    rainbow_cut_lifting_bipartite hB_disj hBW hd_pos hd_le1 hγ_pos hγ_le1 hη_pos hη_le hnMin_pos
      hB_size hcd hdeg hJ_bip hJ_deg_core hJ_deg_W hJ_edges hBudget_chunk hp.hcl_Z hp.hcl_deg
  have hH_le_H₃ : H_used ≤ H₃ := by
    intro u v huv
    have h1 := hH_le huv
    rw [iSup_adj] at h1
    rcases h1 with ⟨i, hi⟩
    exact hi.2.2
  have hdecomp : HasCycleEdgeDecomp (J_low ⊔ H_used) (2 * m) := by
    refine hH_dec.mono ?_
    have hlift_le : 4 * k * (3 * ΔHi m + 1) * Nat.ceil (2 / (d * γ ^ 2 / 320)) ≤ m := by
      have hreal : ((4 * k * (3 * ΔHi m + 1) * Nat.ceil (2 / (d * γ ^ 2 / 320)) : ℕ) : ℝ) ≤ (m : ℝ) := by
        push_cast
        calc 4 * (k : ℝ) * (3 * (ΔHi m : ℝ) + 1) * ((Nat.ceil (2 / (d * γ ^ 2 / 320)) : ℕ) : ℝ)
            ≤ 4 * (kMax m : ℝ) * (3 * (ΔHi m : ℝ) + 1) *
              ((Nat.ceil (2 / (d * γ ^ 2 / 320)) : ℕ) : ℝ) := by
              gcongr
          _ ≤ (m : ℝ) := hp.hcl_cyc
      exact_mod_cast hreal
    omega
  have hpost : ∀ i : Fin k,
      IsCutDense (H₃ \ H_used) (B i) (dBlock m) ∧
      ∀ v ∈ B i, γBlock m * ((B i).card : ℝ) ≤
        (((H₃ \ H_used).neighborFinset v ∩ B i).card : ℝ) := by
    intro i
    have hdel_deg : ∀ v ∈ B i,
        ((H_used.neighborFinset v ∩ B i).card : ℝ) ≤
          ((1 / 16 : ℝ) * γZero m) * ((B i).card : ℝ) := by
      intro v hv
      have hcard_le : (H_used.neighborFinset v ∩ B i).card ≤ H_used.degree v := by
        rw [SimpleGraph.degree]
        exact Finset.card_le_card Finset.inter_subset_left
      have h1 : ((H_used.neighborFinset v ∩ B i).card : ℝ) ≤
          ηStep m * ((B i).card : ℝ) + 2 + (ΔHi m : ℝ) :=
        le_trans (Nat.cast_le.mpr hcard_le) (hH_deg i v hv)
      have hΔ_le : (ΔHi m : ℝ) ≤ (m : ℝ) ^ ((197 : ℝ) / 200) := by
        unfold ΔHi
        exact Nat.floor_le (by positivity)
      have h2 : (ΔHi m : ℝ) + 2 ≤ (γZero m / 32) * ((B i).card : ℝ) := by
        calc (ΔHi m : ℝ) + 2
            ≤ 3 * (m : ℝ) ^ ((197 : ℝ) / 200) + 2 := by
              have hnn : (0 : ℝ) ≤ (m : ℝ) ^ ((197 : ℝ) / 200) := by positivity
              linarith
          _ ≤ (γZero m / 32) * nMin m := hp.hdel_deg_all
          _ ≤ (γZero m / 32) * ((B i).card : ℝ) := by gcongr; exact hB_size i
      unfold ηStep at h1
      linarith
    have hdel_edges : ((inducedSubgraph H_used (B i : Set V)).edgeFinset.card : ℝ) ≤
        (d - dBlock m) * (γ / 4) ^ 2 * ((B i).card : ℝ) ^ 2 := by
      have hcard_le : (inducedSubgraph H_used (B i : Set V)).edgeFinset.card ≤
          H_used.edgeFinset.card := edgeFinset_card_le_of_le (inducedSubgraph_le _ _)
      have hhalf : (EBadMax m : ℝ) / 2 * (6 / γ + 2) ≤ (EBadMax m : ℝ) * (6 / γ + 2) := by
        have hnn1 : (0 : ℝ) ≤ (EBadMax m : ℝ) := Nat.cast_nonneg _
        have hnn2 : (0 : ℝ) ≤ 6 / γ + 2 := by positivity
        nlinarith
      calc ((inducedSubgraph H_used (B i : Set V)).edgeFinset.card : ℝ)
          ≤ (H_used.edgeFinset.card : ℝ) := Nat.cast_le.mpr hcard_le
        _ ≤ (EBadMax m : ℝ) / 2 * (6 / γ + 2) := hH_edges
        _ ≤ (EBadMax m : ℝ) * (6 / γ + 2) := hhalf
        _ ≤ ((1 / 8 : ℝ) * dZero m) * (γ / 4) ^ 2 * (nMin m) ^ 2 := hp.hdel_edge_cl
        _ ≤ (d - dBlock m) * (γ / 4) ^ 2 * ((B i).card : ℝ) ^ 2 := by
            have hd_eq : d - dBlock m = (1 / 8 : ℝ) * dZero m := by unfold dBlock; dsimp only [d]; ring
            rw [hd_eq]
            gcongr
            exact hB_size i
    have hres := cutDense_after_sdiff_deletion hH_le_H₃ hd_pos hγ_pos (hcd i) (hdeg i)
      (by positivity) (by dsimp only [γ]; linarith) (by unfold dBlock; positivity)
      (by unfold dBlock; dsimp only [d]; linarith)
      (by unfold dBlock; dsimp only [γ]; linarith [dZero_le_γZero_div_40 hp]) hdel_deg hdel_edges
    refine ⟨hres.1, fun v hv => ?_⟩
    have hγ_le_sub : γBlock m ≤ γ - (1 / 16 : ℝ) * γZero m := by
      unfold γBlock; dsimp only [γ]; linarith
    have hBnn : (0 : ℝ) ≤ ((B i).card : ℝ) := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_right hγ_le_sub hBnn) (hres.2 v hv)
  exact ⟨H_used, hH_le, hdecomp, fun i => (hpost i).1, fun i => (hpost i).2⟩

end CleanupCutLifting

/- ## Section 4: Core Subgraph Decomposition -/

section CoreDecomp

open Classical in
/-- Helper for Step 8 of `core_subgraph_decomp`: decomposes `H₄ ⊔ F_rem ⊔ J_clust` across all
clusters via `decompose_one_cluster` and `hasCycleEdgeDecomp_list_foldr`. -/
private lemma core_decompose_clusters {V : Type*} [Fintype V] [DecidableEq V]
    {V_core U : Finset V} {k : ℕ} {B : Fin k → Finset V}
    (hp : AllLargeParamsOk U.card)
    (hVc_sub : V_core ⊆ U)
    (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hB_union : Finset.univ.biUnion B = V_core)
    (hk_le : k ≤ kMax U.card)
    (hB_size : ∀ i : Fin k, nMin U.card ≤ ((B i).card : ℝ))
    {clusters : List (Finset (Fin k) × Finset V)}
    (hcl_valid : ∀ cl ∈ clusters, cl.1.Nonempty ∧ cl.2 ⊆ U \ V_core)
    (hcl_pw : clusters.Pairwise (fun c₁ c₂ => Disjoint c₁.1 c₂.1 ∧ Disjoint c₁.2 c₂.2))
    (hcl_cov_I : ∀ i : Fin k, ∃ cl ∈ clusters, i ∈ cl.1)
    {H₄ F_rem J_rem J_clust : SimpleGraph V}
    {W_high : Finset (Fin k) × Finset V → Finset V}
    (hH4_in_blocks : ∀ u v, H₄.Adj u v → ∃ i : Fin k, u ∈ B i ∧ v ∈ B i)
    (hcd4 : ∀ i : Fin k, IsCutDense H₄ (B i) (dBlock U.card))
    (hdeg4 : ∀ i : Fin k, ∀ v ∈ B i,
      γBlock U.card * ((B i).card : ℝ) ≤ ((H₄.neighborFinset v ∩ B i).card : ℝ))
    (hFrem_in_cl : ∀ u v, F_rem.Adj u v → ∃ cl ∈ clusters, u ∈ cl.1.biUnion B ∧ v ∈ cl.1.biUnion B)
    (hJrem_bip : ∀ u v, J_rem.Adj u v → (u ∈ V_core ∧ v ∈ U \ V_core) ∨ (u ∈ U \ V_core ∧ v ∈ V_core))
    (hWhi_def : ∀ cl w, w ∈ W_high cl ↔
      w ∈ cl.2 ∧ (U.card : ℝ) ^ ((9 : ℝ) / 10) ≤ ((J_rem.neighborFinset w ∩ cl.1.biUnion B).card : ℝ))
    (hJclust_of_hi : ∀ cl ∈ clusters, ∀ w ∈ W_high cl, ∀ u ∈ cl.1.biUnion B,
      J_rem.Adj w u → J_clust.Adj w u)
    (hJclust_in_cl : ∀ u v, J_clust.Adj u v →
      ∃ cl ∈ clusters, (u ∈ cl.1.biUnion B ∧ v ∈ W_high cl) ∨ (u ∈ W_high cl ∧ v ∈ cl.1.biUnion B))
    (hvcut_rem : ∀ cl ∈ clusters, ∀ S : Finset (Fin k), S ⊆ cl.1 → S.Nonempty → S ≠ cl.1 →
      ΔCutNat U.card ≤ virtCut (F_rem ⊔ J_rem) (cl.1.biUnion B) cl.2 (S.biUnion B)) :
    HasCycleEdgeDecomp (H₄ ⊔ F_rem ⊔ J_clust)
      ((18 + sparseDecompConst (1 / 25) 50) * U.card) := by
  set m : ℕ := U.card
  set W : Finset V := U \ V_core
  let U_cl : Finset (Fin k) × Finset V → Finset V := fun cl => cl.1.biUnion B
  have hW_le : W.card ≤ m := Finset.card_le_card Finset.sdiff_subset
  have hU_cl_sub : ∀ cl : Finset (Fin k) × Finset V, U_cl cl ⊆ V_core := by
    intro cl v hv
    rw [← hB_union]
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩
  have hWhi_sub : ∀ cl : Finset (Fin k) × Finset V, W_high cl ⊆ cl.2 := fun cl w hw =>
    ((hWhi_def cl w).mp hw).1
  have hFrem_supp : ∀ u v, F_rem.Adj u v → u ∈ V_core ∧ v ∈ V_core := by
    intro u v huv
    rcases hFrem_in_cl u v huv with ⟨cl, _, hu, hv⟩
    exact ⟨hU_cl_sub cl hu, hU_cl_sub cl hv⟩
  let G_cl : Finset (Fin k) × Finset V → SimpleGraph V := fun cl =>
    (⨆ i ∈ cl.1, inducedSubgraph H₄ (B i : Set V)) ⊔
    inducedSubgraph F_rem ((U_cl cl : Finset V) : Set V) ⊔
    bipSubgraph J_clust ((U_cl cl : Finset V) : Set V) ((W_high cl : Finset V) : Set V)
  have hGcl_decomp : ∀ cl ∈ clusters,
      HasCycleEdgeDecomp (G_cl cl)
        ((18 + sparseDecompConst (1 / 25) 50) * ((U_cl cl).card + (W_high cl).card)) := by
    intro cl hcl
    let k_a : ℕ := cl.1.card
    let e_cl : Fin k_a ≃ {i : Fin k // i ∈ cl.1} := cl.1.equivFin.symm
    let B_cl : Fin k_a → Finset V := fun r => B (e_cl r).1
    have hka_pos : 0 < k_a := Finset.card_pos.mpr (hcl_valid cl hcl).1
    have hka_le : k_a ≤ kMax m := by
      have h1 : k_a ≤ k := by
        calc k_a = cl.1.card := rfl
          _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = k := by simp
      exact le_trans h1 hk_le
    have hU_cl_eq : Finset.univ.biUnion B_cl = U_cl cl := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, U_cl, B_cl]
      constructor
      · rintro ⟨r, hr⟩; exact ⟨(e_cl r).1, (e_cl r).2, hr⟩
      · rintro ⟨i, hi, hvi⟩; refine ⟨e_cl.symm ⟨i, hi⟩, ?_⟩; simpa using hvi
    have hB_cl_disj : Pairwise (fun r₁ r₂ => Disjoint (B_cl r₁) (B_cl r₂)) := by
      intro r₁ r₂ hne
      exact hB_disj (fun h => hne (e_cl.injective (Subtype.ext h)))
    have hUW_cl_disj : Disjoint (Finset.univ.biUnion B_cl) (W_high cl) := by
      rw [hU_cl_eq]
      exact Finset.disjoint_sdiff.mono (hU_cl_sub cl) ((hWhi_sub cl).trans (hcl_valid cl hcl).2)
    have hM_le : (Finset.univ.biUnion B_cl).card + (W_high cl).card ≤ m := by
      rw [← Finset.card_union_of_disjoint hUW_cl_disj]
      refine Finset.card_le_card ?_
      rw [hU_cl_eq]
      exact Finset.union_subset ((hU_cl_sub cl).trans hVc_sub)
        (((hWhi_sub cl).trans (hcl_valid cl hcl).2).trans Finset.sdiff_subset)
    have hG_supp : ∀ u v, (G_cl cl).Adj u v →
        (u ∈ Finset.univ.biUnion B_cl ∧ v ∈ Finset.univ.biUnion B_cl) ∨
        (u ∈ Finset.univ.biUnion B_cl ∧ v ∈ W_high cl) ∨
        (u ∈ W_high cl ∧ v ∈ Finset.univ.biUnion B_cl) := by
      rw [hU_cl_eq]
      intro u v huv
      rcases huv with (hH4 | hFr) | hJc
      · rw [iSup_adj] at hH4
        rcases hH4 with ⟨i, hi⟩
        rw [iSup_adj] at hi
        rcases hi with ⟨hi_mem, hu, hv, _⟩
        exact Or.inl ⟨Finset.mem_biUnion.mpr ⟨i, hi_mem, hu⟩, Finset.mem_biUnion.mpr ⟨i, hi_mem, hv⟩⟩
      · exact Or.inl ⟨hFr.1, hFr.2.1⟩
      · rcases hJc.2 with h1 | h2
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
    have hH4_le_Gcl : ∀ r : Fin k_a, inducedSubgraph H₄ (B_cl r : Set V) ≤ G_cl cl := by
      intro r u v huv
      left; left
      rw [iSup_adj]
      refine ⟨(e_cl r).1, ?_⟩
      rw [iSup_adj]
      exact ⟨(e_cl r).2, huv⟩
    have hcd_cl : ∀ r : Fin k_a, IsCutDense (G_cl cl) (B_cl r) (dBlock m) := by
      intro r A hA
      have hcut_le : cutEdges H₄ A (B_cl r \ A) ≤ cutEdges (G_cl cl) A (B_cl r \ A) := by
        rw [cutEdges_eq_sum, cutEdges_eq_sum]
        refine Finset.sum_le_sum fun a ha => Finset.card_le_card fun b hb => ?_
        rw [Finset.mem_inter, mem_neighborFinset] at hb ⊢
        exact ⟨hH4_le_Gcl r ⟨hA ha, Finset.sdiff_subset hb.2, hb.1⟩, hb.2⟩
      exact le_trans (hcd4 (e_cl r).1 A hA) (Nat.cast_le.mpr hcut_le)
    have hdeg_B_cl : ∀ r : Fin k_a, ∀ v ∈ B_cl r,
        γBlock m * ((B_cl r).card : ℝ) ≤ (((G_cl cl).neighborFinset v ∩ B_cl r).card : ℝ) := by
      intro r v hv
      have hsub : H₄.neighborFinset v ∩ B_cl r ⊆ (G_cl cl).neighborFinset v ∩ B_cl r := by
        intro w hw
        rw [Finset.mem_inter, mem_neighborFinset] at hw ⊢
        exact ⟨hH4_le_Gcl r ⟨hv, hw.2, hw.1⟩, hw.2⟩
      exact le_trans (hdeg4 (e_cl r).1 v hv) (Nat.cast_le.mpr (Finset.card_le_card hsub))
    have hJrem_to_Gcl : ∀ w ∈ W_high cl, ∀ u ∈ U_cl cl, J_rem.Adj w u → (G_cl cl).Adj w u :=
      fun w hw u hu hadj => Or.inr ⟨hJclust_of_hi cl hcl w hw u hu hadj, Or.inr ⟨hw, hu⟩⟩
    have hdeg_W_cl : ∀ w ∈ W_high cl,
        (m : ℝ) ^ ((9 : ℝ) / 10) ≤ (((G_cl cl).neighborFinset w ∩ Finset.univ.biUnion B_cl).card : ℝ) := by
      rw [hU_cl_eq]
      intro w hw
      have hhi := ((hWhi_def cl w).mp hw).2
      have hsub : J_rem.neighborFinset w ∩ U_cl cl ⊆ (G_cl cl).neighborFinset w ∩ U_cl cl := by
        intro u hu
        rw [Finset.mem_inter, mem_neighborFinset] at hu ⊢
        exact ⟨hJrem_to_Gcl w hw u hu.2 hu.1, hu.2⟩
      exact le_trans hhi (Nat.cast_le.mpr (Finset.card_le_card hsub))
    have hvcut_cl : ∀ S : Finset (Fin k_a), S.Nonempty → S ≠ Finset.univ →
        (1 / 2 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) ≤
          (virtCut (G_cl cl) (Finset.univ.biUnion B_cl) (W_high cl) (S.biUnion B_cl) : ℝ) := by
      intro S hSne hSnu
      let S' : Finset (Fin k) := S.image (fun r => (e_cl r).1)
      have hS'_sub : S' ⊆ cl.1 := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
        exact (e_cl r).2
      have hS'_ne : S'.Nonempty := hSne.image _
      have hS'_neq : S' ≠ cl.1 := by
        intro heq
        apply hSnu
        have hinj : Function.Injective (fun r : Fin k_a => (e_cl r).1) :=
          fun r₁ r₂ h => e_cl.injective (Subtype.ext h)
        have hcard : S.card = (Finset.univ : Finset (Fin k_a)).card := by
          have h1 : S.card = S'.card := (Finset.card_image_of_injective S hinj).symm
          rw [h1, heq]
          simp [k_a]
        exact Finset.eq_univ_of_card S hcard
      have hS_biUnion : S.biUnion B_cl = S'.biUnion B := by
        ext v
        simp only [Finset.mem_biUnion, S', B_cl, Finset.mem_image]
        constructor
        · rintro ⟨r, hr, hvr⟩; exact ⟨(e_cl r).1, ⟨r, hr, rfl⟩, hvr⟩
        · rintro ⟨i, ⟨r, hr, rfl⟩, hvr⟩; exact ⟨r, hr, hvr⟩
      rw [hU_cl_eq, hS_biUnion]
      set X : Finset V := S'.biUnion B
      set Y : Finset V := U_cl cl \ X
      have hX_sub : X ⊆ U_cl cl := Finset.biUnion_subset_biUnion_of_subset_left B hS'_sub
      have hY_sub : Y ⊆ U_cl cl := Finset.sdiff_subset
      have hvc_orig : (m : ℝ) ^ ((49 : ℝ) / 25) ≤
          (virtCut (F_rem ⊔ J_rem) (U_cl cl) cl.2 X : ℝ) := by
        have h1 : (m : ℝ) ^ ((49 : ℝ) / 25) ≤ (ΔCutNat m : ℝ) := by
          unfold ΔCutNat; exact Nat.le_ceil _
        have h2 : (ΔCutNat m : ℝ) ≤ (virtCut (F_rem ⊔ J_rem) (U_cl cl) cl.2 X : ℝ) :=
          Nat.cast_le.mpr (hvcut_rem cl hcl S' hS'_sub hS'_ne hS'_neq)
        exact le_trans h1 h2
      have hvc_drop : (virtCut (F_rem ⊔ J_rem) (U_cl cl) cl.2 X : ℝ) ≤
          (virtCut (G_cl cl) (U_cl cl) (W_high cl) X : ℝ) + (m : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) := by
        unfold virtCut
        have hcl2_split : cl.2 = W_high cl ∪ (cl.2 \ W_high cl) :=
          (Finset.union_sdiff_of_subset (hWhi_sub cl)).symm
        have hdisj_hl : Disjoint (W_high cl) (cl.2 \ W_high cl) := Finset.disjoint_sdiff
        have hcut_le : cutEdges (F_rem ⊔ J_rem) X Y ≤ cutEdges (G_cl cl) X Y := by
          rw [cutEdges_eq_sum, cutEdges_eq_sum]
          refine Finset.sum_le_sum fun a ha => Finset.card_le_card fun b hb => ?_
          rw [Finset.mem_inter, mem_neighborFinset] at hb ⊢
          refine ⟨?_, hb.2⟩
          rcases hb.1 with hFr | hJr
          · exact Or.inl (Or.inr ⟨hX_sub ha, hY_sub hb.2, hFr⟩)
          · exfalso
            rcases hJrem_bip a b hJr with ⟨_, hbW⟩ | ⟨haW, _⟩
            · exact Finset.disjoint_left.mp Finset.disjoint_sdiff (hU_cl_sub cl (hY_sub hb.2)) hbW
            · exact Finset.disjoint_left.mp Finset.disjoint_sdiff (hU_cl_sub cl (hX_sub ha)) haW
        have hsum_split :
            (∑ w ∈ cl.2, min ((F_rem ⊔ J_rem).neighborFinset w ∩ X).card
              ((F_rem ⊔ J_rem).neighborFinset w ∩ Y).card) =
            (∑ w ∈ W_high cl, min ((F_rem ⊔ J_rem).neighborFinset w ∩ X).card
              ((F_rem ⊔ J_rem).neighborFinset w ∩ Y).card) +
            (∑ w ∈ cl.2 \ W_high cl, min ((F_rem ⊔ J_rem).neighborFinset w ∩ X).card
              ((F_rem ⊔ J_rem).neighborFinset w ∩ Y).card) := by
          conv_lhs => rw [hcl2_split]
          exact Finset.sum_union hdisj_hl
        have hsum_hi :
            (∑ w ∈ W_high cl, min ((F_rem ⊔ J_rem).neighborFinset w ∩ X).card
              ((F_rem ⊔ J_rem).neighborFinset w ∩ Y).card) ≤
            (∑ w ∈ W_high cl, min ((G_cl cl).neighborFinset w ∩ X).card
              ((G_cl cl).neighborFinset w ∩ Y).card) := by
          refine Finset.sum_le_sum fun w hw => min_le_min ?_ ?_
          · refine Finset.card_le_card fun u hu => ?_
            rw [Finset.mem_inter, mem_neighborFinset] at hu ⊢
            refine ⟨?_, hu.2⟩
            rcases hu.1 with hFr | hJr
            · exact False.elim (Finset.disjoint_left.mp Finset.disjoint_sdiff
                (hFrem_supp w u hFr).1 ((hcl_valid cl hcl).2 (hWhi_sub cl hw)))
            · exact hJrem_to_Gcl w hw u (hX_sub hu.2) hJr
          · refine Finset.card_le_card fun u hu => ?_
            rw [Finset.mem_inter, mem_neighborFinset] at hu ⊢
            refine ⟨?_, hu.2⟩
            rcases hu.1 with hFr | hJr
            · exact False.elim (Finset.disjoint_left.mp Finset.disjoint_sdiff
                (hFrem_supp w u hFr).1 ((hcl_valid cl hcl).2 (hWhi_sub cl hw)))
            · exact hJrem_to_Gcl w hw u (hY_sub hu.2) hJr
        have hsum_lo :
            ((∑ w ∈ cl.2 \ W_high cl, min ((F_rem ⊔ J_rem).neighborFinset w ∩ X).card
              ((F_rem ⊔ J_rem).neighborFinset w ∩ Y).card : ℕ) : ℝ) ≤
            (m : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) := by
          rw [Nat.cast_sum]
          calc ∑ w ∈ cl.2 \ W_high cl,
                ((min ((F_rem ⊔ J_rem).neighborFinset w ∩ X).card
                  ((F_rem ⊔ J_rem).neighborFinset w ∩ Y).card : ℕ) : ℝ)
              ≤ ∑ _w ∈ cl.2 \ W_high cl, (m : ℝ) ^ ((9 : ℝ) / 10) := by
                refine Finset.sum_le_sum fun w hw => ?_
                have hw_cl2 : w ∈ cl.2 := (Finset.mem_sdiff.mp hw).1
                have hw_not_hi : w ∉ W_high cl := (Finset.mem_sdiff.mp hw).2
                have hlt : ((J_rem.neighborFinset w ∩ U_cl cl).card : ℝ) < (m : ℝ) ^ ((9 : ℝ) / 10) := by
                  by_contra hge; push Not at hge
                  exact hw_not_hi ((hWhi_def cl w).mpr ⟨hw_cl2, hge⟩)
                have hle : min ((F_rem ⊔ J_rem).neighborFinset w ∩ X).card
                    ((F_rem ⊔ J_rem).neighborFinset w ∩ Y).card ≤
                    (J_rem.neighborFinset w ∩ U_cl cl).card := by
                  refine le_trans (min_le_left _ _) (Finset.card_le_card fun u hu => ?_)
                  rw [Finset.mem_inter, mem_neighborFinset] at hu ⊢
                  refine ⟨?_, hX_sub hu.2⟩
                  rcases hu.1 with hFr | hJr
                  · exact False.elim (Finset.disjoint_left.mp Finset.disjoint_sdiff
                      (hFrem_supp w u hFr).1 ((hcl_valid cl hcl).2 hw_cl2))
                  · exact hJr
                exact le_of_lt (lt_of_le_of_lt (Nat.cast_le.mpr hle) hlt)
            _ = ((cl.2 \ W_high cl).card : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (m : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) := by
                have hle : (cl.2 \ W_high cl).card ≤ m :=
                  le_trans (Finset.card_le_card (Finset.sdiff_subset.trans (hcl_valid cl hcl).2)) hW_le
                exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
                  (Real.rpow_nonneg (Nat.cast_nonneg m) _)
        have hnat_bound :
            cutEdges (F_rem ⊔ J_rem) X Y +
              ∑ w ∈ cl.2, min ((F_rem ⊔ J_rem).neighborFinset w ∩ X).card
                ((F_rem ⊔ J_rem).neighborFinset w ∩ Y).card ≤
            (cutEdges (G_cl cl) X Y +
              ∑ w ∈ W_high cl, min ((G_cl cl).neighborFinset w ∩ X).card
                ((G_cl cl).neighborFinset w ∩ Y).card) +
            ∑ w ∈ cl.2 \ W_high cl, min ((F_rem ⊔ J_rem).neighborFinset w ∩ X).card
              ((F_rem ⊔ J_rem).neighborFinset w ∩ Y).card := by
          rw [hsum_split]; omega
        have hreal_bound :
            ((cutEdges (F_rem ⊔ J_rem) X Y +
              ∑ w ∈ cl.2, min ((F_rem ⊔ J_rem).neighborFinset w ∩ X).card
                ((F_rem ⊔ J_rem).neighborFinset w ∩ Y).card : ℕ) : ℝ) ≤
            ((cutEdges (G_cl cl) X Y +
              ∑ w ∈ W_high cl, min ((G_cl cl).neighborFinset w ∩ X).card
                ((G_cl cl).neighborFinset w ∩ Y).card : ℕ) : ℝ) +
            ((∑ w ∈ cl.2 \ W_high cl, min ((F_rem ⊔ J_rem).neighborFinset w ∩ X).card
              ((F_rem ⊔ J_rem).neighborFinset w ∩ Y).card : ℕ) : ℝ) := by
          exact_mod_cast hnat_bound
        have hStep : ((cutEdges (F_rem ⊔ J_rem) X Y +
              ∑ w ∈ cl.2, min ((F_rem ⊔ J_rem).neighborFinset w ∩ X).card
                ((F_rem ⊔ J_rem).neighborFinset w ∩ Y).card : ℕ) : ℝ) ≤
            ((cutEdges (G_cl cl) X Y +
              ∑ w ∈ W_high cl, min ((G_cl cl).neighborFinset w ∩ X).card
                ((G_cl cl).neighborFinset w ∩ Y).card : ℕ) : ℝ) +
            (m : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) := le_trans hreal_bound (add_le_add le_rfl hsum_lo)
        convert hStep
      linarith [hp.hvcut_drop]
    have hdec_cl := decompose_one_cluster (hp.clusterParamsOk_of_le hka_pos hka_le)
      hB_cl_disj hUW_cl_disj hM_le (fun r => hB_size (e_cl r).1) hG_supp hcd_cl
      (fun r v hv => by convert hdeg_B_cl r v hv)
      (fun w hw => by convert hdeg_W_cl w hw) hvcut_cl
    rwa [hU_cl_eq] at hdec_cl
  have hcl_supp_disj :
      clusters.Pairwise (fun c₁ c₂ => Disjoint (U_cl c₁ ∪ W_high c₁) (U_cl c₂ ∪ W_high c₂)) := by
    refine List.Pairwise.imp_of_mem (fun {c₁ c₂} hc₁ hc₂ h => ?_) hcl_pw
    have hU_disj : Disjoint (U_cl c₁) (U_cl c₂) := by
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rcases Finset.mem_biUnion.mp hv₁ with ⟨i, hi, hvi⟩
      rcases Finset.mem_biUnion.mp hv₂ with ⟨j, hj, hvj⟩
      have hij : i ≠ j := fun heq => Finset.disjoint_left.mp h.1 hi (heq ▸ hj)
      exact Finset.disjoint_left.mp (hB_disj hij) hvi hvj
    have hW_disj : Disjoint (W_high c₁) (W_high c₂) :=
      h.2.mono (hWhi_sub c₁) (hWhi_sub c₂)
    have hUW12 : Disjoint (U_cl c₁) (W_high c₂) :=
      Finset.disjoint_sdiff.mono (hU_cl_sub c₁) ((hWhi_sub c₂).trans (hcl_valid c₂ hc₂).2)
    have hUW21 : Disjoint (W_high c₁) (U_cl c₂) :=
      (Finset.disjoint_sdiff.mono (hU_cl_sub c₂) ((hWhi_sub c₁).trans (hcl_valid c₁ hc₁).2)).symm
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hU_disj, hUW12⟩,
       Finset.disjoint_union_right.mpr ⟨hUW21, hW_disj⟩⟩
  have hGcl_pw : clusters.Pairwise (fun c₁ c₂ => Disjoint (G_cl c₁) (G_cl c₂)) := by
    refine List.Pairwise.imp_of_mem (fun {c₁ c₂} _ _ hdisj => ?_) hcl_supp_disj
    rw [disjoint_iff_forall_not_adj]
    intro u v h1 h2
    have hmem : ∀ cl : Finset (Fin k) × Finset V, (G_cl cl).Adj u v → u ∈ U_cl cl ∪ W_high cl := by
      intro cl hadj
      rcases hadj with (hH4 | hFr) | hJc
      · rw [iSup_adj] at hH4
        rcases hH4 with ⟨i, hi⟩
        rw [iSup_adj] at hi
        rcases hi with ⟨hi_mem, hu, _, _⟩
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi_mem, hu⟩)
      · exact Finset.mem_union_left _ hFr.1
      · rcases hJc.2 with ⟨hu, _⟩ | ⟨hu, _⟩
        · exact Finset.mem_union_left _ hu
        · exact Finset.mem_union_right _ hu
    exact Finset.disjoint_left.mp hdisj (hmem c₁ h1) (hmem c₂ h2)
  have hfold_eq : clusters.foldr (fun cl acc => G_cl cl ⊔ acc) ⊥ = H₄ ⊔ F_rem ⊔ J_clust := by
    ext u v
    rw [foldr_sup_adj]
    simp only [sup_adj]
    constructor
    · rintro ⟨cl, _, hcl_adj⟩
      rcases hcl_adj with (hH4 | hFr) | hJc
      · left; left
        rw [iSup_adj] at hH4
        rcases hH4 with ⟨i, hi⟩
        rw [iSup_adj] at hi
        exact hi.2.2.2
      · left; right; exact hFr.2.2
      · right; exact hJc.1
    · rintro ((hH4 | hFr) | hJc)
      · rcases hH4_in_blocks u v hH4 with ⟨i, hu, hv⟩
        obtain ⟨cl, hcl, hi_cl⟩ := hcl_cov_I i
        refine ⟨cl, hcl, Or.inl (Or.inl ?_)⟩
        rw [iSup_adj]
        refine ⟨i, ?_⟩
        rw [iSup_adj]
        exact ⟨hi_cl, hu, hv, hH4⟩
      · rcases hFrem_in_cl u v hFr with ⟨cl, hcl, hu, hv⟩
        exact ⟨cl, hcl, Or.inl (Or.inr ⟨hu, hv, hFr⟩)⟩
      · rcases hJclust_in_cl u v hJc with ⟨cl, hcl, hcases⟩
        exact ⟨cl, hcl, Or.inr ⟨hJc, hcases⟩⟩
  have hfold_dec := hasCycleEdgeDecomp_list_foldr clusters G_cl
    (fun cl => (18 + sparseDecompConst (1 / 25) 50) * ((U_cl cl).card + (W_high cl).card))
    hGcl_pw hGcl_decomp
  rw [hfold_eq] at hfold_dec
  refine hfold_dec.mono ?_
  have hsum_eq : (clusters.map (fun cl =>
      (18 + sparseDecompConst (1 / 25) 50) * ((U_cl cl).card + (W_high cl).card))).sum =
      (18 + sparseDecompConst (1 / 25) 50) *
        (clusters.map (fun cl => (U_cl cl).card + (W_high cl).card)).sum := by
    suffices ∀ l : List (Finset (Fin k) × Finset V),
        (l.map (fun cl =>
          (18 + sparseDecompConst (1 / 25) 50) * ((U_cl cl).card + (W_high cl).card))).sum =
        (18 + sparseDecompConst (1 / 25) 50) *
          (l.map (fun cl => (U_cl cl).card + (W_high cl).card)).sum from this clusters
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, ← mul_add]
  rw [hsum_eq]
  refine Nat.mul_le_mul_left _ ?_
  have hmap_eq : clusters.map (fun cl => (U_cl cl).card + (W_high cl).card) =
      clusters.map (fun cl => (U_cl cl ∪ W_high cl).card) := by
    refine List.map_congr_left fun cl hcl => ?_
    have hdisj : Disjoint (U_cl cl) (W_high cl) :=
      Finset.disjoint_sdiff.mono (hU_cl_sub cl) ((hWhi_sub cl).trans (hcl_valid cl hcl).2)
    exact (Finset.card_union_of_disjoint hdisj).symm
  rw [hmap_eq]
  exact list_sum_card_le_of_pairwise_disjoint hcl_supp_disj fun cl hcl =>
    Finset.union_subset ((hU_cl_sub cl).trans hVc_sub)
      (((hWhi_sub cl).trans (hcl_valid cl hcl).2).trans Finset.sdiff_subset)

open Classical in
/-- **Core Subgraph Decomposition (`core_subgraph_decomp`)**:
Given a high-minimum-degree core `V_core ⊆ U` (`|U| = m`, `AllLargeParamsOk m`, `|V_core| > m / 7`,
minimum internal degree `≥ c'(m) * m` in `H`), finds a small exceptional set `V_exc ⊆ V_core` of
size `≤ m / 56` and a spanning subgraph `H_cov ≤ H[V_core] ⊔ H[V_core, U \ V_core]` that covers
all edges of `H[V_core]` and all edges of `H[V_core, U \ V_core]` not incident to `V_exc`, and
decomposes into at most `(29 + sparseDecompConst (1/25) 50) * m` edge-disjoint cycles and edges. -/
theorem core_subgraph_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {V_core U : Finset V} {H : SimpleGraph V}
    (hp : AllLargeParamsOk U.card)
    (hVc_sub : V_core ⊆ U)
    (hVc_ne : V_core.Nonempty)
    (hVc_card : (U.card : ℝ) / 7 < (V_core.card : ℝ))
    (hdeg : ∀ v ∈ V_core, cPrime U.card * (U.card : ℝ) ≤ ((H.neighborFinset v ∩ V_core).card : ℝ)) :
    let W := U \ V_core
    let H_core := inducedSubgraph H (V_core : Set V)
    let J := bipSubgraph H (V_core : Set V) (W : Set V)
    ∃ (V_exc : Finset V) (H_cov : SimpleGraph V),
      (V_exc ⊆ V_core ∧ (V_exc.card : ℝ) ≤ (U.card : ℝ) / 56) ∧
      H_cov ≤ H_core ⊔ J ∧
      H_core ≤ H_cov ∧
      (∀ u v, J.Adj u v → u ∉ V_exc → v ∉ V_exc → H_cov.Adj u v) ∧
      HasCycleEdgeDecomp H_cov ((29 + sparseDecompConst (1 / 25) 50) * U.card) := by
  intro W H_core J
  set m : ℕ := U.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by have := hp.hm150; omega
    exact_mod_cast this
  have hd0_pos : 0 < dZero m := dZero_pos_of_ok hp
  have hγ0_pos : 0 < γZero m := γZero_pos_of_ok hp
  -- Step 1: Partition `V_core` into cut-dense blocks `B : Fin k → Finset V`.
  have hdeg_Vc : ∀ v ∈ V_core, cPrime m * (V_core.card : ℝ) ≤ ((H.neighborFinset v ∩ V_core).card : ℝ) := by
    intro v hv
    have hVc_le_m : (V_core.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hVc_sub)
    calc cPrime m * (V_core.card : ℝ)
        ≤ cPrime m * (m : ℝ) := mul_le_mul_of_nonneg_left hVc_le_m (le_of_lt hp.hcPrime_pos)
      _ ≤ ((H.neighborFinset v ∩ V_core).card : ℝ) := hdeg v hv
  obtain ⟨parts, hparts_ne, hparts_pd, hparts_union, hparts_card, hparts_size, hparts_deg, hparts_cd⟩ :=
    lempartcutdense hVc_ne hp.hcPrime_pos hp.hcPrime_le hd0_pos (le_refl _) hdeg_Vc
  let k : ℕ := parts.card
  let ePart : Fin k ≃ {P : Finset V // P ∈ parts} := parts.equivFin.symm
  let B : Fin k → Finset V := fun i => (ePart i).1
  have hk_pos : 0 < k := by
    have hne : parts.Nonempty := by
      obtain ⟨v, hv⟩ := hVc_ne
      rw [← hparts_union, Finset.mem_biUnion] at hv
      rcases hv with ⟨P, hP, _⟩
      exact ⟨P, hP⟩
    exact Finset.card_pos.mpr hne
  have hk_le : k ≤ kMax m := by
    unfold kMax
    apply Nat.le_floor
    have hEq : 2 / cPrime m = 2 * (log2 ((m : ℝ) + 2)) ^ 2 := by
      unfold cPrime
      field_simp
    linarith [hparts_card]
  have hB_mem : ∀ i : Fin k, B i ∈ parts := fun i => (ePart i).2
  have hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    have hne : B i ≠ B j := fun h => hij (ePart.injective (Subtype.ext h))
    exact hparts_pd (hB_mem i) (hB_mem j) hne
  have hB_union : Finset.univ.biUnion B = V_core := by
    ext v
    rw [← hparts_union, Finset.mem_biUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, _, hv⟩
      exact ⟨B i, hB_mem i, hv⟩
    · rintro ⟨P, hP, hv⟩
      refine ⟨ePart.symm ⟨P, hP⟩, Finset.mem_univ _, ?_⟩
      simpa [B] using hv
  have hVcore_le : (Finset.univ.biUnion B).card ≤ m := by
    rw [hB_union]
    exact Finset.card_le_card hVc_sub
  have hW_le : W.card ≤ m := Finset.card_le_card Finset.sdiff_subset
  have hBW_disj : Disjoint (Finset.univ.biUnion B) W := by
    rw [hB_union]
    exact Finset.disjoint_sdiff
  have hB_size : ∀ i : Fin k, nMin m ≤ ((B i).card : ℝ) := by
    intro i
    have hlt := hparts_size (B i) (hB_mem i)
    have hEq : nMin m = cPrime m * ((m : ℝ) / 7) / 2 := by
      unfold nMin cPrime
      ring
    have h1 : cPrime m * ((m : ℝ) / 7) / 2 < cPrime m * (V_core.card : ℝ) / 2 := by
      have := mul_lt_mul_of_pos_left hVc_card hp.hcPrime_pos
      linarith
    linarith
  -- Step 2: Split `H_core = H_in ⊔ F`.
  let H_in : SimpleGraph V := ⨆ i : Fin k, inducedSubgraph H (B i : Set V)
  let F : SimpleGraph V := H_core \ H_in
  have hH_in_le_core : H_in ≤ H_core := by
    intro u v huv
    rw [iSup_adj] at huv
    rcases huv with ⟨i, hu, hv, hadj⟩
    refine ⟨?_, ?_, hadj⟩
    · rw [← hB_union]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩
    · rw [← hB_union]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
  have hH_core_eq : H_in ⊔ F = H_core := sup_sdiff_cancel_right hH_in_le_core
  have hH_in_F_disj : Disjoint H_in F := disjoint_sdiff_self_right
  have hH_core_J_disj : Disjoint H_core J := by
    rw [disjoint_iff_forall_not_adj]
    intro u v h1 h2
    rcases h2.2 with ⟨_, hvW⟩ | ⟨huW, _⟩
    · exact Finset.disjoint_left.mp Finset.disjoint_sdiff h1.2.1 hvW
    · exact Finset.disjoint_left.mp Finset.disjoint_sdiff h1.1 huW
  have hH_in_adj_B : ∀ i : Fin k, ∀ u ∈ B i, ∀ v ∈ B i, H_in.Adj u v ↔ H.Adj u v := by
    intro i u hu v hv
    constructor
    · intro huv
      exact (hH_in_le_core huv).2.2
    · intro huv
      exact iSup_adj.mpr ⟨i, hu, hv, huv⟩
  have hH_in_sup_eq : (⨆ i : Fin k, inducedSubgraph H_in (B i : Set V)) = H_in := by
    ext u v
    simp only [iSup_adj, H_in]
    constructor
    · rintro ⟨i, hu, hv, huv⟩
      exact ⟨i, hu, hv, (hH_in_adj_B i u hu v hv).mp huv⟩
    · rintro ⟨i, hu, hv, huv⟩
      exact ⟨i, hu, hv, (hH_in_adj_B i u hu v hv).mpr huv⟩
  have hH_in_cd : ∀ i : Fin k, IsCutDense H_in (B i) (dZero m) := by
    intro i A hA
    have hcut_eq : cutEdges H_in A (B i \ A) = cutEdges H A (B i \ A) := by
      rw [cutEdges_eq_sum, cutEdges_eq_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      congr 1; ext b
      simp only [Finset.mem_inter, mem_neighborFinset]
      constructor
      · intro ⟨hab, hb⟩; exact ⟨(hH_in_adj_B i a (hA ha) b (Finset.sdiff_subset hb)).mp hab, hb⟩
      · intro ⟨hab, hb⟩; exact ⟨(hH_in_adj_B i a (hA ha) b (Finset.sdiff_subset hb)).mpr hab, hb⟩
    rw [hcut_eq]
    exact hparts_cd (B i) (hB_mem i) A hA
  have hH_in_deg : ∀ i : Fin k, ∀ v ∈ B i,
      γZero m * ((B i).card : ℝ) ≤ ((H_in.neighborFinset v ∩ B i).card : ℝ) := by
    intro i v hv
    have hEq : H_in.neighborFinset v ∩ B i = H.neighborFinset v ∩ B i := by
      ext w
      simp only [Finset.mem_inter, mem_neighborFinset]
      constructor
      · intro ⟨hvw, hw⟩; exact ⟨(hH_in_adj_B i v hv w hw).mp hvw, hw⟩
      · intro ⟨hvw, hw⟩; exact ⟨(hH_in_adj_B i v hv w hw).mpr hvw, hw⟩
    rw [hEq]
    exact hparts_deg (B i) (hB_mem i) v hv
  have hF_cross : ∀ u v, F.Adj u v → ∃ i j : Fin k, i ≠ j ∧ u ∈ B i ∧ v ∈ B j := by
    intro u v huv
    rw [sdiff_adj] at huv
    rcases huv with ⟨⟨huVc, hvVc, hadj⟩, hnotIn⟩
    rw [Finset.mem_coe, ← hB_union, Finset.mem_biUnion] at huVc hvVc
    rcases huVc with ⟨i, _, hui⟩
    rcases hvVc with ⟨j, _, hvj⟩
    refine ⟨i, j, ?_, hui, hvj⟩
    rintro rfl
    exact hnotIn (iSup_adj.mpr ⟨i, hui, hvj, hadj⟩)
  have hF_supp : ∀ u v, F.Adj u v → u ∈ Finset.univ.biUnion B ∧ v ∈ Finset.univ.biUnion B := by
    intro u v huv
    rw [sdiff_adj] at huv
    rw [hB_union]
    exact ⟨huv.1.1, huv.1.2.1⟩
  have hJ_supp : ∀ u v, J.Adj u v →
      (u ∈ Finset.univ.biUnion B ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ Finset.univ.biUnion B) := by
    intro u v huv
    rw [hB_union]
    exact huv.2
  -- Step 3: Top-down virtual-cut clustering.
  obtain ⟨clusters, F_light, J_away, hcl_valid, hcl_pw, hcl_cov_I, _hcl_cov_W,
      hFl_le, hJa_le, hFrem_adj, hJrem_adj, hcut_bud, hvcut_rem⟩ :=
    top_down_cut_decomp hk_pos hB_disj hBW_disj hF_supp hJ_supp (ΔCutNat m)
  let F_rem : SimpleGraph V := F \ F_light
  let J_rem : SimpleGraph V := J \ J_away
  have hF_eq : F_light ⊔ F_rem = F := sup_sdiff_cancel_right hFl_le
  have hF_disj_lr : Disjoint F_light F_rem := disjoint_sdiff_self_right
  have hJ_eq : J_away ⊔ J_rem = J := sup_sdiff_cancel_right hJa_le
  have hJ_disj_ar : Disjoint J_away J_rem := disjoint_sdiff_self_right
  -- Step 4: Filter cluster external sets `W_high cl` / `W_low cl`, define `J_low_final`, `J_clust`, `J_bad`.
  let U_cl : Finset (Fin k) × Finset V → Finset V := fun cl => cl.1.biUnion B
  let W_high : Finset (Fin k) × Finset V → Finset V := fun cl =>
    cl.2.filter (fun w => (m : ℝ) ^ ((9 : ℝ) / 10) ≤ ((J_rem.neighborFinset w ∩ U_cl cl).card : ℝ))
  let W_low : Finset (Fin k) × Finset V → Finset V := fun cl => cl.2 \ W_high cl
  let W_low_all : Finset V := clusters.toFinset.biUnion W_low
  let J_low_final : SimpleGraph V := bipSubgraph J_rem (V_core : Set V) (W_low_all : Set V)
  let J_clust : SimpleGraph V := J_rem \ J_low_final
  let J_bad : SimpleGraph V := J_away ⊔ J_low_final
  have hU_cl_sub : ∀ cl : Finset (Fin k) × Finset V, U_cl cl ⊆ V_core := by
    intro cl v hv
    rw [← hB_union]
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩
  have hW_low_all_sub : W_low_all ⊆ W := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨cl, hcl, hwl⟩
    exact (hcl_valid cl (List.mem_toFinset.mp hcl)).2 (Finset.sdiff_subset hwl)
  have hcl_eq_of_mem2 : ∀ {c₁ c₂ : Finset (Fin k) × Finset V},
      c₁ ∈ clusters → c₂ ∈ clusters → ∀ {w : V}, w ∈ c₁.2 → w ∈ c₂.2 → c₁ = c₂ := by
    intro c₁ c₂ hc₁ hc₂ w hw₁ hw₂
    exact list_pairwise_eq_of_not_rel
      (fun _ _ h => ⟨h.1.symm, h.2.symm⟩) hcl_pw hc₁ hc₂
      (fun h => Finset.disjoint_left.mp h.2 hw₁ hw₂)
  have hW_high_not_low_all : ∀ {cl : Finset (Fin k) × Finset V}, cl ∈ clusters →
      ∀ {w : V}, w ∈ W_high cl → w ∉ W_low_all := by
    intro cl hcl w hw hlow
    rcases Finset.mem_biUnion.mp hlow with ⟨cl', hcl', hwl'⟩
    have heq : cl = cl' :=
      hcl_eq_of_mem2 hcl (List.mem_toFinset.mp hcl') (Finset.filter_subset _ _ hw) (Finset.sdiff_subset hwl')
    subst heq
    exact (Finset.mem_sdiff.mp hwl').2 hw
  have hJlf_le : J_low_final ≤ J_rem := bipSubgraph_le _ _ _
  have hJrem_eq : J_low_final ⊔ J_clust = J_rem := sup_sdiff_cancel_right hJlf_le
  have hJlf_clust_disj : Disjoint J_low_final J_clust := disjoint_sdiff_self_right
  have hJa_Jlf_disj : Disjoint J_away J_low_final := hJ_disj_ar.mono_right hJlf_le
  have hJ_bad_clust_disj : Disjoint J_bad J_clust :=
    disjoint_sup_left.mpr ⟨hJ_disj_ar.mono_right sdiff_le, hJlf_clust_disj⟩
  have hJ_bad_sup_clust : J_bad ⊔ J_clust = J := by
    calc J_bad ⊔ J_clust = J_away ⊔ (J_low_final ⊔ J_clust) := sup_assoc _ _ _
      _ = J_away ⊔ J_rem := by rw [hJrem_eq]
      _ = J := hJ_eq
  have hJlf_edges : (J_low_final.edgeFinset.card : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) := by
    have hdisj_VW : Disjoint V_core W_low_all :=
      Finset.disjoint_sdiff.mono_right hW_low_all_sub
    have hbip_Jlf : ∀ u v, J_low_final.Adj u v →
        (u ∈ V_core ∧ v ∈ W_low_all) ∨ (u ∈ W_low_all ∧ v ∈ V_core) := fun _ _ h => h.2
    have hsum := bip_sum_degrees_right hdisj_VW hbip_Jlf
    rw [← hsum]
    push_cast
    calc ∑ w ∈ W_low_all, (J_low_final.degree w : ℝ)
        ≤ ∑ _w ∈ W_low_all, (m : ℝ) ^ ((9 : ℝ) / 10) := by
          refine Finset.sum_le_sum fun w hw => ?_
          rcases Finset.mem_biUnion.mp hw with ⟨cl, hcl_fin, hwl⟩
          have hcl : cl ∈ clusters := List.mem_toFinset.mp hcl_fin
          have hw_cl2 : w ∈ cl.2 := (Finset.mem_sdiff.mp hwl).1
          have hw_not_hi : w ∉ W_high cl := (Finset.mem_sdiff.mp hwl).2
          have hlt : ((J_rem.neighborFinset w ∩ U_cl cl).card : ℝ) < (m : ℝ) ^ ((9 : ℝ) / 10) := by
            by_contra hge
            push Not at hge
            exact hw_not_hi (Finset.mem_filter.mpr ⟨hw_cl2, hge⟩)
          have hdeg_le : J_low_final.degree w ≤ (J_rem.neighborFinset w ∩ U_cl cl).card := by
            rw [SimpleGraph.degree]
            refine Finset.card_le_card fun u hu => ?_
            rw [mem_neighborFinset] at hu
            have hrem : J_rem.Adj w u := hJlf_le hu
            rw [Finset.mem_inter, mem_neighborFinset]
            refine ⟨hrem, ?_⟩
            rcases (hJrem_adj w u).mp hrem with ⟨_, cl', hcl', hcases⟩
            rcases hcases with ⟨hwU, _⟩ | ⟨hwcl', huU⟩
            · exact False.elim (Finset.disjoint_left.mp Finset.disjoint_sdiff
                (hU_cl_sub cl' hwU) (hW_low_all_sub hw))
            · have heq : cl' = cl := hcl_eq_of_mem2 hcl' hcl hwcl' hw_cl2
              subst heq
              exact huU
          exact le_of_lt (lt_of_le_of_lt (Nat.cast_le.mpr hdeg_le) hlt)
      _ = (W_low_all.card : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) := by
          have hle : W_low_all.card ≤ m := le_trans (Finset.card_le_card hW_low_all_sub) hW_le
          gcongr
  have hFl_edges : F_light.edgeFinset.card ≤ EBadMax m := by
    have h1 : F_light.edgeFinset.card ≤ kMax m * ΔCutNat m := by
      have hkm : k - 1 ≤ kMax m := by omega
      calc F_light.edgeFinset.card
          ≤ F_light.edgeFinset.card + J_away.edgeFinset.card := Nat.le_add_right _ _
        _ ≤ (k - 1) * ΔCutNat m := hcut_bud
        _ ≤ kMax m * ΔCutNat m := Nat.mul_le_mul_right _ hkm
    have hreal : (F_light.edgeFinset.card : ℝ) ≤ (EBadMax m : ℝ) := by
      have h1R : (F_light.edgeFinset.card : ℝ) ≤ (kMax m : ℝ) * (ΔCutNat m : ℝ) := by exact_mod_cast h1
      have hnn : (0 : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) := by positivity
      linarith [hp.hE_light]
    exact_mod_cast hreal
  have hJbad_edges : J_bad.edgeFinset.card ≤ EBadMax m := by
    have hcard : J_bad.edgeFinset.card = J_away.edgeFinset.card + J_low_final.edgeFinset.card :=
      edgeFinset_card_sup_of_disjoint hJa_Jlf_disj
    have hJa_le_bud : J_away.edgeFinset.card ≤ kMax m * ΔCutNat m := by
      have hkm : k - 1 ≤ kMax m := by omega
      calc J_away.edgeFinset.card
          ≤ F_light.edgeFinset.card + J_away.edgeFinset.card := Nat.le_add_left _ _
        _ ≤ (k - 1) * ΔCutNat m := hcut_bud
        _ ≤ kMax m * ΔCutNat m := Nat.mul_le_mul_right _ hkm
    have hreal : (J_bad.edgeFinset.card : ℝ) ≤ (EBadMax m : ℝ) := by
      rw [hcard, Nat.cast_add]
      have hJaR : (J_away.edgeFinset.card : ℝ) ≤ (kMax m : ℝ) * (ΔCutNat m : ℝ) := by exact_mod_cast hJa_le_bud
      linarith [hJlf_edges, hp.hE_light]
    exact_mod_cast hreal
  -- Step 5: High-degree vertex sets `V_high_F`, `V_exc`, `W_high_J` and `J_bad_keep`.
  let V_high_F : Finset V := V_core.filter (fun v => ΔHi m < F_light.degree v)
  let V_exc : Finset V := V_core.filter (fun v => ΔHi m < J_bad.degree v)
  let J_bad_keep : SimpleGraph V := bipSubgraph J_bad ((V_core \ V_exc : Finset V) : Set V) (W : Set V)
  let W_high_J : Finset V := W.filter (fun w => ΔHi m < J_bad_keep.degree w)
  have hΔHi_posR : (0 : ℝ) < (ΔHi m : ℝ) := Nat.cast_pos.mpr hp.hΔHi_pos
  have hVhighF_card : (V_high_F.card : ℝ) ≤ 3 * (m : ℝ) ^ ((197 : ℝ) / 200) := by
    have hmul : V_high_F.card * ΔHi m ≤ 2 * EBadMax m := by
      calc V_high_F.card * ΔHi m
          ≤ ∑ v ∈ V_core, F_light.degree v := filter_high_deg_card_mul_le F_light V_core (ΔHi m)
        _ ≤ ∑ v : V, F_light.degree v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = 2 * F_light.edgeFinset.card := SimpleGraph.sum_degrees_eq_twice_card_edges F_light
        _ ≤ 2 * EBadMax m := Nat.mul_le_mul_left 2 hFl_edges
    have hmulR : (V_high_F.card : ℝ) * (ΔHi m : ℝ) ≤ 2 * (EBadMax m : ℝ) := by exact_mod_cast hmul
    have hdiv : (V_high_F.card : ℝ) ≤ 2 * (EBadMax m : ℝ) / (ΔHi m : ℝ) :=
      (le_div_iff₀ hΔHi_posR).mpr hmulR
    exact le_trans hdiv hp.hVhighF
  have hJbad_bip : ∀ u v, J_bad.Adj u v → (u ∈ V_core ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ V_core) := by
    intro u v huv
    have hJ : J.Adj u v := by
      rw [← hJ_bad_sup_clust]
      exact Or.inl huv
    exact hJ.2
  have hVexc_card_rpow : (V_exc.card : ℝ) ≤ 3 * (m : ℝ) ^ ((197 : ℝ) / 200) := by
    have hmul : V_exc.card * ΔHi m ≤ 2 * EBadMax m := by
      calc V_exc.card * ΔHi m
          ≤ ∑ v ∈ V_core, J_bad.degree v := filter_high_deg_card_mul_le J_bad V_core (ΔHi m)
        _ = J_bad.edgeFinset.card := bip_sum_degrees_left Finset.disjoint_sdiff hJbad_bip
        _ ≤ EBadMax m := hJbad_edges
        _ ≤ 2 * EBadMax m := by omega
    have hmulR : (V_exc.card : ℝ) * (ΔHi m : ℝ) ≤ 2 * (EBadMax m : ℝ) := by exact_mod_cast hmul
    exact le_trans ((le_div_iff₀ hΔHi_posR).mpr hmulR) hp.hVhighF
  have hVexc_le56 : (V_exc.card : ℝ) ≤ (m : ℝ) / 56 := le_trans hVexc_card_rpow hp.hVexc_small
  have hJbk_le_Jbad : J_bad_keep ≤ J_bad := bipSubgraph_le _ _ _
  have hJbk_edges : J_bad_keep.edgeFinset.card ≤ EBadMax m :=
    le_trans (edgeFinset_card_le_of_le hJbk_le_Jbad) hJbad_edges
  have hJbk_bip : ∀ u v, J_bad_keep.Adj u v → (u ∈ V_core ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ V_core) :=
    fun u v h => hJbad_bip u v (hJbk_le_Jbad h)
  have hJbk_deg_core : ∀ v ∈ V_core, J_bad_keep.degree v ≤ ΔHi m := by
    intro v hv
    by_cases hvE : v ∈ V_exc
    · have h0 : J_bad_keep.degree v = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [mem_neighborFinset] at hw
        rcases hw.2 with ⟨hvS, _⟩ | ⟨hvW, _⟩
        · exact (Finset.mem_sdiff.mp hvS).2 hvE
        · exact Finset.disjoint_left.mp Finset.disjoint_sdiff hv hvW
      omega
    · have hle : J_bad.degree v ≤ ΔHi m := by
        by_contra hgt
        push Not at hgt
        exact hvE (Finset.mem_filter.mpr ⟨hv, hgt⟩)
      exact le_trans (degree_le_of_le hJbk_le_Jbad v) hle
  have hWhighJ_card : (W_high_J.card : ℝ) ≤ 3 * (m : ℝ) ^ ((197 : ℝ) / 200) := by
    have hmul : W_high_J.card * ΔHi m ≤ 2 * EBadMax m := by
      calc W_high_J.card * ΔHi m
          ≤ ∑ w ∈ W, J_bad_keep.degree w := filter_high_deg_card_mul_le J_bad_keep W (ΔHi m)
        _ = J_bad_keep.edgeFinset.card := bip_sum_degrees_right Finset.disjoint_sdiff hJbk_bip
        _ ≤ EBadMax m := hJbk_edges
        _ ≤ 2 * EBadMax m := by omega
    have hmulR : (W_high_J.card : ℝ) * (ΔHi m : ℝ) ≤ 2 * (EBadMax m : ℝ) := by exact_mod_cast hmul
    exact le_trans ((le_div_iff₀ hΔHi_posR).mpr hmulR) hp.hVhighF
  -- Step 6: Split `F_light = F_high ⊔ F_low` and `J_bad_keep = J_highW ⊔ J_low`.
  let F_high : SimpleGraph V :=
    { Adj := fun u v => F_light.Adj u v ∧ (u ∈ V_high_F ∨ v ∈ V_high_F)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless.irrefl := fun _ h => F_light.loopless.irrefl _ h.1 }
  let F_low : SimpleGraph V := F_light \ F_high
  have hFhigh_le : F_high ≤ F_light := fun _ _ h => h.1
  have hFlight_eq : F_high ⊔ F_low = F_light := sup_sdiff_cancel_right hFhigh_le
  have hFhl_disj : Disjoint F_high F_low := disjoint_sdiff_self_right
  let X_F : Fin k → Finset V := fun i => V_high_F \ B i
  let F_high_i : Fin k → SimpleGraph V := fun i =>
    { Adj := fun u v => F_high.Adj u v ∧
        ((u ∈ B i ∧ v ∈ X_F i ∧ (u ∈ V_high_F → ∀ j : Fin k, v ∈ B j → i ≤ j)) ∨
         (v ∈ B i ∧ u ∈ X_F i ∧ (v ∈ V_high_F → ∀ j : Fin k, u ∈ B j → i ≤ j)))
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless.irrefl := fun _ h => F_high.loopless.irrefl _ h.1 }
  have hFhigh_eq_sup : (⨆ i : Fin k, F_high_i i) = F_high := by
    ext u v
    rw [iSup_adj]
    constructor
    · rintro ⟨i, hi⟩; exact hi.1
    · intro huv
      rcases hF_cross u v (hFl_le huv.1) with ⟨i, j, hij, hui, hvj⟩
      have hv_not_i : v ∉ B i := fun h => Finset.disjoint_left.mp (hB_disj hij) h hvj
      have hu_not_j : u ∉ B j := fun h => Finset.disjoint_left.mp (hB_disj hij) hui h
      have huniq_v : ∀ j' : Fin k, v ∈ B j' → j' = j := fun j' hj' => by
        by_contra hne; exact Finset.disjoint_left.mp (hB_disj hne) hj' hvj
      have huniq_u : ∀ i' : Fin k, u ∈ B i' → i' = i := fun i' hi' => by
        by_contra hne; exact Finset.disjoint_left.mp (hB_disj hne) hi' hui
      by_cases huH : u ∈ V_high_F
      · by_cases hvH : v ∈ V_high_F
        · rcases le_total i j with hle | hle
          · refine ⟨i, huv, Or.inl ⟨hui, Finset.mem_sdiff.mpr ⟨hvH, hv_not_i⟩, fun _ j' hj' => ?_⟩⟩
            rw [huniq_v j' hj']; exact hle
          · refine ⟨j, huv, Or.inr ⟨hvj, Finset.mem_sdiff.mpr ⟨huH, hu_not_j⟩, fun _ i' hi' => ?_⟩⟩
            rw [huniq_u i' hi']; exact hle
        · exact ⟨j, huv, Or.inr ⟨hvj, Finset.mem_sdiff.mpr ⟨huH, hu_not_j⟩, fun h => False.elim (hvH h)⟩⟩
      · have hvH : v ∈ V_high_F := huv.2.resolve_left huH
        exact ⟨i, huv, Or.inl ⟨hui, Finset.mem_sdiff.mpr ⟨hvH, hv_not_i⟩, fun h => False.elim (huH h)⟩⟩
  have hFhigh_i_disj : Pairwise (fun i₁ i₂ => Disjoint (F_high_i i₁) (F_high_i i₂)) := by
    intro i₁ i₂ hne
    rw [disjoint_iff_forall_not_adj]
    intro u v h1 h2
    rcases h1 with ⟨_, ⟨hu1, hvX1, hord1⟩ | ⟨hv1, huX1, hord1⟩⟩ <;>
      rcases h2 with ⟨_, ⟨hu2, hvX2, hord2⟩ | ⟨hv2, huX2, hord2⟩⟩
    · exact Finset.disjoint_left.mp (hB_disj hne) hu1 hu2
    · have hle1 : i₁ ≤ i₂ := hord1 (Finset.mem_sdiff.mp huX2).1 i₂ hv2
      have hle2 : i₂ ≤ i₁ := hord2 (Finset.mem_sdiff.mp hvX1).1 i₁ hu1
      exact hne (le_antisymm hle1 hle2)
    · have hle1 : i₁ ≤ i₂ := hord1 (Finset.mem_sdiff.mp hvX2).1 i₂ hu2
      have hle2 : i₂ ≤ i₁ := hord2 (Finset.mem_sdiff.mp huX1).1 i₁ hv1
      exact hne (le_antisymm hle1 hle2)
    · exact Finset.disjoint_left.mp (hB_disj hne) hv1 hv2
  let J_highW : SimpleGraph V := bipSubgraph J_bad_keep (V_core : Set V) (W_high_J : Set V)
  let J_low : SimpleGraph V := J_bad_keep \ J_highW
  have hJhighW_le : J_highW ≤ J_bad_keep := bipSubgraph_le _ _ _
  have hJbk_eq : J_highW ⊔ J_low = J_bad_keep := sup_sdiff_cancel_right hJhighW_le
  have hJhl_disj : Disjoint J_highW J_low := disjoint_sdiff_self_right
  let J_highW_i : Fin k → SimpleGraph V := fun i => bipSubgraph J_highW (B i : Set V) (W_high_J : Set V)
  have hJhighW_eq_sup : (⨆ i : Fin k, J_highW_i i) = J_highW := by
    ext u v
    rw [iSup_adj]
    constructor
    · rintro ⟨i, hi⟩; exact hi.1
    · intro huv
      rcases huv.2 with ⟨huVc, hvW⟩ | ⟨huW, hvVc⟩
      · rw [Finset.mem_coe, ← hB_union, Finset.mem_biUnion] at huVc
        rcases huVc with ⟨i, _, hui⟩
        exact ⟨i, huv, Or.inl ⟨hui, hvW⟩⟩
      · rw [Finset.mem_coe, ← hB_union, Finset.mem_biUnion] at hvVc
        rcases hvVc with ⟨i, _, hvi⟩
        exact ⟨i, huv, Or.inr ⟨huW, hvi⟩⟩
  have hJhighW_i_disj : Pairwise (fun i₁ i₂ => Disjoint (J_highW_i i₁) (J_highW_i i₂)) := by
    intro i₁ i₂ hne
    rw [disjoint_iff_forall_not_adj]
    intro u v h1 h2
    have hdisjW : ∀ i : Fin k, Disjoint (B i) W_high_J := fun i =>
      hBW_disj.mono (Finset.subset_biUnion_of_mem B (Finset.mem_univ i)) (Finset.filter_subset _ _)
    rcases h1.2 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases h2.2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
    · exact Finset.disjoint_left.mp (hB_disj hne) hu1 hu2
    · exact Finset.disjoint_left.mp (hdisjW i₁) hu1 hu2
    · exact Finset.disjoint_left.mp (hdisjW i₂) hu2 hu1
    · exact Finset.disjoint_left.mp (hB_disj hne) hv1 hv2
  -- Step 7: Run the 4 sequential cleanup steps on `H_in`.
  -- Step 7.1: `cleanup_step_two_split` on `H_in` and `F_high_i`.
  have hFhigh_disj_Hin : ∀ i : Fin k,
      Disjoint (F_high_i i) (⨆ j : Fin k, inducedSubgraph H_in (B j : Set V)) := by
    intro i
    rw [hH_in_sup_eq]
    have hleF : F_high_i i ≤ F := fun _ _ h => hFl_le (hFhigh_le h.1)
    exact hH_in_F_disj.symm.mono_left hleF
  obtain ⟨H_used_1, hHu1_le_sup, hdec1, hcd1, hdeg1⟩ :=
    cleanup_step_two_split (F_i := F_high_i) (X_i := fun i => V_high_F \ B i)
      hp hB_disj (by linarith) (le_refl _) (by linarith) (le_refl _)
      hp.hfail_2split_1 hk_le hVcore_le hB_size hH_in_cd hH_in_deg
      (fun i => Finset.disjoint_sdiff) (fun i _ _ h => h.2.elim (fun x => Or.inl ⟨x.1, x.2.1⟩)
        (fun x => Or.inr ⟨x.2.1, x.1⟩))
      hFhigh_i_disj hFhigh_disj_Hin
      (fun i => le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) hVhighF_card)
  rw [hFhigh_eq_sup] at hdec1
  rw [hH_in_sup_eq] at hHu1_le_sup
  let H₁ : SimpleGraph V := H_in \ H_used_1
  have hcd1' : ∀ i : Fin k, IsCutDense H₁ (B i) ((7 / 8 : ℝ) * dZero m) := by
    intro i
    have heq : dZero m - (1 / 8 : ℝ) * dZero m = (7 / 8 : ℝ) * dZero m := by ring
    have h := hcd1 i
    rwa [heq] at h
  have hdeg1' : ∀ i : Fin k, ∀ v ∈ B i,
      ((15 / 16 : ℝ) * γZero m) * ((B i).card : ℝ) ≤ ((H₁.neighborFinset v ∩ B i).card : ℝ) := by
    intro i v hv
    have heq : γZero m - (1 / 16 : ℝ) * γZero m = (15 / 16 : ℝ) * γZero m := by ring
    have h := hdeg1 i v hv
    rwa [heq] at h
  -- Step 7.2: `cleanup_step_two_split` on `H₁` and `J_highW_i`.
  have hJhighW_disj_H1 : ∀ i : Fin k,
      Disjoint (J_highW_i i) (⨆ j : Fin k, inducedSubgraph H₁ (B j : Set V)) := by
    intro i
    have hleJ : J_highW_i i ≤ J := fun _ _ h => by
      rw [← hJ_bad_sup_clust]
      exact Or.inl (hJbk_le_Jbad (hJhighW_le h.1))
    have hleCore : (⨆ j : Fin k, inducedSubgraph H₁ (B j : Set V)) ≤ H_core := by
      intro u v huv
      rw [iSup_adj] at huv
      rcases huv with ⟨j, _, _, hj⟩
      exact hH_in_le_core ((sdiff_le : H₁ ≤ H_in) hj)
    exact hH_core_J_disj.symm.mono hleJ hleCore
  obtain ⟨H_used_2, hHu2_le_sup, hdec2, hcd2, hdeg2⟩ :=
    cleanup_step_two_split (F_i := J_highW_i) (X_i := fun _ => W_high_J)
      hp hB_disj (le_refl _) (by linarith) (le_refl _) (by linarith)
      hp.hfail_2split_2 hk_le hVcore_le hB_size hcd1' (fun i v hv => by convert hdeg1' i v hv)
      (fun i => hBW_disj.mono (Finset.subset_biUnion_of_mem B (Finset.mem_univ i))
        (Finset.filter_subset _ _))
      (fun _ _ _ h => h.2) hJhighW_i_disj hJhighW_disj_H1 (fun _ => hWhighJ_card)
  rw [hJhighW_eq_sup] at hdec2
  have hHu2_le_H1 : H_used_2 ≤ H₁ := fun _ _ h => by
    have h1 := hHu2_le_sup h
    rw [iSup_adj] at h1
    rcases h1 with ⟨i, hi⟩
    exact hi.2.2
  let H₂ : SimpleGraph V := H₁ \ H_used_2
  have hcd2' : ∀ i : Fin k, IsCutDense H₂ (B i) ((6 / 8 : ℝ) * dZero m) := by
    intro i
    have heq : (7 / 8 : ℝ) * dZero m - (1 / 8 : ℝ) * dZero m = (6 / 8 : ℝ) * dZero m := by ring
    have h := hcd2 i
    rwa [heq] at h
  have hdeg2' : ∀ i : Fin k, ∀ v ∈ B i,
      ((14 / 16 : ℝ) * γZero m) * ((B i).card : ℝ) ≤ ((H₂.neighborFinset v ∩ B i).card : ℝ) := by
    intro i v hv
    have heq : (15 / 16 : ℝ) * γZero m - (1 / 16 : ℝ) * γZero m = (14 / 16 : ℝ) * γZero m := by ring
    have h := hdeg2 i v hv
    rw [heq] at h
    convert h
  -- Step 7.3: `cleanup_step_cross_block` on `H₂` and `F_low`.
  have hFlow_cross : ∀ u v, F_low.Adj u v → ∃ i j : Fin k, i ≠ j ∧ u ∈ B i ∧ v ∈ B j :=
    fun u v h => hF_cross u v (hFl_le ((sdiff_le : F_low ≤ F_light) h))
  have hFlow_deg : ∀ v : V, F_low.degree v ≤ ΔHi m := by
    intro v
    by_cases hvH : v ∈ V_high_F
    · have h0 : F_low.degree v = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [mem_neighborFinset, sdiff_adj] at hw
        exact hw.2 ⟨hw.1, Or.inl hvH⟩
      omega
    · by_cases hvC : v ∈ V_core
      · have hle : F_light.degree v ≤ ΔHi m := by
          by_contra hgt
          push Not at hgt
          exact hvH (Finset.mem_filter.mpr ⟨hvC, hgt⟩)
        exact le_trans (degree_le_of_le sdiff_le v) hle
      · have h0 : F_low.degree v = 0 := by
          rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rw [mem_neighborFinset] at hw
          have h1 := hF_supp v w (hFl_le ((sdiff_le : F_low ≤ F_light) hw))
          rw [hB_union] at h1
          exact hvC h1.1
        omega
  have hFlow_edges : F_low.edgeFinset.card ≤ EBadMax m :=
    le_trans (edgeFinset_card_le_of_le sdiff_le) hFl_edges
  obtain ⟨H_used_3, hHu3_le_sup, hdec3, hcd3, hdeg3⟩ :=
    cleanup_step_cross_block hp hB_disj hk_le hB_size hcd2'
      (fun i v hv => by convert hdeg2' i v hv)
      hFlow_cross (fun v => by convert hFlow_deg v) (by convert hFlow_edges)
  have hHu3_le_H2 : H_used_3 ≤ H₂ := fun _ _ h => by
    have h1 := hHu3_le_sup h
    rw [iSup_adj] at h1
    rcases h1 with ⟨i, hi⟩
    exact hi.2.2
  let H₃ : SimpleGraph V := H₂ \ H_used_3
  -- Step 7.4: `cleanup_step_bipartite` on `H₃` and `J_low`.
  have hJlow_bip : ∀ u v, J_low.Adj u v →
      (u ∈ Finset.univ.biUnion B ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ Finset.univ.biUnion B) := by
    intro u v h
    rw [hB_union]
    exact hJbk_bip u v ((sdiff_le : J_low ≤ J_bad_keep) h)
  have hJlow_deg_core : ∀ v ∈ Finset.univ.biUnion B, J_low.degree v ≤ ΔHi m := by
    intro v hv
    rw [hB_union] at hv
    exact le_trans (degree_le_of_le sdiff_le v) (hJbk_deg_core v hv)
  have hJlow_deg_W : ∀ w ∈ W, J_low.degree w ≤ ΔHi m := by
    intro w hw
    by_cases hwH : w ∈ W_high_J
    · have h0 : J_low.degree w = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        rw [mem_neighborFinset, sdiff_adj] at hu
        apply hu.2
        refine ⟨hu.1, ?_⟩
        rcases hJbk_bip w u hu.1 with ⟨hwC, _⟩ | ⟨_, huC⟩
        · exact False.elim (Finset.disjoint_left.mp Finset.disjoint_sdiff hwC hw)
        · exact Or.inr ⟨hwH, huC⟩
      omega
    · have hle : J_bad_keep.degree w ≤ ΔHi m := by
        by_contra hgt
        push Not at hgt
        exact hwH (Finset.mem_filter.mpr ⟨hw, hgt⟩)
      exact le_trans (degree_le_of_le sdiff_le w) hle
  have hJlow_edges : J_low.edgeFinset.card ≤ EBadMax m :=
    le_trans (edgeFinset_card_le_of_le sdiff_le) hJbk_edges
  obtain ⟨H_used_4, hHu4_le_sup, hdec4, hcd4, hdeg4⟩ :=
    cleanup_step_bipartite hp hB_disj hBW_disj hk_le hW_le hB_size hcd3
      (fun i v hv => by convert hdeg3 i v hv)
      hJlow_bip (fun v hv => by convert hJlow_deg_core v hv)
      (fun w hw => by convert hJlow_deg_W w hw) (by convert hJlow_edges)
  have hHu4_le_H3 : H_used_4 ≤ H₃ := fun _ _ h => by
    have h1 := hHu4_le_sup h
    rw [iSup_adj] at h1
    rcases h1 with ⟨i, hi⟩
    exact hi.2.2
  let H₄ : SimpleGraph V := H₃ \ H_used_4
  -- Step 8: Decompose each cluster `(cl.1, W_high cl)` via `core_decompose_clusters`.
  have hH4_le_Hin : H₄ ≤ H_in :=
    le_trans sdiff_le (le_trans sdiff_le (le_trans sdiff_le sdiff_le))
  have hH4_in_blocks : ∀ u v, H₄.Adj u v → ∃ i : Fin k, u ∈ B i ∧ v ∈ B i := by
    intro u v hH4
    have hHin : H_in.Adj u v := hH4_le_Hin hH4
    rw [iSup_adj] at hHin
    rcases hHin with ⟨i, hu, hv, _⟩
    exact ⟨i, hu, hv⟩
  have hFrem_in_cl : ∀ u v, F_rem.Adj u v →
      ∃ cl ∈ clusters, u ∈ cl.1.biUnion B ∧ v ∈ cl.1.biUnion B :=
    fun u v h => (hFrem_adj u v).mp h |>.2
  have hJrem_bip : ∀ u v, J_rem.Adj u v → (u ∈ V_core ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ V_core) :=
    fun u v h => ((sdiff_le : J_rem ≤ J) h).2
  have hWhi_def : ∀ cl w, w ∈ W_high cl ↔
      w ∈ cl.2 ∧ (m : ℝ) ^ ((9 : ℝ) / 10) ≤ ((J_rem.neighborFinset w ∩ cl.1.biUnion B).card : ℝ) := by
    intro cl w
    simp only [W_high, U_cl, Finset.mem_filter]
  have hJclust_of_hi : ∀ cl ∈ clusters, ∀ w ∈ W_high cl, ∀ u ∈ cl.1.biUnion B,
      J_rem.Adj w u → J_clust.Adj w u := by
    intro cl hcl w hw u _ hadj
    refine ⟨hadj, fun hlow => ?_⟩
    have hw_not := hW_high_not_low_all hcl hw
    rcases hlow.2 with ⟨hwV, _⟩ | ⟨hwL, _⟩
    · exact Finset.disjoint_left.mp Finset.disjoint_sdiff hwV
        ((hcl_valid cl hcl).2 (Finset.filter_subset _ _ hw))
    · exact hw_not hwL
  have hJclust_in_cl : ∀ u v, J_clust.Adj u v →
      ∃ cl ∈ clusters, (u ∈ cl.1.biUnion B ∧ v ∈ W_high cl) ∨ (u ∈ W_high cl ∧ v ∈ cl.1.biUnion B) := by
    intro u v hJc
    rw [sdiff_adj] at hJc
    rcases hJc with ⟨hJrem, hnot_low⟩
    rcases (hJrem_adj u v).mp hJrem with ⟨_, cl, hcl, ⟨huU, hv2⟩ | ⟨hu2, hvU⟩⟩
    · refine ⟨cl, hcl, Or.inl ⟨huU, ?_⟩⟩
      by_contra hv_not
      have hv_low : v ∈ W_low_all :=
        Finset.mem_biUnion.mpr ⟨cl, List.mem_toFinset.mpr hcl, Finset.mem_sdiff.mpr ⟨hv2, hv_not⟩⟩
      exact hnot_low ⟨hJrem, Or.inl ⟨hU_cl_sub cl huU, hv_low⟩⟩
    · refine ⟨cl, hcl, Or.inr ⟨?_, hvU⟩⟩
      by_contra hu_not
      have hu_low : u ∈ W_low_all :=
        Finset.mem_biUnion.mpr ⟨cl, List.mem_toFinset.mpr hcl, Finset.mem_sdiff.mpr ⟨hu2, hu_not⟩⟩
      exact hnot_low ⟨hJrem, Or.inr ⟨hu_low, hU_cl_sub cl hvU⟩⟩
  have hdec5 : HasCycleEdgeDecomp (H₄ ⊔ F_rem ⊔ J_clust)
      ((18 + sparseDecompConst (1 / 25) 50) * m) :=
    core_decompose_clusters hp hVc_sub hB_disj hB_union hk_le hB_size hcl_valid hcl_pw hcl_cov_I
      hH4_in_blocks hcd4 (fun i v hv => by convert hdeg4 i v hv) hFrem_in_cl hJrem_bip
      (fun cl w => by convert hWhi_def cl w) hJclust_of_hi hJclust_in_cl hvcut_rem
  -- Step 9: Combine all 5 pairwise-disjoint pieces into `H_cov`.
  let P₁ : SimpleGraph V := F_high ⊔ H_used_1
  let P₂ : SimpleGraph V := J_highW ⊔ H_used_2
  let P₃ : SimpleGraph V := F_low ⊔ H_used_3
  let P₄ : SimpleGraph V := J_low ⊔ H_used_4
  let P₅ : SimpleGraph V := H₄ ⊔ F_rem ⊔ J_clust
  let H_cov : SimpleGraph V := P₁ ⊔ P₂ ⊔ P₃ ⊔ P₄ ⊔ P₅
  -- Pairwise disjointness helpers among the atomic pieces.
  have hHin_J_disj : Disjoint H_in J := hH_core_J_disj.mono_left hH_in_le_core
  have hF_J_disj : Disjoint F J := hH_core_J_disj.mono_left sdiff_le
  have hHu1_H1_disj : Disjoint H_used_1 H₁ := disjoint_sdiff_self_right
  have hHu2_H2_disj : Disjoint H_used_2 H₂ := disjoint_sdiff_self_right
  have hHu3_H3_disj : Disjoint H_used_3 H₃ := disjoint_sdiff_self_right
  have hHu4_H4_disj : Disjoint H_used_4 H₄ := disjoint_sdiff_self_right
  have hH1_le_Hin : H₁ ≤ H_in := sdiff_le
  have hH2_le_H1 : H₂ ≤ H₁ := sdiff_le
  have hH3_le_H2 : H₃ ≤ H₂ := sdiff_le
  have hH4_le_H3 : H₄ ≤ H₃ := sdiff_le
  have hHu2_le_Hin : H_used_2 ≤ H_in := le_trans hHu2_le_H1 hH1_le_Hin
  have hHu3_le_H1 : H_used_3 ≤ H₁ := le_trans hHu3_le_H2 hH2_le_H1
  have hHu3_le_Hin : H_used_3 ≤ H_in := le_trans hHu3_le_H1 hH1_le_Hin
  have hHu4_le_H2 : H_used_4 ≤ H₂ := le_trans hHu4_le_H3 hH3_le_H2
  have hHu4_le_H1 : H_used_4 ≤ H₁ := le_trans hHu4_le_H2 hH2_le_H1
  have hHu4_le_Hin : H_used_4 ≤ H_in := le_trans hHu4_le_H1 hH1_le_Hin
  have hH4_le_H2 : H₄ ≤ H₂ := le_trans hH4_le_H3 hH3_le_H2
  have hH4_le_H1 : H₄ ≤ H₁ := le_trans hH4_le_H2 hH2_le_H1
  have hFhigh_le_F : F_high ≤ F := le_trans hFhigh_le hFl_le
  have hFlow_le_F : F_low ≤ F := le_trans sdiff_le hFl_le
  have hFrem_le_F : F_rem ≤ F := sdiff_le
  have hJhighW_le_Jbad : J_highW ≤ J_bad := le_trans hJhighW_le hJbk_le_Jbad
  have hJlow_le_Jbad : J_low ≤ J_bad := le_trans sdiff_le hJbk_le_Jbad
  have hJhighW_le_J : J_highW ≤ J := fun _ _ h => by rw [← hJ_bad_sup_clust]; exact Or.inl (hJhighW_le_Jbad h)
  have hJlow_le_J : J_low ≤ J := fun _ _ h => by rw [← hJ_bad_sup_clust]; exact Or.inl (hJlow_le_Jbad h)
  have hJclust_le_J : J_clust ≤ J := fun _ _ h => by rw [← hJ_bad_sup_clust]; exact Or.inr h
  have hP12 : Disjoint P₁ P₂ :=
    disjoint_sup_left.mpr
      ⟨disjoint_sup_right.mpr ⟨hF_J_disj.mono hFhigh_le_F hJhighW_le_J,
          hH_in_F_disj.symm.mono hFhigh_le_F hHu2_le_Hin⟩,
       disjoint_sup_right.mpr ⟨hHin_J_disj.mono hHu1_le_sup hJhighW_le_J,
          hHu1_H1_disj.mono_right hHu2_le_H1⟩⟩
  have hP12_3 : Disjoint (P₁ ⊔ P₂) P₃ :=
    disjoint_sup_left.mpr
      ⟨disjoint_sup_left.mpr
        ⟨disjoint_sup_right.mpr ⟨hFhl_disj, hH_in_F_disj.symm.mono hFhigh_le_F hHu3_le_Hin⟩,
         disjoint_sup_right.mpr ⟨hH_in_F_disj.mono hHu1_le_sup hFlow_le_F,
            hHu1_H1_disj.mono_right hHu3_le_H1⟩⟩,
       disjoint_sup_left.mpr
        ⟨disjoint_sup_right.mpr ⟨hF_J_disj.symm.mono hJhighW_le_J hFlow_le_F,
            hHin_J_disj.symm.mono hJhighW_le_J hHu3_le_Hin⟩,
         disjoint_sup_right.mpr ⟨hH_in_F_disj.mono hHu2_le_Hin hFlow_le_F,
            hHu2_H2_disj.mono_right hHu3_le_H2⟩⟩⟩
  have hP123_4 : Disjoint (P₁ ⊔ P₂ ⊔ P₃) P₄ :=
    disjoint_sup_left.mpr
      ⟨disjoint_sup_left.mpr
        ⟨disjoint_sup_left.mpr
          ⟨disjoint_sup_right.mpr ⟨hF_J_disj.mono hFhigh_le_F hJlow_le_J,
              hH_in_F_disj.symm.mono hFhigh_le_F hHu4_le_Hin⟩,
           disjoint_sup_right.mpr ⟨hHin_J_disj.mono hHu1_le_sup hJlow_le_J,
              hHu1_H1_disj.mono_right hHu4_le_H1⟩⟩,
         disjoint_sup_left.mpr
          ⟨disjoint_sup_right.mpr ⟨hJhl_disj, hHin_J_disj.symm.mono hJhighW_le_J hHu4_le_Hin⟩,
           disjoint_sup_right.mpr ⟨hHin_J_disj.mono hHu2_le_Hin hJlow_le_J,
              hHu2_H2_disj.mono_right hHu4_le_H2⟩⟩⟩,
       disjoint_sup_left.mpr
        ⟨disjoint_sup_right.mpr ⟨hF_J_disj.mono hFlow_le_F hJlow_le_J,
            hH_in_F_disj.symm.mono hFlow_le_F hHu4_le_Hin⟩,
         disjoint_sup_right.mpr ⟨hHin_J_disj.mono hHu3_le_Hin hJlow_le_J,
            hHu3_H3_disj.mono_right hHu4_le_H3⟩⟩⟩
  have hP1234_5 : Disjoint (P₁ ⊔ P₂ ⊔ P₃ ⊔ P₄) P₅ := by
    have hdisj_P5 : ∀ X : SimpleGraph V,
        Disjoint X H₄ → Disjoint X F_rem → Disjoint X J_clust → Disjoint X P₅ :=
      fun _ h1 h2 h3 => disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr ⟨h1, h2⟩, h3⟩
    refine disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact disjoint_sup_left.mpr
        ⟨hdisj_P5 _ (hH_in_F_disj.symm.mono hFhigh_le_F hH4_le_Hin)
            (hF_disj_lr.mono_left hFhigh_le) (hF_J_disj.mono hFhigh_le_F hJclust_le_J),
         hdisj_P5 _ (hHu1_H1_disj.mono_right hH4_le_H1)
            (hH_in_F_disj.mono hHu1_le_sup hFrem_le_F) (hHin_J_disj.mono hHu1_le_sup hJclust_le_J)⟩
    · exact disjoint_sup_left.mpr
        ⟨hdisj_P5 _ (hHin_J_disj.symm.mono hJhighW_le_J hH4_le_Hin)
            (hF_J_disj.symm.mono hJhighW_le_J hFrem_le_F) (hJ_bad_clust_disj.mono_left hJhighW_le_Jbad),
         hdisj_P5 _ (hHu2_H2_disj.mono_right hH4_le_H2)
            (hH_in_F_disj.mono hHu2_le_Hin hFrem_le_F) (hHin_J_disj.mono hHu2_le_Hin hJclust_le_J)⟩
    · exact disjoint_sup_left.mpr
        ⟨hdisj_P5 _ (hH_in_F_disj.symm.mono hFlow_le_F hH4_le_Hin)
            (hF_disj_lr.mono_left sdiff_le) (hF_J_disj.mono hFlow_le_F hJclust_le_J),
         hdisj_P5 _ (hHu3_H3_disj.mono_right hH4_le_H3)
            (hH_in_F_disj.mono hHu3_le_Hin hFrem_le_F) (hHin_J_disj.mono hHu3_le_Hin hJclust_le_J)⟩
    · exact disjoint_sup_left.mpr
        ⟨hdisj_P5 _ (hHin_J_disj.symm.mono hJlow_le_J hH4_le_Hin)
            (hF_J_disj.symm.mono hJlow_le_J hFrem_le_F) (hJ_bad_clust_disj.mono_left hJlow_le_Jbad),
         hdisj_P5 _ hHu4_H4_disj
            (hH_in_F_disj.mono hHu4_le_Hin hFrem_le_F) (hHin_J_disj.mono hHu4_le_Hin hJclust_le_J)⟩
  have hHcov_dec : HasCycleEdgeDecomp H_cov ((29 + sparseDecompConst (1 / 25) 50) * m) := by
    have htot := hasCycleEdgeDecomp_sup hP1234_5
      (hasCycleEdgeDecomp_sup hP123_4
        (hasCycleEdgeDecomp_sup hP12_3
          (hasCycleEdgeDecomp_sup hP12 hdec1 hdec2) hdec3) hdec4) hdec5
    refine htot.mono ?_
    have hmul : 4 * m + 4 * m + m + 2 * m + (18 + sparseDecompConst (1 / 25) 50) * m =
        (29 + sparseDecompConst (1 / 25) 50) * m := by ring
    exact le_of_eq hmul
  -- Verify `H_cov = H_core ⊔ J_clust ⊔ J_bad_keep` properties.
  have hHin_sup : H_used_1 ⊔ H_used_2 ⊔ H_used_3 ⊔ H_used_4 ⊔ H₄ = H_in := by
    have h4 : H_used_4 ⊔ H₄ = H₃ := sup_sdiff_cancel_right hHu4_le_H3
    have h3 : H_used_3 ⊔ H₃ = H₂ := sup_sdiff_cancel_right hHu3_le_H2
    have h2 : H_used_2 ⊔ H₂ = H₁ := sup_sdiff_cancel_right hHu2_le_H1
    have h1 : H_used_1 ⊔ H₁ = H_in := sup_sdiff_cancel_right hHu1_le_sup
    rw [sup_assoc, h4, sup_assoc, h3, sup_assoc, h2, h1]
  have hHcov_le : H_cov ≤ H_core ⊔ J := by
    refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_
    · exact sup_le (le_trans hFhigh_le_F (le_trans sdiff_le le_sup_left))
        (le_trans hHu1_le_sup (le_trans hH_in_le_core le_sup_left))
    · exact sup_le (le_trans hJhighW_le_J le_sup_right)
        (le_trans hHu2_le_Hin (le_trans hH_in_le_core le_sup_left))
    · exact sup_le (le_trans hFlow_le_F (le_trans sdiff_le le_sup_left))
        (le_trans hHu3_le_Hin (le_trans hH_in_le_core le_sup_left))
    · exact sup_le (le_trans hJlow_le_J le_sup_right)
        (le_trans hHu4_le_Hin (le_trans hH_in_le_core le_sup_left))
    · exact sup_le (sup_le (le_trans hH4_le_Hin (le_trans hH_in_le_core le_sup_left))
        (le_trans hFrem_le_F (le_trans sdiff_le le_sup_left)))
        (le_trans hJclust_le_J le_sup_right)
  have hHcore_le : H_core ≤ H_cov := by
    rw [← hH_core_eq, ← hHin_sup, ← hF_eq, ← hFlight_eq]
    refine sup_le ?_ ?_
    · refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_
      · exact le_trans le_sup_right (le_trans le_sup_left (le_trans le_sup_left (le_trans le_sup_left le_sup_left)))
      · exact le_trans le_sup_right (le_trans le_sup_right (le_trans le_sup_left (le_trans le_sup_left le_sup_left)))
      · exact le_trans le_sup_right (le_trans le_sup_right (le_trans le_sup_left le_sup_left))
      · exact le_trans le_sup_right (le_trans le_sup_right le_sup_left)
      · exact le_trans le_sup_left (le_trans le_sup_left le_sup_right)
    · refine sup_le (sup_le ?_ ?_) ?_
      · exact le_trans le_sup_left (le_trans le_sup_left (le_trans le_sup_left (le_trans le_sup_left le_sup_left)))
      · exact le_trans le_sup_left (le_trans le_sup_right (le_trans le_sup_left le_sup_left))
      · exact le_trans le_sup_right (le_trans le_sup_left le_sup_right)
  have hJ_cov : ∀ u v, J.Adj u v → u ∉ V_exc → v ∉ V_exc → H_cov.Adj u v := by
    intro u v huv huE hvE
    rw [← hJ_bad_sup_clust] at huv
    rcases huv with hbad | hclust
    · have hkeep : J_bad_keep.Adj u v := by
        refine ⟨hbad, ?_⟩
        rcases hJbad_bip u v hbad with ⟨huV, hvW⟩ | ⟨huW, hvV⟩
        · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨huV, huE⟩, hvW⟩
        · exact Or.inr ⟨huW, Finset.mem_sdiff.mpr ⟨hvV, hvE⟩⟩
      rw [← hJbk_eq] at hkeep
      rcases hkeep with hhi | hlo
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl hhi))))
      · exact Or.inl (Or.inr (Or.inl hlo))
    · exact Or.inr (Or.inr hclust)
  exact ⟨V_exc, H_cov, ⟨Finset.filter_subset _ _, hVexc_le56⟩, hHcov_le, hHcore_le, hJ_cov, hHcov_dec⟩

end CoreDecomp

/- ## Section 5: Global Potential Step and Final Theorem -/

section FinalTheorem

open Classical in
/-- **Erdős Problem 184 (Erdős–Gallai Cycle Decomposition Conjecture up to a Constant)**:
There exists an absolute constant `K ≥ 0` such that every finite simple graph `G` on `n` vertices
can be decomposed into at most `K * n` edge-disjoint simple cycles and single edges. -/
theorem erdos_184_proved :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ (D : Finset G.Subgraph),
          (∀ H ∈ D, IsCycleOrEdgeGraph H.coe) ∧
          Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H => H.edgeSet) ∧
          (⋃ H ∈ D, H.edgeSet) = G.edgeSet ∧
          (D.card : ℝ) ≤ K * (Fintype.card V : ℝ) := by
  obtain ⟨m₀, _, hm₀⟩ := exists_allLargeParamsOk_threshold
  let K_core : ℕ := 29 + sparseDecompConst (1 / 25) 50
  let K : ℝ := max 600 (max (12 * (m₀ : ℝ)) (16 * (K_core : ℝ)))
  have hK0 : 0 ≤ K := le_trans (by norm_num) (le_max_left _ _)
  have hK_600 : (600 : ℝ) ≤ K := le_max_left _ _
  have hK_small : 12 * (m₀ : ℝ) ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK_core : 16 * (K_core : ℝ) ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K, hK0, fun {V} _ _ G => ?_⟩
  have hstep : ∀ G₀ : SimpleGraph V, G₀.edgeSet.Nonempty →
      ∃ D : Finset G₀.Subgraph, D.Nonempty ∧ IsCycleEdgePacking G₀ D ∧
        (D.card : ℝ) ≤ K * (graphPhi G₀ - graphPhi (removePacking G₀ D)) := by
    intro G₀ hneE
    by_cases hdeg1 : ∃ v : V, G₀.degree v = 1
    · obtain ⟨v, hv⟩ := hdeg1
      obtain ⟨D, hDne, hP, hbd⟩ := potential_step_deg_one hv
      have hΔnn : 0 ≤ graphPhi G₀ - graphPhi (removePacking G₀ D) :=
        sub_nonneg.mpr (graphPhi_mono (removePacking_le G₀ D))
      exact ⟨D, hDne, hP, le_trans hbd (mul_le_mul_of_nonneg_right (by linarith) hΔnn)⟩
    · by_cases hcyc : ∃ (l : List V) (hl : l ≠ []),
          l.Nodup ∧ l.IsChain G₀.Adj ∧ 3 ≤ l.length ∧
          G₀.Adj (l.getLast hl) (l.head hl) ∧
          (1 : ℝ) ≤ ∑ v ∈ l.toFinset, vertWeight (G₀.degree v)
      · obtain ⟨l, hl, hn, hc, hlen, hclose, hheavy⟩ := hcyc
        obtain ⟨D, hDne, hP, hbd⟩ := potential_step_heavy_cycle hl hc hn hlen hclose hheavy
        have hΔnn : 0 ≤ graphPhi G₀ - graphPhi (removePacking G₀ D) :=
          sub_nonneg.mpr (graphPhi_mono (removePacking_le G₀ D))
        exact ⟨D, hDne, hP, le_trans hbd (mul_le_mul_of_nonneg_right hK_600 hΔnn)⟩
      · have hmin : ∀ v : V, G₀.degree v = 0 ∨ 2 ≤ G₀.degree v := by
          intro v
          have hne1 : G₀.degree v ≠ 1 := fun h => hdeg1 ⟨v, h⟩
          omega
        have hnocyc : ∀ l : List V, (hl : l ≠ []) → l.Nodup → l.IsChain G₀.Adj → 3 ≤ l.length →
            G₀.Adj (l.getLast hl) (l.head hl) → ∑ v ∈ l.toFinset, vertWeight (G₀.degree v) < 1 := by
          intro l hl hn hc hlen hclose
          by_contra hge
          push Not at hge
          exact hcyc ⟨l, hl, hn, hc, hlen, hclose, hge⟩
        obtain ⟨S', U, V_core, H, hS'ne, hS'sub, hVc_sub, hVc_ne, hNsub, hdeg2,
            hU_lt, hS'Vc_gt, hH_le_ind, hH_adj, hVc_deg⟩ :=
          weighted_posa_core_peeling G₀ hneE hmin hnocyc
        by_cases hsmall : U.card ≤ m₀
        · obtain ⟨D, hDne, hP, hbd⟩ :=
            potential_step_small_set hS'ne hS'sub hNsub hdeg2 hU_lt hsmall
          have hΔnn : 0 ≤ graphPhi G₀ - graphPhi (removePacking G₀ D) :=
            sub_nonneg.mpr (graphPhi_mono (removePacking_le G₀ D))
          exact ⟨D, hDne, hP, le_trans hbd (mul_le_mul_of_nonneg_right hK_small hΔnn)⟩
        · have hp : AllLargeParamsOk U.card := hm₀ U.card (by omega)
          have hVc_gt : (U.card : ℝ) / 7 < (V_core.card : ℝ) :=
            lt_of_lt_of_le hS'Vc_gt (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
          have hdeg_core : ∀ v ∈ V_core,
              cPrime U.card * (U.card : ℝ) ≤ ((H.neighborFinset v ∩ V_core).card : ℝ) := by
            intro v hv
            simpa [cPrime] using hVc_deg v hv
          obtain ⟨V_exc, H_cov, ⟨hVexc_sub, hVexc_le⟩, hHcov_le, hHcore_le, hJ_cov, hHcov_dec⟩ :=
            core_subgraph_decomp hp hVc_sub hVc_ne hVc_gt hdeg_core
          have hHcov_le_G0 : H_cov ≤ G₀ :=
            le_trans hHcov_le (sup_le (le_trans (inducedSubgraph_le _ _)
              (le_trans hH_le_ind (inducedSubgraph_le _ _)))
              (le_trans (bipSubgraph_le _ _ _) (le_trans hH_le_ind (inducedSubgraph_le _ _))))
          obtain ⟨D, hP, hunion, hDcard⟩ := exists_packing_of_decomp_le hHcov_le_G0 hHcov_dec
          let T : Finset V := (S' ∩ V_core) \ V_exc
          have hT_card : (U.card : ℝ) / 8 < (T.card : ℝ) := by
            have hsub : S' ∩ V_core ⊆ T ∪ V_exc := by
              intro v hv
              by_cases hvE : v ∈ V_exc
              · exact Finset.mem_union_right _ hvE
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, hvE⟩)
            have hnat : (S' ∩ V_core).card ≤ T.card + V_exc.card :=
              le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
            have hreal : ((S' ∩ V_core).card : ℝ) ≤ (T.card : ℝ) + (V_exc.card : ℝ) := by
              exact_mod_cast hnat
            linarith
          have hT_ne : T.Nonempty := by
            refine Finset.card_pos.mp ?_
            have hU_pos : (0 : ℝ) < (U.card : ℝ) := by
              have : 0 < U.card := by have := hp.hm150; omega
              exact_mod_cast this
            have hpos : (0 : ℝ) < (T.card : ℝ) := by linarith
            exact_mod_cast hpos
          have hT_cov : ∀ v ∈ T, ∀ w : V, G₀.Adj v w → H_cov.Adj v w := by
            intro v hv w hvw
            have hvS' : v ∈ S' := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
            have hvVc : v ∈ V_core := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2
            have hvNotE : v ∉ V_exc := (Finset.mem_sdiff.mp hv).2
            have hwU : w ∈ U := hNsub v hvS' w hvw
            have hHvw : H.Adj v w := (hH_adj v w).mpr ⟨hvw, Or.inl hvS'⟩
            by_cases hwVc : w ∈ V_core
            · exact hHcore_le ⟨hvVc, hwVc, hHvw⟩
            · have hwW : w ∈ U \ V_core := Finset.mem_sdiff.mpr ⟨hwU, hwVc⟩
              have hwNotE : w ∉ V_exc := fun h => hwVc (hVexc_sub h)
              exact hJ_cov v w ⟨hHvw, Or.inl ⟨hvVc, hwW⟩⟩ hvNotE hwNotE
          have hDne : D.Nonempty := by
            obtain ⟨v, hvT⟩ := hT_ne
            have hvS' : v ∈ S' := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvT).1).1
            have hdeg_pos : 0 < (G₀.neighborFinset v).card := by
              have := hdeg2 v hvS'
              rw [SimpleGraph.degree] at this
              omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg_pos
            have hcov : s(v, w) ∈ H_cov.edgeSet := hT_cov v hvT w ((mem_neighborFinset G₀ v w).mp hw)
            rw [← hunion] at hcov
            rcases Set.mem_iUnion₂.mp hcov with ⟨H', hH', _⟩
            exact ⟨H', hH'⟩
          have hrem_zero : ∀ v ∈ T, (removePacking G₀ D).degree v = 0 := by
            intro v hvT
            rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw
            rw [mem_neighborFinset, removePacking, deleteEdges_adj] at hw
            apply hw.2
            rw [hunion]
            exact hT_cov v hvT w hw.1
          have hdeg_le : ∀ v : V, (removePacking G₀ D).degree v ≤ G₀.degree v := by
            intro v
            have hsum := degree_removePacking_add hP.2 v
            omega
          have hdiff_ge : (U.card : ℝ) / 16 ≤ graphPhi G₀ - graphPhi (removePacking G₀ D) := by
            have hT_drop : (T.card : ℝ) / 2 ≤ graphPhi G₀ - graphPhi (removePacking G₀ D) := by
              unfold graphPhi
              rw [← Finset.sum_sub_distrib]
              calc (T.card : ℝ) / 2
                  = ∑ _v ∈ T, ((1 : ℝ) / 2) := by simp [div_eq_mul_inv]
                _ ≤ ∑ v ∈ T, (potF (G₀.degree v) - potF ((removePacking G₀ D).degree v)) := by
                    refine Finset.sum_le_sum fun v hv => ?_
                    rw [hrem_zero v hv, potF_zero, sub_zero]
                    exact potF_ge_half (hdeg2 v (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1)
                _ ≤ ∑ v : V, (potF (G₀.degree v) - potF ((removePacking G₀ D).degree v)) :=
                    Finset.sum_le_univ_sum_of_nonneg fun v =>
                      sub_nonneg.mpr (potF_mono (hdeg_le v))
            linarith
          refine ⟨D, hDne, hP, ?_⟩
          have hDcardR : (D.card : ℝ) ≤ (K_core : ℝ) * (U.card : ℝ) := by exact_mod_cast hDcard
          have hΔnn : 0 ≤ graphPhi G₀ - graphPhi (removePacking G₀ D) :=
            sub_nonneg.mpr (graphPhi_mono (removePacking_le G₀ D))
          calc (D.card : ℝ)
              ≤ (K_core : ℝ) * (U.card : ℝ) := hDcardR
            _ ≤ (16 * (K_core : ℝ)) * (graphPhi G₀ - graphPhi (removePacking G₀ D)) := by
                have hKc_nn : (0 : ℝ) ≤ (K_core : ℝ) := Nat.cast_nonneg _
                nlinarith
            _ ≤ K * (graphPhi G₀ - graphPhi (removePacking G₀ D)) :=
                mul_le_mul_of_nonneg_right hK_core hΔnn
  obtain ⟨k, hdec, hk_le⟩ := hasCycleEdgeDecomp_of_potential_step K hK0 hstep G
  rcases hdec with ⟨D, hvalid, ⟨hpd, hunion⟩, hcard⟩
  refine ⟨D, hvalid, hpd, hunion, ?_⟩
  calc (D.card : ℝ)
      ≤ (k : ℝ) := Nat.cast_le.mpr hcard
    _ ≤ K * graphPhi G := hk_le
    _ ≤ K * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_left (graphPhi_le_card G) hK0

end FinalTheorem

end Erdos184

