/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.GraphDecomp
import Submission.Potential
import Submission.SublinearCycle
import Submission.ReservoirRouting
import Submission.LovaszPaths

/-!
# Scale-Sparse Graph Decomposition and Cut-Dense Subgraph Extraction

This module proves two complementary structural pillars for the Erdős–Gallai cycle
decomposition theorem:

1. **`scaleSparse_cycle_edge_decomp`**:
   Define `IsScaleSparse G` (`scaleSparseBase = 2 ^ 3400`) to mean that every vertex subset
   `S ⊆ V` with `|S| ≥ 2 ^ 3400` satisfies
   `2 ^ 22 * (Nat.log 2 |S| + 6) ^ 4 * inducedEdgeCount G S ≤ |S| ^ 2`.
   Using the smooth real potential
   `Φ(K) = 5000 * potentialF |W| + (if |W| < 2^3400 then 0 else |E(K)| * 256 * (log_2 |W| + 6)^2 / |W|)`,
   we prove by strong induction on `(|W|, |E(K)|)` combining `sublinearExpander_long_cycle`,
   `operationA_split` (`potentialF_split_overlap`), and `erdos_gallai_nlogn` that every
   `IsScaleSparse` graph on `n` vertices decomposes into at most `10001 * n` cycles and edges.

2. **`exists_cutDense_subset_of_dense` / `exists_cutDense_of_not_scaleSparse`**:
   If `S₀ ⊆ V` (`|S₀| ≥ 2 ^ 3400`) violates the `IsScaleSparse` bound, maximizing the rational
   density `inducedEdgeCount G Q ^ 2 / |Q| ^ 3` over nonempty `Q ⊆ S₀` yields a cut-dense subset
   `Q ⊆ S₀` with `3187 ≤ Nat.log 2 |Q|` and
   `∀ X : Finset ↥Q, |X| * (|Q| - |X|) ≤ 2 ^ (Nat.log 2 |Q| / 32) * cutEdgeCount (G.comap emb) X`,
   ready for `exists_cutDense_slice_and_reservoirs` and `cutDense_cycle_edge_decomp`.
-/

open SimpleGraph

namespace Erdos184Proof

/-- Base vertex threshold `2 ^ 3400` above which `IsScaleSparse` enforces sub-logarithmic density.
Marked `@[irreducible]` so tactics never attempt to evaluate `2 ^ 3400` in Peano arithmetic. -/
@[irreducible] def scaleSparseBase : ℕ := 2 ^ 3400

lemma scaleSparseBase_pos : 0 < scaleSparseBase := by
  unfold scaleSparseBase
  exact Nat.pos_of_ne_zero (pow_ne_zero 3400 (by decide))

set_option exponentiation.threshold 4096 in
lemma two_pow_twenty_le_scaleSparseBase : 2 ^ 20 ≤ scaleSparseBase := by
  unfold scaleSparseBase
  exact Nat.pow_le_pow_right (by decide) (by decide)

set_option exponentiation.threshold 4096 in
lemma log_lt_of_lt_scaleSparseBase {m : ℕ} (hm0 : m ≠ 0) (hlt : m < scaleSparseBase) :
    Nat.log 2 m < 3400 := by
  unfold scaleSparseBase at hlt
  exact Nat.log_lt_of_lt_pow hm0 hlt

set_option exponentiation.threshold 4096 in
lemma le_log_of_scaleSparseBase_le {m : ℕ} (hle : scaleSparseBase ≤ m) :
    3400 ≤ Nat.log 2 m := by
  unfold scaleSparseBase at hle
  exact Nat.le_log_of_pow_le (by decide) hle

open Classical in
/-- A graph `G` is hereditarily scale-sparse above `scaleSparseBase = 2 ^ 3400` if every subset
`S` with `|S| ≥ 2 ^ 3400` induces at most `|S|^2 / (2^22 * (log_2 |S| + 6)^4)` edges. -/
def IsScaleSparse {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, scaleSparseBase ≤ S.card →
    2 ^ 22 * (Nat.log 2 S.card + 6) ^ 4 * inducedEdgeCount G S ≤ S.card ^ 2

lemma inducedEdgeCount_mono {V : Type*} [Fintype V] {G' G : SimpleGraph V}
    (hle : G' ≤ G) (S : Finset V) :
    inducedEdgeCount G' S ≤ inducedEdgeCount G S := by
  classical
  unfold inducedEdgeCount
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter, mem_edgeFinset] at he ⊢
  exact ⟨mem_edgeFinset.mp (edgeFinset_mono hle (mem_edgeFinset.mpr he.1)), he.2⟩

open Classical in
lemma inducedEdgeCount_univ {V : Type*} [Fintype V] (G : SimpleGraph V) :
    inducedEdgeCount G Finset.univ = G.edgeFinset.card := by
  unfold inducedEdgeCount
  have hcard : ∀ (inst : Fintype G.edgeSet),
      (@edgeFinset V G inst).card = G.edgeFinset.card := by
    intro inst; congr 2
  rw [← hcard _]
  congr 1
  ext e
  simp

lemma inducedEdgeCount_le_map {W V : Type*} [Fintype W] [Fintype V]
    {K : SimpleGraph W} {G : SimpleGraph V} (emb : W ↪ V)
    (hle : K.map emb ≤ G) (T : Finset W) :
    inducedEdgeCount K T ≤ inducedEdgeCount G (T.map emb) := by
  classical
  unfold inducedEdgeCount
  have hinj : Function.Injective emb.sym2Map := emb.sym2Map.injective
  rw [← Finset.card_image_of_injective _ hinj]
  apply Finset.card_le_card
  intro e' he'
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
  simp only [Finset.mem_filter, mem_edgeFinset] at he ⊢
  induction e using Sym2.ind with
  | _ a b =>
    rcases he with ⟨hab, hmemT⟩
    rw [mem_edgeSet] at hab
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, mem_edgeSet]
    refine ⟨?_, ?_⟩
    · apply hle
      rw [SimpleGraph.map_adj]
      exact ⟨a, b, hab, rfl, rfl⟩
    · intro y hy
      rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact Finset.mem_map_of_mem emb (hmemT a (Sym2.mem_mk_left a b))
      · exact Finset.mem_map_of_mem emb (hmemT b (Sym2.mem_mk_right a b))

lemma IsScaleSparse.mono {V : Type*} [Fintype V] {G' G : SimpleGraph V}
    (hG : IsScaleSparse G) (hle : G' ≤ G) : IsScaleSparse G' := by
  intro S hS
  exact le_trans (Nat.mul_le_mul_left _ (inducedEdgeCount_mono hle S)) (hG S hS)

lemma IsScaleSparse.of_map_le {W V : Type*} [Fintype W] [Fintype V]
    {K : SimpleGraph W} {G : SimpleGraph V} (emb : W ↪ V)
    (hG : IsScaleSparse G) (hle : K.map emb ≤ G) : IsScaleSparse K := by
  intro T hT
  have hcard : (T.map emb).card = T.card := Finset.card_map emb
  have hS := hG (T.map emb) (by omega)
  rw [hcard] at hS
  exact le_trans (Nat.mul_le_mul_left _ (inducedEdgeCount_le_map emb hle T)) hS

lemma two_mul_inducedEdgeCount_le_sq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Q : Finset V) :
    2 * inducedEdgeCount G Q ≤ Q.card ^ 2 := by
  classical
  let Es := G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ Q)
  let Pairs := Q ×ˢ Q
  have hcard_pairs : Pairs.card = Q.card ^ 2 := by
    rw [Finset.card_product, sq]
  have hEs_eq : inducedEdgeCount G Q = Es.card := by
    unfold inducedEdgeCount
    dsimp [Es]
  rw [← hcard_pairs, hEs_eq]
  have hdisj_fib : ∀ e ∈ Es, 2 ≤ (Pairs.filter (fun p ↦ s(p.1, p.2) = e)).card := by
    intro e he
    simp only [Es, Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at he
      have hne : a ≠ b := G.ne_of_adj he.1
      have haQ : a ∈ Q := he.2 a (Sym2.mem_mk_left a b)
      have hbQ : b ∈ Q := he.2 b (Sym2.mem_mk_right a b)
      have hsub2 : ({(a, b), (b, a)} : Finset (V × V)) ⊆
          Pairs.filter (fun p ↦ s(p.1, p.2) = s(a, b)) := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp2
        · simp [Pairs, haQ, hbQ]
        · rcases Finset.mem_singleton.mp hp2 with rfl
          simp [Pairs, haQ, hbQ]
      have hcard2 : ({(a, b), (b, a)} : Finset (V × V)).card = 2 := by
        rw [Finset.card_pair]
        intro h
        exact hne (Prod.mk.inj h).1
      rw [← hcard2]
      exact Finset.card_le_card hsub2
  have hbiU : (Es.biUnion (fun e ↦ Pairs.filter (fun p ↦ s(p.1, p.2) = e))) ⊆ Pairs := by
    intro p hp
    obtain ⟨_, _, hp_f⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hp_f).1
  calc
    2 * Es.card = ∑ _e ∈ Es, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ Es, (Pairs.filter (fun p ↦ s(p.1, p.2) = e)).card :=
      Finset.sum_le_sum hdisj_fib
    _ = (Es.biUnion (fun e ↦ Pairs.filter (fun p ↦ s(p.1, p.2) = e))).card := by
      rw [Finset.card_biUnion]
      intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      exact hne (h1.symm.trans h2)
    _ ≤ Pairs.card := Finset.card_le_card hbiU

/- ### Part 1: Two-Term Potential and `scaleSparse_cycle_edge_decomp` -/

open Classical in
/-- Edge-correction term in the smooth scale-sparse potential. -/
noncomputable def scaleSparseEdgeTerm {W : Type*} [Fintype W] (K : SimpleGraph W) : ℝ :=
  if Fintype.card W < scaleSparseBase then 0
  else (K.edgeFinset.card : ℝ) *
    (256 * ((Nat.log 2 (Fintype.card W) + 6 : ℕ) : ℝ) ^ 2) / (Fintype.card W : ℝ)

open Classical in
/-- Total potential `Φ(K) = 5000 * potentialF |W| + scaleSparseEdgeTerm K`. -/
noncomputable def scaleSparsePot {W : Type*} [Fintype W] (K : SimpleGraph W) : ℝ :=
  5000 * potentialF (Fintype.card W) + scaleSparseEdgeTerm K

lemma scaleSparseEdgeTerm_nonneg {W : Type*} [Fintype W] (K : SimpleGraph W) :
    0 ≤ scaleSparseEdgeTerm K := by
  classical
  unfold scaleSparseEdgeTerm
  split_ifs
  · exact le_rfl
  · positivity

lemma scaleSparseEdgeTerm_le_of_scaleSparse {W : Type*} [Fintype W] {K : SimpleGraph W}
    (hK : IsScaleSparse K) :
    scaleSparseEdgeTerm K ≤
      if Fintype.card W < scaleSparseBase then 0
      else (Fintype.card W : ℝ) /
        (16384 * ((Nat.log 2 (Fintype.card W) + 6 : ℕ) : ℝ) ^ 2) := by
  classical
  unfold scaleSparseEdgeTerm
  split_ifs with hlt
  · exact le_rfl
  · push Not at hlt
    have huniv : scaleSparseBase ≤ (Finset.univ : Finset W).card := by simpa using hlt
    have hsp := hK Finset.univ huniv
    rw [Finset.card_univ, inducedEdgeCount_univ] at hsp
    have hcard_eq : ∀ (inst : Fintype K.edgeSet),
        (@edgeFinset W K inst).card = K.edgeFinset.card := by
      intro inst; congr 2
    rw [hcard_eq _] at hsp ⊢
    have hsp_real : (2 ^ 22 : ℝ) * ((Nat.log 2 (Fintype.card W) + 6 : ℕ) : ℝ) ^ 4 *
        (K.edgeFinset.card : ℝ) ≤ ((Fintype.card W : ℝ)) ^ 2 := by
      exact_mod_cast hsp
    have hn_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le scaleSparseBase_pos hlt)
    have hL_pos : (0 : ℝ) < ((Nat.log 2 (Fintype.card W) + 6 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    have hpow : (2 ^ 22 : ℝ) = 256 * 16384 := by norm_num
    nlinarith

open Classical in
/-- Detailed Operation A split exposing the witness subset size `x = X.card` (`1 ≤ x`, `2 * x ≤ n`)
alongside `S₁` (`|S₁| = x + b`) and `S₂` (`|S₂| = n - x`), so we can bound edge-potential shifts
directly against `epsSublinear x * x`. -/
lemma operationA_split_with_witness {W : Type*} [Fintype W] {G : SimpleGraph W}
    (hnot : ¬ IsRobustSublinearExpander G) :
    ∃ (x b : ℕ) (F : SimpleGraph W) (S₁ S₂ : Finset W)
      (H₁ : SimpleGraph ↥S₁) (H₂ : SimpleGraph ↥S₂),
      let emb₁ : ↥S₁ ↪ W := Function.Embedding.subtype (· ∈ S₁)
      let emb₂ : ↥S₂ ↪ W := Function.Embedding.subtype (· ∈ S₂)
      1 ≤ x ∧
      2 * x ≤ Fintype.card W ∧
      (b : ℝ) ≤ (1 / 2 : ℝ) * epsSublinear x * (x : ℝ) ∧
      S₁.card = x + b ∧
      S₂.card = Fintype.card W - x ∧
      S₁.card < Fintype.card W ∧
      S₂.card < Fintype.card W ∧
      H₁.map emb₁ ≤ G ∧
      H₂.map emb₂ ≤ G ∧
      H₂.edgeFinset.card ≤ G.edgeFinset.card ∧
      Disjoint F (H₁.map emb₁) ∧
      Disjoint F (H₂.map emb₂) ∧
      Disjoint (H₁.map emb₁) (H₂.map emb₂) ∧
      F ⊔ H₁.map emb₁ ⊔ H₂.map emb₂ = G ∧
      epsSublinear x * (x : ℝ) ≤
        potentialF (Fintype.card W) - potentialF S₁.card - potentialF S₂.card ∧
      (F.edgeFinset.card : ℝ) ≤
        (robustnessS0 : ℝ) * (epsSublinear x * (x : ℝ)) := by
  unfold IsRobustSublinearExpander at hnot
  push Not at hnot
  obtain ⟨X, hx1, hxm, F, hFG, hF_card, hb_le⟩ := hnot
  let B := extNeighborhood (G \ F) X
  let S₁ := X ∪ B
  let S₂ := Finset.univ \ X
  have hdisj_XB : Disjoint X B := by
    rw [Finset.disjoint_left]
    intro v hvX hvB
    simp only [B, extNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hvB
    exact hvB.1 hvX
  have hS₁_card : S₁.card = X.card + B.card := Finset.card_union_of_disjoint hdisj_XB
  have hS₂_card : S₂.card = Fintype.card W - X.card := by
    simp [S₂, Finset.card_sdiff]
  obtain ⟨hxb_lt, hpot_le⟩ := potentialF_split_overlap hx1 hxm hb_le
  let H₁ : SimpleGraph ↥S₁ :=
    { Adj := fun a c ↦ (G \ F).Adj a.1 c.1 ∧ (a.1 ∈ X ∨ c.1 ∈ X)
      symm := ⟨fun a c h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun a h ↦ (G \ F).loopless.irrefl a.1 h.1⟩ }
  let H₂ : SimpleGraph ↥S₂ :=
    { Adj := fun a c ↦ (G \ F).Adj a.1 c.1
      symm := ⟨fun a c hadj ↦ hadj.symm⟩
      loopless := ⟨fun a hadj ↦ (G \ F).loopless.irrefl a.1 hadj⟩ }
  let emb₁ : ↥S₁ ↪ W := Function.Embedding.subtype (· ∈ S₁)
  let emb₂ : ↥S₂ ↪ W := Function.Embedding.subtype (· ∈ S₂)
  have hmap₁_adj : ∀ u v : W, (H₁.map emb₁).Adj u v ↔ (G \ F).Adj u v ∧ (u ∈ X ∨ v ∈ X) := by
    intro u v
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, c, ⟨hadj, hor⟩, rfl, rfl⟩
      exact ⟨hadj, hor⟩
    · rintro ⟨hadj, hor⟩
      have huS₁ : u ∈ S₁ := by
        rcases hor with huX | hvX
        · exact Finset.mem_union_left B huX
        · by_cases huX : u ∈ X
          · exact Finset.mem_union_left B huX
          · apply Finset.mem_union_right X
            simp only [B, extNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨huX, v, hvX, hadj.symm⟩
      have hvS₁ : v ∈ S₁ := by
        rcases hor with huX | hvX
        · by_cases hvX : v ∈ X
          · exact Finset.mem_union_left B hvX
          · apply Finset.mem_union_right X
            simp only [B, extNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hvX, u, huX, hadj⟩
        · exact Finset.mem_union_left B hvX
      exact ⟨⟨u, huS₁⟩, ⟨v, hvS₁⟩, ⟨hadj, hor⟩, rfl, rfl⟩
  have hmap₂_adj : ∀ u v : W, (H₂.map emb₂).Adj u v ↔ (G \ F).Adj u v ∧ u ∉ X ∧ v ∉ X := by
    intro u v
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, c, hadj, rfl, rfl⟩
      exact ⟨hadj, (Finset.mem_sdiff.mp a.2).2, (Finset.mem_sdiff.mp c.2).2⟩
    · rintro ⟨hadj, hu, hv⟩
      exact ⟨⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩,
        ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩, hadj, rfl, rfl⟩
  have hmap₁_le : H₁.map emb₁ ≤ G := by
    intro u v h
    rw [hmap₁_adj] at h
    exact (sdiff_le : G \ F ≤ G) h.1
  have hmap₂_le : H₂.map emb₂ ≤ G := by
    intro u v h
    rw [hmap₂_adj] at h
    exact (sdiff_le : G \ F ≤ G) h.1
  have hH₂_edges : H₂.edgeFinset.card ≤ G.edgeFinset.card := by
    have hinj : Function.Injective emb₂.sym2Map := emb₂.sym2Map.injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply Finset.card_le_card
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    induction e₀ using Sym2.ind with
    | _ a c =>
      rw [mem_edgeFinset, mem_edgeSet] at he₀
      simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
      exact (sdiff_le : G \ F ≤ G) he₀
  refine ⟨X.card, B.card, F, S₁, S₂, H₁, H₂, hx1, hxm, hb_le, hS₁_card, hS₂_card,
    by rw [hS₁_card]; exact hxb_lt, by rw [hS₂_card]; omega,
    hmap₁_le, hmap₂_le, by convert hH₂_edges, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_iff_inf_le]
    intro u v ⟨hF_uv, h1_uv⟩
    exact ((hmap₁_adj u v).mp h1_uv).1.2 hF_uv
  · rw [disjoint_iff_inf_le]
    intro u v ⟨hF_uv, h2_uv⟩
    exact ((hmap₂_adj u v).mp h2_uv).1.2 hF_uv
  · rw [disjoint_iff_inf_le]
    intro u v ⟨h1_uv, h2_uv⟩
    rcases ((hmap₁_adj u v).mp h1_uv).2 with huX | hvX
    · exact ((hmap₂_adj u v).mp h2_uv).2.1 huX
    · exact ((hmap₂_adj u v).mp h2_uv).2.2 hvX
  · ext u v
    change (F ⊔ H₁.map emb₁ ⊔ H₂.map emb₂).Adj u v ↔ G.Adj u v
    simp only [sup_adj, hmap₁_adj, hmap₂_adj, sdiff_adj]
    constructor
    · rintro ((hF_uv | ⟨⟨hG, _⟩, _⟩) | ⟨⟨hG, _⟩, _⟩)
      · exact hFG hF_uv
      · exact hG
      · exact hG
    · intro hG
      by_cases hF_uv : F.Adj u v
      · exact Or.inl (Or.inl hF_uv)
      · by_cases hor : u ∈ X ∨ v ∈ X
        · exact Or.inl (Or.inr ⟨⟨hG, hF_uv⟩, hor⟩)
        · push Not at hor
          exact Or.inr ⟨⟨hG, hF_uv⟩, hor⟩
  · rw [hS₁_card, hS₂_card]
    linarith
  · linarith

/-- Key logarithmic comparison: if `1 ≤ x ≤ N`, then `1 / (Nat.log 2 N + 6)^2 ≤ 64 * epsSublinear x`. -/
lemma inv_sq_log_le_epsSublinear {x N : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    1 / (((Nat.log 2 N + 6 : ℕ) : ℝ) ^ 2) ≤ 64 * epsSublinear x := by
  have hN_lt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h40x_lt : 40 * x < 2 ^ (Nat.log 2 N + 7) := by
    have : 2 ^ (Nat.log 2 N + 7) = 64 * 2 ^ (Nat.log 2 N + 1) := by ring
    omega
  have hexp1_gt_two : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  have h40x_exp : (40 : ℝ) * (x : ℝ) < Real.exp ((Nat.log 2 N + 7 : ℕ) : ℝ) := by
    have h1 : (40 : ℝ) * (x : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 7) := by exact_mod_cast h40x_lt
    have h2 : (2 : ℝ) ^ (Nat.log 2 N + 7) < (Real.exp 1) ^ (Nat.log 2 N + 7) :=
      pow_lt_pow_left₀ hexp1_gt_two (by norm_num) (by omega)
    have h3 : (Real.exp 1) ^ (Nat.log 2 N + 7) = Real.exp ((Nat.log 2 N + 7 : ℕ) : ℝ) := by
      rw [← Real.exp_nat_mul]; simp
    linarith
  have h40x_pos : (0 : ℝ) < 40 * (x : ℝ) := by
    have : (1 : ℝ) ≤ (x : ℝ) := Nat.one_le_cast.mpr hx1
    linarith
  have hlog_lt : Real.log (40 * (x : ℝ)) < ((Nat.log 2 N + 7 : ℕ) : ℝ) := by
    have hlt := Real.log_lt_log h40x_pos h40x_exp
    rwa [Real.log_exp] at hlt
  have hlog_pos : 0 < Real.log (40 * (x : ℝ)) := by linarith [two_lt_log_forty_mul hx1]
  have h7_le : ((Nat.log 2 N + 7 : ℕ) : ℝ) ≤ 2 * ((Nat.log 2 N + 6 : ℕ) : ℝ) := by
    push_cast; linarith
  have hlog_le_2L : Real.log (40 * (x : ℝ)) ≤ 2 * ((Nat.log 2 N + 6 : ℕ) : ℝ) := by linarith
  have hx0 : x ≠ 0 := by omega
  simp only [epsSublinear, hx0, ↓reduceIte]
  rw [show (64 : ℝ) * (1 / (16 * Real.log (40 * (x : ℝ)) ^ 2)) =
    4 / (Real.log (40 * (x : ℝ)) ^ 2) by ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Isolated algebraic helper for the `H₂` edge-potential shift in Case 3. -/
lemma edge_shift_div_bound {E W S x L : ℝ}
    (hW : 0 < W) (hS : 0 < S) (hL : 0 < L) (hx : 0 ≤ x)
    (hsp : (2 ^ 22 : ℝ) * L ^ 4 * E ≤ W ^ 2) (hhalf : W ≤ 2 * S) :
    E * (256 * L ^ 2) * x / (W * S) ≤ x / (8192 * L ^ 2) := by
  rw [div_le_div_iff₀ (mul_pos hW hS) (by positivity)]
  have h22 : (2 ^ 22 : ℝ) = 256 * 16384 := by norm_num
  have hprod_W : W ^ 2 ≤ 2 * (W * S) := by nlinarith
  have h_eL : E * (256 * L ^ 2) * (16384 * L ^ 2) ≤ W ^ 2 := by nlinarith
  nlinarith

open Classical in
/-- Potential-bounded cycle-and-edge decomposition for any `IsScaleSparse` graph. -/
theorem scaleSparse_decomp_le_pot :
    ∀ (n m : ℕ) {W : Type*} [Fintype W] (K : SimpleGraph W),
      Fintype.card W = n → K.edgeFinset.card = m → IsScaleSparse K →
      ∃ k : ℕ, (k : ℝ) ≤ scaleSparsePot K ∧ HasCycleEdgeDecomp K k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro W _ K hn hm hK
      by_cases hn_small : n < scaleSparseBase
      · -- Case 1: `n < scaleSparseBase = 2 ^ 3400`
        by_cases hn0 : n = 0
        · refine ⟨0, ?_, ?_⟩
          · unfold scaleSparsePot
            rw [Nat.cast_zero]
            exact add_nonneg (mul_nonneg (by norm_num) (potentialF_nonneg _))
              (scaleSparseEdgeTerm_nonneg K)
          · have hempty : K.edgeFinset.card = 0 := by
              rw [Finset.card_eq_zero]
              ext e
              simp only [Finset.notMem_empty, iff_false]
              intro he
              induction e using Sym2.ind with
              | _ a _ =>
                have : Fintype.card W = 0 := by omega
                exact Fin.elim0 (Fintype.equivFinOfCardEq this a)
            exact (HasCycleEdgeDecomp.of_card_edgeFinset K).mono (by omega)
        · have hn1 : 1 ≤ Fintype.card W := by omega
          let k₀ := 2 * Fintype.card W * (Nat.log 2 (Fintype.card W) + 2)
          refine ⟨k₀, ?_, erdos_gallai_nlogn K⟩
          have hlt_base : Fintype.card W < scaleSparseBase := by
            rw [hn]; exact hn_small
          have hlog_lt : Nat.log 2 (Fintype.card W) < 3400 :=
            log_lt_of_lt_scaleSparseBase (by omega) hlt_base
          have hk₀_le : k₀ ≤ 6802 * Fintype.card W := by
            dsimp [k₀]
            have : Nat.log 2 (Fintype.card W) + 2 ≤ 3401 := by omega
            calc
              2 * Fintype.card W * (Nat.log 2 (Fintype.card W) + 2)
                ≤ 2 * Fintype.card W * 3401 := Nat.mul_le_mul_left _ this
              _ = 6802 * Fintype.card W := by ring
          have hf_lo : (3 / 2 : ℝ) * (Fintype.card W : ℝ) ≤ potentialF (Fintype.card W) :=
            (potentialF_bounds hn1).1
          have hedge_nn : 0 ≤ scaleSparseEdgeTerm K := scaleSparseEdgeTerm_nonneg K
          have hk₀_real : (k₀ : ℝ) ≤ 6802 * (Fintype.card W : ℝ) := by exact_mod_cast hk₀_le
          unfold scaleSparsePot
          linarith
      · -- `scaleSparseBase ≤ n`
        push Not at hn_small
        have hn_base : scaleSparseBase ≤ Fintype.card W := by rw [hn]; exact hn_small
        by_cases hexp : IsRobustSublinearExpander K
        · -- Case 2: `IsRobustSublinearExpander K` — peel a long cycle via `sublinearExpander_long_cycle`
          have hm20 : 2 ^ 20 ≤ Fintype.card W :=
            le_trans two_pow_twenty_le_scaleSparseBase hn_base
          obtain ⟨u, c, hc_cyc, hc_len⟩ := sublinearExpander_long_cycle hexp hm20
          let K' := K \ c.toSubgraph.spanningCoe
          set m' := K'.edgeFinset.card
          have hcard_eq : ∀ (inst : Fintype K'.edgeSet),
              (@edgeFinset W K' inst).card = m' := by
            intro inst; congr 2; exact Subsingleton.elim _ _
          have hedge_eq : m' + c.length = K.edgeFinset.card := by
            rw [← hcard_eq _]
            exact card_edgeFinset_sdiff_cycle hc_cyc
          have hc_ge3 : 3 ≤ c.length := hc_cyc.three_le_length
          have hm'_lt : m' < m := by omega
          have hK'_sp : IsScaleSparse K' := hK.mono sdiff_le
          obtain ⟨k', hk'_pot, hk'_dec⟩ := ih_m m' hm'_lt K' hn (hcard_eq _) hK'_sp
          refine ⟨k' + 1, ?_, HasCycleEdgeDecomp.peel_cycle hc_cyc hk'_dec⟩
          have hlt_false : ¬ Fintype.card W < scaleSparseBase := not_lt.mpr hn_base
          let D : ℕ := 256 * (Nat.log 2 (Fintype.card W) + 6) ^ 2
          have hD_pos : 0 < D := by dsimp [D]; positivity
          have hn_lt_cD : Fintype.card W < c.length * D := by
            have hdiv_lt : Fintype.card W < (Fintype.card W / D + 1) * D := by
              have hmod := Nat.div_add_mod (Fintype.card W) D
              have hrem := Nat.mod_lt (Fintype.card W) hD_pos
              nlinarith
            exact lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_right D hc_len)
          have hn_pos_real : (0 : ℝ) < (Fintype.card W : ℝ) := by
            exact_mod_cast (lt_of_lt_of_le scaleSparseBase_pos hn_base)
          have h1_le_gain : (1 : ℝ) ≤
              ((c.length : ℝ) * (D : ℝ)) / (Fintype.card W : ℝ) := by
            rw [le_div_iff₀ hn_pos_real]
            have : (Fintype.card W : ℝ) ≤ (c.length : ℝ) * (D : ℝ) := by
              exact_mod_cast (le_of_lt hn_lt_cD)
            linarith
          have hedge_diff : scaleSparseEdgeTerm K - scaleSparseEdgeTerm K' =
              ((c.length : ℝ) * (D : ℝ)) / (Fintype.card W : ℝ) := by
            unfold scaleSparseEdgeTerm
            simp only [hlt_false, ↓reduceIte]
            rw [hcard_eq _]
            have hm_sub : (K.edgeFinset.card : ℝ) - (m' : ℝ) = (c.length : ℝ) := by
              have : (m' : ℝ) + (c.length : ℝ) = (K.edgeFinset.card : ℝ) := by
                exact_mod_cast hedge_eq
              linarith
            have hD_cast : (256 * ((Nat.log 2 (Fintype.card W) + 6 : ℕ) : ℝ) ^ 2) = (D : ℝ) := by
              dsimp [D]; push_cast; ring
            rw [hD_cast]
            field_simp [ne_of_gt hn_pos_real]
            linarith
          unfold scaleSparsePot at hk'_pot ⊢
          push_cast
          linarith
        · -- Case 3: `¬ IsRobustSublinearExpander K` — split via `operationA_split_with_witness`
          obtain ⟨x, b, F, S₁, S₂, H₁, H₂, hx1, hxn, hb_le, hS₁_eq, hS₂_eq,
            hS₁_lt, hS₂_lt, hmap₁_le, hmap₂_le, hH₂_edges,
            hdisj_F1, hdisj_F2, hdisj_12, hsup_eq, hΔf_lo, hF_le⟩ :=
            operationA_split_with_witness hexp
          let emb₁ : ↥S₁ ↪ W := Function.Embedding.subtype (· ∈ S₁)
          let emb₂ : ↥S₂ ↪ W := Function.Embedding.subtype (· ∈ S₂)
          have hH₁_sp : IsScaleSparse H₁ := hK.of_map_le emb₁ hmap₁_le
          have hH₂_sp : IsScaleSparse H₂ := hK.of_map_le emb₂ hmap₂_le
          have hn₁_lt : Fintype.card ↥S₁ < n := by rw [Fintype.card_coe, ← hn]; exact hS₁_lt
          have hn₂_lt : Fintype.card ↥S₂ < n := by rw [Fintype.card_coe, ← hn]; exact hS₂_lt
          obtain ⟨k₁, hk₁_pot, hk₁_dec⟩ := ih_n (Fintype.card ↥S₁) hn₁_lt H₁.edgeFinset.card H₁ rfl rfl hH₁_sp
          obtain ⟨k₂, hk₂_pot, hk₂_dec⟩ := ih_n (Fintype.card ↥S₂) hn₂_lt H₂.edgeFinset.card H₂ rfl rfl hH₂_sp
          have hF_dec : HasCycleEdgeDecomp F F.edgeFinset.card := HasCycleEdgeDecomp.of_card_edgeFinset F
          have hmap₁_dec : HasCycleEdgeDecomp (H₁.map emb₁) k₁ := hk₁_dec.map_emb emb₁
          have hmap₂_dec : HasCycleEdgeDecomp (H₂.map emb₂) k₂ := hk₂_dec.map_emb emb₂
          have hdisj_F1_2 : Disjoint (F ⊔ H₁.map emb₁) (H₂.map emb₂) := by
            rw [disjoint_iff_inf_le]
            intro u v ⟨h1, h2⟩
            rcases h1 with hF | hH₁
            · exact disjoint_iff_inf_le.mp hdisj_F2 ⟨hF, h2⟩
            · exact disjoint_iff_inf_le.mp hdisj_12 ⟨hH₁, h2⟩
          have hK_dec : HasCycleEdgeDecomp K (F.edgeFinset.card + k₁ + k₂) := by
            have h12 := (hF_dec.sup_disjoint hdisj_F1 hmap₁_dec).sup_disjoint hdisj_F1_2 hmap₂_dec
            rwa [hsup_eq] at h12
          refine ⟨F.edgeFinset.card + k₁ + k₂, ?_, hK_dec⟩
          -- Bound `scaleSparseEdgeTerm H₁` by `≤ epsSublinear x * x`
          have heps_pos : 0 < epsSublinear x := epsSublinear_pos hx1
          have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
          have hb_lt_x : b < x := by
            have heps_small : epsSublinear x < 1 := by
              have hlog2 := two_lt_log_forty_mul hx1
              have hx0 : x ≠ 0 := by omega
              simp only [epsSublinear, hx0, ↓reduceIte]
              rw [div_lt_iff₀ (by positivity)]
              nlinarith
            have hb_real : (b : ℝ) < (x : ℝ) := by nlinarith
            exact_mod_cast hb_real
          have hH₁_edge_bound : scaleSparseEdgeTerm H₁ ≤ epsSublinear x * (x : ℝ) := by
            have hle1 := scaleSparseEdgeTerm_le_of_scaleSparse hH₁_sp
            rw [Fintype.card_coe] at hle1
            split_ifs at hle1 with hlt1
            · exact le_trans hle1 (by positivity)
            · have hx_le_S₁ : x ≤ S₁.card := by omega
              have hS₁_le_2x : (S₁.card : ℝ) ≤ 2 * (x : ℝ) := by
                have : S₁.card ≤ 2 * x := by omega
                exact_mod_cast this
              have hinv1 := inv_sq_log_le_epsSublinear hx1 hx_le_S₁
              calc
                scaleSparseEdgeTerm H₁
                  ≤ (S₁.card : ℝ) / (16384 * ((Nat.log 2 S₁.card + 6 : ℕ) : ℝ) ^ 2) := hle1
                _ = ((S₁.card : ℝ) / 16384) *
                    (1 / (((Nat.log 2 S₁.card + 6 : ℕ) : ℝ) ^ 2)) := by ring
                _ ≤ ((2 * (x : ℝ)) / 16384) * (64 * epsSublinear x) := by
                  apply mul_le_mul (by linarith) hinv1 (by positivity) (by positivity)
                _ = (1 / 128 : ℝ) * (epsSublinear x * (x : ℝ)) := by ring
                _ ≤ epsSublinear x * (x : ℝ) := by nlinarith
          -- Bound `scaleSparseEdgeTerm H₂ - scaleSparseEdgeTerm K` by `≤ epsSublinear x * x`
          have hH₂_edge_shift :
              scaleSparseEdgeTerm H₂ - scaleSparseEdgeTerm K ≤ epsSublinear x * (x : ℝ) := by
            have hlt_K_false : ¬ Fintype.card W < scaleSparseBase := not_lt.mpr hn_base
            unfold scaleSparseEdgeTerm
            rw [Fintype.card_coe]
            simp only [hlt_K_false, ↓reduceIte]
            split_ifs with hlt2
            · have hnn : (0 : ℝ) ≤ (K.edgeFinset.card : ℝ) *
                  (256 * ((Nat.log 2 (Fintype.card W) + 6 : ℕ) : ℝ) ^ 2) /
                    (Fintype.card W : ℝ) := by positivity
              linarith
            · push Not at hlt2
              have hS₂_le_W : S₂.card ≤ Fintype.card W := by omega
              have hlog_mono : Nat.log 2 S₂.card ≤ Nat.log 2 (Fintype.card W) :=
                Nat.log_mono_right hS₂_le_W
              let L : ℝ := ((Nat.log 2 (Fintype.card W) + 6 : ℕ) : ℝ)
              have hL₂_le : ((Nat.log 2 S₂.card + 6 : ℕ) : ℝ) ≤ L := by
                dsimp [L]; exact_mod_cast Nat.add_le_add_right hlog_mono 6
              have hS₂_pos : (0 : ℝ) < (S₂.card : ℝ) := by
                exact_mod_cast (lt_of_lt_of_le scaleSparseBase_pos hlt2)
              have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by
                exact_mod_cast (lt_of_lt_of_le scaleSparseBase_pos hn_base)
              have hnum_le : (H₂.edgeFinset.card : ℝ) * (256 * ((Nat.log 2 S₂.card + 6 : ℕ) : ℝ) ^ 2) ≤
                  (K.edgeFinset.card : ℝ) * (256 * L ^ 2) := by
                have he_le : (H₂.edgeFinset.card : ℝ) ≤ (K.edgeFinset.card : ℝ) :=
                  Nat.cast_le.mpr hH₂_edges
                have hsq_le : ((Nat.log 2 S₂.card + 6 : ℕ) : ℝ) ^ 2 ≤ L ^ 2 := by
                  have : (0 : ℝ) ≤ ((Nat.log 2 S₂.card + 6 : ℕ) : ℝ) := by positivity
                  nlinarith
                exact mul_le_mul he_le (by linarith) (by positivity) (by positivity)
              have hstep1 : (H₂.edgeFinset.card : ℝ) *
                  (256 * ((Nat.log 2 S₂.card + 6 : ℕ) : ℝ) ^ 2) / (S₂.card : ℝ) -
                  (K.edgeFinset.card : ℝ) * (256 * L ^ 2) / (Fintype.card W : ℝ) ≤
                  (K.edgeFinset.card : ℝ) * (256 * L ^ 2) * (x : ℝ) /
                    ((Fintype.card W : ℝ) * (S₂.card : ℝ)) := by
                have hsub_W : (Fintype.card W : ℝ) - (S₂.card : ℝ) = (x : ℝ) := by
                  have : S₂.card + x = Fintype.card W := by omega
                  have hcast : (S₂.card : ℝ) + (x : ℝ) = (Fintype.card W : ℝ) := by
                    exact_mod_cast this
                  linarith
                have hdiv1 : (H₂.edgeFinset.card : ℝ) *
                    (256 * ((Nat.log 2 S₂.card + 6 : ℕ) : ℝ) ^ 2) / (S₂.card : ℝ) ≤
                    (K.edgeFinset.card : ℝ) * (256 * L ^ 2) / (S₂.card : ℝ) :=
                  div_le_div_of_nonneg_right hnum_le (le_of_lt hS₂_pos)
                have hdiff_eq : (K.edgeFinset.card : ℝ) * (256 * L ^ 2) / (S₂.card : ℝ) -
                    (K.edgeFinset.card : ℝ) * (256 * L ^ 2) / (Fintype.card W : ℝ) =
                    (K.edgeFinset.card : ℝ) * (256 * L ^ 2) * ((Fintype.card W : ℝ) - (S₂.card : ℝ)) /
                      ((Fintype.card W : ℝ) * (S₂.card : ℝ)) := by
                  field_simp [ne_of_gt hS₂_pos, ne_of_gt hW_pos]
                rw [hsub_W] at hdiff_eq
                linarith
              -- Apply `IsScaleSparse K` on `Finset.univ` (`K.edgeFinset.card * 256 * L^2 ≤ |W|^2 / (16384 * L^2)`)
              have huniv : scaleSparseBase ≤ (Finset.univ : Finset W).card := by simpa using hn_base
              have hsp := hK Finset.univ huniv
              rw [Finset.card_univ, inducedEdgeCount_univ] at hsp
              have hsp_real : (2 ^ 22 : ℝ) * L ^ 4 * (K.edgeFinset.card : ℝ) ≤
                  (Fintype.card W : ℝ) ^ 2 := by
                dsimp [L]; exact_mod_cast hsp
              have hS₂_half : (Fintype.card W : ℝ) ≤ 2 * (S₂.card : ℝ) := by
                have : Fintype.card W ≤ 2 * S₂.card := by omega
                exact_mod_cast this
              have hL_pos : 0 < L := by dsimp [L]; positivity
              have hstep2 : (K.edgeFinset.card : ℝ) * (256 * L ^ 2) * (x : ℝ) /
                  ((Fintype.card W : ℝ) * (S₂.card : ℝ)) ≤
                  (x : ℝ) / (8192 * L ^ 2) :=
                edge_shift_div_bound hW_pos hS₂_pos hL_pos (Nat.cast_nonneg x)
                  hsp_real hS₂_half
              have hx_le_W : x ≤ Fintype.card W := by omega
              have hinvW : 1 / (L ^ 2) ≤ 64 * epsSublinear x :=
                inv_sq_log_le_epsSublinear hx1 hx_le_W
              have hstep3 : (x : ℝ) / (8192 * L ^ 2) ≤ epsSublinear x * (x : ℝ) := by
                calc
                  (x : ℝ) / (8192 * L ^ 2) = ((x : ℝ) / 8192) * (1 / (L ^ 2)) := by ring
                  _ ≤ ((x : ℝ) / 8192) * (64 * epsSublinear x) :=
                    mul_le_mul_of_nonneg_left hinvW (by positivity)
                  _ = (1 / 128 : ℝ) * (epsSublinear x * (x : ℝ)) := by ring
                  _ ≤ epsSublinear x * (x : ℝ) := by linarith [mul_pos heps_pos hx_pos]
              exact le_trans hstep1 (le_trans hstep2 hstep3)
          -- Combine `hk₁_pot`, `hk₂_pot`, `hF_le`, `hH₁_edge_bound`, `hH₂_edge_shift`, and `hΔf_lo`
          have hc1 : Fintype.card ↥S₁ = S₁.card := Fintype.card_coe S₁
          have hc2 : Fintype.card ↥S₂ = S₂.card := Fintype.card_coe S₂
          have hpot1 : (k₁ : ℝ) ≤ 5000 * potentialF S₁.card + scaleSparseEdgeTerm H₁ := by
            unfold scaleSparsePot at hk₁_pot
            rwa [hc1] at hk₁_pot
          have hpot2 : (k₂ : ℝ) ≤ 5000 * potentialF S₂.card + scaleSparseEdgeTerm H₂ := by
            unfold scaleSparsePot at hk₂_pot
            rwa [hc2] at hk₂_pot
          unfold scaleSparsePot
          have hs0_val : (robustnessS0 : ℝ) = 1000 := by unfold robustnessS0; norm_num
          rw [hs0_val] at hF_le
          push_cast
          linarith

/-- **Scale-Sparse Graph Destruction Theorem**:
Every hereditarily scale-sparse graph `G` (`IsScaleSparse G`) on `V` decomposes edge-disjointly
into at most `10001 * Fintype.card V` cycles and single edges. -/
theorem scaleSparse_cycle_edge_decomp {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsScaleSparse G) :
    HasCycleEdgeDecomp G (10001 * Fintype.card V) := by
  classical
  obtain ⟨k, hk_pot, hk_dec⟩ := scaleSparse_decomp_le_pot (Fintype.card V) G.edgeFinset.card G rfl rfl hG
  refine hk_dec.mono ?_
  have hf_hi : potentialF (Fintype.card V) ≤ 2 * (Fintype.card V : ℝ) :=
    potentialF_le_two_mul (Fintype.card V)
  have hedge_hi : scaleSparseEdgeTerm G ≤ (Fintype.card V : ℝ) := by
    have hle := scaleSparseEdgeTerm_le_of_scaleSparse hG
    split_ifs at hle with hlt
    · exact le_trans hle (Nat.cast_nonneg _)
    · have hdenom : (1 : ℝ) ≤ 16384 * ((Nat.log 2 (Fintype.card V) + 6 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((Nat.log 2 (Fintype.card V) + 6 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ Nat.log 2 (Fintype.card V) + 6 by omega)
        nlinarith
      have hdiv : (Fintype.card V : ℝ) /
          (16384 * ((Nat.log 2 (Fintype.card V) + 6 : ℕ) : ℝ) ^ 2) ≤ (Fintype.card V : ℝ) :=
        div_le_self (Nat.cast_nonneg _) hdenom
      exact le_trans hle hdiv
  have hk_real : (k : ℝ) ≤ (10001 * Fintype.card V : ℕ) := by
    unfold scaleSparsePot at hk_pot
    push_cast
    linarith
  exact_mod_cast hk_real

/- ### Part 2: Cut-Dense Subgraph Extractor (`exists_cutDense_of_not_scaleSparse`) -/

/-- Auxiliary exponential growth bound: for `r ≥ 13`, `256 * r + 300 ≤ 2 ^ r`. -/
lemma linear_le_two_pow_thirteen {r : ℕ} (hr : 13 ≤ r) :
    256 * r + 300 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ d _ ih =>
    have hstep : 256 * (d + 1) + 300 ≤ 2 * (256 * d + 300) := by omega
    calc
      256 * (d + 1) + 300 ≤ 2 * (256 * d + 300) := hstep
      _ ≤ 2 * 2 ^ d := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1) := by ring

lemma nat_le_of_sq_le_sq {a b : ℕ} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

/-- Isolated polynomial `3/2`-power cut inequality:
if `p + u = q` and `q ^ 3 * e₁ ^ 2 ≤ p ^ 3 * e ^ 2`, then `2 * q ^ 2 * e₁ ≤ e * (2 * p * q - p * u)`. -/
lemma cut_term_bound {p u q e e₁ : ℕ} (hpq : p + u = q)
    (hmax : q ^ 3 * e₁ ^ 2 ≤ p ^ 3 * e ^ 2) :
    2 * q ^ 2 * e₁ ≤ e * (2 * p * q - p * u) := by
  have hpu_le : p * u ≤ 2 * p * q := by nlinarith
  have hid : ((2 * p * q : ℤ) - (p * u : ℤ)) ^ 2 =
      4 * (q : ℤ) * (p : ℤ) ^ 3 + (p : ℤ) ^ 2 * (u : ℤ) ^ 2 := by
    have hq_z : (q : ℤ) = (p : ℤ) + (u : ℤ) := by exact_mod_cast hpq.symm
    rw [hq_z]; ring
  have hsq_z : ((2 * q ^ 2 * e₁ : ℕ) : ℤ) ^ 2 ≤
      ((e * (2 * p * q - p * u) : ℕ) : ℤ) ^ 2 := by
    have hsub_cast : ((2 * p * q - p * u : ℕ) : ℤ) = (2 * p * q : ℤ) - (p * u : ℤ) := by
      rw [Nat.cast_sub hpu_le]
      push_cast
      ring
    have hmax_z : (q : ℤ) ^ 3 * (e₁ : ℤ) ^ 2 ≤ (p : ℤ) ^ 3 * (e : ℤ) ^ 2 := by
      exact_mod_cast hmax
    push_cast
    rw [hsub_cast]
    calc
      (2 * (q : ℤ) ^ 2 * (e₁ : ℤ)) ^ 2 = 4 * (q : ℤ) * ((q : ℤ) ^ 3 * (e₁ : ℤ) ^ 2) := by ring
      _ ≤ 4 * (q : ℤ) * ((p : ℤ) ^ 3 * (e : ℤ) ^ 2) :=
        mul_le_mul_of_nonneg_left hmax_z (by positivity)
      _ ≤ (4 * (q : ℤ) * (p : ℤ) ^ 3 + (p : ℤ) ^ 2 * (u : ℤ) ^ 2) * (e : ℤ) ^ 2 := by
        nlinarith [sq_nonneg ((p : ℤ) * (u : ℤ)), sq_nonneg (e : ℤ)]
      _ = ((e : ℤ) * ((2 * (p : ℤ) * (q : ℤ)) - ((p : ℤ) * (u : ℤ)))) ^ 2 := by
        rw [← hid]; ring
  exact nat_le_of_sq_le_sq (by exact_mod_cast hsq_z)

/-- Adding the two side bounds gives `e * (p * u) ≤ q ^ 2 * c`. -/
lemma combine_cut_term_bounds {p u q e e₁ e₂ c : ℕ}
    (hpq : p + u = q) (he : e = e₁ + e₂ + c)
    (h1 : 2 * q ^ 2 * e₁ ≤ e * (2 * p * q - p * u))
    (h2 : 2 * q ^ 2 * e₂ ≤ e * (2 * u * q - p * u)) :
    e * (p * u) ≤ q ^ 2 * c := by
  have hpu1 : p * u ≤ 2 * p * q := by nlinarith
  have hpu2 : p * u ≤ 2 * u * q := by nlinarith
  have h1z : 2 * (q : ℤ) ^ 2 * (e₁ : ℤ) ≤
      (e : ℤ) * (2 * (p : ℤ) * (q : ℤ) - (p : ℤ) * (u : ℤ)) := by
    have h := Int.ofNat_le.mpr h1
    push_cast at h
    rw [Nat.cast_sub hpu1] at h
    push_cast at h
    linarith
  have h2z : 2 * (q : ℤ) ^ 2 * (e₂ : ℤ) ≤
      (e : ℤ) * (2 * (u : ℤ) * (q : ℤ) - (p : ℤ) * (u : ℤ)) := by
    have h := Int.ofNat_le.mpr h2
    push_cast at h
    rw [Nat.cast_sub hpu2] at h
    push_cast at h
    linarith
  have hqz : (p : ℤ) + (u : ℤ) = (q : ℤ) := by exact_mod_cast hpq
  have hez : (e : ℤ) = (e₁ : ℤ) + (e₂ : ℤ) + (c : ℤ) := by exact_mod_cast he
  have hsum : 2 * (q : ℤ) ^ 2 * ((e₁ : ℤ) + (e₂ : ℤ)) ≤
      (e : ℤ) * (2 * ((p : ℤ) + (u : ℤ)) * (q : ℤ) - 2 * (p : ℤ) * (u : ℤ)) := by linarith
  rw [hqz, show (e₁ : ℤ) + (e₂ : ℤ) = (e : ℤ) - (c : ℤ) by linarith] at hsum
  have hring : 2 * (q : ℤ) ^ 2 * ((e : ℤ) - (c : ℤ)) -
      ((e : ℤ) * (2 * (q : ℤ) * (q : ℤ) - 2 * (p : ℤ) * (u : ℤ))) =
      2 * ((e : ℤ) * ((p : ℤ) * (u : ℤ)) - (q : ℤ) ^ 2 * (c : ℤ)) := by ring
  have hgoal_z : (e : ℤ) * ((p : ℤ) * (u : ℤ)) ≤ (q : ℤ) ^ 2 * (c : ℤ) := by linarith
  exact_mod_cast hgoal_z

open Classical in
/-- Helper: `inducedEdgeCount G (Y.map emb) = inducedEdgeCount (G.comap emb) Y` for subtype embedding. -/
lemma inducedEdgeCount_map_subtype {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Q : Finset V) (Y : Finset ↥Q) :
    let emb : ↥Q ↪ V := Function.Embedding.subtype (· ∈ Q)
    inducedEdgeCount G (Y.map emb) = inducedEdgeCount (G.comap emb) Y := by
  intro emb
  unfold inducedEdgeCount
  have hinj : Function.Injective emb.sym2Map := emb.sym2Map.injective
  have hcardH : ∀ (inst : Fintype (G.comap emb).edgeSet)
      (P : Sym2 ↥Q → Prop) (dP : DecidablePred P),
      ((@edgeFinset ↥Q (G.comap emb) inst).filter P).card =
        ((G.comap emb).edgeFinset.filter P).card := by
    intro inst P dP
    congr 1
  rw [hcardH _ _ _]
  symm
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, mem_edgeFinset]
  constructor
  · rintro ⟨e₀, ⟨he₀, hY₀⟩, rfl⟩
    induction e₀ using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, comap_adj] at he₀
      simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, mem_edgeSet]
      refine ⟨he₀, ?_⟩
      intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact Finset.mem_map_of_mem emb (hY₀ a (Sym2.mem_mk_left a b))
      · exact Finset.mem_map_of_mem emb (hY₀ b (Sym2.mem_mk_right a b))
  · rintro ⟨heG, heY⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet] at heG
      obtain ⟨a₀, ha₀, ha_eq⟩ := Finset.mem_map.mp (heY a (Sym2.mem_mk_left a b))
      obtain ⟨b₀, hb₀, hb_eq⟩ := Finset.mem_map.mp (heY b (Sym2.mem_mk_right a b))
      subst ha_eq hb_eq
      refine ⟨s(a₀, b₀), ⟨?_, ?_⟩, rfl⟩
      · rw [mem_edgeSet, comap_adj]; exact heG
      · intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact ha₀
        · exact hb₀

open Classical in
/-- Edge partition of a graph `H` across `(X, univ \ X)`. -/
lemma card_edgeFinset_eq_add_cutEdgeCount {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (X : Finset W) :
    H.edgeFinset.card =
      inducedEdgeCount H X + inducedEdgeCount H (Finset.univ \ X) + cutEdgeCount H X := by
  let E₁ := H.edgeFinset.filter (fun e ↦ ∀ z ∈ e, z ∈ X)
  let E₂ := H.edgeFinset.filter (fun e ↦ ∀ z ∈ e, z ∈ Finset.univ \ X)
  let Ec := H.edgeFinset.filter (fun e ↦ (∃ a ∈ e, a ∈ X) ∧ (∃ b ∈ e, b ∉ X))
  have h1 : inducedEdgeCount H X = E₁.card := by
    unfold inducedEdgeCount; congr 1; ext e; simp [E₁]
  have h2 : inducedEdgeCount H (Finset.univ \ X) = E₂.card := by
    unfold inducedEdgeCount; congr 1; ext e; simp [E₂]
  have hc : cutEdgeCount H X = Ec.card := by
    unfold cutEdgeCount
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hp
      simp only [Ec, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
      exact ⟨hp.2, ⟨x, Sym2.mem_mk_left x y, hp.1.1⟩, ⟨y, Sym2.mem_mk_right x y, hp.1.2⟩⟩
    · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (hp₂.1.2 hp₁.1.1)
    · intro e he
      simp only [Ec, Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeSet] at he
        rcases he with ⟨hab, ⟨u, hue, huX⟩, ⟨v, hve, hvX⟩⟩
        by_cases haX : a ∈ X
        · have hbX : b ∉ X := by
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact False.elim (hvX haX)
            · exact hvX
          refine ⟨(a, b), ?_, rfl⟩
          simp [haX, hbX, hab]
        · have hbX : b ∈ X := by
            rcases Sym2.mem_iff.mp hue with rfl | rfl
            · exact False.elim (haX huX)
            · exact huX
          refine ⟨(b, a), ?_, Sym2.eq_swap⟩
          simp [hbX, haX, hab.symm]
  rw [h1, h2, hc]
  have hdisj12 : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ a _ =>
      have ha1 := (Finset.mem_filter.mp he1).2 a (Sym2.mem_mk_left a _)
      have ha2 := (Finset.mem_filter.mp he2).2 a (Sym2.mem_mk_left a _)
      exact (Finset.mem_sdiff.mp ha2).2 ha1
  have hdisj12_c : Disjoint (E₁ ∪ E₂) Ec := by
    rw [Finset.disjoint_left]
    intro e he12 hec
    obtain ⟨_, ⟨a, hae, haX⟩, ⟨b, hbe, hbX⟩⟩ := Finset.mem_filter.mp hec
    rcases Finset.mem_union.mp he12 with he1 | he2
    · exact hbX ((Finset.mem_filter.mp he1).2 b hbe)
    · exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp he2).2 a hae)).2 haX
  have hunion : (E₁ ∪ E₂) ∪ Ec = H.edgeFinset := by
    ext e
    simp only [Finset.mem_union, E₁, E₂, Ec, Finset.mem_filter]
    constructor
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    · intro he
      by_cases hA : ∀ z ∈ e, z ∈ X
      · exact Or.inl (Or.inl ⟨he, hA⟩)
      · by_cases hB : ∀ z ∈ e, z ∈ Finset.univ \ X
        · exact Or.inl (Or.inr ⟨he, hB⟩)
        · push Not at hA hB
          obtain ⟨b, hbe, hbX⟩ := hA
          obtain ⟨a, hae, ha_not_sdiff⟩ := hB
          have haX : a ∈ X := by
            by_contra hnot
            exact ha_not_sdiff (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hnot⟩)
          exact Or.inr ⟨he, ⟨a, hae, haX⟩, ⟨b, hbe, hbX⟩⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj12_c, Finset.card_union_of_disjoint hdisj12]

open Classical in
/-- Exact edge partition of `inducedEdgeCount G Q` across a vertex bipartition `(X, Q \ X)` of `Q`. -/
lemma inducedEdgeCount_eq_add_cutEdgeCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Q : Finset V) (X : Finset ↥Q) :
    let emb : ↥Q ↪ V := Function.Embedding.subtype (· ∈ Q)
    inducedEdgeCount G Q =
      inducedEdgeCount G (X.map emb) +
        inducedEdgeCount G ((Finset.univ \ X).map emb) +
          cutEdgeCount (G.comap emb) X := by
  intro emb
  have huniv_map : (Finset.univ : Finset ↥Q).map emb = Q := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩
  have h1 : inducedEdgeCount G Q = (G.comap emb).edgeFinset.card := by
    calc
      inducedEdgeCount G Q = inducedEdgeCount G ((Finset.univ : Finset ↥Q).map emb) := by
        rw [huniv_map]
      _ = inducedEdgeCount (G.comap emb) Finset.univ :=
        inducedEdgeCount_map_subtype G Q Finset.univ
      _ = (G.comap emb).edgeFinset.card := inducedEdgeCount_univ (G.comap emb)
  rw [h1, inducedEdgeCount_map_subtype G Q X, inducedEdgeCount_map_subtype G Q (Finset.univ \ X)]
  exact card_edgeFinset_eq_add_cutEdgeCount (G.comap emb) X

open Classical in
/-- **Cut-Dense Subset Extraction Lemma**:
Given any vertex subset `S₀ ⊆ V` with `scaleSparseBase ≤ S₀.card` and
`S₀.card ^ 2 < 2 ^ 22 * (Nat.log 2 S₀.card + 6) ^ 4 * inducedEdgeCount G S₀`,
there exists a subset `Q ⊆ S₀` such that:
1. `3187 ≤ Nat.log 2 Q.card` (in particular `400 ≤ Nat.log 2 Q.card` and `2 ^ 3187 ≤ Q.card`),
2. `S₀.card ≤ 2 ^ 42 * (Nat.log 2 S₀.card + 6) ^ 8 * Q.card`,
3. `Q.card ^ 2 * inducedEdgeCount G S₀ ≤ S₀.card ^ 2 * inducedEdgeCount G Q`, and
4. `G.comap emb` on `↥Q` is cut-dense:
   `∀ X : Finset ↥Q, X.card * (Q.card - X.card) ≤ 2 ^ (Nat.log 2 Q.card / 32) * cutEdgeCount (G.comap emb) X`. -/
theorem exists_cutDense_subset_of_dense {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S₀ : Finset V} (hS₀_card : scaleSparseBase ≤ S₀.card)
    (hS₀_dense : S₀.card ^ 2 < 2 ^ 22 * (Nat.log 2 S₀.card + 6) ^ 4 * inducedEdgeCount G S₀) :
    ∃ Q : Finset V,
      let emb : ↥Q ↪ V := Function.Embedding.subtype (· ∈ Q)
      Q ⊆ S₀ ∧
      3187 ≤ Nat.log 2 Q.card ∧
      S₀.card ≤ 2 ^ 42 * (Nat.log 2 S₀.card + 6) ^ 8 * Q.card ∧
      Q.card ^ 2 * inducedEdgeCount G S₀ ≤ S₀.card ^ 2 * inducedEdgeCount G Q ∧
      ∀ X : Finset ↥Q,
        X.card * (Q.card - X.card) ≤
          2 ^ (Nat.log 2 Q.card / 32) * cutEdgeCount (G.comap emb) X := by
  let Cand := S₀.powerset.filter (fun A : Finset V ↦ A.Nonempty)
  have hS₀_pos : 0 < S₀.card := lt_of_lt_of_le scaleSparseBase_pos hS₀_card
  have hS₀_mem : S₀ ∈ Cand := by
    simp only [Cand, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.Subset.rfl, Finset.card_pos.mp hS₀_pos⟩
  let score : Finset V → ℝ := fun A ↦ ((inducedEdgeCount G A : ℝ) ^ 2) / ((A.card : ℝ) ^ 3)
  obtain ⟨Q, hQ_mem, hQ_max⟩ := Finset.exists_max_image Cand score ⟨S₀, hS₀_mem⟩
  simp only [Cand, Finset.mem_filter, Finset.mem_powerset] at hQ_mem
  rcases hQ_mem with ⟨hQ_sub, hQ_ne⟩
  let q := Q.card
  let e := inducedEdgeCount G Q
  let s₀ := S₀.card
  let e₀ := inducedEdgeCount G S₀
  have hq_pos : 0 < q := Finset.Nonempty.card_pos hQ_ne
  have hq_le_s₀ : q ≤ s₀ := Finset.card_le_card hQ_sub
  -- Convert `score A ≤ score Q` into the pure natural-number inequality `q^3 * e(A)^2 ≤ A.card^3 * e^2`
  have hmax_nat : ∀ A : Finset V, A ⊆ S₀ → A.Nonempty →
      q ^ 3 * inducedEdgeCount G A ^ 2 ≤ A.card ^ 3 * e ^ 2 := by
    intro A hA_sub hA_ne
    have hA_mem : A ∈ Cand := by
      simp only [Cand, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hA_sub, hA_ne⟩
    have hle_real := hQ_max A hA_mem
    dsimp [score] at hle_real
    have hA_pos : (0 : ℝ) < (A.card : ℝ) ^ 3 := by
      have : 0 < A.card := Finset.Nonempty.card_pos hA_ne
      positivity
    have hq_pos_r : (0 : ℝ) < (q : ℝ) ^ 3 := by positivity
    rw [div_le_div_iff₀ hA_pos hq_pos_r] at hle_real
    have hnat_cast : ((q ^ 3 * inducedEdgeCount G A ^ 2 : ℕ) : ℝ) ≤
        ((A.card ^ 3 * e ^ 2 : ℕ) : ℝ) := by
      push_cast
      dsimp [q, e]
      linarith
    exact_mod_cast hnat_cast
  have hmax_S₀ : q ^ 3 * e₀ ^ 2 ≤ s₀ ^ 3 * e ^ 2 := hmax_nat S₀ Finset.Subset.rfl (Finset.card_pos.mp hS₀_pos)
  -- Deduce `q^2 * e₀ ≤ s₀^2 * e` from `q ≤ s₀` and `q^3 * e₀^2 ≤ s₀^3 * e^2`
  have hdensity_mono : q ^ 2 * e₀ ≤ s₀ ^ 2 * e := by
    apply nat_le_of_sq_le_sq
    calc
      (q ^ 2 * e₀) ^ 2 = q * (q ^ 3 * e₀ ^ 2) := by ring
      _ ≤ s₀ * (s₀ ^ 3 * e ^ 2) := Nat.mul_le_mul hq_le_s₀ hmax_S₀
      _ = (s₀ ^ 2 * e) ^ 2 := by ring
  -- Deduce `s₀ ≤ 2^42 * (log_2 s₀ + 6)^8 * q` from `2 * e ≤ q^2` and `hmax_S₀`
  have h2e_le : 2 * e ≤ q ^ 2 := two_mul_inducedEdgeCount_le_sq G Q
  have h4e₀_sq : 4 * e₀ ^ 2 ≤ s₀ ^ 3 * q := by
    have h4 : 4 * q ^ 3 * e₀ ^ 2 ≤ q ^ 4 * s₀ ^ 3 := by
      calc
        4 * q ^ 3 * e₀ ^ 2 = 4 * (q ^ 3 * e₀ ^ 2) := by ring
        _ ≤ 4 * (s₀ ^ 3 * e ^ 2) := Nat.mul_le_mul_left 4 hmax_S₀
        _ = s₀ ^ 3 * (2 * e) ^ 2 := by ring
        _ ≤ s₀ ^ 3 * (q ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2e_le 2)
        _ = q ^ 4 * s₀ ^ 3 := by ring
    have hq3_pos : 0 < q ^ 3 := by positivity
    have hmul : q ^ 3 * (4 * e₀ ^ 2) ≤ q ^ 3 * (s₀ ^ 3 * q) := by
      calc
        q ^ 3 * (4 * e₀ ^ 2) = 4 * q ^ 3 * e₀ ^ 2 := by ring
        _ ≤ q ^ 4 * s₀ ^ 3 := h4
        _ = q ^ 3 * (s₀ ^ 3 * q) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hq3_pos
  let k₀ := Nat.log 2 s₀
  have hs₀_bound : s₀ ≤ 2 ^ 42 * (k₀ + 6) ^ 8 * q := by
    have hd_le : s₀ ^ 2 ≤ 2 ^ 22 * (k₀ + 6) ^ 4 * e₀ := le_of_lt hS₀_dense
    have hsq_d : 4 * s₀ ^ 4 ≤ (2 ^ 22 * (k₀ + 6) ^ 4) ^ 2 * (4 * e₀ ^ 2) := by
      calc
        4 * s₀ ^ 4 = 4 * (s₀ ^ 2) ^ 2 := by ring
        _ ≤ 4 * (2 ^ 22 * (k₀ + 6) ^ 4 * e₀) ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hd_le 2)
        _ = (2 ^ 22 * (k₀ + 6) ^ 4) ^ 2 * (4 * e₀ ^ 2) := by ring
    have hchain : 4 * s₀ ^ 4 ≤ (2 ^ 22 * (k₀ + 6) ^ 4) ^ 2 * (s₀ ^ 3 * q) :=
      le_trans hsq_d (Nat.mul_le_mul_left _ h4e₀_sq)
    have hrew : 4 * s₀ ^ 3 * s₀ ≤ 4 * s₀ ^ 3 * (2 ^ 42 * (k₀ + 6) ^ 8 * q) := by
      calc
        4 * s₀ ^ 3 * s₀ = 4 * s₀ ^ 4 := by ring
        _ ≤ (2 ^ 22 * (k₀ + 6) ^ 4) ^ 2 * (s₀ ^ 3 * q) := hchain
        _ = 4 * s₀ ^ 3 * (2 ^ 42 * (k₀ + 6) ^ 8 * q) := by ring
    exact Nat.le_of_mul_le_mul_left hrew (by positivity)
  -- Exponential scale comparison for `k₀ ≥ 3400`
  have hk₀_ge : 3400 ≤ k₀ := le_log_of_scaleSparseBase_le hS₀_card
  let r := k₀ / 256
  have hr13 : 13 ≤ r := by dsimp [r]; omega
  have hk₀_add6_le : k₀ + 6 ≤ 2 ^ r := by
    have h1 : k₀ + 6 ≤ 256 * r + 300 := by dsimp [r]; omega
    exact le_trans h1 (linear_le_two_pow_thirteen hr13)
  have hpow8_le : 2 ^ 42 * (k₀ + 6) ^ 8 ≤ 2 ^ (k₀ / 16) := by
    calc
      2 ^ 42 * (k₀ + 6) ^ 8 ≤ 2 ^ 42 * (2 ^ r) ^ 8 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk₀_add6_le 8)
      _ = 2 ^ (42 + 8 * r) := by ring
      _ ≤ 2 ^ (k₀ / 16) := Nat.pow_le_pow_right (by norm_num) (by dsimp [r]; omega)
  have hq_pow_lo : 2 ^ (k₀ - k₀ / 16) ≤ q := by
    have hs₀_pow : 2 ^ k₀ ≤ s₀ := Nat.pow_log_le_self 2 (by omega)
    have hprod_le : 2 ^ (k₀ / 16) * 2 ^ (k₀ - k₀ / 16) ≤ 2 ^ (k₀ / 16) * q := by
      have heq_exp : 2 ^ (k₀ / 16) * 2 ^ (k₀ - k₀ / 16) = 2 ^ k₀ := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [heq_exp]
      exact le_trans hs₀_pow (le_trans hs₀_bound (Nat.mul_le_mul_right q hpow8_le))
    exact Nat.le_of_mul_le_mul_left hprod_le (by positivity)
  have hkq_ge_sub : k₀ - k₀ / 16 ≤ Nat.log 2 q :=
    Nat.le_log_of_pow_le (by norm_num) hq_pow_lo
  have hkq_3187 : 3187 ≤ Nat.log 2 q := by omega
  have hpow4_le_kq : 2 ^ 22 * (k₀ + 6) ^ 4 ≤ 2 ^ (Nat.log 2 q / 32) := by
    calc
      2 ^ 22 * (k₀ + 6) ^ 4 ≤ 2 ^ 22 * (2 ^ r) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk₀_add6_le 4)
      _ = 2 ^ (22 + 4 * r) := by ring
      _ ≤ 2 ^ (Nat.log 2 q / 32) := by
        apply Nat.pow_le_pow_right (by norm_num)
        dsimp [r]
        omega
  -- Prove cut-density of `G.comap emb` on `↥Q` via `cut_term_bound` + `combine_cut_term_bounds`
  let emb : ↥Q ↪ V := Function.Embedding.subtype (· ∈ Q)
  refine ⟨Q, hQ_sub, hkq_3187, hs₀_bound, hdensity_mono, ?_⟩
  intro X
  let p := X.card
  let u := (Finset.univ \ X).card
  have hp_add_u : p + u = q := by
    change X.card + (Finset.univ \ X).card = Q.card
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X),
      Finset.card_univ, Fintype.card_coe]
  have hu_eq : q - p = u := by omega
  change p * (q - p) ≤ 2 ^ (Nat.log 2 q / 32) * cutEdgeCount (G.comap emb) X
  rw [hu_eq]
  by_cases hp0 : p = 0
  · simp [hp0]
  · by_cases hu0 : u = 0
    · simp [hu0]
    · -- Both `X` and `Finset.univ \ X` are nonempty subsets of `S₀`!
      let X_V := X.map emb
      let U_V := (Finset.univ \ X).map emb
      have hXV_sub : X_V ⊆ S₀ := by
        intro z hz
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hz
        exact hQ_sub a.2
      have hUV_sub : U_V ⊆ S₀ := by
        intro z hz
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hz
        exact hQ_sub a.2
      have hXV_card : X_V.card = p := Finset.card_map emb
      have hUV_card : U_V.card = u := Finset.card_map emb
      have hXV_ne : X_V.Nonempty := Finset.card_pos.mp (by omega)
      have hUV_ne : U_V.Nonempty := Finset.card_pos.mp (by omega)
      let e₁ := inducedEdgeCount G X_V
      let e₂ := inducedEdgeCount G U_V
      let c := cutEdgeCount (G.comap emb) X
      have he_part : e = e₁ + e₂ + c := inducedEdgeCount_eq_add_cutEdgeCount G Q X
      have hmax1 : q ^ 3 * e₁ ^ 2 ≤ p ^ 3 * e ^ 2 := by
        have h := hmax_nat X_V hXV_sub hXV_ne
        rwa [hXV_card] at h
      have hmax2 : q ^ 3 * e₂ ^ 2 ≤ u ^ 3 * e ^ 2 := by
        have h := hmax_nat U_V hUV_sub hUV_ne
        rwa [hUV_card] at h
      have hlin1 : 2 * q ^ 2 * e₁ ≤ e * (2 * p * q - p * u) :=
        cut_term_bound hp_add_u hmax1
      have hlin2 : 2 * q ^ 2 * e₂ ≤ e * (2 * u * q - p * u) := by
        have h := cut_term_bound (by omega : u + p = q) hmax2
        rwa [Nat.mul_comm u p] at h
      have he_pu_le : e * (p * u) ≤ q ^ 2 * c :=
        combine_cut_term_bounds hp_add_u he_part hlin1 hlin2
      have he₀_pos : 0 < e₀ := by
        by_contra h0
        have he0 : inducedEdgeCount G S₀ = 0 := by dsimp [e₀] at h0; omega
        rw [he0, Nat.mul_zero] at hS₀_dense
        omega
      have he₀_pu_le : e₀ * (p * u) ≤ s₀ ^ 2 * c := by
        have hmul : q ^ 2 * (e₀ * (p * u)) ≤ q ^ 2 * (s₀ ^ 2 * c) := by
          calc
            q ^ 2 * (e₀ * (p * u)) = (q ^ 2 * e₀) * (p * u) := by ring
            _ ≤ (s₀ ^ 2 * e) * (p * u) := Nat.mul_le_mul_right _ hdensity_mono
            _ = s₀ ^ 2 * (e * (p * u)) := by ring
            _ ≤ s₀ ^ 2 * (q ^ 2 * c) := Nat.mul_le_mul_left _ he_pu_le
            _ = q ^ 2 * (s₀ ^ 2 * c) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      have hpu_k₀ : p * u ≤ 2 ^ 22 * (k₀ + 6) ^ 4 * c := by
        have hd_le : s₀ ^ 2 ≤ 2 ^ 22 * (k₀ + 6) ^ 4 * e₀ := le_of_lt hS₀_dense
        have hmul : e₀ * (p * u) ≤ e₀ * (2 ^ 22 * (k₀ + 6) ^ 4 * c) := by
          calc
            e₀ * (p * u) ≤ s₀ ^ 2 * c := he₀_pu_le
            _ ≤ (2 ^ 22 * (k₀ + 6) ^ 4 * e₀) * c := Nat.mul_le_mul_right c hd_le
            _ = e₀ * (2 ^ 22 * (k₀ + 6) ^ 4 * c) := by ring
        exact Nat.le_of_mul_le_mul_left hmul he₀_pos
      exact le_trans hpu_k₀ (Nat.mul_le_mul_right c hpow4_le_kq)

open Classical in
/-- **Global Cut-Dense Subgraph Extractor**:
If `G` is not `IsScaleSparse`, then `G` contains an induced cut-dense subgraph on `Q` with
`3187 ≤ Nat.log 2 Q.card` (hence `400 ≤ Nat.log 2 Q.card`). -/
theorem exists_cutDense_of_not_scaleSparse {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hnot : ¬ IsScaleSparse G) :
    ∃ Q : Finset V,
      let emb : ↥Q ↪ V := Function.Embedding.subtype (· ∈ Q)
      3187 ≤ Nat.log 2 Q.card ∧
      ∀ X : Finset ↥Q,
        X.card * (Q.card - X.card) ≤
          2 ^ (Nat.log 2 Q.card / 32) * cutEdgeCount (G.comap emb) X := by
  unfold IsScaleSparse at hnot
  push Not at hnot
  obtain ⟨S₀, hS₀_card, hS₀_dense⟩ := hnot
  obtain ⟨Q, _, hQ_log, _, _, hQ_cut⟩ := exists_cutDense_subset_of_dense hS₀_card hS₀_dense
  exact ⟨Q, hQ_log, hQ_cut⟩

end Erdos184Proof
