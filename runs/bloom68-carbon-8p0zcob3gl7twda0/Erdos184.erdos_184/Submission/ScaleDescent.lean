/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.CutDenseDecomp
import Submission.ScaleSparseDecomp

/-!
# Scale-Descent Cycle Peeling, `7`-Averaging Extraction, and Laminar Sparse-Cut Splitting

This module provides the scale-descent machinery connecting `ScaleSparseDecomp` and `CutDenseDecomp`:

1. `IsUpperScaleSparse G K`: scale-sparsity above vertex size `2 ^ K`.
2. `peel_long_cycles_of_upper_scaleSparse`: global dyadic core + Krivelevich DFS cycle peeling
   reducing any `IsUpperScaleSparse G K` (`3400 ≤ K`) to at most `|V| * 2 ^ (K + 1)` edges while
   emitting at most `|V|` cycles.
3. `seven_averaging_cutDense_of_not_upperScaleSparse`: `score`-maximizer extraction with the
   `7`-averaging guarantee `7 * (Q \ reg).card ≥ Q.card` whenever `inducedEdgeCount G reg = 0`.
4. `upperScaleSparse_split_to_leaves`: potential-guided decomposition of an `IsUpperScaleSparse G M`
   graph into `≤ 10001 * |V|` cycles/edges plus leaf subgraphs of order `< 2 ^ M` and total vertex
   sum `≤ 2 * |V|`.
5. `laminar_sparseCut_pass`: single-scale laminar sparse-cut splitting into cut-dense pieces,
   bounded-order small pieces, and a low-cardinality cut remainder.
-/

open SimpleGraph

namespace Erdos184Proof

/- ### Part 1: `IsUpperScaleSparse` API and Sufficient Criteria -/

open Classical in
/-- A graph `G` is scale-sparse above `2 ^ K` if every subset `S` with `2 ^ K ≤ S.card` induces
at most `S.card ^ 2 / (2 ^ 22 * (Nat.log 2 S.card + 6) ^ 4)` edges. -/
def IsUpperScaleSparse {V : Type*} [Fintype V] (G : SimpleGraph V) (K : ℕ) : Prop :=
  ∀ S : Finset V, 2 ^ K ≤ S.card →
    2 ^ 22 * (Nat.log 2 S.card + 6) ^ 4 * inducedEdgeCount G S ≤ S.card ^ 2

lemma IsUpperScaleSparse.mono {V : Type*} [Fintype V] {G' G : SimpleGraph V} {K : ℕ}
    (hle : G' ≤ G) (hG : IsUpperScaleSparse G K) : IsUpperScaleSparse G' K := by
  intro S hS
  exact le_trans (Nat.mul_le_mul_left _ (inducedEdgeCount_mono hle S)) (hG S hS)

lemma IsUpperScaleSparse.mono_exp {V : Type*} [Fintype V] {G : SimpleGraph V} {K K' : ℕ}
    (hKK' : K ≤ K') (hG : IsUpperScaleSparse G K) : IsUpperScaleSparse G K' := by
  intro S hS
  exact hG S (le_trans (Nat.pow_le_pow_right (by decide) hKK') hS)

lemma IsUpperScaleSparse.of_map_le {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} {K : ℕ}
    (emb : U ↪ V) (hle : H.map emb ≤ G) (hG : IsUpperScaleSparse G K) :
    IsUpperScaleSparse H K := by
  classical
  intro S hS
  have hcard : (S.map emb).card = S.card := Finset.card_map emb
  have he_le : inducedEdgeCount H S ≤ inducedEdgeCount G (S.map emb) :=
    inducedEdgeCount_le_map emb hle S
  have hGS := hG (S.map emb) (hcard.symm ▸ hS)
  rw [hcard] at hGS
  exact le_trans (Nat.mul_le_mul_left _ he_le) hGS

set_option exponentiation.threshold 4096 in
lemma IsUpperScaleSparse.isScaleSparse {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsUpperScaleSparse G 3400) : IsScaleSparse G := by
  intro S hS
  unfold scaleSparseBase at hS
  exact hG S hS

/-- Elementary monotonicity: `(k + 6) ^ 4 * 2 ^ M ≤ (M + 6) ^ 4 * 2 ^ k` for `3400 ≤ M ≤ k`. -/
lemma quartic_pow_two_mono {M k : ℕ} (hM : 20 ≤ M) (hMk : M ≤ k) :
    (k + 6) ^ 4 * 2 ^ M ≤ (M + 6) ^ 4 * 2 ^ k := by
  induction k, hMk using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd ih =>
    have hd20 : 20 ≤ d := le_trans hM hd
    have hstep : (d + 1 + 6) ^ 4 ≤ 2 * (d + 6) ^ 4 := by
      let m := d + 6
      have hm : 26 ≤ m := by dsimp [m]; omega
      have h1 : (d + 1 + 6) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by
        dsimp [m]; ring
      have hm2 : 26 * m ≤ m ^ 2 := by nlinarith
      have hm3 : 26 * m ^ 2 ≤ m ^ 3 := by nlinarith
      have hm4 : 26 * m ^ 3 ≤ m ^ 4 := by nlinarith
      nlinarith
    calc
      (d + 1 + 6) ^ 4 * 2 ^ M ≤ (2 * (d + 6) ^ 4) * 2 ^ M :=
        Nat.mul_le_mul_right _ hstep
      _ = 2 * ((d + 6) ^ 4 * 2 ^ M) := by ring
      _ ≤ 2 * ((M + 6) ^ 4 * 2 ^ d) := Nat.mul_le_mul_left 2 ih
      _ = (M + 6) ^ 4 * 2 ^ (d + 1) := by ring

/-- If every induced subgraph on `S` has at most `D * S.card` edges and
`2 ^ 22 * (M + 6) ^ 4 * D ≤ 2 ^ M` (`20 ≤ M`), then `G` is `IsUpperScaleSparse G M`. -/
lemma IsUpperScaleSparse.of_linear_edge_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M D : ℕ} (hM : 20 ≤ M)
    (hD : 2 ^ 22 * (M + 6) ^ 4 * D ≤ 2 ^ M)
    (he : ∀ S : Finset V, inducedEdgeCount G S ≤ D * S.card) :
    IsUpperScaleSparse G M := by
  intro S hS
  have hS_pos : 0 < S.card := lt_of_lt_of_le (by positivity) hS
  let k := Nat.log 2 S.card
  have hMk : M ≤ k := Nat.le_log_of_pow_le (by decide) hS
  have hk_pow : 2 ^ k ≤ S.card := Nat.pow_log_le_self 2 (by omega)
  have hq := quartic_pow_two_mono hM hMk
  have h1 : 2 ^ 22 * (k + 6) ^ 4 * D * 2 ^ M ≤ 2 ^ M * 2 ^ k := by
    calc
      2 ^ 22 * (k + 6) ^ 4 * D * 2 ^ M = 2 ^ 22 * D * ((k + 6) ^ 4 * 2 ^ M) := by ring
      _ ≤ 2 ^ 22 * D * ((M + 6) ^ 4 * 2 ^ k) :=
        Nat.mul_le_mul_left _ hq
      _ = (2 ^ 22 * (M + 6) ^ 4 * D) * 2 ^ k := by ring
      _ ≤ 2 ^ M * 2 ^ k := Nat.mul_le_mul_right _ hD
  have h2 : 2 ^ 22 * (k + 6) ^ 4 * D ≤ 2 ^ k := by
    have hM_pos : 0 < 2 ^ M := by positivity
    have hrew : 2 ^ M * (2 ^ 22 * (k + 6) ^ 4 * D) ≤ 2 ^ M * 2 ^ k := by
      linarith
    exact Nat.le_of_mul_le_mul_left hrew hM_pos
  have h3 : 2 ^ 22 * (k + 6) ^ 4 * D ≤ S.card := le_trans h2 hk_pow
  calc
    2 ^ 22 * (k + 6) ^ 4 * inducedEdgeCount G S
      ≤ 2 ^ 22 * (k + 6) ^ 4 * (D * S.card) := Nat.mul_le_mul_left _ (he S)
    _ = (2 ^ 22 * (k + 6) ^ 4 * D) * S.card := by ring
    _ ≤ S.card * S.card := Nat.mul_le_mul_right _ h3
    _ = S.card ^ 2 := by ring

open scoped Classical in
/-- Global total-edge criterion: if `G.edgeFinset.card ≤ E_max` where
`2 ^ 22 * (Nat.log 2 (Fintype.card V) + 6) ^ 4 * E_max ≤ 2 ^ (2 * M)`, then `IsUpperScaleSparse G M`. -/
lemma IsUpperScaleSparse.of_card_edgeFinset_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : ℕ}
    (hE : 2 ^ 22 * (Nat.log 2 (Fintype.card V) + 6) ^ 4 * G.edgeFinset.card ≤ 2 ^ (2 * M)) :
    IsUpperScaleSparse G M := by
  intro S hS
  have hS_le_V : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hlog : Nat.log 2 S.card ≤ Nat.log 2 (Fintype.card V) := Nat.log_mono_right hS_le_V
  have he_le : inducedEdgeCount G S ≤ G.edgeFinset.card := by
    unfold inducedEdgeCount
    exact Finset.card_filter_le _ _
  have hpow_sq : 2 ^ (2 * M) ≤ S.card ^ 2 := by
    calc
      2 ^ (2 * M) = (2 ^ M) ^ 2 := by ring
      _ ≤ S.card ^ 2 := Nat.pow_le_pow_left hS 2
  calc
    2 ^ 22 * (Nat.log 2 S.card + 6) ^ 4 * inducedEdgeCount G S
      ≤ 2 ^ 22 * (Nat.log 2 (Fintype.card V) + 6) ^ 4 * G.edgeFinset.card := by
        apply Nat.mul_le_mul _ he_le
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hlog 6) 4)
    _ ≤ 2 ^ (2 * M) := hE
    _ ≤ S.card ^ 2 := hpow_sq

/- ### Part 2: Global Scale-Descent Cycle Peeling (`peel_long_cycles_of_upper_scaleSparse`) -/

open scoped Classical in
/-- Deleting one vertex `v ∈ S` removes exactly `(S.filter (G.Adj v)).card` edges from
`inducedEdgeCount G S`. -/
lemma inducedEdgeCount_erase {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S : Finset V} {v : V} (hv : v ∈ S) :
    inducedEdgeCount G S =
      inducedEdgeCount G (S.erase v) + (S.filter (G.Adj v)).card := by
  unfold inducedEdgeCount
  let Es := G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ S)
  let Es' := G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ S.erase v)
  let Ev := (S.filter (G.Adj v)).image (fun w ↦ s(v, w))
  have hdisj : Disjoint Es' Ev := by
    rw [Finset.disjoint_left]
    intro e he' hev
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hev
    have hv_mem := (Finset.mem_filter.mp he').2 v (Sym2.mem_mk_left v w)
    exact (Finset.mem_erase.mp hv_mem).1 rfl
  have hunion : Es' ∪ Ev = Es := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Es, Es', Ev, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        mem_edgeFinset, mem_edgeSet]
      constructor
      · rintro (⟨hab, hmem⟩ | ⟨w, ⟨hwS, hvw⟩, heq⟩)
        · exact ⟨hab, fun x hx ↦ Finset.mem_of_mem_erase (hmem x hx)⟩
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨hvw, fun x hx ↦ ?_⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
          · refine ⟨hvw.symm, fun x hx ↦ ?_⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
      · rintro ⟨hab, hmem⟩
        have haS : a ∈ S := hmem a (Sym2.mem_mk_left a b)
        have hbS : b ∈ S := hmem b (Sym2.mem_mk_right a b)
        by_cases hav : a = v
        · subst hav
          exact Or.inr ⟨b, ⟨hbS, hab⟩, rfl⟩
        · by_cases hbv : b = v
          · subst hbv
            exact Or.inr ⟨a, ⟨haS, hab.symm⟩, Sym2.eq_swap⟩
          · left
            refine ⟨hab, fun x hx ↦ ?_⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact Finset.mem_erase.mpr ⟨hav, haS⟩
            · exact Finset.mem_erase.mpr ⟨hbv, hbS⟩
  have hcard_Ev : Ev.card = (S.filter (G.Adj v)).card := by
    refine Finset.card_image_of_injOn ?_
    intro w₁ hw₁ w₂ hw₂ heq
    have hvw₁ : G.Adj v w₁ := (Finset.mem_filter.mp hw₁).2
    rcases Sym2.eq_iff.mp heq with ⟨_, hEq⟩ | ⟨_, hEq₂⟩
    · exact hEq
    · exact False.elim (hvw₁.ne hEq₂.symm)
  change Es.card = Es'.card + (S.filter (G.Adj v)).card
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_Ev]

open scoped Classical in
/-- Handshake lower bound on a subset `U ⊆ S`: if every vertex `w ∈ W` (`W ⊆ U`) has all its
`S`-neighbors inside `U` and has at least `d` neighbors in `S`, then
`W.card * d ≤ 2 * inducedEdgeCount G U`. -/
lemma deg_sum_subset_le_two_mul_inducedEdgeCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) {S U W : Finset V} {d : ℕ}
    (hWU : W ⊆ U)
    (hclosed : ∀ w ∈ W, ∀ z ∈ S, G.Adj w z → z ∈ U)
    (hdeg : ∀ w ∈ W, d ≤ (S.filter (G.Adj w)).card) :
    W.card * d ≤ 2 * inducedEdgeCount G U := by
  let Eu := G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ U)
  let Darts := (U ×ˢ U).filter (fun p ↦ G.Adj p.1 p.2)
  have hsub_darts : W.biUnion (fun w ↦ (S.filter (G.Adj w)).map
      ⟨fun z ↦ (w, z), fun _ _ h ↦ (Prod.mk.inj h).2⟩) ⊆ Darts := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨w, hwW, hp_map⟩ := hp
    rw [Finset.mem_map] at hp_map
    obtain ⟨z, hz_filt, rfl⟩ := hp_map
    rw [Finset.mem_filter] at hz_filt
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hWU hwW, hclosed w hwW z hz_filt.1 hz_filt.2⟩, hz_filt.2⟩
  have hcard_biUnion :
      W.card * d ≤ (W.biUnion (fun w ↦ (S.filter (G.Adj w)).map
        ⟨fun z ↦ (w, z), fun _ _ h ↦ (Prod.mk.inj h).2⟩)).card := by
    rw [Finset.card_biUnion]
    · calc
        W.card * d = ∑ _w ∈ W, d := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ W, ((S.filter (G.Adj w)).map
            ⟨fun z ↦ (w, z), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card := by
          apply Finset.sum_le_sum
          intro w hwW
          rw [Finset.card_map]
          exact hdeg w hwW
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨z₁, _, rfl⟩ := Finset.mem_map.mp hp₁
      obtain ⟨z₂, _, hEq⟩ := Finset.mem_map.mp hp₂
      exact hne (Prod.mk.inj hEq).1.symm
  -- Each undirected edge in `Eu` has at most 2 orientations in `Darts`
  have hdarts_le : Darts.card ≤ 2 * Eu.card := by
    let f : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
    have hmaps : ∀ p ∈ Darts, f p ∈ Eu := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpU, hadj⟩
      rcases Finset.mem_product.mp hpU with ⟨h1, h2⟩
      simp only [Eu, f, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
      refine ⟨hadj, fun x hx ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    have hfiber : ∀ e ∈ Eu, (Darts.filter (fun p ↦ f p = e)).card ≤ 2 := by
      intro e _
      induction e using Sym2.ind with
      | _ a b =>
        have hsub : Darts.filter (fun p ↦ f p = s(a, b)) ⊆ {(a, b), (b, a)} := by
          intro p hp
          have heq := (Finset.mem_filter.mp hp).2
          dsimp [f] at heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Finset.mem_insert, Finset.mem_singleton]; left; ext <;> assumption
          · rw [Finset.mem_insert, Finset.mem_singleton]; right; ext <;> assumption
        exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := Darts) (t := Eu) (g := f)
    have hfilter_eq : Darts.filter (fun p ↦ f p ∈ Eu) = Darts :=
      Finset.filter_true_of_mem hmaps
    rw [hfilter_eq] at hfib
    rw [← hfib]
    calc
      ∑ e ∈ Eu, (Darts.filter (fun p ↦ f p = e)).card ≤ ∑ _e ∈ Eu, 2 :=
        Finset.sum_le_sum hfiber
      _ = 2 * Eu.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact le_trans hcard_biUnion (le_trans (Finset.card_le_card hsub_darts) hdarts_le)

open scoped Classical in
/-- Greedy minimum-degree core extraction: if `d * S₀.card < inducedEdgeCount G S₀`, there exists
a nonempty subset `S ⊆ S₀` in which every vertex `v ∈ S` has at least `d + 1` neighbors in `S`. -/
lemma exists_minDegree_core {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d : ℕ) :
    ∀ (n : ℕ) (S₀ : Finset V), S₀.card = n → d * S₀.card < inducedEdgeCount G S₀ →
      ∃ S : Finset V, S.Nonempty ∧ S ⊆ S₀ ∧
        ∀ v ∈ S, d + 1 ≤ (S.filter (G.Adj v)).card := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S₀ hcard hgt
    by_cases hall : ∀ v ∈ S₀, d + 1 ≤ (S₀.filter (G.Adj v)).card
    · refine ⟨S₀, ?_, Finset.Subset.rfl, hall⟩
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      unfold inducedEdgeCount at hgt
      have hzero : (G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ (∅ : Finset V))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ he
        induction e using Sym2.ind with
        | _ a b => exact Finset.notMem_empty a (he a (Sym2.mem_mk_left a b))
      omega
    · push Not at hall
      obtain ⟨v, hvS₀, hv_deg⟩ := hall
      let S' := S₀.erase v
      have hcard' : S'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hvS₀, hcard]
      have hn_pos : 0 < n := by
        rw [← hcard]
        exact Finset.card_pos.mpr ⟨v, hvS₀⟩
      have herase_eq := inducedEdgeCount_erase G hvS₀
      have hgt' : d * S'.card < inducedEdgeCount G S' := by
        have hS₀_eq : S₀.card = S'.card + 1 := by
          have := Finset.card_erase_add_one hvS₀
          omega
        nlinarith
      obtain ⟨S, hSne, hSsub, hSdeg⟩ := ih (n - 1) (by omega) S' hcard' hgt'
      exact ⟨S, hSne, hSsub.trans (Finset.erase_subset v S₀), hSdeg⟩

open scoped Classical in
/-- Single long-cycle extraction at dyadic scale `k ≥ K` (`20 ≤ K`): if `IsUpperScaleSparse G K`
and `Fintype.card V * 2 ^ k < G.edgeFinset.card`, then `G` contains a simple cycle walk of length
at least `2 ^ k * (k + 6) ^ 2 + 1`. -/
lemma exists_long_cycle_of_upperScaleSparse_gt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K k : ℕ} (hK : 20 ≤ K) (hKk : K ≤ k)
    (hsp : IsUpperScaleSparse G K)
    (hedge : Fintype.card V * 2 ^ k < G.edgeFinset.card) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ 2 ^ k * (k + 6) ^ 2 + 1 ≤ c.length := by
  have huniv_gt : 2 ^ k * (Finset.univ : Finset V).card < inducedEdgeCount G Finset.univ := by
    rw [Finset.card_univ, inducedEdgeCount_univ, mul_comm]
    exact hedge
  obtain ⟨S, hSne, _, hSdeg⟩ := exists_minDegree_core G (2 ^ k) (Fintype.card V)
    Finset.univ Finset.card_univ huniv_gt
  let emb : ↥S ↪ V := Function.Embedding.subtype (· ∈ S)
  let H' : SimpleGraph ↥S := G.comap emb
  let k₀ : ℕ := 2 ^ (k + 16) * (k + 6) ^ 4
  let t : ℕ := 2 ^ k * (k + 6) ^ 2
  have hk20 : 20 ≤ k := le_trans hK hKk
  have hk₀_pos : 1 ≤ k₀ := by
    dsimp [k₀]
    exact Nat.mul_pos (by positivity) (by positivity)
  have ht2 : 2 ≤ t := by
    dsimp [t]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ≤ (k + 6) ^ 2 := by nlinarith
    nlinarith
  -- Verify `k₀ < S.card` (otherwise `S` itself violates `IsUpperScaleSparse G K`).
  have hS_gt_k₀ : k₀ < Fintype.card ↥S := by
    rw [Fintype.card_coe]
    by_contra hle
    push Not at hle
    obtain ⟨v₀, hv₀S⟩ := hSne
    have hv₀_deg := hSdeg v₀ hv₀S
    have hsub_filt : S.filter (G.Adj v₀) ⊆ S.erase v₀ := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzS, hadj⟩
      exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hzS⟩
    have hS_ge : 2 ^ k + 2 ≤ S.card := by
      have := Finset.card_le_card hsub_filt
      have := Finset.card_erase_add_one hv₀S
      omega
    have hS_powK : 2 ^ K ≤ S.card :=
      le_trans (Nat.pow_le_pow_right (by decide) hKk) (by omega)
    have hk_log : k ≤ Nat.log 2 S.card :=
      Nat.le_log_of_pow_le (by decide) (by omega)
    have h2e : S.card * (2 ^ k + 1) ≤ 2 * inducedEdgeCount G S :=
      deg_sum_subset_le_two_mul_inducedEdgeCount G Finset.Subset.rfl
        (fun _ _ _ hz _ ↦ hz) hSdeg
    have hspS := hsp S hS_powK
    have hlog4 : (k + 6) ^ 4 ≤ (Nat.log 2 S.card + 6) ^ 4 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hk_log 6) 4
    have hcontra : 2 * S.card ^ 2 < 2 * (2 ^ 22 * (Nat.log 2 S.card + 6) ^ 4 * inducedEdgeCount G S) := by
      calc
        2 * S.card ^ 2 = 2 * (S.card * S.card) := by ring
        _ ≤ 2 * (S.card * k₀) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left S.card hle)
        _ = S.card * (2 ^ (k + 17) * (k + 6) ^ 4) := by dsimp [k₀]; ring
        _ < 2 ^ 22 * (k + 6) ^ 4 * (S.card * (2 ^ k + 1)) := by
          have hk_pow_pos : 0 < 2 ^ k := by positivity
          have hS_pos : 0 < S.card := by omega
          have hk4_pos : 0 < (k + 6) ^ 4 := by positivity
          have h17 : 2 ^ (k + 17) = 131072 * 2 ^ k := by ring
          have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
          rw [h17, h22]
          have hlt_pow : 131072 * 2 ^ k < 4194304 * (2 ^ k + 1) := by omega
          have hmul1 : (131072 * 2 ^ k) * (S.card * (k + 6) ^ 4) <
              (4194304 * (2 ^ k + 1)) * (S.card * (k + 6) ^ 4) :=
            Nat.mul_lt_mul_of_pos_right hlt_pow (Nat.mul_pos hS_pos hk4_pos)
          linarith
        _ ≤ 2 ^ 22 * (Nat.log 2 S.card + 6) ^ 4 * (2 * inducedEdgeCount G S) := by
          calc
            2 ^ 22 * (k + 6) ^ 4 * (S.card * (2 ^ k + 1))
              ≤ 2 ^ 22 * (Nat.log 2 S.card + 6) ^ 4 * (S.card * (2 ^ k + 1)) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog4)
            _ ≤ 2 ^ 22 * (Nat.log 2 S.card + 6) ^ 4 * (2 * inducedEdgeCount G S) :=
                Nat.mul_le_mul_left _ h2e
        _ = 2 * (2 ^ 22 * (Nat.log 2 S.card + 6) ^ 4 * inducedEdgeCount G S) := by ring
    omega
  -- Verify external neighborhood expansion `t ≤ (extNeighborhood H' W).card` on `[(k₀+1)/2, k₀]`.
  have hexp : ∀ W : Finset ↥S, (k₀ + 1) / 2 ≤ W.card → W.card ≤ k₀ →
      t ≤ (extNeighborhood H' W).card := by
    intro W hW_lo hW_hi
    by_contra hlt_t
    push Not at hlt_t
    let U₀ : Finset ↥S := W ∪ extNeighborhood H' W
    let U : Finset V := U₀.map emb
    have hWU : W.map emb ⊆ U := Finset.map_subset_map.mpr Finset.subset_union_left
    have hW_card_ge : 2 ^ (k + 15) * (k + 6) ^ 4 ≤ W.card := by
      have hk₀_eq : k₀ = 2 * (2 ^ (k + 15) * (k + 6) ^ 4) := by dsimp [k₀]; ring
      omega
    have hU_ge_W : W.card ≤ U.card := by
      rw [← Finset.card_map emb]
      exact Finset.card_le_card hWU
    have hU_ge_powk : 2 ^ k ≤ U.card := by
      have : 2 ^ k ≤ 2 ^ (k + 15) * (k + 6) ^ 4 := by
        have hprod : 1 ≤ 2 ^ 15 * (k + 6) ^ 4 := Nat.mul_pos (by positivity) (by positivity)
        calc
          2 ^ k = 2 ^ k * 1 := by ring
          _ ≤ 2 ^ k * (2 ^ 15 * (k + 6) ^ 4) := Nat.mul_le_mul_left _ hprod
          _ = 2 ^ (k + 15) * (k + 6) ^ 4 := by ring
      exact le_trans this (le_trans hW_card_ge hU_ge_W)
    have hU_powK : 2 ^ K ≤ U.card :=
      le_trans (Nat.pow_le_pow_right (by decide) hKk) hU_ge_powk
    have hk_logU : k ≤ Nat.log 2 U.card := Nat.le_log_of_pow_le (by decide) hU_ge_powk
    have hU_hi : U.card ≤ 2 ^ (k + 17) * (k + 6) ^ 4 := by
      have hcard_U : U.card ≤ W.card + (extNeighborhood H' W).card := by
        dsimp [U, U₀]
        rw [Finset.card_map]
        exact Finset.card_union_le _ _
      have ht_le_k₀ : t ≤ k₀ := by
        dsimp [t, k₀]
        have h1 : 1 ≤ 2 ^ 16 * (k + 6) ^ 2 := by
          have : 1 ≤ (k + 6) ^ 2 := Nat.one_le_pow _ _ (by omega)
          omega
        have h2 : (k + 6) ^ 2 ≤ 2 ^ 16 * (k + 6) ^ 4 := by
          calc
            (k + 6) ^ 2 = (k + 6) ^ 2 * 1 := by ring
            _ ≤ (k + 6) ^ 2 * (2 ^ 16 * (k + 6) ^ 2) := Nat.mul_le_mul_left _ h1
            _ = 2 ^ 16 * (k + 6) ^ 4 := by ring
        calc
          2 ^ k * (k + 6) ^ 2 ≤ 2 ^ k * (2 ^ 16 * (k + 6) ^ 4) := Nat.mul_le_mul_left _ h2
          _ = 2 ^ (k + 16) * (k + 6) ^ 4 := by ring
      have : W.card + (extNeighborhood H' W).card ≤ 2 * k₀ := by omega
      have h2k₀ : 2 * k₀ = 2 ^ (k + 17) * (k + 6) ^ 4 := by dsimp [k₀]; ring
      omega
    have hclosed_W : ∀ w ∈ W.map emb, ∀ z ∈ S, G.Adj w z → z ∈ U := by
      intro w hw z hzS hadj
      obtain ⟨w', hw'W, rfl⟩ := Finset.mem_map.mp hw
      let z' : ↥S := ⟨z, hzS⟩
      change z'.1 ∈ U
      refine Finset.mem_map.mpr ⟨z', ?_, rfl⟩
      by_cases hz'W : z' ∈ W
      · exact Finset.mem_union_left _ hz'W
      · apply Finset.mem_union_right
        simp only [extNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hz'W, w', hw'W, hadj⟩
    have hdeg_W : ∀ w ∈ W.map emb, 2 ^ k + 1 ≤ (S.filter (G.Adj w)).card := by
      intro w hw
      obtain ⟨w', _, rfl⟩ := Finset.mem_map.mp hw
      exact hSdeg w'.1 w'.2
    have h2e : (W.map emb).card * (2 ^ k + 1) ≤ 2 * inducedEdgeCount G U :=
      deg_sum_subset_le_two_mul_inducedEdgeCount G hWU hclosed_W hdeg_W
    rw [Finset.card_map] at h2e
    have hspU := hsp U hU_powK
    have hlog4 : (k + 6) ^ 4 ≤ (Nat.log 2 U.card + 6) ^ 4 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hk_logU 6) 4
    have hcontra : 2 * U.card ^ 2 < 2 * (2 ^ 22 * (Nat.log 2 U.card + 6) ^ 4 * inducedEdgeCount G U) := by
      calc
        2 * U.card ^ 2 ≤ 2 * (2 ^ (k + 17) * (k + 6) ^ 4) ^ 2 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hU_hi 2)
        _ = 2 ^ (2 * k + 35) * (k + 6) ^ 8 := by ring
        _ < 2 ^ 22 * (k + 6) ^ 4 * (2 ^ (k + 15) * (k + 6) ^ 4 * (2 ^ k + 1)) := by
          have hk8_pos : 0 < (k + 6) ^ 8 := by positivity
          have : 2 ^ (2 * k + 35) * (k + 6) ^ 8 <
              2 ^ (2 * k + 37) * (k + 6) ^ 8 := by
            have hlt : 2 ^ (2 * k + 35) < 2 ^ (2 * k + 37) :=
              Nat.pow_lt_pow_right (by decide) (by omega)
            exact Nat.mul_lt_mul_of_pos_right hlt hk8_pos
          have hge : 2 ^ (2 * k + 37) * (k + 6) ^ 8 ≤
              2 ^ 22 * (k + 6) ^ 4 * (2 ^ (k + 15) * (k + 6) ^ 4 * (2 ^ k + 1)) := by
            have : 2 ^ (2 * k + 37) * (k + 6) ^ 8 =
                2 ^ 22 * (k + 6) ^ 4 * (2 ^ (k + 15) * (k + 6) ^ 4 * 2 ^ k) := by ring
            rw [this]
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_left
            omega
          exact lt_of_lt_of_le this hge
        _ ≤ 2 ^ 22 * (k + 6) ^ 4 * (W.card * (2 ^ k + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hW_card_ge)
        _ ≤ 2 ^ 22 * (Nat.log 2 U.card + 6) ^ 4 * (2 * inducedEdgeCount G U) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hlog4) h2e
        _ = 2 * (2 ^ 22 * (Nat.log 2 U.card + 6) ^ 4 * inducedEdgeCount G U) := by ring
    omega
  obtain ⟨u', c', hc'_cyc, hc'_len⟩ := krivelevich_dfs_cycle H' hk₀_pos ht2 hS_gt_k₀ hexp
  -- Lift `c'` from `H' = G.comap emb` to `G` via the injective graph homomorphism `emb`!
  let hom : H' →g G :=
    { toFun := emb
      map_rel' := fun h ↦ h }
  refine ⟨emb u', c'.map hom, hc'_cyc.map emb.injective, ?_⟩
  simpa [t] using hc'_len

open scoped Classical in
/-- Single dyadic-scale peeling step (`k ≥ K`, `20 ≤ K`): given `IsUpperScaleSparse G K` and
`G.edgeFinset.card ≤ Fintype.card V * 2 ^ (k + 1)`, peels cycles until a subgraph `H ≤ G` has
`H.edgeFinset.card ≤ Fintype.card V * 2 ^ k`, while `G \ H` decomposes into at most
`(2 * Fintype.card V) / (k + 6) ^ 2` cycles. -/
lemma peel_dyadic_scale_step {V : Type*} [Fintype V] {K k : ℕ}
    (hK : 20 ≤ K) (hKk : K ≤ k) :
    ∀ (e_rem : ℕ) (G : SimpleGraph V),
      IsUpperScaleSparse G K →
      G.edgeFinset.card = e_rem →
      ∃ H : SimpleGraph V,
        H ≤ G ∧
        H.edgeFinset.card ≤ Fintype.card V * 2 ^ k ∧
        ∃ c_cnt : ℕ,
          c_cnt * (2 ^ k * (k + 6) ^ 2) + H.edgeFinset.card ≤ G.edgeFinset.card ∧
          HasCycleEdgeDecomp (G \ H) c_cnt := by
  intro e_rem
  induction e_rem using Nat.strongRecOn with
  | ind e_rem ih =>
    intro G hsp hcard
    by_cases hle : G.edgeFinset.card ≤ Fintype.card V * 2 ^ k
    · refine ⟨G, le_rfl, hle, 0, by simp, ?_⟩
      rw [sdiff_self]
      exact HasCycleEdgeDecomp.bot
    · push Not at hle
      obtain ⟨u, c, hc_cyc, hc_len⟩ := exists_long_cycle_of_upperScaleSparse_gt hK hKk hsp hle
      let G' : SimpleGraph V := G \ c.toSubgraph.spanningCoe
      set m' := G'.edgeFinset.card
      have hcard_eq : ∀ (inst : Fintype G'.edgeSet),
          (@edgeFinset V G' inst).card = m' := by
        intro inst; congr 1; ext e; simp [mem_edgeFinset]
      have hcard_G' : m' + c.length = G.edgeFinset.card := by
        rw [← hcard_eq _]
        exact card_edgeFinset_sdiff_cycle hc_cyc
      have hc_pos : 0 < c.length := by omega
      have he'_lt : m' < e_rem := by omega
      obtain ⟨H, hHG', hH_card, c_cnt, hcnt_bound, hdec'⟩ :=
        ih m' he'_lt G' (hsp.mono sdiff_le) (hcard_eq _)
      rw [hcard_eq _] at hcnt_bound
      have hHG : H ≤ G := hHG'.trans sdiff_le
      refine ⟨H, hHG, hH_card, c_cnt + 1, ?_, ?_⟩
      · have hlen_ge : 2 ^ k * (k + 6) ^ 2 ≤ c.length := by omega
        calc
          (c_cnt + 1) * (2 ^ k * (k + 6) ^ 2) + H.edgeFinset.card
            = c_cnt * (2 ^ k * (k + 6) ^ 2) + H.edgeFinset.card + 2 ^ k * (k + 6) ^ 2 := by ring
          _ ≤ G'.edgeFinset.card + c.length := Nat.add_le_add hcnt_bound hlen_ge
          _ = G.edgeFinset.card := hcard_G'
      · let C_gr : SimpleGraph V := c.toSubgraph.spanningCoe
        have hdisj_C_G'H : Disjoint C_gr (G' \ H) := by
          rw [disjoint_iff_inf_le]
          intro a b ⟨hC, hG'H⟩
          rw [sdiff_adj] at hG'H
          have hG' := hG'H.1
          dsimp [G'] at hG'
          rw [sdiff_adj] at hG'
          exact hG'.2 hC
        have hsup_eq : C_gr ⊔ (G' \ H) = G \ H := by
          ext a b
          simp only [C_gr, G', sup_adj, sdiff_adj]
          constructor
          · rintro (hC | ⟨⟨hG, hnC⟩, hnH⟩)
            · refine ⟨c.toSubgraph.adj_sub hC, fun hH ↦ ?_⟩
              have hG' := hHG' hH
              dsimp [G'] at hG'
              rw [sdiff_adj] at hG'
              exact hG'.2 hC
            · exact ⟨hG, hnH⟩
          · rintro ⟨hG, hnH⟩
            by_cases hC : c.toSubgraph.spanningCoe.Adj a b
            · exact Or.inl hC
            · exact Or.inr ⟨⟨hG, hC⟩, hnH⟩
        have hC_dec : HasCycleEdgeDecomp C_gr 1 := HasCycleEdgeDecomp.of_walk_isCycle hc_cyc
        have hcomb := hC_dec.sup_disjoint hdisj_C_G'H hdec'
        rw [hsup_eq, add_comm] at hcomb
        exact hcomb

open scoped Classical in
/-- Corollary of `peel_dyadic_scale_step` when `G.edgeFinset.card ≤ Fintype.card V * 2 ^ (k + 1)`:
at most `(2 * Fintype.card V) / (k + 6) ^ 2` cycles are peeled to reach `≤ Fintype.card V * 2 ^ k` edges. -/
lemma peel_dyadic_scale_step_bounded {V : Type*} [Fintype V] {G : SimpleGraph V} {K k : ℕ}
    (hK : 20 ≤ K) (hKk : K ≤ k)
    (hsp : IsUpperScaleSparse G K)
    (hhi : G.edgeFinset.card ≤ Fintype.card V * 2 ^ (k + 1)) :
    ∃ H : SimpleGraph V,
      H ≤ G ∧
      H.edgeFinset.card ≤ Fintype.card V * 2 ^ k ∧
      HasCycleEdgeDecomp (G \ H) ((2 * Fintype.card V) / (k + 6) ^ 2) := by
  obtain ⟨H, hHG, hH_card, c_cnt, hcnt, hdec⟩ :=
    peel_dyadic_scale_step hK hKk G.edgeFinset.card G hsp rfl
  refine ⟨H, hHG, hH_card, hdec.mono ?_⟩
  have hpos : 0 < (k + 6) ^ 2 := by positivity
  rw [Nat.le_div_iff_mul_le hpos]
  have hpow_pos : 0 < 2 ^ k := by positivity
  have hmul : 2 ^ k * (c_cnt * (k + 6) ^ 2) ≤ 2 ^ k * (2 * Fintype.card V) := by
    calc
      2 ^ k * (c_cnt * (k + 6) ^ 2) = c_cnt * (2 ^ k * (k + 6) ^ 2) := by ring
      _ ≤ G.edgeFinset.card := by omega
      _ ≤ Fintype.card V * 2 ^ (k + 1) := hhi
      _ = 2 ^ k * (2 * Fintype.card V) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpow_pos

open scoped Classical in
/-- **Global Scale-Descent Cycle Peeling Theorem**:
If `20 ≤ K` and `IsUpperScaleSparse G K`, we can peel cycles from `G` leaving a subgraph `H ≤ G`
with `H.edgeFinset.card ≤ Fintype.card V * 2 ^ (K + 1)`, such that `G \ H` decomposes into at
most `Fintype.card V` cycles (in fact `≤ Fintype.card V / 10`). -/
theorem peel_long_cycles_of_upper_scaleSparse {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K : ℕ} (hK : 20 ≤ K) (hsp : IsUpperScaleSparse G K) :
    ∃ H : SimpleGraph V,
      H ≤ G ∧
      H.edgeFinset.card ≤ Fintype.card V * 2 ^ (K + 1) ∧
      HasCycleEdgeDecomp (G \ H) (Fintype.card V) := by
  let m := Fintype.card V
  have hG_top : G.edgeFinset.card ≤ m * 2 ^ m := by
    have h2 : 2 * G.edgeFinset.card ≤ m ^ 2 := by
      have := two_mul_inducedEdgeCount_le_sq G Finset.univ
      rwa [Finset.card_univ, inducedEdgeCount_univ] at this
    have hm_pow : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    nlinarith
  let top := max (K + 1) m
  have hG_top' : G.edgeFinset.card ≤ m * 2 ^ top := by
    refine le_trans hG_top (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide) ?_))
    exact le_max_right _ _
  have hK1_le_top : K + 1 ≤ top := le_max_left _ _
  -- Descend `s` steps from `top` down to `K + 1`:
  have hchain : ∀ s : ℕ, K + 1 + s ≤ top →
      ∃ H : SimpleGraph V,
        H ≤ G ∧
        H.edgeFinset.card ≤ m * 2 ^ (top - s) ∧
        HasCycleEdgeDecomp (G \ H)
          (∑ i ∈ Finset.range s, (2 * m) / (top - 1 - i + 6) ^ 2) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨G, le_rfl, by simpa using hG_top', ?_⟩
      rw [sdiff_self, Finset.sum_range_zero]
      exact HasCycleEdgeDecomp.bot
    | succ s ih =>
      intro hs
      obtain ⟨H₀, hH₀_le, hH₀_card, hdec₀⟩ := ih (by omega)
      let k := top - (s + 1)
      have hKk : K ≤ k := by dsimp [k]; omega
      have hk_succ : top - s = k + 1 := by dsimp [k]; omega
      rw [hk_succ] at hH₀_card
      obtain ⟨H₁, hH₁_le, hH₁_card, hdec₁⟩ :=
        peel_dyadic_scale_step_bounded hK hKk (hsp.mono hH₀_le) hH₀_card
      refine ⟨H₁, hH₁_le.trans hH₀_le, hH₁_card, ?_⟩
      have hdisj : Disjoint (G \ H₀) (H₀ \ H₁) := by
        rw [disjoint_iff_inf_le]
        intro a b ⟨h1, h2⟩
        rw [sdiff_adj] at h1 h2
        exact h1.2 h2.1
      have hsup : (G \ H₀) ⊔ (H₀ \ H₁) = G \ H₁ := by
        ext a b
        simp only [sup_adj, sdiff_adj]
        constructor
        · rintro (⟨hG, hn0⟩ | ⟨h0, hn1⟩)
          · exact ⟨hG, fun h1 ↦ hn0 (hH₁_le h1)⟩
          · exact ⟨hH₀_le h0, hn1⟩
        · rintro ⟨hG, hn1⟩
          by_cases h0 : H₀.Adj a b
          · exact Or.inr ⟨h0, hn1⟩
          · exact Or.inl ⟨hG, h0⟩
      have hk_eq : top - 1 - s = k := by dsimp [k]; omega
      rw [Finset.sum_range_succ, hk_eq]
      have hcomb := hdec₀.sup_disjoint hdisj hdec₁
      rwa [hsup] at hcomb
  let s_tot := top - (K + 1)
  obtain ⟨H, hHG, hH_card, hdec⟩ := hchain s_tot (by omega)
  have htop_sub : top - s_tot = K + 1 := by omega
  rw [htop_sub] at hH_card
  refine ⟨H, hHG, hH_card, hdec.mono ?_⟩
  -- Telescoping upper bound on `∑ i ∈ range s_tot, (2 * m) / (top - 1 - i + 6) ^ 2 ≤ m`
  have hsum_real : ((∑ i ∈ Finset.range s_tot, (2 * m) / (top - 1 - i + 6) ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
    push_cast
    calc
      ∑ i ∈ Finset.range s_tot, (((2 * m) / (top - 1 - i + 6) ^ 2 : ℕ) : ℝ)
        ≤ ∑ i ∈ Finset.range s_tot,
            (2 * (m : ℝ)) * (1 / ((top - 1 - i + 5 : ℕ) : ℝ) - 1 / ((top - 1 - i + 6 : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_range] at hi
          have hdiv_le : (((2 * m) / (top - 1 - i + 6) ^ 2 : ℕ) : ℝ) ≤
              (2 * (m : ℝ)) / (((top - 1 - i + 6 : ℕ) : ℝ) ^ 2) := by
            have := Nat.div_mul_le_self (2 * m) ((top - 1 - i + 6) ^ 2)
            have hcast : (((2 * m) / (top - 1 - i + 6) ^ 2 : ℕ) : ℝ) *
                (((top - 1 - i + 6 : ℕ) : ℝ) ^ 2) ≤ 2 * (m : ℝ) := by exact_mod_cast this
            have hpos : (0 : ℝ) < (((top - 1 - i + 6 : ℕ) : ℝ) ^ 2) := by positivity
            exact (le_div_iff₀ hpos).mpr hcast
          refine le_trans hdiv_le ?_
          have h1 : (0 : ℝ) < ((top - 1 - i + 5 : ℕ) : ℝ) := by positivity
          have h2 : (0 : ℝ) < ((top - 1 - i + 6 : ℕ) : ℝ) := by positivity
          have hsub_eq : 1 / ((top - 1 - i + 5 : ℕ) : ℝ) - 1 / ((top - 1 - i + 6 : ℕ) : ℝ) =
              1 / (((top - 1 - i + 5 : ℕ) : ℝ) * ((top - 1 - i + 6 : ℕ) : ℝ)) := by
            rw [div_sub_div _ _ (ne_of_gt h1) (ne_of_gt h2)]
            have : ((top - 1 - i + 6 : ℕ) : ℝ) - ((top - 1 - i + 5 : ℕ) : ℝ) = 1 := by
              push_cast; ring
            rw [one_mul, mul_one, this]
          rw [hsub_eq]
          have hprod_le : ((top - 1 - i + 5 : ℕ) : ℝ) * ((top - 1 - i + 6 : ℕ) : ℝ) ≤
              (((top - 1 - i + 6 : ℕ) : ℝ) ^ 2) := by
            have : ((top - 1 - i + 5 : ℕ) : ℝ) ≤ ((top - 1 - i + 6 : ℕ) : ℝ) := by
              exact_mod_cast (Nat.le_succ _)
            nlinarith
          have hinv : 1 / (((top - 1 - i + 6 : ℕ) : ℝ) ^ 2) ≤
              1 / (((top - 1 - i + 5 : ℕ) : ℝ) * ((top - 1 - i + 6 : ℕ) : ℝ)) :=
            one_div_le_one_div_of_le (mul_pos h1 h2) hprod_le
          have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
          simpa [div_eq_mul_inv] using this
      _ = (2 * (m : ℝ)) *
          ∑ i ∈ Finset.range s_tot,
            (1 / ((K + 1 + (s_tot - 1 - i) + 5 : ℕ) : ℝ) -
              1 / ((K + 1 + (s_tot - 1 - i) + 6 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          have hidx : top - 1 - i = K + 1 + (s_tot - 1 - i) := by omega
          rw [hidx]
      _ = (2 * (m : ℝ)) *
          ∑ j ∈ Finset.range s_tot,
            (1 / ((K + 6 + j : ℕ) : ℝ) - 1 / ((K + 6 + (j + 1) : ℕ) : ℝ)) := by
          congr 1
          rw [← Finset.sum_range_reflect]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          have hsub_j : s_tot - 1 - (s_tot - 1 - j) = j := by omega
          have h1 : K + 1 + j + 5 = K + 6 + j := by omega
          have h2 : K + 1 + j + 6 = K + 6 + (j + 1) := by omega
          rw [hsub_j, h1, h2]
      _ = (2 * (m : ℝ)) * (1 / ((K + 6 : ℕ) : ℝ) - 1 / ((K + 6 + s_tot : ℕ) : ℝ)) := by
          congr 1
          have := Finset.sum_range_sub' (fun j : ℕ ↦ 1 / ((K + 6 + j : ℕ) : ℝ)) s_tot
          simpa using this
      _ ≤ (2 * (m : ℝ)) * (1 / ((K + 6 : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : (0 : ℝ) ≤ 1 / ((K + 6 + s_tot : ℕ) : ℝ) := by positivity
          linarith
      _ ≤ (m : ℝ) := by
          have hK26 : (2 : ℝ) ≤ ((K + 6 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 ≤ K + 6 by omega)
          have hinv : 1 / ((K + 6 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) :=
            one_div_le_one_div_of_le (by norm_num) hK26
          nlinarith
  exact_mod_cast hsum_real

/- ### Part 3: `7`-Averaging Cut-Dense Extraction Theorem -/

/-- Pure `ℕ` polynomial inequality for `7`-averaging:
if `1 ≤ w` and `6 * w < a`, then `27 * w * a ^ 2 < 4 * (w + a) ^ 3`. -/
lemma seven_averaging_poly_lt {w a : ℕ} (hw : 1 ≤ w) (ha : 6 * w < a) :
    27 * w * a ^ 2 < 4 * (w + a) ^ 3 := by
  let d := a - 6 * w
  have hd : 1 ≤ d := by omega
  have ha_eq : a = 6 * w + d := by omega
  rw [ha_eq]
  have hid : 4 * (w + (6 * w + d)) ^ 3 =
      27 * w * (6 * w + d) ^ 2 + (400 * w ^ 3 + 264 * w ^ 2 * d + 57 * w * d ^ 2 + 4 * d ^ 3) := by
    ring
  rw [hid]
  have hpos : 0 < 400 * w ^ 3 + 264 * w ^ 2 * d + 57 * w * d ^ 2 + 4 * d ^ 3 := by positivity
  omega

open Classical in
/-- Subset-averaging lemma: if `Q = W ∪ R` (`Disjoint W R`), `inducedEdgeCount G R = 0`, and
`r ≤ R.card`, there exists `B ⊆ R` with `B.card = r` such that
`R.card * inducedEdgeCount G (W ∪ B) ≥ r * inducedEdgeCount G Q`. -/
lemma exists_subset_inter_edge_avg {V : Type*} [Fintype V] (G : SimpleGraph V)
    {W R : Finset V} (_hdisj : Disjoint W R) (hR_zero : inducedEdgeCount G R = 0)
    {r : ℕ} (hr : r ≤ R.card) :
    ∃ B : Finset V, B ⊆ R ∧ B.card = r ∧
      r * inducedEdgeCount G (W ∪ R) ≤ R.card * inducedEdgeCount G (W ∪ B) := by
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨∅, Finset.empty_subset R, Finset.card_empty, by simp⟩
  have ha_pos : 0 < R.card := by omega
  let ℱ := R.powersetCard r
  have hℱ_card : ℱ.card = Nat.choose R.card r := Finset.card_powersetCard r R
  have hℱ_pos : 0 < ℱ.card := by
    rw [hℱ_card]
    exact Nat.choose_pos hr
  let Eq := G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ W ∪ R)
  -- Double count pairs `(B, e)` with `B ∈ ℱ` and `e` induced on `W ∪ B`
  have hsum_ge :
      r * Eq.card * ℱ.card ≤ R.card * ∑ B ∈ ℱ, inducedEdgeCount G (W ∪ B) := by
    have hsum_swap :
        ∑ B ∈ ℱ, inducedEdgeCount G (W ∪ B) =
          ∑ e ∈ Eq, (ℱ.filter (fun B ↦ ∀ x ∈ e, x ∈ W ∪ B)).card := by
      have h1 : ∀ B ∈ ℱ, inducedEdgeCount G (W ∪ B) =
          (Eq.filter (fun e ↦ ∀ x ∈ e, x ∈ W ∪ B)).card := by
        intro B hB
        have hBR : B ⊆ R := (Finset.mem_powersetCard.mp hB).1
        unfold inducedEdgeCount
        congr 1
        ext e
        simp only [Eq, Finset.mem_filter]
        refine ⟨fun ⟨he, hWB⟩ ↦ ⟨⟨he, fun x hx ↦ ?_⟩, hWB⟩, fun ⟨⟨he, _⟩, hWB⟩ ↦ ⟨he, hWB⟩⟩
        rcases Finset.mem_union.mp (hWB x hx) with hxW | hxB
        · exact Finset.mem_union_left R hxW
        · exact Finset.mem_union_right W (hBR hxB)
      rw [Finset.sum_congr rfl h1]
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hsum_swap, Finset.mul_sum]
    have hper_edge : ∀ e ∈ Eq,
        r * ℱ.card ≤ R.card * (ℱ.filter (fun B ↦ ∀ x ∈ e, x ∈ W ∪ B)).card := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, heWR⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeFinset, mem_edgeSet] at heG
        have hu := heWR u (Sym2.mem_mk_left u v)
        have hv := heWR v (Sym2.mem_mk_right u v)
        rcases Finset.mem_union.mp hu with huW | huR <;>
          rcases Finset.mem_union.mp hv with hvW | hvR
        · -- Both in `W`: belongs to ALL `B ∈ ℱ`!
          have hall : ℱ.filter (fun B ↦ ∀ x ∈ s(u, v), x ∈ W ∪ B) = ℱ := by
            refine Finset.filter_true_of_mem fun B _ x hx ↦ ?_
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact Finset.mem_union_left B huW
            · exact Finset.mem_union_left B hvW
          rw [hall]
          exact Nat.mul_le_mul_right ℱ.card hr
        · -- `u ∈ W`, `v ∈ R`: belongs to `{B ∈ ℱ : v ∈ B}` of size `choose (R.card - 1) (r - 1)`
          have hfilt_ge : ((R.erase v).powersetCard (r - 1)).image (insert v) ⊆
              ℱ.filter (fun B ↦ ∀ x ∈ s(u, v), x ∈ W ∪ B) := by
            intro B hB
            obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
            rcases Finset.mem_powersetCard.mp hB' with ⟨hB'sub, hB'card⟩
            have hv_not : v ∉ B' := fun h ↦ (Finset.mem_erase.mp (hB'sub h)).1 rfl
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hvR, hB'sub.trans (Finset.erase_subset v R)⟩, ?_⟩, ?_⟩
            · rw [Finset.card_insert_of_notMem hv_not, hB'card]; omega
            · intro x hx
              rcases Sym2.mem_iff.mp hx with hxu | hxv
              · rw [hxu]; exact Finset.mem_union.mpr (Or.inl huW)
              · rw [hxv]; exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self v B'))
          have hinj : Set.InjOn (insert v) ((R.erase v).powersetCard (r - 1) : Set (Finset V)) := by
            intro B₁ hB₁ B₂ hB₂ hEq
            have hv₁ : v ∉ B₁ := fun h ↦
              (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB₁).1 h)).1 rfl
            have hv₂ : v ∉ B₂ := fun h ↦
              (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB₂).1 h)).1 rfl
            have := congrArg (fun S : Finset V ↦ S.erase v) hEq
            simpa [Finset.erase_insert hv₁, Finset.erase_insert hv₂] using this
          have hcard_choose : Nat.choose (R.card - 1) (r - 1) ≤
              (ℱ.filter (fun B ↦ ∀ x ∈ s(u, v), x ∈ W ∪ B)).card := by
            calc
              Nat.choose (R.card - 1) (r - 1)
                = ((R.erase v).powersetCard (r - 1)).card := by
                  rw [Finset.card_powersetCard, Finset.card_erase_of_mem hvR]
              _ = (((R.erase v).powersetCard (r - 1)).image (insert v)).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (ℱ.filter (fun B ↦ ∀ x ∈ s(u, v), x ∈ W ∪ B)).card :=
                  Finset.card_le_card hfilt_ge
          have hident : R.card * Nat.choose (R.card - 1) (r - 1) = r * Nat.choose R.card r := by
            have ha1 : R.card - 1 + 1 = R.card := by omega
            have hr1 : r - 1 + 1 = r := by omega
            have := Nat.add_one_mul_choose_eq (R.card - 1) (r - 1)
            rw [ha1, hr1] at this
            linarith
          rw [hℱ_card, ← hident]
          exact Nat.mul_le_mul_left R.card hcard_choose
        · -- `u ∈ R`, `v ∈ W`: symmetric!
          have hfilt_ge : ((R.erase u).powersetCard (r - 1)).image (insert u) ⊆
              ℱ.filter (fun B ↦ ∀ x ∈ s(u, v), x ∈ W ∪ B) := by
            intro B hB
            obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
            rcases Finset.mem_powersetCard.mp hB' with ⟨hB'sub, hB'card⟩
            have hu_not : u ∉ B' := fun h ↦ (Finset.mem_erase.mp (hB'sub h)).1 rfl
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.insert_subset_iff.mpr ⟨huR, hB'sub.trans (Finset.erase_subset u R)⟩, ?_⟩, ?_⟩
            · rw [Finset.card_insert_of_notMem hu_not, hB'card]; omega
            · intro x hx
              rcases Sym2.mem_iff.mp hx with hxu | hxv
              · rw [hxu]; exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self u B'))
              · rw [hxv]; exact Finset.mem_union.mpr (Or.inl hvW)
          have hinj : Set.InjOn (insert u) ((R.erase u).powersetCard (r - 1) : Set (Finset V)) := by
            intro B₁ hB₁ B₂ hB₂ hEq
            have hu₁ : u ∉ B₁ := fun h ↦
              (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB₁).1 h)).1 rfl
            have hu₂ : u ∉ B₂ := fun h ↦
              (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB₂).1 h)).1 rfl
            have := congrArg (fun S : Finset V ↦ S.erase u) hEq
            simpa [Finset.erase_insert hu₁, Finset.erase_insert hu₂] using this
          have hcard_choose : Nat.choose (R.card - 1) (r - 1) ≤
              (ℱ.filter (fun B ↦ ∀ x ∈ s(u, v), x ∈ W ∪ B)).card := by
            calc
              Nat.choose (R.card - 1) (r - 1)
                = ((R.erase u).powersetCard (r - 1)).card := by
                  rw [Finset.card_powersetCard, Finset.card_erase_of_mem huR]
              _ = (((R.erase u).powersetCard (r - 1)).image (insert u)).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (ℱ.filter (fun B ↦ ∀ x ∈ s(u, v), x ∈ W ∪ B)).card :=
                  Finset.card_le_card hfilt_ge
          have hident : R.card * Nat.choose (R.card - 1) (r - 1) = r * Nat.choose R.card r := by
            have ha1 : R.card - 1 + 1 = R.card := by omega
            have hr1 : r - 1 + 1 = r := by omega
            have := Nat.add_one_mul_choose_eq (R.card - 1) (r - 1)
            rw [ha1, hr1] at this
            linarith
          rw [hℱ_card, ← hident]
          exact Nat.mul_le_mul_left R.card hcard_choose
        · -- Both in `R`: impossible since `inducedEdgeCount G R = 0`!
          exfalso
          have hmemR : s(u, v) ∈ G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ R) := by
            rw [Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
            refine ⟨heG, fun x hx ↦ ?_⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
          have hpos_R : 0 < inducedEdgeCount G R :=
            Finset.card_pos.mpr ⟨s(u, v), hmemR⟩
          omega
    calc
      r * Eq.card * ℱ.card = ∑ _e ∈ Eq, r * ℱ.card := by
        rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ e ∈ Eq, R.card * (ℱ.filter (fun B ↦ ∀ x ∈ e, x ∈ W ∪ B)).card :=
        Finset.sum_le_sum hper_edge
  -- Pigeonhole over `B ∈ ℱ`
  by_contra hnone
  push Not at hnone
  have hsum_lt : ∑ B ∈ ℱ, R.card * inducedEdgeCount G (W ∪ B) <
      ∑ _B ∈ ℱ, r * Eq.card := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hℱ_pos)
    intro B hB
    rcases Finset.mem_powersetCard.mp hB with ⟨hBR, hBcard⟩
    exact hnone B hBR hBcard
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm ℱ.card] at hsum_lt
  omega

open Classical in
/-- **`7`-Averaging Cut-Dense Subset Extraction Theorem**:
Suppose `inducedEdgeCount G reg = 0` and `S₀ ⊆ V` (`2 ^ 3400 ≤ S₀.card`) violates
`IsUpperScaleSparse`:
`S₀.card ^ 2 < 2 ^ 22 * (Nat.log 2 S₀.card + 6) ^ 4 * inducedEdgeCount G S₀`.
Then maximizing `score(A) = inducedEdgeCount G A ^ 2 / A.card ^ 3` over nonempty `A ⊆ S₀` yields
a cut-dense subset `Q ⊆ S₀` that ALSO satisfies **`Q.card ≤ 7 * (Q \ reg).card`**! -/
theorem seven_averaging_cutDense_of_not_upperScaleSparse {V : Type*} [Fintype V]
    {G : SimpleGraph V} {reg S₀ : Finset V}
    (hreg_zero : inducedEdgeCount G reg = 0)
    (hS₀_card : scaleSparseBase ≤ S₀.card)
    (hS₀_dense : S₀.card ^ 2 < 2 ^ 22 * (Nat.log 2 S₀.card + 6) ^ 4 * inducedEdgeCount G S₀) :
    ∃ Q : Finset V,
      let emb : ↥Q ↪ V := Function.Embedding.subtype (· ∈ Q)
      Q ⊆ S₀ ∧
      Q.card ≤ 7 * (Q \ reg).card ∧
      3187 ≤ Nat.log 2 Q.card ∧
      S₀.card ≤ 2 ^ 42 * (Nat.log 2 S₀.card + 6) ^ 8 * Q.card ∧
      Q.card ^ 2 * inducedEdgeCount G S₀ ≤ S₀.card ^ 2 * inducedEdgeCount G Q ∧
      ∀ X : Finset ↥Q,
        X.card * (Q.card - X.card) ≤
          2 ^ (Nat.log 2 Q.card / 32) * cutEdgeCount (G.comap emb) X := by
  -- Repeat the exact `score`-maximizer selection from `exists_cutDense_subset_of_dense`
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
      push_cast; dsimp [q, e]; linarith
    exact_mod_cast hnat_cast
  have hmax_S₀ : q ^ 3 * e₀ ^ 2 ≤ s₀ ^ 3 * e ^ 2 :=
    hmax_nat S₀ Finset.Subset.rfl (Finset.card_pos.mp hS₀_pos)
  have hdensity_mono : q ^ 2 * e₀ ≤ s₀ ^ 2 * e := by
    apply nat_le_of_sq_le_sq
    calc
      (q ^ 2 * e₀) ^ 2 = q * (q ^ 3 * e₀ ^ 2) := by ring
      _ ≤ s₀ * (s₀ ^ 3 * e ^ 2) := Nat.mul_le_mul hq_le_s₀ hmax_S₀
      _ = (s₀ ^ 2 * e) ^ 2 := by ring
  have he_pos : 0 < e := by
    have he₀_pos : 0 < e₀ := by
      by_contra h0
      have : e₀ = 0 := by omega
      dsimp [e₀] at this
      rw [this, mul_zero] at hS₀_dense
      omega
    have hlhs_pos : 0 < q ^ 2 * e₀ := Nat.mul_pos (pow_pos hq_pos 2) he₀_pos
    have hrhs_pos : 0 < s₀ ^ 2 * e := lt_of_lt_of_le hlhs_pos hdensity_mono
    exact Nat.pos_of_mul_pos_left hrhs_pos
  -- Prove `7`-averaging: `q ≤ 7 * (Q \ reg).card`!
  have h7_avg : q ≤ 7 * (Q \ reg).card := by
    let W := Q \ reg
    let R := Q ∩ reg
    have hdisj_WR : Disjoint W R := by
      rw [Finset.disjoint_left]
      intro x hxW hxR
      exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_inter.mp hxR).2
    have hunion_WR : W ∪ R = Q := Finset.sdiff_union_inter Q reg
    have hq_eq : q = W.card + R.card := by
      dsimp [q]
      rw [← hunion_WR, Finset.card_union_of_disjoint hdisj_WR]
    have hR_zero : inducedEdgeCount G R = 0 := by
      have hle : inducedEdgeCount G R ≤ inducedEdgeCount G reg := by
        unfold inducedEdgeCount
        apply Finset.card_le_card
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huG, huR⟩
        exact Finset.mem_filter.mpr ⟨huG, fun x hx ↦ (Finset.mem_inter.mp (huR x hx)).2⟩
      omega
    have hw_pos : 1 ≤ W.card := by
      by_contra hw0
      have hw_eq : W = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hw_eq, Finset.empty_union] at hunion_WR
      dsimp [e] at he_pos
      rw [← hunion_WR, hR_zero] at he_pos
      omega
    by_contra hgt7
    push Not at hgt7
    change 7 * W.card < q at hgt7
    have ha_gt : 6 * W.card < R.card := by omega
    have h2w_le : 2 * W.card ≤ R.card := by omega
    obtain ⟨B, hBR, hBcard, havg⟩ :=
      exists_subset_inter_edge_avg G hdisj_WR hR_zero h2w_le
    rw [hunion_WR] at havg
    have hdisj_WB : Disjoint W B := hdisj_WR.mono_right hBR
    have hWB_card : (W ∪ B).card = 3 * W.card := by
      rw [Finset.card_union_of_disjoint hdisj_WB, hBcard]; ring
    have hWB_sub : W ∪ B ⊆ S₀ := by
      have hWQ : W ⊆ Q := Finset.sdiff_subset
      have hBQ : B ⊆ Q := hBR.trans Finset.inter_subset_left
      exact (Finset.union_subset hWQ hBQ).trans hQ_sub
    have hWB_ne : (W ∪ B).Nonempty := Finset.card_pos.mp (by omega)
    have hmax_WB := hmax_nat (W ∪ B) hWB_sub hWB_ne
    rw [hWB_card] at hmax_WB
    -- Combine `2 * W.card * e ≤ R.card * inducedEdgeCount G (W ∪ B)` with `hmax_WB`
    have hineq1 : q ^ 3 * (2 * W.card * e) ^ 2 ≤ R.card ^ 2 * ((3 * W.card) ^ 3 * e ^ 2) := by
      calc
        q ^ 3 * (2 * W.card * e) ^ 2
          ≤ q ^ 3 * (R.card * inducedEdgeCount G (W ∪ B)) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left havg 2)
        _ = R.card ^ 2 * (q ^ 3 * inducedEdgeCount G (W ∪ B) ^ 2) := by ring
        _ ≤ R.card ^ 2 * ((3 * W.card) ^ 3 * e ^ 2) :=
            Nat.mul_le_mul_left _ hmax_WB
    have hcancel : (W.card ^ 2 * e ^ 2) * (4 * (W.card + R.card) ^ 3) ≤
        (W.card ^ 2 * e ^ 2) * (27 * W.card * R.card ^ 2) := by
      rw [hq_eq] at hineq1
      calc
        (W.card ^ 2 * e ^ 2) * (4 * (W.card + R.card) ^ 3)
          = (W.card + R.card) ^ 3 * (2 * W.card * e) ^ 2 := by ring
        _ ≤ R.card ^ 2 * ((3 * W.card) ^ 3 * e ^ 2) := hineq1
        _ = (W.card ^ 2 * e ^ 2) * (27 * W.card * R.card ^ 2) := by ring
    have hwe_pos : 0 < W.card ^ 2 * e ^ 2 :=
      Nat.mul_pos (pow_pos hw_pos 2) (pow_pos he_pos 2)
    have hpoly_le : 4 * (W.card + R.card) ^ 3 ≤ 27 * W.card * R.card ^ 2 :=
      Nat.le_of_mul_le_mul_left hcancel hwe_pos
    have hpoly_lt := seven_averaging_poly_lt hw_pos ha_gt
    omega
  -- Establish the remaining conclusions identically to `exists_cutDense_subset_of_dense`
  have h2e_le : 2 * e ≤ q ^ 2 := two_mul_inducedEdgeCount_le_sq G Q
  have h4e₀_sq : 4 * e₀ ^ 2 ≤ s₀ ^ 3 * q := by
    have h4 : 4 * q ^ 3 * e₀ ^ 2 ≤ q ^ 4 * s₀ ^ 3 := by
      calc
        4 * q ^ 3 * e₀ ^ 2 = 4 * (q ^ 3 * e₀ ^ 2) := by ring
        _ ≤ 4 * (s₀ ^ 3 * e ^ 2) := Nat.mul_le_mul_left 4 hmax_S₀
        _ = s₀ ^ 3 * (2 * e) ^ 2 := by ring
        _ ≤ s₀ ^ 3 * (q ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2e_le 2)
        _ = q ^ 4 * s₀ ^ 3 := by ring
    have hmul : q ^ 3 * (4 * e₀ ^ 2) ≤ q ^ 3 * (s₀ ^ 3 * q) := by linarith
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  let k₀ := Nat.log 2 s₀
  have hs₀_bound : s₀ ≤ 2 ^ 42 * (k₀ + 6) ^ 8 * q := by
    have hd_le : s₀ ^ 2 ≤ 2 ^ 22 * (k₀ + 6) ^ 4 * e₀ := le_of_lt hS₀_dense
    have hsq_d : 4 * s₀ ^ 4 ≤ (2 ^ 22 * (k₀ + 6) ^ 4) ^ 2 * (4 * e₀ ^ 2) := by
      calc
        4 * s₀ ^ 4 = 4 * (s₀ ^ 2) ^ 2 := by ring
        _ ≤ 4 * (2 ^ 22 * (k₀ + 6) ^ 4 * e₀) ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hd_le 2)
        _ = (2 ^ 22 * (k₀ + 6) ^ 4) ^ 2 * (4 * e₀ ^ 2) := by ring
    have hchain := le_trans hsq_d (Nat.mul_le_mul_left _ h4e₀_sq)
    have hrew : 4 * s₀ ^ 3 * s₀ ≤ 4 * s₀ ^ 3 * (2 ^ 42 * (k₀ + 6) ^ 8 * q) := by
      calc
        4 * s₀ ^ 3 * s₀ = 4 * s₀ ^ 4 := by ring
        _ ≤ (2 ^ 22 * (k₀ + 6) ^ 4) ^ 2 * (s₀ ^ 3 * q) := hchain
        _ = 4 * s₀ ^ 3 * (2 ^ 42 * (k₀ + 6) ^ 8 * q) := by ring
    exact Nat.le_of_mul_le_mul_left hrew (by positivity)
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
      _ ≤ 2 ^ (k₀ / 16) := Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega)
  have hq_pow : 2 ^ (k₀ - k₀ / 16) ≤ q := by
    have hs₀_pow : 2 ^ k₀ ≤ s₀ := Nat.pow_log_le_self 2 (by omega)
    have hprod : 2 ^ (k₀ / 16) * 2 ^ (k₀ - k₀ / 16) ≤ 2 ^ (k₀ / 16) * q := by
      calc
        2 ^ (k₀ / 16) * 2 ^ (k₀ - k₀ / 16) = 2 ^ k₀ := by
          rw [← pow_add]; congr 1; omega
        _ ≤ s₀ := hs₀_pow
        _ ≤ 2 ^ 42 * (k₀ + 6) ^ 8 * q := hs₀_bound
        _ ≤ 2 ^ (k₀ / 16) * q := Nat.mul_le_mul_right q hpow8_le
    exact Nat.le_of_mul_le_mul_left hprod (by positivity)
  have hlog_q : 3187 ≤ Nat.log 2 q := by
    have h3187 : 3187 ≤ k₀ - k₀ / 16 := by omega
    exact le_trans h3187 (Nat.le_log_of_pow_le (by decide) hq_pow)
  let emb : ↥Q ↪ V := Function.Embedding.subtype (· ∈ Q)
  refine ⟨Q, hQ_sub, h7_avg, hlog_q, hs₀_bound, hdensity_mono, ?_⟩
  intro X
  let p := X.card
  let u := q - p
  have hp_le_q : p ≤ q := by
    have := X.card_le_univ
    rwa [Fintype.card_coe] at this
  have hpq : p + u = q := by omega
  by_cases hp0 : p = 0
  · dsimp [p] at hp0; rw [hp0]; simp
  by_cases hu0 : u = 0
  · have hp_eq : X.card = Q.card := by omega
    rw [hp_eq, Nat.sub_self, mul_zero]; exact Nat.zero_le _
  let X_V := X.map emb
  let Y_V := (Finset.univ \ X).map emb
  have hXV_card : X_V.card = p := Finset.card_map emb
  have hYV_card : Y_V.card = u := by
    rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_coe]
  have hXV_sub : X_V ⊆ S₀ := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hv
    exact hQ_sub a.2
  have hYV_sub : Y_V ⊆ S₀ := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hv
    exact hQ_sub a.2
  have hXV_ne : X_V.Nonempty := Finset.card_pos.mp (by omega)
  have hYV_ne : Y_V.Nonempty := Finset.card_pos.mp (by omega)
  let e₁ := inducedEdgeCount G X_V
  let e₂ := inducedEdgeCount G Y_V
  let c := cutEdgeCount (G.comap emb) X
  have he_part : e = e₁ + e₂ + c := inducedEdgeCount_eq_add_cutEdgeCount G Q X
  have hmax1 : q ^ 3 * e₁ ^ 2 ≤ p ^ 3 * e ^ 2 := by
    have h := hmax_nat X_V hXV_sub hXV_ne
    rwa [hXV_card] at h
  have hmax2 : q ^ 3 * e₂ ^ 2 ≤ u ^ 3 * e ^ 2 := by
    have h := hmax_nat Y_V hYV_sub hYV_ne
    rwa [hYV_card] at h
  have h1 := cut_term_bound hpq hmax1
  have h2 := cut_term_bound (by omega : u + p = q) hmax2
  rw [show u * p = p * u by ring] at h2
  have he_pu : e * (p * u) ≤ q ^ 2 * c := combine_cut_term_bounds hpq he_part h1 h2
  have hpu_k₀ : p * u ≤ 2 ^ 22 * (k₀ + 6) ^ 4 * c := by
    have hd_le : s₀ ^ 2 ≤ 2 ^ 22 * (k₀ + 6) ^ 4 * e₀ := le_of_lt hS₀_dense
    have hstep : (s₀ ^ 2 * q ^ 2) * (p * u) ≤ (s₀ ^ 2 * q ^ 2) * (2 ^ 22 * (k₀ + 6) ^ 4 * c) := by
      calc
        (s₀ ^ 2 * q ^ 2) * (p * u)
          = q ^ 2 * s₀ ^ 2 * (p * u) := by ring
        _ ≤ q ^ 2 * (2 ^ 22 * (k₀ + 6) ^ 4 * e₀) * (p * u) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd_le)
        _ = 2 ^ 22 * (k₀ + 6) ^ 4 * (q ^ 2 * e₀) * (p * u) := by ring
        _ ≤ 2 ^ 22 * (k₀ + 6) ^ 4 * (s₀ ^ 2 * e) * (p * u) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdensity_mono)
        _ = 2 ^ 22 * (k₀ + 6) ^ 4 * s₀ ^ 2 * (e * (p * u)) := by ring
        _ ≤ 2 ^ 22 * (k₀ + 6) ^ 4 * s₀ ^ 2 * (q ^ 2 * c) :=
          Nat.mul_le_mul_left _ he_pu
        _ = (s₀ ^ 2 * q ^ 2) * (2 ^ 22 * (k₀ + 6) ^ 4 * c) := by ring
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)
  have hpow4_le : 2 ^ 22 * (k₀ + 6) ^ 4 ≤ 2 ^ (Nat.log 2 q / 32) := by
    have hlog_q_ge : k₀ - k₀ / 16 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by decide) hq_pow
    have hdiv32 : 22 + 4 * r ≤ Nat.log 2 q / 32 := by dsimp [r]; omega
    calc
      2 ^ 22 * (k₀ + 6) ^ 4 ≤ 2 ^ 22 * (2 ^ r) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk₀_add6_le 4)
      _ = 2 ^ (22 + 4 * r) := by ring
      _ ≤ 2 ^ (Nat.log 2 q / 32) := Nat.pow_le_pow_right (by decide) hdiv32
  exact le_trans hpu_k₀ (Nat.mul_le_mul_right c hpow4_le)

/- ### Part 4: Potential-Guided Split into Bounded-Order Leaves (`upperScaleSparse_split_to_leaves`) -/

open Classical in
/-- Edge-correction term for `upperScaleSparse_split_to_leaves` at leaf cutoff `2 ^ M`. -/
noncomputable def upperLeafEdgeTerm (M : ℕ) {W : Type*} [Fintype W] (K : SimpleGraph W) : ℝ :=
  if Fintype.card W < 2 ^ M then 0
  else (K.edgeFinset.card : ℝ) *
    (256 * ((Nat.log 2 (Fintype.card W) + 6 : ℕ) : ℝ) ^ 2) / (Fintype.card W : ℝ)

open Classical in
/-- Total smooth potential `5000 * potentialF |W| + upperLeafEdgeTerm M K`. -/
noncomputable def upperLeafPot (M : ℕ) {W : Type*} [Fintype W] (K : SimpleGraph W) : ℝ :=
  5000 * potentialF (Fintype.card W) + upperLeafEdgeTerm M K

lemma upperLeafEdgeTerm_nonneg (M : ℕ) {W : Type*} [Fintype W] (K : SimpleGraph W) :
    0 ≤ upperLeafEdgeTerm M K := by
  classical
  unfold upperLeafEdgeTerm
  split_ifs
  · exact le_rfl
  · positivity

lemma upperLeafEdgeTerm_le_of_upperScaleSparse {M : ℕ} {W : Type*} [Fintype W]
    {K : SimpleGraph W} (hK : IsUpperScaleSparse K M) :
    upperLeafEdgeTerm M K ≤
      if Fintype.card W < 2 ^ M then 0
      else (Fintype.card W : ℝ) /
        (16384 * ((Nat.log 2 (Fintype.card W) + 6 : ℕ) : ℝ) ^ 2) := by
  classical
  unfold upperLeafEdgeTerm
  split_ifs with hlt
  · exact le_rfl
  · push Not at hlt
    have huniv : 2 ^ M ≤ (Finset.univ : Finset W).card := by simpa using hlt
    have hsp := hK Finset.univ huniv
    rw [Finset.card_univ, inducedEdgeCount_univ] at hsp
    have hcard_eq : ∀ (inst : Fintype K.edgeSet),
        (@edgeFinset W K inst).card = K.edgeFinset.card := by
      intro inst; congr 2
    rw [hcard_eq _] at hsp ⊢
    have hsp_real : (2 ^ 22 : ℝ) * ((Nat.log 2 (Fintype.card W) + 6 : ℕ) : ℝ) ^ 4 *
        (K.edgeFinset.card : ℝ) ≤ ((Fintype.card W : ℝ)) ^ 2 := by
      exact_mod_cast hsp
    have hpow_pos : 0 < 2 ^ M := by positivity
    have hn_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le hpow_pos hlt)
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    have hpow : (2 ^ 22 : ℝ) = 256 * 16384 := by norm_num
    nlinarith

lemma upperLeafEdgeTerm_le_card {M : ℕ} {W : Type*} [Fintype W]
    {K : SimpleGraph W} (hK : IsUpperScaleSparse K M) :
    upperLeafEdgeTerm M K ≤ (Fintype.card W : ℝ) := by
  have hle := upperLeafEdgeTerm_le_of_upperScaleSparse hK
  split_ifs at hle with hlt
  · exact le_trans hle (Nat.cast_nonneg _)
  · have hdenom : (1 : ℝ) ≤ 16384 * ((Nat.log 2 (Fintype.card W) + 6 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((Nat.log 2 (Fintype.card W) + 6 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ Nat.log 2 (Fintype.card W) + 6 by omega)
      nlinarith
    exact le_trans hle (div_le_self (Nat.cast_nonneg _) hdenom)

private lemma fin_add_cases_eq {t₁ t₂ : ℕ} (idx : Fin (t₁ + t₂)) :
    (∃ i : Fin t₁, Fin.castAdd t₂ i = idx) ∨ (∃ j : Fin t₂, Fin.natAdd t₁ j = idx) := by
  by_cases h : idx.1 < t₁
  · exact Or.inl ⟨⟨idx.1, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨idx.1 - t₁, by omega⟩, Fin.ext (by dsimp [Fin.natAdd]; omega)⟩

open Classical in
private lemma upperLeafEdgeTerm_split_bounds {M x b : ℕ} {W : Type*} [Fintype W]
    {K : SimpleGraph W} {S₁ S₂ : Finset W}
    {H₁ : SimpleGraph ↥S₁} {H₂ : SimpleGraph ↥S₂}
    (hn_base : 2 ^ M ≤ Fintype.card W)
    (hx1 : 1 ≤ x) (hxn : 2 * x ≤ Fintype.card W)
    (hb_le : (b : ℝ) ≤ (1 / 2 : ℝ) * epsSublinear x * (x : ℝ))
    (hS₁_eq : S₁.card = x + b) (hS₂_eq : S₂.card = Fintype.card W - x)
    (hH₂_edges : H₂.edgeFinset.card ≤ K.edgeFinset.card)
    (hK : IsUpperScaleSparse K M) (hH₁_sp : IsUpperScaleSparse H₁ M) :
    upperLeafEdgeTerm M H₁ + (upperLeafEdgeTerm M H₂ - upperLeafEdgeTerm M K) ≤
      2 * (epsSublinear x * (x : ℝ)) := by
  have hpowM_pos : 0 < 2 ^ M := by positivity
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
  have hH₁_edge_bound : upperLeafEdgeTerm M H₁ ≤ epsSublinear x * (x : ℝ) := by
    have hle1 := upperLeafEdgeTerm_le_of_upperScaleSparse hH₁_sp
    rw [Fintype.card_coe] at hle1
    split_ifs at hle1 with hlt1
    · exact le_trans hle1 (by positivity)
    · have hx_le_S₁ : x ≤ S₁.card := by omega
      have hS₁_le_2x : (S₁.card : ℝ) ≤ 2 * (x : ℝ) := by
        have : S₁.card ≤ 2 * x := by omega
        exact_mod_cast this
      have hinv1 := inv_sq_log_le_epsSublinear hx1 hx_le_S₁
      calc
        upperLeafEdgeTerm M H₁
          ≤ (S₁.card : ℝ) / (16384 * ((Nat.log 2 S₁.card + 6 : ℕ) : ℝ) ^ 2) := hle1
        _ = ((S₁.card : ℝ) / 16384) *
            (1 / (((Nat.log 2 S₁.card + 6 : ℕ) : ℝ) ^ 2)) := by ring
        _ ≤ ((2 * (x : ℝ)) / 16384) * (64 * epsSublinear x) := by
          apply mul_le_mul (by linarith) hinv1 (by positivity) (by positivity)
        _ = (1 / 128 : ℝ) * (epsSublinear x * (x : ℝ)) := by ring
        _ ≤ epsSublinear x * (x : ℝ) := by nlinarith
  have hH₂_edge_shift :
      upperLeafEdgeTerm M H₂ - upperLeafEdgeTerm M K ≤ epsSublinear x * (x : ℝ) := by
    have hlt_K_false : ¬ Fintype.card W < 2 ^ M := not_lt.mpr hn_base
    unfold upperLeafEdgeTerm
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
      have hS₂_pos : (0 : ℝ) < (S₂.card : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le hpowM_pos hlt2)
      have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le hpowM_pos hn_base)
      have hnum_le : (H₂.edgeFinset.card : ℝ) *
          (256 * ((Nat.log 2 S₂.card + 6 : ℕ) : ℝ) ^ 2) ≤
          (K.edgeFinset.card : ℝ) * (256 * L ^ 2) := by
        have he_le : (H₂.edgeFinset.card : ℝ) ≤ (K.edgeFinset.card : ℝ) :=
          Nat.cast_le.mpr hH₂_edges
        have hL₂_le : ((Nat.log 2 S₂.card + 6 : ℕ) : ℝ) ≤ L := by
          dsimp [L]; exact_mod_cast Nat.add_le_add_right hlog_mono 6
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
            (K.edgeFinset.card : ℝ) * (256 * L ^ 2) *
              ((Fintype.card W : ℝ) - (S₂.card : ℝ)) /
              ((Fintype.card W : ℝ) * (S₂.card : ℝ)) := by
          field_simp [ne_of_gt hS₂_pos, ne_of_gt hW_pos]
        rw [hsub_W] at hdiff_eq
        linarith
      have huniv : 2 ^ M ≤ (Finset.univ : Finset W).card := by simpa using hn_base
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
  linarith

open Classical in
/-- **Potential-Guided Leaf-Splitting Theorem (`upperScaleSparse_split_to_leaves`)**:
Given `20 ≤ M` and `IsUpperScaleSparse K M` on `W`, decomposes `K` edge-disjointly into:
- a peeled/cut subgraph `G_peeled` with `HasCycleEdgeDecomp G_peeled k_peel`, and
- `t` pairwise edge-disjoint leaf subgraphs `H_leaf i` (`i : Fin t`) supported inside vertex subsets
  `S_leaf i : Finset W` of size `1 ≤ (S_leaf i).card < 2 ^ M`,
while conserving the smooth potential:
  `(k_peel : ℝ) + 5000 * ∑ i : Fin t, potentialF (S_leaf i).card ≤ upperLeafPot M K`. -/
theorem upperScaleSparse_split_to_leaves_pot {M : ℕ} (hM : 20 ≤ M) :
    ∀ (n m : ℕ) {W : Type*} [Fintype W] (K : SimpleGraph W),
      Fintype.card W = n → K.edgeFinset.card = m → IsUpperScaleSparse K M →
      ∃ (t : ℕ) (S_leaf : Fin t → Finset W) (H_leaf : Fin t → SimpleGraph W)
        (G_peeled : SimpleGraph W) (k_peel : ℕ),
        Disjoint G_peeled (⨆ i, H_leaf i) ∧
        Pairwise (fun i j ↦ Disjoint (H_leaf i) (H_leaf j)) ∧
        G_peeled ⊔ (⨆ i, H_leaf i) = K ∧
        (∀ i : Fin t, 1 ≤ (S_leaf i).card ∧ (S_leaf i).card < 2 ^ M ∧
          ∀ u v, (H_leaf i).Adj u v → u ∈ S_leaf i ∧ v ∈ S_leaf i) ∧
        HasCycleEdgeDecomp G_peeled k_peel ∧
        (k_peel : ℝ) + 5000 * ∑ i : Fin t, potentialF (S_leaf i).card ≤ upperLeafPot M K := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro W _ K hn hm hK
      by_cases hn_small : n < 2 ^ M
      · -- Base Case 1: `n < 2 ^ M` — return `K` itself as a single leaf (or `0` leaves if `n = 0`)
        by_cases hn0 : n = 0
        · refine ⟨0, Fin.elim0, Fin.elim0, K, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [iSup_of_empty]; exact disjoint_bot_right
          · intro i; exact Fin.elim0 i
          · rw [iSup_of_empty, sup_bot_eq]
          · intro i; exact Fin.elim0 i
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
          · unfold upperLeafPot
            simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, Nat.cast_zero]
            exact add_nonneg (mul_nonneg (by norm_num) (potentialF_nonneg _))
              (upperLeafEdgeTerm_nonneg M K)
        · have hn1 : 1 ≤ Fintype.card W := by omega
          have hlt_W : Fintype.card W < 2 ^ M := by rw [hn]; exact hn_small
          refine ⟨1, fun _ ↦ Finset.univ, fun _ ↦ K, ⊥, 0,
            disjoint_bot_left, ?_, ?_, ?_, HasCycleEdgeDecomp.bot, ?_⟩
          · intro i j hij
            exact False.elim (hij (Subsingleton.elim i j))
          · ext u v
            simp
          · intro _
            refine ⟨by simpa using hn1, by simpa using hlt_W, fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
          · unfold upperLeafPot upperLeafEdgeTerm
            simp [hlt_W]
      · -- `2 ^ M ≤ n`
        push Not at hn_small
        have hn_base : 2 ^ M ≤ Fintype.card W := by rw [hn]; exact hn_small
        have hpowM_pos : 0 < 2 ^ M := by positivity
        by_cases hexp : IsRobustSublinearExpander K
        · -- Case 2: `IsRobustSublinearExpander K` — peel a long cycle via `sublinearExpander_long_cycle`
          have hm20 : 2 ^ 20 ≤ Fintype.card W :=
            le_trans (Nat.pow_le_pow_right (by decide) hM) hn_base
          obtain ⟨u, c, hc_cyc, hc_len⟩ := sublinearExpander_long_cycle hexp hm20
          let C_gr : SimpleGraph W := c.toSubgraph.spanningCoe
          let K' : SimpleGraph W := K \ C_gr
          set m' := K'.edgeFinset.card
          have hcard_eq : ∀ (inst : Fintype K'.edgeSet),
              (@edgeFinset W K' inst).card = m' := by
            intro inst; congr 2; exact Subsingleton.elim _ _
          have hedge_eq : m' + c.length = K.edgeFinset.card := by
            rw [← hcard_eq _]
            exact card_edgeFinset_sdiff_cycle hc_cyc
          have hc_ge3 : 3 ≤ c.length := hc_cyc.three_le_length
          have hm'_lt : m' < m := by omega
          have hK'_sp : IsUpperScaleSparse K' M := hK.mono sdiff_le
          obtain ⟨t, S_leaf, H_leaf, G_peeled', k', hdisj', hpair', hsup', hleaf', hdec', hpot'⟩ :=
            ih_m m' hm'_lt K' hn (hcard_eq _) hK'_sp
          have hC_disj_K' : Disjoint C_gr K' := by
            rw [disjoint_iff_inf_le]
            intro a b ⟨hC, hK'⟩
            dsimp [K'] at hK'
            rw [sdiff_adj] at hK'
            exact hK'.2 hC
          have hpeel'_le : G_peeled' ≤ K' := hsup' ▸ le_sup_left
          have hleaves_le : (⨆ i, H_leaf i) ≤ K' := hsup' ▸ le_sup_right
          have hC_disj_peel' : Disjoint C_gr G_peeled' := hC_disj_K'.mono_right hpeel'_le
          have hC_disj_leaves : Disjoint C_gr (⨆ i, H_leaf i) := hC_disj_K'.mono_right hleaves_le
          refine ⟨t, S_leaf, H_leaf, C_gr ⊔ G_peeled', k' + 1, ?_, hpair', ?_, hleaf', ?_, ?_⟩
          · rw [disjoint_iff_inf_le]
            intro a b ⟨hCG, hL⟩
            rcases hCG with hC | hG
            · exact disjoint_iff_inf_le.mp hC_disj_leaves ⟨hC, hL⟩
            · exact disjoint_iff_inf_le.mp hdisj' ⟨hG, hL⟩
          · calc
              (C_gr ⊔ G_peeled') ⊔ (⨆ i, H_leaf i)
                = C_gr ⊔ (G_peeled' ⊔ (⨆ i, H_leaf i)) := sup_assoc _ _ _
              _ = C_gr ⊔ K' := by rw [hsup']
              _ = K := by
                ext a b
                simp only [C_gr, K', sup_adj, sdiff_adj]
                constructor
                · rintro (hC | ⟨hK_ab, _⟩)
                  · exact c.toSubgraph.adj_sub hC
                  · exact hK_ab
                · intro hK_ab
                  by_cases hC : c.toSubgraph.spanningCoe.Adj a b
                  · exact Or.inl hC
                  · exact Or.inr ⟨hK_ab, hC⟩
          · have hC_dec : HasCycleEdgeDecomp C_gr 1 := HasCycleEdgeDecomp.of_walk_isCycle hc_cyc
            have hcomb := hC_dec.sup_disjoint hC_disj_peel' hdec'
            rwa [add_comm] at hcomb
          · have hlt_false : ¬ Fintype.card W < 2 ^ M := not_lt.mpr hn_base
            let D : ℕ := 256 * (Nat.log 2 (Fintype.card W) + 6) ^ 2
            have hD_pos : 0 < D := by dsimp [D]; positivity
            have hn_lt_cD : Fintype.card W < c.length * D := by
              have hdiv_lt : Fintype.card W < (Fintype.card W / D + 1) * D := by
                have hmod := Nat.div_add_mod (Fintype.card W) D
                have hrem := Nat.mod_lt (Fintype.card W) hD_pos
                nlinarith
              exact lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_right D hc_len)
            have hn_pos_real : (0 : ℝ) < (Fintype.card W : ℝ) := by
              exact_mod_cast (lt_of_lt_of_le hpowM_pos hn_base)
            have h1_le_gain : (1 : ℝ) ≤
                ((c.length : ℝ) * (D : ℝ)) / (Fintype.card W : ℝ) := by
              rw [le_div_iff₀ hn_pos_real]
              have : (Fintype.card W : ℝ) ≤ (c.length : ℝ) * (D : ℝ) := by
                exact_mod_cast (le_of_lt hn_lt_cD)
              linarith
            have hedge_diff : upperLeafEdgeTerm M K - upperLeafEdgeTerm M K' =
                ((c.length : ℝ) * (D : ℝ)) / (Fintype.card W : ℝ) := by
              unfold upperLeafEdgeTerm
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
            unfold upperLeafPot at hpot' ⊢
            push_cast
            linarith
        · -- Case 3: `¬ IsRobustSublinearExpander K` — split via `operationA_split_with_witness`
          obtain ⟨x, b, F, S₁, S₂, H₁, H₂, hx1, hxn, hb_le, hS₁_eq, hS₂_eq,
            hS₁_lt, hS₂_lt, hmap₁_le, hmap₂_le, hH₂_edges,
            hdisj_F1, hdisj_F2, hdisj_12, hsup_eq, hΔf_lo, hF_le⟩ :=
            operationA_split_with_witness hexp
          let emb₁ : ↥S₁ ↪ W := Function.Embedding.subtype (· ∈ S₁)
          let emb₂ : ↥S₂ ↪ W := Function.Embedding.subtype (· ∈ S₂)
          have hH₁_sp : IsUpperScaleSparse H₁ M := hK.of_map_le emb₁ hmap₁_le
          have hH₂_sp : IsUpperScaleSparse H₂ M := hK.of_map_le emb₂ hmap₂_le
          have hn₁_lt : Fintype.card ↥S₁ < n := by rw [Fintype.card_coe, ← hn]; exact hS₁_lt
          have hn₂_lt : Fintype.card ↥S₂ < n := by rw [Fintype.card_coe, ← hn]; exact hS₂_lt
          obtain ⟨t₁, S_leaf₁, H_leaf₁, G_peel₁, k₁,
            hdisj₁, hpair₁, hsup₁, hleaf₁, hdec₁, hpot₁⟩ :=
            ih_n (Fintype.card ↥S₁) hn₁_lt H₁.edgeFinset.card H₁ rfl rfl hH₁_sp
          obtain ⟨t₂, S_leaf₂, H_leaf₂, G_peel₂, k₂,
            hdisj₂, hpair₂, hsup₂, hleaf₂, hdec₂, hpot₂⟩ :=
            ih_n (Fintype.card ↥S₂) hn₂_lt H₂.edgeFinset.card H₂ rfl rfl hH₂_sp
          let S_leaf : Fin (t₁ + t₂) → Finset W :=
            Fin.addCases (fun i ↦ (S_leaf₁ i).map emb₁) (fun j ↦ (S_leaf₂ j).map emb₂)
          let H_leaf : Fin (t₁ + t₂) → SimpleGraph W :=
            Fin.addCases (fun i ↦ (H_leaf₁ i).map emb₁) (fun j ↦ (H_leaf₂ j).map emb₂)
          let G_peeled : SimpleGraph W := F ⊔ G_peel₁.map emb₁ ⊔ G_peel₂.map emb₂
          have hmap₁_mono : ∀ {A : SimpleGraph ↥S₁}, A ≤ H₁ → A.map emb₁ ≤ H₁.map emb₁ := by
            intro A hle u v huv
            rw [SimpleGraph.map_adj] at huv ⊢
            obtain ⟨a, b, hab, rfl, rfl⟩ := huv
            exact ⟨a, b, hle hab, rfl, rfl⟩
          have hmap₂_mono : ∀ {A : SimpleGraph ↥S₂}, A ≤ H₂ → A.map emb₂ ≤ H₂.map emb₂ := by
            intro A hle u v huv
            rw [SimpleGraph.map_adj] at huv ⊢
            obtain ⟨a, b, hab, rfl, rfl⟩ := huv
            exact ⟨a, b, hle hab, rfl, rfl⟩
          have hpeel₁_le : G_peel₁.map emb₁ ≤ H₁.map emb₁ := hmap₁_mono (hsup₁ ▸ le_sup_left)
          have hpeel₂_le : G_peel₂.map emb₂ ≤ H₂.map emb₂ := hmap₂_mono (hsup₂ ▸ le_sup_left)
          have hleaf₁_le : ∀ i, (H_leaf₁ i).map emb₁ ≤ H₁.map emb₁ :=
            fun i ↦ hmap₁_mono (hsup₁ ▸ le_sup_of_le_right (le_iSup H_leaf₁ i))
          have hleaf₂_le : ∀ j, (H_leaf₂ j).map emb₂ ≤ H₂.map emb₂ :=
            fun j ↦ hmap₂_mono (hsup₂ ▸ le_sup_of_le_right (le_iSup H_leaf₂ j))
          have hmap₁_disj : ∀ {A B : SimpleGraph ↥S₁}, Disjoint A B →
              Disjoint (A.map emb₁) (B.map emb₁) := by
            intro A B hd
            rw [disjoint_iff_inf_le]
            intro u v ⟨h1, h2⟩
            rw [SimpleGraph.map_adj] at h1 h2
            obtain ⟨a₁, b₁, hA, ha₁, hb₁⟩ := h1
            obtain ⟨a₂, b₂, hB, ha₂, hb₂⟩ := h2
            have ha : a₁ = a₂ := emb₁.injective (ha₁.trans ha₂.symm)
            have hb : b₁ = b₂ := emb₁.injective (hb₁.trans hb₂.symm)
            subst ha; subst hb
            exact disjoint_iff_inf_le.mp hd ⟨hA, hB⟩
          have hmap₂_disj : ∀ {A B : SimpleGraph ↥S₂}, Disjoint A B →
              Disjoint (A.map emb₂) (B.map emb₂) := by
            intro A B hd
            rw [disjoint_iff_inf_le]
            intro u v ⟨h1, h2⟩
            rw [SimpleGraph.map_adj] at h1 h2
            obtain ⟨a₁, b₁, hA, ha₁, hb₁⟩ := h1
            obtain ⟨a₂, b₂, hB, ha₂, hb₂⟩ := h2
            have ha : a₁ = a₂ := emb₂.injective (ha₁.trans ha₂.symm)
            have hb : b₁ = b₂ := emb₂.injective (hb₁.trans hb₂.symm)
            subst ha; subst hb
            exact disjoint_iff_inf_le.mp hd ⟨hA, hB⟩
          refine ⟨t₁ + t₂, S_leaf, H_leaf, G_peeled, F.edgeFinset.card + k₁ + k₂,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · -- `Disjoint G_peeled (⨆ idx, H_leaf idx)`
            rw [disjoint_iff_inf_le]
            intro u v ⟨hgp, hl⟩
            rw [iSup_adj] at hl
            obtain ⟨idx, hidx⟩ := hl
            rcases fin_add_cases_eq idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
            · dsimp only [H_leaf] at hidx
              rw [Fin.addCases_left] at hidx
              have hH₁_uv : (H₁.map emb₁).Adj u v := hleaf₁_le i hidx
              rcases hgp with (hF | hp₁) | hp₂
              · exact disjoint_iff_inf_le.mp hdisj_F1 ⟨hF, hH₁_uv⟩
              · have hd_pi : Disjoint G_peel₁ (H_leaf₁ i) :=
                  hdisj₁.mono_right (le_iSup H_leaf₁ i)
                exact disjoint_iff_inf_le.mp (hmap₁_disj hd_pi) ⟨hp₁, hidx⟩
              · exact disjoint_iff_inf_le.mp hdisj_12 ⟨hH₁_uv, hpeel₂_le hp₂⟩
            · dsimp only [H_leaf] at hidx
              rw [Fin.addCases_right] at hidx
              have hH₂_uv : (H₂.map emb₂).Adj u v := hleaf₂_le j hidx
              rcases hgp with (hF | hp₁) | hp₂
              · exact disjoint_iff_inf_le.mp hdisj_F2 ⟨hF, hH₂_uv⟩
              · exact disjoint_iff_inf_le.mp hdisj_12 ⟨hpeel₁_le hp₁, hH₂_uv⟩
              · have hd_pj : Disjoint G_peel₂ (H_leaf₂ j) :=
                  hdisj₂.mono_right (le_iSup H_leaf₂ j)
                exact disjoint_iff_inf_le.mp (hmap₂_disj hd_pj) ⟨hp₂, hidx⟩
          · -- `Pairwise Disjoint H_leaf`
            intro p q hpq
            rcases fin_add_cases_eq p with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ <;>
            rcases fin_add_cases_eq q with ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩
            · dsimp only [H_leaf]
              rw [Fin.addCases_left, Fin.addCases_left]
              exact hmap₁_disj (hpair₁ (fun h ↦ hpq (congrArg _ h)))
            · dsimp only [H_leaf]
              rw [Fin.addCases_left, Fin.addCases_right]
              exact hdisj_12.mono (hleaf₁_le i₁) (hleaf₂_le j₂)
            · dsimp only [H_leaf]
              rw [Fin.addCases_right, Fin.addCases_left]
              exact hdisj_12.symm.mono (hleaf₂_le j₁) (hleaf₁_le i₂)
            · dsimp only [H_leaf]
              rw [Fin.addCases_right, Fin.addCases_right]
              exact hmap₂_disj (hpair₂ (fun h ↦ hpq (congrArg _ h)))
          · -- `G_peeled ⊔ (⨆ idx, H_leaf idx) = K`
            have hpart₁ : G_peel₁.map emb₁ ⊔ (⨆ i, (H_leaf₁ i).map emb₁) = H₁.map emb₁ := by
              ext u v
              simp only [sup_adj, iSup_adj, SimpleGraph.map_adj]
              constructor
              · rintro (⟨a, b, hp, rfl, rfl⟩ | ⟨i, a, b, hi, rfl, rfl⟩)
                · exact ⟨a, b, hsup₁ ▸ Or.inl hp, rfl, rfl⟩
                · exact ⟨a, b, hsup₁ ▸ Or.inr (iSup_adj.mpr ⟨i, hi⟩), rfl, rfl⟩
              · rintro ⟨a, b, hH₁_ab, rfl, rfl⟩
                rw [← hsup₁, sup_adj, iSup_adj] at hH₁_ab
                rcases hH₁_ab with hp | ⟨i, hi⟩
                · exact Or.inl ⟨a, b, hp, rfl, rfl⟩
                · exact Or.inr ⟨i, a, b, hi, rfl, rfl⟩
            have hpart₂ : G_peel₂.map emb₂ ⊔ (⨆ j, (H_leaf₂ j).map emb₂) = H₂.map emb₂ := by
              ext u v
              simp only [sup_adj, iSup_adj, SimpleGraph.map_adj]
              constructor
              · rintro (⟨a, b, hp, rfl, rfl⟩ | ⟨j, a, b, hj, rfl, rfl⟩)
                · exact ⟨a, b, hsup₂ ▸ Or.inl hp, rfl, rfl⟩
                · exact ⟨a, b, hsup₂ ▸ Or.inr (iSup_adj.mpr ⟨j, hj⟩), rfl, rfl⟩
              · rintro ⟨a, b, hH₂_ab, rfl, rfl⟩
                rw [← hsup₂, sup_adj, iSup_adj] at hH₂_ab
                rcases hH₂_ab with hp | ⟨j, hj⟩
                · exact Or.inl ⟨a, b, hp, rfl, rfl⟩
                · exact Or.inr ⟨j, a, b, hj, rfl, rfl⟩
            have hiSup_split : (⨆ idx, H_leaf idx) =
                (⨆ i, (H_leaf₁ i).map emb₁) ⊔ (⨆ j, (H_leaf₂ j).map emb₂) := by
              ext u v
              simp only [sup_adj, iSup_adj]
              constructor
              · rintro ⟨idx, hidx⟩
                rcases fin_add_cases_eq idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
                · dsimp only [H_leaf] at hidx; rw [Fin.addCases_left] at hidx; exact Or.inl ⟨i, hidx⟩
                · dsimp only [H_leaf] at hidx; rw [Fin.addCases_right] at hidx; exact Or.inr ⟨j, hidx⟩
              · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
                · refine ⟨Fin.castAdd t₂ i, ?_⟩; dsimp only [H_leaf]; rwa [Fin.addCases_left]
                · refine ⟨Fin.natAdd t₁ j, ?_⟩; dsimp only [H_leaf]; rwa [Fin.addCases_right]
            calc
              G_peeled ⊔ (⨆ idx, H_leaf idx)
                = (F ⊔ G_peel₁.map emb₁ ⊔ G_peel₂.map emb₂) ⊔
                    ((⨆ i, (H_leaf₁ i).map emb₁) ⊔ (⨆ j, (H_leaf₂ j).map emb₂)) := by
                  rw [hiSup_split]
              _ = F ⊔ (G_peel₁.map emb₁ ⊔ (⨆ i, (H_leaf₁ i).map emb₁)) ⊔
                    (G_peel₂.map emb₂ ⊔ (⨆ j, (H_leaf₂ j).map emb₂)) := by ac_rfl
              _ = F ⊔ H₁.map emb₁ ⊔ H₂.map emb₂ := by rw [hpart₁, hpart₂]
              _ = K := hsup_eq
          · -- Leaf vertex support & size `< 2 ^ M`
            intro idx
            rcases fin_add_cases_eq idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
            · dsimp only [S_leaf, H_leaf]
              rw [Fin.addCases_left, Fin.addCases_left, Finset.card_map]
              rcases hleaf₁ i with ⟨h1, hlt, hsupp⟩
              refine ⟨h1, hlt, fun u v huv ↦ ?_⟩
              rw [SimpleGraph.map_adj] at huv
              obtain ⟨a, b, hab, rfl, rfl⟩ := huv
              rcases hsupp a b hab with ⟨ha, hb⟩
              exact ⟨Finset.mem_map_of_mem emb₁ ha, Finset.mem_map_of_mem emb₁ hb⟩
            · dsimp only [S_leaf, H_leaf]
              rw [Fin.addCases_right, Fin.addCases_right, Finset.card_map]
              rcases hleaf₂ j with ⟨h1, hlt, hsupp⟩
              refine ⟨h1, hlt, fun u v huv ↦ ?_⟩
              rw [SimpleGraph.map_adj] at huv
              obtain ⟨a, b, hab, rfl, rfl⟩ := huv
              rcases hsupp a b hab with ⟨ha, hb⟩
              exact ⟨Finset.mem_map_of_mem emb₂ ha, Finset.mem_map_of_mem emb₂ hb⟩
          · -- `HasCycleEdgeDecomp G_peeled (F.edgeFinset.card + k₁ + k₂)`
            have hF_dec : HasCycleEdgeDecomp F F.edgeFinset.card :=
              HasCycleEdgeDecomp.of_card_edgeFinset F
            have hm₁_dec : HasCycleEdgeDecomp (G_peel₁.map emb₁) k₁ := hdec₁.map_emb emb₁
            have hm₂_dec : HasCycleEdgeDecomp (G_peel₂.map emb₂) k₂ := hdec₂.map_emb emb₂
            have hd_F_1 : Disjoint F (G_peel₁.map emb₁) := hdisj_F1.mono_right hpeel₁_le
            have hd_F1_2 : Disjoint (F ⊔ G_peel₁.map emb₁) (G_peel₂.map emb₂) := by
              rw [disjoint_iff_inf_le]
              intro u v ⟨h1, h2⟩
              rcases h1 with hF | hp₁
              · exact disjoint_iff_inf_le.mp hdisj_F2 ⟨hF, hpeel₂_le h2⟩
              · exact disjoint_iff_inf_le.mp hdisj_12 ⟨hpeel₁_le hp₁, hpeel₂_le h2⟩
            exact (hF_dec.sup_disjoint hd_F_1 hm₁_dec).sup_disjoint hd_F1_2 hm₂_dec
          · -- Potential conservation inequality
            have hedge_bounds := upperLeafEdgeTerm_split_bounds hn_base hx1 hxn hb_le
              hS₁_eq hS₂_eq hH₂_edges hK hH₁_sp
            have hsum_pot : ∑ idx : Fin (t₁ + t₂), potentialF (S_leaf idx).card =
                (∑ i : Fin t₁, potentialF (S_leaf₁ i).card) +
                  (∑ j : Fin t₂, potentialF (S_leaf₂ j).card) := by
              rw [Fin.sum_univ_add]
              congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
              · simp [S_leaf, Fin.addCases_left]
              · simp [S_leaf, Fin.addCases_right]
            have hc1 : Fintype.card ↥S₁ = S₁.card := Fintype.card_coe S₁
            have hc2 : Fintype.card ↥S₂ = S₂.card := Fintype.card_coe S₂
            unfold upperLeafPot at hpot₁ hpot₂ ⊢
            rw [hc1] at hpot₁
            rw [hc2] at hpot₂
            have hs0_val : (robustnessS0 : ℝ) = 1000 := by unfold robustnessS0; norm_num
            rw [hs0_val] at hF_le
            rw [hsum_pot]
            push_cast
            linarith

open Classical in
/-- Ready-to-use wrapper of `upperScaleSparse_split_to_leaves_pot` providing both the smooth
potential conservation inequality AND direct `ℕ` bounds `k_peel ≤ 10001 * Fintype.card V` and
`∑ i, (S_leaf i).card ≤ 2 * Fintype.card V`. -/
theorem upperScaleSparse_split_to_leaves {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : ℕ} (hM : 20 ≤ M) (hG : IsUpperScaleSparse G M) :
    ∃ (t : ℕ) (S_leaf : Fin t → Finset V) (H_leaf : Fin t → SimpleGraph V)
      (G_peeled : SimpleGraph V) (k_peel : ℕ),
      Disjoint G_peeled (⨆ i, H_leaf i) ∧
      Pairwise (fun i j ↦ Disjoint (H_leaf i) (H_leaf j)) ∧
      G_peeled ⊔ (⨆ i, H_leaf i) = G ∧
      (∀ i : Fin t, 1 ≤ (S_leaf i).card ∧ (S_leaf i).card < 2 ^ M ∧
        ∀ u v, (H_leaf i).Adj u v → u ∈ S_leaf i ∧ v ∈ S_leaf i) ∧
      HasCycleEdgeDecomp G_peeled k_peel ∧
      k_peel ≤ 10001 * Fintype.card V ∧
      (∑ i : Fin t, (S_leaf i).card) ≤ 2 * Fintype.card V ∧
      (k_peel : ℝ) + 5000 * ∑ i : Fin t, potentialF (S_leaf i).card ≤
        5000 * potentialF (Fintype.card V) + (Fintype.card V : ℝ) := by
  obtain ⟨t, S_leaf, H_leaf, G_peeled, k_peel,
      hdisj, hpair, hsup, hleaf, hdec, hpot⟩ :=
    upperScaleSparse_split_to_leaves_pot hM (Fintype.card V) G.edgeFinset.card G rfl rfl hG
  have hedge_le : upperLeafEdgeTerm M G ≤ (Fintype.card V : ℝ) :=
    upperLeafEdgeTerm_le_card hG
  have hpot_card : (k_peel : ℝ) + 5000 * ∑ i : Fin t, potentialF (S_leaf i).card ≤
      5000 * potentialF (Fintype.card V) + (Fintype.card V : ℝ) := by
    unfold upperLeafPot at hpot
    linarith
  have hf_hi : potentialF (Fintype.card V) ≤ 2 * (Fintype.card V : ℝ) :=
    potentialF_le_two_mul (Fintype.card V)
  have hsum_lo : (3 / 2 : ℝ) * (∑ i : Fin t, ((S_leaf i).card : ℝ)) ≤
      ∑ i : Fin t, potentialF (S_leaf i).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (potentialF_bounds (hleaf i).1).1
  have hk_bound : k_peel ≤ 10001 * Fintype.card V := by
    have hsum_nn : (0 : ℝ) ≤ ∑ i : Fin t, potentialF (S_leaf i).card :=
      Finset.sum_nonneg fun i _ ↦ potentialF_nonneg _
    have hk_real : (k_peel : ℝ) ≤ (10001 * Fintype.card V : ℕ) := by
      push_cast; linarith
    exact_mod_cast hk_real
  have hleaf_sum : (∑ i : Fin t, (S_leaf i).card) ≤ 2 * Fintype.card V := by
    have hk_nn : (0 : ℝ) ≤ (k_peel : ℝ) := Nat.cast_nonneg _
    have hreal : ((∑ i : Fin t, (S_leaf i).card : ℕ) : ℝ) ≤ (2 * Fintype.card V : ℕ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  exact ⟨t, S_leaf, H_leaf, G_peeled, k_peel,
    hdisj, hpair, hsup, hleaf, hdec, hk_bound, hleaf_sum, hpot_card⟩

/- ### Part 5: Single-Scale Laminar Sparse-Cut Pass (`laminar_sparseCut_pass`) -/

private lemma card_edgeFinset_bot_eq_zero {W : Type*}
    {inst : Fintype (⊥ : SimpleGraph W).edgeSet} :
    (@edgeFinset W ⊥ inst).card = 0 := by
  rw [Finset.card_eq_zero]
  ext e
  simp

private lemma card_edgeFinset_le_add_of_le_sup {W : Type*}
    {G A B : SimpleGraph W}
    {instG : Fintype G.edgeSet} {instA : Fintype A.edgeSet} {instB : Fintype B.edgeSet}
    (hle : G ≤ A ⊔ B) :
    (@edgeFinset W G instG).card ≤ (@edgeFinset W A instA).card + (@edgeFinset W B instB).card := by
  classical
  calc
    (@edgeFinset W G instG).card ≤ ((@edgeFinset W A instA) ∪ (@edgeFinset W B instB)).card := by
      apply Finset.card_le_card
      intro e he
      rw [mem_edgeFinset] at he
      rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset]
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeSet] at he ⊢
        exact hle he
    _ ≤ (@edgeFinset W A instA).card + (@edgeFinset W B instB).card := Finset.card_union_le _ _

private lemma card_edgeFinset_map_le_aux {U W : Type*}
    (emb : U ↪ W) (A : SimpleGraph U)
    {instM : Fintype (A.map emb).edgeSet} {instA : Fintype A.edgeSet} :
    (@edgeFinset W (A.map emb) instM).card ≤ (@edgeFinset U A instA).card := by
  classical
  calc
    (@edgeFinset W (A.map emb) instM).card ≤ ((@edgeFinset U A instA).image emb.sym2Map).card := by
      apply Finset.card_le_card
      intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet, SimpleGraph.map_adj] at he
        obtain ⟨a, b, hab, rfl, rfl⟩ := he
        exact Finset.mem_image.mpr ⟨s(a, b), mem_edgeFinset.mpr hab, rfl⟩
    _ ≤ (@edgeFinset U A instA).card := Finset.card_image_le

open Classical in
/-- **Single-Scale Laminar Sparse-Cut Pass (`laminar_sparseCut_pass`)**:
Given any threshold `K_low : ℕ` and graph `H : SimpleGraph W`, recursively splits subsets of size
`≥ 2 ^ K_low` along sparse cuts (`< 2 ^ -(Nat.log 2 |P| / 32)` density), partitioning `H` into
three pairwise edge-disjoint subgraphs `H_cd`, `H_small`, `H_cuts` such that:
1. `H_cd` (pairwise vertex-disjoint cut-dense pieces) satisfies
   `HasCycleEdgeDecomp H_cd (cutDenseDecompConst * Fintype.card W)`,
2. `H_small` (induced subgraphs on subsets `< 2 ^ K_low`) satisfies
   `2 * H_small.edgeFinset.card ≤ Fintype.card W * 2 ^ K_low`,
3. `H_cuts` (all laminar sparse cuts combined) satisfies
   `2 * 2 ^ (K_low / 32) * H_cuts.edgeFinset.card ≤ Fintype.card W * (Fintype.card W - 1)`. -/
theorem laminar_sparseCut_pass (K_low : ℕ) :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n →
      ∃ H_cd H_small H_cuts : SimpleGraph W,
        Disjoint H_cd H_small ∧
        Disjoint (H_cd ⊔ H_small) H_cuts ∧
        H_cd ⊔ H_small ⊔ H_cuts = H ∧
        HasCycleEdgeDecomp H_cd (cutDenseDecompConst * Fintype.card W) ∧
        2 * H_small.edgeFinset.card ≤ Fintype.card W * 2 ^ K_low ∧
        2 * 2 ^ (K_low / 32) * H_cuts.edgeFinset.card ≤ Fintype.card W * (Fintype.card W - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ H hn
    by_cases hn_low : Fintype.card W < 2 ^ K_low
    · -- Case 1: `|W| < 2 ^ K_low` — entire graph goes to `H_small`
      refine ⟨⊥, H, ⊥, disjoint_bot_left, disjoint_bot_right, by simp,
        HasCycleEdgeDecomp.bot.mono (Nat.zero_le _), ?_, ?_⟩
      · have h2e : 2 * H.edgeFinset.card ≤ Fintype.card W * (Fintype.card W - 1) := by
          have hc2 := H.card_edgeFinset_le_card_choose_two
          have hchoose := Nat.choose_two_right (Fintype.card W)
          have hdiv : 2 * ((Fintype.card W) * (Fintype.card W - 1) / 2) ≤
              Fintype.card W * (Fintype.card W - 1) :=
            Nat.mul_div_le _ 2
          omega
        have hle_pow : Fintype.card W - 1 ≤ 2 ^ K_low := by omega
        exact le_trans h2e (Nat.mul_le_mul_left _ hle_pow)
      · rw [card_edgeFinset_bot_eq_zero, mul_zero]; exact Nat.zero_le _
    · push Not at hn_low
      by_cases hcd : ∀ X : Finset W, 2 * X.card ≤ Fintype.card W →
          X.card * (Fintype.card W - X.card) ≤
            2 ^ (Nat.log 2 (Fintype.card W) / 32) * cutEdgeCount H X
      · -- Case 2: `H` is cut-dense — decompose directly via `cutDense_cycle_edge_decomp`
        refine ⟨H, ⊥, ⊥, disjoint_bot_right, disjoint_bot_right, by simp,
          cutDense_cycle_edge_decomp H hcd, ?_, ?_⟩
        · rw [card_edgeFinset_bot_eq_zero, mul_zero]; exact Nat.zero_le _
        · rw [card_edgeFinset_bot_eq_zero, mul_zero]; exact Nat.zero_le _
      · -- Case 3: Sparse cut `X` exists — split into `X` and `Finset.univ \ X`
        push Not at hcd
        obtain ⟨X, hX_half, hX_sparse⟩ := hcd
        let Y : Finset W := Finset.univ \ X
        let p := X.card
        let q := Y.card
        have hp_le_W : p ≤ Fintype.card W := X.card_le_univ
        have hq_eq : q = Fintype.card W - p := by
          dsimp [Y, q, p]
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ]
        have hpq : p + q = Fintype.card W := by omega
        have hp_pos : 1 ≤ p := by
          by_contra hp0
          have : p = 0 := by omega
          dsimp [p] at this
          rw [this, zero_mul] at hX_sparse
          omega
        have hq_pos : 1 ≤ q := by omega
        have hp_lt : p < n := by omega
        have hq_lt : q < n := by omega
        let emb₁ : ↥X ↪ W := Function.Embedding.subtype (· ∈ X)
        let emb₂ : ↥Y ↪ W := Function.Embedding.subtype (· ∈ Y)
        let H₁ : SimpleGraph ↥X := H.comap emb₁
        let H₂ : SimpleGraph ↥Y := H.comap emb₂
        let E_cut : SimpleGraph W := {
          Adj := fun u v ↦ H.Adj u v ∧ ((u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X))
          symm := ⟨fun _ _ ⟨h, hor⟩ ↦ ⟨h.symm, hor.elim
            (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩) (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)⟩⟩
          loopless := ⟨fun _ ⟨h, _⟩ ↦ H.ne_of_adj h rfl⟩
        }
        obtain ⟨cd₁, sm₁, ct₁, hd1_cs, hd1_c, hsup₁, hdec₁, hsm₁, hct₁⟩ :=
          ih p hp_lt H₁ (Fintype.card_coe X)
        obtain ⟨cd₂, sm₂, ct₂, hd2_cs, hd2_c, hsup₂, hdec₂, hsm₂, hct₂⟩ :=
          ih q hq_lt H₂ (Fintype.card_coe Y)
        let H_cd : SimpleGraph W := cd₁.map emb₁ ⊔ cd₂.map emb₂
        let H_small : SimpleGraph W := sm₁.map emb₁ ⊔ sm₂.map emb₂
        let H_cuts : SimpleGraph W := ct₁.map emb₁ ⊔ ct₂.map emb₂ ⊔ E_cut
        have hsupp₁ : ∀ {A : SimpleGraph ↥X} {u v : W}, (A.map emb₁).Adj u v → u ∈ X ∧ v ∈ X := by
          intro A u v huv
          rw [SimpleGraph.map_adj] at huv
          obtain ⟨a, b, _, rfl, rfl⟩ := huv
          exact ⟨a.2, b.2⟩
        have hsupp₂ : ∀ {A : SimpleGraph ↥Y} {u v : W}, (A.map emb₂).Adj u v → u ∉ X ∧ v ∉ X := by
          intro A u v huv
          rw [SimpleGraph.map_adj] at huv
          obtain ⟨a, b, _, rfl, rfl⟩ := huv
          exact ⟨(Finset.mem_sdiff.mp a.2).2, (Finset.mem_sdiff.mp b.2).2⟩
        have hmap₁_disj : ∀ {A B : SimpleGraph ↥X}, Disjoint A B →
            Disjoint (A.map emb₁) (B.map emb₁) := by
          intro A B hd
          rw [disjoint_iff_inf_le]
          intro u v ⟨h1, h2⟩
          rw [SimpleGraph.map_adj] at h1 h2
          obtain ⟨a₁, b₁, hA, ha₁, hb₁⟩ := h1
          obtain ⟨a₂, b₂, hB, ha₂, hb₂⟩ := h2
          have := emb₁.injective (ha₁.trans ha₂.symm); subst this
          have := emb₁.injective (hb₁.trans hb₂.symm); subst this
          exact disjoint_iff_inf_le.mp hd ⟨hA, hB⟩
        have hmap₂_disj : ∀ {A B : SimpleGraph ↥Y}, Disjoint A B →
            Disjoint (A.map emb₂) (B.map emb₂) := by
          intro A B hd
          rw [disjoint_iff_inf_le]
          intro u v ⟨h1, h2⟩
          rw [SimpleGraph.map_adj] at h1 h2
          obtain ⟨a₁, b₁, hA, ha₁, hb₁⟩ := h1
          obtain ⟨a₂, b₂, hB, ha₂, hb₂⟩ := h2
          have := emb₂.injective (ha₁.trans ha₂.symm); subst this
          have := emb₂.injective (hb₁.trans hb₂.symm); subst this
          exact disjoint_iff_inf_le.mp hd ⟨hA, hB⟩
        have hXY_disj : ∀ {A : SimpleGraph ↥X} {B : SimpleGraph ↥Y},
            Disjoint (A.map emb₁) (B.map emb₂) := by
          intro A B
          rw [disjoint_iff_inf_le]
          intro u v ⟨hA, hB⟩
          exact (hsupp₂ hB).1 (hsupp₁ hA).1
        have hcut_disj₁ : ∀ {A : SimpleGraph ↥X}, Disjoint (A.map emb₁) E_cut := by
          intro A
          rw [disjoint_iff_inf_le]
          intro u v ⟨hA, _, hor⟩
          rcases hsupp₁ hA with ⟨huX, hvX⟩
          rcases hor with ⟨_, hvn⟩ | ⟨hun, _⟩
          · exact hvn hvX
          · exact hun huX
        have hcut_disj₂ : ∀ {B : SimpleGraph ↥Y}, Disjoint (B.map emb₂) E_cut := by
          intro B
          rw [disjoint_iff_inf_le]
          intro u v ⟨hB, _, hor⟩
          rcases hsupp₂ hB with ⟨hun, hvn⟩
          rcases hor with ⟨huX, _⟩ | ⟨_, hvX⟩
          · exact hun huX
          · exact hvn hvX
        refine ⟨H_cd, H_small, H_cuts, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · -- `Disjoint H_cd H_small`
          rw [disjoint_iff_inf_le]
          intro u v ⟨hcd_uv, hsm_uv⟩
          rcases hcd_uv with h1 | h2 <;> rcases hsm_uv with s1 | s2
          · exact disjoint_iff_inf_le.mp (hmap₁_disj hd1_cs) ⟨h1, s1⟩
          · exact disjoint_iff_inf_le.mp hXY_disj ⟨h1, s2⟩
          · exact disjoint_iff_inf_le.mp hXY_disj ⟨s1, h2⟩
          · exact disjoint_iff_inf_le.mp (hmap₂_disj hd2_cs) ⟨h2, s2⟩
        · -- `Disjoint (H_cd ⊔ H_small) H_cuts`
          rw [disjoint_iff_inf_le]
          intro u v ⟨hcs, hct⟩
          have hd1_cd_ct : Disjoint cd₁ ct₁ := hd1_c.mono_left le_sup_left
          have hd1_sm_ct : Disjoint sm₁ ct₁ := hd1_c.mono_left le_sup_right
          have hd2_cd_ct : Disjoint cd₂ ct₂ := hd2_c.mono_left le_sup_left
          have hd2_sm_ct : Disjoint sm₂ ct₂ := hd2_c.mono_left le_sup_right
          rcases hcs with (c1 | c2) | (s1 | s2) <;> rcases hct with (t1 | t2) | ec
          · exact disjoint_iff_inf_le.mp (hmap₁_disj hd1_cd_ct) ⟨c1, t1⟩
          · exact disjoint_iff_inf_le.mp hXY_disj ⟨c1, t2⟩
          · exact disjoint_iff_inf_le.mp hcut_disj₁ ⟨c1, ec⟩
          · exact disjoint_iff_inf_le.mp hXY_disj ⟨t1, c2⟩
          · exact disjoint_iff_inf_le.mp (hmap₂_disj hd2_cd_ct) ⟨c2, t2⟩
          · exact disjoint_iff_inf_le.mp hcut_disj₂ ⟨c2, ec⟩
          · exact disjoint_iff_inf_le.mp (hmap₁_disj hd1_sm_ct) ⟨s1, t1⟩
          · exact disjoint_iff_inf_le.mp hXY_disj ⟨s1, t2⟩
          · exact disjoint_iff_inf_le.mp hcut_disj₁ ⟨s1, ec⟩
          · exact disjoint_iff_inf_le.mp hXY_disj ⟨t1, s2⟩
          · exact disjoint_iff_inf_le.mp (hmap₂_disj hd2_sm_ct) ⟨s2, t2⟩
          · exact disjoint_iff_inf_le.mp hcut_disj₂ ⟨s2, ec⟩
        · -- `H_cd ⊔ H_small ⊔ H_cuts = H`
          have h1_eq : cd₁.map emb₁ ⊔ sm₁.map emb₁ ⊔ ct₁.map emb₁ = H₁.map emb₁ := by
            ext u v
            simp only [sup_adj, SimpleGraph.map_adj]
            constructor
            · rintro ((⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩) | ⟨a, b, h, rfl, rfl⟩)
              · exact ⟨a, b, hsup₁ ▸ Or.inl (Or.inl h), rfl, rfl⟩
              · exact ⟨a, b, hsup₁ ▸ Or.inl (Or.inr h), rfl, rfl⟩
              · exact ⟨a, b, hsup₁ ▸ Or.inr h, rfl, rfl⟩
            · rintro ⟨a, b, h, rfl, rfl⟩
              rw [← hsup₁, sup_adj, sup_adj] at h
              rcases h with (h | h) | h
              · exact Or.inl (Or.inl ⟨a, b, h, rfl, rfl⟩)
              · exact Or.inl (Or.inr ⟨a, b, h, rfl, rfl⟩)
              · exact Or.inr ⟨a, b, h, rfl, rfl⟩
          have h2_eq : cd₂.map emb₂ ⊔ sm₂.map emb₂ ⊔ ct₂.map emb₂ = H₂.map emb₂ := by
            ext u v
            simp only [sup_adj, SimpleGraph.map_adj]
            constructor
            · rintro ((⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩) | ⟨a, b, h, rfl, rfl⟩)
              · exact ⟨a, b, hsup₂ ▸ Or.inl (Or.inl h), rfl, rfl⟩
              · exact ⟨a, b, hsup₂ ▸ Or.inl (Or.inr h), rfl, rfl⟩
              · exact ⟨a, b, hsup₂ ▸ Or.inr h, rfl, rfl⟩
            · rintro ⟨a, b, h, rfl, rfl⟩
              rw [← hsup₂, sup_adj, sup_adj] at h
              rcases h with (h | h) | h
              · exact Or.inl (Or.inl ⟨a, b, h, rfl, rfl⟩)
              · exact Or.inl (Or.inr ⟨a, b, h, rfl, rfl⟩)
              · exact Or.inr ⟨a, b, h, rfl, rfl⟩
          have hrearr : H_cd ⊔ H_small ⊔ H_cuts =
              (cd₁.map emb₁ ⊔ sm₁.map emb₁ ⊔ ct₁.map emb₁) ⊔
                (cd₂.map emb₂ ⊔ sm₂.map emb₂ ⊔ ct₂.map emb₂) ⊔ E_cut := by
            dsimp [H_cd, H_small, H_cuts]; ac_rfl
          rw [hrearr, h1_eq, h2_eq]
          ext u v
          simp only [sup_adj, SimpleGraph.map_adj, H₁, H₂, E_cut, comap_adj, Subtype.exists]
          constructor
          · rintro ((⟨a, ha, b, hb, h, rfl, rfl⟩ | ⟨a, _, b, _, h, rfl, rfl⟩) | ⟨h, _⟩) <;> exact h
          · intro hH
            by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X
            · exact Or.inl (Or.inl ⟨u, huX, v, hvX, hH, rfl, rfl⟩)
            · exact Or.inr ⟨hH, Or.inl ⟨huX, hvX⟩⟩
            · exact Or.inr ⟨hH, Or.inr ⟨huX, hvX⟩⟩
            · exact Or.inl (Or.inr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huX⟩,
                v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩, hH, rfl, rfl⟩)
        · -- `HasCycleEdgeDecomp H_cd (cutDenseDecompConst * Fintype.card W)`
          rw [Fintype.card_coe] at hdec₁ hdec₂
          have hm₁ : HasCycleEdgeDecomp (cd₁.map emb₁) (cutDenseDecompConst * p) :=
            hdec₁.map_emb emb₁
          have hm₂ : HasCycleEdgeDecomp (cd₂.map emb₂) (cutDenseDecompConst * q) :=
            hdec₂.map_emb emb₂
          have hcomb := hm₁.sup_disjoint hXY_disj hm₂
          refine hcomb.mono ?_
          rw [← hpq, Nat.mul_add]
        · -- `2 * H_small.edgeFinset.card ≤ Fintype.card W * 2 ^ K_low`
          rw [Fintype.card_coe] at hsm₁ hsm₂
          have hcard_sm : (@edgeFinset W H_small H_small.fintypeEdgeSet).card ≤
              sm₁.edgeFinset.card + sm₂.edgeFinset.card := by
            have h12 : (@edgeFinset W H_small H_small.fintypeEdgeSet).card ≤
                (sm₁.map emb₁).edgeFinset.card + (sm₂.map emb₂).edgeFinset.card :=
              card_edgeFinset_le_add_of_le_sup (le_rfl : H_small ≤ sm₁.map emb₁ ⊔ sm₂.map emb₂)
            have hm1 : (sm₁.map emb₁).edgeFinset.card ≤ sm₁.edgeFinset.card :=
              card_edgeFinset_map_le_aux emb₁ sm₁
            have hm2 : (sm₂.map emb₂).edgeFinset.card ≤ sm₂.edgeFinset.card :=
              card_edgeFinset_map_le_aux emb₂ sm₂
            omega
          have hsm_inst : ∀ (inst : Fintype H_small.edgeSet),
              (@edgeFinset W H_small inst).card =
                (@edgeFinset W H_small H_small.fintypeEdgeSet).card := by
            intro inst; congr 2; exact Subsingleton.elim _ _
          rw [hsm_inst _]
          calc
            2 * (@edgeFinset W H_small H_small.fintypeEdgeSet).card
              ≤ 2 * sm₁.edgeFinset.card + 2 * sm₂.edgeFinset.card := by omega
            _ ≤ p * 2 ^ K_low + q * 2 ^ K_low := Nat.add_le_add hsm₁ hsm₂
            _ = (p + q) * 2 ^ K_low := by ring
            _ = Fintype.card W * 2 ^ K_low := by rw [hpq]
        · -- `2 * 2 ^ (K_low / 32) * H_cuts.edgeFinset.card ≤ |W| * (|W| - 1)`
          rw [Fintype.card_coe] at hct₁ hct₂
          have hcard_ecut : E_cut.edgeFinset.card ≤ cutEdgeCount H X := by
            unfold cutEdgeCount
            calc
              E_cut.edgeFinset.card ≤
                  (((X ×ˢ (Finset.univ \ X)).filter (fun z ↦ H.Adj z.1 z.2)).image
                    (fun z ↦ s(z.1, z.2))).card := by
                apply Finset.card_le_card
                intro e he
                rw [mem_edgeFinset] at he
                induction e using Sym2.ind with
                | _ u v =>
                  rcases he with ⟨hH, ⟨huX, hvn⟩ | ⟨hun, hvX⟩⟩
                  · exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr
                      ⟨Finset.mem_product.mpr ⟨huX, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvn⟩⟩,
                        hH⟩, rfl⟩
                  · exact Finset.mem_image.mpr ⟨(v, u), Finset.mem_filter.mpr
                      ⟨Finset.mem_product.mpr ⟨hvX, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hun⟩⟩,
                        hH.symm⟩, Sym2.eq_swap⟩
              _ ≤ ((X ×ˢ (Finset.univ \ X)).filter (fun z ↦ H.Adj z.1 z.2)).card :=
                Finset.card_image_le
          have hlog_ge : K_low ≤ Nat.log 2 (Fintype.card W) :=
            Nat.le_log_of_pow_le (by decide) hn_low
          have hpow_le : 2 ^ (K_low / 32) ≤ 2 ^ (Nat.log 2 (Fintype.card W) / 32) :=
            Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hlog_ge)
          have hecut_bound : 2 * 2 ^ (K_low / 32) * E_cut.edgeFinset.card ≤ 2 * p * q := by
            have h1 : 2 ^ (K_low / 32) * E_cut.edgeFinset.card ≤ p * q := by
              calc
                2 ^ (K_low / 32) * E_cut.edgeFinset.card
                  ≤ 2 ^ (Nat.log 2 (Fintype.card W) / 32) * cutEdgeCount H X :=
                    Nat.mul_le_mul hpow_le hcard_ecut
                _ ≤ p * q := by
                  dsimp [p]; rw [hq_eq]
                  exact le_of_lt hX_sparse
            linarith
          have hcard_ct : (@edgeFinset W H_cuts H_cuts.fintypeEdgeSet).card ≤
              ct₁.edgeFinset.card + ct₂.edgeFinset.card + E_cut.edgeFinset.card := by
            have h12 : (@edgeFinset W H_cuts H_cuts.fintypeEdgeSet).card ≤
                (ct₁.map emb₁ ⊔ ct₂.map emb₂).edgeFinset.card + E_cut.edgeFinset.card :=
              card_edgeFinset_le_add_of_le_sup
                (le_rfl : H_cuts ≤ (ct₁.map emb₁ ⊔ ct₂.map emb₂) ⊔ E_cut)
            have h1 : (ct₁.map emb₁ ⊔ ct₂.map emb₂).edgeFinset.card ≤
                (ct₁.map emb₁).edgeFinset.card + (ct₂.map emb₂).edgeFinset.card :=
              card_edgeFinset_le_add_of_le_sup
                (le_rfl : ct₁.map emb₁ ⊔ ct₂.map emb₂ ≤ ct₁.map emb₁ ⊔ ct₂.map emb₂)
            have hm1 : (ct₁.map emb₁).edgeFinset.card ≤ ct₁.edgeFinset.card :=
              card_edgeFinset_map_le_aux emb₁ ct₁
            have hm2 : (ct₂.map emb₂).edgeFinset.card ≤ ct₂.edgeFinset.card :=
              card_edgeFinset_map_le_aux emb₂ ct₂
            omega
          calc
            2 * 2 ^ (K_low / 32) * (@edgeFinset W H_cuts H_cuts.fintypeEdgeSet).card
              ≤ 2 * 2 ^ (K_low / 32) *
                  (ct₁.edgeFinset.card + ct₂.edgeFinset.card + E_cut.edgeFinset.card) :=
                Nat.mul_le_mul_left _ hcard_ct
            _ = 2 * 2 ^ (K_low / 32) * ct₁.edgeFinset.card +
                2 * 2 ^ (K_low / 32) * ct₂.edgeFinset.card +
                2 * 2 ^ (K_low / 32) * E_cut.edgeFinset.card := by ring
            _ ≤ p * (p - 1) + q * (q - 1) + 2 * p * q :=
              Nat.add_le_add (Nat.add_le_add hct₁ hct₂) hecut_bound
            _ = (p + q) * (p + q - 1) := by
              have hp1 : p - 1 + 1 = p := by omega
              have hq1 : q - 1 + 1 = q := by omega
              have hpq1 : p + q - 1 + 1 = p + q := by omega
              zify [hp_pos, hq_pos, (show 1 ≤ p + q by omega)]
              ring
            _ = Fintype.card W * (Fintype.card W - 1) := by rw [hpq]

end Erdos184Proof
