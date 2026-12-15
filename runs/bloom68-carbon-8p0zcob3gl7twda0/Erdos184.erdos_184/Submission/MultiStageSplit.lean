/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.ScaleDescent

/-!
# Multi-Stage Laminar-and-Split Scale Reduction

Iterates `upperScaleSparse_split_to_leaves` and `laminar_sparseCut_pass` across a tree of leaf
subgraphs to reduce any `IsUpperScaleSparse G (K + K / 32)` graph (`16777216 ≤ K`) edge-disjointly
into a cycle/edge-decomposed part `G_peeled` (`≤ multiStageDecompConst * |V|` pieces) and a sparse
remainder `G_rem` with `G_rem.edgeFinset.card ≤ multiStageEdgeConst * |V| * 2 ^ (K / 64)`.
-/

open SimpleGraph

namespace Erdos184Proof

/-- Explicit constant `2 ^ (24 + 2 * 16384)` bounding the cycle/edge piece count of `16384`
laminar-and-split stages plus final leaf splitting. -/
def multiStageDecompConst : ℕ := 2 ^ (24 + 2 * 16384)

/-- Explicit constant `2 ^ (16384 + 1)` bounding the vertex-duplication factor across `16384`
stages plus final leaf splitting. -/
def multiStageEdgeConst : ℕ := 2 ^ (16384 + 1)

private lemma linear_le_two_pow_u16 {u : ℕ} (hu : 16 ≤ u) :
    2048 * u + 2055 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    calc
      2048 * (d + 1) + 2055 ≤ 2 * (2048 * d + 2055) := by omega
      _ ≤ 2 * 2 ^ d := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1) := by ring

private lemma quartic_log_bound_of_lt_pow {s M : ℕ} (hM : 32768 ≤ M) (hs : s < 2 ^ M) :
    (Nat.log 2 s + 6) ^ 4 ≤ 2 ^ (M / 512) := by
  have hlog_le : Nat.log 2 s ≤ M := by
    by_cases hs0 : s = 0
    · simp [hs0]
    · exact le_of_lt (Nat.log_lt_of_lt_pow hs0 hs)
  let u := M / 2048
  have hu16 : 16 ≤ u := by dsimp [u]; omega
  have hM_ub : M + 6 ≤ 2048 * u + 2055 := by dsimp [u]; omega
  have hbase : Nat.log 2 s + 6 ≤ 2 ^ u :=
    (Nat.add_le_add_right hlog_le 6).trans (hM_ub.trans (linear_le_two_pow_u16 hu16))
  calc
    (Nat.log 2 s + 6) ^ 4 ≤ (2 ^ u) ^ 4 := Nat.pow_le_pow_left hbase 4
    _ = 2 ^ (4 * u) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ (M / 512) := Nat.pow_le_pow_right (by decide) (by dsimp [u]; omega)

open scoped Classical in
private lemma card_edgeFinset_sup_le_ms {W : Type*} {G A B : SimpleGraph W}
    {instG : Fintype G.edgeSet}
    {instA : Fintype A.edgeSet} {instB : Fintype B.edgeSet}
    (hle : G ≤ A ⊔ B) :
    (@edgeFinset W G instG).card ≤
      (@edgeFinset W A instA).card + (@edgeFinset W B instB).card := by
  calc
    (@edgeFinset W G instG).card ≤
        ((@edgeFinset W A instA) ∪ (@edgeFinset W B instB)).card := by
      apply Finset.card_le_card
      intro e he
      rw [mem_edgeFinset] at he
      rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset]
      exact Sym2.ind (fun _ _ h ↦ hle h) e he
    _ ≤ (@edgeFinset W A instA).card + (@edgeFinset W B instB).card :=
      Finset.card_union_le _ _

open scoped Classical in
private lemma card_edgeFinset_iSup_le_ms {V : Type*} {t : ℕ}
    (H : Fin t → SimpleGraph V)
    {instG : Fintype (⨆ i : Fin t, H i).edgeSet}
    {instH : ∀ i : Fin t, Fintype (H i).edgeSet} :
    (@edgeFinset V (⨆ i : Fin t, H i) instG).card ≤
      ∑ i : Fin t, (@edgeFinset V (H i) (instH i)).card := by
  have hsub : (@edgeFinset V (⨆ i : Fin t, H i) instG) ⊆
      Finset.univ.biUnion (fun i ↦ @edgeFinset V (H i) (instH i)) := by
    intro e he
    rw [mem_edgeFinset] at he
    rw [Finset.mem_biUnion]
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    change (⨆ i : Fin t, H i).Adj u v at huv
    rw [iSup_adj] at huv
    obtain ⟨i, hi⟩ := huv
    exact ⟨i, Finset.mem_univ i, mem_edgeFinset.mpr hi⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

open scoped Classical in
lemma HasCycleEdgeDecomp.fintype_iSup_disjoint {V ι : Type*} [Fintype V] [Fintype ι]
    {G : ι → SimpleGraph V} {k : ι → ℕ}
    (hpair : Pairwise (fun i j ↦ Disjoint (G i) (G j)))
    (hdec : ∀ i : ι, HasCycleEdgeDecomp (G i) (k i)) :
    HasCycleEdgeDecomp (⨆ i : ι, G i) (∑ i : ι, k i) := by
  have hbi := HasCycleEdgeDecomp.biSup_disjoint (Finset.univ : Finset ι) G k
    (fun i _ j _ hij ↦ hpair hij) (fun i _ ↦ hdec i)
  have heq : (⨆ i ∈ (Finset.univ : Finset ι), G i) = ⨆ i : ι, G i := by
    ext u v
    simp [iSup_adj]
  rwa [heq] at hbi

open scoped Classical in
private lemma leaf_edges_le_card_mul_pow {V : Type*} [Fintype V]
    {S : Finset V} {H : SimpleGraph V} {M : ℕ}
    (hcard : S.card < 2 ^ M) (hsupp : ∀ u v, H.Adj u v → u ∈ S ∧ v ∈ S) :
    H.edgeFinset.card ≤ S.card * 2 ^ M := by
  let emb : ↥S ↪ V := Function.Embedding.subtype (· ∈ S)
  let L : SimpleGraph ↥S := H.comap emb
  have hsub : H.edgeFinset ⊆ L.edgeFinset.image emb.sym2Map := by
    intro e he
    rw [mem_edgeFinset] at he
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    change H.Adj u v at huv
    rcases hsupp u v huv with ⟨hu, hv⟩
    refine Finset.mem_image.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
    rw [mem_edgeFinset]
    exact huv
  have hL_le : L.edgeFinset.card ≤ S.card * 2 ^ M := by
    have hc2 := L.card_edgeFinset_le_card_choose_two
    rw [Fintype.card_coe S] at hc2
    have hch := Nat.choose_two_right S.card
    have h2 : L.edgeFinset.card ≤ S.card * (S.card - 1) := by
      have := Nat.div_le_self (S.card * (S.card - 1)) 2
      omega
    have hs1 : S.card - 1 ≤ 2 ^ M := by omega
    exact h2.trans (Nat.mul_le_mul_left S.card hs1)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hL_le)

open scoped Classical in
/-- **Single Laminar-and-Split Stage (`M → M - d`)**:
For `32768 ≤ M` and `d ≤ M / 128`, splits an `IsUpperScaleSparse G M` graph on `V` into a
decomposed subgraph `G_peeled` (`≤ 4013001 * |V|` pieces) and `t` pairwise edge-disjoint leaf
graphs `H_rem i` on `↥(S_leaf i)` (`∑ |S_leaf i| ≤ 2 * |V|`), each satisfying
`IsUpperScaleSparse (H_rem i) (M - d)`. -/
theorem single_stage_laminar_split {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M d : ℕ} (hM : 32768 ≤ M) (hd : d ≤ M / 128) (hG : IsUpperScaleSparse G M) :
    ∃ (t : ℕ) (S_leaf : Fin t → Finset V) (H_rem : ∀ i : Fin t, SimpleGraph ↥(S_leaf i))
      (G_peeled : SimpleGraph V),
      let emb := fun i : Fin t ↦ (Function.Embedding.subtype (· ∈ S_leaf i) : ↥(S_leaf i) ↪ V)
      Disjoint G_peeled (⨆ i : Fin t, (H_rem i).map (emb i)) ∧
      Pairwise (fun i j ↦ Disjoint ((H_rem i).map (emb i)) ((H_rem j).map (emb j))) ∧
      G_peeled ⊔ (⨆ i : Fin t, (H_rem i).map (emb i)) = G ∧
      HasCycleEdgeDecomp G_peeled (4013001 * Fintype.card V) ∧
      (∑ i : Fin t, (S_leaf i).card) ≤ 2 * Fintype.card V ∧
      (∀ i : Fin t, IsUpperScaleSparse (H_rem i) (M - d)) := by
  obtain ⟨t, S_leaf, H_leaf, G_peel₀, k_peel, hdisj₀, hpair₀, hsup₀, hleaf, hdec₀, hk_le,
      hsum_S, _⟩ :=
    upperScaleSparse_split_to_leaves (by omega : 20 ≤ M) hG
  let emb : ∀ i : Fin t, ↥(S_leaf i) ↪ V := fun i ↦ Function.Embedding.subtype (· ∈ S_leaf i)
  let L : ∀ i : Fin t, SimpleGraph ↥(S_leaf i) := fun i ↦ (H_leaf i).comap (emb i)
  have hL_map : ∀ i : Fin t, (L i).map (emb i) = H_leaf i := by
    intro i
    ext u v
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩; exact hab
    · intro huv
      rcases (hleaf i).2.2 u v huv with ⟨hu, hv⟩
      exact ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, rfl, rfl⟩
  have hpass : ∀ i : Fin t,
      ∃ H_cd H_rem : SimpleGraph ↥(S_leaf i),
        Disjoint H_cd H_rem ∧
        H_cd ⊔ H_rem = L i ∧
        HasCycleEdgeDecomp H_cd (cutDenseDecompConst * (S_leaf i).card) ∧
        IsUpperScaleSparse H_rem (M - d) := by
    intro i
    obtain ⟨H_cd, H_small, H_cuts, hd_cs, hd_cc, hsup_i, hdec_cd, hsm_le, hct_le⟩ :=
      laminar_sparseCut_pass (3 * M / 4) (Fintype.card ↥(S_leaf i)) (L i) rfl
    rw [Fintype.card_coe (S_leaf i)] at hdec_cd hsm_le hct_le
    let H_rem := H_small ⊔ H_cuts
    have hd_cd_rem : Disjoint H_cd H_rem := by
      rw [disjoint_iff_inf_le]
      intro a b ⟨hcd, hrem⟩
      rcases hrem with hsm | hct
      · exact disjoint_iff_inf_le.mp hd_cs ⟨hcd, hsm⟩
      · exact disjoint_iff_inf_le.mp hd_cc ⟨Or.inl hcd, hct⟩
    have hsup_rem : H_cd ⊔ H_rem = L i := by
      dsimp [H_rem]
      rw [← sup_assoc]
      exact hsup_i
    refine ⟨H_cd, H_rem, hd_cd_rem, hsup_rem, hdec_cd, ?_⟩
    apply IsUpperScaleSparse.of_card_edgeFinset_le
    rw [Fintype.card_coe (S_leaf i)]
    set s := (S_leaf i).card
    have hs_lt : s < 2 ^ M := (hleaf i).2.1
    have hq_log : (Nat.log 2 s + 6) ^ 4 ≤ 2 ^ (M / 512) :=
      quartic_log_bound_of_lt_pow hM hs_lt
    let c_exp := (3 * M / 4) / 32
    have hsm_bound : H_small.edgeFinset.card ≤ 2 ^ (2 * M - c_exp - 1) := by
      have h1 : 2 * H_small.edgeFinset.card ≤ 2 ^ M * 2 ^ (3 * M / 4) :=
        hsm_le.trans (Nat.mul_le_mul_right _ (le_of_lt hs_lt))
      have h2 : 2 ^ M * 2 ^ (3 * M / 4) = 2 * 2 ^ (M + 3 * M / 4 - 1) := by
        rw [← pow_add]
        conv_lhs => rw [show M + 3 * M / 4 = 1 + (M + 3 * M / 4 - 1) by omega, pow_add, pow_one]
      have h3 : H_small.edgeFinset.card ≤ 2 ^ (M + 3 * M / 4 - 1) := by omega
      exact h3.trans (Nat.pow_le_pow_right (by decide) (by dsimp [c_exp]; omega))
    have hct_bound : H_cuts.edgeFinset.card ≤ 2 ^ (2 * M - c_exp - 1) := by
      have hs_sq : s * (s - 1) ≤ 2 ^ (2 * M) := by
        calc
          s * (s - 1) ≤ 2 ^ M * 2 ^ M :=
            Nat.mul_le_mul (le_of_lt hs_lt) ((Nat.sub_le s 1).trans (le_of_lt hs_lt))
          _ = 2 ^ (2 * M) := by rw [← pow_add]; ring_nf
      have hpow_split : 2 ^ (2 * M) = 2 * 2 ^ c_exp * 2 ^ (2 * M - c_exp - 1) := by
        conv_lhs =>
          rw [show 2 * M = 1 + c_exp + (2 * M - c_exp - 1) by dsimp [c_exp]; omega,
            pow_add, pow_add, pow_one]
      have hmul : (2 * 2 ^ c_exp) * H_cuts.edgeFinset.card ≤
          (2 * 2 ^ c_exp) * 2 ^ (2 * M - c_exp - 1) := by
        rw [← hpow_split]
        exact hct_le.trans hs_sq
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hrem_edges : ∀ (instR : Fintype H_rem.edgeSet),
        (@edgeFinset (↥(S_leaf i)) H_rem instR).card ≤ 2 ^ (2 * M - c_exp) := by
      intro instR
      have hcard_le : (@edgeFinset (↥(S_leaf i)) H_rem instR).card ≤
          H_small.edgeFinset.card + H_cuts.edgeFinset.card :=
        card_edgeFinset_sup_le_ms le_rfl
      have h2 : 2 ^ (2 * M - c_exp - 1) + 2 ^ (2 * M - c_exp - 1) = 2 ^ (2 * M - c_exp) := by
        conv_rhs => rw [show 2 * M - c_exp = (2 * M - c_exp - 1) + 1 by dsimp [c_exp]; omega,
          pow_add, pow_one]
        ring
      omega
    have hpow_ub : 2 ^ 22 * 2 ^ (M / 512) * 2 ^ (2 * M - c_exp) ≤ 2 ^ (2 * (M - d)) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [c_exp]; omega)
    have hmul_e : ∀ (instR : Fintype H_rem.edgeSet),
        2 ^ 22 * (Nat.log 2 s + 6) ^ 4 * (@edgeFinset (↥(S_leaf i)) H_rem instR).card ≤
          2 ^ (2 * (M - d)) := fun instR ↦
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_log) (hrem_edges instR)).trans hpow_ub
    exact hmul_e _
  choose H_cd H_rem hd_cd_rem hsup_cd_rem hdec_cd hsp_rem using hpass
  let G_cd_all : SimpleGraph V := ⨆ i : Fin t, (H_cd i).map (emb i)
  let G_rem_all : SimpleGraph V := ⨆ i : Fin t, (H_rem i).map (emb i)
  have hcd_le_leaf : ∀ i, (H_cd i).map (emb i) ≤ H_leaf i := fun i ↦ by
    rw [← hL_map i, ← hsup_cd_rem i]
    exact map_mono_emb (emb i) le_sup_left
  have hrem_le_leaf : ∀ i, (H_rem i).map (emb i) ≤ H_leaf i := fun i ↦ by
    rw [← hL_map i, ← hsup_cd_rem i]
    exact map_mono_emb (emb i) le_sup_right
  have hcd_all_le : G_cd_all ≤ ⨆ i, H_leaf i := iSup_mono hcd_le_leaf
  have hrem_all_le : G_rem_all ≤ ⨆ i, H_leaf i := iSup_mono hrem_le_leaf
  have hdisj_cd_rem_all : Disjoint G_cd_all G_rem_all := by
    rw [disjoint_iff_inf_le]
    intro u v ⟨h1, h2⟩
    change (⨆ i, (H_cd i).map (emb i)).Adj u v at h1
    change (⨆ i, (H_rem i).map (emb i)).Adj u v at h2
    rw [iSup_adj] at h1 h2
    obtain ⟨i, hi⟩ := h1
    obtain ⟨j, hj⟩ := h2
    by_cases hij : i = j
    · subst hij
      exact disjoint_iff_inf_le.mp (disjoint_map_emb (emb i) (hd_cd_rem i)) ⟨hi, hj⟩
    · exact disjoint_iff_inf_le.mp (hpair₀ hij) ⟨hcd_le_leaf i hi, hrem_le_leaf j hj⟩
  have hpair_cd : Pairwise (fun i j ↦ Disjoint ((H_cd i).map (emb i)) ((H_cd j).map (emb j))) :=
    fun i j hij ↦ (hpair₀ hij).mono (hcd_le_leaf i) (hcd_le_leaf j)
  have hpair_rem :
      Pairwise (fun i j ↦ Disjoint ((H_rem i).map (emb i)) ((H_rem j).map (emb j))) :=
    fun i j hij ↦ (hpair₀ hij).mono (hrem_le_leaf i) (hrem_le_leaf j)
  have hsup_cd_rem_all : G_cd_all ⊔ G_rem_all = ⨆ i, H_leaf i := by
    ext u v
    simp only [G_cd_all, G_rem_all, sup_adj, iSup_adj]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨i, hcd_le_leaf i hi⟩
      · exact ⟨i, hrem_le_leaf i hi⟩
    · rintro ⟨i, hi⟩
      rw [← hL_map i, ← hsup_cd_rem i, map_sup_emb] at hi
      rcases hi with h1 | h2
      · exact Or.inl ⟨i, h1⟩
      · exact Or.inr ⟨i, h2⟩
  have hdec_cd_all : HasCycleEdgeDecomp G_cd_all
      (∑ i : Fin t, cutDenseDecompConst * (S_leaf i).card) :=
    HasCycleEdgeDecomp.fintype_iSup_disjoint hpair_cd (fun i ↦ (hdec_cd i).map_emb (emb i))
  have hsum_cd_le :
      (∑ i : Fin t, cutDenseDecompConst * (S_leaf i).card) ≤
        2 * cutDenseDecompConst * Fintype.card V := by
    rw [← Finset.mul_sum]
    calc
      cutDenseDecompConst * ∑ i : Fin t, (S_leaf i).card
        ≤ cutDenseDecompConst * (2 * Fintype.card V) := Nat.mul_le_mul_left _ hsum_S
      _ = 2 * cutDenseDecompConst * Fintype.card V := by ring
  have hdisj_p0_cd : Disjoint G_peel₀ G_cd_all := hdisj₀.mono_right hcd_all_le
  have hdisj_peel_rem : Disjoint (G_peel₀ ⊔ G_cd_all) G_rem_all := by
    rw [disjoint_iff_inf_le]
    intro u v ⟨h1, h2⟩
    rcases h1 with hp | hcd
    · exact disjoint_iff_inf_le.mp (hdisj₀.mono_right hrem_all_le) ⟨hp, h2⟩
    · exact disjoint_iff_inf_le.mp hdisj_cd_rem_all ⟨hcd, h2⟩
  have hdec_peel : HasCycleEdgeDecomp (G_peel₀ ⊔ G_cd_all) (4013001 * Fintype.card V) := by
    refine (hdec₀.sup_disjoint hdisj_p0_cd (hdec_cd_all.mono hsum_cd_le)).mono ?_
    unfold cutDenseDecompConst
    omega
  have hsup_total : (G_peel₀ ⊔ G_cd_all) ⊔ G_rem_all = G := by
    rw [sup_assoc, hsup_cd_rem_all, hsup₀]
  exact ⟨t, S_leaf, H_rem, G_peel₀ ⊔ G_cd_all,
    hdisj_peel_rem, hpair_rem, hsup_total, hdec_peel, hsum_S, hsp_rem⟩

open scoped Classical in
private lemma card_edgeFinset_map_le_ms {U V : Type*}
    (emb : U ↪ V) (A : SimpleGraph U)
    {instM : Fintype (A.map emb).edgeSet} {instA : Fintype A.edgeSet} :
    (@edgeFinset V (A.map emb) instM).card ≤ (@edgeFinset U A instA).card := by
  have hsub : (@edgeFinset V (A.map emb) instM) ⊆ (@edgeFinset U A instA).image emb.sym2Map := by
    intro e he
    rw [mem_edgeFinset] at he
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    change (A.map emb).Adj u v at huv
    rw [SimpleGraph.map_adj] at huv
    obtain ⟨a, b, hab, rfl, rfl⟩ := huv
    exact Finset.mem_image.mpr ⟨s(a, b), mem_edgeFinset.mpr hab, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

open scoped Classical in
/-- **`r`-Stage Iterative Scale Reduction with Fixed Step `s`**:
Starting from `IsUpperScaleSparse G (M_end + r * s)` with `32768 ≤ M_end` and `s ≤ M_end / 128`,
applies `r` laminar-and-split stages followed by a final `upperScaleSparse_split_to_leaves` pass at
`M_end`, producing `G_peeled` (`≤ 2 ^ (24 + 2 * r) * |V|` pieces) and `G_rem`
(`≤ 2 ^ (r + 1) * |V| * 2 ^ M_end` edges). -/
theorem iter_fixed_step_laminar_split (r : ℕ) {M_end s : ℕ}
    (hM : 32768 ≤ M_end) (hs : s ≤ M_end / 128) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      IsUpperScaleSparse G (M_end + r * s) →
      ∃ G_peeled G_rem : SimpleGraph V,
        Disjoint G_peeled G_rem ∧
        G_peeled ⊔ G_rem = G ∧
        HasCycleEdgeDecomp G_peeled (2 ^ (24 + 2 * r) * Fintype.card V) ∧
        G_rem.edgeFinset.card ≤ 2 ^ (r + 1) * Fintype.card V * 2 ^ M_end := by
  induction r with
  | zero =>
    intro V _ G hG
    rw [Nat.zero_mul, Nat.add_zero] at hG
    obtain ⟨t, S_leaf, H_leaf, G_peeled, k_peel, hdisj, _, hsup, hleaf, hdec, hk_le,
        hsum_S, _⟩ :=
      upperScaleSparse_split_to_leaves (by omega : 20 ≤ M_end) hG
    refine ⟨G_peeled, ⨆ i, H_leaf i, hdisj, hsup, ?_, ?_⟩
    · refine hdec.mono (hk_le.trans ?_)
      exact Nat.mul_le_mul_right _ (by norm_num)
    · calc
        (⨆ i : Fin t, H_leaf i).edgeFinset.card
          ≤ ∑ i : Fin t, (H_leaf i).edgeFinset.card := card_edgeFinset_iSup_le_ms H_leaf
        _ ≤ ∑ i : Fin t, (S_leaf i).card * 2 ^ M_end :=
            Finset.sum_le_sum fun i _ ↦
              leaf_edges_le_card_mul_pow (hleaf i).2.1 (hleaf i).2.2
        _ = (∑ i : Fin t, (S_leaf i).card) * 2 ^ M_end := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * Fintype.card V) * 2 ^ M_end := Nat.mul_le_mul_right _ hsum_S
        _ = 2 ^ (0 + 1) * Fintype.card V * 2 ^ M_end := by ring
  | succ r ih =>
    intro V _ G hG
    let M_curr := M_end + (r + 1) * s
    have hM_curr : 32768 ≤ M_curr := by dsimp [M_curr]; omega
    have hs_curr : s ≤ M_curr / 128 := by dsimp [M_curr]; omega
    have hsub_eq : M_curr - s = M_end + r * s := by dsimp [M_curr]; ring_nf; omega
    obtain ⟨t, S_leaf, H_mid, G_peel₀, hdisj₀, hpair₀, hsup₀, hdec₀, hsum_S, hsp_mid⟩ :=
      single_stage_laminar_split hM_curr hs_curr hG
    let emb : ∀ i : Fin t, ↥(S_leaf i) ↪ V := fun i ↦ Function.Embedding.subtype (· ∈ S_leaf i)
    have hsub_ih : ∀ i : Fin t,
        ∃ P_i R_i : SimpleGraph ↥(S_leaf i),
          Disjoint P_i R_i ∧
          P_i ⊔ R_i = H_mid i ∧
          HasCycleEdgeDecomp P_i (2 ^ (24 + 2 * r) * (S_leaf i).card) ∧
          R_i.edgeFinset.card ≤ 2 ^ (r + 1) * (S_leaf i).card * 2 ^ M_end := by
      intro i
      have hsp_i : IsUpperScaleSparse (H_mid i) (M_end + r * s) := hsub_eq ▸ hsp_mid i
      obtain ⟨P_i, R_i, hd, hsup_i, hdec_i, hedge_i⟩ := ih (H_mid i) hsp_i
      rw [Fintype.card_coe (S_leaf i)] at hdec_i hedge_i
      exact ⟨P_i, R_i, hd, hsup_i, hdec_i, hedge_i⟩
    choose P_sub R_sub hd_sub hsup_sub hdec_sub hedge_sub using hsub_ih
    let G_peel_sub : SimpleGraph V := ⨆ i : Fin t, (P_sub i).map (emb i)
    let G_rem : SimpleGraph V := ⨆ i : Fin t, (R_sub i).map (emb i)
    have hP_le : ∀ i, (P_sub i).map (emb i) ≤ (H_mid i).map (emb i) := fun i ↦ by
      rw [← hsup_sub i]; exact map_mono_emb (emb i) le_sup_left
    have hR_le : ∀ i, (R_sub i).map (emb i) ≤ (H_mid i).map (emb i) := fun i ↦ by
      rw [← hsup_sub i]; exact map_mono_emb (emb i) le_sup_right
    have hP_all_le : G_peel_sub ≤ ⨆ i, (H_mid i).map (emb i) := iSup_mono hP_le
    have hR_all_le : G_rem ≤ ⨆ i, (H_mid i).map (emb i) := iSup_mono hR_le
    have hpair_P : Pairwise (fun i j ↦ Disjoint ((P_sub i).map (emb i)) ((P_sub j).map (emb j))) :=
      fun i j hij ↦ (hpair₀ hij).mono (hP_le i) (hP_le j)
    have hdisj_PR : Disjoint G_peel_sub G_rem := by
      rw [disjoint_iff_inf_le]
      intro u v ⟨h1, h2⟩
      change (⨆ i, (P_sub i).map (emb i)).Adj u v at h1
      change (⨆ i, (R_sub i).map (emb i)).Adj u v at h2
      rw [iSup_adj] at h1 h2
      obtain ⟨i, hi⟩ := h1
      obtain ⟨j, hj⟩ := h2
      by_cases hij : i = j
      · subst hij
        exact disjoint_iff_inf_le.mp (disjoint_map_emb (emb i) (hd_sub i)) ⟨hi, hj⟩
      · exact disjoint_iff_inf_le.mp (hpair₀ hij) ⟨hP_le i hi, hR_le j hj⟩
    have hsup_PR : G_peel_sub ⊔ G_rem = ⨆ i, (H_mid i).map (emb i) := by
      ext u v
      simp only [G_peel_sub, G_rem, sup_adj, iSup_adj]
      constructor
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact ⟨i, hP_le i hi⟩
        · exact ⟨i, hR_le i hi⟩
      · rintro ⟨i, hi⟩
        rw [← hsup_sub i, map_sup_emb] at hi
        rcases hi with h1 | h2
        · exact Or.inl ⟨i, h1⟩
        · exact Or.inr ⟨i, h2⟩
    have hdisj_0P : Disjoint G_peel₀ G_peel_sub := hdisj₀.mono_right hP_all_le
    have hdisj_total : Disjoint (G_peel₀ ⊔ G_peel_sub) G_rem := by
      rw [disjoint_iff_inf_le]
      intro u v ⟨h1, h2⟩
      rcases h1 with h0 | hp
      · exact disjoint_iff_inf_le.mp (hdisj₀.mono_right hR_all_le) ⟨h0, h2⟩
      · exact disjoint_iff_inf_le.mp hdisj_PR ⟨hp, h2⟩
    have hsup_total : (G_peel₀ ⊔ G_peel_sub) ⊔ G_rem = G := by
      rw [sup_assoc, hsup_PR, hsup₀]
    have hdec_P_all : HasCycleEdgeDecomp G_peel_sub
        (∑ i : Fin t, 2 ^ (24 + 2 * r) * (S_leaf i).card) :=
      HasCycleEdgeDecomp.fintype_iSup_disjoint hpair_P (fun i ↦ (hdec_sub i).map_emb (emb i))
    have hsum_P_le :
        (∑ i : Fin t, 2 ^ (24 + 2 * r) * (S_leaf i).card) ≤
          2 * 2 ^ (24 + 2 * r) * Fintype.card V := by
      rw [← Finset.mul_sum]
      calc
        2 ^ (24 + 2 * r) * ∑ i : Fin t, (S_leaf i).card
          ≤ 2 ^ (24 + 2 * r) * (2 * Fintype.card V) := Nat.mul_le_mul_left _ hsum_S
        _ = 2 * 2 ^ (24 + 2 * r) * Fintype.card V := by ring
    have hdec_total : HasCycleEdgeDecomp (G_peel₀ ⊔ G_peel_sub)
        (2 ^ (24 + 2 * (r + 1)) * Fintype.card V) := by
      refine (hdec₀.sup_disjoint hdisj_0P (hdec_P_all.mono hsum_P_le)).mono ?_
      have h24 : 4013001 ≤ 2 ^ 24 := by norm_num
      have hpow_ge : 4013001 ≤ 2 ^ (24 + 2 * r) :=
        h24.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have h4_pow : 2 ^ (24 + 2 * (r + 1)) = 4 * 2 ^ (24 + 2 * r) := by
        rw [show 24 + 2 * (r + 1) = (24 + 2 * r) + 2 by omega, pow_add]
        ring
      have hcoef : 4013001 + 2 * 2 ^ (24 + 2 * r) ≤ 2 ^ (24 + 2 * (r + 1)) := by omega
      calc
        4013001 * Fintype.card V + 2 * 2 ^ (24 + 2 * r) * Fintype.card V
          = (4013001 + 2 * 2 ^ (24 + 2 * r)) * Fintype.card V := by ring
        _ ≤ 2 ^ (24 + 2 * (r + 1)) * Fintype.card V := Nat.mul_le_mul_right _ hcoef
    have hedge_total : G_rem.edgeFinset.card ≤ 2 ^ (r + 1 + 1) * Fintype.card V * 2 ^ M_end := by
      calc
        G_rem.edgeFinset.card
          ≤ ∑ i : Fin t, ((R_sub i).map (emb i)).edgeFinset.card :=
            card_edgeFinset_iSup_le_ms _
        _ ≤ ∑ i : Fin t, (R_sub i).edgeFinset.card :=
            Finset.sum_le_sum fun i _ ↦ card_edgeFinset_map_le_ms (emb i) (R_sub i)
        _ ≤ ∑ i : Fin t, 2 ^ (r + 1) * (S_leaf i).card * 2 ^ M_end :=
            Finset.sum_le_sum fun i _ ↦ hedge_sub i
        _ = 2 ^ (r + 1) * (∑ i : Fin t, (S_leaf i).card) * 2 ^ M_end := by
            simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ 2 ^ (r + 1) * (2 * Fintype.card V) * 2 ^ M_end :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum_S)
        _ = 2 ^ (r + 1 + 1) * Fintype.card V * 2 ^ M_end := by
            rw [pow_succ]; ring
    exact ⟨G_peel₀ ⊔ G_peel_sub, G_rem, hdisj_total, hsup_total, hdec_total, hedge_total⟩

open scoped Classical in
/-- **Main Multi-Stage Laminar-and-Split Theorem**:
For `16777216 ≤ K` and any graph `G` on `V` satisfying `IsUpperScaleSparse G (K + K / 32)` (in fact
up to `2 * K - 16382`), decomposes `G` edge-disjointly into `G_peeled`
(`HasCycleEdgeDecomp G_peeled (multiStageDecompConst * |V|)`) and `G_rem` with
`G_rem.edgeFinset.card ≤ multiStageEdgeConst * |V| * 2 ^ (K / 64)`. -/
theorem multi_stage_laminar_split {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K : ℕ} (hK : 16777216 ≤ K) (hG : IsUpperScaleSparse G (K + K / 32)) :
    ∃ G_peeled G_rem : SimpleGraph V,
      Disjoint G_peeled G_rem ∧
      G_peeled ⊔ G_rem = G ∧
      HasCycleEdgeDecomp G_peeled (multiStageDecompConst * Fintype.card V) ∧
      G_rem.edgeFinset.card ≤ multiStageEdgeConst * Fintype.card V * 2 ^ (K / 64) := by
  let M_end := K / 64
  let s := M_end / 128
  have hM : 32768 ≤ M_end := by dsimp [M_end]; omega
  have hle_exp : K + K / 32 ≤ M_end + 16384 * s := by
    dsimp [M_end, s]
    omega
  have hG' : IsUpperScaleSparse G (M_end + 16384 * s) := hG.mono_exp hle_exp
  exact iter_fixed_step_laminar_split 16384 hM le_rfl G hG'

end Erdos184Proof

