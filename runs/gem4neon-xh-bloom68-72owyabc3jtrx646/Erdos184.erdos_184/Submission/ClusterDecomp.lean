import Submission.ClusterProb
import Submission.ClusterAbsorb

/-!
# Single-Cluster Decomposition (`decompose_one_cluster`)

Combines Random Choice 1 + Step A (`Submission.ClusterProb.exists_cluster_vertex_partition`),
Random Choice 2 (`Submission.ClusterProb.exists_reservoir_edge_split`), and the 6-phase
cluster absorber (`Submission.ClusterAbsorb.absorb_six_phases`) into the clean single-cluster
cycle-edge decomposition theorem `decompose_one_cluster`.
-/

open SimpleGraph Finset

namespace Erdos184

section ClusterDecomp

/-- Elementary inequality: `Real.exp (β / 2) ≤ 1 + β` for all `0 ≤ β ≤ 1`. -/
private lemma exp_half_le_one_add {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Real.exp (β / 2) ≤ 1 + β := by
  have h1 : 1 - β / 2 ≤ Real.exp (-(β / 2)) := by
    have := Real.add_one_le_exp (-(β / 2))
    linarith
  have hpos : 0 < 1 - β / 2 := by linarith
  have hexp_pos : 0 < Real.exp (-(β / 2)) := Real.exp_pos _
  have hinv : Real.exp (β / 2) ≤ (1 - β / 2)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hpos]
    have hmul : Real.exp (-(β / 2)) * Real.exp (β / 2) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : (1 - β / 2) * Real.exp (β / 2) ≤ Real.exp (-(β / 2)) * Real.exp (β / 2) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    linarith
  have h2 : (1 - β / 2)⁻¹ ≤ 1 + β := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  exact le_trans hinv h2

open Classical in
/-- **Single-Cluster Decomposition (`decompose_one_cluster`)**:
Given a cluster `(B : Fin k_a → Finset V, W_a : Finset V)` and a graph `G_a` supported on
`U_a ∪ W_a` with no edges inside `W_a`, satisfying `ClusterParamsOk m k_a d_b γ_b N_min`,
block cut-density `d_b` and min-degree `γ_b` inside each `B i`, high degree `≥ m^(9/10)`
for every `w ∈ W_a` into `U_a`, and block-cut virtual-cut lower bound `(1/2) m^(49/25)`,
decomposes `G_a` into at most `(18 + sparseDecompConst (1/25) 50) * (U_a.card + W_a.card)`
simple cycles and single edges. -/
theorem decompose_one_cluster {V : Type*} [Fintype V] [DecidableEq V]
    {m k_a : ℕ} {d_b γ_b N_min : ℝ}
    {G_a : SimpleGraph V} {B : Fin k_a → Finset V} {W_a : Finset V}
    (hp : ClusterParamsOk m k_a d_b γ_b N_min)
    (hB_disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hUW_disj : Disjoint (Finset.univ.biUnion B) W_a)
    (hM_le : (Finset.univ.biUnion B).card + W_a.card ≤ m)
    (hB_size : ∀ i : Fin k_a, N_min ≤ ((B i).card : ℝ))
    (hG_supp : ∀ u v, G_a.Adj u v →
      (u ∈ Finset.univ.biUnion B ∧ v ∈ Finset.univ.biUnion B) ∨
      (u ∈ Finset.univ.biUnion B ∧ v ∈ W_a) ∨
      (u ∈ W_a ∧ v ∈ Finset.univ.biUnion B))
    (hcd : ∀ i : Fin k_a, IsCutDense G_a (B i) d_b)
    (hdeg_B : ∀ i : Fin k_a, ∀ v ∈ B i,
      γ_b * ((B i).card : ℝ) ≤ ((G_a.neighborFinset v ∩ B i).card : ℝ))
    (hdeg_W : ∀ w ∈ W_a,
      (m : ℝ) ^ ((9 : ℝ) / 10) ≤ ((G_a.neighborFinset w ∩ Finset.univ.biUnion B).card : ℝ))
    (hvcut_block : ∀ S : Finset (Fin k_a), S.Nonempty → S ≠ Finset.univ →
      (1 / 2 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) ≤
        (virtCut G_a (Finset.univ.biUnion B) W_a (S.biUnion B) : ℝ)) :
    HasCycleEdgeDecomp G_a
      ((18 + sparseDecompConst (1 / 25) 50) * ((Finset.univ.biUnion B).card + W_a.card)) := by
  set U_a : Finset V := Finset.univ.biUnion B
  have hU_ge : N_min ≤ (U_a.card : ℝ) := by
    let i0 : Fin k_a := ⟨0, hp.hka_pos⟩
    have hsub : B i0 ⊆ U_a := Finset.subset_biUnion_of_mem B (Finset.mem_univ i0)
    exact le_trans (hB_size i0) (Nat.cast_le.mpr (Finset.card_le_card hsub))
  -- Step 1: Random Choice 1 + Step A vertex partition
  obtain ⟨A, C, hA_disj, hA_union, hC_disj, hC_union, hA_size, hG_nbr, hG_vcut⟩ :=
    exists_cluster_vertex_partition hp hB_disj hUW_disj hM_le hB_size hG_supp
      hcd hdeg_B hdeg_W hvcut_block
  -- Step 2: Random Choice 2 edge split into `G_minus` and 6 reservoirs `R_star`
  obtain ⟨G_minus, R_star, hR_disj, hGm_disj, hG_eq, hR_sparse, hR_deg, hR_nbr_real, hR_vcut⟩ :=
    exists_reservoir_edge_split hp hUW_disj hA_disj hA_union hC_disj hC_union
      hM_le hU_ge hG_supp hA_size hG_nbr hG_vcut
  -- Step 3: Verify deterministic parameters for `absorb_six_phases`
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by have := hp.hm150; omega
    exact_mod_cast this
  have hd_tilde_pos : 0 < clusterDTilde m := by
    unfold clusterDTilde
    positivity
  have hΔ_R_pos : 0 < clusterDeltaR m := by
    unfold clusterDeltaR
    positivity
  have hL_pos : 0 < clusterLStep m N_min := by
    unfold clusterLStep
    omega
  have hR_nbr : ∀ j : Fin 6, ∀ r : Fin 3, ∀ v ∈ U_a ∪ W_a,
      2 * clusterSMin m + Nat.sqrt (2 * (U_a.card + W_a.card)) ≤
        ((R_star j).neighborFinset v ∩ A r).card := by
    intro j r v hv
    have hsqrt : Nat.sqrt (2 * (U_a.card + W_a.card)) ≤ Nat.sqrt (2 * m) :=
      Nat.sqrt_le_sqrt (by omega)
    have hnat : 2 * clusterSMin m + Nat.sqrt (2 * (U_a.card + W_a.card)) ≤
        2 * clusterSMin m + Nat.sqrt (2 * m) := by omega
    have hreal : ((2 * clusterSMin m + Nat.sqrt (2 * (U_a.card + W_a.card)) : ℕ) : ℝ) ≤
        (((R_star j).neighborFinset v ∩ A r).card : ℝ) :=
      le_trans (Nat.cast_le.mpr hnat) (le_trans hp.hnbr_absorb (hR_nbr_real j r v hv))
    exact_mod_cast hreal
  have hA_pos : ∀ r : Fin 3, 0 < (A r).card := by
    intro r
    have hposR : (0 : ℝ) < ((A r).card : ℝ) := lt_of_lt_of_le (by linarith [hp.hN_pos]) (hA_size r)
    exact_mod_cast hposR
  have hBudget_del : ∀ r : Fin 3,
      (((U_a.card + W_a.card) * (4 * clusterLStep m N_min + 2) : ℕ) : ℝ) ≤
        clusterDTilde m * ((A r).card : ℝ) * (clusterSMin m : ℝ) / 4 := by
    intro r
    have h1 : (((U_a.card + W_a.card) * (4 * clusterLStep m N_min + 2) : ℕ) : ℝ) ≤
        ((m * (4 * clusterLStep m N_min + 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right _ hM_le
    have h2 : clusterDTilde m * (N_min / 4) * (clusterSMin m : ℝ) / 4 ≤
        clusterDTilde m * ((A r).card : ℝ) * (clusterSMin m : ℝ) / 4 := by
      have hs0 : (0 : ℝ) ≤ (clusterSMin m : ℝ) := Nat.cast_nonneg _
      have hAr := hA_size r
      have hmul : clusterDTilde m * (N_min / 4) ≤ clusterDTilde m * ((A r).card : ℝ) :=
        mul_le_mul_of_nonneg_left hAr (le_of_lt hd_tilde_pos)
      have hmul2 : clusterDTilde m * (N_min / 4) * (clusterSMin m : ℝ) ≤
          clusterDTilde m * ((A r).card : ℝ) * (clusterSMin m : ℝ) :=
        mul_le_mul_of_nonneg_right hmul hs0
      linarith
    exact le_trans h1 (le_trans hp.hdel_absorb h2)
  have hBudget_exp : ∀ r : Fin 3,
      ((A r).card : ℝ) / 2 <
        (clusterSMin m : ℝ) * (1 + clusterDTilde m * ((A r).card : ℝ) / (4 * clusterDeltaR m)) ^
          clusterLStep m N_min := by
    intro r
    set β₀ : ℝ := clusterDTilde m * (N_min / 4) / (4 * clusterDeltaR m)
    set βr : ℝ := clusterDTilde m * ((A r).card : ℝ) / (4 * clusterDeltaR m)
    have hβ0_pos : 0 < β₀ := by
      dsimp only [β₀]
      have hN4 : 0 < N_min / 4 := by linarith [hp.hN_pos]
      positivity
    have hβ0_le1 : β₀ ≤ 1 := hp.hbeta_le
    have hβ_le : β₀ ≤ βr := by
      dsimp only [β₀, βr]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hA_size r) (le_of_lt hd_tilde_pos)) (by linarith)
    have hexp_step : Real.exp (β₀ / 2) ≤ 1 + βr :=
      le_trans (exp_half_le_one_add (le_of_lt hβ0_pos) hβ0_le1) (by linarith)
    have hL_gt : 2 * Real.log (m : ℝ) / β₀ < (clusterLStep m N_min : ℝ) := by
      unfold clusterLStep
      push_cast
      have hceil : 2 * Real.log (m : ℝ) / β₀ ≤
          (Nat.ceil (2 * Real.log (m : ℝ) / β₀) : ℝ) := Nat.le_ceil _
      dsimp only [β₀] at hceil ⊢
      linarith
    have hL_mul : Real.log (m : ℝ) < (clusterLStep m N_min : ℝ) * (β₀ / 2) := by
      have h := mul_lt_mul_of_pos_right hL_gt (half_pos hβ0_pos)
      have hEq : (2 * Real.log (m : ℝ) / β₀) * (β₀ / 2) = Real.log (m : ℝ) := by
        field_simp [ne_of_gt hβ0_pos]
      linarith
    have hpow_ge : (m : ℝ) < (1 + βr) ^ clusterLStep m N_min := by
      calc (m : ℝ) = Real.exp (Real.log (m : ℝ)) := (Real.exp_log hm_pos).symm
        _ < Real.exp ((clusterLStep m N_min : ℝ) * (β₀ / 2)) := Real.exp_lt_exp.mpr hL_mul
        _ = (Real.exp (β₀ / 2)) ^ clusterLStep m N_min := by
            rw [← Real.exp_nat_mul]
        _ ≤ (1 + βr) ^ clusterLStep m N_min :=
            pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_step _
    have hs_ge1 : (1 : ℝ) ≤ (clusterSMin m : ℝ) := by exact_mod_cast hp.hs_pos
    have hAr_le_m : ((A r).card : ℝ) ≤ (m : ℝ) := by
      have hsub : A r ⊆ U_a := by
        dsimp only [U_a]
        rw [← hA_union]
        exact Finset.subset_biUnion_of_mem A (Finset.mem_univ r)
      have hle : (A r).card ≤ m := le_trans (Finset.card_le_card hsub) (by omega)
      exact_mod_cast hle
    have hAr_half_lt : ((A r).card : ℝ) / 2 < (m : ℝ) := by linarith
    have hpow_pos : 0 < (1 + βr) ^ clusterLStep m N_min := lt_trans hm_pos hpow_ge
    nlinarith
  exact absorb_six_phases hUW_disj hA_disj hA_union hC_disj hC_union hG_supp
    hR_disj hGm_disj hG_eq hR_sparse hd_tilde_pos hΔ_R_pos hp.hs_pos hL_pos
    hR_deg hR_nbr hR_vcut hA_pos hBudget_del hBudget_exp

end ClusterDecomp

end Erdos184
