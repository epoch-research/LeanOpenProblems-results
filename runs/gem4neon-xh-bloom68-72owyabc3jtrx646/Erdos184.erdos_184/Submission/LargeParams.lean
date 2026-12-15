import Submission.TopDownCut
import Submission.CutLifting
import Submission.ClusterProb

/-!
# Large-`m` Canonical Parameters and Asymptotic Parameter Verification

This module defines the canonical large-`m` parameter schedule for the Erdős Problem 184
construction (`cPrime`, `dZero`, `γZero`, `nMin`, `dBlock`, `γBlock`, `kMax`, `ΔCutNat`,
`EBadMax`, `ΔHi`, `ηStep`), bundles all numerical and probabilistic side-conditions into
`AllLargeParamsOk m`, provides the monotonicity helper `AllLargeParamsOk.clusterParamsOk_of_le`,
and proves that `AllLargeParamsOk m` holds for all sufficiently large `m : ℕ`
(`eventually_allLargeParamsOk` and `exists_allLargeParamsOk_threshold`).
-/

namespace Erdos184

open Filter

section ParameterDefs

/-- Canonical logarithmic parameter `c'(m) = 1 / log₂(m + 2)^2`. -/
noncomputable def cPrime (m : ℕ) : ℝ := 1 / (log2 ((m : ℝ) + 2)) ^ 2

/-- Initial block cut-density parameter `d₀(m) = c'(m)^4 / 80`. -/
noncomputable def dZero (m : ℕ) : ℝ := (cPrime m) ^ 4 / 80

/-- Initial relative minimum degree parameter `γ₀(m) = c'(m) / 2`. -/
noncomputable def γZero (m : ℕ) : ℝ := cPrime m / 2

/-- Minimum block size `N_min(m) = m / (14 * log₂(m + 2)^2)`. -/
noncomputable def nMin (m : ℕ) : ℝ := (m : ℝ) / (14 * (log2 ((m : ℝ) + 2)) ^ 2)

/-- Residual block cut-density parameter `d_b(m) = d₀(m) / 2`. -/
noncomputable def dBlock (m : ℕ) : ℝ := dZero m / 2

/-- Residual relative minimum degree parameter `γ_b(m) = γ₀(m) / 2`. -/
noncomputable def γBlock (m : ℕ) : ℝ := γZero m / 2

/-- Upper bound `k_max(m) = ⌊2 * log₂(m + 2)^2⌋` on the number of blocks. -/
noncomputable def kMax (m : ℕ) : ℕ := Nat.floor (2 * (log2 ((m : ℝ) + 2)) ^ 2)

/-- Top-down cut threshold `Δ_cut(m) = ⌈m^(49/25)⌉`. -/
noncomputable def ΔCutNat (m : ℕ) : ℕ := Nat.ceil ((m : ℝ) ^ ((49 : ℝ) / 25))

/-- Maximum bad edge budget `E_bad_max(m) = ⌈m^(197/100)⌉`. -/
noncomputable def EBadMax (m : ℕ) : ℕ := Nat.ceil ((m : ℝ) ^ ((197 : ℝ) / 100))

/-- High-degree threshold `Δ_hi(m) = ⌊m^(197/200)⌋`. -/
noncomputable def ΔHi (m : ℕ) : ℕ := Nat.floor ((m : ℝ) ^ ((197 : ℝ) / 200))

/-- Step-size parameter `η_step(m) = γ₀(m) / 32`. -/
noncomputable def ηStep (m : ℕ) : ℝ := γZero m / 32

/-- Bundle of all numerical, asymptotic, and probabilistic inequalities required for large `m`. -/
structure AllLargeParamsOk (m : ℕ) : Prop where
  hm150 : 150 ≤ m
  hcPrime_pos : 0 < cPrime m
  hcPrime_le : cPrime m ≤ 1
  hkMax_pos : 0 < kMax m
  hΔHi_pos : 0 < ΔHi m
  hnMin_ge10 : (10 : ℝ) ≤ nMin m
  hnMin_ge_d : 25 / dBlock m ≤ nMin m
  hcluster : ClusterParamsOk m (kMax m) (dBlock m) (γBlock m) (nMin m)
  hE_light : (kMax m : ℝ) * (ΔCutNat m : ℝ) + (m : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) ≤ (EBadMax m : ℝ)
  hvcut_drop : (m : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25)
  hVhighF : 2 * (EBadMax m : ℝ) / (ΔHi m : ℝ) ≤ 3 * (m : ℝ) ^ ((197 : ℝ) / 200)
  hVexc_small : 3 * (m : ℝ) ^ ((197 : ℝ) / 200) ≤ (m : ℝ) / 56
  hX_le_nMin : 3 * (m : ℝ) ^ ((197 : ℝ) / 200) ≤ nMin m
  hfail_2split_1 : ∀ N : ℕ, nMin m ≤ (N : ℝ) → (N : ℝ) ≤ (m : ℝ) →
    fail_prob_2split N (dZero m) (γZero m) < 1
  hfail_2split_2 : ∀ N : ℕ, nMin m ≤ (N : ℝ) → (N : ℝ) ≤ (m : ℝ) →
    fail_prob_2split N ((7 / 8 : ℝ) * dZero m) ((15 / 16 : ℝ) * γZero m) < 1
  h2s_B1 : 6 * (12 / ((15 / 16 : ℝ) * γZero m) + 3) / (ηStep m * (3 / 8 : ℝ)) <
    ((7 / 8 : ℝ) * dZero m / 4) * (((15 / 16 : ℝ) * γZero m) / 2) / 32 * (3 / 8 : ℝ) * nMin m
  h2s_B2 : 3 * (m : ℝ) * (12 / ((15 / 16 : ℝ) * γZero m) + 3) <
    ((7 / 8 : ℝ) * dZero m / 4) * (((15 / 16 : ℝ) * γZero m) / 2) ^ 2 / 64 *
      (3 / 8 * nMin m) ^ 2
  h2s_B3 : 3 * (m : ℝ) ^ ((197 : ℝ) / 200) + 4 <
    (1 / 4 : ℝ) * ((15 / 16 : ℝ) * γZero m) * nMin m
  h2s_cyc : 6 * (kMax m : ℝ) * (3 * (m : ℝ) ^ ((197 : ℝ) / 200)) ≤ (m : ℝ)
  hcl_chunk_3 : (kMax m : ℝ) *
    ((Nat.ceil (2 / (((6 / 8 : ℝ) * dZero m) * ((14 / 16 : ℝ) * γZero m) ^ 2 / 320)) : ℕ) : ℝ) *
    Real.exp (-(((6 / 8 : ℝ) * dZero m) * ((14 / 16 : ℝ) * γZero m) ^ 2 / 320) ^ 2 *
      nMin m / 4) < 1
  hcl_chunk_4 : (kMax m : ℝ) *
    ((Nat.ceil (2 / (((5 / 8 : ℝ) * dZero m) * ((13 / 16 : ℝ) * γZero m) ^ 2 / 320)) : ℕ) : ℝ) *
    Real.exp (-(((5 / 8 : ℝ) * dZero m) * ((13 / 16 : ℝ) * γZero m) ^ 2 / 320) ^ 2 *
      nMin m / 4) < 1
  hcl_Z : (ΔHi m : ℝ) * (6 / ((13 / 16 : ℝ) * γZero m) + 2) / ηStep m <
    ((5 / 8 : ℝ) * dZero m) * ((13 / 16 : ℝ) * γZero m) / 64 * nMin m
  hcl_deg : (ΔHi m : ℝ) + 2 ≤ ((13 / 16 : ℝ) * γZero m) / 4 * nMin m
  hcl_cyc : 4 * (kMax m : ℝ) * (3 * (ΔHi m : ℝ) + 1) *
    ((Nat.ceil (2 / (((5 / 8 : ℝ) * dZero m) * ((13 / 16 : ℝ) * γZero m) ^ 2 / 320)) : ℕ) : ℝ) ≤
    (m : ℝ)
  hdel_deg_all : 3 * (m : ℝ) ^ ((197 : ℝ) / 200) + 2 ≤ (γZero m / 32) * nMin m
  hdel_edge_2s : 3 * (m : ℝ) * (12 / ((15 / 16 : ℝ) * γZero m) + 3) ≤
    ((1 / 8 : ℝ) * dZero m) * (((15 / 16 : ℝ) * γZero m) / 4) ^ 2 * (nMin m) ^ 2
  hdel_edge_cl : (EBadMax m : ℝ) * (6 / ((13 / 16 : ℝ) * γZero m) + 2) ≤
    ((1 / 8 : ℝ) * dZero m) * (((13 / 16 : ℝ) * γZero m) / 4) ^ 2 * (nMin m) ^ 2

private lemma cdiFailBoundThird_nonneg (m : ℕ) (d_b N_min : ℝ) :
    0 ≤ cdiFailBoundThird m d_b N_min := by
  unfold cdiFailBoundThird
  dsimp only
  positivity

/-- Monotonicity of `ClusterParamsOk` in the number of blocks `k_a ≤ kMax m`. -/
lemma AllLargeParamsOk.clusterParamsOk_of_le {m k_a : ℕ}
    (hp : AllLargeParamsOk m) (hk0 : 0 < k_a) (hkle : k_a ≤ kMax m) :
    ClusterParamsOk m k_a (dBlock m) (γBlock m) (nMin m) := by
  have hc := hp.hcluster
  have hka_le : (k_a : ℝ) ≤ (kMax m : ℝ) := Nat.cast_le.mpr hkle
  exact
    { hm150 := hc.hm150
      hka_pos := hk0
      hd_pos := hc.hd_pos
      hd_le := hc.hd_le
      hγ_pos := hc.hγ_pos
      hγ_le := hc.hγ_le
      hN_pos := hc.hN_pos
      hN10 := hc.hN10
      hNd := hc.hNd
      hdeg_U := hc.hdeg_U
      hq6 := hc.hq6
      hrc1_size := by
        have hnn : 0 ≤ 2 * Real.exp (-nMin m / 72) := by positivity
        have hle : 3 * (k_a : ℝ) * (2 * Real.exp (-nMin m / 72)) ≤
            3 * (kMax m : ℝ) * (2 * Real.exp (-nMin m / 72)) := by
          nlinarith
        exact lt_of_le_of_lt hle hc.hrc1_size
      hrc1_cdi := by
        have hnn : 0 ≤ cdiFailBoundThird m (dBlock m) (nMin m) :=
          cdiFailBoundThird_nonneg m (dBlock m) (nMin m)
        have hle : 3 * (k_a : ℝ) * cdiFailBoundThird m (dBlock m) (nMin m) ≤
            3 * (kMax m : ℝ) * cdiFailBoundThird m (dBlock m) (nMin m) := by
          nlinarith
        exact lt_of_le_of_lt hle hc.hrc1_cdi
      hrc1_nbr := hc.hrc1_nbr
      hrc1_mcd := by
        have hpow : (2 : ℝ) ^ k_a ≤ (2 : ℝ) ^ kMax m :=
          pow_le_pow_right₀ (by norm_num) hkle
        have hnn : 0 ≤ Real.exp (-(m : ℝ) ^ ((23 : ℝ) / 25) / 2592) := by positivity
        have hle : 6 * (2 : ℝ) ^ k_a * Real.exp (-(m : ℝ) ^ ((23 : ℝ) / 25) / 2592) ≤
            6 * (2 : ℝ) ^ kMax m * Real.exp (-(m : ℝ) ^ ((23 : ℝ) / 25) / 2592) := by
          nlinarith
        exact lt_of_le_of_lt hle hc.hrc1_mcd
      hstepA_small := hc.hstepA_small
      hstepA_close := hc.hstepA_close
      hstepA_far := hc.hstepA_far
      hrc2_sparse := hc.hrc2_sparse
      hrc2_deg := hc.hrc2_deg
      hrc2_nbr := hc.hrc2_nbr
      hrc2_vcut := hc.hrc2_vcut
      hs_pos := hc.hs_pos
      hnbr_absorb := hc.hnbr_absorb
      hdel_absorb := hc.hdel_absorb
      hbeta_le := hc.hbeta_le }

end ParameterDefs

section BasicHelpers

private lemma log2_m_add_two_ge_one (m : ℕ) : 1 ≤ log2 ((m : ℝ) + 2) :=
  log2_ge_one (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma log2_m_add_two_pos (m : ℕ) : 0 < log2 ((m : ℝ) + 2) :=
  lt_of_lt_of_le zero_lt_one (log2_m_add_two_ge_one m)

private lemma real_log_le_log2_add_two {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m : ℝ) ≤ log2 ((m : ℝ) + 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 2) :=
    Real.log_le_log hm_pos (by linarith)
  have hlm0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := log_two_lt_one
  unfold log2
  rw [le_div_iff₀ hlog2_pos]
  nlinarith

private lemma dZero_eq (m : ℕ) : dZero m = 1 / (80 * (log2 ((m : ℝ) + 2)) ^ 8) := by
  unfold dZero cPrime
  ring

private lemma γZero_eq (m : ℕ) : γZero m = 1 / (2 * (log2 ((m : ℝ) + 2)) ^ 2) := by
  unfold γZero cPrime
  ring

private lemma dBlock_eq (m : ℕ) : dBlock m = 1 / (160 * (log2 ((m : ℝ) + 2)) ^ 8) := by
  unfold dBlock
  rw [dZero_eq]
  ring

private lemma γBlock_eq (m : ℕ) : γBlock m = 1 / (4 * (log2 ((m : ℝ) + 2)) ^ 2) := by
  unfold γBlock
  rw [γZero_eq]
  ring

private lemma ηStep_eq (m : ℕ) : ηStep m = 1 / (64 * (log2 ((m : ℝ) + 2)) ^ 2) := by
  unfold ηStep
  rw [γZero_eq]
  ring

private lemma kMax_pos_all (m : ℕ) : 0 < kMax m := by
  unfold kMax
  have hL : 1 ≤ log2 ((m : ℝ) + 2) := log2_m_add_two_ge_one m
  have h2 : (1 : ℝ) ≤ 2 * (log2 ((m : ℝ) + 2)) ^ 2 := by nlinarith
  exact Nat.floor_pos.mpr h2

private lemma kMax_cast_le (m : ℕ) : (kMax m : ℝ) ≤ 2 * (log2 ((m : ℝ) + 2)) ^ 2 := by
  unfold kMax
  exact Nat.floor_le (by positivity)

private lemma mul_rpow_self {x a b : ℝ} (hx : 0 < x) (hab : 1 + a = b) :
    x * x ^ a = x ^ b := by
  calc x * x ^ a = x ^ (1 : ℝ) * x ^ a := by rw [Real.rpow_one]
    _ = x ^ (1 + a) := (Real.rpow_add hx 1 a).symm
    _ = x ^ b := by rw [hab]

private lemma rpow_mul_self {x a b : ℝ} (hx : 0 < x) (hab : a + 1 = b) :
    x ^ a * x = x ^ b := by
  rw [mul_comm]
  exact mul_rpow_self hx (by linarith)

private lemma eventually_const_mul_log2_pow_lt_rpow (C : ℝ) (a : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, C * (log2 ((m : ℝ) + 2)) ^ a < (m : ℝ) ^ b := by
  filter_upwards [eventually_const_mul_log2_rpow_lt_rpow C (a : ℝ) hb] with m hm
  simpa [Real.rpow_natCast] using hm

private lemma eventually_const_mul_log2_pow_lt_nat (C : ℝ) (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, C * (log2 ((m : ℝ) + 2)) ^ a < (m : ℝ) := by
  filter_upwards [eventually_const_mul_log2_pow_lt_rpow C a (by norm_num : (0 : ℝ) < 1)] with m hm
  simpa [Real.rpow_one] using hm

private lemma eventually_rpow_log2_pow_lt {C c : ℝ} (hc : 0 < c) {p q : ℝ} (hpq : p < q)
    (a d : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      C * (m : ℝ) ^ p * (log2 ((m : ℝ) + 2)) ^ a <
        c * (m : ℝ) ^ q / (log2 ((m : ℝ) + 2)) ^ d := by
  filter_upwards [eventually_rpow_log2_lt hc hpq (a : ℝ) (d : ℝ)] with m hm
  simpa [Real.rpow_natCast] using hm

private lemma eventually_pow_mul_exp_sub_lt {C c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (p a d : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop,
      (m : ℝ) ^ p *
        Real.exp (C * (log2 ((m : ℝ) + 2)) ^ a - c * (m : ℝ) ^ b / (log2 ((m : ℝ) + 2)) ^ d) <
        ε := by
  filter_upwards [eventually_rpow_mul_exp_sub_lt (C := C) hc hε (p : ℝ) (a : ℝ) (d : ℝ) hb] with m hm
  simpa [Real.rpow_natCast] using hm

end BasicHelpers

section GenericProbBounds

private lemma eventually_cdi_term1 {p c_d c_N C_fac : ℝ}
    (hp0 : 0 < p) (hcd : 0 < c_d) (hcN : 0 < c_N) (hC : 0 < C_fac) :
    ∀ᶠ m : ℕ in atTop,
      let L := log2 ((m : ℝ) + 2)
      let d := c_d / L ^ 8
      let N_m := c_N * (m : ℝ) / L ^ 2
      C_fac * L ^ 2 * ((m : ℝ) * Real.exp (-p * d * (N_m - 1) / 32)) < 1 / 24 := by
  have hN2 := eventually_const_mul_log2_pow_lt_nat (2 / c_N) 2
  have hL2 := eventually_const_mul_log2_pow_lt_nat 1 2
  have ht1 := eventually_pow_mul_exp_sub_lt (C := 0) (c := p * c_d * c_N / 64)
    (ε := 1 / (24 * C_fac)) (by positivity) (by positivity) 2 0 10 (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hN2, hL2, ht1, eventually_ge_atTop (1 : ℕ)] with m hN2m hL2m ht1m hm1
  dsimp only
  generalize hLdef : log2 ((m : ℝ) + 2) = L
  have hLpos : 0 < L := by rw [← hLdef]; exact log2_m_add_two_pos m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hLdef] at hN2m hL2m ht1m
  have hL2_le_m : L ^ 2 ≤ (m : ℝ) := by linarith
  have hN_ge2 : 2 ≤ c_N * (m : ℝ) / L ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : 2 * L ^ 2 < c_N * (m : ℝ) := by
      have := mul_lt_mul_of_pos_left hN2m hcN
      rwa [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hcN)] at this
    linarith
  have hexp1 : -p * (c_d / L ^ 8) * (c_N * (m : ℝ) / L ^ 2 - 1) / 32 ≤
      0 * L ^ 0 - (p * c_d * c_N / 64) * (m : ℝ) ^ (1 : ℝ) / L ^ 10 := by
    rw [Real.rpow_one]
    have hNhalf : (c_N * (m : ℝ) / L ^ 2) / 2 ≤ c_N * (m : ℝ) / L ^ 2 - 1 := by linarith
    have hpd : 0 ≤ p * (c_d / L ^ 8) := by positivity
    have h1 : p * (c_d / L ^ 8) * ((c_N * (m : ℝ) / L ^ 2) / 2) / 32 ≤
        p * (c_d / L ^ 8) * (c_N * (m : ℝ) / L ^ 2 - 1) / 32 := by
      gcongr
    have h2 : p * (c_d / L ^ 8) * ((c_N * (m : ℝ) / L ^ 2) / 2) / 32 =
        (p * c_d * c_N / 64) * (m : ℝ) / L ^ 10 := by ring
    linarith
  have hprod : C_fac * L ^ 2 * (m : ℝ) ≤ C_fac * (m : ℝ) ^ 2 := by
    calc C_fac * L ^ 2 * (m : ℝ)
        ≤ C_fac * (m : ℝ) * (m : ℝ) := by gcongr
      _ = C_fac * (m : ℝ) ^ 2 := by ring
  have hlt1 : C_fac * ((m : ℝ) ^ 2 *
      Real.exp (0 * L ^ 0 - (p * c_d * c_N / 64) * (m : ℝ) ^ (1 : ℝ) / L ^ 10)) < 1 / 24 := by
    have h := mul_lt_mul_of_pos_left ht1m hC
    have hval : C_fac * (1 / (24 * C_fac)) = 1 / 24 := by field_simp
    linarith
  calc C_fac * L ^ 2 * ((m : ℝ) * Real.exp (-p * (c_d / L ^ 8) * (c_N * (m : ℝ) / L ^ 2 - 1) / 32))
      = (C_fac * L ^ 2 * (m : ℝ)) *
          Real.exp (-p * (c_d / L ^ 8) * (c_N * (m : ℝ) / L ^ 2 - 1) / 32) := by ring
    _ ≤ (C_fac * (m : ℝ) ^ 2) *
          Real.exp (0 * L ^ 0 - (p * c_d * c_N / 64) * (m : ℝ) ^ (1 : ℝ) / L ^ 10) := by
        gcongr
    _ = C_fac * ((m : ℝ) ^ 2 *
          Real.exp (0 * L ^ 0 - (p * c_d * c_N / 64) * (m : ℝ) ^ (1 : ℝ) / L ^ 10)) := by ring
    _ < 1 / 24 := hlt1

private lemma eventually_cdi_term2 {p c_N C_fac : ℝ}
    (hp0 : 0 < p) (hcN : 0 < c_N) (hC : 0 < C_fac) :
    ∀ᶠ m : ℕ in atTop,
      let L := log2 ((m : ℝ) + 2)
      let N_m := c_N * (m : ℝ) / L ^ 2
      C_fac * L ^ 2 * (2 * Real.exp (-p * N_m / 48)) < 1 / 24 := by
  have hL2 := eventually_const_mul_log2_pow_lt_nat 1 2
  have ht2 := eventually_pow_mul_exp_sub_lt (C := 0) (c := p * c_N / 48)
    (ε := 1 / (48 * C_fac)) (by positivity) (by positivity) 1 0 2 (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hL2, ht2] with m hL2m ht2m
  dsimp only
  generalize hLdef : log2 ((m : ℝ) + 2) = L
  rw [hLdef] at hL2m ht2m
  have hL2_le_m : L ^ 2 ≤ (m : ℝ) ^ 1 := by simp only [pow_one]; linarith
  have hexp2 : -p * (c_N * (m : ℝ) / L ^ 2) / 48 =
      0 * L ^ 0 - (p * c_N / 48) * (m : ℝ) ^ (1 : ℝ) / L ^ 2 := by
    rw [Real.rpow_one]; ring
  have hlt2 : (2 * C_fac) * ((m : ℝ) ^ 1 *
      Real.exp (0 * L ^ 0 - (p * c_N / 48) * (m : ℝ) ^ (1 : ℝ) / L ^ 2)) < 1 / 24 := by
    have h := mul_lt_mul_of_pos_left ht2m (by positivity : 0 < 2 * C_fac)
    have hval : 2 * C_fac * (1 / (48 * C_fac)) = 1 / 24 := by field_simp; norm_num
    linarith
  calc C_fac * L ^ 2 * (2 * Real.exp (-p * (c_N * (m : ℝ) / L ^ 2) / 48))
      = (2 * C_fac) * L ^ 2 *
          Real.exp (0 * L ^ 0 - (p * c_N / 48) * (m : ℝ) ^ (1 : ℝ) / L ^ 2) := by
        rw [hexp2]; ring
    _ ≤ (2 * C_fac) * (m : ℝ) ^ 1 *
          Real.exp (0 * L ^ 0 - (p * c_N / 48) * (m : ℝ) ^ (1 : ℝ) / L ^ 2) := by
        gcongr
    _ = (2 * C_fac) * ((m : ℝ) ^ 1 *
          Real.exp (0 * L ^ 0 - (p * c_N / 48) * (m : ℝ) ^ (1 : ℝ) / L ^ 2)) := by ring
    _ < 1 / 24 := hlt2

private lemma cdi_term3_pointwise {p c_d c_N C_fac c_ε C_D c_τ C_M C_DM c_exp L mR : ℝ}
    (hp0 : 0 < p) (hcN : 0 < c_N) (hC : 0 < C_fac)
    (hcε : 0 < c_ε) (hCD : 0 < C_D) (hcτ : 0 < c_τ)
    (hcε_def : c_ε = p ^ 2 * c_d ^ 2 / 100)
    (hCD_def : C_D = 2 / c_ε ^ 2 + 3)
    (hcτ_def : c_τ = c_ε ^ 2 * c_d ^ 2 / 400)
    (hCM_def : C_M = 12 * C_D / c_τ + 2)
    (hCDM_def : C_DM = C_D * C_M)
    (hcexp_def : c_exp = p ^ 2 * c_τ ^ 2 * c_N / (2 * C_D))
    (hL1 : 1 ≤ L) (hm_pos : 0 < mR) (hL2_le_m : L ^ 2 ≤ mR)
    (ht3m : mR ^ 1 * Real.exp (C_DM * L ^ 112 - c_exp * mR ^ (1 : ℝ) / L ^ 130) <
      1 / (96 * C_fac))
    {d N_m ε τ : ℝ} {k_m D M : ℕ}
    (hd_def : d = c_d / L ^ 8)
    (hN_def : N_m = c_N * mR / L ^ 2)
    (hε_def : ε = p ^ 2 * d ^ 2 / 100)
    (hk_def : k_m = Nat.ceil (1 / ε ^ 2))
    (hD_def : D = 2 * k_m + 1)
    (hτ_def : τ = ε ^ 2 * d ^ 2 / 400)
    (hM_def : M = Nat.ceil (12 * (D : ℝ) / τ)) :
    C_fac * L ^ 2 * (((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
      Real.exp (-p ^ 2 * τ ^ 2 * N_m / (2 * (D : ℝ)))) < 1 / 24 := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL32_ge1 : (1 : ℝ) ≤ L ^ 32 := one_le_pow₀ hL1
  have hL80_ge1 : (1 : ℝ) ≤ L ^ 80 := one_le_pow₀ hL1
  have hε_eq : ε = c_ε / L ^ 16 := by rw [hε_def, hd_def, hcε_def]; ring
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hτ_eq : τ = c_τ / L ^ 48 := by rw [hτ_def, hε_eq, hd_def, hcτ_def]; ring
  have hτ_pos : 0 < τ := by rw [hτ_eq]; positivity
  have hD_pos : (0 : ℝ) < (D : ℝ) := by rw [hD_def]; positivity
  have hk_le : (k_m : ℝ) ≤ (1 / c_ε ^ 2 + 1) * L ^ 32 := by
    have hceil : (k_m : ℝ) < 1 / ε ^ 2 + 1 := by
      rw [hk_def]; exact Nat.ceil_lt_add_one (by positivity)
    have hinv : 1 / ε ^ 2 = (1 / c_ε ^ 2) * L ^ 32 := by rw [hε_eq]; field_simp
    have hsum : (1 / c_ε ^ 2) * L ^ 32 + 1 ≤ (1 / c_ε ^ 2) * L ^ 32 + L ^ 32 := by linarith
    have heq : (1 / c_ε ^ 2) * L ^ 32 + L ^ 32 = (1 / c_ε ^ 2 + 1) * L ^ 32 := by ring
    linarith
  have hD_le : (D : ℝ) ≤ C_D * L ^ 32 := by
    have hDcast : (D : ℝ) = 2 * (k_m : ℝ) + 1 := by rw [hD_def]; push_cast; ring
    have h1 : 2 * (k_m : ℝ) + 1 ≤ 2 * ((1 / c_ε ^ 2 + 1) * L ^ 32) + L ^ 32 := by linarith
    have h2 : 2 * ((1 / c_ε ^ 2 + 1) * L ^ 32) + L ^ 32 = C_D * L ^ 32 := by rw [hCD_def]; ring
    linarith
  have hM_le : (M : ℝ) + 1 ≤ C_M * L ^ 80 := by
    have hceil : (M : ℝ) < 12 * (D : ℝ) / τ + 1 := by
      rw [hM_def]; exact Nat.ceil_lt_add_one (by positivity)
    have hratio : 12 * (D : ℝ) / τ ≤ (12 * C_D / c_τ) * L ^ 80 := by
      rw [hτ_eq]
      have h1 : 12 * (D : ℝ) / (c_τ / L ^ 48) = 12 * (D : ℝ) * L ^ 48 / c_τ := by field_simp
      rw [h1]
      have h2 : 12 * (D : ℝ) * L ^ 48 ≤ 12 * (C_D * L ^ 32) * L ^ 48 := by gcongr
      have h3 : 12 * (C_D * L ^ 32) * L ^ 48 / c_τ = (12 * C_D / c_τ) * L ^ 80 := by ring
      calc 12 * (D : ℝ) * L ^ 48 / c_τ
          ≤ 12 * (C_D * L ^ 32) * L ^ 48 / c_τ := div_le_div_of_nonneg_right h2 (le_of_lt hcτ)
        _ = (12 * C_D / c_τ) * L ^ 80 := h3
    have h1 : 12 * (D : ℝ) / τ + 2 ≤ (12 * C_D / c_τ) * L ^ 80 + 2 * L ^ 80 := by linarith
    have h2 : (12 * C_D / c_τ) * L ^ 80 + 2 * L ^ 80 = C_M * L ^ 80 := by rw [hCM_def]; ring
    linarith
  have hM1_exp : (M : ℝ) + 1 ≤ Real.exp ((M : ℝ) + 1) := by
    have := Real.add_one_le_exp ((M : ℝ) + 1)
    linarith
  have hpow_exp : ((M : ℝ) + 1) ^ D ≤ Real.exp ((D : ℝ) * ((M : ℝ) + 1)) := by
    calc ((M : ℝ) + 1) ^ D
        ≤ (Real.exp ((M : ℝ) + 1)) ^ D := pow_le_pow_left₀ (by positivity) hM1_exp D
      _ = Real.exp ((D : ℝ) * ((M : ℝ) + 1)) := (Real.exp_nat_mul _ D).symm
  have hD_exp : (D : ℝ) ≤ Real.exp ((D : ℝ) * ((M : ℝ) + 1)) := by
    have h1 : (D : ℝ) ≤ (D : ℝ) * ((M : ℝ) + 1) := by
      calc (D : ℝ) = (D : ℝ) * 1 := (mul_one _).symm
        _ ≤ (D : ℝ) * ((M : ℝ) + 1) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) M]
    have h2 := Real.add_one_le_exp ((D : ℝ) * ((M : ℝ) + 1))
    linarith
  have hDM_le : (D : ℝ) * ((M : ℝ) + 1) ≤ C_DM * L ^ 112 := by
    calc (D : ℝ) * ((M : ℝ) + 1)
        ≤ (C_D * L ^ 32) * (C_M * L ^ 80) := by gcongr
      _ = C_DM * L ^ 112 := by rw [hCDM_def]; ring
  have hpref : ((M : ℝ) + 1) ^ D + (D : ℝ) ≤ 2 * Real.exp (C_DM * L ^ 112) := by
    have hexp_mono : Real.exp ((D : ℝ) * ((M : ℝ) + 1)) ≤ Real.exp (C_DM * L ^ 112) :=
      Real.exp_le_exp.mpr hDM_le
    linarith
  have hneg_exp : -p ^ 2 * τ ^ 2 * N_m / (2 * (D : ℝ)) ≤
      -c_exp * mR ^ (1 : ℝ) / L ^ 130 := by
    rw [Real.rpow_one]
    have hnum_nn : 0 ≤ p ^ 2 * τ ^ 2 * N_m := by rw [hN_def]; positivity
    have hdiv : p ^ 2 * τ ^ 2 * N_m / (2 * (C_D * L ^ 32)) ≤
        p ^ 2 * τ ^ 2 * N_m / (2 * (D : ℝ)) := by gcongr
    have heq : p ^ 2 * τ ^ 2 * N_m / (2 * (C_D * L ^ 32)) = c_exp * mR / L ^ 130 := by
      rw [hτ_eq, hN_def, hcexp_def]
      field_simp
    have hneg1 : -p ^ 2 * τ ^ 2 * N_m / (2 * (D : ℝ)) =
        -(p ^ 2 * τ ^ 2 * N_m / (2 * (D : ℝ))) := by ring
    have hneg2 : -c_exp * mR / L ^ 130 = -(c_exp * mR / L ^ 130) := by ring
    linarith
  have hlt3 : (4 * C_fac) * (mR ^ 1 *
      Real.exp (C_DM * L ^ 112 - c_exp * mR ^ (1 : ℝ) / L ^ 130)) < 1 / 24 := by
    have h := mul_lt_mul_of_pos_left ht3m (by positivity : 0 < 4 * C_fac)
    have hval : 4 * C_fac * (1 / (96 * C_fac)) = 1 / 24 := by field_simp; norm_num
    linarith
  have hcomb : ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
      Real.exp (-p ^ 2 * τ ^ 2 * N_m / (2 * (D : ℝ))) ≤
      4 * Real.exp (C_DM * L ^ 112 - c_exp * mR ^ (1 : ℝ) / L ^ 130) := by
    calc ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
            Real.exp (-p ^ 2 * τ ^ 2 * N_m / (2 * (D : ℝ)))
        ≤ (2 * Real.exp (C_DM * L ^ 112)) * 2 *
            Real.exp (-c_exp * mR ^ (1 : ℝ) / L ^ 130) := by gcongr
      _ = 4 * (Real.exp (C_DM * L ^ 112) *
            Real.exp (-c_exp * mR ^ (1 : ℝ) / L ^ 130)) := by ring
      _ = 4 * Real.exp (C_DM * L ^ 112 + -c_exp * mR ^ (1 : ℝ) / L ^ 130) := by
          rw [← Real.exp_add]
      _ = 4 * Real.exp (C_DM * L ^ 112 - c_exp * mR ^ (1 : ℝ) / L ^ 130) := by
          congr 2; ring
  have hL2' : L ^ 2 ≤ mR ^ 1 := by simpa using hL2_le_m
  calc C_fac * L ^ 2 * (((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
          Real.exp (-p ^ 2 * τ ^ 2 * N_m / (2 * (D : ℝ))))
      ≤ C_fac * L ^ 2 * (4 * Real.exp (C_DM * L ^ 112 - c_exp * mR ^ (1 : ℝ) / L ^ 130)) := by
        gcongr
    _ = (4 * C_fac) * L ^ 2 *
          Real.exp (C_DM * L ^ 112 - c_exp * mR ^ (1 : ℝ) / L ^ 130) := by ring
    _ ≤ (4 * C_fac) * mR ^ 1 *
          Real.exp (C_DM * L ^ 112 - c_exp * mR ^ (1 : ℝ) / L ^ 130) := by gcongr
    _ = (4 * C_fac) * (mR ^ 1 *
          Real.exp (C_DM * L ^ 112 - c_exp * mR ^ (1 : ℝ) / L ^ 130)) := by ring
    _ < 1 / 24 := hlt3

private lemma eventually_cdi_term3 {p c_d c_N C_fac : ℝ}
    (hp0 : 0 < p) (hcd : 0 < c_d) (hcN : 0 < c_N) (hC : 0 < C_fac) :
    ∀ᶠ m : ℕ in atTop,
      let L := log2 ((m : ℝ) + 2)
      let d := c_d / L ^ 8
      let N_m := c_N * (m : ℝ) / L ^ 2
      let ε := p ^ 2 * d ^ 2 / 100
      let k_m : ℕ := Nat.ceil (1 / ε ^ 2)
      let D : ℕ := 2 * k_m + 1
      let τ := ε ^ 2 * d ^ 2 / 400
      let M : ℕ := Nat.ceil (12 * (D : ℝ) / τ)
      C_fac * L ^ 2 * (((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
        Real.exp (-p ^ 2 * τ ^ 2 * N_m / (2 * (D : ℝ)))) < 1 / 24 := by
  let c_ε : ℝ := p ^ 2 * c_d ^ 2 / 100
  have hcε : 0 < c_ε := by positivity
  let C_D : ℝ := 2 / c_ε ^ 2 + 3
  have hCD : 0 < C_D := by positivity
  let c_τ : ℝ := c_ε ^ 2 * c_d ^ 2 / 400
  have hcτ : 0 < c_τ := by positivity
  let C_M : ℝ := 12 * C_D / c_τ + 2
  let C_DM : ℝ := C_D * C_M
  let c_exp : ℝ := p ^ 2 * c_τ ^ 2 * c_N / (2 * C_D)
  have hcexp : 0 < c_exp := by positivity
  have hL2 := eventually_const_mul_log2_pow_lt_nat 1 2
  have ht3 := eventually_pow_mul_exp_sub_lt (C := C_DM) (c := c_exp)
    (ε := 1 / (96 * C_fac)) hcexp (by positivity) 1 112 130 (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hL2, ht3, eventually_ge_atTop (1 : ℕ)] with m hL2m ht3m hm1
  exact cdi_term3_pointwise hp0 hcN hC hcε hCD hcτ
    rfl rfl rfl rfl rfl rfl (log2_m_add_two_ge_one m) (Nat.cast_pos.mpr (by omega))
    (by linarith) ht3m rfl rfl rfl rfl rfl rfl rfl

/-- Generic asymptotic bound covering the three-term cut-density inheritance failure expression
in `cdiFailBoundThird` and `fail_prob_2split`. -/
private lemma eventually_cdi_core_small {p c_d c_N C_fac : ℝ}
    (hp0 : 0 < p) (hcd : 0 < c_d) (hcN : 0 < c_N) (hC : 0 < C_fac) :
    ∀ᶠ m : ℕ in atTop,
      let L := log2 ((m : ℝ) + 2)
      let d := c_d / L ^ 8
      let N_m := c_N * (m : ℝ) / L ^ 2
      let ε := p ^ 2 * d ^ 2 / 100
      let k_m : ℕ := Nat.ceil (1 / ε ^ 2)
      let D : ℕ := 2 * k_m + 1
      let τ := ε ^ 2 * d ^ 2 / 400
      let M : ℕ := Nat.ceil (12 * (D : ℝ) / τ)
      C_fac * L ^ 2 *
        ((m : ℝ) * Real.exp (-p * d * (N_m - 1) / 32) +
         2 * Real.exp (-p * N_m / 48) +
         ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
           Real.exp (-p ^ 2 * τ ^ 2 * N_m / (2 * (D : ℝ)))) < 1 / 8 := by
  filter_upwards [eventually_cdi_term1 hp0 hcd hcN hC,
    eventually_cdi_term2 hp0 hcN hC,
    eventually_cdi_term3 hp0 hcd hcN hC] with m h1 h2 h3
  dsimp only at h1 h2 h3 ⊢
  linarith

/-- Generic asymptotic bound showing `fail_prob_2split N (c_d / L^8) (c_γ / L^2) < 1`
uniformly for all `N` with `nMin m ≤ N ≤ m`. -/
private lemma eventually_fail_prob_2split_lt_one {c_d c_γ : ℝ} (hcd : 0 < c_d) (hcγ : 0 < c_γ) :
    ∀ᶠ m : ℕ in atTop,
      ∀ N : ℕ, nMin m ≤ (N : ℝ) → (N : ℝ) ≤ (m : ℝ) →
        fail_prob_2split N (c_d / (log2 ((m : ℝ) + 2)) ^ 8) (c_γ / (log2 ((m : ℝ) + 2)) ^ 2) < 1 := by
  have hcore := eventually_cdi_core_small (p := 1 / 2) (c_d := c_d) (c_N := 1 / 14) (C_fac := 2)
    (by norm_num) hcd (by norm_num) (by norm_num)
  have hpart2 := eventually_pow_mul_exp_sub_lt (C := 0) (c := 1 / (14 * 96)) (ε := 1 / 8)
    (by norm_num) (by norm_num) 0 0 2 (by norm_num : (0 : ℝ) < 1)
  have hpart3 := eventually_pow_mul_exp_sub_lt (C := 0) (c := c_γ / (14 * 64)) (ε := 1 / 8)
    (by positivity) (by norm_num) 1 0 4 (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hcore, hpart2, hpart3] with m hcm hp2m hp3m N hN_lo hN_hi
  unfold fail_prob_2split
  dsimp only
  dsimp only at hcm
  set L : ℝ := log2 ((m : ℝ) + 2)
  set d : ℝ := c_d / L ^ 8
  set γ : ℝ := c_γ / L ^ 2
  set p : ℝ := 1 / 2
  set ε : ℝ := p ^ 2 * d ^ 2 / 100
  set k_max : ℕ := Nat.ceil (1 / ε ^ 2)
  set D : ℕ := 2 * k_max + 1
  set τ : ℝ := ε ^ 2 * d ^ 2 / 400
  set M : ℕ := Nat.ceil (12 * (D : ℝ) / τ)
  have hL1 : 1 ≤ L := log2_m_add_two_ge_one m
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hd_pos : 0 < d := by positivity
  have hγ_pos : 0 < γ := by positivity
  have hNmin_eq : (1 / 14 : ℝ) * (m : ℝ) / L ^ 2 = nMin m := by
    unfold nMin; ring
  have htermA :
      2 * ((N : ℝ) * Real.exp (-p * d * ((N : ℝ) - 1) / 32) +
           2 * Real.exp (-p * (N : ℝ) / 48) +
           ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
             Real.exp (-p ^ 2 * τ ^ 2 * (N : ℝ) / (2 * (D : ℝ)))) < 1 / 8 := by
    have h1 : (N : ℝ) * Real.exp (-p * d * ((N : ℝ) - 1) / 32) ≤
        (m : ℝ) * Real.exp (-p * d * (nMin m - 1) / 32) := by
      have hexp : -p * d * ((N : ℝ) - 1) / 32 ≤ -p * d * (nMin m - 1) / 32 := by
        have hpd : 0 ≤ p * d := by positivity
        nlinarith
      gcongr
    have h2 : 2 * Real.exp (-p * (N : ℝ) / 48) ≤ 2 * Real.exp (-p * nMin m / 48) := by
      have hexp : -p * (N : ℝ) / 48 ≤ -p * nMin m / 48 := by nlinarith
      gcongr
    have h3 : ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
          Real.exp (-p ^ 2 * τ ^ 2 * (N : ℝ) / (2 * (D : ℝ))) ≤
        ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
          Real.exp (-p ^ 2 * τ ^ 2 * nMin m / (2 * (D : ℝ))) := by
      have hc : 0 ≤ p ^ 2 * τ ^ 2 / (2 * (D : ℝ)) := by positivity
      have hexp : -p ^ 2 * τ ^ 2 * (N : ℝ) / (2 * (D : ℝ)) ≤
          -p ^ 2 * τ ^ 2 * nMin m / (2 * (D : ℝ)) := by
        have hmul : (p ^ 2 * τ ^ 2 / (2 * (D : ℝ))) * nMin m ≤
            (p ^ 2 * τ ^ 2 / (2 * (D : ℝ))) * (N : ℝ) := by gcongr
        have hl : -p ^ 2 * τ ^ 2 * (N : ℝ) / (2 * (D : ℝ)) =
            -((p ^ 2 * τ ^ 2 / (2 * (D : ℝ))) * (N : ℝ)) := by ring
        have hr : -p ^ 2 * τ ^ 2 * nMin m / (2 * (D : ℝ)) =
            -((p ^ 2 * τ ^ 2 / (2 * (D : ℝ))) * nMin m) := by ring
        linarith
      gcongr
    have hsum_le :
        (N : ℝ) * Real.exp (-p * d * ((N : ℝ) - 1) / 32) +
          2 * Real.exp (-p * (N : ℝ) / 48) +
          ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
            Real.exp (-p ^ 2 * τ ^ 2 * (N : ℝ) / (2 * (D : ℝ))) ≤
        (m : ℝ) * Real.exp (-p * d * (nMin m - 1) / 32) +
          2 * Real.exp (-p * nMin m / 48) +
          ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
            Real.exp (-p ^ 2 * τ ^ 2 * nMin m / (2 * (D : ℝ))) := by
      linarith
    have hsum_nn : 0 ≤
        (m : ℝ) * Real.exp (-p * d * (nMin m - 1) / 32) +
          2 * Real.exp (-p * nMin m / 48) +
          ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
            Real.exp (-p ^ 2 * τ ^ 2 * nMin m / (2 * (D : ℝ))) := by
      positivity
    have hL2ge1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
    have hcm' : 2 * L ^ 2 *
        ((m : ℝ) * Real.exp (-p * d * (nMin m - 1) / 32) +
         2 * Real.exp (-p * nMin m / 48) +
         ((M + 1 : ℝ) ^ D + (D : ℝ)) * 2 *
           Real.exp (-p ^ 2 * τ ^ 2 * nMin m / (2 * (D : ℝ)))) < 1 / 8 := by
      simpa only [L, d, p, ε, k_max, D, τ, M, hNmin_eq] using hcm
    nlinarith
  have htermB : 2 * Real.exp (-(N : ℝ) / 96) < 1 / 4 := by
    have hexp : -(N : ℝ) / 96 ≤ 0 * L ^ 0 - (1 / (14 * 96)) * (m : ℝ) ^ (1 : ℝ) / L ^ 2 := by
      rw [Real.rpow_one]
      have : nMin m / 96 = (1 / (14 * 96)) * (m : ℝ) / L ^ 2 := by unfold nMin; ring
      linarith
    have h1 : Real.exp (-(N : ℝ) / 96) < 1 / 8 := by
      calc Real.exp (-(N : ℝ) / 96)
          ≤ Real.exp (0 * L ^ 0 - (1 / (14 * 96)) * (m : ℝ) ^ (1 : ℝ) / L ^ 2) :=
            Real.exp_le_exp.mpr hexp
        _ = (m : ℝ) ^ 0 * Real.exp (0 * L ^ 0 - (1 / (14 * 96)) * (m : ℝ) ^ (1 : ℝ) / L ^ 2) := by
            simp
        _ < 1 / 8 := hp2m
    linarith
  have htermC : 2 * (N : ℝ) * Real.exp (-γ * (N : ℝ) / 64) < 1 / 4 := by
    have hexp : -γ * (N : ℝ) / 64 ≤
        0 * L ^ 0 - (c_γ / (14 * 64)) * (m : ℝ) ^ (1 : ℝ) / L ^ 4 := by
      rw [Real.rpow_one]
      have h1 : γ * nMin m / 64 ≤ γ * (N : ℝ) / 64 := by nlinarith
      have h2 : γ * nMin m / 64 = (c_γ / (14 * 64)) * (m : ℝ) / L ^ 4 := by
        simp only [γ, nMin]
        ring
      linarith
    have h1 : (N : ℝ) * Real.exp (-γ * (N : ℝ) / 64) < 1 / 8 := by
      calc (N : ℝ) * Real.exp (-γ * (N : ℝ) / 64)
          ≤ (m : ℝ) ^ 1 *
              Real.exp (0 * L ^ 0 - (c_γ / (14 * 64)) * (m : ℝ) ^ (1 : ℝ) / L ^ 4) := by
            have hm1 : (N : ℝ) ≤ (m : ℝ) ^ 1 := by simpa using hN_hi
            gcongr
        _ < 1 / 8 := hp3m
    linarith
  linarith

/-- Generic asymptotic bound covering `hcl_chunk_3` and `hcl_chunk_4`. -/
private lemma eventually_hcl_chunk_lt_one {α_d α_γ : ℝ} (hαd : 0 < α_d) (hαγ : 0 < α_γ) :
    ∀ᶠ m : ℕ in atTop,
      (kMax m : ℝ) *
        ((Nat.ceil (2 / ((α_d * dZero m) * (α_γ * γZero m) ^ 2 / 320)) : ℕ) : ℝ) *
        Real.exp (-((α_d * dZero m) * (α_γ * γZero m) ^ 2 / 320) ^ 2 * nMin m / 4) < 1 := by
  set c_δ : ℝ := (α_d / 80) * (α_γ / 2) ^ 2 / 320
  have hcδ : 0 < c_δ := by positivity
  set C_pre : ℝ := 2 * (2 / c_δ + 1)
  have hCpre : 0 < C_pre := by positivity
  have hL14 := eventually_const_mul_log2_pow_lt_nat 1 14
  have hexp := eventually_pow_mul_exp_sub_lt (C := 0) (c := c_δ ^ 2 / 56)
    (ε := 1 / C_pre) (by positivity) (by positivity) 1 0 26 (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hL14, hexp] with m hL14m hexpm
  set L : ℝ := log2 ((m : ℝ) + 2)
  set δ : ℝ := (α_d * dZero m) * (α_γ * γZero m) ^ 2 / 320
  have hL1 : 1 ≤ L := log2_m_add_two_ge_one m
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hδ_eq : δ = c_δ / L ^ 12 := by
    simp only [δ, dZero_eq, γZero_eq, c_δ]
    ring
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  have hceil : ((Nat.ceil (2 / δ) : ℕ) : ℝ) ≤ (2 / c_δ + 1) * L ^ 12 := by
    have h1 : ((Nat.ceil (2 / δ) : ℕ) : ℝ) < 2 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 / δ = (2 / c_δ) * L ^ 12 := by rw [hδ_eq]; field_simp
    have hL12 : (1 : ℝ) ≤ L ^ 12 := one_le_pow₀ hL1
    nlinarith
  have hpre : (kMax m : ℝ) * ((Nat.ceil (2 / δ) : ℕ) : ℝ) ≤ C_pre * (m : ℝ) ^ 1 := by
    have hk : (kMax m : ℝ) ≤ 2 * L ^ 2 := kMax_cast_le m
    have hprod : (kMax m : ℝ) * ((Nat.ceil (2 / δ) : ℕ) : ℝ) ≤
        (2 * L ^ 2) * ((2 / c_δ + 1) * L ^ 12) := by
      gcongr
    have hL14' : L ^ 14 ≤ (m : ℝ) ^ 1 := by simpa using le_of_lt hL14m
    calc (kMax m : ℝ) * ((Nat.ceil (2 / δ) : ℕ) : ℝ)
        ≤ (2 * L ^ 2) * ((2 / c_δ + 1) * L ^ 12) := hprod
      _ = C_pre * L ^ 14 := by simp only [C_pre]; ring
      _ ≤ C_pre * (m : ℝ) ^ 1 := by gcongr
  have hexp_eq : -δ ^ 2 * nMin m / 4 =
      0 * L ^ 0 - (c_δ ^ 2 / 56) * (m : ℝ) ^ (1 : ℝ) / L ^ 26 := by
    rw [Real.rpow_one]
    simp only [hδ_eq, nMin]
    ring
  have hlt : C_pre * ((m : ℝ) ^ 1 *
      Real.exp (0 * L ^ 0 - (c_δ ^ 2 / 56) * (m : ℝ) ^ (1 : ℝ) / L ^ 26)) < 1 := by
    have h := mul_lt_mul_of_pos_left hexpm hCpre
    have hval : C_pre * (1 / C_pre) = 1 := by field_simp
    linarith
  calc (kMax m : ℝ) * ((Nat.ceil (2 / δ) : ℕ) : ℝ) * Real.exp (-δ ^ 2 * nMin m / 4)
      ≤ C_pre * (m : ℝ) ^ 1 *
          Real.exp (0 * L ^ 0 - (c_δ ^ 2 / 56) * (m : ℝ) ^ (1 : ℝ) / L ^ 26) := by
        rw [hexp_eq]
        gcongr
    _ = C_pre * ((m : ℝ) ^ 1 *
          Real.exp (0 * L ^ 0 - (c_δ ^ 2 / 56) * (m : ℝ) ^ (1 : ℝ) / L ^ 26)) := by ring
    _ < 1 := hlt

end GenericProbBounds

section ClusterParamsAsymptotics

private lemma eventually_cluster_basic :
    ∀ᶠ m : ℕ in atTop,
      150 ≤ m ∧
      (10 : ℝ) ≤ nMin m ∧
      25 / dBlock m ≤ nMin m ∧
      (m : ℝ) ^ ((9 : ℝ) / 10) ≤ γBlock m * nMin m ∧
      6 * clusterQ m ≤ (m : ℝ) ^ (-(1 : ℝ) / 25) := by
  have h1 := eventually_const_mul_log2_pow_lt_nat 140 2
  have h2 := eventually_const_mul_log2_pow_lt_nat 56000 10
  have h3 := eventually_rpow_log2_pow_lt (C := 1) (c := 1 / 56) (by norm_num)
    (p := 9 / 10) (q := 1) (by norm_num) 0 4
  have h4 := eventually_const_mul_log2_pow_lt_rpow 6 0 (by norm_num : (0 : ℝ) < 1 / 100)
  filter_upwards [eventually_ge_atTop (150 : ℕ), h1, h2, h3, h4] with m hm h1m h2m h3m h4m
  set L : ℝ := log2 ((m : ℝ) + 2)
  have hLpos : 0 < L := log2_m_add_two_pos m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · unfold nMin
    rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [dBlock_eq]
    unfold nMin
    have hdiv : 25 / (1 / (160 * L ^ 8)) = 4000 * L ^ 8 := by field_simp; ring
    rw [hdiv, le_div_iff₀ (by positivity)]
    have : 4000 * L ^ 8 * (14 * L ^ 2) = 56000 * L ^ 10 := by ring
    linarith
  · rw [γBlock_eq]
    unfold nMin
    have hrhs : 1 / (4 * L ^ 2) * ((m : ℝ) / (14 * L ^ 2)) =
        (1 / 56 : ℝ) * (m : ℝ) ^ (1 : ℝ) / L ^ 4 := by
      rw [Real.rpow_one]; ring
    rw [hrhs]
    have h3m' : (m : ℝ) ^ ((9 : ℝ) / 10) < (1 / 56 : ℝ) * (m : ℝ) ^ (1 : ℝ) / L ^ 4 := by
      simpa using h3m
    exact le_of_lt h3m'
  · unfold clusterQ
    have h4m' : (6 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / 100) := by simpa using h4m
    have hmul := mul_lt_mul_of_pos_right h4m' (Real.rpow_pos_of_pos hm_pos (-(1 : ℝ) / 20))
    have hpow : (m : ℝ) ^ ((1 : ℝ) / 100) * (m : ℝ) ^ (-(1 : ℝ) / 20) =
        (m : ℝ) ^ (-(1 : ℝ) / 25) := by
      rw [← Real.rpow_add hm_pos]
      congr 1; norm_num
    linarith

private lemma eventually_cluster_rc1 :
    ∀ᶠ m : ℕ in atTop,
      3 * (kMax m : ℝ) * (2 * Real.exp (-nMin m / 72)) < 1 / 4 ∧
      3 * (kMax m : ℝ) * cdiFailBoundThird m (dBlock m) (nMin m) < 1 / 4 ∧
      3 * (m : ℝ) * Real.exp (-(m : ℝ) ^ ((9 : ℝ) / 10) / 24) < 1 / 4 ∧
      6 * (2 : ℝ) ^ (kMax m) * Real.exp (-(m : ℝ) ^ ((23 : ℝ) / 25) / 2592) < 1 / 4 := by
  have hL2 := eventually_const_mul_log2_pow_lt_nat 1 2
  have hsize := eventually_pow_mul_exp_sub_lt (C := 0) (c := 1 / 1008) (ε := 1 / 48)
    (by norm_num) (by norm_num) 1 0 2 (by norm_num : (0 : ℝ) < 1)
  have hcdi := eventually_cdi_core_small (p := 1 / 3) (c_d := 1 / 160) (c_N := 1 / 14) (C_fac := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnbr := eventually_pow_mul_exp_sub_lt (C := 0) (c := 1 / 24) (ε := 1 / 12)
    (by norm_num) (by norm_num) 1 0 0 (by norm_num : (0 : ℝ) < 9 / 10)
  have hmcd := eventually_exp_sub_lt (C := 2) (c := 1 / 2592) (ε := 1 / 24)
    (by norm_num) (by norm_num) 2 0 (by norm_num : (0 : ℝ) < 23 / 25)
  filter_upwards [hL2, hsize, hcdi, hnbr, hmcd] with m hL2m hsizem hcdim hnbrm hmcdm
  set L : ℝ := log2 ((m : ℝ) + 2)
  have hk : (kMax m : ℝ) ≤ 2 * L ^ 2 := kMax_cast_le m
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hexp : -nMin m / 72 = 0 * L ^ 0 - (1 / 1008 : ℝ) * (m : ℝ) ^ (1 : ℝ) / L ^ 2 := by
      rw [Real.rpow_one]; unfold nMin; ring
    have hL2' : L ^ 2 ≤ (m : ℝ) ^ 1 := by simpa using le_of_lt hL2m
    calc 3 * (kMax m : ℝ) * (2 * Real.exp (-nMin m / 72))
        ≤ 3 * (2 * L ^ 2) * (2 * Real.exp (-nMin m / 72)) := by gcongr
      _ = 12 * (L ^ 2 * Real.exp (0 * L ^ 0 - (1 / 1008 : ℝ) * (m : ℝ) ^ (1 : ℝ) / L ^ 2)) := by
          rw [hexp]; ring
      _ ≤ 12 * ((m : ℝ) ^ 1 *
            Real.exp (0 * L ^ 0 - (1 / 1008 : ℝ) * (m : ℝ) ^ (1 : ℝ) / L ^ 2)) := by gcongr
      _ < 12 * (1 / 48) := by linarith
      _ = 1 / 4 := by norm_num
  · dsimp only at hcdim
    have hdb : (1 / 160 : ℝ) / L ^ 8 = dBlock m := by rw [dBlock_eq]; ring
    have hnm : (1 / 14 : ℝ) * (m : ℝ) / L ^ 2 = nMin m := by unfold nMin; ring
    have hcdi' : 6 * L ^ 2 * cdiFailBoundThird m (dBlock m) (nMin m) < 1 / 8 := by
      unfold cdiFailBoundThird
      simpa only [L, hdb, hnm] using hcdim
    have hnn : 0 ≤ cdiFailBoundThird m (dBlock m) (nMin m) :=
      cdiFailBoundThird_nonneg m (dBlock m) (nMin m)
    have hle : 3 * (kMax m : ℝ) * cdiFailBoundThird m (dBlock m) (nMin m) ≤
        6 * L ^ 2 * cdiFailBoundThird m (dBlock m) (nMin m) := by nlinarith
    linarith
  · have hnbrm' : (m : ℝ) * Real.exp (-(m : ℝ) ^ ((9 : ℝ) / 10) / 24) < 1 / 12 := by
      convert hnbrm using 1
      simp only [pow_one, pow_zero, zero_mul, div_one, zero_sub]
      ring_nf
    linarith
  · have h2le : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hpow : (2 : ℝ) ^ (kMax m) ≤ Real.exp (2 * L ^ 2) := by
      calc (2 : ℝ) ^ (kMax m)
          ≤ (Real.exp 1) ^ (kMax m) := pow_le_pow_left₀ (by norm_num) h2le (kMax m)
        _ = Real.exp ((kMax m : ℝ) * 1) := (Real.exp_nat_mul 1 (kMax m)).symm
        _ = Real.exp (kMax m : ℝ) := by rw [mul_one]
        _ ≤ Real.exp (2 * L ^ 2) := Real.exp_le_exp.mpr hk
    have hmcdm' : Real.exp (2 * L ^ 2 - (m : ℝ) ^ ((23 : ℝ) / 25) / 2592) < 1 / 24 := by
      convert hmcdm using 1
      congr 1
      rw [Real.rpow_two, Real.rpow_zero, div_one]
      ring
    calc 6 * (2 : ℝ) ^ (kMax m) * Real.exp (-(m : ℝ) ^ ((23 : ℝ) / 25) / 2592)
        ≤ 6 * Real.exp (2 * L ^ 2) * Real.exp (-(m : ℝ) ^ ((23 : ℝ) / 25) / 2592) := by gcongr
      _ = 6 * Real.exp (2 * L ^ 2 + -(m : ℝ) ^ ((23 : ℝ) / 25) / 2592) := by
          rw [mul_assoc, ← Real.exp_add]
      _ = 6 * Real.exp (2 * L ^ 2 - (m : ℝ) ^ ((23 : ℝ) / 25) / 2592) := by
          congr 2; ring
      _ < 6 * (1 / 24) := by linarith
      _ = 1 / 4 := by norm_num

private lemma eventually_cluster_stepA :
    ∀ᶠ m : ℕ in atTop,
      clusterDeltaStar m ≤ (dBlock m / 32) * nMin m / (m : ℝ) ∧
      clusterDeltaStar m * (m : ℝ) ^ 2 ≤ (1 / 144 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) ∧
      clusterDeltaStar m * (m : ℝ) ^ 2 ≤
        (dBlock m / 32) * nMin m * ((1 / 144 : ℝ) * (m : ℝ) ^ ((24 : ℝ) / 25)) := by
  have h1 := eventually_const_mul_log2_pow_lt_rpow 71680 10 (by norm_num : (0 : ℝ) < 1 / 20)
  have h2 := eventually_const_mul_log2_pow_lt_rpow 144 0 (by norm_num : (0 : ℝ) < 1 / 100)
  have h3 := eventually_rpow_log2_pow_lt (C := 1) (c := 1 / (71680 * 144)) (by norm_num)
    (p := 39 / 20) (q := 49 / 25) (by norm_num) 0 10
  filter_upwards [h1, h2, h3, eventually_ge_atTop (1 : ℕ)] with m h1m h2m h3m hm1
  set L : ℝ := log2 ((m : ℝ) + 2)
  have hLpos : 0 < L := log2_m_add_two_pos m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul_pow : clusterDeltaStar m * (m : ℝ) ^ 2 = (m : ℝ) ^ ((39 : ℝ) / 20) := by
    unfold clusterDeltaStar
    rw [← Real.rpow_two (m : ℝ), ← Real.rpow_add hm_pos]
    congr 1; norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold clusterDeltaStar
    rw [dBlock_eq]
    unfold nMin
    have hrhs : (1 / (160 * L ^ 8) / 32) * ((m : ℝ) / (14 * L ^ 2)) / (m : ℝ) =
        1 / (71680 * L ^ 10) := by
      have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      field_simp
      ring
    rw [hrhs, le_div_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left h1m (Real.rpow_pos_of_pos hm_pos (-(1 : ℝ) / 20))
    have hpow : (m : ℝ) ^ (-(1 : ℝ) / 20) * (m : ℝ) ^ ((1 : ℝ) / 20) = 1 := by
      rw [← Real.rpow_add hm_pos]; norm_num
    linarith
  · rw [hmul_pow]
    have h2m' : (144 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / 100) := by simpa using h2m
    have hmul := mul_lt_mul_of_pos_left h2m' (Real.rpow_pos_of_pos hm_pos ((39 : ℝ) / 20))
    have hpow : (m : ℝ) ^ ((39 : ℝ) / 20) * (m : ℝ) ^ ((1 : ℝ) / 100) =
        (m : ℝ) ^ ((49 : ℝ) / 25) := by
      rw [← Real.rpow_add hm_pos]
      congr 1; norm_num
    linarith
  · rw [hmul_pow, dBlock_eq]
    unfold nMin
    have hrhs : (1 / (160 * L ^ 8) / 32) * ((m : ℝ) / (14 * L ^ 2)) *
        ((1 / 144 : ℝ) * (m : ℝ) ^ ((24 : ℝ) / 25)) =
        (1 / (71680 * 144) : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) / L ^ 10 := by
      have hpow : (m : ℝ) * (m : ℝ) ^ ((24 : ℝ) / 25) = (m : ℝ) ^ ((49 : ℝ) / 25) :=
        mul_rpow_self hm_pos (by norm_num)
      calc (1 / (160 * L ^ 8) / 32) * ((m : ℝ) / (14 * L ^ 2)) *
              ((1 / 144 : ℝ) * (m : ℝ) ^ ((24 : ℝ) / 25))
          = (1 / (71680 * 144) : ℝ) * ((m : ℝ) * (m : ℝ) ^ ((24 : ℝ) / 25)) / L ^ 10 := by ring
        _ = (1 / (71680 * 144) : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) / L ^ 10 := by rw [hpow]
    rw [hrhs]
    have h3m' : (m : ℝ) ^ ((39 : ℝ) / 20) <
        (1 / (71680 * 144) : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) / L ^ 10 := by
      simpa using h3m
    exact le_of_lt h3m'

private lemma eventually_cluster_rc2 :
    ∀ᶠ m : ℕ in atTop,
      (nMin m) ^ (-(1 : ℝ) / 2) + (m : ℝ) * Real.exp (-Real.sqrt (nMin m)) < 1 / 4 ∧
      6 * (m : ℝ) * Real.exp (-4 * (m : ℝ) ^ ((19 : ℝ) / 20)) < 1 / 4 ∧
      18 * (m : ℝ) * Real.exp (-(m : ℝ) ^ ((17 : ℝ) / 20) / 48) < 1 / 4 ∧
      3 * Real.log (m : ℝ) ≤ (m : ℝ) ^ (-(3 : ℝ) / 20) * nMin m / 80 := by
  have hN64 := eventually_const_mul_log2_pow_lt_nat 896 2
  have hsp := eventually_pow_mul_exp_sub_lt (C := 0) (c := 1 / 4) (ε := 1 / 8)
    (by norm_num) (by norm_num) 1 0 1 (by norm_num : (0 : ℝ) < 1 / 2)
  have hdeg := eventually_pow_mul_exp_sub_lt (C := 0) (c := 4) (ε := 1 / 24)
    (by norm_num) (by norm_num) 1 0 0 (by norm_num : (0 : ℝ) < 19 / 20)
  have hnbr := eventually_pow_mul_exp_sub_lt (C := 0) (c := 1 / 48) (ε := 1 / 72)
    (by norm_num) (by norm_num) 1 0 0 (by norm_num : (0 : ℝ) < 17 / 20)
  have hvcut := eventually_const_mul_log2_pow_lt_rpow 3360 3 (by norm_num : (0 : ℝ) < 17 / 20)
  filter_upwards [hN64, hsp, hdeg, hnbr, hvcut, eventually_ge_atTop (1 : ℕ)] with
    m hN64m hspm hdegm hnbrm hvcutm hm1
  set L : ℝ := log2 ((m : ℝ) + 2)
  have hLpos : 0 < L := log2_m_add_two_pos m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_gt64 : (64 : ℝ) < nMin m := by
    unfold nMin
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hN_pos : 0 < nMin m := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpart1 : (nMin m) ^ (-(1 : ℝ) / 2) < 1 / 8 := by
      set s : ℝ := (nMin m) ^ ((1 : ℝ) / 2)
      have hs_pos : 0 < s := Real.rpow_pos_of_pos hN_pos _
      have hs_sq : s * s = nMin m := by
        simp only [s]
        rw [← Real.rpow_add hN_pos]
        norm_num
      have hs_gt8 : 8 < s := by nlinarith
      have hinv : (nMin m) ^ (-(1 : ℝ) / 2) * s = 1 := by
        simp only [s]
        rw [← Real.rpow_add hN_pos]
        norm_num
      have h8 : (nMin m) ^ (-(1 : ℝ) / 2) * 8 < (nMin m) ^ (-(1 : ℝ) / 2) * s := by
        have hpos : 0 < (nMin m) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hN_pos _
        nlinarith
      linarith
    have hpart2 : (m : ℝ) * Real.exp (-Real.sqrt (nMin m)) < 1 / 8 := by
      have hsqrt : (1 / 4 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) / L ≤ Real.sqrt (nMin m) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hmsq : ((m : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (m : ℝ) := by
          rw [sq, ← Real.rpow_add hm_pos]; norm_num
        have hsq : ((1 / 4 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) / L) ^ 2 = (1 / 16 : ℝ) * (m : ℝ) / L ^ 2 := by
          rw [div_pow, mul_pow, hmsq]; ring
        rw [hsq]
        unfold nMin
        have hden : 0 < L ^ 2 := by positivity
        have h16 : (1 / 16 : ℝ) * (m : ℝ) ≤ (1 / 14 : ℝ) * (m : ℝ) := by linarith
        calc (1 / 16 : ℝ) * (m : ℝ) / L ^ 2
            ≤ (1 / 14 : ℝ) * (m : ℝ) / L ^ 2 := div_le_div_of_nonneg_right h16 (le_of_lt hden)
          _ = (m : ℝ) / (14 * L ^ 2) := by ring
      have hexp : -Real.sqrt (nMin m) ≤
          0 * L ^ 0 - (1 / 4 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) / L ^ 1 := by
        simp only [pow_zero, zero_mul, pow_one, zero_sub]
        linarith
      calc (m : ℝ) * Real.exp (-Real.sqrt (nMin m))
          ≤ (m : ℝ) ^ 1 *
              Real.exp (0 * L ^ 0 - (1 / 4 : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) / L ^ 1) := by
            rw [pow_one]
            gcongr
        _ < 1 / 8 := hspm
    linarith
  · have hdegm' : (m : ℝ) * Real.exp (-4 * (m : ℝ) ^ ((19 : ℝ) / 20)) < 1 / 24 := by
      convert hdegm using 1
      simp only [pow_one, pow_zero, zero_mul, div_one, zero_sub]
      ring_nf
    linarith
  · have hnbrm' : (m : ℝ) * Real.exp (-(m : ℝ) ^ ((17 : ℝ) / 20) / 48) < 1 / 72 := by
      convert hnbrm using 1
      simp only [pow_one, pow_zero, zero_mul, div_one, zero_sub]
      ring_nf
    linarith
  · have hlog : Real.log (m : ℝ) ≤ L := real_log_le_log2_add_two hm1
    have hrhs : (m : ℝ) ^ (-(3 : ℝ) / 20) * nMin m / 80 =
        (m : ℝ) ^ ((17 : ℝ) / 20) / (1120 * L ^ 2) := by
      unfold nMin
      have hpow : (m : ℝ) ^ (-(3 : ℝ) / 20) * (m : ℝ) = (m : ℝ) ^ ((17 : ℝ) / 20) :=
        rpow_mul_self hm_pos (by norm_num)
      calc (m : ℝ) ^ (-(3 : ℝ) / 20) * ((m : ℝ) / (14 * L ^ 2)) / 80
          = ((m : ℝ) ^ (-(3 : ℝ) / 20) * (m : ℝ)) / (1120 * L ^ 2) := by ring
        _ = (m : ℝ) ^ ((17 : ℝ) / 20) / (1120 * L ^ 2) := by rw [hpow]
    rw [hrhs, le_div_iff₀ (by positivity)]
    have hmul : 3 * Real.log (m : ℝ) * (1120 * L ^ 2) ≤ 3 * L * (1120 * L ^ 2) := by
      gcongr
    have h3360 : 3 * L * (1120 * L ^ 2) = 3360 * L ^ 3 := by ring
    linarith

private lemma eventually_cluster_absorb :
    ∀ᶠ m : ℕ in atTop,
      0 < clusterSMin m ∧
      ((2 * clusterSMin m + Nat.sqrt (2 * m) : ℕ) : ℝ) ≤
        (1 / 12 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20) ∧
      ((m * (4 * clusterLStep m (nMin m) + 2) : ℕ) : ℝ) ≤
        clusterDTilde m * (nMin m / 4) * (clusterSMin m : ℝ) / 4 ∧
      clusterDTilde m * (nMin m / 4) / (4 * clusterDeltaR m) ≤ 1 := by
  have hs64 := eventually_const_mul_log2_pow_lt_rpow 64 0 (by norm_num : (0 : ℝ) < 17 / 20)
  have hnbr := eventually_const_mul_log2_pow_lt_rpow 96 0 (by norm_num : (0 : ℝ) < 7 / 20)
  have hdel := eventually_rpow_log2_pow_lt (C := 21514) (c := 1 / 28672) (by norm_num)
    (p := 11 / 10) (q := 17 / 10) (by norm_num) 3 2
  filter_upwards [hs64, hnbr, hdel, eventually_ge_atTop (1 : ℕ)] with m hs64m hnbrm hdelm hm1
  set L : ℝ := log2 ((m : ℝ) + 2)
  have hL1 : 1 ≤ L := log2_m_add_two_ge_one m
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hs64' : (64 : ℝ) < (m : ℝ) ^ ((17 : ℝ) / 20) := by simpa using hs64m
  have hs_le : (clusterSMin m : ℝ) ≤ (1 / 32 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20) := by
    unfold clusterSMin
    exact Nat.floor_le (by positivity)
  have hs_ge : (1 / 64 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20) ≤ (clusterSMin m : ℝ) := by
    unfold clusterSMin
    have hlt := Nat.lt_floor_add_one ((1 / 32 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20))
    linarith
  have hbeta_eq : clusterDTilde m * (nMin m / 4) / (4 * clusterDeltaR m) =
      (1 / 2688 : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 10) / L ^ 2 := by
    unfold clusterDTilde nMin clusterDeltaR
    have hpow : (m : ℝ) ^ (-(3 : ℝ) / 20) * (m : ℝ) / (m : ℝ) ^ ((19 : ℝ) / 20) =
        (m : ℝ) ^ (-(1 : ℝ) / 10) := by
      have hnum : (m : ℝ) ^ (-(3 : ℝ) / 20) * (m : ℝ) = (m : ℝ) ^ ((17 : ℝ) / 20) :=
        rpow_mul_self hm_pos (by norm_num)
      rw [hnum, ← Real.rpow_sub hm_pos]
      congr 1; norm_num
    have h1 : (1 / 2 : ℝ) * (m : ℝ) ^ (-(3 : ℝ) / 20) * ((m : ℝ) / (14 * L ^ 2) / 4) /
        (4 * (6 * (m : ℝ) ^ ((19 : ℝ) / 20))) =
        (1 / 2688 : ℝ) * ((m : ℝ) ^ (-(3 : ℝ) / 20) * (m : ℝ) / (m : ℝ) ^ ((19 : ℝ) / 20)) /
          L ^ 2 := by
      ring
    rw [h1, hpow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold clusterSMin
    exact Nat.floor_pos.mpr (by linarith)
  · have hsqrt_le : (Nat.sqrt (2 * m) : ℝ) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 2) := by
      have hnat : Nat.sqrt (2 * m) * Nat.sqrt (2 * m) ≤ 2 * m := Nat.sqrt_le (2 * m)
      have hcast : (Nat.sqrt (2 * m) : ℝ) * (Nat.sqrt (2 * m) : ℝ) ≤ 2 * (m : ℝ) := by
        exact_mod_cast hnat
      have hrhs_sq : (2 * (m : ℝ) ^ ((1 : ℝ) / 2)) * (2 * (m : ℝ) ^ ((1 : ℝ) / 2)) = 4 * (m : ℝ) := by
        have h : (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) = (m : ℝ) := by
          rw [← Real.rpow_add hm_pos]; norm_num
        nlinarith
      have hpos : 0 < 2 * (m : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      have hnn : 0 ≤ (Nat.sqrt (2 * m) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hnbrm' : (96 : ℝ) < (m : ℝ) ^ ((7 : ℝ) / 20) := by simpa using hnbrm
    have hmul := mul_lt_mul_of_pos_left hnbrm' (Real.rpow_pos_of_pos hm_pos ((1 : ℝ) / 2))
    have hpow : (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((7 : ℝ) / 20) =
        (m : ℝ) ^ ((17 : ℝ) / 20) := by
      rw [← Real.rpow_add hm_pos]
      congr 1; norm_num
    push_cast
    linarith
  · set β : ℝ := clusterDTilde m * (nMin m / 4) / (4 * clusterDeltaR m)
    have hβ_pos : 0 < β := by rw [hbeta_eq]; positivity
    have hlog : Real.log (m : ℝ) ≤ L := real_log_le_log2_add_two hm1
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
    have hdiv_le : 2 * Real.log (m : ℝ) / β ≤ 5376 * (m : ℝ) ^ ((1 : ℝ) / 10) * L ^ 3 := by
      have h1 : 2 * Real.log (m : ℝ) / β ≤ 2 * L / β := by gcongr
      have h2 : 2 * L / β = 5376 * (m : ℝ) ^ ((1 : ℝ) / 10) * L ^ 3 := by
        rw [hbeta_eq]
        have hinv : ((m : ℝ) ^ (-(1 : ℝ) / 10))⁻¹ = (m : ℝ) ^ ((1 : ℝ) / 10) := by
          rw [← Real.rpow_neg (le_of_lt hm_pos)]
          congr 1; norm_num
        have hmne : (m : ℝ) ^ (-(1 : ℝ) / 10) ≠ 0 :=
          ne_of_gt (Real.rpow_pos_of_pos hm_pos _)
        have hLne : L ^ 2 ≠ 0 := by positivity
        calc 2 * L / ((1 / 2688 : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 10) / L ^ 2)
            = 5376 * ((m : ℝ) ^ (-(1 : ℝ) / 10))⁻¹ * L ^ 3 := by
              field_simp
              ring
          _ = 5376 * (m : ℝ) ^ ((1 : ℝ) / 10) * L ^ 3 := by rw [hinv]
      linarith
    have hLstep_le : (clusterLStep m (nMin m) : ℝ) ≤
        5376 * (m : ℝ) ^ ((1 : ℝ) / 10) * L ^ 3 + 2 := by
      unfold clusterLStep
      push_cast
      have hceil : ((Nat.ceil (2 * Real.log (m : ℝ) / β) : ℕ) : ℝ) <
          2 * Real.log (m : ℝ) / β + 1 := Nat.ceil_lt_add_one (by positivity)
      change ((Nat.ceil (2 * Real.log (m : ℝ) / β) : ℕ) : ℝ) + 1 ≤ _
      linarith
    have hge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 10) * L ^ 3 := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 10) := Real.one_le_rpow hm_ge1 (by norm_num)
      have h2 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL1
      nlinarith
    have hlhs_le : ((m * (4 * clusterLStep m (nMin m) + 2) : ℕ) : ℝ) ≤
        21514 * (m : ℝ) ^ ((11 : ℝ) / 10) * L ^ 3 := by
      push_cast
      have hinner : 4 * (clusterLStep m (nMin m) : ℝ) + 2 ≤
          21514 * (m : ℝ) ^ ((1 : ℝ) / 10) * L ^ 3 := by
        linarith
      have hpow : (m : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 10) = (m : ℝ) ^ ((11 : ℝ) / 10) :=
        mul_rpow_self hm_pos (by norm_num)
      calc (m : ℝ) * (4 * (clusterLStep m (nMin m) : ℝ) + 2)
          ≤ (m : ℝ) * (21514 * (m : ℝ) ^ ((1 : ℝ) / 10) * L ^ 3) := by gcongr
        _ = 21514 * ((m : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 10)) * L ^ 3 := by ring
        _ = 21514 * (m : ℝ) ^ ((11 : ℝ) / 10) * L ^ 3 := by rw [hpow]
    have hrhs_ge : (1 / 28672 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 10) / L ^ 2 ≤
        clusterDTilde m * (nMin m / 4) * (clusterSMin m : ℝ) / 4 := by
      have hdt_nn : 0 ≤ clusterDTilde m * (nMin m / 4) := by
        unfold clusterDTilde nMin; positivity
      have hstep1 : clusterDTilde m * (nMin m / 4) * ((1 / 64 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20)) / 4 ≤
          clusterDTilde m * (nMin m / 4) * (clusterSMin m : ℝ) / 4 := by
        gcongr
      have heq : clusterDTilde m * (nMin m / 4) * ((1 / 64 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20)) / 4 =
          (1 / 28672 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 10) / L ^ 2 := by
        unfold clusterDTilde nMin
        have hpow : (m : ℝ) ^ (-(3 : ℝ) / 20) * (m : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20) =
            (m : ℝ) ^ ((17 : ℝ) / 10) := by
          have h1 : (m : ℝ) ^ (-(3 : ℝ) / 20) * (m : ℝ) = (m : ℝ) ^ ((17 : ℝ) / 20) :=
            rpow_mul_self hm_pos (by norm_num)
          rw [h1, ← Real.rpow_add hm_pos]
          congr 1; norm_num
        calc (1 / 2 : ℝ) * (m : ℝ) ^ (-(3 : ℝ) / 20) * ((m : ℝ) / (14 * L ^ 2) / 4) *
                ((1 / 64 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20)) / 4
            = (1 / 28672 : ℝ) * ((m : ℝ) ^ (-(3 : ℝ) / 20) * (m : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 20)) /
                L ^ 2 := by ring
          _ = (1 / 28672 : ℝ) * (m : ℝ) ^ ((17 : ℝ) / 10) / L ^ 2 := by rw [hpow]
      linarith
    linarith
  · rw [hbeta_eq]
    have hmpow : (m : ℝ) ^ (-(1 : ℝ) / 10) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by norm_num)
    have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
    rw [div_le_one (by positivity)]
    linarith

private lemma eventually_clusterParamsOk :
    ∀ᶠ m : ℕ in atTop, ClusterParamsOk m (kMax m) (dBlock m) (γBlock m) (nMin m) := by
  filter_upwards [eventually_cluster_basic, eventually_cluster_rc1, eventually_cluster_stepA,
    eventually_cluster_rc2, eventually_cluster_absorb] with m hb hrc1 hst hrc2 habs
  set L : ℝ := log2 ((m : ℝ) + 2)
  have hL1 : 1 ≤ L := log2_m_add_two_ge_one m
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
  have hL8 : (1 : ℝ) ≤ L ^ 8 := one_le_pow₀ hL1
  exact
    { hm150 := hb.1
      hka_pos := kMax_pos_all m
      hd_pos := by rw [dBlock_eq]; positivity
      hd_le := by
        rw [dBlock_eq, div_le_one (by positivity)]
        linarith
      hγ_pos := by rw [γBlock_eq]; positivity
      hγ_le := by
        rw [γBlock_eq, div_le_one (by positivity)]
        linarith
      hN_pos := by linarith [hb.2.1]
      hN10 := hb.2.1
      hNd := hb.2.2.1
      hdeg_U := hb.2.2.2.1
      hq6 := hb.2.2.2.2
      hrc1_size := hrc1.1
      hrc1_cdi := hrc1.2.1
      hrc1_nbr := hrc1.2.2.1
      hrc1_mcd := hrc1.2.2.2
      hstepA_small := hst.1
      hstepA_close := hst.2.1
      hstepA_far := hst.2.2
      hrc2_sparse := hrc2.1
      hrc2_deg := hrc2.2.1
      hrc2_nbr := hrc2.2.2.1
      hrc2_vcut := hrc2.2.2.2
      hs_pos := habs.1
      hnbr_absorb := habs.2.1
      hdel_absorb := habs.2.2.1
      hbeta_le := habs.2.2.2 }

end ClusterParamsAsymptotics

section AllLargeParamsAsymptotics

private lemma eventually_cut_and_exc :
    ∀ᶠ m : ℕ in atTop,
      (kMax m : ℝ) * (ΔCutNat m : ℝ) + (m : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) ≤ (EBadMax m : ℝ) ∧
      (m : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) ∧
      2 * (EBadMax m : ℝ) / (ΔHi m : ℝ) ≤ 3 * (m : ℝ) ^ ((197 : ℝ) / 200) ∧
      3 * (m : ℝ) ^ ((197 : ℝ) / 200) ≤ (m : ℝ) / 56 ∧
      3 * (m : ℝ) ^ ((197 : ℝ) / 200) ≤ nMin m := by
  have h1a := eventually_rpow_log2_pow_lt (C := 4) (c := 1 / 2) (by norm_num)
    (p := 49 / 25) (q := 197 / 100) (by norm_num) 2 0
  have h1b := eventually_rpow_log2_pow_lt (C := 1) (c := 1 / 2) (by norm_num)
    (p := 19 / 10) (q := 197 / 100) (by norm_num) 0 0
  have h2 := eventually_rpow_log2_pow_lt (C := 1) (c := 1 / 2) (by norm_num)
    (p := 19 / 10) (q := 49 / 25) (by norm_num) 0 0
  have h3 := eventually_const_mul_log2_pow_lt_rpow 5 0 (by norm_num : (0 : ℝ) < 197 / 200)
  have h4 := eventually_rpow_log2_pow_lt (C := 3) (c := 1 / 56) (by norm_num)
    (p := 197 / 200) (q := 1) (by norm_num) 0 0
  have h5 := eventually_rpow_log2_pow_lt (C := 3) (c := 1 / 14) (by norm_num)
    (p := 197 / 200) (q := 1) (by norm_num) 0 2
  filter_upwards [h1a, h1b, h2, h3, h4, h5, eventually_ge_atTop (1 : ℕ)] with
    m h1am h1bm h2m h3m h4m h5m hm1
  set L : ℝ := log2 ((m : ℝ) + 2)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm19 : (m : ℝ) * (m : ℝ) ^ ((9 : ℝ) / 10) = (m : ℝ) ^ ((19 : ℝ) / 10) :=
    mul_rpow_self hm_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hcut_le : (ΔCutNat m : ℝ) ≤ 2 * (m : ℝ) ^ ((49 : ℝ) / 25) := by
      unfold ΔCutNat
      have hceil : ((Nat.ceil ((m : ℝ) ^ ((49 : ℝ) / 25)) : ℕ) : ℝ) <
          (m : ℝ) ^ ((49 : ℝ) / 25) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((49 : ℝ) / 25) := Real.one_le_rpow hm_ge1 (by norm_num)
      linarith
    have hk : (kMax m : ℝ) ≤ 2 * L ^ 2 := kMax_cast_le m
    have hprod : (kMax m : ℝ) * (ΔCutNat m : ℝ) ≤ 4 * (m : ℝ) ^ ((49 : ℝ) / 25) * L ^ 2 := by
      calc (kMax m : ℝ) * (ΔCutNat m : ℝ)
          ≤ (2 * L ^ 2) * (2 * (m : ℝ) ^ ((49 : ℝ) / 25)) := by gcongr
        _ = 4 * (m : ℝ) ^ ((49 : ℝ) / 25) * L ^ 2 := by ring
    have h1am' : 4 * (m : ℝ) ^ ((49 : ℝ) / 25) * L ^ 2 < (1 / 2 : ℝ) * (m : ℝ) ^ ((197 : ℝ) / 100) := by
      simpa using h1am
    have h1bm' : (m : ℝ) ^ ((19 : ℝ) / 10) < (1 / 2 : ℝ) * (m : ℝ) ^ ((197 : ℝ) / 100) := by
      simpa using h1bm
    have hE_ge : (m : ℝ) ^ ((197 : ℝ) / 100) ≤ (EBadMax m : ℝ) := by
      unfold EBadMax; exact Nat.le_ceil _
    rw [hm19]
    linarith
  · rw [hm19]
    have h2m' : (m : ℝ) ^ ((19 : ℝ) / 10) < (1 / 2 : ℝ) * (m : ℝ) ^ ((49 : ℝ) / 25) := by
      simpa using h2m
    exact le_of_lt h2m'
  · have h3m' : (5 : ℝ) < (m : ℝ) ^ ((197 : ℝ) / 200) := by simpa using h3m
    have hsq : (m : ℝ) ^ ((197 : ℝ) / 200) * (m : ℝ) ^ ((197 : ℝ) / 200) =
        (m : ℝ) ^ ((197 : ℝ) / 100) := by
      rw [← Real.rpow_add hm_pos]
      congr 1; norm_num
    have hE_le : (EBadMax m : ℝ) ≤ (6 / 5 : ℝ) * (m : ℝ) ^ ((197 : ℝ) / 100) := by
      unfold EBadMax
      have hceil : ((Nat.ceil ((m : ℝ) ^ ((197 : ℝ) / 100)) : ℕ) : ℝ) <
          (m : ℝ) ^ ((197 : ℝ) / 100) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hge25 : (25 : ℝ) < (m : ℝ) ^ ((197 : ℝ) / 100) := by nlinarith
      linarith
    have hΔ_ge : (4 / 5 : ℝ) * (m : ℝ) ^ ((197 : ℝ) / 200) ≤ (ΔHi m : ℝ) := by
      unfold ΔHi
      have hlt := Nat.lt_floor_add_one ((m : ℝ) ^ ((197 : ℝ) / 200))
      linarith
    have hΔ_pos : (0 : ℝ) < (ΔHi m : ℝ) := by linarith
    rw [div_le_iff₀ hΔ_pos]
    nlinarith
  · have h4m' : 3 * (m : ℝ) ^ ((197 : ℝ) / 200) < (1 / 56 : ℝ) * (m : ℝ) := by
      simpa [Real.rpow_one] using h4m
    linarith
  · have h5m' : 3 * (m : ℝ) ^ ((197 : ℝ) / 200) < (1 / 14 : ℝ) * (m : ℝ) / L ^ 2 := by
      simpa [Real.rpow_one] using h5m
    have heq : (1 / 14 : ℝ) * (m : ℝ) / L ^ 2 = nMin m := by unfold nMin; ring
    linarith

private lemma eventually_2split_alg :
    ∀ᶠ m : ℕ in atTop,
      6 * (12 / ((15 / 16 : ℝ) * γZero m) + 3) / (ηStep m * (3 / 8 : ℝ)) <
        ((7 / 8 : ℝ) * dZero m / 4) * (((15 / 16 : ℝ) * γZero m) / 2) / 32 * (3 / 8 : ℝ) * nMin m ∧
      3 * (m : ℝ) * (12 / ((15 / 16 : ℝ) * γZero m) + 3) <
        ((7 / 8 : ℝ) * dZero m / 4) * (((15 / 16 : ℝ) * γZero m) / 2) ^ 2 / 64 *
          (3 / 8 * nMin m) ^ 2 ∧
      3 * (m : ℝ) ^ ((197 : ℝ) / 200) + 4 <
        (1 / 4 : ℝ) * ((15 / 16 : ℝ) * γZero m) * nMin m ∧
      6 * (kMax m : ℝ) * (3 * (m : ℝ) ^ ((197 : ℝ) / 200)) ≤ (m : ℝ) := by
  set c1 : ℝ := ((7 / 8 : ℝ) * (1 / 80) / 4) * (((15 / 16 : ℝ) * (1 / 2)) / 2) / 32 * (3 / 8) * (1 / 14)
  set c2 : ℝ := ((7 / 8 : ℝ) * (1 / 80) / 4) * (((15 / 16 : ℝ) * (1 / 2)) / 2) ^ 2 / 64 * (3 / 8 * (1 / 14)) ^ 2
  set c3 : ℝ := (1 / 4 : ℝ) * ((15 / 16 : ℝ) * (1 / 2)) * (1 / 14)
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  have hc3 : 0 < c3 := by positivity
  have h1 := eventually_const_mul_log2_pow_lt_nat (30720 / c1) 16
  have h2 := eventually_rpow_log2_pow_lt (C := 90) (c := c2) hc2 (p := 1) (q := 2) (by norm_num) 2 16
  have h3 := eventually_rpow_log2_pow_lt (C := 7) (c := c3) hc3 (p := 197 / 200) (q := 1)
    (by norm_num) 0 4
  have h4 := eventually_rpow_log2_pow_lt (C := 36) (c := 1) (by norm_num) (p := 197 / 200) (q := 1)
    (by norm_num) 2 0
  filter_upwards [h1, h2, h3, h4, eventually_ge_atTop (1 : ℕ)] with m h1m h2m h3m h4m hm1
  set L : ℝ := log2 ((m : ℝ) + 2)
  have hL1 : 1 ≤ L := log2_m_add_two_ge_one m
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hbrack : 12 / ((15 / 16 : ℝ) * γZero m) + 3 ≤ 30 * L ^ 2 := by
    rw [γZero_eq]
    have : 12 / ((15 / 16 : ℝ) * (1 / (2 * L ^ 2))) + 3 = (128 / 5 : ℝ) * L ^ 2 + 3 := by
      field_simp; ring
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlhs : 6 * (12 / ((15 / 16 : ℝ) * γZero m) + 3) / (ηStep m * (3 / 8 : ℝ)) ≤
        30720 * L ^ 4 := by
      rw [ηStep_eq]
      have hden_pos : 0 < 1 / (64 * L ^ 2) * (3 / 8 : ℝ) := by positivity
      have h1 : 6 * (12 / ((15 / 16 : ℝ) * γZero m) + 3) / (1 / (64 * L ^ 2) * (3 / 8 : ℝ)) ≤
          6 * (30 * L ^ 2) / (1 / (64 * L ^ 2) * (3 / 8 : ℝ)) := by gcongr
      have h2 : 6 * (30 * L ^ 2) / (1 / (64 * L ^ 2) * (3 / 8 : ℝ)) = 30720 * L ^ 4 := by
        field_simp; ring
      linarith
    have hrhs : ((7 / 8 : ℝ) * dZero m / 4) * (((15 / 16 : ℝ) * γZero m) / 2) / 32 * (3 / 8 : ℝ) * nMin m =
        c1 * (m : ℝ) / L ^ 12 := by
      rw [dZero_eq, γZero_eq]; unfold nMin; simp only [c1]; ring
    rw [hrhs]
    have hlt : 30720 * L ^ 4 < c1 * (m : ℝ) / L ^ 12 := by
      rw [lt_div_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left h1m hc1
      have hsimp : c1 * (30720 / c1 * L ^ 16) = 30720 * L ^ 4 * L ^ 12 := by
        field_simp
      rw [hsimp] at hmul
      exact hmul
    linarith
  · have hlhs : 3 * (m : ℝ) * (12 / ((15 / 16 : ℝ) * γZero m) + 3) ≤ 90 * (m : ℝ) * L ^ 2 := by
      have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hrhs : ((7 / 8 : ℝ) * dZero m / 4) * (((15 / 16 : ℝ) * γZero m) / 2) ^ 2 / 64 *
        (3 / 8 * nMin m) ^ 2 = c2 * (m : ℝ) ^ 2 / L ^ 16 := by
      rw [dZero_eq, γZero_eq]; unfold nMin; simp only [c2]; ring
    rw [hrhs]
    have h2m' : 90 * (m : ℝ) * L ^ 2 < c2 * (m : ℝ) ^ 2 / L ^ 16 := by
      simpa [Real.rpow_one, Real.rpow_two] using h2m
    linarith
  · have hge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((197 : ℝ) / 200) := Real.one_le_rpow hm_ge1 (by norm_num)
    have hrhs : (1 / 4 : ℝ) * ((15 / 16 : ℝ) * γZero m) * nMin m = c3 * (m : ℝ) / L ^ 4 := by
      rw [γZero_eq]; unfold nMin; simp only [c3]; ring
    rw [hrhs]
    have h3m' : 7 * (m : ℝ) ^ ((197 : ℝ) / 200) < c3 * (m : ℝ) / L ^ 4 := by
      simpa [Real.rpow_one] using h3m
    linarith
  · have hk : (kMax m : ℝ) ≤ 2 * L ^ 2 := kMax_cast_le m
    have h4m' : 36 * (m : ℝ) ^ ((197 : ℝ) / 200) * L ^ 2 < (m : ℝ) := by
      simpa [Real.rpow_one] using h4m
    have hpow_nn : 0 ≤ (m : ℝ) ^ ((197 : ℝ) / 200) := by positivity
    nlinarith

private lemma eventually_cl_and_del :
    ∀ᶠ m : ℕ in atTop,
      (ΔHi m : ℝ) * (6 / ((13 / 16 : ℝ) * γZero m) + 2) / ηStep m <
        ((5 / 8 : ℝ) * dZero m) * ((13 / 16 : ℝ) * γZero m) / 64 * nMin m ∧
      (ΔHi m : ℝ) + 2 ≤ ((13 / 16 : ℝ) * γZero m) / 4 * nMin m ∧
      4 * (kMax m : ℝ) * (3 * (ΔHi m : ℝ) + 1) *
        ((Nat.ceil (2 / (((5 / 8 : ℝ) * dZero m) * ((13 / 16 : ℝ) * γZero m) ^ 2 / 320)) : ℕ) : ℝ) ≤
        (m : ℝ) ∧
      3 * (m : ℝ) ^ ((197 : ℝ) / 200) + 2 ≤ (γZero m / 32) * nMin m ∧
      3 * (m : ℝ) * (12 / ((15 / 16 : ℝ) * γZero m) + 3) ≤
        ((1 / 8 : ℝ) * dZero m) * (((15 / 16 : ℝ) * γZero m) / 4) ^ 2 * (nMin m) ^ 2 ∧
      (EBadMax m : ℝ) * (6 / ((13 / 16 : ℝ) * γZero m) + 2) ≤
        ((1 / 8 : ℝ) * dZero m) * (((13 / 16 : ℝ) * γZero m) / 4) ^ 2 * (nMin m) ^ 2 := by
  set c_Z : ℝ := ((5 / 8 : ℝ) * (1 / 80)) * ((13 / 16 : ℝ) * (1 / 2)) / 64 * (1 / 14)
  set c_deg : ℝ := ((13 / 16 : ℝ) * (1 / 2)) / 4 * (1 / 14)
  set c_δ4 : ℝ := ((5 / 8 : ℝ) / 80) * ((13 / 16 : ℝ) / 2) ^ 2 / 320
  set c_del1 : ℝ := (1 / 2 : ℝ) / 32 * (1 / 14)
  set c_del2 : ℝ := ((1 / 8 : ℝ) * (1 / 80)) * (((15 / 16 : ℝ) * (1 / 2)) / 4) ^ 2 * (1 / 14) ^ 2
  set c_del3 : ℝ := ((1 / 8 : ℝ) * (1 / 80)) * (((13 / 16 : ℝ) * (1 / 2)) / 4) ^ 2 * (1 / 14) ^ 2
  have hcZ : 0 < c_Z := by positivity
  have hcdeg : 0 < c_deg := by positivity
  have hcδ4 : 0 < c_δ4 := by positivity
  have hcdel1 : 0 < c_del1 := by positivity
  have hcdel2 : 0 < c_del2 := by positivity
  have hcdel3 : 0 < c_del3 := by positivity
  have hZ := eventually_rpow_log2_pow_lt (C := 1280) (c := c_Z) hcZ (p := 197 / 200) (q := 1)
    (by norm_num) 4 12
  have hdeg := eventually_rpow_log2_pow_lt (C := 3) (c := c_deg) hcdeg (p := 197 / 200) (q := 1)
    (by norm_num) 0 4
  have hcyc := eventually_rpow_log2_pow_lt (C := 32 * (2 / c_δ4 + 1)) (c := 1) (by norm_num)
    (p := 197 / 200) (q := 1) (by norm_num) 14 0
  have hd1 := eventually_rpow_log2_pow_lt (C := 5) (c := c_del1) hcdel1 (p := 197 / 200) (q := 1)
    (by norm_num) 0 4
  have hd2 := eventually_rpow_log2_pow_lt (C := 90) (c := c_del2) hcdel2 (p := 1) (q := 2)
    (by norm_num) 2 16
  have hd3 := eventually_rpow_log2_pow_lt (C := 40) (c := c_del3) hcdel3 (p := 197 / 100) (q := 2)
    (by norm_num) 2 16
  filter_upwards [hZ, hdeg, hcyc, hd1, hd2, hd3, eventually_ge_atTop (1 : ℕ)] with
    m hZm hdegm hcycm hd1m hd2m hd3m hm1
  set L : ℝ := log2 ((m : ℝ) + 2)
  have hL1 : 1 ≤ L := log2_m_add_two_ge_one m
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
  have hL12 : (1 : ℝ) ≤ L ^ 12 := one_le_pow₀ hL1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hge1_half : (1 : ℝ) ≤ (m : ℝ) ^ ((197 : ℝ) / 200) := Real.one_le_rpow hm_ge1 (by norm_num)
  have hge1_full : (1 : ℝ) ≤ (m : ℝ) ^ ((197 : ℝ) / 100) := Real.one_le_rpow hm_ge1 (by norm_num)
  have hΔ_le : (ΔHi m : ℝ) ≤ (m : ℝ) ^ ((197 : ℝ) / 200) := by
    unfold ΔHi; exact Nat.floor_le (by positivity)
  have hγ_pos : 0 < γZero m := by rw [γZero_eq]; positivity
  have hbr13 : 6 / ((13 / 16 : ℝ) * γZero m) + 2 ≤ 20 * L ^ 2 := by
    rw [γZero_eq]
    have : 6 / ((13 / 16 : ℝ) * (1 / (2 * L ^ 2))) + 2 = (192 / 13 : ℝ) * L ^ 2 + 2 := by
      field_simp; ring
    linarith
  have hbr15 : 12 / ((15 / 16 : ℝ) * γZero m) + 3 ≤ 30 * L ^ 2 := by
    rw [γZero_eq]
    have : 12 / ((15 / 16 : ℝ) * (1 / (2 * L ^ 2))) + 3 = (128 / 5 : ℝ) * L ^ 2 + 3 := by
      field_simp; ring
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlhs : (ΔHi m : ℝ) * (6 / ((13 / 16 : ℝ) * γZero m) + 2) / ηStep m ≤
        1280 * (m : ℝ) ^ ((197 : ℝ) / 200) * L ^ 4 := by
      rw [ηStep_eq]
      have hnum : (ΔHi m : ℝ) * (6 / ((13 / 16 : ℝ) * γZero m) + 2) ≤
          (m : ℝ) ^ ((197 : ℝ) / 200) * (20 * L ^ 2) := by
        gcongr
      have hdiv : (ΔHi m : ℝ) * (6 / ((13 / 16 : ℝ) * γZero m) + 2) / (1 / (64 * L ^ 2)) ≤
          (m : ℝ) ^ ((197 : ℝ) / 200) * (20 * L ^ 2) / (1 / (64 * L ^ 2)) := by
        gcongr
      have heq : (m : ℝ) ^ ((197 : ℝ) / 200) * (20 * L ^ 2) / (1 / (64 * L ^ 2)) =
          1280 * (m : ℝ) ^ ((197 : ℝ) / 200) * L ^ 4 := by field_simp; ring
      linarith
    have hrhs : ((5 / 8 : ℝ) * dZero m) * ((13 / 16 : ℝ) * γZero m) / 64 * nMin m =
        c_Z * (m : ℝ) / L ^ 12 := by
      rw [dZero_eq, γZero_eq]; unfold nMin; simp only [c_Z]; ring
    rw [hrhs]
    have hZm' : 1280 * (m : ℝ) ^ ((197 : ℝ) / 200) * L ^ 4 < c_Z * (m : ℝ) / L ^ 12 := by
      simpa [Real.rpow_one] using hZm
    linarith
  · have hrhs : ((13 / 16 : ℝ) * γZero m) / 4 * nMin m = c_deg * (m : ℝ) / L ^ 4 := by
      rw [γZero_eq]; unfold nMin; simp only [c_deg]; ring
    rw [hrhs]
    have hdegm' : 3 * (m : ℝ) ^ ((197 : ℝ) / 200) < c_deg * (m : ℝ) / L ^ 4 := by
      simpa [Real.rpow_one] using hdegm
    linarith
  · set δ4 : ℝ := ((5 / 8 : ℝ) * dZero m) * ((13 / 16 : ℝ) * γZero m) ^ 2 / 320
    have hδ4_eq : δ4 = c_δ4 / L ^ 12 := by
      simp only [δ4, dZero_eq, γZero_eq, c_δ4]; ring
    have hδ4_pos : 0 < δ4 := by rw [hδ4_eq]; positivity
    have hceil : ((Nat.ceil (2 / δ4) : ℕ) : ℝ) ≤ (2 / c_δ4 + 1) * L ^ 12 := by
      have h1 : ((Nat.ceil (2 / δ4) : ℕ) : ℝ) < 2 / δ4 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 / δ4 = (2 / c_δ4) * L ^ 12 := by rw [hδ4_eq]; field_simp
      nlinarith
    have hk : (kMax m : ℝ) ≤ 2 * L ^ 2 := kMax_cast_le m
    have h3Δ : 3 * (ΔHi m : ℝ) + 1 ≤ 4 * (m : ℝ) ^ ((197 : ℝ) / 200) := by linarith
    have hlhs : 4 * (kMax m : ℝ) * (3 * (ΔHi m : ℝ) + 1) * ((Nat.ceil (2 / δ4) : ℕ) : ℝ) ≤
        32 * (2 / c_δ4 + 1) * (m : ℝ) ^ ((197 : ℝ) / 200) * L ^ 14 := by
      calc 4 * (kMax m : ℝ) * (3 * (ΔHi m : ℝ) + 1) * ((Nat.ceil (2 / δ4) : ℕ) : ℝ)
          ≤ 4 * (2 * L ^ 2) * (4 * (m : ℝ) ^ ((197 : ℝ) / 200)) * ((2 / c_δ4 + 1) * L ^ 12) := by
            gcongr
        _ = 32 * (2 / c_δ4 + 1) * (m : ℝ) ^ ((197 : ℝ) / 200) * L ^ 14 := by ring
    have hcycm' : 32 * (2 / c_δ4 + 1) * (m : ℝ) ^ ((197 : ℝ) / 200) * L ^ 14 < (m : ℝ) := by
      simpa [Real.rpow_one] using hcycm
    linarith
  · have hrhs : (γZero m / 32) * nMin m = c_del1 * (m : ℝ) / L ^ 4 := by
      rw [γZero_eq]; unfold nMin; simp only [c_del1]; ring
    rw [hrhs]
    have hd1m' : 5 * (m : ℝ) ^ ((197 : ℝ) / 200) < c_del1 * (m : ℝ) / L ^ 4 := by
      simpa [Real.rpow_one] using hd1m
    linarith
  · have hlhs : 3 * (m : ℝ) * (12 / ((15 / 16 : ℝ) * γZero m) + 3) ≤ 90 * (m : ℝ) * L ^ 2 := by
      have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hrhs : ((1 / 8 : ℝ) * dZero m) * (((15 / 16 : ℝ) * γZero m) / 4) ^ 2 * (nMin m) ^ 2 =
        c_del2 * (m : ℝ) ^ 2 / L ^ 16 := by
      rw [dZero_eq, γZero_eq]; unfold nMin; simp only [c_del2]; ring
    rw [hrhs]
    have hd2m' : 90 * (m : ℝ) * L ^ 2 < c_del2 * (m : ℝ) ^ 2 / L ^ 16 := by
      simpa [Real.rpow_one, Real.rpow_two] using hd2m
    linarith
  · have hE_le : (EBadMax m : ℝ) ≤ 2 * (m : ℝ) ^ ((197 : ℝ) / 100) := by
      unfold EBadMax
      have hceil : ((Nat.ceil ((m : ℝ) ^ ((197 : ℝ) / 100)) : ℕ) : ℝ) <
          (m : ℝ) ^ ((197 : ℝ) / 100) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hlhs : (EBadMax m : ℝ) * (6 / ((13 / 16 : ℝ) * γZero m) + 2) ≤
        40 * (m : ℝ) ^ ((197 : ℝ) / 100) * L ^ 2 := by
      calc (EBadMax m : ℝ) * (6 / ((13 / 16 : ℝ) * γZero m) + 2)
          ≤ (2 * (m : ℝ) ^ ((197 : ℝ) / 100)) * (20 * L ^ 2) := by gcongr
        _ = 40 * (m : ℝ) ^ ((197 : ℝ) / 100) * L ^ 2 := by ring
    have hrhs : ((1 / 8 : ℝ) * dZero m) * (((13 / 16 : ℝ) * γZero m) / 4) ^ 2 * (nMin m) ^ 2 =
        c_del3 * (m : ℝ) ^ 2 / L ^ 16 := by
      rw [dZero_eq, γZero_eq]; unfold nMin; simp only [c_del3]; ring
    rw [hrhs]
    have hd3m' : 40 * (m : ℝ) ^ ((197 : ℝ) / 100) * L ^ 2 < c_del3 * (m : ℝ) ^ 2 / L ^ 16 := by
      simpa [Real.rpow_two] using hd3m
    linarith

/-- All canonical large-`m` parameter conditions hold eventually as `m → ∞`. -/
theorem eventually_allLargeParamsOk : ∀ᶠ m : ℕ in Filter.atTop, AllLargeParamsOk m := by
  have hf1 := eventually_fail_prob_2split_lt_one (c_d := 1 / 80) (c_γ := 1 / 2)
    (by norm_num) (by norm_num)
  have hf2 := eventually_fail_prob_2split_lt_one (c_d := 7 / 640) (c_γ := 15 / 32)
    (by norm_num) (by norm_num)
  have hch3 := eventually_hcl_chunk_lt_one (α_d := 6 / 8) (α_γ := 14 / 16)
    (by norm_num) (by norm_num)
  have hch4 := eventually_hcl_chunk_lt_one (α_d := 5 / 8) (α_γ := 13 / 16)
    (by norm_num) (by norm_num)
  filter_upwards [eventually_clusterParamsOk, eventually_cut_and_exc, hf1, hf2,
    eventually_2split_alg, hch3, hch4, eventually_cl_and_del] with
    m hcl hce hf1m hf2m h2s hch3m hch4m hcd
  set L : ℝ := log2 ((m : ℝ) + 2)
  have hL1 : 1 ≤ L := log2_m_add_two_ge_one m
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 1 ≤ m := by have := hcl.hm150; omega
    exact_mod_cast this
  exact
    { hm150 := hcl.hm150
      hcPrime_pos := by unfold cPrime; positivity
      hcPrime_le := by unfold cPrime; rw [div_le_one (by positivity)]; exact hL2
      hkMax_pos := kMax_pos_all m
      hΔHi_pos := by
        unfold ΔHi
        exact Nat.floor_pos.mpr (Real.one_le_rpow hm_ge1 (by norm_num))
      hnMin_ge10 := hcl.hN10
      hnMin_ge_d := hcl.hNd
      hcluster := hcl
      hE_light := hce.1
      hvcut_drop := hce.2.1
      hVhighF := hce.2.2.1
      hVexc_small := hce.2.2.2.1
      hX_le_nMin := hce.2.2.2.2
      hfail_2split_1 := fun N hlo hhi => by
        have hd : dZero m = (1 / 80 : ℝ) / L ^ 8 := by rw [dZero_eq]; ring
        have hγ : γZero m = (1 / 2 : ℝ) / L ^ 2 := by rw [γZero_eq]; ring
        rw [hd, hγ]
        exact hf1m N hlo hhi
      hfail_2split_2 := fun N hlo hhi => by
        have hd : (7 / 8 : ℝ) * dZero m = (7 / 640 : ℝ) / L ^ 8 := by rw [dZero_eq]; ring
        have hγ : (15 / 16 : ℝ) * γZero m = (15 / 32 : ℝ) / L ^ 2 := by rw [γZero_eq]; ring
        rw [hd, hγ]
        exact hf2m N hlo hhi
      h2s_B1 := h2s.1
      h2s_B2 := h2s.2.1
      h2s_B3 := h2s.2.2.1
      h2s_cyc := h2s.2.2.2
      hcl_chunk_3 := hch3m
      hcl_chunk_4 := hch4m
      hcl_Z := hcd.1
      hcl_deg := hcd.2.1
      hcl_cyc := hcd.2.2.1
      hdel_deg_all := hcd.2.2.2.1
      hdel_edge_2s := hcd.2.2.2.2.1
      hdel_edge_cl := hcd.2.2.2.2.2 }

/-- Existence of an explicit threshold `m₀ ≥ 150` above which `AllLargeParamsOk m` holds. -/
theorem exists_allLargeParamsOk_threshold :
    ∃ m₀ : ℕ, 150 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → AllLargeParamsOk m := by
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp eventually_allLargeParamsOk
  refine ⟨max 150 m₁, le_max_left _ _, fun m hm => hm₁ m (le_trans (le_max_right _ _) hm)⟩

end AllLargeParamsAsymptotics

end Erdos184
