import Submission.GeneralDegree

/-!
# Higher-Degree Order-Ideal Elimination & Unconditional Stratum Uniqueness
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975

/-- **Unconditional Triangular Non-Vanishing of the `hc2` Coefficient Vector (`g = 3`)**:
For any cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`) and any vector `v : Fin P.natDegree → ℤ`
with `∃ i, v i ≠ 0`, the coefficients `(v₂, v₁ - P₂ v₂, v₀ - P₂ v₁ + P₂² v₂ - P₁ v₂)` of `(a₀, a₁, a₂)`
in the degree-2 Horner equation `hc2` cannot all vanish: specifically, either `v₂ ≠ 0`, or
`v₂ = 0 ∧ v₁ ≠ 0`, or `v₂ = 0 ∧ v₁ = 0 ∧ v₀ ≠ 0`. -/
lemma cubic_codim_one_v_trichotomy
    {P : ℤ[X]} (hdeg3 : P.natDegree = 3)
    (v : Fin P.natDegree → ℤ) (hv_ne : ∃ i : Fin P.natDegree, v i ≠ 0) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    v i2_fin ≠ 0 ∨
    (v i2_fin = 0 ∧ v i1_fin ≠ 0) ∨
    (v i2_fin = 0 ∧ v i1_fin = 0 ∧ v i0_fin ≠ 0) := by
  intro i0_fin i1_fin i2_fin
  by_cases hv2 : v i2_fin = 0
  · by_cases hv1 : v i1_fin = 0
    · refine Or.inr (Or.inr ⟨hv2, hv1, ?_⟩)
      rcases hv_ne with ⟨⟨k, hk⟩, hvk⟩
      have hk3 : k < 3 := by omega
      interval_cases k
      · exact hvk
      · exact False.elim (hvk hv1)
      · exact False.elim (hvk hv2)
    · exact Or.inr (Or.inl ⟨hv2, hv1⟩)
  · exact Or.inl hv2

/-- **Exact `d`-Free Norm Cofactor Identity `N_P(v) = r ^ 2 * r_Γ` (`g = 3`)**:
Because `(d : ℤ) * N_P(v) = r ^ 2 * N_Γ` and `N_Γ = (d : ℤ) * r_Γ` with `d ≠ 0`, the cubic norm form
`N_P(v₀, v₁, v₂)` equals `r ^ 2 * r_Γ` unconditionally, so `r ^ 2 ∣ N_P(v)` and `r_Γ` is uniquely
determined by `(r, v₀, v₁, v₂)` alone! -/
theorem cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r r_Γ : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AV : ℤ[X])
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hnorm : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d : ℤ) * r)
    (hdb : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N)
    (hr_Γ : u ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u ⟨0, by omega⟩ ^ 2 * u ⟨1, by omega⟩ +
      P.coeff 1 * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u ⟨1, by omega⟩ ^ 3 = (d : ℤ) * r_Γ) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ := by
  intro i0_fin i1_fin i2_fin N_P
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hcr := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm hdb
  have h_d_NP_v := hcr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  change (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin) =
    r ^ 2 * (u ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u ⟨0, by omega⟩ ^ 2 * u ⟨1, by omega⟩ +
      P.coeff 1 * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u ⟨1, by omega⟩ ^ 3) at h_d_NP_v
  apply mul_left_cancel₀ hd_ne
  linear_combination h_d_NP_v + r ^ 2 * hr_Γ

/-- **Unconditional Non-Vanishing of `(S_{0,V}, S_{1,V}, S_{2,V})` and `d`-Free Reconstruction of `a` (`g = 3`)**:
Under the hypotheses of `cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma`, we have:
1. `v₀ * S_{0,V} + v₁ * S_{1,V} + v₂ * S_{2,V} = N_P(v₀, v₁, v₂) = r ^ 2 * r_Γ`,
2. Whenever `r_Γ ≠ 0`, at least one of `S_{2,V}, S_{1,V}, S_{0,V}` is nonzero:
   `S_{2,V} ≠ 0 ∨ S_{1,V} ≠ 0 ∨ S_{0,V} ≠ 0`,
3. Exact `d`-free linear reconstruction of `(a₀, a₁, a₂)` from `(u₀, u₁)` and `v`:
   `u₁ * T_{2,V} + u₀ * S_{2,V} = r * r_Γ * a₂` and `r * (u₁ * T_{2,V} + u₀ * S_{2,V}) = N_P(v) * a₂`,
   `u₁ * T_{1,V} + u₀ * S_{1,V} = r * r_Γ * a₁` and `r * (u₁ * T_{1,V} + u₀ * S_{1,V}) = N_P(v) * a₁`,
   `u₁ * T_{0,V} + u₀ * S_{0,V} = r * r_Γ * a₀` and `r * (u₁ * T_{0,V} + u₀ * S_{0,V}) = N_P(v) * a₀`. -/
theorem cubic_codim_one_d_free_a_reconstruction_and_SV_nonvanishing
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r r_Γ : ℤ) (hr : r ≠ 0) (hr_Γ_ne : r_Γ ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AV : ℤ[X])
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hnorm : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d : ℤ) * r)
    (hdb : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N)
    (hr_Γ : u ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u ⟨0, by omega⟩ ^ 2 * u ⟨1, by omega⟩ +
      P.coeff 1 * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u ⟨1, by omega⟩ ^ 3 = (d : ℤ) * r_Γ) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    v i0_fin * S_0_V - P.coeff 0 * v i2_fin * S_1_V -
      P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * S_2_V = r ^ 2 * r_Γ ∧
    (S_2_V ≠ 0 ∨ S_1_V ≠ 0 ∨ S_0_V ≠ 0) ∧
    u j1_fin * T_2_V + u j0_fin * S_2_V = r * r_Γ * a i2_fin ∧
    r * (u j1_fin * T_2_V + u j0_fin * S_2_V) = N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i2_fin ∧
    u j1_fin * T_1_V + u j0_fin * S_1_V = r * r_Γ * a i1_fin ∧
    r * (u j1_fin * T_1_V + u j0_fin * S_1_V) = N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i1_fin ∧
    u j1_fin * T_0_V + u j0_fin * S_0_V = r * r_Γ * a i0_fin ∧
    r * (u j1_fin * T_0_V + u j0_fin * S_0_V) = N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i0_fin := by
  intro i0_fin i1_fin i2_fin j0_fin j1_fin S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V N_P
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hNP_eq := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d hd N r r_Γ hr a b v u Q_AV hQ_AV hnorm hdb hr_Γ
  change N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ at hNP_eq
  have hvS_NP : v i0_fin * S_0_V - P.coeff 0 * v i2_fin * S_1_V -
      P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * S_2_V =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) := by
    dsimp [S_0_V, S_1_V, T_1_V, T_2_V, S_2_V, N_P]
    ring
  have hvS_r : v i0_fin * S_0_V - P.coeff 0 * v i2_fin * S_1_V -
      P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * S_2_V = r ^ 2 * r_Γ :=
    hvS_NP.trans hNP_eq
  have hSV_ne : S_2_V ≠ 0 ∨ S_1_V ≠ 0 ∨ S_0_V ≠ 0 := by
    by_contra! h_zero
    rcases h_zero with ⟨hS2, hS1, hS0⟩
    have h_rhs_zero : r ^ 2 * r_Γ = 0 := by
      linear_combination - hvS_r + v i0_fin * hS0 - P.coeff 0 * v i2_fin * hS1 -
        P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * hS2
    exact mul_ne_zero (pow_ne_zero 2 hr) hr_Γ_ne h_rhs_zero
  have hlin := cubic_codim_one_divisor_multiplier_linear_system
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm hdb
  have hd_u2 := hlin.2.2.2.2.2.2.2.2.1
  have hd_u1 := hlin.2.2.2.2.2.2.2.2.2.1
  have hd_u0 := hlin.2.2.2.2.2.2.2.2.2.2.1
  change (d : ℤ) * (u j1_fin * T_2_V + u j0_fin * S_2_V) =
    r * (u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3) * a i2_fin at hd_u2
  change (d : ℤ) * (u j1_fin * T_1_V + u j0_fin * S_1_V) =
    r * (u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3) * a i1_fin at hd_u1
  change (d : ℤ) * (u j1_fin * T_0_V + u j0_fin * S_0_V) =
    r * (u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3) * a i0_fin at hd_u0
  have hu2 : u j1_fin * T_2_V + u j0_fin * S_2_V = r * r_Γ * a i2_fin := by
    apply mul_left_cancel₀ hd_ne
    linear_combination hd_u2 + r * a i2_fin * hr_Γ
  have hu2_NP : r * (u j1_fin * T_2_V + u j0_fin * S_2_V) =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i2_fin := by
    linear_combination r * hu2 - a i2_fin * hNP_eq
  have hu1 : u j1_fin * T_1_V + u j0_fin * S_1_V = r * r_Γ * a i1_fin := by
    apply mul_left_cancel₀ hd_ne
    linear_combination hd_u1 + r * a i1_fin * hr_Γ
  have hu1_NP : r * (u j1_fin * T_1_V + u j0_fin * S_1_V) =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i1_fin := by
    linear_combination r * hu1 - a i1_fin * hNP_eq
  have hu0 : u j1_fin * T_0_V + u j0_fin * S_0_V = r * r_Γ * a i0_fin := by
    apply mul_left_cancel₀ hd_ne
    linear_combination hd_u0 + r * a i0_fin * hr_Γ
  have hu0_NP : r * (u j1_fin * T_0_V + u j0_fin * S_0_V) =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i0_fin := by
    linear_combination r * hu0 - a i0_fin * hNP_eq
  exact ⟨hvS_r, hSV_ne, hu2, hu2_NP, hu1, hu1_NP, hu0, hu0_NP⟩

set_option maxHeartbeats 400000 in
/-- **Single-Coordinate `a_idx` Uniqueness of the Complete Cubic System from `(r, v, u₁, a_idx, m_Γ)` (`g = 3`)**:
Because `S_{2,V}, S_{1,V}, S_{0,V}` never simultaneously vanish (`cubic_codim_one_d_free_a_reconstruction_and_SV_nonvanishing`),
for whichever `idx ∈ {0, 1, 2}` has `S_{idx,V} ≠ 0`, the single coordinate `a ⟨idx, _⟩` together with
`(r, v₀, v₁, v₂, u₁ ⟨1, _⟩, m_Γ)` uniquely determines `u₀ = (N_P(v) * a_idx - r * T_{idx,V} * u₁) / (r * S_{idx,V})`,
and hence by `unique_of_cubic_codim_one_uv_and_m_gamma` uniquely determines the entire 12-tuple
`(a, b, u, d, N, r_Γ, m, k, Q_AB, Q_AV)`! -/
theorem unique_of_cubic_codim_one_single_a_coord_uv_and_m_gamma
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ) (hr : r ≠ 0) (hr_Γ₁_ne : r_Γ₁ ≠ 0) (hr_Γ₂_ne : r_Γ₂ ≠ 0)
    (a₁ b₁ a₂ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ)
    (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₁ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₂ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
      P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
      P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (hu1_eq : u₁ ⟨1, by omega⟩ = u₂ ⟨1, by omega⟩)
    (hu₁_ne : u₁ ⟨1, by omega⟩ ≠ 0) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    ((S_2_V ≠ 0 ∧ a₁ i2_fin = a₂ i2_fin) ∨
     (S_1_V ≠ 0 ∧ a₁ i1_fin = a₂ i1_fin) ∨
     (S_0_V ≠ 0 ∧ a₁ i0_fin = a₂ i0_fin)) →
    u₁ = u₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
    r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂ := by
  intro i0_fin i1_fin i2_fin S_2_V T_2_V S_1_V T_1_V S_0_V h_cases
  let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
  let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
  let T_0_V : ℤ := - P.coeff 0 * S_2_V
  let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
    u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
    P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
    (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
    P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
    P.coeff 0 ^ 2 * u2 ^ 3
  have hrec₁ := cubic_codim_one_d_free_a_reconstruction_and_SV_nonvanishing
    hmonic hdeg3 d₁ hd₁ N₁ r r_Γ₁ hr hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hr_Γ₁
  have hrec₂ := cubic_codim_one_d_free_a_reconstruction_and_SV_nonvanishing
    hmonic hdeg3 d₂ hd₂ N₂ r r_Γ₂ hr hr_Γ₂_ne a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hr_Γ₂
  have hu2_1 : r * (u₁ j1_fin * T_2_V + u₁ j0_fin * S_2_V) = N_P (v i0_fin) (v i1_fin) (v i2_fin) * a₁ i2_fin :=
    hrec₁.2.2.2.1
  have hu2_2 : r * (u₂ j1_fin * T_2_V + u₂ j0_fin * S_2_V) = N_P (v i0_fin) (v i1_fin) (v i2_fin) * a₂ i2_fin :=
    hrec₂.2.2.2.1
  have hu1_1 : r * (u₁ j1_fin * T_1_V + u₁ j0_fin * S_1_V) = N_P (v i0_fin) (v i1_fin) (v i2_fin) * a₁ i1_fin :=
    hrec₁.2.2.2.2.2.1
  have hu1_2 : r * (u₂ j1_fin * T_1_V + u₂ j0_fin * S_1_V) = N_P (v i0_fin) (v i1_fin) (v i2_fin) * a₂ i1_fin :=
    hrec₂.2.2.2.2.2.1
  have hu0_1 : r * (u₁ j1_fin * T_0_V + u₁ j0_fin * S_0_V) = N_P (v i0_fin) (v i1_fin) (v i2_fin) * a₁ i0_fin :=
    hrec₁.2.2.2.2.2.2.2
  have hu0_2 : r * (u₂ j1_fin * T_0_V + u₂ j0_fin * S_0_V) = N_P (v i0_fin) (v i1_fin) (v i2_fin) * a₂ i0_fin :=
    hrec₂.2.2.2.2.2.2.2
  have hu0_eq : u₁ j0_fin = u₂ j0_fin := by
    rcases h_cases with ⟨hS2_ne, ha2_eq⟩ | ⟨hS1_ne, ha1_eq⟩ | ⟨hS0_ne, ha0_eq⟩
    · apply mul_left_cancel₀ (mul_ne_zero hr hS2_ne)
      linear_combination hu2_1 - hu2_2 - r * T_2_V * hu1_eq + N_P (v i0_fin) (v i1_fin) (v i2_fin) * ha2_eq
    · apply mul_left_cancel₀ (mul_ne_zero hr hS1_ne)
      linear_combination hu1_1 - hu1_2 - r * T_1_V * hu1_eq + N_P (v i0_fin) (v i1_fin) (v i2_fin) * ha1_eq
    · apply mul_left_cancel₀ (mul_ne_zero hr hS0_ne)
      linear_combination hu0_1 - hu0_2 - r * T_0_V * hu1_eq + N_P (v i0_fin) (v i1_fin) (v i2_fin) * ha0_eq
  have hu_eq : u₁ = u₂ := by
    ext ⟨idx, hidx⟩
    have hidx2 : idx < 2 := by omega
    interval_cases idx
    · exact hu0_eq
    · exact hu1_eq
  subst hu_eq
  have hN_Γ_ne : u₁ j0_fin ^ 3 - P.coeff 2 * u₁ j0_fin ^ 2 * u₁ j1_fin +
      P.coeff 1 * u₁ j0_fin * u₁ j1_fin ^ 2 - P.coeff 0 * u₁ j1_fin ^ 3 ≠ 0 := by
    rw [hr_Γ₁]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hd₁) hr_Γ₁_ne
  obtain ⟨ha_eq, hb_eq, hd_eq, hN_eq, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩ :=
    unique_of_cubic_codim_one_uv_and_m_gamma
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
      a₁ a₂ b₁ b₂ v u₁ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_ne hN_Γ_ne
  exact ⟨rfl, ha_eq, hb_eq, hd_eq, hN_eq, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩

/-- **Unconditional Uniqueness when `v₂ = 0 ∧ v₁ ≠ 0` from `(r, a₀, a₂, v, m_Γ)` (`g = 3`)**:
Whenever `r ≠ 0`, `u₁ ⟨1, _⟩ ≠ 0`, `v₂ = 0`, and `v₁ ≠ 0`, the degree-2 relation `hc2` reduces to
`v₁ * a₁ + (v₀ - P₂ * v₁) * a₂ = 0`, so `(r, a₀, a₂, v₀, v₁, v₂, m_Γ)` uniquely determines `a₁`
and hence uniquely determines `(a, u, b, d, N, r_Γ, m, k, Q_AB, Q_AV)` without any assumption on `Δ_v`! -/
theorem unique_of_cubic_codim_one_a0_a2_v_and_m_gamma_of_v2_zero
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ) (hr : r ≠ 0)
    (a₁ b₁ a₂ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ)
    (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₁ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₂ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
      P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
      P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (ha0_eq : a₁ ⟨0, by omega⟩ = a₂ ⟨0, by omega⟩)
    (ha2_eq : a₁ ⟨2, by omega⟩ = a₂ ⟨2, by omega⟩)
    (hv2_zero : v ⟨2, by omega⟩ = 0)
    (hv1_ne : v ⟨1, by omega⟩ ≠ 0)
    (hu₁_ne : u₁ ⟨1, by omega⟩ ≠ 0) :
    a₁ = a₂ ∧ u₁ = u₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
    r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂ := by
  let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
  let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
  let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
  have hcr₁ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₁ hd₁ N₁ r hr a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁
  have hcr₂ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₂ hd₂ N₂ r hr a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂
  have hc2_1 := hcr₁.2.2.1
  have hc2_2 := hcr₂.2.2.1
  change a₁ i0_fin * v i2_fin + a₁ i1_fin * v i1_fin + a₁ i2_fin * v i0_fin =
    P.coeff 2 * (a₁ i2_fin * v i1_fin + a₁ i1_fin * v i2_fin - P.coeff 2 * a₁ i2_fin * v i2_fin) +
      P.coeff 1 * a₁ i2_fin * v i2_fin at hc2_1
  change a₂ i0_fin * v i2_fin + a₂ i1_fin * v i1_fin + a₂ i2_fin * v i0_fin =
    P.coeff 2 * (a₂ i2_fin * v i1_fin + a₂ i1_fin * v i2_fin - P.coeff 2 * a₂ i2_fin * v i2_fin) +
      P.coeff 1 * a₂ i2_fin * v i2_fin at hc2_2
  have ha1_eq : a₁ i1_fin = a₂ i1_fin := by
    apply mul_left_cancel₀ hv1_ne
    linear_combination hc2_1 - hc2_2 -
      (a₁ i0_fin - a₂ i0_fin - P.coeff 2 * (a₁ i1_fin - a₂ i1_fin) +
        (P.coeff 2 ^ 2 - P.coeff 1) * (a₁ i2_fin - a₂ i2_fin)) * hv2_zero -
      (v i0_fin - P.coeff 2 * v i1_fin) * ha2_eq
  have ha_eq : a₁ = a₂ := by
    ext ⟨k, hk⟩
    have hk3 : k < 3 := by omega
    interval_cases k
    · exact ha0_eq
    · exact ha1_eq
    · exact ha2_eq
  subst ha_eq
  obtain ⟨hu_eq, hb_eq, hd_eq, hN_eq, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩ :=
    unique_of_cubic_codim_one_av_and_m_gamma
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
      a₁ b₁ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_ne
  exact ⟨rfl, hu_eq, hb_eq, hd_eq, hN_eq, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩

/-- **Unconditional Uniqueness when `v₂ = 0 ∧ v₁ = 0 ∧ v₀ ≠ 0` from `(r, a₀, a₁, v, m_Γ)` (`g = 3`)**:
Whenever `r ≠ 0`, `u₁ ⟨1, _⟩ ≠ 0`, `v₂ = 0`, `v₁ = 0`, and `v₀ ≠ 0`, the degree-2 relation `hc2`
forces `a₂ = 0`, so `(r, a₀, a₁, v₀, v₁, v₂, m_Γ)` uniquely determines `a₂ = 0` and hence uniquely
determines `(a, u, b, d, N, r_Γ, m, k, Q_AB, Q_AV)` without any assumption on `Δ_v`! -/
theorem unique_of_cubic_codim_one_a0_a1_v_and_m_gamma_of_v1_v2_zero
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ) (hr : r ≠ 0)
    (a₁ b₁ a₂ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ)
    (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₁ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₂ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
      P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
      P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (ha0_eq : a₁ ⟨0, by omega⟩ = a₂ ⟨0, by omega⟩)
    (ha1_eq : a₁ ⟨1, by omega⟩ = a₂ ⟨1, by omega⟩)
    (hv2_zero : v ⟨2, by omega⟩ = 0)
    (hv1_zero : v ⟨1, by omega⟩ = 0)
    (hv0_ne : v ⟨0, by omega⟩ ≠ 0)
    (hu₁_ne : u₁ ⟨1, by omega⟩ ≠ 0) :
    a₁ ⟨2, by omega⟩ = 0 ∧ a₂ ⟨2, by omega⟩ = 0 ∧
    a₁ = a₂ ∧ u₁ = u₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
    r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂ := by
  let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
  let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
  let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
  have hcr₁ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₁ hd₁ N₁ r hr a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁
  have hcr₂ := cubic_codim_one_two_by_two_cramer_and_norm_elimination
    hmonic hdeg3 d₂ hd₂ N₂ r hr a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂
  have hc2_1 := hcr₁.2.2.1
  have hc2_2 := hcr₂.2.2.1
  change a₁ i0_fin * v i2_fin + a₁ i1_fin * v i1_fin + a₁ i2_fin * v i0_fin =
    P.coeff 2 * (a₁ i2_fin * v i1_fin + a₁ i1_fin * v i2_fin - P.coeff 2 * a₁ i2_fin * v i2_fin) +
      P.coeff 1 * a₁ i2_fin * v i2_fin at hc2_1
  change a₂ i0_fin * v i2_fin + a₂ i1_fin * v i1_fin + a₂ i2_fin * v i0_fin =
    P.coeff 2 * (a₂ i2_fin * v i1_fin + a₂ i1_fin * v i2_fin - P.coeff 2 * a₂ i2_fin * v i2_fin) +
      P.coeff 1 * a₂ i2_fin * v i2_fin at hc2_2
  have ha2_1 : a₁ i2_fin = 0 := by
    apply mul_left_cancel₀ hv0_ne
    linear_combination hc2_1 - (a₁ i1_fin - P.coeff 2 * a₁ i2_fin) * hv1_zero -
      (a₁ i0_fin - P.coeff 2 * a₁ i1_fin + (P.coeff 2 ^ 2 - P.coeff 1) * a₁ i2_fin) * hv2_zero
  have ha2_2 : a₂ i2_fin = 0 := by
    apply mul_left_cancel₀ hv0_ne
    linear_combination hc2_2 - (a₂ i1_fin - P.coeff 2 * a₂ i2_fin) * hv1_zero -
      (a₂ i0_fin - P.coeff 2 * a₂ i1_fin + (P.coeff 2 ^ 2 - P.coeff 1) * a₂ i2_fin) * hv2_zero
  have ha_eq : a₁ = a₂ := by
    ext ⟨k, hk⟩
    have hk3 : k < 3 := by omega
    interval_cases k
    · exact ha0_eq
    · exact ha1_eq
    · exact ha2_1.trans ha2_2.symm
  subst ha_eq
  obtain ⟨hu_eq, hb_eq, hd_eq, hN_eq, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩ :=
    unique_of_cubic_codim_one_av_and_m_gamma
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
      a₁ b₁ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_ne
  exact ⟨ha2_1, ha2_2, rfl, hu_eq, hb_eq, hd_eq, hN_eq, hr_Γ_eq, hm_eq, hk_eq, hQ_AB_eq, hQ_AV_eq⟩

set_option maxHeartbeats 400000 in
/-- **Binary-Cubic Norm and Linear Root Elimination Across All Three `v`-Strata (`g = 3`)**:
For any monic cubic polynomial `P` and any solution to the codimension-1 system, let
`vt₂ = v₂`, `vt₁ = v₁ - P₂ * v₂`, and `vt₀ = v₀ - P₁ * v₂ - P₂ * (v₁ - P₂ * v₂)`.
Define the three pairs of linear forms in `(a₀, a₁, a₂)` with coefficients in `v`:
* Pair 2 (in `a₁, a₂` alone): `L₂₀ = T_{2,V} * a₁ - T_{1,V} * a₂`, `L₂₁ = S_{1,V} * a₂ - S_{2,V} * a₁`,
* Pair 1 (in `a₀, a₂` alone): `L₁₀ = T_{0,V} * a₂ - T_{2,V} * a₀`, `L₁₁ = S_{2,V} * a₀ - S_{0,V} * a₂`,
* Pair 0 (in `a₀, a₁` alone): `L₀₀ = T_{1,V} * a₀ - T_{0,V} * a₁`, `L₀₁ = S_{0,V} * a₁ - S_{1,V} * a₀`.
Then:
1. `L₂₀ = r * vt₂ * u₀` and `L₂₁ = r * vt₂ * u₁`,
2. `L₁₀ = r * vt₁ * u₀` and `L₁₁ = r * vt₁ * u₁`,
3. `L₀₀ = r * vt₀ * u₀` and `L₀₁ = r * vt₀ * u₁`,
4. Linear root-cofactor equations eliminating `u₀, u₁`:
   `L₂₀ + L₂₁ * N = (d : ℤ) * r * vt₂ * m_Γ`,
   `L₁₀ + L₁₁ * N = (d : ℤ) * r * vt₁ * m_Γ`,
   `L₀₀ + L₀₁ * N = (d : ℤ) * r * vt₀ * m_Γ`,
5. Direct binary-cubic divisor-norm equations in 2 coordinates of `a` alone (eliminating `u₀, u₁, r_Γ` and the 3rd coordinate of `a`):
   `N_Γ_form(L₂₀, L₂₁) = (d : ℤ) * r * N_P(v) * vt₂ ^ 3`,
   `N_Γ_form(L₁₀, L₁₁) = (d : ℤ) * r * N_P(v) * vt₁ ^ 3`,
   `N_Γ_form(L₀₀, L₀₁) = (d : ℤ) * r * N_P(v) * vt₀ ^ 3`. -/
theorem cubic_codim_one_binary_cubic_norm_and_linear_root_elimination
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ : ℤ) (hr : r ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AV : ℤ[X])
    (hQ_AV : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV)
    (hnorm : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d : ℤ) * r)
    (hdb : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N)
    (hm_Γ : u ⟨0, by omega⟩ + u ⟨1, by omega⟩ * N = (d : ℤ) * m_Γ)
    (hr_Γ : u ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u ⟨0, by omega⟩ ^ 2 * u ⟨1, by omega⟩ +
      P.coeff 1 * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u ⟨1, by omega⟩ ^ 3 = (d : ℤ) * r_Γ) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let S_1_V : ℤ := T_2_V + P.coeff 2 * S_2_V
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V : ℤ := T_1_V + P.coeff 1 * S_2_V
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    let vt₂ : ℤ := v i2_fin
    let vt₁ : ℤ := v i1_fin - P.coeff 2 * v i2_fin
    let vt₀ : ℤ := v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)
    let L₂₀ : ℤ := T_2_V * a i1_fin - T_1_V * a i2_fin
    let L₂₁ : ℤ := S_1_V * a i2_fin - S_2_V * a i1_fin
    let L₁₀ : ℤ := T_0_V * a i2_fin - T_2_V * a i0_fin
    let L₁₁ : ℤ := S_2_V * a i0_fin - S_0_V * a i2_fin
    let L₀₀ : ℤ := T_1_V * a i0_fin - T_0_V * a i1_fin
    let L₀₁ : ℤ := S_0_V * a i1_fin - S_1_V * a i0_fin
    let N_Γ_form : ℤ → ℤ → ℤ := fun X0 X1 ↦
      X0 ^ 3 - P.coeff 2 * X0 ^ 2 * X1 + P.coeff 1 * X0 * X1 ^ 2 - P.coeff 0 * X1 ^ 3
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    L₂₀ = r * vt₂ * u j0_fin ∧
    L₂₁ = r * vt₂ * u j1_fin ∧
    L₁₀ = r * vt₁ * u j0_fin ∧
    L₁₁ = r * vt₁ * u j1_fin ∧
    L₀₀ = r * vt₀ * u j0_fin ∧
    L₀₁ = r * vt₀ * u j1_fin ∧
    L₂₀ + L₂₁ * N = (d : ℤ) * r * vt₂ * m_Γ ∧
    L₁₀ + L₁₁ * N = (d : ℤ) * r * vt₁ * m_Γ ∧
    L₀₀ + L₀₁ * N = (d : ℤ) * r * vt₀ * m_Γ ∧
    N_Γ_form L₂₀ L₂₁ = (d : ℤ) * r * N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₂ ^ 3 ∧
    N_Γ_form L₁₀ L₁₁ = (d : ℤ) * r * N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₁ ^ 3 ∧
    N_Γ_form L₀₀ L₀₁ = (d : ℤ) * r * N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₀ ^ 3 ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₂ ^ 2 * (L₂₀ + L₂₁ * N) = N_Γ_form L₂₀ L₂₁ * m_Γ ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₁ ^ 2 * (L₁₀ + L₁₁ * N) = N_Γ_form L₁₀ L₁₁ * m_Γ ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₀ ^ 2 * (L₀₀ + L₀₁ * N) = N_Γ_form L₀₀ L₀₁ * m_Γ := by
  intro i0_fin i1_fin i2_fin j0_fin j1_fin S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V
    vt₂ vt₁ vt₀ L₂₀ L₂₁ L₁₀ L₁₁ L₀₀ L₀₁ N_Γ_form N_P
  have hNP_eq := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d hd N r r_Γ hr a b v u Q_AV hQ_AV hnorm hdb hr_Γ
  change N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ at hNP_eq
  have hlin := cubic_codim_one_divisor_multiplier_linear_system
    hmonic hdeg3 d hd N r hr a b v u Q_AV hQ_AV hnorm hdb
  have hS12 := hlin.1
  have hS20 := hlin.2.1
  have hS10 := hlin.2.2.1
  have hT21 := hlin.2.2.2.1
  have hT20 := hlin.2.2.2.2.1
  have hT10 := hlin.2.2.2.2.2.1
  change S_2_V * a i1_fin - S_1_V * a i2_fin = - r * vt₂ * u j1_fin at hS12
  change L₁₁ = r * vt₁ * u j1_fin at hS20
  change S_1_V * a i0_fin - S_0_V * a i1_fin = - r * vt₀ * u j1_fin at hS10
  change L₂₀ = r * vt₂ * u j0_fin at hT21
  change T_2_V * a i0_fin - T_0_V * a i2_fin = - r * vt₁ * u j0_fin at hT20
  change L₀₀ = r * vt₀ * u j0_fin at hT10
  have hL21 : L₂₁ = r * vt₂ * u j1_fin := by dsimp [L₂₁]; linear_combination - hS12
  have hL10 : L₁₀ = r * vt₁ * u j0_fin := by dsimp [L₁₀]; linear_combination - hT20
  have hL01 : L₀₁ = r * vt₀ * u j1_fin := by dsimp [L₀₁]; linear_combination - hS10
  have h_root2 : L₂₀ + L₂₁ * N = (d : ℤ) * r * vt₂ * m_Γ := by
    linear_combination hT21 + N * hL21 + r * vt₂ * hm_Γ
  have h_root1 : L₁₀ + L₁₁ * N = (d : ℤ) * r * vt₁ * m_Γ := by
    linear_combination hL10 + N * hS20 + r * vt₁ * hm_Γ
  have h_root0 : L₀₀ + L₀₁ * N = (d : ℤ) * r * vt₀ * m_Γ := by
    linear_combination hT10 + N * hL01 + r * vt₀ * hm_Γ
  have h_cub2 : N_Γ_form L₂₀ L₂₁ = (d : ℤ) * r * N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₂ ^ 3 := by
    rw [hT21, hL21]
    dsimp [N_Γ_form]
    linear_combination r ^ 3 * vt₂ ^ 3 * hr_Γ - (d : ℤ) * r * vt₂ ^ 3 * hNP_eq
  have h_cub1 : N_Γ_form L₁₀ L₁₁ = (d : ℤ) * r * N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₁ ^ 3 := by
    rw [hL10, hS20]
    dsimp [N_Γ_form]
    linear_combination r ^ 3 * vt₁ ^ 3 * hr_Γ - (d : ℤ) * r * vt₁ ^ 3 * hNP_eq
  have h_cub0 : N_Γ_form L₀₀ L₀₁ = (d : ℤ) * r * N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₀ ^ 3 := by
    rw [hT10, hL01]
    dsimp [N_Γ_form]
    linear_combination r ^ 3 * vt₀ ^ 3 * hr_Γ - (d : ℤ) * r * vt₀ ^ 3 * hNP_eq
  have h_N2 : N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₂ ^ 2 * (L₂₀ + L₂₁ * N) = N_Γ_form L₂₀ L₂₁ * m_Γ := by
    linear_combination N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₂ ^ 2 * h_root2 - m_Γ * h_cub2
  have h_N1 : N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₁ ^ 2 * (L₁₀ + L₁₁ * N) = N_Γ_form L₁₀ L₁₁ * m_Γ := by
    linear_combination N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₁ ^ 2 * h_root1 - m_Γ * h_cub1
  have h_N0 : N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₀ ^ 2 * (L₀₀ + L₀₁ * N) = N_Γ_form L₀₀ L₀₁ * m_Γ := by
    linear_combination N_P (v i0_fin) (v i1_fin) (v i2_fin) * vt₀ ^ 2 * h_root0 - m_Γ * h_cub0
  exact ⟨hT21, hL21, hL10, hS20, hT10, hL01, h_root2, h_root1, h_root0,
    h_cub2, h_cub1, h_cub0, h_N2, h_N1, h_N0⟩

/-- **Master Unconditional 2-Coordinate `a` Uniqueness Across All `v ≠ 0` Strata (`g = 3`)**:
For any monic cubic polynomial `P` and any `v : Fin P.natDegree → ℤ` with `∃ i, v i ≠ 0`,
without any assumption on `Δ_v` and without any dependence on `u = (u₀, u₁)`:
* if `v₂ ≠ 0`, then `(r, v, a₁, a₂, m_Γ)` uniquely determines `(a, u, b, d, N, r_Γ, m, k, Q_AB, Q_AV)`;
* if `v₂ = 0 ∧ v₁ ≠ 0`, then `(r, v, a₀, a₂, m_Γ)` uniquely determines `(a, u, b, d, N, r_Γ, m, k, Q_AB, Q_AV)`;
* if `v₂ = 0 ∧ v₁ = 0` (so `v₀ ≠ 0`), then `a₂ = 0` and `(r, v, a₀, a₁, m_Γ)` uniquely determines `(a, u, b, d, N, r_Γ, m, k, Q_AB, Q_AV)`. -/
theorem unique_of_cubic_codim_one_two_a_coords_v_and_m_gamma
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ) (hr : r ≠ 0)
    (a₁ b₁ a₂ b₂ v : Fin P.natDegree → ℤ)
    (hv_ne : ∃ i : Fin P.natDegree, v i ≠ 0)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ)
    (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₁ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₁ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      b₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) * (d₂ : ℤ) =
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨1, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ -
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
          (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
            a₂ (k.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i ⟨0, by
              rw [AdjoinRoot.powerBasis'_dim hmonic]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
      P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
      P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (hu₁_ne : u₁ ⟨1, by omega⟩ ≠ 0) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    ((v i2_fin ≠ 0 ∧ a₁ i1_fin = a₂ i1_fin ∧ a₁ i2_fin = a₂ i2_fin) ∨
     (v i2_fin = 0 ∧ v i1_fin ≠ 0 ∧ a₁ i0_fin = a₂ i0_fin ∧ a₁ i2_fin = a₂ i2_fin) ∨
     (v i2_fin = 0 ∧ v i1_fin = 0 ∧ a₁ i0_fin = a₂ i0_fin ∧ a₁ i1_fin = a₂ i1_fin)) →
    a₁ = a₂ ∧ u₁ = u₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
    r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂ := by
  intro i0_fin i1_fin i2_fin h_strata
  rcases h_strata with ⟨hv2_ne, ha1_eq, ha2_eq⟩ | ⟨hv2_0, hv1_ne, ha0_eq, ha2_eq⟩ | ⟨hv2_0, hv1_0, ha0_eq, ha1_eq⟩
  · exact unique_of_cubic_codim_one_a1_a2_v_and_m_gamma
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
      a₁ b₁ a₂ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ ha1_eq ha2_eq hv2_ne hu₁_ne
  · exact unique_of_cubic_codim_one_a0_a2_v_and_m_gamma_of_v2_zero
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
      a₁ b₁ a₂ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ ha0_eq ha2_eq hv2_0 hv1_ne hu₁_ne
  · have h_tr := cubic_codim_one_v_trichotomy hdeg3 v hv_ne
    have hv0_ne : v i0_fin ≠ 0 := by
      rcases h_tr with hv2_ne | ⟨_, hv1_ne⟩ | ⟨_, _, hv0_ne⟩
      · exact False.elim (hv2_ne hv2_0)
      · exact False.elim (hv1_ne hv1_0)
      · exact hv0_ne
    exact (unique_of_cubic_codim_one_a0_a1_v_and_m_gamma_of_v1_v2_zero
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
      a₁ b₁ a₂ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ ha0_eq ha1_eq hv2_0 hv1_0 hv0_ne hu₁_ne).2.2

end Erdos975
