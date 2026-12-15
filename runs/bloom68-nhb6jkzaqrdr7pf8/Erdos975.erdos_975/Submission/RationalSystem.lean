import Submission.HigherDegree

/-!
# Explicit Rational Parameterization of `(d, N, a₀, a₁, a₂)` by `(r, v, u, m_Γ)` with Common Denominator `N_P(v)`
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975

/-- **Explicit 5-Equation Rational Reconstruction of `(d, N, a₀, a₁, a₂)` with Common Denominator `N_P(v)` (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`) and any solution to the codimension-1
system, the non-zero norm form `N_P(v₀, v₁, v₂) = r ^ 2 * r_Γ ≠ 0` serves as a universal common
denominator expressing `d`, `u₀ + u₁ * N`, and `(a₀, a₁, a₂)` directly as polynomials in
`(r, v₀, v₁, v₂, u₀, u₁, m_Γ)` without `r_Γ`:
1. `(d : ℤ) * N_P(v₀, v₁, v₂) = r ^ 2 * N_Γ(u₀, u₁)`,
2. `N_P(v₀, v₁, v₂) * (u₀ + u₁ * N) = r ^ 2 * N_Γ(u₀, u₁) * m_Γ`,
3. `N_P(v₀, v₁, v₂) * u₁ * N = r ^ 2 * N_Γ(u₀, u₁) * m_Γ - N_P(v₀, v₁, v₂) * u₀`,
4. `N_P(v₀, v₁, v₂) * a₂ = r * (u₁ * T_{2,V} + u₀ * S_{2,V})`,
5. `N_P(v₀, v₁, v₂) * a₁ = r * (u₁ * T_{1,V} + u₀ * S_{1,V})`,
6. `N_P(v₀, v₁, v₂) * a₀ = r * (u₁ * T_{0,V} + u₀ * S_{0,V})`,
7. `N_P(v₀, v₁, v₂) ≠ 0` whenever `r ≠ 0` and `r_Γ ≠ 0`. -/
theorem cubic_codim_one_explicit_uv_m_gamma_rational_system
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ : ℤ) (hr : r ≠ 0) (hr_Γ_ne : r_Γ ≠ 0)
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
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    N_P (v i0_fin) (v i1_fin) (v i2_fin) ≠ 0 ∧
    (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * N_Γ ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * (u j0_fin + u j1_fin * N) = r ^ 2 * N_Γ * m_Γ ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * N =
      r ^ 2 * N_Γ * m_Γ - N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j0_fin ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i2_fin = r * (u j1_fin * T_2_V + u j0_fin * S_2_V) ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i1_fin = r * (u j1_fin * T_1_V + u j0_fin * S_1_V) ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i0_fin = r * (u j1_fin * T_0_V + u j0_fin * S_0_V) := by
  intro i0_fin i1_fin i2_fin j0_fin j1_fin S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V N_Γ N_P
  have hNP_eq := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d hd N r r_Γ hr a b v u Q_AV hQ_AV hnorm hdb hr_Γ
  change N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ at hNP_eq
  have hNP_ne : N_P (v i0_fin) (v i1_fin) (v i2_fin) ≠ 0 := by
    rw [hNP_eq]
    exact mul_ne_zero (pow_ne_zero 2 hr) hr_Γ_ne
  have hd_NP : (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * N_Γ := by
    linear_combination (d : ℤ) * hNP_eq - r ^ 2 * hr_Γ
  have h_uN : N_P (v i0_fin) (v i1_fin) (v i2_fin) * (u j0_fin + u j1_fin * N) = r ^ 2 * N_Γ * m_Γ := by
    linear_combination N_P (v i0_fin) (v i1_fin) (v i2_fin) * hm_Γ + m_Γ * hd_NP
  have h_N : N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * N =
      r ^ 2 * N_Γ * m_Γ - N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j0_fin := by
    linear_combination h_uN
  have hrec := cubic_codim_one_d_free_a_reconstruction_and_SV_nonvanishing
    hmonic hdeg3 d hd N r r_Γ hr hr_Γ_ne a b v u Q_AV hQ_AV hnorm hdb hr_Γ
  exact ⟨hNP_ne, hd_NP, h_uN, h_N, hrec.2.2.2.1.symm, hrec.2.2.2.2.2.1.symm, hrec.2.2.2.2.2.2.2.symm⟩

/-- **Complete Explicit Polynomial Reconstruction of `(d, N, a₀, a₁, a₂, b₀, b₁, b₂, m, k)` over the Universal Denominator `N_P(v)` (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`) and any solution to the codimension-1
system, the non-zero norm form `N_P(v₀, v₁, v₂) = r ^ 2 * r_Γ ≠ 0` expresses every coordinate of
`(d, N, a₀, a₁, a₂, b₀, b₁, b₂, m, k)` and every cofactor `(S₂, T₂, S₁, T₁, S₀)` of `M_A` as an
explicit polynomial in `(r, v₀, v₁, v₂, u₀, u₁, m_Γ)` without `r_Γ`:
1. `N_P(v) * S₂ = r ^ 2 * V_Γ`, `N_P(v) * T₂ = r ^ 2 * W_Γ`,
   `N_P(v) * S₁ = r ^ 2 * (W_Γ + P.coeff 2 * V_Γ)`, `N_P(v) * T₁ = r ^ 2 * U_Γ`,
   `N_P(v) * S₀ = r ^ 2 * (U_Γ + P.coeff 1 * V_Γ)`,
2. `N_P(v) * u₁ * b₂ = N_P(v) * v₂ - r ^ 2 * m_Γ * V_Γ`,
3. `N_P(v) * u₁ * b₁ = N_P(v) * v₁ - r ^ 2 * m_Γ * (W_Γ + P.coeff 2 * V_Γ)`,
4. `N_P(v) * u₁ * b₀ = N_P(v) * v₀ - r ^ 2 * m_Γ * (U_Γ + P.coeff 1 * V_Γ)`,
5. `r ^ 2 * N_P(v) ^ 2 * u₁ ^ 3 * m = N_P(v) ^ 2 * (r ^ 2 * m_Γ * (3 * u₀ ^ 2 - 2 * P.coeff 2 * u₀ * u₁ + P.coeff 1 * u₁ ^ 2) - N_P(v)) - r ^ 4 * N_P(v) * N_Γ * m_Γ ^ 2 * (3 * u₀ - P.coeff 2 * u₁) + r ^ 6 * N_Γ ^ 2 * m_Γ ^ 3`,
6. `r * N_P(v) ^ 2 * u₁ ^ 2 * k = B₁_Γ * (B₁_Γ - P.coeff 2 * B₂_Γ) - B₂_Γ * (B₀_Γ - P.coeff 1 * B₂_Γ)`,
   where `B_i_Γ = N_P(v) * u₁ * b_i`. -/
theorem cubic_codim_one_complete_rational_reconstruction
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ m k : ℤ) (hr : r ≠ 0) (hr_Γ_ne : r_Γ ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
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
      P.coeff 1 * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u ⟨1, by omega⟩ ^ 3 = (d : ℤ) * r_Γ)
    (hm : N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m)
    (hk : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ * N + a ⟨2, by omega⟩ * N ^ 2 = (d : ℤ) * k) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2 : ℤ := a i1_fin * (a i1_fin - P.coeff 2 * a i2_fin) -
      a i2_fin * (a i0_fin - P.coeff 1 * a i2_fin)
    let T_2 : ℤ := a i0_fin * (a i2_fin * P.coeff 2 - a i1_fin) -
      P.coeff 0 * a i2_fin ^ 2
    let S_1 : ℤ := T_2 + P.coeff 2 * S_2
    let T_1 : ℤ := a i0_fin * (a i0_fin - P.coeff 1 * a i2_fin - P.coeff 2 * (a i1_fin - P.coeff 2 * a i2_fin)) -
      a i2_fin * (- P.coeff 0 * (a i1_fin - P.coeff 2 * a i2_fin))
    let S_0 : ℤ := T_1 + P.coeff 1 * S_2
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    let V_Γ : ℤ := u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin +
      u j1_fin ^ 2 * v i0_fin
    let W_Γ : ℤ := (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * v i2_fin +
      u j0_fin ^ 2 * v i1_fin - u j0_fin * u j1_fin * v i0_fin
    let U_Γ : ℤ := - u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i1_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin
    let B_2_Γ : ℤ := N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i2_fin - r ^ 2 * m_Γ * V_Γ
    let B_1_Γ : ℤ := N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i1_fin - r ^ 2 * m_Γ * (W_Γ + P.coeff 2 * V_Γ)
    let B_0_Γ : ℤ := N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i0_fin - r ^ 2 * m_Γ * (U_Γ + P.coeff 1 * V_Γ)
    N_P (v i0_fin) (v i1_fin) (v i2_fin) ≠ 0 ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * S_2 = r ^ 2 * V_Γ ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * T_2 = r ^ 2 * W_Γ ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * S_1 = r ^ 2 * (W_Γ + P.coeff 2 * V_Γ) ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * T_1 = r ^ 2 * U_Γ ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * S_0 = r ^ 2 * (U_Γ + P.coeff 1 * V_Γ) ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * b i2_fin = B_2_Γ ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * b i1_fin = B_1_Γ ∧
    N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * b i0_fin = B_0_Γ ∧
    r ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * u j1_fin ^ 3 * m =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 *
        (r ^ 2 * m_Γ * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) -
          N_P (v i0_fin) (v i1_fin) (v i2_fin)) -
      r ^ 4 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * N_Γ * m_Γ ^ 2 * (3 * u j0_fin - P.coeff 2 * u j1_fin) +
      r ^ 6 * N_Γ ^ 2 * m_Γ ^ 3 ∧
    r * N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * u j1_fin ^ 2 * k =
      B_1_Γ * (B_1_Γ - P.coeff 2 * B_2_Γ) - B_2_Γ * (B_0_Γ - P.coeff 1 * B_2_Γ) := by
  intro i0_fin i1_fin i2_fin j0_fin j1_fin S_2 T_2 S_1 T_1 S_0 N_Γ N_P V_Γ W_Γ U_Γ B_2_Γ B_1_Γ B_0_Γ
  have hexp := cubic_codim_one_explicit_uv_m_gamma_rational_system
    hmonic hdeg3 d hd N r m_Γ r_Γ hr hr_Γ_ne a b v u Q_AV hQ_AV hnorm hdb hm_Γ hr_Γ
  have hNP_ne : N_P (v i0_fin) (v i1_fin) (v i2_fin) ≠ 0 := hexp.1
  have hd_NP : (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * N_Γ := hexp.2.1
  have hcof := cubic_codim_one_cofactor_m_gamma_r_gamma_system
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm hdb hm_Γ hr_Γ hm hk
  have hNP_eq : N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ := hcof.1
  have hS2_rΓ : r_Γ * S_2 = V_Γ := hcof.2.2.2.2.2.1
  have hT2_rΓ : r_Γ * T_2 = W_Γ := hcof.2.2.2.2.2.2.1
  have hS1_rΓ : r_Γ * S_1 = W_Γ + P.coeff 2 * V_Γ := hcof.2.2.2.2.2.2.2.1
  have hT1_rΓ : r_Γ * T_1 = U_Γ := hcof.2.2.2.2.2.2.2.2.1
  have hS0_rΓ : r_Γ * S_0 = U_Γ + P.coeff 1 * V_Γ := hcof.2.2.2.2.2.2.2.2.2.1
  have hb2_rΓ : m_Γ * V_Γ = r_Γ * (v i2_fin - u j1_fin * b i2_fin) :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb1_rΓ : m_Γ * (W_Γ + P.coeff 2 * V_Γ) = r_Γ * (v i1_fin - u j1_fin * b i1_fin) :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb0_rΓ : m_Γ * (U_Γ + P.coeff 1 * V_Γ) = r_Γ * (v i0_fin - u j1_fin * b i0_fin) :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk_dual : (b i1_fin * (b i1_fin - P.coeff 2 * b i2_fin) -
      b i2_fin * (b i0_fin - P.coeff 1 * b i2_fin)) = r * k :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm_u1 : u j1_fin ^ 3 * m + r_Γ =
      m_Γ * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) -
      (d : ℤ) * m_Γ ^ 2 * (3 * u j0_fin - P.coeff 2 * u j1_fin) + (d : ℤ) ^ 2 * m_Γ ^ 3 :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS2_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * S_2 = r ^ 2 * V_Γ := by
    linear_combination S_2 * hNP_eq + r ^ 2 * hS2_rΓ
  have hT2_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * T_2 = r ^ 2 * W_Γ := by
    linear_combination T_2 * hNP_eq + r ^ 2 * hT2_rΓ
  have hS1_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * S_1 = r ^ 2 * (W_Γ + P.coeff 2 * V_Γ) := by
    linear_combination S_1 * hNP_eq + r ^ 2 * hS1_rΓ
  have hT1_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * T_1 = r ^ 2 * U_Γ := by
    linear_combination T_1 * hNP_eq + r ^ 2 * hT1_rΓ
  have hS0_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * S_0 = r ^ 2 * (U_Γ + P.coeff 1 * V_Γ) := by
    linear_combination S_0 * hNP_eq + r ^ 2 * hS0_rΓ
  have hb2_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * b i2_fin = B_2_Γ := by
    change N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * b i2_fin =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i2_fin - r ^ 2 * m_Γ * V_Γ
    linear_combination (u j1_fin * b i2_fin - v i2_fin) * hNP_eq + r ^ 2 * hb2_rΓ
  have hb1_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * b i1_fin = B_1_Γ := by
    change N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * b i1_fin =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i1_fin - r ^ 2 * m_Γ * (W_Γ + P.coeff 2 * V_Γ)
    linear_combination (u j1_fin * b i1_fin - v i1_fin) * hNP_eq + r ^ 2 * hb1_rΓ
  have hb0_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * b i0_fin = B_0_Γ := by
    change N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * b i0_fin =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i0_fin - r ^ 2 * m_Γ * (U_Γ + P.coeff 1 * V_Γ)
    linear_combination (u j1_fin * b i0_fin - v i0_fin) * hNP_eq + r ^ 2 * hb0_rΓ
  have hm_NP : r ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * u j1_fin ^ 3 * m =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 *
        (r ^ 2 * m_Γ * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) -
          N_P (v i0_fin) (v i1_fin) (v i2_fin)) -
      r ^ 4 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * N_Γ * m_Γ ^ 2 * (3 * u j0_fin - P.coeff 2 * u j1_fin) +
      r ^ 6 * N_Γ ^ 2 * m_Γ ^ 3 := by
     revert hd_NP hNP_eq
     generalize N_P (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
     generalize N_Γ = NΓ_v
     intro hd_NP hNP_eq
     linear_combination
       r ^ 2 * NP_v ^ 2 * hm_u1 +
       NP_v ^ 2 * hNP_eq -
       r ^ 2 * m_Γ ^ 2 * (3 * u j0_fin - P.coeff 2 * u j1_fin) * NP_v * hd_NP +
       r ^ 2 * m_Γ ^ 3 * ((d : ℤ) * NP_v + r ^ 2 * NΓ_v) * hd_NP
  have hk_NP : r * N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * u j1_fin ^ 2 * k =
      B_1_Γ * (B_1_Γ - P.coeff 2 * B_2_Γ) - B_2_Γ * (B_0_Γ - P.coeff 1 * B_2_Γ) := by
     revert hb2_NP hb1_NP hb0_NP
     generalize B_2_Γ = B2_v
     generalize B_1_Γ = B1_v
     generalize B_0_Γ = B0_v
     generalize N_P (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
     intro hb2_NP hb1_NP hb0_NP
     linear_combination
       - NP_v ^ 2 * u j1_fin ^ 2 * hk_dual +
       (NP_v * u j1_fin * b i1_fin + B1_v - P.coeff 2 * B2_v) * hb1_NP -
       (P.coeff 2 * NP_v * u j1_fin * b i1_fin + B0_v -
         P.coeff 1 * (NP_v * u j1_fin * b i2_fin + B2_v)) * hb2_NP -
       NP_v * u j1_fin * b i2_fin * hb0_NP
  exact ⟨hNP_ne, hS2_NP, hT2_NP, hS1_NP, hT1_NP, hS0_NP, hb2_NP, hb1_NP, hb0_NP, hm_NP, hk_NP⟩

/-- **Pure `(r, v, u, m_Γ)` Quadratic and Cubic Compatibility System Eliminating All Auxiliary Variables `(d, N, a, b, r_Γ, m, k)` (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`) and any solution to the codimension-1
system, eliminating `(d, N, a₀, a₁, a₂, b₀, b₁, b₂, r_Γ, m, k)` over the universal non-zero
denominator `N_P(v₀, v₁, v₂) ≠ 0` yields three direct compatibility equations in
`(r, v₀, v₁, v₂, u₀, u₁, m_Γ)` alone:
1. **Dual-adjugate quadratic compatibility (eliminating `b` and `k`)**:
   `N_Γ * A₂_Γ * B₂_Γ ^ 2 - N_P(v) * u₁ * (2 * W_Γ * A₂_Γ + V_Γ * A₁_Γ) * B₂_Γ + N_P(v) ^ 2 * u₁ ^ 2 * A₂_Γ ^ 2 = V_Γ ^ 2 * (B₁_Γ * (B₁_Γ - P.coeff 2 * B₂_Γ) - B₂_Γ * (B₀_Γ - P.coeff 1 * B₂_Γ))`,
2. **Evaluation quadratic compatibility (eliminating `a, b, N, k`)**:
   `N_Γ * (B₁_Γ * (B₁_Γ - P.coeff 2 * B₂_Γ) - B₂_Γ * (B₀_Γ - P.coeff 1 * B₂_Γ)) = A₀_Γ * N_P(v) ^ 2 * u₁ ^ 2 + A₁_Γ * N_P(v) * u₁ * N_num + A₂_Γ * N_num ^ 2`,
   where `N_num = r ^ 2 * N_Γ * m_Γ - N_P(v) * u₀`,
3. **Single-coordinate cubic compatibility in `B₂_Γ` (eliminating `b₂` and `m`)**:
   `V_Γ ^ 3 * M_Γ = N_P(v) ^ 3 * u₁ ^ 3 * ((W_Γ + P.coeff 2 * V_Γ) * A₂_Γ - V_Γ * A₁_Γ) - N_P(v) ^ 2 * u₁ ^ 2 * B₂_Γ * (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) + N_P(v) * u₁ * N_Γ * B₂_Γ ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) - N_Γ ^ 2 * B₂_Γ ^ 3`. -/
theorem cubic_codim_one_pure_uv_m_gamma_compatibility_system
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ m k : ℤ) (hr : r ≠ 0) (hr_Γ_ne : r_Γ ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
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
      P.coeff 1 * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u ⟨1, by omega⟩ ^ 3 = (d : ℤ) * r_Γ)
    (hm : N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m)
    (hk : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ * N + a ⟨2, by omega⟩ * N ^ 2 = (d : ℤ) * k) :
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
    let A_2_Γ : ℤ := u j1_fin * T_2_V + u j0_fin * S_2_V
    let A_1_Γ : ℤ := u j1_fin * T_1_V + u j0_fin * S_1_V
    let A_0_Γ : ℤ := u j1_fin * T_0_V + u j0_fin * S_0_V
    let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    let V_Γ : ℤ := u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin +
      u j1_fin ^ 2 * v i0_fin
    let W_Γ : ℤ := (- P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * v i2_fin +
      u j0_fin ^ 2 * v i1_fin - u j0_fin * u j1_fin * v i0_fin
    let U_Γ : ℤ := - u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin +
      u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i1_fin +
      u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin
    let B_2_Γ : ℤ := N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i2_fin - r ^ 2 * m_Γ * V_Γ
    let B_1_Γ : ℤ := N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i1_fin - r ^ 2 * m_Γ * (W_Γ + P.coeff 2 * V_Γ)
    let B_0_Γ : ℤ := N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i0_fin - r ^ 2 * m_Γ * (U_Γ + P.coeff 1 * V_Γ)
    let N_num : ℤ := r ^ 2 * N_Γ * m_Γ - N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j0_fin
    let M_Γ : ℤ := N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 *
        (r ^ 2 * m_Γ * (3 * u j0_fin ^ 2 - 2 * P.coeff 2 * u j0_fin * u j1_fin + P.coeff 1 * u j1_fin ^ 2) -
          N_P (v i0_fin) (v i1_fin) (v i2_fin)) -
      r ^ 4 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * N_Γ * m_Γ ^ 2 * (3 * u j0_fin - P.coeff 2 * u j1_fin) +
      r ^ 6 * N_Γ ^ 2 * m_Γ ^ 3
    N_Γ * A_2_Γ * B_2_Γ ^ 2 -
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * (2 * W_Γ * A_2_Γ + V_Γ * A_1_Γ) * B_2_Γ +
      N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * u j1_fin ^ 2 * A_2_Γ ^ 2 =
      V_Γ ^ 2 * (B_1_Γ * (B_1_Γ - P.coeff 2 * B_2_Γ) - B_2_Γ * (B_0_Γ - P.coeff 1 * B_2_Γ)) ∧
    N_Γ * (B_1_Γ * (B_1_Γ - P.coeff 2 * B_2_Γ) - B_2_Γ * (B_0_Γ - P.coeff 1 * B_2_Γ)) =
      A_0_Γ * N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * u j1_fin ^ 2 +
      A_1_Γ * N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * N_num +
      A_2_Γ * N_num ^ 2 ∧
    V_Γ ^ 3 * M_Γ =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 3 * u j1_fin ^ 3 * ((W_Γ + P.coeff 2 * V_Γ) * A_2_Γ - V_Γ * A_1_Γ) -
      N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * u j1_fin ^ 2 * B_2_Γ *
        (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) +
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * N_Γ * B_2_Γ ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) -
      N_Γ ^ 2 * B_2_Γ ^ 3 := by
  intro i0_fin i1_fin i2_fin j0_fin j1_fin S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V A_2_Γ A_1_Γ A_0_Γ N_Γ N_P V_Γ W_Γ U_Γ B_2_Γ B_1_Γ B_0_Γ N_num M_Γ
  have hexp := cubic_codim_one_explicit_uv_m_gamma_rational_system
    hmonic hdeg3 d hd N r m_Γ r_Γ hr hr_Γ_ne a b v u Q_AV hQ_AV hnorm hdb hm_Γ hr_Γ
  have hd_NP : (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * N_Γ := hexp.2.1
  have hN_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * N = N_num := hexp.2.2.2.1
  have ha2_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i2_fin = r * A_2_Γ := hexp.2.2.2.2.1
  have ha1_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i1_fin = r * A_1_Γ := hexp.2.2.2.2.2.1
  have ha0_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i0_fin = r * A_0_Γ := hexp.2.2.2.2.2.2
  have hrec := cubic_codim_one_complete_rational_reconstruction
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr hr_Γ_ne a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm hdb hm_Γ hr_Γ hm hk
  have hb2_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * b i2_fin = B_2_Γ :=
    hrec.2.2.2.2.2.2.1
  have hm_NP : r ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * u j1_fin ^ 3 * m = M_Γ :=
    hrec.2.2.2.2.2.2.2.2.2.1
  have hk_NP : r * N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * u j1_fin ^ 2 * k =
      B_1_Γ * (B_1_Γ - P.coeff 2 * B_2_Γ) - B_2_Γ * (B_0_Γ - P.coeff 1 * B_2_Γ) :=
    hrec.2.2.2.2.2.2.2.2.2.2
  have hcof := cubic_codim_one_cofactor_m_gamma_r_gamma_system
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr a b v u Q_AB Q_AV hQ_AB hQ_AV hnorm hdb hm_Γ hr_Γ hm hk
  have hNP_eq : N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ := hcof.1
  have hb2_quad : N_Γ * A_2_Γ * b i2_fin ^ 2 - (2 * W_Γ * A_2_Γ + V_Γ * A_1_Γ) * b i2_fin + A_2_Γ ^ 2 =
      r * V_Γ ^ 2 * k :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb2_cub : V_Γ ^ 3 * m = r_Γ * ((W_Γ + P.coeff 2 * V_Γ) * A_2_Γ - V_Γ * A_1_Γ -
      b i2_fin * (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) +
      N_Γ * b i2_fin ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) - N_Γ ^ 2 * b i2_fin ^ 3) :=
    hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcompat1 : N_Γ * A_2_Γ * B_2_Γ ^ 2 -
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * (2 * W_Γ * A_2_Γ + V_Γ * A_1_Γ) * B_2_Γ +
      N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * u j1_fin ^ 2 * A_2_Γ ^ 2 =
      V_Γ ^ 2 * (B_1_Γ * (B_1_Γ - P.coeff 2 * B_2_Γ) - B_2_Γ * (B_0_Γ - P.coeff 1 * B_2_Γ)) := by
    revert hb2_NP hk_NP hb2_quad
    generalize B_2_Γ = B2_v
    generalize B_1_Γ = B1_v
    generalize B_0_Γ = B0_v
    generalize A_2_Γ = A2_v
    generalize A_1_Γ = A1_v
    generalize V_Γ = V_v
    generalize W_Γ = W_v
    generalize N_P (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
    generalize N_Γ = NΓ_v
    intro hb2_NP hk_NP hb2_quad
    linear_combination
      NP_v ^ 2 * u j1_fin ^ 2 * hb2_quad +
      V_v ^ 2 * hk_NP -
      NΓ_v * A2_v * (NP_v * u j1_fin * b i2_fin + B2_v) * hb2_NP +
      NP_v * u j1_fin * (2 * W_v * A2_v + V_v * A1_v) * hb2_NP
  have hcompat2_r : r * (N_Γ * (B_1_Γ * (B_1_Γ - P.coeff 2 * B_2_Γ) - B_2_Γ * (B_0_Γ - P.coeff 1 * B_2_Γ)) -
      (A_0_Γ * N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * u j1_fin ^ 2 +
        A_1_Γ * N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * N_num +
        A_2_Γ * N_num ^ 2)) = 0 := by
    have hk' : a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 = (d : ℤ) * k := hk
    revert hd_NP hN_NP ha2_NP ha1_NP ha0_NP hk_NP
    generalize B_2_Γ = B2_v
    generalize B_1_Γ = B1_v
    generalize B_0_Γ = B0_v
    generalize A_2_Γ = A2_v
    generalize A_1_Γ = A1_v
    generalize A_0_Γ = A0_v
    generalize N_num = Nnum_v
    generalize N_P (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
    generalize N_Γ = NΓ_v
    intro hd_NP hN_NP ha2_NP ha1_NP ha0_NP hk_NP
    linear_combination
      - r * NΓ_v * hk_NP -
      NP_v ^ 2 * u j1_fin ^ 2 * k * hd_NP -
      NP_v ^ 3 * u j1_fin ^ 2 * hk' +
      NP_v ^ 2 * u j1_fin ^ 2 * ha0_NP +
      NP_v * u j1_fin * Nnum_v * ha1_NP +
      NP_v ^ 2 * u j1_fin * a i1_fin * hN_NP +
      Nnum_v ^ 2 * ha2_NP +
      NP_v * a i2_fin * (NP_v * u j1_fin * N + Nnum_v) * hN_NP
  have hcompat2 : N_Γ * (B_1_Γ * (B_1_Γ - P.coeff 2 * B_2_Γ) - B_2_Γ * (B_0_Γ - P.coeff 1 * B_2_Γ)) =
      A_0_Γ * N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * u j1_fin ^ 2 +
      A_1_Γ * N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * N_num +
      A_2_Γ * N_num ^ 2 := by
    have hsub := (mul_eq_zero.mp hcompat2_r).resolve_left hr
    exact sub_eq_zero.mp hsub
  have hcompat3 : V_Γ ^ 3 * M_Γ =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 3 * u j1_fin ^ 3 * ((W_Γ + P.coeff 2 * V_Γ) * A_2_Γ - V_Γ * A_1_Γ) -
      N_P (v i0_fin) (v i1_fin) (v i2_fin) ^ 2 * u j1_fin ^ 2 * B_2_Γ *
        (3 * W_Γ ^ 2 + 2 * P.coeff 2 * W_Γ * V_Γ + P.coeff 1 * V_Γ ^ 2) +
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * N_Γ * B_2_Γ ^ 2 * (3 * W_Γ + P.coeff 2 * V_Γ) -
      N_Γ ^ 2 * B_2_Γ ^ 3 := by
    revert hb2_NP hm_NP hNP_eq hb2_cub
    generalize B_2_Γ = B2_v
    generalize M_Γ = M_v
    generalize A_2_Γ = A2_v
    generalize A_1_Γ = A1_v
    generalize V_Γ = V_v
    generalize W_Γ = W_v
    generalize N_P (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
    generalize N_Γ = NΓ_v
    intro hb2_NP hm_NP hNP_eq hb2_cub
    rw [← hm_NP, ← hb2_NP]
    linear_combination
      r ^ 2 * NP_v ^ 2 * u j1_fin ^ 3 * hb2_cub -
      NP_v ^ 2 * u j1_fin ^ 3 * ((W_v + P.coeff 2 * V_v) * A2_v - V_v * A1_v -
        b i2_fin * (3 * W_v ^ 2 + 2 * P.coeff 2 * W_v * V_v + P.coeff 1 * V_v ^ 2) +
        NΓ_v * b i2_fin ^ 2 * (3 * W_v + P.coeff 2 * V_v) - NΓ_v ^ 2 * b i2_fin ^ 3) * hNP_eq
  exact ⟨hcompat1, hcompat2, hcompat3⟩

/-- **Homogeneous Linear Orthogonality `M_V * a = (r * u₀, r * u₁, 0)^T` and Homogeneous Binary Cubic Thue Reduction Across All `v`-Strata (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`) and any solution to the codimension-1
system with `r ≠ 0` and `r_Γ ≠ 0`:
1. **Homogeneous linear orthogonality between `a` and `v` (Row 2 of `M_V * a = 0`)**:
   `v₂ * a₀ + (v₁ - P.coeff 2 * v₂) * a₁ + (v₀ - P.coeff 1 * v₂ - P.coeff 2 * (v₁ - P.coeff 2 * v₂)) * a₂ = 0`,
2. **Direct bilinear formulas for `r * u₁` and `r * u₀` (Rows 1 and 0 of `M_V * a`)**:
   `r * u₁ = v₁ * a₀ + (v₀ - P.coeff 1 * v₂) * a₁ - (P.coeff 0 * v₂ + P.coeff 1 * (v₁ - P.coeff 2 * v₂)) * a₂`,
   `r * u₀ = v₀ * a₀ - P.coeff 0 * v₂ * a₁ - P.coeff 0 * (v₁ - P.coeff 2 * v₂) * a₂`,
3. **Homogeneous 2-coordinate cross-product formulas for `u₁` and `u₀`**:
   `S_{1,V} * a₂ - S_{2,V} * a₁ = r * u₁ * v₂`,
   `T_{2,V} * a₁ - T_{1,V} * a₂ = r * u₀ * v₂`,
   `S_{2,V} * a₀ - S_{0,V} * a₂ = r * u₁ * (v₁ - P.coeff 2 * v₂)`,
   `T_{0,V} * a₂ - T_{2,V} * a₀ = r * u₀ * (v₁ - P.coeff 2 * v₂)`,
   `S_{0,V} * a₁ - S_{1,V} * a₀ = r * u₁ * (v₀ - P.coeff 1 * v₂ - P.coeff 2 * (v₁ - P.coeff 2 * v₂))`,
   `T_{1,V} * a₀ - T_{0,V} * a₁ = r * u₀ * (v₀ - P.coeff 1 * v₂ - P.coeff 2 * (v₁ - P.coeff 2 * v₂))`,
4. **Homogeneous binary cubic Thue equations in 2 coordinates of `a` across all 3 strata of `v ≠ 0`**:
   - Stratum 1: `N_P (- (v₁ - P.coeff 2 * v₂) * a₁ - (v₀ - P.coeff 1 * v₂ - P.coeff 2 * (v₁ - P.coeff 2 * v₂)) * a₂) (v₂ * a₁) (v₂ * a₂) = v₂ ^ 3 * (d : ℤ) * r`,
   - Stratum 2 (`v₂ = 0`): `v₁ * a₁ = - (v₀ - P.coeff 2 * v₁) * a₂` and `N_P (v₁ * a₀) (- (v₀ - P.coeff 2 * v₁) * a₂) (v₁ * a₂) = v₁ ^ 3 * (d : ℤ) * r`,
   - Stratum 3 (`v₂ = 0 ∧ v₁ = 0 ∧ v₀ ≠ 0`): `a₂ = 0`, `r * u₁ = v₀ * a₁`, `r * u₀ = v₀ * a₀`, and `a₀ ^ 3 - P.coeff 2 * a₀ ^ 2 * a₁ + P.coeff 1 * a₀ * a₁ ^ 2 - P.coeff 0 * a₁ ^ 3 = (d : ℤ) * r`. -/
theorem cubic_codim_one_homogeneous_orthogonality_and_thue_reduction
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
    v i2_fin * a i0_fin + (v i1_fin - P.coeff 2 * v i2_fin) * a i1_fin +
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * a i2_fin = 0 ∧
    r * u j1_fin = v i1_fin * a i0_fin + (v i0_fin - P.coeff 1 * v i2_fin) * a i1_fin -
      (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * a i2_fin ∧
    r * u j0_fin = v i0_fin * a i0_fin - P.coeff 0 * v i2_fin * a i1_fin -
      P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * a i2_fin ∧
    S_1_V * a i2_fin - S_2_V * a i1_fin = r * u j1_fin * v i2_fin ∧
    T_2_V * a i1_fin - T_1_V * a i2_fin = r * u j0_fin * v i2_fin ∧
    S_2_V * a i0_fin - S_0_V * a i2_fin = r * u j1_fin * (v i1_fin - P.coeff 2 * v i2_fin) ∧
    T_0_V * a i2_fin - T_2_V * a i0_fin = r * u j0_fin * (v i1_fin - P.coeff 2 * v i2_fin) ∧
    S_0_V * a i1_fin - S_1_V * a i0_fin =
      r * u j1_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) ∧
    T_1_V * a i0_fin - T_0_V * a i1_fin =
      r * u j0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) ∧
    N_P (- (v i1_fin - P.coeff 2 * v i2_fin) * a i1_fin -
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * a i2_fin)
      (v i2_fin * a i1_fin) (v i2_fin * a i2_fin) = v i2_fin ^ 3 * (d : ℤ) * r ∧
    (v i2_fin = 0 →
      v i1_fin * a i1_fin = - (v i0_fin - P.coeff 2 * v i1_fin) * a i2_fin ∧
      N_P (v i1_fin * a i0_fin) (- (v i0_fin - P.coeff 2 * v i1_fin) * a i2_fin) (v i1_fin * a i2_fin) =
        v i1_fin ^ 3 * (d : ℤ) * r) ∧
    (v i2_fin = 0 → v i1_fin = 0 → v i0_fin ≠ 0 →
      a i2_fin = 0 ∧
      r * u j1_fin = v i0_fin * a i1_fin ∧
      r * u j0_fin = v i0_fin * a i0_fin ∧
      a i0_fin ^ 3 - P.coeff 2 * a i0_fin ^ 2 * a i1_fin +
        P.coeff 1 * a i0_fin * a i1_fin ^ 2 - P.coeff 0 * a i1_fin ^ 3 = (d : ℤ) * r) := by
  intro i0_fin i1_fin i2_fin j0_fin j1_fin S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V N_P
  have hrr_Γ_ne : r * r_Γ ≠ 0 := mul_ne_zero hr hr_Γ_ne
  have hNP_eq := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d hd N r r_Γ hr a b v u Q_AV hQ_AV hnorm hdb hr_Γ
  change N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ at hNP_eq
  have hrec := cubic_codim_one_d_free_a_reconstruction_and_SV_nonvanishing
    hmonic hdeg3 d hd N r r_Γ hr hr_Γ_ne a b v u Q_AV hQ_AV hnorm hdb hr_Γ
  have hu2 : u j1_fin * T_2_V + u j0_fin * S_2_V = r * r_Γ * a i2_fin := hrec.2.2.1
  have hu1 : u j1_fin * T_1_V + u j0_fin * S_1_V = r * r_Γ * a i1_fin := hrec.2.2.2.2.1
  have hu0 : u j1_fin * T_0_V + u j0_fin * S_0_V = r * r_Γ * a i0_fin := hrec.2.2.2.2.2.2.1
  have hrow2_S : v i2_fin * S_0_V + (v i1_fin - P.coeff 2 * v i2_fin) * S_1_V +
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * S_2_V = 0 := by
    dsimp [S_0_V, S_1_V, T_1_V, T_2_V, S_2_V]; ring
  have hrow2_T : v i2_fin * T_0_V + (v i1_fin - P.coeff 2 * v i2_fin) * T_1_V +
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * T_2_V = 0 := by
    dsimp [T_0_V, T_1_V, T_2_V, S_2_V]; ring
  have horth : v i2_fin * a i0_fin + (v i1_fin - P.coeff 2 * v i2_fin) * a i1_fin +
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * a i2_fin = 0 := by
    apply mul_left_cancel₀ hrr_Γ_ne
    linear_combination
      - v i2_fin * hu0 - (v i1_fin - P.coeff 2 * v i2_fin) * hu1 -
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * hu2 +
      u j0_fin * hrow2_S + u j1_fin * hrow2_T
  have hrow1_S : v i1_fin * S_0_V + (v i0_fin - P.coeff 1 * v i2_fin) * S_1_V -
      (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * S_2_V = 0 := by
    dsimp [S_0_V, S_1_V, T_1_V, T_2_V, S_2_V]; ring
  have hrow1_T : v i1_fin * T_0_V + (v i0_fin - P.coeff 1 * v i2_fin) * T_1_V -
      (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * T_2_V =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) := by
    dsimp [T_0_V, T_1_V, T_2_V, S_2_V, N_P]; ring
  have hru1 : r * u j1_fin = v i1_fin * a i0_fin + (v i0_fin - P.coeff 1 * v i2_fin) * a i1_fin -
      (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * a i2_fin := by
    apply mul_left_cancel₀ hrr_Γ_ne
    linear_combination
      v i1_fin * hu0 + (v i0_fin - P.coeff 1 * v i2_fin) * hu1 -
      (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * hu2 -
      u j0_fin * hrow1_S - u j1_fin * (hrow1_T.trans hNP_eq)
  have hrow0_S : v i0_fin * S_0_V - P.coeff 0 * v i2_fin * S_1_V -
      P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * S_2_V = r ^ 2 * r_Γ := hrec.1
  have hrow0_T : v i0_fin * T_0_V - P.coeff 0 * v i2_fin * T_1_V -
      P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * T_2_V = 0 := by
    dsimp [T_0_V, T_1_V, T_2_V, S_2_V]; ring
  have hru0 : r * u j0_fin = v i0_fin * a i0_fin - P.coeff 0 * v i2_fin * a i1_fin -
      P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * a i2_fin := by
    apply mul_left_cancel₀ hrr_Γ_ne
    linear_combination
      v i0_fin * hu0 - P.coeff 0 * v i2_fin * hu1 - P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * hu2 -
      u j0_fin * hrow0_S - u j1_fin * hrow0_T
  have hcross_S2 : S_1_V * a i2_fin - S_2_V * a i1_fin = r * u j1_fin * v i2_fin := by
    dsimp [S_1_V, T_2_V, S_2_V]
    linear_combination - v i2_fin * hru1 - v i1_fin * horth
  have hcross_T2 : T_2_V * a i1_fin - T_1_V * a i2_fin = r * u j0_fin * v i2_fin := by
    dsimp [T_2_V, T_1_V]
    linear_combination - v i2_fin * hru0 - v i0_fin * horth
  have hcross_S1 : S_2_V * a i0_fin - S_0_V * a i2_fin = r * u j1_fin * (v i1_fin - P.coeff 2 * v i2_fin) := by
    dsimp [S_0_V, T_1_V, S_2_V]
    linear_combination - (v i1_fin - P.coeff 2 * v i2_fin) * hru1 - (v i0_fin - P.coeff 1 * v i2_fin) * horth
  have hcross_T1 : T_0_V * a i2_fin - T_2_V * a i0_fin = r * u j0_fin * (v i1_fin - P.coeff 2 * v i2_fin) := by
    dsimp [T_0_V, T_2_V, S_2_V]
    linear_combination - (v i1_fin - P.coeff 2 * v i2_fin) * hru0 + P.coeff 0 * v i2_fin * horth
  have hcross_S0 : S_0_V * a i1_fin - S_1_V * a i0_fin =
      r * u j1_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) := by
    dsimp [S_0_V, S_1_V, T_1_V, T_2_V, S_2_V]
    linear_combination
      - (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * hru1 +
      (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * horth
  have hcross_T0 : T_1_V * a i0_fin - T_0_V * a i1_fin =
      r * u j0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) := by
    dsimp [T_1_V, T_0_V, S_2_V]
    linear_combination
      - (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * hru0 +
      P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * horth
  have hun := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm hdb
  have hdr : (d : ℤ) * r = N_P (a i0_fin) (a i1_fin) (a i2_fin) := hun.1
  have hNP_hom : ∀ (c x0 x1 x2 : ℤ),
      N_P (c * x0) (c * x1) (c * x2) = c ^ 3 * N_P x0 x1 x2 := by
    intro c x0 x1 x2; dsimp [N_P]; ring
  have hthue1 : N_P (- (v i1_fin - P.coeff 2 * v i2_fin) * a i1_fin -
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * a i2_fin)
      (v i2_fin * a i1_fin) (v i2_fin * a i2_fin) = v i2_fin ^ 3 * (d : ℤ) * r := by
    have hv2_a0 : - (v i1_fin - P.coeff 2 * v i2_fin) * a i1_fin -
        (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * a i2_fin =
        v i2_fin * a i0_fin := by
      linear_combination - horth
    rw [hv2_a0, hNP_hom (v i2_fin) (a i0_fin) (a i1_fin) (a i2_fin), ← hdr]
    ring
  have hthue2 : v i2_fin = 0 →
      v i1_fin * a i1_fin = - (v i0_fin - P.coeff 2 * v i1_fin) * a i2_fin ∧
      N_P (v i1_fin * a i0_fin) (- (v i0_fin - P.coeff 2 * v i1_fin) * a i2_fin) (v i1_fin * a i2_fin) =
        v i1_fin ^ 3 * (d : ℤ) * r := by
    intro hv2_0
    have hv1_a1 : v i1_fin * a i1_fin = - (v i0_fin - P.coeff 2 * v i1_fin) * a i2_fin := by
      have horth' := horth
      rw [hv2_0] at horth'
      linarith
    refine ⟨hv1_a1, ?_⟩
    rw [← hv1_a1, hNP_hom (v i1_fin) (a i0_fin) (a i1_fin) (a i2_fin), ← hdr]
    ring
  have hthue3 : v i2_fin = 0 → v i1_fin = 0 → v i0_fin ≠ 0 →
      a i2_fin = 0 ∧
      r * u j1_fin = v i0_fin * a i1_fin ∧
      r * u j0_fin = v i0_fin * a i0_fin ∧
      a i0_fin ^ 3 - P.coeff 2 * a i0_fin ^ 2 * a i1_fin +
        P.coeff 1 * a i0_fin * a i1_fin ^ 2 - P.coeff 0 * a i1_fin ^ 3 = (d : ℤ) * r := by
    intro hv2_0 hv1_0 hv0_ne
    have hv0_a2 : v i0_fin * a i2_fin = 0 := by
      have horth' := horth
      rw [hv2_0, hv1_0] at horth'
      linarith
    have ha2_0 : a i2_fin = 0 := (mul_eq_zero.mp hv0_a2).resolve_left hv0_ne
    have hu1_3 : r * u j1_fin = v i0_fin * a i1_fin := by
      have hru1' := hru1
      rw [hv2_0, hv1_0] at hru1'
      linarith
    have hu0_3 : r * u j0_fin = v i0_fin * a i0_fin := by
      have hru0' := hru0
      rw [hv2_0, hv1_0] at hru0'
      linarith
    have hnorm_3 : a i0_fin ^ 3 - P.coeff 2 * a i0_fin ^ 2 * a i1_fin +
        P.coeff 1 * a i0_fin * a i1_fin ^ 2 - P.coeff 0 * a i1_fin ^ 3 = (d : ℤ) * r := by
      have hdr' : N_P (a i0_fin) (a i1_fin) (a i2_fin) = (d : ℤ) * r := hdr.symm
      rw [ha2_0] at hdr'
      dsimp [N_P] at hdr'
      linarith
    exact ⟨ha2_0, hu1_3, hu0_3, hnorm_3⟩
  exact ⟨horth, hru1, hru0, hcross_S2, hcross_T2, hcross_S1, hcross_T1, hcross_S0, hcross_T0,
    hthue1, hthue2, hthue3⟩

/-- **Complete `r, d, u`-Free Root Elimination for `N` in 2 Coordinates of `a` Across All `v`-Strata (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`) and any solution to the codimension-1
system with `r ≠ 0` and `r_Γ ≠ 0`, eliminating `r, d, u₀, u₁` using `(d : ℤ) * r = N_P(a₀, a₁, a₂)`
and `M_V * a = (r * u₀, r * u₁, 0)^T` yields `r, d, u`-free linear equations for `N` across all strata:
1. **Universal `r, d, u`-free root equation**:
   `(v₀ * a₀ - P.coeff 0 * v₂ * a₁ - P.coeff 0 * (v₁ - P.coeff 2 * v₂) * a₂) + (v₁ * a₀ + (v₀ - P.coeff 1 * v₂) * a₁ - (P.coeff 0 * v₂ + P.coeff 1 * (v₁ - P.coeff 2 * v₂)) * a₂) * N = N_P(a₀, a₁, a₂) * m_Γ`,
2. **Stratum 1 (`(a₁, a₂)`-only `r, d, u, a₀`-free root equation)**:
   `v₂ ^ 2 * ((T_{2,V} * a₁ - T_{1,V} * a₂) + (S_{1,V} * a₂ - S_{2,V} * a₁) * N) = N_P (- (v₁ - P.coeff 2 * v₂) * a₁ - (v₀ - P.coeff 1 * v₂ - P.coeff 2 * (v₁ - P.coeff 2 * v₂)) * a₂) (v₂ * a₁) (v₂ * a₂) * m_Γ`,
3. **Stratum 2 (`v₂ = 0`, `(a₀, a₂)`-only `r, d, u, a₁`-free root equation)**:
   `v₁ ^ 2 * ((T_{0,V} * a₂ - T_{2,V} * a₀) + (S_{2,V} * a₀ - S_{0,V} * a₂) * N) = N_P (v₁ * a₀) (- (v₀ - P.coeff 2 * v₁) * a₂) (v₁ * a₂) * m_Γ`,
4. **Stratum 3 (`v₂ = 0 ∧ v₁ = 0 ∧ v₀ ≠ 0`, `(a₀, a₁)`-only `r, d, u, a₂`-free root equation)**:
   `v₀ * (a₀ + a₁ * N) = (a₀ ^ 3 - P.coeff 2 * a₀ ^ 2 * a₁ + P.coeff 1 * a₀ * a₁ ^ 2 - P.coeff 0 * a₁ ^ 3) * m_Γ`. -/
theorem cubic_codim_one_r_d_u_free_root_elimination
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ : ℤ) (hr : r ≠ 0) (hr_Γ_ne : r_Γ ≠ 0)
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
    (v i0_fin * a i0_fin - P.coeff 0 * v i2_fin * a i1_fin - P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * a i2_fin) +
      (v i1_fin * a i0_fin + (v i0_fin - P.coeff 1 * v i2_fin) * a i1_fin -
        (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * a i2_fin) * N =
      N_P (a i0_fin) (a i1_fin) (a i2_fin) * m_Γ ∧
    v i2_fin ^ 2 * ((T_2_V * a i1_fin - T_1_V * a i2_fin) + (S_1_V * a i2_fin - S_2_V * a i1_fin) * N) =
      N_P (- (v i1_fin - P.coeff 2 * v i2_fin) * a i1_fin -
        (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * a i2_fin)
        (v i2_fin * a i1_fin) (v i2_fin * a i2_fin) * m_Γ ∧
    (v i2_fin = 0 →
      v i1_fin ^ 2 * ((T_0_V * a i2_fin - T_2_V * a i0_fin) + (S_2_V * a i0_fin - S_0_V * a i2_fin) * N) =
        N_P (v i1_fin * a i0_fin) (- (v i0_fin - P.coeff 2 * v i1_fin) * a i2_fin) (v i1_fin * a i2_fin) * m_Γ) ∧
    (v i2_fin = 0 → v i1_fin = 0 → v i0_fin ≠ 0 →
      v i0_fin * (a i0_fin + a i1_fin * N) =
        (a i0_fin ^ 3 - P.coeff 2 * a i0_fin ^ 2 * a i1_fin +
          P.coeff 1 * a i0_fin * a i1_fin ^ 2 - P.coeff 0 * a i1_fin ^ 3) * m_Γ) := by
  intro i0_fin i1_fin i2_fin S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V N_P
  let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
  let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
  have hthue := cubic_codim_one_homogeneous_orthogonality_and_thue_reduction
    hmonic hdeg3 d hd N r r_Γ hr hr_Γ_ne a b v u Q_AV hQ_AV hnorm hdb hr_Γ
  have hru1 : r * u j1_fin = v i1_fin * a i0_fin + (v i0_fin - P.coeff 1 * v i2_fin) * a i1_fin -
      (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * a i2_fin := hthue.2.1
  have hru0 : r * u j0_fin = v i0_fin * a i0_fin - P.coeff 0 * v i2_fin * a i1_fin -
      P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * a i2_fin := hthue.2.2.1
  have hcross_S2 : S_1_V * a i2_fin - S_2_V * a i1_fin = r * u j1_fin * v i2_fin := hthue.2.2.2.1
  have hcross_T2 : T_2_V * a i1_fin - T_1_V * a i2_fin = r * u j0_fin * v i2_fin := hthue.2.2.2.2.1
  have hcross_S1 : S_2_V * a i0_fin - S_0_V * a i2_fin = r * u j1_fin * (v i1_fin - P.coeff 2 * v i2_fin) :=
    hthue.2.2.2.2.2.1
  have hcross_T1 : T_0_V * a i2_fin - T_2_V * a i0_fin = r * u j0_fin * (v i1_fin - P.coeff 2 * v i2_fin) :=
    hthue.2.2.2.2.2.2.1
  have hthue1 : N_P (- (v i1_fin - P.coeff 2 * v i2_fin) * a i1_fin -
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * a i2_fin)
      (v i2_fin * a i1_fin) (v i2_fin * a i2_fin) = v i2_fin ^ 3 * (d : ℤ) * r :=
    hthue.2.2.2.2.2.2.2.2.2.1
  have hthue2 := hthue.2.2.2.2.2.2.2.2.2.2.1
  have hthue3 := hthue.2.2.2.2.2.2.2.2.2.2.2
  have hun := cubic_unscaled_adjugate_and_norm_identities hmonic hdeg3 d hd N r a b hnorm hdb
  have hdr : (d : ℤ) * r = N_P (a i0_fin) (a i1_fin) (a i2_fin) := hun.1
  have hm_Γ' : u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ := hm_Γ
  have hroot_univ : (v i0_fin * a i0_fin - P.coeff 0 * v i2_fin * a i1_fin - P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * a i2_fin) +
      (v i1_fin * a i0_fin + (v i0_fin - P.coeff 1 * v i2_fin) * a i1_fin -
        (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * a i2_fin) * N =
      N_P (a i0_fin) (a i1_fin) (a i2_fin) * m_Γ := by
    revert hru1 hru0 hdr
    generalize N_P (a i0_fin) (a i1_fin) (a i2_fin) = NP_a
    intro hru1 hru0 hdr
    linear_combination - hru0 - N * hru1 + r * hm_Γ' + m_Γ * hdr
  have hroot1 : v i2_fin ^ 2 * ((T_2_V * a i1_fin - T_1_V * a i2_fin) + (S_1_V * a i2_fin - S_2_V * a i1_fin) * N) =
      N_P (- (v i1_fin - P.coeff 2 * v i2_fin) * a i1_fin -
        (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * a i2_fin)
        (v i2_fin * a i1_fin) (v i2_fin * a i2_fin) * m_Γ := by
    revert hcross_S2 hcross_T2 hthue1
    generalize N_P (- (v i1_fin - P.coeff 2 * v i2_fin) * a i1_fin -
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * a i2_fin)
      (v i2_fin * a i1_fin) (v i2_fin * a i2_fin) = NP_1
    generalize S_1_V = S1V
    generalize S_2_V = S2V
    generalize T_1_V = T1V
    generalize T_2_V = T2V
    intro hcross_S2 hcross_T2 hthue1
    linear_combination
      v i2_fin ^ 2 * hcross_T2 + v i2_fin ^ 2 * N * hcross_S2 +
      v i2_fin ^ 3 * r * hm_Γ' - m_Γ * hthue1
  have hroot2 : v i2_fin = 0 →
      v i1_fin ^ 2 * ((T_0_V * a i2_fin - T_2_V * a i0_fin) + (S_2_V * a i0_fin - S_0_V * a i2_fin) * N) =
        N_P (v i1_fin * a i0_fin) (- (v i0_fin - P.coeff 2 * v i1_fin) * a i2_fin) (v i1_fin * a i2_fin) * m_Γ := by
    intro hv2_0
    have hth2 : N_P (v i1_fin * a i0_fin) (- (v i0_fin - P.coeff 2 * v i1_fin) * a i2_fin) (v i1_fin * a i2_fin) =
        v i1_fin ^ 3 * (d : ℤ) * r := (hthue2 hv2_0).2
    revert hcross_S1 hcross_T1 hth2
    generalize N_P (v i1_fin * a i0_fin) (- (v i0_fin - P.coeff 2 * v i1_fin) * a i2_fin) (v i1_fin * a i2_fin) = NP_2
    generalize S_0_V = S0V
    generalize S_2_V = S2V
    generalize T_0_V = T0V
    generalize T_2_V = T2V
    intro hcross_S1 hcross_T1 hth2
    linear_combination
      v i1_fin ^ 2 * hcross_T1 + v i1_fin ^ 2 * N * hcross_S1 -
      v i1_fin ^ 2 * P.coeff 2 * r * (u j0_fin + u j1_fin * N) * hv2_0 +
      v i1_fin ^ 3 * r * hm_Γ' - m_Γ * hth2
  have hroot3 : v i2_fin = 0 → v i1_fin = 0 → v i0_fin ≠ 0 →
      v i0_fin * (a i0_fin + a i1_fin * N) =
        (a i0_fin ^ 3 - P.coeff 2 * a i0_fin ^ 2 * a i1_fin +
          P.coeff 1 * a i0_fin * a i1_fin ^ 2 - P.coeff 0 * a i1_fin ^ 3) * m_Γ := by
    intro hv2_0 hv1_0 hv0_ne
    rcases hthue3 hv2_0 hv1_0 hv0_ne with ⟨_, hu1_3, hu0_3, hnorm_3⟩
    linear_combination - hu0_3 - N * hu1_3 + r * hm_Γ' - m_Γ * hnorm_3
  exact ⟨hroot_univ, hroot1, hroot2, hroot3⟩

/-- **`r`-Independent Uniqueness of `(a, N)` from 2 Coordinates of `a` and `(v, m_Γ)` Across All `v`-Strata (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), if two solutions to the codimension-1
system (even with potentially different norm cofactors `r₁, r₂` and divisors `d₁, d₂`!) share the same
non-zero multiplier `v` (`v ≠ 0`), the same `m_Γ`, and the same 2 stratum coordinates of `a`:
- `(a₁, a₂)` when `v₂ ≠ 0`,
- `(a₀, a₂)` when `v₂ = 0 ∧ v₁ ≠ 0`,
- `(a₀, a₁)` when `v₂ = 0 ∧ v₁ = 0 ∧ v₀ ≠ 0`,
then they have the **exact same full vector `a₁ = a₂` and the exact same root `N₁ = N₂`** (without
assuming `r₁ = r₂`!). -/
theorem unique_a_and_N_of_cubic_codim_one_two_a_coords_v_and_m_gamma
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r₁ r₂ m_Γ r_Γ₁ r_Γ₂ : ℤ)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr_Γ₁_ne : r_Γ₁ ≠ 0) (hr_Γ₂_ne : r_Γ₂ ≠ 0)
    (a₁ a₂ b₁ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ)
    (Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r₁ * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r₂ * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r₁)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r₂)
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
    (hv_ne : ∃ i : Fin P.natDegree, v i ≠ 0)
    (hu₁_1_ne : u₁ ⟨1, by omega⟩ ≠ 0)
    (ha_stratum :
      (v ⟨2, by omega⟩ ≠ 0 → a₁ ⟨1, by omega⟩ = a₂ ⟨1, by omega⟩ ∧ a₁ ⟨2, by omega⟩ = a₂ ⟨2, by omega⟩) ∧
      (v ⟨2, by omega⟩ = 0 ∧ v ⟨1, by omega⟩ ≠ 0 →
        a₁ ⟨0, by omega⟩ = a₂ ⟨0, by omega⟩ ∧ a₁ ⟨2, by omega⟩ = a₂ ⟨2, by omega⟩) ∧
      (v ⟨2, by omega⟩ = 0 ∧ v ⟨1, by omega⟩ = 0 ∧ v ⟨0, by omega⟩ ≠ 0 →
        a₁ ⟨0, by omega⟩ = a₂ ⟨0, by omega⟩ ∧ a₁ ⟨1, by omega⟩ = a₂ ⟨1, by omega⟩)) :
    a₁ = a₂ ∧ N₁ = N₂ := by
  let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
  let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
  let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
  let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
  have hth₁ := cubic_codim_one_homogeneous_orthogonality_and_thue_reduction
    hmonic hdeg3 d₁ hd₁ N₁ r₁ r_Γ₁ hr₁ hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hr_Γ₁
  have hth₂ := cubic_codim_one_homogeneous_orthogonality_and_thue_reduction
    hmonic hdeg3 d₂ hd₂ N₂ r₂ r_Γ₂ hr₂ hr_Γ₂_ne a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hr_Γ₂
  have horth₁ := hth₁.1
  have horth₂ := hth₂.1
  have hru1₁ := hth₁.2.1
  have htri := cubic_codim_one_v_trichotomy hdeg3 v hv_ne
  have ha_coords : a₁ i0_fin = a₂ i0_fin ∧ a₁ i1_fin = a₂ i1_fin ∧ a₁ i2_fin = a₂ i2_fin := by
    rcases htri with hv2_ne | ⟨hv2_0, hv1_ne⟩ | ⟨hv2_0, hv1_0, hv0_ne⟩
    · rcases ha_stratum.1 hv2_ne with ⟨ha1_eq, ha2_eq⟩
      have ha0_eq : a₁ i0_fin = a₂ i0_fin := by
        apply mul_left_cancel₀ hv2_ne
        linear_combination horth₁ - horth₂ -
          (v i1_fin - P.coeff 2 * v i2_fin) * ha1_eq -
          (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * ha2_eq
      exact ⟨ha0_eq, ha1_eq, ha2_eq⟩
    · rcases ha_stratum.2.1 ⟨hv2_0, hv1_ne⟩ with ⟨ha0_eq, ha2_eq⟩
      have ha1_eq : a₁ i1_fin = a₂ i1_fin := by
        have h1 := (hth₁.2.2.2.2.2.2.2.2.2.2.1 hv2_0).1
        have h2 := (hth₂.2.2.2.2.2.2.2.2.2.2.1 hv2_0).1
        apply mul_left_cancel₀ hv1_ne
        linear_combination h1 - h2 - (v i0_fin - P.coeff 2 * v i1_fin) * ha2_eq
      exact ⟨ha0_eq, ha1_eq, ha2_eq⟩
    · rcases ha_stratum.2.2 ⟨hv2_0, hv1_0, hv0_ne⟩ with ⟨ha0_eq, ha1_eq⟩
      have ha2_1 : a₁ i2_fin = 0 := (hth₁.2.2.2.2.2.2.2.2.2.2.2 hv2_0 hv1_0 hv0_ne).1
      have ha2_2 : a₂ i2_fin = 0 := (hth₂.2.2.2.2.2.2.2.2.2.2.2 hv2_0 hv1_0 hv0_ne).1
      exact ⟨ha0_eq, ha1_eq, ha2_1.trans ha2_2.symm⟩
  have ha_eq : a₁ = a₂ := by
    ext ⟨i, hi⟩
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · exact ha_coords.1
    · exact ha_coords.2.1
    · exact ha_coords.2.2
  have hroot₁ := (cubic_codim_one_r_d_u_free_root_elimination
    hmonic hdeg3 d₁ hd₁ N₁ r₁ m_Γ r_Γ₁ hr₁ hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hm_Γ₁ hr_Γ₁).1
  have hroot₂ := (cubic_codim_one_r_d_u_free_root_elimination
    hmonic hdeg3 d₂ hd₂ N₂ r₂ m_Γ r_Γ₂ hr₂ hr_Γ₂_ne a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hm_Γ₂ hr_Γ₂).1
  rw [← ha_eq] at hroot₂
  have hL1_ne : v i1_fin * a₁ i0_fin + (v i0_fin - P.coeff 1 * v i2_fin) * a₁ i1_fin -
      (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * a₁ i2_fin ≠ 0 := by
    rw [← hru1₁]
    exact mul_ne_zero hr₁ hu₁_1_ne
  have hN_eq : N₁ = N₂ := by
    apply mul_left_cancel₀ hL1_ne
    linear_combination hroot₁ - hroot₂
  exact ⟨ha_eq, hN_eq⟩

/-- **`r`-Free Uniqueness of the Complete 13-Tuple `(r, u, a, b, d, N, r_Γ, m, k, Q_{AB}, Q_{AV})` from `(2 coords of a, v, u₁, m_Γ)` (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), if two solutions to the codimension-1
system share the same non-zero multiplier `v` (`v ≠ 0`), the same `u ⟨1, _⟩ ≠ 0`, the same `m_Γ`,
and the same 2 stratum coordinates of `a` (without assuming `r₁ = r₂`!), then `r₁ = r₂` and the
entire 13-tuple `(r, u, a, b, d, N, r_Γ, m, k, Q_{AB}, Q_{AV})` is uniquely determined! -/
theorem unique_of_cubic_codim_one_two_a_coords_v_u1_and_m_gamma_without_r
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r₁ r₂ m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr_Γ₁_ne : r_Γ₁ ≠ 0) (hr_Γ₂_ne : r_Γ₂ ≠ 0)
    (a₁ a₂ b₁ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ)
    (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r₁ * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r₂ * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r₁ * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r₂ * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r₁)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r₂)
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
    (hv_ne : ∃ i : Fin P.natDegree, v i ≠ 0)
    (hu₁_1_ne : u₁ ⟨1, by omega⟩ ≠ 0)
    (hu_1_eq : u₁ ⟨1, by omega⟩ = u₂ ⟨1, by omega⟩)
    (ha_stratum :
      (v ⟨2, by omega⟩ ≠ 0 → a₁ ⟨1, by omega⟩ = a₂ ⟨1, by omega⟩ ∧ a₁ ⟨2, by omega⟩ = a₂ ⟨2, by omega⟩) ∧
      (v ⟨2, by omega⟩ = 0 ∧ v ⟨1, by omega⟩ ≠ 0 →
        a₁ ⟨0, by omega⟩ = a₂ ⟨0, by omega⟩ ∧ a₁ ⟨2, by omega⟩ = a₂ ⟨2, by omega⟩) ∧
      (v ⟨2, by omega⟩ = 0 ∧ v ⟨1, by omega⟩ = 0 ∧ v ⟨0, by omega⟩ ≠ 0 →
        a₁ ⟨0, by omega⟩ = a₂ ⟨0, by omega⟩ ∧ a₁ ⟨1, by omega⟩ = a₂ ⟨1, by omega⟩)) :
    r₁ = r₂ ∧ u₁ = u₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
    r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂ := by
  have haN := unique_a_and_N_of_cubic_codim_one_two_a_coords_v_and_m_gamma
    hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r₁ r₂ m_Γ r_Γ₁ r_Γ₂ hr₁ hr₂ hr_Γ₁_ne hr_Γ₂_ne
    a₁ a₂ b₁ b₂ v u₁ u₂ Q_AV₁ Q_AV₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
    hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hv_ne hu₁_1_ne ha_stratum
  rcases haN with ⟨ha_eq, _⟩
  have hru1₁ := (cubic_codim_one_homogeneous_orthogonality_and_thue_reduction
    hmonic hdeg3 d₁ hd₁ N₁ r₁ r_Γ₁ hr₁ hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hr_Γ₁).2.1
  have hru1₂ := (cubic_codim_one_homogeneous_orthogonality_and_thue_reduction
    hmonic hdeg3 d₂ hd₂ N₂ r₂ r_Γ₂ hr₂ hr_Γ₂_ne a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hr_Γ₂).2.1
  rw [← ha_eq, ← hu_1_eq] at hru1₂
  have hr_eq : r₁ = r₂ := by
    apply mul_right_cancel₀ hu₁_1_ne
    exact hru1₁.trans hru1₂.symm
  subst ha_eq
  subst hr_eq
  have hfull := unique_of_cubic_codim_one_av_and_m_gamma
    hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r₁ m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr₁
    a₁ b₁ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂
    hnorm₁ hnorm₂ hdb₁ hdb₂ hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_1_ne
  exact ⟨rfl, hfull.1, rfl, hfull.2⟩

/-- **Universal Invertible Linear Reduction of All Three `v`-Strata to the Standard Binary Cubic Form `N_Γ` of `P` (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`) and any solution to the codimension-1
system with `r ≠ 0` and `r_Γ ≠ 0`, the 2-coordinate linear forms
- Stratum 1: `X₁ = T_{2,V} * a₁ - T_{1,V} * a₂`, `Y₁ = S_{1,V} * a₂ - S_{2,V} * a₁` (with Jacobian determinant `S_{1,V} * T_{2,V} - S_{2,V} * T_{1,V} = v₂ * N_P(v)`),
- Stratum 2: `X₂ = T_{0,V} * a₂ - T_{2,V} * a₀`, `Y₂ = S_{2,V} * a₀ - S_{0,V} * a₂` (with Jacobian determinant `S_{2,V} * T_{0,V} - S_{0,V} * T_{2,V} = (v₁ - P.coeff 2 * v₂) * N_P(v)`),
reduce the ternary norm equation `N_P(a₀, a₁, a₂) = (d : ℤ) * r` and the root equation on every stratum
to the **fixed binary cubic form `N_Γ(X, Y) = X ^ 3 - P.coeff 2 * X ^ 2 * Y + P.coeff 1 * X * Y ^ 2 - P.coeff 0 * Y ^ 3` of `P` itself**, with explicit Cramer inversion reconstructing `(a₀, a₁, a₂)` from `(X_k, Y_k)`:
1. `X₁ ^ 3 - P.coeff 2 * X₁ ^ 2 * Y₁ + P.coeff 1 * X₁ * Y₁ ^ 2 - P.coeff 0 * Y₁ ^ 3 = v₂ ^ 3 * N_P(v) * (d : ℤ) * r`,
   `X₁ + Y₁ * N = v₂ * (d : ℤ) * r * m_Γ`,
   `v₂ * N_P(v) * a₁ = S_{1,V} * X₁ + T_{1,V} * Y₁`,
   `v₂ * N_P(v) * a₂ = S_{2,V} * X₁ + T_{2,V} * Y₁`,
2. `X₂ ^ 3 - P.coeff 2 * X₂ ^ 2 * Y₂ + P.coeff 1 * X₂ * Y₂ ^ 2 - P.coeff 0 * Y₂ ^ 3 = (v₁ - P.coeff 2 * v₂) ^ 3 * N_P(v) * (d : ℤ) * r`,
   `X₂ + Y₂ * N = (v₁ - P.coeff 2 * v₂) * (d : ℤ) * r * m_Γ`,
   `(v₁ - P.coeff 2 * v₂) * N_P(v) * a₀ = T_{0,V} * Y₂ - S_{0,V} * X₂`,
   `(v₁ - P.coeff 2 * v₂) * N_P(v) * a₂ = T_{2,V} * Y₂ - S_{2,V} * X₂`. -/
theorem cubic_codim_one_universal_binary_cubic_jacobian_system
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ : ℤ) (hr : r ≠ 0) (hr_Γ_ne : r_Γ ≠ 0)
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
    let X₁ : ℤ := T_2_V * a i1_fin - T_1_V * a i2_fin
    let Y₁ : ℤ := S_1_V * a i2_fin - S_2_V * a i1_fin
    let X₂ : ℤ := T_0_V * a i2_fin - T_2_V * a i0_fin
    let Y₂ : ℤ := S_2_V * a i0_fin - S_0_V * a i2_fin
    X₁ ^ 3 - P.coeff 2 * X₁ ^ 2 * Y₁ + P.coeff 1 * X₁ * Y₁ ^ 2 - P.coeff 0 * Y₁ ^ 3 =
      v i2_fin ^ 3 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * (d : ℤ) * r ∧
    X₁ + Y₁ * N = v i2_fin * (d : ℤ) * r * m_Γ ∧
    v i2_fin * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i1_fin = S_1_V * X₁ + T_1_V * Y₁ ∧
    v i2_fin * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i2_fin = S_2_V * X₁ + T_2_V * Y₁ ∧
    X₂ ^ 3 - P.coeff 2 * X₂ ^ 2 * Y₂ + P.coeff 1 * X₂ * Y₂ ^ 2 - P.coeff 0 * Y₂ ^ 3 =
      (v i1_fin - P.coeff 2 * v i2_fin) ^ 3 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * (d : ℤ) * r ∧
    X₂ + Y₂ * N = (v i1_fin - P.coeff 2 * v i2_fin) * (d : ℤ) * r * m_Γ ∧
    (v i1_fin - P.coeff 2 * v i2_fin) * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i0_fin =
      S_0_V * X₂ + T_0_V * Y₂ ∧
    (v i1_fin - P.coeff 2 * v i2_fin) * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i2_fin =
      S_2_V * X₂ + T_2_V * Y₂ := by
  intro i0_fin i1_fin i2_fin S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V N_P X₁ Y₁ X₂ Y₂
  let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
  let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
  have hexp := cubic_codim_one_explicit_uv_m_gamma_rational_system
    hmonic hdeg3 d hd N r m_Γ r_Γ hr hr_Γ_ne a b v u Q_AV hQ_AV hnorm hdb hm_Γ hr_Γ
  have hd_NP : (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin) =
      r ^ 2 * (u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
        P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3) := hexp.2.1
  have hthue := cubic_codim_one_homogeneous_orthogonality_and_thue_reduction
    hmonic hdeg3 d hd N r r_Γ hr hr_Γ_ne a b v u Q_AV hQ_AV hnorm hdb hr_Γ
  have hY₁ : Y₁ = r * u j1_fin * v i2_fin := hthue.2.2.2.1
  have hX₁ : X₁ = r * u j0_fin * v i2_fin := hthue.2.2.2.2.1
  have hY₂ : Y₂ = r * u j1_fin * (v i1_fin - P.coeff 2 * v i2_fin) := hthue.2.2.2.2.2.1
  have hX₂ : X₂ = r * u j0_fin * (v i1_fin - P.coeff 2 * v i2_fin) := hthue.2.2.2.2.2.2.1
  have hm_Γ' : u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ := hm_Γ
  have hcub1 : X₁ ^ 3 - P.coeff 2 * X₁ ^ 2 * Y₁ + P.coeff 1 * X₁ * Y₁ ^ 2 - P.coeff 0 * Y₁ ^ 3 =
      v i2_fin ^ 3 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * (d : ℤ) * r := by
    revert hd_NP
    generalize N_P (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
    intro hd_NP
    rw [hX₁, hY₁]
    linear_combination - v i2_fin ^ 3 * r * hd_NP
  have hlin1 : X₁ + Y₁ * N = v i2_fin * (d : ℤ) * r * m_Γ := by
    rw [hX₁, hY₁]
    linear_combination v i2_fin * r * hm_Γ'
  have hjac1 : S_1_V * T_2_V - S_2_V * T_1_V = v i2_fin * N_P (v i0_fin) (v i1_fin) (v i2_fin) := by
    dsimp [S_1_V, T_2_V, S_2_V, T_1_V, N_P]; ring
  have hcram1_a1 : v i2_fin * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i1_fin = S_1_V * X₁ + T_1_V * Y₁ := by
    dsimp [X₁, Y₁]
    linear_combination - a i1_fin * hjac1
  have hcram1_a2 : v i2_fin * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i2_fin = S_2_V * X₁ + T_2_V * Y₁ := by
    dsimp [X₁, Y₁]
    linear_combination - a i2_fin * hjac1
  have hcub2 : X₂ ^ 3 - P.coeff 2 * X₂ ^ 2 * Y₂ + P.coeff 1 * X₂ * Y₂ ^ 2 - P.coeff 0 * Y₂ ^ 3 =
      (v i1_fin - P.coeff 2 * v i2_fin) ^ 3 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * (d : ℤ) * r := by
    revert hd_NP
    generalize N_P (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
    intro hd_NP
    rw [hX₂, hY₂]
    linear_combination - (v i1_fin - P.coeff 2 * v i2_fin) ^ 3 * r * hd_NP
  have hlin2 : X₂ + Y₂ * N = (v i1_fin - P.coeff 2 * v i2_fin) * (d : ℤ) * r * m_Γ := by
    rw [hX₂, hY₂]
    linear_combination (v i1_fin - P.coeff 2 * v i2_fin) * r * hm_Γ'
  have hjac2 : S_2_V * T_0_V - S_0_V * T_2_V =
      (v i1_fin - P.coeff 2 * v i2_fin) * N_P (v i0_fin) (v i1_fin) (v i2_fin) := by
    dsimp [S_2_V, T_0_V, S_0_V, T_2_V, T_1_V, N_P]; ring
  have hcram2_a0 : (v i1_fin - P.coeff 2 * v i2_fin) * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i0_fin =
      S_0_V * X₂ + T_0_V * Y₂ := by
    dsimp [X₂, Y₂]
    linear_combination - a i0_fin * hjac2
  have hcram2_a2 : (v i1_fin - P.coeff 2 * v i2_fin) * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i2_fin =
      S_2_V * X₂ + T_2_V * Y₂ := by
    dsimp [X₂, Y₂]
    linear_combination - a i2_fin * hjac2
  exact ⟨hcub1, hlin1, hcram1_a1, hcram1_a2, hcub2, hlin2, hcram2_a0, hcram2_a2⟩

/-- **Complete Three-Stratum Universal Binary Cubic & `d * r`-Eliminated System**:
Across all three linear strata of `v ≠ 0` (`vt_0 = v_2`, `vt_1 = v_1 - P_2 v_2`,
`vt_2 = v_0 - P_1 v_2 - P_2 (v_1 - P_2 v_2)`), the bilinear cross-product coordinates
`X_k = -(T_V × a)_{k-1} = r u_0 vt_{k-1}` and `Y_k = (S_V × a)_{k-1} = r u_1 vt_{k-1}`
satisfy:
1. The universal binary cubic norm equation
   `N_Γ(X_k, Y_k) = vt_{k-1}^3 * N_P(v) * d * r`,
2. The `d, r, u`-free root-elimination identity
   `vt_{k-1}^2 * N_P(v) * (X_k + Y_k * N) = N_Γ(X_k, Y_k) * m_Γ`,
3. Universal Cramer reconstruction of all three coordinates `a_0, a_1, a_2`:
   `vt_{k-1} * N_P(v) * a_i = S_{i, V} * X_k + T_{i, V} * Y_k` for `i ∈ {0, 1, 2}`. -/
theorem cubic_codim_one_three_stratum_jacobian_and_dr_elimination
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ : ℤ) (hr : r ≠ 0) (hr_Γ_ne : r_Γ ≠ 0)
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
    let vt_0 : ℤ := v i2_fin
    let vt_1 : ℤ := v i1_fin - P.coeff 2 * v i2_fin
    let vt_2 : ℤ := v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)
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
    let X₁ : ℤ := T_2_V * a i1_fin - T_1_V * a i2_fin
    let Y₁ : ℤ := S_1_V * a i2_fin - S_2_V * a i1_fin
    let X₂ : ℤ := T_0_V * a i2_fin - T_2_V * a i0_fin
    let Y₂ : ℤ := S_2_V * a i0_fin - S_0_V * a i2_fin
    let X₃ : ℤ := T_1_V * a i0_fin - T_0_V * a i1_fin
    let Y₃ : ℤ := S_0_V * a i1_fin - S_1_V * a i0_fin
    (vt_0 ≠ 0 ∨ vt_1 ≠ 0 ∨ vt_2 ≠ 0) ∧
    vt_0 ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * (X₁ + Y₁ * N) =
      (X₁ ^ 3 - P.coeff 2 * X₁ ^ 2 * Y₁ + P.coeff 1 * X₁ * Y₁ ^ 2 - P.coeff 0 * Y₁ ^ 3) * m_Γ ∧
    vt_0 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i0_fin = S_0_V * X₁ + T_0_V * Y₁ ∧
    vt_1 ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * (X₂ + Y₂ * N) =
      (X₂ ^ 3 - P.coeff 2 * X₂ ^ 2 * Y₂ + P.coeff 1 * X₂ * Y₂ ^ 2 - P.coeff 0 * Y₂ ^ 3) * m_Γ ∧
    vt_1 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i1_fin = S_1_V * X₂ + T_1_V * Y₂ ∧
    X₃ ^ 3 - P.coeff 2 * X₃ ^ 2 * Y₃ + P.coeff 1 * X₃ * Y₃ ^ 2 - P.coeff 0 * Y₃ ^ 3 =
      vt_2 ^ 3 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * (d : ℤ) * r ∧
    X₃ + Y₃ * N = vt_2 * (d : ℤ) * r * m_Γ ∧
    vt_2 ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * (X₃ + Y₃ * N) =
      (X₃ ^ 3 - P.coeff 2 * X₃ ^ 2 * Y₃ + P.coeff 1 * X₃ * Y₃ ^ 2 - P.coeff 0 * Y₃ ^ 3) * m_Γ ∧
    vt_2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i0_fin = S_0_V * X₃ + T_0_V * Y₃ ∧
    vt_2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i1_fin = S_1_V * X₃ + T_1_V * Y₃ ∧
    vt_2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i2_fin = S_2_V * X₃ + T_2_V * Y₃ := by
  intro i0_fin i1_fin i2_fin vt_0 vt_1 vt_2 S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V N_P X₁ Y₁ X₂ Y₂ X₃ Y₃
  let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
  let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
  have hexp := cubic_codim_one_explicit_uv_m_gamma_rational_system
    hmonic hdeg3 d hd N r m_Γ r_Γ hr hr_Γ_ne a b v u Q_AV hQ_AV hnorm hdb hm_Γ hr_Γ
  have hNP_ne : N_P (v i0_fin) (v i1_fin) (v i2_fin) ≠ 0 := hexp.1
  have hvt_nz : vt_0 ≠ 0 ∨ vt_1 ≠ 0 ∨ vt_2 ≠ 0 := by
    by_contra! hvt_all_zero
    rcases hvt_all_zero with ⟨hvt0, hvt1, hvt2⟩
    have hv2 : v i2_fin = 0 := hvt0
    have hv1 : v i1_fin = 0 := by dsimp [vt_1] at hvt1; linear_combination hvt1 + P.coeff 2 * hv2
    have hv0 : v i0_fin = 0 := by
      dsimp [vt_2] at hvt2
      linear_combination hvt2 + P.coeff 1 * hv2 + P.coeff 2 * hvt1
    apply hNP_ne
    dsimp [N_P]
    rw [hv0, hv1, hv2]; ring
  have hd_NP : (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin) =
      r ^ 2 * (u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
        P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3) := hexp.2.1
  have ha2_rec : N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i2_fin =
      r * (u j1_fin * T_2_V + u j0_fin * S_2_V) := hexp.2.2.2.2.1
  have ha1_rec : N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i1_fin =
      r * (u j1_fin * T_1_V + u j0_fin * S_1_V) := hexp.2.2.2.2.2.1
  have ha0_rec : N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i0_fin =
      r * (u j1_fin * T_0_V + u j0_fin * S_0_V) := hexp.2.2.2.2.2.2
  have hthue := cubic_codim_one_homogeneous_orthogonality_and_thue_reduction
    hmonic hdeg3 d hd N r r_Γ hr hr_Γ_ne a b v u Q_AV hQ_AV hnorm hdb hr_Γ
  have hY₁ : Y₁ = r * u j1_fin * vt_0 := hthue.2.2.2.1
  have hX₁ : X₁ = r * u j0_fin * vt_0 := hthue.2.2.2.2.1
  have hY₂ : Y₂ = r * u j1_fin * vt_1 := hthue.2.2.2.2.2.1
  have hX₂ : X₂ = r * u j0_fin * vt_1 := hthue.2.2.2.2.2.2.1
  have hY₃ : Y₃ = r * u j1_fin * vt_2 := hthue.2.2.2.2.2.2.2.1
  have hX₃ : X₃ = r * u j0_fin * vt_2 := hthue.2.2.2.2.2.2.2.2.1
  have hjac_sys := cubic_codim_one_universal_binary_cubic_jacobian_system
    hmonic hdeg3 d hd N r m_Γ r_Γ hr hr_Γ_ne a b v u Q_AV hQ_AV hnorm hdb hm_Γ hr_Γ
  have hcub1 : X₁ ^ 3 - P.coeff 2 * X₁ ^ 2 * Y₁ + P.coeff 1 * X₁ * Y₁ ^ 2 - P.coeff 0 * Y₁ ^ 3 =
      vt_0 ^ 3 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * (d : ℤ) * r := hjac_sys.1
  have hlin1 : X₁ + Y₁ * N = vt_0 * (d : ℤ) * r * m_Γ := hjac_sys.2.1
  have hcub2 : X₂ ^ 3 - P.coeff 2 * X₂ ^ 2 * Y₂ + P.coeff 1 * X₂ * Y₂ ^ 2 - P.coeff 0 * Y₂ ^ 3 =
      vt_1 ^ 3 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * (d : ℤ) * r := hjac_sys.2.2.2.2.1
  have hlin2 : X₂ + Y₂ * N = vt_1 * (d : ℤ) * r * m_Γ := hjac_sys.2.2.2.2.2.1
  have hm_Γ' : u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ := hm_Γ
  have hdr_elim (X_k Y_k vt_k NP_v : ℤ)
      (hcub : X_k ^ 3 - P.coeff 2 * X_k ^ 2 * Y_k + P.coeff 1 * X_k * Y_k ^ 2 - P.coeff 0 * Y_k ^ 3 =
        vt_k ^ 3 * NP_v * (d : ℤ) * r)
      (hlin : X_k + Y_k * N = vt_k * (d : ℤ) * r * m_Γ) :
      vt_k ^ 2 * NP_v * (X_k + Y_k * N) =
        (X_k ^ 3 - P.coeff 2 * X_k ^ 2 * Y_k + P.coeff 1 * X_k * Y_k ^ 2 - P.coeff 0 * Y_k ^ 3) * m_Γ := by
    linear_combination vt_k ^ 2 * NP_v * hlin - m_Γ * hcub
  have hdr_elim1 := hdr_elim X₁ Y₁ vt_0 (N_P (v i0_fin) (v i1_fin) (v i2_fin)) hcub1 hlin1
  have hcram1_a0 : vt_0 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i0_fin = S_0_V * X₁ + T_0_V * Y₁ := by
    revert ha0_rec
    generalize N_P (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
    intro ha0_rec
    rw [hX₁, hY₁]
    linear_combination vt_0 * ha0_rec
  have hdr_elim2 := hdr_elim X₂ Y₂ vt_1 (N_P (v i0_fin) (v i1_fin) (v i2_fin)) hcub2 hlin2
  have hcram2_a1 : vt_1 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i1_fin = S_1_V * X₂ + T_1_V * Y₂ := by
    revert ha1_rec
    generalize N_P (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
    intro ha1_rec
    rw [hX₂, hY₂]
    linear_combination vt_1 * ha1_rec
  have hcub3 : X₃ ^ 3 - P.coeff 2 * X₃ ^ 2 * Y₃ + P.coeff 1 * X₃ * Y₃ ^ 2 - P.coeff 0 * Y₃ ^ 3 =
      vt_2 ^ 3 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * (d : ℤ) * r := by
    revert hd_NP
    generalize N_P (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
    intro hd_NP
    rw [hX₃, hY₃]
    linear_combination - vt_2 ^ 3 * r * hd_NP
  have hlin3 : X₃ + Y₃ * N = vt_2 * (d : ℤ) * r * m_Γ := by
    rw [hX₃, hY₃]
    linear_combination vt_2 * r * hm_Γ'
  have hdr_elim3 := hdr_elim X₃ Y₃ vt_2 (N_P (v i0_fin) (v i1_fin) (v i2_fin)) hcub3 hlin3
  have hcram3_a0 : vt_2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i0_fin = S_0_V * X₃ + T_0_V * Y₃ := by
    revert ha0_rec
    generalize N_P (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
    intro ha0_rec
    rw [hX₃, hY₃]
    linear_combination vt_2 * ha0_rec
  have hcram3_a1 : vt_2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i1_fin = S_1_V * X₃ + T_1_V * Y₃ := by
    revert ha1_rec
    generalize N_P (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
    intro ha1_rec
    rw [hX₃, hY₃]
    linear_combination vt_2 * ha1_rec
  have hcram3_a2 : vt_2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * a i2_fin = S_2_V * X₃ + T_2_V * Y₃ := by
    revert ha2_rec
    generalize N_P (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
    intro ha2_rec
    rw [hX₃, hY₃]
    linear_combination vt_2 * ha2_rec
  exact ⟨hvt_nz, hdr_elim1, hcram1_a0, hdr_elim2, hcram2_a1, hcub3, hlin3, hdr_elim3,
    hcram3_a0, hcram3_a1, hcram3_a2⟩

/-- **Universal Uniqueness from Jacobian Coordinates `(X_k, Y_k)` and `(v, m_Γ)` Across All Strata**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), if two solutions to the codimension-1
system share the same `v` and `m_Γ` and the same Jacobian coordinates `(X_k, Y_k)` on the active
stratum of `vt = (v_2, v_1 - P_2 v_2, v_0 - P_1 v_2 - P_2 (v_1 - P_2 v_2))`, then:
1. Unconditionally (without assuming `r₁ = r₂` or `d₁ = d₂`):
   `a₁ = a₂`, `N₁ = N₂`, and `(d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₂`.
2. Moreover, if any one of `r₁ = r₂`, `d₁ = d₂`, `u₁ 1 = u₂ 1`, or `m₁ = m₂` holds, then the entire
   13-tuple `(r, u, a, b, d, N, r_Γ, m, k, Q_AB, Q_AV)` is uniquely determined. -/
theorem unique_of_cubic_codim_one_jacobian_coords_v_and_m_gamma
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r₁ r₂ m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hr_Γ₁_ne : r_Γ₁ ≠ 0) (hr_Γ₂_ne : r_Γ₂ ≠ 0)
    (a₁ a₂ b₁ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ) (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r₁ * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r₂ * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r₁ * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
      C r₂ * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₁ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r₁)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
      a₂ (i.cast (AdjoinRoot.powerBasis'_dim hmonic)) • (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r₂)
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
    (hu₁_1_ne : u₁ ⟨1, by omega⟩ ≠ 0)
    (hjac_eq :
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
      let T_0_V : ℤ := - P.coeff 0 * S_2_V
      (v i2_fin ≠ 0 →
        T_2_V * a₁ i1_fin - T_1_V * a₁ i2_fin = T_2_V * a₂ i1_fin - T_1_V * a₂ i2_fin ∧
        S_1_V * a₁ i2_fin - S_2_V * a₁ i1_fin = S_1_V * a₂ i2_fin - S_2_V * a₂ i1_fin) ∧
      (v i2_fin = 0 ∧ v i1_fin ≠ 0 →
        T_0_V * a₁ i2_fin - T_2_V * a₁ i0_fin = T_0_V * a₂ i2_fin - T_2_V * a₂ i0_fin ∧
        S_2_V * a₁ i0_fin - S_0_V * a₁ i2_fin = S_2_V * a₂ i0_fin - S_0_V * a₂ i2_fin) ∧
      (v i2_fin = 0 ∧ v i1_fin = 0 ∧ v i0_fin ≠ 0 →
        T_1_V * a₁ i0_fin - T_0_V * a₁ i1_fin = T_1_V * a₂ i0_fin - T_0_V * a₂ i1_fin ∧
        S_0_V * a₁ i1_fin - S_1_V * a₁ i0_fin = S_0_V * a₂ i1_fin - S_1_V * a₂ i0_fin)) :
    (a₁ = a₂ ∧ N₁ = N₂ ∧ (d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₂) ∧
    ((r₁ = r₂ ∨ d₁ = d₂ ∨ u₁ ⟨1, by omega⟩ = u₂ ⟨1, by omega⟩ ∨ (m₁ ≠ 0 ∧ m₁ = m₂)) →
      r₁ = r₂ ∧ u₁ = u₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
      r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂) := by
  let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
  let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
  let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
  have hexp₁ := cubic_codim_one_explicit_uv_m_gamma_rational_system
    hmonic hdeg3 d₁ hd₁ N₁ r₁ m_Γ r_Γ₁ hr₁ hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hm_Γ₁ hr_Γ₁
  have hNP_ne := hexp₁.1
  have hv_ne : ∃ i : Fin P.natDegree, v i ≠ 0 := by
    by_contra! hv0
    apply hNP_ne
    have h0 : v i0_fin = 0 := hv0 i0_fin
    have h1 : v i1_fin = 0 := hv0 i1_fin
    have h2 : v i2_fin = 0 := hv0 i2_fin
    rw [h0, h1, h2]; ring
  have hjac₁ := cubic_codim_one_universal_binary_cubic_jacobian_system
    hmonic hdeg3 d₁ hd₁ N₁ r₁ m_Γ r_Γ₁ hr₁ hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hm_Γ₁ hr_Γ₁
  have hjac₂ := cubic_codim_one_universal_binary_cubic_jacobian_system
    hmonic hdeg3 d₂ hd₂ N₂ r₂ m_Γ r_Γ₂ hr₂ hr_Γ₂_ne a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hm_Γ₂ hr_Γ₂
  have h3₁ := cubic_codim_one_three_stratum_jacobian_and_dr_elimination
    hmonic hdeg3 d₁ hd₁ N₁ r₁ m_Γ r_Γ₁ hr₁ hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hm_Γ₁ hr_Γ₁
  have h3₂ := cubic_codim_one_three_stratum_jacobian_and_dr_elimination
    hmonic hdeg3 d₂ hd₂ N₂ r₂ m_Γ r_Γ₂ hr₂ hr_Γ₂_ne a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hm_Γ₂ hr_Γ₂
  have ha_stratum :
      (v i2_fin ≠ 0 → a₁ i1_fin = a₂ i1_fin ∧ a₁ i2_fin = a₂ i2_fin) ∧
      (v i2_fin = 0 ∧ v i1_fin ≠ 0 → a₁ i0_fin = a₂ i0_fin ∧ a₁ i2_fin = a₂ i2_fin) ∧
      (v i2_fin = 0 ∧ v i1_fin = 0 ∧ v i0_fin ≠ 0 → a₁ i0_fin = a₂ i0_fin ∧ a₁ i1_fin = a₂ i1_fin) := by
    refine ⟨?_, ?_, ?_⟩
    · intro hv2_ne
      rcases hjac_eq.1 hv2_ne with ⟨hX1_eq, hY1_eq⟩
      have hden_ne := mul_ne_zero hv2_ne hNP_ne
      have ha1_1 := hjac₁.2.2.1
      have ha1_2 := hjac₂.2.2.1
      have ha2_1 := hjac₁.2.2.2.1
      have ha2_2 := hjac₂.2.2.2.1
      refine ⟨mul_left_cancel₀ hden_ne ?_, mul_left_cancel₀ hden_ne ?_⟩
      · rw [ha1_1, ha1_2, hX1_eq, hY1_eq]
      · rw [ha2_1, ha2_2, hX1_eq, hY1_eq]
    · intro ⟨hv2_0, hv1_ne⟩
      rcases hjac_eq.2.1 ⟨hv2_0, hv1_ne⟩ with ⟨hX2_eq, hY2_eq⟩
      have hvt1_ne : v i1_fin - P.coeff 2 * v i2_fin ≠ 0 := by rw [hv2_0]; ring_nf; exact hv1_ne
      have hden_ne := mul_ne_zero hvt1_ne hNP_ne
      have ha0_1 := hjac₁.2.2.2.2.2.2.1
      have ha0_2 := hjac₂.2.2.2.2.2.2.1
      have ha2_1 := hjac₁.2.2.2.2.2.2.2
      have ha2_2 := hjac₂.2.2.2.2.2.2.2
      refine ⟨mul_left_cancel₀ hden_ne ?_, mul_left_cancel₀ hden_ne ?_⟩
      · rw [ha0_1, ha0_2, hX2_eq, hY2_eq]
      · rw [ha2_1, ha2_2, hX2_eq, hY2_eq]
    · intro ⟨hv2_0, hv1_0, hv0_ne⟩
      rcases hjac_eq.2.2 ⟨hv2_0, hv1_0, hv0_ne⟩ with ⟨hX3_eq, hY3_eq⟩
      have hvt2_ne : v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin) ≠ 0 := by
        rw [hv2_0, hv1_0]; ring_nf; exact hv0_ne
      have hden_ne := mul_ne_zero hvt2_ne hNP_ne
      have ha0_1 := h3₁.2.2.2.2.2.2.2.2.1
      have ha0_2 := h3₂.2.2.2.2.2.2.2.2.1
      have ha1_1 := h3₁.2.2.2.2.2.2.2.2.2.1
      have ha1_2 := h3₂.2.2.2.2.2.2.2.2.2.1
      refine ⟨mul_left_cancel₀ hden_ne ?_, mul_left_cancel₀ hden_ne ?_⟩
      · rw [ha0_1, ha0_2, hX3_eq, hY3_eq]
      · rw [ha1_1, ha1_2, hX3_eq, hY3_eq]
  have ⟨ha_eq, hN_eq⟩ := unique_a_and_N_of_cubic_codim_one_two_a_coords_v_and_m_gamma
    hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r₁ r₂ m_Γ r_Γ₁ r_Γ₂ hr₁ hr₂ hr_Γ₁_ne hr_Γ₂_ne
    a₁ a₂ b₁ b₂ v u₁ u₂ Q_AV₁ Q_AV₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
    hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hv_ne hu₁_1_ne ha_stratum
  have hdr_eq : (d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₂ := by
    rw [← hnorm₁, ← hnorm₂, ha_eq]
  refine ⟨⟨ha_eq, hN_eq, hdr_eq⟩, ?_⟩
  intro hscale
  have hr_eq : r₁ = r₂ := by
    rcases hscale with hr_eq | hd_eq | hu1_eq | ⟨hm_ne, hm_eq⟩
    · exact hr_eq
    · apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd₁)
      rw [hdr_eq, hd_eq]
    · exact (unique_of_cubic_codim_one_two_a_coords_v_u1_and_m_gamma_without_r
        hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r₁ r₂ m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂
        hr₁ hr₂ hr_Γ₁_ne hr_Γ₂_ne a₁ a₂ b₁ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
        hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂ hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂
        hm₁ hm₂ hk₁ hk₂ hv_ne hu₁_1_ne hu1_eq ha_stratum).1
    · have hd_cast_eq : (d₁ : ℤ) = (d₂ : ℤ) := by
        apply mul_right_cancel₀ hm_ne
        rw [← hm₁, hN_eq, hm₂, hm_eq]
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd₁)
      rw [hdr_eq, ← hd_cast_eq]
  subst ha_eq; subst hr_eq
  have hfull := unique_of_cubic_codim_one_av_and_m_gamma
    hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r₁ m_Γ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr₁
    a₁ b₁ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
    hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
    hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_1_ne
  exact ⟨rfl, hfull.1, rfl, hfull.2⟩

/-- **Universal Bilinear Divisor Factorization in Jacobian Coordinates `(X_k, Y_k)` Across All Strata (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), on every stratum `k ∈ {1, 2, 3}` of
`vt = (v_2, v_1 - P_2 v_2, v_0 - P_1 v_2 - P_2 (v_1 - P_2 v_2))`, the Jacobian coordinates
`(X_k, Y_k)` satisfy the exact divisor factorization
`Y_k * (vt_{k-1}^2 * N_P(v) * N + (P_2 * X_k^2 - P_1 * X_k * Y_k + P_0 * Y_k^2) * m_Γ) = X_k * (X_k^2 * m_Γ - vt_{k-1}^2 * N_P(v))`,
where the right-hand side depends only on `(X_k, v, m_Γ)` and is completely independent of `Y_k, N, d, r`.
In particular, `Y_k ∣ X_k * (X_k^2 * m_Γ - vt_{k-1}^2 * N_P(v))` on every stratum, and `Y_k ≠ 0` whenever `vt_{k-1} ≠ 0` and `u_1 ≠ 0`. -/
theorem cubic_codim_one_jacobian_divisor_factorization
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ : ℤ) (hr : r ≠ 0) (hr_Γ_ne : r_Γ ≠ 0)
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
      P.coeff 1 * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u ⟨1, by omega⟩ ^ 3 = (d : ℤ) * r_Γ)
    (hu_1_ne : u ⟨1, by omega⟩ ≠ 0) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let vt_0 : ℤ := v i2_fin
    let vt_1 : ℤ := v i1_fin - P.coeff 2 * v i2_fin
    let vt_2 : ℤ := v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)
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
    let X₁ : ℤ := T_2_V * a i1_fin - T_1_V * a i2_fin
    let Y₁ : ℤ := S_1_V * a i2_fin - S_2_V * a i1_fin
    let X₂ : ℤ := T_0_V * a i2_fin - T_2_V * a i0_fin
    let Y₂ : ℤ := S_2_V * a i0_fin - S_0_V * a i2_fin
    let X₃ : ℤ := T_1_V * a i0_fin - T_0_V * a i1_fin
    let Y₃ : ℤ := S_0_V * a i1_fin - S_1_V * a i0_fin
    Y₁ * (vt_0 ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * N +
      (P.coeff 2 * X₁ ^ 2 - P.coeff 1 * X₁ * Y₁ + P.coeff 0 * Y₁ ^ 2) * m_Γ) =
      X₁ * (X₁ ^ 2 * m_Γ - vt_0 ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin)) ∧
    Y₁ ∣ X₁ * (X₁ ^ 2 * m_Γ - vt_0 ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin)) ∧
    (vt_0 ≠ 0 → Y₁ ≠ 0) ∧
    Y₂ * (vt_1 ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * N +
      (P.coeff 2 * X₂ ^ 2 - P.coeff 1 * X₂ * Y₂ + P.coeff 0 * Y₂ ^ 2) * m_Γ) =
      X₂ * (X₂ ^ 2 * m_Γ - vt_1 ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin)) ∧
    Y₂ ∣ X₂ * (X₂ ^ 2 * m_Γ - vt_1 ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin)) ∧
    (vt_1 ≠ 0 → Y₂ ≠ 0) ∧
    Y₃ * (vt_2 ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin) * N +
      (P.coeff 2 * X₃ ^ 2 - P.coeff 1 * X₃ * Y₃ + P.coeff 0 * Y₃ ^ 2) * m_Γ) =
      X₃ * (X₃ ^ 2 * m_Γ - vt_2 ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin)) ∧
    Y₃ ∣ X₃ * (X₃ ^ 2 * m_Γ - vt_2 ^ 2 * N_P (v i0_fin) (v i1_fin) (v i2_fin)) ∧
    (vt_2 ≠ 0 → Y₃ ≠ 0) := by
  intro i0_fin i1_fin i2_fin vt_0 vt_1 vt_2 S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V N_P X₁ Y₁ X₂ Y₂ X₃ Y₃
  have h3 := cubic_codim_one_three_stratum_jacobian_and_dr_elimination
    hmonic hdeg3 d hd N r m_Γ r_Γ hr hr_Γ_ne a b v u Q_AV hQ_AV hnorm hdb hm_Γ hr_Γ
  have hdr1 := h3.2.1
  have hdr2 := h3.2.2.2.1
  have hdr3 := h3.2.2.2.2.2.2.2.1
  have hthue := cubic_codim_one_homogeneous_orthogonality_and_thue_reduction
    hmonic hdeg3 d hd N r r_Γ hr hr_Γ_ne a b v u Q_AV hQ_AV hnorm hdb hr_Γ
  have hY₁ : Y₁ = r * u ⟨1, by omega⟩ * vt_0 := hthue.2.2.2.1
  have hY₂ : Y₂ = r * u ⟨1, by omega⟩ * vt_1 := hthue.2.2.2.2.2.1
  have hY₃ : Y₃ = r * u ⟨1, by omega⟩ * vt_2 := hthue.2.2.2.2.2.2.2.1
  have hfac (X_k Y_k vt_k NP_v : ℤ)
      (hdr : vt_k ^ 2 * NP_v * (X_k + Y_k * N) =
        (X_k ^ 3 - P.coeff 2 * X_k ^ 2 * Y_k + P.coeff 1 * X_k * Y_k ^ 2 - P.coeff 0 * Y_k ^ 3) * m_Γ) :
      Y_k * (vt_k ^ 2 * NP_v * N + (P.coeff 2 * X_k ^ 2 - P.coeff 1 * X_k * Y_k + P.coeff 0 * Y_k ^ 2) * m_Γ) =
        X_k * (X_k ^ 2 * m_Γ - vt_k ^ 2 * NP_v) := by
    linear_combination hdr
  have hfac1 := hfac X₁ Y₁ vt_0 (N_P (v i0_fin) (v i1_fin) (v i2_fin)) hdr1
  have hfac2 := hfac X₂ Y₂ vt_1 (N_P (v i0_fin) (v i1_fin) (v i2_fin)) hdr2
  have hfac3 := hfac X₃ Y₃ vt_2 (N_P (v i0_fin) (v i1_fin) (v i2_fin)) hdr3
  have hru1_ne : r * u ⟨1, by omega⟩ ≠ 0 := mul_ne_zero hr hu_1_ne
  exact ⟨hfac1, ⟨_, hfac1.symm⟩, fun hvt0 ↦ by rw [hY₁]; exact mul_ne_zero hru1_ne hvt0,
    hfac2, ⟨_, hfac2.symm⟩, fun hvt1 ↦ by rw [hY₂]; exact mul_ne_zero hru1_ne hvt1,
    hfac3, ⟨_, hfac3.symm⟩, fun hvt2 ↦ by rw [hY₃]; exact mul_ne_zero hru1_ne hvt2⟩

/-- **Stratum-Free `(r, v, u_0, u_1, m_Γ)` Divisor Factorization and Branch Trichotomy (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), every solution to the codimension-1
system with `r ≠ 0`, `r_Γ ≠ 0`, and `u_1 ≠ 0` satisfies the stratum-free divisor identities:
1. `u_1 * (r_Γ * N + (P_2 * u_0^2 - P_1 * u_0 * u_1 + P_0 * u_1^2) * m_Γ) = u_0 * (u_0^2 * m_Γ - r_Γ)`,
2. `u_1 * (N_P(v) * N + r^2 * (P_2 * u_0^2 - P_1 * u_0 * u_1 + P_0 * u_1^2) * m_Γ) = u_0 * (r^2 * u_0^2 * m_Γ - N_P(v))`,
3. Consequently, every solution falls into one of three disjoint branches:
   - **Generic Divisor Branch**: `u_0 * (r^2 * u_0^2 * m_Γ - N_P(v)) ≠ 0` and `u_1 ∣ u_0 * (u_0^2 * m_Γ - r_Γ)` (which divides `u_0 * (r^2 * u_0^2 * m_Γ - N_P(v))`),
   - **Branch A (`u_0 = 0`)**: `u_0 = 0`, `r_Γ * N = - P_0 * u_1^2 * m_Γ`, and `- P_0 * r^2 * u_1^3 = d * N_P(v)`,
   - **Branch B (`u_0 ≠ 0 ∧ r^2 * u_0^2 * m_Γ = N_P(v)`)**: `u_0^2 * m_Γ = r_Γ`, `r^2 * u_0^2 ∣ N_P(v)`, and `u_0^2 * (N + P_2) = u_1 * (P_1 * u_0 - P_0 * u_1)`. -/
theorem cubic_codim_one_uv_m_gamma_divisor_trichotomy
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ : ℤ) (hr : r ≠ 0) (hr_Γ_ne : r_Γ ≠ 0)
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
      P.coeff 1 * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u ⟨1, by omega⟩ ^ 3 = (d : ℤ) * r_Γ)
    (hu_1_ne : u ⟨1, by omega⟩ ≠ 0) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ ∧
    u j1_fin * (r_Γ * N + (P.coeff 2 * u j0_fin ^ 2 - P.coeff 1 * u j0_fin * u j1_fin + P.coeff 0 * u j1_fin ^ 2) * m_Γ) =
      u j0_fin * (u j0_fin ^ 2 * m_Γ - r_Γ) ∧
    u j1_fin * (N_P (v i0_fin) (v i1_fin) (v i2_fin) * N +
      r ^ 2 * (P.coeff 2 * u j0_fin ^ 2 - P.coeff 1 * u j0_fin * u j1_fin + P.coeff 0 * u j1_fin ^ 2) * m_Γ) =
      u j0_fin * (r ^ 2 * u j0_fin ^ 2 * m_Γ - N_P (v i0_fin) (v i1_fin) (v i2_fin)) ∧
    ((u j0_fin * (r ^ 2 * u j0_fin ^ 2 * m_Γ - N_P (v i0_fin) (v i1_fin) (v i2_fin)) ≠ 0 ∧
        u j1_fin ∣ u j0_fin * (u j0_fin ^ 2 * m_Γ - r_Γ) ∧
        u j1_fin ∣ u j0_fin * (r ^ 2 * u j0_fin ^ 2 * m_Γ - N_P (v i0_fin) (v i1_fin) (v i2_fin))) ∨
      (u j0_fin = 0 ∧ r_Γ * N = - P.coeff 0 * u j1_fin ^ 2 * m_Γ ∧
        - P.coeff 0 * r ^ 2 * u j1_fin ^ 3 = (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin)) ∨
      (u j0_fin ≠ 0 ∧ r ^ 2 * u j0_fin ^ 2 * m_Γ = N_P (v i0_fin) (v i1_fin) (v i2_fin) ∧
        u j0_fin ^ 2 * m_Γ = r_Γ ∧
        r ^ 2 * u j0_fin ^ 2 ∣ N_P (v i0_fin) (v i1_fin) (v i2_fin) ∧
        u j0_fin ^ 2 * (N + P.coeff 2) = u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin))) := by
  intro i0_fin i1_fin i2_fin j0_fin j1_fin N_P
  have hNP_eq : N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ :=
    cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
      hmonic hdeg3 d hd N r r_Γ hr a b v u Q_AV hQ_AV hnorm hdb hr_Γ
  have hm_Γ' : u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ := hm_Γ
  have hr_Γ' : u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
      P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3 = (d : ℤ) * r_Γ := hr_Γ
  have hdiv_r_Γ : u j1_fin * (r_Γ * N +
      (P.coeff 2 * u j0_fin ^ 2 - P.coeff 1 * u j0_fin * u j1_fin + P.coeff 0 * u j1_fin ^ 2) * m_Γ) =
      u j0_fin * (u j0_fin ^ 2 * m_Γ - r_Γ) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd)
    linear_combination (d : ℤ) * r_Γ * hm_Γ' - (d : ℤ) * m_Γ * hr_Γ'
  have hdiv_NP : u j1_fin * (N_P (v i0_fin) (v i1_fin) (v i2_fin) * N +
      r ^ 2 * (P.coeff 2 * u j0_fin ^ 2 - P.coeff 1 * u j0_fin * u j1_fin + P.coeff 0 * u j1_fin ^ 2) * m_Γ) =
      u j0_fin * (r ^ 2 * u j0_fin ^ 2 * m_Γ - N_P (v i0_fin) (v i1_fin) (v i2_fin)) := by
    rw [hNP_eq]
    linear_combination r ^ 2 * hdiv_r_Γ
  refine ⟨hNP_eq, hdiv_r_Γ, hdiv_NP, ?_⟩
  by_cases hu0_zero : u j0_fin = 0
  · right; left
    have hN_brA : r_Γ * N = - P.coeff 0 * u j1_fin ^ 2 * m_Γ := by
      apply mul_left_cancel₀ hu_1_ne
      rw [hu0_zero] at hdiv_r_Γ
      linear_combination hdiv_r_Γ
    have hd_brA : - P.coeff 0 * r ^ 2 * u j1_fin ^ 3 = (d : ℤ) * N_P (v i0_fin) (v i1_fin) (v i2_fin) := by
      rw [hNP_eq]
      rw [hu0_zero] at hr_Γ'
      linear_combination r ^ 2 * hr_Γ'
    exact ⟨hu0_zero, hN_brA, hd_brA⟩
  · by_cases hbranchB : r ^ 2 * u j0_fin ^ 2 * m_Γ - N_P (v i0_fin) (v i1_fin) (v i2_fin) = 0
    · right; right
      have hm_Γ_eq : r ^ 2 * u j0_fin ^ 2 * m_Γ = N_P (v i0_fin) (v i1_fin) (v i2_fin) := by
        linear_combination hbranchB
      have hu0_sq_m : u j0_fin ^ 2 * m_Γ = r_Γ := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hr)
        linear_combination hm_Γ_eq + hNP_eq
      have hm_Γ_ne : m_Γ ≠ 0 := by
        intro hm0; apply hr_Γ_ne; rw [← hu0_sq_m, hm0, mul_zero]
      have hquad_brB : u j0_fin ^ 2 * (N + P.coeff 2) = u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) := by
        apply mul_left_cancel₀ (mul_ne_zero hu_1_ne hm_Γ_ne)
        linear_combination hdiv_r_Γ + (u j1_fin * N + u j0_fin) * hu0_sq_m
      exact ⟨hu0_zero, hm_Γ_eq, hu0_sq_m, ⟨m_Γ, hm_Γ_eq.symm⟩, hquad_brB⟩
    · left
      exact ⟨mul_ne_zero hu0_zero hbranchB, ⟨_, hdiv_r_Γ.symm⟩, ⟨_, hdiv_NP.symm⟩⟩

/-- **Uniqueness on the Degenerate Branches (`u_0 = 0` and `r^2 * u_0^2 * m_Γ = N_P(v)`) (`g = 3`)**:
1. On Branch A (`u_0 = 0`), `(r, v, u_1, m_Γ)` uniquely determines the entire 13-tuple
   `(u, a, b, d, N, r_Γ, m, k, Q_AB, Q_AV)`.
2. On Branch B (`u_0 ≠ 0 ∧ r^2 * u_0^2 * m_Γ = N_P(v)`), `(r, v, u_0, u_1)` alone (without `m_Γ`!)
   uniquely determines `(m_Γ, a, b, d, N, r_Γ, m, k, Q_AB, Q_AV)`. -/
theorem unique_of_cubic_codim_one_uv_m_gamma_degenerate_branches
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ) (hr : r ≠ 0)
    (a₁ a₂ b₁ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ) (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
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
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ₁)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ₂)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
      P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
      P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (hu₁_1_ne : u₁ ⟨1, by omega⟩ ≠ 0)
    (hr_Γ₁_ne : r_Γ₁ ≠ 0) :
    ((u₁ ⟨0, by omega⟩ = 0 ∧ u₂ ⟨0, by omega⟩ = 0 ∧ u₁ ⟨1, by omega⟩ = u₂ ⟨1, by omega⟩ ∧ m_Γ₁ = m_Γ₂) →
      u₁ = u₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
      r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂) ∧
    ((u₁ = u₂ ∧ u₁ ⟨0, by omega⟩ ≠ 0 ∧ u₁ ⟨0, by omega⟩ ^ 2 * m_Γ₁ = r_Γ₁ ∧ u₂ ⟨0, by omega⟩ ^ 2 * m_Γ₂ = r_Γ₂) →
      m_Γ₁ = m_Γ₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
      r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂) := by
  have hNP₁ := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d₁ hd₁ N₁ r r_Γ₁ hr a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hr_Γ₁
  have hNP₂ := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d₂ hd₂ N₂ r r_Γ₂ hr a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hr_Γ₂
  have hr_Γ_eq : r_Γ₁ = r_Γ₂ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    exact hNP₁.symm.trans hNP₂
  refine ⟨?_, ?_⟩
  · rintro ⟨hu0_1, hu0_2, hu1_eq, hm_Γ_eq⟩
    have hu_eq : u₁ = u₂ := by
      ext ⟨j, hj⟩
      have hj2 : j = 0 ∨ j = 1 := by omega
      rcases hj2 with rfl | rfl
      · exact hu0_1.trans hu0_2.symm
      · exact hu1_eq
    subst hu_eq; subst hm_Γ_eq
    have hNΓ_ne : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
        P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 ≠ 0 := by
      rw [hr_Γ₁]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hd₁) hr_Γ₁_ne
    exact ⟨rfl, unique_of_cubic_codim_one_uv_and_m_gamma
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ₁ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
      a₁ a₂ b₁ b₂ v u₁ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_1_ne hNΓ_ne⟩
  · rintro ⟨hu_eq, hu0_ne, hm1_eq, hm2_eq⟩
    subst hu_eq
    have hm_Γ_eq : m_Γ₁ = m_Γ₂ := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hu0_ne)
      rw [hm1_eq, hm2_eq, hr_Γ_eq]
    subst hm_Γ_eq
    have hNΓ_ne : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
        P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 ≠ 0 := by
      rw [hr_Γ₁]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hd₁) hr_Γ₁_ne
    exact ⟨rfl, unique_of_cubic_codim_one_uv_and_m_gamma
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ₁ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
      a₁ a₂ b₁ b₂ v u₁ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_1_ne hNΓ_ne⟩

/-- **Universal 4-Component `u_1`-Divisor Theorem and Exact Linear `b`-System on `r_Γ = u_0^2 * m_Γ` (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`), every solution to the codimension-1
system with `r ≠ 0`, `r_Γ ≠ 0`, and `u_1 ≠ 0` satisfies the four universal `u_1`-divisibility identities:
1. `u_1 * (r_Γ * b_2 - m_Γ * (u_0 * v_1 - u_1 * v_0)) = (r_Γ - u_0^2 * m_Γ) * v_2`,
2. `u_1 * (r_Γ * b_1 - m_Γ * ((u_0 - P_2 * u_1) * v_0 + P_2 * u_0 * v_1 - (P_1 * u_0 - P_0 * u_1) * v_2)) = (r_Γ - u_0^2 * m_Γ) * v_1`,
3. `u_1 * (r_Γ * b_0 - m_Γ * ((P_2 * u_0 - P_1 * u_1) * v_0 + P_0 * u_1 * v_1 - P_0 * u_0 * v_2)) = (r_Γ - u_0^2 * m_Γ) * v_0`,
4. `u_1 * (r_Γ * N + (P_2 * u_0^2 - P_1 * u_0 * u_1 + P_0 * u_1^2) * m_Γ) = - (r_Γ - u_0^2 * m_Γ) * u_0`.
Consequently, every solution falls into one of two disjoint cases:
- **Case 1 (`r^2 * u_0^2 * m_Γ ≠ N_P(v)`, i.e. `r_Γ ≠ u_0^2 * m_Γ`)**:
  At least one of `(r_Γ - u_0^2 * m_Γ) * v_i` (`i ∈ {0, 1, 2}`) is non-zero, and `u_1` divides all four integers
  `(r_Γ - u_0^2 * m_Γ) * v_0`, `(r_Γ - u_0^2 * m_Γ) * v_1`, `(r_Γ - u_0^2 * m_Γ) * v_2`, and `(r_Γ - u_0^2 * m_Γ) * u_0`
  (which depend only on `(r, v, u_0, m_Γ)`).
- **Case 2 (`r^2 * u_0^2 * m_Γ = N_P(v)`, i.e. `r_Γ = u_0^2 * m_Γ`)**:
  Both `(r * u_0)^2` and `m_Γ` divide `N_P(v) ≠ 0`, `m_Γ` is uniquely determined by `(r, v, u_0)`, and `(b_0, b_1, b_2, N)`
  satisfies the exact linear system:
  - `u_0^2 * b_2 = u_0 * v_1 - u_1 * v_0`,
  - `u_0^2 * b_1 = (u_0 - P_2 * u_1) * v_0 + P_2 * u_0 * v_1 - (P_1 * u_0 - P_0 * u_1) * v_2`,
  - `u_0^2 * b_0 = (P_2 * u_0 - P_1 * u_1) * v_0 + P_0 * u_1 * v_1 - P_0 * u_0 * v_2`,
  - `u_0^2 * (N + P_2) = u_1 * (P_1 * u_0 - P_0 * u_1)`. -/
theorem cubic_codim_one_universal_u1_divisor_and_branchB_b_system
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ m k : ℤ) (hr : r ≠ 0) (hr_Γ_ne : r_Γ ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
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
      P.coeff 1 * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u ⟨1, by omega⟩ ^ 3 = (d : ℤ) * r_Γ)
    (hm : N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m)
    (hk : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ * N + a ⟨2, by omega⟩ * N ^ 2 = (d : ℤ) * k)
    (hu_1_ne : u ⟨1, by omega⟩ ≠ 0) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let N_P : ℤ → ℤ → ℤ → ℤ := fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    u j1_fin * (r_Γ * b i2_fin - m_Γ * (u j0_fin * v i1_fin - u j1_fin * v i0_fin)) =
      (r_Γ - u j0_fin ^ 2 * m_Γ) * v i2_fin ∧
    u j1_fin * (r_Γ * b i1_fin - m_Γ * ((u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin +
      P.coeff 2 * u j0_fin * v i1_fin - (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin)) =
      (r_Γ - u j0_fin ^ 2 * m_Γ) * v i1_fin ∧
    u j1_fin * (r_Γ * b i0_fin - m_Γ * ((P.coeff 2 * u j0_fin - P.coeff 1 * u j1_fin) * v i0_fin +
      P.coeff 0 * u j1_fin * v i1_fin - P.coeff 0 * u j0_fin * v i2_fin)) =
      (r_Γ - u j0_fin ^ 2 * m_Γ) * v i0_fin ∧
    ((r_Γ - u j0_fin ^ 2 * m_Γ ≠ 0 ∧
        ((r_Γ - u j0_fin ^ 2 * m_Γ) * v i2_fin ≠ 0 ∨
          (r_Γ - u j0_fin ^ 2 * m_Γ) * v i1_fin ≠ 0 ∨
          (r_Γ - u j0_fin ^ 2 * m_Γ) * v i0_fin ≠ 0) ∧
        u j1_fin ∣ (r_Γ - u j0_fin ^ 2 * m_Γ) * v i2_fin ∧
        u j1_fin ∣ (r_Γ - u j0_fin ^ 2 * m_Γ) * v i1_fin ∧
        u j1_fin ∣ (r_Γ - u j0_fin ^ 2 * m_Γ) * v i0_fin ∧
        u j1_fin ∣ (r_Γ - u j0_fin ^ 2 * m_Γ) * u j0_fin) ∨
      (r_Γ = u j0_fin ^ 2 * m_Γ ∧
        (r * u j0_fin) ^ 2 * m_Γ = N_P (v i0_fin) (v i1_fin) (v i2_fin) ∧
        u j0_fin ^ 2 * b i2_fin = u j0_fin * v i1_fin - u j1_fin * v i0_fin ∧
        u j0_fin ^ 2 * b i1_fin = (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin +
          P.coeff 2 * u j0_fin * v i1_fin - (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin ∧
        u j0_fin ^ 2 * b i0_fin = (P.coeff 2 * u j0_fin - P.coeff 1 * u j1_fin) * v i0_fin +
          P.coeff 0 * u j1_fin * v i1_fin - P.coeff 0 * u j0_fin * v i2_fin ∧
        u j0_fin ^ 2 * (N + P.coeff 2) = u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin))) := by
  intro i0_fin i1_fin i2_fin j0_fin j1_fin N_P
  have hrec := cubic_codim_one_complete_rational_reconstruction
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr hr_Γ_ne a b v u Q_AB Q_AV
    hQ_AB hQ_AV hnorm hdb hm_Γ hr_Γ hm hk
  have hNP_ne : N_P (v i0_fin) (v i1_fin) (v i2_fin) ≠ 0 := hrec.1
  have hb2_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * b i2_fin =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i2_fin -
        r ^ 2 * m_Γ * (u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin + u j1_fin ^ 2 * v i0_fin) :=
    hrec.2.2.2.2.2.2.1
  have hb1_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * b i1_fin =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i1_fin -
        r ^ 2 * m_Γ * (((-P.coeff 2 * u j0_fin ^ 2 + P.coeff 1 * u j0_fin * u j1_fin - P.coeff 0 * u j1_fin ^ 2) * v i2_fin +
          u j0_fin ^ 2 * v i1_fin - u j0_fin * u j1_fin * v i0_fin) +
          P.coeff 2 * (u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin + u j1_fin ^ 2 * v i0_fin)) :=
    hrec.2.2.2.2.2.2.2.1
  have hb0_NP : N_P (v i0_fin) (v i1_fin) (v i2_fin) * u j1_fin * b i0_fin =
      N_P (v i0_fin) (v i1_fin) (v i2_fin) * v i0_fin -
        r ^ 2 * m_Γ * ((-u j0_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin +
          u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i1_fin +
          u j0_fin * (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin) +
          P.coeff 1 * (u j0_fin ^ 2 * v i2_fin - u j0_fin * u j1_fin * v i1_fin + u j1_fin ^ 2 * v i0_fin)) :=
    hrec.2.2.2.2.2.2.2.2.1
  have htri := cubic_codim_one_uv_m_gamma_divisor_trichotomy
    hmonic hdeg3 d hd N r m_Γ r_Γ hr hr_Γ_ne a b v u Q_AV hQ_AV hnorm hdb hm_Γ hr_Γ hu_1_ne
  have hNP_eq : N_P (v i0_fin) (v i1_fin) (v i2_fin) = r ^ 2 * r_Γ := htri.1
  have hdiv_u0 : u j1_fin * (r_Γ * N +
      (P.coeff 2 * u j0_fin ^ 2 - P.coeff 1 * u j0_fin * u j1_fin + P.coeff 0 * u j1_fin ^ 2) * m_Γ) =
      u j0_fin * (u j0_fin ^ 2 * m_Γ - r_Γ) := htri.2.1
  have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hub2 : u j1_fin * (r_Γ * b i2_fin - m_Γ * (u j0_fin * v i1_fin - u j1_fin * v i0_fin)) =
      (r_Γ - u j0_fin ^ 2 * m_Γ) * v i2_fin := by
    apply mul_left_cancel₀ hr2_ne
    rw [hNP_eq] at hb2_NP
    linear_combination hb2_NP
  have hub1 : u j1_fin * (r_Γ * b i1_fin - m_Γ * ((u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin +
      P.coeff 2 * u j0_fin * v i1_fin - (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin)) =
      (r_Γ - u j0_fin ^ 2 * m_Γ) * v i1_fin := by
    apply mul_left_cancel₀ hr2_ne
    rw [hNP_eq] at hb1_NP
    linear_combination hb1_NP
  have hub0 : u j1_fin * (r_Γ * b i0_fin - m_Γ * ((P.coeff 2 * u j0_fin - P.coeff 1 * u j1_fin) * v i0_fin +
      P.coeff 0 * u j1_fin * v i1_fin - P.coeff 0 * u j0_fin * v i2_fin)) =
      (r_Γ - u j0_fin ^ 2 * m_Γ) * v i0_fin := by
    apply mul_left_cancel₀ hr2_ne
    rw [hNP_eq] at hb0_NP
    linear_combination hb0_NP
  refine ⟨hub2, hub1, hub0, ?_⟩
  by_cases hdiff : r_Γ - u j0_fin ^ 2 * m_Γ = 0
  · right
    have hr_Γ_eq : r_Γ = u j0_fin ^ 2 * m_Γ := sub_eq_zero.mp hdiff
    have hNP_m_Γ : (r * u j0_fin) ^ 2 * m_Γ = N_P (v i0_fin) (v i1_fin) (v i2_fin) := by
      rw [hNP_eq, hr_Γ_eq]; ring
    have hm_Γ_ne : m_Γ ≠ 0 := by
      intro hm0; apply hr_Γ_ne; rw [hr_Γ_eq, hm0, mul_zero]
    have hu1m_ne : u j1_fin * m_Γ ≠ 0 := mul_ne_zero hu_1_ne hm_Γ_ne
    have hb2_lin : u j0_fin ^ 2 * b i2_fin = u j0_fin * v i1_fin - u j1_fin * v i0_fin := by
      apply mul_left_cancel₀ hu1m_ne
      linear_combination hub2 - (u j1_fin * b i2_fin - v i2_fin) * hdiff
    have hb1_lin : u j0_fin ^ 2 * b i1_fin = (u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin +
        P.coeff 2 * u j0_fin * v i1_fin - (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin := by
      apply mul_left_cancel₀ hu1m_ne
      linear_combination hub1 - (u j1_fin * b i1_fin - v i1_fin) * hdiff
    have hb0_lin : u j0_fin ^ 2 * b i0_fin = (P.coeff 2 * u j0_fin - P.coeff 1 * u j1_fin) * v i0_fin +
        P.coeff 0 * u j1_fin * v i1_fin - P.coeff 0 * u j0_fin * v i2_fin := by
      apply mul_left_cancel₀ hu1m_ne
      linear_combination hub0 - (u j1_fin * b i0_fin - v i0_fin) * hdiff
    have hN_lin : u j0_fin ^ 2 * (N + P.coeff 2) = u j1_fin * (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) := by
      apply mul_left_cancel₀ hu1m_ne
      linear_combination hdiv_u0 - (u j1_fin * N + u j0_fin) * hdiff
    exact ⟨hr_Γ_eq, hNP_m_Γ, hb2_lin, hb1_lin, hb0_lin, hN_lin⟩
  · left
    have hv_nz : (r_Γ - u j0_fin ^ 2 * m_Γ) * v i2_fin ≠ 0 ∨
        (r_Γ - u j0_fin ^ 2 * m_Γ) * v i1_fin ≠ 0 ∨
        (r_Γ - u j0_fin ^ 2 * m_Γ) * v i0_fin ≠ 0 := by
      by_contra! hall
      rcases hall with ⟨h2, h1, h0⟩
      have hv2 : v i2_fin = 0 := (mul_eq_zero.mp h2).resolve_left hdiff
      have hv1 : v i1_fin = 0 := (mul_eq_zero.mp h1).resolve_left hdiff
      have hv0 : v i0_fin = 0 := (mul_eq_zero.mp h0).resolve_left hdiff
      apply hNP_ne
      dsimp [N_P]; rw [hv0, hv1, hv2]; ring
    have hdiv_u0' : u j1_fin ∣ (r_Γ - u j0_fin ^ 2 * m_Γ) * u j0_fin := by
      refine ⟨-(r_Γ * N + (P.coeff 2 * u j0_fin ^ 2 - P.coeff 1 * u j0_fin * u j1_fin + P.coeff 0 * u j1_fin ^ 2) * m_Γ), ?_⟩
      linear_combination hdiv_u0
    exact ⟨hdiff, hv_nz, ⟨_, hub2.symm⟩, ⟨_, hub1.symm⟩, ⟨_, hub0.symm⟩, hdiv_u0'⟩

/-- **Explicit `(d, m, k)` Polynomial System on the Degenerate Locus `r_Γ = u_0^2 * m_Γ` (`g = 3`)**:
When `r_Γ = u_0^2 * m_Γ` (i.e. `(r * u_0)^2 * m_Γ = N_P(v)`), `(d, m, k)` satisfy the exact
low-degree polynomial identities in `(u_0, u_1, v, m_Γ, r)`:
1. `(d : ℤ) * u_0^2 * m_Γ = u_0^3 - P_2 * u_0^2 * u_1 + P_1 * u_0 * u_1^2 - P_0 * u_1^3`,
2. `u_0^4 * m = m_Γ * ((P_0 - P_1 * P_2) * u_0^3 + (P_0 * P_2 + P_1^2) * u_0^2 * u_1 - 2 * P_0 * P_1 * u_0 * u_1^2 + P_0^2 * u_1^3)`,
3. `r * u_0^4 * k = ((u_0 - P_2 * u_1) * v_0 + P_2 * u_0 * v_1 - (P_1 * u_0 - P_0 * u_1) * v_2) * (u_0 * v_0 - (P_1 * u_0 - P_0 * u_1) * v_2) - (u_0 * v_1 - u_1 * v_0) * (P_2 * u_0 * v_0 - P_0 * u_0 * v_2 - (P_1 * u_0 - P_0 * u_1) * v_1)`. -/
theorem cubic_codim_one_branchB_mkd_polynomial_system
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d : ℕ) (hd : d ≠ 0) (N r m_Γ r_Γ m k : ℤ) (hr : r ≠ 0) (hr_Γ_ne : r_Γ ≠ 0)
    (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
    (Q_AB Q_AV : ℤ[X])
    (hQ_AB : (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
      (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB)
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
      P.coeff 1 * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u ⟨1, by omega⟩ ^ 3 = (d : ℤ) * r_Γ)
    (hm : N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m)
    (hk : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ * N + a ⟨2, by omega⟩ * N ^ 2 = (d : ℤ) * k)
    (hu_1_ne : u ⟨1, by omega⟩ ≠ 0)
    (hbranchB : r_Γ = u ⟨0, by omega⟩ ^ 2 * m_Γ) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    (d : ℤ) * u j0_fin ^ 2 * m_Γ =
      u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
        P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3 ∧
    u j0_fin ^ 4 * m =
      m_Γ * ((P.coeff 0 - P.coeff 1 * P.coeff 2) * u j0_fin ^ 3 +
        (P.coeff 0 * P.coeff 2 + P.coeff 1 ^ 2) * u j0_fin ^ 2 * u j1_fin -
        2 * P.coeff 0 * P.coeff 1 * u j0_fin * u j1_fin ^ 2 +
        P.coeff 0 ^ 2 * u j1_fin ^ 3) ∧
    r * u j0_fin ^ 4 * k =
      ((u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin + P.coeff 2 * u j0_fin * v i1_fin -
        (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin) *
        (u j0_fin * v i0_fin - (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin) -
      (u j0_fin * v i1_fin - u j1_fin * v i0_fin) *
        (P.coeff 2 * u j0_fin * v i0_fin - P.coeff 0 * u j0_fin * v i2_fin -
          (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i1_fin) := by
  intro i0_fin i1_fin i2_fin j0_fin j1_fin
  have hd_eq : (d : ℤ) * u j0_fin ^ 2 * m_Γ =
      u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
        P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3 := by
    linear_combination - hr_Γ - (d : ℤ) * hbranchB
  have hrec := cubic_codim_one_complete_rational_reconstruction
    hmonic hdeg3 d hd N r m_Γ r_Γ m k hr hr_Γ_ne a b v u Q_AB Q_AV
    hQ_AB hQ_AV hnorm hdb hm_Γ hr_Γ hm hk
  have htri := cubic_codim_one_uv_m_gamma_divisor_trichotomy
    hmonic hdeg3 d hd N r m_Γ r_Γ hr hr_Γ_ne a b v u Q_AV hQ_AV hnorm hdb hm_Γ hr_Γ hu_1_ne
  have hNP_eq := htri.1
  have hm_Γ_ne : m_Γ ≠ 0 := by
    intro hm0; apply hr_Γ_ne; rw [hbranchB, hm0, mul_zero]
  have hm_NP := hrec.2.2.2.2.2.2.2.2.2.1
  have hk_NP := hrec.2.2.2.2.2.2.2.2.2.2
  have hm_eq : u j0_fin ^ 4 * m =
      m_Γ * ((P.coeff 0 - P.coeff 1 * P.coeff 2) * u j0_fin ^ 3 +
        (P.coeff 0 * P.coeff 2 + P.coeff 1 ^ 2) * u j0_fin ^ 2 * u j1_fin -
        2 * P.coeff 0 * P.coeff 1 * u j0_fin * u j1_fin ^ 2 +
        P.coeff 0 ^ 2 * u j1_fin ^ 3) := by
    have hden_ne : r ^ 6 * m_Γ ^ 2 * u j1_fin ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hr) (pow_ne_zero 2 hm_Γ_ne)) (pow_ne_zero 3 hu_1_ne)
    apply mul_left_cancel₀ hden_ne
    revert hm_NP hNP_eq
    generalize (fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3) (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
    intro hNP_eq hm_NP
    rw [hNP_eq, hbranchB] at hm_NP
    linear_combination hm_NP
  have hk_eq : r * u j0_fin ^ 4 * k =
      ((u j0_fin - P.coeff 2 * u j1_fin) * v i0_fin + P.coeff 2 * u j0_fin * v i1_fin -
        (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin) *
        (u j0_fin * v i0_fin - (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i2_fin) -
      (u j0_fin * v i1_fin - u j1_fin * v i0_fin) *
        (P.coeff 2 * u j0_fin * v i0_fin - P.coeff 0 * u j0_fin * v i2_fin -
          (P.coeff 1 * u j0_fin - P.coeff 0 * u j1_fin) * v i1_fin) := by
    have hden_ne : r ^ 4 * m_Γ ^ 2 * u j1_fin ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hr) (pow_ne_zero 2 hm_Γ_ne)) (pow_ne_zero 2 hu_1_ne)
    apply mul_left_cancel₀ hden_ne
    revert hk_NP hNP_eq
    generalize (fun u0 u1 u2 ↦
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3) (v i0_fin) (v i1_fin) (v i2_fin) = NP_v
    intro hNP_eq hk_NP
    rw [hNP_eq, hbranchB] at hk_NP
    linear_combination hk_NP
  exact ⟨hd_eq, hm_eq, hk_eq⟩

/-- **Unconditional Non-Vanishing of `T_V = (T_{0,V}, T_{1,V}, T_{2,V})` and Single-`a`-Coordinate Uniqueness from `(r, v, u_0, m_Γ)` (and from `(r, v, u_0)` Alone on `r_Γ = u_0^2 * m_Γ`) (`g = 3`)**:
For any monic cubic polynomial `P : ℤ[X]` (`P.natDegree = 3`):
1. Every solution to the codimension-1 system with `r ≠ 0` and `r_Γ ≠ 0` satisfies the exact identity
   `v_1 * T_{0,V} + (v_0 - P_1 * v_2) * T_{1,V} - (P_0 * v_2 + P_1 * (v_1 - P_2 * v_2)) * T_{2,V} = N_P(v) = r^2 * r_Γ ≠ 0`,
   and therefore unconditionally `T_{2,V} ≠ 0 ∨ T_{1,V} ≠ 0 ∨ T_{0,V} ≠ 0`.
2. If two solutions share `(r, v, u_0)` and a single coordinate `a_idx` on any non-vanishing index of `T_V`:
   - If `m_Γ₁ = m_Γ₂`, the entire 12-tuple `(u, a, b, d, N, r_Γ, m, k, Q_AB, Q_AV)` is uniquely determined.
   - On the degenerate locus `r_Γ = u_0^2 * m_Γ` (`(r * u_0)^2 * m_Γ = N_P(v)`), even WITHOUT assuming `m_Γ₁ = m_Γ₂`,
     the entire 13-tuple `(m_Γ, u, a, b, d, N, r_Γ, m, k, Q_AB, Q_AV)` is uniquely determined by `(r, v, u_0, a_idx)` alone! -/
theorem cubic_codim_one_TV_nonvanishing_and_single_a_coord_u0_uniqueness
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ) (hr : r ≠ 0) (hr_Γ₁_ne : r_Γ₁ ≠ 0)
    (a₁ a₂ b₁ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ) (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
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
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ₁)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ₂)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
      P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
      P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (hu₁_1_ne : u₁ ⟨1, by omega⟩ ≠ 0) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let S_2_V : ℤ := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) -
      v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V : ℤ := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) -
      P.coeff 0 * v i2_fin ^ 2
    let T_1_V : ℤ := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (- P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let T_0_V : ℤ := - P.coeff 0 * S_2_V
    (v i1_fin * T_0_V + (v i0_fin - P.coeff 1 * v i2_fin) * T_1_V -
      (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * T_2_V = r ^ 2 * r_Γ₁) ∧
    (T_2_V ≠ 0 ∨ T_1_V ≠ 0 ∨ T_0_V ≠ 0) ∧
    ((u₁ j0_fin = u₂ j0_fin ∧
      ((T_2_V ≠ 0 ∧ a₁ i2_fin = a₂ i2_fin) ∨
        (T_1_V ≠ 0 ∧ a₁ i1_fin = a₂ i1_fin) ∨
        (T_0_V ≠ 0 ∧ a₁ i0_fin = a₂ i0_fin))) →
      u₁ = u₂ ∧
      (m_Γ₁ = m_Γ₂ →
        a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
        r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂) ∧
      ((u₁ j0_fin ≠ 0 ∧ u₁ j0_fin ^ 2 * m_Γ₁ = r_Γ₁ ∧ u₂ j0_fin ^ 2 * m_Γ₂ = r_Γ₂) →
        m_Γ₁ = m_Γ₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
        r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂)) := by
  intro i0_fin i1_fin i2_fin j0_fin S_2_V T_2_V T_1_V T_0_V
  let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
  have hNP₁ := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d₁ hd₁ N₁ r r_Γ₁ hr a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hr_Γ₁
  have hNP₂ := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d₂ hd₂ N₂ r r_Γ₂ hr a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hr_Γ₂
  have hr_Γ_eq : r_Γ₁ = r_Γ₂ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    exact hNP₁.symm.trans hNP₂
  have hr_Γ₂_ne : r_Γ₂ ≠ 0 := by rw [← hr_Γ_eq]; exact hr_Γ₁_ne
  have hrow1_T : v i1_fin * T_0_V + (v i0_fin - P.coeff 1 * v i2_fin) * T_1_V -
      (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * T_2_V = r ^ 2 * r_Γ₁ := by
    rw [← hNP₁]
    dsimp [T_0_V, T_1_V, T_2_V, S_2_V]; ring
  have hTV_nz : T_2_V ≠ 0 ∨ T_1_V ≠ 0 ∨ T_0_V ≠ 0 := by
    by_contra! hall
    rcases hall with ⟨h2, h1, h0⟩
    have hrr_ne : r ^ 2 * r_Γ₁ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hr) hr_Γ₁_ne
    apply hrr_ne
    rw [← hrow1_T, h2, h1, h0]; ring
  refine ⟨hrow1_T, hTV_nz, ?_⟩
  rintro ⟨hu0_eq, ha_idx⟩
  have hexp₁ := cubic_codim_one_explicit_uv_m_gamma_rational_system
    hmonic hdeg3 d₁ hd₁ N₁ r m_Γ₁ r_Γ₁ hr hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hm_Γ₁ hr_Γ₁
  have hexp₂ := cubic_codim_one_explicit_uv_m_gamma_rational_system
    hmonic hdeg3 d₂ hd₂ N₂ r m_Γ₂ r_Γ₂ hr hr_Γ₂_ne a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hm_Γ₂ hr_Γ₂
  have hu1_eq : u₁ j1_fin = u₂ j1_fin := by
    rcases ha_idx with ⟨hT2_ne, ha2_eq⟩ | ⟨hT1_ne, ha1_eq⟩ | ⟨hT0_ne, ha0_eq⟩
    · have h1 := hexp₁.2.2.2.2.1
      have h2 := hexp₂.2.2.2.2.1
      have hdiff : r * (u₁ j1_fin * T_2_V + u₁ j0_fin * S_2_V) =
          r * (u₂ j1_fin * T_2_V + u₂ j0_fin * S_2_V) := by
        rw [← h1, ← h2, ha2_eq]
      rw [hu0_eq] at hdiff
      apply mul_left_cancel₀ (mul_ne_zero hr hT2_ne)
      linear_combination hdiff
    · have h1 := hexp₁.2.2.2.2.2.1
      have h2 := hexp₂.2.2.2.2.2.1
      have hdiff : r * (u₁ j1_fin * T_1_V + u₁ j0_fin * (T_2_V + P.coeff 2 * S_2_V)) =
          r * (u₂ j1_fin * T_1_V + u₂ j0_fin * (T_2_V + P.coeff 2 * S_2_V)) := by
        rw [← h1, ← h2, ha1_eq]
      rw [hu0_eq] at hdiff
      apply mul_left_cancel₀ (mul_ne_zero hr hT1_ne)
      linear_combination hdiff
    · have h1 := hexp₁.2.2.2.2.2.2
      have h2 := hexp₂.2.2.2.2.2.2
      have hdiff : r * (u₁ j1_fin * T_0_V + u₁ j0_fin * (T_1_V + P.coeff 1 * S_2_V)) =
          r * (u₂ j1_fin * T_0_V + u₂ j0_fin * (T_1_V + P.coeff 1 * S_2_V)) := by
        rw [← h1, ← h2, ha0_eq]
      rw [hu0_eq] at hdiff
      apply mul_left_cancel₀ (mul_ne_zero hr hT0_ne)
      linear_combination hdiff
  have hu_eq : u₁ = u₂ := by
    ext ⟨j, hj⟩
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hj2 with rfl | rfl
    · exact hu0_eq
    · exact hu1_eq
  refine ⟨hu_eq, ?_, ?_⟩
  · intro hm_Γ_eq
    subst hu_eq; subst hm_Γ_eq
    have hNΓ_ne : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
        P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 ≠ 0 := by
      rw [hr_Γ₁]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hd₁) hr_Γ₁_ne
    exact unique_of_cubic_codim_one_uv_and_m_gamma
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ₁ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
      a₁ a₂ b₁ b₂ v u₁ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_1_ne hNΓ_ne
  · rintro ⟨hu0_ne, hm1_eq, hm2_eq⟩
    exact (unique_of_cubic_codim_one_uv_m_gamma_degenerate_branches
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr
      a₁ a₂ b₁ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_1_ne hr_Γ₁_ne).2 ⟨hu_eq, hu0_ne, hm1_eq, hm2_eq⟩

/-- **Complete Uniqueness on Branch B (`r_Γ = u₀² m_Γ`) from `(r, v, u₀, a_idx)` Alone**:
On the degenerate branch `r_Γ = u₀² m_Γ` of the universal 4-component `u₁`-divisor theorem,
the non-zero norm identity `N_P(v) = r² r_Γ = (r u₀)² m_Γ ≠ 0` implies that `u₀ ≠ 0`, `m_Γ ≠ 0`,
`u₀² ∣ r_Γ`, and `m_Γ` is uniquely determined by `(r, v, u₀²)` alone (`m_Γ₁ = m_Γ₂` whenever
`u₁(0)² = u₂(0)²`). Combining this with `cubic_codim_one_TV_nonvanishing_and_single_a_coord_u0_uniqueness`
shows that on Branch B, `(r, v, u₀)` together with a SINGLE coordinate `a_idx` (where `T_{idx,V} ≠ 0`,
which unconditionally exists for at least one `idx ∈ {0, 1, 2}`) uniquely determines the ENTIRE
13-tuple `(u, m_Γ, a, b, d, N, r_Γ, m, k, Q_AB, Q_AV)` WITHOUT assuming `m_Γ₁ = m_Γ₂`, `u₁(1) = u₂(1)`,
or `m₁ = m₂`. -/
theorem cubic_codim_one_branchB_u0_a_coord_uniqueness
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ) (hr : r ≠ 0) (hr_Γ₁_ne : r_Γ₁ ≠ 0)
    (a₁ a₂ b₁ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ) (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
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
        a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) •
          (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) •
          (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        b₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) * (d₁ : ℤ) =
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨1, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ -
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        b₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) * (d₂ : ℤ) =
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨1, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ -
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ₁)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ₂)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
        P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 -
        P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
        P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 -
        P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (hu₁_1_ne : u₁ ⟨1, by omega⟩ ≠ 0)
    (hbranchB₁ : r_Γ₁ = u₁ ⟨0, by omega⟩ ^ 2 * m_Γ₁)
    (hbranchB₂ : r_Γ₂ = u₂ ⟨0, by omega⟩ ^ 2 * m_Γ₂) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let S_2_V := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) - v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) - P.coeff 0 * v i2_fin ^ 2
    let T_1_V := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (-P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let T_0_V := -P.coeff 0 * S_2_V
    r_Γ₁ = r_Γ₂ ∧
    u₁ j0_fin ≠ 0 ∧ m_Γ₁ ≠ 0 ∧ u₁ j0_fin ^ 2 ∣ r_Γ₁ ∧ m_Γ₁ ∣ r_Γ₁ ∧
    (u₁ j0_fin ^ 2 = u₂ j0_fin ^ 2 → m_Γ₁ = m_Γ₂) ∧
    (T_2_V ≠ 0 ∨ T_1_V ≠ 0 ∨ T_0_V ≠ 0) ∧
    ((u₁ j0_fin = u₂ j0_fin ∧
      ((T_2_V ≠ 0 ∧ a₁ i2_fin = a₂ i2_fin) ∨
        (T_1_V ≠ 0 ∧ a₁ i1_fin = a₂ i1_fin) ∨
        (T_0_V ≠ 0 ∧ a₁ i0_fin = a₂ i0_fin))) →
      u₁ = u₂ ∧ m_Γ₁ = m_Γ₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ N₁ = N₂ ∧
      r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧ Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂) := by
  intro i0_fin i1_fin i2_fin j0_fin S_2_V T_2_V T_1_V T_0_V
  have hNP₁ := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d₁ hd₁ N₁ r r_Γ₁ hr a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hr_Γ₁
  have hNP₂ := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d₂ hd₂ N₂ r r_Γ₂ hr a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hr_Γ₂
  have hr_Γ_eq : r_Γ₁ = r_Γ₂ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    exact hNP₁.symm.trans hNP₂
  have hu0_sq_ne : u₁ j0_fin ^ 2 ≠ 0 := by
    intro h0
    apply hr_Γ₁_ne
    rw [hbranchB₁, h0, zero_mul]
  have hu0_ne : u₁ j0_fin ≠ 0 := pow_ne_zero_iff (by omega) |>.mp hu0_sq_ne
  have hm_Γ₁_ne : m_Γ₁ ≠ 0 := by
    intro h0
    apply hr_Γ₁_ne
    rw [hbranchB₁, h0, mul_zero]
  have hu0_sq_dvd : u₁ j0_fin ^ 2 ∣ r_Γ₁ := ⟨m_Γ₁, hbranchB₁⟩
  have hm_Γ₁_dvd : m_Γ₁ ∣ r_Γ₁ := ⟨u₁ j0_fin ^ 2, by rw [hbranchB₁]; ring⟩
  have hm_Γ_eq_of_u0_sq : u₁ j0_fin ^ 2 = u₂ j0_fin ^ 2 → m_Γ₁ = m_Γ₂ := by
    intro hu0_sq_eq
    apply mul_left_cancel₀ hu0_sq_ne
    calc u₁ j0_fin ^ 2 * m_Γ₁ = r_Γ₁ := hbranchB₁.symm
      _ = r_Γ₂ := hr_Γ_eq
      _ = u₂ j0_fin ^ 2 * m_Γ₂ := hbranchB₂
      _ = u₁ j0_fin ^ 2 * m_Γ₂ := by rw [hu0_sq_eq]
  have hTV := cubic_codim_one_TV_nonvanishing_and_single_a_coord_u0_uniqueness
    hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr hr_Γ₁_ne
    a₁ a₂ b₁ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
    hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
    hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_1_ne
  refine ⟨hr_Γ_eq, hu0_ne, hm_Γ₁_ne, hu0_sq_dvd, hm_Γ₁_dvd, hm_Γ_eq_of_u0_sq, hTV.2.1, ?_⟩
  rintro ⟨hu0_eq, ha_idx⟩
  have hm_Γ_eq : m_Γ₁ = m_Γ₂ := hm_Γ_eq_of_u0_sq (by rw [hu0_eq])
  have huniq := hTV.2.2 ⟨hu0_eq, ha_idx⟩
  have hfull := huniq.2.1 hm_Γ_eq
  exact ⟨huniq.1, hm_Γ_eq, hfull.1, hfull.2.1, hfull.2.2.1, hfull.2.2.2.1,
    hfull.2.2.2.2.1, hfull.2.2.2.2.2.1, hfull.2.2.2.2.2.2.1,
    hfull.2.2.2.2.2.2.2.1, hfull.2.2.2.2.2.2.2.2⟩

/-- **`r, r_Γ`-Free Universal `(U₀, U₁)` Divisor Dichotomy and Reconstruction System**:
Setting `U₀ := r u₀ = L₀(a, v)` and `U₁ := r u₁ = L₁(a, v)` completely eliminates `r` and `r_Γ`
from both the universal 4-component divisor theorem and the linear reconstruction of `a`:
1. `N_P(v) a_i = U₁ T_{i,V} + U₀ S_{i,V}` for `i ∈ {0, 1, 2}` and
   `N_P(v) (U₀ + U₁ N) = N_Γ(U₀, U₁) m_Γ`,
2. `U₁ ∣ (N_P(v) - U₀² m_Γ) v_i` for `i ∈ {0, 1, 2}` and `U₁ ∣ (N_P(v) - U₀² m_Γ) U₀`,
3. **Branch A (`U₁` + single `a`-coordinate with `S_{idx,V} ≠ 0` + `m_Γ`)**:
   Uniquely determines `(U₀, U₁, a, N, d r)` without `r₁ = r₂`,
4. **Branch B (`U₀² m_Γ = N_P(v)`)**:
   `U₀² ∣ N_P(v)` and `m_Γ ∣ N_P(v)`, and `(v, U₀)` together with a single `a`-coordinate
   (with `T_{idx,V} ≠ 0`) uniquely determines `(U₀, U₁, m_Γ, a, N, d r)` WITHOUT `r₁ = r₂` and
   WITHOUT `m_Γ₁ = m_Γ₂` (and if `r₁ = r₂ ∨ u₁(1) = u₂(1)`, uniquely determines the entire 13-tuple). -/
theorem cubic_codim_one_r_free_U0_U1_divisor_and_uniqueness_system
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r₁ r₂ m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr_Γ₁_ne : r_Γ₁ ≠ 0)
    (a₁ a₂ b₁ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ) (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r₁ * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r₂ * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
        C r₁ * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
        C r₂ * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) •
          (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r₁)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) •
          (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r₂)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        b₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) * (d₁ : ℤ) =
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨1, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ -
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        b₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) * (d₂ : ℤ) =
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨1, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ -
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ₁)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ₂)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
        P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 -
        P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
        P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 -
        P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (hu₁_1_ne : u₁ ⟨1, by omega⟩ ≠ 0) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2_V := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) - v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) - P.coeff 0 * v i2_fin ^ 2
    let S_1_V := T_2_V + P.coeff 2 * S_2_V
    let T_1_V := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (-P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V := T_1_V + P.coeff 1 * S_2_V
    let T_0_V := -P.coeff 0 * S_2_V
    let N_P := fun u0 u1 u2 : ℤ =>
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    let NP_v := N_P (v i0_fin) (v i1_fin) (v i2_fin)
    let U₁_0 := r₁ * u₁ j0_fin
    let U₁_1 := r₁ * u₁ j1_fin
    let U₂_0 := r₂ * u₂ j0_fin
    let U₂_1 := r₂ * u₂ j1_fin
    NP_v ≠ 0 ∧
    (U₁_1 ∣ (NP_v - U₁_0 ^ 2 * m_Γ₁) * v i0_fin) ∧
    (U₁_1 ∣ (NP_v - U₁_0 ^ 2 * m_Γ₁) * v i1_fin) ∧
    (U₁_1 ∣ (NP_v - U₁_0 ^ 2 * m_Γ₁) * v i2_fin) ∧
    (U₁_1 ∣ (NP_v - U₁_0 ^ 2 * m_Γ₁) * U₁_0) ∧
    ((U₁_1 = U₂_1 ∧ m_Γ₁ = m_Γ₂ ∧
      ((S_2_V ≠ 0 ∧ a₁ i2_fin = a₂ i2_fin) ∨
        (S_1_V ≠ 0 ∧ a₁ i1_fin = a₂ i1_fin) ∨
        (S_0_V ≠ 0 ∧ a₁ i0_fin = a₂ i0_fin))) →
      U₁_0 = U₂_0 ∧ a₁ = a₂ ∧ N₁ = N₂ ∧ (d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₂ ∧
      ((r₁ = r₂ ∨ u₁ j1_fin = u₂ j1_fin) →
        r₁ = r₂ ∧ u₁ = u₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧
        Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂)) ∧
    ((NP_v = U₁_0 ^ 2 * m_Γ₁ ∧ NP_v = U₂_0 ^ 2 * m_Γ₂) →
      U₁_0 ^ 2 ∣ NP_v ∧ m_Γ₁ ∣ NP_v ∧
      ((U₁_0 = U₂_0 ∧
        ((T_2_V ≠ 0 ∧ a₁ i2_fin = a₂ i2_fin) ∨
          (T_1_V ≠ 0 ∧ a₁ i1_fin = a₂ i1_fin) ∨
          (T_0_V ≠ 0 ∧ a₁ i0_fin = a₂ i0_fin))) →
        U₁_1 = U₂_1 ∧ m_Γ₁ = m_Γ₂ ∧ a₁ = a₂ ∧ N₁ = N₂ ∧ (d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₂ ∧
        ((r₁ = r₂ ∨ u₁ j1_fin = u₂ j1_fin) →
          r₁ = r₂ ∧ u₁ = u₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧
          Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂))) := by
  intro i0_fin i1_fin i2_fin j0_fin j1_fin S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V N_P NP_v U₁_0 U₁_1 U₂_0 U₂_1
  have hNP₁ : NP_v = r₁ ^ 2 * r_Γ₁ := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d₁ hd₁ N₁ r₁ r_Γ₁ hr₁ a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hr_Γ₁
  have hNP₂ : NP_v = r₂ ^ 2 * r_Γ₂ := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d₂ hd₂ N₂ r₂ r_Γ₂ hr₂ a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hr_Γ₂
  have hNP_ne : NP_v ≠ 0 := by
    rw [hNP₁]
    exact mul_ne_zero (pow_ne_zero 2 hr₁) hr_Γ₁_ne
  have hr_Γ₂_ne : r_Γ₂ ≠ 0 := by
    intro h0
    apply hNP_ne
    rw [hNP₂, h0, mul_zero]
  have hdiv₁ := cubic_codim_one_universal_u1_divisor_and_branchB_b_system
    hmonic hdeg3 d₁ hd₁ N₁ r₁ m_Γ₁ r_Γ₁ m₁ k₁ hr₁ hr_Γ₁_ne
    a₁ b₁ v u₁ Q_AB₁ Q_AV₁ hQ_AB₁ hQ_AV₁ hnorm₁ hdb₁ hm_Γ₁ hr_Γ₁ hm₁ hk₁ hu₁_1_ne
  have hexp₁ := cubic_codim_one_explicit_uv_m_gamma_rational_system
    hmonic hdeg3 d₁ hd₁ N₁ r₁ m_Γ₁ r_Γ₁ hr₁ hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hm_Γ₁ hr_Γ₁
  have hexp₂ := cubic_codim_one_explicit_uv_m_gamma_rational_system
    hmonic hdeg3 d₂ hd₂ N₂ r₂ m_Γ₂ r_Γ₂ hr₂ hr_Γ₂_ne a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hm_Γ₂ hr_Γ₂
  have hdvd_v2 : U₁_1 ∣ (NP_v - U₁_0 ^ 2 * m_Γ₁) * v i2_fin := by
    have hc := hdiv₁.1
    refine ⟨r₁ * (r_Γ₁ * b₁ i2_fin - m_Γ₁ * (u₁ j0_fin * v i1_fin - u₁ j1_fin * v i0_fin)), ?_⟩
    change (NP_v - (r₁ * u₁ j0_fin) ^ 2 * m_Γ₁) * v i2_fin =
      (r₁ * u₁ j1_fin) * (r₁ * (r_Γ₁ * b₁ i2_fin - m_Γ₁ * (u₁ j0_fin * v i1_fin - u₁ j1_fin * v i0_fin)))
    rw [hNP₁]
    linear_combination - r₁ ^ 2 * hc
  have hdvd_v1 : U₁_1 ∣ (NP_v - U₁_0 ^ 2 * m_Γ₁) * v i1_fin := by
    have hc := hdiv₁.2.1
    refine ⟨r₁ * (r_Γ₁ * b₁ i1_fin - m_Γ₁ * ((u₁ j0_fin - P.coeff 2 * u₁ j1_fin) * v i0_fin +
      P.coeff 2 * u₁ j0_fin * v i1_fin - (P.coeff 1 * u₁ j0_fin - P.coeff 0 * u₁ j1_fin) * v i2_fin)), ?_⟩
    change (NP_v - (r₁ * u₁ j0_fin) ^ 2 * m_Γ₁) * v i1_fin =
      (r₁ * u₁ j1_fin) * (r₁ * (r_Γ₁ * b₁ i1_fin - m_Γ₁ * ((u₁ j0_fin - P.coeff 2 * u₁ j1_fin) * v i0_fin +
        P.coeff 2 * u₁ j0_fin * v i1_fin - (P.coeff 1 * u₁ j0_fin - P.coeff 0 * u₁ j1_fin) * v i2_fin)))
    rw [hNP₁]
    linear_combination - r₁ ^ 2 * hc
  have hdvd_v0 : U₁_1 ∣ (NP_v - U₁_0 ^ 2 * m_Γ₁) * v i0_fin := by
    have hc := hdiv₁.2.2.1
    refine ⟨r₁ * (r_Γ₁ * b₁ i0_fin - m_Γ₁ * ((P.coeff 2 * u₁ j0_fin - P.coeff 1 * u₁ j1_fin) * v i0_fin +
      P.coeff 0 * u₁ j1_fin * v i1_fin - P.coeff 0 * u₁ j0_fin * v i2_fin)), ?_⟩
    change (NP_v - (r₁ * u₁ j0_fin) ^ 2 * m_Γ₁) * v i0_fin =
      (r₁ * u₁ j1_fin) * (r₁ * (r_Γ₁ * b₁ i0_fin - m_Γ₁ * ((P.coeff 2 * u₁ j0_fin - P.coeff 1 * u₁ j1_fin) * v i0_fin +
        P.coeff 0 * u₁ j1_fin * v i1_fin - P.coeff 0 * u₁ j0_fin * v i2_fin)))
    rw [hNP₁]
    linear_combination - r₁ ^ 2 * hc
  have hdvd_U0 : U₁_1 ∣ (NP_v - U₁_0 ^ 2 * m_Γ₁) * U₁_0 := by
    have h := hexp₁.2.2.1
    change NP_v * (u₁ j0_fin + u₁ j1_fin * N₁) =
      r₁ ^ 2 * (u₁ j0_fin ^ 3 - P.coeff 2 * u₁ j0_fin ^ 2 * u₁ j1_fin +
        P.coeff 1 * u₁ j0_fin * u₁ j1_fin ^ 2 - P.coeff 0 * u₁ j1_fin ^ 3) * m_Γ₁ at h
    refine ⟨-P.coeff 2 * U₁_0 ^ 2 * m_Γ₁ + P.coeff 1 * U₁_0 * U₁_1 * m_Γ₁ -
      P.coeff 0 * U₁_1 ^ 2 * m_Γ₁ - NP_v * N₁, ?_⟩
    change (NP_v - (r₁ * u₁ j0_fin) ^ 2 * m_Γ₁) * (r₁ * u₁ j0_fin) =
      (r₁ * u₁ j1_fin) * (-P.coeff 2 * (r₁ * u₁ j0_fin) ^ 2 * m_Γ₁ +
        P.coeff 1 * (r₁ * u₁ j0_fin) * (r₁ * u₁ j1_fin) * m_Γ₁ -
        P.coeff 0 * (r₁ * u₁ j1_fin) ^ 2 * m_Γ₁ - NP_v * N₁)
    linear_combination r₁ * h
  have ha2_₁ : NP_v * a₁ i2_fin = U₁_1 * T_2_V + U₁_0 * S_2_V := by
    have h := hexp₁.2.2.2.2.1
    change NP_v * a₁ i2_fin = r₁ * (u₁ j1_fin * T_2_V + u₁ j0_fin * S_2_V) at h
    linear_combination h
  have ha2_₂ : NP_v * a₂ i2_fin = U₂_1 * T_2_V + U₂_0 * S_2_V := by
    have h := hexp₂.2.2.2.2.1
    change NP_v * a₂ i2_fin = r₂ * (u₂ j1_fin * T_2_V + u₂ j0_fin * S_2_V) at h
    linear_combination h
  have ha1_₁ : NP_v * a₁ i1_fin = U₁_1 * T_1_V + U₁_0 * S_1_V := by
    have h := hexp₁.2.2.2.2.2.1
    change NP_v * a₁ i1_fin = r₁ * (u₁ j1_fin * T_1_V + u₁ j0_fin * S_1_V) at h
    linear_combination h
  have ha1_₂ : NP_v * a₂ i1_fin = U₂_1 * T_1_V + U₂_0 * S_1_V := by
    have h := hexp₂.2.2.2.2.2.1
    change NP_v * a₂ i1_fin = r₂ * (u₂ j1_fin * T_1_V + u₂ j0_fin * S_1_V) at h
    linear_combination h
  have ha0_₁ : NP_v * a₁ i0_fin = U₁_1 * T_0_V + U₁_0 * S_0_V := by
    have h := hexp₁.2.2.2.2.2.2
    change NP_v * a₁ i0_fin = r₁ * (u₁ j1_fin * T_0_V + u₁ j0_fin * S_0_V) at h
    linear_combination h
  have ha0_₂ : NP_v * a₂ i0_fin = U₂_1 * T_0_V + U₂_0 * S_0_V := by
    have h := hexp₂.2.2.2.2.2.2
    change NP_v * a₂ i0_fin = r₂ * (u₂ j1_fin * T_0_V + u₂ j0_fin * S_0_V) at h
    linear_combination h
  have hcore : U₁_0 = U₂_0 → U₁_1 = U₂_1 → m_Γ₁ = m_Γ₂ →
      a₁ = a₂ ∧ N₁ = N₂ ∧ (d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₂ ∧
      ((r₁ = r₂ ∨ u₁ j1_fin = u₂ j1_fin) →
        r₁ = r₂ ∧ u₁ = u₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧
        Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂) := by
    intro hU0 hU1 hm_Γ_eq
    have ha_eq : a₁ = a₂ := by
      ext ⟨i, hi⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · apply mul_left_cancel₀ hNP_ne
        change NP_v * a₁ i0_fin = NP_v * a₂ i0_fin
        rw [ha0_₁, ha0_₂, hU0, hU1]
      · apply mul_left_cancel₀ hNP_ne
        change NP_v * a₁ i1_fin = NP_v * a₂ i1_fin
        rw [ha1_₁, ha1_₂, hU0, hU1]
      · apply mul_left_cancel₀ hNP_ne
        change NP_v * a₁ i2_fin = NP_v * a₂ i2_fin
        rw [ha2_₁, ha2_₂, hU0, hU1]
    have hdr_eq : (d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₂ := by
      rw [← hnorm₁, ← hnorm₂, ha_eq]
    have hU1_ne : U₁_1 ≠ 0 := mul_ne_zero hr₁ hu₁_1_ne
    have hN_eq : N₁ = N₂ := by
      have hm1 : U₁_0 + U₁_1 * N₁ = ((d₁ : ℤ) * r₁) * m_Γ₁ := by
        change r₁ * u₁ j0_fin + (r₁ * u₁ j1_fin) * N₁ = ((d₁ : ℤ) * r₁) * m_Γ₁
        linear_combination r₁ * hm_Γ₁
      have hm2 : U₂_0 + U₂_1 * N₂ = ((d₂ : ℤ) * r₂) * m_Γ₂ := by
        change r₂ * u₂ j0_fin + (r₂ * u₂ j1_fin) * N₂ = ((d₂ : ℤ) * r₂) * m_Γ₂
        linear_combination r₂ * hm_Γ₂
      rw [hU0, hU1, hdr_eq, hm_Γ_eq] at hm1
      apply mul_left_cancel₀ (hU1 ▸ hU1_ne)
      linear_combination hm1 - hm2
    refine ⟨ha_eq, hN_eq, hdr_eq, ?_⟩
    intro hru1
    have hr_eq : r₁ = r₂ := by
      rcases hru1 with hr_eq | hu1_eq
      · exact hr_eq
      · apply mul_right_cancel₀ (hu1_eq ▸ hu₁_1_ne)
        calc r₁ * u₂ j1_fin = r₁ * u₁ j1_fin := by rw [hu1_eq]
          _ = U₁_1 := rfl
          _ = U₂_1 := hU1
          _ = r₂ * u₂ j1_fin := rfl
    subst hr_eq
    have hu0_eq : u₁ j0_fin = u₂ j0_fin := mul_left_cancel₀ hr₁ hU0
    have hu1_eq : u₁ j1_fin = u₂ j1_fin := mul_left_cancel₀ hr₁ hU1
    have hu_eq : u₁ = u₂ := by
      ext ⟨j, hj⟩
      have hj2 : j = 0 ∨ j = 1 := by omega
      rcases hj2 with rfl | rfl
      · exact hu0_eq
      · exact hu1_eq
    subst hu_eq; subst hm_Γ_eq
    have hNΓ_ne : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
        P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 - P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 ≠ 0 := by
      rw [hr_Γ₁]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hd₁) hr_Γ₁_ne
    have hfull := unique_of_cubic_codim_one_uv_and_m_gamma
      hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r₁ m_Γ₁ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr₁
      a₁ a₂ b₁ b₂ v u₁ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
      hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
      hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_1_ne hNΓ_ne
    exact ⟨rfl, rfl, hfull.2.1, hfull.2.2.1, hfull.2.2.2.2.1, hfull.2.2.2.2.2.1,
      hfull.2.2.2.2.2.2.1, hfull.2.2.2.2.2.2.2.1, hfull.2.2.2.2.2.2.2.2⟩
  refine ⟨hNP_ne, hdvd_v0, hdvd_v1, hdvd_v2, hdvd_U0, ?_, ?_⟩
  · rintro ⟨hU1, hm_Γ_eq, ha_idx⟩
    have hU0 : U₁_0 = U₂_0 := by
      rcases ha_idx with ⟨hS2, ha2⟩ | ⟨hS1, ha1⟩ | ⟨hS0, ha0⟩
      · apply mul_right_cancel₀ hS2
        have hdiff : U₁_1 * T_2_V + U₁_0 * S_2_V = U₂_1 * T_2_V + U₂_0 * S_2_V := by
          rw [← ha2_₁, ← ha2_₂, ha2]
        rw [hU1] at hdiff
        linear_combination hdiff
      · apply mul_right_cancel₀ hS1
        have hdiff : U₁_1 * T_1_V + U₁_0 * S_1_V = U₂_1 * T_1_V + U₂_0 * S_1_V := by
          rw [← ha1_₁, ← ha1_₂, ha1]
        rw [hU1] at hdiff
        linear_combination hdiff
      · apply mul_right_cancel₀ hS0
        have hdiff : U₁_1 * T_0_V + U₁_0 * S_0_V = U₂_1 * T_0_V + U₂_0 * S_0_V := by
          rw [← ha0_₁, ← ha0_₂, ha0]
        rw [hU1] at hdiff
        linear_combination hdiff
    have hc := hcore hU0 hU1 hm_Γ_eq
    exact ⟨hU0, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  · rintro ⟨hB1, hB2⟩
    have hU0_sq_dvd : U₁_0 ^ 2 ∣ NP_v := ⟨m_Γ₁, hB1⟩
    have hm_Γ_dvd : m_Γ₁ ∣ NP_v := ⟨U₁_0 ^ 2, by rw [hB1]; ring⟩
    refine ⟨hU0_sq_dvd, hm_Γ_dvd, ?_⟩
    rintro ⟨hU0, ha_idx⟩
    have hU0_sq_ne : U₁_0 ^ 2 ≠ 0 := by
      intro h0
      apply hNP_ne
      rw [hB1, h0, zero_mul]
    have hm_Γ_eq : m_Γ₁ = m_Γ₂ := by
      apply mul_left_cancel₀ hU0_sq_ne
      calc U₁_0 ^ 2 * m_Γ₁ = NP_v := hB1.symm
        _ = U₂_0 ^ 2 * m_Γ₂ := hB2
        _ = U₁_0 ^ 2 * m_Γ₂ := by rw [hU0]
    have hU1 : U₁_1 = U₂_1 := by
      rcases ha_idx with ⟨hT2, ha2⟩ | ⟨hT1, ha1⟩ | ⟨hT0, ha0⟩
      · apply mul_right_cancel₀ hT2
        have hdiff : U₁_1 * T_2_V + U₁_0 * S_2_V = U₂_1 * T_2_V + U₂_0 * S_2_V := by
          rw [← ha2_₁, ← ha2_₂, ha2]
        rw [hU0] at hdiff
        linear_combination hdiff
      · apply mul_right_cancel₀ hT1
        have hdiff : U₁_1 * T_1_V + U₁_0 * S_1_V = U₂_1 * T_1_V + U₂_0 * S_1_V := by
          rw [← ha1_₁, ← ha1_₂, ha1]
        rw [hU0] at hdiff
        linear_combination hdiff
      · apply mul_right_cancel₀ hT0
        have hdiff : U₁_1 * T_0_V + U₁_0 * S_0_V = U₂_1 * T_0_V + U₂_0 * S_0_V := by
          rw [← ha0_₁, ← ha0_₂, ha0]
        rw [hU0] at hdiff
        linear_combination hdiff
    have hc := hcore hU0 hU1 hm_Γ_eq
    exact ⟨hU1, hm_Γ_eq, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

/-- **Universal `U₀`-Free Single-`a`-Coordinate Divisor and Reconstruction Theorem**:
Eliminating `U₀ = r u₀` from `U₁ ∣ (N_P(v) - U₀² m_Γ) (v₀, v₁, v₂, U₀)` via the linear relation
`U₀ S_{i,V} = N_P(v) a_i - U₁ T_{i,V}` yields the universal quadratic identity
`S_{i,V}² (N_P(v) - U₀² m_Γ) = N_P(v) (S_{i,V}² - N_P(v) a_i² m_Γ) + U₁ T_{i,V} (2 N_P(v) a_i - U₁ T_{i,V}) m_Γ`
for every `i ∈ {0, 1, 2}`, and consequently:
1. For every `i ∈ {0, 1, 2}` and `j ∈ {0, 1, 2}`, both `U₁ = r u₁` and `u₁` divide
   `N_P(v) (S_{i,V}² - N_P(v) a_i² m_Γ) v_j` and `N_P(v)² a_i (S_{i,V}² - N_P(v) a_i² m_Γ)`,
   which depend ONLY on `v`, `m_Γ`, and the SINGLE coordinate `a_i` of `a` (with no `U₀`, `u₀`, `r`, or `r_Γ`).
2. For any index `i ∈ {0, 1, 2}` with `S_{i,V} ≠ 0` (which unconditionally exists since
   `S_{2,V} ≠ 0 ∨ S_{1,V} ≠ 0 ∨ S_{0,V} ≠ 0`), either:
   - **Generic single-`a`-coordinate divisor branch (`S_{i,V}² - N_P(v) a_i² m_Γ ≠ 0`)**:
     At least one of the 3 integers `N_P(v) (S_{i,V}² - N_P(v) a_i² m_Γ) v_j` (`j ∈ {0, 1, 2}`)
     is non-zero and divisible by `U₁` (and `u₁`), and `(v, m_Γ, a_i, U₁)` uniquely determines `(U₀, a, N, d r)`.
   - **Degenerate `S_{i,V}²` divisor branch (`S_{i,V}² = N_P(v) a_i² m_Γ`)**:
     `a_i ≠ 0`, `m_Γ ≠ 0`, `(N_P(v) a_i²) ∣ S_{i,V}²`, `(N_P(v) m_Γ) ∣ S_{i,V}²`, and `m_Γ` is uniquely
     determined by `(v, a_i²)` alone. -/
theorem cubic_codim_one_single_a_coord_U1_divisor_and_reconstruction
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r₁ r₂ m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr_Γ₁_ne : r_Γ₁ ≠ 0)
    (a₁ a₂ b₁ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ) (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r₁ * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r₂ * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
        C r₁ * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
        C r₂ * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) •
          (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r₁)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) •
          (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r₂)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        b₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) * (d₁ : ℤ) =
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨1, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ -
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        b₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) * (d₂ : ℤ) =
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨1, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ -
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ₁)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ₂)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
        P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 -
        P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
        P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 -
        P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (hu₁_1_ne : u₁ ⟨1, by omega⟩ ≠ 0) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2_V := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) - v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) - P.coeff 0 * v i2_fin ^ 2
    let S_1_V := T_2_V + P.coeff 2 * S_2_V
    let T_1_V := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (-P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V := T_1_V + P.coeff 1 * S_2_V
    let N_P := fun u0 u1 u2 : ℤ =>
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    let NP_v := N_P (v i0_fin) (v i1_fin) (v i2_fin)
    let U₁_0 := r₁ * u₁ j0_fin
    let U₁_1 := r₁ * u₁ j1_fin
    let U₂_0 := r₂ * u₂ j0_fin
    let U₂_1 := r₂ * u₂ j1_fin
    (S_2_V ≠ 0 ∨ S_1_V ≠ 0 ∨ S_0_V ≠ 0) ∧
    (v i2_fin ≠ 0 ∨ v i1_fin ≠ 0 ∨ v i0_fin ≠ 0) ∧
    (∀ j : Fin P.natDegree, U₁_1 ∣ NP_v * (S_2_V ^ 2 - NP_v * a₁ i2_fin ^ 2 * m_Γ₁) * v j) ∧
    (∀ j : Fin P.natDegree, U₁_1 ∣ NP_v * (S_1_V ^ 2 - NP_v * a₁ i1_fin ^ 2 * m_Γ₁) * v j) ∧
    (∀ j : Fin P.natDegree, U₁_1 ∣ NP_v * (S_0_V ^ 2 - NP_v * a₁ i0_fin ^ 2 * m_Γ₁) * v j) ∧
    (U₁_1 ∣ NP_v ^ 2 * a₁ i2_fin * (S_2_V ^ 2 - NP_v * a₁ i2_fin ^ 2 * m_Γ₁)) ∧
    (U₁_1 ∣ NP_v ^ 2 * a₁ i1_fin * (S_1_V ^ 2 - NP_v * a₁ i1_fin ^ 2 * m_Γ₁)) ∧
    (U₁_1 ∣ NP_v ^ 2 * a₁ i0_fin * (S_0_V ^ 2 - NP_v * a₁ i0_fin ^ 2 * m_Γ₁)) ∧
    (∀ S_V a_idx_1 a_idx_2 : ℤ, S_V ≠ 0 →
      S_V ^ 2 = NP_v * a_idx_1 ^ 2 * m_Γ₁ → S_V ^ 2 = NP_v * a_idx_2 ^ 2 * m_Γ₂ →
      a_idx_1 ≠ 0 ∧ m_Γ₁ ≠ 0 ∧ (NP_v * a_idx_1 ^ 2) ∣ S_V ^ 2 ∧ (NP_v * m_Γ₁) ∣ S_V ^ 2 ∧
      (a_idx_1 ^ 2 = a_idx_2 ^ 2 → m_Γ₁ = m_Γ₂)) ∧
    ((U₁_1 = U₂_1 ∧
      ((S_2_V ≠ 0 ∧ a₁ i2_fin = a₂ i2_fin ∧ (m_Γ₁ = m_Γ₂ ∨ S_2_V ^ 2 = NP_v * a₁ i2_fin ^ 2 * m_Γ₁ ∧ S_2_V ^ 2 = NP_v * a₂ i2_fin ^ 2 * m_Γ₂)) ∨
        (S_1_V ≠ 0 ∧ a₁ i1_fin = a₂ i1_fin ∧ (m_Γ₁ = m_Γ₂ ∨ S_1_V ^ 2 = NP_v * a₁ i1_fin ^ 2 * m_Γ₁ ∧ S_1_V ^ 2 = NP_v * a₂ i1_fin ^ 2 * m_Γ₂)) ∨
        (S_0_V ≠ 0 ∧ a₁ i0_fin = a₂ i0_fin ∧ (m_Γ₁ = m_Γ₂ ∨ S_0_V ^ 2 = NP_v * a₁ i0_fin ^ 2 * m_Γ₁ ∧ S_0_V ^ 2 = NP_v * a₂ i0_fin ^ 2 * m_Γ₂)))) →
      U₁_0 = U₂_0 ∧ m_Γ₁ = m_Γ₂ ∧ a₁ = a₂ ∧ N₁ = N₂ ∧ (d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₂ ∧
      ((r₁ = r₂ ∨ u₁ j1_fin = u₂ j1_fin) →
        r₁ = r₂ ∧ u₁ = u₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧
        Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂)) := by
  intro i0_fin i1_fin i2_fin j0_fin j1_fin S_2_V T_2_V S_1_V T_1_V S_0_V N_P NP_v U₁_0 U₁_1 U₂_0 U₂_1
  let T_0_V := -P.coeff 0 * S_2_V
  have hSV := cubic_codim_one_d_free_a_reconstruction_and_SV_nonvanishing
    hmonic hdeg3 d₁ hd₁ N₁ r₁ r_Γ₁ hr₁ hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hr_Γ₁
  have hU_sys := cubic_codim_one_r_free_U0_U1_divisor_and_uniqueness_system
    hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r₁ r₂ m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr₁ hr₂ hr_Γ₁_ne
    a₁ a₂ b₁ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
    hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
    hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_1_ne
  have hNP_ne : NP_v ≠ 0 := hU_sys.1
  have hv_nz : v i2_fin ≠ 0 ∨ v i1_fin ≠ 0 ∨ v i0_fin ≠ 0 := by
    by_contra! hall
    rcases hall with ⟨h2, h1, h0⟩
    apply hNP_ne
    change N_P (v i0_fin) (v i1_fin) (v i2_fin) = 0
    rw [h0, h1, h2]; ring
  have hdvd_vj_all : ∀ j : Fin P.natDegree, U₁_1 ∣ (NP_v - U₁_0 ^ 2 * m_Γ₁) * v j := by
    intro ⟨j, hj⟩
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj3 with rfl | rfl | rfl
    · exact hU_sys.2.1
    · exact hU_sys.2.2.1
    · exact hU_sys.2.2.2.1
  have hdvd_U0 : U₁_1 ∣ (NP_v - U₁_0 ^ 2 * m_Γ₁) * U₁_0 := hU_sys.2.2.2.2.1
  have hexp₁ := cubic_codim_one_explicit_uv_m_gamma_rational_system
    hmonic hdeg3 d₁ hd₁ N₁ r₁ m_Γ₁ r_Γ₁ hr₁ hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hm_Γ₁ hr_Γ₁
  have ha2_₁ : NP_v * a₁ i2_fin = U₁_1 * T_2_V + U₁_0 * S_2_V := by
    have h := hexp₁.2.2.2.2.1
    change NP_v * a₁ i2_fin = r₁ * (u₁ j1_fin * T_2_V + u₁ j0_fin * S_2_V) at h
    linear_combination h
  have ha1_₁ : NP_v * a₁ i1_fin = U₁_1 * T_1_V + U₁_0 * S_1_V := by
    have h := hexp₁.2.2.2.2.2.1
    change NP_v * a₁ i1_fin = r₁ * (u₁ j1_fin * T_1_V + u₁ j0_fin * S_1_V) at h
    linear_combination h
  have ha0_₁ : NP_v * a₁ i0_fin = U₁_1 * T_0_V + U₁_0 * S_0_V := by
    have h := hexp₁.2.2.2.2.2.2
    change NP_v * a₁ i0_fin = r₁ * (u₁ j1_fin * T_0_V + u₁ j0_fin * S_0_V) at h
    linear_combination h
  have helim_helper : ∀ (NP U0 U1 mG a_idx SV TV : ℤ),
      NP * a_idx = U1 * TV + U0 * SV →
      (∀ vj : ℤ, U1 ∣ (NP - U0 ^ 2 * mG) * vj → U1 ∣ NP * (SV ^ 2 - NP * a_idx ^ 2 * mG) * vj) ∧
      (U1 ∣ (NP - U0 ^ 2 * mG) * U0 → U1 ∣ NP ^ 2 * a_idx * (SV ^ 2 - NP * a_idx ^ 2 * mG)) := by
    intro NP U0 U1 mG a_idx SV TV hlin
    have hq : SV ^ 2 * (NP - U0 ^ 2 * mG) =
        NP * (SV ^ 2 - NP * a_idx ^ 2 * mG) + U1 * TV * (2 * NP * a_idx - U1 * TV) * mG := by
      linear_combination (NP * a_idx - U1 * TV + U0 * SV) * mG * hlin
    refine ⟨?_, ?_⟩
    · intro vj ⟨c, hc⟩
      refine ⟨SV ^ 2 * c - TV * (2 * NP * a_idx - U1 * TV) * mG * vj, ?_⟩
      linear_combination SV ^ 2 * hc - vj * hq
    · rintro ⟨c, hc⟩
      refine ⟨SV ^ 3 * c + NP * TV * (SV ^ 2 - NP * a_idx ^ 2 * mG) -
        U0 * SV * TV * (2 * NP * a_idx - U1 * TV) * mG, ?_⟩
      linear_combination SV ^ 3 * hc - U0 * SV * hq + NP * (SV ^ 2 - NP * a_idx ^ 2 * mG) * hlin
  have h2_elim := helim_helper NP_v U₁_0 U₁_1 m_Γ₁ (a₁ i2_fin) S_2_V T_2_V ha2_₁
  have h1_elim := helim_helper NP_v U₁_0 U₁_1 m_Γ₁ (a₁ i1_fin) S_1_V T_1_V ha1_₁
  have h0_elim := helim_helper NP_v U₁_0 U₁_1 m_Γ₁ (a₁ i0_fin) S_0_V T_0_V ha0_₁
  have hdeg_branch : ∀ S_V a_idx_1 a_idx_2 : ℤ, S_V ≠ 0 →
      S_V ^ 2 = NP_v * a_idx_1 ^ 2 * m_Γ₁ → S_V ^ 2 = NP_v * a_idx_2 ^ 2 * m_Γ₂ →
      a_idx_1 ≠ 0 ∧ m_Γ₁ ≠ 0 ∧ (NP_v * a_idx_1 ^ 2) ∣ S_V ^ 2 ∧ (NP_v * m_Γ₁) ∣ S_V ^ 2 ∧
      (a_idx_1 ^ 2 = a_idx_2 ^ 2 → m_Γ₁ = m_Γ₂) := by
    intro S_V a_idx_1 a_idx_2 hSV_ne hdeg1 hdeg2
    have hSV_sq_ne : S_V ^ 2 ≠ 0 := pow_ne_zero 2 hSV_ne
    have ha_sq_ne : a_idx_1 ^ 2 ≠ 0 := by
      intro h0; apply hSV_sq_ne; rw [hdeg1, h0, mul_zero, zero_mul]
    have ha_ne : a_idx_1 ≠ 0 := pow_ne_zero_iff (by omega) |>.mp ha_sq_ne
    have hm_ne : m_Γ₁ ≠ 0 := by
      intro h0; apply hSV_sq_ne; rw [hdeg1, h0, mul_zero]
    refine ⟨ha_ne, hm_ne, ⟨m_Γ₁, hdeg1⟩, ⟨a_idx_1 ^ 2, by rw [hdeg1]; ring⟩, ?_⟩
    intro ha_sq_eq
    apply mul_left_cancel₀ (mul_ne_zero hNP_ne ha_sq_ne)
    calc NP_v * a_idx_1 ^ 2 * m_Γ₁ = S_V ^ 2 := hdeg1.symm
      _ = NP_v * a_idx_2 ^ 2 * m_Γ₂ := hdeg2
      _ = NP_v * a_idx_1 ^ 2 * m_Γ₂ := by rw [ha_sq_eq]
  refine ⟨hSV.2.1, hv_nz,
    fun j => h2_elim.1 (v j) (hdvd_vj_all j),
    fun j => h1_elim.1 (v j) (hdvd_vj_all j),
    fun j => h0_elim.1 (v j) (hdvd_vj_all j),
    h2_elim.2 hdvd_U0, h1_elim.2 hdvd_U0, h0_elim.2 hdvd_U0,
    hdeg_branch, ?_⟩
  rintro ⟨hU1_eq, ha_branch⟩
  have hm_and_idx : m_Γ₁ = m_Γ₂ ∧
      ((S_2_V ≠ 0 ∧ a₁ i2_fin = a₂ i2_fin) ∨
        (S_1_V ≠ 0 ∧ a₁ i1_fin = a₂ i1_fin) ∨
        (S_0_V ≠ 0 ∧ a₁ i0_fin = a₂ i0_fin)) := by
    rcases ha_branch with ⟨hS2, ha2, hm | ⟨hd1, hd2⟩⟩ | ⟨hS1, ha1, hm | ⟨hd1, hd2⟩⟩ | ⟨hS0, ha0, hm | ⟨hd1, hd2⟩⟩
    · exact ⟨hm, Or.inl ⟨hS2, ha2⟩⟩
    · exact ⟨(hdeg_branch S_2_V (a₁ i2_fin) (a₂ i2_fin) hS2 hd1 hd2).2.2.2.2 (by rw [ha2]), Or.inl ⟨hS2, ha2⟩⟩
    · exact ⟨hm, Or.inr (Or.inl ⟨hS1, ha1⟩)⟩
    · exact ⟨(hdeg_branch S_1_V (a₁ i1_fin) (a₂ i1_fin) hS1 hd1 hd2).2.2.2.2 (by rw [ha1]), Or.inr (Or.inl ⟨hS1, ha1⟩)⟩
    · exact ⟨hm, Or.inr (Or.inr ⟨hS0, ha0⟩)⟩
    · exact ⟨(hdeg_branch S_0_V (a₁ i0_fin) (a₂ i0_fin) hS0 hd1 hd2).2.2.2.2 (by rw [ha0]), Or.inr (Or.inr ⟨hS0, ha0⟩)⟩
  have hA := hU_sys.2.2.2.2.2.1 ⟨hU1_eq, hm_and_idx.1, hm_and_idx.2⟩
  exact ⟨hA.1, hm_and_idx.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩

/-- **Master Existence and Single-`a`-Coordinate `(U₀, U₁)` Divisor Parametrization (`g = 3`)**:
Combines `exists_cubic_codim_one_uv_m_gamma_parametrization` with
`cubic_codim_one_single_a_coord_U1_divisor_and_reconstruction` and
`cubic_codim_one_r_free_U0_U1_divisor_and_uniqueness_system`: for every divisor `d ∣ P.eval N`
with `2 ≤ d` and `(B₂ : ℤ) < |N|`, the bounded codimension-one parametrization `(B₁, B₂, a, b, v, u, r, m_Γ, r_Γ, m, k)`
satisfies the `r, r_Γ, U₀`-free single-`a`-coordinate divisibilities
`r u₁ ∣ N_P(v) (S_{i,V}² - N_P(v) a_i² m_Γ) v_j` for all `i, j ∈ {0, 1, 2}` and the linear
reconstruction equations `N_P(v) a_i = (r u₁) T_{i,V} + (r u₀) S_{i,V}` with `S_{2,V} ≠ 0 ∨ S_{1,V} ≠ 0 ∨ S_{0,V} ≠ 0`. -/
theorem exists_cubic_codim_one_single_a_coord_U1_divisor_parametrization
    {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)] (hdeg3 : P.natDegree = 3) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let N_P := fun u0 u1 u2 : ℤ =>
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    ∃ C_P : ℕ, 1 ≤ C_P ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (N : ℤ), (d : ℤ) ∣ P.eval N →
      ∃ (B₁ B₂ : ℕ) (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
        (r m_Γ r_Γ m k : ℤ) (Q_AB Q_AV : ℤ[X]),
        let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
        let M := Algebra.leftMulMatrix pb.basis x
        let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
          P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
        let S_2_V := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) - v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
        let T_2_V := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) - P.coeff 0 * v i2_fin ^ 2
        let S_1_V := T_2_V + P.coeff 2 * S_2_V
        let T_1_V := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
          v i2_fin * (-P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
        let S_0_V := T_1_V + P.coeff 1 * S_2_V
        let NP_v := N_P (v i0_fin) (v i1_fin) (v i2_fin)
        let U_0 := r * u j0_fin
        let U_1 := r * u j1_fin
        1 ≤ B₁ ∧ B₁ ^ P.natDegree ≤ d ∧ d < (B₁ + 1) ^ P.natDegree ∧
        1 ≤ B₂ ∧ B₂ ^ (P.natDegree - 1) ≤ d ∧ d < (B₂ + 1) ^ (P.natDegree - 1) ∧
        (∃ i, a i ≠ 0) ∧ (∀ i, |a i| ≤ (B₁ : ℤ)) ∧
        (∀ i, (B₁ : ℤ) * |b i| ≤ (C_P : ℤ) * (1 + |N|)) ∧
        (∀ i j, |a i * b j| ≤ (C_P : ℤ) * (1 + |N|)) ∧
        (∃ j, u j ≠ 0) ∧ (∀ j, |u j| ≤ (B₂ : ℤ)) ∧
        (∃ i, v i ≠ 0) ∧
        (∀ i, (B₁ : ℤ) * |v i| ≤ (C_P : ℤ) * (B₂ : ℤ)) ∧
        (∀ i, |v i| ^ (P.natDegree - 1) ≤ (C_P : ℤ) * (B₁ : ℤ)) ∧
        1 ≤ r.natAbs ∧ r.natAbs ≤ C_P ∧ r ≠ 0 ∧
        1 ≤ r_Γ.natAbs ∧ r_Γ.natAbs ≤ C_P * B₂ ∧ r_Γ ≠ 0 ∧ N_Γ ≠ 0 ∧
        (B₂ : ℤ) * |m_Γ| ≤ 1 + |N| ∧
        Algebra.norm ℤ x = (d : ℤ) * r ∧
        (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) ∧
        (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
          (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB ∧
        (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
          (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
          C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV ∧
        u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ ∧
        N_Γ = (d : ℤ) * r_Γ ∧
        N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m ∧
        a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 = (d : ℤ) * k ∧
        ((B₂ : ℤ) < |N| →
          u j1_fin ≠ 0 ∧ m_Γ ≠ 0 ∧ NP_v = r ^ 2 * r_Γ ∧ NP_v ≠ 0 ∧
          (S_2_V ≠ 0 ∨ S_1_V ≠ 0 ∨ S_0_V ≠ 0) ∧
          (v i2_fin ≠ 0 ∨ v i1_fin ≠ 0 ∨ v i0_fin ≠ 0) ∧
          (∀ j : Fin P.natDegree, U_1 ∣ (NP_v - U_0 ^ 2 * m_Γ) * v j) ∧
          (U_1 ∣ (NP_v - U_0 ^ 2 * m_Γ) * U_0) ∧
          (∀ j : Fin P.natDegree, U_1 ∣ NP_v * (S_2_V ^ 2 - NP_v * a i2_fin ^ 2 * m_Γ) * v j) ∧
          (∀ j : Fin P.natDegree, U_1 ∣ NP_v * (S_1_V ^ 2 - NP_v * a i1_fin ^ 2 * m_Γ) * v j) ∧
          (∀ j : Fin P.natDegree, U_1 ∣ NP_v * (S_0_V ^ 2 - NP_v * a i0_fin ^ 2 * m_Γ) * v j) ∧
          (U_1 ∣ NP_v ^ 2 * a i2_fin * (S_2_V ^ 2 - NP_v * a i2_fin ^ 2 * m_Γ)) ∧
          (U_1 ∣ NP_v ^ 2 * a i1_fin * (S_1_V ^ 2 - NP_v * a i1_fin ^ 2 * m_Γ)) ∧
          (U_1 ∣ NP_v ^ 2 * a i0_fin * (S_0_V ^ 2 - NP_v * a i0_fin ^ 2 * m_Γ))) := by
  intro pb hdim i0_fin i1_fin i2_fin j0_fin j1_fin N_P
  obtain ⟨C_P, hC_P_pos, hex⟩ := exists_cubic_codim_one_uv_m_gamma_parametrization hmonic hdeg3
  refine ⟨C_P, hC_P_pos, fun d hd2 N hPN => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd_ne : d ≠ 0 := by omega
  obtain ⟨B₁, B₂, a, b, v, u, r, m_Γ, r_Γ, m, k, Q_AB, Q_AV,
    hB₁_pos, hB₁_le, hd_lt₁, hB₂_pos, hB₂_le, hd_lt₂,
    ha_ne, ha_le, hb_le, hab_le, hu_ne, hu_le, hv_ne, hv_le₁, hv_le₂,
    hr_pos, hr_le, hr_ne, hr_Γ_pos, hr_Γ_le, hr_Γ_ne, hN_Γ_ne, hm_Γ_le,
    hnorm, hdb, hQ_AB, hQ_AV, hm_Γ, hr_Γ, hm, hk, hlarge⟩ := hex d hd1 N hPN
  refine ⟨B₁, B₂, a, b, v, u, r, m_Γ, r_Γ, m, k, Q_AB, Q_AV,
    hB₁_pos, hB₁_le, hd_lt₁, hB₂_pos, hB₂_le, hd_lt₂,
    ha_ne, ha_le, hb_le, hab_le, hu_ne, hu_le, hv_ne, hv_le₁, hv_le₂,
    hr_pos, hr_le, hr_ne, hr_Γ_pos, hr_Γ_le, hr_Γ_ne, hN_Γ_ne, hm_Γ_le,
    hnorm, hdb, hQ_AB, hQ_AV, hm_Γ, hr_Γ, hm, hk, ?_⟩
  intro hN_gt
  obtain ⟨hu1_ne, _, hm_Γ_ne⟩ := hlarge hd2 hN_gt
  have hNP_eq := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d hd_ne N r r_Γ hr_ne a b v u Q_AV hQ_AV hnorm hdb hr_Γ
  have hU_sys := cubic_codim_one_r_free_U0_U1_divisor_and_uniqueness_system
    hmonic hdeg3 d d hd_ne hd_ne N N r r m_Γ m_Γ r_Γ r_Γ m m k k hr_ne hr_ne hr_Γ_ne
    a a b b v u u Q_AB Q_AB Q_AV Q_AV
    hQ_AB hQ_AB hQ_AV hQ_AV hnorm hnorm hdb hdb
    hm_Γ hm_Γ hr_Γ hr_Γ hm hm hk hk hu1_ne
  have hsingle := cubic_codim_one_single_a_coord_U1_divisor_and_reconstruction
    hmonic hdeg3 d d hd_ne hd_ne N N r r m_Γ m_Γ r_Γ r_Γ m m k k hr_ne hr_ne hr_Γ_ne
    a a b b v u u Q_AB Q_AB Q_AV Q_AV
    hQ_AB hQ_AB hQ_AV hQ_AV hnorm hnorm hdb hdb
    hm_Γ hm_Γ hr_Γ hr_Γ hm hm hk hk hu1_ne
  have hdvd_vj_all : ∀ j : Fin P.natDegree,
      (r * u j1_fin) ∣ (N_P (v i0_fin) (v i1_fin) (v i2_fin) - (r * u j0_fin) ^ 2 * m_Γ) * v j := by
    intro ⟨j, hj⟩
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj3 with rfl | rfl | rfl
    · exact hU_sys.2.1
    · exact hU_sys.2.2.1
    · exact hU_sys.2.2.2.1
  exact ⟨hu1_ne, hm_Γ_ne, hNP_eq, hU_sys.1, hsingle.1, hsingle.2.1,
    hdvd_vj_all, hU_sys.2.2.2.2.1,
    hsingle.2.2.1, hsingle.2.2.2.1, hsingle.2.2.2.2.1,
    hsingle.2.2.2.2.2.1, hsingle.2.2.2.2.2.2.1, hsingle.2.2.2.2.2.2.2.1⟩

/-- **Canonical Single-`a`-Coordinate Dichotomy and Non-Zero Divisor Theorem**:
For any `v : Fin P.natDegree → ℤ` with `N_P(v) ≠ 0`, choosing the canonical index `i_V ∈ {2, 1, 0}`
where `S_{i_V,V} ≠ 0` and the canonical index `j_V ∈ {2, 1, 0}` where `v j_V ≠ 0` (both depending ONLY
on `v`), every solution satisfies the exact dichotomy:
1. **Generic Branch (`S_{i_V,V}² - N_P(v) a(i_V)² m_Γ ≠ 0`)**:
   The integer `M_V := N_P(v) (S_{i_V,V}² - N_P(v) a(i_V)² m_Γ) (v j_V)` is NON-ZERO and divisible by `U₁ = r u₁` (and by `u₁`).
2. **Degenerate Branch (`S_{i_V,V}² = N_P(v) a(i_V)² m_Γ`)**:
   `S_{i_V,V}² ≠ 0`, `a(i_V) ≠ 0`, `m_Γ ≠ 0`, `a(i_V) ∣ S_{i_V,V}²`, `m_Γ ∣ S_{i_V,V}²`, and `m_Γ` is uniquely determined by `(v, a(i_V)²)`.
3. **Uniqueness**: Any two solutions sharing `v` with the same `(U₁, a(i_V))` that either share `m_Γ`
   or both lie on the Degenerate Branch have identical `(U₀, m_Γ, a, N, d r)` (and if `r₁ = r₂ ∨ u₁(1) = u₂(1)`,
   identical 13-tuples). -/
theorem cubic_codim_one_canonical_single_a_coord_dichotomy
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r₁ r₂ m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr_Γ₁_ne : r_Γ₁ ≠ 0)
    (a₁ a₂ b₁ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ) (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r₁ * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r₂ * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
        C r₁ * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
        C r₂ * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) •
          (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r₁)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) •
          (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r₂)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        b₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) * (d₁ : ℤ) =
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨1, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ -
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        b₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) * (d₂ : ℤ) =
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨1, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ -
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ₁)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ₂)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
        P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 -
        P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
        P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 -
        P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (hu₁_1_ne : u₁ ⟨1, by omega⟩ ≠ 0) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2_V := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) - v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) - P.coeff 0 * v i2_fin ^ 2
    let S_1_V := T_2_V + P.coeff 2 * S_2_V
    let T_1_V := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (-P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V := T_1_V + P.coeff 1 * S_2_V
    let N_P := fun u0 u1 u2 : ℤ =>
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    let NP_v := N_P (v i0_fin) (v i1_fin) (v i2_fin)
    let i_V : Fin P.natDegree := if S_2_V ≠ 0 then i2_fin else if S_1_V ≠ 0 then i1_fin else i0_fin
    let S_V : ℤ := if S_2_V ≠ 0 then S_2_V else if S_1_V ≠ 0 then S_1_V else S_0_V
    let j_V : Fin P.natDegree := if v i2_fin ≠ 0 then i2_fin else if v i1_fin ≠ 0 then i1_fin else i0_fin
    let U₁_0 := r₁ * u₁ j0_fin
    let U₁_1 := r₁ * u₁ j1_fin
    let U₂_0 := r₂ * u₂ j0_fin
    let U₂_1 := r₂ * u₂ j1_fin
    NP_v ≠ 0 ∧ S_V ≠ 0 ∧ v j_V ≠ 0 ∧
    ((S_V ^ 2 - NP_v * a₁ i_V ^ 2 * m_Γ₁ ≠ 0 ∧
      NP_v * (S_V ^ 2 - NP_v * a₁ i_V ^ 2 * m_Γ₁) * v j_V ≠ 0 ∧
      U₁_1 ∣ NP_v * (S_V ^ 2 - NP_v * a₁ i_V ^ 2 * m_Γ₁) * v j_V ∧
      u₁ j1_fin ∣ NP_v * (S_V ^ 2 - NP_v * a₁ i_V ^ 2 * m_Γ₁) * v j_V) ∨
     (S_V ^ 2 = NP_v * a₁ i_V ^ 2 * m_Γ₁ ∧
      S_V ^ 2 ≠ 0 ∧ a₁ i_V ≠ 0 ∧ m_Γ₁ ≠ 0 ∧
      a₁ i_V ∣ S_V ^ 2 ∧ m_Γ₁ ∣ S_V ^ 2 ∧
      (NP_v * a₁ i_V ^ 2) ∣ S_V ^ 2 ∧ (NP_v * m_Γ₁) ∣ S_V ^ 2)) ∧
    ((U₁_1 = U₂_1 ∧ a₁ i_V = a₂ i_V ∧
      (m_Γ₁ = m_Γ₂ ∨ (S_V ^ 2 = NP_v * a₁ i_V ^ 2 * m_Γ₁ ∧ S_V ^ 2 = NP_v * a₂ i_V ^ 2 * m_Γ₂))) →
      U₁_0 = U₂_0 ∧ m_Γ₁ = m_Γ₂ ∧ a₁ = a₂ ∧ N₁ = N₂ ∧ (d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₂ ∧
      ((r₁ = r₂ ∨ u₁ j1_fin = u₂ j1_fin) →
        r₁ = r₂ ∧ u₁ = u₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧
        Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂)) := by
  intro i0_fin i1_fin i2_fin j0_fin j1_fin S_2_V T_2_V S_1_V T_1_V S_0_V N_P NP_v i_V S_V j_V U₁_0 U₁_1 U₂_0 U₂_1
  have hU_sys := cubic_codim_one_r_free_U0_U1_divisor_and_uniqueness_system
    hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r₁ r₂ m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr₁ hr₂ hr_Γ₁_ne
    a₁ a₂ b₁ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
    hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
    hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_1_ne
  have hsingle := cubic_codim_one_single_a_coord_U1_divisor_and_reconstruction
    hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r₁ r₂ m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr₁ hr₂ hr_Γ₁_ne
    a₁ a₂ b₁ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
    hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
    hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_1_ne
  have hNP_ne : NP_v ≠ 0 := hU_sys.1
  have hSV_ne : S_V ≠ 0 := by
    dsimp [S_V]
    by_cases h2 : S_2_V ≠ 0
    · rw [if_pos h2]; exact h2
    · rw [if_neg h2]
      by_cases h1 : S_1_V ≠ 0
      · rw [if_pos h1]; exact h1
      · rw [if_neg h1]
        rcases hsingle.1 with h | h | h
        · exact absurd h h2
        · exact absurd h h1
        · exact h
  have hv_jV_ne : v j_V ≠ 0 := by
    dsimp [j_V]
    by_cases h2 : v i2_fin ≠ 0
    · rw [if_pos h2]; exact h2
    · rw [if_neg h2]
      by_cases h1 : v i1_fin ≠ 0
      · rw [if_pos h1]; exact h1
      · rw [if_neg h1]
        rcases hsingle.2.1 with h | h | h
        · exact absurd h h2
        · exact absurd h h1
        · exact h
  have hdvd_iV_jV : U₁_1 ∣ NP_v * (S_V ^ 2 - NP_v * a₁ i_V ^ 2 * m_Γ₁) * v j_V := by
    dsimp [i_V, S_V]
    by_cases h2 : S_2_V ≠ 0
    · rw [if_pos h2, if_pos h2]; exact hsingle.2.2.1 j_V
    · rw [if_neg h2, if_neg h2]
      by_cases h1 : S_1_V ≠ 0
      · rw [if_pos h1, if_pos h1]; exact hsingle.2.2.2.1 j_V
      · rw [if_neg h1, if_neg h1]; exact hsingle.2.2.2.2.1 j_V
  have hdich : (S_V ^ 2 - NP_v * a₁ i_V ^ 2 * m_Γ₁ ≠ 0 ∧
      NP_v * (S_V ^ 2 - NP_v * a₁ i_V ^ 2 * m_Γ₁) * v j_V ≠ 0 ∧
      U₁_1 ∣ NP_v * (S_V ^ 2 - NP_v * a₁ i_V ^ 2 * m_Γ₁) * v j_V ∧
      u₁ j1_fin ∣ NP_v * (S_V ^ 2 - NP_v * a₁ i_V ^ 2 * m_Γ₁) * v j_V) ∨
     (S_V ^ 2 = NP_v * a₁ i_V ^ 2 * m_Γ₁ ∧
      S_V ^ 2 ≠ 0 ∧ a₁ i_V ≠ 0 ∧ m_Γ₁ ≠ 0 ∧
      a₁ i_V ∣ S_V ^ 2 ∧ m_Γ₁ ∣ S_V ^ 2 ∧
      (NP_v * a₁ i_V ^ 2) ∣ S_V ^ 2 ∧ (NP_v * m_Γ₁) ∣ S_V ^ 2) := by
    by_cases hdiff_ne : S_V ^ 2 - NP_v * a₁ i_V ^ 2 * m_Γ₁ = 0
    · right
      have hdeg_eq : S_V ^ 2 = NP_v * a₁ i_V ^ 2 * m_Γ₁ := sub_eq_zero.mp hdiff_ne
      have hSV_sq_ne : S_V ^ 2 ≠ 0 := pow_ne_zero 2 hSV_ne
      have ha_ne : a₁ i_V ≠ 0 := by
        intro h0; apply hSV_sq_ne; rw [hdeg_eq, h0]; ring
      have hm_ne : m_Γ₁ ≠ 0 := by
        intro h0; apply hSV_sq_ne; rw [hdeg_eq, h0]; ring
      refine ⟨hdeg_eq, hSV_sq_ne, ha_ne, hm_ne,
        ⟨NP_v * a₁ i_V * m_Γ₁, by rw [hdeg_eq]; ring⟩,
        ⟨NP_v * a₁ i_V ^ 2, by rw [hdeg_eq]; ring⟩,
        ⟨m_Γ₁, hdeg_eq⟩,
        ⟨a₁ i_V ^ 2, by rw [hdeg_eq]; ring⟩⟩
    · left
      have hprod_ne : NP_v * (S_V ^ 2 - NP_v * a₁ i_V ^ 2 * m_Γ₁) * v j_V ≠ 0 :=
        mul_ne_zero (mul_ne_zero hNP_ne hdiff_ne) hv_jV_ne
      have hu1_dvd : u₁ j1_fin ∣ NP_v * (S_V ^ 2 - NP_v * a₁ i_V ^ 2 * m_Γ₁) * v j_V :=
        dvd_trans ⟨r₁, mul_comm _ _⟩ hdvd_iV_jV
      exact ⟨hdiff_ne, hprod_ne, hdvd_iV_jV, hu1_dvd⟩
  refine ⟨hNP_ne, hSV_ne, hv_jV_ne, hdich, ?_⟩
  rintro ⟨hU1_eq, ha_eq, hm_or_deg⟩
  apply hsingle.2.2.2.2.2.2.2.2.2
  refine ⟨hU1_eq, ?_⟩
  dsimp [i_V, S_V] at ha_eq hm_or_deg
  by_cases h2 : S_2_V ≠ 0
  · rw [if_pos h2] at ha_eq
    rw [if_pos h2, if_pos h2] at hm_or_deg
    exact Or.inl ⟨h2, ha_eq, hm_or_deg⟩
  · rw [if_neg h2] at ha_eq
    rw [if_neg h2, if_neg h2] at hm_or_deg
    by_cases h1 : S_1_V ≠ 0
    · rw [if_pos h1] at ha_eq
      rw [if_pos h1, if_pos h1] at hm_or_deg
      exact Or.inr (Or.inl ⟨h1, ha_eq, hm_or_deg⟩)
    · rw [if_neg h1] at ha_eq
      rw [if_neg h1, if_neg h1] at hm_or_deg
      have h0 : S_0_V ≠ 0 := by
        rcases hsingle.1 with h | h | h
        · exact absurd h h2
        · exact absurd h h1
        · exact h
      exact Or.inr (Or.inr ⟨h0, ha_eq, hm_or_deg⟩)

/-- **`m_Γ`-Free Uniqueness of `(U₀, a, d r)` from `(v, a(i_V), U₁)` Alone and `a(i_V) = 0` Specialization**:
1. The cross-product system `S_V × a = U₁ vt` holds unconditionally:
   - `S_{1,V} a₂ - S_{2,V} a₁ = v₂ U₁`,
   - `S_{2,V} a₀ - S_{0,V} a₂ = (v₁ - P₂ v₂) U₁`,
   - `S_{0,V} a₁ - S_{1,V} a₀ = (v₀ - P₁ v₂ - P₂ (v₁ - P₂ v₂)) U₁`.
2. `(v, a(i_V), U₁)` ALONE (without `m_Γ₁ = m_Γ₂` and without `r₁ = r₂`) uniquely determines
   `(U₀, a, d r)` (and if `r₁ = r₂ ∨ u₁(1) = u₂(1)`, uniquely determines `(r, u, a, d, r_Γ)`).
3. Whenever `a(i_V) = 0`, the solution automatically lies on the Generic Branch with `m_Γ`-independent
   non-zero multiple `U₁ ∣ N_P(v) S_V² (v j_V) ≠ 0`. -/
theorem cubic_codim_one_m_gamma_free_a_dr_uniqueness_from_single_a_coord_and_U1
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r₁ r₂ m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr_Γ₁_ne : r_Γ₁ ≠ 0)
    (a₁ a₂ b₁ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ) (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r₁ * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r₂ * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
        C r₁ * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
        C r₂ * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) •
          (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r₁)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) •
          (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r₂)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        b₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) * (d₁ : ℤ) =
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨1, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ -
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        b₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) * (d₂ : ℤ) =
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨1, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ -
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ₁)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ₂)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
        P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 -
        P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
        P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 -
        P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (hu₁_1_ne : u₁ ⟨1, by omega⟩ ≠ 0) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2_V := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) - v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) - P.coeff 0 * v i2_fin ^ 2
    let S_1_V := T_2_V + P.coeff 2 * S_2_V
    let T_1_V := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (-P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V := T_1_V + P.coeff 1 * S_2_V
    let N_P := fun u0 u1 u2 : ℤ =>
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    let NP_v := N_P (v i0_fin) (v i1_fin) (v i2_fin)
    let i_V : Fin P.natDegree := if S_2_V ≠ 0 then i2_fin else if S_1_V ≠ 0 then i1_fin else i0_fin
    let S_V : ℤ := if S_2_V ≠ 0 then S_2_V else if S_1_V ≠ 0 then S_1_V else S_0_V
    let j_V : Fin P.natDegree := if v i2_fin ≠ 0 then i2_fin else if v i1_fin ≠ 0 then i1_fin else i0_fin
    let U₁_0 := r₁ * u₁ j0_fin
    let U₁_1 := r₁ * u₁ j1_fin
    let U₂_0 := r₂ * u₂ j0_fin
    let U₂_1 := r₂ * u₂ j1_fin
    (S_1_V * a₁ i2_fin - S_2_V * a₁ i1_fin = v i2_fin * U₁_1) ∧
    (S_2_V * a₁ i0_fin - S_0_V * a₁ i2_fin = (v i1_fin - P.coeff 2 * v i2_fin) * U₁_1) ∧
    (S_0_V * a₁ i1_fin - S_1_V * a₁ i0_fin =
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * U₁_1) ∧
    (T_2_V * a₁ i1_fin - T_1_V * a₁ i2_fin = v i2_fin * U₁_0) ∧
    ((-P.coeff 0 * S_2_V) * a₁ i2_fin - T_2_V * a₁ i0_fin = (v i1_fin - P.coeff 2 * v i2_fin) * U₁_0) ∧
    (T_1_V * a₁ i0_fin - (-P.coeff 0 * S_2_V) * a₁ i1_fin =
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * U₁_0) ∧
    (a₁ i_V = 0 →
      NP_v * S_V ^ 2 * v j_V ≠ 0 ∧ U₁_1 ∣ NP_v * S_V ^ 2 * v j_V ∧ u₁ j1_fin ∣ NP_v * S_V ^ 2 * v j_V) ∧
    ((U₁_1 = U₂_1 ∧ a₁ i_V = a₂ i_V) →
      U₁_0 = U₂_0 ∧ a₁ = a₂ ∧ (d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₂ ∧
      ((r₁ = r₂ ∨ u₁ j1_fin = u₂ j1_fin) →
        r₁ = r₂ ∧ u₁ = u₂ ∧ d₁ = d₂ ∧ r_Γ₁ = r_Γ₂)) := by
  intro i0_fin i1_fin i2_fin j0_fin j1_fin S_2_V T_2_V S_1_V T_1_V S_0_V N_P NP_v i_V S_V j_V U₁_0 U₁_1 U₂_0 U₂_1
  let T_0_V := -P.coeff 0 * S_2_V
  have horth := cubic_codim_one_homogeneous_orthogonality_and_thue_reduction
    hmonic hdeg3 d₁ hd₁ N₁ r₁ r_Γ₁ hr₁ hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hr_Γ₁
  have e0 : v i2_fin * a₁ i0_fin + (v i1_fin - P.coeff 2 * v i2_fin) * a₁ i1_fin +
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * a₁ i2_fin = 0 := horth.1
  have e1 : r₁ * u₁ j1_fin = v i1_fin * a₁ i0_fin + (v i0_fin - P.coeff 1 * v i2_fin) * a₁ i1_fin -
      (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * a₁ i2_fin := horth.2.1
  have e2 : r₁ * u₁ j0_fin = v i0_fin * a₁ i0_fin - P.coeff 0 * v i2_fin * a₁ i1_fin -
      P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * a₁ i2_fin := horth.2.2.1
  have hY1 : S_1_V * a₁ i2_fin - S_2_V * a₁ i1_fin = v i2_fin * U₁_1 := by
    change S_1_V * a₁ i2_fin - S_2_V * a₁ i1_fin = v i2_fin * (r₁ * u₁ j1_fin)
    linear_combination - v i1_fin * e0 - v i2_fin * e1
  have hY2 : S_2_V * a₁ i0_fin - S_0_V * a₁ i2_fin = (v i1_fin - P.coeff 2 * v i2_fin) * U₁_1 := by
    change S_2_V * a₁ i0_fin - S_0_V * a₁ i2_fin = (v i1_fin - P.coeff 2 * v i2_fin) * (r₁ * u₁ j1_fin)
    linear_combination - (v i0_fin - P.coeff 1 * v i2_fin) * e0 - (v i1_fin - P.coeff 2 * v i2_fin) * e1
  have hY3 : S_0_V * a₁ i1_fin - S_1_V * a₁ i0_fin =
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * U₁_1 := by
    change S_0_V * a₁ i1_fin - S_1_V * a₁ i0_fin =
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * (r₁ * u₁ j1_fin)
    linear_combination (P.coeff 0 * v i2_fin + P.coeff 1 * (v i1_fin - P.coeff 2 * v i2_fin)) * e0 -
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * e1
  have hX1 : T_2_V * a₁ i1_fin - T_1_V * a₁ i2_fin = v i2_fin * U₁_0 := by
    change T_2_V * a₁ i1_fin - T_1_V * a₁ i2_fin = v i2_fin * (r₁ * u₁ j0_fin)
    linear_combination - v i0_fin * e0 - v i2_fin * e2
  have hX2 : (-P.coeff 0 * S_2_V) * a₁ i2_fin - T_2_V * a₁ i0_fin = (v i1_fin - P.coeff 2 * v i2_fin) * U₁_0 := by
    change (-P.coeff 0 * S_2_V) * a₁ i2_fin - T_2_V * a₁ i0_fin = (v i1_fin - P.coeff 2 * v i2_fin) * (r₁ * u₁ j0_fin)
    linear_combination P.coeff 0 * v i2_fin * e0 - (v i1_fin - P.coeff 2 * v i2_fin) * e2
  have hX3 : T_1_V * a₁ i0_fin - (-P.coeff 0 * S_2_V) * a₁ i1_fin =
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * U₁_0 := by
    change T_1_V * a₁ i0_fin - (-P.coeff 0 * S_2_V) * a₁ i1_fin =
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * (r₁ * u₁ j0_fin)
    linear_combination P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin) * e0 -
      (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * e2
  have hcan := cubic_codim_one_canonical_single_a_coord_dichotomy
    hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r₁ r₂ m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr₁ hr₂ hr_Γ₁_ne
    a₁ a₂ b₁ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
    hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
    hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_1_ne
  have hNP_ne : NP_v ≠ 0 := hcan.1
  have hSV_ne : S_V ≠ 0 := hcan.2.1
  have hv_jV_ne : v j_V ≠ 0 := hcan.2.2.1
  have ha0_spec : a₁ i_V = 0 →
      NP_v * S_V ^ 2 * v j_V ≠ 0 ∧ U₁_1 ∣ NP_v * S_V ^ 2 * v j_V ∧ u₁ j1_fin ∣ NP_v * S_V ^ 2 * v j_V := by
    intro ha0
    rcases hcan.2.2.2.1 with ⟨_, hprod_ne, hU1_dvd, hu1_dvd⟩ | ⟨_, _, ha_ne, _⟩
    · rw [ha0] at hprod_ne hU1_dvd hu1_dvd
      have hsub : S_V ^ 2 - NP_v * (0 : ℤ) ^ 2 * m_Γ₁ = S_V ^ 2 := by ring
      rw [hsub] at hprod_ne hU1_dvd hu1_dvd
      exact ⟨hprod_ne, hU1_dvd, hu1_dvd⟩
    · exact absurd ha0 ha_ne
  have hexp₁ := cubic_codim_one_explicit_uv_m_gamma_rational_system
    hmonic hdeg3 d₁ hd₁ N₁ r₁ m_Γ₁ r_Γ₁ hr₁ hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hm_Γ₁ hr_Γ₁
  have hNP₂ : NP_v = r₂ ^ 2 * r_Γ₂ := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d₂ hd₂ N₂ r₂ r_Γ₂ hr₂ a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hr_Γ₂
  have hr_Γ₂_ne : r_Γ₂ ≠ 0 := by
    intro h0; apply hNP_ne; rw [hNP₂, h0, mul_zero]
  have hexp₂ := cubic_codim_one_explicit_uv_m_gamma_rational_system
    hmonic hdeg3 d₂ hd₂ N₂ r₂ m_Γ₂ r_Γ₂ hr₂ hr_Γ₂_ne a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hm_Γ₂ hr_Γ₂
  have ha2_₁ : NP_v * a₁ i2_fin = U₁_1 * T_2_V + U₁_0 * S_2_V := by
    have h := hexp₁.2.2.2.2.1
    change NP_v * a₁ i2_fin = r₁ * (u₁ j1_fin * T_2_V + u₁ j0_fin * S_2_V) at h
    linear_combination h
  have ha2_₂ : NP_v * a₂ i2_fin = U₂_1 * T_2_V + U₂_0 * S_2_V := by
    have h := hexp₂.2.2.2.2.1
    change NP_v * a₂ i2_fin = r₂ * (u₂ j1_fin * T_2_V + u₂ j0_fin * S_2_V) at h
    linear_combination h
  have ha1_₁ : NP_v * a₁ i1_fin = U₁_1 * T_1_V + U₁_0 * S_1_V := by
    have h := hexp₁.2.2.2.2.2.1
    change NP_v * a₁ i1_fin = r₁ * (u₁ j1_fin * T_1_V + u₁ j0_fin * S_1_V) at h
    linear_combination h
  have ha1_₂ : NP_v * a₂ i1_fin = U₂_1 * T_1_V + U₂_0 * S_1_V := by
    have h := hexp₂.2.2.2.2.2.1
    change NP_v * a₂ i1_fin = r₂ * (u₂ j1_fin * T_1_V + u₂ j0_fin * S_1_V) at h
    linear_combination h
  have ha0_₁ : NP_v * a₁ i0_fin = U₁_1 * T_0_V + U₁_0 * S_0_V := by
    have h := hexp₁.2.2.2.2.2.2
    change NP_v * a₁ i0_fin = r₁ * (u₁ j1_fin * T_0_V + u₁ j0_fin * S_0_V) at h
    linear_combination h
  have ha0_₂ : NP_v * a₂ i0_fin = U₂_1 * T_0_V + U₂_0 * S_0_V := by
    have h := hexp₂.2.2.2.2.2.2
    change NP_v * a₂ i0_fin = r₂ * (u₂ j1_fin * T_0_V + u₂ j0_fin * S_0_V) at h
    linear_combination h
  refine ⟨hY1, hY2, hY3, hX1, hX2, hX3, ha0_spec, ?_⟩
  rintro ⟨hU1, ha_iV⟩
  have hU0 : U₁_0 = U₂_0 := by
    dsimp [i_V] at ha_iV
    by_cases h2 : S_2_V ≠ 0
    · rw [if_pos h2] at ha_iV
      apply mul_right_cancel₀ h2
      have hdiff : U₁_1 * T_2_V + U₁_0 * S_2_V = U₂_1 * T_2_V + U₂_0 * S_2_V := by
        rw [← ha2_₁, ← ha2_₂, ha_iV]
      rw [hU1] at hdiff; linear_combination hdiff
    · rw [if_neg h2] at ha_iV
      by_cases h1 : S_1_V ≠ 0
      · rw [if_pos h1] at ha_iV
        apply mul_right_cancel₀ h1
        have hdiff : U₁_1 * T_1_V + U₁_0 * S_1_V = U₂_1 * T_1_V + U₂_0 * S_1_V := by
          rw [← ha1_₁, ← ha1_₂, ha_iV]
        rw [hU1] at hdiff; linear_combination hdiff
      · rw [if_neg h1] at ha_iV
        have h0 : S_0_V ≠ 0 := by
          dsimp [S_V] at hSV_ne
          rw [if_neg h2, if_neg h1] at hSV_ne
          exact hSV_ne
        apply mul_right_cancel₀ h0
        have hdiff : U₁_1 * T_0_V + U₁_0 * S_0_V = U₂_1 * T_0_V + U₂_0 * S_0_V := by
          rw [← ha0_₁, ← ha0_₂, ha_iV]
        rw [hU1] at hdiff; linear_combination hdiff
  have ha_eq : a₁ = a₂ := by
    ext ⟨i, hi⟩
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · apply mul_left_cancel₀ hNP_ne
      change NP_v * a₁ i0_fin = NP_v * a₂ i0_fin
      rw [ha0_₁, ha0_₂, hU0, hU1]
    · apply mul_left_cancel₀ hNP_ne
      change NP_v * a₁ i1_fin = NP_v * a₂ i1_fin
      rw [ha1_₁, ha1_₂, hU0, hU1]
    · apply mul_left_cancel₀ hNP_ne
      change NP_v * a₁ i2_fin = NP_v * a₂ i2_fin
      rw [ha2_₁, ha2_₂, hU0, hU1]
  have hdr_eq : (d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₂ := by
    rw [← hnorm₁, ← hnorm₂, ha_eq]
  refine ⟨hU0, ha_eq, hdr_eq, ?_⟩
  intro hru1
  have hr_eq : r₁ = r₂ := by
    rcases hru1 with hr_eq | hu1_eq
    · exact hr_eq
    · apply mul_right_cancel₀ (hu1_eq ▸ hu₁_1_ne)
      calc r₁ * u₂ j1_fin = r₁ * u₁ j1_fin := by rw [hu1_eq]
        _ = U₁_1 := rfl
        _ = U₂_1 := hU1
        _ = r₂ * u₂ j1_fin := rfl
  subst hr_eq
  have hu0_eq : u₁ j0_fin = u₂ j0_fin := mul_left_cancel₀ hr₁ hU0
  have hu1_eq : u₁ j1_fin = u₂ j1_fin := mul_left_cancel₀ hr₁ hU1
  have hu_eq : u₁ = u₂ := by
    ext ⟨j, hj⟩
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hj2 with rfl | rfl
    · exact hu0_eq
    · exact hu1_eq
  have hd_eq : d₁ = d₂ := by
    exact Nat.cast_injective (mul_right_cancel₀ hr₁ hdr_eq)
  subst hd_eq; subst hu_eq
  have hr_Γ_eq : r_Γ₁ = r_Γ₂ := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd₁)
    exact hr_Γ₁.symm.trans hr_Γ₂
  exact ⟨rfl, rfl, rfl, hr_Γ_eq⟩

/-- **Master Canonical Single-`a`-Coordinate Existence, Dichotomy, and Cross-Product System (`g = 3`)**:
Combines `exists_cubic_codim_one_single_a_coord_U1_divisor_parametrization`,
`cubic_codim_one_canonical_single_a_coord_dichotomy`, and
`cubic_codim_one_m_gamma_free_a_dr_uniqueness_from_single_a_coord_and_U1`: for every `d ∣ P.eval N`
with `2 ≤ d` and `(B₂ : ℤ) < |N|`, the canonical indices `(i_V, j_V)` (depending ONLY on `v`)
yield `S_V ≠ 0`, `v j_V ≠ 0`, the cross-product relations `S_V × a = U₁ vt` and `T_V × a = - U₀ vt`,
and the exact Generic vs Degenerate single-`a`-coordinate divisor dichotomy. -/
theorem exists_cubic_codim_one_canonical_single_a_coord_master_system
    {P : ℤ[X]} (hmonic : P.Monic) [IsDomain (AdjoinRoot P)] (hdeg3 : P.natDegree = 3) :
    let pb := AdjoinRoot.powerBasis' hmonic
    let hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hmonic
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let N_P := fun u0 u1 u2 : ℤ =>
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    ∃ C_P : ℕ, 1 ≤ C_P ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (N : ℤ), (d : ℤ) ∣ P.eval N →
      ∃ (B₁ B₂ : ℕ) (a b v : Fin P.natDegree → ℤ) (u : Fin (P.natDegree - 1) → ℤ)
        (r m_Γ r_Γ m k : ℤ) (Q_AB Q_AV : ℤ[X]),
        let x : AdjoinRoot P := ∑ i : Fin pb.dim, a (i.cast hdim) • pb.basis i
        let M := Algebra.leftMulMatrix pb.basis x
        let N_Γ : ℤ := u j0_fin ^ 3 - P.coeff 2 * u j0_fin ^ 2 * u j1_fin +
          P.coeff 1 * u j0_fin * u j1_fin ^ 2 - P.coeff 0 * u j1_fin ^ 3
        let S_2_V := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) - v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
        let T_2_V := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) - P.coeff 0 * v i2_fin ^ 2
        let S_1_V := T_2_V + P.coeff 2 * S_2_V
        let T_1_V := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
          v i2_fin * (-P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
        let S_0_V := T_1_V + P.coeff 1 * S_2_V
        let NP_v := N_P (v i0_fin) (v i1_fin) (v i2_fin)
        let i_V : Fin P.natDegree := if S_2_V ≠ 0 then i2_fin else if S_1_V ≠ 0 then i1_fin else i0_fin
        let S_V : ℤ := if S_2_V ≠ 0 then S_2_V else if S_1_V ≠ 0 then S_1_V else S_0_V
        let j_V : Fin P.natDegree := if v i2_fin ≠ 0 then i2_fin else if v i1_fin ≠ 0 then i1_fin else i0_fin
        let U_0 := r * u j0_fin
        let U_1 := r * u j1_fin
        1 ≤ B₁ ∧ B₁ ^ P.natDegree ≤ d ∧ d < (B₁ + 1) ^ P.natDegree ∧
        1 ≤ B₂ ∧ B₂ ^ (P.natDegree - 1) ≤ d ∧ d < (B₂ + 1) ^ (P.natDegree - 1) ∧
        (∃ i, a i ≠ 0) ∧ (∀ i, |a i| ≤ (B₁ : ℤ)) ∧
        (∀ i, (B₁ : ℤ) * |b i| ≤ (C_P : ℤ) * (1 + |N|)) ∧
        (∀ i j, |a i * b j| ≤ (C_P : ℤ) * (1 + |N|)) ∧
        (∃ j, u j ≠ 0) ∧ (∀ j, |u j| ≤ (B₂ : ℤ)) ∧
        (∃ i, v i ≠ 0) ∧
        (∀ i, (B₁ : ℤ) * |v i| ≤ (C_P : ℤ) * (B₂ : ℤ)) ∧
        (∀ i, |v i| ^ (P.natDegree - 1) ≤ (C_P : ℤ) * (B₁ : ℤ)) ∧
        1 ≤ r.natAbs ∧ r.natAbs ≤ C_P ∧ r ≠ 0 ∧
        1 ≤ r_Γ.natAbs ∧ r_Γ.natAbs ≤ C_P * B₂ ∧ r_Γ ≠ 0 ∧ N_Γ ≠ 0 ∧
        (B₂ : ℤ) * |m_Γ| ≤ 1 + |N| ∧
        Algebra.norm ℤ x = (d : ℤ) * r ∧
        (∀ i : Fin pb.dim, b (i.cast hdim) * (d : ℤ) = M.adjugate i ⟨1, by omega⟩ - M.adjugate i ⟨0, by omega⟩ * N) ∧
        (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
          (∑ i : Fin P.natDegree, C (b i) * X ^ (i : ℕ)) - C r * (X - C N) = P * Q_AB ∧
        (∑ i : Fin P.natDegree, C (a i) * X ^ (i : ℕ)) *
          (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
          C r * (∑ j : Fin (P.natDegree - 1), C (u j) * X ^ (j : ℕ)) = P * Q_AV ∧
        u j0_fin + u j1_fin * N = (d : ℤ) * m_Γ ∧
        N_Γ = (d : ℤ) * r_Γ ∧
        N ^ 3 + P.coeff 2 * N ^ 2 + P.coeff 1 * N + P.coeff 0 = (d : ℤ) * m ∧
        a i0_fin + a i1_fin * N + a i2_fin * N ^ 2 = (d : ℤ) * k ∧
        ((B₂ : ℤ) < |N| →
          u j1_fin ≠ 0 ∧ m_Γ ≠ 0 ∧ NP_v = r ^ 2 * r_Γ ∧ NP_v ≠ 0 ∧ S_V ≠ 0 ∧ v j_V ≠ 0 ∧
          (S_1_V * a i2_fin - S_2_V * a i1_fin = v i2_fin * U_1) ∧
          (S_2_V * a i0_fin - S_0_V * a i2_fin = (v i1_fin - P.coeff 2 * v i2_fin) * U_1) ∧
          (S_0_V * a i1_fin - S_1_V * a i0_fin =
            (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * U_1) ∧
          (T_2_V * a i1_fin - T_1_V * a i2_fin = v i2_fin * U_0) ∧
          ((-P.coeff 0 * S_2_V) * a i2_fin - T_2_V * a i0_fin = (v i1_fin - P.coeff 2 * v i2_fin) * U_0) ∧
          (T_1_V * a i0_fin - (-P.coeff 0 * S_2_V) * a i1_fin =
            (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) * U_0) ∧
          ((S_V ^ 2 - NP_v * a i_V ^ 2 * m_Γ ≠ 0 ∧
            NP_v * (S_V ^ 2 - NP_v * a i_V ^ 2 * m_Γ) * v j_V ≠ 0 ∧
            U_1 ∣ NP_v * (S_V ^ 2 - NP_v * a i_V ^ 2 * m_Γ) * v j_V ∧
            u j1_fin ∣ NP_v * (S_V ^ 2 - NP_v * a i_V ^ 2 * m_Γ) * v j_V) ∨
           (S_V ^ 2 = NP_v * a i_V ^ 2 * m_Γ ∧
            S_V ^ 2 ≠ 0 ∧ a i_V ≠ 0 ∧ m_Γ ≠ 0 ∧
            a i_V ∣ S_V ^ 2 ∧ m_Γ ∣ S_V ^ 2 ∧
            (NP_v * a i_V ^ 2) ∣ S_V ^ 2 ∧ (NP_v * m_Γ) ∣ S_V ^ 2))) := by
  intro pb hdim i0_fin i1_fin i2_fin j0_fin j1_fin N_P
  obtain ⟨C_P, hC_P_pos, hex⟩ := exists_cubic_codim_one_single_a_coord_U1_divisor_parametrization hmonic hdeg3
  refine ⟨C_P, hC_P_pos, fun d hd2 N hPN => ?_⟩
  have hd_ne : d ≠ 0 := by omega
  obtain ⟨B₁, B₂, a, b, v, u, r, m_Γ, r_Γ, m, k, Q_AB, Q_AV,
    hB₁_pos, hB₁_le, hd_lt₁, hB₂_pos, hB₂_le, hd_lt₂,
    ha_ne, ha_le, hb_le, hab_le, hu_ne, hu_le, hv_ne, hv_le₁, hv_le₂,
    hr_pos, hr_le, hr_ne, hr_Γ_pos, hr_Γ_le, hr_Γ_ne, hN_Γ_ne, hm_Γ_le,
    hnorm, hdb, hQ_AB, hQ_AV, hm_Γ, hr_Γ, hm, hk, hlarge⟩ := hex d hd2 N hPN
  refine ⟨B₁, B₂, a, b, v, u, r, m_Γ, r_Γ, m, k, Q_AB, Q_AV,
    hB₁_pos, hB₁_le, hd_lt₁, hB₂_pos, hB₂_le, hd_lt₂,
    ha_ne, ha_le, hb_le, hab_le, hu_ne, hu_le, hv_ne, hv_le₁, hv_le₂,
    hr_pos, hr_le, hr_ne, hr_Γ_pos, hr_Γ_le, hr_Γ_ne, hN_Γ_ne, hm_Γ_le,
    hnorm, hdb, hQ_AB, hQ_AV, hm_Γ, hr_Γ, hm, hk, ?_⟩
  intro hN_gt
  have h1 := hlarge hN_gt
  have hcan := cubic_codim_one_canonical_single_a_coord_dichotomy
    hmonic hdeg3 d d hd_ne hd_ne N N r r m_Γ m_Γ r_Γ r_Γ m m k k hr_ne hr_ne hr_Γ_ne
    a a b b v u u Q_AB Q_AB Q_AV Q_AV
    hQ_AB hQ_AB hQ_AV hQ_AV hnorm hnorm hdb hdb
    hm_Γ hm_Γ hr_Γ hr_Γ hm hm hk hk h1.1
  have hmfree := cubic_codim_one_m_gamma_free_a_dr_uniqueness_from_single_a_coord_and_U1
    hmonic hdeg3 d d hd_ne hd_ne N N r r m_Γ m_Γ r_Γ r_Γ m m k k hr_ne hr_ne hr_Γ_ne
    a a b b v u u Q_AB Q_AB Q_AV Q_AV
    hQ_AB hQ_AB hQ_AV hQ_AV hnorm hnorm hdb hdb
    hm_Γ hm_Γ hr_Γ hr_Γ hm hm hk hk h1.1
  exact ⟨h1.1, h1.2.1, h1.2.2.1, hcan.1, hcan.2.1, hcan.2.2.1,
    hmfree.1, hmfree.2.1, hmfree.2.2.1,
    hmfree.2.2.2.1, hmfree.2.2.2.2.1, hmfree.2.2.2.2.2.1, hcan.2.2.2.1⟩

/-- **Canonical `T_V`-Based `(v, m_Γ, U₀)` Divisor Dichotomy and Reconstruction Theorem**:
Choosing the canonical index `k_V ∈ {2, 1, 0}` where `T_{k_V,V} ≠ 0` and `j_V ∈ {2, 1, 0}` where
`v j_V ≠ 0` (both depending ONLY on `v`):
1. `T_V ≠ 0`, `v j_V ≠ 0`, `N_P(v) a(k_V) - U₀ S_{k_V,V} = U₁ T_V ≠ 0`, and
   `(N_P(v) a(k_V) - U₀ S_{k_V,V}) ∣ T_V (N_P(v) - U₀² m_Γ) (v j_V)` (where the RHS depends ONLY on `(v, m_Γ, U₀)`).
2. Either:
   - **Branch A (`N_P(v) - U₀² m_Γ ≠ 0`)**: `T_V (N_P(v) - U₀² m_Γ) (v j_V) ≠ 0` is a non-zero integer
     depending only on `(v, m_Γ, U₀)` and divisible by `N_P(v) a(k_V) - U₀ S_{k_V,V} = U₁ T_V ≠ 0`.
   - **Branch B (`N_P(v) = U₀² m_Γ`)**: `U₀² ∣ N_P(v)` and `m_Γ ∣ N_P(v)`, and `(v, U₀, a(k_V))`
     uniquely determines `(U₁, m_Γ, a, N, d r)` without `m_Γ₁ = m_Γ₂`. -/
theorem cubic_codim_one_canonical_T_V_divisor_dichotomy
    {P : ℤ[X]} (hmonic : P.Monic) (hdeg3 : P.natDegree = 3)
    (d₁ d₂ : ℕ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (N₁ N₂ r₁ r₂ m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ : ℤ)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr_Γ₁_ne : r_Γ₁ ≠ 0)
    (a₁ a₂ b₁ b₂ v : Fin P.natDegree → ℤ)
    (u₁ u₂ : Fin (P.natDegree - 1) → ℤ) (Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂ : ℤ[X])
    (hQ_AB₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (b₁ i) * X ^ (i : ℕ)) - C r₁ * (X - C N₁) = P * Q_AB₁)
    (hQ_AB₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (b₂ i) * X ^ (i : ℕ)) - C r₂ * (X - C N₂) = P * Q_AB₂)
    (hQ_AV₁ : (∑ i : Fin P.natDegree, C (a₁ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
        C r₁ * (∑ j : Fin (P.natDegree - 1), C (u₁ j) * X ^ (j : ℕ)) = P * Q_AV₁)
    (hQ_AV₂ : (∑ i : Fin P.natDegree, C (a₂ i) * X ^ (i : ℕ)) *
        (∑ i : Fin P.natDegree, C (v i) * X ^ (i : ℕ)) -
        C r₂ * (∑ j : Fin (P.natDegree - 1), C (u₂ j) * X ^ (j : ℕ)) = P * Q_AV₂)
    (hnorm₁ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) •
          (AdjoinRoot.powerBasis' hmonic).basis i) = (d₁ : ℤ) * r₁)
    (hnorm₂ : Algebra.norm ℤ (∑ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) •
          (AdjoinRoot.powerBasis' hmonic).basis i) = (d₂ : ℤ) * r₂)
    (hdb₁ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        b₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) * (d₁ : ℤ) =
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨1, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ -
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₁ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ * N₁)
    (hdb₂ : ∀ i : Fin (AdjoinRoot.powerBasis' hmonic).dim,
        b₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) i) * (d₂ : ℤ) =
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨1, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ -
          (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hmonic).basis
            (∑ k : Fin (AdjoinRoot.powerBasis' hmonic).dim,
              a₂ (Fin.cast (AdjoinRoot.powerBasis'_dim hmonic) k) •
                (AdjoinRoot.powerBasis' hmonic).basis k)).adjugate i
            ⟨0, by rw [AdjoinRoot.powerBasis'_dim]; omega⟩ * N₂)
    (hm_Γ₁ : u₁ ⟨0, by omega⟩ + u₁ ⟨1, by omega⟩ * N₁ = (d₁ : ℤ) * m_Γ₁)
    (hm_Γ₂ : u₂ ⟨0, by omega⟩ + u₂ ⟨1, by omega⟩ * N₂ = (d₂ : ℤ) * m_Γ₂)
    (hr_Γ₁ : u₁ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₁ ⟨0, by omega⟩ ^ 2 * u₁ ⟨1, by omega⟩ +
        P.coeff 1 * u₁ ⟨0, by omega⟩ * u₁ ⟨1, by omega⟩ ^ 2 -
        P.coeff 0 * u₁ ⟨1, by omega⟩ ^ 3 = (d₁ : ℤ) * r_Γ₁)
    (hr_Γ₂ : u₂ ⟨0, by omega⟩ ^ 3 - P.coeff 2 * u₂ ⟨0, by omega⟩ ^ 2 * u₂ ⟨1, by omega⟩ +
        P.coeff 1 * u₂ ⟨0, by omega⟩ * u₂ ⟨1, by omega⟩ ^ 2 -
        P.coeff 0 * u₂ ⟨1, by omega⟩ ^ 3 = (d₂ : ℤ) * r_Γ₂)
    (hm₁ : N₁ ^ 3 + P.coeff 2 * N₁ ^ 2 + P.coeff 1 * N₁ + P.coeff 0 = (d₁ : ℤ) * m₁)
    (hm₂ : N₂ ^ 3 + P.coeff 2 * N₂ ^ 2 + P.coeff 1 * N₂ + P.coeff 0 = (d₂ : ℤ) * m₂)
    (hk₁ : a₁ ⟨0, by omega⟩ + a₁ ⟨1, by omega⟩ * N₁ + a₁ ⟨2, by omega⟩ * N₁ ^ 2 = (d₁ : ℤ) * k₁)
    (hk₂ : a₂ ⟨0, by omega⟩ + a₂ ⟨1, by omega⟩ * N₂ + a₂ ⟨2, by omega⟩ * N₂ ^ 2 = (d₂ : ℤ) * k₂)
    (hu₁_1_ne : u₁ ⟨1, by omega⟩ ≠ 0) :
    let i0_fin : Fin P.natDegree := ⟨0, by omega⟩
    let i1_fin : Fin P.natDegree := ⟨1, by omega⟩
    let i2_fin : Fin P.natDegree := ⟨2, by omega⟩
    let j0_fin : Fin (P.natDegree - 1) := ⟨0, by omega⟩
    let j1_fin : Fin (P.natDegree - 1) := ⟨1, by omega⟩
    let S_2_V := v i1_fin * (v i1_fin - P.coeff 2 * v i2_fin) - v i2_fin * (v i0_fin - P.coeff 1 * v i2_fin)
    let T_2_V := v i0_fin * (v i2_fin * P.coeff 2 - v i1_fin) - P.coeff 0 * v i2_fin ^ 2
    let S_1_V := T_2_V + P.coeff 2 * S_2_V
    let T_1_V := v i0_fin * (v i0_fin - P.coeff 1 * v i2_fin - P.coeff 2 * (v i1_fin - P.coeff 2 * v i2_fin)) -
      v i2_fin * (-P.coeff 0 * (v i1_fin - P.coeff 2 * v i2_fin))
    let S_0_V := T_1_V + P.coeff 1 * S_2_V
    let T_0_V := -P.coeff 0 * S_2_V
    let N_P := fun u0 u1 u2 : ℤ =>
      u0 ^ 3 - P.coeff 2 * u0 ^ 2 * u1 + (P.coeff 2 ^ 2 - 2 * P.coeff 1) * u0 ^ 2 * u2 +
      P.coeff 1 * u0 * u1 ^ 2 - (P.coeff 1 * P.coeff 2 - 3 * P.coeff 0) * u0 * u1 * u2 +
      (P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2) * u0 * u2 ^ 2 - P.coeff 0 * u1 ^ 3 +
      P.coeff 0 * P.coeff 2 * u1 ^ 2 * u2 - P.coeff 0 * P.coeff 1 * u1 * u2 ^ 2 +
      P.coeff 0 ^ 2 * u2 ^ 3
    let NP_v := N_P (v i0_fin) (v i1_fin) (v i2_fin)
    let k_V : Fin P.natDegree := if T_2_V ≠ 0 then i2_fin else if T_1_V ≠ 0 then i1_fin else i0_fin
    let T_V : ℤ := if T_2_V ≠ 0 then T_2_V else if T_1_V ≠ 0 then T_1_V else T_0_V
    let S_kV : ℤ := if T_2_V ≠ 0 then S_2_V else if T_1_V ≠ 0 then S_1_V else S_0_V
    let j_V : Fin P.natDegree := if v i2_fin ≠ 0 then i2_fin else if v i1_fin ≠ 0 then i1_fin else i0_fin
    let U₁_0 := r₁ * u₁ j0_fin
    let U₁_1 := r₁ * u₁ j1_fin
    let U₂_0 := r₂ * u₂ j0_fin
    let U₂_1 := r₂ * u₂ j1_fin
    T_V ≠ 0 ∧ v j_V ≠ 0 ∧
    NP_v * a₁ k_V - U₁_0 * S_kV = U₁_1 * T_V ∧
    NP_v * a₁ k_V - U₁_0 * S_kV ≠ 0 ∧
    ((NP_v * a₁ k_V - U₁_0 * S_kV) ∣ T_V * (NP_v - U₁_0 ^ 2 * m_Γ₁) * v j_V) ∧
    ((NP_v - U₁_0 ^ 2 * m_Γ₁ ≠ 0 ∧ T_V * (NP_v - U₁_0 ^ 2 * m_Γ₁) * v j_V ≠ 0) ∨
     (NP_v = U₁_0 ^ 2 * m_Γ₁ ∧ U₁_0 ^ 2 ∣ NP_v ∧ m_Γ₁ ∣ NP_v)) ∧
    ((U₁_0 = U₂_0 ∧ a₁ k_V = a₂ k_V ∧
      (m_Γ₁ = m_Γ₂ ∨ (NP_v = U₁_0 ^ 2 * m_Γ₁ ∧ NP_v = U₂_0 ^ 2 * m_Γ₂))) →
      U₁_1 = U₂_1 ∧ m_Γ₁ = m_Γ₂ ∧ a₁ = a₂ ∧ N₁ = N₂ ∧ (d₁ : ℤ) * r₁ = (d₂ : ℤ) * r₂ ∧
      ((r₁ = r₂ ∨ u₁ j1_fin = u₂ j1_fin) →
        r₁ = r₂ ∧ u₁ = u₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ r_Γ₁ = r_Γ₂ ∧ m₁ = m₂ ∧ k₁ = k₂ ∧
        Q_AB₁ = Q_AB₂ ∧ Q_AV₁ = Q_AV₂)) := by
  intro i0_fin i1_fin i2_fin j0_fin j1_fin S_2_V T_2_V S_1_V T_1_V S_0_V T_0_V N_P NP_v k_V T_V S_kV j_V U₁_0 U₁_1 U₂_0 U₂_1
  have hTV_self := cubic_codim_one_TV_nonvanishing_and_single_a_coord_u0_uniqueness
    hmonic hdeg3 d₁ d₁ hd₁ hd₁ N₁ N₁ r₁ m_Γ₁ m_Γ₁ r_Γ₁ r_Γ₁ m₁ m₁ k₁ k₁ hr₁ hr_Γ₁_ne
    a₁ a₁ b₁ b₁ v u₁ u₁ Q_AB₁ Q_AB₁ Q_AV₁ Q_AV₁
    hQ_AB₁ hQ_AB₁ hQ_AV₁ hQ_AV₁ hnorm₁ hnorm₁ hdb₁ hdb₁
    hm_Γ₁ hm_Γ₁ hr_Γ₁ hr_Γ₁ hm₁ hm₁ hk₁ hk₁ hu₁_1_ne
  have hU_sys := cubic_codim_one_r_free_U0_U1_divisor_and_uniqueness_system
    hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r₁ r₂ m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr₁ hr₂ hr_Γ₁_ne
    a₁ a₂ b₁ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
    hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
    hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_1_ne
  have hcan := cubic_codim_one_canonical_single_a_coord_dichotomy
    hmonic hdeg3 d₁ d₂ hd₁ hd₂ N₁ N₂ r₁ r₂ m_Γ₁ m_Γ₂ r_Γ₁ r_Γ₂ m₁ m₂ k₁ k₂ hr₁ hr₂ hr_Γ₁_ne
    a₁ a₂ b₁ b₂ v u₁ u₂ Q_AB₁ Q_AB₂ Q_AV₁ Q_AV₂
    hQ_AB₁ hQ_AB₂ hQ_AV₁ hQ_AV₂ hnorm₁ hnorm₂ hdb₁ hdb₂
    hm_Γ₁ hm_Γ₂ hr_Γ₁ hr_Γ₂ hm₁ hm₂ hk₁ hk₂ hu₁_1_ne
  have hTV_ne : T_V ≠ 0 := by
    dsimp [T_V]
    by_cases h2 : T_2_V ≠ 0
    · rw [if_pos h2]; exact h2
    · rw [if_neg h2]
      by_cases h1 : T_1_V ≠ 0
      · rw [if_pos h1]; exact h1
      · rw [if_neg h1]
        rcases hTV_self.2.1 with h | h | h
        · exact absurd h h2
        · exact absurd h h1
        · exact h
  have hv_jV_ne : v j_V ≠ 0 := hcan.2.2.1
  have hexp₁ := cubic_codim_one_explicit_uv_m_gamma_rational_system
    hmonic hdeg3 d₁ hd₁ N₁ r₁ m_Γ₁ r_Γ₁ hr₁ hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hm_Γ₁ hr_Γ₁
  have hNP_ne : NP_v ≠ 0 := hU_sys.1
  have hNP₂ : NP_v = r₂ ^ 2 * r_Γ₂ := cubic_codim_one_norm_v_eq_r_sq_mul_r_gamma
    hmonic hdeg3 d₂ hd₂ N₂ r₂ r_Γ₂ hr₂ a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hr_Γ₂
  have hr_Γ₂_ne : r_Γ₂ ≠ 0 := by
    intro h0; apply hNP_ne; rw [hNP₂, h0, mul_zero]
  have hexp₂ := cubic_codim_one_explicit_uv_m_gamma_rational_system
    hmonic hdeg3 d₂ hd₂ N₂ r₂ m_Γ₂ r_Γ₂ hr₂ hr_Γ₂_ne a₂ b₂ v u₂ Q_AV₂ hQ_AV₂ hnorm₂ hdb₂ hm_Γ₂ hr_Γ₂
  have ha2_₁ : NP_v * a₁ i2_fin = U₁_1 * T_2_V + U₁_0 * S_2_V := by
    have h := hexp₁.2.2.2.2.1
    change NP_v * a₁ i2_fin = r₁ * (u₁ j1_fin * T_2_V + u₁ j0_fin * S_2_V) at h
    linear_combination h
  have ha2_₂ : NP_v * a₂ i2_fin = U₂_1 * T_2_V + U₂_0 * S_2_V := by
    have h := hexp₂.2.2.2.2.1
    change NP_v * a₂ i2_fin = r₂ * (u₂ j1_fin * T_2_V + u₂ j0_fin * S_2_V) at h
    linear_combination h
  have ha1_₁ : NP_v * a₁ i1_fin = U₁_1 * T_1_V + U₁_0 * S_1_V := by
    have h := hexp₁.2.2.2.2.2.1
    change NP_v * a₁ i1_fin = r₁ * (u₁ j1_fin * T_1_V + u₁ j0_fin * S_1_V) at h
    linear_combination h
  have ha1_₂ : NP_v * a₂ i1_fin = U₂_1 * T_1_V + U₂_0 * S_1_V := by
    have h := hexp₂.2.2.2.2.2.1
    change NP_v * a₂ i1_fin = r₂ * (u₂ j1_fin * T_1_V + u₂ j0_fin * S_1_V) at h
    linear_combination h
  have ha0_₁ : NP_v * a₁ i0_fin = U₁_1 * T_0_V + U₁_0 * S_0_V := by
    have h := hexp₁.2.2.2.2.2.2
    change NP_v * a₁ i0_fin = r₁ * (u₁ j1_fin * T_0_V + u₁ j0_fin * S_0_V) at h
    linear_combination h
  have ha0_₂ : NP_v * a₂ i0_fin = U₂_1 * T_0_V + U₂_0 * S_0_V := by
    have h := hexp₂.2.2.2.2.2.2
    change NP_v * a₂ i0_fin = r₂ * (u₂ j1_fin * T_0_V + u₂ j0_fin * S_0_V) at h
    linear_combination h
  have hlin_kV : NP_v * a₁ k_V - U₁_0 * S_kV = U₁_1 * T_V := by
    dsimp [k_V, T_V, S_kV]
    by_cases h2 : T_2_V ≠ 0
    · rw [if_pos h2, if_pos h2, if_pos h2]; linear_combination ha2_₁
    · rw [if_neg h2, if_neg h2, if_neg h2]
      by_cases h1 : T_1_V ≠ 0
      · rw [if_pos h1, if_pos h1, if_pos h1]; linear_combination ha1_₁
      · rw [if_neg h1, if_neg h1, if_neg h1]; linear_combination ha0_₁
  have hU1_ne : U₁_1 ≠ 0 := mul_ne_zero hr₁ hu₁_1_ne
  have hlin_kV_ne : NP_v * a₁ k_V - U₁_0 * S_kV ≠ 0 := by
    rw [hlin_kV]; exact mul_ne_zero hU1_ne hTV_ne
  have hdvd_jV : U₁_1 ∣ (NP_v - U₁_0 ^ 2 * m_Γ₁) * v j_V := by
    rcases j_V with ⟨j, hj⟩
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj3 with rfl | rfl | rfl
    · exact hU_sys.2.1
    · exact hU_sys.2.2.1
    · exact hU_sys.2.2.2.1
  have hdvd_TV : (NP_v * a₁ k_V - U₁_0 * S_kV) ∣ T_V * (NP_v - U₁_0 ^ 2 * m_Γ₁) * v j_V := by
    rw [hlin_kV]
    rcases hdvd_jV with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    linear_combination T_V * hc
  have hdich : (NP_v - U₁_0 ^ 2 * m_Γ₁ ≠ 0 ∧ T_V * (NP_v - U₁_0 ^ 2 * m_Γ₁) * v j_V ≠ 0) ∨
      (NP_v = U₁_0 ^ 2 * m_Γ₁ ∧ U₁_0 ^ 2 ∣ NP_v ∧ m_Γ₁ ∣ NP_v) := by
    by_cases h0 : NP_v - U₁_0 ^ 2 * m_Γ₁ = 0
    · right
      have heq : NP_v = U₁_0 ^ 2 * m_Γ₁ := sub_eq_zero.mp h0
      exact ⟨heq, ⟨m_Γ₁, heq⟩, ⟨U₁_0 ^ 2, by rw [heq]; ring⟩⟩
    · left
      exact ⟨h0, mul_ne_zero (mul_ne_zero hTV_ne h0) hv_jV_ne⟩
  refine ⟨hTV_ne, hv_jV_ne, hlin_kV, hlin_kV_ne, hdvd_TV, hdich, ?_⟩
  rintro ⟨hU0_eq, ha_kV_eq, hm_or_B⟩
  have h_idx : (T_2_V ≠ 0 ∧ a₁ i2_fin = a₂ i2_fin) ∨
      (T_1_V ≠ 0 ∧ a₁ i1_fin = a₂ i1_fin) ∨
      (T_0_V ≠ 0 ∧ a₁ i0_fin = a₂ i0_fin) := by
    dsimp [k_V] at ha_kV_eq
    by_cases h2 : T_2_V ≠ 0
    · rw [if_pos h2] at ha_kV_eq; exact Or.inl ⟨h2, ha_kV_eq⟩
    · rw [if_neg h2] at ha_kV_eq
      by_cases h1 : T_1_V ≠ 0
      · rw [if_pos h1] at ha_kV_eq; exact Or.inr (Or.inl ⟨h1, ha_kV_eq⟩)
      · rw [if_neg h1] at ha_kV_eq
        have h0 : T_0_V ≠ 0 := by
          dsimp [T_V] at hTV_ne
          rw [if_neg h2, if_neg h1] at hTV_ne
          exact hTV_ne
        exact Or.inr (Or.inr ⟨h0, ha_kV_eq⟩)
  rcases hm_or_B with hm_eq | ⟨hB1, hB2⟩
  · have hU1_eq : U₁_1 = U₂_1 := by
      rcases h_idx with ⟨hT2, ha2⟩ | ⟨hT1, ha1⟩ | ⟨hT0, ha0⟩
      · apply mul_right_cancel₀ hT2
        have hdiff : U₁_1 * T_2_V + U₁_0 * S_2_V = U₂_1 * T_2_V + U₂_0 * S_2_V := by
          rw [← ha2_₁, ← ha2_₂, ha2]
        rw [hU0_eq] at hdiff; linear_combination hdiff
      · apply mul_right_cancel₀ hT1
        have hdiff : U₁_1 * T_1_V + U₁_0 * S_1_V = U₂_1 * T_1_V + U₂_0 * S_1_V := by
          rw [← ha1_₁, ← ha1_₂, ha1]
        rw [hU0_eq] at hdiff; linear_combination hdiff
      · apply mul_right_cancel₀ hT0
        have hdiff : U₁_1 * T_0_V + U₁_0 * S_0_V = U₂_1 * T_0_V + U₂_0 * S_0_V := by
          rw [← ha0_₁, ← ha0_₂, ha0]
        rw [hU0_eq] at hdiff; linear_combination hdiff
    have ha_eq : a₁ = a₂ := by
      ext ⟨i, hi⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · apply mul_left_cancel₀ hNP_ne
        change NP_v * a₁ i0_fin = NP_v * a₂ i0_fin
        rw [ha0_₁, ha0_₂, hU0_eq, hU1_eq]
      · apply mul_left_cancel₀ hNP_ne
        change NP_v * a₁ i1_fin = NP_v * a₂ i1_fin
        rw [ha1_₁, ha1_₂, hU0_eq, hU1_eq]
      · apply mul_left_cancel₀ hNP_ne
        change NP_v * a₁ i2_fin = NP_v * a₂ i2_fin
        rw [ha2_₁, ha2_₂, hU0_eq, hU1_eq]
    have hS_idx : (S_2_V ≠ 0 ∧ a₁ i2_fin = a₂ i2_fin) ∨
        (S_1_V ≠ 0 ∧ a₁ i1_fin = a₂ i1_fin) ∨
        (S_0_V ≠ 0 ∧ a₁ i0_fin = a₂ i0_fin) := by
      have hSV := cubic_codim_one_d_free_a_reconstruction_and_SV_nonvanishing
        hmonic hdeg3 d₁ hd₁ N₁ r₁ r_Γ₁ hr₁ hr_Γ₁_ne a₁ b₁ v u₁ Q_AV₁ hQ_AV₁ hnorm₁ hdb₁ hr_Γ₁
      rcases hSV.2.1 with hS2 | hS1 | hS0
      · exact Or.inl ⟨hS2, by rw [ha_eq]⟩
      · exact Or.inr (Or.inl ⟨hS1, by rw [ha_eq]⟩)
      · exact Or.inr (Or.inr ⟨hS0, by rw [ha_eq]⟩)
    have hA := hU_sys.2.2.2.2.2.1 ⟨hU1_eq, hm_eq, hS_idx⟩
    exact ⟨hU1_eq, hm_eq, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩
  · exact (hU_sys.2.2.2.2.2.2 ⟨hB1, hB2⟩).2.2 ⟨hU0_eq, h_idx⟩

end Erdos975
