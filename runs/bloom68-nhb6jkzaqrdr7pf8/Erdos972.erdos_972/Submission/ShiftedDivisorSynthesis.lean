import Submission.ResonantWindowSieve

/-!
# Shifted Divisor Synthesis and Five-Shift Cross-Remainder Grid Factorizations

This module synthesizes the shifted-divisor reflection principles, cross-remainder atomic
factorizations, and five-shift `(M, M + 1, M + 2, 2M + 1, 2M + 3)` cross-remainder grid
decompositions of the three-layer resonant windows across the global seven-component ensemble.
-/

set_option linter.style.longLine false

namespace Erdos972

/-- **Consecutive Odd Triple Reflection and Cross-Remainder Atomic Shifted-Divisor Factorization**:
Under the standard three-layer hypotheses with `p = a * b`, `q = c * d`, and resonant windows
`W_U, W_Ubar, W_W, W_Wbar`:
1. **Universal Consecutive Odd Triple `(2x - 1)(2x + 1)(2x + 3)` Multiplicativity and Shifted Reflection (`x + y = M`)**:
   - For any `x, G : ℕ` with `1 ≤ x`:
     `Coprime (2x - 1) (2x + 1) ∧ Coprime (2x + 1) (2x + 3) ∧ Coprime (2x - 1) (2x + 3)`,
     `gcd((2x - 1)(2x + 1)(2x + 3), G) = gcd(2x - 1, G) * gcd(2x + 1, G) * gcd(2x + 3, G)`.
   - For any `x, y, M : ℕ` with `1 ≤ x`, `1 ≤ y`, and `x + y = M`:
     `((2x - 1) + (2y + 3) = 2(M + 1) ∧ (2x + 1) + (2y + 1) = 2(M + 1) ∧ (2x + 3) + (2y - 1) = 2(M + 1))`,
     `gcd(2x - 1, M + 1) = gcd(2y + 3, M + 1) = gcd(2x - 1, 2y + 3)`,
     `gcd(2x + 1, M + 1) = gcd(2y + 1, M + 1) = gcd(2x + 1, 2y + 1)`,
     `gcd(2x + 3, M + 1) = gcd(2y - 1, M + 1) = gcd(2x + 3, 2y - 1)`,
     `gcd((2x - 1)(2x + 1)(2x + 3), M + 1) = gcd((2y - 1)(2y + 1)(2y + 3), M + 1) = gcd(2x - 1, 2y + 3) * gcd(2x + 1, 2y + 1) * gcd(2x + 3, 2y - 1)`.
2. **Unconditional Five-Pair Shifted-Divisor Cross-Remainder Equivalence (`b + 1` and `d + 1`)**:
   - Primal (`b + 1`): for any `G : ℕ`,
     `gcd(t_a + 1, gcd(b + 1, G)) = gcd(tbar_a, gcd(b + 1, G)) = gcd(gcd(t_a + 1, tbar_a), G)`,
     `gcd(t_a, gcd(b + 1, G)) = gcd(tbar_a + 1, gcd(b + 1, G)) = gcd(gcd(t_a, tbar_a + 1), G)`,
     `gcd(2t_a + 1, gcd(b + 1, G)) = gcd(2tbar_a + 1, gcd(b + 1, G)) = gcd(gcd(2t_a + 1, 2tbar_a + 1), G)`,
     `gcd(2t_a + 3, gcd(b + 1, G)) = gcd(2tbar_a - 1, gcd(b + 1, G)) = gcd(gcd(2t_a + 3, 2tbar_a - 1), G)`,
     and for `1 ≤ t_a`:
     `gcd(2t_a - 1, gcd(b + 1, G)) = gcd(2tbar_a + 3, gcd(b + 1, G)) = gcd(gcd(2t_a - 1, 2tbar_a + 3), G)`.
   - Floor (`d + 1`): for any `G : ℕ`,
     `gcd(u_c + 1, gcd(d + 1, G)) = gcd(r_c, gcd(d + 1, G)) = gcd(gcd(u_c + 1, r_c), G)`,
     `gcd(u_c, gcd(d + 1, G)) = gcd(r_c + 1, gcd(d + 1, G)) = gcd(gcd(u_c, r_c + 1), G)`,
     `gcd(2u_c + 1, gcd(d + 1, G)) = gcd(2r_c + 1, gcd(d + 1, G)) = gcd(gcd(2u_c + 1, 2r_c + 1), G)`,
     `gcd(2u_c + 3, gcd(d + 1, G)) = gcd(2r_c - 1, gcd(d + 1, G)) = gcd(gcd(2u_c + 3, 2r_c - 1), G)`,
     and for `1 ≤ u_c`:
     `gcd(2u_c - 1, gcd(d + 1, G)) = gcd(2r_c + 3, gcd(d + 1, G)) = gcd(gcd(2u_c - 1, 2r_c + 3), G)`.
3. **6-Coprime (`Coprime p 6 → Coprime q 6`) Pure Cross-Remainder Five-Factor Atomic Factorization of `gcd(W, gcd(b + 1, G_all))` and `gcd(W, gcd(d + 1, G_all))`**:
   When `Coprime p 6` and `Coprime q 6`:
   - For `1 ≤ t_a` and `W ∈ {W_U, W_Ubar, gcd(W_U, W_Ubar)}`:
     `gcd(W, gcd(b + 1, G_all)) = gcd(gcd(t_a + 1, tbar_a), G_tot) * gcd(gcd(t_a, tbar_a + 1), G_tot') * gcd(gcd(2t_a + 1, 2tbar_a + 1), G₀₀ * G₂₂ * G₂₂') * gcd(gcd(2t_a + 3, 2tbar_a - 1), G₂₂) * gcd(gcd(2t_a - 1, 2tbar_a + 3), G₂₂')`.
   - For `1 ≤ k_c`, `1 ≤ u_c`, and `W ∈ {W_W, W_Wbar, gcd(W_W, W_Wbar)}`:
     `gcd(W, gcd(d + 1, G_all)) = gcd(gcd(u_c + 1, r_c), G_tot) * gcd(gcd(u_c, r_c + 1), G_tot') * gcd(gcd(2u_c + 1, 2r_c + 1), G₀₀ * G₂₂ * G₂₂') * gcd(gcd(2u_c + 3, 2r_c - 1), G₂₂) * gcd(gcd(2u_c - 1, 2r_c + 3), G₂₂')`. -/
theorem three_layer_consecutive_odd_triple_reflection_and_cross_remainder_atomic_factorization_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α)
    (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    let G₀₀ := Nat.gcd p q
    let G₀₁ := Nat.gcd p (q + 1)
    let G₁₀ := Nat.gcd (p - 1) q
    let G₂₂ := Nat.gcd (2 * p - 1) (2 * q + 1)
    let G_tot := G₀₀ * G₀₁ * G₁₀ * G₂₂
    let G₀₁' := Nat.gcd p (q - 1)
    let G₁₀' := Nat.gcd (p + 1) q
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let G_tot' := G₀₀ * G₀₁' * G₁₀' * G₂₂'
    let G_all := G₀₀ * G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂'
    let Q_U := (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)
    let S_U := (p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)
    let Q_Ubar := (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)
    let S_Ubar := ((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
      ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))
    let Q_W := (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)
    let S_W := ((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
      ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q))
    let Q_Wbar := (d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)
    let S_Wbar := (q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)
    let W_U := Nat.gcd Q_U S_U
    let W_Ubar := Nat.gcd Q_Ubar S_Ubar
    let W_W := Nat.gcd Q_W S_W
    let W_Wbar := Nat.gcd Q_Wbar S_Wbar
    q = c * d →
    -- 1. Universal consecutive odd triple multiplicativity and shifted reflection under x + y = M
    (((∀ x G : ℕ, 1 ≤ x →
         (Nat.Coprime (2 * x - 1) (2 * x + 1) ∧
          Nat.Coprime (2 * x + 1) (2 * x + 3) ∧
          Nat.Coprime (2 * x - 1) (2 * x + 3)) ∧
         Nat.gcd ((2 * x - 1) * (2 * x + 1) * (2 * x + 3)) G =
           Nat.gcd (2 * x - 1) G * Nat.gcd (2 * x + 1) G * Nat.gcd (2 * x + 3) G) ∧
      (∀ x y M : ℕ, 1 ≤ x → 1 ≤ y → x + y = M →
         ((2 * x - 1) + (2 * y + 3) = 2 * (M + 1) ∧
          (2 * x + 1) + (2 * y + 1) = 2 * (M + 1) ∧
          (2 * x + 3) + (2 * y - 1) = 2 * (M + 1)) ∧
         (Nat.gcd (2 * x - 1) (M + 1) = Nat.gcd (2 * y + 3) (M + 1) ∧
          Nat.gcd (2 * x - 1) (M + 1) = Nat.gcd (2 * x - 1) (2 * y + 3)) ∧
         (Nat.gcd (2 * x + 1) (M + 1) = Nat.gcd (2 * y + 1) (M + 1) ∧
          Nat.gcd (2 * x + 1) (M + 1) = Nat.gcd (2 * x + 1) (2 * y + 1)) ∧
         (Nat.gcd (2 * x + 3) (M + 1) = Nat.gcd (2 * y - 1) (M + 1) ∧
          Nat.gcd (2 * x + 3) (M + 1) = Nat.gcd (2 * x + 3) (2 * y - 1)) ∧
         (Nat.gcd ((2 * x - 1) * (2 * x + 1) * (2 * x + 3)) (M + 1) =
            Nat.gcd (2 * x - 1) (2 * y + 3) * Nat.gcd (2 * x + 1) (2 * y + 1) *
            Nat.gcd (2 * x + 3) (2 * y - 1) ∧
          Nat.gcd ((2 * y - 1) * (2 * y + 1) * (2 * y + 3)) (M + 1) =
            Nat.gcd (2 * x - 1) (2 * y + 3) * Nat.gcd (2 * x + 1) (2 * y + 1) *
            Nat.gcd (2 * x + 3) (2 * y - 1) ∧
          Nat.gcd ((2 * x - 1) * (2 * x + 1) * (2 * x + 3)) (M + 1) =
            Nat.gcd ((2 * y - 1) * (2 * y + 1) * (2 * y + 3)) (M + 1)))) ∧
     -- 2. Unconditional five-pair shifted-divisor cross-remainder equivalence
     ((∀ G : ℕ,
         (Nat.gcd (t_a + 1) (Nat.gcd (b + 1) G) = Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G ∧
          Nat.gcd tbar_a (Nat.gcd (b + 1) G) = Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G) ∧
         (Nat.gcd t_a (Nat.gcd (b + 1) G) = Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G ∧
          Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G) = Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G) ∧
         (Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 1) G) = Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) G ∧
          Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) G) = Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) G) ∧
         (Nat.gcd (2 * t_a + 3) (Nat.gcd (b + 1) G) = Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G ∧
          Nat.gcd (2 * tbar_a - 1) (Nat.gcd (b + 1) G) = Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G) ∧
         (1 ≤ t_a →
          Nat.gcd (2 * t_a - 1) (Nat.gcd (b + 1) G) = Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G ∧
          Nat.gcd (2 * tbar_a + 3) (Nat.gcd (b + 1) G) = Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G)) ∧
      (∀ G : ℕ,
         (Nat.gcd (u_c + 1) (Nat.gcd (d + 1) G) = Nat.gcd (Nat.gcd (u_c + 1) r_c) G ∧
          Nat.gcd r_c (Nat.gcd (d + 1) G) = Nat.gcd (Nat.gcd (u_c + 1) r_c) G) ∧
         (Nat.gcd u_c (Nat.gcd (d + 1) G) = Nat.gcd (Nat.gcd u_c (r_c + 1)) G ∧
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G) = Nat.gcd (Nat.gcd u_c (r_c + 1)) G) ∧
         (Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 1) G) = Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) G ∧
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) G) = Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) G) ∧
         (Nat.gcd (2 * u_c + 3) (Nat.gcd (d + 1) G) = Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G ∧
          Nat.gcd (2 * r_c - 1) (Nat.gcd (d + 1) G) = Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G) ∧
         (1 ≤ u_c →
          Nat.gcd (2 * u_c - 1) (Nat.gcd (d + 1) G) = Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G ∧
          Nat.gcd (2 * r_c + 3) (Nat.gcd (d + 1) G) = Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G)))) ∧
    -- 3. 6-coprime pure cross-remainder 5-factor atomic factorization across G_all
    (Nat.Coprime p 6 → Nat.Coprime q 6 →
      (1 ≤ t_a →
       Nat.gcd W_U (Nat.gcd (b + 1) G_all) =
         Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G_tot *
         Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G_tot' *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂' ∧
       Nat.gcd W_Ubar (Nat.gcd (b + 1) G_all) =
         Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G_tot *
         Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G_tot' *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂' ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_all) =
         Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G_tot *
         Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G_tot' *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂') ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd W_W (Nat.gcd (d + 1) G_all) =
         Nat.gcd (Nat.gcd (u_c + 1) r_c) G_tot *
         Nat.gcd (Nat.gcd u_c (r_c + 1)) G_tot' *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂' ∧
       Nat.gcd W_Wbar (Nat.gcd (d + 1) G_all) =
         Nat.gcd (Nat.gcd (u_c + 1) r_c) G_tot *
         Nat.gcd (Nat.gcd u_c (r_c + 1)) G_tot' *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂' ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_all) =
         Nat.gcd (Nat.gcd (u_c + 1) r_c) G_tot *
         Nat.gcd (Nat.gcd u_c (r_c + 1)) G_tot' *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂')) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot G₀₁' G₁₀' G₂₂' G_tot' G_all
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_add : t_a + tbar_a = b := h_diag.1.1.1
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  have hrc_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_uc_add : u_c + r_c = d := (Nat.add_comm u_c r_c).trans h_rc_uc
  have h_362 := three_layer_atomic_shifted_divisor_factorization_and_joint_window_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_362_part2 := h_362.2
  clear h_362
  have h_gcd_mul_right : ∀ x n m : ℕ, Nat.Coprime n m →
      Nat.gcd x (n * m) = Nat.gcd x n * Nat.gcd x m := by
    intro x n m hcop
    apply Nat.dvd_antisymm
    · refine dvd_trans (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right x (n * m))) ?_
      exact Nat.mul_dvd_mul
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
    · refine Nat.dvd_gcd ?_ (Nat.mul_dvd_mul (Nat.gcd_dvd_right x n) (Nat.gcd_dvd_right x m))
      exact (hcop.gcd_both x x).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left x n) (Nat.gcd_dvd_left x m)
  have h_gcd_mul_left : ∀ n m y : ℕ, Nat.Coprime n m →
      Nat.gcd (n * m) y = Nat.gcd n y * Nat.gcd m y := by
    intro n m y hcop
    rw [Nat.gcd_comm (n * m) y, h_gcd_mul_right y n m hcop, Nat.gcd_comm y n, Nat.gcd_comm y m]
  have h_gcd_drop_two : ∀ A B : ℕ, Nat.Coprime A 2 → Nat.gcd A (2 * B) = Nat.gcd A B := by
    intro A B hcop
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left A (2 * B)) ?_
      have hc : Nat.Coprime (Nat.gcd A (2 * B)) 2 :=
        hcop.coprime_dvd_left (Nat.gcd_dvd_left A (2 * B))
      exact hc.dvd_of_dvd_mul_left (Nat.gcd_dvd_right A (2 * B))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left A B) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right A B) 2)
  have h_odd_2k1 : ∀ k : ℕ, Nat.Coprime (2 * k + 1) 2 := by
    intro k
    have h1 : Nat.Coprime 1 2 := Nat.coprime_one_left 2
    rwa [show 2 * k + 1 = 1 + k * 2 by ring, Nat.coprime_add_mul_right_left]
  have h_odd_2k3 : ∀ k : ℕ, Nat.Coprime (2 * k + 3) 2 := by
    intro k
    rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring]
    exact h_odd_2k1 (k + 1)
  have h_odd_2k_sub1 : ∀ k : ℕ, 1 ≤ k → Nat.Coprime (2 * k - 1) 2 := by
    intro k hk
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega]
    exact h_odd_2k1 (k - 1)
  -- 1. Universal consecutive odd triple multiplicativity and shifted reflection under x + y = M
  have h_part1_mul : ∀ x G : ℕ, 1 ≤ x →
      (Nat.Coprime (2 * x - 1) (2 * x + 1) ∧
       Nat.Coprime (2 * x + 1) (2 * x + 3) ∧
       Nat.Coprime (2 * x - 1) (2 * x + 3)) ∧
      Nat.gcd ((2 * x - 1) * (2 * x + 1) * (2 * x + 3)) G =
        Nat.gcd (2 * x - 1) G * Nat.gcd (2 * x + 1) G * Nat.gcd (2 * x + 3) G := by
    intro x G hx
    have hc12 : Nat.Coprime (2 * x - 1) (2 * x + 1) := by
      rw [show 2 * x + 1 = (2 * x - 1) + 2 by omega, Nat.coprime_self_add_right]
      exact h_odd_2k_sub1 x hx
    have hc23 : Nat.Coprime (2 * x + 1) (2 * x + 3) := by
      rw [show 2 * x + 3 = (2 * x + 1) + 2 by ring, Nat.coprime_self_add_right]
      exact h_odd_2k1 x
    have hc13 : Nat.Coprime (2 * x - 1) (2 * x + 3) := by
      rw [show 2 * x + 3 = (2 * x - 1) + 2 * 2 by omega, Nat.coprime_self_add_right]
      exact (h_odd_2k_sub1 x hx).mul_right (h_odd_2k_sub1 x hx)
    have h_mul : Nat.gcd ((2 * x - 1) * (2 * x + 1) * (2 * x + 3)) G =
        Nat.gcd (2 * x - 1) G * Nat.gcd (2 * x + 1) G * Nat.gcd (2 * x + 3) G := by
      rw [h_gcd_mul_left ((2 * x - 1) * (2 * x + 1)) (2 * x + 3) G (hc13.mul_left hc23),
          h_gcd_mul_left (2 * x - 1) (2 * x + 1) G hc12]
    exact ⟨⟨hc12, hc23, hc13⟩, h_mul⟩
  have h_part1_ref : ∀ x y M : ℕ, 1 ≤ x → 1 ≤ y → x + y = M →
      ((2 * x - 1) + (2 * y + 3) = 2 * (M + 1) ∧
       (2 * x + 1) + (2 * y + 1) = 2 * (M + 1) ∧
       (2 * x + 3) + (2 * y - 1) = 2 * (M + 1)) ∧
      (Nat.gcd (2 * x - 1) (M + 1) = Nat.gcd (2 * y + 3) (M + 1) ∧
       Nat.gcd (2 * x - 1) (M + 1) = Nat.gcd (2 * x - 1) (2 * y + 3)) ∧
      (Nat.gcd (2 * x + 1) (M + 1) = Nat.gcd (2 * y + 1) (M + 1) ∧
       Nat.gcd (2 * x + 1) (M + 1) = Nat.gcd (2 * x + 1) (2 * y + 1)) ∧
      (Nat.gcd (2 * x + 3) (M + 1) = Nat.gcd (2 * y - 1) (M + 1) ∧
       Nat.gcd (2 * x + 3) (M + 1) = Nat.gcd (2 * x + 3) (2 * y - 1)) ∧
      (Nat.gcd ((2 * x - 1) * (2 * x + 1) * (2 * x + 3)) (M + 1) =
         Nat.gcd (2 * x - 1) (2 * y + 3) * Nat.gcd (2 * x + 1) (2 * y + 1) *
         Nat.gcd (2 * x + 3) (2 * y - 1) ∧
       Nat.gcd ((2 * y - 1) * (2 * y + 1) * (2 * y + 3)) (M + 1) =
         Nat.gcd (2 * x - 1) (2 * y + 3) * Nat.gcd (2 * x + 1) (2 * y + 1) *
         Nat.gcd (2 * x + 3) (2 * y - 1) ∧
       Nat.gcd ((2 * x - 1) * (2 * x + 1) * (2 * x + 3)) (M + 1) =
         Nat.gcd ((2 * y - 1) * (2 * y + 1) * (2 * y + 3)) (M + 1)) := by
    intro x y M hx hy hxy
    have hs1 : (2 * x - 1) + (2 * y + 3) = 2 * (M + 1) := by omega
    have hs2 : (2 * x + 1) + (2 * y + 1) = 2 * (M + 1) := by omega
    have hs3 : (2 * x + 3) + (2 * y - 1) = 2 * (M + 1) := by omega
    have hg1_l : Nat.gcd (2 * x - 1) (M + 1) = Nat.gcd (2 * x - 1) (2 * y + 3) := by
      have h : Nat.gcd (2 * x - 1) (2 * y + 3) = Nat.gcd (2 * x - 1) (2 * (M + 1)) := by
        rw [← hs1, Nat.add_comm (2 * x - 1) (2 * y + 3), Nat.gcd_add_self_right]
      exact (h.trans (h_gcd_drop_two (2 * x - 1) (M + 1) (h_odd_2k_sub1 x hx))).symm
    have hg1_r : Nat.gcd (2 * y + 3) (M + 1) = Nat.gcd (2 * x - 1) (2 * y + 3) := by
      have h : Nat.gcd (2 * x - 1) (2 * y + 3) = Nat.gcd (2 * y + 3) (2 * (M + 1)) := by
        rw [← hs1, Nat.gcd_comm (2 * x - 1) (2 * y + 3), Nat.gcd_add_self_right]
      exact (h.trans (h_gcd_drop_two (2 * y + 3) (M + 1) (h_odd_2k3 y))).symm
    have hg2_l : Nat.gcd (2 * x + 1) (M + 1) = Nat.gcd (2 * x + 1) (2 * y + 1) := by
      have h : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (2 * (M + 1)) := by
        rw [← hs2, Nat.add_comm (2 * x + 1) (2 * y + 1), Nat.gcd_add_self_right]
      exact (h.trans (h_gcd_drop_two (2 * x + 1) (M + 1) (h_odd_2k1 x))).symm
    have hg2_r : Nat.gcd (2 * y + 1) (M + 1) = Nat.gcd (2 * x + 1) (2 * y + 1) := by
      have h : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (2 * (M + 1)) := by
        rw [← hs2, Nat.gcd_comm (2 * x + 1) (2 * y + 1), Nat.gcd_add_self_right]
      exact (h.trans (h_gcd_drop_two (2 * y + 1) (M + 1) (h_odd_2k1 y))).symm
    have hg3_l : Nat.gcd (2 * x + 3) (M + 1) = Nat.gcd (2 * x + 3) (2 * y - 1) := by
      have h : Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * x + 3) (2 * (M + 1)) := by
        rw [← hs3, Nat.add_comm (2 * x + 3) (2 * y - 1), Nat.gcd_add_self_right]
      exact (h.trans (h_gcd_drop_two (2 * x + 3) (M + 1) (h_odd_2k3 x))).symm
    have hg3_r : Nat.gcd (2 * y - 1) (M + 1) = Nat.gcd (2 * x + 3) (2 * y - 1) := by
      have h : Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * y - 1) (2 * (M + 1)) := by
        rw [← hs3, Nat.gcd_comm (2 * x + 3) (2 * y - 1), Nat.gcd_add_self_right]
      exact (h.trans (h_gcd_drop_two (2 * y - 1) (M + 1) (h_odd_2k_sub1 y hy))).symm
    have hO_x : Nat.gcd ((2 * x - 1) * (2 * x + 1) * (2 * x + 3)) (M + 1) =
        Nat.gcd (2 * x - 1) (2 * y + 3) * Nat.gcd (2 * x + 1) (2 * y + 1) *
        Nat.gcd (2 * x + 3) (2 * y - 1) := by
      rw [(h_part1_mul x (M + 1) hx).2, hg1_l, hg2_l, hg3_l]
    have hO_y : Nat.gcd ((2 * y - 1) * (2 * y + 1) * (2 * y + 3)) (M + 1) =
        Nat.gcd (2 * x - 1) (2 * y + 3) * Nat.gcd (2 * x + 1) (2 * y + 1) *
        Nat.gcd (2 * x + 3) (2 * y - 1) := by
      rw [(h_part1_mul y (M + 1) hy).2, hg3_r, hg2_r, hg1_r]
      ring
    exact ⟨⟨hs1, hs2, hs3⟩, ⟨hg1_l.trans hg1_r.symm, hg1_l⟩, ⟨hg2_l.trans hg2_r.symm, hg2_l⟩,
           ⟨hg3_l.trans hg3_r.symm, hg3_l⟩, ⟨hO_x, hO_y, hO_x.trans hO_y.symm⟩⟩
  -- 2. Unconditional five-pair shifted-divisor cross-remainder equivalence
  have h_five_pairs : ∀ x y M : ℕ, 1 ≤ y → x + y = M →
      ∀ G : ℕ,
        (Nat.gcd (x + 1) (Nat.gcd (M + 1) G) = Nat.gcd (Nat.gcd (x + 1) y) G ∧
         Nat.gcd y (Nat.gcd (M + 1) G) = Nat.gcd (Nat.gcd (x + 1) y) G) ∧
        (Nat.gcd x (Nat.gcd (M + 1) G) = Nat.gcd (Nat.gcd x (y + 1)) G ∧
         Nat.gcd (y + 1) (Nat.gcd (M + 1) G) = Nat.gcd (Nat.gcd x (y + 1)) G) ∧
        (Nat.gcd (2 * x + 1) (Nat.gcd (M + 1) G) = Nat.gcd (Nat.gcd (2 * x + 1) (2 * y + 1)) G ∧
         Nat.gcd (2 * y + 1) (Nat.gcd (M + 1) G) = Nat.gcd (Nat.gcd (2 * x + 1) (2 * y + 1)) G) ∧
        (Nat.gcd (2 * x + 3) (Nat.gcd (M + 1) G) = Nat.gcd (Nat.gcd (2 * x + 3) (2 * y - 1)) G ∧
         Nat.gcd (2 * y - 1) (Nat.gcd (M + 1) G) = Nat.gcd (Nat.gcd (2 * x + 3) (2 * y - 1)) G) ∧
        (1 ≤ x →
         Nat.gcd (2 * x - 1) (Nat.gcd (M + 1) G) = Nat.gcd (Nat.gcd (2 * x - 1) (2 * y + 3)) G ∧
         Nat.gcd (2 * y + 3) (Nat.gcd (M + 1) G) = Nat.gcd (Nat.gcd (2 * x - 1) (2 * y + 3)) G) := by
    intro x y M hy hxy G
    have hs1 : (x + 1) + y = M + 1 := by omega
    have hs2 : x + (y + 1) = M + 1 := by omega
    have hs3 : (2 * x + 1) + (2 * y + 1) = 2 * (M + 1) := by omega
    have hs4 : (2 * x + 3) + (2 * y - 1) = 2 * (M + 1) := by omega
    have hp1_l : Nat.gcd (x + 1) (M + 1) = Nat.gcd (x + 1) y := by
      rw [← hs1, Nat.add_comm (x + 1) y, Nat.gcd_add_self_right]
    have hp1_r : Nat.gcd y (M + 1) = Nat.gcd (x + 1) y := by
      rw [← hs1, Nat.gcd_add_self_right, Nat.gcd_comm]
    have hp2_l : Nat.gcd x (M + 1) = Nat.gcd x (y + 1) := by
      rw [← hs2, Nat.add_comm x (y + 1), Nat.gcd_add_self_right]
    have hp2_r : Nat.gcd (y + 1) (M + 1) = Nat.gcd x (y + 1) := by
      rw [← hs2, Nat.gcd_add_self_right, Nat.gcd_comm]
    have hp3_l : Nat.gcd (2 * x + 1) (M + 1) = Nat.gcd (2 * x + 1) (2 * y + 1) := by
      have h : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (2 * (M + 1)) := by
        rw [← hs3, Nat.add_comm (2 * x + 1) (2 * y + 1), Nat.gcd_add_self_right]
      exact (h.trans (h_gcd_drop_two (2 * x + 1) (M + 1) (h_odd_2k1 x))).symm
    have hp3_r : Nat.gcd (2 * y + 1) (M + 1) = Nat.gcd (2 * x + 1) (2 * y + 1) := by
      have h : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (2 * (M + 1)) := by
        rw [← hs3, Nat.gcd_comm (2 * x + 1) (2 * y + 1), Nat.gcd_add_self_right]
      exact (h.trans (h_gcd_drop_two (2 * y + 1) (M + 1) (h_odd_2k1 y))).symm
    have hp4_l : Nat.gcd (2 * x + 3) (M + 1) = Nat.gcd (2 * x + 3) (2 * y - 1) := by
      have h : Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * x + 3) (2 * (M + 1)) := by
        rw [← hs4, Nat.add_comm (2 * x + 3) (2 * y - 1), Nat.gcd_add_self_right]
      exact (h.trans (h_gcd_drop_two (2 * x + 3) (M + 1) (h_odd_2k3 x))).symm
    have hp4_r : Nat.gcd (2 * y - 1) (M + 1) = Nat.gcd (2 * x + 3) (2 * y - 1) := by
      have h : Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * y - 1) (2 * (M + 1)) := by
        rw [← hs4, Nat.gcd_comm (2 * x + 3) (2 * y - 1), Nat.gcd_add_self_right]
      exact (h.trans (h_gcd_drop_two (2 * y - 1) (M + 1) (h_odd_2k_sub1 y hy))).symm
    refine ⟨⟨by rw [← Nat.gcd_assoc, hp1_l], by rw [← Nat.gcd_assoc, hp1_r]⟩,
            ⟨by rw [← Nat.gcd_assoc, hp2_l], by rw [← Nat.gcd_assoc, hp2_r]⟩,
            ⟨by rw [← Nat.gcd_assoc, hp3_l], by rw [← Nat.gcd_assoc, hp3_r]⟩,
            ⟨by rw [← Nat.gcd_assoc, hp4_l], by rw [← Nat.gcd_assoc, hp4_r]⟩,
            fun hx => ?_⟩
    have h_ref := h_part1_ref x y M hx hy hxy
    exact ⟨by rw [← Nat.gcd_assoc, h_ref.2.1.2],
           by rw [← Nat.gcd_assoc, ← h_ref.2.1.1, h_ref.2.1.2]⟩
  have h_part2_pr := h_five_pairs t_a tbar_a b htbar_pos h_ta_add
  have h_part2_fl := h_five_pairs u_c r_c d hrc_pos h_uc_add
  -- 3. 6-coprime pure cross-remainder 5-factor atomic factorization across G_all
  have h_part3 : Nat.Coprime p 6 → Nat.Coprime q 6 →
      (1 ≤ t_a →
       Nat.gcd W_U (Nat.gcd (b + 1) G_all) =
         Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G_tot *
         Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G_tot' *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂' ∧
       Nat.gcd W_Ubar (Nat.gcd (b + 1) G_all) =
         Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G_tot *
         Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G_tot' *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂' ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_all) =
         Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G_tot *
         Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G_tot' *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂') ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd W_W (Nat.gcd (d + 1) G_all) =
         Nat.gcd (Nat.gcd (u_c + 1) r_c) G_tot *
         Nat.gcd (Nat.gcd u_c (r_c + 1)) G_tot' *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂' ∧
       Nat.gcd W_Wbar (Nat.gcd (d + 1) G_all) =
         Nat.gcd (Nat.gcd (u_c + 1) r_c) G_tot *
         Nat.gcd (Nat.gcd u_c (r_c + 1)) G_tot' *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂' ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_all) =
         Nat.gcd (Nat.gcd (u_c + 1) r_c) G_tot *
         Nat.gcd (Nat.gcd u_c (r_c + 1)) G_tot' *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂') := by
    intro hp6 hq6
    have h_362_6 := (h_362_part2 hp6 hq6).2
    have h_pr : 1 ≤ t_a →
        Nat.gcd W_U (Nat.gcd (b + 1) G_all) =
          Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G_tot *
          Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G_tot' *
          Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂' ∧
        Nat.gcd W_Ubar (Nat.gcd (b + 1) G_all) =
          Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G_tot *
          Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G_tot' *
          Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂' ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_all) =
          Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G_tot *
          Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G_tot' *
          Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂' := by
      intro hta
      have h_eq :
          Nat.gcd tbar_a (Nat.gcd (b + 1) G_tot) * Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G_tot') *
          Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) *
          Nat.gcd (2 * tbar_a - 1) (Nat.gcd (b + 1) G₂₂) * Nat.gcd (2 * tbar_a + 3) (Nat.gcd (b + 1) G₂₂') =
          Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G_tot *
          Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G_tot' *
          Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂' := by
        rw [(h_part2_pr G_tot).1.2,
            (h_part2_pr G_tot').2.1.2,
            (h_part2_pr (G₀₀ * G₂₂ * G₂₂')).2.2.1.2,
            (h_part2_pr G₂₂).2.2.2.1.2,
            ((h_part2_pr G₂₂').2.2.2.2 hta).2]
      have h_b := h_362_6.1 hta
      exact ⟨h_b.1.trans h_eq, h_b.2.1.trans h_eq, h_b.2.2.trans h_eq⟩
    have h_fl : 1 ≤ k_c → 1 ≤ u_c →
        Nat.gcd W_W (Nat.gcd (d + 1) G_all) =
          Nat.gcd (Nat.gcd (u_c + 1) r_c) G_tot *
          Nat.gcd (Nat.gcd u_c (r_c + 1)) G_tot' *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂' ∧
        Nat.gcd W_Wbar (Nat.gcd (d + 1) G_all) =
          Nat.gcd (Nat.gcd (u_c + 1) r_c) G_tot *
          Nat.gcd (Nat.gcd u_c (r_c + 1)) G_tot' *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂' ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_all) =
          Nat.gcd (Nat.gcd (u_c + 1) r_c) G_tot *
          Nat.gcd (Nat.gcd u_c (r_c + 1)) G_tot' *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂' := by
      intro hkc huc
      have h_eq :
          Nat.gcd r_c (Nat.gcd (d + 1) G_tot) * Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G_tot') *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) *
          Nat.gcd (2 * r_c - 1) (Nat.gcd (d + 1) G₂₂) * Nat.gcd (2 * r_c + 3) (Nat.gcd (d + 1) G₂₂') =
          Nat.gcd (Nat.gcd (u_c + 1) r_c) G_tot *
          Nat.gcd (Nat.gcd u_c (r_c + 1)) G_tot' *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂' := by
        rw [(h_part2_fl G_tot).1.2,
            (h_part2_fl G_tot').2.1.2,
            (h_part2_fl (G₀₀ * G₂₂ * G₂₂')).2.2.1.2,
            (h_part2_fl G₂₂).2.2.2.1.2,
            ((h_part2_fl G₂₂').2.2.2.2 huc).2]
      have h_d := h_362_6.2 hkc huc
      exact ⟨h_d.1.trans h_eq, h_d.2.1.trans h_eq, h_d.2.2.trans h_eq⟩
    exact ⟨h_pr, h_fl⟩
  exact ⟨⟨⟨h_part1_mul, h_part1_ref⟩, ⟨h_part2_pr, h_part2_fl⟩⟩, h_part3⟩

/-- **Five-Shift Cross-Remainder Grid Factorizations and Joint Complementary Window GCD Reductions**:
Under the standard three-layer hypotheses with `p = a * b`, `q = c * d`, and resonant windows
`W_U, W_Ubar, W_W, W_Wbar`:
1. **Universal Form I Nine-Entry Cross-Remainder Grid and Five-Shift (`M, M + 1, M + 2, 2M + 1, 2M + 3`) Factorization (`x + y = M`)**:
   For any `x, y, M : ℕ` with `x + y = M`:
   - `gcd(x(x + 1)(2x + 1), y(y + 1)(2y + 1)) = gcd(x, y) * gcd(x, y + 1) * gcd(x, 2y + 1) * gcd(x + 1, y) * gcd(x + 1, y + 1) * gcd(x + 1, 2y + 1) * gcd(2x + 1, y) * gcd(2x + 1, y + 1) * gcd(2x + 1, 2y + 1)`,
   - Mixed linear-doubled shift laws at `2M + 1` and `2M + 3`:
     `gcd(x, 2y + 1) = gcd(x, 2M + 1) = gcd(2y + 1, 2M + 1)` and `gcd(2x + 1, y) = gcd(y, 2M + 1) = gcd(2x + 1, 2M + 1)`,
     `gcd(x, 2y + 1) * gcd(2x + 1, y) = gcd(x(2x + 1), 2M + 1) = gcd(y(2y + 1), 2M + 1)`,
     `gcd(x + 1, 2y + 1) = gcd(x + 1, 2M + 3) = gcd(2y + 1, 2M + 3)` and `gcd(2x + 1, y + 1) = gcd(y + 1, 2M + 3) = gcd(2x + 1, 2M + 3)`,
     `gcd(x + 1, 2y + 1) * gcd(2x + 1, y + 1) = gcd((x + 1)(2x + 1), 2M + 3) = gcd((y + 1)(2y + 1), 2M + 3)`,
   - Complete five-shift factorization:
     `gcd(x(x + 1)(2x + 1), y(y + 1)(2y + 1)) = gcd(y, M) * gcd(y(y + 1)(2y + 1), M + 1) * gcd(y + 1, M + 2) * gcd(y(2y + 1), 2M + 1) * gcd((y + 1)(2y + 1), 2M + 3) = gcd(x, M) * gcd(x(x + 1)(2x + 1), M + 1) * gcd(x + 1, M + 2) * gcd(x(2x + 1), 2M + 1) * gcd((x + 1)(2x + 1), 2M + 3)`.
2. **Universal Form II Nine-Entry Cross-Remainder Grid and Five-Shift (`N - 1, N, N + 1, 2N - 1, 2N + 1`) Factorization (`X + Y = N`)**:
   For any `X, Y, N : ℕ` with `1 ≤ X`, `1 ≤ Y`, and `X + Y = N`:
   - `gcd(X(2X - 1)(2X + 1), Y(2Y - 1)(2Y + 1)) = gcd(X, Y) * gcd(X, 2Y - 1) * gcd(X, 2Y + 1) * gcd(2X - 1, Y) * gcd(2X - 1, 2Y - 1) * gcd(2X - 1, 2Y + 1) * gcd(2X + 1, Y) * gcd(2X + 1, 2Y - 1) * gcd(2X + 1, 2Y + 1)`,
   - Outer and doubled shift laws at `N - 1`, `N + 1`, `2N - 1`, `2N + 1`:
     `gcd(2X - 1, 2Y - 1) = gcd(2X - 1, N - 1) = gcd(2Y - 1, N - 1)`,
     `gcd(2X + 1, 2Y + 1) = gcd(2X + 1, N + 1) = gcd(2Y + 1, N + 1)`,
     `gcd(X, 2Y - 1) * gcd(2X - 1, Y) = gcd(X(2X - 1), 2N - 1) = gcd(Y(2Y - 1), 2N - 1)`,
     `gcd(X, 2Y + 1) * gcd(2X + 1, Y) = gcd(X(2X + 1), 2N + 1) = gcd(Y(2Y + 1), 2N + 1)`,
   - Complete five-shift factorization:
     `gcd(X(2X - 1)(2X + 1), Y(2Y - 1)(2Y + 1)) = gcd(2Y - 1, N - 1) * gcd(Y(2Y - 1)(2Y + 1), N) * gcd(2Y + 1, N + 1) * gcd(Y(2Y - 1), 2N - 1) * gcd(Y(2Y + 1), 2N + 1) = gcd(2X - 1, N - 1) * gcd(X(2X - 1)(2X + 1), N) * gcd(2X + 1, N + 1) * gcd(X(2X - 1), 2N - 1) * gcd(X(2X + 1), 2N + 1)`.
3. **Unconditional Joint Complementary Window GCD Reductions on `(G₀₀, G₂₂, G₂₂')`**:
   - Primal (`W_U, W_Ubar`):
     `gcd(gcd(W_U, W_Ubar), G₀₀) = gcd(gcd(t_a(t_a + 1)(2t_a + 1), tbar_a(tbar_a + 1)(2tbar_a + 1)), G₀₀)`,
     `gcd(gcd(W_U, W_Ubar), G₂₂) = gcd(gcd((t_a + 1)(2t_a + 1)(2t_a + 3), tbar_a(2tbar_a - 1)(2tbar_a + 1)), G₂₂)`,
     and for `1 ≤ t_a`:
     `gcd(gcd(W_U, W_Ubar), G₂₂') = gcd(gcd(t_a(2t_a - 1)(2t_a + 1), (tbar_a + 1)(2tbar_a + 1)(2tbar_a + 3)), G₂₂')`.
   - Floor (`W_W, W_Wbar`): for `1 ≤ k_c`,
     `gcd(gcd(W_W, W_Wbar), G₀₀) = gcd(gcd(u_c(u_c + 1)(2u_c + 1), r_c(r_c + 1)(2r_c + 1)), G₀₀)`,
     `gcd(gcd(W_W, W_Wbar), G₂₂) = gcd(gcd((u_c + 1)(2u_c + 1)(2u_c + 3), r_c(2r_c - 1)(2r_c + 1)), G₂₂)`,
     and for `1 ≤ k_c` and `1 ≤ u_c`:
     `gcd(gcd(W_W, W_Wbar), G₂₂') = gcd(gcd(u_c(2u_c - 1)(2u_c + 1), (r_c + 1)(2r_c + 1)(2r_c + 3)), G₂₂')`. -/
theorem three_layer_five_shift_cross_remainder_grid_factorizations_and_joint_window_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α)
    (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    let G₀₀ := Nat.gcd p q
    let G₂₂ := Nat.gcd (2 * p - 1) (2 * q + 1)
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let Q_U := (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)
    let S_U := (p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)
    let Q_Ubar := (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)
    let S_Ubar := ((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
      ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))
    let Q_W := (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)
    let S_W := ((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
      ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q))
    let Q_Wbar := (d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)
    let S_Wbar := (q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)
    let W_U := Nat.gcd Q_U S_U
    let W_Ubar := Nat.gcd Q_Ubar S_Ubar
    let W_W := Nat.gcd Q_W S_W
    let W_Wbar := Nat.gcd Q_Wbar S_Wbar
    q = c * d →
    -- 1. Universal Form I 9-entry grid and 5-shift factorization under x + y = M
    (((∀ x y M : ℕ, x + y = M →
         Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1)) =
           Nat.gcd x y * Nat.gcd x (y + 1) * Nat.gcd x (2 * y + 1) *
           Nat.gcd (x + 1) y * Nat.gcd (x + 1) (y + 1) * Nat.gcd (x + 1) (2 * y + 1) *
           Nat.gcd (2 * x + 1) y * Nat.gcd (2 * x + 1) (y + 1) * Nat.gcd (2 * x + 1) (2 * y + 1) ∧
         ((Nat.gcd x (2 * y + 1) = Nat.gcd x (2 * M + 1) ∧
           Nat.gcd x (2 * y + 1) = Nat.gcd (2 * y + 1) (2 * M + 1) ∧
           Nat.gcd (2 * x + 1) y = Nat.gcd y (2 * M + 1) ∧
           Nat.gcd (2 * x + 1) y = Nat.gcd (2 * x + 1) (2 * M + 1) ∧
           Nat.gcd x (2 * y + 1) * Nat.gcd (2 * x + 1) y = Nat.gcd (x * (2 * x + 1)) (2 * M + 1) ∧
           Nat.gcd x (2 * y + 1) * Nat.gcd (2 * x + 1) y = Nat.gcd (y * (2 * y + 1)) (2 * M + 1)) ∧
          (Nat.gcd (x + 1) (2 * y + 1) = Nat.gcd (x + 1) (2 * M + 3) ∧
           Nat.gcd (x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (2 * M + 3) ∧
           Nat.gcd (2 * x + 1) (y + 1) = Nat.gcd (y + 1) (2 * M + 3) ∧
           Nat.gcd (2 * x + 1) (y + 1) = Nat.gcd (2 * x + 1) (2 * M + 3) ∧
           Nat.gcd (x + 1) (2 * y + 1) * Nat.gcd (2 * x + 1) (y + 1) =
             Nat.gcd ((x + 1) * (2 * x + 1)) (2 * M + 3) ∧
           Nat.gcd (x + 1) (2 * y + 1) * Nat.gcd (2 * x + 1) (y + 1) =
             Nat.gcd ((y + 1) * (2 * y + 1)) (2 * M + 3))) ∧
         (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1)) =
            Nat.gcd y M * Nat.gcd (y * (y + 1) * (2 * y + 1)) (M + 1) *
            Nat.gcd (y + 1) (M + 2) * Nat.gcd (y * (2 * y + 1)) (2 * M + 1) *
            Nat.gcd ((y + 1) * (2 * y + 1)) (2 * M + 3) ∧
          Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1)) =
            Nat.gcd x M * Nat.gcd (x * (x + 1) * (2 * x + 1)) (M + 1) *
            Nat.gcd (x + 1) (M + 2) * Nat.gcd (x * (2 * x + 1)) (2 * M + 1) *
            Nat.gcd ((x + 1) * (2 * x + 1)) (2 * M + 3))) ∧
      -- 2. Universal Form II 9-entry grid and 5-shift factorization under X + Y = N
      (∀ X Y N : ℕ, 1 ≤ X → 1 ≤ Y → X + Y = N →
         Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1)) =
           Nat.gcd X Y * Nat.gcd X (2 * Y - 1) * Nat.gcd X (2 * Y + 1) *
           Nat.gcd (2 * X - 1) Y * Nat.gcd (2 * X - 1) (2 * Y - 1) * Nat.gcd (2 * X - 1) (2 * Y + 1) *
           Nat.gcd (2 * X + 1) Y * Nat.gcd (2 * X + 1) (2 * Y - 1) * Nat.gcd (2 * X + 1) (2 * Y + 1) ∧
         ((Nat.gcd (2 * X - 1) (2 * Y - 1) = Nat.gcd (2 * X - 1) (N - 1) ∧
           Nat.gcd (2 * X - 1) (2 * Y - 1) = Nat.gcd (2 * Y - 1) (N - 1)) ∧
          (Nat.gcd (2 * X + 1) (2 * Y + 1) = Nat.gcd (2 * X + 1) (N + 1) ∧
           Nat.gcd (2 * X + 1) (2 * Y + 1) = Nat.gcd (2 * Y + 1) (N + 1)) ∧
          (Nat.gcd X (2 * Y - 1) = Nat.gcd X (2 * N - 1) ∧
           Nat.gcd X (2 * Y - 1) = Nat.gcd (2 * Y - 1) (2 * N - 1) ∧
           Nat.gcd (2 * X - 1) Y = Nat.gcd Y (2 * N - 1) ∧
           Nat.gcd (2 * X - 1) Y = Nat.gcd (2 * X - 1) (2 * N - 1) ∧
           Nat.gcd X (2 * Y - 1) * Nat.gcd (2 * X - 1) Y = Nat.gcd (X * (2 * X - 1)) (2 * N - 1) ∧
           Nat.gcd X (2 * Y - 1) * Nat.gcd (2 * X - 1) Y = Nat.gcd (Y * (2 * Y - 1)) (2 * N - 1)) ∧
          (Nat.gcd X (2 * Y + 1) = Nat.gcd X (2 * N + 1) ∧
           Nat.gcd X (2 * Y + 1) = Nat.gcd (2 * Y + 1) (2 * N + 1) ∧
           Nat.gcd (2 * X + 1) Y = Nat.gcd Y (2 * N + 1) ∧
           Nat.gcd (2 * X + 1) Y = Nat.gcd (2 * X + 1) (2 * N + 1) ∧
           Nat.gcd X (2 * Y + 1) * Nat.gcd (2 * X + 1) Y = Nat.gcd (X * (2 * X + 1)) (2 * N + 1) ∧
           Nat.gcd X (2 * Y + 1) * Nat.gcd (2 * X + 1) Y = Nat.gcd (Y * (2 * Y + 1)) (2 * N + 1))) ∧
         (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1)) =
            Nat.gcd (2 * Y - 1) (N - 1) * Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) N *
            Nat.gcd (2 * Y + 1) (N + 1) * Nat.gcd (Y * (2 * Y - 1)) (2 * N - 1) *
            Nat.gcd (Y * (2 * Y + 1)) (2 * N + 1) ∧
          Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1)) =
            Nat.gcd (2 * X - 1) (N - 1) * Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) N *
            Nat.gcd (2 * X + 1) (N + 1) * Nat.gcd (X * (2 * X - 1)) (2 * N - 1) *
            Nat.gcd (X * (2 * X + 1)) (2 * N + 1)))) ∧
     -- 3. Unconditional joint complementary window GCD reductions on (G₀₀, G₂₂, G₂₂')
     ((Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ =
         Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) G₀₀ ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂ =
         Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))) G₂₂ ∧
       (1 ≤ t_a →
        Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂' =
          Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))) G₂₂')) ∧
      ((1 ≤ k_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ =
          Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂ =
          Nat.gcd (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (r_c * (2 * r_c - 1) * (2 * r_c + 1))) G₂₂) ∧
       (1 ≤ k_c → 1 ≤ u_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂' =
          Nat.gcd (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) G₂₂')))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₂₂ G₂₂'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_344 := three_layer_resonant_window_four_layer_global_tot_decomposition_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_344_00 := h_344.1.1.1
  have h_344_22 := h_344.1.1.2
  clear h_344
  have h_345 := three_layer_complementary_global_cross_domain_decomposition_and_divisor_tot_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_345_22' := h_345.1.1
  clear h_345
  have h_gcd_mul_right : ∀ x n m : ℕ, Nat.Coprime n m →
      Nat.gcd x (n * m) = Nat.gcd x n * Nat.gcd x m := by
    intro x n m hcop
    apply Nat.dvd_antisymm
    · refine dvd_trans (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right x (n * m))) ?_
      exact Nat.mul_dvd_mul
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
    · refine Nat.dvd_gcd ?_ (Nat.mul_dvd_mul (Nat.gcd_dvd_right x n) (Nat.gcd_dvd_right x m))
      exact (hcop.gcd_both x x).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left x n) (Nat.gcd_dvd_left x m)
  have h_gcd_mul_left : ∀ n m y : ℕ, Nat.Coprime n m →
      Nat.gcd (n * m) y = Nat.gcd n y * Nat.gcd m y := by
    intro n m y hcop
    rw [Nat.gcd_comm (n * m) y, h_gcd_mul_right y n m hcop, Nat.gcd_comm y n, Nat.gcd_comm y m]
  have h_gcd_3 : ∀ A B M : ℕ, Nat.gcd (Nat.gcd A B) M = Nat.gcd (Nat.gcd A M) (Nat.gcd B M) := by
    intro A B M
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ M) (Nat.gcd_dvd_left A B)) (Nat.gcd_dvd_right _ M))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ M) (Nat.gcd_dvd_right A B)) (Nat.gcd_dvd_right _ M))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left A M))
                     (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left B M)))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right A M))
  have h_gcd_drop_two : ∀ A B : ℕ, Nat.Coprime A 2 → Nat.gcd A (2 * B) = Nat.gcd A B := by
    intro A B hcop
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left A (2 * B)) ?_
      have hc : Nat.Coprime (Nat.gcd A (2 * B)) 2 :=
        hcop.coprime_dvd_left (Nat.gcd_dvd_left A (2 * B))
      exact hc.dvd_of_dvd_mul_left (Nat.gcd_dvd_right A (2 * B))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left A B) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right A B) 2)
  have h_gcd_drop_two_left : ∀ B A : ℕ, Nat.Coprime A 2 → Nat.gcd (2 * B) A = Nat.gcd B A := by
    intro B A hcop
    rw [Nat.gcd_comm (2 * B) A, h_gcd_drop_two A B hcop, Nat.gcd_comm A B]
  have h_odd_2k1 : ∀ k : ℕ, Nat.Coprime (2 * k + 1) 2 := by
    intro k
    have h1 : Nat.Coprime 1 2 := Nat.coprime_one_left 2
    rwa [show 2 * k + 1 = 1 + k * 2 by ring, Nat.coprime_add_mul_right_left]
  have h_odd_2k3 : ∀ k : ℕ, Nat.Coprime (2 * k + 3) 2 := by
    intro k
    rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring]
    exact h_odd_2k1 (k + 1)
  have h_odd_2k_sub1 : ∀ k : ℕ, 1 ≤ k → Nat.Coprime (2 * k - 1) 2 := by
    intro k hk
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega]
    exact h_odd_2k1 (k - 1)
  have h_formI_mul : ∀ k G : ℕ,
      (Nat.Coprime k (k + 1) ∧ Nat.Coprime k (2 * k + 1) ∧ Nat.Coprime (k + 1) (2 * k + 1)) ∧
      Nat.gcd (k * (k + 1) * (2 * k + 1)) G =
        Nat.gcd k G * Nat.gcd (k + 1) G * Nat.gcd (2 * k + 1) G := by
    intro k G
    have hc12 : Nat.Coprime k (k + 1) :=
      (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right k)
    have hc13 : Nat.Coprime k (2 * k + 1) := by
      rw [show 2 * k + 1 = 1 + 2 * k by ring, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right k
    have hc23 : Nat.Coprime (k + 1) (2 * k + 1) := by
      have hc : Nat.Coprime (2 * k + 1) (k + 1) := by
        rw [show 2 * k + 1 = k + (k + 1) by ring, Nat.coprime_add_self_left]
        exact hc12
      exact hc.symm
    have h_mul : Nat.gcd (k * (k + 1) * (2 * k + 1)) G =
        Nat.gcd k G * Nat.gcd (k + 1) G * Nat.gcd (2 * k + 1) G := by
      rw [h_gcd_mul_left (k * (k + 1)) (2 * k + 1) G (hc13.mul_left hc23),
          h_gcd_mul_left k (k + 1) G hc12]
    exact ⟨⟨hc12, hc13, hc23⟩, h_mul⟩
  have h_formII_mul : ∀ X G : ℕ, 1 ≤ X →
      (Nat.Coprime X (2 * X - 1) ∧ Nat.Coprime X (2 * X + 1) ∧ Nat.Coprime (2 * X - 1) (2 * X + 1)) ∧
      Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) G =
        Nat.gcd X G * Nat.gcd (2 * X - 1) G * Nat.gcd (2 * X + 1) G := by
    intro X G hX
    have hc12 : Nat.Coprime X (2 * X - 1) := by
      have hc : Nat.Coprime (2 * X - 1) X := by
        rw [show 2 * X - 1 = (X - 1) + X by omega, Nat.coprime_add_self_left]
        rw [show X = (X - 1) + 1 by omega]
        exact ((Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (X - 1)))
      exact hc.symm
    have hc13 : Nat.Coprime X (2 * X + 1) := by
      rw [show 2 * X + 1 = 1 + 2 * X by ring, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right X
    have hc23 : Nat.Coprime (2 * X - 1) (2 * X + 1) := by
      rw [show 2 * X + 1 = (2 * X - 1) + 2 by omega, Nat.coprime_self_add_right]
      exact h_odd_2k_sub1 X hX
    have h_mul : Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) G =
        Nat.gcd X G * Nat.gcd (2 * X - 1) G * Nat.gcd (2 * X + 1) G := by
      rw [h_gcd_mul_left (X * (2 * X - 1)) (2 * X + 1) G (hc13.mul_left hc23),
          h_gcd_mul_left X (2 * X - 1) G hc12]
    exact ⟨⟨hc12, hc13, hc23⟩, h_mul⟩
  have h_lin_odd_shift : ∀ U V W : ℕ, 2 * U + V = W → Nat.Coprime V 2 → Nat.Coprime W 2 →
      Nat.gcd U V = Nat.gcd U W ∧ Nat.gcd U V = Nat.gcd V W ∧
      Nat.gcd V U = Nat.gcd U W ∧ Nat.gcd V U = Nat.gcd V W := by
    intro U V W hUVW hV2 hW2
    have hg_V : Nat.gcd U V = Nat.gcd V W := by
      rw [← h_gcd_drop_two_left U V hV2, ← hUVW, Nat.gcd_comm (2 * U) V, Nat.gcd_add_self_right]
    have hg_U : Nat.gcd U V = Nat.gcd U W := by
      have h1 : Nat.gcd (2 * U) V = Nat.gcd (2 * U) W := by
        rw [← hUVW, Nat.add_comm (2 * U) V, Nat.gcd_add_self_right]
      rw [← h_gcd_drop_two_left U V hV2, h1, h_gcd_drop_two_left U W hW2]
    exact ⟨hg_U, hg_V, (Nat.gcd_comm V U).trans hg_U, (Nat.gcd_comm V U).trans hg_V⟩
  -- 1. Universal Form I 9-entry grid and 5-shift factorization under x + y = M
  have h_part1 : ∀ x y M : ℕ, x + y = M →
      Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1)) =
        Nat.gcd x y * Nat.gcd x (y + 1) * Nat.gcd x (2 * y + 1) *
        Nat.gcd (x + 1) y * Nat.gcd (x + 1) (y + 1) * Nat.gcd (x + 1) (2 * y + 1) *
        Nat.gcd (2 * x + 1) y * Nat.gcd (2 * x + 1) (y + 1) * Nat.gcd (2 * x + 1) (2 * y + 1) ∧
      ((Nat.gcd x (2 * y + 1) = Nat.gcd x (2 * M + 1) ∧
        Nat.gcd x (2 * y + 1) = Nat.gcd (2 * y + 1) (2 * M + 1) ∧
        Nat.gcd (2 * x + 1) y = Nat.gcd y (2 * M + 1) ∧
        Nat.gcd (2 * x + 1) y = Nat.gcd (2 * x + 1) (2 * M + 1) ∧
        Nat.gcd x (2 * y + 1) * Nat.gcd (2 * x + 1) y = Nat.gcd (x * (2 * x + 1)) (2 * M + 1) ∧
        Nat.gcd x (2 * y + 1) * Nat.gcd (2 * x + 1) y = Nat.gcd (y * (2 * y + 1)) (2 * M + 1)) ∧
       (Nat.gcd (x + 1) (2 * y + 1) = Nat.gcd (x + 1) (2 * M + 3) ∧
        Nat.gcd (x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (2 * M + 3) ∧
        Nat.gcd (2 * x + 1) (y + 1) = Nat.gcd (y + 1) (2 * M + 3) ∧
        Nat.gcd (2 * x + 1) (y + 1) = Nat.gcd (2 * x + 1) (2 * M + 3) ∧
        Nat.gcd (x + 1) (2 * y + 1) * Nat.gcd (2 * x + 1) (y + 1) =
          Nat.gcd ((x + 1) * (2 * x + 1)) (2 * M + 3) ∧
        Nat.gcd (x + 1) (2 * y + 1) * Nat.gcd (2 * x + 1) (y + 1) =
          Nat.gcd ((y + 1) * (2 * y + 1)) (2 * M + 3))) ∧
      (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1)) =
         Nat.gcd y M * Nat.gcd (y * (y + 1) * (2 * y + 1)) (M + 1) *
         Nat.gcd (y + 1) (M + 2) * Nat.gcd (y * (2 * y + 1)) (2 * M + 1) *
         Nat.gcd ((y + 1) * (2 * y + 1)) (2 * M + 3) ∧
       Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1)) =
         Nat.gcd x M * Nat.gcd (x * (x + 1) * (2 * x + 1)) (M + 1) *
         Nat.gcd (x + 1) (M + 2) * Nat.gcd (x * (2 * x + 1)) (2 * M + 1) *
         Nat.gcd ((x + 1) * (2 * x + 1)) (2 * M + 3)) := by
    intro x y M hxy
    have hx_mul := h_formI_mul x
    have hy_mul := h_formI_mul y
    have h_row : ∀ A : ℕ, Nat.gcd A (y * (y + 1) * (2 * y + 1)) =
        Nat.gcd A y * Nat.gcd A (y + 1) * Nat.gcd A (2 * y + 1) := by
      intro A
      rw [Nat.gcd_comm A _, (hy_mul A).2,
          Nat.gcd_comm y A, Nat.gcd_comm (y + 1) A, Nat.gcd_comm (2 * y + 1) A]
    have h9 : Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1)) =
        Nat.gcd x y * Nat.gcd x (y + 1) * Nat.gcd x (2 * y + 1) *
        Nat.gcd (x + 1) y * Nat.gcd (x + 1) (y + 1) * Nat.gcd (x + 1) (2 * y + 1) *
        Nat.gcd (2 * x + 1) y * Nat.gcd (2 * x + 1) (y + 1) * Nat.gcd (2 * x + 1) (2 * y + 1) := by
      rw [(hx_mul (y * (y + 1) * (2 * y + 1))).2, h_row x, h_row (x + 1), h_row (2 * x + 1)]
      ring
    -- Shift M, M+1, M+2
    have hg0_y : Nat.gcd x y = Nat.gcd y M := by
      rw [← hxy, Nat.gcd_comm x y, Nat.gcd_add_self_right]
    have hg0_x : Nat.gcd x y = Nat.gcd x M := by
      rw [← hxy, Nat.add_comm x y, Nat.gcd_add_self_right]
    have hs1_1 : x + (y + 1) = M + 1 := by omega
    have hs1_2 : (x + 1) + y = M + 1 := by omega
    have hs1_3 : (2 * x + 1) + (2 * y + 1) = 2 * (M + 1) := by omega
    have hg1_1_y : Nat.gcd x (y + 1) = Nat.gcd (y + 1) (M + 1) := by
      rw [← hs1_1, Nat.gcd_comm x (y + 1), Nat.gcd_add_self_right]
    have hg1_1_x : Nat.gcd x (y + 1) = Nat.gcd x (M + 1) := by
      rw [← hs1_1, Nat.add_comm x (y + 1), Nat.gcd_add_self_right]
    have hg1_2_y : Nat.gcd (x + 1) y = Nat.gcd y (M + 1) := by
      rw [← hs1_2, Nat.gcd_comm (x + 1) y, Nat.gcd_add_self_right]
    have hg1_2_x : Nat.gcd (x + 1) y = Nat.gcd (x + 1) (M + 1) := by
      rw [← hs1_2, Nat.add_comm (x + 1) y, Nat.gcd_add_self_right]
    have hg1_3_y : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (M + 1) := by
      have h : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (2 * (M + 1)) := by
        rw [← hs1_3, Nat.gcd_comm (2 * x + 1) (2 * y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * y + 1) (M + 1) (h_odd_2k1 y))
    have hg1_3_x : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (M + 1) := by
      have h : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (2 * (M + 1)) := by
        rw [← hs1_3, Nat.add_comm (2 * x + 1) (2 * y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * x + 1) (M + 1) (h_odd_2k1 x))
    have hs2 : (x + 1) + (y + 1) = M + 2 := by omega
    have hg2_y : Nat.gcd (x + 1) (y + 1) = Nat.gcd (y + 1) (M + 2) := by
      rw [← hs2, Nat.gcd_comm (x + 1) (y + 1), Nat.gcd_add_self_right]
    have hg2_x : Nat.gcd (x + 1) (y + 1) = Nat.gcd (x + 1) (M + 2) := by
      rw [← hs2, Nat.add_comm (x + 1) (y + 1), Nat.gcd_add_self_right]
    -- Shift 2M + 1
    have h_sh_2M1_a := h_lin_odd_shift x (2 * y + 1) (2 * M + 1) (by omega) (h_odd_2k1 y) (h_odd_2k1 M)
    have h_sh_2M1_b := h_lin_odd_shift y (2 * x + 1) (2 * M + 1) (by omega) (h_odd_2k1 x) (h_odd_2k1 M)
    have h_x_2y1_l : Nat.gcd x (2 * y + 1) = Nat.gcd x (2 * M + 1) := h_sh_2M1_a.1
    have h_x_2y1_r : Nat.gcd x (2 * y + 1) = Nat.gcd (2 * y + 1) (2 * M + 1) := h_sh_2M1_a.2.1
    have h_2x1_y_r : Nat.gcd (2 * x + 1) y = Nat.gcd y (2 * M + 1) := h_sh_2M1_b.2.2.1
    have h_2x1_y_l : Nat.gcd (2 * x + 1) y = Nat.gcd (2 * x + 1) (2 * M + 1) := h_sh_2M1_b.2.2.2
    have h_prod_2M1_x : Nat.gcd x (2 * y + 1) * Nat.gcd (2 * x + 1) y =
        Nat.gcd (x * (2 * x + 1)) (2 * M + 1) := by
      rw [h_x_2y1_l, h_2x1_y_l, ← h_gcd_mul_left x (2 * x + 1) (2 * M + 1) (hx_mul 0).1.2.1]
    have h_prod_2M1_y : Nat.gcd x (2 * y + 1) * Nat.gcd (2 * x + 1) y =
        Nat.gcd (y * (2 * y + 1)) (2 * M + 1) := by
      rw [h_x_2y1_r, h_2x1_y_r, Nat.mul_comm, ← h_gcd_mul_left y (2 * y + 1) (2 * M + 1) (hy_mul 0).1.2.1]
    -- Shift 2M + 3
    have h_sh_2M3_a := h_lin_odd_shift (x + 1) (2 * y + 1) (2 * M + 3) (by omega) (h_odd_2k1 y) (h_odd_2k3 M)
    have h_sh_2M3_b := h_lin_odd_shift (y + 1) (2 * x + 1) (2 * M + 3) (by omega) (h_odd_2k1 x) (h_odd_2k3 M)
    have h_x1_2y1_l : Nat.gcd (x + 1) (2 * y + 1) = Nat.gcd (x + 1) (2 * M + 3) := h_sh_2M3_a.1
    have h_x1_2y1_r : Nat.gcd (x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (2 * M + 3) := h_sh_2M3_a.2.1
    have h_2x1_y1_r : Nat.gcd (2 * x + 1) (y + 1) = Nat.gcd (y + 1) (2 * M + 3) := h_sh_2M3_b.2.2.1
    have h_2x1_y1_l : Nat.gcd (2 * x + 1) (y + 1) = Nat.gcd (2 * x + 1) (2 * M + 3) := h_sh_2M3_b.2.2.2
    have h_prod_2M3_x : Nat.gcd (x + 1) (2 * y + 1) * Nat.gcd (2 * x + 1) (y + 1) =
        Nat.gcd ((x + 1) * (2 * x + 1)) (2 * M + 3) := by
      rw [h_x1_2y1_l, h_2x1_y1_l, ← h_gcd_mul_left (x + 1) (2 * x + 1) (2 * M + 3) (hx_mul 0).1.2.2]
    have h_prod_2M3_y : Nat.gcd (x + 1) (2 * y + 1) * Nat.gcd (2 * x + 1) (y + 1) =
        Nat.gcd ((y + 1) * (2 * y + 1)) (2 * M + 3) := by
      rw [h_x1_2y1_r, h_2x1_y1_r, Nat.mul_comm, ← h_gcd_mul_left (y + 1) (2 * y + 1) (2 * M + 3) (hy_mul 0).1.2.2]
    -- Combine 5 shifts
    have h_M1_y : Nat.gcd (x + 1) y * Nat.gcd x (y + 1) * Nat.gcd (2 * x + 1) (2 * y + 1) =
        Nat.gcd (y * (y + 1) * (2 * y + 1)) (M + 1) := by
      rw [hg1_2_y, hg1_1_y, hg1_3_y, ← (hy_mul (M + 1)).2]
    have h_M1_x : Nat.gcd x (y + 1) * Nat.gcd (x + 1) y * Nat.gcd (2 * x + 1) (2 * y + 1) =
        Nat.gcd (x * (x + 1) * (2 * x + 1)) (M + 1) := by
      rw [hg1_1_x, hg1_2_x, hg1_3_x, ← (hx_mul (M + 1)).2]
    have h5_y : Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1)) =
        Nat.gcd y M * Nat.gcd (y * (y + 1) * (2 * y + 1)) (M + 1) *
        Nat.gcd (y + 1) (M + 2) * Nat.gcd (y * (2 * y + 1)) (2 * M + 1) *
        Nat.gcd ((y + 1) * (2 * y + 1)) (2 * M + 3) := by
      calc Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))
          = Nat.gcd x y *
            (Nat.gcd (x + 1) y * Nat.gcd x (y + 1) * Nat.gcd (2 * x + 1) (2 * y + 1)) *
            Nat.gcd (x + 1) (y + 1) *
            (Nat.gcd x (2 * y + 1) * Nat.gcd (2 * x + 1) y) *
            (Nat.gcd (x + 1) (2 * y + 1) * Nat.gcd (2 * x + 1) (y + 1)) := by
              rw [h9]; ring
        _ = Nat.gcd y M * Nat.gcd (y * (y + 1) * (2 * y + 1)) (M + 1) *
            Nat.gcd (y + 1) (M + 2) * Nat.gcd (y * (2 * y + 1)) (2 * M + 1) *
            Nat.gcd ((y + 1) * (2 * y + 1)) (2 * M + 3) := by
              rw [hg0_y, h_M1_y, hg2_y, h_prod_2M1_y, h_prod_2M3_y]
    have h5_x : Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1)) =
        Nat.gcd x M * Nat.gcd (x * (x + 1) * (2 * x + 1)) (M + 1) *
        Nat.gcd (x + 1) (M + 2) * Nat.gcd (x * (2 * x + 1)) (2 * M + 1) *
        Nat.gcd ((x + 1) * (2 * x + 1)) (2 * M + 3) := by
      calc Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))
          = Nat.gcd x y *
            (Nat.gcd x (y + 1) * Nat.gcd (x + 1) y * Nat.gcd (2 * x + 1) (2 * y + 1)) *
            Nat.gcd (x + 1) (y + 1) *
            (Nat.gcd x (2 * y + 1) * Nat.gcd (2 * x + 1) y) *
            (Nat.gcd (x + 1) (2 * y + 1) * Nat.gcd (2 * x + 1) (y + 1)) := by
              rw [h9]; ring
        _ = Nat.gcd x M * Nat.gcd (x * (x + 1) * (2 * x + 1)) (M + 1) *
            Nat.gcd (x + 1) (M + 2) * Nat.gcd (x * (2 * x + 1)) (2 * M + 1) *
            Nat.gcd ((x + 1) * (2 * x + 1)) (2 * M + 3) := by
              rw [hg0_x, h_M1_x, hg2_x, h_prod_2M1_x, h_prod_2M3_x]
    exact ⟨h9, ⟨⟨h_x_2y1_l, h_x_2y1_r, h_2x1_y_r, h_2x1_y_l, h_prod_2M1_x, h_prod_2M1_y⟩,
               ⟨h_x1_2y1_l, h_x1_2y1_r, h_2x1_y1_r, h_2x1_y1_l, h_prod_2M3_x, h_prod_2M3_y⟩⟩,
           ⟨h5_y, h5_x⟩⟩
  -- 2. Universal Form II 9-entry grid and 5-shift factorization under X + Y = N
  have h_part2 : ∀ X Y N : ℕ, 1 ≤ X → 1 ≤ Y → X + Y = N →
      Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1)) =
        Nat.gcd X Y * Nat.gcd X (2 * Y - 1) * Nat.gcd X (2 * Y + 1) *
        Nat.gcd (2 * X - 1) Y * Nat.gcd (2 * X - 1) (2 * Y - 1) * Nat.gcd (2 * X - 1) (2 * Y + 1) *
        Nat.gcd (2 * X + 1) Y * Nat.gcd (2 * X + 1) (2 * Y - 1) * Nat.gcd (2 * X + 1) (2 * Y + 1) ∧
      ((Nat.gcd (2 * X - 1) (2 * Y - 1) = Nat.gcd (2 * X - 1) (N - 1) ∧
        Nat.gcd (2 * X - 1) (2 * Y - 1) = Nat.gcd (2 * Y - 1) (N - 1)) ∧
       (Nat.gcd (2 * X + 1) (2 * Y + 1) = Nat.gcd (2 * X + 1) (N + 1) ∧
        Nat.gcd (2 * X + 1) (2 * Y + 1) = Nat.gcd (2 * Y + 1) (N + 1)) ∧
       (Nat.gcd X (2 * Y - 1) = Nat.gcd X (2 * N - 1) ∧
        Nat.gcd X (2 * Y - 1) = Nat.gcd (2 * Y - 1) (2 * N - 1) ∧
        Nat.gcd (2 * X - 1) Y = Nat.gcd Y (2 * N - 1) ∧
        Nat.gcd (2 * X - 1) Y = Nat.gcd (2 * X - 1) (2 * N - 1) ∧
        Nat.gcd X (2 * Y - 1) * Nat.gcd (2 * X - 1) Y = Nat.gcd (X * (2 * X - 1)) (2 * N - 1) ∧
        Nat.gcd X (2 * Y - 1) * Nat.gcd (2 * X - 1) Y = Nat.gcd (Y * (2 * Y - 1)) (2 * N - 1)) ∧
       (Nat.gcd X (2 * Y + 1) = Nat.gcd X (2 * N + 1) ∧
        Nat.gcd X (2 * Y + 1) = Nat.gcd (2 * Y + 1) (2 * N + 1) ∧
        Nat.gcd (2 * X + 1) Y = Nat.gcd Y (2 * N + 1) ∧
        Nat.gcd (2 * X + 1) Y = Nat.gcd (2 * X + 1) (2 * N + 1) ∧
        Nat.gcd X (2 * Y + 1) * Nat.gcd (2 * X + 1) Y = Nat.gcd (X * (2 * X + 1)) (2 * N + 1) ∧
        Nat.gcd X (2 * Y + 1) * Nat.gcd (2 * X + 1) Y = Nat.gcd (Y * (2 * Y + 1)) (2 * N + 1))) ∧
      (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1)) =
         Nat.gcd (2 * Y - 1) (N - 1) * Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) N *
         Nat.gcd (2 * Y + 1) (N + 1) * Nat.gcd (Y * (2 * Y - 1)) (2 * N - 1) *
         Nat.gcd (Y * (2 * Y + 1)) (2 * N + 1) ∧
       Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1)) =
         Nat.gcd (2 * X - 1) (N - 1) * Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) N *
         Nat.gcd (2 * X + 1) (N + 1) * Nat.gcd (X * (2 * X - 1)) (2 * N - 1) *
         Nat.gcd (X * (2 * X + 1)) (2 * N + 1)) := by
    intro X Y N hX hY hXY
    have hN : 1 ≤ N := by omega
    have hX_mul := fun G => h_formII_mul X G hX
    have hY_mul := fun G => h_formII_mul Y G hY
    have h_row : ∀ A : ℕ, Nat.gcd A (Y * (2 * Y - 1) * (2 * Y + 1)) =
        Nat.gcd A Y * Nat.gcd A (2 * Y - 1) * Nat.gcd A (2 * Y + 1) := by
      intro A
      rw [Nat.gcd_comm A _, (hY_mul A).2,
          Nat.gcd_comm Y A, Nat.gcd_comm (2 * Y - 1) A, Nat.gcd_comm (2 * Y + 1) A]
    have h9 : Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1)) =
        Nat.gcd X Y * Nat.gcd X (2 * Y - 1) * Nat.gcd X (2 * Y + 1) *
        Nat.gcd (2 * X - 1) Y * Nat.gcd (2 * X - 1) (2 * Y - 1) * Nat.gcd (2 * X - 1) (2 * Y + 1) *
        Nat.gcd (2 * X + 1) Y * Nat.gcd (2 * X + 1) (2 * Y - 1) * Nat.gcd (2 * X + 1) (2 * Y + 1) := by
      rw [(hX_mul (Y * (2 * Y - 1) * (2 * Y + 1))).2, h_row X, h_row (2 * X - 1), h_row (2 * X + 1)]
      ring
    -- Shift N
    have hgN_1_Y : Nat.gcd X Y = Nat.gcd Y N := by
      rw [← hXY, Nat.gcd_comm X Y, Nat.gcd_add_self_right]
    have hgN_1_X : Nat.gcd X Y = Nat.gcd X N := by
      rw [← hXY, Nat.add_comm X Y, Nat.gcd_add_self_right]
    have hsN_2 : (2 * X - 1) + (2 * Y + 1) = 2 * N := by omega
    have hsN_3 : (2 * X + 1) + (2 * Y - 1) = 2 * N := by omega
    have hgN_2_Y : Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * Y + 1) N := by
      have h : Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * Y + 1) (2 * N) := by
        rw [← hsN_2, Nat.gcd_comm (2 * X - 1) (2 * Y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * Y + 1) N (h_odd_2k1 Y))
    have hgN_2_X : Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * X - 1) N := by
      have h : Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * X - 1) (2 * N) := by
        rw [← hsN_2, Nat.add_comm (2 * X - 1) (2 * Y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * X - 1) N (h_odd_2k_sub1 X hX))
    have hgN_3_Y : Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * Y - 1) N := by
      have h : Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * Y - 1) (2 * N) := by
        rw [← hsN_3, Nat.gcd_comm (2 * X + 1) (2 * Y - 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * Y - 1) N (h_odd_2k_sub1 Y hY))
    have hgN_3_X : Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * X + 1) N := by
      have h : Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * X + 1) (2 * N) := by
        rw [← hsN_3, Nat.add_comm (2 * X + 1) (2 * Y - 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * X + 1) N (h_odd_2k1 X))
    have h_N_Y : Nat.gcd X Y * Nat.gcd (2 * X + 1) (2 * Y - 1) * Nat.gcd (2 * X - 1) (2 * Y + 1) =
        Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) N := by
      rw [hgN_1_Y, hgN_3_Y, hgN_2_Y, ← (hY_mul N).2]
    have h_N_X : Nat.gcd X Y * Nat.gcd (2 * X - 1) (2 * Y + 1) * Nat.gcd (2 * X + 1) (2 * Y - 1) =
        Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) N := by
      rw [hgN_1_X, hgN_2_X, hgN_3_X, ← (hX_mul N).2]
    -- Shift N - 1 and N + 1
    have hs_N_sub1 : (2 * X - 1) + (2 * Y - 1) = 2 * (N - 1) := by omega
    have hg_Nsub1_X : Nat.gcd (2 * X - 1) (2 * Y - 1) = Nat.gcd (2 * X - 1) (N - 1) := by
      have h : Nat.gcd (2 * X - 1) (2 * Y - 1) = Nat.gcd (2 * X - 1) (2 * (N - 1)) := by
        rw [← hs_N_sub1, Nat.add_comm (2 * X - 1) (2 * Y - 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * X - 1) (N - 1) (h_odd_2k_sub1 X hX))
    have hg_Nsub1_Y : Nat.gcd (2 * X - 1) (2 * Y - 1) = Nat.gcd (2 * Y - 1) (N - 1) := by
      have h : Nat.gcd (2 * X - 1) (2 * Y - 1) = Nat.gcd (2 * Y - 1) (2 * (N - 1)) := by
        rw [← hs_N_sub1, Nat.gcd_comm (2 * X - 1) (2 * Y - 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * Y - 1) (N - 1) (h_odd_2k_sub1 Y hY))
    have hs_N_add1 : (2 * X + 1) + (2 * Y + 1) = 2 * (N + 1) := by omega
    have hg_Nadd1_X : Nat.gcd (2 * X + 1) (2 * Y + 1) = Nat.gcd (2 * X + 1) (N + 1) := by
      have h : Nat.gcd (2 * X + 1) (2 * Y + 1) = Nat.gcd (2 * X + 1) (2 * (N + 1)) := by
        rw [← hs_N_add1, Nat.add_comm (2 * X + 1) (2 * Y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * X + 1) (N + 1) (h_odd_2k1 X))
    have hg_Nadd1_Y : Nat.gcd (2 * X + 1) (2 * Y + 1) = Nat.gcd (2 * Y + 1) (N + 1) := by
      have h : Nat.gcd (2 * X + 1) (2 * Y + 1) = Nat.gcd (2 * Y + 1) (2 * (N + 1)) := by
        rw [← hs_N_add1, Nat.gcd_comm (2 * X + 1) (2 * Y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * Y + 1) (N + 1) (h_odd_2k1 Y))
    -- Shift 2N - 1
    have h_sh_2Nsub1_a := h_lin_odd_shift X (2 * Y - 1) (2 * N - 1) (by omega) (h_odd_2k_sub1 Y hY) (h_odd_2k_sub1 N hN)
    have h_sh_2Nsub1_b := h_lin_odd_shift Y (2 * X - 1) (2 * N - 1) (by omega) (h_odd_2k_sub1 X hX) (h_odd_2k_sub1 N hN)
    have h_X_2Ysub1_l : Nat.gcd X (2 * Y - 1) = Nat.gcd X (2 * N - 1) := h_sh_2Nsub1_a.1
    have h_X_2Ysub1_r : Nat.gcd X (2 * Y - 1) = Nat.gcd (2 * Y - 1) (2 * N - 1) := h_sh_2Nsub1_a.2.1
    have h_2Xsub1_Y_r : Nat.gcd (2 * X - 1) Y = Nat.gcd Y (2 * N - 1) := h_sh_2Nsub1_b.2.2.1
    have h_2Xsub1_Y_l : Nat.gcd (2 * X - 1) Y = Nat.gcd (2 * X - 1) (2 * N - 1) := h_sh_2Nsub1_b.2.2.2
    have h_prod_2Nsub1_X : Nat.gcd X (2 * Y - 1) * Nat.gcd (2 * X - 1) Y =
        Nat.gcd (X * (2 * X - 1)) (2 * N - 1) := by
      rw [h_X_2Ysub1_l, h_2Xsub1_Y_l, ← h_gcd_mul_left X (2 * X - 1) (2 * N - 1) (hX_mul 0).1.1]
    have h_prod_2Nsub1_Y : Nat.gcd X (2 * Y - 1) * Nat.gcd (2 * X - 1) Y =
        Nat.gcd (Y * (2 * Y - 1)) (2 * N - 1) := by
      rw [h_X_2Ysub1_r, h_2Xsub1_Y_r, Nat.mul_comm, ← h_gcd_mul_left Y (2 * Y - 1) (2 * N - 1) (hY_mul 0).1.1]
    -- Shift 2N + 1
    have h_sh_2Nadd1_a := h_lin_odd_shift X (2 * Y + 1) (2 * N + 1) (by omega) (h_odd_2k1 Y) (h_odd_2k1 N)
    have h_sh_2Nadd1_b := h_lin_odd_shift Y (2 * X + 1) (2 * N + 1) (by omega) (h_odd_2k1 X) (h_odd_2k1 N)
    have h_X_2Yadd1_l : Nat.gcd X (2 * Y + 1) = Nat.gcd X (2 * N + 1) := h_sh_2Nadd1_a.1
    have h_X_2Yadd1_r : Nat.gcd X (2 * Y + 1) = Nat.gcd (2 * Y + 1) (2 * N + 1) := h_sh_2Nadd1_a.2.1
    have h_2Xadd1_Y_r : Nat.gcd (2 * X + 1) Y = Nat.gcd Y (2 * N + 1) := h_sh_2Nadd1_b.2.2.1
    have h_2Xadd1_Y_l : Nat.gcd (2 * X + 1) Y = Nat.gcd (2 * X + 1) (2 * N + 1) := h_sh_2Nadd1_b.2.2.2
    have h_prod_2Nadd1_X : Nat.gcd X (2 * Y + 1) * Nat.gcd (2 * X + 1) Y =
        Nat.gcd (X * (2 * X + 1)) (2 * N + 1) := by
      rw [h_X_2Yadd1_l, h_2Xadd1_Y_l, ← h_gcd_mul_left X (2 * X + 1) (2 * N + 1) (hX_mul 0).1.2.1]
    have h_prod_2Nadd1_Y : Nat.gcd X (2 * Y + 1) * Nat.gcd (2 * X + 1) Y =
        Nat.gcd (Y * (2 * Y + 1)) (2 * N + 1) := by
      rw [h_X_2Yadd1_r, h_2Xadd1_Y_r, Nat.mul_comm, ← h_gcd_mul_left Y (2 * Y + 1) (2 * N + 1) (hY_mul 0).1.2.1]
    -- Combine 5 shifts
    have h5_Y : Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1)) =
        Nat.gcd (2 * Y - 1) (N - 1) * Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) N *
        Nat.gcd (2 * Y + 1) (N + 1) * Nat.gcd (Y * (2 * Y - 1)) (2 * N - 1) *
        Nat.gcd (Y * (2 * Y + 1)) (2 * N + 1) := by
      calc Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))
          = Nat.gcd (2 * X - 1) (2 * Y - 1) *
            (Nat.gcd X Y * Nat.gcd (2 * X + 1) (2 * Y - 1) * Nat.gcd (2 * X - 1) (2 * Y + 1)) *
            Nat.gcd (2 * X + 1) (2 * Y + 1) *
            (Nat.gcd X (2 * Y - 1) * Nat.gcd (2 * X - 1) Y) *
            (Nat.gcd X (2 * Y + 1) * Nat.gcd (2 * X + 1) Y) := by
              rw [h9]; ring
        _ = Nat.gcd (2 * Y - 1) (N - 1) * Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) N *
            Nat.gcd (2 * Y + 1) (N + 1) * Nat.gcd (Y * (2 * Y - 1)) (2 * N - 1) *
            Nat.gcd (Y * (2 * Y + 1)) (2 * N + 1) := by
              rw [hg_Nsub1_Y, h_N_Y, hg_Nadd1_Y, h_prod_2Nsub1_Y, h_prod_2Nadd1_Y]
    have h5_X : Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1)) =
        Nat.gcd (2 * X - 1) (N - 1) * Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) N *
        Nat.gcd (2 * X + 1) (N + 1) * Nat.gcd (X * (2 * X - 1)) (2 * N - 1) *
        Nat.gcd (X * (2 * X + 1)) (2 * N + 1) := by
      calc Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))
          = Nat.gcd (2 * X - 1) (2 * Y - 1) *
            (Nat.gcd X Y * Nat.gcd (2 * X - 1) (2 * Y + 1) * Nat.gcd (2 * X + 1) (2 * Y - 1)) *
            Nat.gcd (2 * X + 1) (2 * Y + 1) *
            (Nat.gcd X (2 * Y - 1) * Nat.gcd (2 * X - 1) Y) *
            (Nat.gcd X (2 * Y + 1) * Nat.gcd (2 * X + 1) Y) := by
              rw [h9]; ring
        _ = Nat.gcd (2 * X - 1) (N - 1) * Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) N *
            Nat.gcd (2 * X + 1) (N + 1) * Nat.gcd (X * (2 * X - 1)) (2 * N - 1) *
            Nat.gcd (X * (2 * X + 1)) (2 * N + 1) := by
              rw [hg_Nsub1_X, h_N_X, hg_Nadd1_X, h_prod_2Nsub1_X, h_prod_2Nadd1_X]
    exact ⟨h9, ⟨⟨hg_Nsub1_X, hg_Nsub1_Y⟩, ⟨hg_Nadd1_X, hg_Nadd1_Y⟩,
               ⟨h_X_2Ysub1_l, h_X_2Ysub1_r, h_2Xsub1_Y_r, h_2Xsub1_Y_l, h_prod_2Nsub1_X, h_prod_2Nsub1_Y⟩,
               ⟨h_X_2Yadd1_l, h_X_2Yadd1_r, h_2Xadd1_Y_r, h_2Xadd1_Y_l, h_prod_2Nadd1_X, h_prod_2Nadd1_Y⟩⟩,
           ⟨h5_Y, h5_X⟩⟩
  -- 3. Unconditional joint complementary window GCD reductions on (G₀₀, G₂₂, G₂₂')
  have h_part3_pr :
      Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ =
        Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) G₀₀ ∧
      Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂ =
        Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))) G₂₂ ∧
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂' =
         Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))) G₂₂') := by
    refine ⟨?_, ?_, fun hta => ?_⟩
    · rw [h_gcd_3 W_U W_Ubar G₀₀, h_344_00.1.1, h_344_00.2.1.1, ← h_gcd_3]
    · rw [h_gcd_3 W_U W_Ubar G₂₂, h_344_22.1.1, h_344_22.2.1.1, ← h_gcd_3]
    · rw [h_gcd_3 W_U W_Ubar G₂₂', (h_345_22'.2.2.2 hta).1, h_345_22'.1.1, ← h_gcd_3]
  have h_part3_fl :
      (1 ≤ k_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ =
         Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂ =
         Nat.gcd (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (r_c * (2 * r_c - 1) * (2 * r_c + 1))) G₂₂) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂' =
         Nat.gcd (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) G₂₂') := by
    refine ⟨fun hkc => ⟨?_, ?_⟩, fun hkc huc => ?_⟩
    · rw [h_gcd_3 W_W W_Wbar G₀₀, h_344_00.2.2.1.1, (h_344_00.2.2.2 hkc).1, ← h_gcd_3]
    · rw [h_gcd_3 W_W W_Wbar G₂₂, h_344_22.2.2.1.1, (h_344_22.2.2.2 hkc).1, ← h_gcd_3]
    · rw [h_gcd_3 W_W W_Wbar G₂₂', (h_345_22'.2.2.1 huc).1, (h_345_22'.2.1 hkc).1, ← h_gcd_3]
  exact ⟨⟨h_part1, h_part2⟩, ⟨h_part3_pr, h_part3_fl⟩⟩

/-- **Universal Five-Shift Target Decomposition and Joint Window Four-Shift `(G₂₂, G₂₂')` Reduction**:
Under the standard three-layer hypotheses with `p = a * b`, `q = c * d`, and resonant windows
`W_U, W_Ubar, W_W, W_Wbar`:
1. **Universal Target-Parameterized Five-Shift Decomposition and Divisibility (`x + y = M` and `X + Y = N`)**:
   - Form I (`x + y = M`): for any `x, y, M, G : ℕ` with `x + y = M`,
     `gcd(gcd(x(x + 1)(2x + 1), y(y + 1)(2y + 1)), G) = gcd(y, gcd(M, G)) * gcd(y(y + 1)(2y + 1), gcd(M + 1, G)) * gcd(y + 1, gcd(M + 2, G)) * gcd(y(2y + 1), gcd(2M + 1, G)) * gcd((y + 1)(2y + 1), gcd(2M + 3, G)) = gcd(x, gcd(M, G)) * gcd(x(x + 1)(2x + 1), gcd(M + 1, G)) * gcd(x + 1, gcd(M + 2, G)) * gcd(x(2x + 1), gcd(2M + 1, G)) * gcd((x + 1)(2x + 1), gcd(2M + 3, G))`,
     and `gcd(x(x + 1)(2x + 1), y(y + 1)(2y + 1)) ∣ M * (M + 1) * (M + 2) * (2M + 1) * (2M + 3)`.
   - Form II (`X + Y = N`): for any `X, Y, N, G : ℕ` with `1 ≤ X`, `1 ≤ Y`, and `X + Y = N`,
     `gcd(gcd(X(2X - 1)(2X + 1), Y(2Y - 1)(2Y + 1)), G) = gcd(2Y - 1, gcd(N - 1, G)) * gcd(Y(2Y - 1)(2Y + 1), gcd(N, G)) * gcd(2Y + 1, gcd(N + 1, G)) * gcd(Y(2Y - 1), gcd(2N - 1, G)) * gcd(Y(2Y + 1), gcd(2N + 1, G)) = gcd(2X - 1, gcd(N - 1, G)) * gcd(X(2X - 1)(2X + 1), gcd(N, G)) * gcd(2X + 1, gcd(N + 1, G)) * gcd(X(2X - 1), gcd(2N - 1, G)) * gcd(X(2X + 1), gcd(2N + 1, G))`,
     and `gcd(X(2X - 1)(2X + 1), Y(2Y - 1)(2Y + 1)) ∣ (N - 1) * N * (N + 1) * (2N - 1) * (2N + 1)`.
2. **Unconditional Five-Shift Origin `G₀₀` and Four-Shift `(G₂₂, G₂₂')` Factorization of `gcd(W_U, W_Ubar)` and `gcd(W_W, W_Wbar)`**:
   - Primal (`b, b + 1, b + 2, 2b + 1, 2b + 3`):
     - On `G₀₀`:
       `gcd(gcd(W_U, W_Ubar), G₀₀) = gcd(b, G₀₀) * gcd(W_U, gcd(b + 1, G₀₀)) * gcd(tbar_a + 1, gcd(b + 2, G₀₀)) * gcd(tbar_a * (2 * tbar_a + 1), gcd(2 * b + 1, G₀₀)) * gcd((tbar_a + 1) * (2 * tbar_a + 1), gcd(2 * b + 3, G₀₀))`,
     - On `G₂₂`:
       `gcd(gcd(W_U, W_Ubar), G₂₂) = gcd(W_U, gcd(b + 1, G₂₂)) * gcd(2 * tbar_a + 1, gcd(b + 2, G₂₂)) * gcd(tbar_a * (2 * tbar_a - 1), gcd(2 * b + 1, G₂₂)) * gcd(tbar_a * (2 * tbar_a + 1), gcd(2 * b + 3, G₂₂))`,
     - On `G₂₂'` (for `1 ≤ t_a`):
       `gcd(gcd(W_U, W_Ubar), G₂₂') = gcd(W_U, gcd(b + 1, G₂₂')) * gcd(2 * t_a + 1, gcd(b + 2, G₂₂')) * gcd(t_a * (2 * t_a - 1), gcd(2 * b + 1, G₂₂')) * gcd(t_a * (2 * t_a + 1), gcd(2 * b + 3, G₂₂'))`.
   - Floor (`d, d + 1, d + 2, 2d + 1, 2d + 3`):
     - On `G₀₀` (for `1 ≤ k_c`):
       `gcd(gcd(W_W, W_Wbar), G₀₀) = gcd(d, G₀₀) * gcd(W_W, gcd(d + 1, G₀₀)) * gcd(r_c + 1, gcd(d + 2, G₀₀)) * gcd(r_c * (2 * r_c + 1), gcd(2 * d + 1, G₀₀)) * gcd((r_c + 1) * (2 * r_c + 1), gcd(2 * d + 3, G₀₀))`,
     - On `G₂₂` (for `1 ≤ k_c`):
       `gcd(gcd(W_W, W_Wbar), G₂₂) = gcd(W_W, gcd(d + 1, G₂₂)) * gcd(2 * r_c + 1, gcd(d + 2, G₂₂)) * gcd(r_c * (2 * r_c - 1), gcd(2 * d + 1, G₂₂)) * gcd(r_c * (2 * r_c + 1), gcd(2 * d + 3, G₂₂))`,
     - On `G₂₂'` (for `1 ≤ k_c` and `1 ≤ u_c`):
       `gcd(gcd(W_W, W_Wbar), G₂₂') = gcd(W_W, gcd(d + 1, G₂₂')) * gcd(2 * u_c + 1, gcd(d + 2, G₂₂')) * gcd(u_c * (2 * u_c - 1), gcd(2 * d + 1, G₂₂')) * gcd(u_c * (2 * u_c + 1), gcd(2 * d + 3, G₂₂'))`. -/
theorem three_layer_universal_five_shift_target_decomposition_and_joint_window_four_shift_g22_reduction_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α)
    (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    let G₀₀ := Nat.gcd p q
    let G₂₂ := Nat.gcd (2 * p - 1) (2 * q + 1)
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let Q_U := (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)
    let S_U := (p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)
    let Q_Ubar := (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)
    let S_Ubar := ((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
      ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))
    let Q_W := (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)
    let S_W := ((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
      ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q))
    let Q_Wbar := (d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)
    let S_Wbar := (q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)
    let W_U := Nat.gcd Q_U S_U
    let W_Ubar := Nat.gcd Q_Ubar S_Ubar
    let W_W := Nat.gcd Q_W S_W
    let W_Wbar := Nat.gcd Q_Wbar S_Wbar
    q = c * d →
    -- 1. Universal target-parameterized 5-shift decomposition for Form I and Form II
    (((∀ x y M G : ℕ, x + y = M →
         Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G =
           Nat.gcd y (Nat.gcd M G) *
           Nat.gcd (y * (y + 1) * (2 * y + 1)) (Nat.gcd (M + 1) G) *
           Nat.gcd (y + 1) (Nat.gcd (M + 2) G) *
           Nat.gcd (y * (2 * y + 1)) (Nat.gcd (2 * M + 1) G) *
           Nat.gcd ((y + 1) * (2 * y + 1)) (Nat.gcd (2 * M + 3) G) ∧
         Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G =
           Nat.gcd x (Nat.gcd M G) *
           Nat.gcd (x * (x + 1) * (2 * x + 1)) (Nat.gcd (M + 1) G) *
           Nat.gcd (x + 1) (Nat.gcd (M + 2) G) *
           Nat.gcd (x * (2 * x + 1)) (Nat.gcd (2 * M + 1) G) *
           Nat.gcd ((x + 1) * (2 * x + 1)) (Nat.gcd (2 * M + 3) G) ∧
         Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1)) ∣
           M * (M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) ∧
      (∀ X Y N G : ℕ, 1 ≤ X → 1 ≤ Y → X + Y = N →
         Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G =
           Nat.gcd (2 * Y - 1) (Nat.gcd (N - 1) G) *
           Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) (Nat.gcd N G) *
           Nat.gcd (2 * Y + 1) (Nat.gcd (N + 1) G) *
           Nat.gcd (Y * (2 * Y - 1)) (Nat.gcd (2 * N - 1) G) *
           Nat.gcd (Y * (2 * Y + 1)) (Nat.gcd (2 * N + 1) G) ∧
         Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G =
           Nat.gcd (2 * X - 1) (Nat.gcd (N - 1) G) *
           Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Nat.gcd N G) *
           Nat.gcd (2 * X + 1) (Nat.gcd (N + 1) G) *
           Nat.gcd (X * (2 * X - 1)) (Nat.gcd (2 * N - 1) G) *
           Nat.gcd (X * (2 * X + 1)) (Nat.gcd (2 * N + 1) G) ∧
         Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1)) ∣
           (N - 1) * N * (N + 1) * (2 * N - 1) * (2 * N + 1))) ∧
     -- 2. Unconditional 5-shift G₀₀ and 4-shift (G₂₂, G₂₂') factorization of gcd(W_U, W_Ubar) and gcd(W_W, W_Wbar)
     ((Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ =
         Nat.gcd b G₀₀ *
         Nat.gcd W_U (Nat.gcd (b + 1) G₀₀) *
         Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) *
         Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) *
         Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀) ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂ =
         Nat.gcd W_U (Nat.gcd (b + 1) G₂₂) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
         Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) *
         Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) ∧
       (1 ≤ t_a →
        Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂' =
          Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') *
          Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂') *
          Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂') *
          Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂'))) ∧
      ((1 ≤ k_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ =
          Nat.gcd d G₀₀ *
          Nat.gcd W_W (Nat.gcd (d + 1) G₀₀) *
          Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) *
          Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 1) G₀₀) *
          Nat.gcd ((r_c + 1) * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₀₀) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂ =
          Nat.gcd W_W (Nat.gcd (d + 1) G₂₂) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
          Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) *
          Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂)) ∧
       (1 ≤ k_c → 1 ≤ u_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂' =
          Nat.gcd W_W (Nat.gcd (d + 1) G₂₂') *
          Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂') *
          Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂') *
          Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂'))))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₂₂ G₂₂'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_add : t_a + tbar_a = b := h_diag.1.1.1
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  have hrc_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_uc_add : u_c + r_c = d := (Nat.add_comm u_c r_c).trans h_rc_uc
  have h_331 := three_layer_divisor_global_remainder_absorption_and_triple_congruence_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_b_G22 : Nat.Coprime b G₂₂ := h_331.1.1.2.2.2.1.2
  have hc_d_G22 : Nat.Coprime d G₂₂ := h_331.1.2.2.2.2.1.2
  clear h_331
  have h_341 := three_layer_complementary_window_divisor_congruences_and_fourfold_cross_domain_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_bq : Nat.gcd tbar_a b = Nat.gcd b q := h_341.1.1.1.1
  have h_rc_pd : Nat.gcd r_c d = Nat.gcd p d := h_341.1.2.1.1
  clear h_341
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_b_G22' : Nat.Coprime b G₂₂' := h_346.2.1.1.1.2.2.2
  have hc_d_G22' : Nat.Coprime d G₂₂' := h_346.2.1.2.1.1.2.2.2
  clear h_346
  have h_360 := three_layer_form_two_reflection_and_shifted_divisor_window_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_360_pr_G22 := h_360.1.2.1.1.2
  have h_360_pr_G22' := h_360.1.2.1.2
  have h_360_fl_G22 := h_360.1.2.2.1.2
  have h_360_fl_G22' := h_360.1.2.2.2
  clear h_360
  have h_361 := three_layer_form_one_shifted_reflection_and_full_ensemble_window_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_361_pr_00 := h_361.1.2.1.2.1
  have h_361_fl_00 := h_361.1.2.2.2.1
  clear h_361
  have h_364 := three_layer_five_shift_cross_remainder_grid_factorizations_and_joint_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_364_1 := h_364.1.1
  have h_364_2 := h_364.1.2
  have h_364_3 := h_364.2
  clear h_364
  have h_gcd_mul_right : ∀ x n m : ℕ, Nat.Coprime n m →
      Nat.gcd x (n * m) = Nat.gcd x n * Nat.gcd x m := by
    intro x n m hcop
    apply Nat.dvd_antisymm
    · refine dvd_trans (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right x (n * m))) ?_
      exact Nat.mul_dvd_mul
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
    · refine Nat.dvd_gcd ?_ (Nat.mul_dvd_mul (Nat.gcd_dvd_right x n) (Nat.gcd_dvd_right x m))
      exact (hcop.gcd_both x x).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left x n) (Nat.gcd_dvd_left x m)
  have h_gcd_mul_left : ∀ n m y : ℕ, Nat.Coprime n m →
      Nat.gcd (n * m) y = Nat.gcd n y * Nat.gcd m y := by
    intro n m y hcop
    rw [Nat.gcd_comm (n * m) y, h_gcd_mul_right y n m hcop, Nat.gcd_comm y n, Nat.gcd_comm y m]
  have h_odd_2k1 : ∀ k : ℕ, Nat.Coprime (2 * k + 1) 2 := by
    intro k
    have h1 : Nat.Coprime 1 2 := Nat.coprime_one_left 2
    rwa [show 2 * k + 1 = 1 + k * 2 by ring, Nat.coprime_add_mul_right_left]
  have h_odd_2k_sub1 : ∀ k : ℕ, 1 ≤ k → Nat.Coprime (2 * k - 1) 2 := by
    intro k hk
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega]
    exact h_odd_2k1 (k - 1)
  have h_formI_mul : ∀ k G : ℕ,
      (Nat.Coprime k (k + 1) ∧ Nat.Coprime k (2 * k + 1) ∧ Nat.Coprime (k + 1) (2 * k + 1)) ∧
      Nat.gcd (k * (k + 1) * (2 * k + 1)) G =
        Nat.gcd k G * Nat.gcd (k + 1) G * Nat.gcd (2 * k + 1) G := by
    intro k G
    have hc12 : Nat.Coprime k (k + 1) :=
      (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right k)
    have hc13 : Nat.Coprime k (2 * k + 1) := by
      rw [show 2 * k + 1 = 1 + 2 * k by ring, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right k
    have hc23 : Nat.Coprime (k + 1) (2 * k + 1) := by
      have hc : Nat.Coprime (2 * k + 1) (k + 1) := by
        rw [show 2 * k + 1 = k + (k + 1) by ring, Nat.coprime_add_self_left]
        exact hc12
      exact hc.symm
    have h_mul : Nat.gcd (k * (k + 1) * (2 * k + 1)) G =
        Nat.gcd k G * Nat.gcd (k + 1) G * Nat.gcd (2 * k + 1) G := by
      rw [h_gcd_mul_left (k * (k + 1)) (2 * k + 1) G (hc13.mul_left hc23),
          h_gcd_mul_left k (k + 1) G hc12]
    exact ⟨⟨hc12, hc13, hc23⟩, h_mul⟩
  have h_formII_mul : ∀ X G : ℕ, 1 ≤ X →
      (Nat.Coprime X (2 * X - 1) ∧ Nat.Coprime X (2 * X + 1) ∧ Nat.Coprime (2 * X - 1) (2 * X + 1)) ∧
      Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) G =
        Nat.gcd X G * Nat.gcd (2 * X - 1) G * Nat.gcd (2 * X + 1) G := by
    intro X G hX
    have hc12 : Nat.Coprime X (2 * X - 1) := by
      have hc : Nat.Coprime (2 * X - 1) X := by
        rw [show 2 * X - 1 = (X - 1) + X by omega, Nat.coprime_add_self_left]
        rw [show X = (X - 1) + 1 by omega]
        exact ((Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (X - 1)))
      exact hc.symm
    have hc13 : Nat.Coprime X (2 * X + 1) := by
      rw [show 2 * X + 1 = 1 + 2 * X by ring, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right X
    have hc23 : Nat.Coprime (2 * X - 1) (2 * X + 1) := by
      rw [show 2 * X + 1 = (2 * X - 1) + 2 by omega, Nat.coprime_self_add_right]
      exact h_odd_2k_sub1 X hX
    have h_mul : Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) G =
        Nat.gcd X G * Nat.gcd (2 * X - 1) G * Nat.gcd (2 * X + 1) G := by
      rw [h_gcd_mul_left (X * (2 * X - 1)) (2 * X + 1) G (hc13.mul_left hc23),
          h_gcd_mul_left X (2 * X - 1) G hc12]
    exact ⟨⟨hc12, hc13, hc23⟩, h_mul⟩
  have h_grid_target : ∀ A₁ A₂ A₃ B₁ B₂ B₃ G : ℕ,
      (∀ H : ℕ, Nat.gcd (A₁ * A₂ * A₃) H = Nat.gcd A₁ H * Nat.gcd A₂ H * Nat.gcd A₃ H) →
      (∀ H : ℕ, Nat.gcd (B₁ * B₂ * B₃) H = Nat.gcd B₁ H * Nat.gcd B₂ H * Nat.gcd B₃ H) →
      Nat.gcd (Nat.gcd (A₁ * A₂ * A₃) (B₁ * B₂ * B₃)) G =
        Nat.gcd (Nat.gcd A₁ B₁) G * Nat.gcd (Nat.gcd A₁ B₂) G * Nat.gcd (Nat.gcd A₁ B₃) G *
        Nat.gcd (Nat.gcd A₂ B₁) G * Nat.gcd (Nat.gcd A₂ B₂) G * Nat.gcd (Nat.gcd A₂ B₃) G *
        Nat.gcd (Nat.gcd A₃ B₁) G * Nat.gcd (Nat.gcd A₃ B₂) G * Nat.gcd (Nat.gcd A₃ B₃) G := by
    intro A₁ A₂ A₃ B₁ B₂ B₃ G hA hB
    have h_cell : ∀ A B : ℕ, Nat.gcd B (Nat.gcd A G) = Nat.gcd (Nat.gcd A B) G := by
      intro A B
      rw [← Nat.gcd_assoc, Nat.gcd_comm B A]
    have h_row : ∀ A : ℕ, Nat.gcd A (Nat.gcd (B₁ * B₂ * B₃) G) =
        Nat.gcd (Nat.gcd A B₁) G * Nat.gcd (Nat.gcd A B₂) G * Nat.gcd (Nat.gcd A B₃) G := by
      intro A
      rw [← Nat.gcd_assoc, Nat.gcd_comm A (B₁ * B₂ * B₃), Nat.gcd_assoc,
          hB (Nat.gcd A G), h_cell A B₁, h_cell A B₂, h_cell A B₃]
    rw [Nat.gcd_assoc, hA (Nat.gcd (B₁ * B₂ * B₃) G), h_row A₁, h_row A₂, h_row A₃]
    ring
  -- 1. Universal target-parameterized 5-shift decomposition for Form I and Form II
  have h_part1_formI : ∀ x y M G : ℕ, x + y = M →
      Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G =
        Nat.gcd y (Nat.gcd M G) *
        Nat.gcd (y * (y + 1) * (2 * y + 1)) (Nat.gcd (M + 1) G) *
        Nat.gcd (y + 1) (Nat.gcd (M + 2) G) *
        Nat.gcd (y * (2 * y + 1)) (Nat.gcd (2 * M + 1) G) *
        Nat.gcd ((y + 1) * (2 * y + 1)) (Nat.gcd (2 * M + 3) G) ∧
      Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G =
        Nat.gcd x (Nat.gcd M G) *
        Nat.gcd (x * (x + 1) * (2 * x + 1)) (Nat.gcd (M + 1) G) *
        Nat.gcd (x + 1) (Nat.gcd (M + 2) G) *
        Nat.gcd (x * (2 * x + 1)) (Nat.gcd (2 * M + 1) G) *
        Nat.gcd ((x + 1) * (2 * x + 1)) (Nat.gcd (2 * M + 3) G) ∧
      Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1)) ∣
        M * (M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3) := by
    intro x y M G hxy
    have h_grid := h_grid_target x (x + 1) (2 * x + 1) y (y + 1) (2 * y + 1) G
      (fun H => (h_formI_mul x H).2) (fun H => (h_formI_mul y H).2)
    have h_sh := (h_364_1 x y M hxy).2.1
    have hg0_y : Nat.gcd x y = Nat.gcd y M := by
      rw [← hxy, Nat.gcd_comm x y, Nat.gcd_add_self_right]
    have hg0_x : Nat.gcd x y = Nat.gcd x M := by
      rw [← hxy, Nat.add_comm x y, Nat.gcd_add_self_right]
    have hs1_1 : x + (y + 1) = M + 1 := by omega
    have hs1_2 : (x + 1) + y = M + 1 := by omega
    have hs1_3 : (2 * x + 1) + (2 * y + 1) = 2 * (M + 1) := by omega
    have hg1_1_y : Nat.gcd x (y + 1) = Nat.gcd (y + 1) (M + 1) := by
      rw [← hs1_1, Nat.gcd_comm x (y + 1), Nat.gcd_add_self_right]
    have hg1_1_x : Nat.gcd x (y + 1) = Nat.gcd x (M + 1) := by
      rw [← hs1_1, Nat.add_comm x (y + 1), Nat.gcd_add_self_right]
    have hg1_2_y : Nat.gcd (x + 1) y = Nat.gcd y (M + 1) := by
      rw [← hs1_2, Nat.gcd_comm (x + 1) y, Nat.gcd_add_self_right]
    have hg1_2_x : Nat.gcd (x + 1) y = Nat.gcd (x + 1) (M + 1) := by
      rw [← hs1_2, Nat.add_comm (x + 1) y, Nat.gcd_add_self_right]
    have h_gcd_drop_two : ∀ A B : ℕ, Nat.Coprime A 2 → Nat.gcd A (2 * B) = Nat.gcd A B := by
      intro A B hcop
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_left A (2 * B)) ?_
        have hc : Nat.Coprime (Nat.gcd A (2 * B)) 2 :=
          hcop.coprime_dvd_left (Nat.gcd_dvd_left A (2 * B))
        exact hc.dvd_of_dvd_mul_left (Nat.gcd_dvd_right A (2 * B))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left A B) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right A B) 2)
    have hg1_3_y : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (M + 1) := by
      have h : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (2 * (M + 1)) := by
        rw [← hs1_3, Nat.gcd_comm (2 * x + 1) (2 * y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * y + 1) (M + 1) (h_odd_2k1 y))
    have hg1_3_x : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (M + 1) := by
      have h : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (2 * (M + 1)) := by
        rw [← hs1_3, Nat.add_comm (2 * x + 1) (2 * y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * x + 1) (M + 1) (h_odd_2k1 x))
    have hs2 : (x + 1) + (y + 1) = M + 2 := by omega
    have hg2_y : Nat.gcd (x + 1) (y + 1) = Nat.gcd (y + 1) (M + 2) := by
      rw [← hs2, Nat.gcd_comm (x + 1) (y + 1), Nat.gcd_add_self_right]
    have hg2_x : Nat.gcd (x + 1) (y + 1) = Nat.gcd (x + 1) (M + 2) := by
      rw [← hs2, Nat.add_comm (x + 1) (y + 1), Nat.gcd_add_self_right]
    have h_M1_y : Nat.gcd (Nat.gcd (x + 1) y) G * Nat.gcd (Nat.gcd x (y + 1)) G *
        Nat.gcd (Nat.gcd (2 * x + 1) (2 * y + 1)) G =
        Nat.gcd (y * (y + 1) * (2 * y + 1)) (Nat.gcd (M + 1) G) := by
      rw [hg1_2_y, hg1_1_y, hg1_3_y, Nat.gcd_assoc, Nat.gcd_assoc, Nat.gcd_assoc,
          ← (h_formI_mul y (Nat.gcd (M + 1) G)).2]
    have h_M1_x : Nat.gcd (Nat.gcd x (y + 1)) G * Nat.gcd (Nat.gcd (x + 1) y) G *
        Nat.gcd (Nat.gcd (2 * x + 1) (2 * y + 1)) G =
        Nat.gcd (x * (x + 1) * (2 * x + 1)) (Nat.gcd (M + 1) G) := by
      rw [hg1_1_x, hg1_2_x, hg1_3_x, Nat.gcd_assoc, Nat.gcd_assoc, Nat.gcd_assoc,
          ← (h_formI_mul x (Nat.gcd (M + 1) G)).2]
    have h_2M1_y : Nat.gcd (Nat.gcd (2 * x + 1) y) G * Nat.gcd (Nat.gcd x (2 * y + 1)) G =
        Nat.gcd (y * (2 * y + 1)) (Nat.gcd (2 * M + 1) G) := by
      rw [h_sh.1.2.2.1, h_sh.1.2.1, Nat.gcd_assoc, Nat.gcd_assoc,
          ← h_gcd_mul_left y (2 * y + 1) (Nat.gcd (2 * M + 1) G) (h_formI_mul y 0).1.2.1]
    have h_2M1_x : Nat.gcd (Nat.gcd x (2 * y + 1)) G * Nat.gcd (Nat.gcd (2 * x + 1) y) G =
        Nat.gcd (x * (2 * x + 1)) (Nat.gcd (2 * M + 1) G) := by
      rw [h_sh.1.1, h_sh.1.2.2.2.1, Nat.gcd_assoc, Nat.gcd_assoc,
          ← h_gcd_mul_left x (2 * x + 1) (Nat.gcd (2 * M + 1) G) (h_formI_mul x 0).1.2.1]
    have h_2M3_y : Nat.gcd (Nat.gcd (2 * x + 1) (y + 1)) G * Nat.gcd (Nat.gcd (x + 1) (2 * y + 1)) G =
        Nat.gcd ((y + 1) * (2 * y + 1)) (Nat.gcd (2 * M + 3) G) := by
      rw [h_sh.2.2.2.1, h_sh.2.2.1, Nat.gcd_assoc, Nat.gcd_assoc,
          ← h_gcd_mul_left (y + 1) (2 * y + 1) (Nat.gcd (2 * M + 3) G) (h_formI_mul y 0).1.2.2]
    have h_2M3_x : Nat.gcd (Nat.gcd (x + 1) (2 * y + 1)) G * Nat.gcd (Nat.gcd (2 * x + 1) (y + 1)) G =
        Nat.gcd ((x + 1) * (2 * x + 1)) (Nat.gcd (2 * M + 3) G) := by
      rw [h_sh.2.1, h_sh.2.2.2.2.1, Nat.gcd_assoc, Nat.gcd_assoc,
          ← h_gcd_mul_left (x + 1) (2 * x + 1) (Nat.gcd (2 * M + 3) G) (h_formI_mul x 0).1.2.2]
    have h5_y : Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G =
        Nat.gcd y (Nat.gcd M G) *
        Nat.gcd (y * (y + 1) * (2 * y + 1)) (Nat.gcd (M + 1) G) *
        Nat.gcd (y + 1) (Nat.gcd (M + 2) G) *
        Nat.gcd (y * (2 * y + 1)) (Nat.gcd (2 * M + 1) G) *
        Nat.gcd ((y + 1) * (2 * y + 1)) (Nat.gcd (2 * M + 3) G) := by
      calc Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G
          = Nat.gcd (Nat.gcd x y) G *
            (Nat.gcd (Nat.gcd (x + 1) y) G * Nat.gcd (Nat.gcd x (y + 1)) G *
             Nat.gcd (Nat.gcd (2 * x + 1) (2 * y + 1)) G) *
            Nat.gcd (Nat.gcd (x + 1) (y + 1)) G *
            (Nat.gcd (Nat.gcd (2 * x + 1) y) G * Nat.gcd (Nat.gcd x (2 * y + 1)) G) *
            (Nat.gcd (Nat.gcd (2 * x + 1) (y + 1)) G * Nat.gcd (Nat.gcd (x + 1) (2 * y + 1)) G) := by
              rw [h_grid]; ring
        _ = Nat.gcd y (Nat.gcd M G) *
            Nat.gcd (y * (y + 1) * (2 * y + 1)) (Nat.gcd (M + 1) G) *
            Nat.gcd (y + 1) (Nat.gcd (M + 2) G) *
            Nat.gcd (y * (2 * y + 1)) (Nat.gcd (2 * M + 1) G) *
            Nat.gcd ((y + 1) * (2 * y + 1)) (Nat.gcd (2 * M + 3) G) := by
              rw [hg0_y, Nat.gcd_assoc y M G, h_M1_y, hg2_y, Nat.gcd_assoc (y + 1) (M + 2) G,
                  h_2M1_y, h_2M3_y]
    have h5_x : Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G =
        Nat.gcd x (Nat.gcd M G) *
        Nat.gcd (x * (x + 1) * (2 * x + 1)) (Nat.gcd (M + 1) G) *
        Nat.gcd (x + 1) (Nat.gcd (M + 2) G) *
        Nat.gcd (x * (2 * x + 1)) (Nat.gcd (2 * M + 1) G) *
        Nat.gcd ((x + 1) * (2 * x + 1)) (Nat.gcd (2 * M + 3) G) := by
      calc Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G
          = Nat.gcd (Nat.gcd x y) G *
            (Nat.gcd (Nat.gcd x (y + 1)) G * Nat.gcd (Nat.gcd (x + 1) y) G *
             Nat.gcd (Nat.gcd (2 * x + 1) (2 * y + 1)) G) *
            Nat.gcd (Nat.gcd (x + 1) (y + 1)) G *
            (Nat.gcd (Nat.gcd x (2 * y + 1)) G * Nat.gcd (Nat.gcd (2 * x + 1) y) G) *
            (Nat.gcd (Nat.gcd (x + 1) (2 * y + 1)) G * Nat.gcd (Nat.gcd (2 * x + 1) (y + 1)) G) := by
              rw [h_grid]; ring
        _ = Nat.gcd x (Nat.gcd M G) *
            Nat.gcd (x * (x + 1) * (2 * x + 1)) (Nat.gcd (M + 1) G) *
            Nat.gcd (x + 1) (Nat.gcd (M + 2) G) *
            Nat.gcd (x * (2 * x + 1)) (Nat.gcd (2 * M + 1) G) *
            Nat.gcd ((x + 1) * (2 * x + 1)) (Nat.gcd (2 * M + 3) G) := by
              rw [hg0_x, Nat.gcd_assoc x M G, h_M1_x, hg2_x, Nat.gcd_assoc (x + 1) (M + 2) G,
                  h_2M1_x, h_2M3_x]
    have hdvd : Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1)) ∣
        M * (M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3) := by
      rw [(h_364_1 x y M hxy).2.2.1]
      exact Nat.mul_dvd_mul
        (Nat.mul_dvd_mul
          (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
            (Nat.gcd_dvd_right _ _))
          (Nat.gcd_dvd_right _ _))
        (Nat.gcd_dvd_right _ _)
    exact ⟨h5_y, h5_x, hdvd⟩
  have h_part1_formII : ∀ X Y N G : ℕ, 1 ≤ X → 1 ≤ Y → X + Y = N →
      Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G =
        Nat.gcd (2 * Y - 1) (Nat.gcd (N - 1) G) *
        Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) (Nat.gcd N G) *
        Nat.gcd (2 * Y + 1) (Nat.gcd (N + 1) G) *
        Nat.gcd (Y * (2 * Y - 1)) (Nat.gcd (2 * N - 1) G) *
        Nat.gcd (Y * (2 * Y + 1)) (Nat.gcd (2 * N + 1) G) ∧
      Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G =
        Nat.gcd (2 * X - 1) (Nat.gcd (N - 1) G) *
        Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Nat.gcd N G) *
        Nat.gcd (2 * X + 1) (Nat.gcd (N + 1) G) *
        Nat.gcd (X * (2 * X - 1)) (Nat.gcd (2 * N - 1) G) *
        Nat.gcd (X * (2 * X + 1)) (Nat.gcd (2 * N + 1) G) ∧
      Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1)) ∣
        (N - 1) * N * (N + 1) * (2 * N - 1) * (2 * N + 1) := by
    intro X Y N G hX hY hXY
    have h_grid := h_grid_target X (2 * X - 1) (2 * X + 1) Y (2 * Y - 1) (2 * Y + 1) G
      (fun H => (h_formII_mul X H hX).2) (fun H => (h_formII_mul Y H hY).2)
    have h_sh := (h_364_2 X Y N hX hY hXY).2.1
    have hgN_1_Y : Nat.gcd X Y = Nat.gcd Y N := by
      rw [← hXY, Nat.gcd_comm X Y, Nat.gcd_add_self_right]
    have hgN_1_X : Nat.gcd X Y = Nat.gcd X N := by
      rw [← hXY, Nat.add_comm X Y, Nat.gcd_add_self_right]
    have hsN_2 : (2 * X - 1) + (2 * Y + 1) = 2 * N := by omega
    have hsN_3 : (2 * X + 1) + (2 * Y - 1) = 2 * N := by omega
    have h_gcd_drop_two : ∀ A B : ℕ, Nat.Coprime A 2 → Nat.gcd A (2 * B) = Nat.gcd A B := by
      intro A B hcop
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_left A (2 * B)) ?_
        have hc : Nat.Coprime (Nat.gcd A (2 * B)) 2 :=
          hcop.coprime_dvd_left (Nat.gcd_dvd_left A (2 * B))
        exact hc.dvd_of_dvd_mul_left (Nat.gcd_dvd_right A (2 * B))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left A B) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right A B) 2)
    have hgN_2_Y : Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * Y + 1) N := by
      have h : Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * Y + 1) (2 * N) := by
        rw [← hsN_2, Nat.gcd_comm (2 * X - 1) (2 * Y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * Y + 1) N (h_odd_2k1 Y))
    have hgN_2_X : Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * X - 1) N := by
      have h : Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * X - 1) (2 * N) := by
        rw [← hsN_2, Nat.add_comm (2 * X - 1) (2 * Y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * X - 1) N (h_odd_2k_sub1 X hX))
    have hgN_3_Y : Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * Y - 1) N := by
      have h : Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * Y - 1) (2 * N) := by
        rw [← hsN_3, Nat.gcd_comm (2 * X + 1) (2 * Y - 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * Y - 1) N (h_odd_2k_sub1 Y hY))
    have hgN_3_X : Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * X + 1) N := by
      have h : Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * X + 1) (2 * N) := by
        rw [← hsN_3, Nat.add_comm (2 * X + 1) (2 * Y - 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * X + 1) N (h_odd_2k1 X))
    have h_N_Y : Nat.gcd (Nat.gcd X Y) G * Nat.gcd (Nat.gcd (2 * X + 1) (2 * Y - 1)) G *
        Nat.gcd (Nat.gcd (2 * X - 1) (2 * Y + 1)) G =
        Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) (Nat.gcd N G) := by
      rw [hgN_1_Y, hgN_3_Y, hgN_2_Y, Nat.gcd_assoc, Nat.gcd_assoc, Nat.gcd_assoc,
          ← (h_formII_mul Y (Nat.gcd N G) hY).2]
    have h_N_X : Nat.gcd (Nat.gcd X Y) G * Nat.gcd (Nat.gcd (2 * X - 1) (2 * Y + 1)) G *
        Nat.gcd (Nat.gcd (2 * X + 1) (2 * Y - 1)) G =
        Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Nat.gcd N G) := by
      rw [hgN_1_X, hgN_2_X, hgN_3_X, Nat.gcd_assoc, Nat.gcd_assoc, Nat.gcd_assoc,
          ← (h_formII_mul X (Nat.gcd N G) hX).2]
    have h_2Nsub1_Y : Nat.gcd (Nat.gcd (2 * X - 1) Y) G * Nat.gcd (Nat.gcd X (2 * Y - 1)) G =
        Nat.gcd (Y * (2 * Y - 1)) (Nat.gcd (2 * N - 1) G) := by
      rw [h_sh.2.2.1.2.2.1, h_sh.2.2.1.2.1, Nat.gcd_assoc, Nat.gcd_assoc,
          ← h_gcd_mul_left Y (2 * Y - 1) (Nat.gcd (2 * N - 1) G) (h_formII_mul Y 0 hY).1.1]
    have h_2Nsub1_X : Nat.gcd (Nat.gcd X (2 * Y - 1)) G * Nat.gcd (Nat.gcd (2 * X - 1) Y) G =
        Nat.gcd (X * (2 * X - 1)) (Nat.gcd (2 * N - 1) G) := by
      rw [h_sh.2.2.1.1, h_sh.2.2.1.2.2.2.1, Nat.gcd_assoc, Nat.gcd_assoc,
          ← h_gcd_mul_left X (2 * X - 1) (Nat.gcd (2 * N - 1) G) (h_formII_mul X 0 hX).1.1]
    have h_2Nadd1_Y : Nat.gcd (Nat.gcd (2 * X + 1) Y) G * Nat.gcd (Nat.gcd X (2 * Y + 1)) G =
        Nat.gcd (Y * (2 * Y + 1)) (Nat.gcd (2 * N + 1) G) := by
      rw [h_sh.2.2.2.2.2.1, h_sh.2.2.2.2.1, Nat.gcd_assoc, Nat.gcd_assoc,
          ← h_gcd_mul_left Y (2 * Y + 1) (Nat.gcd (2 * N + 1) G) (h_formII_mul Y 0 hY).1.2.1]
    have h_2Nadd1_X : Nat.gcd (Nat.gcd X (2 * Y + 1)) G * Nat.gcd (Nat.gcd (2 * X + 1) Y) G =
        Nat.gcd (X * (2 * X + 1)) (Nat.gcd (2 * N + 1) G) := by
      rw [h_sh.2.2.2.1, h_sh.2.2.2.2.2.2.1, Nat.gcd_assoc, Nat.gcd_assoc,
          ← h_gcd_mul_left X (2 * X + 1) (Nat.gcd (2 * N + 1) G) (h_formII_mul X 0 hX).1.2.1]
    have h5_Y : Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G =
        Nat.gcd (2 * Y - 1) (Nat.gcd (N - 1) G) *
        Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) (Nat.gcd N G) *
        Nat.gcd (2 * Y + 1) (Nat.gcd (N + 1) G) *
        Nat.gcd (Y * (2 * Y - 1)) (Nat.gcd (2 * N - 1) G) *
        Nat.gcd (Y * (2 * Y + 1)) (Nat.gcd (2 * N + 1) G) := by
      calc Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G
          = Nat.gcd (Nat.gcd (2 * X - 1) (2 * Y - 1)) G *
            (Nat.gcd (Nat.gcd X Y) G * Nat.gcd (Nat.gcd (2 * X + 1) (2 * Y - 1)) G *
             Nat.gcd (Nat.gcd (2 * X - 1) (2 * Y + 1)) G) *
            Nat.gcd (Nat.gcd (2 * X + 1) (2 * Y + 1)) G *
            (Nat.gcd (Nat.gcd (2 * X - 1) Y) G * Nat.gcd (Nat.gcd X (2 * Y - 1)) G) *
            (Nat.gcd (Nat.gcd (2 * X + 1) Y) G * Nat.gcd (Nat.gcd X (2 * Y + 1)) G) := by
              rw [h_grid]; ring
        _ = Nat.gcd (2 * Y - 1) (Nat.gcd (N - 1) G) *
            Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) (Nat.gcd N G) *
            Nat.gcd (2 * Y + 1) (Nat.gcd (N + 1) G) *
            Nat.gcd (Y * (2 * Y - 1)) (Nat.gcd (2 * N - 1) G) *
            Nat.gcd (Y * (2 * Y + 1)) (Nat.gcd (2 * N + 1) G) := by
              rw [h_sh.1.2, Nat.gcd_assoc (2 * Y - 1) (N - 1) G, h_N_Y,
                  h_sh.2.1.2, Nat.gcd_assoc (2 * Y + 1) (N + 1) G, h_2Nsub1_Y, h_2Nadd1_Y]
    have h5_X : Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G =
        Nat.gcd (2 * X - 1) (Nat.gcd (N - 1) G) *
        Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Nat.gcd N G) *
        Nat.gcd (2 * X + 1) (Nat.gcd (N + 1) G) *
        Nat.gcd (X * (2 * X - 1)) (Nat.gcd (2 * N - 1) G) *
        Nat.gcd (X * (2 * X + 1)) (Nat.gcd (2 * N + 1) G) := by
      calc Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G
          = Nat.gcd (Nat.gcd (2 * X - 1) (2 * Y - 1)) G *
            (Nat.gcd (Nat.gcd X Y) G * Nat.gcd (Nat.gcd (2 * X - 1) (2 * Y + 1)) G *
             Nat.gcd (Nat.gcd (2 * X + 1) (2 * Y - 1)) G) *
            Nat.gcd (Nat.gcd (2 * X + 1) (2 * Y + 1)) G *
            (Nat.gcd (Nat.gcd X (2 * Y - 1)) G * Nat.gcd (Nat.gcd (2 * X - 1) Y) G) *
            (Nat.gcd (Nat.gcd X (2 * Y + 1)) G * Nat.gcd (Nat.gcd (2 * X + 1) Y) G) := by
              rw [h_grid]; ring
        _ = Nat.gcd (2 * X - 1) (Nat.gcd (N - 1) G) *
            Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Nat.gcd N G) *
            Nat.gcd (2 * X + 1) (Nat.gcd (N + 1) G) *
            Nat.gcd (X * (2 * X - 1)) (Nat.gcd (2 * N - 1) G) *
            Nat.gcd (X * (2 * X + 1)) (Nat.gcd (2 * N + 1) G) := by
              rw [h_sh.1.1, Nat.gcd_assoc (2 * X - 1) (N - 1) G, h_N_X,
                  h_sh.2.1.1, Nat.gcd_assoc (2 * X + 1) (N + 1) G, h_2Nsub1_X, h_2Nadd1_X]
    have hdvd : Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1)) ∣
        (N - 1) * N * (N + 1) * (2 * N - 1) * (2 * N + 1) := by
      rw [(h_364_2 X Y N hX hY hXY).2.2.1]
      exact Nat.mul_dvd_mul
        (Nat.mul_dvd_mul
          (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
            (Nat.gcd_dvd_right _ _))
          (Nat.gcd_dvd_right _ _))
        (Nat.gcd_dvd_right _ _)
    exact ⟨h5_Y, h5_X, hdvd⟩
  -- 2. Unconditional 5-shift G₀₀ and 4-shift (G₂₂, G₂₂') factorization of gcd(W_U, W_Ubar) and gcd(W_W, W_Wbar)
  have h_part2_pr :
      Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ =
        Nat.gcd b G₀₀ *
        Nat.gcd W_U (Nat.gcd (b + 1) G₀₀) *
        Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) *
        Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) *
        Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀) ∧
      Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂ =
        Nat.gcd W_U (Nat.gcd (b + 1) G₂₂) *
        Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
        Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) *
        Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) ∧
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂' =
         Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') *
         Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂') *
         Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂') *
         Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) := by
    have h_tbar_b00 : Nat.gcd tbar_a (Nat.gcd b G₀₀) = Nat.gcd b G₀₀ := by
      rw [← Nat.gcd_assoc, h_tbar_bq, Nat.gcd_assoc,
          Nat.gcd_eq_right (Nat.gcd_dvd_right p q)]
    have h_00 : Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ =
        Nat.gcd b G₀₀ *
        Nat.gcd W_U (Nat.gcd (b + 1) G₀₀) *
        Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) *
        Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) *
        Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀) := by
      rw [h_364_3.1.1, (h_part1_formI t_a tbar_a b G₀₀ h_ta_add).1,
          h_tbar_b00, ← h_361_pr_00.1]
    have h_22 : Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂ =
        Nat.gcd W_U (Nat.gcd (b + 1) G₂₂) *
        Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
        Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) *
        Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) := by
      have h_II := (h_part1_formII (t_a + 1) tbar_a (b + 1) G₂₂ (Nat.succ_pos t_a) htbar_pos (by omega)).1
      rw [show 2 * (t_a + 1) - 1 = 2 * t_a + 1 by omega,
          show 2 * (t_a + 1) + 1 = 2 * t_a + 3 by ring,
          show (b + 1) - 1 = b by omega,
          show (b + 1) + 1 = b + 2 by ring,
          show 2 * (b + 1) - 1 = 2 * b + 1 by omega,
          show 2 * (b + 1) + 1 = 2 * b + 3 by ring] at h_II
      rw [h_364_3.1.2.1, h_II, hc_b_G22.gcd_eq_one, Nat.gcd_one_right, one_mul, ← h_360_pr_G22.1]
    have h_22' : 1 ≤ t_a →
        Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂' =
          Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') *
          Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂') *
          Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂') *
          Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂') := by
      intro hta
      have h_II := (h_part1_formII t_a (tbar_a + 1) (b + 1) G₂₂' hta (Nat.succ_pos tbar_a) (by omega)).2.1
      rw [show 2 * (tbar_a + 1) - 1 = 2 * tbar_a + 1 by omega,
          show 2 * (tbar_a + 1) + 1 = 2 * tbar_a + 3 by ring,
          show (b + 1) - 1 = b by omega,
          show (b + 1) + 1 = b + 2 by ring,
          show 2 * (b + 1) - 1 = 2 * b + 1 by omega,
          show 2 * (b + 1) + 1 = 2 * b + 3 by ring] at h_II
      rw [h_364_3.1.2.2 hta, h_II, hc_b_G22'.gcd_eq_one, Nat.gcd_one_right, one_mul,
          ← (h_360_pr_G22' hta).2.1.1]
    exact ⟨h_00, h_22, h_22'⟩
  have h_part2_fl :
      (1 ≤ k_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ =
         Nat.gcd d G₀₀ *
         Nat.gcd W_W (Nat.gcd (d + 1) G₀₀) *
         Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) *
         Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 1) G₀₀) *
         Nat.gcd ((r_c + 1) * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₀₀) ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂ =
         Nat.gcd W_W (Nat.gcd (d + 1) G₂₂) *
         Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
         Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) *
         Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂)) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂' =
         Nat.gcd W_W (Nat.gcd (d + 1) G₂₂') *
         Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂') *
         Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂') *
         Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')) := by
    have h_rc_d00 : Nat.gcd r_c (Nat.gcd d G₀₀) = Nat.gcd d G₀₀ := by
      rw [← Nat.gcd_assoc, h_rc_pd, Nat.gcd_comm p d, Nat.gcd_assoc,
          Nat.gcd_eq_right (Nat.gcd_dvd_left p q)]
    refine ⟨fun hkc => ⟨?_, ?_⟩, fun hkc huc => ?_⟩
    · rw [(h_364_3.2.1 hkc).1, (h_part1_formI u_c r_c d G₀₀ h_uc_add).1,
          h_rc_d00, ← (h_361_fl_00 hkc).1.1]
    · have h_II := (h_part1_formII (u_c + 1) r_c (d + 1) G₂₂ (Nat.succ_pos u_c) hrc_pos (by omega)).1
      rw [show 2 * (u_c + 1) - 1 = 2 * u_c + 1 by omega,
          show 2 * (u_c + 1) + 1 = 2 * u_c + 3 by ring,
          show (d + 1) - 1 = d by omega,
          show (d + 1) + 1 = d + 2 by ring,
          show 2 * (d + 1) - 1 = 2 * d + 1 by omega,
          show 2 * (d + 1) + 1 = 2 * d + 3 by ring] at h_II
      rw [(h_364_3.2.1 hkc).2, h_II, hc_d_G22.gcd_eq_one, Nat.gcd_one_right, one_mul,
          ← (h_360_fl_G22 hkc).1]
    · have h_II := (h_part1_formII u_c (r_c + 1) (d + 1) G₂₂' huc (Nat.succ_pos r_c) (by omega)).2.1
      rw [show 2 * (r_c + 1) - 1 = 2 * r_c + 1 by omega,
          show 2 * (r_c + 1) + 1 = 2 * r_c + 3 by ring,
          show (d + 1) - 1 = d by omega,
          show (d + 1) + 1 = d + 2 by ring,
          show 2 * (d + 1) - 1 = 2 * d + 1 by omega,
          show 2 * (d + 1) + 1 = 2 * d + 3 by ring] at h_II
      rw [h_364_3.2.2 hkc huc, h_II, hc_d_G22'.gcd_eq_one, Nat.gcd_one_right, one_mul,
          ← ((h_360_fl_G22' huc).2 hkc).1.1]
  exact ⟨⟨h_part1_formI, h_part1_formII⟩, ⟨h_part2_pr, h_part2_fl⟩⟩

/-- **Joint Window Five-Shift Ensemble Decomposition and Global Five-Shift Divisibility**:
Under the standard three-layer hypotheses with `p = a * b`, `q = c * d`, and resonant windows
`W_U, W_Ubar, W_W, W_Wbar`:
1. **Unconditional Three-Component (`G₀₀ * G₂₂ * G₂₂'`) Five-Shift Factorization and Divisibility**:
   - Primal (`b, b + 1, b + 2, 2b + 1, 2b + 3`):
     - `gcd(gcd(W_U, W_Ubar), G₀₀) ∣ b * (b + 1) * (b + 2) * (2b + 1) * (2b + 3)` and
       `gcd(gcd(W_U, W_Ubar), G₂₂) ∣ (b + 1) * (b + 2) * (2b + 1) * (2b + 3)`,
     - For `1 ≤ t_a`:
       `gcd(gcd(W_U, W_Ubar), G₂₂') ∣ (b + 1) * (b + 2) * (2b + 1) * (2b + 3)`,
       `gcd(gcd(W_U, W_Ubar), G₀₀ * G₂₂ * G₂₂') = gcd(b, G₀₀) * gcd(W_U, gcd(b + 1, G₀₀ * G₂₂ * G₂₂')) * (gcd(tbar_a + 1, gcd(b + 2, G₀₀)) * gcd(2 * tbar_a + 1, gcd(b + 2, G₂₂)) * gcd(2 * t_a + 1, gcd(b + 2, G₂₂'))) * (gcd(tbar_a * (2 * tbar_a + 1), gcd(2 * b + 1, G₀₀)) * gcd(tbar_a * (2 * tbar_a - 1), gcd(2 * b + 1, G₂₂)) * gcd(t_a * (2 * t_a - 1), gcd(2 * b + 1, G₂₂'))) * (gcd((tbar_a + 1) * (2 * tbar_a + 1), gcd(2 * b + 3, G₀₀)) * gcd(tbar_a * (2 * tbar_a + 1), gcd(2 * b + 3, G₂₂)) * gcd(t_a * (2 * t_a + 1), gcd(2 * b + 3, G₂₂')))`,
       and `gcd(gcd(W_U, W_Ubar), G₀₀ * G₂₂ * G₂₂') ∣ b * (b + 1) * (b + 2) * (2b + 1) * (2b + 3)`.
   - Floor (`d, d + 1, d + 2, 2d + 1, 2d + 3`):
     - For `1 ≤ k_c`:
       `gcd(gcd(W_W, W_Wbar), G₀₀) ∣ d * (d + 1) * (d + 2) * (2d + 1) * (2d + 3)` and
       `gcd(gcd(W_W, W_Wbar), G₂₂) ∣ (d + 1) * (d + 2) * (2d + 1) * (2d + 3)`,
     - For `1 ≤ k_c` and `1 ≤ u_c`:
       `gcd(gcd(W_W, W_Wbar), G₂₂') ∣ (d + 1) * (d + 2) * (2d + 1) * (2d + 3)`,
       `gcd(gcd(W_W, W_Wbar), G₀₀ * G₂₂ * G₂₂') = gcd(d, G₀₀) * gcd(W_W, gcd(d + 1, G₀₀ * G₂₂ * G₂₂')) * (gcd(r_c + 1, gcd(d + 2, G₀₀)) * gcd(2 * r_c + 1, gcd(d + 2, G₂₂)) * gcd(2 * u_c + 1, gcd(d + 2, G₂₂'))) * (gcd(r_c * (2 * r_c + 1), gcd(2 * d + 1, G₀₀)) * gcd(r_c * (2 * r_c - 1), gcd(2 * d + 1, G₂₂)) * gcd(u_c * (2 * u_c - 1), gcd(2 * d + 1, G₂₂'))) * (gcd((r_c + 1) * (2 * r_c + 1), gcd(2 * d + 3, G₀₀)) * gcd(r_c * (2 * r_c + 1), gcd(2 * d + 3, G₂₂)) * gcd(u_c * (2 * u_c + 1), gcd(2 * d + 3, G₂₂')))`,
       and `gcd(gcd(W_W, W_Wbar), G₀₀ * G₂₂ * G₂₂') ∣ d * (d + 1) * (d + 2) * (2d + 1) * (2d + 3)`.
2. **6-Coprime (`Coprime p 6 → Coprime q 6`) Full Seven-Component (`G_all`) Five-Shift Decomposition and Divisibility**:
   When `Coprime p 6` and `Coprime q 6`:
   - For `1 ≤ t_a`:
     `gcd(gcd(W_U, W_Ubar), G_all) = gcd(b, G₀₀) * gcd(W_U, gcd(b + 1, G_all)) * (gcd(tbar_a + 1, gcd(b + 2, G₀₀)) * gcd(2 * tbar_a + 1, gcd(b + 2, G₂₂)) * gcd(2 * t_a + 1, gcd(b + 2, G₂₂'))) * (gcd(tbar_a * (2 * tbar_a + 1), gcd(2 * b + 1, G₀₀)) * gcd(tbar_a * (2 * tbar_a - 1), gcd(2 * b + 1, G₂₂)) * gcd(t_a * (2 * t_a - 1), gcd(2 * b + 1, G₂₂'))) * (gcd((tbar_a + 1) * (2 * tbar_a + 1), gcd(2 * b + 3, G₀₀)) * gcd(tbar_a * (2 * tbar_a + 1), gcd(2 * b + 3, G₂₂)) * gcd(t_a * (2 * t_a + 1), gcd(2 * b + 3, G₂₂')))`,
     and `gcd(gcd(W_U, W_Ubar), G_all) ∣ b * (b + 1) * (b + 2) * (2b + 1) * (2b + 3)`.
   - For `1 ≤ k_c` and `1 ≤ u_c`:
     `gcd(gcd(W_W, W_Wbar), G_all) = gcd(d, G₀₀) * gcd(W_W, gcd(d + 1, G_all)) * (gcd(r_c + 1, gcd(d + 2, G₀₀)) * gcd(2 * r_c + 1, gcd(d + 2, G₂₂)) * gcd(2 * u_c + 1, gcd(d + 2, G₂₂'))) * (gcd(r_c * (2 * r_c + 1), gcd(2 * d + 1, G₀₀)) * gcd(r_c * (2 * r_c - 1), gcd(2 * d + 1, G₂₂)) * gcd(u_c * (2 * u_c - 1), gcd(2 * d + 1, G₂₂'))) * (gcd((r_c + 1) * (2 * r_c + 1), gcd(2 * d + 3, G₀₀)) * gcd(r_c * (2 * r_c + 1), gcd(2 * d + 3, G₂₂)) * gcd(u_c * (2 * u_c + 1), gcd(2 * d + 3, G₂₂')))`,
     and `gcd(gcd(W_W, W_Wbar), G_all) ∣ d * (d + 1) * (d + 2) * (2d + 1) * (2d + 3)`. -/
theorem three_layer_joint_window_five_shift_ensemble_and_global_divisibility_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α)
    (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    let G₀₀ := Nat.gcd p q
    let G₀₁ := Nat.gcd p (q + 1)
    let G₁₀ := Nat.gcd (p - 1) q
    let G₂₂ := Nat.gcd (2 * p - 1) (2 * q + 1)
    let G₀₁' := Nat.gcd p (q - 1)
    let G₁₀' := Nat.gcd (p + 1) q
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let G_all := G₀₀ * G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂'
    let Q_U := (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)
    let S_U := (p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)
    let Q_Ubar := (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)
    let S_Ubar := ((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
      ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))
    let Q_W := (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)
    let S_W := ((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
      ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q))
    let Q_Wbar := (d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)
    let S_Wbar := (q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)
    let W_U := Nat.gcd Q_U S_U
    let W_Ubar := Nat.gcd Q_Ubar S_Ubar
    let W_W := Nat.gcd Q_W S_W
    let W_Wbar := Nat.gcd Q_Wbar S_Wbar
    q = c * d →
    -- 1. Unconditional 3-component (G₀₀ * G₂₂ * G₂₂') 5-shift factorization and divisibility
    ((((Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ ∣ b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂ ∣ (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) ∧
       (1 ≤ t_a →
        Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂' ∣ (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂') =
          Nat.gcd b G₀₀ *
          Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) *
          (Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) *
           Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
           Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂')) *
          (Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) *
           Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) *
           Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂')) *
          (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀) *
           Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) *
           Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂') ∣
          b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))) ∧
      ((1 ≤ k_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ ∣ d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂ ∣ (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) ∧
       (1 ≤ k_c → 1 ≤ u_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂' ∣ (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂') =
          Nat.gcd d G₀₀ *
          Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) *
          (Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) *
           Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
           Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂')) *
          (Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 1) G₀₀) *
           Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) *
           Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂')) *
          (Nat.gcd ((r_c + 1) * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₀₀) *
           Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) *
           Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂') ∣
          d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)))) ∧
     -- 2. 6-coprime full 7-component (G_all) 5-shift decomposition and divisibility
     (Nat.Coprime p 6 → Nat.Coprime q 6 →
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd W_U W_Ubar) G_all =
         Nat.gcd b G₀₀ *
         Nat.gcd W_U (Nat.gcd (b + 1) G_all) *
         (Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) *
          Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
          Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂')) *
         (Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) *
          Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) *
          Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂')) *
         (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀) *
          Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) *
          Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G_all ∣
         b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G_all =
         Nat.gcd d G₀₀ *
         Nat.gcd W_W (Nat.gcd (d + 1) G_all) *
         (Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
          Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂')) *
         (Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 1) G₀₀) *
          Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) *
          Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂')) *
         (Nat.gcd ((r_c + 1) * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₀₀) *
          Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) *
          Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')) ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G_all ∣
         d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G₀₁' G₁₀' G₂₂' G_all
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_352 := three_layer_seven_component_odd_global_ensemble_and_consecutive_triple_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_352_odd := h_352.1.2
  clear h_352
  have h_357 := three_layer_six_coprime_anti_diagonal_collapse_and_five_factor_window_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul_diag3 := h_357.2.1
  clear h_357
  have h_359 := three_layer_three_shift_complement_factorization_and_joint_window_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_359_anti := h_359.2
  clear h_359
  have h_360 := three_layer_form_two_reflection_and_shifted_divisor_window_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_360_pr_G22 := h_360.1.2.1.1.2
  have h_360_pr_G22' := h_360.1.2.1.2
  have h_360_fl_G22 := h_360.1.2.2.1.2
  have h_360_fl_G22' := h_360.1.2.2.2
  clear h_360
  have h_361 := three_layer_form_one_shifted_reflection_and_full_ensemble_window_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_361_pr_00 := h_361.1.2.1.2.1
  have h_361_fl_00 := h_361.1.2.2.2.1
  have h_361_6 := h_361.2
  clear h_361
  have h_362 := three_layer_atomic_shifted_divisor_factorization_and_joint_window_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_362_mul := h_362.1.1
  clear h_362
  have h_365 := three_layer_universal_five_shift_target_decomposition_and_joint_window_four_shift_g22_reduction_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_365_pr := h_365.2.1
  have h_365_fl := h_365.2.2
  clear h_365
  have h_dvd_shift : ∀ A M G : ℕ, Nat.gcd A (Nat.gcd M G) ∣ M := by
    intro A M G
    exact dvd_trans (Nat.gcd_dvd_right A (Nat.gcd M G)) (Nat.gcd_dvd_left M G)
  have h_dvd_3shift : ∀ A₁ A₂ A₃ M G₁ G₂ G₃ : ℕ,
      (∀ X : ℕ, Nat.gcd X (G₁ * G₂ * G₃) = Nat.gcd X G₁ * Nat.gcd X G₂ * Nat.gcd X G₃) →
      Nat.gcd A₁ (Nat.gcd M G₁) * Nat.gcd A₂ (Nat.gcd M G₂) * Nat.gcd A₃ (Nat.gcd M G₃) ∣ M := by
    intro A₁ A₂ A₃ M G₁ G₂ G₃ hmul
    refine dvd_trans ?_ (Nat.gcd_dvd_left M (G₁ * G₂ * G₃))
    rw [hmul M]
    exact Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right A₁ _) (Nat.gcd_dvd_right A₂ _))
      (Nat.gcd_dvd_right A₃ _)
  -- 1. Unconditional 3-component 5-shift factorization and divisibility
  have h_part1_pr :
      (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ ∣ b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3) ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂ ∣ (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) ∧
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂' ∣ (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3) ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂') =
         Nat.gcd b G₀₀ *
         Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) *
         (Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) *
          Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
          Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂')) *
         (Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) *
          Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) *
          Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂')) *
         (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀) *
          Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) *
          Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂') ∣
         b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) := by
    have hd_00 : Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ ∣ b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3) := by
      rw [h_365_pr.1]
      exact Nat.mul_dvd_mul
        (Nat.mul_dvd_mul
          (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul (Nat.gcd_dvd_left b G₀₀) (h_dvd_shift W_U (b + 1) G₀₀))
            (h_dvd_shift (tbar_a + 1) (b + 2) G₀₀))
          (h_dvd_shift _ (2 * b + 1) G₀₀))
        (h_dvd_shift _ (2 * b + 3) G₀₀)
    have hd_22 : Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂ ∣ (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3) := by
      rw [h_365_pr.2.1]
      exact Nat.mul_dvd_mul
        (Nat.mul_dvd_mul
          (Nat.mul_dvd_mul (h_dvd_shift W_U (b + 1) G₂₂) (h_dvd_shift (2 * tbar_a + 1) (b + 2) G₂₂))
          (h_dvd_shift _ (2 * b + 1) G₂₂))
        (h_dvd_shift _ (2 * b + 3) G₂₂)
    refine ⟨⟨hd_00, hd_22⟩, fun hta => ?_⟩
    have hd_22' : Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂' ∣ (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3) := by
      rw [h_365_pr.2.2 hta]
      exact Nat.mul_dvd_mul
        (Nat.mul_dvd_mul
          (Nat.mul_dvd_mul (h_dvd_shift W_U (b + 1) G₂₂') (h_dvd_shift (2 * t_a + 1) (b + 2) G₂₂'))
          (h_dvd_shift _ (2 * b + 1) G₂₂'))
        (h_dvd_shift _ (2 * b + 3) G₂₂')
    have h_eq : Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂') =
        Nat.gcd b G₀₀ *
        Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) *
        (Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
         Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂')) *
        (Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) *
         Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) *
         Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂')) *
        (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀) *
         Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) *
         Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) := by
      rw [h_mul_diag3 (Nat.gcd W_U W_Ubar), h_365_pr.1, h_365_pr.2.1, h_365_pr.2.2 hta,
          h_362_mul W_U (b + 1)]
      ring
    have hd_all3 : Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂') ∣
        b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3) := by
      rw [h_eq]
      exact Nat.mul_dvd_mul
        (Nat.mul_dvd_mul
          (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul (Nat.gcd_dvd_left b G₀₀)
              (h_dvd_shift W_U (b + 1) (G₀₀ * G₂₂ * G₂₂')))
            (h_dvd_3shift _ _ _ (b + 2) G₀₀ G₂₂ G₂₂' h_mul_diag3))
          (h_dvd_3shift _ _ _ (2 * b + 1) G₀₀ G₂₂ G₂₂' h_mul_diag3))
        (h_dvd_3shift _ _ _ (2 * b + 3) G₀₀ G₂₂ G₂₂' h_mul_diag3)
    exact ⟨hd_22', h_eq, hd_all3⟩
  have h_part1_fl :
      (1 ≤ k_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ ∣ d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3) ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂ ∣ (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂' ∣ (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3) ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂') =
         Nat.gcd d G₀₀ *
         Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) *
         (Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
          Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂')) *
         (Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 1) G₀₀) *
          Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) *
          Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂')) *
         (Nat.gcd ((r_c + 1) * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₀₀) *
          Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) *
          Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')) ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂') ∣
         d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) := by
    refine ⟨fun hkc => ?_, fun hkc huc => ?_⟩
    · have hd_00 : Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ ∣ d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3) := by
        rw [(h_365_fl.1 hkc).1]
        exact Nat.mul_dvd_mul
          (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul
              (Nat.mul_dvd_mul (Nat.gcd_dvd_left d G₀₀) (h_dvd_shift W_W (d + 1) G₀₀))
              (h_dvd_shift (r_c + 1) (d + 2) G₀₀))
            (h_dvd_shift _ (2 * d + 1) G₀₀))
          (h_dvd_shift _ (2 * d + 3) G₀₀)
      have hd_22 : Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂ ∣ (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3) := by
        rw [(h_365_fl.1 hkc).2]
        exact Nat.mul_dvd_mul
          (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul (h_dvd_shift W_W (d + 1) G₂₂) (h_dvd_shift (2 * r_c + 1) (d + 2) G₂₂))
            (h_dvd_shift _ (2 * d + 1) G₂₂))
          (h_dvd_shift _ (2 * d + 3) G₂₂)
      exact ⟨hd_00, hd_22⟩
    · have hd_22' : Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂' ∣ (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3) := by
        rw [h_365_fl.2 hkc huc]
        exact Nat.mul_dvd_mul
          (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul (h_dvd_shift W_W (d + 1) G₂₂') (h_dvd_shift (2 * u_c + 1) (d + 2) G₂₂'))
            (h_dvd_shift _ (2 * d + 1) G₂₂'))
          (h_dvd_shift _ (2 * d + 3) G₂₂')
      have h_eq : Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂') =
          Nat.gcd d G₀₀ *
          Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) *
          (Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) *
           Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
           Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂')) *
          (Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 1) G₀₀) *
           Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) *
           Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂')) *
          (Nat.gcd ((r_c + 1) * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₀₀) *
           Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) *
           Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')) := by
        rw [h_mul_diag3 (Nat.gcd W_W W_Wbar), (h_365_fl.1 hkc).1, (h_365_fl.1 hkc).2,
            h_365_fl.2 hkc huc, h_362_mul W_W (d + 1)]
        ring
      have hd_all3 : Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂') ∣
          d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3) := by
        rw [h_eq]
        exact Nat.mul_dvd_mul
          (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul
              (Nat.mul_dvd_mul (Nat.gcd_dvd_left d G₀₀)
                (h_dvd_shift W_W (d + 1) (G₀₀ * G₂₂ * G₂₂')))
              (h_dvd_3shift _ _ _ (d + 2) G₀₀ G₂₂ G₂₂' h_mul_diag3))
            (h_dvd_3shift _ _ _ (2 * d + 1) G₀₀ G₂₂ G₂₂' h_mul_diag3))
          (h_dvd_3shift _ _ _ (2 * d + 3) G₀₀ G₂₂ G₂₂' h_mul_diag3)
      exact ⟨hd_22', h_eq, hd_all3⟩
  -- 2. 6-coprime full 7-component (G_all) 5-shift decomposition and divisibility
  have h_part2 : Nat.Coprime p 6 → Nat.Coprime q 6 →
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd W_U W_Ubar) G_all =
         Nat.gcd b G₀₀ *
         Nat.gcd W_U (Nat.gcd (b + 1) G_all) *
         (Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) *
          Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
          Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂')) *
         (Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) *
          Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) *
          Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂')) *
         (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀) *
          Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) *
          Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G_all ∣
         b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G_all =
         Nat.gcd d G₀₀ *
         Nat.gcd W_W (Nat.gcd (d + 1) G_all) *
         (Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
          Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂')) *
         (Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 1) G₀₀) *
          Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) *
          Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂')) *
         (Nat.gcd ((r_c + 1) * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₀₀) *
          Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) *
          Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')) ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G_all ∣
         d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) := by
    intro hp6 hq6
    have hp2 : Nat.Coprime p 2 := hp6.coprime_dvd_right ⟨3, rfl⟩
    have hq2 : Nat.Coprime q 2 := hq6.coprime_dvd_right ⟨3, rfl⟩
    have h_mul7 := (h_352_odd hp2 hq2).2.1
    have h_anti := h_359_anti hp6 hq6
    have h_inv6 := h_361_6 hp6 hq6
    have h_abs_div : ∀ W M G H : ℕ, G ∣ H → Nat.gcd W H ∣ Nat.gcd M H →
        Nat.gcd W G = Nat.gcd (Nat.gcd W M) G := by
      intro W M G H hdGH hdWM
      have hd1 : Nat.gcd W G ∣ M :=
        dvd_trans (Nat.gcd_dvd_gcd_of_dvd_right W hdGH)
          (dvd_trans hdWM (Nat.gcd_dvd_left M H))
      rw [Nat.gcd_assoc W M G, Nat.gcd_comm M G, ← Nat.gcd_assoc W G M, Nat.gcd_eq_left hd1]
    refine ⟨fun hta => ?_, fun hkc huc => ?_⟩
    · have hd_anti := (h_anti.1.2 hta).2.2.2.2
      have h01 : Nat.gcd (Nat.gcd W_U W_Ubar) G₀₁ =
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₀₁ :=
        h_abs_div (Nat.gcd W_U W_Ubar) (b + 1) G₀₁ (G₀₁ * G₀₁' * G₁₀ * G₁₀')
          ⟨G₀₁' * G₁₀ * G₁₀', by ring⟩ hd_anti
      have h01' : Nat.gcd (Nat.gcd W_U W_Ubar) G₀₁' =
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₀₁' :=
        h_abs_div (Nat.gcd W_U W_Ubar) (b + 1) G₀₁' (G₀₁ * G₀₁' * G₁₀ * G₁₀')
          ⟨G₀₁ * G₁₀ * G₁₀', by ring⟩ hd_anti
      have h10 : Nat.gcd (Nat.gcd W_U W_Ubar) G₁₀ =
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₁₀ :=
        h_abs_div (Nat.gcd W_U W_Ubar) (b + 1) G₁₀ (G₀₁ * G₀₁' * G₁₀ * G₁₀')
          ⟨G₀₁ * G₀₁' * G₁₀', by ring⟩ hd_anti
      have h10' : Nat.gcd (Nat.gcd W_U W_Ubar) G₁₀' =
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₁₀' :=
        h_abs_div (Nat.gcd W_U W_Ubar) (b + 1) G₁₀' (G₀₁ * G₀₁' * G₁₀ * G₁₀')
          ⟨G₀₁ * G₀₁' * G₁₀, by ring⟩ hd_anti
      have h00_b1 : Nat.gcd W_U (Nat.gcd (b + 1) G₀₀) =
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₀₀ := by
        rw [Nat.gcd_assoc (Nat.gcd W_U W_Ubar) (b + 1) G₀₀, h_361_pr_00.2.2.2]
      have h22_b1 : Nat.gcd W_U (Nat.gcd (b + 1) G₂₂) =
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₂₂ := by
        rw [Nat.gcd_assoc (Nat.gcd W_U W_Ubar) (b + 1) G₂₂, h_360_pr_G22.2.2.2]
      have h22'_b1 : Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') =
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₂₂' := by
        rw [Nat.gcd_assoc (Nat.gcd W_U W_Ubar) (b + 1) G₂₂', (h_360_pr_G22' hta).2.1.2.2.2]
      have h_b1_all :
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₀₀ *
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₀₁ *
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₀₁' *
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₁₀ *
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₁₀' *
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₂₂ *
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₂₂' =
          Nat.gcd W_U (Nat.gcd (b + 1) G_all) := by
        rw [← h_mul7 (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)),
            Nat.gcd_assoc (Nat.gcd W_U W_Ubar) (b + 1) G_all,
            (h_inv6.1.2 hta).2.2]
      have h_eq : Nat.gcd (Nat.gcd W_U W_Ubar) G_all =
          Nat.gcd b G₀₀ *
          Nat.gcd W_U (Nat.gcd (b + 1) G_all) *
          (Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) *
           Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
           Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂')) *
          (Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) *
           Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) *
           Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂')) *
          (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀) *
           Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) *
           Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) := by
        calc Nat.gcd (Nat.gcd W_U W_Ubar) G_all
            = Nat.gcd b G₀₀ *
              (Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₀₀ *
               Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₀₁ *
               Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₀₁' *
               Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₁₀ *
               Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₁₀' *
               Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₂₂ *
               Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₂₂') *
              (Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) *
               Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
               Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂')) *
              (Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) *
               Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) *
               Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂')) *
              (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀) *
               Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) *
               Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) := by
                rw [h_mul7 (Nat.gcd W_U W_Ubar), h_365_pr.1, h_365_pr.2.1, h_365_pr.2.2 hta,
                    h01, h01', h10, h10', h00_b1, h22_b1, h22'_b1]
                ring
          _ = _ := by rw [h_b1_all]
      have hd_all : Nat.gcd (Nat.gcd W_U W_Ubar) G_all ∣
          b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3) := by
        rw [h_eq]
        exact Nat.mul_dvd_mul
          (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul
              (Nat.mul_dvd_mul (Nat.gcd_dvd_left b G₀₀)
                (h_dvd_shift W_U (b + 1) G_all))
              (h_dvd_3shift _ _ _ (b + 2) G₀₀ G₂₂ G₂₂' h_mul_diag3))
            (h_dvd_3shift _ _ _ (2 * b + 1) G₀₀ G₂₂ G₂₂' h_mul_diag3))
          (h_dvd_3shift _ _ _ (2 * b + 3) G₀₀ G₂₂ G₂₂' h_mul_diag3)
      exact ⟨h_eq, hd_all⟩
    · have hd_anti := (h_anti.2.2 hkc huc).2.2.2.2
      have h01 : Nat.gcd (Nat.gcd W_W W_Wbar) G₀₁ =
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₀₁ :=
        h_abs_div (Nat.gcd W_W W_Wbar) (d + 1) G₀₁ (G₀₁ * G₀₁' * G₁₀ * G₁₀')
          ⟨G₀₁' * G₁₀ * G₁₀', by ring⟩ hd_anti
      have h01' : Nat.gcd (Nat.gcd W_W W_Wbar) G₀₁' =
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₀₁' :=
        h_abs_div (Nat.gcd W_W W_Wbar) (d + 1) G₀₁' (G₀₁ * G₀₁' * G₁₀ * G₁₀')
          ⟨G₀₁ * G₁₀ * G₁₀', by ring⟩ hd_anti
      have h10 : Nat.gcd (Nat.gcd W_W W_Wbar) G₁₀ =
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₁₀ :=
        h_abs_div (Nat.gcd W_W W_Wbar) (d + 1) G₁₀ (G₀₁ * G₀₁' * G₁₀ * G₁₀')
          ⟨G₀₁ * G₀₁' * G₁₀', by ring⟩ hd_anti
      have h10' : Nat.gcd (Nat.gcd W_W W_Wbar) G₁₀' =
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₁₀' :=
        h_abs_div (Nat.gcd W_W W_Wbar) (d + 1) G₁₀' (G₀₁ * G₀₁' * G₁₀ * G₁₀')
          ⟨G₀₁ * G₀₁' * G₁₀, by ring⟩ hd_anti
      have h00_d1 : Nat.gcd W_W (Nat.gcd (d + 1) G₀₀) =
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₀₀ := by
        rw [Nat.gcd_assoc (Nat.gcd W_W W_Wbar) (d + 1) G₀₀, (h_361_fl_00 hkc).1.2.2.2]
      have h22_d1 : Nat.gcd W_W (Nat.gcd (d + 1) G₂₂) =
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₂₂ := by
        rw [Nat.gcd_assoc (Nat.gcd W_W W_Wbar) (d + 1) G₂₂, (h_360_fl_G22 hkc).2.2.2]
      have h22'_d1 : Nat.gcd W_W (Nat.gcd (d + 1) G₂₂') =
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₂₂' := by
        rw [Nat.gcd_assoc (Nat.gcd W_W W_Wbar) (d + 1) G₂₂', ((h_360_fl_G22' huc).2 hkc).1.2.2.2]
      have h_d1_all :
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₀₀ *
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₀₁ *
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₀₁' *
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₁₀ *
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₁₀' *
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₂₂ *
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₂₂' =
          Nat.gcd W_W (Nat.gcd (d + 1) G_all) := by
        rw [← h_mul7 (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)),
            Nat.gcd_assoc (Nat.gcd W_W W_Wbar) (d + 1) G_all,
            (h_inv6.2.2 hkc huc).2.2]
      have h_eq : Nat.gcd (Nat.gcd W_W W_Wbar) G_all =
          Nat.gcd d G₀₀ *
          Nat.gcd W_W (Nat.gcd (d + 1) G_all) *
          (Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) *
           Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
           Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂')) *
          (Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 1) G₀₀) *
           Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) *
           Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂')) *
          (Nat.gcd ((r_c + 1) * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₀₀) *
           Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) *
           Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')) := by
        calc Nat.gcd (Nat.gcd W_W W_Wbar) G_all
            = Nat.gcd d G₀₀ *
              (Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₀₀ *
               Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₀₁ *
               Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₀₁' *
               Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₁₀ *
               Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₁₀' *
               Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₂₂ *
               Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₂₂') *
              (Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) *
               Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
               Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂')) *
              (Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 1) G₀₀) *
               Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) *
               Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂')) *
              (Nat.gcd ((r_c + 1) * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₀₀) *
               Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) *
               Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')) := by
                rw [h_mul7 (Nat.gcd W_W W_Wbar), (h_365_fl.1 hkc).1, (h_365_fl.1 hkc).2,
                    h_365_fl.2 hkc huc, h01, h01', h10, h10', h00_d1, h22_d1, h22'_d1]
                ring
          _ = _ := by rw [h_d1_all]
      have hd_all : Nat.gcd (Nat.gcd W_W W_Wbar) G_all ∣
          d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3) := by
        rw [h_eq]
        exact Nat.mul_dvd_mul
          (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul
              (Nat.mul_dvd_mul (Nat.gcd_dvd_left d G₀₀)
                (h_dvd_shift W_W (d + 1) G_all))
              (h_dvd_3shift _ _ _ (d + 2) G₀₀ G₂₂ G₂₂' h_mul_diag3))
            (h_dvd_3shift _ _ _ (2 * d + 1) G₀₀ G₂₂ G₂₂' h_mul_diag3))
          (h_dvd_3shift _ _ _ (2 * d + 3) G₀₀ G₂₂ G₂₂' h_mul_diag3)
      exact ⟨h_eq, hd_all⟩
  exact ⟨⟨h_part1_pr, h_part1_fl⟩, h_part2⟩

/-- **Linear Atomic Five-Shift Factorizations and Joint Window Decompositions (Theorem 367)**:
Let $\alpha \ge 1$ be trapped between consecutive convergents $P_2 / Q_2$ and $P_3 / Q_3$, and let
$p < Q_3$ with $Q_2 \nmid p$, $q = \lfloor \alpha p \rfloor$, $p = a b$ ($b > 0$), $q = c d$ ($d > 0$).
1. **Universal Linear Atomic Five-Shift Factorizations**:
   - **Form I ($x + y = M$)**: For any $x, y, M, G : \mathbb{N}$ with $x + y = M$:
     $$\gcd(y + 1, M + 2) = \gcd(x + 1, M + 2) = \gcd(x + 1, y + 1),$$
     $$\gcd(y, 2M + 1) = \gcd(2x + 1, 2M + 1) = \gcd(2x + 1, y), \quad
       \gcd(2y + 1, 2M + 1) = \gcd(x, 2M + 1) = \gcd(x, 2y + 1),$$
     $$\gcd(y + 1, 2M + 3) = \gcd(2x + 1, 2M + 3) = \gcd(2x + 1, y + 1), \quad
       \gcd(2y + 1, 2M + 3) = \gcd(x + 1, 2M + 3) = \gcd(x + 1, 2y + 1),$$
     and
     $$\gcd(\gcd(x(x + 1)(2x + 1), y(y + 1)(2y + 1)), G) =
       \gcd(y, \gcd(M, G)) \cdot
       \gcd(y, \gcd(M + 1, G)) \cdot \gcd(y + 1, \gcd(M + 1, G)) \cdot \gcd(2y + 1, \gcd(M + 1, G)) \cdot
       \gcd(y + 1, \gcd(M + 2, G)) \cdot
       \gcd(y, \gcd(2M + 1, G)) \cdot \gcd(2y + 1, \gcd(2M + 1, G)) \cdot
       \gcd(y + 1, \gcd(2M + 3, G)) \cdot \gcd(2y + 1, \gcd(2M + 3, G)).$$
   - **Form II ($1 \le X, 1 \le Y, X + Y = N$)**: For any $X, Y, N, G : \mathbb{N}$ with $1 \le X$, $1 \le Y$, and $X + Y = N$:
     $$\gcd(2Y - 1, N - 1) = \gcd(2X - 1, N - 1) = \gcd(2X - 1, 2Y - 1), \quad
       \gcd(2Y + 1, N + 1) = \gcd(2X + 1, N + 1) = \gcd(2X + 1, 2Y + 1),$$
     $$\gcd(Y, 2N - 1) = \gcd(2X - 1, 2N - 1) = \gcd(2X - 1, Y), \quad
       \gcd(2Y - 1, 2N - 1) = \gcd(X, 2N - 1) = \gcd(X, 2Y - 1),$$
     $$\gcd(Y, 2N + 1) = \gcd(2X + 1, 2N + 1) = \gcd(2X + 1, Y), \quad
       \gcd(2Y + 1, 2N + 1) = \gcd(X, 2N + 1) = \gcd(X, 2Y + 1),$$
     and
     $$\gcd(\gcd(X(2X - 1)(2X + 1), Y(2Y - 1)(2Y + 1)), G) =
       \gcd(2Y - 1, \gcd(N - 1, G)) \cdot
       \gcd(Y, \gcd(N, G)) \cdot \gcd(2Y - 1, \gcd(N, G)) \cdot \gcd(2Y + 1, \gcd(N, G)) \cdot
       \gcd(2Y + 1, \gcd(N + 1, G)) \cdot
       \gcd(Y, \gcd(2N - 1, G)) \cdot \gcd(2Y - 1, \gcd(2N - 1, G)) \cdot
       \gcd(Y, \gcd(2N + 1, G)) \cdot \gcd(2Y + 1, \gcd(2N + 1, G)).$$
2. **Unconditional Linear Atomic Joint Window Decompositions on $(G_{00}, G_{22}, G_{22}')$**:
   - **Primal $(W_U, W_{\bar{U}})$**:
     - $\gcd(\gcd(W_U, W_{\bar{U}}), G_{00})$ factors into 9 linear atomic factors across $(b, b + 1, b + 2, 2b + 1, 2b + 3)$,
     - $\gcd(\gcd(W_U, W_{\bar{U}}), G_{22})$ factors into 8 linear atomic factors across $(b + 1, b + 2, 2b + 1, 2b + 3)$,
     - For $1 \le t_a$, $\gcd(\gcd(W_U, W_{\bar{U}}), G_{22}')$ factors into 8 linear atomic factors across $(b + 1, b + 2, 2b + 1, 2b + 3)$.
   - **Dual $(W_W, W_{\bar{W}})$**: For $1 \le k_c$:
     - $\gcd(\gcd(W_W, W_{\bar{W}}), G_{00})$ factors into 9 linear atomic factors across $(d, d + 1, d + 2, 2d + 1, 2d + 3)$,
     - $\gcd(\gcd(W_W, W_{\bar{W}}), G_{22})$ factors into 8 linear atomic factors across $(d + 1, d + 2, 2d + 1, 2d + 3)$,
     - For $1 \le u_c$, $\gcd(\gcd(W_W, W_{\bar{W}}), G_{22}')$ factors into 8 linear atomic factors across $(d + 1, d + 2, 2d + 1, 2d + 3)$. -/
theorem three_layer_linear_atomic_five_shift_factorizations_and_joint_window_decompositions_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬(Q₂ ∣ p))
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    let G₀₀ := Nat.gcd p q
    let G₂₂ := Nat.gcd (2 * p - 1) (2 * q + 1)
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let Q_U := (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)
    let S_U := (p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)
    let Q_Ubar := (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)
    let S_Ubar := (p - tbar_a + (tbar_a - p)) *
                  (p - (tbar_a + 1) + ((tbar_a + 1) - p)) *
                  (2 * p - (2 * tbar_a + 1) + ((2 * tbar_a + 1) - 2 * p))
    let Q_W := (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)
    let S_W := (q - u_c + (u_c - q)) *
               (q - (u_c + 1) + ((u_c + 1) - q)) *
               (2 * q - (2 * u_c + 1) + ((2 * u_c + 1) - 2 * q))
    let Q_Wbar := (d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)
    let S_Wbar := (q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)
    let W_U := Nat.gcd Q_U S_U
    let W_Ubar := Nat.gcd Q_Ubar S_Ubar
    let W_W := Nat.gcd Q_W S_W
    let W_Wbar := Nat.gcd Q_Wbar S_Wbar
    q = c * d →
    -- 1. Universal Form I & Form II linear atomic 9-factor 5-shift factorizations
    ((∀ x y M G : ℕ, x + y = M →
       (Nat.gcd (y + 1) (M + 2) = Nat.gcd (x + 1) (M + 2) ∧
        Nat.gcd (y + 1) (M + 2) = Nat.gcd (x + 1) (y + 1)) ∧
       ((Nat.gcd y (2 * M + 1) = Nat.gcd (2 * x + 1) (2 * M + 1) ∧
         Nat.gcd y (2 * M + 1) = Nat.gcd (2 * x + 1) y) ∧
        (Nat.gcd (2 * y + 1) (2 * M + 1) = Nat.gcd x (2 * M + 1) ∧
         Nat.gcd (2 * y + 1) (2 * M + 1) = Nat.gcd x (2 * y + 1))) ∧
       ((Nat.gcd (y + 1) (2 * M + 3) = Nat.gcd (2 * x + 1) (2 * M + 3) ∧
         Nat.gcd (y + 1) (2 * M + 3) = Nat.gcd (2 * x + 1) (y + 1)) ∧
        (Nat.gcd (2 * y + 1) (2 * M + 3) = Nat.gcd (x + 1) (2 * M + 3) ∧
         Nat.gcd (2 * y + 1) (2 * M + 3) = Nat.gcd (x + 1) (2 * y + 1))) ∧
       Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G =
         Nat.gcd y (Nat.gcd M G) *
         (Nat.gcd y (Nat.gcd (M + 1) G) *
          Nat.gcd (y + 1) (Nat.gcd (M + 1) G) *
          Nat.gcd (2 * y + 1) (Nat.gcd (M + 1) G)) *
         Nat.gcd (y + 1) (Nat.gcd (M + 2) G) *
         (Nat.gcd y (Nat.gcd (2 * M + 1) G) *
          Nat.gcd (2 * y + 1) (Nat.gcd (2 * M + 1) G)) *
         (Nat.gcd (y + 1) (Nat.gcd (2 * M + 3) G) *
          Nat.gcd (2 * y + 1) (Nat.gcd (2 * M + 3) G))) ∧
     (∀ X Y N G : ℕ, 1 ≤ X → 1 ≤ Y → X + Y = N →
       ((Nat.gcd (2 * Y - 1) (N - 1) = Nat.gcd (2 * X - 1) (N - 1) ∧
         Nat.gcd (2 * Y - 1) (N - 1) = Nat.gcd (2 * X - 1) (2 * Y - 1)) ∧
        (Nat.gcd (2 * Y + 1) (N + 1) = Nat.gcd (2 * X + 1) (N + 1) ∧
         Nat.gcd (2 * Y + 1) (N + 1) = Nat.gcd (2 * X + 1) (2 * Y + 1))) ∧
       ((Nat.gcd Y (2 * N - 1) = Nat.gcd (2 * X - 1) (2 * N - 1) ∧
         Nat.gcd Y (2 * N - 1) = Nat.gcd (2 * X - 1) Y) ∧
        (Nat.gcd (2 * Y - 1) (2 * N - 1) = Nat.gcd X (2 * N - 1) ∧
         Nat.gcd (2 * Y - 1) (2 * N - 1) = Nat.gcd X (2 * Y - 1))) ∧
       ((Nat.gcd Y (2 * N + 1) = Nat.gcd (2 * X + 1) (2 * N + 1) ∧
         Nat.gcd Y (2 * N + 1) = Nat.gcd (2 * X + 1) Y) ∧
        (Nat.gcd (2 * Y + 1) (2 * N + 1) = Nat.gcd X (2 * N + 1) ∧
         Nat.gcd (2 * Y + 1) (2 * N + 1) = Nat.gcd X (2 * Y + 1))) ∧
       Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G =
         Nat.gcd (2 * Y - 1) (Nat.gcd (N - 1) G) *
         (Nat.gcd Y (Nat.gcd N G) *
          Nat.gcd (2 * Y - 1) (Nat.gcd N G) *
          Nat.gcd (2 * Y + 1) (Nat.gcd N G)) *
         Nat.gcd (2 * Y + 1) (Nat.gcd (N + 1) G) *
         (Nat.gcd Y (Nat.gcd (2 * N - 1) G) *
          Nat.gcd (2 * Y - 1) (Nat.gcd (2 * N - 1) G)) *
         (Nat.gcd Y (Nat.gcd (2 * N + 1) G) *
          Nat.gcd (2 * Y + 1) (Nat.gcd (2 * N + 1) G)))) ∧
    -- 2. Unconditional linear atomic decompositions of joint windows on (G₀₀, G₂₂, G₂₂')
    ((Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ =
        Nat.gcd b G₀₀ *
        (Nat.gcd tbar_a (Nat.gcd (b + 1) G₀₀) *
         Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G₀₀) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) G₀₀)) *
        Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) *
        (Nat.gcd tbar_a (Nat.gcd (2 * b + 1) G₀₀) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (2 * b + 1) G₀₀)) *
        (Nat.gcd (tbar_a + 1) (Nat.gcd (2 * b + 3) G₀₀) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (2 * b + 3) G₀₀)) ∧
      Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂ =
        (Nat.gcd tbar_a (Nat.gcd (b + 1) G₂₂) *
         Nat.gcd (2 * tbar_a - 1) (Nat.gcd (b + 1) G₂₂) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) G₂₂)) *
        Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
        (Nat.gcd tbar_a (Nat.gcd (2 * b + 1) G₂₂) *
         Nat.gcd (2 * tbar_a - 1) (Nat.gcd (2 * b + 1) G₂₂)) *
        (Nat.gcd tbar_a (Nat.gcd (2 * b + 3) G₂₂) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (2 * b + 3) G₂₂)) ∧
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂' =
         (Nat.gcd t_a (Nat.gcd (b + 1) G₂₂') *
          Nat.gcd (2 * t_a - 1) (Nat.gcd (b + 1) G₂₂') *
          Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 1) G₂₂')) *
         Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂') *
         (Nat.gcd t_a (Nat.gcd (2 * b + 1) G₂₂') *
          Nat.gcd (2 * t_a - 1) (Nat.gcd (2 * b + 1) G₂₂')) *
         (Nat.gcd t_a (Nat.gcd (2 * b + 3) G₂₂') *
          Nat.gcd (2 * t_a + 1) (Nat.gcd (2 * b + 3) G₂₂')))) ∧
     ((1 ≤ k_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ =
         Nat.gcd d G₀₀ *
         (Nat.gcd r_c (Nat.gcd (d + 1) G₀₀) *
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G₀₀) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) G₀₀)) *
         Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) *
         (Nat.gcd r_c (Nat.gcd (2 * d + 1) G₀₀) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (2 * d + 1) G₀₀)) *
         (Nat.gcd (r_c + 1) (Nat.gcd (2 * d + 3) G₀₀) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (2 * d + 3) G₀₀)) ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂ =
         (Nat.gcd r_c (Nat.gcd (d + 1) G₂₂) *
          Nat.gcd (2 * r_c - 1) (Nat.gcd (d + 1) G₂₂) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) G₂₂)) *
         Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
         (Nat.gcd r_c (Nat.gcd (2 * d + 1) G₂₂) *
          Nat.gcd (2 * r_c - 1) (Nat.gcd (2 * d + 1) G₂₂)) *
         (Nat.gcd r_c (Nat.gcd (2 * d + 3) G₂₂) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (2 * d + 3) G₂₂))) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂' =
         (Nat.gcd u_c (Nat.gcd (d + 1) G₂₂') *
          Nat.gcd (2 * u_c - 1) (Nat.gcd (d + 1) G₂₂') *
          Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 1) G₂₂')) *
         Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂') *
         (Nat.gcd u_c (Nat.gcd (2 * d + 1) G₂₂') *
          Nat.gcd (2 * u_c - 1) (Nat.gcd (2 * d + 1) G₂₂')) *
         (Nat.gcd u_c (Nat.gcd (2 * d + 3) G₂₂') *
          Nat.gcd (2 * u_c + 1) (Nat.gcd (2 * d + 3) G₂₂'))))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₂₂ G₂₂'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_365 := three_layer_universal_five_shift_target_decomposition_and_joint_window_four_shift_g22_reduction_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_365_I := h_365.1.1
  have h_365_II := h_365.1.2
  have h_365_pr := h_365.2.1
  have h_365_fl := h_365.2.2
  clear h_365
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hrc_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_360 := three_layer_form_two_reflection_and_shifted_divisor_window_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_360_pr_G22 := h_360.1.2.1.1.2
  have h_360_pr_G22' := h_360.1.2.1.2
  have h_360_fl_G22 := h_360.1.2.2.1.2
  have h_360_fl_G22' := h_360.1.2.2.2
  clear h_360
  have h_361 := three_layer_form_one_shifted_reflection_and_full_ensemble_window_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_361_pr_00 := h_361.1.2.1.2.1
  have h_361_fl_00 := h_361.1.2.2.2.1
  clear h_361
  have h_gcd_mul_left : ∀ A B C : ℕ, Nat.Coprime A B →
      Nat.gcd (A * B) C = Nat.gcd A C * Nat.gcd B C := by
    intro A B C hcop
    rw [Nat.gcd_comm (A * B) C, hcop.gcd_mul C, Nat.gcd_comm C A, Nat.gcd_comm C B]
  have h_cop_k_2k1 : ∀ k : ℕ, Nat.Coprime k (2 * k + 1) := by
    intro k
    rw [show 2 * k + 1 = 1 + 2 * k by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right k
  have h_cop_k1_2k1 : ∀ k : ℕ, Nat.Coprime (k + 1) (2 * k + 1) := by
    intro k
    have hc : Nat.Coprime (2 * k + 1) (k + 1) := by
      rw [show 2 * k + 1 = k + (k + 1) by ring, Nat.coprime_add_self_left]
      exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right k)
    exact hc.symm
  have h_cop_k_2k_sub1 : ∀ k : ℕ, 1 ≤ k → Nat.Coprime k (2 * k - 1) := by
    intro k hk
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, show k = (k - 1) + 1 by omega]
    exact h_cop_k1_2k1 (k - 1)
  have h_split_y_2y1 : ∀ y G : ℕ,
      Nat.gcd (y * (2 * y + 1)) G = Nat.gcd y G * Nat.gcd (2 * y + 1) G :=
    fun y G => h_gcd_mul_left y (2 * y + 1) G (h_cop_k_2k1 y)
  have h_split_y1_2y1 : ∀ y G : ℕ,
      Nat.gcd ((y + 1) * (2 * y + 1)) G = Nat.gcd (y + 1) G * Nat.gcd (2 * y + 1) G :=
    fun y G => h_gcd_mul_left (y + 1) (2 * y + 1) G (h_cop_k1_2k1 y)
  have h_split_y_2y_sub1 : ∀ y G : ℕ, 1 ≤ y →
      Nat.gcd (y * (2 * y - 1)) G = Nat.gcd y G * Nat.gcd (2 * y - 1) G :=
    fun y G hy => h_gcd_mul_left y (2 * y - 1) G (h_cop_k_2k_sub1 y hy)
  have h_odd_2k1 : ∀ k : ℕ, Nat.Coprime (2 * k + 1) 2 := by
    intro k
    have h1 : Nat.Coprime 1 2 := Nat.coprime_one_left 2
    rwa [show 2 * k + 1 = 1 + k * 2 by ring, Nat.coprime_add_mul_right_left]
  have h_odd_2k_sub1 : ∀ k : ℕ, 1 ≤ k → Nat.Coprime (2 * k - 1) 2 := by
    intro k hk
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega]
    exact h_odd_2k1 (k - 1)
  have h_formI : ∀ k G : ℕ,
      Nat.gcd (k * (k + 1) * (2 * k + 1)) G =
        Nat.gcd k G * Nat.gcd (k + 1) G * Nat.gcd (2 * k + 1) G := by
    intro k G
    have hc12 : Nat.Coprime k (k + 1) :=
      (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right k)
    have hc13 := h_cop_k_2k1 k
    have hc23 := h_cop_k1_2k1 k
    rw [h_gcd_mul_left (k * (k + 1)) (2 * k + 1) G (hc13.mul_left hc23),
        h_gcd_mul_left k (k + 1) G hc12]
  have h_formII : ∀ X G : ℕ, 1 ≤ X →
      Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) G =
        Nat.gcd X G * Nat.gcd (2 * X - 1) G * Nat.gcd (2 * X + 1) G := by
    intro X G hX
    have hc12 := h_cop_k_2k_sub1 X hX
    have hc13 := h_cop_k_2k1 X
    have hc23 : Nat.Coprime (2 * X - 1) (2 * X + 1) := by
      rw [show 2 * X + 1 = (2 * X - 1) + 2 by omega, Nat.coprime_self_add_right]
      exact h_odd_2k_sub1 X hX
    rw [h_gcd_mul_left (X * (2 * X - 1)) (2 * X + 1) G (hc13.mul_left hc23),
        h_gcd_mul_left X (2 * X - 1) G hc12]
  have h_gcd_drop_two_left : ∀ A B : ℕ, Nat.Coprime B 2 → Nat.gcd (2 * A) B = Nat.gcd A B := by
    intro A B hcop
    rw [Nat.gcd_comm (2 * A) B, Nat.gcd_comm A B]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left B (2 * A)) ?_
      have hc : Nat.Coprime (Nat.gcd B (2 * A)) 2 :=
        hcop.coprime_dvd_left (Nat.gcd_dvd_left B (2 * A))
      exact hc.dvd_of_dvd_mul_left (Nat.gcd_dvd_right B (2 * A))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left B A) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right B A) 2)
  have h_gcd_drop_two_right : ∀ A B : ℕ, Nat.Coprime A 2 → Nat.gcd A (2 * B) = Nat.gcd A B := by
    intro A B hcop
    rw [Nat.gcd_comm A (2 * B), Nat.gcd_comm A B]
    exact h_gcd_drop_two_left B A hcop
  have h_gcd_sum : ∀ u v S : ℕ, u + v = S →
      Nat.gcd v S = Nat.gcd u S ∧ Nat.gcd v S = Nat.gcd u v := by
    intro u v S hS
    have h1 : Nat.gcd u v = Nat.gcd u S := by
      rw [← hS, Nat.add_comm u v, Nat.gcd_add_self_right]
    have h2 : Nat.gcd u v = Nat.gcd v S := by
      rw [← hS, Nat.gcd_comm u v, Nat.gcd_add_self_right]
    exact ⟨h2.symm.trans h1, h2.symm⟩
  -- 1a. Universal Form I linear atomic 9-factor 5-shift factorization
  have h_part1_I : ∀ x y M G : ℕ, x + y = M →
      (Nat.gcd (y + 1) (M + 2) = Nat.gcd (x + 1) (M + 2) ∧
       Nat.gcd (y + 1) (M + 2) = Nat.gcd (x + 1) (y + 1)) ∧
      ((Nat.gcd y (2 * M + 1) = Nat.gcd (2 * x + 1) (2 * M + 1) ∧
        Nat.gcd y (2 * M + 1) = Nat.gcd (2 * x + 1) y) ∧
       (Nat.gcd (2 * y + 1) (2 * M + 1) = Nat.gcd x (2 * M + 1) ∧
        Nat.gcd (2 * y + 1) (2 * M + 1) = Nat.gcd x (2 * y + 1))) ∧
      ((Nat.gcd (y + 1) (2 * M + 3) = Nat.gcd (2 * x + 1) (2 * M + 3) ∧
        Nat.gcd (y + 1) (2 * M + 3) = Nat.gcd (2 * x + 1) (y + 1)) ∧
       (Nat.gcd (2 * y + 1) (2 * M + 3) = Nat.gcd (x + 1) (2 * M + 3) ∧
        Nat.gcd (2 * y + 1) (2 * M + 3) = Nat.gcd (x + 1) (2 * y + 1))) ∧
      Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G =
        Nat.gcd y (Nat.gcd M G) *
        (Nat.gcd y (Nat.gcd (M + 1) G) *
         Nat.gcd (y + 1) (Nat.gcd (M + 1) G) *
         Nat.gcd (2 * y + 1) (Nat.gcd (M + 1) G)) *
        Nat.gcd (y + 1) (Nat.gcd (M + 2) G) *
        (Nat.gcd y (Nat.gcd (2 * M + 1) G) *
         Nat.gcd (2 * y + 1) (Nat.gcd (2 * M + 1) G)) *
        (Nat.gcd (y + 1) (Nat.gcd (2 * M + 3) G) *
         Nat.gcd (2 * y + 1) (Nat.gcd (2 * M + 3) G)) := by
    intro x y M G hxy
    have hM2 := h_gcd_sum (x + 1) (y + 1) (M + 2) (by omega)
    have h_2M1_y : Nat.gcd y (2 * M + 1) = Nat.gcd (2 * x + 1) (2 * M + 1) ∧
        Nat.gcd y (2 * M + 1) = Nat.gcd (2 * x + 1) y := by
      have hs := h_gcd_sum (2 * x + 1) (2 * y) (2 * M + 1) (by omega)
      have hd1 : Nat.gcd (2 * y) (2 * M + 1) = Nat.gcd y (2 * M + 1) :=
        h_gcd_drop_two_left y (2 * M + 1) (h_odd_2k1 M)
      have hd2 : Nat.gcd (2 * x + 1) (2 * y) = Nat.gcd (2 * x + 1) y :=
        h_gcd_drop_two_right (2 * x + 1) y (h_odd_2k1 x)
      exact ⟨hd1.symm.trans hs.1, (hd1.symm.trans hs.2).trans hd2⟩
    have h_2M1_2y1 : Nat.gcd (2 * y + 1) (2 * M + 1) = Nat.gcd x (2 * M + 1) ∧
        Nat.gcd (2 * y + 1) (2 * M + 1) = Nat.gcd x (2 * y + 1) := by
      have hs := h_gcd_sum (2 * x) (2 * y + 1) (2 * M + 1) (by omega)
      have hd1 : Nat.gcd (2 * x) (2 * M + 1) = Nat.gcd x (2 * M + 1) :=
        h_gcd_drop_two_left x (2 * M + 1) (h_odd_2k1 M)
      have hd2 : Nat.gcd (2 * x) (2 * y + 1) = Nat.gcd x (2 * y + 1) :=
        h_gcd_drop_two_left x (2 * y + 1) (h_odd_2k1 y)
      exact ⟨hs.1.trans hd1, hs.2.trans hd2⟩
    have h_2M3_y1 : Nat.gcd (y + 1) (2 * M + 3) = Nat.gcd (2 * x + 1) (2 * M + 3) ∧
        Nat.gcd (y + 1) (2 * M + 3) = Nat.gcd (2 * x + 1) (y + 1) := by
      have hs := h_gcd_sum (2 * x + 1) (2 * (y + 1)) (2 * M + 3) (by omega)
      have h_odd_2M3 : Nat.Coprime (2 * M + 3) 2 := by
        rw [show 2 * M + 3 = 2 * (M + 1) + 1 by ring]
        exact h_odd_2k1 (M + 1)
      have hd1 : Nat.gcd (2 * (y + 1)) (2 * M + 3) = Nat.gcd (y + 1) (2 * M + 3) :=
        h_gcd_drop_two_left (y + 1) (2 * M + 3) h_odd_2M3
      have hd2 : Nat.gcd (2 * x + 1) (2 * (y + 1)) = Nat.gcd (2 * x + 1) (y + 1) :=
        h_gcd_drop_two_right (2 * x + 1) (y + 1) (h_odd_2k1 x)
      exact ⟨hd1.symm.trans hs.1, (hd1.symm.trans hs.2).trans hd2⟩
    have h_2M3_2y1 : Nat.gcd (2 * y + 1) (2 * M + 3) = Nat.gcd (x + 1) (2 * M + 3) ∧
        Nat.gcd (2 * y + 1) (2 * M + 3) = Nat.gcd (x + 1) (2 * y + 1) := by
      have hs := h_gcd_sum (2 * (x + 1)) (2 * y + 1) (2 * M + 3) (by omega)
      have h_odd_2M3 : Nat.Coprime (2 * M + 3) 2 := by
        rw [show 2 * M + 3 = 2 * (M + 1) + 1 by ring]
        exact h_odd_2k1 (M + 1)
      have hd1 : Nat.gcd (2 * (x + 1)) (2 * M + 3) = Nat.gcd (x + 1) (2 * M + 3) :=
        h_gcd_drop_two_left (x + 1) (2 * M + 3) h_odd_2M3
      have hd2 : Nat.gcd (2 * (x + 1)) (2 * y + 1) = Nat.gcd (x + 1) (2 * y + 1) :=
        h_gcd_drop_two_left (x + 1) (2 * y + 1) (h_odd_2k1 y)
      exact ⟨hs.1.trans hd1, hs.2.trans hd2⟩
    have h_eq : Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G =
        Nat.gcd y (Nat.gcd M G) *
        (Nat.gcd y (Nat.gcd (M + 1) G) *
         Nat.gcd (y + 1) (Nat.gcd (M + 1) G) *
         Nat.gcd (2 * y + 1) (Nat.gcd (M + 1) G)) *
        Nat.gcd (y + 1) (Nat.gcd (M + 2) G) *
        (Nat.gcd y (Nat.gcd (2 * M + 1) G) *
         Nat.gcd (2 * y + 1) (Nat.gcd (2 * M + 1) G)) *
        (Nat.gcd (y + 1) (Nat.gcd (2 * M + 3) G) *
         Nat.gcd (2 * y + 1) (Nat.gcd (2 * M + 3) G)) := by
      rw [(h_365_I x y M G hxy).1, h_formI y (Nat.gcd (M + 1) G),
          h_split_y_2y1 y (Nat.gcd (2 * M + 1) G),
          h_split_y1_2y1 y (Nat.gcd (2 * M + 3) G)]
    exact ⟨hM2, ⟨h_2M1_y, h_2M1_2y1⟩, ⟨h_2M3_y1, h_2M3_2y1⟩, h_eq⟩
  -- 1b. Universal Form II linear atomic 9-factor 5-shift factorization
  have h_part1_II : ∀ X Y N G : ℕ, 1 ≤ X → 1 ≤ Y → X + Y = N →
      ((Nat.gcd (2 * Y - 1) (N - 1) = Nat.gcd (2 * X - 1) (N - 1) ∧
        Nat.gcd (2 * Y - 1) (N - 1) = Nat.gcd (2 * X - 1) (2 * Y - 1)) ∧
       (Nat.gcd (2 * Y + 1) (N + 1) = Nat.gcd (2 * X + 1) (N + 1) ∧
        Nat.gcd (2 * Y + 1) (N + 1) = Nat.gcd (2 * X + 1) (2 * Y + 1))) ∧
      ((Nat.gcd Y (2 * N - 1) = Nat.gcd (2 * X - 1) (2 * N - 1) ∧
        Nat.gcd Y (2 * N - 1) = Nat.gcd (2 * X - 1) Y) ∧
       (Nat.gcd (2 * Y - 1) (2 * N - 1) = Nat.gcd X (2 * N - 1) ∧
        Nat.gcd (2 * Y - 1) (2 * N - 1) = Nat.gcd X (2 * Y - 1))) ∧
      ((Nat.gcd Y (2 * N + 1) = Nat.gcd (2 * X + 1) (2 * N + 1) ∧
        Nat.gcd Y (2 * N + 1) = Nat.gcd (2 * X + 1) Y) ∧
       (Nat.gcd (2 * Y + 1) (2 * N + 1) = Nat.gcd X (2 * N + 1) ∧
        Nat.gcd (2 * Y + 1) (2 * N + 1) = Nat.gcd X (2 * Y + 1))) ∧
      Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G =
        Nat.gcd (2 * Y - 1) (Nat.gcd (N - 1) G) *
        (Nat.gcd Y (Nat.gcd N G) *
         Nat.gcd (2 * Y - 1) (Nat.gcd N G) *
         Nat.gcd (2 * Y + 1) (Nat.gcd N G)) *
        Nat.gcd (2 * Y + 1) (Nat.gcd (N + 1) G) *
        (Nat.gcd Y (Nat.gcd (2 * N - 1) G) *
         Nat.gcd (2 * Y - 1) (Nat.gcd (2 * N - 1) G)) *
        (Nat.gcd Y (Nat.gcd (2 * N + 1) G) *
         Nat.gcd (2 * Y + 1) (Nat.gcd (2 * N + 1) G)) := by
    intro X Y N G hX hY hXY
    have hN : 1 ≤ N := by omega
    have hN_sub1 : Nat.gcd (2 * Y - 1) (N - 1) = Nat.gcd (2 * X - 1) (N - 1) ∧
        Nat.gcd (2 * Y - 1) (N - 1) = Nat.gcd (2 * X - 1) (2 * Y - 1) := by
      have hs := h_gcd_sum (2 * X - 1) (2 * Y - 1) (2 * (N - 1)) (by omega)
      have hd1 : Nat.gcd (2 * Y - 1) (2 * (N - 1)) = Nat.gcd (2 * Y - 1) (N - 1) :=
        h_gcd_drop_two_right (2 * Y - 1) (N - 1) (h_odd_2k_sub1 Y hY)
      have hd2 : Nat.gcd (2 * X - 1) (2 * (N - 1)) = Nat.gcd (2 * X - 1) (N - 1) :=
        h_gcd_drop_two_right (2 * X - 1) (N - 1) (h_odd_2k_sub1 X hX)
      exact ⟨(hd1.symm.trans hs.1).trans hd2, hd1.symm.trans hs.2⟩
    have hN_add1 : Nat.gcd (2 * Y + 1) (N + 1) = Nat.gcd (2 * X + 1) (N + 1) ∧
        Nat.gcd (2 * Y + 1) (N + 1) = Nat.gcd (2 * X + 1) (2 * Y + 1) := by
      have hs := h_gcd_sum (2 * X + 1) (2 * Y + 1) (2 * (N + 1)) (by omega)
      have hd1 : Nat.gcd (2 * Y + 1) (2 * (N + 1)) = Nat.gcd (2 * Y + 1) (N + 1) :=
        h_gcd_drop_two_right (2 * Y + 1) (N + 1) (h_odd_2k1 Y)
      have hd2 : Nat.gcd (2 * X + 1) (2 * (N + 1)) = Nat.gcd (2 * X + 1) (N + 1) :=
        h_gcd_drop_two_right (2 * X + 1) (N + 1) (h_odd_2k1 X)
      exact ⟨(hd1.symm.trans hs.1).trans hd2, hd1.symm.trans hs.2⟩
    have h_2N_sub1_Y : Nat.gcd Y (2 * N - 1) = Nat.gcd (2 * X - 1) (2 * N - 1) ∧
        Nat.gcd Y (2 * N - 1) = Nat.gcd (2 * X - 1) Y := by
      have hs := h_gcd_sum (2 * X - 1) (2 * Y) (2 * N - 1) (by omega)
      have hd1 : Nat.gcd (2 * Y) (2 * N - 1) = Nat.gcd Y (2 * N - 1) :=
        h_gcd_drop_two_left Y (2 * N - 1) (h_odd_2k_sub1 N hN)
      have hd2 : Nat.gcd (2 * X - 1) (2 * Y) = Nat.gcd (2 * X - 1) Y :=
        h_gcd_drop_two_right (2 * X - 1) Y (h_odd_2k_sub1 X hX)
      exact ⟨hd1.symm.trans hs.1, (hd1.symm.trans hs.2).trans hd2⟩
    have h_2N_sub1_2Y : Nat.gcd (2 * Y - 1) (2 * N - 1) = Nat.gcd X (2 * N - 1) ∧
        Nat.gcd (2 * Y - 1) (2 * N - 1) = Nat.gcd X (2 * Y - 1) := by
      have hs := h_gcd_sum (2 * X) (2 * Y - 1) (2 * N - 1) (by omega)
      have hd1 : Nat.gcd (2 * X) (2 * N - 1) = Nat.gcd X (2 * N - 1) :=
        h_gcd_drop_two_left X (2 * N - 1) (h_odd_2k_sub1 N hN)
      have hd2 : Nat.gcd (2 * X) (2 * Y - 1) = Nat.gcd X (2 * Y - 1) :=
        h_gcd_drop_two_left X (2 * Y - 1) (h_odd_2k_sub1 Y hY)
      exact ⟨hs.1.trans hd1, hs.2.trans hd2⟩
    have h_2N1_Y : Nat.gcd Y (2 * N + 1) = Nat.gcd (2 * X + 1) (2 * N + 1) ∧
        Nat.gcd Y (2 * N + 1) = Nat.gcd (2 * X + 1) Y := by
      have hs := h_gcd_sum (2 * X + 1) (2 * Y) (2 * N + 1) (by omega)
      have hd1 : Nat.gcd (2 * Y) (2 * N + 1) = Nat.gcd Y (2 * N + 1) :=
        h_gcd_drop_two_left Y (2 * N + 1) (h_odd_2k1 N)
      have hd2 : Nat.gcd (2 * X + 1) (2 * Y) = Nat.gcd (2 * X + 1) Y :=
        h_gcd_drop_two_right (2 * X + 1) Y (h_odd_2k1 X)
      exact ⟨hd1.symm.trans hs.1, (hd1.symm.trans hs.2).trans hd2⟩
    have h_2N1_2Y1 : Nat.gcd (2 * Y + 1) (2 * N + 1) = Nat.gcd X (2 * N + 1) ∧
        Nat.gcd (2 * Y + 1) (2 * N + 1) = Nat.gcd X (2 * Y + 1) := by
      have hs := h_gcd_sum (2 * X) (2 * Y + 1) (2 * N + 1) (by omega)
      have hd1 : Nat.gcd (2 * X) (2 * N + 1) = Nat.gcd X (2 * N + 1) :=
        h_gcd_drop_two_left X (2 * N + 1) (h_odd_2k1 N)
      have hd2 : Nat.gcd (2 * X) (2 * Y + 1) = Nat.gcd X (2 * Y + 1) :=
        h_gcd_drop_two_left X (2 * Y + 1) (h_odd_2k1 Y)
      exact ⟨hs.1.trans hd1, hs.2.trans hd2⟩
    have h_eq : Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G =
        Nat.gcd (2 * Y - 1) (Nat.gcd (N - 1) G) *
        (Nat.gcd Y (Nat.gcd N G) *
         Nat.gcd (2 * Y - 1) (Nat.gcd N G) *
         Nat.gcd (2 * Y + 1) (Nat.gcd N G)) *
        Nat.gcd (2 * Y + 1) (Nat.gcd (N + 1) G) *
        (Nat.gcd Y (Nat.gcd (2 * N - 1) G) *
         Nat.gcd (2 * Y - 1) (Nat.gcd (2 * N - 1) G)) *
        (Nat.gcd Y (Nat.gcd (2 * N + 1) G) *
         Nat.gcd (2 * Y + 1) (Nat.gcd (2 * N + 1) G)) := by
      rw [(h_365_II X Y N G hX hY hXY).1, h_formII Y (Nat.gcd N G) hY,
          h_split_y_2y_sub1 Y (Nat.gcd (2 * N - 1) G) hY,
          h_split_y_2y1 Y (Nat.gcd (2 * N + 1) G)]
    exact ⟨⟨hN_sub1, hN_add1⟩, ⟨h_2N_sub1_Y, h_2N_sub1_2Y⟩, ⟨h_2N1_Y, h_2N1_2Y1⟩, h_eq⟩
  -- 2. Unconditional linear atomic decompositions of joint windows on (G₀₀, G₂₂, G₂₂')
  have h_part2_pr :
      Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ =
        Nat.gcd b G₀₀ *
        (Nat.gcd tbar_a (Nat.gcd (b + 1) G₀₀) *
         Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G₀₀) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) G₀₀)) *
        Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) *
        (Nat.gcd tbar_a (Nat.gcd (2 * b + 1) G₀₀) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (2 * b + 1) G₀₀)) *
        (Nat.gcd (tbar_a + 1) (Nat.gcd (2 * b + 3) G₀₀) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (2 * b + 3) G₀₀)) ∧
      Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂ =
        (Nat.gcd tbar_a (Nat.gcd (b + 1) G₂₂) *
         Nat.gcd (2 * tbar_a - 1) (Nat.gcd (b + 1) G₂₂) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) G₂₂)) *
        Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
        (Nat.gcd tbar_a (Nat.gcd (2 * b + 1) G₂₂) *
         Nat.gcd (2 * tbar_a - 1) (Nat.gcd (2 * b + 1) G₂₂)) *
        (Nat.gcd tbar_a (Nat.gcd (2 * b + 3) G₂₂) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (2 * b + 3) G₂₂)) ∧
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂' =
         (Nat.gcd t_a (Nat.gcd (b + 1) G₂₂') *
          Nat.gcd (2 * t_a - 1) (Nat.gcd (b + 1) G₂₂') *
          Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 1) G₂₂')) *
         Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂') *
         (Nat.gcd t_a (Nat.gcd (2 * b + 1) G₂₂') *
          Nat.gcd (2 * t_a - 1) (Nat.gcd (2 * b + 1) G₂₂')) *
         (Nat.gcd t_a (Nat.gcd (2 * b + 3) G₂₂') *
          Nat.gcd (2 * t_a + 1) (Nat.gcd (2 * b + 3) G₂₂'))) := by
    refine ⟨?_, ?_, fun hta => ?_⟩
    · rw [h_365_pr.1, h_361_pr_00.1, h_formI tbar_a (Nat.gcd (b + 1) G₀₀),
          h_split_y_2y1 tbar_a (Nat.gcd (2 * b + 1) G₀₀),
          h_split_y1_2y1 tbar_a (Nat.gcd (2 * b + 3) G₀₀)]
    · rw [h_365_pr.2.1, h_360_pr_G22.1, h_formII tbar_a (Nat.gcd (b + 1) G₂₂) htbar_pos,
          h_split_y_2y_sub1 tbar_a (Nat.gcd (2 * b + 1) G₂₂) htbar_pos,
          h_split_y_2y1 tbar_a (Nat.gcd (2 * b + 3) G₂₂)]
    · rw [h_365_pr.2.2 hta, (h_360_pr_G22' hta).2.1.1, h_formII t_a (Nat.gcd (b + 1) G₂₂') hta,
          h_split_y_2y_sub1 t_a (Nat.gcd (2 * b + 1) G₂₂') hta,
          h_split_y_2y1 t_a (Nat.gcd (2 * b + 3) G₂₂')]
  have h_part2_fl :
      (1 ≤ k_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ =
         Nat.gcd d G₀₀ *
         (Nat.gcd r_c (Nat.gcd (d + 1) G₀₀) *
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G₀₀) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) G₀₀)) *
         Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) *
         (Nat.gcd r_c (Nat.gcd (2 * d + 1) G₀₀) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (2 * d + 1) G₀₀)) *
         (Nat.gcd (r_c + 1) (Nat.gcd (2 * d + 3) G₀₀) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (2 * d + 3) G₀₀)) ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂ =
         (Nat.gcd r_c (Nat.gcd (d + 1) G₂₂) *
          Nat.gcd (2 * r_c - 1) (Nat.gcd (d + 1) G₂₂) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) G₂₂)) *
         Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
         (Nat.gcd r_c (Nat.gcd (2 * d + 1) G₂₂) *
          Nat.gcd (2 * r_c - 1) (Nat.gcd (2 * d + 1) G₂₂)) *
         (Nat.gcd r_c (Nat.gcd (2 * d + 3) G₂₂) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (2 * d + 3) G₂₂))) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂' =
         (Nat.gcd u_c (Nat.gcd (d + 1) G₂₂') *
          Nat.gcd (2 * u_c - 1) (Nat.gcd (d + 1) G₂₂') *
          Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 1) G₂₂')) *
         Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂') *
         (Nat.gcd u_c (Nat.gcd (2 * d + 1) G₂₂') *
          Nat.gcd (2 * u_c - 1) (Nat.gcd (2 * d + 1) G₂₂')) *
         (Nat.gcd u_c (Nat.gcd (2 * d + 3) G₂₂') *
          Nat.gcd (2 * u_c + 1) (Nat.gcd (2 * d + 3) G₂₂'))) := by
    refine ⟨fun hkc => ⟨?_, ?_⟩, fun hkc huc => ?_⟩
    · rw [(h_365_fl.1 hkc).1, (h_361_fl_00 hkc).1.1, h_formI r_c (Nat.gcd (d + 1) G₀₀),
          h_split_y_2y1 r_c (Nat.gcd (2 * d + 1) G₀₀),
          h_split_y1_2y1 r_c (Nat.gcd (2 * d + 3) G₀₀)]
    · rw [(h_365_fl.1 hkc).2, (h_360_fl_G22 hkc).1, h_formII r_c (Nat.gcd (d + 1) G₂₂) hrc_pos,
          h_split_y_2y_sub1 r_c (Nat.gcd (2 * d + 1) G₂₂) hrc_pos,
          h_split_y_2y1 r_c (Nat.gcd (2 * d + 3) G₂₂)]
    · rw [h_365_fl.2 hkc huc, ((h_360_fl_G22' huc).2 hkc).1.1, h_formII u_c (Nat.gcd (d + 1) G₂₂') huc,
          h_split_y_2y_sub1 u_c (Nat.gcd (2 * d + 1) G₂₂') huc,
          h_split_y_2y1 u_c (Nat.gcd (2 * d + 3) G₂₂')]
  exact ⟨⟨h_part1_I, h_part1_II⟩, ⟨h_part2_pr, h_part2_fl⟩⟩

/-- **Outer-Shift Cross-Remainder Equivalences and Pure Cross-Remainder Grid Ensemble (Theorem 368)**:
Let $\alpha \ge 1$ be trapped between consecutive convergents $P_2 / Q_2$ and $P_3 / Q_3$, and let
$p < Q_3$ with $Q_2 \nmid p$, $q = \lfloor \alpha p \rfloor$, $p = a b$ ($b > 0$), $q = c d$ ($d > 0$).
1. **Unconditional Outer-Shift ($b, b + 2, 2b + 1, 2b + 3$ and $d, d + 2, 2d + 1, 2d + 3$) Cross-Remainder Equivalences**:
   - **Primal $(t_a, \bar{t}_a, b)$**:
     - Shift $b$: $\gcd(\bar{t}_a, b) = \gcd(t_a, b) = \gcd(t_a, \bar{t}_a)$ and $\gcd(b, G_{00}) = \gcd(\gcd(t_a, \bar{t}_a), G_{00})$.
     - Shift $b + 2$:
       $$\gcd(\bar{t}_a + 1, b + 2) = \gcd(t_a + 1, b + 2) = \gcd(t_a + 1, \bar{t}_a + 1),$$
       $$\gcd(2\bar{t}_a + 1, b + 2) = \gcd(2t_a + 3, b + 2) = \gcd(2t_a + 3, 2\bar{t}_a + 1),$$
       and for $1 \le t_a$:
       $$\gcd(2t_a + 1, b + 2) = \gcd(2\bar{t}_a + 3, b + 2) = \gcd(2t_a + 1, 2\bar{t}_a + 3).$$
     - Shift $2b + 1$:
       $$\gcd(\bar{t}_a, 2b + 1) = \gcd(2t_a + 1, 2b + 1) = \gcd(2t_a + 1, \bar{t}_a),$$
       $$\gcd(2\bar{t}_a + 1, 2b + 1) = \gcd(t_a, 2b + 1) = \gcd(t_a, 2\bar{t}_a + 1),$$
       $$\gcd(2\bar{t}_a - 1, 2b + 1) = \gcd(t_a + 1, 2b + 1) = \gcd(t_a + 1, 2\bar{t}_a - 1),$$
       and for $1 \le t_a$:
       $$\gcd(2t_a - 1, 2b + 1) = \gcd(\bar{t}_a + 1, 2b + 1) = \gcd(2t_a - 1, \bar{t}_a + 1).$$
     - Shift $2b + 3$:
       $$\gcd(\bar{t}_a + 1, 2b + 3) = \gcd(2t_a + 1, 2b + 3) = \gcd(2t_a + 1, \bar{t}_a + 1),$$
       $$\gcd(2\bar{t}_a + 1, 2b + 3) = \gcd(t_a + 1, 2b + 3) = \gcd(t_a + 1, 2\bar{t}_a + 1),$$
       $$\gcd(\bar{t}_a, 2b + 3) = \gcd(2t_a + 3, 2b + 3) = \gcd(2t_a + 3, \bar{t}_a),$$
       and for $1 \le t_a$:
       $$\gcd(t_a, 2b + 3) = \gcd(2\bar{t}_a + 3, 2b + 3) = \gcd(t_a, 2\bar{t}_a + 3).$$
   - **Dual $(u_c, r_c, d)$**: The exact dual identities hold across $(d, d + 2, 2d + 1, 2d + 3)$.
2. **Unconditional Pure Cross-Remainder Grid Ensemble for $\gcd(W_U, W_{\bar{U}})$ and $\gcd(W_W, W_{\bar{W}})$**:
   Every shifted-divisor factor in Theorem 367 Part 2 collapses to a pure cross-remainder GCD
   $\gcd(\gcd(u, v), G)$ on $G \in \{G_{00}, G_{22}, G_{22}'\}$, completely eliminating $b$ and $d$. -/
theorem three_layer_outer_shift_cross_remainder_equivalences_and_pure_grid_ensemble_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬(Q₂ ∣ p))
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    let G₀₀ := Nat.gcd p q
    let G₂₂ := Nat.gcd (2 * p - 1) (2 * q + 1)
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let Q_U := (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)
    let S_U := (p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)
    let Q_Ubar := (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)
    let S_Ubar := (p - tbar_a + (tbar_a - p)) *
                  (p - (tbar_a + 1) + ((tbar_a + 1) - p)) *
                  (2 * p - (2 * tbar_a + 1) + ((2 * tbar_a + 1) - 2 * p))
    let Q_W := (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)
    let S_W := (q - u_c + (u_c - q)) *
               (q - (u_c + 1) + ((u_c + 1) - q)) *
               (2 * q - (2 * u_c + 1) + ((2 * u_c + 1) - 2 * q))
    let Q_Wbar := (d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)
    let S_Wbar := (q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)
    let W_U := Nat.gcd Q_U S_U
    let W_Ubar := Nat.gcd Q_Ubar S_Ubar
    let W_W := Nat.gcd Q_W S_W
    let W_Wbar := Nat.gcd Q_Wbar S_Wbar
    q = c * d →
    -- 1. Unconditional outer-shift cross-remainder equivalences
    ((((Nat.gcd tbar_a b = Nat.gcd t_a b ∧
        Nat.gcd tbar_a b = Nat.gcd t_a tbar_a ∧
        Nat.gcd b G₀₀ = Nat.gcd (Nat.gcd t_a tbar_a) G₀₀) ∧
       (Nat.gcd (tbar_a + 1) (b + 2) = Nat.gcd (t_a + 1) (b + 2) ∧
        Nat.gcd (tbar_a + 1) (b + 2) = Nat.gcd (t_a + 1) (tbar_a + 1) ∧
        Nat.gcd (2 * tbar_a + 1) (b + 2) = Nat.gcd (2 * t_a + 3) (b + 2) ∧
        Nat.gcd (2 * tbar_a + 1) (b + 2) = Nat.gcd (2 * t_a + 3) (2 * tbar_a + 1) ∧
        (1 ≤ t_a →
         Nat.gcd (2 * t_a + 1) (b + 2) = Nat.gcd (2 * tbar_a + 3) (b + 2) ∧
         Nat.gcd (2 * t_a + 1) (b + 2) = Nat.gcd (2 * t_a + 1) (2 * tbar_a + 3))) ∧
       (Nat.gcd tbar_a (2 * b + 1) = Nat.gcd (2 * t_a + 1) (2 * b + 1) ∧
        Nat.gcd tbar_a (2 * b + 1) = Nat.gcd (2 * t_a + 1) tbar_a ∧
        Nat.gcd (2 * tbar_a + 1) (2 * b + 1) = Nat.gcd t_a (2 * b + 1) ∧
        Nat.gcd (2 * tbar_a + 1) (2 * b + 1) = Nat.gcd t_a (2 * tbar_a + 1) ∧
        Nat.gcd (2 * tbar_a - 1) (2 * b + 1) = Nat.gcd (t_a + 1) (2 * b + 1) ∧
        Nat.gcd (2 * tbar_a - 1) (2 * b + 1) = Nat.gcd (t_a + 1) (2 * tbar_a - 1) ∧
        (1 ≤ t_a →
         Nat.gcd (2 * t_a - 1) (2 * b + 1) = Nat.gcd (tbar_a + 1) (2 * b + 1) ∧
         Nat.gcd (2 * t_a - 1) (2 * b + 1) = Nat.gcd (2 * t_a - 1) (tbar_a + 1))) ∧
       (Nat.gcd (tbar_a + 1) (2 * b + 3) = Nat.gcd (2 * t_a + 1) (2 * b + 3) ∧
        Nat.gcd (tbar_a + 1) (2 * b + 3) = Nat.gcd (2 * t_a + 1) (tbar_a + 1) ∧
        Nat.gcd (2 * tbar_a + 1) (2 * b + 3) = Nat.gcd (t_a + 1) (2 * b + 3) ∧
        Nat.gcd (2 * tbar_a + 1) (2 * b + 3) = Nat.gcd (t_a + 1) (2 * tbar_a + 1) ∧
        Nat.gcd tbar_a (2 * b + 3) = Nat.gcd (2 * t_a + 3) (2 * b + 3) ∧
        Nat.gcd tbar_a (2 * b + 3) = Nat.gcd (2 * t_a + 3) tbar_a ∧
        (1 ≤ t_a →
         Nat.gcd t_a (2 * b + 3) = Nat.gcd (2 * tbar_a + 3) (2 * b + 3) ∧
         Nat.gcd t_a (2 * b + 3) = Nat.gcd t_a (2 * tbar_a + 3))))) ∧
     (((Nat.gcd r_c d = Nat.gcd u_c d ∧
        Nat.gcd r_c d = Nat.gcd u_c r_c ∧
        Nat.gcd d G₀₀ = Nat.gcd (Nat.gcd u_c r_c) G₀₀) ∧
       (Nat.gcd (r_c + 1) (d + 2) = Nat.gcd (u_c + 1) (d + 2) ∧
        Nat.gcd (r_c + 1) (d + 2) = Nat.gcd (u_c + 1) (r_c + 1) ∧
        Nat.gcd (2 * r_c + 1) (d + 2) = Nat.gcd (2 * u_c + 3) (d + 2) ∧
        Nat.gcd (2 * r_c + 1) (d + 2) = Nat.gcd (2 * u_c + 3) (2 * r_c + 1) ∧
        (1 ≤ u_c →
         Nat.gcd (2 * u_c + 1) (d + 2) = Nat.gcd (2 * r_c + 3) (d + 2) ∧
         Nat.gcd (2 * u_c + 1) (d + 2) = Nat.gcd (2 * u_c + 1) (2 * r_c + 3))) ∧
       (Nat.gcd r_c (2 * d + 1) = Nat.gcd (2 * u_c + 1) (2 * d + 1) ∧
        Nat.gcd r_c (2 * d + 1) = Nat.gcd (2 * u_c + 1) r_c ∧
        Nat.gcd (2 * r_c + 1) (2 * d + 1) = Nat.gcd u_c (2 * d + 1) ∧
        Nat.gcd (2 * r_c + 1) (2 * d + 1) = Nat.gcd u_c (2 * r_c + 1) ∧
        Nat.gcd (2 * r_c - 1) (2 * d + 1) = Nat.gcd (u_c + 1) (2 * d + 1) ∧
        Nat.gcd (2 * r_c - 1) (2 * d + 1) = Nat.gcd (u_c + 1) (2 * r_c - 1) ∧
        (1 ≤ u_c →
         Nat.gcd (2 * u_c - 1) (2 * d + 1) = Nat.gcd (r_c + 1) (2 * d + 1) ∧
         Nat.gcd (2 * u_c - 1) (2 * d + 1) = Nat.gcd (2 * u_c - 1) (r_c + 1))) ∧
       (Nat.gcd (r_c + 1) (2 * d + 3) = Nat.gcd (2 * u_c + 1) (2 * d + 3) ∧
        Nat.gcd (r_c + 1) (2 * d + 3) = Nat.gcd (2 * u_c + 1) (r_c + 1) ∧
        Nat.gcd (2 * r_c + 1) (2 * d + 3) = Nat.gcd (u_c + 1) (2 * d + 3) ∧
        Nat.gcd (2 * r_c + 1) (2 * d + 3) = Nat.gcd (u_c + 1) (2 * r_c + 1) ∧
        Nat.gcd r_c (2 * d + 3) = Nat.gcd (2 * u_c + 3) (2 * d + 3) ∧
        Nat.gcd r_c (2 * d + 3) = Nat.gcd (2 * u_c + 3) r_c ∧
        (1 ≤ u_c →
         Nat.gcd u_c (2 * d + 3) = Nat.gcd (2 * r_c + 3) (2 * d + 3) ∧
         Nat.gcd u_c (2 * d + 3) = Nat.gcd u_c (2 * r_c + 3)))))) ∧
    -- 2. Pure cross-remainder grid ensemble for gcd(W_U, W_Ubar) and gcd(W_W, W_Wbar)
    ((Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ =
        Nat.gcd (Nat.gcd t_a tbar_a) G₀₀ *
        (Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G₀₀ *
         Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G₀₀ *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) G₀₀) *
        Nat.gcd (Nat.gcd (t_a + 1) (tbar_a + 1)) G₀₀ *
        (Nat.gcd (Nat.gcd (2 * t_a + 1) tbar_a) G₀₀ *
         Nat.gcd (Nat.gcd t_a (2 * tbar_a + 1)) G₀₀) *
        (Nat.gcd (Nat.gcd (2 * t_a + 1) (tbar_a + 1)) G₀₀ *
         Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a + 1)) G₀₀) ∧
      Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂ =
        (Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) G₂₂) *
        Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a + 1)) G₂₂ *
        (Nat.gcd (Nat.gcd (2 * t_a + 1) tbar_a) G₂₂ *
         Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a - 1)) G₂₂) *
        (Nat.gcd (Nat.gcd (2 * t_a + 3) tbar_a) G₂₂ *
         Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a + 1)) G₂₂) ∧
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂' =
         (Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) G₂₂') *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 3)) G₂₂' *
         (Nat.gcd (Nat.gcd t_a (2 * tbar_a + 1)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * t_a - 1) (tbar_a + 1)) G₂₂') *
         (Nat.gcd (Nat.gcd t_a (2 * tbar_a + 3)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * t_a + 1) (tbar_a + 1)) G₂₂'))) ∧
     ((1 ≤ k_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ =
         Nat.gcd (Nat.gcd u_c r_c) G₀₀ *
         (Nat.gcd (Nat.gcd (u_c + 1) r_c) G₀₀ *
          Nat.gcd (Nat.gcd u_c (r_c + 1)) G₀₀ *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) G₀₀) *
         Nat.gcd (Nat.gcd (u_c + 1) (r_c + 1)) G₀₀ *
         (Nat.gcd (Nat.gcd (2 * u_c + 1) r_c) G₀₀ *
          Nat.gcd (Nat.gcd u_c (2 * r_c + 1)) G₀₀) *
         (Nat.gcd (Nat.gcd (2 * u_c + 1) (r_c + 1)) G₀₀ *
          Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c + 1)) G₀₀) ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂ =
         (Nat.gcd (Nat.gcd (u_c + 1) r_c) G₂₂ *
          Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) G₂₂) *
         Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c + 1)) G₂₂ *
         (Nat.gcd (Nat.gcd (2 * u_c + 1) r_c) G₂₂ *
          Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c - 1)) G₂₂) *
         (Nat.gcd (Nat.gcd (2 * u_c + 3) r_c) G₂₂ *
          Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c + 1)) G₂₂)) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂' =
         (Nat.gcd (Nat.gcd u_c (r_c + 1)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) G₂₂') *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 3)) G₂₂' *
         (Nat.gcd (Nat.gcd u_c (2 * r_c + 1)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * u_c - 1) (r_c + 1)) G₂₂') *
         (Nat.gcd (Nat.gcd u_c (2 * r_c + 3)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (r_c + 1)) G₂₂')))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₂₂ G₂₂'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_add : t_a + tbar_a = b := h_diag.1.1.1
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  have hrc_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_uc_add : u_c + r_c = d := (Nat.add_comm u_c r_c).trans h_rc_uc
  have h_341 := three_layer_complementary_window_divisor_congruences_and_fourfold_cross_domain_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_bq : Nat.gcd tbar_a b = Nat.gcd b q := h_341.1.1.1.1
  have h_rc_pd : Nat.gcd r_c d = Nat.gcd p d := h_341.1.2.1.1
  clear h_341
  have h_363 := three_layer_consecutive_odd_triple_reflection_and_cross_remainder_atomic_factorization_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_363_pr := h_363.1.2.1
  have h_363_fl := h_363.1.2.2
  clear h_363
  have h_367 := three_layer_linear_atomic_five_shift_factorizations_and_joint_window_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_367_I := h_367.1.1
  have h_367_II := h_367.1.2
  have h_367_pr := h_367.2.1
  have h_367_fl := h_367.2.2
  clear h_367
  have h_gcd_sum : ∀ u v S : ℕ, u + v = S →
      Nat.gcd v S = Nat.gcd u S ∧ Nat.gcd v S = Nat.gcd u v := by
    intro u v S hS
    have h1 : Nat.gcd u v = Nat.gcd u S := by
      rw [← hS, Nat.add_comm u v, Nat.gcd_add_self_right]
    have h2 : Nat.gcd u v = Nat.gcd v S := by
      rw [← hS, Nat.gcd_comm u v, Nat.gcd_add_self_right]
    exact ⟨h2.symm.trans h1, h2.symm⟩
  have h_push : ∀ A M B G : ℕ, Nat.gcd A M = B →
      Nat.gcd A (Nat.gcd M G) = Nat.gcd B G := by
    intro A M B G heq
    rw [← Nat.gcd_assoc A M G, heq]
  -- 1a. Primal outer-shift cross-remainder equivalences
  have h_part1_pr :
      (Nat.gcd tbar_a b = Nat.gcd t_a b ∧
       Nat.gcd tbar_a b = Nat.gcd t_a tbar_a ∧
       Nat.gcd b G₀₀ = Nat.gcd (Nat.gcd t_a tbar_a) G₀₀) ∧
      (Nat.gcd (tbar_a + 1) (b + 2) = Nat.gcd (t_a + 1) (b + 2) ∧
       Nat.gcd (tbar_a + 1) (b + 2) = Nat.gcd (t_a + 1) (tbar_a + 1) ∧
       Nat.gcd (2 * tbar_a + 1) (b + 2) = Nat.gcd (2 * t_a + 3) (b + 2) ∧
       Nat.gcd (2 * tbar_a + 1) (b + 2) = Nat.gcd (2 * t_a + 3) (2 * tbar_a + 1) ∧
       (1 ≤ t_a →
        Nat.gcd (2 * t_a + 1) (b + 2) = Nat.gcd (2 * tbar_a + 3) (b + 2) ∧
        Nat.gcd (2 * t_a + 1) (b + 2) = Nat.gcd (2 * t_a + 1) (2 * tbar_a + 3))) ∧
      (Nat.gcd tbar_a (2 * b + 1) = Nat.gcd (2 * t_a + 1) (2 * b + 1) ∧
       Nat.gcd tbar_a (2 * b + 1) = Nat.gcd (2 * t_a + 1) tbar_a ∧
       Nat.gcd (2 * tbar_a + 1) (2 * b + 1) = Nat.gcd t_a (2 * b + 1) ∧
       Nat.gcd (2 * tbar_a + 1) (2 * b + 1) = Nat.gcd t_a (2 * tbar_a + 1) ∧
       Nat.gcd (2 * tbar_a - 1) (2 * b + 1) = Nat.gcd (t_a + 1) (2 * b + 1) ∧
       Nat.gcd (2 * tbar_a - 1) (2 * b + 1) = Nat.gcd (t_a + 1) (2 * tbar_a - 1) ∧
       (1 ≤ t_a →
        Nat.gcd (2 * t_a - 1) (2 * b + 1) = Nat.gcd (tbar_a + 1) (2 * b + 1) ∧
        Nat.gcd (2 * t_a - 1) (2 * b + 1) = Nat.gcd (2 * t_a - 1) (tbar_a + 1))) ∧
      (Nat.gcd (tbar_a + 1) (2 * b + 3) = Nat.gcd (2 * t_a + 1) (2 * b + 3) ∧
       Nat.gcd (tbar_a + 1) (2 * b + 3) = Nat.gcd (2 * t_a + 1) (tbar_a + 1) ∧
       Nat.gcd (2 * tbar_a + 1) (2 * b + 3) = Nat.gcd (t_a + 1) (2 * b + 3) ∧
       Nat.gcd (2 * tbar_a + 1) (2 * b + 3) = Nat.gcd (t_a + 1) (2 * tbar_a + 1) ∧
       Nat.gcd tbar_a (2 * b + 3) = Nat.gcd (2 * t_a + 3) (2 * b + 3) ∧
       Nat.gcd tbar_a (2 * b + 3) = Nat.gcd (2 * t_a + 3) tbar_a ∧
       (1 ≤ t_a →
        Nat.gcd t_a (2 * b + 3) = Nat.gcd (2 * tbar_a + 3) (2 * b + 3) ∧
        Nat.gcd t_a (2 * b + 3) = Nat.gcd t_a (2 * tbar_a + 3))) := by
    have hb0 := h_gcd_sum t_a tbar_a b h_ta_add
    have hb_G00 : Nat.gcd b G₀₀ = Nat.gcd (Nat.gcd t_a tbar_a) G₀₀ := by
      rw [← hb0.2, h_tbar_bq, Nat.gcd_assoc b q G₀₀,
          Nat.gcd_eq_right (Nat.gcd_dvd_right p q)]
    have hI := h_367_I t_a tbar_a b 0 h_ta_add
    have hII_22 := h_367_II (t_a + 1) tbar_a (b + 1) 0 (Nat.succ_pos t_a) htbar_pos (by omega)
    rw [show 2 * (t_a + 1) - 1 = 2 * t_a + 1 by omega,
        show 2 * (t_a + 1) + 1 = 2 * t_a + 3 by ring,
        show (b + 1) - 1 = b by omega,
        show (b + 1) + 1 = b + 2 by ring,
        show 2 * (b + 1) - 1 = 2 * b + 1 by omega,
        show 2 * (b + 1) + 1 = 2 * b + 3 by ring] at hII_22
    have h_pr_pta : 1 ≤ t_a →
        (Nat.gcd (2 * t_a + 1) (b + 2) = Nat.gcd (2 * tbar_a + 3) (b + 2) ∧
         Nat.gcd (2 * t_a + 1) (b + 2) = Nat.gcd (2 * t_a + 1) (2 * tbar_a + 3)) ∧
        (Nat.gcd (2 * t_a - 1) (2 * b + 1) = Nat.gcd (tbar_a + 1) (2 * b + 1) ∧
         Nat.gcd (2 * t_a - 1) (2 * b + 1) = Nat.gcd (2 * t_a - 1) (tbar_a + 1)) ∧
        (Nat.gcd t_a (2 * b + 3) = Nat.gcd (2 * tbar_a + 3) (2 * b + 3) ∧
         Nat.gcd t_a (2 * b + 3) = Nat.gcd t_a (2 * tbar_a + 3)) := by
      intro hta
      have hII_22' := h_367_II (tbar_a + 1) t_a (b + 1) 0 (Nat.succ_pos tbar_a) hta (by omega)
      rw [show 2 * (tbar_a + 1) - 1 = 2 * tbar_a + 1 by omega,
          show 2 * (tbar_a + 1) + 1 = 2 * tbar_a + 3 by ring,
          show (b + 1) - 1 = b by omega,
          show (b + 1) + 1 = b + 2 by ring,
          show 2 * (b + 1) - 1 = 2 * b + 1 by omega,
          show 2 * (b + 1) + 1 = 2 * b + 3 by ring] at hII_22'
      refine ⟨⟨hII_22'.1.2.1, hII_22'.1.2.2.trans (Nat.gcd_comm _ _)⟩,
              ⟨hII_22'.2.1.2.1, hII_22'.2.1.2.2.trans (Nat.gcd_comm _ _)⟩,
              ⟨hII_22'.2.2.1.1.1, hII_22'.2.2.1.1.2.trans (Nat.gcd_comm _ _)⟩⟩
    exact ⟨⟨hb0.1, hb0.2, hb_G00⟩,
           ⟨hI.1.1, hI.1.2, hII_22.1.2.1, hII_22.1.2.2, fun hta => (h_pr_pta hta).1⟩,
           ⟨hI.2.1.1.1, hI.2.1.1.2, hI.2.1.2.1, hI.2.1.2.2,
            hII_22.2.1.2.1, hII_22.2.1.2.2, fun hta => (h_pr_pta hta).2.1⟩,
           ⟨hI.2.2.1.1.1, hI.2.2.1.1.2, hI.2.2.1.2.1, hI.2.2.1.2.2,
            hII_22.2.2.1.1.1, hII_22.2.2.1.1.2, fun hta => (h_pr_pta hta).2.2⟩⟩
  -- 1b. Dual outer-shift cross-remainder equivalences
  have h_part1_fl :
      (Nat.gcd r_c d = Nat.gcd u_c d ∧
       Nat.gcd r_c d = Nat.gcd u_c r_c ∧
       Nat.gcd d G₀₀ = Nat.gcd (Nat.gcd u_c r_c) G₀₀) ∧
      (Nat.gcd (r_c + 1) (d + 2) = Nat.gcd (u_c + 1) (d + 2) ∧
       Nat.gcd (r_c + 1) (d + 2) = Nat.gcd (u_c + 1) (r_c + 1) ∧
       Nat.gcd (2 * r_c + 1) (d + 2) = Nat.gcd (2 * u_c + 3) (d + 2) ∧
       Nat.gcd (2 * r_c + 1) (d + 2) = Nat.gcd (2 * u_c + 3) (2 * r_c + 1) ∧
       (1 ≤ u_c →
        Nat.gcd (2 * u_c + 1) (d + 2) = Nat.gcd (2 * r_c + 3) (d + 2) ∧
        Nat.gcd (2 * u_c + 1) (d + 2) = Nat.gcd (2 * u_c + 1) (2 * r_c + 3))) ∧
      (Nat.gcd r_c (2 * d + 1) = Nat.gcd (2 * u_c + 1) (2 * d + 1) ∧
       Nat.gcd r_c (2 * d + 1) = Nat.gcd (2 * u_c + 1) r_c ∧
       Nat.gcd (2 * r_c + 1) (2 * d + 1) = Nat.gcd u_c (2 * d + 1) ∧
       Nat.gcd (2 * r_c + 1) (2 * d + 1) = Nat.gcd u_c (2 * r_c + 1) ∧
       Nat.gcd (2 * r_c - 1) (2 * d + 1) = Nat.gcd (u_c + 1) (2 * d + 1) ∧
       Nat.gcd (2 * r_c - 1) (2 * d + 1) = Nat.gcd (u_c + 1) (2 * r_c - 1) ∧
       (1 ≤ u_c →
        Nat.gcd (2 * u_c - 1) (2 * d + 1) = Nat.gcd (r_c + 1) (2 * d + 1) ∧
        Nat.gcd (2 * u_c - 1) (2 * d + 1) = Nat.gcd (2 * u_c - 1) (r_c + 1))) ∧
      (Nat.gcd (r_c + 1) (2 * d + 3) = Nat.gcd (2 * u_c + 1) (2 * d + 3) ∧
       Nat.gcd (r_c + 1) (2 * d + 3) = Nat.gcd (2 * u_c + 1) (r_c + 1) ∧
       Nat.gcd (2 * r_c + 1) (2 * d + 3) = Nat.gcd (u_c + 1) (2 * d + 3) ∧
       Nat.gcd (2 * r_c + 1) (2 * d + 3) = Nat.gcd (u_c + 1) (2 * r_c + 1) ∧
       Nat.gcd r_c (2 * d + 3) = Nat.gcd (2 * u_c + 3) (2 * d + 3) ∧
       Nat.gcd r_c (2 * d + 3) = Nat.gcd (2 * u_c + 3) r_c ∧
       (1 ≤ u_c →
        Nat.gcd u_c (2 * d + 3) = Nat.gcd (2 * r_c + 3) (2 * d + 3) ∧
        Nat.gcd u_c (2 * d + 3) = Nat.gcd u_c (2 * r_c + 3))) := by
    have hd0 := h_gcd_sum u_c r_c d h_uc_add
    have hd_G00 : Nat.gcd d G₀₀ = Nat.gcd (Nat.gcd u_c r_c) G₀₀ := by
      rw [← hd0.2, h_rc_pd, Nat.gcd_comm p d, Nat.gcd_assoc d p G₀₀,
          Nat.gcd_eq_right (Nat.gcd_dvd_left p q)]
    have hI := h_367_I u_c r_c d 0 h_uc_add
    have hII_22 := h_367_II (u_c + 1) r_c (d + 1) 0 (Nat.succ_pos u_c) hrc_pos (by omega)
    rw [show 2 * (u_c + 1) - 1 = 2 * u_c + 1 by omega,
        show 2 * (u_c + 1) + 1 = 2 * u_c + 3 by ring,
        show (d + 1) - 1 = d by omega,
        show (d + 1) + 1 = d + 2 by ring,
        show 2 * (d + 1) - 1 = 2 * d + 1 by omega,
        show 2 * (d + 1) + 1 = 2 * d + 3 by ring] at hII_22
    have h_fl_puc : 1 ≤ u_c →
        (Nat.gcd (2 * u_c + 1) (d + 2) = Nat.gcd (2 * r_c + 3) (d + 2) ∧
         Nat.gcd (2 * u_c + 1) (d + 2) = Nat.gcd (2 * u_c + 1) (2 * r_c + 3)) ∧
        (Nat.gcd (2 * u_c - 1) (2 * d + 1) = Nat.gcd (r_c + 1) (2 * d + 1) ∧
         Nat.gcd (2 * u_c - 1) (2 * d + 1) = Nat.gcd (2 * u_c - 1) (r_c + 1)) ∧
        (Nat.gcd u_c (2 * d + 3) = Nat.gcd (2 * r_c + 3) (2 * d + 3) ∧
         Nat.gcd u_c (2 * d + 3) = Nat.gcd u_c (2 * r_c + 3)) := by
      intro huc
      have hII_22' := h_367_II (r_c + 1) u_c (d + 1) 0 (Nat.succ_pos r_c) huc (by omega)
      rw [show 2 * (r_c + 1) - 1 = 2 * r_c + 1 by omega,
          show 2 * (r_c + 1) + 1 = 2 * r_c + 3 by ring,
          show (d + 1) - 1 = d by omega,
          show (d + 1) + 1 = d + 2 by ring,
          show 2 * (d + 1) - 1 = 2 * d + 1 by omega,
          show 2 * (d + 1) + 1 = 2 * d + 3 by ring] at hII_22'
      refine ⟨⟨hII_22'.1.2.1, hII_22'.1.2.2.trans (Nat.gcd_comm _ _)⟩,
              ⟨hII_22'.2.1.2.1, hII_22'.2.1.2.2.trans (Nat.gcd_comm _ _)⟩,
              ⟨hII_22'.2.2.1.1.1, hII_22'.2.2.1.1.2.trans (Nat.gcd_comm _ _)⟩⟩
    exact ⟨⟨hd0.1, hd0.2, hd_G00⟩,
           ⟨hI.1.1, hI.1.2, hII_22.1.2.1, hII_22.1.2.2, fun huc => (h_fl_puc huc).1⟩,
           ⟨hI.2.1.1.1, hI.2.1.1.2, hI.2.1.2.1, hI.2.1.2.2,
            hII_22.2.1.2.1, hII_22.2.1.2.2, fun huc => (h_fl_puc huc).2.1⟩,
           ⟨hI.2.2.1.1.1, hI.2.2.1.1.2, hI.2.2.1.2.1, hI.2.2.1.2.2,
            hII_22.2.2.1.1.1, hII_22.2.2.1.1.2, fun huc => (h_fl_puc huc).2.2⟩⟩
  -- 2. Pure cross-remainder grid ensemble for gcd(W_U, W_Ubar) and gcd(W_W, W_Wbar)
  have h_part2_pr :
      Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ =
        Nat.gcd (Nat.gcd t_a tbar_a) G₀₀ *
        (Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G₀₀ *
         Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G₀₀ *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) G₀₀) *
        Nat.gcd (Nat.gcd (t_a + 1) (tbar_a + 1)) G₀₀ *
        (Nat.gcd (Nat.gcd (2 * t_a + 1) tbar_a) G₀₀ *
         Nat.gcd (Nat.gcd t_a (2 * tbar_a + 1)) G₀₀) *
        (Nat.gcd (Nat.gcd (2 * t_a + 1) (tbar_a + 1)) G₀₀ *
         Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a + 1)) G₀₀) ∧
      Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂ =
        (Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) G₂₂) *
        Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a + 1)) G₂₂ *
        (Nat.gcd (Nat.gcd (2 * t_a + 1) tbar_a) G₂₂ *
         Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a - 1)) G₂₂) *
        (Nat.gcd (Nat.gcd (2 * t_a + 3) tbar_a) G₂₂ *
         Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a + 1)) G₂₂) ∧
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂' =
         (Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) G₂₂') *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 3)) G₂₂' *
         (Nat.gcd (Nat.gcd t_a (2 * tbar_a + 1)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * t_a - 1) (tbar_a + 1)) G₂₂') *
         (Nat.gcd (Nat.gcd t_a (2 * tbar_a + 3)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * t_a + 1) (tbar_a + 1)) G₂₂')) := by
    refine ⟨?_, ?_, fun hta => ?_⟩
    · rw [h_367_pr.1, h_part1_pr.1.2.2,
          (h_363_pr G₀₀).1.2,
          (h_363_pr G₀₀).2.1.2,
          (h_363_pr G₀₀).2.2.1.2,
          h_push (tbar_a + 1) (b + 2) _ G₀₀ h_part1_pr.2.1.2.1,
          h_push tbar_a (2 * b + 1) _ G₀₀ h_part1_pr.2.2.1.2.1,
          h_push (2 * tbar_a + 1) (2 * b + 1) _ G₀₀ h_part1_pr.2.2.1.2.2.2.1,
          h_push (tbar_a + 1) (2 * b + 3) _ G₀₀ h_part1_pr.2.2.2.2.1,
          h_push (2 * tbar_a + 1) (2 * b + 3) _ G₀₀ h_part1_pr.2.2.2.2.2.2.1]
    · rw [h_367_pr.2.1,
          (h_363_pr G₂₂).1.2,
          (h_363_pr G₂₂).2.2.2.1.2,
          (h_363_pr G₂₂).2.2.1.2,
          h_push (2 * tbar_a + 1) (b + 2) _ G₂₂ h_part1_pr.2.1.2.2.2.1,
          h_push tbar_a (2 * b + 1) _ G₂₂ h_part1_pr.2.2.1.2.1,
          h_push (2 * tbar_a - 1) (2 * b + 1) _ G₂₂ h_part1_pr.2.2.1.2.2.2.2.2.1,
          h_push tbar_a (2 * b + 3) _ G₂₂ h_part1_pr.2.2.2.2.2.2.2.2.1,
          h_push (2 * tbar_a + 1) (2 * b + 3) _ G₂₂ h_part1_pr.2.2.2.2.2.2.1]
    · have h_2ta1_2b3 : Nat.gcd (2 * t_a + 1) (2 * b + 3) = Nat.gcd (2 * t_a + 1) (tbar_a + 1) :=
        h_part1_pr.2.2.2.1.symm.trans h_part1_pr.2.2.2.2.1
      have h_ta_2b1 : Nat.gcd t_a (2 * b + 1) = Nat.gcd t_a (2 * tbar_a + 1) :=
        h_part1_pr.2.2.1.2.2.1.symm.trans h_part1_pr.2.2.1.2.2.2.1
      rw [h_367_pr.2.2 hta,
          (h_363_pr G₂₂').2.1.1,
          ((h_363_pr G₂₂').2.2.2.2 hta).1,
          (h_363_pr G₂₂').2.2.1.1,
          h_push (2 * t_a + 1) (b + 2) _ G₂₂' (h_part1_pr.2.1.2.2.2.2 hta).2,
          h_push t_a (2 * b + 1) _ G₂₂' h_ta_2b1,
          h_push (2 * t_a - 1) (2 * b + 1) _ G₂₂' (h_part1_pr.2.2.1.2.2.2.2.2.2 hta).2,
          h_push t_a (2 * b + 3) _ G₂₂' (h_part1_pr.2.2.2.2.2.2.2.2.2 hta).2,
          h_push (2 * t_a + 1) (2 * b + 3) _ G₂₂' h_2ta1_2b3]
  have h_part2_fl :
      (1 ≤ k_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ =
         Nat.gcd (Nat.gcd u_c r_c) G₀₀ *
         (Nat.gcd (Nat.gcd (u_c + 1) r_c) G₀₀ *
          Nat.gcd (Nat.gcd u_c (r_c + 1)) G₀₀ *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) G₀₀) *
         Nat.gcd (Nat.gcd (u_c + 1) (r_c + 1)) G₀₀ *
         (Nat.gcd (Nat.gcd (2 * u_c + 1) r_c) G₀₀ *
          Nat.gcd (Nat.gcd u_c (2 * r_c + 1)) G₀₀) *
         (Nat.gcd (Nat.gcd (2 * u_c + 1) (r_c + 1)) G₀₀ *
          Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c + 1)) G₀₀) ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂ =
         (Nat.gcd (Nat.gcd (u_c + 1) r_c) G₂₂ *
          Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) G₂₂) *
         Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c + 1)) G₂₂ *
         (Nat.gcd (Nat.gcd (2 * u_c + 1) r_c) G₂₂ *
          Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c - 1)) G₂₂) *
         (Nat.gcd (Nat.gcd (2 * u_c + 3) r_c) G₂₂ *
          Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c + 1)) G₂₂)) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂' =
         (Nat.gcd (Nat.gcd u_c (r_c + 1)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) G₂₂') *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 3)) G₂₂' *
         (Nat.gcd (Nat.gcd u_c (2 * r_c + 1)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * u_c - 1) (r_c + 1)) G₂₂') *
         (Nat.gcd (Nat.gcd u_c (2 * r_c + 3)) G₂₂' *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (r_c + 1)) G₂₂')) := by
    refine ⟨fun hkc => ⟨?_, ?_⟩, fun hkc huc => ?_⟩
    · rw [(h_367_fl.1 hkc).1, h_part1_fl.1.2.2,
          (h_363_fl G₀₀).1.2,
          (h_363_fl G₀₀).2.1.2,
          (h_363_fl G₀₀).2.2.1.2,
          h_push (r_c + 1) (d + 2) _ G₀₀ h_part1_fl.2.1.2.1,
          h_push r_c (2 * d + 1) _ G₀₀ h_part1_fl.2.2.1.2.1,
          h_push (2 * r_c + 1) (2 * d + 1) _ G₀₀ h_part1_fl.2.2.1.2.2.2.1,
          h_push (r_c + 1) (2 * d + 3) _ G₀₀ h_part1_fl.2.2.2.2.1,
          h_push (2 * r_c + 1) (2 * d + 3) _ G₀₀ h_part1_fl.2.2.2.2.2.2.1]
    · rw [(h_367_fl.1 hkc).2,
          (h_363_fl G₂₂).1.2,
          (h_363_fl G₂₂).2.2.2.1.2,
          (h_363_fl G₂₂).2.2.1.2,
          h_push (2 * r_c + 1) (d + 2) _ G₂₂ h_part1_fl.2.1.2.2.2.1,
          h_push r_c (2 * d + 1) _ G₂₂ h_part1_fl.2.2.1.2.1,
          h_push (2 * r_c - 1) (2 * d + 1) _ G₂₂ h_part1_fl.2.2.1.2.2.2.2.2.1,
          h_push r_c (2 * d + 3) _ G₂₂ h_part1_fl.2.2.2.2.2.2.2.2.1,
          h_push (2 * r_c + 1) (2 * d + 3) _ G₂₂ h_part1_fl.2.2.2.2.2.2.1]
    · have h_2uc1_2d3 : Nat.gcd (2 * u_c + 1) (2 * d + 3) = Nat.gcd (2 * u_c + 1) (r_c + 1) :=
        h_part1_fl.2.2.2.1.symm.trans h_part1_fl.2.2.2.2.1
      have h_uc_2d1 : Nat.gcd u_c (2 * d + 1) = Nat.gcd u_c (2 * r_c + 1) :=
        h_part1_fl.2.2.1.2.2.1.symm.trans h_part1_fl.2.2.1.2.2.2.1
      rw [h_367_fl.2 hkc huc,
          (h_363_fl G₂₂').2.1.1,
          ((h_363_fl G₂₂').2.2.2.2 huc).1,
          (h_363_fl G₂₂').2.2.1.1,
          h_push (2 * u_c + 1) (d + 2) _ G₂₂' (h_part1_fl.2.1.2.2.2.2 huc).2,
          h_push u_c (2 * d + 1) _ G₂₂' h_uc_2d1,
          h_push (2 * u_c - 1) (2 * d + 1) _ G₂₂' (h_part1_fl.2.2.1.2.2.2.2.2.2 huc).2,
          h_push u_c (2 * d + 3) _ G₂₂' (h_part1_fl.2.2.2.2.2.2.2.2.2 huc).2,
          h_push (2 * u_c + 1) (2 * d + 3) _ G₂₂' h_2uc1_2d3]
  exact ⟨⟨h_part1_pr, h_part1_fl⟩, ⟨h_part2_pr, h_part2_fl⟩⟩

/-- **Seventeen-Atom Pure Cross-Remainder Ensemble across $G_{00} G_{22} G_{22}'$ and $G_{\mathrm{all}}$ (Theorem 369)**:
Let $\alpha \ge 1$ be trapped between consecutive convergents $P_2 / Q_2$ and $P_3 / Q_3$, and let
$p < Q_3$ with $Q_2 \nmid p$, $q = \lfloor \alpha p \rfloor$, $p = a b$ ($b > 0$), $q = c d$ ($d > 0$).
1. **Unconditional 17-Atom Pure Cross-Remainder Factorization of $\gcd(\gcd(W_U, W_{\bar{U}}), G_{00} G_{22} G_{22}')$ and $\gcd(\gcd(W_W, W_{\bar{W}}), G_{00} G_{22} G_{22}')$**:
   - **Primal $(1 \le t_a)$**:
     $$\gcd(\gcd(W_U, W_{\bar{U}}), G_{00} G_{22} G_{22}') =
       \gcd(\gcd(t_a, \bar{t}_a), G_{00}) \cdot
       \big(\gcd(\gcd(t_a + 1, \bar{t}_a), G_{00} G_{22}) \cdot
            \gcd(\gcd(t_a, \bar{t}_a + 1), G_{00} G_{22}') \cdot
            \gcd(\gcd(2t_a + 1, 2\bar{t}_a + 1), G_{00} G_{22} G_{22}') \cdot
            \gcd(\gcd(2t_a + 3, 2\bar{t}_a - 1), G_{22}) \cdot
            \gcd(\gcd(2t_a - 1, 2\bar{t}_a + 3), G_{22}')\big) \cdot
       \big(\gcd(\gcd(t_a + 1, \bar{t}_a + 1), G_{00}) \cdot
            \gcd(\gcd(2t_a + 3, 2\bar{t}_a + 1), G_{22}) \cdot
            \gcd(\gcd(2t_a + 1, 2\bar{t}_a + 3), G_{22}')\big) \cdot
       \big(\gcd(\gcd(2t_a + 1, \bar{t}_a), G_{00} G_{22}) \cdot
            \gcd(\gcd(t_a, 2\bar{t}_a + 1), G_{00} G_{22}') \cdot
            \gcd(\gcd(t_a + 1, 2\bar{t}_a - 1), G_{22}) \cdot
            \gcd(\gcd(2t_a - 1, \bar{t}_a + 1), G_{22}')\big) \cdot
       \big(\gcd(\gcd(2t_a + 1, \bar{t}_a + 1), G_{00} G_{22}') \cdot
            \gcd(\gcd(t_a + 1, 2\bar{t}_a + 1), G_{00} G_{22}) \cdot
            \gcd(\gcd(2t_a + 3, \bar{t}_a), G_{22}) \cdot
            \gcd(\gcd(t_a, 2\bar{t}_a + 3), G_{22}')\big).$$
   - **Dual $(1 \le k_c, 1 \le u_c)$**: The exact dual 17-atom factorization holds for $\gcd(\gcd(W_W, W_{\bar{W}}), G_{00} G_{22} G_{22}')$.
2. **6-Coprime Full 7-Component ($G_{\mathrm{all}}$) 17-Atom Pure Cross-Remainder Factorization**:
   When $\gcd(p, 6) = \gcd(q, 6) = 1$:
   - **Primal $(1 \le t_a)$**: $\gcd(\gcd(W_U, W_{\bar{U}}), G_{\mathrm{all}})$ factors into the same 17 cross-remainder atoms with the first two middle-shift targets upgraded from $G_{00} G_{22}$ and $G_{00} G_{22}'$ to $G_{\mathrm{tot}}$ and $G_{\mathrm{tot}}'$.
   - **Dual $(1 \le k_c, 1 \le u_c)$**: $\gcd(\gcd(W_W, W_{\bar{W}}), G_{\mathrm{all}})$ factors into the dual 17 cross-remainder atoms with $G_{\mathrm{tot}}$ and $G_{\mathrm{tot}}'$. -/
theorem three_layer_seventeen_atom_pure_cross_remainder_ensemble_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬(Q₂ ∣ p))
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    let G₀₀ := Nat.gcd p q
    let G₀₁ := Nat.gcd p (q + 1)
    let G₁₀ := Nat.gcd (p - 1) q
    let G₂₂ := Nat.gcd (2 * p - 1) (2 * q + 1)
    let G₀₁' := Nat.gcd p (q - 1)
    let G₁₀' := Nat.gcd (p + 1) q
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let G_tot := G₀₀ * G₀₁ * G₁₀ * G₂₂
    let G_tot' := G₀₀ * G₀₁' * G₁₀' * G₂₂'
    let G_all := G₀₀ * G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂'
    let Q_U := (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)
    let S_U := (p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)
    let Q_Ubar := (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)
    let S_Ubar := (p - tbar_a + (tbar_a - p)) *
                  (p - (tbar_a + 1) + ((tbar_a + 1) - p)) *
                  (2 * p - (2 * tbar_a + 1) + ((2 * tbar_a + 1) - 2 * p))
    let Q_W := (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)
    let S_W := (q - u_c + (u_c - q)) *
               (q - (u_c + 1) + ((u_c + 1) - q)) *
               (2 * q - (2 * u_c + 1) + ((2 * u_c + 1) - 2 * q))
    let Q_Wbar := (d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)
    let S_Wbar := (q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)
    let W_U := Nat.gcd Q_U S_U
    let W_Ubar := Nat.gcd Q_Ubar S_Ubar
    let W_W := Nat.gcd Q_W S_W
    let W_Wbar := Nat.gcd Q_Wbar S_Wbar
    q = c * d →
    -- 1. Unconditional 17-atom pure cross-remainder factorization on G₀₀ * G₂₂ * G₂₂'
    ((1 ≤ t_a →
      Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂') =
        Nat.gcd (Nat.gcd t_a tbar_a) G₀₀ *
        (Nat.gcd (Nat.gcd (t_a + 1) tbar_a) (G₀₀ * G₂₂) *
         Nat.gcd (Nat.gcd t_a (tbar_a + 1)) (G₀₀ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂') *
        (Nat.gcd (Nat.gcd (t_a + 1) (tbar_a + 1)) G₀₀ *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a + 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 3)) G₂₂') *
        (Nat.gcd (Nat.gcd (2 * t_a + 1) tbar_a) (G₀₀ * G₂₂) *
         Nat.gcd (Nat.gcd t_a (2 * tbar_a + 1)) (G₀₀ * G₂₂') *
         Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a - 1) (tbar_a + 1)) G₂₂') *
        (Nat.gcd (Nat.gcd (2 * t_a + 1) (tbar_a + 1)) (G₀₀ * G₂₂') *
         Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂) *
         Nat.gcd (Nat.gcd (2 * t_a + 3) tbar_a) G₂₂ *
         Nat.gcd (Nat.gcd t_a (2 * tbar_a + 3)) G₂₂')) ∧
     (1 ≤ k_c → 1 ≤ u_c →
      Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂') =
        Nat.gcd (Nat.gcd u_c r_c) G₀₀ *
        (Nat.gcd (Nat.gcd (u_c + 1) r_c) (G₀₀ * G₂₂) *
         Nat.gcd (Nat.gcd u_c (r_c + 1)) (G₀₀ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂') *
        (Nat.gcd (Nat.gcd (u_c + 1) (r_c + 1)) G₀₀ *
         Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c + 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 3)) G₂₂') *
        (Nat.gcd (Nat.gcd (2 * u_c + 1) r_c) (G₀₀ * G₂₂) *
         Nat.gcd (Nat.gcd u_c (2 * r_c + 1)) (G₀₀ * G₂₂') *
         Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * u_c - 1) (r_c + 1)) G₂₂') *
        (Nat.gcd (Nat.gcd (2 * u_c + 1) (r_c + 1)) (G₀₀ * G₂₂') *
         Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂) *
         Nat.gcd (Nat.gcd (2 * u_c + 3) r_c) G₂₂ *
         Nat.gcd (Nat.gcd u_c (2 * r_c + 3)) G₂₂'))) ∧
    -- 2. 6-coprime full 7-component (G_all) 17-atom pure cross-remainder factorization
    (Nat.Coprime p 6 → Nat.Coprime q 6 →
     (1 ≤ t_a →
      Nat.gcd (Nat.gcd W_U W_Ubar) G_all =
        Nat.gcd (Nat.gcd t_a tbar_a) G₀₀ *
        (Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G_tot *
         Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G_tot' *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂') *
        (Nat.gcd (Nat.gcd (t_a + 1) (tbar_a + 1)) G₀₀ *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a + 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 3)) G₂₂') *
        (Nat.gcd (Nat.gcd (2 * t_a + 1) tbar_a) (G₀₀ * G₂₂) *
         Nat.gcd (Nat.gcd t_a (2 * tbar_a + 1)) (G₀₀ * G₂₂') *
         Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a - 1) (tbar_a + 1)) G₂₂') *
        (Nat.gcd (Nat.gcd (2 * t_a + 1) (tbar_a + 1)) (G₀₀ * G₂₂') *
         Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂) *
         Nat.gcd (Nat.gcd (2 * t_a + 3) tbar_a) G₂₂ *
         Nat.gcd (Nat.gcd t_a (2 * tbar_a + 3)) G₂₂')) ∧
     (1 ≤ k_c → 1 ≤ u_c →
      Nat.gcd (Nat.gcd W_W W_Wbar) G_all =
        Nat.gcd (Nat.gcd u_c r_c) G₀₀ *
        (Nat.gcd (Nat.gcd (u_c + 1) r_c) G_tot *
         Nat.gcd (Nat.gcd u_c (r_c + 1)) G_tot' *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂') *
        (Nat.gcd (Nat.gcd (u_c + 1) (r_c + 1)) G₀₀ *
         Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c + 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 3)) G₂₂') *
        (Nat.gcd (Nat.gcd (2 * u_c + 1) r_c) (G₀₀ * G₂₂) *
         Nat.gcd (Nat.gcd u_c (2 * r_c + 1)) (G₀₀ * G₂₂') *
         Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * u_c - 1) (r_c + 1)) G₂₂') *
        (Nat.gcd (Nat.gcd (2 * u_c + 1) (r_c + 1)) (G₀₀ * G₂₂') *
         Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂) *
         Nat.gcd (Nat.gcd (2 * u_c + 3) r_c) G₂₂ *
         Nat.gcd (Nat.gcd u_c (2 * r_c + 3)) G₂₂'))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G₀₁' G₁₀' G₂₂' G_tot G_tot' G_all
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_357 := three_layer_six_coprime_anti_diagonal_collapse_and_five_factor_window_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul_diag3 := h_357.2.1
  clear h_357
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_00_22' : Nat.Coprime G₀₀ G₂₂' := h_346.1.1.1.2.2
  clear h_346
  have hc_00_22 : Nat.Coprime G₀₀ G₂₂ := by
    have hp_pos : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · exact False.elim (hp_ndvd (dvd_zero Q₂))
      · exact hp
    have hc_p_2p1 : Nat.Coprime p (2 * p - 1) := by
      have hc : Nat.Coprime (2 * p - 1) p := by
        rw [show 2 * p - 1 = (p - 1) + p by omega, Nat.coprime_add_self_left]
        rw [show p = (p - 1) + 1 by omega]
        exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (p - 1))
      exact hc.symm
    exact (hc_p_2p1.coprime_dvd_left (Nat.gcd_dvd_left p q)).coprime_dvd_right
      (Nat.gcd_dvd_left (2 * p - 1) (2 * q + 1))
  have h_363 := three_layer_consecutive_odd_triple_reflection_and_cross_remainder_atomic_factorization_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_363_6 := h_363.2
  clear h_363
  have h_366 := three_layer_joint_window_five_shift_ensemble_and_global_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_366_6 := h_366.2
  clear h_366
  have h_367 := three_layer_linear_atomic_five_shift_factorizations_and_joint_window_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_367_pr := h_367.2.1
  have h_367_fl := h_367.2.2
  clear h_367
  have h_368 := three_layer_outer_shift_cross_remainder_equivalences_and_pure_grid_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_368_1 := h_368.1
  have h_368_pr := h_368.2.1
  have h_368_fl := h_368.2.2
  clear h_368
  have h_mul_00_22 : ∀ X : ℕ, Nat.gcd X (G₀₀ * G₂₂) = Nat.gcd X G₀₀ * Nat.gcd X G₂₂ :=
    fun X => hc_00_22.gcd_mul X
  have h_mul_00_22' : ∀ X : ℕ, Nat.gcd X (G₀₀ * G₂₂') = Nat.gcd X G₀₀ * Nat.gcd X G₂₂' :=
    fun X => hc_00_22'.gcd_mul X
  -- 1. Unconditional 17-atom pure cross-remainder factorization on G₀₀ * G₂₂ * G₂₂'
  have h_part1 :
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂') =
         Nat.gcd (Nat.gcd t_a tbar_a) G₀₀ *
         (Nat.gcd (Nat.gcd (t_a + 1) tbar_a) (G₀₀ * G₂₂) *
          Nat.gcd (Nat.gcd t_a (tbar_a + 1)) (G₀₀ * G₂₂') *
          Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂') *
         (Nat.gcd (Nat.gcd (t_a + 1) (tbar_a + 1)) G₀₀ *
          Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a + 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 3)) G₂₂') *
         (Nat.gcd (Nat.gcd (2 * t_a + 1) tbar_a) (G₀₀ * G₂₂) *
          Nat.gcd (Nat.gcd t_a (2 * tbar_a + 1)) (G₀₀ * G₂₂') *
          Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * t_a - 1) (tbar_a + 1)) G₂₂') *
         (Nat.gcd (Nat.gcd (2 * t_a + 1) (tbar_a + 1)) (G₀₀ * G₂₂') *
          Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂) *
          Nat.gcd (Nat.gcd (2 * t_a + 3) tbar_a) G₂₂ *
          Nat.gcd (Nat.gcd t_a (2 * tbar_a + 3)) G₂₂')) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂') =
         Nat.gcd (Nat.gcd u_c r_c) G₀₀ *
         (Nat.gcd (Nat.gcd (u_c + 1) r_c) (G₀₀ * G₂₂) *
          Nat.gcd (Nat.gcd u_c (r_c + 1)) (G₀₀ * G₂₂') *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂') *
         (Nat.gcd (Nat.gcd (u_c + 1) (r_c + 1)) G₀₀ *
          Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c + 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 3)) G₂₂') *
         (Nat.gcd (Nat.gcd (2 * u_c + 1) r_c) (G₀₀ * G₂₂) *
          Nat.gcd (Nat.gcd u_c (2 * r_c + 1)) (G₀₀ * G₂₂') *
          Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * u_c - 1) (r_c + 1)) G₂₂') *
         (Nat.gcd (Nat.gcd (2 * u_c + 1) (r_c + 1)) (G₀₀ * G₂₂') *
          Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂) *
          Nat.gcd (Nat.gcd (2 * u_c + 3) r_c) G₂₂ *
          Nat.gcd (Nat.gcd u_c (2 * r_c + 3)) G₂₂')) := by
    refine ⟨fun hta => ?_, fun hkc huc => ?_⟩
    · rw [h_mul_diag3 (Nat.gcd W_U W_Ubar), h_368_pr.1, h_368_pr.2.1, h_368_pr.2.2 hta,
          h_mul_00_22 (Nat.gcd (t_a + 1) tbar_a),
          h_mul_00_22' (Nat.gcd t_a (tbar_a + 1)),
          h_mul_diag3 (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)),
          h_mul_00_22 (Nat.gcd (2 * t_a + 1) tbar_a),
          h_mul_00_22' (Nat.gcd t_a (2 * tbar_a + 1)),
          h_mul_00_22' (Nat.gcd (2 * t_a + 1) (tbar_a + 1)),
          h_mul_00_22 (Nat.gcd (t_a + 1) (2 * tbar_a + 1))]
      ring
    · rw [h_mul_diag3 (Nat.gcd W_W W_Wbar), (h_368_fl.1 hkc).1, (h_368_fl.1 hkc).2, h_368_fl.2 hkc huc,
          h_mul_00_22 (Nat.gcd (u_c + 1) r_c),
          h_mul_00_22' (Nat.gcd u_c (r_c + 1)),
          h_mul_diag3 (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)),
          h_mul_00_22 (Nat.gcd (2 * u_c + 1) r_c),
          h_mul_00_22' (Nat.gcd u_c (2 * r_c + 1)),
          h_mul_00_22' (Nat.gcd (2 * u_c + 1) (r_c + 1)),
          h_mul_00_22 (Nat.gcd (u_c + 1) (2 * r_c + 1))]
      ring
  -- 2. 6-coprime full 7-component (G_all) 17-atom pure cross-remainder factorization
  have h_part2 : Nat.Coprime p 6 → Nat.Coprime q 6 →
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd W_U W_Ubar) G_all =
         Nat.gcd (Nat.gcd t_a tbar_a) G₀₀ *
         (Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G_tot *
          Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G_tot' *
          Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂') *
         (Nat.gcd (Nat.gcd (t_a + 1) (tbar_a + 1)) G₀₀ *
          Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a + 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 3)) G₂₂') *
         (Nat.gcd (Nat.gcd (2 * t_a + 1) tbar_a) (G₀₀ * G₂₂) *
          Nat.gcd (Nat.gcd t_a (2 * tbar_a + 1)) (G₀₀ * G₂₂') *
          Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * t_a - 1) (tbar_a + 1)) G₂₂') *
         (Nat.gcd (Nat.gcd (2 * t_a + 1) (tbar_a + 1)) (G₀₀ * G₂₂') *
          Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a + 1)) (G₀₀ * G₂₂) *
          Nat.gcd (Nat.gcd (2 * t_a + 3) tbar_a) G₂₂ *
          Nat.gcd (Nat.gcd t_a (2 * tbar_a + 3)) G₂₂')) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G_all =
         Nat.gcd (Nat.gcd u_c r_c) G₀₀ *
         (Nat.gcd (Nat.gcd (u_c + 1) r_c) G_tot *
          Nat.gcd (Nat.gcd u_c (r_c + 1)) G_tot' *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂') *
         (Nat.gcd (Nat.gcd (u_c + 1) (r_c + 1)) G₀₀ *
          Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c + 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 3)) G₂₂') *
         (Nat.gcd (Nat.gcd (2 * u_c + 1) r_c) (G₀₀ * G₂₂) *
          Nat.gcd (Nat.gcd u_c (2 * r_c + 1)) (G₀₀ * G₂₂') *
          Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c - 1)) G₂₂ *
          Nat.gcd (Nat.gcd (2 * u_c - 1) (r_c + 1)) G₂₂') *
         (Nat.gcd (Nat.gcd (2 * u_c + 1) (r_c + 1)) (G₀₀ * G₂₂') *
          Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c + 1)) (G₀₀ * G₂₂) *
          Nat.gcd (Nat.gcd (2 * u_c + 3) r_c) G₂₂ *
          Nat.gcd (Nat.gcd u_c (2 * r_c + 3)) G₂₂')) := by
    intro hp6 hq6
    have h6_363 := h_363_6 hp6 hq6
    have h6_366 := h_366_6 hp6 hq6
    have h_push : ∀ A M B G : ℕ, Nat.gcd A M = B →
        Nat.gcd A (Nat.gcd M G) = Nat.gcd B G := by
      intro A M B G heq
      rw [← Nat.gcd_assoc A M G, heq]
    have h_cop_k_2k1 : ∀ k : ℕ, Nat.Coprime k (2 * k + 1) := by
      intro k
      rw [show 2 * k + 1 = 1 + 2 * k by ring, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right k
    have h_cop_k1_2k1 : ∀ k : ℕ, Nat.Coprime (k + 1) (2 * k + 1) := by
      intro k
      have hc : Nat.Coprime (2 * k + 1) (k + 1) := by
        rw [show 2 * k + 1 = k + (k + 1) by ring, Nat.coprime_add_self_left]
        exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right k)
      exact hc.symm
    have h_cop_k_2k_sub1 : ∀ k : ℕ, 1 ≤ k → Nat.Coprime k (2 * k - 1) := by
      intro k hk
      rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, show k = (k - 1) + 1 by omega]
      exact h_cop_k1_2k1 (k - 1)
    have h_gcd_mul_left : ∀ A B C : ℕ, Nat.Coprime A B →
        Nat.gcd (A * B) C = Nat.gcd A C * Nat.gcd B C := by
      intro A B C hcop
      rw [Nat.gcd_comm (A * B) C, hcop.gcd_mul C, Nat.gcd_comm C A, Nat.gcd_comm C B]
    have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
    have hrc_pos : 1 ≤ r_c := h_diag.1.2.2.1
    clear h_diag
    refine ⟨fun hta => ?_, fun hkc huc => ?_⟩
    · have h_2ta1_2b3 : Nat.gcd (2 * t_a + 1) (2 * b + 3) = Nat.gcd (2 * t_a + 1) (tbar_a + 1) :=
        h_368_1.1.2.2.2.1.symm.trans h_368_1.1.2.2.2.2.1
      have h_ta_2b1 : Nat.gcd t_a (2 * b + 1) = Nat.gcd t_a (2 * tbar_a + 1) :=
        h_368_1.1.2.2.1.2.2.1.symm.trans h_368_1.1.2.2.1.2.2.2.1
      rw [(h6_366.1 hta).1, h_368_1.1.1.2.2, (h6_363.1 hta).1,
          h_gcd_mul_left tbar_a (2 * tbar_a + 1) (Nat.gcd (2 * b + 1) G₀₀) (h_cop_k_2k1 tbar_a),
          h_gcd_mul_left tbar_a (2 * tbar_a - 1) (Nat.gcd (2 * b + 1) G₂₂) (h_cop_k_2k_sub1 tbar_a htbar_pos),
          h_gcd_mul_left t_a (2 * t_a - 1) (Nat.gcd (2 * b + 1) G₂₂') (h_cop_k_2k_sub1 t_a hta),
          h_gcd_mul_left (tbar_a + 1) (2 * tbar_a + 1) (Nat.gcd (2 * b + 3) G₀₀) (h_cop_k1_2k1 tbar_a),
          h_gcd_mul_left tbar_a (2 * tbar_a + 1) (Nat.gcd (2 * b + 3) G₂₂) (h_cop_k_2k1 tbar_a),
          h_gcd_mul_left t_a (2 * t_a + 1) (Nat.gcd (2 * b + 3) G₂₂') (h_cop_k_2k1 t_a),
          h_push (tbar_a + 1) (b + 2) _ G₀₀ h_368_1.1.2.1.2.1,
          h_push (2 * tbar_a + 1) (b + 2) _ G₂₂ h_368_1.1.2.1.2.2.2.1,
          h_push (2 * t_a + 1) (b + 2) _ G₂₂' (h_368_1.1.2.1.2.2.2.2 hta).2,
          h_push tbar_a (2 * b + 1) _ G₀₀ h_368_1.1.2.2.1.2.1,
          h_push (2 * tbar_a + 1) (2 * b + 1) _ G₀₀ h_368_1.1.2.2.1.2.2.2.1,
          h_push tbar_a (2 * b + 1) _ G₂₂ h_368_1.1.2.2.1.2.1,
          h_push (2 * tbar_a - 1) (2 * b + 1) _ G₂₂ h_368_1.1.2.2.1.2.2.2.2.2.1,
          h_push t_a (2 * b + 1) _ G₂₂' h_ta_2b1,
          h_push (2 * t_a - 1) (2 * b + 1) _ G₂₂' (h_368_1.1.2.2.1.2.2.2.2.2.2 hta).2,
          h_push (tbar_a + 1) (2 * b + 3) _ G₀₀ h_368_1.1.2.2.2.2.1,
          h_push (2 * tbar_a + 1) (2 * b + 3) _ G₀₀ h_368_1.1.2.2.2.2.2.2.1,
          h_push tbar_a (2 * b + 3) _ G₂₂ h_368_1.1.2.2.2.2.2.2.2.2.1,
          h_push (2 * tbar_a + 1) (2 * b + 3) _ G₂₂ h_368_1.1.2.2.2.2.2.2.1,
          h_push t_a (2 * b + 3) _ G₂₂' (h_368_1.1.2.2.2.2.2.2.2.2.2 hta).2,
          h_push (2 * t_a + 1) (2 * b + 3) _ G₂₂' h_2ta1_2b3,
          h_mul_00_22 (Nat.gcd (2 * t_a + 1) tbar_a),
          h_mul_00_22' (Nat.gcd t_a (2 * tbar_a + 1)),
          h_mul_00_22' (Nat.gcd (2 * t_a + 1) (tbar_a + 1)),
          h_mul_00_22 (Nat.gcd (t_a + 1) (2 * tbar_a + 1))]
      ring
    · have h_2uc1_2d3 : Nat.gcd (2 * u_c + 1) (2 * d + 3) = Nat.gcd (2 * u_c + 1) (r_c + 1) :=
        h_368_1.2.2.2.2.1.symm.trans h_368_1.2.2.2.2.2.1
      have h_uc_2d1 : Nat.gcd u_c (2 * d + 1) = Nat.gcd u_c (2 * r_c + 1) :=
        h_368_1.2.2.2.1.2.2.1.symm.trans h_368_1.2.2.2.1.2.2.2.1
      rw [(h6_366.2 hkc huc).1, h_368_1.2.1.2.2, (h6_363.2 hkc huc).1,
          h_gcd_mul_left r_c (2 * r_c + 1) (Nat.gcd (2 * d + 1) G₀₀) (h_cop_k_2k1 r_c),
          h_gcd_mul_left r_c (2 * r_c - 1) (Nat.gcd (2 * d + 1) G₂₂) (h_cop_k_2k_sub1 r_c hrc_pos),
          h_gcd_mul_left u_c (2 * u_c - 1) (Nat.gcd (2 * d + 1) G₂₂') (h_cop_k_2k_sub1 u_c huc),
          h_gcd_mul_left (r_c + 1) (2 * r_c + 1) (Nat.gcd (2 * d + 3) G₀₀) (h_cop_k1_2k1 r_c),
          h_gcd_mul_left r_c (2 * r_c + 1) (Nat.gcd (2 * d + 3) G₂₂) (h_cop_k_2k1 r_c),
          h_gcd_mul_left u_c (2 * u_c + 1) (Nat.gcd (2 * d + 3) G₂₂') (h_cop_k_2k1 u_c),
          h_push (r_c + 1) (d + 2) _ G₀₀ h_368_1.2.2.1.2.1,
          h_push (2 * r_c + 1) (d + 2) _ G₂₂ h_368_1.2.2.1.2.2.2.1,
          h_push (2 * u_c + 1) (d + 2) _ G₂₂' (h_368_1.2.2.1.2.2.2.2 huc).2,
          h_push r_c (2 * d + 1) _ G₀₀ h_368_1.2.2.2.1.2.1,
          h_push (2 * r_c + 1) (2 * d + 1) _ G₀₀ h_368_1.2.2.2.1.2.2.2.1,
          h_push r_c (2 * d + 1) _ G₂₂ h_368_1.2.2.2.1.2.1,
          h_push (2 * r_c - 1) (2 * d + 1) _ G₂₂ h_368_1.2.2.2.1.2.2.2.2.2.1,
          h_push u_c (2 * d + 1) _ G₂₂' h_uc_2d1,
          h_push (2 * u_c - 1) (2 * d + 1) _ G₂₂' (h_368_1.2.2.2.1.2.2.2.2.2.2 huc).2,
          h_push (r_c + 1) (2 * d + 3) _ G₀₀ h_368_1.2.2.2.2.2.1,
          h_push (2 * r_c + 1) (2 * d + 3) _ G₀₀ h_368_1.2.2.2.2.2.2.2.1,
          h_push r_c (2 * d + 3) _ G₂₂ h_368_1.2.2.2.2.2.2.2.2.2.1,
          h_push (2 * r_c + 1) (2 * d + 3) _ G₂₂ h_368_1.2.2.2.2.2.2.2.1,
          h_push u_c (2 * d + 3) _ G₂₂' (h_368_1.2.2.2.2.2.2.2.2.2.2 huc).2,
          h_push (2 * u_c + 1) (2 * d + 3) _ G₂₂' h_2uc1_2d3,
          h_mul_00_22 (Nat.gcd (2 * u_c + 1) r_c),
          h_mul_00_22' (Nat.gcd u_c (2 * r_c + 1)),
          h_mul_00_22' (Nat.gcd (2 * u_c + 1) (r_c + 1)),
          h_mul_00_22 (Nat.gcd (u_c + 1) (2 * r_c + 1))]
      ring
  exact ⟨h_part1, h_part2⟩

/-- **Four-Window Cross-Domain Five-Shift Divisibility and Off-Origin Collapse (Theorem 370)**:
Let $\alpha \ge 1$ be trapped between consecutive convergents $P_2 / Q_2$ and $P_3 / Q_3$, and let
$p < Q_3$ with $Q_2 \nmid p$, $q = \lfloor \alpha p \rfloor$, $p = a b$ ($b > 0$), $q = c d$ ($d > 0$).
Let $W_{\mathrm{four}} = \gcd(\gcd(W_U, W_{\bar{U}}), \gcd(W_W, W_{\bar{W}}))$ be the 4-branch resonant window intersection.
1. **Unconditional Common-Divisor Origin Absorption and 5-Shift / 4-Shift Cross-Domain Divisibilities**:
   - **Common Divisor at Origin**:
     $$\gcd(\gcd(b, G_{00}), \gcd(d, G_{00})) = \gcd(\gcd(t_a, \bar{t}_a), \gcd(\gcd(u_c, r_c), G_{00})) = \gcd(b, d),$$
     and $\gcd(b, d) \mid \gcd(W_{\mathrm{four}}, G_{00})$ and $\gcd(b, d) \mid \gcd(W_{\mathrm{four}}, G_{\mathrm{all}})$.
   - **Unconditional Cross-Domain Shift Divisibilities**:
     - For $1 \le k_c$:
       $$\gcd(W_{\mathrm{four}}, G_{00}) \mid \gcd\big(b(b + 1)(b + 2)(2b + 1)(2b + 3),\, d(d + 1)(d + 2)(2d + 1)(2d + 3)\big),$$
       $$\gcd(W_{\mathrm{four}}, G_{22}) \mid \gcd\big((b + 1)(b + 2)(2b + 1)(2b + 3),\, (d + 1)(d + 2)(2d + 1)(2d + 3)\big).$$
     - For $1 \le t_a$, $1 \le k_c$, $1 \le u_c$:
       $$\gcd(W_{\mathrm{four}}, G_{22}') \mid \gcd\big((b + 1)(b + 2)(2b + 1)(2b + 3),\, (d + 1)(d + 2)(2d + 1)(2d + 3)\big),$$
       $$\gcd(W_{\mathrm{four}}, G_{00} G_{22} G_{22}') \mid \gcd\big(b(b + 1)(b + 2)(2b + 1)(2b + 3),\, d(d + 1)(d + 2)(2d + 1)(2d + 3)\big).$$
2. **6-Coprime Anti-Diagonal $(b + 1, d + 1)$ Collapse, Off-Origin 4-Shift Bound, and Global 5-Shift Bound**:
   When $\gcd(p, 6) = \gcd(q, 6) = 1$, for $1 \le t_a$, $1 \le k_c$, $1 \le u_c$:
   - **Anti-Diagonal 1-Shift Collapse**:
     $$\gcd(W_{\mathrm{four}}, G_{01} G_{01}' G_{10} G_{10}') \mid \gcd(b + 1, d + 1).$$
   - **Off-Origin 6-Component 4-Shift Bound**:
     $$\gcd(W_{\mathrm{four}}, G_{01} G_{01}' G_{10} G_{10}' G_{22} G_{22}') \mid
       \gcd\big((b + 1)(b + 2)(2b + 1)(2b + 3),\, (d + 1)(d + 2)(2d + 1)(2d + 3)\big).$$
   - **Full 7-Component ($G_{\mathrm{all}}$) 5-Shift Bound**:
     $$\gcd(W_{\mathrm{four}}, G_{\mathrm{all}}) \mid
       \gcd\big(b(b + 1)(b + 2)(2b + 1)(2b + 3),\, d(d + 1)(d + 2)(2d + 1)(2d + 3)\big).$$ -/
theorem three_layer_four_window_cross_domain_five_shift_divisibility_and_off_origin_collapse_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬(Q₂ ∣ p))
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    let G₀₀ := Nat.gcd p q
    let G₀₁ := Nat.gcd p (q + 1)
    let G₁₀ := Nat.gcd (p - 1) q
    let G₂₂ := Nat.gcd (2 * p - 1) (2 * q + 1)
    let G₀₁' := Nat.gcd p (q - 1)
    let G₁₀' := Nat.gcd (p + 1) q
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let G_all := G₀₀ * G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂'
    let Q_U := (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)
    let S_U := (p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)
    let Q_Ubar := (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)
    let S_Ubar := (p - tbar_a + (tbar_a - p)) *
                  (p - (tbar_a + 1) + ((tbar_a + 1) - p)) *
                  (2 * p - (2 * tbar_a + 1) + ((2 * tbar_a + 1) - 2 * p))
    let Q_W := (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)
    let S_W := (q - u_c + (u_c - q)) *
               (q - (u_c + 1) + ((u_c + 1) - q)) *
               (2 * q - (2 * u_c + 1) + ((2 * u_c + 1) - 2 * q))
    let Q_Wbar := (d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)
    let S_Wbar := (q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)
    let W_U := Nat.gcd Q_U S_U
    let W_Ubar := Nat.gcd Q_Ubar S_Ubar
    let W_W := Nat.gcd Q_W S_W
    let W_Wbar := Nat.gcd Q_Wbar S_Wbar
    let W_four := Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)
    q = c * d →
    -- 1. Unconditional common-divisor origin absorption and 5-shift / 4-shift cross-domain divisibilities
    ((Nat.gcd (Nat.gcd b G₀₀) (Nat.gcd d G₀₀) = Nat.gcd b d ∧
      Nat.gcd (Nat.gcd t_a tbar_a) (Nat.gcd (Nat.gcd u_c r_c) G₀₀) = Nat.gcd b d ∧
      Nat.gcd b d ∣ Nat.gcd W_four G₀₀ ∧
      Nat.gcd b d ∣ Nat.gcd W_four G_all) ∧
     (1 ≤ k_c →
      Nat.gcd W_four G₀₀ ∣
        Nat.gcd (b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))
                (d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) ∧
      Nat.gcd W_four G₂₂ ∣
        Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))
                ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3))) ∧
     (1 ≤ t_a → 1 ≤ k_c → 1 ≤ u_c →
      Nat.gcd W_four G₂₂' ∣
        Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))
                ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) ∧
      Nat.gcd W_four (G₀₀ * G₂₂ * G₂₂') ∣
        Nat.gcd (b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))
                (d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)))) ∧
    -- 2. 6-coprime anti-diagonal 1-shift, off-origin 4-shift, and global 5-shift bounds
    (Nat.Coprime p 6 → Nat.Coprime q 6 → 1 ≤ t_a → 1 ≤ k_c → 1 ≤ u_c →
     Nat.gcd W_four (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣ Nat.gcd (b + 1) (d + 1) ∧
     Nat.gcd W_four (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') ∣
       Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))
               ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) ∧
     Nat.gcd W_four G_all ∣
       Nat.gcd (b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))
               (d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G₀₁' G₁₀' G₂₂' G_all
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar W_four hq_fac
  have h_340 := three_layer_cross_divisor_and_common_divisor_resonant_window_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hd_Wfour : Nat.gcd b d ∣ W_four := h_340.1.1.2.2.1.2.2.2.2
  clear h_340
  have hd_bd_00 : Nat.gcd b d ∣ G₀₀ :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left b d) ⟨a, by rw [hp_fac, mul_comm]⟩)
                (dvd_trans (Nat.gcd_dvd_right b d) ⟨c, by rw [hq_fac, mul_comm]⟩)
  have h_359 := three_layer_three_shift_complement_factorization_and_joint_window_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_359_anti := h_359.2
  clear h_359
  have h_366 := three_layer_joint_window_five_shift_ensemble_and_global_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_366_pr := h_366.1.1
  have h_366_fl := h_366.1.2
  have h_366_6 := h_366.2
  clear h_366
  have h_368 := three_layer_outer_shift_cross_remainder_equivalences_and_pure_grid_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hb_G00 : Nat.gcd b G₀₀ = Nat.gcd (Nat.gcd t_a tbar_a) G₀₀ := h_368.1.1.1.2.2
  have hd_G00 : Nat.gcd d G₀₀ = Nat.gcd (Nat.gcd u_c r_c) G₀₀ := h_368.1.2.1.2.2
  clear h_368
  have h_cross_dvd : ∀ A B G M N : ℕ,
      Nat.gcd A G ∣ M → Nat.gcd B G ∣ N →
      Nat.gcd (Nat.gcd A B) G ∣ Nat.gcd M N := by
    intro A B G M N hA hB
    exact Nat.dvd_gcd
      (dvd_trans (Nat.gcd_dvd_gcd_of_dvd_left G (Nat.gcd_dvd_left A B)) hA)
      (dvd_trans (Nat.gcd_dvd_gcd_of_dvd_left G (Nat.gcd_dvd_right A B)) hB)
  have h_gcd_dup : ∀ A B G : ℕ, Nat.gcd A (Nat.gcd B G) = Nat.gcd (Nat.gcd A G) (Nat.gcd B G) := by
    intro A B G
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left A _) (dvd_trans (Nat.gcd_dvd_right A _) (Nat.gcd_dvd_right B G)))
        (Nat.gcd_dvd_right A _)
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left A G))
        (Nat.gcd_dvd_right _ _)
  -- 1. Unconditional common-divisor origin absorption and 5-shift / 4-shift cross-domain divisibilities
  have h_bd_00 : Nat.gcd (Nat.gcd b G₀₀) (Nat.gcd d G₀₀) = Nat.gcd b d := by
    rw [← h_gcd_dup b d G₀₀, ← Nat.gcd_assoc b d G₀₀, Nat.gcd_eq_left hd_bd_00]
  have h_rem_bd : Nat.gcd (Nat.gcd t_a tbar_a) (Nat.gcd (Nat.gcd u_c r_c) G₀₀) = Nat.gcd b d := by
    rw [h_gcd_dup (Nat.gcd t_a tbar_a) (Nat.gcd u_c r_c) G₀₀, ← hb_G00, ← hd_G00, h_bd_00]
  have hd_four_00 : Nat.gcd b d ∣ Nat.gcd W_four G₀₀ := Nat.dvd_gcd hd_Wfour hd_bd_00
  have hd_four_all : Nat.gcd b d ∣ Nat.gcd W_four G_all :=
    Nat.dvd_gcd hd_Wfour
      (dvd_trans hd_bd_00 ⟨G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂', by ring⟩)
  have h_part1_kc : 1 ≤ k_c →
      Nat.gcd W_four G₀₀ ∣
        Nat.gcd (b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))
                (d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) ∧
      Nat.gcd W_four G₂₂ ∣
        Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))
                ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) := by
    intro hkc
    exact ⟨h_cross_dvd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar) G₀₀ _ _
             h_366_pr.1.1 (h_366_fl.1 hkc).1,
           h_cross_dvd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar) G₂₂ _ _
             h_366_pr.1.2 (h_366_fl.1 hkc).2⟩
  have h_part1_full : 1 ≤ t_a → 1 ≤ k_c → 1 ≤ u_c →
      Nat.gcd W_four G₂₂' ∣
        Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))
                ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) ∧
      Nat.gcd W_four (G₀₀ * G₂₂ * G₂₂') ∣
        Nat.gcd (b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))
                (d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) := by
    intro hta hkc huc
    exact ⟨h_cross_dvd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar) G₂₂' _ _
             (h_366_pr.2 hta).1 (h_366_fl.2 hkc huc).1,
           h_cross_dvd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂') _ _
             (h_366_pr.2 hta).2.2 (h_366_fl.2 hkc huc).2.2⟩
  -- 2. 6-coprime anti-diagonal 1-shift, off-origin 4-shift, and global 5-shift bounds
  have h_part2 : Nat.Coprime p 6 → Nat.Coprime q 6 → 1 ≤ t_a → 1 ≤ k_c → 1 ≤ u_c →
      Nat.gcd W_four (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣ Nat.gcd (b + 1) (d + 1) ∧
      Nat.gcd W_four (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') ∣
        Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))
                ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) ∧
      Nat.gcd W_four G_all ∣
        Nat.gcd (b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))
                (d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) := by
    intro hp6 hq6 hta hkc huc
    have h_anti := h_359_anti hp6 hq6
    have hd_anti_pr : Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣ b + 1 :=
      dvd_trans (h_anti.1.2 hta).2.2.2.2 (Nat.gcd_dvd_left (b + 1) _)
    have hd_anti_fl : Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣ d + 1 :=
      dvd_trans (h_anti.2.2 hkc huc).2.2.2.2 (Nat.gcd_dvd_left (d + 1) _)
    have hd_anti_four : Nat.gcd W_four (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣ Nat.gcd (b + 1) (d + 1) :=
      h_cross_dvd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') (b + 1) (d + 1)
        hd_anti_pr hd_anti_fl
    have h6_366 := h_366_6 hp6 hq6
    have hd_all_four : Nat.gcd W_four G_all ∣
        Nat.gcd (b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))
                (d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) :=
      h_cross_dvd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar) G_all _ _
        (h6_366.1 hta).2 (h6_366.2 hkc huc).2
    have h_352 := three_layer_seven_component_odd_global_ensemble_and_consecutive_triple_absorption_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have hp2 : Nat.Coprime p 2 := hp6.coprime_dvd_right ⟨3, rfl⟩
    have hq2 : Nat.Coprime q 2 := hq6.coprime_dvd_right ⟨3, rfl⟩
    have h_mul7 := (h_352.1.2 hp2 hq2).2.1
    clear h_352
    have h_357 := three_layer_six_coprime_anti_diagonal_collapse_and_five_factor_window_ensemble_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have h_mul_diag3 := h_357.2.1
    clear h_357
    have h_dvd_shift : ∀ W M G : ℕ, Nat.gcd W (Nat.gcd M G) ∣ M :=
      fun W M G => dvd_trans (Nat.gcd_dvd_right W (Nat.gcd M G)) (Nat.gcd_dvd_left M G)
    have h_dvd_3shift : ∀ A B C M G₁ G₂ G₃ : ℕ,
        (∀ X : ℕ, Nat.gcd X (G₁ * G₂ * G₃) = Nat.gcd X G₁ * Nat.gcd X G₂ * Nat.gcd X G₃) →
        Nat.gcd A (Nat.gcd M G₁) * Nat.gcd B (Nat.gcd M G₂) * Nat.gcd C (Nat.gcd M G₃) ∣ M := by
      intro A B C M G₁ G₂ G₃ h_mul
      have h1 : Nat.gcd A (Nat.gcd M G₁) * Nat.gcd B (Nat.gcd M G₂) * Nat.gcd C (Nat.gcd M G₃) ∣
          Nat.gcd M G₁ * Nat.gcd M G₂ * Nat.gcd M G₃ :=
        Nat.mul_dvd_mul
          (Nat.mul_dvd_mul (Nat.gcd_dvd_right A _) (Nat.gcd_dvd_right B _))
          (Nat.gcd_dvd_right C _)
      rw [← h_mul M] at h1
      exact dvd_trans h1 (Nat.gcd_dvd_left M (G₁ * G₂ * G₃))
    have h_off_dvd_Gall : ∀ W : ℕ,
        Nat.gcd W (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') * Nat.gcd W G₀₀ = Nat.gcd W G_all := by
      intro W
      have hc_00_off : Nat.Coprime (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') G₀₀ := by
        have h_352 := three_layer_seven_component_odd_global_ensemble_and_consecutive_triple_absorption_of_lt_Q₃
          hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
        have hc1 := (h_352.1.2 hp2 hq2).1.1
        have hc2 := (h_352.1.2 hp2 hq2).1.2.1
        clear h_352
        have h_eq : G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂' =
            (G₀₁ * G₁₀ * G₂₂) * (G₀₁' * G₁₀' * G₂₂') := by ring
        rw [h_eq]
        exact (hc1.mul_right hc2).symm
      rw [← hc_00_off.gcd_mul W,
          show (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') * G₀₀ = G_all by ring]
    have h_mul6 : ∀ X : ℕ,
        Nat.gcd X (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') =
          Nat.gcd X G₀₁ * Nat.gcd X G₀₁' * Nat.gcd X G₁₀ * Nat.gcd X G₁₀' *
          Nat.gcd X G₂₂ * Nat.gcd X G₂₂' := by
      intro X
      have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h => hp_ndvd (h ▸ dvd_zero Q₂))
      have hG00_pos : 0 < Nat.gcd X G₀₀ :=
        Nat.gcd_pos_of_pos_right X (Nat.gcd_pos_of_pos_left q hp_pos)
      apply Nat.eq_of_mul_eq_mul_right hG00_pos
      rw [h_off_dvd_Gall X, h_mul7 X]
      ring
    have hd_off_pr : Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') ∣
        (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3) := by
      have h_abs_div : ∀ W M G H : ℕ, G ∣ H → Nat.gcd W H ∣ Nat.gcd M H →
          Nat.gcd W G = Nat.gcd (Nat.gcd W M) G := by
        intro W M G H hdGH hdWM
        have hd1 : Nat.gcd W G ∣ M :=
          dvd_trans (Nat.gcd_dvd_gcd_of_dvd_right W hdGH)
            (dvd_trans hdWM (Nat.gcd_dvd_left M H))
        rw [Nat.gcd_assoc W M G, Nat.gcd_comm M G, ← Nat.gcd_assoc W G M, Nat.gcd_eq_left hd1]
      have hd_anti := (h_anti.1.2 hta).2.2.2.2
      have h01 := h_abs_div (Nat.gcd W_U W_Ubar) (b + 1) G₀₁ (G₀₁ * G₀₁' * G₁₀ * G₁₀')
        ⟨G₀₁' * G₁₀ * G₁₀', by ring⟩ hd_anti
      have h01' := h_abs_div (Nat.gcd W_U W_Ubar) (b + 1) G₀₁' (G₀₁ * G₀₁' * G₁₀ * G₁₀')
        ⟨G₀₁ * G₁₀ * G₁₀', by ring⟩ hd_anti
      have h10 := h_abs_div (Nat.gcd W_U W_Ubar) (b + 1) G₁₀ (G₀₁ * G₀₁' * G₁₀ * G₁₀')
        ⟨G₀₁ * G₀₁' * G₁₀', by ring⟩ hd_anti
      have h10' := h_abs_div (Nat.gcd W_U W_Ubar) (b + 1) G₁₀' (G₀₁ * G₀₁' * G₁₀ * G₁₀')
        ⟨G₀₁ * G₀₁' * G₁₀, by ring⟩ hd_anti
      have h_365 := three_layer_universal_five_shift_target_decomposition_and_joint_window_four_shift_g22_reduction_of_lt_Q₃
        hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
      have h_365_pr := h_365.2.1
      clear h_365
      have h_360 := three_layer_form_two_reflection_and_shifted_divisor_window_invariance_of_lt_Q₃
        hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
      have h22_b1 : Nat.gcd W_U (Nat.gcd (b + 1) G₂₂) =
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₂₂ := by
        rw [Nat.gcd_assoc (Nat.gcd W_U W_Ubar) (b + 1) G₂₂, h_360.1.2.1.1.2.2.2.2]
      have h22'_b1 : Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') =
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₂₂' := by
        rw [Nat.gcd_assoc (Nat.gcd W_U W_Ubar) (b + 1) G₂₂', (h_360.1.2.1.2 hta).2.1.2.2.2]
      clear h_360
      have h_b1_6 :
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₀₁ *
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₀₁' *
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₁₀ *
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₁₀' *
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₂₂ *
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₂₂' ∣ b + 1 := by
        rw [← h_mul6 (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1))]
        exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right (Nat.gcd W_U W_Ubar) (b + 1))
      have h_2b2 :
          Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
          Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂') ∣ b + 2 := by
        have h := h_dvd_3shift 1 (2 * tbar_a + 1) (2 * t_a + 1) (b + 2) G₀₀ G₂₂ G₂₂' h_mul_diag3
        rwa [Nat.gcd_one_left, one_mul] at h
      have h_2b1 :
          Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) *
          Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂') ∣ 2 * b + 1 := by
        have h := h_dvd_3shift 1 (tbar_a * (2 * tbar_a - 1)) (t_a * (2 * t_a - 1))
          (2 * b + 1) G₀₀ G₂₂ G₂₂' h_mul_diag3
        rwa [Nat.gcd_one_left, one_mul] at h
      have h_2b3 :
          Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) *
          Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂') ∣ 2 * b + 3 := by
        have h := h_dvd_3shift 1 (tbar_a * (2 * tbar_a + 1)) (t_a * (2 * t_a + 1))
          (2 * b + 3) G₀₀ G₂₂ G₂₂' h_mul_diag3
        rwa [Nat.gcd_one_left, one_mul] at h
      have h_off_eq :
          Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') =
            (Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₀₁ *
             Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₀₁' *
             Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₁₀ *
             Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₁₀' *
             Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₂₂ *
             Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (b + 1)) G₂₂') *
            (Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
             Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂')) *
            (Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) *
             Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂')) *
            (Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) *
             Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) := by
        rw [h_mul6 (Nat.gcd W_U W_Ubar), h_365_pr.2.1, h_365_pr.2.2 hta,
            h01, h01', h10, h10', h22_b1, h22'_b1]
        ring
      rw [h_off_eq]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul h_b1_6 h_2b2) h_2b1) h_2b3
    have hd_off_fl : Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') ∣
        (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3) := by
      have h_abs_div : ∀ W M G H : ℕ, G ∣ H → Nat.gcd W H ∣ Nat.gcd M H →
          Nat.gcd W G = Nat.gcd (Nat.gcd W M) G := by
        intro W M G H hdGH hdWM
        have hd1 : Nat.gcd W G ∣ M :=
          dvd_trans (Nat.gcd_dvd_gcd_of_dvd_right W hdGH)
            (dvd_trans hdWM (Nat.gcd_dvd_left M H))
        rw [Nat.gcd_assoc W M G, Nat.gcd_comm M G, ← Nat.gcd_assoc W G M, Nat.gcd_eq_left hd1]
      have hd_anti := (h_anti.2.2 hkc huc).2.2.2.2
      have h01 := h_abs_div (Nat.gcd W_W W_Wbar) (d + 1) G₀₁ (G₀₁ * G₀₁' * G₁₀ * G₁₀')
        ⟨G₀₁' * G₁₀ * G₁₀', by ring⟩ hd_anti
      have h01' := h_abs_div (Nat.gcd W_W W_Wbar) (d + 1) G₀₁' (G₀₁ * G₀₁' * G₁₀ * G₁₀')
        ⟨G₀₁ * G₁₀ * G₁₀', by ring⟩ hd_anti
      have h10 := h_abs_div (Nat.gcd W_W W_Wbar) (d + 1) G₁₀ (G₀₁ * G₀₁' * G₁₀ * G₁₀')
        ⟨G₀₁ * G₀₁' * G₁₀', by ring⟩ hd_anti
      have h10' := h_abs_div (Nat.gcd W_W W_Wbar) (d + 1) G₁₀' (G₀₁ * G₀₁' * G₁₀ * G₁₀')
        ⟨G₀₁ * G₀₁' * G₁₀, by ring⟩ hd_anti
      have h_365 := three_layer_universal_five_shift_target_decomposition_and_joint_window_four_shift_g22_reduction_of_lt_Q₃
        hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
      have h_365_fl := h_365.2.2
      clear h_365
      have h_360 := three_layer_form_two_reflection_and_shifted_divisor_window_invariance_of_lt_Q₃
        hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
      have h22_d1 : Nat.gcd W_W (Nat.gcd (d + 1) G₂₂) =
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₂₂ := by
        rw [Nat.gcd_assoc (Nat.gcd W_W W_Wbar) (d + 1) G₂₂, (h_360.1.2.2.1.2 hkc).2.2.2]
      have h22'_d1 : Nat.gcd W_W (Nat.gcd (d + 1) G₂₂') =
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₂₂' := by
        rw [Nat.gcd_assoc (Nat.gcd W_W W_Wbar) (d + 1) G₂₂', ((h_360.1.2.2.2 huc).2 hkc).1.2.2.2]
      clear h_360
      have h_d1_6 :
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₀₁ *
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₀₁' *
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₁₀ *
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₁₀' *
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₂₂ *
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₂₂' ∣ d + 1 := by
        rw [← h_mul6 (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1))]
        exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right (Nat.gcd W_W W_Wbar) (d + 1))
      have h_2d2 :
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
          Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂') ∣ d + 2 := by
        have h := h_dvd_3shift 1 (2 * r_c + 1) (2 * u_c + 1) (d + 2) G₀₀ G₂₂ G₂₂' h_mul_diag3
        rwa [Nat.gcd_one_left, one_mul] at h
      have h_2d1 :
          Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) *
          Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂') ∣ 2 * d + 1 := by
        have h := h_dvd_3shift 1 (r_c * (2 * r_c - 1)) (u_c * (2 * u_c - 1))
          (2 * d + 1) G₀₀ G₂₂ G₂₂' h_mul_diag3
        rwa [Nat.gcd_one_left, one_mul] at h
      have h_2d3 :
          Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) *
          Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂') ∣ 2 * d + 3 := by
        have h := h_dvd_3shift 1 (r_c * (2 * r_c + 1)) (u_c * (2 * u_c + 1))
          (2 * d + 3) G₀₀ G₂₂ G₂₂' h_mul_diag3
        rwa [Nat.gcd_one_left, one_mul] at h
      have h_off_eq :
          Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') =
            (Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₀₁ *
             Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₀₁' *
             Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₁₀ *
             Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₁₀' *
             Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₂₂ *
             Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (d + 1)) G₂₂') *
            (Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
             Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂')) *
            (Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) *
             Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂')) *
            (Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) *
             Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')) := by
        rw [h_mul6 (Nat.gcd W_W W_Wbar), (h_365_fl.1 hkc).2, h_365_fl.2 hkc huc,
            h01, h01', h10, h10', h22_d1, h22'_d1]
        ring
      rw [h_off_eq]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul h_d1_6 h_2d2) h_2d1) h_2d3
    have hd_off_four : Nat.gcd W_four (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') ∣
        Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3))
                ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) :=
      h_cross_dvd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)
        (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') _ _ hd_off_pr hd_off_fl
    exact ⟨hd_anti_four, hd_off_four, hd_all_four⟩
  exact ⟨⟨⟨h_bd_00, h_rem_bd, hd_four_00, hd_four_all⟩, h_part1_kc, h_part1_full⟩, h_part2⟩

/-- **Three-Layer Five-Shift Pairwise Coprimality and Codivisor Origin Descent Theorem
(Theorem 371)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Five-Shift Pairwise Coprimality and Mod-6 GCD Laws**:
   For every $M \in \mathbb{N}$:
   - Seven of the ten pairs among $\{M, M + 1, M + 2, 2M + 1, 2M + 3\}$ are unconditionally coprime:
     $$\operatorname{Coprime}(M, M + 1), \quad \operatorname{Coprime}(M, 2M + 1), \quad
       \operatorname{Coprime}(M + 1, M + 2), \quad \operatorname{Coprime}(M + 1, 2M + 1),$$
     $$\operatorname{Coprime}(M + 1, 2M + 3), \quad \operatorname{Coprime}(M + 2, 2M + 3), \quad
       \operatorname{Coprime}(2M + 1, 2M + 3),$$
   - Consequently, $M + 1$ is unconditionally coprime to the product of the other four shifts:
     $$\operatorname{Coprime}\big(M + 1,\, M (M + 2) (2M + 1) (2M + 3)\big),$$
     $$\operatorname{Coprime}\big(2M + 1,\, M (M + 1) (2M + 3)\big), \quad
       \operatorname{Coprime}\big(2M + 3,\, (M + 1) (M + 2) (2M + 1)\big),$$
   - The remaining three pairs satisfy exact mod-2 and mod-3 GCD laws:
     $$\gcd(M, M + 2) = \gcd(M, 2), \quad \gcd(M, 2M + 3) = \gcd(M, 3), \quad
       \gcd(M + 2, 2M + 1) = \gcd(M + 2, 3),$$
   - Whenever $\operatorname{Coprime}(M, 6)$, $M$ is coprime to all four shifted factors:
     $$\operatorname{Coprime}\big(M,\, (M + 1) (M + 2) (2M + 1) (2M + 3)\big).$$
2. **Unconditional Codivisor Descent for $(b + 1, 2b + 1)$ and $(d + 1, 2d + 1)$**:
   Since $p = a b$, $q = c d$, $\operatorname{Coprime}(b + 1, b)$, $\operatorname{Coprime}(2b + 1, b)$,
   $\operatorname{Coprime}(d + 1, d)$, and $\operatorname{Coprime}(2d + 1, d)$:
   $$\gcd(b + 1, G_{00}) = \gcd(b + 1, \gcd(a, q)), \quad
     \gcd(b + 1, G_{01}) = \gcd(b + 1, \gcd(a, q + 1)), \quad
     \gcd(b + 1, G_{01}') = \gcd(b + 1, \gcd(a, q - 1)),$$
   $$\gcd(2b + 1, G_{00}) = \gcd(2b + 1, \gcd(a, q)), \quad
     \gcd(2d + 1, G_{00}) = \gcd(2d + 1, \gcd(p, c)),$$
   $$\gcd(d + 1, G_{00}) = \gcd(d + 1, \gcd(p, c)), \quad
     \gcd(d + 1, G_{10}) = \gcd(d + 1, \gcd(p - 1, c)), \quad
     \gcd(d + 1, G_{10}') = \gcd(d + 1, \gcd(p + 1, c)).$$
3. **Six-Coprime Full Four-Shift Codivisor Descent and Exact Divisor Extraction**:
   - When $\operatorname{Coprime}(b, 6)$:
     $$\gcd\big((b + 1)(b + 2)(2b + 1)(2b + 3),\, G_{00}\big)
       = \gcd\big((b + 1)(b + 2)(2b + 1)(2b + 3),\, \gcd(a, q)\big),$$
     $$\gcd(\gcd(W_U, W_{\bar{U}}), G_{00}) \mid
       \gcd(b, G_{00}) \cdot \gcd\big((b + 1)(b + 2)(2b + 1)(2b + 3),\, \gcd(a, q)\big),$$
     $$\gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{00}),\, b\big) = \gcd(b, G_{00}), \quad
       (1 \le t_a \implies \gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{00} G_{22} G_{22}'),\, b\big) = \gcd(b, G_{00})),$$
   - When $\operatorname{Coprime}(d, 6)$ and $1 \le k_c$:
     $$\gcd\big((d + 1)(d + 2)(2d + 1)(2d + 3),\, G_{00}\big)
       = \gcd\big((d + 1)(d + 2)(2d + 1)(2d + 3),\, \gcd(p, c)\big),$$
     $$\gcd(\gcd(W_W, W_{\bar{W}}), G_{00}) \mid
       \gcd(d, G_{00}) \cdot \gcd\big((d + 1)(d + 2)(2d + 1)(2d + 3),\, \gcd(p, c)\big),$$
     $$\gcd\big(\gcd(\gcd(W_W, W_{\bar{W}}), G_{00}),\, d\big) = \gcd(d, G_{00}), \quad
       (1 \le u_c \implies \gcd\big(\gcd(\gcd(W_W, W_{\bar{W}}), G_{00} G_{22} G_{22}'),\, d\big) = \gcd(d, G_{00})).$$ -/
theorem three_layer_five_shift_coprimality_and_codivisor_origin_descent_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α)
    (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    let G₀₀ := Nat.gcd p q
    let G₀₁ := Nat.gcd p (q + 1)
    let G₁₀ := Nat.gcd (p - 1) q
    let G₂₂ := Nat.gcd (2 * p - 1) (2 * q + 1)
    let G₀₁' := Nat.gcd p (q - 1)
    let G₁₀' := Nat.gcd (p + 1) q
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let Q_U := (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)
    let S_U := (p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)
    let Q_Ubar := (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)
    let S_Ubar := ((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
      ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))
    let Q_W := (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)
    let S_W := ((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
      ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q))
    let Q_Wbar := (d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)
    let S_Wbar := (q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)
    let W_U := Nat.gcd Q_U S_U
    let W_Ubar := Nat.gcd Q_Ubar S_Ubar
    let W_W := Nat.gcd Q_W S_W
    let W_Wbar := Nat.gcd Q_Wbar S_Wbar
    q = c * d →
    -- 1. Universal five-shift pairwise coprimality and mod-6 GCD laws
    (∀ M : ℕ,
      (Nat.Coprime M (M + 1) ∧
       Nat.Coprime M (2 * M + 1) ∧
       Nat.Coprime (M + 1) (M + 2) ∧
       Nat.Coprime (M + 1) (2 * M + 1) ∧
       Nat.Coprime (M + 1) (2 * M + 3) ∧
       Nat.Coprime (M + 2) (2 * M + 3) ∧
       Nat.Coprime (2 * M + 1) (2 * M + 3)) ∧
      (Nat.Coprime (M + 1) (M * (M + 2) * (2 * M + 1) * (2 * M + 3)) ∧
       Nat.Coprime (2 * M + 1) (M * (M + 1) * (2 * M + 3)) ∧
       Nat.Coprime (2 * M + 3) ((M + 1) * (M + 2) * (2 * M + 1))) ∧
      (Nat.gcd M (M + 2) = Nat.gcd M 2 ∧
       Nat.gcd M (2 * M + 3) = Nat.gcd M 3 ∧
       Nat.gcd (M + 2) (2 * M + 1) = Nat.gcd (M + 2) 3) ∧
      (Nat.Coprime M 6 →
       Nat.Coprime M (M + 2) ∧
       Nat.Coprime M (2 * M + 3) ∧
       Nat.Coprime M ((M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)))) ∧
    -- 2. Unconditional codivisor descent for (b + 1, 2b + 1) and (d + 1, 2d + 1)
    ((Nat.gcd (b + 1) G₀₀ = Nat.gcd (b + 1) (Nat.gcd a q) ∧
      Nat.gcd (b + 1) G₀₁ = Nat.gcd (b + 1) (Nat.gcd a (q + 1)) ∧
      Nat.gcd (b + 1) G₀₁' = Nat.gcd (b + 1) (Nat.gcd a (q - 1)) ∧
      Nat.gcd (2 * b + 1) G₀₀ = Nat.gcd (2 * b + 1) (Nat.gcd a q)) ∧
     (Nat.gcd (d + 1) G₀₀ = Nat.gcd (d + 1) (Nat.gcd p c) ∧
      Nat.gcd (d + 1) G₁₀ = Nat.gcd (d + 1) (Nat.gcd (p - 1) c) ∧
      Nat.gcd (d + 1) G₁₀' = Nat.gcd (d + 1) (Nat.gcd (p + 1) c) ∧
      Nat.gcd (2 * d + 1) G₀₀ = Nat.gcd (2 * d + 1) (Nat.gcd p c))) ∧
    -- 3. Six-coprime full four-shift codivisor descent and exact divisor extraction
    ((Nat.Coprime b 6 →
      Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) G₀₀ =
        Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) (Nat.gcd a q) ∧
      Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ ∣
        Nat.gcd b G₀₀ * Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) (Nat.gcd a q) ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) b = Nat.gcd b G₀₀ ∧
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂')) b = Nat.gcd b G₀₀)) ∧
     (Nat.Coprime d 6 → 1 ≤ k_c →
      Nat.gcd ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) G₀₀ =
        Nat.gcd ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) (Nat.gcd p c) ∧
      Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ ∣
        Nat.gcd d G₀₀ * Nat.gcd ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) (Nat.gcd p c) ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) d = Nat.gcd d G₀₀ ∧
      (1 ≤ u_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂')) d = Nat.gcd d G₀₀))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G₀₁' G₁₀' G₂₂'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_366 := three_layer_joint_window_five_shift_ensemble_and_global_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_366_pr := h_366.1.1
  have h_366_fl := h_366.1.2
  clear h_366
  have h_348 := three_layer_cross_domain_window_tot_prime_and_consecutive_triple_divisor_synthesis_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hb_abs_00 : Nat.gcd b G₀₀ ∣ Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ :=
    Nat.dvd_gcd h_348.2.2.1.1 (Nat.gcd_dvd_right b G₀₀)
  have hd_abs_00 : Nat.gcd d G₀₀ ∣ Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ :=
    Nat.dvd_gcd h_348.2.2.2.1.1 (Nat.gcd_dvd_right d G₀₀)
  clear h_348
  -- 1. Universal five-shift pairwise coprimality and mod-6 GCD laws
  have h_part1 : ∀ M : ℕ,
      (Nat.Coprime M (M + 1) ∧
       Nat.Coprime M (2 * M + 1) ∧
       Nat.Coprime (M + 1) (M + 2) ∧
       Nat.Coprime (M + 1) (2 * M + 1) ∧
       Nat.Coprime (M + 1) (2 * M + 3) ∧
       Nat.Coprime (M + 2) (2 * M + 3) ∧
       Nat.Coprime (2 * M + 1) (2 * M + 3)) ∧
      (Nat.Coprime (M + 1) (M * (M + 2) * (2 * M + 1) * (2 * M + 3)) ∧
       Nat.Coprime (2 * M + 1) (M * (M + 1) * (2 * M + 3)) ∧
       Nat.Coprime (2 * M + 3) ((M + 1) * (M + 2) * (2 * M + 1))) ∧
      (Nat.gcd M (M + 2) = Nat.gcd M 2 ∧
       Nat.gcd M (2 * M + 3) = Nat.gcd M 3 ∧
       Nat.gcd (M + 2) (2 * M + 1) = Nat.gcd (M + 2) 3) ∧
      (Nat.Coprime M 6 →
       Nat.Coprime M (M + 2) ∧
       Nat.Coprime M (2 * M + 3) ∧
       Nat.Coprime M ((M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3))) := by
    intro M
    have hc_m_m1 : Nat.Coprime M (M + 1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right M)
    have hc_m_2m1 : Nat.Coprime M (2 * M + 1) := by
      rw [show 2 * M + 1 = 1 + 2 * M by ring, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right M
    have hc_m1_m2 : Nat.Coprime (M + 1) (M + 2) := by
      rw [show M + 2 = (M + 1) + 1 by ring]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (M + 1))
    have hc_m1_2m1 : Nat.Coprime (M + 1) (2 * M + 1) := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hd1 : Nat.gcd (M + 1) (2 * M + 1) ∣ (2 * M + 1) + 1 := by
        rw [show (2 * M + 1) + 1 = 2 * (M + 1) by ring]
        exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left (M + 1) (2 * M + 1)) 2
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right (M + 1) (2 * M + 1))).mp hd1
    have hc_m1_2m3 : Nat.Coprime (M + 1) (2 * M + 3) := by
      rw [show 2 * M + 3 = 1 + 2 * (M + 1) by ring, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right (M + 1)
    have hc_m2_2m3 : Nat.Coprime (M + 2) (2 * M + 3) := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hd1 : Nat.gcd (M + 2) (2 * M + 3) ∣ (2 * M + 3) + 1 := by
        rw [show (2 * M + 3) + 1 = 2 * (M + 2) by ring]
        exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left (M + 2) (2 * M + 3)) 2
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right (M + 2) (2 * M + 3))).mp hd1
    have hc_2m1_2m3 : Nat.Coprime (2 * M + 1) (2 * M + 3) := by
      rw [show 2 * M + 3 = 2 + (2 * M + 1) by ring, Nat.coprime_add_self_right,
          show 2 * M + 1 = 1 + M * 2 by ring, Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left 2
    have hc_m1_all : Nat.Coprime (M + 1) (M * (M + 2) * (2 * M + 1) * (2 * M + 3)) :=
      ((hc_m_m1.symm.mul_right hc_m1_m2).mul_right hc_m1_2m1).mul_right hc_m1_2m3
    have hc_2m1_all : Nat.Coprime (2 * M + 1) (M * (M + 1) * (2 * M + 3)) :=
      (hc_m_2m1.symm.mul_right hc_m1_2m1.symm).mul_right hc_2m1_2m3
    have hc_2m3_all : Nat.Coprime (2 * M + 3) ((M + 1) * (M + 2) * (2 * M + 1)) :=
      (hc_m1_2m3.symm.mul_right hc_m2_2m3.symm).mul_right hc_2m1_2m3.symm
    have hg_m_m2 : Nat.gcd M (M + 2) = Nat.gcd M 2 := by
      rw [show M + 2 = 2 + M by ring, Nat.gcd_add_self_right]
    have hg_m_2m3 : Nat.gcd M (2 * M + 3) = Nat.gcd M 3 := by
      rw [show 2 * M + 3 = 3 + 2 * M by ring, Nat.gcd_add_mul_right_right]
    have hg_m2_2m1 : Nat.gcd (M + 2) (2 * M + 1) = Nat.gcd (M + 2) 3 := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_left (M + 2) (2 * M + 1)) ?_
        have hd1 : Nat.gcd (M + 2) (2 * M + 1) ∣ (2 * M + 1) + 3 := by
          rw [show (2 * M + 1) + 3 = 2 * (M + 2) by ring]
          exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left (M + 2) (2 * M + 1)) 2
        exact (Nat.dvd_add_right (Nat.gcd_dvd_right (M + 2) (2 * M + 1))).mp hd1
      · refine Nat.dvd_gcd (Nat.gcd_dvd_left (M + 2) 3) ?_
        have hd1 : Nat.gcd (M + 2) 3 ∣ (2 * M + 1) + 3 := by
          rw [show (2 * M + 1) + 3 = 2 * (M + 2) by ring]
          exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left (M + 2) 3) 2
        exact (Nat.dvd_add_left (Nat.gcd_dvd_right (M + 2) 3)).mp hd1
    have h_m6 : Nat.Coprime M 6 →
        Nat.Coprime M (M + 2) ∧
        Nat.Coprime M (2 * M + 3) ∧
        Nat.Coprime M ((M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) := by
      intro hm6
      have hm2 : Nat.Coprime M 2 := hm6.coprime_dvd_right ⟨3, rfl⟩
      have hm3 : Nat.Coprime M 3 := hm6.coprime_dvd_right ⟨2, rfl⟩
      have hc1 : Nat.Coprime M (M + 2) := by
        rw [Nat.Coprime, hg_m_m2]; exact hm2.gcd_eq_one
      have hc2 : Nat.Coprime M (2 * M + 3) := by
        rw [Nat.Coprime, hg_m_2m3]; exact hm3.gcd_eq_one
      exact ⟨hc1, hc2, ((hc_m_m1.mul_right hc1).mul_right hc_m_2m1).mul_right hc2⟩
    exact ⟨⟨hc_m_m1, hc_m_2m1, hc_m1_m2, hc_m1_2m1, hc_m1_2m3, hc_m2_2m3, hc_2m1_2m3⟩,
           ⟨hc_m1_all, hc_2m1_all, hc_2m3_all⟩,
           ⟨hg_m_m2, hg_m_2m3, hg_m2_2m1⟩,
           h_m6⟩
  -- 2. Unconditional codivisor descent for (b + 1, 2b + 1) and (d + 1, 2d + 1)
  have h_gcd_cop_mul : ∀ M x y : ℕ, Nat.Coprime M y → Nat.gcd M (x * y) = Nat.gcd M x := by
    intro M x y hcop
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left M (x * y))
        ((hcop.coprime_dvd_left (Nat.gcd_dvd_left M (x * y))).dvd_of_dvd_mul_right
          (Nat.gcd_dvd_right M (x * y)))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left M x) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right M x) y)
  have h_codiv_left : ∀ M z : ℕ, Nat.Coprime M b →
      Nat.gcd M (Nat.gcd p z) = Nat.gcd M (Nat.gcd a z) := by
    intro M z hcop
    rw [← Nat.gcd_assoc M p z, hp_fac, h_gcd_cop_mul M a b hcop, Nat.gcd_assoc M a z]
  have h_codiv_right : ∀ N z : ℕ, Nat.Coprime N d →
      Nat.gcd N (Nat.gcd z q) = Nat.gcd N (Nat.gcd z c) := by
    intro N z hcop
    rw [Nat.gcd_comm z q, ← Nat.gcd_assoc N q z, hq_fac, h_gcd_cop_mul N c d hcop,
        Nat.gcd_assoc N c z, Nat.gcd_comm c z]
  have hc_b1_b : Nat.Coprime (b + 1) b := (h_part1 b).1.1.symm
  have hc_2b1_b : Nat.Coprime (2 * b + 1) b := (h_part1 b).1.2.1.symm
  have hc_d1_d : Nat.Coprime (d + 1) d := (h_part1 d).1.1.symm
  have hc_2d1_d : Nat.Coprime (2 * d + 1) d := (h_part1 d).1.2.1.symm
  have h_part2 :
      (Nat.gcd (b + 1) G₀₀ = Nat.gcd (b + 1) (Nat.gcd a q) ∧
       Nat.gcd (b + 1) G₀₁ = Nat.gcd (b + 1) (Nat.gcd a (q + 1)) ∧
       Nat.gcd (b + 1) G₀₁' = Nat.gcd (b + 1) (Nat.gcd a (q - 1)) ∧
       Nat.gcd (2 * b + 1) G₀₀ = Nat.gcd (2 * b + 1) (Nat.gcd a q)) ∧
      (Nat.gcd (d + 1) G₀₀ = Nat.gcd (d + 1) (Nat.gcd p c) ∧
       Nat.gcd (d + 1) G₁₀ = Nat.gcd (d + 1) (Nat.gcd (p - 1) c) ∧
       Nat.gcd (d + 1) G₁₀' = Nat.gcd (d + 1) (Nat.gcd (p + 1) c) ∧
       Nat.gcd (2 * d + 1) G₀₀ = Nat.gcd (2 * d + 1) (Nat.gcd p c)) :=
    ⟨⟨h_codiv_left (b + 1) q hc_b1_b,
      h_codiv_left (b + 1) (q + 1) hc_b1_b,
      h_codiv_left (b + 1) (q - 1) hc_b1_b,
      h_codiv_left (2 * b + 1) q hc_2b1_b⟩,
     ⟨h_codiv_right (d + 1) p hc_d1_d,
      h_codiv_right (d + 1) (p - 1) hc_d1_d,
      h_codiv_right (d + 1) (p + 1) hc_d1_d,
      h_codiv_right (2 * d + 1) p hc_2d1_d⟩⟩
  -- 3. Six-coprime full four-shift codivisor descent and exact divisor extraction
  have h_dvd_cop_split : ∀ W A B G : ℕ, Nat.Coprime A B →
      Nat.gcd W G ∣ A * B →
      Nat.gcd W G ∣ Nat.gcd A G * Nat.gcd B G := by
    intro W A B G hcop hd
    have hd_all : Nat.gcd W G ∣ Nat.gcd (A * B) G :=
      Nat.dvd_gcd hd (Nat.gcd_dvd_right W G)
    have h_mul : Nat.gcd (A * B) G = Nat.gcd A G * Nat.gcd B G := by
      rw [Nat.gcd_comm (A * B) G, hcop.gcd_mul G, Nat.gcd_comm G A, Nat.gcd_comm G B]
    rwa [h_mul] at hd_all
  have h_extract_div : ∀ X D A B : ℕ, Nat.Coprime A B →
      D ∣ X → D ∣ A → X ∣ D * B → Nat.gcd X A = D := by
    intro X D A B hcop hdX hdA hdXB
    apply Nat.dvd_antisymm
    · exact (hcop.coprime_dvd_left (Nat.gcd_dvd_right X A)).dvd_of_dvd_mul_right
        (dvd_trans (Nat.gcd_dvd_left X A) hdXB)
    · exact Nat.dvd_gcd hdX hdA
  have h_331 := three_layer_divisor_global_remainder_absorption_and_triple_congruence_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_b_22 : Nat.Coprime b G₂₂ := h_331.1.1.2.2.2.1.2
  have hc_d_22 : Nat.Coprime d G₂₂ := h_331.1.2.2.2.2.1.2
  clear h_331
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_b_22' : Nat.Coprime b G₂₂' := h_346.2.1.1.1.2.2.2
  have hc_d_22' : Nat.Coprime d G₂₂' := h_346.2.1.2.1.1.2.2.2
  clear h_346
  have hb_diag3 : Nat.gcd b (G₀₀ * G₂₂ * G₂₂') = Nat.gcd b G₀₀ := by
    rw [h_gcd_cop_mul b (G₀₀ * G₂₂) G₂₂' hc_b_22', h_gcd_cop_mul b G₀₀ G₂₂ hc_b_22]
  have hd_diag3 : Nat.gcd d (G₀₀ * G₂₂ * G₂₂') = Nat.gcd d G₀₀ := by
    rw [h_gcd_cop_mul d (G₀₀ * G₂₂) G₂₂' hc_d_22', h_gcd_cop_mul d G₀₀ G₂₂ hc_d_22]
  have h_part3_b : Nat.Coprime b 6 →
      Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) G₀₀ =
        Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) (Nat.gcd a q) ∧
      Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ ∣
        Nat.gcd b G₀₀ * Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) (Nat.gcd a q) ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) b = Nat.gcd b G₀₀ ∧
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂')) b = Nat.gcd b G₀₀) := by
    intro hb6
    have hc_b_4 : Nat.Coprime b ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) :=
      ((h_part1 b).2.2.2 hb6).2.2
    have h_codiv_4 :
        Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) G₀₀ =
          Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) (Nat.gcd a q) :=
      h_codiv_left _ q hc_b_4.symm
    have hd_00_raw :
        Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ ∣
          Nat.gcd b G₀₀ * Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) G₀₀ := by
      refine h_dvd_cop_split (Nat.gcd W_U W_Ubar) b _ G₀₀ hc_b_4 ?_
      rw [show b * ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) =
            b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3) by ring]
      exact h_366_pr.1.1
    have hd_00_codiv :
        Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ ∣
          Nat.gcd b G₀₀ * Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) (Nat.gcd a q) := by
      rwa [← h_codiv_4]
    have h_ext_00 : Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) b = Nat.gcd b G₀₀ :=
      h_extract_div (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (Nat.gcd b G₀₀) b
        ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) hc_b_4 hb_abs_00
        (Nat.gcd_dvd_left b G₀₀)
        (dvd_trans hd_00_raw (Nat.mul_dvd_mul_left (Nat.gcd b G₀₀) (Nat.gcd_dvd_left _ G₀₀)))
    have h_ext_diag3 : 1 ≤ t_a →
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂')) b = Nat.gcd b G₀₀ := by
      intro hta
      have hd_in : Nat.gcd b G₀₀ ∣ Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂') :=
        dvd_trans hb_abs_00
          (Nat.gcd_dvd_gcd_of_dvd_right (Nat.gcd W_U W_Ubar) ⟨G₂₂ * G₂₂', by ring⟩)
      have hd_out :
          Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂') ∣
            Nat.gcd b G₀₀ * ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) := by
        have hd1 :
            Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂') ∣
              Nat.gcd b (G₀₀ * G₂₂ * G₂₂') *
              Nat.gcd ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) (G₀₀ * G₂₂ * G₂₂') := by
          refine h_dvd_cop_split (Nat.gcd W_U W_Ubar) b _ (G₀₀ * G₂₂ * G₂₂') hc_b_4 ?_
          rw [show b * ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) =
                b * (b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3) by ring]
          exact (h_366_pr.2 hta).2.2
        rw [hb_diag3] at hd1
        exact dvd_trans hd1 (Nat.mul_dvd_mul_left (Nat.gcd b G₀₀) (Nat.gcd_dvd_left _ _))
      exact h_extract_div (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂')) (Nat.gcd b G₀₀) b
        ((b + 1) * (b + 2) * (2 * b + 1) * (2 * b + 3)) hc_b_4 hd_in
        (Nat.gcd_dvd_left b G₀₀) hd_out
    exact ⟨h_codiv_4, hd_00_codiv, h_ext_00, h_ext_diag3⟩
  have h_part3_d : Nat.Coprime d 6 → 1 ≤ k_c →
      Nat.gcd ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) G₀₀ =
        Nat.gcd ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) (Nat.gcd p c) ∧
      Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ ∣
        Nat.gcd d G₀₀ * Nat.gcd ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) (Nat.gcd p c) ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) d = Nat.gcd d G₀₀ ∧
      (1 ≤ u_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂')) d = Nat.gcd d G₀₀) := by
    intro hd6 hkc
    have hc_d_4 : Nat.Coprime d ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) :=
      ((h_part1 d).2.2.2 hd6).2.2
    have h_codiv_4 :
        Nat.gcd ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) G₀₀ =
          Nat.gcd ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) (Nat.gcd p c) :=
      h_codiv_right _ p hc_d_4.symm
    have hd_00_raw :
        Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ ∣
          Nat.gcd d G₀₀ * Nat.gcd ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) G₀₀ := by
      refine h_dvd_cop_split (Nat.gcd W_W W_Wbar) d _ G₀₀ hc_d_4 ?_
      rw [show d * ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) =
            d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3) by ring]
      exact (h_366_fl.1 hkc).1
    have hd_00_codiv :
        Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ ∣
          Nat.gcd d G₀₀ * Nat.gcd ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) (Nat.gcd p c) := by
      rwa [← h_codiv_4]
    have h_ext_00 : Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) d = Nat.gcd d G₀₀ :=
      h_extract_div (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) (Nat.gcd d G₀₀) d
        ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) hc_d_4 hd_abs_00
        (Nat.gcd_dvd_left d G₀₀)
        (dvd_trans hd_00_raw (Nat.mul_dvd_mul_left (Nat.gcd d G₀₀) (Nat.gcd_dvd_left _ G₀₀)))
    have h_ext_diag3 : 1 ≤ u_c →
        Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂')) d = Nat.gcd d G₀₀ := by
      intro huc
      have hd_in : Nat.gcd d G₀₀ ∣ Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂') :=
        dvd_trans hd_abs_00
          (Nat.gcd_dvd_gcd_of_dvd_right (Nat.gcd W_W W_Wbar) ⟨G₂₂ * G₂₂', by ring⟩)
      have hd_out :
          Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂') ∣
            Nat.gcd d G₀₀ * ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) := by
        have hd1 :
            Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂') ∣
              Nat.gcd d (G₀₀ * G₂₂ * G₂₂') *
              Nat.gcd ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) (G₀₀ * G₂₂ * G₂₂') := by
          refine h_dvd_cop_split (Nat.gcd W_W W_Wbar) d _ (G₀₀ * G₂₂ * G₂₂') hc_d_4 ?_
          rw [show d * ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) =
                d * (d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3) by ring]
          exact (h_366_fl.2 hkc huc).2.2
        rw [hd_diag3] at hd1
        exact dvd_trans hd1 (Nat.mul_dvd_mul_left (Nat.gcd d G₀₀) (Nat.gcd_dvd_left _ _))
      exact h_extract_div (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂')) (Nat.gcd d G₀₀) d
        ((d + 1) * (d + 2) * (2 * d + 1) * (2 * d + 3)) hc_d_4 hd_in
        (Nat.gcd_dvd_left d G₀₀) hd_out
    exact ⟨h_codiv_4, hd_00_codiv, h_ext_00, h_ext_diag3⟩
  exact ⟨h_part1, h_part2, ⟨h_part3_b, h_part3_d⟩⟩

/-- **Three-Layer Target-Coprime Five-Shift Orthogonality and Seven-Component Divisor
Extraction Theorem (Theorem 372)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Target-Projected Five-Shift and Four-Shift Multiplicative Decomposition**:
   - Unconditionally for all $M, G \in \mathbb{N}$:
     $$\gcd\big((M + 1)(M + 2)(2M + 1)(2M + 3),\, G\big)
       = \gcd(M + 1, G) \cdot \gcd\big((M + 2)(2M + 1),\, G\big) \cdot \gcd(2M + 3, G),$$
     $$\gcd\big(M(M + 1)(M + 2)(2M + 1)(2M + 3),\, G\big)
       = \gcd(M + 1, G) \cdot \gcd\big(M(M + 2)(2M + 1)(2M + 3),\, G\big),$$
   - Whenever $\operatorname{Coprime}(G, 3)$ (or $\operatorname{Coprime}(M + 2, 3)$):
     $$\gcd\big((M + 1)(M + 2)(2M + 1)(2M + 3),\, G\big)
       = \gcd(M + 1, G) \cdot \gcd(M + 2, G) \cdot \gcd(2M + 1, G) \cdot \gcd(2M + 3, G),$$
   - Whenever $\operatorname{Coprime}(G, 6)$ (or $\operatorname{Coprime}(M, 6) \wedge \operatorname{Coprime}(M + 2, 3)$):
     $$\gcd\big(M(M + 1)(M + 2)(2M + 1)(2M + 3),\, G\big)
       = \gcd(M, G) \cdot \gcd(M + 1, G) \cdot \gcd(M + 2, G) \cdot \gcd(2M + 1, G) \cdot \gcd(2M + 3, G).$$
2. **Unconditional Four-Window Common-Divisor Extraction and Off-Origin Orthogonality**:
   Let $W_{\mathrm{four}} = \gcd(\gcd(W_U, W_{\bar{U}}), \gcd(W_W, W_{\bar{W}}))$. Then:
   - Unconditionally:
     $$\gcd\big(\gcd(W_{\mathrm{four}}, G_{00}),\, \gcd(b, d)\big) = \gcd(b, d), \quad
       \gcd\big(\gcd(W_{\mathrm{four}}, G_{00} G_{22} G_{22}'),\, \gcd(b, d)\big) = \gcd(b, d),$$
     $$\gcd\big(\gcd(W_{\mathrm{four}}, G_{\mathrm{all}}),\, \gcd(b, d)\big) = \gcd(b, d),$$
     $$\operatorname{Coprime}\big(\gcd(W_{\mathrm{four}}, G_{22}),\, \gcd(b, d)\big), \quad
       \operatorname{Coprime}\big(\gcd(W_{\mathrm{four}}, G_{22}'),\, \gcd(b, d)\big),$$
     $$\operatorname{Coprime}\big(\gcd(W_{\mathrm{four}}, G_{22} G_{22}'),\, \gcd(b, d)\big).$$
3. **Six-Coprime Full Seven-Component Divisor Extraction and Off-Origin Divisor Coprimality**:
   When $\operatorname{Coprime}(p, 6)$ and $\operatorname{Coprime}(q, 6)$:
   - When $1 \le t_a$:
     $$\operatorname{Coprime}\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{01} G_{01}' G_{10} G_{10}' G_{22} G_{22}'),\, b\big),$$
     $$\gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{\mathrm{all}}),\, b\big) = \gcd(b, G_{00}),$$
   - When $1 \le k_c$ and $1 \le u_c$:
     $$\operatorname{Coprime}\big(\gcd(\gcd(W_W, W_{\bar{W}}), G_{01} G_{01}' G_{10} G_{10}' G_{22} G_{22}'),\, d\big),$$
     $$\gcd\big(\gcd(\gcd(W_W, W_{\bar{W}}), G_{\mathrm{all}}),\, d\big) = \gcd(d, G_{00}),$$
   - When $1 \le t_a$, $1 \le k_c$, and $1 \le u_c$:
     $$\operatorname{Coprime}\big(\gcd(W_{\mathrm{four}}, G_{01} G_{01}' G_{10} G_{10}' G_{22} G_{22}'),\, \gcd(b, d)\big).$$ -/
theorem three_layer_target_coprime_five_shift_orthogonality_and_four_window_extraction_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α)
    (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    let G₀₀ := Nat.gcd p q
    let G₀₁ := Nat.gcd p (q + 1)
    let G₁₀ := Nat.gcd (p - 1) q
    let G₂₂ := Nat.gcd (2 * p - 1) (2 * q + 1)
    let G₀₁' := Nat.gcd p (q - 1)
    let G₁₀' := Nat.gcd (p + 1) q
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let G_all := G₀₀ * G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂'
    let Q_U := (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)
    let S_U := (p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)
    let Q_Ubar := (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)
    let S_Ubar := ((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
      ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))
    let Q_W := (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)
    let S_W := ((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
      ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q))
    let Q_Wbar := (d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)
    let S_Wbar := (q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)
    let W_U := Nat.gcd Q_U S_U
    let W_Ubar := Nat.gcd Q_Ubar S_Ubar
    let W_W := Nat.gcd Q_W S_W
    let W_Wbar := Nat.gcd Q_Wbar S_Wbar
    let W_four := Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)
    q = c * d →
    -- 1. Universal target-projected 5-shift and 4-shift multiplicative decompositions
    (∀ M G : ℕ,
      (Nat.gcd ((M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) G =
         Nat.gcd (M + 1) G * Nat.gcd ((M + 2) * (2 * M + 1)) G * Nat.gcd (2 * M + 3) G ∧
       Nat.gcd (M * (M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) G =
         Nat.gcd (M + 1) G * Nat.gcd (M * (M + 2) * (2 * M + 1) * (2 * M + 3)) G) ∧
      (Nat.Coprime G 3 →
       Nat.gcd ((M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) G =
         Nat.gcd (M + 1) G * Nat.gcd (M + 2) G * Nat.gcd (2 * M + 1) G * Nat.gcd (2 * M + 3) G) ∧
      (Nat.Coprime G 6 →
       Nat.gcd (M * (M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) G =
         Nat.gcd M G * Nat.gcd (M + 1) G * Nat.gcd (M + 2) G *
         Nat.gcd (2 * M + 1) G * Nat.gcd (2 * M + 3) G)) ∧
    -- 2. Unconditional four-window common-divisor extraction and off-origin orthogonality
    (Nat.gcd (Nat.gcd W_four G₀₀) (Nat.gcd b d) = Nat.gcd b d ∧
     Nat.gcd (Nat.gcd W_four (G₀₀ * G₂₂ * G₂₂')) (Nat.gcd b d) = Nat.gcd b d ∧
     Nat.gcd (Nat.gcd W_four G_all) (Nat.gcd b d) = Nat.gcd b d ∧
     Nat.Coprime (Nat.gcd W_four G₂₂) (Nat.gcd b d) ∧
     Nat.Coprime (Nat.gcd W_four G₂₂') (Nat.gcd b d) ∧
     Nat.Coprime (Nat.gcd W_four (G₂₂ * G₂₂')) (Nat.gcd b d)) ∧
    -- 3. Six-coprime full seven-component divisor extraction and off-origin divisor coprimality
    (Nat.Coprime p 6 → Nat.Coprime q 6 →
     (1 ≤ t_a →
      Nat.Coprime (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) b ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G_all) b = Nat.gcd b G₀₀) ∧
     (1 ≤ k_c → 1 ≤ u_c →
      Nat.Coprime (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) d ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G_all) d = Nat.gcd d G₀₀) ∧
     (1 ≤ t_a → 1 ≤ k_c → 1 ≤ u_c →
      Nat.Coprime (Nat.gcd W_four (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) (Nat.gcd b d))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G₀₁' G₁₀' G₂₂' G_all
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar W_four hq_fac
  have h_370 := three_layer_four_window_cross_domain_five_shift_divisibility_and_off_origin_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hd_four_00 : Nat.gcd b d ∣ Nat.gcd W_four G₀₀ := h_370.1.1.2.2.1
  have hd_four_all : Nat.gcd b d ∣ Nat.gcd W_four G_all := h_370.1.1.2.2.2
  have h_370_6 := h_370.2
  clear h_370
  have h_371 := three_layer_five_shift_coprimality_and_codivisor_origin_descent_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_371_1 := h_371.1
  have h_371_3 := h_371.2.2
  clear h_371
  have h_gcd_mul_left_cop : ∀ A B G : ℕ, Nat.Coprime (Nat.gcd A G) (Nat.gcd B G) →
      Nat.gcd (A * B) G = Nat.gcd A G * Nat.gcd B G := by
    intro A B G hcop
    apply Nat.dvd_antisymm
    · rw [Nat.gcd_comm (A * B) G, Nat.gcd_comm A G, Nat.gcd_comm B G]
      refine dvd_trans (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right G (A * B))) ?_
      exact Nat.mul_dvd_mul
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
    · refine Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left A G) (Nat.gcd_dvd_left B G)) ?_
      exact hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right A G) (Nat.gcd_dvd_right B G)
  have h_gcd_mul_left : ∀ A B G : ℕ, Nat.Coprime A B →
      Nat.gcd (A * B) G = Nat.gcd A G * Nat.gcd B G :=
    fun A B G hc => h_gcd_mul_left_cop A B G
      ((hc.coprime_dvd_left (Nat.gcd_dvd_left A G)).coprime_dvd_right (Nat.gcd_dvd_left B G))
  have h_gcd_mul_target_cancel : ∀ W G₁ G₂ m : ℕ,
      Nat.Coprime (Nat.gcd W G₂) m →
      Nat.gcd (Nat.gcd W (G₁ * G₂)) m = Nat.gcd (Nat.gcd W G₁) m := by
    intro W G₁ G₂ m hc2
    apply Nat.dvd_antisymm
    · set g := Nat.gcd (Nat.gcd W (G₁ * G₂)) m
      have hgW : g ∣ W := dvd_trans (Nat.gcd_dvd_left _ m) (Nat.gcd_dvd_left W (G₁ * G₂))
      have hg12 : g ∣ G₁ * G₂ := dvd_trans (Nat.gcd_dvd_left _ m) (Nat.gcd_dvd_right W (G₁ * G₂))
      have hgm : g ∣ m := Nat.gcd_dvd_right _ m
      have hcg2 : Nat.Coprime g G₂ := by
        rw [Nat.Coprime]
        apply Nat.dvd_one.mp
        have hd : Nat.gcd g G₂ ∣ Nat.gcd (Nat.gcd W G₂) m :=
          Nat.dvd_gcd (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left g G₂) hgW) (Nat.gcd_dvd_right g G₂))
            (dvd_trans (Nat.gcd_dvd_left g G₂) hgm)
        rwa [hc2.gcd_eq_one] at hd
      exact Nat.dvd_gcd (Nat.dvd_gcd hgW (hcg2.dvd_of_dvd_mul_right hg12)) hgm
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ m) (Nat.gcd_dvd_gcd_of_dvd_right W ⟨G₂, rfl⟩))
        (Nat.gcd_dvd_right _ m)
  have h_cop_mul_target : ∀ W A B m : ℕ,
      Nat.Coprime (Nat.gcd W A) m → Nat.Coprime (Nat.gcd W B) m →
      Nat.Coprime (Nat.gcd W (A * B)) m := by
    intro W A B m hcA hcB
    rw [Nat.Coprime, h_gcd_mul_target_cancel W A B m hcB]
    exact hcA.gcd_eq_one
  -- 1. Universal target-projected 5-shift and 4-shift multiplicative decompositions
  have h_part1 : ∀ M G : ℕ,
      (Nat.gcd ((M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) G =
         Nat.gcd (M + 1) G * Nat.gcd ((M + 2) * (2 * M + 1)) G * Nat.gcd (2 * M + 3) G ∧
       Nat.gcd (M * (M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) G =
         Nat.gcd (M + 1) G * Nat.gcd (M * (M + 2) * (2 * M + 1) * (2 * M + 3)) G) ∧
      (Nat.Coprime G 3 →
       Nat.gcd ((M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) G =
         Nat.gcd (M + 1) G * Nat.gcd (M + 2) G * Nat.gcd (2 * M + 1) G * Nat.gcd (2 * M + 3) G) ∧
      (Nat.Coprime G 6 →
       Nat.gcd (M * (M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) G =
         Nat.gcd M G * Nat.gcd (M + 1) G * Nat.gcd (M + 2) G *
         Nat.gcd (2 * M + 1) G * Nat.gcd (2 * M + 3) G) := by
    intro M G
    have hM := h_371_1 M
    have hc_m1_all : Nat.Coprime (M + 1) (M * (M + 2) * (2 * M + 1) * (2 * M + 3)) := hM.2.1.1
    have hc_m1_3 : Nat.Coprime (M + 1) ((M + 2) * (2 * M + 1) * (2 * M + 3)) :=
      (hM.1.2.2.1.mul_right hM.1.2.2.2.1).mul_right hM.1.2.2.2.2.1
    have hc_m22m1_2m3 : Nat.Coprime ((M + 2) * (2 * M + 1)) (2 * M + 3) :=
      hM.1.2.2.2.2.2.1.mul_left hM.1.2.2.2.2.2.2
    have h_4_unc :
        Nat.gcd ((M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) G =
          Nat.gcd (M + 1) G * Nat.gcd ((M + 2) * (2 * M + 1)) G * Nat.gcd (2 * M + 3) G := by
      rw [show (M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3) =
            (M + 1) * (((M + 2) * (2 * M + 1)) * (2 * M + 3)) by ring,
          h_gcd_mul_left (M + 1) _ G hc_m1_3,
          h_gcd_mul_left ((M + 2) * (2 * M + 1)) (2 * M + 3) G hc_m22m1_2m3]
      ring
    have h_5_unc :
        Nat.gcd (M * (M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) G =
          Nat.gcd (M + 1) G * Nat.gcd (M * (M + 2) * (2 * M + 1) * (2 * M + 3)) G := by
      rw [show M * (M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3) =
            (M + 1) * (M * (M + 2) * (2 * M + 1) * (2 * M + 3)) by ring,
          h_gcd_mul_left (M + 1) _ G hc_m1_all]
    have h_4_g3 : Nat.Coprime G 3 →
        Nat.gcd ((M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) G =
          Nat.gcd (M + 1) G * Nat.gcd (M + 2) G * Nat.gcd (2 * M + 1) G * Nat.gcd (2 * M + 3) G := by
      intro hg3
      have hc_m2_2m1_G : Nat.Coprime (Nat.gcd (M + 2) G) (Nat.gcd (2 * M + 1) G) := by
        rw [Nat.Coprime]
        apply Nat.dvd_one.mp
        have hd1 : Nat.gcd (Nat.gcd (M + 2) G) (Nat.gcd (2 * M + 1) G) ∣ Nat.gcd (M + 2) (2 * M + 1) :=
          Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ G))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ G))
        rw [hM.2.2.1.2.2] at hd1
        have hd3 : Nat.gcd (Nat.gcd (M + 2) G) (Nat.gcd (2 * M + 1) G) ∣ Nat.gcd G 3 :=
          Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ G))
            (dvd_trans hd1 (Nat.gcd_dvd_right (M + 2) 3))
        rwa [hg3.gcd_eq_one] at hd3
      rw [h_4_unc, h_gcd_mul_left_cop (M + 2) (2 * M + 1) G hc_m2_2m1_G]
      ring
    have h_5_g6 : Nat.Coprime G 6 →
        Nat.gcd (M * (M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) G =
          Nat.gcd M G * Nat.gcd (M + 1) G * Nat.gcd (M + 2) G *
          Nat.gcd (2 * M + 1) G * Nat.gcd (2 * M + 3) G := by
      intro hg6
      have hg2 : Nat.Coprime G 2 := hg6.coprime_dvd_right ⟨3, rfl⟩
      have hg3 : Nat.Coprime G 3 := hg6.coprime_dvd_right ⟨2, rfl⟩
      have hc_m_m1_G : Nat.Coprime (Nat.gcd M G) (Nat.gcd (M + 1) G) :=
        (hM.1.1.coprime_dvd_left (Nat.gcd_dvd_left M G)).coprime_dvd_right (Nat.gcd_dvd_left (M + 1) G)
      have hc_m_2m1_G : Nat.Coprime (Nat.gcd M G) (Nat.gcd (2 * M + 1) G) :=
        (hM.1.2.1.coprime_dvd_left (Nat.gcd_dvd_left M G)).coprime_dvd_right (Nat.gcd_dvd_left (2 * M + 1) G)
      have hc_m_m2_G : Nat.Coprime (Nat.gcd M G) (Nat.gcd (M + 2) G) := by
        rw [Nat.Coprime]
        apply Nat.dvd_one.mp
        have hd1 : Nat.gcd (Nat.gcd M G) (Nat.gcd (M + 2) G) ∣ Nat.gcd M (M + 2) :=
          Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left M G))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (M + 2) G))
        rw [hM.2.2.1.1] at hd1
        have hd2 : Nat.gcd (Nat.gcd M G) (Nat.gcd (M + 2) G) ∣ Nat.gcd G 2 :=
          Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right M G))
            (dvd_trans hd1 (Nat.gcd_dvd_right M 2))
        rwa [hg2.gcd_eq_one] at hd2
      have hc_m_2m3_G : Nat.Coprime (Nat.gcd M G) (Nat.gcd (2 * M + 3) G) := by
        rw [Nat.Coprime]
        apply Nat.dvd_one.mp
        have hd1 : Nat.gcd (Nat.gcd M G) (Nat.gcd (2 * M + 3) G) ∣ Nat.gcd M (2 * M + 3) :=
          Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left M G))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * M + 3) G))
        rw [hM.2.2.1.2.1] at hd1
        have hd3 : Nat.gcd (Nat.gcd M G) (Nat.gcd (2 * M + 3) G) ∣ Nat.gcd G 3 :=
          Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right M G))
            (dvd_trans hd1 (Nat.gcd_dvd_right M 3))
        rwa [hg3.gcd_eq_one] at hd3
      have hc_m_4_G : Nat.Coprime (Nat.gcd M G)
          (Nat.gcd ((M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) G) := by
        rw [h_4_g3 hg3]
        exact ((hc_m_m1_G.mul_right hc_m_m2_G).mul_right hc_m_2m1_G).mul_right hc_m_2m3_G
      rw [show M * (M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3) =
            M * ((M + 1) * (M + 2) * (2 * M + 1) * (2 * M + 3)) by ring,
          h_gcd_mul_left_cop M _ G hc_m_4_G, h_4_g3 hg3]
      ring
    exact ⟨⟨h_4_unc, h_5_unc⟩, h_4_g3, h_5_g6⟩
  -- 2. Unconditional four-window common-divisor extraction and off-origin orthogonality
  have h_331 := three_layer_divisor_global_remainder_absorption_and_triple_congruence_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_b_22 : Nat.Coprime b G₂₂ := h_331.1.1.2.2.2.1.2
  have hc_d_22 : Nat.Coprime d G₂₂ := h_331.1.2.2.2.2.1.2
  clear h_331
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_b_22' : Nat.Coprime b G₂₂' := h_346.2.1.1.1.2.2.2
  have hc_d_22' : Nat.Coprime d G₂₂' := h_346.2.1.2.1.1.2.2.2
  clear h_346
  have hc_four_22 : Nat.Coprime (Nat.gcd W_four G₂₂) (Nat.gcd b d) :=
    (hc_b_22.symm.coprime_dvd_left (Nat.gcd_dvd_right W_four G₂₂)).coprime_dvd_right
      (Nat.gcd_dvd_left b d)
  have hc_four_22' : Nat.Coprime (Nat.gcd W_four G₂₂') (Nat.gcd b d) :=
    (hc_b_22'.symm.coprime_dvd_left (Nat.gcd_dvd_right W_four G₂₂')).coprime_dvd_right
      (Nat.gcd_dvd_left b d)
  have hc_four_22_both : Nat.Coprime (Nat.gcd W_four (G₂₂ * G₂₂')) (Nat.gcd b d) :=
    h_cop_mul_target W_four G₂₂ G₂₂' (Nat.gcd b d) hc_four_22 hc_four_22'
  have hd_four_diag3 : Nat.gcd b d ∣ Nat.gcd W_four (G₀₀ * G₂₂ * G₂₂') :=
    dvd_trans hd_four_00 (Nat.gcd_dvd_gcd_of_dvd_right W_four ⟨G₂₂ * G₂₂', by ring⟩)
  have h_part2 :
      Nat.gcd (Nat.gcd W_four G₀₀) (Nat.gcd b d) = Nat.gcd b d ∧
      Nat.gcd (Nat.gcd W_four (G₀₀ * G₂₂ * G₂₂')) (Nat.gcd b d) = Nat.gcd b d ∧
      Nat.gcd (Nat.gcd W_four G_all) (Nat.gcd b d) = Nat.gcd b d ∧
      Nat.Coprime (Nat.gcd W_four G₂₂) (Nat.gcd b d) ∧
      Nat.Coprime (Nat.gcd W_four G₂₂') (Nat.gcd b d) ∧
      Nat.Coprime (Nat.gcd W_four (G₂₂ * G₂₂')) (Nat.gcd b d) :=
    ⟨Nat.gcd_eq_right hd_four_00,
     Nat.gcd_eq_right hd_four_diag3,
     Nat.gcd_eq_right hd_four_all,
     hc_four_22, hc_four_22', hc_four_22_both⟩
  -- 3. Six-coprime full seven-component divisor extraction and off-origin divisor coprimality
  have h_359 := three_layer_three_shift_complement_factorization_and_joint_window_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_359_anti := h_359.2
  clear h_359
  have h_part3 : Nat.Coprime p 6 → Nat.Coprime q 6 →
      (1 ≤ t_a →
       Nat.Coprime (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) b ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G_all) b = Nat.gcd b G₀₀) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.Coprime (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) d ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G_all) d = Nat.gcd d G₀₀) ∧
      (1 ≤ t_a → 1 ≤ k_c → 1 ≤ u_c →
       Nat.Coprime (Nat.gcd W_four (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) (Nat.gcd b d)) := by
    intro hp6 hq6
    have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
    have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
    have hb6 : Nat.Coprime b 6 := hp6.coprime_dvd_left hb_dvd_p
    have hd6 : Nat.Coprime d 6 := hq6.coprime_dvd_left hd_dvd_q
    have h_anti := h_359_anti hp6 hq6
    have h_Gall_split : G_all = G₀₀ * (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') := by
      dsimp only [G_all]; ring
    have h_pr_6 : 1 ≤ t_a →
        Nat.Coprime (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) b ∧
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G_all) b = Nat.gcd b G₀₀ := by
      intro hta
      have hd_anti : Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣ b + 1 :=
        dvd_trans (h_anti.1.2 hta).2.2.2.2 (Nat.gcd_dvd_left (b + 1) _)
      have hc_anti_b : Nat.Coprime (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀')) b :=
        ((h_371_1 b).1.1.symm).coprime_dvd_left hd_anti
      have hc_22_b : Nat.Coprime (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) b :=
        hc_b_22.symm.coprime_dvd_left (Nat.gcd_dvd_right _ G₂₂)
      have hc_22'_b : Nat.Coprime (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') b :=
        hc_b_22'.symm.coprime_dvd_left (Nat.gcd_dvd_right _ G₂₂')
      have hc_off_b :
          Nat.Coprime (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) b :=
        h_cop_mul_target (Nat.gcd W_U W_Ubar)
          (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂) G₂₂' b
          (h_cop_mul_target (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') G₂₂ b hc_anti_b hc_22_b)
          hc_22'_b
      have h_all_b : Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G_all) b = Nat.gcd b G₀₀ := by
        rw [h_Gall_split,
            h_gcd_mul_target_cancel (Nat.gcd W_U W_Ubar) G₀₀ _ b hc_off_b,
            (h_371_3.1 hb6).2.2.1]
      exact ⟨hc_off_b, h_all_b⟩
    have h_fl_6 : 1 ≤ k_c → 1 ≤ u_c →
        Nat.Coprime (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) d ∧
        Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G_all) d = Nat.gcd d G₀₀ := by
      intro hkc huc
      have hd_anti : Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣ d + 1 :=
        dvd_trans (h_anti.2.2 hkc huc).2.2.2.2 (Nat.gcd_dvd_left (d + 1) _)
      have hc_anti_d : Nat.Coprime (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀')) d :=
        ((h_371_1 d).1.1.symm).coprime_dvd_left hd_anti
      have hc_22_d : Nat.Coprime (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) d :=
        hc_d_22.symm.coprime_dvd_left (Nat.gcd_dvd_right _ G₂₂)
      have hc_22'_d : Nat.Coprime (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') d :=
        hc_d_22'.symm.coprime_dvd_left (Nat.gcd_dvd_right _ G₂₂')
      have hc_off_d :
          Nat.Coprime (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) d :=
        h_cop_mul_target (Nat.gcd W_W W_Wbar)
          (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂) G₂₂' d
          (h_cop_mul_target (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') G₂₂ d hc_anti_d hc_22_d)
          hc_22'_d
      have h_all_d : Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G_all) d = Nat.gcd d G₀₀ := by
        rw [h_Gall_split,
            h_gcd_mul_target_cancel (Nat.gcd W_W W_Wbar) G₀₀ _ d hc_off_d,
            (h_371_3.2 hd6 hkc).2.2.1]
      exact ⟨hc_off_d, h_all_d⟩
    have h_four_6 : 1 ≤ t_a → 1 ≤ k_c → 1 ≤ u_c →
        Nat.Coprime (Nat.gcd W_four (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) (Nat.gcd b d) := by
      intro hta hkc huc
      have hd_sub : Nat.gcd W_four (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') ∣
          Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') :=
        Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar))
      exact ((h_pr_6 hta).1.coprime_dvd_left hd_sub).coprime_dvd_right (Nat.gcd_dvd_left b d)
    exact ⟨h_pr_6, h_fl_6, h_four_6⟩
  exact ⟨h_part1, h_part2, h_part3⟩

/-- **Three-Layer Individual Shift Extraction and Window Projection Ensemble Theorem
(Theorem 373)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Form I and Form II Individual Shift Extraction**:
   - For every $x, y, M, G \in \mathbb{N}$ with $x + y = M$:
     - Unconditionally:
       $$\gcd\big(\gcd(\gcd(x(x+1)(2x+1), y(y+1)(2y+1)), G),\, M + 1\big)
         = \gcd(y(y + 1)(2y + 1), \gcd(M + 1, G)),$$
     - Whenever $\operatorname{Coprime}(G, 6)$:
       $$\gcd\big(\gcd(\gcd(x(x+1)(2x+1), y(y+1)(2y+1)), G),\, M\big) = \gcd(y, \gcd(M, G)),$$
       $$\gcd\big(\gcd(\gcd(x(x+1)(2x+1), y(y+1)(2y+1)), G),\, M + 2\big) = \gcd(y + 1, \gcd(M + 2, G)),$$
       $$\gcd\big(\gcd(\gcd(x(x+1)(2x+1), y(y+1)(2y+1)), G),\, 2M + 1\big) = \gcd(y(2y + 1), \gcd(2M + 1, G)),$$
       $$\gcd\big(\gcd(\gcd(x(x+1)(2x+1), y(y+1)(2y+1)), G),\, 2M + 3\big) = \gcd((y + 1)(2y + 1), \gcd(2M + 3, G)),$$
   - For every $X, Y, N, G \in \mathbb{N}$ with $1 \le X, 1 \le Y, X + Y = N$:
     - Unconditionally:
       $$\gcd\big(\gcd(\gcd(X(2X-1)(2X+1), Y(2Y-1)(2Y+1)), G),\, N\big)
         = \gcd(Y(2Y - 1)(2Y + 1), \gcd(N, G)),$$
     - Whenever $\operatorname{Coprime}(N - 1, G)$:
       $$\gcd\big(\gcd(\gcd(X(2X-1)(2X+1), Y(2Y-1)(2Y+1)), G),\, 2N + 1\big)
         = \gcd(Y(2Y + 1), \gcd(2N + 1, G)),$$
     - Whenever $\operatorname{Coprime}(N - 1, G)$ and $\operatorname{Coprime}(G, 3)$:
       $$\gcd\big(\gcd(\gcd(X(2X-1)(2X+1), Y(2Y-1)(2Y+1)), G),\, N + 1\big) = \gcd(2Y + 1, \gcd(N + 1, G)),$$
       $$\gcd\big(\gcd(\gcd(X(2X-1)(2X+1), Y(2Y-1)(2Y+1)), G),\, 2N - 1\big) = \gcd(Y(2Y - 1), \gcd(2N - 1, G)).$$
2. **Unconditional $(2b + 3)$ and $(2d + 3)$ Outer-Shift Extraction on $(G_{22}, G_{22}')$**:
   - Unconditionally:
     $$\gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{22}),\, 2b + 3\big) = \gcd\big(\bar{t}_a(2\bar{t}_a + 1),\, \gcd(2b + 3, G_{22})\big),$$
   - When $1 \le t_a$:
     $$\gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{22}'),\, 2b + 3\big) = \gcd\big(t_a(2t_a + 1),\, \gcd(2b + 3, G_{22}')\big),$$
   - When $1 \le k_c$:
     $$\gcd\big(\gcd(\gcd(W_W, W_{\bar{W}}), G_{22}),\, 2d + 3\big) = \gcd\big(r_c(2r_c + 1),\, \gcd(2d + 3, G_{22})\big),$$
   - When $1 \le k_c$ and $1 \le u_c$:
     $$\gcd\big(\gcd(\gcd(W_W, W_{\bar{W}}), G_{22}'),\, 2d + 3\big) = \gcd\big(u_c(2u_c + 1),\, \gcd(2d + 3, G_{22}')\big).$$
3. **Six-Coprime Origin $G_{00}$ Complete Five-Shift Extraction for Joint Windows**:
   When $\operatorname{Coprime}(G_{00}, 6)$:
   - For $\gcd(W_U, W_{\bar{U}})$:
     $$\gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{00}),\, b\big) = \gcd(b, G_{00}),$$
     $$\gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{00}),\, b + 1\big) = \gcd(W_U, \gcd(b + 1, G_{00})),$$
     $$\gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{00}),\, b + 2\big) = \gcd(\bar{t}_a + 1, \gcd(b + 2, G_{00})),$$
     $$\gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{00}),\, 2b + 1\big) = \gcd(\bar{t}_a(2\bar{t}_a + 1), \gcd(2b + 1, G_{00})),$$
     $$\gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{00}),\, 2b + 3\big) = \gcd((\bar{t}_a + 1)(2\bar{t}_a + 1), \gcd(2b + 3, G_{00})),$$
   - When $1 \le k_c$, for $\gcd(W_W, W_{\bar{W}})$:
     $$\gcd\big(\gcd(\gcd(W_W, W_{\bar{W}}), G_{00}),\, d\big) = \gcd(d, G_{00}),$$
     $$\gcd\big(\gcd(\gcd(W_W, W_{\bar{W}}), G_{00}),\, d + 1\big) = \gcd(W_W, \gcd(d + 1, G_{00})),$$
     $$\gcd\big(\gcd(\gcd(W_W, W_{\bar{W}}), G_{00}),\, d + 2\big) = \gcd(r_c + 1, \gcd(d + 2, G_{00})),$$
     $$\gcd\big(\gcd(\gcd(W_W, W_{\bar{W}}), G_{00}),\, 2d + 1\big) = \gcd(r_c(2r_c + 1), \gcd(2d + 1, G_{00})),$$
     $$\gcd\big(\gcd(\gcd(W_W, W_{\bar{W}}), G_{00}),\, 2d + 3\big) = \gcd((r_c + 1)(2r_c + 1), \gcd(2d + 3, G_{00})).$$ -/
theorem three_layer_individual_shift_extraction_and_window_projection_ensemble_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α)
    (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    let G₀₀ := Nat.gcd p q
    let G₂₂ := Nat.gcd (2 * p - 1) (2 * q + 1)
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let Q_U := (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)
    let S_U := (p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)
    let Q_Ubar := (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)
    let S_Ubar := ((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
      ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))
    let Q_W := (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)
    let S_W := ((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
      ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q))
    let Q_Wbar := (d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)
    let S_Wbar := (q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)
    let W_U := Nat.gcd Q_U S_U
    let W_Ubar := Nat.gcd Q_Ubar S_Ubar
    let W_W := Nat.gcd Q_W S_W
    let W_Wbar := Nat.gcd Q_Wbar S_Wbar
    q = c * d →
    -- 1. Universal Form I and Form II individual shift extraction
    ((∀ x y M G : ℕ, x + y = M →
        Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) (M + 1) =
          Nat.gcd (y * (y + 1) * (2 * y + 1)) (Nat.gcd (M + 1) G) ∧
        (Nat.Coprime G 6 →
         Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) M =
           Nat.gcd y (Nat.gcd M G) ∧
         Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) (M + 2) =
           Nat.gcd (y + 1) (Nat.gcd (M + 2) G) ∧
         Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) (2 * M + 1) =
           Nat.gcd (y * (2 * y + 1)) (Nat.gcd (2 * M + 1) G) ∧
         Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) (2 * M + 3) =
           Nat.gcd ((y + 1) * (2 * y + 1)) (Nat.gcd (2 * M + 3) G))) ∧
     (∀ X Y N G : ℕ, 1 ≤ X → 1 ≤ Y → X + Y = N →
        Nat.gcd (Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G) N =
          Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) (Nat.gcd N G) ∧
        (Nat.Coprime (N - 1) G →
         Nat.gcd (Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G) (2 * N + 1) =
           Nat.gcd (Y * (2 * Y + 1)) (Nat.gcd (2 * N + 1) G) ∧
         (Nat.Coprime G 3 →
          Nat.gcd (Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G) (N + 1) =
            Nat.gcd (2 * Y + 1) (Nat.gcd (N + 1) G) ∧
          Nat.gcd (Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G) (2 * N - 1) =
            Nat.gcd (Y * (2 * Y - 1)) (Nat.gcd (2 * N - 1) G))))) ∧
    -- 2. Unconditional (2b + 3) and (2d + 3) outer-shift extraction on (G₂₂, G₂₂')
    ((Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (2 * b + 3) =
        Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) ∧
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (2 * b + 3) =
         Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂'))) ∧
     (1 ≤ k_c →
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (2 * d + 3) =
        Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) ∧
      (1 ≤ u_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (2 * d + 3) =
         Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')))) ∧
    -- 3. Six-coprime origin G₀₀ complete five-shift extraction for joint windows
    (Nat.Coprime G₀₀ 6 →
     (Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) b = Nat.gcd b G₀₀ ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (b + 1) = Nat.gcd W_U (Nat.gcd (b + 1) G₀₀) ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (b + 2) = Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (2 * b + 1) =
        Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (2 * b + 3) =
        Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀)) ∧
     (1 ≤ k_c →
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) d = Nat.gcd d G₀₀ ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) (d + 1) = Nat.gcd W_W (Nat.gcd (d + 1) G₀₀) ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) (d + 2) = Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) (2 * d + 1) =
        Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 1) G₀₀) ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) (2 * d + 3) =
        Nat.gcd ((r_c + 1) * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₀₀))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₂₂ G₂₂'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_365 := three_layer_universal_five_shift_target_decomposition_and_joint_window_four_shift_g22_reduction_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_365_I := h_365.1.1
  have h_365_II := h_365.1.2
  have h_365_pr := h_365.2.1
  have h_365_fl := h_365.2.2
  clear h_365
  have h_371 := three_layer_five_shift_coprimality_and_codivisor_origin_descent_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_371_1 := h_371.1
  clear h_371
  have h_extract_mul : ∀ F R S : ℕ,
      F ∣ S → Nat.Coprime S R → Nat.gcd (F * R) S = F := by
    intro F R S hdF hcop
    apply Nat.dvd_antisymm
    · exact (hcop.coprime_dvd_left (Nat.gcd_dvd_right (F * R) S)).dvd_of_dvd_mul_right
        (Nat.gcd_dvd_left (F * R) S)
    · exact Nat.dvd_gcd ⟨R, rfl⟩ hdF
  have h_dvd_shift : ∀ A S G : ℕ, Nat.gcd A (Nat.gcd S G) ∣ S :=
    fun A S G => dvd_trans (Nat.gcd_dvd_right A (Nat.gcd S G)) (Nat.gcd_dvd_left S G)
  -- 1. Universal Form I and Form II individual shift extraction
  have h_part1_I : ∀ x y M G : ℕ, x + y = M →
      Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) (M + 1) =
        Nat.gcd (y * (y + 1) * (2 * y + 1)) (Nat.gcd (M + 1) G) ∧
      (Nat.Coprime G 6 →
       Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) M =
         Nat.gcd y (Nat.gcd M G) ∧
       Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) (M + 2) =
         Nat.gcd (y + 1) (Nat.gcd (M + 2) G) ∧
       Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) (2 * M + 1) =
         Nat.gcd (y * (2 * y + 1)) (Nat.gcd (2 * M + 1) G) ∧
       Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) (2 * M + 3) =
         Nat.gcd ((y + 1) * (2 * y + 1)) (Nat.gcd (2 * M + 3) G)) := by
    intro x y M G hxy
    have h5 := (h_365_I x y M G hxy).1
    have hM := h_371_1 M
    set F₀ := Nat.gcd y (Nat.gcd M G)
    set F₁ := Nat.gcd (y * (y + 1) * (2 * y + 1)) (Nat.gcd (M + 1) G)
    set F₂ := Nat.gcd (y + 1) (Nat.gcd (M + 2) G)
    set F₃ := Nat.gcd (y * (2 * y + 1)) (Nat.gcd (2 * M + 1) G)
    set F₄ := Nat.gcd ((y + 1) * (2 * y + 1)) (Nat.gcd (2 * M + 3) G)
    have hd₀ : F₀ ∣ M := h_dvd_shift y M G
    have hd₁ : F₁ ∣ M + 1 := h_dvd_shift _ (M + 1) G
    have hd₂ : F₂ ∣ M + 2 := h_dvd_shift (y + 1) (M + 2) G
    have hd₃ : F₃ ∣ 2 * M + 1 := h_dvd_shift _ (2 * M + 1) G
    have hd₄ : F₄ ∣ 2 * M + 3 := h_dvd_shift _ (2 * M + 3) G
    have h_ext_M1 :
        Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) (M + 1) = F₁ := by
      have h_rw : Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G =
          F₁ * (F₀ * F₂ * F₃ * F₄) := by rw [h5]; ring
      rw [h_rw]
      refine h_extract_mul F₁ (F₀ * F₂ * F₃ * F₄) (M + 1) hd₁ ?_
      exact hM.2.1.1.coprime_dvd_right
        (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul hd₀ hd₂) hd₃) hd₄)
    refine ⟨h_ext_M1, fun hg6 => ?_⟩
    have hg2 : Nat.Coprime G 2 := hg6.coprime_dvd_right ⟨3, rfl⟩
    have hg3 : Nat.Coprime G 3 := hg6.coprime_dvd_right ⟨2, rfl⟩
    have hd₀_G : F₀ ∣ G := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right M G)
    have hd₂_G : F₂ ∣ G := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (M + 2) G)
    have hd₃_G : F₃ ∣ G := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * M + 1) G)
    have hd₄_G : F₄ ∣ G := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * M + 3) G)
    have hc_M_F₂ : Nat.Coprime M F₂ := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hd1 : Nat.gcd M F₂ ∣ Nat.gcd M (M + 2) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left M F₂) (dvd_trans (Nat.gcd_dvd_right M F₂) hd₂)
      rw [hM.2.2.1.1] at hd1
      have hd2 : Nat.gcd M F₂ ∣ Nat.gcd G 2 :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right M F₂) hd₂_G) (dvd_trans hd1 (Nat.gcd_dvd_right M 2))
      rwa [hg2.gcd_eq_one] at hd2
    have hc_M_F₄ : Nat.Coprime M F₄ := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hd1 : Nat.gcd M F₄ ∣ Nat.gcd M (2 * M + 3) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left M F₄) (dvd_trans (Nat.gcd_dvd_right M F₄) hd₄)
      rw [hM.2.2.1.2.1] at hd1
      have hd3 : Nat.gcd M F₄ ∣ Nat.gcd G 3 :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right M F₄) hd₄_G) (dvd_trans hd1 (Nat.gcd_dvd_right M 3))
      rwa [hg3.gcd_eq_one] at hd3
    have hc_M2_F₀ : Nat.Coprime (M + 2) F₀ := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hd1 : Nat.gcd (M + 2) F₀ ∣ Nat.gcd M (M + 2) :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right (M + 2) F₀) hd₀) (Nat.gcd_dvd_left (M + 2) F₀)
      rw [hM.2.2.1.1] at hd1
      have hd2 : Nat.gcd (M + 2) F₀ ∣ Nat.gcd G 2 :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right (M + 2) F₀) hd₀_G) (dvd_trans hd1 (Nat.gcd_dvd_right M 2))
      rwa [hg2.gcd_eq_one] at hd2
    have hc_M2_F₃ : Nat.Coprime (M + 2) F₃ := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hd1 : Nat.gcd (M + 2) F₃ ∣ Nat.gcd (M + 2) (2 * M + 1) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left (M + 2) F₃) (dvd_trans (Nat.gcd_dvd_right (M + 2) F₃) hd₃)
      rw [hM.2.2.1.2.2] at hd1
      have hd3 : Nat.gcd (M + 2) F₃ ∣ Nat.gcd G 3 :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right (M + 2) F₃) hd₃_G) (dvd_trans hd1 (Nat.gcd_dvd_right (M + 2) 3))
      rwa [hg3.gcd_eq_one] at hd3
    have hc_2M1_F₂ : Nat.Coprime (2 * M + 1) F₂ := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hd1 : Nat.gcd (2 * M + 1) F₂ ∣ Nat.gcd (M + 2) (2 * M + 1) :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right (2 * M + 1) F₂) hd₂) (Nat.gcd_dvd_left (2 * M + 1) F₂)
      rw [hM.2.2.1.2.2] at hd1
      have hd3 : Nat.gcd (2 * M + 1) F₂ ∣ Nat.gcd G 3 :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right (2 * M + 1) F₂) hd₂_G) (dvd_trans hd1 (Nat.gcd_dvd_right (M + 2) 3))
      rwa [hg3.gcd_eq_one] at hd3
    have hc_2M3_F₀ : Nat.Coprime (2 * M + 3) F₀ := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hd1 : Nat.gcd (2 * M + 3) F₀ ∣ Nat.gcd M (2 * M + 3) :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right (2 * M + 3) F₀) hd₀) (Nat.gcd_dvd_left (2 * M + 3) F₀)
      rw [hM.2.2.1.2.1] at hd1
      have hd3 : Nat.gcd (2 * M + 3) F₀ ∣ Nat.gcd G 3 :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right (2 * M + 3) F₀) hd₀_G) (dvd_trans hd1 (Nat.gcd_dvd_right M 3))
      rwa [hg3.gcd_eq_one] at hd3
    have h_ext_M :
        Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) M = F₀ := by
      have h_rw : Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G =
          F₀ * (F₁ * F₂ * F₃ * F₄) := by rw [h5]; ring
      rw [h_rw]
      exact h_extract_mul F₀ (F₁ * F₂ * F₃ * F₄) M hd₀
        ((((hM.1.1.coprime_dvd_right hd₁).mul_right hc_M_F₂).mul_right
          (hM.1.2.1.coprime_dvd_right hd₃)).mul_right hc_M_F₄)
    have h_ext_M2 :
        Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) (M + 2) = F₂ := by
      have h_rw : Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G =
          F₂ * (F₀ * F₁ * F₃ * F₄) := by rw [h5]; ring
      rw [h_rw]
      exact h_extract_mul F₂ (F₀ * F₁ * F₃ * F₄) (M + 2) hd₂
        (((hc_M2_F₀.mul_right (hM.1.2.2.1.symm.coprime_dvd_right hd₁)).mul_right hc_M2_F₃).mul_right
          (hM.1.2.2.2.2.2.1.coprime_dvd_right hd₄))
    have h_ext_2M1 :
        Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) (2 * M + 1) = F₃ := by
      have h_rw : Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G =
          F₃ * (F₀ * F₁ * F₂ * F₄) := by rw [h5]; ring
      rw [h_rw]
      exact h_extract_mul F₃ (F₀ * F₁ * F₂ * F₄) (2 * M + 1) hd₃
        ((((hM.1.2.1.symm.coprime_dvd_right hd₀).mul_right (hM.1.2.2.2.1.symm.coprime_dvd_right hd₁)).mul_right
          hc_2M1_F₂).mul_right (hM.1.2.2.2.2.2.2.coprime_dvd_right hd₄))
    have h_ext_2M3 :
        Nat.gcd (Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G) (2 * M + 3) = F₄ := by
      have h_rw : Nat.gcd (Nat.gcd (x * (x + 1) * (2 * x + 1)) (y * (y + 1) * (2 * y + 1))) G =
          F₄ * (F₀ * F₁ * F₂ * F₃) := by rw [h5]; ring
      rw [h_rw]
      exact h_extract_mul F₄ (F₀ * F₁ * F₂ * F₃) (2 * M + 3) hd₄
        (((hc_2M3_F₀.mul_right (hM.1.2.2.2.2.1.symm.coprime_dvd_right hd₁)).mul_right
          (hM.1.2.2.2.2.2.1.symm.coprime_dvd_right hd₂)).mul_right
          (hM.1.2.2.2.2.2.2.symm.coprime_dvd_right hd₃))
    exact ⟨h_ext_M, h_ext_M2, h_ext_2M1, h_ext_2M3⟩
  have h_part1_II : ∀ X Y N G : ℕ, 1 ≤ X → 1 ≤ Y → X + Y = N →
      Nat.gcd (Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G) N =
        Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) (Nat.gcd N G) ∧
      (Nat.Coprime (N - 1) G →
       Nat.gcd (Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G) (2 * N + 1) =
         Nat.gcd (Y * (2 * Y + 1)) (Nat.gcd (2 * N + 1) G) ∧
       (Nat.Coprime G 3 →
        Nat.gcd (Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G) (N + 1) =
          Nat.gcd (2 * Y + 1) (Nat.gcd (N + 1) G) ∧
        Nat.gcd (Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G) (2 * N - 1) =
          Nat.gcd (Y * (2 * Y - 1)) (Nat.gcd (2 * N - 1) G))) := by
    intro X Y N G hX hY hXY
    have h5 := (h_365_II X Y N G hX hY hXY).1
    have hN1 : (N - 1) + 1 = N := by omega
    have hN2 : (N - 1) + 2 = N + 1 := by omega
    have h2Nsub1 : 2 * (N - 1) + 1 = 2 * N - 1 := by omega
    have h2Nadd1 : 2 * (N - 1) + 3 = 2 * N + 1 := by omega
    have hM := h_371_1 (N - 1)
    set F₀ := Nat.gcd (2 * Y - 1) (Nat.gcd (N - 1) G)
    set F₁ := Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) (Nat.gcd N G)
    set F₂ := Nat.gcd (2 * Y + 1) (Nat.gcd (N + 1) G)
    set F₃ := Nat.gcd (Y * (2 * Y - 1)) (Nat.gcd (2 * N - 1) G)
    set F₄ := Nat.gcd (Y * (2 * Y + 1)) (Nat.gcd (2 * N + 1) G)
    have hd₀ : F₀ ∣ N - 1 := h_dvd_shift _ (N - 1) G
    have hd₁ : F₁ ∣ N := h_dvd_shift _ N G
    have hd₂ : F₂ ∣ N + 1 := h_dvd_shift _ (N + 1) G
    have hd₃ : F₃ ∣ 2 * N - 1 := h_dvd_shift _ (2 * N - 1) G
    have hd₄ : F₄ ∣ 2 * N + 1 := h_dvd_shift _ (2 * N + 1) G
    have hc_N_all : Nat.Coprime N ((N - 1) * (N + 1) * (2 * N - 1) * (2 * N + 1)) := by
      have h := hM.2.1.1
      rwa [hN1, hN2, h2Nsub1, h2Nadd1] at h
    have h_ext_N :
        Nat.gcd (Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G) N = F₁ := by
      have h_rw : Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G =
          F₁ * (F₀ * F₂ * F₃ * F₄) := by rw [h5]; ring
      rw [h_rw]
      exact h_extract_mul F₁ (F₀ * F₂ * F₃ * F₄) N hd₁
        (hc_N_all.coprime_dvd_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul hd₀ hd₂) hd₃) hd₄))
    refine ⟨h_ext_N, fun hcN1 => ?_⟩
    have hF₀_1 : F₀ = 1 := by
      dsimp only [F₀]
      rw [hcN1.gcd_eq_one, Nat.gcd_one_right]
    have hc_2N1_3 : Nat.Coprime (2 * N + 1) (N * (N + 1) * (2 * N - 1)) := by
      have h := hM.2.1.2.2
      rwa [hN1, hN2, h2Nsub1, h2Nadd1] at h
    have h_ext_2N1 :
        Nat.gcd (Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G) (2 * N + 1) = F₄ := by
      have h_rw : Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G =
          F₄ * (F₁ * F₂ * F₃) := by rw [h5, hF₀_1]; ring
      rw [h_rw]
      exact h_extract_mul F₄ (F₁ * F₂ * F₃) (2 * N + 1) hd₄
        (hc_2N1_3.coprime_dvd_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul hd₁ hd₂) hd₃))
    refine ⟨h_ext_2N1, fun hg3 => ?_⟩
    have hd₂_G : F₂ ∣ G := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (N + 1) G)
    have hd₃_G : F₃ ∣ G := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * N - 1) G)
    have hc_N1_F₃ : Nat.Coprime (N + 1) F₃ := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hd1 : Nat.gcd (N + 1) F₃ ∣ Nat.gcd ((N - 1) + 2) (2 * (N - 1) + 1) := by
        rw [hN2, h2Nsub1]
        exact Nat.dvd_gcd (Nat.gcd_dvd_left (N + 1) F₃) (dvd_trans (Nat.gcd_dvd_right (N + 1) F₃) hd₃)
      rw [hM.2.2.1.2.2] at hd1
      have hd3 : Nat.gcd (N + 1) F₃ ∣ Nat.gcd G 3 :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right (N + 1) F₃) hd₃_G) (dvd_trans hd1 (Nat.gcd_dvd_right _ 3))
      rwa [hg3.gcd_eq_one] at hd3
    have hc_2Nsub1_F₂ : Nat.Coprime (2 * N - 1) F₂ := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hd1 : Nat.gcd (2 * N - 1) F₂ ∣ Nat.gcd ((N - 1) + 2) (2 * (N - 1) + 1) := by
        rw [hN2, h2Nsub1]
        exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right (2 * N - 1) F₂) hd₂) (Nat.gcd_dvd_left (2 * N - 1) F₂)
      rw [hM.2.2.1.2.2] at hd1
      have hd3 : Nat.gcd (2 * N - 1) F₂ ∣ Nat.gcd G 3 :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right (2 * N - 1) F₂) hd₂_G) (dvd_trans hd1 (Nat.gcd_dvd_right _ 3))
      rwa [hg3.gcd_eq_one] at hd3
    have hc_N_N1 : Nat.Coprime N (N + 1) := by
      have h := hM.1.2.2.1; rwa [hN1, hN2] at h
    have hc_N1_2N1 : Nat.Coprime (N + 1) (2 * N + 1) := by
      have h := hM.1.2.2.2.2.2.1; rwa [hN2, h2Nadd1] at h
    have hc_N_2Nsub1 : Nat.Coprime N (2 * N - 1) := by
      have h := hM.1.2.2.2.1; rwa [hN1, h2Nsub1] at h
    have hc_2Nsub1_2N1 : Nat.Coprime (2 * N - 1) (2 * N + 1) := by
      have h := hM.1.2.2.2.2.2.2; rwa [h2Nsub1, h2Nadd1] at h
    have h_ext_N1 :
        Nat.gcd (Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G) (N + 1) = F₂ := by
      have h_rw : Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G =
          F₂ * (F₁ * F₃ * F₄) := by rw [h5, hF₀_1]; ring
      rw [h_rw]
      exact h_extract_mul F₂ (F₁ * F₃ * F₄) (N + 1) hd₂
        (((hc_N_N1.symm.coprime_dvd_right hd₁).mul_right hc_N1_F₃).mul_right (hc_N1_2N1.coprime_dvd_right hd₄))
    have h_ext_2Nsub1 :
        Nat.gcd (Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G) (2 * N - 1) = F₃ := by
      have h_rw : Nat.gcd (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) (Y * (2 * Y - 1) * (2 * Y + 1))) G =
          F₃ * (F₁ * F₂ * F₄) := by rw [h5, hF₀_1]; ring
      rw [h_rw]
      exact h_extract_mul F₃ (F₁ * F₂ * F₄) (2 * N - 1) hd₃
        (((hc_N_2Nsub1.symm.coprime_dvd_right hd₁).mul_right hc_2Nsub1_F₂).mul_right
          (hc_2Nsub1_2N1.coprime_dvd_right hd₄))
    exact ⟨h_ext_N1, h_ext_2Nsub1⟩
  -- 2. Unconditional (2b + 3) and (2d + 3) outer-shift extraction on (G₂₂, G₂₂')
  have h_part2 :
      (Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (2 * b + 3) =
         Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) ∧
       (1 ≤ t_a →
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (2 * b + 3) =
          Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂'))) ∧
      (1 ≤ k_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (2 * d + 3) =
         Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) ∧
       (1 ≤ u_c →
        Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (2 * d + 3) =
          Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂'))) := by
    have hc_2b3_b : Nat.Coprime (2 * b + 3) ((b + 1) * (b + 2) * (2 * b + 1)) := (h_371_1 b).2.1.2.2
    have hc_2d3_d : Nat.Coprime (2 * d + 3) ((d + 1) * (d + 2) * (2 * d + 1)) := (h_371_1 d).2.1.2.2
    have h_pr_22 :
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (2 * b + 3) =
          Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) := by
      have h_rw : Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂ =
          Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) *
          (Nat.gcd W_U (Nat.gcd (b + 1) G₂₂) *
           Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
           Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂)) := by
        rw [h_365_pr.2.1]; ring
      rw [h_rw]
      exact h_extract_mul _ _ (2 * b + 3) (h_dvd_shift _ (2 * b + 3) G₂₂)
        (hc_2b3_b.coprime_dvd_right
          (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul (h_dvd_shift _ (b + 1) G₂₂) (h_dvd_shift _ (b + 2) G₂₂))
            (h_dvd_shift _ (2 * b + 1) G₂₂)))
    have h_pr_22' : 1 ≤ t_a →
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (2 * b + 3) =
          Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂') := by
      intro hta
      have h_rw : Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂' =
          Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂') *
          (Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') *
           Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂') *
           Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂')) := by
        rw [h_365_pr.2.2 hta]; ring
      rw [h_rw]
      exact h_extract_mul _ _ (2 * b + 3) (h_dvd_shift _ (2 * b + 3) G₂₂')
        (hc_2b3_b.coprime_dvd_right
          (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul (h_dvd_shift _ (b + 1) G₂₂') (h_dvd_shift _ (b + 2) G₂₂'))
            (h_dvd_shift _ (2 * b + 1) G₂₂')))
    have h_fl : 1 ≤ k_c →
        Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (2 * d + 3) =
          Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) ∧
        (1 ≤ u_c →
         Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (2 * d + 3) =
           Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')) := by
      intro hkc
      have h_22 :
          Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (2 * d + 3) =
            Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) := by
        have h_rw : Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂ =
            Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) *
            (Nat.gcd W_W (Nat.gcd (d + 1) G₂₂) *
             Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
             Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂)) := by
          rw [(h_365_fl.1 hkc).2]; ring
        rw [h_rw]
        exact h_extract_mul _ _ (2 * d + 3) (h_dvd_shift _ (2 * d + 3) G₂₂)
          (hc_2d3_d.coprime_dvd_right
            (Nat.mul_dvd_mul
              (Nat.mul_dvd_mul (h_dvd_shift _ (d + 1) G₂₂) (h_dvd_shift _ (d + 2) G₂₂))
              (h_dvd_shift _ (2 * d + 1) G₂₂)))
      refine ⟨h_22, fun huc => ?_⟩
      have h_rw : Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂' =
          Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂') *
          (Nat.gcd W_W (Nat.gcd (d + 1) G₂₂') *
           Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂') *
           Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂')) := by
        rw [h_365_fl.2 hkc huc]; ring
      rw [h_rw]
      exact h_extract_mul _ _ (2 * d + 3) (h_dvd_shift _ (2 * d + 3) G₂₂')
        (hc_2d3_d.coprime_dvd_right
          (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul (h_dvd_shift _ (d + 1) G₂₂') (h_dvd_shift _ (d + 2) G₂₂'))
            (h_dvd_shift _ (2 * d + 1) G₂₂')))
    exact ⟨⟨h_pr_22, h_pr_22'⟩, h_fl⟩
  -- 3. Six-coprime origin G₀₀ complete five-shift extraction for joint windows
  have h_part3 : Nat.Coprime G₀₀ 6 →
      (Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) b = Nat.gcd b G₀₀ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (b + 1) = Nat.gcd W_U (Nat.gcd (b + 1) G₀₀) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (b + 2) = Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (2 * b + 1) =
         Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (2 * b + 3) =
         Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀)) ∧
      (1 ≤ k_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) d = Nat.gcd d G₀₀ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) (d + 1) = Nat.gcd W_W (Nat.gcd (d + 1) G₀₀) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) (d + 2) = Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) (2 * d + 1) =
         Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 1) G₀₀) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) (2 * d + 3) =
         Nat.gcd ((r_c + 1) * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₀₀)) := by
    intro hg6
    have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have h_ta_add : t_a + tbar_a = b := h_diag.1.1.1
    have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
    clear h_diag
    have h_uc_add : u_c + r_c = d := (Nat.add_comm u_c r_c).trans h_rc_uc
    have h_364 := three_layer_five_shift_cross_remainder_grid_factorizations_and_joint_window_gcds_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have h_364_pr_00 := h_364.2.1.1
    have h_364_fl_00 := h_364.2.2.1
    clear h_364
    have h_361 := three_layer_form_one_shifted_reflection_and_full_ensemble_window_invariance_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have h_361_pr_00 := h_361.1.2.1.2.1.1
    have h_361_fl_00 := h_361.1.2.2.2.1
    clear h_361
    have h_341 := three_layer_complementary_window_divisor_congruences_and_fourfold_cross_domain_collapse_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have h_tbar_bq : Nat.gcd tbar_a b = Nat.gcd b q := h_341.1.1.1.1
    have h_rc_pd : Nat.gcd r_c d = Nat.gcd p d := h_341.1.2.1.1
    clear h_341
    have h_tbar_b00 : Nat.gcd tbar_a (Nat.gcd b G₀₀) = Nat.gcd b G₀₀ := by
      rw [← Nat.gcd_assoc, h_tbar_bq, Nat.gcd_assoc, Nat.gcd_eq_right (Nat.gcd_dvd_right p q)]
    have h_rc_d00 : Nat.gcd r_c (Nat.gcd d G₀₀) = Nat.gcd d G₀₀ := by
      rw [← Nat.gcd_assoc, h_rc_pd, Nat.gcd_assoc,
          Nat.gcd_eq_right (dvd_trans (Nat.gcd_dvd_right d G₀₀) (Nat.gcd_dvd_left p q))]
    have hI_pr := h_part1_I t_a tbar_a b G₀₀ h_ta_add
    have hI_pr_6 := hI_pr.2 hg6
    have h_pr_res :
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) b = Nat.gcd b G₀₀ ∧
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (b + 1) = Nat.gcd W_U (Nat.gcd (b + 1) G₀₀) ∧
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (b + 2) = Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) ∧
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (2 * b + 1) =
          Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) ∧
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (2 * b + 3) =
          Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀) := by
      rw [h_364_pr_00]
      exact ⟨hI_pr_6.1.trans h_tbar_b00,
             hI_pr.1.trans h_361_pr_00.symm,
             hI_pr_6.2.1, hI_pr_6.2.2.1, hI_pr_6.2.2.2⟩
    refine ⟨h_pr_res, fun hkc => ?_⟩
    have hI_fl := h_part1_I u_c r_c d G₀₀ h_uc_add
    have hI_fl_6 := hI_fl.2 hg6
    rw [(h_364_fl_00 hkc).1]
    exact ⟨hI_fl_6.1.trans h_rc_d00,
           hI_fl.1.trans (h_361_fl_00 hkc).1.1.symm,
           hI_fl_6.2.1, hI_fl_6.2.2.1, hI_fl_6.2.2.2⟩
  exact ⟨⟨h_part1_I, h_part1_II⟩, h_part2, h_part3⟩

/-- **Three-Layer Full-Ensemble Individual Shift Extraction and Cross-Domain Projection
Multiplicativity Theorem (Theorem 374)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Unconditional Projection Multiplicativity Across $(G_{22}, G_{22}')$ and $(G_{00}, G_{22}, G_{22}')$**:
   For all $W, S \in \mathbb{N}$:
   $$\gcd(\gcd(W, G_{22} G_{22}'), S) = \gcd(\gcd(W, G_{22}), S) \cdot \gcd(\gcd(W, G_{22}'), S),$$
   $$\gcd(\gcd(W, G_{00} G_{22} G_{22}'), S)
     = \gcd(\gcd(W, G_{00}), S) \cdot \gcd(\gcd(W, G_{22}), S) \cdot \gcd(\gcd(W, G_{22}'), S),$$
   and consequently for $2b + 3$ (when $1 \le t_a$) and $2d + 3$ (when $1 \le k_c, 1 \le u_c$):
   $$\gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{22} G_{22}'),\, 2b + 3\big)
     = \gcd\big(\bar{t}_a(2\bar{t}_a + 1),\, \gcd(2b + 3, G_{22})\big)
       \cdot \gcd\big(t_a(2t_a + 1),\, \gcd(2b + 3, G_{22}')\big),$$
   $$\gcd\big(\gcd(\gcd(W_W, W_{\bar{W}}), G_{22} G_{22}'),\, 2d + 3\big)
     = \gcd\big(r_c(2r_c + 1),\, \gcd(2d + 3, G_{22})\big)
       \cdot \gcd\big(u_c(2u_c + 1),\, \gcd(2d + 3, G_{22}')\big).$$
2. **Three-Coprime $(G_{22}, G_{22}')$ Complete Four-Shift Extraction for Joint Windows**:
   - When $\operatorname{Coprime}(G_{22}, 3)$:
     $$\gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{22}),\, b + 1\big) = \gcd(W_U, \gcd(b + 1, G_{22})),$$
     $$\gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{22}),\, b + 2\big) = \gcd(2\bar{t}_a + 1, \gcd(b + 2, G_{22})),$$
     $$\gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{22}),\, 2b + 1\big) = \gcd(\bar{t}_a(2\bar{t}_a - 1), \gcd(2b + 1, G_{22})),$$
     $$\gcd\big(\gcd(\gcd(W_U, W_{\bar{U}}), G_{22}),\, 2b + 3\big) = \gcd(\bar{t}_a(2\bar{t}_a + 1), \gcd(2b + 3, G_{22})),$$
     and when $1 \le k_c$, the dual four-shift extractions hold for $\gcd(W_W, W_{\bar{W}})$ on $G_{22}$,
   - When $\operatorname{Coprime}(G_{22}', 3)$:
     when $1 \le t_a$, the four-shift extractions hold for $\gcd(W_U, W_{\bar{U}})$ on $G_{22}'$,
     and when $1 \le k_c, 1 \le u_c$, the dual four-shift extractions hold for $\gcd(W_W, W_{\bar{W}})$ on $G_{22}'$.
3. **Six-Coprime $(G_{00} G_{22} G_{22}')$ Complete Five-Shift Extraction for Joint Windows**:
   When $\operatorname{Coprime}(G_{00}, 6)$, $\operatorname{Coprime}(G_{22}, 3)$, and $\operatorname{Coprime}(G_{22}', 3)$:
   - When $1 \le t_a$, all five shift components of $\gcd(\gcd(W_U, W_{\bar{U}}), G_{00} G_{22} G_{22}')$ are extracted by taking $\gcd(\cdot, S)$ for $S \in \{b, b + 1, b + 2, 2b + 1, 2b + 3\}$,
   - When $1 \le k_c$ and $1 \le u_c$, all five shift components of $\gcd(\gcd(W_W, W_{\bar{W}}), G_{00} G_{22} G_{22}')$ are extracted by taking $\gcd(\cdot, S)$ for $S \in \{d, d + 1, d + 2, 2d + 1, 2d + 3\}$. -/
theorem three_layer_full_ensemble_individual_shift_extraction_and_cross_remainder_projections_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α)
    (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    let G₀₀ := Nat.gcd p q
    let G₂₂ := Nat.gcd (2 * p - 1) (2 * q + 1)
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let Q_U := (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)
    let S_U := (p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)
    let Q_Ubar := (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)
    let S_Ubar := ((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
      ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))
    let Q_W := (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)
    let S_W := ((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
      ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q))
    let Q_Wbar := (d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)
    let S_Wbar := (q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)
    let W_U := Nat.gcd Q_U S_U
    let W_Ubar := Nat.gcd Q_Ubar S_Ubar
    let W_W := Nat.gcd Q_W S_W
    let W_Wbar := Nat.gcd Q_Wbar S_Wbar
    q = c * d →
    -- 1. Unconditional projection multiplicativity and (2b + 3, 2d + 3) outer-shift extraction on G₂₂ * G₂₂'
    ((∀ W S : ℕ,
        Nat.gcd (Nat.gcd W (G₂₂ * G₂₂')) S =
          Nat.gcd (Nat.gcd W G₂₂) S * Nat.gcd (Nat.gcd W G₂₂') S ∧
        Nat.gcd (Nat.gcd W (G₀₀ * G₂₂ * G₂₂')) S =
          Nat.gcd (Nat.gcd W G₀₀) S * Nat.gcd (Nat.gcd W G₂₂) S * Nat.gcd (Nat.gcd W G₂₂') S) ∧
     (1 ≤ t_a →
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₂₂ * G₂₂')) (2 * b + 3) =
        Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) *
        Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) ∧
     (1 ≤ k_c → 1 ≤ u_c →
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₂₂ * G₂₂')) (2 * d + 3) =
        Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) *
        Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂'))) ∧
    -- 2. Three-coprime (G₂₂, G₂₂') complete four-shift extraction for joint windows
    ((Nat.Coprime G₂₂ 3 →
      (Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (b + 1) = Nat.gcd W_U (Nat.gcd (b + 1) G₂₂) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (b + 2) = Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (2 * b + 1) =
         Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (2 * b + 3) =
         Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂)) ∧
      (1 ≤ k_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (d + 1) = Nat.gcd W_W (Nat.gcd (d + 1) G₂₂) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (d + 2) = Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (2 * d + 1) =
         Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (2 * d + 3) =
         Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂))) ∧
     (Nat.Coprime G₂₂' 3 →
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (b + 1) = Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (b + 2) = Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (2 * b + 1) =
         Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (2 * b + 3) =
         Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (d + 1) = Nat.gcd W_W (Nat.gcd (d + 1) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (d + 2) = Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (2 * d + 1) =
         Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (2 * d + 3) =
         Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')))) ∧
    -- 3. Six-coprime (G₀₀ * G₂₂ * G₂₂') complete five-shift extraction for joint windows
    (Nat.Coprime G₀₀ 6 → Nat.Coprime G₂₂ 3 → Nat.Coprime G₂₂' 3 →
     (1 ≤ t_a →
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂')) b = Nat.gcd b G₀₀ ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂')) (b + 1) =
        Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂')) (b + 2) =
        Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) *
        Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
        Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂') ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂')) (2 * b + 1) =
        Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) *
        Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) *
        Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂') ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂')) (2 * b + 3) =
        Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀) *
        Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) *
        Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) ∧
     (1 ≤ k_c → 1 ≤ u_c →
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂')) d = Nat.gcd d G₀₀ ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂')) (d + 1) =
        Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂')) (d + 2) =
        Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) *
        Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
        Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂') ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂')) (2 * d + 1) =
        Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 1) G₀₀) *
        Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) *
        Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂') ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂')) (2 * d + 3) =
        Nat.gcd ((r_c + 1) * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₀₀) *
        Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) *
        Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂'))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₂₂ G₂₂'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_349 := three_layer_seven_component_global_grid_and_cross_quartet_intersection_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_22_22' : Nat.Coprime G₂₂ G₂₂' := h_349.1.1.1.2.2.2.2
  clear h_349
  have h_357 := three_layer_six_coprime_anti_diagonal_collapse_and_five_factor_window_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul_diag3 := h_357.2.1
  clear h_357
  have h_373 := three_layer_individual_shift_extraction_and_window_projection_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_373_II := h_373.1.2
  have h_373_2 := h_373.2.1
  have h_373_3 := h_373.2.2
  clear h_373
  have hcomm_proj : ∀ W G S : ℕ, Nat.gcd (Nat.gcd W G) S = Nat.gcd (Nat.gcd W S) G := by
    intro W G S
    rw [Nat.gcd_assoc W G S, Nat.gcd_comm G S, ← Nat.gcd_assoc W S G]
  have h_proj_mul2 : ∀ W S : ℕ,
      Nat.gcd (Nat.gcd W (G₂₂ * G₂₂')) S =
        Nat.gcd (Nat.gcd W G₂₂) S * Nat.gcd (Nat.gcd W G₂₂') S := by
    intro W S
    rw [hcomm_proj W (G₂₂ * G₂₂') S, hc_22_22'.gcd_mul (Nat.gcd W S),
        ← hcomm_proj W G₂₂ S, ← hcomm_proj W G₂₂' S]
  have h_proj_mul3 : ∀ W S : ℕ,
      Nat.gcd (Nat.gcd W (G₀₀ * G₂₂ * G₂₂')) S =
        Nat.gcd (Nat.gcd W G₀₀) S * Nat.gcd (Nat.gcd W G₂₂) S * Nat.gcd (Nat.gcd W G₂₂') S := by
    intro W S
    rw [hcomm_proj W (G₀₀ * G₂₂ * G₂₂') S, h_mul_diag3 (Nat.gcd W S),
        ← hcomm_proj W G₀₀ S, ← hcomm_proj W G₂₂ S, ← hcomm_proj W G₂₂' S]
  -- 1. Unconditional projection multiplicativity and (2b + 3, 2d + 3) outer-shift extraction on G₂₂ * G₂₂'
  have h_part1 :
      (∀ W S : ℕ,
         Nat.gcd (Nat.gcd W (G₂₂ * G₂₂')) S =
           Nat.gcd (Nat.gcd W G₂₂) S * Nat.gcd (Nat.gcd W G₂₂') S ∧
         Nat.gcd (Nat.gcd W (G₀₀ * G₂₂ * G₂₂')) S =
           Nat.gcd (Nat.gcd W G₀₀) S * Nat.gcd (Nat.gcd W G₂₂) S * Nat.gcd (Nat.gcd W G₂₂') S) ∧
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₂₂ * G₂₂')) (2 * b + 3) =
         Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) *
         Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₂₂ * G₂₂')) (2 * d + 3) =
         Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) *
         Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')) := by
    refine ⟨fun W S => ⟨h_proj_mul2 W S, h_proj_mul3 W S⟩, fun hta => ?_, fun hkc huc => ?_⟩
    · rw [h_proj_mul2 (Nat.gcd W_U W_Ubar) (2 * b + 3), h_373_2.1.1, h_373_2.1.2 hta]
    · rw [h_proj_mul2 (Nat.gcd W_W W_Wbar) (2 * d + 3), (h_373_2.2 hkc).1, (h_373_2.2 hkc).2 huc]
  -- 2. Three-coprime (G₂₂, G₂₂') complete four-shift extraction for joint windows
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_add : t_a + tbar_a = b := h_diag.1.1.1
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  have hrc_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_ta1_add : (t_a + 1) + tbar_a = b + 1 := by omega
  have h_tbar1_add : (tbar_a + 1) + t_a = b + 1 := by omega
  have h_uc1_add : (u_c + 1) + r_c = d + 1 := by omega
  have h_rc1_add : (r_c + 1) + u_c = d + 1 := by omega
  have h_331 := three_layer_divisor_global_remainder_absorption_and_triple_congruence_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_b_22 : Nat.Coprime b G₂₂ := h_331.1.1.2.2.2.1.2
  have hc_d_22 : Nat.Coprime d G₂₂ := h_331.1.2.2.2.2.1.2
  clear h_331
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_b_22' : Nat.Coprime b G₂₂' := h_346.2.1.1.1.2.2.2
  have hc_d_22' : Nat.Coprime d G₂₂' := h_346.2.1.2.1.1.2.2.2
  clear h_346
  have h_364 := three_layer_five_shift_cross_remainder_grid_factorizations_and_joint_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_364_pr := h_364.2.1
  have h_364_fl := h_364.2.2
  clear h_364
  have h_360 := three_layer_form_two_reflection_and_shifted_divisor_window_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_360_pr_22 := h_360.1.2.1.1.2.1
  have h_360_pr_22' := h_360.1.2.1.2
  have h_360_fl_22 := h_360.1.2.2.1.2
  have h_360_fl_22' := h_360.1.2.2.2
  clear h_360
  have hb2 : (b + 1) + 1 = b + 2 := by ring
  have h2b1 : 2 * (b + 1) - 1 = 2 * b + 1 := by omega
  have h2b3 : 2 * (b + 1) + 1 = 2 * b + 3 := by ring
  have hd2 : (d + 1) + 1 = d + 2 := by ring
  have h2d1 : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
  have h2d3 : 2 * (d + 1) + 1 = 2 * d + 3 := by ring
  have h_part2_22 : Nat.Coprime G₂₂ 3 →
      (Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (b + 1) = Nat.gcd W_U (Nat.gcd (b + 1) G₂₂) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (b + 2) = Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (2 * b + 1) =
         Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (2 * b + 3) =
         Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂)) ∧
      (1 ≤ k_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (d + 1) = Nat.gcd W_W (Nat.gcd (d + 1) G₂₂) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (d + 2) = Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (2 * d + 1) =
         Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (2 * d + 3) =
         Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂)) := by
    intro hg3
    have hII_pr := h_373_II (t_a + 1) tbar_a (b + 1) G₂₂ (by omega) htbar_pos h_ta1_add
    have hII_pr_3 := (hII_pr.2 hc_b_22).2 hg3
    have h_22_pr :
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (b + 1) = Nat.gcd W_U (Nat.gcd (b + 1) G₂₂) ∧
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (b + 2) = Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) ∧
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (2 * b + 1) =
          Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) ∧
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (2 * b + 3) =
          Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) := by
      refine ⟨?_, ?_, ?_, h_373_2.1.1⟩
      · rw [show 2 * (t_a + 1) - 1 = 2 * t_a + 1 by omega,
            show 2 * (t_a + 1) + 1 = 2 * t_a + 3 by ring, ← h_364_pr.2.1] at hII_pr
        exact hII_pr.1.trans h_360_pr_22.symm
      · rw [show 2 * (t_a + 1) - 1 = 2 * t_a + 1 by omega,
            show 2 * (t_a + 1) + 1 = 2 * t_a + 3 by ring, ← h_364_pr.2.1, hb2] at hII_pr_3
        exact hII_pr_3.1
      · rw [show 2 * (t_a + 1) - 1 = 2 * t_a + 1 by omega,
            show 2 * (t_a + 1) + 1 = 2 * t_a + 3 by ring, ← h_364_pr.2.1, h2b1] at hII_pr_3
        exact hII_pr_3.2
    refine ⟨h_22_pr, fun hkc => ?_⟩
    have hII_fl := h_373_II (u_c + 1) r_c (d + 1) G₂₂ (by omega) hrc_pos h_uc1_add
    have hII_fl_3 := (hII_fl.2 hc_d_22).2 hg3
    refine ⟨?_, ?_, ?_, (h_373_2.2 hkc).1⟩
    · rw [show 2 * (u_c + 1) - 1 = 2 * u_c + 1 by omega,
          show 2 * (u_c + 1) + 1 = 2 * u_c + 3 by ring, ← (h_364_fl.1 hkc).2] at hII_fl
      exact hII_fl.1.trans (h_360_fl_22 hkc).1.symm
    · rw [show 2 * (u_c + 1) - 1 = 2 * u_c + 1 by omega,
          show 2 * (u_c + 1) + 1 = 2 * u_c + 3 by ring, ← (h_364_fl.1 hkc).2, hd2] at hII_fl_3
      exact hII_fl_3.1
    · rw [show 2 * (u_c + 1) - 1 = 2 * u_c + 1 by omega,
          show 2 * (u_c + 1) + 1 = 2 * u_c + 3 by ring, ← (h_364_fl.1 hkc).2, h2d1] at hII_fl_3
      exact hII_fl_3.2
  have h_part2_22' : Nat.Coprime G₂₂' 3 →
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (b + 1) = Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (b + 2) = Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (2 * b + 1) =
         Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (2 * b + 3) =
         Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (d + 1) = Nat.gcd W_W (Nat.gcd (d + 1) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (d + 2) = Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (2 * d + 1) =
         Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (2 * d + 3) =
         Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')) := by
    intro hg3
    refine ⟨fun hta => ?_, fun hkc huc => ?_⟩
    · have hII_pr := h_373_II (tbar_a + 1) t_a (b + 1) G₂₂' (by omega) hta h_tbar1_add
      have hII_pr_3 := (hII_pr.2 hc_b_22').2 hg3
      have h_comm : Nat.gcd
          ((tbar_a + 1) * (2 * (tbar_a + 1) - 1) * (2 * (tbar_a + 1) + 1))
          (t_a * (2 * t_a - 1) * (2 * t_a + 1)) =
          Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
            ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) := by
        rw [Nat.gcd_comm, show 2 * (tbar_a + 1) - 1 = 2 * tbar_a + 1 by omega,
            show 2 * (tbar_a + 1) + 1 = 2 * tbar_a + 3 by ring]
      refine ⟨?_, ?_, ?_, h_373_2.1.2 hta⟩
      · rw [h_comm, ← h_364_pr.2.2 hta] at hII_pr
        exact hII_pr.1.trans (h_360_pr_22' hta).2.1.1.symm
      · rw [h_comm, ← h_364_pr.2.2 hta, hb2] at hII_pr_3
        exact hII_pr_3.1
      · rw [h_comm, ← h_364_pr.2.2 hta, h2b1] at hII_pr_3
        exact hII_pr_3.2
    · have hII_fl := h_373_II (r_c + 1) u_c (d + 1) G₂₂' (by omega) huc h_rc1_add
      have hII_fl_3 := (hII_fl.2 hc_d_22').2 hg3
      have h_comm : Nat.gcd
          ((r_c + 1) * (2 * (r_c + 1) - 1) * (2 * (r_c + 1) + 1))
          (u_c * (2 * u_c - 1) * (2 * u_c + 1)) =
          Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1))
            ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) := by
        rw [Nat.gcd_comm, show 2 * (r_c + 1) - 1 = 2 * r_c + 1 by omega,
            show 2 * (r_c + 1) + 1 = 2 * r_c + 3 by ring]
      refine ⟨?_, ?_, ?_, (h_373_2.2 hkc).2 huc⟩
      · rw [h_comm, ← h_364_fl.2 hkc huc] at hII_fl
        exact hII_fl.1.trans ((h_360_fl_22' huc).2 hkc).1.1.symm
      · rw [h_comm, ← h_364_fl.2 hkc huc, hd2] at hII_fl_3
        exact hII_fl_3.1
      · rw [h_comm, ← h_364_fl.2 hkc huc, h2d1] at hII_fl_3
        exact hII_fl_3.2
  -- 3. Six-coprime (G₀₀ * G₂₂ * G₂₂') complete five-shift extraction for joint windows
  have h_part3 : Nat.Coprime G₀₀ 6 → Nat.Coprime G₂₂ 3 → Nat.Coprime G₂₂' 3 →
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂')) b = Nat.gcd b G₀₀ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂')) (b + 1) =
         Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂')) (b + 2) =
         Nat.gcd (tbar_a + 1) (Nat.gcd (b + 2) G₀₀) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) *
         Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂')) (2 * b + 1) =
         Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 1) G₀₀) *
         Nat.gcd (tbar_a * (2 * tbar_a - 1)) (Nat.gcd (2 * b + 1) G₂₂) *
         Nat.gcd (t_a * (2 * t_a - 1)) (Nat.gcd (2 * b + 1) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂')) (2 * b + 3) =
         Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₀₀) *
         Nat.gcd (tbar_a * (2 * tbar_a + 1)) (Nat.gcd (2 * b + 3) G₂₂) *
         Nat.gcd (t_a * (2 * t_a + 1)) (Nat.gcd (2 * b + 3) G₂₂')) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂')) d = Nat.gcd d G₀₀ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂')) (d + 1) =
         Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂')) (d + 2) =
         Nat.gcd (r_c + 1) (Nat.gcd (d + 2) G₀₀) *
         Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) *
         Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂')) (2 * d + 1) =
         Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 1) G₀₀) *
         Nat.gcd (r_c * (2 * r_c - 1)) (Nat.gcd (2 * d + 1) G₂₂) *
         Nat.gcd (u_c * (2 * u_c - 1)) (Nat.gcd (2 * d + 1) G₂₂') ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂')) (2 * d + 3) =
         Nat.gcd ((r_c + 1) * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₀₀) *
         Nat.gcd (r_c * (2 * r_c + 1)) (Nat.gcd (2 * d + 3) G₂₂) *
         Nat.gcd (u_c * (2 * u_c + 1)) (Nat.gcd (2 * d + 3) G₂₂')) := by
    intro hg00 hg22 hg22'
    have h00 := h_373_3 hg00
    have h22 := h_part2_22 hg22
    have h22' := h_part2_22' hg22'
    have h_361 := three_layer_form_one_shifted_reflection_and_full_ensemble_window_invariance_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have h_b1_inv := h_361.1.2.1.2.2
    have h_d1_inv := h_361.1.2.2.2.2
    clear h_361
    have hb_22_1 : Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) b = 1 :=
      ((hc_b_22.symm.coprime_dvd_left (Nat.gcd_dvd_right _ G₂₂))).gcd_eq_one
    have hb_22'_1 : Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') b = 1 :=
      ((hc_b_22'.symm.coprime_dvd_left (Nat.gcd_dvd_right _ G₂₂'))).gcd_eq_one
    have hd_22_1 : Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) d = 1 :=
      ((hc_d_22.symm.coprime_dvd_left (Nat.gcd_dvd_right _ G₂₂))).gcd_eq_one
    have hd_22'_1 : Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') d = 1 :=
      ((hc_d_22'.symm.coprime_dvd_left (Nat.gcd_dvd_right _ G₂₂'))).gcd_eq_one
    refine ⟨fun hta => ?_, fun hkc huc => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [h_proj_mul3 (Nat.gcd W_U W_Ubar) b, h00.1.1, hb_22_1, hb_22'_1, mul_one, mul_one]
      · rw [Nat.gcd_assoc (Nat.gcd W_U W_Ubar) (G₀₀ * G₂₂ * G₂₂') (b + 1),
            Nat.gcd_comm (G₀₀ * G₂₂ * G₂₂') (b + 1),
            (h_b1_inv.2 hta).2]
      · rw [h_proj_mul3 (Nat.gcd W_U W_Ubar) (b + 2), h00.1.2.2.1, h22.1.2.1, (h22'.1 hta).2.1]
      · rw [h_proj_mul3 (Nat.gcd W_U W_Ubar) (2 * b + 1), h00.1.2.2.2.1, h22.1.2.2.1, (h22'.1 hta).2.2.1]
      · rw [h_proj_mul3 (Nat.gcd W_U W_Ubar) (2 * b + 3), h00.1.2.2.2.2, h22.1.2.2.2, (h22'.1 hta).2.2.2]
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [h_proj_mul3 (Nat.gcd W_W W_Wbar) d, (h00.2 hkc).1, hd_22_1, hd_22'_1, mul_one, mul_one]
      · rw [Nat.gcd_assoc (Nat.gcd W_W W_Wbar) (G₀₀ * G₂₂ * G₂₂') (d + 1),
            Nat.gcd_comm (G₀₀ * G₂₂ * G₂₂') (d + 1),
            (h_d1_inv hkc huc).2]
      · rw [h_proj_mul3 (Nat.gcd W_W W_Wbar) (d + 2), (h00.2 hkc).2.2.1, (h22.2 hkc).2.1, (h22'.2 hkc huc).2.1]
      · rw [h_proj_mul3 (Nat.gcd W_W W_Wbar) (2 * d + 1), (h00.2 hkc).2.2.2.1, (h22.2 hkc).2.2.1, (h22'.2 hkc huc).2.2.1]
      · rw [h_proj_mul3 (Nat.gcd W_W W_Wbar) (2 * d + 3), (h00.2 hkc).2.2.2.2, (h22.2 hkc).2.2.2, (h22'.2 hkc huc).2.2.2]
  exact ⟨h_part1, ⟨h_part2_22, h_part2_22'⟩, h_part3⟩

/-- **Pure Cross-Remainder Individual Shift Extraction on $(G_{00}, G_{22}, G_{22}')$ (Theorem 375)**:
Let $\alpha \ge 1$ be trapped between consecutive convergents $P_2 / Q_2$ and $P_3 / Q_3$, and let
$p < Q_3$ with $Q_2 \nmid p$, $q = \lfloor \alpha p \rfloor$, $p = a b$ ($b > 0$), $q = c d$ ($d > 0$).
1. **Six-Coprime Origin $G_{00}$ Pure Cross-Remainder 5-Shift Extraction**:
   When $\operatorname{Coprime}(G_{00}, 6)$, each of the 5 individual shift projections of
   $\gcd(\gcd(W_U, W_{\bar{U}}), G_{00})$ along $(b, b + 1, b + 2, 2b + 1, 2b + 3)$ and (for $1 \le k_c$)
   $\gcd(\gcd(W_W, W_{\bar{W}}), G_{00})$ along $(d, d + 1, d + 2, 2d + 1, 2d + 3)$ equals the product
   of its corresponding pure cross-remainder linear atomic factors on $G_{00}$, completely eliminating $b$ and $d$.
2. **Three-Coprime Diagonal $(G_{22}, G_{22}')$ Pure Cross-Remainder 4-Shift Extraction**:
   When $\operatorname{Coprime}(G_{22}, 3)$ (resp. $\operatorname{Coprime}(G_{22}', 3)$), each of the 4 individual
   shift projections along $(b + 1, b + 2, 2b + 1, 2b + 3)$ and $(d + 1, d + 2, 2d + 1, 2d + 3)$ equals
   the product of its corresponding pure cross-remainder linear atomic factors on $G_{22}$ (resp. $G_{22}'$). -/
theorem three_layer_pure_cross_remainder_individual_shift_extraction_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬(Q₂ ∣ p))
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    let G₀₀ := Nat.gcd p q
    let G₂₂ := Nat.gcd (2 * p - 1) (2 * q + 1)
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let Q_U := (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)
    let S_U := (p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)
    let Q_Ubar := (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)
    let S_Ubar := (p - tbar_a + (tbar_a - p)) *
                  (p - (tbar_a + 1) + ((tbar_a + 1) - p)) *
                  (2 * p - (2 * tbar_a + 1) + ((2 * tbar_a + 1) - 2 * p))
    let Q_W := (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)
    let S_W := (q - u_c + (u_c - q)) *
               (q - (u_c + 1) + ((u_c + 1) - q)) *
               (2 * q - (2 * u_c + 1) + ((2 * u_c + 1) - 2 * q))
    let Q_Wbar := (d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)
    let S_Wbar := (q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)
    let W_U := Nat.gcd Q_U S_U
    let W_Ubar := Nat.gcd Q_Ubar S_Ubar
    let W_W := Nat.gcd Q_W S_W
    let W_Wbar := Nat.gcd Q_Wbar S_Wbar
    q = c * d →
    -- 1. Six-coprime origin G₀₀ pure cross-remainder 5-shift extraction
    (Nat.Coprime G₀₀ 6 →
      (Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) b = Nat.gcd (Nat.gcd t_a tbar_a) G₀₀ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (b + 1) =
         Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G₀₀ *
         Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G₀₀ *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) G₀₀ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (b + 2) =
         Nat.gcd (Nat.gcd (t_a + 1) (tbar_a + 1)) G₀₀ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (2 * b + 1) =
         Nat.gcd (Nat.gcd (2 * t_a + 1) tbar_a) G₀₀ *
         Nat.gcd (Nat.gcd t_a (2 * tbar_a + 1)) G₀₀ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀) (2 * b + 3) =
         Nat.gcd (Nat.gcd (2 * t_a + 1) (tbar_a + 1)) G₀₀ *
         Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a + 1)) G₀₀) ∧
      (1 ≤ k_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) d = Nat.gcd (Nat.gcd u_c r_c) G₀₀ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) (d + 1) =
         Nat.gcd (Nat.gcd (u_c + 1) r_c) G₀₀ *
         Nat.gcd (Nat.gcd u_c (r_c + 1)) G₀₀ *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) G₀₀ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) (d + 2) =
         Nat.gcd (Nat.gcd (u_c + 1) (r_c + 1)) G₀₀ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) (2 * d + 1) =
         Nat.gcd (Nat.gcd (2 * u_c + 1) r_c) G₀₀ *
         Nat.gcd (Nat.gcd u_c (2 * r_c + 1)) G₀₀ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀) (2 * d + 3) =
         Nat.gcd (Nat.gcd (2 * u_c + 1) (r_c + 1)) G₀₀ *
         Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c + 1)) G₀₀)) ∧
    -- 2. Three-coprime (G₂₂, G₂₂') pure cross-remainder 4-shift extraction
    ((Nat.Coprime G₂₂ 3 →
      (Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (b + 1) =
         Nat.gcd (Nat.gcd (t_a + 1) tbar_a) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) G₂₂ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (b + 2) =
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * tbar_a + 1)) G₂₂ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (2 * b + 1) =
         Nat.gcd (Nat.gcd (2 * t_a + 1) tbar_a) G₂₂ *
         Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a - 1)) G₂₂ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂) (2 * b + 3) =
         Nat.gcd (Nat.gcd (2 * t_a + 3) tbar_a) G₂₂ *
         Nat.gcd (Nat.gcd (t_a + 1) (2 * tbar_a + 1)) G₂₂) ∧
      (1 ≤ k_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (d + 1) =
         Nat.gcd (Nat.gcd (u_c + 1) r_c) G₂₂ *
         Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) G₂₂ *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) G₂₂ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (d + 2) =
         Nat.gcd (Nat.gcd (2 * u_c + 3) (2 * r_c + 1)) G₂₂ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (2 * d + 1) =
         Nat.gcd (Nat.gcd (2 * u_c + 1) r_c) G₂₂ *
         Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c - 1)) G₂₂ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂) (2 * d + 3) =
         Nat.gcd (Nat.gcd (2 * u_c + 3) r_c) G₂₂ *
         Nat.gcd (Nat.gcd (u_c + 1) (2 * r_c + 1)) G₂₂)) ∧
     (Nat.Coprime G₂₂' 3 →
      (1 ≤ t_a →
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (b + 1) =
         Nat.gcd (Nat.gcd t_a (tbar_a + 1)) G₂₂' *
         Nat.gcd (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3)) G₂₂' *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) G₂₂' ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (b + 2) =
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 3)) G₂₂' ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (2 * b + 1) =
         Nat.gcd (Nat.gcd t_a (2 * tbar_a + 1)) G₂₂' *
         Nat.gcd (Nat.gcd (2 * t_a - 1) (tbar_a + 1)) G₂₂' ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂') (2 * b + 3) =
         Nat.gcd (Nat.gcd t_a (2 * tbar_a + 3)) G₂₂' *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (tbar_a + 1)) G₂₂') ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (d + 1) =
         Nat.gcd (Nat.gcd u_c (r_c + 1)) G₂₂' *
         Nat.gcd (Nat.gcd (2 * u_c - 1) (2 * r_c + 3)) G₂₂' *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) G₂₂' ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (d + 2) =
         Nat.gcd (Nat.gcd (2 * u_c + 1) (2 * r_c + 3)) G₂₂' ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (2 * d + 1) =
         Nat.gcd (Nat.gcd u_c (2 * r_c + 1)) G₂₂' *
         Nat.gcd (Nat.gcd (2 * u_c - 1) (r_c + 1)) G₂₂' ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂') (2 * d + 3) =
         Nat.gcd (Nat.gcd u_c (2 * r_c + 3)) G₂₂' *
         Nat.gcd (Nat.gcd (2 * u_c + 1) (r_c + 1)) G₂₂'))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₂₂ G₂₂'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hrc_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_360 := three_layer_form_two_reflection_and_shifted_divisor_window_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_360_pr_G22 := h_360.1.2.1.1.2
  have h_360_pr_G22' := h_360.1.2.1.2
  have h_360_fl_G22 := h_360.1.2.2.1.2
  have h_360_fl_G22' := h_360.1.2.2.2
  clear h_360
  have h_361 := three_layer_form_one_shifted_reflection_and_full_ensemble_window_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_361_pr_00 := h_361.1.2.1.2.1.1
  have h_361_fl_00 := h_361.1.2.2.2.1
  clear h_361
  have h_363 := three_layer_consecutive_odd_triple_reflection_and_cross_remainder_atomic_factorization_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_363_pr := h_363.1.2.1
  have h_363_fl := h_363.1.2.2
  clear h_363
  have h_368 := three_layer_outer_shift_cross_remainder_equivalences_and_pure_grid_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_part1_pr := h_368.1.1
  have h_part1_fl := h_368.1.2
  clear h_368
  have h_373 := three_layer_individual_shift_extraction_and_window_projection_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_373_3 := h_373.2.2
  clear h_373
  have h_374 := three_layer_full_ensemble_individual_shift_extraction_and_cross_remainder_projections_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_374_22 := h_374.2.1.1
  have h_374_22' := h_374.2.1.2
  clear h_374
  have h_gcd_mul_left : ∀ A B C : ℕ, Nat.Coprime A B →
      Nat.gcd (A * B) C = Nat.gcd A C * Nat.gcd B C := by
    intro A B C hcop
    rw [Nat.gcd_comm (A * B) C, hcop.gcd_mul C, Nat.gcd_comm C A, Nat.gcd_comm C B]
  have h_cop_k_2k1 : ∀ k : ℕ, Nat.Coprime k (2 * k + 1) := by
    intro k
    rw [show 2 * k + 1 = 1 + 2 * k by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right k
  have h_cop_k1_2k1 : ∀ k : ℕ, Nat.Coprime (k + 1) (2 * k + 1) := by
    intro k
    have hc : Nat.Coprime (2 * k + 1) (k + 1) := by
      rw [show 2 * k + 1 = k + (k + 1) by ring, Nat.coprime_add_self_left]
      exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right k)
    exact hc.symm
  have h_cop_k_2k_sub1 : ∀ k : ℕ, 1 ≤ k → Nat.Coprime k (2 * k - 1) := by
    intro k hk
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, show k = (k - 1) + 1 by omega]
    exact h_cop_k1_2k1 (k - 1)
  have h_split_y_2y1 : ∀ y G : ℕ,
      Nat.gcd (y * (2 * y + 1)) G = Nat.gcd y G * Nat.gcd (2 * y + 1) G :=
    fun y G => h_gcd_mul_left y (2 * y + 1) G (h_cop_k_2k1 y)
  have h_split_y1_2y1 : ∀ y G : ℕ,
      Nat.gcd ((y + 1) * (2 * y + 1)) G = Nat.gcd (y + 1) G * Nat.gcd (2 * y + 1) G :=
    fun y G => h_gcd_mul_left (y + 1) (2 * y + 1) G (h_cop_k1_2k1 y)
  have h_split_y_2y_sub1 : ∀ y G : ℕ, 1 ≤ y →
      Nat.gcd (y * (2 * y - 1)) G = Nat.gcd y G * Nat.gcd (2 * y - 1) G :=
    fun y G hy => h_gcd_mul_left y (2 * y - 1) G (h_cop_k_2k_sub1 y hy)
  have h_odd_2k1 : ∀ k : ℕ, Nat.Coprime (2 * k + 1) 2 := by
    intro k
    have h1 : Nat.Coprime 1 2 := Nat.coprime_one_left 2
    rwa [show 2 * k + 1 = 1 + k * 2 by ring, Nat.coprime_add_mul_right_left]
  have h_odd_2k_sub1 : ∀ k : ℕ, 1 ≤ k → Nat.Coprime (2 * k - 1) 2 := by
    intro k hk
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega]
    exact h_odd_2k1 (k - 1)
  have h_formI : ∀ k G : ℕ,
      Nat.gcd (k * (k + 1) * (2 * k + 1)) G =
        Nat.gcd k G * Nat.gcd (k + 1) G * Nat.gcd (2 * k + 1) G := by
    intro k G
    have hc12 : Nat.Coprime k (k + 1) :=
      (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right k)
    have hc13 := h_cop_k_2k1 k
    have hc23 := h_cop_k1_2k1 k
    rw [h_gcd_mul_left (k * (k + 1)) (2 * k + 1) G (hc13.mul_left hc23),
        h_gcd_mul_left k (k + 1) G hc12]
  have h_formII : ∀ X G : ℕ, 1 ≤ X →
      Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) G =
        Nat.gcd X G * Nat.gcd (2 * X - 1) G * Nat.gcd (2 * X + 1) G := by
    intro X G hX
    have hc12 := h_cop_k_2k_sub1 X hX
    have hc13 := h_cop_k_2k1 X
    have hc23 : Nat.Coprime (2 * X - 1) (2 * X + 1) := by
      rw [show 2 * X + 1 = (2 * X - 1) + 2 by omega, Nat.coprime_self_add_right]
      exact h_odd_2k_sub1 X hX
    rw [h_gcd_mul_left (X * (2 * X - 1)) (2 * X + 1) G (hc13.mul_left hc23),
        h_gcd_mul_left X (2 * X - 1) G hc12]
  have h_push : ∀ A M B G : ℕ, Nat.gcd A M = B →
      Nat.gcd A (Nat.gcd M G) = Nat.gcd B G := by
    intro A M B G heq
    rw [← Nat.gcd_assoc A M G, heq]
  refine ⟨fun hg00 => ?_, ⟨fun hg22 => ?_, fun hg22' => ?_⟩⟩
  · have h00 := h_373_3 hg00
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun hkc => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [h00.1.1, h_part1_pr.1.2.2]
    · rw [h00.1.2.1, h_361_pr_00, h_formI tbar_a (Nat.gcd (b + 1) G₀₀),
          (h_363_pr G₀₀).1.2, (h_363_pr G₀₀).2.1.2, (h_363_pr G₀₀).2.2.1.2]
    · rw [h00.1.2.2.1, h_push (tbar_a + 1) (b + 2) _ G₀₀ h_part1_pr.2.1.2.1]
    · rw [h00.1.2.2.2.1, h_split_y_2y1 tbar_a (Nat.gcd (2 * b + 1) G₀₀),
          h_push tbar_a (2 * b + 1) _ G₀₀ h_part1_pr.2.2.1.2.1,
          h_push (2 * tbar_a + 1) (2 * b + 1) _ G₀₀ h_part1_pr.2.2.1.2.2.2.1]
    · rw [h00.1.2.2.2.2, h_split_y1_2y1 tbar_a (Nat.gcd (2 * b + 3) G₀₀),
          h_push (tbar_a + 1) (2 * b + 3) _ G₀₀ h_part1_pr.2.2.2.2.1,
          h_push (2 * tbar_a + 1) (2 * b + 3) _ G₀₀ h_part1_pr.2.2.2.2.2.2.1]
    · rw [(h00.2 hkc).1, h_part1_fl.1.2.2]
    · rw [(h00.2 hkc).2.1, (h_361_fl_00 hkc).1.1, h_formI r_c (Nat.gcd (d + 1) G₀₀),
          (h_363_fl G₀₀).1.2, (h_363_fl G₀₀).2.1.2, (h_363_fl G₀₀).2.2.1.2]
    · rw [(h00.2 hkc).2.2.1, h_push (r_c + 1) (d + 2) _ G₀₀ h_part1_fl.2.1.2.1]
    · rw [(h00.2 hkc).2.2.2.1, h_split_y_2y1 r_c (Nat.gcd (2 * d + 1) G₀₀),
          h_push r_c (2 * d + 1) _ G₀₀ h_part1_fl.2.2.1.2.1,
          h_push (2 * r_c + 1) (2 * d + 1) _ G₀₀ h_part1_fl.2.2.1.2.2.2.1]
    · rw [(h00.2 hkc).2.2.2.2, h_split_y1_2y1 r_c (Nat.gcd (2 * d + 3) G₀₀),
          h_push (r_c + 1) (2 * d + 3) _ G₀₀ h_part1_fl.2.2.2.2.1,
          h_push (2 * r_c + 1) (2 * d + 3) _ G₀₀ h_part1_fl.2.2.2.2.2.2.1]
  · have h22 := h_374_22 hg22
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun hkc => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [h22.1.1, h_360_pr_G22.1, h_formII tbar_a (Nat.gcd (b + 1) G₂₂) htbar_pos,
          (h_363_pr G₂₂).1.2, (h_363_pr G₂₂).2.2.2.1.2, (h_363_pr G₂₂).2.2.1.2]
    · rw [h22.1.2.1, h_push (2 * tbar_a + 1) (b + 2) _ G₂₂ h_part1_pr.2.1.2.2.2.1]
    · rw [h22.1.2.2.1, h_split_y_2y_sub1 tbar_a (Nat.gcd (2 * b + 1) G₂₂) htbar_pos,
          h_push tbar_a (2 * b + 1) _ G₂₂ h_part1_pr.2.2.1.2.1,
          h_push (2 * tbar_a - 1) (2 * b + 1) _ G₂₂ h_part1_pr.2.2.1.2.2.2.2.2.1]
    · rw [h22.1.2.2.2, h_split_y_2y1 tbar_a (Nat.gcd (2 * b + 3) G₂₂),
          h_push tbar_a (2 * b + 3) _ G₂₂ h_part1_pr.2.2.2.2.2.2.2.2.1,
          h_push (2 * tbar_a + 1) (2 * b + 3) _ G₂₂ h_part1_pr.2.2.2.2.2.2.1]
    · rw [(h22.2 hkc).1, (h_360_fl_G22 hkc).1, h_formII r_c (Nat.gcd (d + 1) G₂₂) hrc_pos,
          (h_363_fl G₂₂).1.2, (h_363_fl G₂₂).2.2.2.1.2, (h_363_fl G₂₂).2.2.1.2]
    · rw [(h22.2 hkc).2.1, h_push (2 * r_c + 1) (d + 2) _ G₂₂ h_part1_fl.2.1.2.2.2.1]
    · rw [(h22.2 hkc).2.2.1, h_split_y_2y_sub1 r_c (Nat.gcd (2 * d + 1) G₂₂) hrc_pos,
          h_push r_c (2 * d + 1) _ G₂₂ h_part1_fl.2.2.1.2.1,
          h_push (2 * r_c - 1) (2 * d + 1) _ G₂₂ h_part1_fl.2.2.1.2.2.2.2.2.1]
    · rw [(h22.2 hkc).2.2.2, h_split_y_2y1 r_c (Nat.gcd (2 * d + 3) G₂₂),
          h_push r_c (2 * d + 3) _ G₂₂ h_part1_fl.2.2.2.2.2.2.2.2.1,
          h_push (2 * r_c + 1) (2 * d + 3) _ G₂₂ h_part1_fl.2.2.2.2.2.2.1]
  · have h22' := h_374_22' hg22'
    refine ⟨fun hta => ⟨?_, ?_, ?_, ?_⟩, fun hkc huc => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [(h22'.1 hta).1, (h_360_pr_G22' hta).2.1.1, h_formII t_a (Nat.gcd (b + 1) G₂₂') hta,
          (h_363_pr G₂₂').2.1.1, ((h_363_pr G₂₂').2.2.2.2 hta).1, (h_363_pr G₂₂').2.2.1.1]
    · rw [(h22'.1 hta).2.1, h_push (2 * t_a + 1) (b + 2) _ G₂₂' (h_part1_pr.2.1.2.2.2.2 hta).2]
    · have h_ta_2b1 : Nat.gcd t_a (2 * b + 1) = Nat.gcd t_a (2 * tbar_a + 1) :=
        h_part1_pr.2.2.1.2.2.1.symm.trans h_part1_pr.2.2.1.2.2.2.1
      rw [(h22'.1 hta).2.2.1, h_split_y_2y_sub1 t_a (Nat.gcd (2 * b + 1) G₂₂') hta,
          h_push t_a (2 * b + 1) _ G₂₂' h_ta_2b1,
          h_push (2 * t_a - 1) (2 * b + 1) _ G₂₂' (h_part1_pr.2.2.1.2.2.2.2.2.2 hta).2]
    · have h_2ta1_2b3 : Nat.gcd (2 * t_a + 1) (2 * b + 3) = Nat.gcd (2 * t_a + 1) (tbar_a + 1) :=
        h_part1_pr.2.2.2.1.symm.trans h_part1_pr.2.2.2.2.1
      rw [(h22'.1 hta).2.2.2, h_split_y_2y1 t_a (Nat.gcd (2 * b + 3) G₂₂'),
          h_push t_a (2 * b + 3) _ G₂₂' (h_part1_pr.2.2.2.2.2.2.2.2.2 hta).2,
          h_push (2 * t_a + 1) (2 * b + 3) _ G₂₂' h_2ta1_2b3]
    · rw [(h22'.2 hkc huc).1, ((h_360_fl_G22' huc).2 hkc).1.1, h_formII u_c (Nat.gcd (d + 1) G₂₂') huc,
          (h_363_fl G₂₂').2.1.1, ((h_363_fl G₂₂').2.2.2.2 huc).1, (h_363_fl G₂₂').2.2.1.1]
    · rw [(h22'.2 hkc huc).2.1, h_push (2 * u_c + 1) (d + 2) _ G₂₂' (h_part1_fl.2.1.2.2.2.2 huc).2]
    · have h_uc_2d1 : Nat.gcd u_c (2 * d + 1) = Nat.gcd u_c (2 * r_c + 1) :=
        h_part1_fl.2.2.1.2.2.1.symm.trans h_part1_fl.2.2.1.2.2.2.1
      rw [(h22'.2 hkc huc).2.2.1, h_split_y_2y_sub1 u_c (Nat.gcd (2 * d + 1) G₂₂') huc,
          h_push u_c (2 * d + 1) _ G₂₂' h_uc_2d1,
          h_push (2 * u_c - 1) (2 * d + 1) _ G₂₂' (h_part1_fl.2.2.1.2.2.2.2.2.2 huc).2]
    · have h_2uc1_2d3 : Nat.gcd (2 * u_c + 1) (2 * d + 3) = Nat.gcd (2 * u_c + 1) (r_c + 1) :=
        h_part1_fl.2.2.2.1.symm.trans h_part1_fl.2.2.2.2.1
      rw [(h22'.2 hkc huc).2.2.2, h_split_y_2y1 u_c (Nat.gcd (2 * d + 3) G₂₂'),
          h_push u_c (2 * d + 3) _ G₂₂' (h_part1_fl.2.2.2.2.2.2.2.2.2 huc).2,
          h_push (2 * u_c + 1) (2 * d + 3) _ G₂₂' h_2uc1_2d3]

end Erdos972
