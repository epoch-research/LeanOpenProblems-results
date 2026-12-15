import Submission.ThreeLayerSynthesis

/-!
# Quotient-Remainder GCD Collapse and Cross-Branch Synthesis for Erdős Problem 972
-/

set_option linter.style.longLine false

namespace Erdos972

/-- **Three-Layer Layer-0 and Layer-1 Shared-Summand Explicit Doubled-Quotient GCDs (Theorem 310)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`:
1. **All 8 Universal Doubled-Quotient Even-Multiple GCD Collapse Laws**:
   - `gcd(t_a, 2 * (b * q_a)) = gcd(t_a, 2 * q)` and `gcd(t_a + 1, 2 * (b * q_a - 1)) = gcd(t_a + 1, 2 * q)`,
   - `gcd(tbar_a, 2 * (b * (q_a + 1))) = gcd(tbar_a, 2 * q)` and `gcd(tbar_a + 1, 2 * (b * (q_a + 1) + 1)) = gcd(tbar_a + 1, 2 * q)`,
   - `gcd(u_c, 2 * (d * p_c)) = gcd(u_c, 2 * p)` and `gcd(u_c + 1, 2 * (d * p_c + 1)) = gcd(u_c + 1, 2 * p)`,
   - `gcd(r_c, 2 * (d * k_c)) = gcd(r_c, 2 * p)` and under `1 ≤ k_c`, `gcd(r_c + 1, 2 * (d * k_c - 1)) = gcd(r_c + 1, 2 * p)`.
2. **All 8 Shared-`U` Joint GCDs in Layers `(0, 0), (1, 1), (0, 1), (1, 0)`**:
   - Unconditionally for `U₁⁰` and `U₁°`: collapse to `gcd(gcd(T, R), gcd(2 * q, 2 * p + K))`,
   - Under `K ≤ 2 * p` for `U₂⁰` and `U₂°`: collapse to `gcd(gcd(T, R), gcd(2 * q, 2 * p - K))`.
3. **All 8 Shared-`W` Joint GCDs in Layers `(0, 0), (1, 1), (0, 1), (1, 0)`**:
   - Unconditionally for `K = b` and under `b + 2 ≤ 2 * q` for `K = b + 2` on `W₁⁰` and `W₁°`: collapse to `gcd(gcd(T, R), gcd(2 * p, 2 * q - K))`,
   - Unconditionally on `W₂⁰` and under `1 ≤ k_c` on `W₂°`: collapse to `gcd(gcd(T, R), gcd(2 * p, 2 * q + K))`. -/
theorem three_layer_layer_zero_and_one_shared_summand_explicit_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let w_a := (P₂ * a) % Q₂
    let s_a := (P₃ * a) % Q₃
    let wbar_a := Q₂ - w_a
    let sbar_a := Q₃ - s_a
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let v_c := (Q₂ * c) % P₂
    let z_c := (Q₃ * c) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    q = c * d →
    -- 1. All 8 universal doubled-quotient even-multiple GCD collapse laws
    (((Nat.gcd t_a (2 * (b * q_a)) = Nat.gcd t_a (2 * q) ∧
       Nat.gcd (t_a + 1) (2 * (b * q_a - 1)) = Nat.gcd (t_a + 1) (2 * q)) ∧
      (Nat.gcd tbar_a (2 * (b * (q_a + 1))) = Nat.gcd tbar_a (2 * q) ∧
       Nat.gcd (tbar_a + 1) (2 * (b * (q_a + 1) + 1)) = Nat.gcd (tbar_a + 1) (2 * q))) ∧
     ((Nat.gcd u_c (2 * (d * p_c)) = Nat.gcd u_c (2 * p) ∧
       Nat.gcd (u_c + 1) (2 * (d * p_c + 1)) = Nat.gcd (u_c + 1) (2 * p)) ∧
      (Nat.gcd r_c (2 * (d * k_c)) = Nat.gcd r_c (2 * p) ∧
       (1 ≤ k_c → Nat.gcd (r_c + 1) (2 * (d * k_c - 1)) = Nat.gcd (r_c + 1) (2 * p))))) ∧
    -- 2. All 8 shared-U joint GCDs in Layers (0, 0), (1, 1), (0, 1), (1, 0)
    (((Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d))
         (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d)) =
         Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd (2 * q) (2 * p + d)) ∧
       Nat.gcd (Nat.gcd ((w_a * b + Q₂) + (w_c * d + P₂)) ((s_a * b + Q₃) + (s_c * d + P₃)))
         (Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃))) =
         Nat.gcd (Nat.gcd (t_a + 1) (r_c + 1)) (Nat.gcd (2 * q) (2 * p + (d + 2)))) ∧
      (Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃)))
         (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃))) =
         Nat.gcd (Nat.gcd t_a (r_c + 1)) (Nat.gcd (2 * q) (2 * p + (d + 2))) ∧
       Nat.gcd (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d))
         (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d)) =
         Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd (2 * q) (2 * p + d)))) ∧
     ((d ≤ 2 * p →
         Nat.gcd (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d))
           (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d)) =
           Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd (2 * q) (2 * p - d)) ∧
         Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d))
           (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) =
           Nat.gcd (Nat.gcd (tbar_a + 1) u_c) (Nat.gcd (2 * q) (2 * p - d))) ∧
      (d + 2 ≤ 2 * p →
         Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃)))
           (Nat.gcd ((wbar_a * b + Q₂) + (v_c * d + P₂)) ((sbar_a * b + Q₃) + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (tbar_a + 1) (u_c + 1)) (Nat.gcd (2 * q) (2 * p - (d + 2))) ∧
         Nat.gcd (Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃)))
           (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd (2 * q) (2 * p - (d + 2)))))) ∧
    -- 3. All 8 shared-W joint GCDs in Layers (0, 0), (1, 1), (0, 1), (1, 0)
    (((Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d))
         (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d)) =
         Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd (2 * p) (2 * q - b)) ∧
       Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃)))
         (Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃))) =
         Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd (2 * p) (2 * q - b))) ∧
      (b + 2 ≤ 2 * q →
         Nat.gcd (Nat.gcd ((w_a * b + Q₂) + (w_c * d + P₂)) ((s_a * b + Q₃) + (s_c * d + P₃)))
           (Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃))) =
           Nat.gcd (Nat.gcd (tbar_a + 1) (u_c + 1)) (Nat.gcd (2 * p) (2 * q - (b + 2))) ∧
         Nat.gcd (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d))
           (Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d)) =
           Nat.gcd (Nat.gcd (tbar_a + 1) u_c) (Nat.gcd (2 * p) (2 * q - (b + 2))))) ∧
     ((Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d))
         (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d)) =
         Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd (2 * p) (2 * q + b)) ∧
       Nat.gcd (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d))
         (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) =
         Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd (2 * p) (2 * q + (b + 2)))) ∧
      (1 ≤ k_c →
         Nat.gcd (Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃)))
           (Nat.gcd ((wbar_a * b + Q₂) + (v_c * d + P₂)) ((sbar_a * b + Q₃) + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (t_a + 1) (r_c + 1)) (Nat.gcd (2 * p) (2 * q + (b + 2))) ∧
         Nat.gcd (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)))
           (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd t_a (r_c + 1)) (Nat.gcd (2 * p) (2 * q + b))))) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_du := floor_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hd_pos hq_fac
  have h_p_uc : p + u_c = d * p_c := Nat.add_sub_of_le h_du.2.1.1.1
  clear h_du
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_add : q + tbar_a = b * (q_a + 1) := h_diag.1.1.2.2.2
  have h_rc_add : d * k_c + r_c = p := h_diag.1.2.2.2.2
  clear h_diag
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have h_bqa_pos : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
  have h_bqa1 : (b * q_a - 1) + 1 = b * q_a := Nat.sub_add_cancel h_bqa_pos
  have h_b_le_q : b ≤ q := by
    calc b = b * 1 := (Nat.mul_one b).symm
      _ ≤ b * q_a := Nat.mul_le_mul_left b hqa_pos
      _ ≤ b * q_a + t_a := Nat.le_add_right _ _
      _ = q := h_bqa_ta
  have h_b_le_2q : b ≤ 2 * q := by
    calc b ≤ q := h_b_le_q
      _ ≤ q + q := Nat.le_add_right q q
      _ = 2 * q := by ring
  -- Extract anti-diagonal coordinate GCDs from Theorem 288 and Theorem 309
  have h_288 := three_layer_inter_layer_lattice_coord_gcds_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cg_01_1 : Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)) =
      Nat.gcd t_a (r_c + 1) := h_288.1.1.1.1.1
  have h_cg_01_2 : Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃)) =
      Nat.gcd tbar_a (u_c + 1) := h_288.1.1.1.1.2
  have h_cg_10_1 : Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d) =
      Nat.gcd (t_a + 1) r_c := h_288.1.1.1.2.1
  have h_cg_10_2 : Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d) =
      Nat.gcd (tbar_a + 1) u_c := h_288.1.1.1.2.2
  clear h_288
  have h_309 := three_layer_layer_two_and_mixed_zero_one_diagonal_cross_branch_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cg_00_1 := h_309.1.1.1.1
  have h_cg_00_2 := h_309.1.1.1.2
  have h_cg_11_1 := h_309.1.1.2.1.1
  have h_cg_11_2 := h_309.1.1.2.1.2
  clear h_309
  -- Extract bridges from Theorem 304 and shifted GCDs from Theorems 305 and 306
  have h_304 := three_layer_shared_summand_bridges_and_joint_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_br_U := h_304.1.1
  have h_br_W := h_304.1.2
  clear h_304
  have h_305 := three_layer_convergent_shifted_cofactor_gcds_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_305_U := h_305.2.1
  have h_305_W := h_305.2.2
  clear h_305
  have h_306 := three_layer_subtractive_convergent_shifted_cofactor_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_306_U2 := h_306.1.2
  have h_306_W1 := h_306.2.1.2
  have h_306_W2_1 := h_306.2.2.2
  clear h_306
  -- Universal helpers
  have h_gcd_add_2mul_collapse : ∀ A B C : ℕ, A + 2 * B = C → Nat.gcd B A = Nat.gcd B C := by
    intro A B C hABC
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left B A)
        (hABC ▸ dvd_add (Nat.gcd_dvd_right B A)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_left B A) 2))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left B C)
        ((Nat.dvd_add_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left B C) 2)).mp
          (hABC.symm ▸ Nat.gcd_dvd_right B C))
  have h_comb_T_M : ∀ T R M Q K : ℕ,
      Nat.gcd T M = Nat.gcd T Q →
      Nat.gcd (Nat.gcd T R) (Nat.gcd M K) =
        Nat.gcd (Nat.gcd T R) (Nat.gcd Q K) := by
    intro T R M Q K hTM
    rw [← Nat.gcd_assoc, Nat.gcd_comm (Nat.gcd T R) M,
        ← Nat.gcd_assoc M T R, Nat.gcd_comm M T, hTM,
        Nat.gcd_assoc T Q R, Nat.gcd_comm Q R, ← Nat.gcd_assoc T R Q, Nat.gcd_assoc]
  have h_comb_R_M : ∀ T R M P K : ℕ,
      Nat.gcd R M = Nat.gcd R P →
      Nat.gcd (Nat.gcd T R) (Nat.gcd M K) =
        Nat.gcd (Nat.gcd T R) (Nat.gcd P K) := by
    intro T R M P K hRM
    rw [Nat.gcd_comm T R, h_comb_T_M R T M P K hRM, Nat.gcd_comm R T]
  have h_gcd_sum_left : ∀ A_w A_s B_w B_s C_w C_s : ℕ,
      A_w + B_w = C_w → A_s + B_s = C_s →
      Nat.gcd (Nat.gcd A_w A_s) (Nat.gcd B_w B_s) =
        Nat.gcd (Nat.gcd A_w A_s) (Nat.gcd C_w C_s) := by
    intro A_w A_s B_w B_s C_w C_s h_w h_s
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd ?_ ?_)
      · rw [← h_w]
        exact dvd_add
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left A_w A_s))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left B_w B_s))
      · rw [← h_s]
        exact dvd_add
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right A_w A_s))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right B_w B_s))
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd ?_ ?_)
      · exact (Nat.dvd_add_right
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left A_w A_s))).mp
          (h_w.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left C_w C_s))
      · exact (Nat.dvd_add_right
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right A_w A_s))).mp
          (h_s.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right C_w C_s))
  have h_gcd_sum_right : ∀ A_w A_s B_w B_s C_w C_s : ℕ,
      A_w + B_w = C_w → A_s + B_s = C_s →
      Nat.gcd (Nat.gcd A_w A_s) (Nat.gcd B_w B_s) =
        Nat.gcd (Nat.gcd B_w B_s) (Nat.gcd C_w C_s) := by
    intro A_w A_s B_w B_s C_w C_s h_w h_s
    rw [Nat.gcd_comm (Nat.gcd A_w A_s) (Nat.gcd B_w B_s)]
    exact h_gcd_sum_left B_w B_s A_w A_s C_w C_s
      (by rw [Nat.add_comm]; exact h_w) (by rw [Nat.add_comm]; exact h_s)
  -- 1. All 8 universal doubled-quotient even-multiple GCD collapse laws
  have h_even_ta_0 : Nat.gcd t_a (2 * (b * q_a)) = Nat.gcd t_a (2 * q) :=
    h_gcd_add_2mul_collapse (2 * (b * q_a)) t_a (2 * q) (by
      calc 2 * (b * q_a) + 2 * t_a = 2 * (b * q_a + t_a) := by ring
        _ = 2 * q := by rw [h_bqa_ta])
  have h_even_ta_1 : Nat.gcd (t_a + 1) (2 * (b * q_a - 1)) = Nat.gcd (t_a + 1) (2 * q) :=
    h_gcd_add_2mul_collapse (2 * (b * q_a - 1)) (t_a + 1) (2 * q) (by
      calc 2 * (b * q_a - 1) + 2 * (t_a + 1)
          = 2 * ((b * q_a - 1) + 1) + 2 * t_a := by ring
        _ = 2 * (b * q_a) + 2 * t_a := by rw [h_bqa1]
        _ = 2 * (b * q_a + t_a) := by ring
        _ = 2 * q := by rw [h_bqa_ta])
  have h_even_tbar_0 : Nat.gcd tbar_a (2 * (b * (q_a + 1))) = Nat.gcd tbar_a (2 * q) :=
    (h_gcd_add_2mul_collapse (2 * q) tbar_a (2 * (b * (q_a + 1))) (by
      calc 2 * q + 2 * tbar_a = 2 * (q + tbar_a) := by ring
        _ = 2 * (b * (q_a + 1)) := by rw [h_tbar_add])).symm
  have h_even_tbar_1 : Nat.gcd (tbar_a + 1) (2 * (b * (q_a + 1) + 1)) =
      Nat.gcd (tbar_a + 1) (2 * q) :=
    (h_gcd_add_2mul_collapse (2 * q) (tbar_a + 1) (2 * (b * (q_a + 1) + 1)) (by
      calc 2 * q + 2 * (tbar_a + 1) = 2 * (q + tbar_a) + 2 := by ring
        _ = 2 * (b * (q_a + 1)) + 2 := by rw [h_tbar_add]
        _ = 2 * (b * (q_a + 1) + 1) := by ring)).symm
  have h_even_uc_0 : Nat.gcd u_c (2 * (d * p_c)) = Nat.gcd u_c (2 * p) :=
    (h_gcd_add_2mul_collapse (2 * p) u_c (2 * (d * p_c)) (by
      calc 2 * p + 2 * u_c = 2 * (p + u_c) := by ring
        _ = 2 * (d * p_c) := by rw [h_p_uc])).symm
  have h_even_uc_1 : Nat.gcd (u_c + 1) (2 * (d * p_c + 1)) = Nat.gcd (u_c + 1) (2 * p) :=
    (h_gcd_add_2mul_collapse (2 * p) (u_c + 1) (2 * (d * p_c + 1)) (by
      calc 2 * p + 2 * (u_c + 1) = 2 * (p + u_c) + 2 := by ring
        _ = 2 * (d * p_c) + 2 := by rw [h_p_uc]
        _ = 2 * (d * p_c + 1) := by ring)).symm
  have h_even_rc_0 : Nat.gcd r_c (2 * (d * k_c)) = Nat.gcd r_c (2 * p) :=
    h_gcd_add_2mul_collapse (2 * (d * k_c)) r_c (2 * p) (by
      calc 2 * (d * k_c) + 2 * r_c = 2 * (d * k_c + r_c) := by ring
        _ = 2 * p := by rw [h_rc_add])
  have h_even_rc_1 : 1 ≤ k_c → Nat.gcd (r_c + 1) (2 * (d * k_c - 1)) = Nat.gcd (r_c + 1) (2 * p) := by
    intro hkc1
    have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc1
    have h_dkc1 : (d * k_c - 1) + 1 = d * k_c := Nat.sub_add_cancel h_dkc_pos
    exact h_gcd_add_2mul_collapse (2 * (d * k_c - 1)) (r_c + 1) (2 * p) (by
      calc 2 * (d * k_c - 1) + 2 * (r_c + 1)
          = 2 * ((d * k_c - 1) + 1) + 2 * r_c := by ring
        _ = 2 * (d * k_c) + 2 * r_c := by rw [h_dkc1]
        _ = 2 * (d * k_c + r_c) := by ring
        _ = 2 * p := by rw [h_rc_add])
  -- 2. All 8 shared-U joint GCDs in Layers (0, 0), (1, 1), (0, 1), (1, 0)
  have h_part2 :
      ((Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d))
         (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d)) =
         Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd (2 * q) (2 * p + d)) ∧
       Nat.gcd (Nat.gcd ((w_a * b + Q₂) + (w_c * d + P₂)) ((s_a * b + Q₃) + (s_c * d + P₃)))
         (Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃))) =
         Nat.gcd (Nat.gcd (t_a + 1) (r_c + 1)) (Nat.gcd (2 * q) (2 * p + (d + 2)))) ∧
      (Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃)))
         (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃))) =
         Nat.gcd (Nat.gcd t_a (r_c + 1)) (Nat.gcd (2 * q) (2 * p + (d + 2))) ∧
       Nat.gcd (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d))
         (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d)) =
         Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd (2 * q) (2 * p + d)))) ∧
     ((d ≤ 2 * p →
         Nat.gcd (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d))
           (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d)) =
           Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd (2 * q) (2 * p - d)) ∧
         Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d))
           (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) =
           Nat.gcd (Nat.gcd (tbar_a + 1) u_c) (Nat.gcd (2 * q) (2 * p - d))) ∧
      (d + 2 ≤ 2 * p →
         Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃)))
           (Nat.gcd ((wbar_a * b + Q₂) + (v_c * d + P₂)) ((sbar_a * b + Q₃) + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (tbar_a + 1) (u_c + 1)) (Nat.gcd (2 * q) (2 * p - (d + 2))) ∧
         Nat.gcd (Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃)))
           (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd (2 * q) (2 * p - (d + 2))))) := by
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨fun hd0 => ⟨?_, ?_⟩, fun hd2 => ⟨?_, ?_⟩⟩⟩
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_U (w_a * b) (s_a * b)).1.1.1 (h_br_U (w_a * b) (s_a * b)).1.1.2,
          h_cg_00_1, (h_305_U d).1.2.1, show 2 * b * q_a = 2 * (b * q_a) by ring]
      exact h_comb_T_M t_a r_c (2 * (b * q_a)) (2 * q) (2 * p + d) h_even_ta_0
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_U (w_a * b + Q₂) (s_a * b + Q₃)).1.2.1.1 (h_br_U (w_a * b + Q₂) (s_a * b + Q₃)).1.2.1.2,
          h_cg_11_1, (h_305_U (d + 2)).1.2.2]
      exact h_comb_T_M (t_a + 1) (r_c + 1) (2 * (b * q_a - 1)) (2 * q) (2 * p + (d + 2)) h_even_ta_1
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_U (w_a * b) (s_a * b)).1.2.1.1 (h_br_U (w_a * b) (s_a * b)).1.2.1.2,
          h_cg_01_1, (h_305_U (d + 2)).1.2.1, show 2 * b * q_a = 2 * (b * q_a) by ring]
      exact h_comb_T_M t_a (r_c + 1) (2 * (b * q_a)) (2 * q) (2 * p + (d + 2)) h_even_ta_0
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_U (w_a * b + Q₂) (s_a * b + Q₃)).1.1.1 (h_br_U (w_a * b + Q₂) (s_a * b + Q₃)).1.1.2,
          h_cg_10_1, (h_305_U d).1.2.2]
      exact h_comb_T_M (t_a + 1) r_c (2 * (b * q_a - 1)) (2 * q) (2 * p + d) h_even_ta_1
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_U (wbar_a * b) (sbar_a * b)).1.1.1 (h_br_U (wbar_a * b) (sbar_a * b)).1.1.2,
          h_cg_00_2, (h_306_U2 d hd0).2.1, Nat.gcd_comm (2 * p - d) _,
          show 2 * b * (q_a + 1) = 2 * (b * (q_a + 1)) by ring]
      exact h_comb_T_M tbar_a u_c (2 * (b * (q_a + 1))) (2 * q) (2 * p - d) h_even_tbar_0
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_U (wbar_a * b + Q₂) (sbar_a * b + Q₃)).1.1.1
            (h_br_U (wbar_a * b + Q₂) (sbar_a * b + Q₃)).1.1.2,
          h_cg_10_2, (h_306_U2 d hd0).2.2, Nat.gcd_comm (2 * p - d) _]
      exact h_comb_T_M (tbar_a + 1) u_c (2 * (b * (q_a + 1) + 1)) (2 * q) (2 * p - d) h_even_tbar_1
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_U (wbar_a * b + Q₂) (sbar_a * b + Q₃)).1.2.1.1
            (h_br_U (wbar_a * b + Q₂) (sbar_a * b + Q₃)).1.2.1.2,
          h_cg_11_2, (h_306_U2 (d + 2) hd2).2.2, Nat.gcd_comm (2 * p - (d + 2)) _]
      exact h_comb_T_M (tbar_a + 1) (u_c + 1) (2 * (b * (q_a + 1) + 1)) (2 * q) (2 * p - (d + 2)) h_even_tbar_1
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_U (wbar_a * b) (sbar_a * b)).1.2.1.1
            (h_br_U (wbar_a * b) (sbar_a * b)).1.2.1.2,
          h_cg_01_2, (h_306_U2 (d + 2) hd2).2.1, Nat.gcd_comm (2 * p - (d + 2)) _,
          show 2 * b * (q_a + 1) = 2 * (b * (q_a + 1)) by ring]
      exact h_comb_T_M tbar_a (u_c + 1) (2 * (b * (q_a + 1))) (2 * q) (2 * p - (d + 2)) h_even_tbar_0
  -- 3. All 8 shared-W joint GCDs in Layers (0, 0), (1, 1), (0, 1), (1, 0)
  have h_part3 :
      ((Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d))
         (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d)) =
         Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd (2 * p) (2 * q - b)) ∧
       Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃)))
         (Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃))) =
         Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd (2 * p) (2 * q - b))) ∧
      (b + 2 ≤ 2 * q →
         Nat.gcd (Nat.gcd ((w_a * b + Q₂) + (w_c * d + P₂)) ((s_a * b + Q₃) + (s_c * d + P₃)))
           (Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃))) =
           Nat.gcd (Nat.gcd (tbar_a + 1) (u_c + 1)) (Nat.gcd (2 * p) (2 * q - (b + 2))) ∧
         Nat.gcd (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d))
           (Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d)) =
           Nat.gcd (Nat.gcd (tbar_a + 1) u_c) (Nat.gcd (2 * p) (2 * q - (b + 2))))) ∧
     ((Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d))
         (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d)) =
         Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd (2 * p) (2 * q + b)) ∧
       Nat.gcd (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d))
         (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) =
         Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd (2 * p) (2 * q + (b + 2)))) ∧
      (1 ≤ k_c →
         Nat.gcd (Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃)))
           (Nat.gcd ((wbar_a * b + Q₂) + (v_c * d + P₂)) ((sbar_a * b + Q₃) + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (t_a + 1) (r_c + 1)) (Nat.gcd (2 * p) (2 * q + (b + 2))) ∧
         Nat.gcd (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)))
           (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd t_a (r_c + 1)) (Nat.gcd (2 * p) (2 * q + b)))) := by
    refine ⟨⟨⟨?_, ?_⟩, fun hb2 => ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, fun hkc1 => ⟨?_, ?_⟩⟩⟩
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_W (w_c * d) (s_c * d)).1.1.1 (h_br_W (w_c * d) (s_c * d)).1.1.2,
          h_cg_00_2, (h_306_W1 b h_b_le_2q).2.1, Nat.gcd_comm (2 * q - b) _,
          show 2 * d * p_c = 2 * (d * p_c) by ring]
      exact h_comb_R_M tbar_a u_c (2 * (d * p_c)) (2 * p) (2 * q - b) h_even_uc_0
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_W (w_c * d + P₂) (s_c * d + P₃)).1.1.1 (h_br_W (w_c * d + P₂) (s_c * d + P₃)).1.1.2,
          h_cg_01_2, (h_306_W1 b h_b_le_2q).2.2, Nat.gcd_comm (2 * q - b) _]
      exact h_comb_R_M tbar_a (u_c + 1) (2 * (d * p_c + 1)) (2 * p) (2 * q - b) h_even_uc_1
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_W (w_c * d + P₂) (s_c * d + P₃)).1.2.1.1 (h_br_W (w_c * d + P₂) (s_c * d + P₃)).1.2.1.2,
          h_cg_11_2, (h_306_W1 (b + 2) hb2).2.2, Nat.gcd_comm (2 * q - (b + 2)) _]
      exact h_comb_R_M (tbar_a + 1) (u_c + 1) (2 * (d * p_c + 1)) (2 * p) (2 * q - (b + 2)) h_even_uc_1
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_W (w_c * d) (s_c * d)).1.2.1.1 (h_br_W (w_c * d) (s_c * d)).1.2.1.2,
          h_cg_10_2, (h_306_W1 (b + 2) hb2).2.1, Nat.gcd_comm (2 * q - (b + 2)) _,
          show 2 * d * p_c = 2 * (d * p_c) by ring]
      exact h_comb_R_M (tbar_a + 1) u_c (2 * (d * p_c)) (2 * p) (2 * q - (b + 2)) h_even_uc_0
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_W (v_c * d) (z_c * d)).1.1.1 (h_br_W (v_c * d) (z_c * d)).1.1.2,
          h_cg_00_1, (h_305_W b).1.2, show 2 * d * k_c = 2 * (d * k_c) by ring]
      exact h_comb_R_M t_a r_c (2 * (d * k_c)) (2 * p) (2 * q + b) h_even_rc_0
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_W (v_c * d) (z_c * d)).1.2.1.1 (h_br_W (v_c * d) (z_c * d)).1.2.1.2,
          h_cg_10_1, (h_305_W (b + 2)).1.2, show 2 * d * k_c = 2 * (d * k_c) by ring]
      exact h_comb_R_M (t_a + 1) r_c (2 * (d * k_c)) (2 * p) (2 * q + (b + 2)) h_even_rc_0
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_W (v_c * d + P₂) (z_c * d + P₃)).1.2.1.1 (h_br_W (v_c * d + P₂) (z_c * d + P₃)).1.2.1.2,
          h_cg_11_1, (h_306_W2_1 hkc1 (b + 2)).2.2]
      exact h_comb_R_M (t_a + 1) (r_c + 1) (2 * (d * k_c - 1)) (2 * p) (2 * q + (b + 2)) (h_even_rc_1 hkc1)
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_W (v_c * d + P₂) (z_c * d + P₃)).1.1.1 (h_br_W (v_c * d + P₂) (z_c * d + P₃)).1.1.2,
          h_cg_01_1, (h_306_W2_1 hkc1 b).2.2]
      exact h_comb_R_M t_a (r_c + 1) (2 * (d * k_c - 1)) (2 * p) (2 * q + b) (h_even_rc_1 hkc1)
  exact ⟨⟨⟨⟨h_even_ta_0, h_even_ta_1⟩, ⟨h_even_tbar_0, h_even_tbar_1⟩⟩,
          ⟨⟨h_even_uc_0, h_even_uc_1⟩, ⟨h_even_rc_0, h_even_rc_1⟩⟩⟩,
         h_part2, h_part3⟩

/-- **Three-Layer Universal Shifted `(w_p, s_p)` Decompositions and Joint GCDs (Theorem 311)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`,
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Universal `(w_p, s_p)`-Shifted Lattice Decompositions (for all `K : ℕ`)**:
   - In Layer 0: `U₁⁰ + K * (P₂, P₃) = L(t_a, K) + (w_p, s_p)`, `(U₂⁰ + K * (P₂, P₃)) + (w_p, s_p) = L(tbar_a, K)`, `K * (Q₂, Q₃) + W₁⁰ = L(K, u_c) + (w_p, s_p)`, and `(K * (Q₂, Q₃) + W₂⁰) + (w_p, s_p) = L(K, r_c)`,
   - In Layer 1: `U₁° + K * (P₂, P₃) = L(t_a + 1, K) + (w_p, s_p)`, `(U₂° + K * (P₂, P₃)) + (w_p, s_p) = L(tbar_a + 1, K)`, `K * (Q₂, Q₃) + W₁° = L(K, u_c + 1) + (w_p, s_p)`, and `(K * (Q₂, Q₃) + W₂°) + (w_p, s_p) = L(K, r_c + 1)`,
   - In Layer 2: `U₁ + K * (P₂, P₃) = L(2 * t_a + 1, K) + 2 * (w_p, s_p)`, `(U₂ + K * (P₂, P₃)) + 2 * (w_p, s_p) = L(2 * tbar_a + 1, K)`, `K * (Q₂, Q₃) + W₁ = L(K, 2 * u_c + 1) + 2 * (w_p, s_p)`, and `(K * (Q₂, Q₃) + W₂) + 2 * (w_p, s_p) = L(K, 2 * r_c + 1)`.
2. **Universal Cross-Determinants and Oddness of Shifted Layer-2 Vectors (for all `K : ℕ`)**:
   - All 4 shifted Layer-2 vectors `U₁ + K * (P₂, P₃)`, `U₂ + K * (P₂, P₃)`, `K * (Q₂, Q₃) + W₁`, `K * (Q₂, Q₃) + W₂` have odd coordinate GCDs (`Nat.Coprime 2 (gcd(...))`) for all `K : ℕ`.
3. **All 24 Universal Joint GCDs with `(w_p, s_p)` and with `L(T, K)` / `L(K, R)` (for all `K : ℕ`)**:
   - For all 12 shifted cofactor vectors across Layers 0, 1, and 2, their joint GCD with `(w_p, s_p)` and their joint GCD with the corresponding lattice vector `L(T, K)` or `L(K, R)` both equal `gcd(gcd(T, K), gcd(p, q))` or `gcd(gcd(K, R), gcd(p, q))` with automatic cancellation of `2` in Layer 2. -/
theorem three_layer_universal_shifted_wp_decompositions_and_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let w_a := (P₂ * a) % Q₂
    let w_p := (P₂ * p) % Q₂
    let s_a := (P₃ * a) % Q₃
    let s_p := (P₃ * p) % Q₃
    let wbar_a := Q₂ - w_a
    let sbar_a := Q₃ - s_a
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let v_c := (Q₂ * c) % P₂
    let z_c := (Q₃ * c) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    q = c * d →
    -- 1. Universal (w_p, s_p)-shifted lattice decompositions (for all K : ℕ)
    (∀ K : ℕ,
       (((w_a * b + K * P₂ = (Q₂ * t_a + P₂ * K) + w_p ∧
          s_a * b + K * P₃ = (Q₃ * t_a + P₃ * K) + s_p) ∧
         ((wbar_a * b + K * P₂) + w_p = Q₂ * tbar_a + P₂ * K ∧
          (sbar_a * b + K * P₃) + s_p = Q₃ * tbar_a + P₃ * K)) ∧
        ((K * Q₂ + w_c * d = (Q₂ * K + P₂ * u_c) + w_p ∧
          K * Q₃ + s_c * d = (Q₃ * K + P₃ * u_c) + s_p) ∧
         ((K * Q₂ + v_c * d) + w_p = Q₂ * K + P₂ * r_c ∧
          (K * Q₃ + z_c * d) + s_p = Q₃ * K + P₃ * r_c))) ∧
       ((((w_a * b + Q₂) + K * P₂ = (Q₂ * (t_a + 1) + P₂ * K) + w_p ∧
          (s_a * b + Q₃) + K * P₃ = (Q₃ * (t_a + 1) + P₃ * K) + s_p) ∧
         (((wbar_a * b + Q₂) + K * P₂) + w_p = Q₂ * (tbar_a + 1) + P₂ * K ∧
          ((sbar_a * b + Q₃) + K * P₃) + s_p = Q₃ * (tbar_a + 1) + P₃ * K)) ∧
        ((K * Q₂ + (w_c * d + P₂) = (Q₂ * K + P₂ * (u_c + 1)) + w_p ∧
          K * Q₃ + (s_c * d + P₃) = (Q₃ * K + P₃ * (u_c + 1)) + s_p) ∧
         ((K * Q₂ + (v_c * d + P₂)) + w_p = Q₂ * K + P₂ * (r_c + 1) ∧
          (K * Q₃ + (z_c * d + P₃)) + s_p = Q₃ * K + P₃ * (r_c + 1)))) ∧
       ((((2 * w_a * b + Q₂) + K * P₂ = (Q₂ * (2 * t_a + 1) + P₂ * K) + 2 * w_p ∧
          (2 * s_a * b + Q₃) + K * P₃ = (Q₃ * (2 * t_a + 1) + P₃ * K) + 2 * s_p) ∧
         (((2 * wbar_a * b + Q₂) + K * P₂) + 2 * w_p = Q₂ * (2 * tbar_a + 1) + P₂ * K ∧
          ((2 * sbar_a * b + Q₃) + K * P₃) + 2 * s_p = Q₃ * (2 * tbar_a + 1) + P₃ * K)) ∧
        ((K * Q₂ + (2 * w_c * d + P₂) = (Q₂ * K + P₂ * (2 * u_c + 1)) + 2 * w_p ∧
          K * Q₃ + (2 * s_c * d + P₃) = (Q₃ * K + P₃ * (2 * u_c + 1)) + 2 * s_p) ∧
         ((K * Q₂ + (2 * v_c * d + P₂)) + 2 * w_p = Q₂ * K + P₂ * (2 * r_c + 1) ∧
          (K * Q₃ + (2 * z_c * d + P₃)) + 2 * s_p = Q₃ * K + P₃ * (2 * r_c + 1))))) ∧
    -- 2. Universal oddness of shifted Layer-2 cofactor vectors (for all K : ℕ)
    (∀ K : ℕ,
       (Nat.Coprime 2 (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃)) ∧
        Nat.Coprime 2 (Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃))) ∧
       (Nat.Coprime 2 (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃))) ∧
        Nat.Coprime 2 (Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃))))) ∧
    -- 3. All 24 universal joint GCDs with (w_p, s_p) and with L(T, K) / L(K, R) (for all K : ℕ)
    (∀ K : ℕ,
       ((((Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃)) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd t_a K) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃))
             (Nat.gcd (Q₂ * t_a + P₂ * K) (Q₃ * t_a + P₃ * K)) =
             Nat.gcd (Nat.gcd t_a K) (Nat.gcd p q)) ∧
          (Nat.gcd (Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃)) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃))
             (Nat.gcd (Q₂ * tbar_a + P₂ * K) (Q₃ * tbar_a + P₃ * K)) =
             Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd p q))) ∧
         ((Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d)) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd K u_c) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d))
             (Nat.gcd (Q₂ * K + P₂ * u_c) (Q₃ * K + P₃ * u_c)) =
             Nat.gcd (Nat.gcd K u_c) (Nat.gcd p q)) ∧
          (Nat.gcd (Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d)) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd K r_c) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d))
             (Nat.gcd (Q₂ * K + P₂ * r_c) (Q₃ * K + P₃ * r_c)) =
             Nat.gcd (Nat.gcd K r_c) (Nat.gcd p q)))) ∧
        (((Nat.gcd (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃)) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd (t_a + 1) K) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃))
             (Nat.gcd (Q₂ * (t_a + 1) + P₂ * K) (Q₃ * (t_a + 1) + P₃ * K)) =
             Nat.gcd (Nat.gcd (t_a + 1) K) (Nat.gcd p q)) ∧
          (Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃)) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd (tbar_a + 1) K) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃))
             (Nat.gcd (Q₂ * (tbar_a + 1) + P₂ * K) (Q₃ * (tbar_a + 1) + P₃ * K)) =
             Nat.gcd (Nat.gcd (tbar_a + 1) K) (Nat.gcd p q))) ∧
         ((Nat.gcd (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃))) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)))
             (Nat.gcd (Q₂ * K + P₂ * (u_c + 1)) (Q₃ * K + P₃ * (u_c + 1))) =
             Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd p q)) ∧
          (Nat.gcd (Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃))) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd K (r_c + 1)) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃)))
             (Nat.gcd (Q₂ * K + P₂ * (r_c + 1)) (Q₃ * K + P₃ * (r_c + 1))) =
             Nat.gcd (Nat.gcd K (r_c + 1)) (Nat.gcd p q))))) ∧
       (((Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃)) (Nat.gcd w_p s_p) =
            Nat.gcd (Nat.gcd (2 * t_a + 1) K) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃))
            (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * K) (Q₃ * (2 * t_a + 1) + P₃ * K)) =
            Nat.gcd (Nat.gcd (2 * t_a + 1) K) (Nat.gcd p q)) ∧
         (Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃)) (Nat.gcd w_p s_p) =
            Nat.gcd (Nat.gcd (2 * tbar_a + 1) K) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃))
            (Nat.gcd (Q₂ * (2 * tbar_a + 1) + P₂ * K) (Q₃ * (2 * tbar_a + 1) + P₃ * K)) =
            Nat.gcd (Nat.gcd (2 * tbar_a + 1) K) (Nat.gcd p q))) ∧
        ((Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃))) (Nat.gcd w_p s_p) =
            Nat.gcd (Nat.gcd K (2 * u_c + 1)) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)))
            (Nat.gcd (Q₂ * K + P₂ * (2 * u_c + 1)) (Q₃ * K + P₃ * (2 * u_c + 1))) =
            Nat.gcd (Nat.gcd K (2 * u_c + 1)) (Nat.gcd p q)) ∧
         (Nat.gcd (Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃))) (Nat.gcd w_p s_p) =
            Nat.gcd (Nat.gcd K (2 * r_c + 1)) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃)))
            (Nat.gcd (Q₂ * K + P₂ * (2 * r_c + 1)) (Q₃ * K + P₃ * (2 * r_c + 1))) =
            Nat.gcd (Nat.gcd K (2 * r_c + 1)) (Nat.gcd p q))))) := by
  intro q q_a w_a w_p s_a s_p wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_wp : Nat.gcd w_p s_p = Nat.gcd p q := h_col.1.1.1.symm
  clear h_col
  have h_284 := unshifted_cofactor_vectors_global_remainder_and_corner_edge_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u10_w : w_a * b = Q₂ * t_a + w_p := h_284.1.1.1.1.1
  have h_u10_s : s_a * b = Q₃ * t_a + s_p := h_284.1.1.1.1.2
  have h_u20_w : wbar_a * b + w_p = tbar_a * Q₂ := h_284.1.1.2.2.1
  have h_u20_s : sbar_a * b + s_p = tbar_a * Q₃ := h_284.1.1.2.2.2
  have h_w10_w : w_c * d = P₂ * u_c + w_p := h_284.1.2.1.1.1
  have h_w10_s : s_c * d = P₃ * u_c + s_p := h_284.1.2.1.1.2
  have h_w20_w : v_c * d + w_p = r_c * P₂ := h_284.1.2.2.2.1
  have h_w20_s : z_c * d + s_p = r_c * P₃ := h_284.1.2.2.2.2
  clear h_284
  have h_285 := unshifted_cofactor_vectors_cross_determinants_and_midpoint_relations_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_detP : (s_a * b) * P₂ = (w_a * b) * P₃ + b * q_a := h_285.1.1.1.2.1
  have h_u2_detP : (wbar_a * b) * P₃ = (sbar_a * b) * P₂ + b * (q_a + 1) := h_285.1.1.2.2.1
  have h_w1_detQ : (s_c * d) * Q₂ = (w_c * d) * Q₃ + d * p_c := h_285.1.2.1.1
  have h_w2_detQ : (v_c * d) * Q₃ = (z_c * d) * Q₂ + d * k_c := h_285.1.2.2.1
  clear h_285
  -- 1. Universal (w_p, s_p)-shifted lattice decompositions (for all K : ℕ)
  have h_part1 : ∀ K : ℕ,
       (((w_a * b + K * P₂ = (Q₂ * t_a + P₂ * K) + w_p ∧
          s_a * b + K * P₃ = (Q₃ * t_a + P₃ * K) + s_p) ∧
         ((wbar_a * b + K * P₂) + w_p = Q₂ * tbar_a + P₂ * K ∧
          (sbar_a * b + K * P₃) + s_p = Q₃ * tbar_a + P₃ * K)) ∧
        ((K * Q₂ + w_c * d = (Q₂ * K + P₂ * u_c) + w_p ∧
          K * Q₃ + s_c * d = (Q₃ * K + P₃ * u_c) + s_p) ∧
         ((K * Q₂ + v_c * d) + w_p = Q₂ * K + P₂ * r_c ∧
          (K * Q₃ + z_c * d) + s_p = Q₃ * K + P₃ * r_c))) ∧
       ((((w_a * b + Q₂) + K * P₂ = (Q₂ * (t_a + 1) + P₂ * K) + w_p ∧
          (s_a * b + Q₃) + K * P₃ = (Q₃ * (t_a + 1) + P₃ * K) + s_p) ∧
         (((wbar_a * b + Q₂) + K * P₂) + w_p = Q₂ * (tbar_a + 1) + P₂ * K ∧
          ((sbar_a * b + Q₃) + K * P₃) + s_p = Q₃ * (tbar_a + 1) + P₃ * K)) ∧
        ((K * Q₂ + (w_c * d + P₂) = (Q₂ * K + P₂ * (u_c + 1)) + w_p ∧
          K * Q₃ + (s_c * d + P₃) = (Q₃ * K + P₃ * (u_c + 1)) + s_p) ∧
         ((K * Q₂ + (v_c * d + P₂)) + w_p = Q₂ * K + P₂ * (r_c + 1) ∧
          (K * Q₃ + (z_c * d + P₃)) + s_p = Q₃ * K + P₃ * (r_c + 1)))) ∧
       ((((2 * w_a * b + Q₂) + K * P₂ = (Q₂ * (2 * t_a + 1) + P₂ * K) + 2 * w_p ∧
          (2 * s_a * b + Q₃) + K * P₃ = (Q₃ * (2 * t_a + 1) + P₃ * K) + 2 * s_p) ∧
         (((2 * wbar_a * b + Q₂) + K * P₂) + 2 * w_p = Q₂ * (2 * tbar_a + 1) + P₂ * K ∧
          ((2 * sbar_a * b + Q₃) + K * P₃) + 2 * s_p = Q₃ * (2 * tbar_a + 1) + P₃ * K)) ∧
        ((K * Q₂ + (2 * w_c * d + P₂) = (Q₂ * K + P₂ * (2 * u_c + 1)) + 2 * w_p ∧
          K * Q₃ + (2 * s_c * d + P₃) = (Q₃ * K + P₃ * (2 * u_c + 1)) + 2 * s_p) ∧
         ((K * Q₂ + (2 * v_c * d + P₂)) + 2 * w_p = Q₂ * K + P₂ * (2 * r_c + 1) ∧
          (K * Q₃ + (2 * z_c * d + P₃)) + 2 * s_p = Q₃ * K + P₃ * (2 * r_c + 1)))) := by
    intro K
    refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩,
            ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩,
            ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩
    · rw [h_u10_w]; ring
    · rw [h_u10_s]; ring
    · calc (wbar_a * b + K * P₂) + w_p = (wbar_a * b + w_p) + K * P₂ := by ring
        _ = tbar_a * Q₂ + K * P₂ := by rw [h_u20_w]
        _ = Q₂ * tbar_a + P₂ * K := by ring
    · calc (sbar_a * b + K * P₃) + s_p = (sbar_a * b + s_p) + K * P₃ := by ring
        _ = tbar_a * Q₃ + K * P₃ := by rw [h_u20_s]
        _ = Q₃ * tbar_a + P₃ * K := by ring
    · rw [h_w10_w]; ring
    · rw [h_w10_s]; ring
    · calc (K * Q₂ + v_c * d) + w_p = K * Q₂ + (v_c * d + w_p) := by ring
        _ = K * Q₂ + r_c * P₂ := by rw [h_w20_w]
        _ = Q₂ * K + P₂ * r_c := by ring
    · calc (K * Q₃ + z_c * d) + s_p = K * Q₃ + (z_c * d + s_p) := by ring
        _ = K * Q₃ + r_c * P₃ := by rw [h_w20_s]
        _ = Q₃ * K + P₃ * r_c := by ring
    · rw [h_u10_w]; ring
    · rw [h_u10_s]; ring
    · calc ((wbar_a * b + Q₂) + K * P₂) + w_p = (wbar_a * b + w_p) + Q₂ + K * P₂ := by ring
        _ = tbar_a * Q₂ + Q₂ + K * P₂ := by rw [h_u20_w]
        _ = Q₂ * (tbar_a + 1) + P₂ * K := by ring
    · calc ((sbar_a * b + Q₃) + K * P₃) + s_p = (sbar_a * b + s_p) + Q₃ + K * P₃ := by ring
        _ = tbar_a * Q₃ + Q₃ + K * P₃ := by rw [h_u20_s]
        _ = Q₃ * (tbar_a + 1) + P₃ * K := by ring
    · rw [h_w10_w]; ring
    · rw [h_w10_s]; ring
    · calc (K * Q₂ + (v_c * d + P₂)) + w_p = K * Q₂ + (v_c * d + w_p) + P₂ := by ring
        _ = K * Q₂ + r_c * P₂ + P₂ := by rw [h_w20_w]
        _ = Q₂ * K + P₂ * (r_c + 1) := by ring
    · calc (K * Q₃ + (z_c * d + P₃)) + s_p = K * Q₃ + (z_c * d + s_p) + P₃ := by ring
        _ = K * Q₃ + r_c * P₃ + P₃ := by rw [h_w20_s]
        _ = Q₃ * K + P₃ * (r_c + 1) := by ring
    · calc (2 * w_a * b + Q₂) + K * P₂ = 2 * (w_a * b) + Q₂ + K * P₂ := by ring
        _ = 2 * (Q₂ * t_a + w_p) + Q₂ + K * P₂ := by rw [h_u10_w]
        _ = (Q₂ * (2 * t_a + 1) + P₂ * K) + 2 * w_p := by ring
    · calc (2 * s_a * b + Q₃) + K * P₃ = 2 * (s_a * b) + Q₃ + K * P₃ := by ring
        _ = 2 * (Q₃ * t_a + s_p) + Q₃ + K * P₃ := by rw [h_u10_s]
        _ = (Q₃ * (2 * t_a + 1) + P₃ * K) + 2 * s_p := by ring
    · calc ((2 * wbar_a * b + Q₂) + K * P₂) + 2 * w_p
          = 2 * (wbar_a * b + w_p) + Q₂ + K * P₂ := by ring
        _ = 2 * (tbar_a * Q₂) + Q₂ + K * P₂ := by rw [h_u20_w]
        _ = Q₂ * (2 * tbar_a + 1) + P₂ * K := by ring
    · calc ((2 * sbar_a * b + Q₃) + K * P₃) + 2 * s_p
          = 2 * (sbar_a * b + s_p) + Q₃ + K * P₃ := by ring
        _ = 2 * (tbar_a * Q₃) + Q₃ + K * P₃ := by rw [h_u20_s]
        _ = Q₃ * (2 * tbar_a + 1) + P₃ * K := by ring
    · calc K * Q₂ + (2 * w_c * d + P₂) = K * Q₂ + 2 * (w_c * d) + P₂ := by ring
        _ = K * Q₂ + 2 * (P₂ * u_c + w_p) + P₂ := by rw [h_w10_w]
        _ = (Q₂ * K + P₂ * (2 * u_c + 1)) + 2 * w_p := by ring
    · calc K * Q₃ + (2 * s_c * d + P₃) = K * Q₃ + 2 * (s_c * d) + P₃ := by ring
        _ = K * Q₃ + 2 * (P₃ * u_c + s_p) + P₃ := by rw [h_w10_s]
        _ = (Q₃ * K + P₃ * (2 * u_c + 1)) + 2 * s_p := by ring
    · calc (K * Q₂ + (2 * v_c * d + P₂)) + 2 * w_p
          = K * Q₂ + 2 * (v_c * d + w_p) + P₂ := by ring
        _ = K * Q₂ + 2 * (r_c * P₂) + P₂ := by rw [h_w20_w]
        _ = Q₂ * K + P₂ * (2 * r_c + 1) := by ring
    · calc (K * Q₃ + (2 * z_c * d + P₃)) + 2 * s_p
          = K * Q₃ + 2 * (z_c * d + s_p) + P₃ := by ring
        _ = K * Q₃ + 2 * (r_c * P₃) + P₃ := by rw [h_w20_s]
        _ = Q₃ * K + P₃ * (2 * r_c + 1) := by ring
  -- 2. Universal oddness of shifted Layer-2 cofactor vectors (for all K : ℕ)
  have h_odd_K : ∀ m : ℕ, Nat.Coprime 2 (2 * m + 1) := by
    intro m
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hm : Nat.gcd 2 (2 * m + 1) ∣ 2 * m :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left 2 (2 * m + 1)) m
    exact (Nat.dvd_add_right hm).mp (Nat.gcd_dvd_right 2 (2 * m + 1))
  have h_part2 : ∀ K : ℕ,
      (Nat.Coprime 2 (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃)) ∧
       Nat.Coprime 2 (Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃))) ∧
      (Nat.Coprime 2 (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃))) ∧
       Nat.Coprime 2 (Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃)))) := by
    intro K
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rcases h_bqa : b * q_a with _ | m
      · have h_det_U1 :
            ((2 * w_a * b + Q₂) + K * P₂) * P₃ =
              ((2 * s_a * b + Q₃) + K * P₃) * P₂ + 1 := by
          calc ((2 * w_a * b + Q₂) + K * P₂) * P₃
              = 2 * ((w_a * b) * P₃ + 0) + P₃ * Q₂ + K * P₂ * P₃ := by ring
            _ = 2 * ((w_a * b) * P₃ + b * q_a) + (Q₃ * P₂ + 1) + K * P₂ * P₃ := by
                rw [h_bqa, h_det3]
            _ = 2 * ((s_a * b) * P₂) + (Q₃ * P₂ + 1) + K * P₂ * P₃ := by
                rw [← h_u1_detP]
            _ = ((2 * s_a * b + Q₃) + K * P₃) * P₂ + 1 := by ring
        have h_dvd : Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃) ∣ 1 :=
          (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) P₂)).mp
            (h_det_U1 ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) P₃)
        exact (h_odd_K 0).coprime_dvd_right h_dvd
      · have h_det_U1 :
            ((2 * s_a * b + Q₃) + K * P₃) * P₂ =
              ((2 * w_a * b + Q₂) + K * P₂) * P₃ + (2 * m + 1) := by
          calc ((2 * s_a * b + Q₃) + K * P₃) * P₂
              = 2 * ((s_a * b) * P₂) + Q₃ * P₂ + K * P₂ * P₃ := by ring
            _ = 2 * ((w_a * b) * P₃ + (m + 1)) + Q₃ * P₂ + K * P₂ * P₃ := by
                rw [h_u1_detP, h_bqa]
            _ = 2 * ((w_a * b) * P₃) + (Q₃ * P₂ + 1) + K * P₂ * P₃ + (2 * m + 1) := by ring
            _ = 2 * ((w_a * b) * P₃) + P₃ * Q₂ + K * P₂ * P₃ + (2 * m + 1) := by
                rw [← h_det3]
            _ = ((2 * w_a * b + Q₂) + K * P₂) * P₃ + (2 * m + 1) := by ring
        have h_dvd : Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃) ∣
            2 * m + 1 :=
          (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) P₃)).mp
            (h_det_U1 ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) P₂)
        exact (h_odd_K m).coprime_dvd_right h_dvd
    · have h_det_U2 :
          ((2 * wbar_a * b + Q₂) + K * P₂) * P₃ =
            ((2 * sbar_a * b + Q₃) + K * P₃) * P₂ + (2 * (b * (q_a + 1)) + 1) := by
        calc ((2 * wbar_a * b + Q₂) + K * P₂) * P₃
            = 2 * ((wbar_a * b) * P₃) + P₃ * Q₂ + K * P₂ * P₃ := by ring
          _ = 2 * ((sbar_a * b) * P₂ + b * (q_a + 1)) + (Q₃ * P₂ + 1) + K * P₂ * P₃ := by
              rw [h_u2_detP, h_det3]
          _ = ((2 * sbar_a * b + Q₃) + K * P₃) * P₂ + (2 * (b * (q_a + 1)) + 1) := by ring
      have h_dvd : Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃) ∣
          2 * (b * (q_a + 1)) + 1 :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) P₂)).mp
          (h_det_U2 ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) P₃)
      exact (h_odd_K (b * (q_a + 1))).coprime_dvd_right h_dvd
    · have h_det_W1 :
          (K * Q₃ + (2 * s_c * d + P₃)) * Q₂ =
            (K * Q₂ + (2 * w_c * d + P₂)) * Q₃ + (2 * (d * p_c) + 1) := by
        calc (K * Q₃ + (2 * s_c * d + P₃)) * Q₂
            = K * Q₂ * Q₃ + 2 * ((s_c * d) * Q₂) + P₃ * Q₂ := by ring
          _ = K * Q₂ * Q₃ + 2 * ((w_c * d) * Q₃ + d * p_c) + (Q₃ * P₂ + 1) := by
              rw [h_w1_detQ, h_det3]
          _ = (K * Q₂ + (2 * w_c * d + P₂)) * Q₃ + (2 * (d * p_c) + 1) := by ring
      have h_dvd : Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)) ∣
          2 * (d * p_c) + 1 :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) Q₃)).mp
          (h_det_W1 ▸ dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) Q₂)
      exact (h_odd_K (d * p_c)).coprime_dvd_right h_dvd
    · have h_det_W2 :
          (K * Q₃ + (2 * z_c * d + P₃)) * Q₂ + 2 * (d * k_c) =
            (K * Q₂ + (2 * v_c * d + P₂)) * Q₃ + 1 := by
        calc (K * Q₃ + (2 * z_c * d + P₃)) * Q₂ + 2 * (d * k_c)
            = K * Q₂ * Q₃ + 2 * ((z_c * d) * Q₂ + d * k_c) + P₃ * Q₂ := by ring
          _ = K * Q₂ * Q₃ + 2 * ((v_c * d) * Q₃) + (Q₃ * P₂ + 1) := by
              rw [← h_w2_detQ, h_det3]
          _ = (K * Q₂ + (2 * v_c * d + P₂)) * Q₃ + 1 := by ring
      rw [Nat.Coprime]
      apply Nat.dvd_antisymm _ (Nat.one_dvd _)
      have h2 : Nat.gcd 2 (Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃))) ∣
          2 * (d * k_c) :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) (d * k_c)
      have hX : Nat.gcd 2 (Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃))) ∣
          (K * Q₂ + (2 * v_c * d + P₂)) * Q₃ :=
        dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) Q₃
      have hY : Nat.gcd 2 (Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃))) ∣
          (K * Q₃ + (2 * z_c * d + P₃)) * Q₂ :=
        dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) Q₂
      exact (Nat.dvd_add_right hX).mp (h_det_W2 ▸ dvd_add hY h2)
  -- 3. All 24 universal joint GCDs with (w_p, s_p) and with L(T, K) / L(K, R) (for all K : ℕ)
  have h_gcd_sl2 : ∀ u v : ℕ,
      Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · have hX : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ Q₂ * u + P₂ * v :=
        Nat.gcd_dvd_left _ _
      have hY : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ Q₃ * u + P₃ * v :=
        Nat.gcd_dvd_right _ _
      have hu_id : P₃ * (Q₂ * u + P₂ * v) = P₂ * (Q₃ * u + P₃ * v) + u := by
        calc P₃ * (Q₂ * u + P₂ * v)
            = (P₃ * Q₂) * u + P₃ * P₂ * v := by ring
          _ = (Q₃ * P₂ + 1) * u + P₃ * P₂ * v := by rw [h_det3]
          _ = P₂ * (Q₃ * u + P₃ * v) + u := by ring
      have hv_id : Q₂ * (Q₃ * u + P₃ * v) = Q₃ * (Q₂ * u + P₂ * v) + v := by
        calc Q₂ * (Q₃ * u + P₃ * v)
            = Q₂ * Q₃ * u + (P₃ * Q₂) * v := by ring
          _ = Q₂ * Q₃ * u + (Q₃ * P₂ + 1) * v := by rw [h_det3]
          _ = Q₃ * (Q₂ * u + P₂ * v) + v := by ring
      have hu : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ u :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hY P₂)).mp
          (hu_id ▸ dvd_mul_of_dvd_right hX P₃)
      have hv : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ v :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hX Q₃)).mp
          (hv_id ▸ dvd_mul_of_dvd_right hY Q₂)
      exact Nat.dvd_gcd hu hv
    · have hu : Nat.gcd u v ∣ u := Nat.gcd_dvd_left u v
      have hv : Nat.gcd u v ∣ v := Nat.gcd_dvd_right u v
      exact Nat.dvd_gcd
        (dvd_add (dvd_mul_of_dvd_right hu Q₂) (dvd_mul_of_dvd_right hv P₂))
        (dvd_add (dvd_mul_of_dvd_right hu Q₃) (dvd_mul_of_dvd_right hv P₃))
  have h_wp_pair_pos : ∀ V_w V_s u v : ℕ,
      V_w = (Q₂ * u + P₂ * v) + w_p → V_s = (Q₃ * u + P₃ * v) + s_p →
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd w_p s_p) = Nat.gcd (Nat.gcd u v) (Nat.gcd p q) ∧
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd p q) := by
    intro V_w V_s u v hw hs
    have h1 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd w_p s_p) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left w_p s_p))).mp
            (hw ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right w_p s_p))).mp
            (hs ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · rw [hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left w_p s_p))
        · rw [hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right w_p s_p))
    have h2 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd w_p s_p) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ?_ ?_)
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))).mp
            (hw ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))).mp
            (hs ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_left _ _)
        · rw [hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left w_p s_p))
        · rw [hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right w_p s_p))
    rw [h1, h2, h_gcd_sl2 u v, h_gcd_wp]
    exact ⟨rfl, rfl⟩
  have h_wp_pair_neg : ∀ V_w V_s u v : ℕ,
      V_w + w_p = Q₂ * u + P₂ * v → V_s + s_p = Q₃ * u + P₃ * v →
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd w_p s_p) = Nat.gcd (Nat.gcd u v) (Nat.gcd p q) ∧
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd p q) := by
    intro V_w V_s u v hw hs
    have h1 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd w_p s_p) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · rw [← hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left w_p s_p))
        · rw [← hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right w_p s_p))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left w_p s_p))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right w_p s_p))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have h2 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd w_p s_p) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ?_ ?_)
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_left _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left w_p s_p))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right w_p s_p))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    rw [h1, h2, h_gcd_sl2 u v, h_gcd_wp]
    exact ⟨rfl, rfl⟩
  have h_2wp_pair_pos : ∀ V_w V_s u v : ℕ,
      V_w = (Q₂ * u + P₂ * v) + 2 * w_p → V_s = (Q₃ * u + P₃ * v) + 2 * s_p →
      Nat.Coprime 2 (Nat.gcd V_w V_s) → Nat.Coprime 2 (Nat.gcd u v) →
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd w_p s_p) = Nat.gcd (Nat.gcd u v) (Nat.gcd p q) ∧
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd p q) := by
    intro V_w V_s u v hw hs h_odd_V h_odd_uv
    have h_odd_L : Nat.Coprime 2 (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) := by
      rw [h_gcd_sl2 u v]; exact h_odd_uv
    have h1 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd w_p s_p) := by
      rw [Nat.gcd_comm (Nat.gcd V_w V_s) (Nat.gcd w_p s_p),
          ← h_odd_V.gcd_mul_left_cancel (Nat.gcd w_p s_p),
          Nat.gcd_comm (2 * Nat.gcd w_p s_p) _,
          Nat.gcd_comm (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd w_p s_p),
          ← h_odd_L.gcd_mul_left_cancel (Nat.gcd w_p s_p),
          Nat.gcd_comm (2 * Nat.gcd w_p s_p) _,
          ← Nat.gcd_mul_left 2 w_p s_p]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * w_p) (2 * s_p)))).mp
            (hw ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * w_p) (2 * s_p)))).mp
            (hs ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · rw [hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * w_p) (2 * s_p)))
        · rw [hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * w_p) (2 * s_p)))
    have h2 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd w_p s_p) := by
      rw [Nat.gcd_comm (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd w_p s_p),
          ← h_odd_L.gcd_mul_left_cancel (Nat.gcd w_p s_p),
          Nat.gcd_comm (2 * Nat.gcd w_p s_p) _,
          ← Nat.gcd_mul_left 2 w_p s_p]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ?_ ?_)
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))).mp
            (hw ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))).mp
            (hs ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_left _ _)
        · rw [hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * w_p) (2 * s_p)))
        · rw [hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * w_p) (2 * s_p)))
    rw [h1, h2, h_gcd_sl2 u v, h_gcd_wp]
    exact ⟨rfl, rfl⟩
  have h_2wp_pair_neg : ∀ V_w V_s u v : ℕ,
      V_w + 2 * w_p = Q₂ * u + P₂ * v → V_s + 2 * s_p = Q₃ * u + P₃ * v →
      Nat.Coprime 2 (Nat.gcd V_w V_s) → Nat.Coprime 2 (Nat.gcd u v) →
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd w_p s_p) = Nat.gcd (Nat.gcd u v) (Nat.gcd p q) ∧
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd p q) := by
    intro V_w V_s u v hw hs h_odd_V h_odd_uv
    have h_odd_L : Nat.Coprime 2 (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) := by
      rw [h_gcd_sl2 u v]; exact h_odd_uv
    have h1 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd w_p s_p) := by
      rw [Nat.gcd_comm (Nat.gcd V_w V_s) (Nat.gcd w_p s_p),
          ← h_odd_V.gcd_mul_left_cancel (Nat.gcd w_p s_p),
          Nat.gcd_comm (2 * Nat.gcd w_p s_p) _,
          Nat.gcd_comm (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd w_p s_p),
          ← h_odd_L.gcd_mul_left_cancel (Nat.gcd w_p s_p),
          Nat.gcd_comm (2 * Nat.gcd w_p s_p) _,
          ← Nat.gcd_mul_left 2 w_p s_p]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · rw [← hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * w_p) (2 * s_p)))
        · rw [← hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * w_p) (2 * s_p)))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * w_p) (2 * s_p)))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * w_p) (2 * s_p)))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have h2 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd w_p s_p) := by
      rw [Nat.gcd_comm (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd w_p s_p),
          ← h_odd_L.gcd_mul_left_cancel (Nat.gcd w_p s_p),
          Nat.gcd_comm (2 * Nat.gcd w_p s_p) _,
          ← Nat.gcd_mul_left 2 w_p s_p]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ?_ ?_)
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_left _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * w_p) (2 * s_p)))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * w_p) (2 * s_p)))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    rw [h1, h2, h_gcd_sl2 u v, h_gcd_wp]
    exact ⟨rfl, rfl⟩
  have h_part3 : ∀ K : ℕ,
       ((((Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃)) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd t_a K) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃))
             (Nat.gcd (Q₂ * t_a + P₂ * K) (Q₃ * t_a + P₃ * K)) =
             Nat.gcd (Nat.gcd t_a K) (Nat.gcd p q)) ∧
          (Nat.gcd (Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃)) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃))
             (Nat.gcd (Q₂ * tbar_a + P₂ * K) (Q₃ * tbar_a + P₃ * K)) =
             Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd p q))) ∧
         ((Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d)) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd K u_c) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d))
             (Nat.gcd (Q₂ * K + P₂ * u_c) (Q₃ * K + P₃ * u_c)) =
             Nat.gcd (Nat.gcd K u_c) (Nat.gcd p q)) ∧
          (Nat.gcd (Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d)) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd K r_c) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d))
             (Nat.gcd (Q₂ * K + P₂ * r_c) (Q₃ * K + P₃ * r_c)) =
             Nat.gcd (Nat.gcd K r_c) (Nat.gcd p q)))) ∧
        (((Nat.gcd (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃)) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd (t_a + 1) K) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃))
             (Nat.gcd (Q₂ * (t_a + 1) + P₂ * K) (Q₃ * (t_a + 1) + P₃ * K)) =
             Nat.gcd (Nat.gcd (t_a + 1) K) (Nat.gcd p q)) ∧
          (Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃)) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd (tbar_a + 1) K) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃))
             (Nat.gcd (Q₂ * (tbar_a + 1) + P₂ * K) (Q₃ * (tbar_a + 1) + P₃ * K)) =
             Nat.gcd (Nat.gcd (tbar_a + 1) K) (Nat.gcd p q))) ∧
         ((Nat.gcd (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃))) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)))
             (Nat.gcd (Q₂ * K + P₂ * (u_c + 1)) (Q₃ * K + P₃ * (u_c + 1))) =
             Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd p q)) ∧
          (Nat.gcd (Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃))) (Nat.gcd w_p s_p) =
             Nat.gcd (Nat.gcd K (r_c + 1)) (Nat.gcd p q) ∧
           Nat.gcd (Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃)))
             (Nat.gcd (Q₂ * K + P₂ * (r_c + 1)) (Q₃ * K + P₃ * (r_c + 1))) =
             Nat.gcd (Nat.gcd K (r_c + 1)) (Nat.gcd p q))))) ∧
       (((Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃)) (Nat.gcd w_p s_p) =
            Nat.gcd (Nat.gcd (2 * t_a + 1) K) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃))
            (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * K) (Q₃ * (2 * t_a + 1) + P₃ * K)) =
            Nat.gcd (Nat.gcd (2 * t_a + 1) K) (Nat.gcd p q)) ∧
         (Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃)) (Nat.gcd w_p s_p) =
            Nat.gcd (Nat.gcd (2 * tbar_a + 1) K) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃))
            (Nat.gcd (Q₂ * (2 * tbar_a + 1) + P₂ * K) (Q₃ * (2 * tbar_a + 1) + P₃ * K)) =
            Nat.gcd (Nat.gcd (2 * tbar_a + 1) K) (Nat.gcd p q))) ∧
        ((Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃))) (Nat.gcd w_p s_p) =
            Nat.gcd (Nat.gcd K (2 * u_c + 1)) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)))
            (Nat.gcd (Q₂ * K + P₂ * (2 * u_c + 1)) (Q₃ * K + P₃ * (2 * u_c + 1))) =
            Nat.gcd (Nat.gcd K (2 * u_c + 1)) (Nat.gcd p q)) ∧
         (Nat.gcd (Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃))) (Nat.gcd w_p s_p) =
            Nat.gcd (Nat.gcd K (2 * r_c + 1)) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃)))
            (Nat.gcd (Q₂ * K + P₂ * (2 * r_c + 1)) (Q₃ * K + P₃ * (2 * r_c + 1))) =
            Nat.gcd (Nat.gcd K (2 * r_c + 1)) (Nat.gcd p q)))) := by
    intro K
    refine ⟨⟨⟨⟨h_wp_pair_pos _ _ t_a K (h_part1 K).1.1.1.1 (h_part1 K).1.1.1.2,
               h_wp_pair_neg _ _ tbar_a K (h_part1 K).1.1.2.1 (h_part1 K).1.1.2.2⟩,
              ⟨h_wp_pair_pos _ _ K u_c (h_part1 K).1.2.1.1 (h_part1 K).1.2.1.2,
               h_wp_pair_neg _ _ K r_c (h_part1 K).1.2.2.1 (h_part1 K).1.2.2.2⟩⟩,
             ⟨⟨h_wp_pair_pos _ _ (t_a + 1) K (h_part1 K).2.1.1.1.1 (h_part1 K).2.1.1.1.2,
               h_wp_pair_neg _ _ (tbar_a + 1) K (h_part1 K).2.1.1.2.1 (h_part1 K).2.1.1.2.2⟩,
              ⟨h_wp_pair_pos _ _ K (u_c + 1) (h_part1 K).2.1.2.1.1 (h_part1 K).2.1.2.1.2,
               h_wp_pair_neg _ _ K (r_c + 1) (h_part1 K).2.1.2.2.1 (h_part1 K).2.1.2.2.2⟩⟩⟩,
            ⟨⟨h_2wp_pair_pos _ _ (2 * t_a + 1) K (h_part1 K).2.2.1.1.1 (h_part1 K).2.2.1.1.2
                (h_part2 K).1.1 ((h_odd_K t_a).coprime_dvd_right (Nat.gcd_dvd_left _ _)),
              h_2wp_pair_neg _ _ (2 * tbar_a + 1) K (h_part1 K).2.2.1.2.1 (h_part1 K).2.2.1.2.2
                (h_part2 K).1.2 ((h_odd_K tbar_a).coprime_dvd_right (Nat.gcd_dvd_left _ _))⟩,
             ⟨h_2wp_pair_pos _ _ K (2 * u_c + 1) (h_part1 K).2.2.2.1.1 (h_part1 K).2.2.2.1.2
                (h_part2 K).2.1 ((h_odd_K u_c).coprime_dvd_right (Nat.gcd_dvd_right _ _)),
              h_2wp_pair_neg _ _ K (2 * r_c + 1) (h_part1 K).2.2.2.2.1 (h_part1 K).2.2.2.2.2
                (h_part2 K).2.2 ((h_odd_K r_c).coprime_dvd_right (Nat.gcd_dvd_right _ _))⟩⟩⟩
  exact ⟨h_part1, h_part2, h_part3⟩

/-- **Three-Layer Universal Shifted Complementary Remainder Decompositions and GCDs (Theorem 312)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, `q = ⌊α * p⌋₊ = c * d`, and every `K : ℕ`:
1. **Universal `(wbar_p, sbar_p)`-Shifted and `(v_q, z_q)`-Shifted Lattice Decompositions**:
   - Layer 0:
     - `U_{0,K} + (wbar_p, sbar_p) = L(t_a + 1, K)` and `Ū_{0,K} = L(tbar_a - 1, K) + (wbar_p, sbar_p)`,
     - `W_{0,K} + (v_q, z_q) = L(K, u_c + 1)` and `W̄_{0,K} = L(K, r_c - 1) + (v_q, z_q)`,
   - Layer 1:
     - `U_{1,K} + (wbar_p, sbar_p) = L(t_a + 2, K)` and `Ū_{1,K} = L(tbar_a, K) + (wbar_p, sbar_p)`,
     - `W_{1,K} + (v_q, z_q) = L(K, u_c + 2)` and `W̄_{1,K} = L(K, r_c) + (v_q, z_q)`,
   - Layer 2:
     - `U_{2,K} + 2 * (wbar_p, sbar_p) = L(2 * t_a + 3, K)` and `Ū_{2,K} = L(2 * tbar_a - 1, K) + 2 * (wbar_p, sbar_p)`,
     - `W_{2,K} + 2 * (v_q, z_q) = L(K, 2 * u_c + 3)` and `W̄_{2,K} = L(K, 2 * r_c - 1) + 2 * (v_q, z_q)`.
2. **All 24 Universal Joint GCDs with `(wbar_p, sbar_p)`, `(v_q, z_q)` and `L(T, K)` / `L(K, R)`**:
   - Layer 0:
     `gcd(gcd(U_{0,K}), gcd(wbar_p, sbar_p)) = gcd(gcd(U_{0,K}), gcd(L(t_a + 1, K))) = gcd(gcd(t_a + 1, K), gcd(p, q + 1))`,
     `gcd(gcd(Ū_{0,K}), gcd(wbar_p, sbar_p)) = gcd(gcd(Ū_{0,K}), gcd(L(tbar_a - 1, K))) = gcd(gcd(tbar_a - 1, K), gcd(p, q + 1))`,
     `gcd(gcd(W_{0,K}), gcd(v_q, z_q)) = gcd(gcd(W_{0,K}), gcd(L(K, u_c + 1))) = gcd(gcd(K, u_c + 1), gcd(p - 1, q))`,
     `gcd(gcd(W̄_{0,K}), gcd(v_q, z_q)) = gcd(gcd(W̄_{0,K}), gcd(L(K, r_c - 1))) = gcd(gcd(K, r_c - 1), gcd(p - 1, q))`,
   - Layer 1:
     `gcd(gcd(U_{1,K}), gcd(wbar_p, sbar_p)) = gcd(gcd(U_{1,K}), gcd(L(t_a + 2, K))) = gcd(gcd(t_a + 2, K), gcd(p, q + 1))`,
     `gcd(gcd(Ū_{1,K}), gcd(wbar_p, sbar_p)) = gcd(gcd(Ū_{1,K}), gcd(L(tbar_a, K))) = gcd(gcd(tbar_a, K), gcd(p, q + 1))`,
     `gcd(gcd(W_{1,K}), gcd(v_q, z_q)) = gcd(gcd(W_{1,K}), gcd(L(K, u_c + 2))) = gcd(gcd(K, u_c + 2), gcd(p - 1, q))`,
     `gcd(gcd(W̄_{1,K}), gcd(v_q, z_q)) = gcd(gcd(W̄_{1,K}), gcd(L(K, r_c))) = gcd(gcd(K, r_c), gcd(p - 1, q))`,
   - Layer 2 (with automatic cancellation of `2`):
     `gcd(gcd(U_{2,K}), gcd(wbar_p, sbar_p)) = gcd(gcd(U_{2,K}), gcd(L(2 * t_a + 3, K))) = gcd(gcd(2 * t_a + 3, K), gcd(p, q + 1))`,
     `gcd(gcd(Ū_{2,K}), gcd(wbar_p, sbar_p)) = gcd(gcd(Ū_{2,K}), gcd(L(2 * tbar_a - 1, K))) = gcd(gcd(2 * tbar_a - 1, K), gcd(p, q + 1))`,
     `gcd(gcd(W_{2,K}), gcd(v_q, z_q)) = gcd(gcd(W_{2,K}), gcd(L(K, 2 * u_c + 3))) = gcd(gcd(K, 2 * u_c + 3), gcd(p - 1, q))`,
     `gcd(gcd(W̄_{2,K}), gcd(v_q, z_q)) = gcd(gcd(W̄_{2,K}), gcd(L(K, 2 * r_c - 1))) = gcd(gcd(K, 2 * r_c - 1), gcd(p - 1, q))`. -/
theorem three_layer_universal_shifted_complementary_remainder_decompositions_and_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let w_a := (P₂ * a) % Q₂
    let w_p := (P₂ * p) % Q₂
    let s_a := (P₃ * a) % Q₃
    let s_p := (P₃ * p) % Q₃
    let wbar_a := Q₂ - w_a
    let wbar_p := Q₂ - w_p
    let sbar_a := Q₃ - s_a
    let sbar_p := Q₃ - s_p
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let v_c := (Q₂ * c) % P₂
    let v_q := (Q₂ * q) % P₂
    let z_c := (Q₃ * c) % P₃
    let z_q := (Q₃ * q) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    q = c * d →
    -- 1. Universal (wbar_p, sbar_p)-shifted and (v_q, z_q)-shifted lattice decompositions
    (∀ K : ℕ,
      ((((w_a * b + K * P₂) + wbar_p = Q₂ * (t_a + 1) + P₂ * K ∧
         (s_a * b + K * P₃) + sbar_p = Q₃ * (t_a + 1) + P₃ * K) ∧
        (wbar_a * b + K * P₂ = (Q₂ * (tbar_a - 1) + P₂ * K) + wbar_p ∧
         sbar_a * b + K * P₃ = (Q₃ * (tbar_a - 1) + P₃ * K) + sbar_p)) ∧
       (((K * Q₂ + w_c * d) + v_q = Q₂ * K + P₂ * (u_c + 1) ∧
         (K * Q₃ + s_c * d) + z_q = Q₃ * K + P₃ * (u_c + 1)) ∧
        (K * Q₂ + v_c * d = (Q₂ * K + P₂ * (r_c - 1)) + v_q ∧
         K * Q₃ + z_c * d = (Q₃ * K + P₃ * (r_c - 1)) + z_q))) ∧
      (((((w_a * b + Q₂) + K * P₂) + wbar_p = Q₂ * (t_a + 2) + P₂ * K ∧
         ((s_a * b + Q₃) + K * P₃) + sbar_p = Q₃ * (t_a + 2) + P₃ * K) ∧
        ((wbar_a * b + Q₂) + K * P₂ = (Q₂ * tbar_a + P₂ * K) + wbar_p ∧
         (sbar_a * b + Q₃) + K * P₃ = (Q₃ * tbar_a + P₃ * K) + sbar_p)) ∧
       (((K * Q₂ + (w_c * d + P₂)) + v_q = Q₂ * K + P₂ * (u_c + 2) ∧
         (K * Q₃ + (s_c * d + P₃)) + z_q = Q₃ * K + P₃ * (u_c + 2)) ∧
        (K * Q₂ + (v_c * d + P₂) = (Q₂ * K + P₂ * r_c) + v_q ∧
         K * Q₃ + (z_c * d + P₃) = (Q₃ * K + P₃ * r_c) + z_q))) ∧
      (((((2 * w_a * b + Q₂) + K * P₂) + 2 * wbar_p = Q₂ * (2 * t_a + 3) + P₂ * K ∧
         ((2 * s_a * b + Q₃) + K * P₃) + 2 * sbar_p = Q₃ * (2 * t_a + 3) + P₃ * K) ∧
        ((2 * wbar_a * b + Q₂) + K * P₂ = (Q₂ * (2 * tbar_a - 1) + P₂ * K) + 2 * wbar_p ∧
         (2 * sbar_a * b + Q₃) + K * P₃ = (Q₃ * (2 * tbar_a - 1) + P₃ * K) + 2 * sbar_p)) ∧
       (((K * Q₂ + (2 * w_c * d + P₂)) + 2 * v_q = Q₂ * K + P₂ * (2 * u_c + 3) ∧
         (K * Q₃ + (2 * s_c * d + P₃)) + 2 * z_q = Q₃ * K + P₃ * (2 * u_c + 3)) ∧
        (K * Q₂ + (2 * v_c * d + P₂) = (Q₂ * K + P₂ * (2 * r_c - 1)) + 2 * v_q ∧
         K * Q₃ + (2 * z_c * d + P₃) = (Q₃ * K + P₃ * (2 * r_c - 1)) + 2 * z_q)))) ∧
    -- 2. All 24 universal joint GCDs with (wbar_p, sbar_p), (v_q, z_q) and L(T, K) / L(K, R)
    (∀ K : ℕ,
      ((((Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃)) (Nat.gcd wbar_p sbar_p) =
            Nat.gcd (Nat.gcd (t_a + 1) K) (Nat.gcd p (q + 1)) ∧
          Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃))
            (Nat.gcd (Q₂ * (t_a + 1) + P₂ * K) (Q₃ * (t_a + 1) + P₃ * K)) =
            Nat.gcd (Nat.gcd (t_a + 1) K) (Nat.gcd p (q + 1))) ∧
         (Nat.gcd (Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃)) (Nat.gcd wbar_p sbar_p) =
            Nat.gcd (Nat.gcd (tbar_a - 1) K) (Nat.gcd p (q + 1)) ∧
          Nat.gcd (Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃))
            (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * K) (Q₃ * (tbar_a - 1) + P₃ * K)) =
            Nat.gcd (Nat.gcd (tbar_a - 1) K) (Nat.gcd p (q + 1)))) ∧
        ((Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d)) (Nat.gcd v_q z_q) =
            Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd (p - 1) q) ∧
          Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d))
            (Nat.gcd (Q₂ * K + P₂ * (u_c + 1)) (Q₃ * K + P₃ * (u_c + 1))) =
            Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd (p - 1) q)) ∧
         (Nat.gcd (Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d)) (Nat.gcd v_q z_q) =
            Nat.gcd (Nat.gcd K (r_c - 1)) (Nat.gcd (p - 1) q) ∧
          Nat.gcd (Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d))
            (Nat.gcd (Q₂ * K + P₂ * (r_c - 1)) (Q₃ * K + P₃ * (r_c - 1))) =
            Nat.gcd (Nat.gcd K (r_c - 1)) (Nat.gcd (p - 1) q)))) ∧
       (((Nat.gcd (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃)) (Nat.gcd wbar_p sbar_p) =
            Nat.gcd (Nat.gcd (t_a + 2) K) (Nat.gcd p (q + 1)) ∧
          Nat.gcd (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃))
            (Nat.gcd (Q₂ * (t_a + 2) + P₂ * K) (Q₃ * (t_a + 2) + P₃ * K)) =
            Nat.gcd (Nat.gcd (t_a + 2) K) (Nat.gcd p (q + 1))) ∧
         (Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃)) (Nat.gcd wbar_p sbar_p) =
            Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd p (q + 1)) ∧
          Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃))
            (Nat.gcd (Q₂ * tbar_a + P₂ * K) (Q₃ * tbar_a + P₃ * K)) =
            Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd p (q + 1)))) ∧
        ((Nat.gcd (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃))) (Nat.gcd v_q z_q) =
            Nat.gcd (Nat.gcd K (u_c + 2)) (Nat.gcd (p - 1) q) ∧
          Nat.gcd (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)))
            (Nat.gcd (Q₂ * K + P₂ * (u_c + 2)) (Q₃ * K + P₃ * (u_c + 2))) =
            Nat.gcd (Nat.gcd K (u_c + 2)) (Nat.gcd (p - 1) q)) ∧
         (Nat.gcd (Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃))) (Nat.gcd v_q z_q) =
            Nat.gcd (Nat.gcd K r_c) (Nat.gcd (p - 1) q) ∧
          Nat.gcd (Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃)))
            (Nat.gcd (Q₂ * K + P₂ * r_c) (Q₃ * K + P₃ * r_c)) =
            Nat.gcd (Nat.gcd K r_c) (Nat.gcd (p - 1) q))))) ∧
      (((Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃)) (Nat.gcd wbar_p sbar_p) =
           Nat.gcd (Nat.gcd (2 * t_a + 3) K) (Nat.gcd p (q + 1)) ∧
         Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃))
           (Nat.gcd (Q₂ * (2 * t_a + 3) + P₂ * K) (Q₃ * (2 * t_a + 3) + P₃ * K)) =
           Nat.gcd (Nat.gcd (2 * t_a + 3) K) (Nat.gcd p (q + 1))) ∧
        (Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃)) (Nat.gcd wbar_p sbar_p) =
           Nat.gcd (Nat.gcd (2 * tbar_a - 1) K) (Nat.gcd p (q + 1)) ∧
         Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃))
           (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * K) (Q₃ * (2 * tbar_a - 1) + P₃ * K)) =
           Nat.gcd (Nat.gcd (2 * tbar_a - 1) K) (Nat.gcd p (q + 1)))) ∧
       ((Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃))) (Nat.gcd v_q z_q) =
           Nat.gcd (Nat.gcd K (2 * u_c + 3)) (Nat.gcd (p - 1) q) ∧
         Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)))
           (Nat.gcd (Q₂ * K + P₂ * (2 * u_c + 3)) (Q₃ * K + P₃ * (2 * u_c + 3))) =
           Nat.gcd (Nat.gcd K (2 * u_c + 3)) (Nat.gcd (p - 1) q)) ∧
        (Nat.gcd (Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃))) (Nat.gcd v_q z_q) =
           Nat.gcd (Nat.gcd K (2 * r_c - 1)) (Nat.gcd (p - 1) q) ∧
         Nat.gcd (Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃)))
           (Nat.gcd (Q₂ * K + P₂ * (2 * r_c - 1)) (Q₃ * K + P₃ * (2 * r_c - 1))) =
           Nat.gcd (Nat.gcd K (2 * r_c - 1)) (Nat.gcd (p - 1) q))))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
        k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_wbarp : Nat.gcd wbar_p sbar_p = Nat.gcd p (q + 1) := h_sh.1.2.2.1.1.symm
  have h_gcd_vq : Nat.gcd v_q z_q = Nat.gcd (p - 1) q := h_sh.1.2.2.2.2.2.2.1.1.symm
  clear h_sh
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_tbar1 : (tbar_a - 1) + 1 = tbar_a := Nat.sub_add_cancel htbar_pos
  have h_rc1 : (r_c - 1) + 1 = r_c := Nat.sub_add_cancel hr_pos
  have h_2tbar1 : 2 * (tbar_a - 1) + 1 = 2 * tbar_a - 1 := by
    have h_eq : (2 * (tbar_a - 1) + 1) + 1 = 2 * tbar_a := by
      calc (2 * (tbar_a - 1) + 1) + 1 = 2 * ((tbar_a - 1) + 1) := by ring
        _ = 2 * tbar_a := by rw [h_tbar1]
    exact (Nat.add_sub_cancel (2 * (tbar_a - 1) + 1) 1).symm.trans (by rw [h_eq])
  have h_2rc1 : 2 * (r_c - 1) + 1 = 2 * r_c - 1 := by
    have h_eq : (2 * (r_c - 1) + 1) + 1 = 2 * r_c := by
      calc (2 * (r_c - 1) + 1) + 1 = 2 * ((r_c - 1) + 1) := by ring
        _ = 2 * r_c := by rw [h_rc1]
    exact (Nat.add_sub_cancel (2 * (r_c - 1) + 1) 1).symm.trans (by rw [h_eq])
  have h_284 := unshifted_cofactor_vectors_global_remainder_and_corner_edge_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u10_wbar_w : w_a * b + wbar_p = (t_a + 1) * Q₂ := h_284.1.1.1.2.1
  have h_u10_wbar_s : s_a * b + sbar_p = (t_a + 1) * Q₃ := h_284.1.1.1.2.2
  have h_u20_wbar_w : wbar_a * b = Q₂ * (tbar_a - 1) + wbar_p := h_284.1.1.2.1.1
  have h_u20_wbar_s : sbar_a * b = Q₃ * (tbar_a - 1) + sbar_p := h_284.1.1.2.1.2
  have h_w10_vq_w : w_c * d + v_q = (u_c + 1) * P₂ := h_284.1.2.1.2.1
  have h_w10_vq_s : s_c * d + z_q = (u_c + 1) * P₃ := h_284.1.2.1.2.2
  have h_w20_vq_w : v_c * d = P₂ * (r_c - 1) + v_q := h_284.1.2.2.1.1
  have h_w20_vq_s : z_c * d = P₃ * (r_c - 1) + z_q := h_284.1.2.2.1.2
  clear h_284
  have h_311 := three_layer_universal_shifted_wp_decompositions_and_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_odd_part2 := h_311.2.1
  clear h_311
  -- 1. Universal (wbar_p, sbar_p)-shifted and (v_q, z_q)-shifted lattice decompositions
  have h_part1 : ∀ K : ℕ,
      ((((w_a * b + K * P₂) + wbar_p = Q₂ * (t_a + 1) + P₂ * K ∧
         (s_a * b + K * P₃) + sbar_p = Q₃ * (t_a + 1) + P₃ * K) ∧
        (wbar_a * b + K * P₂ = (Q₂ * (tbar_a - 1) + P₂ * K) + wbar_p ∧
         sbar_a * b + K * P₃ = (Q₃ * (tbar_a - 1) + P₃ * K) + sbar_p)) ∧
       (((K * Q₂ + w_c * d) + v_q = Q₂ * K + P₂ * (u_c + 1) ∧
         (K * Q₃ + s_c * d) + z_q = Q₃ * K + P₃ * (u_c + 1)) ∧
        (K * Q₂ + v_c * d = (Q₂ * K + P₂ * (r_c - 1)) + v_q ∧
         K * Q₃ + z_c * d = (Q₃ * K + P₃ * (r_c - 1)) + z_q))) ∧
      (((((w_a * b + Q₂) + K * P₂) + wbar_p = Q₂ * (t_a + 2) + P₂ * K ∧
         ((s_a * b + Q₃) + K * P₃) + sbar_p = Q₃ * (t_a + 2) + P₃ * K) ∧
        ((wbar_a * b + Q₂) + K * P₂ = (Q₂ * tbar_a + P₂ * K) + wbar_p ∧
         (sbar_a * b + Q₃) + K * P₃ = (Q₃ * tbar_a + P₃ * K) + sbar_p)) ∧
       (((K * Q₂ + (w_c * d + P₂)) + v_q = Q₂ * K + P₂ * (u_c + 2) ∧
         (K * Q₃ + (s_c * d + P₃)) + z_q = Q₃ * K + P₃ * (u_c + 2)) ∧
        (K * Q₂ + (v_c * d + P₂) = (Q₂ * K + P₂ * r_c) + v_q ∧
         K * Q₃ + (z_c * d + P₃) = (Q₃ * K + P₃ * r_c) + z_q))) ∧
      (((((2 * w_a * b + Q₂) + K * P₂) + 2 * wbar_p = Q₂ * (2 * t_a + 3) + P₂ * K ∧
         ((2 * s_a * b + Q₃) + K * P₃) + 2 * sbar_p = Q₃ * (2 * t_a + 3) + P₃ * K) ∧
        ((2 * wbar_a * b + Q₂) + K * P₂ = (Q₂ * (2 * tbar_a - 1) + P₂ * K) + 2 * wbar_p ∧
         (2 * sbar_a * b + Q₃) + K * P₃ = (Q₃ * (2 * tbar_a - 1) + P₃ * K) + 2 * sbar_p)) ∧
       (((K * Q₂ + (2 * w_c * d + P₂)) + 2 * v_q = Q₂ * K + P₂ * (2 * u_c + 3) ∧
         (K * Q₃ + (2 * s_c * d + P₃)) + 2 * z_q = Q₃ * K + P₃ * (2 * u_c + 3)) ∧
        (K * Q₂ + (2 * v_c * d + P₂) = (Q₂ * K + P₂ * (2 * r_c - 1)) + 2 * v_q ∧
         K * Q₃ + (2 * z_c * d + P₃) = (Q₃ * K + P₃ * (2 * r_c - 1)) + 2 * z_q))) := by
    intro K
    refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩,
            ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩,
            ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩
    · calc (w_a * b + K * P₂) + wbar_p = (w_a * b + wbar_p) + K * P₂ := by ring
        _ = (t_a + 1) * Q₂ + K * P₂ := by rw [h_u10_wbar_w]
        _ = Q₂ * (t_a + 1) + P₂ * K := by ring
    · calc (s_a * b + K * P₃) + sbar_p = (s_a * b + sbar_p) + K * P₃ := by ring
        _ = (t_a + 1) * Q₃ + K * P₃ := by rw [h_u10_wbar_s]
        _ = Q₃ * (t_a + 1) + P₃ * K := by ring
    · rw [h_u20_wbar_w]; ring
    · rw [h_u20_wbar_s]; ring
    · calc (K * Q₂ + w_c * d) + v_q = K * Q₂ + (w_c * d + v_q) := by ring
        _ = K * Q₂ + (u_c + 1) * P₂ := by rw [h_w10_vq_w]
        _ = Q₂ * K + P₂ * (u_c + 1) := by ring
    · calc (K * Q₃ + s_c * d) + z_q = K * Q₃ + (s_c * d + z_q) := by ring
        _ = K * Q₃ + (u_c + 1) * P₃ := by rw [h_w10_vq_s]
        _ = Q₃ * K + P₃ * (u_c + 1) := by ring
    · rw [h_w20_vq_w]; ring
    · rw [h_w20_vq_s]; ring
    · calc ((w_a * b + Q₂) + K * P₂) + wbar_p = (w_a * b + wbar_p) + Q₂ + K * P₂ := by ring
        _ = (t_a + 1) * Q₂ + Q₂ + K * P₂ := by rw [h_u10_wbar_w]
        _ = Q₂ * (t_a + 2) + P₂ * K := by ring
    · calc ((s_a * b + Q₃) + K * P₃) + sbar_p = (s_a * b + sbar_p) + Q₃ + K * P₃ := by ring
        _ = (t_a + 1) * Q₃ + Q₃ + K * P₃ := by rw [h_u10_wbar_s]
        _ = Q₃ * (t_a + 2) + P₃ * K := by ring
    · calc (wbar_a * b + Q₂) + K * P₂
          = (Q₂ * ((tbar_a - 1) + 1) + P₂ * K) + wbar_p := by rw [h_u20_wbar_w]; ring
        _ = (Q₂ * tbar_a + P₂ * K) + wbar_p := by rw [h_tbar1]
    · calc (sbar_a * b + Q₃) + K * P₃
          = (Q₃ * ((tbar_a - 1) + 1) + P₃ * K) + sbar_p := by rw [h_u20_wbar_s]; ring
        _ = (Q₃ * tbar_a + P₃ * K) + sbar_p := by rw [h_tbar1]
    · calc (K * Q₂ + (w_c * d + P₂)) + v_q = K * Q₂ + (w_c * d + v_q) + P₂ := by ring
        _ = K * Q₂ + (u_c + 1) * P₂ + P₂ := by rw [h_w10_vq_w]
        _ = Q₂ * K + P₂ * (u_c + 2) := by ring
    · calc (K * Q₃ + (s_c * d + P₃)) + z_q = K * Q₃ + (s_c * d + z_q) + P₃ := by ring
        _ = K * Q₃ + (u_c + 1) * P₃ + P₃ := by rw [h_w10_vq_s]
        _ = Q₃ * K + P₃ * (u_c + 2) := by ring
    · calc K * Q₂ + (v_c * d + P₂)
          = (Q₂ * K + P₂ * ((r_c - 1) + 1)) + v_q := by rw [h_w20_vq_w]; ring
        _ = (Q₂ * K + P₂ * r_c) + v_q := by rw [h_rc1]
    · calc K * Q₃ + (z_c * d + P₃)
          = (Q₃ * K + P₃ * ((r_c - 1) + 1)) + z_q := by rw [h_w20_vq_s]; ring
        _ = (Q₃ * K + P₃ * r_c) + z_q := by rw [h_rc1]
    · calc ((2 * w_a * b + Q₂) + K * P₂) + 2 * wbar_p
          = 2 * (w_a * b + wbar_p) + Q₂ + K * P₂ := by ring
        _ = 2 * ((t_a + 1) * Q₂) + Q₂ + K * P₂ := by rw [h_u10_wbar_w]
        _ = Q₂ * (2 * t_a + 3) + P₂ * K := by ring
    · calc ((2 * s_a * b + Q₃) + K * P₃) + 2 * sbar_p
          = 2 * (s_a * b + sbar_p) + Q₃ + K * P₃ := by ring
        _ = 2 * ((t_a + 1) * Q₃) + Q₃ + K * P₃ := by rw [h_u10_wbar_s]
        _ = Q₃ * (2 * t_a + 3) + P₃ * K := by ring
    · calc (2 * wbar_a * b + Q₂) + K * P₂
          = 2 * (wbar_a * b) + Q₂ + K * P₂ := by ring
        _ = (Q₂ * (2 * (tbar_a - 1) + 1) + P₂ * K) + 2 * wbar_p := by rw [h_u20_wbar_w]; ring
        _ = (Q₂ * (2 * tbar_a - 1) + P₂ * K) + 2 * wbar_p := by rw [h_2tbar1]
    · calc (2 * sbar_a * b + Q₃) + K * P₃
          = 2 * (sbar_a * b) + Q₃ + K * P₃ := by ring
        _ = (Q₃ * (2 * (tbar_a - 1) + 1) + P₃ * K) + 2 * sbar_p := by rw [h_u20_wbar_s]; ring
        _ = (Q₃ * (2 * tbar_a - 1) + P₃ * K) + 2 * sbar_p := by rw [h_2tbar1]
    · calc (K * Q₂ + (2 * w_c * d + P₂)) + 2 * v_q
          = K * Q₂ + 2 * (w_c * d + v_q) + P₂ := by ring
        _ = K * Q₂ + 2 * ((u_c + 1) * P₂) + P₂ := by rw [h_w10_vq_w]
        _ = Q₂ * K + P₂ * (2 * u_c + 3) := by ring
    · calc (K * Q₃ + (2 * s_c * d + P₃)) + 2 * z_q
          = K * Q₃ + 2 * (s_c * d + z_q) + P₃ := by ring
        _ = K * Q₃ + 2 * ((u_c + 1) * P₃) + P₃ := by rw [h_w10_vq_s]
        _ = Q₃ * K + P₃ * (2 * u_c + 3) := by ring
    · calc K * Q₂ + (2 * v_c * d + P₂)
          = K * Q₂ + 2 * (v_c * d) + P₂ := by ring
        _ = (Q₂ * K + P₂ * (2 * (r_c - 1) + 1)) + 2 * v_q := by rw [h_w20_vq_w]; ring
        _ = (Q₂ * K + P₂ * (2 * r_c - 1)) + 2 * v_q := by rw [h_2rc1]
    · calc K * Q₃ + (2 * z_c * d + P₃)
          = K * Q₃ + 2 * (z_c * d) + P₃ := by ring
        _ = (Q₃ * K + P₃ * (2 * (r_c - 1) + 1)) + 2 * z_q := by rw [h_w20_vq_s]; ring
        _ = (Q₃ * K + P₃ * (2 * r_c - 1)) + 2 * z_q := by rw [h_2rc1]
  -- 2. All 24 universal joint GCDs with (wbar_p, sbar_p), (v_q, z_q) and L(T, K) / L(K, R)
  have h_gcd_sl2 : ∀ u v : ℕ,
      Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · have h1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          P₃ * (Q₂ * u + P₂ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) P₃
      have h2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          P₂ * (Q₃ * u + P₃ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) P₂
      have h_id_u : P₂ * (Q₃ * u + P₃ * v) + u = P₃ * (Q₂ * u + P₂ * v) := by
        calc P₂ * (Q₃ * u + P₃ * v) + u = (Q₃ * P₂ + 1) * u + P₂ * P₃ * v := by ring
          _ = (P₃ * Q₂) * u + P₂ * P₃ * v := by rw [← h_det3]
          _ = P₃ * (Q₂ * u + P₂ * v) := by ring
      have hu : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ u :=
        (Nat.dvd_add_right h2).mp (h_id_u.symm ▸ h1)
      have h3 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          Q₃ * (Q₂ * u + P₂ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) Q₃
      have h4 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          Q₂ * (Q₃ * u + P₃ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) Q₂
      have h_id_v : Q₃ * (Q₂ * u + P₂ * v) + v = Q₂ * (Q₃ * u + P₃ * v) := by
        calc Q₃ * (Q₂ * u + P₂ * v) + v = Q₂ * Q₃ * u + (Q₃ * P₂ + 1) * v := by ring
          _ = Q₂ * Q₃ * u + (P₃ * Q₂) * v := by rw [← h_det3]
          _ = Q₂ * (Q₃ * u + P₃ * v) := by ring
      have hv : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ v :=
        (Nat.dvd_add_right h3).mp (h_id_v.symm ▸ h4)
      exact Nat.dvd_gcd hu hv
    · exact Nat.dvd_gcd
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₂)
                 (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₂))
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₃)
                 (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₃))
  have h_pair_pos : ∀ V_w V_s R_w R_s u v : ℕ,
      V_w = (Q₂ * u + P₂ * v) + R_w → V_s = (Q₃ * u + P₃ * v) + R_s →
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) = Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) ∧
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) := by
    intro V_w V_s R_w R_s u v hw hs
    have h1 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left R_w R_s))).mp
            (hw ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right R_w R_s))).mp
            (hs ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · rw [hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left R_w R_s))
        · rw [hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right R_w R_s))
    have h2 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ?_ ?_)
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))).mp
            (hw ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))).mp
            (hs ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_left _ _)
        · rw [hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left R_w R_s))
        · rw [hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right R_w R_s))
    rw [h1, h2, h_gcd_sl2 u v]
    exact ⟨rfl, rfl⟩
  have h_pair_neg : ∀ V_w V_s R_w R_s u v : ℕ,
      V_w + R_w = Q₂ * u + P₂ * v → V_s + R_s = Q₃ * u + P₃ * v →
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) = Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) ∧
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) := by
    intro V_w V_s R_w R_s u v hw hs
    have h1 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · rw [← hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left R_w R_s))
        · rw [← hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right R_w R_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left R_w R_s))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right R_w R_s))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have h2 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ?_ ?_)
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_left _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left R_w R_s))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right R_w R_s))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    rw [h1, h2, h_gcd_sl2 u v]
    exact ⟨rfl, rfl⟩
  have h_2pair_pos : ∀ V_w V_s R_w R_s u v : ℕ,
      V_w = (Q₂ * u + P₂ * v) + 2 * R_w → V_s = (Q₃ * u + P₃ * v) + 2 * R_s →
      Nat.Coprime 2 (Nat.gcd V_w V_s) → Nat.Coprime 2 (Nat.gcd u v) →
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) = Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) ∧
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) := by
    intro V_w V_s R_w R_s u v hw hs h_odd_V h_odd_uv
    have h_odd_L : Nat.Coprime 2 (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) := by
      rw [h_gcd_sl2 u v]; exact h_odd_uv
    have h1 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      rw [Nat.gcd_comm (Nat.gcd V_w V_s) (Nat.gcd R_w R_s),
          ← h_odd_V.gcd_mul_left_cancel (Nat.gcd R_w R_s),
          Nat.gcd_comm (2 * Nat.gcd R_w R_s) _,
          Nat.gcd_comm (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s),
          ← h_odd_L.gcd_mul_left_cancel (Nat.gcd R_w R_s),
          Nat.gcd_comm (2 * Nat.gcd R_w R_s) _,
          ← Nat.gcd_mul_left 2 R_w R_s]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * R_w) (2 * R_s)))).mp
            (hw ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * R_w) (2 * R_s)))).mp
            (hs ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · rw [hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * R_w) (2 * R_s)))
        · rw [hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * R_w) (2 * R_s)))
    have h2 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      rw [Nat.gcd_comm (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s),
          ← h_odd_L.gcd_mul_left_cancel (Nat.gcd R_w R_s),
          Nat.gcd_comm (2 * Nat.gcd R_w R_s) _,
          ← Nat.gcd_mul_left 2 R_w R_s]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ?_ ?_)
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))).mp
            (hw ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))).mp
            (hs ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_left _ _)
        · rw [hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * R_w) (2 * R_s)))
        · rw [hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * R_w) (2 * R_s)))
    rw [h1, h2, h_gcd_sl2 u v]
    exact ⟨rfl, rfl⟩
  have h_2pair_neg : ∀ V_w V_s R_w R_s u v : ℕ,
      V_w + 2 * R_w = Q₂ * u + P₂ * v → V_s + 2 * R_s = Q₃ * u + P₃ * v →
      Nat.Coprime 2 (Nat.gcd V_w V_s) → Nat.Coprime 2 (Nat.gcd u v) →
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) = Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) ∧
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) := by
    intro V_w V_s R_w R_s u v hw hs h_odd_V h_odd_uv
    have h_odd_L : Nat.Coprime 2 (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) := by
      rw [h_gcd_sl2 u v]; exact h_odd_uv
    have h1 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      rw [Nat.gcd_comm (Nat.gcd V_w V_s) (Nat.gcd R_w R_s),
          ← h_odd_V.gcd_mul_left_cancel (Nat.gcd R_w R_s),
          Nat.gcd_comm (2 * Nat.gcd R_w R_s) _,
          Nat.gcd_comm (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s),
          ← h_odd_L.gcd_mul_left_cancel (Nat.gcd R_w R_s),
          Nat.gcd_comm (2 * Nat.gcd R_w R_s) _,
          ← Nat.gcd_mul_left 2 R_w R_s]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · rw [← hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * R_w) (2 * R_s)))
        · rw [← hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * R_w) (2 * R_s)))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * R_w) (2 * R_s)))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * R_w) (2 * R_s)))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have h2 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      rw [Nat.gcd_comm (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s),
          ← h_odd_L.gcd_mul_left_cancel (Nat.gcd R_w R_s),
          Nat.gcd_comm (2 * Nat.gcd R_w R_s) _,
          ← Nat.gcd_mul_left 2 R_w R_s]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ?_ ?_)
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_left _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * R_w) (2 * R_s)))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * R_w) (2 * R_s)))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    rw [h1, h2, h_gcd_sl2 u v]
    exact ⟨rfl, rfl⟩
  have h_odd_K : ∀ m : ℕ, Nat.Coprime 2 (2 * m + 1) := by
    intro m
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hm : Nat.gcd 2 (2 * m + 1) ∣ 2 * m :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left 2 (2 * m + 1)) m
    exact (Nat.dvd_add_right hm).mp (Nat.gcd_dvd_right 2 (2 * m + 1))
  have h_odd_2ta3 : Nat.Coprime 2 (2 * t_a + 3) := by
    rw [show 2 * t_a + 3 = 2 * (t_a + 1) + 1 by ring]
    exact h_odd_K (t_a + 1)
  have h_odd_2tbar1 : Nat.Coprime 2 (2 * tbar_a - 1) := by
    rw [← h_2tbar1]
    exact h_odd_K (tbar_a - 1)
  have h_odd_2uc3 : Nat.Coprime 2 (2 * u_c + 3) := by
    rw [show 2 * u_c + 3 = 2 * (u_c + 1) + 1 by ring]
    exact h_odd_K (u_c + 1)
  have h_odd_2rc1 : Nat.Coprime 2 (2 * r_c - 1) := by
    rw [← h_2rc1]
    exact h_odd_K (r_c - 1)
  have h_part2 : ∀ K : ℕ,
      ((((Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃)) (Nat.gcd wbar_p sbar_p) =
            Nat.gcd (Nat.gcd (t_a + 1) K) (Nat.gcd p (q + 1)) ∧
          Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃))
            (Nat.gcd (Q₂ * (t_a + 1) + P₂ * K) (Q₃ * (t_a + 1) + P₃ * K)) =
            Nat.gcd (Nat.gcd (t_a + 1) K) (Nat.gcd p (q + 1))) ∧
         (Nat.gcd (Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃)) (Nat.gcd wbar_p sbar_p) =
            Nat.gcd (Nat.gcd (tbar_a - 1) K) (Nat.gcd p (q + 1)) ∧
          Nat.gcd (Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃))
            (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * K) (Q₃ * (tbar_a - 1) + P₃ * K)) =
            Nat.gcd (Nat.gcd (tbar_a - 1) K) (Nat.gcd p (q + 1)))) ∧
        ((Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d)) (Nat.gcd v_q z_q) =
            Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd (p - 1) q) ∧
          Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d))
            (Nat.gcd (Q₂ * K + P₂ * (u_c + 1)) (Q₃ * K + P₃ * (u_c + 1))) =
            Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd (p - 1) q)) ∧
         (Nat.gcd (Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d)) (Nat.gcd v_q z_q) =
            Nat.gcd (Nat.gcd K (r_c - 1)) (Nat.gcd (p - 1) q) ∧
          Nat.gcd (Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d))
            (Nat.gcd (Q₂ * K + P₂ * (r_c - 1)) (Q₃ * K + P₃ * (r_c - 1))) =
            Nat.gcd (Nat.gcd K (r_c - 1)) (Nat.gcd (p - 1) q)))) ∧
       (((Nat.gcd (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃)) (Nat.gcd wbar_p sbar_p) =
            Nat.gcd (Nat.gcd (t_a + 2) K) (Nat.gcd p (q + 1)) ∧
          Nat.gcd (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃))
            (Nat.gcd (Q₂ * (t_a + 2) + P₂ * K) (Q₃ * (t_a + 2) + P₃ * K)) =
            Nat.gcd (Nat.gcd (t_a + 2) K) (Nat.gcd p (q + 1))) ∧
         (Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃)) (Nat.gcd wbar_p sbar_p) =
            Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd p (q + 1)) ∧
          Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃))
            (Nat.gcd (Q₂ * tbar_a + P₂ * K) (Q₃ * tbar_a + P₃ * K)) =
            Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd p (q + 1)))) ∧
        ((Nat.gcd (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃))) (Nat.gcd v_q z_q) =
            Nat.gcd (Nat.gcd K (u_c + 2)) (Nat.gcd (p - 1) q) ∧
          Nat.gcd (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)))
            (Nat.gcd (Q₂ * K + P₂ * (u_c + 2)) (Q₃ * K + P₃ * (u_c + 2))) =
            Nat.gcd (Nat.gcd K (u_c + 2)) (Nat.gcd (p - 1) q)) ∧
         (Nat.gcd (Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃))) (Nat.gcd v_q z_q) =
            Nat.gcd (Nat.gcd K r_c) (Nat.gcd (p - 1) q) ∧
          Nat.gcd (Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃)))
            (Nat.gcd (Q₂ * K + P₂ * r_c) (Q₃ * K + P₃ * r_c)) =
            Nat.gcd (Nat.gcd K r_c) (Nat.gcd (p - 1) q))))) ∧
      (((Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃)) (Nat.gcd wbar_p sbar_p) =
           Nat.gcd (Nat.gcd (2 * t_a + 3) K) (Nat.gcd p (q + 1)) ∧
         Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃))
           (Nat.gcd (Q₂ * (2 * t_a + 3) + P₂ * K) (Q₃ * (2 * t_a + 3) + P₃ * K)) =
           Nat.gcd (Nat.gcd (2 * t_a + 3) K) (Nat.gcd p (q + 1))) ∧
        (Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃)) (Nat.gcd wbar_p sbar_p) =
           Nat.gcd (Nat.gcd (2 * tbar_a - 1) K) (Nat.gcd p (q + 1)) ∧
         Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃))
           (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * K) (Q₃ * (2 * tbar_a - 1) + P₃ * K)) =
           Nat.gcd (Nat.gcd (2 * tbar_a - 1) K) (Nat.gcd p (q + 1)))) ∧
       ((Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃))) (Nat.gcd v_q z_q) =
           Nat.gcd (Nat.gcd K (2 * u_c + 3)) (Nat.gcd (p - 1) q) ∧
         Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)))
           (Nat.gcd (Q₂ * K + P₂ * (2 * u_c + 3)) (Q₃ * K + P₃ * (2 * u_c + 3))) =
           Nat.gcd (Nat.gcd K (2 * u_c + 3)) (Nat.gcd (p - 1) q)) ∧
        (Nat.gcd (Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃))) (Nat.gcd v_q z_q) =
           Nat.gcd (Nat.gcd K (2 * r_c - 1)) (Nat.gcd (p - 1) q) ∧
         Nat.gcd (Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃)))
           (Nat.gcd (Q₂ * K + P₂ * (2 * r_c - 1)) (Q₃ * K + P₃ * (2 * r_c - 1))) =
           Nat.gcd (Nat.gcd K (2 * r_c - 1)) (Nat.gcd (p - 1) q)))) := by
    intro K
    refine ⟨⟨⟨⟨by rw [← h_gcd_wbarp]; exact h_pair_neg _ _ wbar_p sbar_p (t_a + 1) K (h_part1 K).1.1.1.1 (h_part1 K).1.1.1.2,
               by rw [← h_gcd_wbarp]; exact h_pair_pos _ _ wbar_p sbar_p (tbar_a - 1) K (h_part1 K).1.1.2.1 (h_part1 K).1.1.2.2⟩,
              ⟨by rw [← h_gcd_vq]; exact h_pair_neg _ _ v_q z_q K (u_c + 1) (h_part1 K).1.2.1.1 (h_part1 K).1.2.1.2,
               by rw [← h_gcd_vq]; exact h_pair_pos _ _ v_q z_q K (r_c - 1) (h_part1 K).1.2.2.1 (h_part1 K).1.2.2.2⟩⟩,
             ⟨⟨by rw [← h_gcd_wbarp]; exact h_pair_neg _ _ wbar_p sbar_p (t_a + 2) K (h_part1 K).2.1.1.1.1 (h_part1 K).2.1.1.1.2,
               by rw [← h_gcd_wbarp]; exact h_pair_pos _ _ wbar_p sbar_p tbar_a K (h_part1 K).2.1.1.2.1 (h_part1 K).2.1.1.2.2⟩,
              ⟨by rw [← h_gcd_vq]; exact h_pair_neg _ _ v_q z_q K (u_c + 2) (h_part1 K).2.1.2.1.1 (h_part1 K).2.1.2.1.2,
               by rw [← h_gcd_vq]; exact h_pair_pos _ _ v_q z_q K r_c (h_part1 K).2.1.2.2.1 (h_part1 K).2.1.2.2.2⟩⟩⟩,
            ⟨⟨by rw [← h_gcd_wbarp]
                 exact h_2pair_neg _ _ wbar_p sbar_p (2 * t_a + 3) K (h_part1 K).2.2.1.1.1 (h_part1 K).2.2.1.1.2
                   (h_odd_part2 K).1.1 (h_odd_2ta3.coprime_dvd_right (Nat.gcd_dvd_left _ _)),
              by rw [← h_gcd_wbarp]
                 exact h_2pair_pos _ _ wbar_p sbar_p (2 * tbar_a - 1) K (h_part1 K).2.2.1.2.1 (h_part1 K).2.2.1.2.2
                   (h_odd_part2 K).1.2 (h_odd_2tbar1.coprime_dvd_right (Nat.gcd_dvd_left _ _))⟩,
             ⟨by rw [← h_gcd_vq]
                 exact h_2pair_neg _ _ v_q z_q K (2 * u_c + 3) (h_part1 K).2.2.2.1.1 (h_part1 K).2.2.2.1.2
                   (h_odd_part2 K).2.1 (h_odd_2uc3.coprime_dvd_right (Nat.gcd_dvd_right _ _)),
              by rw [← h_gcd_vq]
                 exact h_2pair_pos _ _ v_q z_q K (2 * r_c - 1) (h_part1 K).2.2.2.2.1 (h_part1 K).2.2.2.2.2
                   (h_odd_part2 K).2.2 (h_odd_2rc1.coprime_dvd_right (Nat.gcd_dvd_right _ _))⟩⟩⟩
  exact ⟨h_part1, h_part2⟩

/-- **Three-Layer Universal Cross-Complementary and Combined Remainder GCDs (Theorem 313)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, `q = ⌊α * p⌋₊ = c * d`, and every `K : ℕ`:
1. **Universal Cross-Complementary `(v_q, z_q)`-Shifts of `U` and `(wbar_p, sbar_p)`-Shifts of `W` (Layers 0 and 1)**:
   - Layer 0:
     - `U_{0,K} + (v_q, z_q) = L(t_a, K + 1)` and `Ū_{0,K+1} = L(tbar_a, K) + (v_q, z_q)`,
     - `W_{0,K} + (wbar_p, sbar_p) = L(K + 1, u_c)` and `W̄_{0,K+1} = L(K, r_c) + (wbar_p, sbar_p)`,
   - Layer 1:
     - `U_{1,K} + (v_q, z_q) = L(t_a + 1, K + 1)` and `Ū_{1,K+1} = L(tbar_a + 1, K) + (v_q, z_q)`,
     - `W_{1,K} + (wbar_p, sbar_p) = L(K + 1, u_c + 1)` and `W̄_{1,K+1} = L(K, r_c + 1) + (wbar_p, sbar_p)`.
2. **All 16 Universal Cross-Complementary Joint GCDs in Layers 0 and 1**:
   - Layer 0:
     `gcd(gcd(U_{0,K}), gcd(v_q, z_q)) = gcd(gcd(U_{0,K}), gcd(L(t_a, K + 1))) = gcd(gcd(t_a, K + 1), gcd(p - 1, q))`,
     `gcd(gcd(Ū_{0,K+1}), gcd(v_q, z_q)) = gcd(gcd(Ū_{0,K+1}), gcd(L(tbar_a, K))) = gcd(gcd(tbar_a, K), gcd(p - 1, q))`,
     `gcd(gcd(W_{0,K}), gcd(wbar_p, sbar_p)) = gcd(gcd(W_{0,K}), gcd(L(K + 1, u_c))) = gcd(gcd(K + 1, u_c), gcd(p, q + 1))`,
     `gcd(gcd(W̄_{0,K+1}), gcd(wbar_p, sbar_p)) = gcd(gcd(W̄_{0,K+1}), gcd(L(K, r_c))) = gcd(gcd(K, r_c), gcd(p, q + 1))`,
   - Layer 1:
     `gcd(gcd(U_{1,K}), gcd(v_q, z_q)) = gcd(gcd(U_{1,K}), gcd(L(t_a + 1, K + 1))) = gcd(gcd(t_a + 1, K + 1), gcd(p - 1, q))`,
     `gcd(gcd(Ū_{1,K+1}), gcd(v_q, z_q)) = gcd(gcd(Ū_{1,K+1}), gcd(L(tbar_a + 1, K))) = gcd(gcd(tbar_a + 1, K), gcd(p - 1, q))`,
     `gcd(gcd(W_{1,K}), gcd(wbar_p, sbar_p)) = gcd(gcd(W_{1,K}), gcd(L(K + 1, u_c + 1))) = gcd(gcd(K + 1, u_c + 1), gcd(p, q + 1))`,
     `gcd(gcd(W̄_{1,K+1}), gcd(wbar_p, sbar_p)) = gcd(gcd(W̄_{1,K+1}), gcd(L(K, r_c + 1))) = gcd(gcd(K, r_c + 1), gcd(p, q + 1))`.
3. **Universal Combined Remainder `(wbar_p + v_q, sbar_p + z_q)`-Shifts and Joint GCDs across Layers 0, 1, and 2**:
   - Layer 0 (`2 * V` shifts with automatic cancellation of `2`):
     - `2 * U_{0,K} + G₄ = L(2 * t_a + 1, 2 * K + 1)` and `2 * Ū_{0,K+1} = L(2 * tbar_a - 1, 2 * K + 1) + G₄`,
     - `2 * W_{0,K} + G₄ = L(2 * K + 1, 2 * u_c + 1)` and `2 * W̄_{0,K+1} = L(2 * K + 1, 2 * r_c - 1) + G₄`,
     - `gcd(gcd(U_{0,K}), gcd(G₄)) = gcd(gcd(2 * t_a + 1, 2 * K + 1), gcd(2 * p - 1, 2 * q + 1))`,
     - `gcd(gcd(Ū_{0,K+1}), gcd(G₄)) = gcd(gcd(2 * tbar_a - 1, 2 * K + 1), gcd(2 * p - 1, 2 * q + 1))`,
     - `gcd(gcd(W_{0,K}), gcd(G₄)) = gcd(gcd(2 * K + 1, 2 * u_c + 1), gcd(2 * p - 1, 2 * q + 1))`,
     - `gcd(gcd(W̄_{0,K+1}), gcd(G₄)) = gcd(gcd(2 * K + 1, 2 * r_c - 1), gcd(2 * p - 1, 2 * q + 1))`,
   - Layer 1 (`2 * V` shifts with automatic cancellation of `2`):
     - `2 * U_{1,K} + G₄ = L(2 * t_a + 3, 2 * K + 1)` and `2 * Ū_{1,K+1} = L(2 * tbar_a + 1, 2 * K + 1) + G₄`,
     - `2 * W_{1,K} + G₄ = L(2 * K + 1, 2 * u_c + 3)` and `2 * W̄_{1,K+1} = L(2 * K + 1, 2 * r_c + 1) + G₄`,
     - `gcd(gcd(U_{1,K}), gcd(G₄)) = gcd(gcd(2 * t_a + 3, 2 * K + 1), gcd(2 * p - 1, 2 * q + 1))`,
     - `gcd(gcd(Ū_{1,K+1}), gcd(G₄)) = gcd(gcd(2 * tbar_a + 1, 2 * K + 1), gcd(2 * p - 1, 2 * q + 1))`,
     - `gcd(gcd(W_{1,K}), gcd(G₄)) = gcd(gcd(2 * K + 1, 2 * u_c + 3), gcd(2 * p - 1, 2 * q + 1))`,
     - `gcd(gcd(W̄_{1,K+1}), gcd(G₄)) = gcd(gcd(2 * K + 1, 2 * r_c + 1), gcd(2 * p - 1, 2 * q + 1))`,
   - Layer 2 (undoubled `V` shifts):
     - `U_{2,K} + G₄ = L(2 * t_a + 2, K + 1)` and `Ū_{2,K+1} = L(2 * tbar_a, K) + G₄`,
     - `W_{2,K} + G₄ = L(K + 1, 2 * u_c + 2)` and `W̄_{2,K+1} = L(K, 2 * r_c) + G₄`,
     - `gcd(gcd(U_{2,K}), gcd(G₄)) = gcd(gcd(U_{2,K}), gcd(L(2 * t_a + 2, K + 1))) = gcd(gcd(2 * t_a + 2, K + 1), gcd(2 * p - 1, 2 * q + 1))`,
     - `gcd(gcd(Ū_{2,K+1}), gcd(G₄)) = gcd(gcd(Ū_{2,K+1}), gcd(L(2 * tbar_a, K))) = gcd(gcd(2 * tbar_a, K), gcd(2 * p - 1, 2 * q + 1))`,
     - `gcd(gcd(W_{2,K}), gcd(G₄)) = gcd(gcd(W_{2,K}), gcd(L(K + 1, 2 * u_c + 2))) = gcd(gcd(K + 1, 2 * u_c + 2), gcd(2 * p - 1, 2 * q + 1))`,
     - `gcd(gcd(W̄_{2,K+1}), gcd(G₄)) = gcd(gcd(W̄_{2,K+1}), gcd(L(K, 2 * r_c))) = gcd(gcd(K, 2 * r_c), gcd(2 * p - 1, 2 * q + 1))`. -/
theorem three_layer_universal_cross_complementary_and_combined_remainder_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let w_a := (P₂ * a) % Q₂
    let w_p := (P₂ * p) % Q₂
    let s_a := (P₃ * a) % Q₃
    let s_p := (P₃ * p) % Q₃
    let wbar_a := Q₂ - w_a
    let wbar_p := Q₂ - w_p
    let sbar_a := Q₃ - s_a
    let sbar_p := Q₃ - s_p
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let v_c := (Q₂ * c) % P₂
    let v_q := (Q₂ * q) % P₂
    let z_c := (Q₃ * c) % P₃
    let z_q := (Q₃ * q) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    q = c * d →
    -- 1. Universal cross-complementary (v_q, z_q)-shifts of U and (wbar_p, sbar_p)-shifts of W (Layers 0 and 1)
    (∀ K : ℕ,
      ((((w_a * b + K * P₂) + v_q = Q₂ * t_a + P₂ * (K + 1) ∧
         (s_a * b + K * P₃) + z_q = Q₃ * t_a + P₃ * (K + 1)) ∧
        (wbar_a * b + (K + 1) * P₂ = (Q₂ * tbar_a + P₂ * K) + v_q ∧
         sbar_a * b + (K + 1) * P₃ = (Q₃ * tbar_a + P₃ * K) + z_q)) ∧
       (((K * Q₂ + w_c * d) + wbar_p = Q₂ * (K + 1) + P₂ * u_c ∧
         (K * Q₃ + s_c * d) + sbar_p = Q₃ * (K + 1) + P₃ * u_c) ∧
        ((K + 1) * Q₂ + v_c * d = (Q₂ * K + P₂ * r_c) + wbar_p ∧
         (K + 1) * Q₃ + z_c * d = (Q₃ * K + P₃ * r_c) + sbar_p))) ∧
      (((((w_a * b + Q₂) + K * P₂) + v_q = Q₂ * (t_a + 1) + P₂ * (K + 1) ∧
         ((s_a * b + Q₃) + K * P₃) + z_q = Q₃ * (t_a + 1) + P₃ * (K + 1)) ∧
        ((wbar_a * b + Q₂) + (K + 1) * P₂ = (Q₂ * (tbar_a + 1) + P₂ * K) + v_q ∧
         (sbar_a * b + Q₃) + (K + 1) * P₃ = (Q₃ * (tbar_a + 1) + P₃ * K) + z_q)) ∧
       (((K * Q₂ + (w_c * d + P₂)) + wbar_p = Q₂ * (K + 1) + P₂ * (u_c + 1) ∧
         (K * Q₃ + (s_c * d + P₃)) + sbar_p = Q₃ * (K + 1) + P₃ * (u_c + 1)) ∧
        ((K + 1) * Q₂ + (v_c * d + P₂) = (Q₂ * K + P₂ * (r_c + 1)) + wbar_p ∧
         (K + 1) * Q₃ + (z_c * d + P₃) = (Q₃ * K + P₃ * (r_c + 1)) + sbar_p)))) ∧
    -- 2. All 16 universal cross-complementary joint GCDs in Layers 0 and 1
    (∀ K : ℕ,
      (((Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃)) (Nat.gcd v_q z_q) =
           Nat.gcd (Nat.gcd t_a (K + 1)) (Nat.gcd (p - 1) q) ∧
         Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃))
           (Nat.gcd (Q₂ * t_a + P₂ * (K + 1)) (Q₃ * t_a + P₃ * (K + 1))) =
           Nat.gcd (Nat.gcd t_a (K + 1)) (Nat.gcd (p - 1) q)) ∧
        (Nat.gcd (Nat.gcd (wbar_a * b + (K + 1) * P₂) (sbar_a * b + (K + 1) * P₃)) (Nat.gcd v_q z_q) =
           Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd (p - 1) q) ∧
         Nat.gcd (Nat.gcd (wbar_a * b + (K + 1) * P₂) (sbar_a * b + (K + 1) * P₃))
           (Nat.gcd (Q₂ * tbar_a + P₂ * K) (Q₃ * tbar_a + P₃ * K)) =
           Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd (p - 1) q))) ∧
       ((Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d)) (Nat.gcd wbar_p sbar_p) =
           Nat.gcd (Nat.gcd (K + 1) u_c) (Nat.gcd p (q + 1)) ∧
         Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d))
           (Nat.gcd (Q₂ * (K + 1) + P₂ * u_c) (Q₃ * (K + 1) + P₃ * u_c)) =
           Nat.gcd (Nat.gcd (K + 1) u_c) (Nat.gcd p (q + 1))) ∧
        (Nat.gcd (Nat.gcd ((K + 1) * Q₂ + v_c * d) ((K + 1) * Q₃ + z_c * d)) (Nat.gcd wbar_p sbar_p) =
           Nat.gcd (Nat.gcd K r_c) (Nat.gcd p (q + 1)) ∧
         Nat.gcd (Nat.gcd ((K + 1) * Q₂ + v_c * d) ((K + 1) * Q₃ + z_c * d))
           (Nat.gcd (Q₂ * K + P₂ * r_c) (Q₃ * K + P₃ * r_c)) =
           Nat.gcd (Nat.gcd K r_c) (Nat.gcd p (q + 1))))) ∧
      (((Nat.gcd (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃)) (Nat.gcd v_q z_q) =
           Nat.gcd (Nat.gcd (t_a + 1) (K + 1)) (Nat.gcd (p - 1) q) ∧
         Nat.gcd (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃))
           (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (K + 1)) (Q₃ * (t_a + 1) + P₃ * (K + 1))) =
           Nat.gcd (Nat.gcd (t_a + 1) (K + 1)) (Nat.gcd (p - 1) q)) ∧
        (Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + (K + 1) * P₂) ((sbar_a * b + Q₃) + (K + 1) * P₃)) (Nat.gcd v_q z_q) =
           Nat.gcd (Nat.gcd (tbar_a + 1) K) (Nat.gcd (p - 1) q) ∧
         Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + (K + 1) * P₂) ((sbar_a * b + Q₃) + (K + 1) * P₃))
           (Nat.gcd (Q₂ * (tbar_a + 1) + P₂ * K) (Q₃ * (tbar_a + 1) + P₃ * K)) =
           Nat.gcd (Nat.gcd (tbar_a + 1) K) (Nat.gcd (p - 1) q))) ∧
       ((Nat.gcd (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃))) (Nat.gcd wbar_p sbar_p) =
           Nat.gcd (Nat.gcd (K + 1) (u_c + 1)) (Nat.gcd p (q + 1)) ∧
         Nat.gcd (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)))
           (Nat.gcd (Q₂ * (K + 1) + P₂ * (u_c + 1)) (Q₃ * (K + 1) + P₃ * (u_c + 1))) =
           Nat.gcd (Nat.gcd (K + 1) (u_c + 1)) (Nat.gcd p (q + 1))) ∧
        (Nat.gcd (Nat.gcd ((K + 1) * Q₂ + (v_c * d + P₂)) ((K + 1) * Q₃ + (z_c * d + P₃))) (Nat.gcd wbar_p sbar_p) =
           Nat.gcd (Nat.gcd K (r_c + 1)) (Nat.gcd p (q + 1)) ∧
         Nat.gcd (Nat.gcd ((K + 1) * Q₂ + (v_c * d + P₂)) ((K + 1) * Q₃ + (z_c * d + P₃)))
           (Nat.gcd (Q₂ * K + P₂ * (r_c + 1)) (Q₃ * K + P₃ * (r_c + 1))) =
           Nat.gcd (Nat.gcd K (r_c + 1)) (Nat.gcd p (q + 1)))))) ∧
    -- 3. Universal combined remainder (wbar_p + v_q, sbar_p + z_q)-shifts and joint GCDs across Layers 0, 1, and 2
    ((∀ K : ℕ,
       ((((2 * (w_a * b + K * P₂) + (wbar_p + v_q) = Q₂ * (2 * t_a + 1) + P₂ * (2 * K + 1) ∧
           2 * (s_a * b + K * P₃) + (sbar_p + z_q) = Q₃ * (2 * t_a + 1) + P₃ * (2 * K + 1)) ∧
          (2 * (wbar_a * b + (K + 1) * P₂) = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * K + 1)) + (wbar_p + v_q) ∧
           2 * (sbar_a * b + (K + 1) * P₃) = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * K + 1)) + (sbar_p + z_q))) ∧
         ((2 * (K * Q₂ + w_c * d) + (wbar_p + v_q) = Q₂ * (2 * K + 1) + P₂ * (2 * u_c + 1) ∧
           2 * (K * Q₃ + s_c * d) + (sbar_p + z_q) = Q₃ * (2 * K + 1) + P₃ * (2 * u_c + 1)) ∧
          (2 * ((K + 1) * Q₂ + v_c * d) = (Q₂ * (2 * K + 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) ∧
           2 * ((K + 1) * Q₃ + z_c * d) = (Q₃ * (2 * K + 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q)))) ∧
        (((2 * ((w_a * b + Q₂) + K * P₂) + (wbar_p + v_q) = Q₂ * (2 * t_a + 3) + P₂ * (2 * K + 1) ∧
           2 * ((s_a * b + Q₃) + K * P₃) + (sbar_p + z_q) = Q₃ * (2 * t_a + 3) + P₃ * (2 * K + 1)) ∧
          (2 * ((wbar_a * b + Q₂) + (K + 1) * P₂) = (Q₂ * (2 * tbar_a + 1) + P₂ * (2 * K + 1)) + (wbar_p + v_q) ∧
           2 * ((sbar_a * b + Q₃) + (K + 1) * P₃) = (Q₃ * (2 * tbar_a + 1) + P₃ * (2 * K + 1)) + (sbar_p + z_q))) ∧
         ((2 * (K * Q₂ + (w_c * d + P₂)) + (wbar_p + v_q) = Q₂ * (2 * K + 1) + P₂ * (2 * u_c + 3) ∧
           2 * (K * Q₃ + (s_c * d + P₃)) + (sbar_p + z_q) = Q₃ * (2 * K + 1) + P₃ * (2 * u_c + 3)) ∧
          (2 * ((K + 1) * Q₂ + (v_c * d + P₂)) = (Q₂ * (2 * K + 1) + P₂ * (2 * r_c + 1)) + (wbar_p + v_q) ∧
           2 * ((K + 1) * Q₃ + (z_c * d + P₃)) = (Q₃ * (2 * K + 1) + P₃ * (2 * r_c + 1)) + (sbar_p + z_q))))) ∧
       (((((2 * w_a * b + Q₂) + K * P₂) + (wbar_p + v_q) = Q₂ * (2 * t_a + 2) + P₂ * (K + 1) ∧
          ((2 * s_a * b + Q₃) + K * P₃) + (sbar_p + z_q) = Q₃ * (2 * t_a + 2) + P₃ * (K + 1)) ∧
         ((2 * wbar_a * b + Q₂) + (K + 1) * P₂ = (Q₂ * (2 * tbar_a) + P₂ * K) + (wbar_p + v_q) ∧
          (2 * sbar_a * b + Q₃) + (K + 1) * P₃ = (Q₃ * (2 * tbar_a) + P₃ * K) + (sbar_p + z_q))) ∧
        (((K * Q₂ + (2 * w_c * d + P₂)) + (wbar_p + v_q) = Q₂ * (K + 1) + P₂ * (2 * u_c + 2) ∧
          (K * Q₃ + (2 * s_c * d + P₃)) + (sbar_p + z_q) = Q₃ * (K + 1) + P₃ * (2 * u_c + 2)) ∧
         ((K + 1) * Q₂ + (2 * v_c * d + P₂) = (Q₂ * K + P₂ * (2 * r_c)) + (wbar_p + v_q) ∧
          (K + 1) * Q₃ + (2 * z_c * d + P₃) = (Q₃ * K + P₃ * (2 * r_c)) + (sbar_p + z_q))))) ∧
     (∀ K : ℕ,
       ((((Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd (wbar_a * b + (K + 1) * P₂) (sbar_a * b + (K + 1) * P₃))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
          (Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * K + 1) (2 * u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd ((K + 1) * Q₂ + v_c * d) ((K + 1) * Q₃ + z_c * d))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * K + 1) (2 * r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)))) ∧
         ((Nat.gcd (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + (K + 1) * P₂) ((sbar_a * b + Q₃) + (K + 1) * P₃))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
          (Nat.gcd (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * K + 1) (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd ((K + 1) * Q₂ + (v_c * d + P₂)) ((K + 1) * Q₃ + (z_c * d + P₃)))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * K + 1) (2 * r_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))))) ∧
        (((Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * t_a + 2) (K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃))
             (Nat.gcd (Q₂ * (2 * t_a + 2) + P₂ * (K + 1)) (Q₃ * (2 * t_a + 2) + P₃ * (K + 1))) =
             Nat.gcd (Nat.gcd (2 * t_a + 2) (K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
          (Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + (K + 1) * P₂) ((2 * sbar_a * b + Q₃) + (K + 1) * P₃))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * tbar_a) K) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + (K + 1) * P₂) ((2 * sbar_a * b + Q₃) + (K + 1) * P₃))
             (Nat.gcd (Q₂ * (2 * tbar_a) + P₂ * K) (Q₃ * (2 * tbar_a) + P₃ * K)) =
             Nat.gcd (Nat.gcd (2 * tbar_a) K) (Nat.gcd (2 * p - 1) (2 * q + 1)))) ∧
         ((Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (K + 1) (2 * u_c + 2)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)))
             (Nat.gcd (Q₂ * (K + 1) + P₂ * (2 * u_c + 2)) (Q₃ * (K + 1) + P₃ * (2 * u_c + 2))) =
             Nat.gcd (Nat.gcd (K + 1) (2 * u_c + 2)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
          (Nat.gcd (Nat.gcd ((K + 1) * Q₂ + (2 * v_c * d + P₂)) ((K + 1) * Q₃ + (2 * z_c * d + P₃)))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd K (2 * r_c)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd ((K + 1) * Q₂ + (2 * v_c * d + P₂)) ((K + 1) * Q₃ + (2 * z_c * d + P₃)))
             (Nat.gcd (Q₂ * K + P₂ * (2 * r_c)) (Q₃ * K + P₃ * (2 * r_c))) =
             Nat.gcd (Nat.gcd K (2 * r_c)) (Nat.gcd (2 * p - 1) (2 * q + 1)))))))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
        k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have h_wbar_p : w_p + wbar_p = Q₂ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₂))
  have h_sbar_p : s_p + sbar_p = Q₃ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₃))
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_wbarp : Nat.gcd wbar_p sbar_p = Nat.gcd p (q + 1) := h_sh.1.2.2.1.1.symm
  have h_gcd_vq : Nat.gcd v_q z_q = Nat.gcd (p - 1) q := h_sh.1.2.2.2.2.2.2.1.1.symm
  clear h_sh
  have h_cgr := combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_comb : Nat.gcd (wbar_p + v_q) (sbar_p + z_q) = Nat.gcd (2 * p - 1) (2 * q + 1) :=
    h_cgr.1.2.1
  clear h_cgr
  have h_268 := shift_vector_sum_duality_and_unshifted_edge_sum_bridge_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_shift_sum_w : (wbar_p + v_q) + 2 * w_p = Q₂ + P₂ := h_268.1.1.1
  have h_shift_sum_s : (sbar_p + z_q) + 2 * s_p = Q₃ + P₃ := h_268.1.1.2
  have h_cop_2_comb : Nat.Coprime 2 (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := h_268.1.2.2.2.2.1
  clear h_268
  have h_vq_add : w_p + v_q = P₂ := by
    apply Nat.add_left_cancel (n := Q₂)
    calc Q₂ + (w_p + v_q)
        = (w_p + wbar_p) + (w_p + v_q) := by rw [← h_wbar_p]
      _ = (wbar_p + v_q) + 2 * w_p := by ring
      _ = Q₂ + P₂ := h_shift_sum_w
  have h_zq_add : s_p + z_q = P₃ := by
    apply Nat.add_left_cancel (n := Q₃)
    calc Q₃ + (s_p + z_q)
        = (s_p + sbar_p) + (s_p + z_q) := by rw [← h_sbar_p]
      _ = (sbar_p + z_q) + 2 * s_p := by ring
      _ = Q₃ + P₃ := h_shift_sum_s
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_tbar1 : (tbar_a - 1) + 1 = tbar_a := Nat.sub_add_cancel htbar_pos
  have h_rc1 : (r_c - 1) + 1 = r_c := Nat.sub_add_cancel hr_pos
  have h_2tbar1 : 2 * (tbar_a - 1) + 1 = 2 * tbar_a - 1 := by
    have h_eq : (2 * (tbar_a - 1) + 1) + 1 = 2 * tbar_a := by
      calc (2 * (tbar_a - 1) + 1) + 1 = 2 * ((tbar_a - 1) + 1) := by ring
        _ = 2 * tbar_a := by rw [h_tbar1]
    exact (Nat.add_sub_cancel (2 * (tbar_a - 1) + 1) 1).symm.trans (by rw [h_eq])
  have h_2rc1 : 2 * (r_c - 1) + 1 = 2 * r_c - 1 := by
    have h_eq : (2 * (r_c - 1) + 1) + 1 = 2 * r_c := by
      calc (2 * (r_c - 1) + 1) + 1 = 2 * ((r_c - 1) + 1) := by ring
        _ = 2 * r_c := by rw [h_rc1]
    exact (Nat.add_sub_cancel (2 * (r_c - 1) + 1) 1).symm.trans (by rw [h_eq])
  have h_284 := unshifted_cofactor_vectors_global_remainder_and_corner_edge_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u10_w : w_a * b = Q₂ * t_a + w_p := h_284.1.1.1.1.1
  have h_u10_s : s_a * b = Q₃ * t_a + s_p := h_284.1.1.1.1.2
  have h_u20_wbar_w : wbar_a * b = Q₂ * (tbar_a - 1) + wbar_p := h_284.1.1.2.1.1
  have h_u20_wbar_s : sbar_a * b = Q₃ * (tbar_a - 1) + sbar_p := h_284.1.1.2.1.2
  have h_u20_w : wbar_a * b + w_p = tbar_a * Q₂ := h_284.1.1.2.2.1
  have h_u20_s : sbar_a * b + s_p = tbar_a * Q₃ := h_284.1.1.2.2.2
  have h_w10_w : w_c * d = P₂ * u_c + w_p := h_284.1.2.1.1.1
  have h_w10_s : s_c * d = P₃ * u_c + s_p := h_284.1.2.1.1.2
  have h_w20_vq_w : v_c * d = P₂ * (r_c - 1) + v_q := h_284.1.2.2.1.1
  have h_w20_vq_s : z_c * d = P₃ * (r_c - 1) + z_q := h_284.1.2.2.1.2
  have h_w20_w : v_c * d + w_p = r_c * P₂ := h_284.1.2.2.2.1
  have h_w20_s : z_c * d + s_p = r_c * P₃ := h_284.1.2.2.2.2
  clear h_284
  have h_u21_wbar_w : wbar_a * b + Q₂ = Q₂ * tbar_a + wbar_p := by
    calc wbar_a * b + Q₂ = Q₂ * ((tbar_a - 1) + 1) + wbar_p := by rw [h_u20_wbar_w]; ring
      _ = Q₂ * tbar_a + wbar_p := by rw [h_tbar1]
  have h_u21_wbar_s : sbar_a * b + Q₃ = Q₃ * tbar_a + sbar_p := by
    calc sbar_a * b + Q₃ = Q₃ * ((tbar_a - 1) + 1) + sbar_p := by rw [h_u20_wbar_s]; ring
      _ = Q₃ * tbar_a + sbar_p := by rw [h_tbar1]
  have h_w21_vq_w : v_c * d + P₂ = P₂ * r_c + v_q := by
    calc v_c * d + P₂ = P₂ * ((r_c - 1) + 1) + v_q := by rw [h_w20_vq_w]; ring
      _ = P₂ * r_c + v_q := by rw [h_rc1]
  have h_w21_vq_s : z_c * d + P₃ = P₃ * r_c + z_q := by
    calc z_c * d + P₃ = P₃ * ((r_c - 1) + 1) + z_q := by rw [h_w20_vq_s]; ring
      _ = P₃ * r_c + z_q := by rw [h_rc1]
  -- 1. Universal cross-complementary (v_q, z_q)-shifts of U and (wbar_p, sbar_p)-shifts of W (Layers 0 and 1)
  have h_part1 : ∀ K : ℕ,
      ((((w_a * b + K * P₂) + v_q = Q₂ * t_a + P₂ * (K + 1) ∧
         (s_a * b + K * P₃) + z_q = Q₃ * t_a + P₃ * (K + 1)) ∧
        (wbar_a * b + (K + 1) * P₂ = (Q₂ * tbar_a + P₂ * K) + v_q ∧
         sbar_a * b + (K + 1) * P₃ = (Q₃ * tbar_a + P₃ * K) + z_q)) ∧
       (((K * Q₂ + w_c * d) + wbar_p = Q₂ * (K + 1) + P₂ * u_c ∧
         (K * Q₃ + s_c * d) + sbar_p = Q₃ * (K + 1) + P₃ * u_c) ∧
        ((K + 1) * Q₂ + v_c * d = (Q₂ * K + P₂ * r_c) + wbar_p ∧
         (K + 1) * Q₃ + z_c * d = (Q₃ * K + P₃ * r_c) + sbar_p))) ∧
      (((((w_a * b + Q₂) + K * P₂) + v_q = Q₂ * (t_a + 1) + P₂ * (K + 1) ∧
         ((s_a * b + Q₃) + K * P₃) + z_q = Q₃ * (t_a + 1) + P₃ * (K + 1)) ∧
        ((wbar_a * b + Q₂) + (K + 1) * P₂ = (Q₂ * (tbar_a + 1) + P₂ * K) + v_q ∧
         (sbar_a * b + Q₃) + (K + 1) * P₃ = (Q₃ * (tbar_a + 1) + P₃ * K) + z_q)) ∧
       (((K * Q₂ + (w_c * d + P₂)) + wbar_p = Q₂ * (K + 1) + P₂ * (u_c + 1) ∧
         (K * Q₃ + (s_c * d + P₃)) + sbar_p = Q₃ * (K + 1) + P₃ * (u_c + 1)) ∧
        ((K + 1) * Q₂ + (v_c * d + P₂) = (Q₂ * K + P₂ * (r_c + 1)) + wbar_p ∧
         (K + 1) * Q₃ + (z_c * d + P₃) = (Q₃ * K + P₃ * (r_c + 1)) + sbar_p))) := by
    intro K
    refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩,
            ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩
    · calc (w_a * b + K * P₂) + v_q = Q₂ * t_a + K * P₂ + (w_p + v_q) := by rw [h_u10_w]; ring
        _ = Q₂ * t_a + P₂ * (K + 1) := by rw [h_vq_add]; ring
    · calc (s_a * b + K * P₃) + z_q = Q₃ * t_a + K * P₃ + (s_p + z_q) := by rw [h_u10_s]; ring
        _ = Q₃ * t_a + P₃ * (K + 1) := by rw [h_zq_add]; ring
    · calc wbar_a * b + (K + 1) * P₂
          = (wbar_a * b + w_p) + K * P₂ + v_q := by rw [← h_vq_add]; ring
        _ = (Q₂ * tbar_a + P₂ * K) + v_q := by rw [h_u20_w]; ring
    · calc sbar_a * b + (K + 1) * P₃
          = (sbar_a * b + s_p) + K * P₃ + z_q := by rw [← h_zq_add]; ring
        _ = (Q₃ * tbar_a + P₃ * K) + z_q := by rw [h_u20_s]; ring
    · calc (K * Q₂ + w_c * d) + wbar_p
          = K * Q₂ + P₂ * u_c + (w_p + wbar_p) := by rw [h_w10_w]; ring
        _ = Q₂ * (K + 1) + P₂ * u_c := by rw [h_wbar_p]; ring
    · calc (K * Q₃ + s_c * d) + sbar_p
          = K * Q₃ + P₃ * u_c + (s_p + sbar_p) := by rw [h_w10_s]; ring
        _ = Q₃ * (K + 1) + P₃ * u_c := by rw [h_sbar_p]; ring
    · calc (K + 1) * Q₂ + v_c * d
          = K * Q₂ + (v_c * d + w_p) + wbar_p := by rw [← h_wbar_p]; ring
        _ = (Q₂ * K + P₂ * r_c) + wbar_p := by rw [h_w20_w]; ring
    · calc (K + 1) * Q₃ + z_c * d
          = K * Q₃ + (z_c * d + s_p) + sbar_p := by rw [← h_sbar_p]; ring
        _ = (Q₃ * K + P₃ * r_c) + sbar_p := by rw [h_w20_s]; ring
    · calc ((w_a * b + Q₂) + K * P₂) + v_q
          = Q₂ * (t_a + 1) + K * P₂ + (w_p + v_q) := by rw [h_u10_w]; ring
        _ = Q₂ * (t_a + 1) + P₂ * (K + 1) := by rw [h_vq_add]; ring
    · calc ((s_a * b + Q₃) + K * P₃) + z_q
          = Q₃ * (t_a + 1) + K * P₃ + (s_p + z_q) := by rw [h_u10_s]; ring
        _ = Q₃ * (t_a + 1) + P₃ * (K + 1) := by rw [h_zq_add]; ring
    · calc (wbar_a * b + Q₂) + (K + 1) * P₂
          = (wbar_a * b + w_p) + Q₂ + K * P₂ + v_q := by rw [← h_vq_add]; ring
        _ = (Q₂ * (tbar_a + 1) + P₂ * K) + v_q := by rw [h_u20_w]; ring
    · calc (sbar_a * b + Q₃) + (K + 1) * P₃
          = (sbar_a * b + s_p) + Q₃ + K * P₃ + z_q := by rw [← h_zq_add]; ring
        _ = (Q₃ * (tbar_a + 1) + P₃ * K) + z_q := by rw [h_u20_s]; ring
    · calc (K * Q₂ + (w_c * d + P₂)) + wbar_p
          = K * Q₂ + P₂ * (u_c + 1) + (w_p + wbar_p) := by rw [h_w10_w]; ring
        _ = Q₂ * (K + 1) + P₂ * (u_c + 1) := by rw [h_wbar_p]; ring
    · calc (K * Q₃ + (s_c * d + P₃)) + sbar_p
          = K * Q₃ + P₃ * (u_c + 1) + (s_p + sbar_p) := by rw [h_w10_s]; ring
        _ = Q₃ * (K + 1) + P₃ * (u_c + 1) := by rw [h_sbar_p]; ring
    · calc (K + 1) * Q₂ + (v_c * d + P₂)
          = K * Q₂ + (v_c * d + w_p) + P₂ + wbar_p := by rw [← h_wbar_p]; ring
        _ = (Q₂ * K + P₂ * (r_c + 1)) + wbar_p := by rw [h_w20_w]; ring
    · calc (K + 1) * Q₃ + (z_c * d + P₃)
          = K * Q₃ + (z_c * d + s_p) + P₃ + sbar_p := by rw [← h_sbar_p]; ring
        _ = (Q₃ * K + P₃ * (r_c + 1)) + sbar_p := by rw [h_w20_s]; ring
  -- 2. All 16 universal cross-complementary joint GCDs in Layers 0 and 1
  have h_gcd_sl2 : ∀ u v : ℕ,
      Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · have h1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          P₃ * (Q₂ * u + P₂ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) P₃
      have h2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          P₂ * (Q₃ * u + P₃ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) P₂
      have h_id_u : P₂ * (Q₃ * u + P₃ * v) + u = P₃ * (Q₂ * u + P₂ * v) := by
        calc P₂ * (Q₃ * u + P₃ * v) + u = (Q₃ * P₂ + 1) * u + P₂ * P₃ * v := by ring
          _ = (P₃ * Q₂) * u + P₂ * P₃ * v := by rw [← h_det3]
          _ = P₃ * (Q₂ * u + P₂ * v) := by ring
      have hu : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ u :=
        (Nat.dvd_add_right h2).mp (h_id_u.symm ▸ h1)
      have h3 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          Q₃ * (Q₂ * u + P₂ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) Q₃
      have h4 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          Q₂ * (Q₃ * u + P₃ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) Q₂
      have h_id_v : Q₃ * (Q₂ * u + P₂ * v) + v = Q₂ * (Q₃ * u + P₃ * v) := by
        calc Q₃ * (Q₂ * u + P₂ * v) + v = Q₂ * Q₃ * u + (Q₃ * P₂ + 1) * v := by ring
          _ = Q₂ * Q₃ * u + (P₃ * Q₂) * v := by rw [← h_det3]
          _ = Q₂ * (Q₃ * u + P₃ * v) := by ring
      have hv : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ v :=
        (Nat.dvd_add_right h3).mp (h_id_v.symm ▸ h4)
      exact Nat.dvd_gcd hu hv
    · exact Nat.dvd_gcd
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₂)
                 (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₂))
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₃)
                 (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₃))
  have h_pair_pos : ∀ V_w V_s R_w R_s u v : ℕ,
      V_w = (Q₂ * u + P₂ * v) + R_w → V_s = (Q₃ * u + P₃ * v) + R_s →
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) = Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) ∧
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) := by
    intro V_w V_s R_w R_s u v hw hs
    have h1 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left R_w R_s))).mp
            (hw ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right R_w R_s))).mp
            (hs ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · rw [hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left R_w R_s))
        · rw [hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right R_w R_s))
    have h2 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ?_ ?_)
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))).mp
            (hw ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))).mp
            (hs ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_left _ _)
        · rw [hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left R_w R_s))
        · rw [hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right R_w R_s))
    rw [h1, h2, h_gcd_sl2 u v]
    exact ⟨rfl, rfl⟩
  have h_pair_neg : ∀ V_w V_s R_w R_s u v : ℕ,
      V_w + R_w = Q₂ * u + P₂ * v → V_s + R_s = Q₃ * u + P₃ * v →
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) = Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) ∧
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) := by
    intro V_w V_s R_w R_s u v hw hs
    have h1 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · rw [← hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left R_w R_s))
        · rw [← hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right R_w R_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left R_w R_s))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right R_w R_s))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have h2 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ?_ ?_)
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_left _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left R_w R_s))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right R_w R_s))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    rw [h1, h2, h_gcd_sl2 u v]
    exact ⟨rfl, rfl⟩
  have h_part2 : ∀ K : ℕ,
      (((Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃)) (Nat.gcd v_q z_q) =
           Nat.gcd (Nat.gcd t_a (K + 1)) (Nat.gcd (p - 1) q) ∧
         Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃))
           (Nat.gcd (Q₂ * t_a + P₂ * (K + 1)) (Q₃ * t_a + P₃ * (K + 1))) =
           Nat.gcd (Nat.gcd t_a (K + 1)) (Nat.gcd (p - 1) q)) ∧
        (Nat.gcd (Nat.gcd (wbar_a * b + (K + 1) * P₂) (sbar_a * b + (K + 1) * P₃)) (Nat.gcd v_q z_q) =
           Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd (p - 1) q) ∧
         Nat.gcd (Nat.gcd (wbar_a * b + (K + 1) * P₂) (sbar_a * b + (K + 1) * P₃))
           (Nat.gcd (Q₂ * tbar_a + P₂ * K) (Q₃ * tbar_a + P₃ * K)) =
           Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd (p - 1) q))) ∧
       ((Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d)) (Nat.gcd wbar_p sbar_p) =
           Nat.gcd (Nat.gcd (K + 1) u_c) (Nat.gcd p (q + 1)) ∧
         Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d))
           (Nat.gcd (Q₂ * (K + 1) + P₂ * u_c) (Q₃ * (K + 1) + P₃ * u_c)) =
           Nat.gcd (Nat.gcd (K + 1) u_c) (Nat.gcd p (q + 1))) ∧
        (Nat.gcd (Nat.gcd ((K + 1) * Q₂ + v_c * d) ((K + 1) * Q₃ + z_c * d)) (Nat.gcd wbar_p sbar_p) =
           Nat.gcd (Nat.gcd K r_c) (Nat.gcd p (q + 1)) ∧
         Nat.gcd (Nat.gcd ((K + 1) * Q₂ + v_c * d) ((K + 1) * Q₃ + z_c * d))
           (Nat.gcd (Q₂ * K + P₂ * r_c) (Q₃ * K + P₃ * r_c)) =
           Nat.gcd (Nat.gcd K r_c) (Nat.gcd p (q + 1))))) ∧
      (((Nat.gcd (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃)) (Nat.gcd v_q z_q) =
           Nat.gcd (Nat.gcd (t_a + 1) (K + 1)) (Nat.gcd (p - 1) q) ∧
         Nat.gcd (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃))
           (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (K + 1)) (Q₃ * (t_a + 1) + P₃ * (K + 1))) =
           Nat.gcd (Nat.gcd (t_a + 1) (K + 1)) (Nat.gcd (p - 1) q)) ∧
        (Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + (K + 1) * P₂) ((sbar_a * b + Q₃) + (K + 1) * P₃)) (Nat.gcd v_q z_q) =
           Nat.gcd (Nat.gcd (tbar_a + 1) K) (Nat.gcd (p - 1) q) ∧
         Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + (K + 1) * P₂) ((sbar_a * b + Q₃) + (K + 1) * P₃))
           (Nat.gcd (Q₂ * (tbar_a + 1) + P₂ * K) (Q₃ * (tbar_a + 1) + P₃ * K)) =
           Nat.gcd (Nat.gcd (tbar_a + 1) K) (Nat.gcd (p - 1) q))) ∧
       ((Nat.gcd (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃))) (Nat.gcd wbar_p sbar_p) =
           Nat.gcd (Nat.gcd (K + 1) (u_c + 1)) (Nat.gcd p (q + 1)) ∧
         Nat.gcd (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)))
           (Nat.gcd (Q₂ * (K + 1) + P₂ * (u_c + 1)) (Q₃ * (K + 1) + P₃ * (u_c + 1))) =
           Nat.gcd (Nat.gcd (K + 1) (u_c + 1)) (Nat.gcd p (q + 1))) ∧
        (Nat.gcd (Nat.gcd ((K + 1) * Q₂ + (v_c * d + P₂)) ((K + 1) * Q₃ + (z_c * d + P₃))) (Nat.gcd wbar_p sbar_p) =
           Nat.gcd (Nat.gcd K (r_c + 1)) (Nat.gcd p (q + 1)) ∧
         Nat.gcd (Nat.gcd ((K + 1) * Q₂ + (v_c * d + P₂)) ((K + 1) * Q₃ + (z_c * d + P₃)))
           (Nat.gcd (Q₂ * K + P₂ * (r_c + 1)) (Q₃ * K + P₃ * (r_c + 1))) =
           Nat.gcd (Nat.gcd K (r_c + 1)) (Nat.gcd p (q + 1))))) := by
    intro K
    refine ⟨⟨⟨by rw [← h_gcd_vq]; exact h_pair_neg _ _ v_q z_q t_a (K + 1) (h_part1 K).1.1.1.1 (h_part1 K).1.1.1.2,
              by rw [← h_gcd_vq]; exact h_pair_pos _ _ v_q z_q tbar_a K (h_part1 K).1.1.2.1 (h_part1 K).1.1.2.2⟩,
             ⟨by rw [← h_gcd_wbarp]; exact h_pair_neg _ _ wbar_p sbar_p (K + 1) u_c (h_part1 K).1.2.1.1 (h_part1 K).1.2.1.2,
              by rw [← h_gcd_wbarp]; exact h_pair_pos _ _ wbar_p sbar_p K r_c (h_part1 K).1.2.2.1 (h_part1 K).1.2.2.2⟩⟩,
            ⟨⟨by rw [← h_gcd_vq]; exact h_pair_neg _ _ v_q z_q (t_a + 1) (K + 1) (h_part1 K).2.1.1.1 (h_part1 K).2.1.1.2,
              by rw [← h_gcd_vq]; exact h_pair_pos _ _ v_q z_q (tbar_a + 1) K (h_part1 K).2.1.2.1 (h_part1 K).2.1.2.2⟩,
             ⟨by rw [← h_gcd_wbarp]; exact h_pair_neg _ _ wbar_p sbar_p (K + 1) (u_c + 1) (h_part1 K).2.2.1.1 (h_part1 K).2.2.1.2,
              by rw [← h_gcd_wbarp]; exact h_pair_pos _ _ wbar_p sbar_p K (r_c + 1) (h_part1 K).2.2.2.1 (h_part1 K).2.2.2.2⟩⟩⟩
  -- 3. Universal combined remainder (wbar_p + v_q, sbar_p + z_q)-shifts and joint GCDs across Layers 0, 1, and 2
  have h_part3_1 : ∀ K : ℕ,
       ((((2 * (w_a * b + K * P₂) + (wbar_p + v_q) = Q₂ * (2 * t_a + 1) + P₂ * (2 * K + 1) ∧
           2 * (s_a * b + K * P₃) + (sbar_p + z_q) = Q₃ * (2 * t_a + 1) + P₃ * (2 * K + 1)) ∧
          (2 * (wbar_a * b + (K + 1) * P₂) = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * K + 1)) + (wbar_p + v_q) ∧
           2 * (sbar_a * b + (K + 1) * P₃) = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * K + 1)) + (sbar_p + z_q))) ∧
         ((2 * (K * Q₂ + w_c * d) + (wbar_p + v_q) = Q₂ * (2 * K + 1) + P₂ * (2 * u_c + 1) ∧
           2 * (K * Q₃ + s_c * d) + (sbar_p + z_q) = Q₃ * (2 * K + 1) + P₃ * (2 * u_c + 1)) ∧
          (2 * ((K + 1) * Q₂ + v_c * d) = (Q₂ * (2 * K + 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) ∧
           2 * ((K + 1) * Q₃ + z_c * d) = (Q₃ * (2 * K + 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q)))) ∧
        (((2 * ((w_a * b + Q₂) + K * P₂) + (wbar_p + v_q) = Q₂ * (2 * t_a + 3) + P₂ * (2 * K + 1) ∧
           2 * ((s_a * b + Q₃) + K * P₃) + (sbar_p + z_q) = Q₃ * (2 * t_a + 3) + P₃ * (2 * K + 1)) ∧
          (2 * ((wbar_a * b + Q₂) + (K + 1) * P₂) = (Q₂ * (2 * tbar_a + 1) + P₂ * (2 * K + 1)) + (wbar_p + v_q) ∧
           2 * ((sbar_a * b + Q₃) + (K + 1) * P₃) = (Q₃ * (2 * tbar_a + 1) + P₃ * (2 * K + 1)) + (sbar_p + z_q))) ∧
         ((2 * (K * Q₂ + (w_c * d + P₂)) + (wbar_p + v_q) = Q₂ * (2 * K + 1) + P₂ * (2 * u_c + 3) ∧
           2 * (K * Q₃ + (s_c * d + P₃)) + (sbar_p + z_q) = Q₃ * (2 * K + 1) + P₃ * (2 * u_c + 3)) ∧
          (2 * ((K + 1) * Q₂ + (v_c * d + P₂)) = (Q₂ * (2 * K + 1) + P₂ * (2 * r_c + 1)) + (wbar_p + v_q) ∧
           2 * ((K + 1) * Q₃ + (z_c * d + P₃)) = (Q₃ * (2 * K + 1) + P₃ * (2 * r_c + 1)) + (sbar_p + z_q))))) ∧
       (((((2 * w_a * b + Q₂) + K * P₂) + (wbar_p + v_q) = Q₂ * (2 * t_a + 2) + P₂ * (K + 1) ∧
          ((2 * s_a * b + Q₃) + K * P₃) + (sbar_p + z_q) = Q₃ * (2 * t_a + 2) + P₃ * (K + 1)) ∧
         ((2 * wbar_a * b + Q₂) + (K + 1) * P₂ = (Q₂ * (2 * tbar_a) + P₂ * K) + (wbar_p + v_q) ∧
          (2 * sbar_a * b + Q₃) + (K + 1) * P₃ = (Q₃ * (2 * tbar_a) + P₃ * K) + (sbar_p + z_q))) ∧
        (((K * Q₂ + (2 * w_c * d + P₂)) + (wbar_p + v_q) = Q₂ * (K + 1) + P₂ * (2 * u_c + 2) ∧
          (K * Q₃ + (2 * s_c * d + P₃)) + (sbar_p + z_q) = Q₃ * (K + 1) + P₃ * (2 * u_c + 2)) ∧
         ((K + 1) * Q₂ + (2 * v_c * d + P₂) = (Q₂ * K + P₂ * (2 * r_c)) + (wbar_p + v_q) ∧
          (K + 1) * Q₃ + (2 * z_c * d + P₃) = (Q₃ * K + P₃ * (2 * r_c)) + (sbar_p + z_q)))) := by
    intro K
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩,
             ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩,
            ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩⟩
    · calc 2 * (w_a * b + K * P₂) + (wbar_p + v_q)
          = 2 * Q₂ * t_a + 2 * K * P₂ + ((wbar_p + v_q) + 2 * w_p) := by rw [h_u10_w]; ring
        _ = Q₂ * (2 * t_a + 1) + P₂ * (2 * K + 1) := by rw [h_shift_sum_w]; ring
    · calc 2 * (s_a * b + K * P₃) + (sbar_p + z_q)
          = 2 * Q₃ * t_a + 2 * K * P₃ + ((sbar_p + z_q) + 2 * s_p) := by rw [h_u10_s]; ring
        _ = Q₃ * (2 * t_a + 1) + P₃ * (2 * K + 1) := by rw [h_shift_sum_s]; ring
    · calc 2 * (wbar_a * b + (K + 1) * P₂)
          = 2 * (wbar_a * b) + 2 * K * P₂ + P₂ + (w_p + v_q) := by rw [← h_vq_add]; ring
        _ = 2 * (Q₂ * (tbar_a - 1) + wbar_p) + 2 * K * P₂ + P₂ + (w_p + v_q) := by rw [h_u20_wbar_w]
        _ = Q₂ * (2 * (tbar_a - 1)) + (w_p + wbar_p) + P₂ * (2 * K + 1) + (wbar_p + v_q) := by ring
        _ = (Q₂ * (2 * (tbar_a - 1) + 1) + P₂ * (2 * K + 1)) + (wbar_p + v_q) := by rw [h_wbar_p]; ring
        _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * K + 1)) + (wbar_p + v_q) := by rw [h_2tbar1]
    · calc 2 * (sbar_a * b + (K + 1) * P₃)
          = 2 * (sbar_a * b) + 2 * K * P₃ + P₃ + (s_p + z_q) := by rw [← h_zq_add]; ring
        _ = 2 * (Q₃ * (tbar_a - 1) + sbar_p) + 2 * K * P₃ + P₃ + (s_p + z_q) := by rw [h_u20_wbar_s]
        _ = Q₃ * (2 * (tbar_a - 1)) + (s_p + sbar_p) + P₃ * (2 * K + 1) + (sbar_p + z_q) := by ring
        _ = (Q₃ * (2 * (tbar_a - 1) + 1) + P₃ * (2 * K + 1)) + (sbar_p + z_q) := by rw [h_sbar_p]; ring
        _ = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * K + 1)) + (sbar_p + z_q) := by rw [h_2tbar1]
    · calc 2 * (K * Q₂ + w_c * d) + (wbar_p + v_q)
          = 2 * K * Q₂ + 2 * P₂ * u_c + ((wbar_p + v_q) + 2 * w_p) := by rw [h_w10_w]; ring
        _ = Q₂ * (2 * K + 1) + P₂ * (2 * u_c + 1) := by rw [h_shift_sum_w]; ring
    · calc 2 * (K * Q₃ + s_c * d) + (sbar_p + z_q)
          = 2 * K * Q₃ + 2 * P₃ * u_c + ((sbar_p + z_q) + 2 * s_p) := by rw [h_w10_s]; ring
        _ = Q₃ * (2 * K + 1) + P₃ * (2 * u_c + 1) := by rw [h_shift_sum_s]; ring
    · calc 2 * ((K + 1) * Q₂ + v_c * d)
          = 2 * K * Q₂ + Q₂ + (w_p + wbar_p) + 2 * (v_c * d) := by rw [← h_wbar_p]; ring
        _ = 2 * K * Q₂ + Q₂ + (w_p + wbar_p) + 2 * (P₂ * (r_c - 1) + v_q) := by rw [h_w20_vq_w]
        _ = Q₂ * (2 * K + 1) + P₂ * (2 * (r_c - 1)) + (w_p + v_q) + (wbar_p + v_q) := by ring
        _ = (Q₂ * (2 * K + 1) + P₂ * (2 * (r_c - 1) + 1)) + (wbar_p + v_q) := by rw [h_vq_add]; ring
        _ = (Q₂ * (2 * K + 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) := by rw [h_2rc1]
    · calc 2 * ((K + 1) * Q₃ + z_c * d)
          = 2 * K * Q₃ + Q₃ + (s_p + sbar_p) + 2 * (z_c * d) := by rw [← h_sbar_p]; ring
        _ = 2 * K * Q₃ + Q₃ + (s_p + sbar_p) + 2 * (P₃ * (r_c - 1) + z_q) := by rw [h_w20_vq_s]
        _ = Q₃ * (2 * K + 1) + P₃ * (2 * (r_c - 1)) + (s_p + z_q) + (sbar_p + z_q) := by ring
        _ = (Q₃ * (2 * K + 1) + P₃ * (2 * (r_c - 1) + 1)) + (sbar_p + z_q) := by rw [h_zq_add]; ring
        _ = (Q₃ * (2 * K + 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q) := by rw [h_2rc1]
    · calc 2 * ((w_a * b + Q₂) + K * P₂) + (wbar_p + v_q)
          = 2 * Q₂ * (t_a + 1) + 2 * K * P₂ + ((wbar_p + v_q) + 2 * w_p) := by rw [h_u10_w]; ring
        _ = Q₂ * (2 * t_a + 3) + P₂ * (2 * K + 1) := by rw [h_shift_sum_w]; ring
    · calc 2 * ((s_a * b + Q₃) + K * P₃) + (sbar_p + z_q)
          = 2 * Q₃ * (t_a + 1) + 2 * K * P₃ + ((sbar_p + z_q) + 2 * s_p) := by rw [h_u10_s]; ring
        _ = Q₃ * (2 * t_a + 3) + P₃ * (2 * K + 1) := by rw [h_shift_sum_s]; ring
    · calc 2 * ((wbar_a * b + Q₂) + (K + 1) * P₂)
          = 2 * (wbar_a * b + Q₂) + 2 * K * P₂ + P₂ + (w_p + v_q) := by rw [← h_vq_add]; ring
        _ = 2 * (Q₂ * tbar_a + wbar_p) + 2 * K * P₂ + P₂ + (w_p + v_q) := by rw [h_u21_wbar_w]
        _ = Q₂ * (2 * tbar_a) + (w_p + wbar_p) + P₂ * (2 * K + 1) + (wbar_p + v_q) := by ring
        _ = (Q₂ * (2 * tbar_a + 1) + P₂ * (2 * K + 1)) + (wbar_p + v_q) := by rw [h_wbar_p]; ring
    · calc 2 * ((sbar_a * b + Q₃) + (K + 1) * P₃)
          = 2 * (sbar_a * b + Q₃) + 2 * K * P₃ + P₃ + (s_p + z_q) := by rw [← h_zq_add]; ring
        _ = 2 * (Q₃ * tbar_a + sbar_p) + 2 * K * P₃ + P₃ + (s_p + z_q) := by rw [h_u21_wbar_s]
        _ = Q₃ * (2 * tbar_a) + (s_p + sbar_p) + P₃ * (2 * K + 1) + (sbar_p + z_q) := by ring
        _ = (Q₃ * (2 * tbar_a + 1) + P₃ * (2 * K + 1)) + (sbar_p + z_q) := by rw [h_sbar_p]; ring
    · calc 2 * (K * Q₂ + (w_c * d + P₂)) + (wbar_p + v_q)
          = 2 * K * Q₂ + 2 * P₂ * (u_c + 1) + ((wbar_p + v_q) + 2 * w_p) := by rw [h_w10_w]; ring
        _ = Q₂ * (2 * K + 1) + P₂ * (2 * u_c + 3) := by rw [h_shift_sum_w]; ring
    · calc 2 * (K * Q₃ + (s_c * d + P₃)) + (sbar_p + z_q)
          = 2 * K * Q₃ + 2 * P₃ * (u_c + 1) + ((sbar_p + z_q) + 2 * s_p) := by rw [h_w10_s]; ring
        _ = Q₃ * (2 * K + 1) + P₃ * (2 * u_c + 3) := by rw [h_shift_sum_s]; ring
    · calc 2 * ((K + 1) * Q₂ + (v_c * d + P₂))
          = 2 * K * Q₂ + Q₂ + (w_p + wbar_p) + 2 * (v_c * d + P₂) := by rw [← h_wbar_p]; ring
        _ = 2 * K * Q₂ + Q₂ + (w_p + wbar_p) + 2 * (P₂ * r_c + v_q) := by rw [h_w21_vq_w]
        _ = Q₂ * (2 * K + 1) + P₂ * (2 * r_c) + (w_p + v_q) + (wbar_p + v_q) := by ring
        _ = (Q₂ * (2 * K + 1) + P₂ * (2 * r_c + 1)) + (wbar_p + v_q) := by rw [h_vq_add]; ring
    · calc 2 * ((K + 1) * Q₃ + (z_c * d + P₃))
          = 2 * K * Q₃ + Q₃ + (s_p + sbar_p) + 2 * (z_c * d + P₃) := by rw [← h_sbar_p]; ring
        _ = 2 * K * Q₃ + Q₃ + (s_p + sbar_p) + 2 * (P₃ * r_c + z_q) := by rw [h_w21_vq_s]
        _ = Q₃ * (2 * K + 1) + P₃ * (2 * r_c) + (s_p + z_q) + (sbar_p + z_q) := by ring
        _ = (Q₃ * (2 * K + 1) + P₃ * (2 * r_c + 1)) + (sbar_p + z_q) := by rw [h_zq_add]; ring
    · calc ((2 * w_a * b + Q₂) + K * P₂) + (wbar_p + v_q)
          = 2 * (w_a * b) + Q₂ + K * P₂ + (wbar_p + v_q) := by ring
        _ = Q₂ * (2 * t_a + 1) + K * P₂ + ((wbar_p + v_q) + 2 * w_p) := by rw [h_u10_w]; ring
        _ = Q₂ * (2 * t_a + 2) + P₂ * (K + 1) := by rw [h_shift_sum_w]; ring
    · calc ((2 * s_a * b + Q₃) + K * P₃) + (sbar_p + z_q)
          = 2 * (s_a * b) + Q₃ + K * P₃ + (sbar_p + z_q) := by ring
        _ = Q₃ * (2 * t_a + 1) + K * P₃ + ((sbar_p + z_q) + 2 * s_p) := by rw [h_u10_s]; ring
        _ = Q₃ * (2 * t_a + 2) + P₃ * (K + 1) := by rw [h_shift_sum_s]; ring
    · calc (2 * wbar_a * b + Q₂) + (K + 1) * P₂
          = (wbar_a * b + w_p) + (wbar_a * b + Q₂) + K * P₂ + v_q := by rw [← h_vq_add]; ring
        _ = (tbar_a * Q₂) + (Q₂ * tbar_a + wbar_p) + K * P₂ + v_q := by rw [h_u20_w, h_u21_wbar_w]
        _ = (Q₂ * (2 * tbar_a) + P₂ * K) + (wbar_p + v_q) := by ring
    · calc (2 * sbar_a * b + Q₃) + (K + 1) * P₃
          = (sbar_a * b + s_p) + (sbar_a * b + Q₃) + K * P₃ + z_q := by rw [← h_zq_add]; ring
        _ = (tbar_a * Q₃) + (Q₃ * tbar_a + sbar_p) + K * P₃ + z_q := by rw [h_u20_s, h_u21_wbar_s]
        _ = (Q₃ * (2 * tbar_a) + P₃ * K) + (sbar_p + z_q) := by ring
    · calc (K * Q₂ + (2 * w_c * d + P₂)) + (wbar_p + v_q)
          = K * Q₂ + 2 * (w_c * d) + P₂ + (wbar_p + v_q) := by ring
        _ = K * Q₂ + P₂ * (2 * u_c + 1) + ((wbar_p + v_q) + 2 * w_p) := by rw [h_w10_w]; ring
        _ = Q₂ * (K + 1) + P₂ * (2 * u_c + 2) := by rw [h_shift_sum_w]; ring
    · calc (K * Q₃ + (2 * s_c * d + P₃)) + (sbar_p + z_q)
          = K * Q₃ + 2 * (s_c * d) + P₃ + (sbar_p + z_q) := by ring
        _ = K * Q₃ + P₃ * (2 * u_c + 1) + ((sbar_p + z_q) + 2 * s_p) := by rw [h_w10_s]; ring
        _ = Q₃ * (K + 1) + P₃ * (2 * u_c + 2) := by rw [h_shift_sum_s]; ring
    · calc (K + 1) * Q₂ + (2 * v_c * d + P₂)
          = K * Q₂ + wbar_p + (v_c * d + w_p) + (v_c * d + P₂) := by rw [← h_wbar_p]; ring
        _ = K * Q₂ + wbar_p + (r_c * P₂) + (P₂ * r_c + v_q) := by rw [h_w20_w, h_w21_vq_w]
        _ = (Q₂ * K + P₂ * (2 * r_c)) + (wbar_p + v_q) := by ring
    · calc (K + 1) * Q₃ + (2 * z_c * d + P₃)
          = K * Q₃ + sbar_p + (z_c * d + s_p) + (z_c * d + P₃) := by rw [← h_sbar_p]; ring
        _ = K * Q₃ + sbar_p + (r_c * P₃) + (P₃ * r_c + z_q) := by rw [h_w20_s, h_w21_vq_s]
        _ = (Q₃ * K + P₃ * (2 * r_c)) + (sbar_p + z_q) := by ring
  have h_comb_2V_neg : ∀ V_w V_s u v : ℕ,
      2 * V_w + (wbar_p + v_q) = Q₂ * u + P₂ * v →
      2 * V_s + (sbar_p + z_q) = Q₃ * u + P₃ * v →
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    intro V_w V_s u v hw hs
    have h_raw := (h_pair_neg (2 * V_w) (2 * V_s) (wbar_p + v_q) (sbar_p + z_q) u v hw hs).1
    rw [Nat.gcd_mul_left 2 V_w V_s, h_cop_2_comb.gcd_mul_left_cancel (Nat.gcd V_w V_s)] at h_raw
    exact h_raw.trans (by rw [h_gcd_comb])
  have h_comb_2V_pos : ∀ V_w V_s u v : ℕ,
      2 * V_w = (Q₂ * u + P₂ * v) + (wbar_p + v_q) →
      2 * V_s = (Q₃ * u + P₃ * v) + (sbar_p + z_q) →
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    intro V_w V_s u v hw hs
    have h_raw := (h_pair_pos (2 * V_w) (2 * V_s) (wbar_p + v_q) (sbar_p + z_q) u v hw hs).1
    rw [Nat.gcd_mul_left 2 V_w V_s, h_cop_2_comb.gcd_mul_left_cancel (Nat.gcd V_w V_s)] at h_raw
    exact h_raw.trans (by rw [h_gcd_comb])
  have h_part3_2 : ∀ K : ℕ,
       ((((Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd (wbar_a * b + (K + 1) * P₂) (sbar_a * b + (K + 1) * P₃))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
          (Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * K + 1) (2 * u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd ((K + 1) * Q₂ + v_c * d) ((K + 1) * Q₃ + z_c * d))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * K + 1) (2 * r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)))) ∧
         ((Nat.gcd (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + (K + 1) * P₂) ((sbar_a * b + Q₃) + (K + 1) * P₃))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
          (Nat.gcd (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * K + 1) (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd ((K + 1) * Q₂ + (v_c * d + P₂)) ((K + 1) * Q₃ + (z_c * d + P₃)))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * K + 1) (2 * r_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))))) ∧
        (((Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * t_a + 2) (K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃))
             (Nat.gcd (Q₂ * (2 * t_a + 2) + P₂ * (K + 1)) (Q₃ * (2 * t_a + 2) + P₃ * (K + 1))) =
             Nat.gcd (Nat.gcd (2 * t_a + 2) (K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
          (Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + (K + 1) * P₂) ((2 * sbar_a * b + Q₃) + (K + 1) * P₃))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (2 * tbar_a) K) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + (K + 1) * P₂) ((2 * sbar_a * b + Q₃) + (K + 1) * P₃))
             (Nat.gcd (Q₂ * (2 * tbar_a) + P₂ * K) (Q₃ * (2 * tbar_a) + P₃ * K)) =
             Nat.gcd (Nat.gcd (2 * tbar_a) K) (Nat.gcd (2 * p - 1) (2 * q + 1)))) ∧
         ((Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd (K + 1) (2 * u_c + 2)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)))
             (Nat.gcd (Q₂ * (K + 1) + P₂ * (2 * u_c + 2)) (Q₃ * (K + 1) + P₃ * (2 * u_c + 2))) =
             Nat.gcd (Nat.gcd (K + 1) (2 * u_c + 2)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
          (Nat.gcd (Nat.gcd ((K + 1) * Q₂ + (2 * v_c * d + P₂)) ((K + 1) * Q₃ + (2 * z_c * d + P₃)))
             (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
             Nat.gcd (Nat.gcd K (2 * r_c)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
           Nat.gcd (Nat.gcd ((K + 1) * Q₂ + (2 * v_c * d + P₂)) ((K + 1) * Q₃ + (2 * z_c * d + P₃)))
             (Nat.gcd (Q₂ * K + P₂ * (2 * r_c)) (Q₃ * K + P₃ * (2 * r_c))) =
             Nat.gcd (Nat.gcd K (2 * r_c)) (Nat.gcd (2 * p - 1) (2 * q + 1)))))) := by
    intro K
    refine ⟨⟨⟨⟨h_comb_2V_neg _ _ (2 * t_a + 1) (2 * K + 1) (h_part3_1 K).1.1.1.1.1 (h_part3_1 K).1.1.1.1.2,
               h_comb_2V_pos _ _ (2 * tbar_a - 1) (2 * K + 1) (h_part3_1 K).1.1.1.2.1 (h_part3_1 K).1.1.1.2.2⟩,
              ⟨h_comb_2V_neg _ _ (2 * K + 1) (2 * u_c + 1) (h_part3_1 K).1.1.2.1.1 (h_part3_1 K).1.1.2.1.2,
               h_comb_2V_pos _ _ (2 * K + 1) (2 * r_c - 1) (h_part3_1 K).1.1.2.2.1 (h_part3_1 K).1.1.2.2.2⟩⟩,
             ⟨⟨h_comb_2V_neg _ _ (2 * t_a + 3) (2 * K + 1) (h_part3_1 K).1.2.1.1.1 (h_part3_1 K).1.2.1.1.2,
               h_comb_2V_pos _ _ (2 * tbar_a + 1) (2 * K + 1) (h_part3_1 K).1.2.1.2.1 (h_part3_1 K).1.2.1.2.2⟩,
              ⟨h_comb_2V_neg _ _ (2 * K + 1) (2 * u_c + 3) (h_part3_1 K).1.2.2.1.1 (h_part3_1 K).1.2.2.1.2,
               h_comb_2V_pos _ _ (2 * K + 1) (2 * r_c + 1) (h_part3_1 K).1.2.2.2.1 (h_part3_1 K).1.2.2.2.2⟩⟩⟩,
            ⟨⟨by rw [← h_gcd_comb]
                 exact h_pair_neg _ _ (wbar_p + v_q) (sbar_p + z_q) (2 * t_a + 2) (K + 1)
                   (h_part3_1 K).2.1.1.1 (h_part3_1 K).2.1.1.2,
              by rw [← h_gcd_comb]
                 exact h_pair_pos _ _ (wbar_p + v_q) (sbar_p + z_q) (2 * tbar_a) K
                   (h_part3_1 K).2.1.2.1 (h_part3_1 K).2.1.2.2⟩,
             ⟨by rw [← h_gcd_comb]
                 exact h_pair_neg _ _ (wbar_p + v_q) (sbar_p + z_q) (K + 1) (2 * u_c + 2)
                   (h_part3_1 K).2.2.1.1 (h_part3_1 K).2.2.1.2,
              by rw [← h_gcd_comb]
                 exact h_pair_pos _ _ (wbar_p + v_q) (sbar_p + z_q) K (2 * r_c)
                   (h_part3_1 K).2.2.2.1 (h_part3_1 K).2.2.2.2⟩⟩⟩
  exact ⟨h_part1, h_part2, h_part3_1, h_part3_2⟩

/-- **Three-Layer Universal Layer-2 Cross-Complementary Shifts and Four-Fold Global Remainder Factorizations (Theorem 314)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, `q = ⌊α * p⌋₊ = c * d`, and every `K : ℕ`:
1. **Universal Layer-2 Cross-Complementary `2 * (v_q, z_q)`-Shifts of `U` and `2 * (wbar_p, sbar_p)`-Shifts of `W` and Joint GCDs**:
   - `U_{2,K} + 2 * (v_q, z_q) = L(2 * t_a + 1, K + 2)` and `Ū_{2,K+2} = L(2 * tbar_a + 1, K) + 2 * (v_q, z_q)`,
   - `W_{2,K} + 2 * (wbar_p, sbar_p) = L(K + 2, 2 * u_c + 1)` and `W̄_{2,K+2} = L(K, 2 * r_c + 1) + 2 * (wbar_p, sbar_p)`,
   - `gcd(gcd(U_{2,K}), gcd(v_q, z_q)) = gcd(gcd(U_{2,K}), gcd(L(2 * t_a + 1, K + 2))) = gcd(gcd(2 * t_a + 1, K + 2), gcd(p - 1, q))`,
   - `gcd(gcd(Ū_{2,K+2}), gcd(v_q, z_q)) = gcd(gcd(Ū_{2,K+2}), gcd(L(2 * tbar_a + 1, K))) = gcd(gcd(2 * tbar_a + 1, K), gcd(p - 1, q))`,
   - `gcd(gcd(W_{2,K}), gcd(wbar_p, sbar_p)) = gcd(gcd(W_{2,K}), gcd(L(K + 2, 2 * u_c + 1))) = gcd(gcd(K + 2, 2 * u_c + 1), gcd(p, q + 1))`,
   - `gcd(gcd(W̄_{2,K+2}), gcd(wbar_p, sbar_p)) = gcd(gcd(W̄_{2,K+2}), gcd(L(K, 2 * r_c + 1))) = gcd(gcd(K, 2 * r_c + 1), gcd(p, q + 1))`.
2. **Universal Four-Fold Pairwise-Coprime Global Remainder Factorization Principle**:
   For every `X : ℕ`:
   `gcd(X, gcd(w_p, s_p)) * gcd(X, gcd(wbar_p, sbar_p)) * gcd(X, gcd(v_q, z_q)) * gcd(X, gcd(wbar_p + v_q, sbar_p + z_q)) ∣ X` and
   `gcd(X, gcd(p, q)) * gcd(X, gcd(p, q + 1)) * gcd(X, gcd(p - 1, q)) * gcd(X, gcd(2 * p - 1, 2 * q + 1)) ∣ X`.
3. **All 12 Universal Four-Fold Global Remainder Factorizations across Layers 0, 1, and 2**:
   The four-fold product of the `(p, q)`, `(p, q + 1)`, `(p - 1, q)`, and `(2 * p - 1, 2 * q + 1)` joint GCDs divides:
   - `gcd(U_{0,K}) = gcd(b * q_a, p + K)` and `gcd(Ū_{0,K+1})`,
   - `gcd(W_{0,K})` and `gcd(W̄_{0,K+1}) = gcd(d * k_c, q + K + 1)`,
   - `gcd(U_{1,K}) = gcd(b * q_a - 1, p + K)` and `gcd(Ū_{1,K+1})`,
   - `gcd(W_{1,K})` and `gcd(W̄_{1,K+1})`,
   - `gcd(U_{2,K}) = gcd(2 * b * q_a - 1, 2 * p + K)` and `gcd(Ū_{2,K+2})`,
   - `gcd(W_{2,K})` and `gcd(W̄_{2,K+2})`. -/
theorem three_layer_universal_layer_two_cross_complementary_and_fourfold_factorizations_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let w_a := (P₂ * a) % Q₂
    let w_p := (P₂ * p) % Q₂
    let s_a := (P₃ * a) % Q₃
    let s_p := (P₃ * p) % Q₃
    let wbar_a := Q₂ - w_a
    let wbar_p := Q₂ - w_p
    let sbar_a := Q₃ - s_a
    let sbar_p := Q₃ - s_p
    let t_a := q - b * q_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let v_c := (Q₂ * c) % P₂
    let v_q := (Q₂ * q) % P₂
    let z_c := (Q₃ * c) % P₃
    let z_q := (Q₃ * q) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    q = c * d →
    -- 1. Universal Layer-2 cross-complementary 2*(v_q, z_q)-shifts of U and 2*(wbar_p, sbar_p)-shifts of W and joint GCDs
    ((∀ K : ℕ,
        ((((2 * w_a * b + Q₂) + K * P₂) + 2 * v_q = Q₂ * (2 * t_a + 1) + P₂ * (K + 2) ∧
          ((2 * s_a * b + Q₃) + K * P₃) + 2 * z_q = Q₃ * (2 * t_a + 1) + P₃ * (K + 2)) ∧
         ((2 * wbar_a * b + Q₂) + (K + 2) * P₂ = (Q₂ * (2 * tbar_a + 1) + P₂ * K) + 2 * v_q ∧
          (2 * sbar_a * b + Q₃) + (K + 2) * P₃ = (Q₃ * (2 * tbar_a + 1) + P₃ * K) + 2 * z_q)) ∧
        (((K * Q₂ + (2 * w_c * d + P₂)) + 2 * wbar_p = Q₂ * (K + 2) + P₂ * (2 * u_c + 1) ∧
          (K * Q₃ + (2 * s_c * d + P₃)) + 2 * sbar_p = Q₃ * (K + 2) + P₃ * (2 * u_c + 1)) ∧
         ((K + 2) * Q₂ + (2 * v_c * d + P₂) = (Q₂ * K + P₂ * (2 * r_c + 1)) + 2 * wbar_p ∧
          (K + 2) * Q₃ + (2 * z_c * d + P₃) = (Q₃ * K + P₃ * (2 * r_c + 1)) + 2 * sbar_p))) ∧
     (∀ K : ℕ,
        ((Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃)) (Nat.gcd v_q z_q) =
            Nat.gcd (Nat.gcd (2 * t_a + 1) (K + 2)) (Nat.gcd (p - 1) q) ∧
          Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃))
            (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (K + 2)) (Q₃ * (2 * t_a + 1) + P₃ * (K + 2))) =
            Nat.gcd (Nat.gcd (2 * t_a + 1) (K + 2)) (Nat.gcd (p - 1) q)) ∧
         (Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + (K + 2) * P₂) ((2 * sbar_a * b + Q₃) + (K + 2) * P₃))
            (Nat.gcd v_q z_q) =
            Nat.gcd (Nat.gcd (2 * tbar_a + 1) K) (Nat.gcd (p - 1) q) ∧
          Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + (K + 2) * P₂) ((2 * sbar_a * b + Q₃) + (K + 2) * P₃))
            (Nat.gcd (Q₂ * (2 * tbar_a + 1) + P₂ * K) (Q₃ * (2 * tbar_a + 1) + P₃ * K)) =
            Nat.gcd (Nat.gcd (2 * tbar_a + 1) K) (Nat.gcd (p - 1) q))) ∧
        ((Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃))) (Nat.gcd wbar_p sbar_p) =
            Nat.gcd (Nat.gcd (K + 2) (2 * u_c + 1)) (Nat.gcd p (q + 1)) ∧
          Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)))
            (Nat.gcd (Q₂ * (K + 2) + P₂ * (2 * u_c + 1)) (Q₃ * (K + 2) + P₃ * (2 * u_c + 1))) =
            Nat.gcd (Nat.gcd (K + 2) (2 * u_c + 1)) (Nat.gcd p (q + 1))) ∧
         (Nat.gcd (Nat.gcd ((K + 2) * Q₂ + (2 * v_c * d + P₂)) ((K + 2) * Q₃ + (2 * z_c * d + P₃)))
            (Nat.gcd wbar_p sbar_p) =
            Nat.gcd (Nat.gcd K (2 * r_c + 1)) (Nat.gcd p (q + 1)) ∧
          Nat.gcd (Nat.gcd ((K + 2) * Q₂ + (2 * v_c * d + P₂)) ((K + 2) * Q₃ + (2 * z_c * d + P₃)))
            (Nat.gcd (Q₂ * K + P₂ * (2 * r_c + 1)) (Q₃ * K + P₃ * (2 * r_c + 1))) =
            Nat.gcd (Nat.gcd K (2 * r_c + 1)) (Nat.gcd p (q + 1)))))) ∧
    -- 2. Universal four-fold pairwise-coprime global remainder factorization principle
    (∀ X : ℕ,
      Nat.gcd X (Nat.gcd w_p s_p) * Nat.gcd X (Nat.gcd wbar_p sbar_p) *
      Nat.gcd X (Nat.gcd v_q z_q) * Nat.gcd X (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣ X ∧
      Nat.gcd X (Nat.gcd p q) * Nat.gcd X (Nat.gcd p (q + 1)) *
      Nat.gcd X (Nat.gcd (p - 1) q) * Nat.gcd X (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ X) ∧
    -- 3. All 12 universal four-fold global remainder factorizations across Layers 0, 1, and 2
    (∀ K : ℕ,
      (((Nat.gcd (Nat.gcd t_a K) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd (t_a + 1) K) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd t_a (K + 1)) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd (b * q_a) (p + K) ∧
         Nat.gcd (Nat.gcd tbar_a (K + 1)) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd (tbar_a - 1) (K + 1)) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd (wbar_a * b + (K + 1) * P₂) (sbar_a * b + (K + 1) * P₃)) ∧
        (Nat.gcd (Nat.gcd K u_c) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd (K + 1) u_c) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * K + 1) (2 * u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d) ∧
         Nat.gcd (Nat.gcd (K + 1) r_c) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd K r_c) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd (K + 1) (r_c - 1)) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * K + 1) (2 * r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd (d * k_c) (q + (K + 1)))) ∧
       ((Nat.gcd (Nat.gcd (t_a + 1) K) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd (t_a + 2) K) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd (t_a + 1) (K + 1)) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd (b * q_a - 1) (p + K) ∧
         Nat.gcd (Nat.gcd (tbar_a + 1) (K + 1)) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd tbar_a (K + 1)) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd (tbar_a + 1) K) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd ((wbar_a * b + Q₂) + (K + 1) * P₂) ((sbar_a * b + Q₃) + (K + 1) * P₃)) ∧
        (Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd (K + 1) (u_c + 1)) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd K (u_c + 2)) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * K + 1) (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)) ∧
         Nat.gcd (Nat.gcd (K + 1) (r_c + 1)) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd K (r_c + 1)) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd (K + 1) r_c) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * K + 1) (2 * r_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd ((K + 1) * Q₂ + (v_c * d + P₂)) ((K + 1) * Q₃ + (z_c * d + P₃))))) ∧
      ((Nat.gcd (Nat.gcd (2 * t_a + 1) K) (Nat.gcd p q) *
        Nat.gcd (Nat.gcd (2 * t_a + 3) K) (Nat.gcd p (q + 1)) *
        Nat.gcd (Nat.gcd (2 * t_a + 1) (K + 2)) (Nat.gcd (p - 1) q) *
        Nat.gcd (Nat.gcd (2 * t_a + 2) (K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
          Nat.gcd (2 * b * q_a - 1) (2 * p + K) ∧
        Nat.gcd (Nat.gcd (2 * tbar_a + 1) (K + 2)) (Nat.gcd p q) *
        Nat.gcd (Nat.gcd (2 * tbar_a - 1) (K + 2)) (Nat.gcd p (q + 1)) *
        Nat.gcd (Nat.gcd (2 * tbar_a + 1) K) (Nat.gcd (p - 1) q) *
        Nat.gcd (Nat.gcd (2 * tbar_a) (K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
          Nat.gcd ((2 * wbar_a * b + Q₂) + (K + 2) * P₂) ((2 * sbar_a * b + Q₃) + (K + 2) * P₃)) ∧
       (Nat.gcd (Nat.gcd K (2 * u_c + 1)) (Nat.gcd p q) *
        Nat.gcd (Nat.gcd (K + 2) (2 * u_c + 1)) (Nat.gcd p (q + 1)) *
        Nat.gcd (Nat.gcd K (2 * u_c + 3)) (Nat.gcd (p - 1) q) *
        Nat.gcd (Nat.gcd (K + 1) (2 * u_c + 2)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
          Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)) ∧
        Nat.gcd (Nat.gcd (K + 2) (2 * r_c + 1)) (Nat.gcd p q) *
        Nat.gcd (Nat.gcd K (2 * r_c + 1)) (Nat.gcd p (q + 1)) *
        Nat.gcd (Nat.gcd (K + 2) (2 * r_c - 1)) (Nat.gcd (p - 1) q) *
        Nat.gcd (Nat.gcd (K + 1) (2 * r_c)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
          Nat.gcd ((K + 2) * Q₂ + (2 * v_c * d + P₂)) ((K + 2) * Q₃ + (2 * z_c * d + P₃))))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
        k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have h_wbar_p : w_p + wbar_p = Q₂ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₂))
  have h_sbar_p : s_p + sbar_p = Q₃ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₃))
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_wp : Nat.gcd w_p s_p = Nat.gcd p q := h_col.1.1.1.symm
  clear h_col
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_wbarp : Nat.gcd wbar_p sbar_p = Nat.gcd p (q + 1) := h_sh.1.2.2.1.1.symm
  have h_gcd_vq : Nat.gcd v_q z_q = Nat.gcd (p - 1) q := h_sh.1.2.2.2.2.2.2.1.1.symm
  clear h_sh
  have h_cgr := combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_comb : Nat.gcd (wbar_p + v_q) (sbar_p + z_q) = Nat.gcd (2 * p - 1) (2 * q + 1) :=
    h_cgr.1.2.1
  clear h_cgr
  have h_260 := combined_global_remainder_eleven_vector_grid_and_coprime_quartet_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cop_12 := h_260.1.1.1
  have h_cop_13 := h_260.1.1.2.1
  have h_cop_14 := h_260.1.1.2.2
  have h_cop_23 := h_260.1.2.1
  have h_cop_24 := h_260.1.2.2.1
  have h_cop_34 := h_260.1.2.2.2
  clear h_260
  have h_268 := shift_vector_sum_duality_and_unshifted_edge_sum_bridge_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_shift_sum_w : (wbar_p + v_q) + 2 * w_p = Q₂ + P₂ := h_268.1.1.1
  have h_shift_sum_s : (sbar_p + z_q) + 2 * s_p = Q₃ + P₃ := h_268.1.1.2
  clear h_268
  have h_vq_add : w_p + v_q = P₂ := by
    apply Nat.add_left_cancel (n := Q₂)
    calc Q₂ + (w_p + v_q)
        = (w_p + wbar_p) + (w_p + v_q) := by rw [← h_wbar_p]
      _ = (wbar_p + v_q) + 2 * w_p := by ring
      _ = Q₂ + P₂ := h_shift_sum_w
  have h_zq_add : s_p + z_q = P₃ := by
    apply Nat.add_left_cancel (n := Q₃)
    calc Q₃ + (s_p + z_q)
        = (s_p + sbar_p) + (s_p + z_q) := by rw [← h_sbar_p]
      _ = (sbar_p + z_q) + 2 * s_p := by ring
      _ = Q₃ + P₃ := h_shift_sum_s
  have h_305 := three_layer_convergent_shifted_cofactor_gcds_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_305_U0 := fun K => (h_305.2.1 K).1.1.1
  have h_305_U1 := fun K => (h_305.2.1 K).1.1.2.1
  have h_305_U2 := fun K => (h_305.2.1 K).1.1.2.2
  have h_305_W20 := fun K => (h_305.2.2 K).1.1
  clear h_305
  have h_311 := three_layer_universal_shifted_wp_decompositions_and_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_311_1 := h_311.1
  have h_311_2 := h_311.2.1
  have h_311_3 := h_311.2.2
  clear h_311
  have h_312 := three_layer_universal_shifted_complementary_remainder_decompositions_and_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_312_2 := h_312.2
  clear h_312
  have h_313 := three_layer_universal_cross_complementary_and_combined_remainder_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_313_2 := h_313.2.1
  have h_313_3_2 := h_313.2.2.2
  clear h_313
  -- 1. Universal Layer-2 cross-complementary 2*(v_q, z_q)-shifts of U and 2*(wbar_p, sbar_p)-shifts of W and joint GCDs
  have h_part1_1 : ∀ K : ℕ,
      ((((2 * w_a * b + Q₂) + K * P₂) + 2 * v_q = Q₂ * (2 * t_a + 1) + P₂ * (K + 2) ∧
        ((2 * s_a * b + Q₃) + K * P₃) + 2 * z_q = Q₃ * (2 * t_a + 1) + P₃ * (K + 2)) ∧
       ((2 * wbar_a * b + Q₂) + (K + 2) * P₂ = (Q₂ * (2 * tbar_a + 1) + P₂ * K) + 2 * v_q ∧
        (2 * sbar_a * b + Q₃) + (K + 2) * P₃ = (Q₃ * (2 * tbar_a + 1) + P₃ * K) + 2 * z_q)) ∧
      (((K * Q₂ + (2 * w_c * d + P₂)) + 2 * wbar_p = Q₂ * (K + 2) + P₂ * (2 * u_c + 1) ∧
        (K * Q₃ + (2 * s_c * d + P₃)) + 2 * sbar_p = Q₃ * (K + 2) + P₃ * (2 * u_c + 1)) ∧
       ((K + 2) * Q₂ + (2 * v_c * d + P₂) = (Q₂ * K + P₂ * (2 * r_c + 1)) + 2 * wbar_p ∧
        (K + 2) * Q₃ + (2 * z_c * d + P₃) = (Q₃ * K + P₃ * (2 * r_c + 1)) + 2 * sbar_p)) := by
    intro K
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · calc ((2 * w_a * b + Q₂) + K * P₂) + 2 * v_q
          = (Q₂ * (2 * t_a + 1) + P₂ * K) + 2 * (w_p + v_q) := by rw [(h_311_1 K).2.2.1.1.1]; ring
        _ = Q₂ * (2 * t_a + 1) + P₂ * (K + 2) := by rw [h_vq_add]; ring
    · calc ((2 * s_a * b + Q₃) + K * P₃) + 2 * z_q
          = (Q₃ * (2 * t_a + 1) + P₃ * K) + 2 * (s_p + z_q) := by rw [(h_311_1 K).2.2.1.1.2]; ring
        _ = Q₃ * (2 * t_a + 1) + P₃ * (K + 2) := by rw [h_zq_add]; ring
    · calc (2 * wbar_a * b + Q₂) + (K + 2) * P₂
          = (((2 * wbar_a * b + Q₂) + K * P₂) + 2 * w_p) + 2 * v_q := by rw [← h_vq_add]; ring
        _ = (Q₂ * (2 * tbar_a + 1) + P₂ * K) + 2 * v_q := by rw [(h_311_1 K).2.2.1.2.1]
    · calc (2 * sbar_a * b + Q₃) + (K + 2) * P₃
          = (((2 * sbar_a * b + Q₃) + K * P₃) + 2 * s_p) + 2 * z_q := by rw [← h_zq_add]; ring
        _ = (Q₃ * (2 * tbar_a + 1) + P₃ * K) + 2 * z_q := by rw [(h_311_1 K).2.2.1.2.2]
    · calc (K * Q₂ + (2 * w_c * d + P₂)) + 2 * wbar_p
          = (Q₂ * K + P₂ * (2 * u_c + 1)) + 2 * (w_p + wbar_p) := by rw [(h_311_1 K).2.2.2.1.1]; ring
        _ = Q₂ * (K + 2) + P₂ * (2 * u_c + 1) := by rw [h_wbar_p]; ring
    · calc (K * Q₃ + (2 * s_c * d + P₃)) + 2 * sbar_p
          = (Q₃ * K + P₃ * (2 * u_c + 1)) + 2 * (s_p + sbar_p) := by rw [(h_311_1 K).2.2.2.1.2]; ring
        _ = Q₃ * (K + 2) + P₃ * (2 * u_c + 1) := by rw [h_sbar_p]; ring
    · calc (K + 2) * Q₂ + (2 * v_c * d + P₂)
          = ((K * Q₂ + (2 * v_c * d + P₂)) + 2 * w_p) + 2 * wbar_p := by rw [← h_wbar_p]; ring
        _ = (Q₂ * K + P₂ * (2 * r_c + 1)) + 2 * wbar_p := by rw [(h_311_1 K).2.2.2.2.1]
    · calc (K + 2) * Q₃ + (2 * z_c * d + P₃)
          = ((K * Q₃ + (2 * z_c * d + P₃)) + 2 * s_p) + 2 * sbar_p := by rw [← h_sbar_p]; ring
        _ = (Q₃ * K + P₃ * (2 * r_c + 1)) + 2 * sbar_p := by rw [(h_311_1 K).2.2.2.2.2]
  have h_gcd_sl2 : ∀ u v : ℕ,
      Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · have h1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          P₃ * (Q₂ * u + P₂ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) P₃
      have h2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          P₂ * (Q₃ * u + P₃ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) P₂
      have h_id_u : P₂ * (Q₃ * u + P₃ * v) + u = P₃ * (Q₂ * u + P₂ * v) := by
        calc P₂ * (Q₃ * u + P₃ * v) + u = (Q₃ * P₂ + 1) * u + P₂ * P₃ * v := by ring
          _ = (P₃ * Q₂) * u + P₂ * P₃ * v := by rw [← h_det3]
          _ = P₃ * (Q₂ * u + P₂ * v) := by ring
      have hu : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ u :=
        (Nat.dvd_add_right h2).mp (h_id_u.symm ▸ h1)
      have h3 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          Q₃ * (Q₂ * u + P₂ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) Q₃
      have h4 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          Q₂ * (Q₃ * u + P₃ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) Q₂
      have h_id_v : Q₃ * (Q₂ * u + P₂ * v) + v = Q₂ * (Q₃ * u + P₃ * v) := by
        calc Q₃ * (Q₂ * u + P₂ * v) + v = Q₂ * Q₃ * u + (Q₃ * P₂ + 1) * v := by ring
          _ = Q₂ * Q₃ * u + (P₃ * Q₂) * v := by rw [← h_det3]
          _ = Q₂ * (Q₃ * u + P₃ * v) := by ring
      have hv : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ v :=
        (Nat.dvd_add_right h3).mp (h_id_v.symm ▸ h4)
      exact Nat.dvd_gcd hu hv
    · exact Nat.dvd_gcd
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₂)
                 (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₂))
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₃)
                 (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₃))
  have h_2pair_pos : ∀ V_w V_s R_w R_s u v : ℕ,
      V_w = (Q₂ * u + P₂ * v) + 2 * R_w → V_s = (Q₃ * u + P₃ * v) + 2 * R_s →
      Nat.Coprime 2 (Nat.gcd V_w V_s) → Nat.Coprime 2 (Nat.gcd u v) →
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) = Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) ∧
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) := by
    intro V_w V_s R_w R_s u v hw hs h_odd_V h_odd_uv
    have h_odd_L : Nat.Coprime 2 (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) := by
      rw [h_gcd_sl2 u v]; exact h_odd_uv
    have h1 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      rw [Nat.gcd_comm (Nat.gcd V_w V_s) (Nat.gcd R_w R_s),
          ← h_odd_V.gcd_mul_left_cancel (Nat.gcd R_w R_s),
          Nat.gcd_comm (2 * Nat.gcd R_w R_s) _,
          Nat.gcd_comm (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s),
          ← h_odd_L.gcd_mul_left_cancel (Nat.gcd R_w R_s),
          Nat.gcd_comm (2 * Nat.gcd R_w R_s) _,
          ← Nat.gcd_mul_left 2 R_w R_s]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * R_w) (2 * R_s)))).mp
            (hw ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * R_w) (2 * R_s)))).mp
            (hs ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · rw [hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * R_w) (2 * R_s)))
        · rw [hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * R_w) (2 * R_s)))
    have h2 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      rw [Nat.gcd_comm (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s),
          ← h_odd_L.gcd_mul_left_cancel (Nat.gcd R_w R_s),
          Nat.gcd_comm (2 * Nat.gcd R_w R_s) _,
          ← Nat.gcd_mul_left 2 R_w R_s]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ?_ ?_)
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))).mp
            (hw ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))).mp
            (hs ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_left _ _)
        · rw [hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * R_w) (2 * R_s)))
        · rw [hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * R_w) (2 * R_s)))
    rw [h1, h2, h_gcd_sl2 u v]
    exact ⟨rfl, rfl⟩
  have h_2pair_neg : ∀ V_w V_s R_w R_s u v : ℕ,
      V_w + 2 * R_w = Q₂ * u + P₂ * v → V_s + 2 * R_s = Q₃ * u + P₃ * v →
      Nat.Coprime 2 (Nat.gcd V_w V_s) → Nat.Coprime 2 (Nat.gcd u v) →
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) = Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) ∧
      Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd R_w R_s) := by
    intro V_w V_s R_w R_s u v hw hs h_odd_V h_odd_uv
    have h_odd_L : Nat.Coprime 2 (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) := by
      rw [h_gcd_sl2 u v]; exact h_odd_uv
    have h1 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd R_w R_s) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      rw [Nat.gcd_comm (Nat.gcd V_w V_s) (Nat.gcd R_w R_s),
          ← h_odd_V.gcd_mul_left_cancel (Nat.gcd R_w R_s),
          Nat.gcd_comm (2 * Nat.gcd R_w R_s) _,
          Nat.gcd_comm (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s),
          ← h_odd_L.gcd_mul_left_cancel (Nat.gcd R_w R_s),
          Nat.gcd_comm (2 * Nat.gcd R_w R_s) _,
          ← Nat.gcd_mul_left 2 R_w R_s]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · rw [← hw]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * R_w) (2 * R_s)))
        · rw [← hs]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * R_w) (2 * R_s)))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * R_w) (2 * R_s)))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * R_w) (2 * R_s)))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have h2 : Nat.gcd (Nat.gcd V_w V_s) (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) =
        Nat.gcd (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s) := by
      rw [Nat.gcd_comm (Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v)) (Nat.gcd R_w R_s),
          ← h_odd_L.gcd_mul_left_cancel (Nat.gcd R_w R_s),
          Nat.gcd_comm (2 * Nat.gcd R_w R_s) _,
          ← Nat.gcd_mul_left 2 R_w R_s]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ?_ ?_)
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left V_w V_s))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right V_w V_s))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_left _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (2 * R_w) (2 * R_s)))).mp
            (hw.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * R_w) (2 * R_s)))).mp
            (hs.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    rw [h1, h2, h_gcd_sl2 u v]
    exact ⟨rfl, rfl⟩
  have h_odd_K : ∀ m : ℕ, Nat.Coprime 2 (2 * m + 1) := by
    intro m
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hm : Nat.gcd 2 (2 * m + 1) ∣ 2 * m :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left 2 (2 * m + 1)) m
    exact (Nat.dvd_add_right hm).mp (Nat.gcd_dvd_right 2 (2 * m + 1))
  have h_part1_2 : ∀ K : ℕ,
      ((Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃)) (Nat.gcd v_q z_q) =
          Nat.gcd (Nat.gcd (2 * t_a + 1) (K + 2)) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃))
          (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (K + 2)) (Q₃ * (2 * t_a + 1) + P₃ * (K + 2))) =
          Nat.gcd (Nat.gcd (2 * t_a + 1) (K + 2)) (Nat.gcd (p - 1) q)) ∧
       (Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + (K + 2) * P₂) ((2 * sbar_a * b + Q₃) + (K + 2) * P₃))
          (Nat.gcd v_q z_q) =
          Nat.gcd (Nat.gcd (2 * tbar_a + 1) K) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + (K + 2) * P₂) ((2 * sbar_a * b + Q₃) + (K + 2) * P₃))
          (Nat.gcd (Q₂ * (2 * tbar_a + 1) + P₂ * K) (Q₃ * (2 * tbar_a + 1) + P₃ * K)) =
          Nat.gcd (Nat.gcd (2 * tbar_a + 1) K) (Nat.gcd (p - 1) q))) ∧
      ((Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃))) (Nat.gcd wbar_p sbar_p) =
          Nat.gcd (Nat.gcd (K + 2) (2 * u_c + 1)) (Nat.gcd p (q + 1)) ∧
        Nat.gcd (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)))
          (Nat.gcd (Q₂ * (K + 2) + P₂ * (2 * u_c + 1)) (Q₃ * (K + 2) + P₃ * (2 * u_c + 1))) =
          Nat.gcd (Nat.gcd (K + 2) (2 * u_c + 1)) (Nat.gcd p (q + 1))) ∧
       (Nat.gcd (Nat.gcd ((K + 2) * Q₂ + (2 * v_c * d + P₂)) ((K + 2) * Q₃ + (2 * z_c * d + P₃)))
          (Nat.gcd wbar_p sbar_p) =
          Nat.gcd (Nat.gcd K (2 * r_c + 1)) (Nat.gcd p (q + 1)) ∧
        Nat.gcd (Nat.gcd ((K + 2) * Q₂ + (2 * v_c * d + P₂)) ((K + 2) * Q₃ + (2 * z_c * d + P₃)))
          (Nat.gcd (Q₂ * K + P₂ * (2 * r_c + 1)) (Q₃ * K + P₃ * (2 * r_c + 1))) =
          Nat.gcd (Nat.gcd K (2 * r_c + 1)) (Nat.gcd p (q + 1)))) := by
    intro K
    refine ⟨⟨by rw [← h_gcd_vq]
                exact h_2pair_neg _ _ v_q z_q (2 * t_a + 1) (K + 2)
                  (h_part1_1 K).1.1.1 (h_part1_1 K).1.1.2
                  (h_311_2 K).1.1 ((h_odd_K t_a).coprime_dvd_right (Nat.gcd_dvd_left _ _)),
             by rw [← h_gcd_vq]
                exact h_2pair_pos _ _ v_q z_q (2 * tbar_a + 1) K
                  (h_part1_1 K).1.2.1 (h_part1_1 K).1.2.2
                  (h_311_2 (K + 2)).1.2 ((h_odd_K tbar_a).coprime_dvd_right (Nat.gcd_dvd_left _ _))⟩,
            ⟨by rw [← h_gcd_wbarp]
                exact h_2pair_neg _ _ wbar_p sbar_p (K + 2) (2 * u_c + 1)
                  (h_part1_1 K).2.1.1 (h_part1_1 K).2.1.2
                  (h_311_2 K).2.1 ((h_odd_K u_c).coprime_dvd_right (Nat.gcd_dvd_right _ _)),
             by rw [← h_gcd_wbarp]
                exact h_2pair_pos _ _ wbar_p sbar_p K (2 * r_c + 1)
                  (h_part1_1 K).2.2.1 (h_part1_1 K).2.2.2
                  (h_311_2 (K + 2)).2.2 ((h_odd_K r_c).coprime_dvd_right (Nat.gcd_dvd_right _ _))⟩⟩
  -- 2. Universal four-fold pairwise-coprime global remainder factorization principle
  have h_four_raw : ∀ X : ℕ,
      Nat.gcd X (Nat.gcd w_p s_p) * Nat.gcd X (Nat.gcd wbar_p sbar_p) *
      Nat.gcd X (Nat.gcd v_q z_q) * Nat.gcd X (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣ X := by
    intro X
    have hc12 : Nat.Coprime (Nat.gcd X (Nat.gcd w_p s_p)) (Nat.gcd X (Nat.gcd wbar_p sbar_p)) :=
      (h_cop_12.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hc13 : Nat.Coprime (Nat.gcd X (Nat.gcd w_p s_p)) (Nat.gcd X (Nat.gcd v_q z_q)) :=
      (h_cop_13.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hc23 : Nat.Coprime (Nat.gcd X (Nat.gcd wbar_p sbar_p)) (Nat.gcd X (Nat.gcd v_q z_q)) :=
      (h_cop_23.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hc14 : Nat.Coprime (Nat.gcd X (Nat.gcd w_p s_p))
        (Nat.gcd X (Nat.gcd (wbar_p + v_q) (sbar_p + z_q))) :=
      (h_cop_14.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hc24 : Nat.Coprime (Nat.gcd X (Nat.gcd wbar_p sbar_p))
        (Nat.gcd X (Nat.gcd (wbar_p + v_q) (sbar_p + z_q))) :=
      (h_cop_24.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hc34 : Nat.Coprime (Nat.gcd X (Nat.gcd v_q z_q))
        (Nat.gcd X (Nat.gcd (wbar_p + v_q) (sbar_p + z_q))) :=
      (h_cop_34.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have hd12 : Nat.gcd X (Nat.gcd w_p s_p) * Nat.gcd X (Nat.gcd wbar_p sbar_p) ∣ X :=
      hc12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hd123 : Nat.gcd X (Nat.gcd w_p s_p) * Nat.gcd X (Nat.gcd wbar_p sbar_p) *
        Nat.gcd X (Nat.gcd v_q z_q) ∣ X :=
      (hc13.mul_left hc23).mul_dvd_of_dvd_of_dvd hd12 (Nat.gcd_dvd_left _ _)
    exact ((hc14.mul_left hc24).mul_left hc34).mul_dvd_of_dvd_of_dvd hd123 (Nat.gcd_dvd_left _ _)
  have h_part2 : ∀ X : ℕ,
      Nat.gcd X (Nat.gcd w_p s_p) * Nat.gcd X (Nat.gcd wbar_p sbar_p) *
      Nat.gcd X (Nat.gcd v_q z_q) * Nat.gcd X (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣ X ∧
      Nat.gcd X (Nat.gcd p q) * Nat.gcd X (Nat.gcd p (q + 1)) *
      Nat.gcd X (Nat.gcd (p - 1) q) * Nat.gcd X (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ X := by
    intro X
    refine ⟨h_four_raw X, ?_⟩
    rw [← h_gcd_wp, ← h_gcd_wbarp, ← h_gcd_vq, ← h_gcd_comb]
    exact h_four_raw X
  -- 3. All 12 universal four-fold global remainder factorizations across Layers 0, 1, and 2
  have h_part3 : ∀ K : ℕ,
      (((Nat.gcd (Nat.gcd t_a K) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd (t_a + 1) K) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd t_a (K + 1)) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd (b * q_a) (p + K) ∧
         Nat.gcd (Nat.gcd tbar_a (K + 1)) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd (tbar_a - 1) (K + 1)) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd (wbar_a * b + (K + 1) * P₂) (sbar_a * b + (K + 1) * P₃)) ∧
        (Nat.gcd (Nat.gcd K u_c) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd (K + 1) u_c) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * K + 1) (2 * u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d) ∧
         Nat.gcd (Nat.gcd (K + 1) r_c) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd K r_c) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd (K + 1) (r_c - 1)) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * K + 1) (2 * r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd (d * k_c) (q + (K + 1)))) ∧
       ((Nat.gcd (Nat.gcd (t_a + 1) K) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd (t_a + 2) K) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd (t_a + 1) (K + 1)) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd (b * q_a - 1) (p + K) ∧
         Nat.gcd (Nat.gcd (tbar_a + 1) (K + 1)) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd tbar_a (K + 1)) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd (tbar_a + 1) K) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd ((wbar_a * b + Q₂) + (K + 1) * P₂) ((sbar_a * b + Q₃) + (K + 1) * P₃)) ∧
        (Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd (K + 1) (u_c + 1)) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd K (u_c + 2)) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * K + 1) (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)) ∧
         Nat.gcd (Nat.gcd (K + 1) (r_c + 1)) (Nat.gcd p q) *
         Nat.gcd (Nat.gcd K (r_c + 1)) (Nat.gcd p (q + 1)) *
         Nat.gcd (Nat.gcd (K + 1) r_c) (Nat.gcd (p - 1) q) *
         Nat.gcd (Nat.gcd (2 * K + 1) (2 * r_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
           Nat.gcd ((K + 1) * Q₂ + (v_c * d + P₂)) ((K + 1) * Q₃ + (z_c * d + P₃))))) ∧
      ((Nat.gcd (Nat.gcd (2 * t_a + 1) K) (Nat.gcd p q) *
        Nat.gcd (Nat.gcd (2 * t_a + 3) K) (Nat.gcd p (q + 1)) *
        Nat.gcd (Nat.gcd (2 * t_a + 1) (K + 2)) (Nat.gcd (p - 1) q) *
        Nat.gcd (Nat.gcd (2 * t_a + 2) (K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
          Nat.gcd (2 * b * q_a - 1) (2 * p + K) ∧
        Nat.gcd (Nat.gcd (2 * tbar_a + 1) (K + 2)) (Nat.gcd p q) *
        Nat.gcd (Nat.gcd (2 * tbar_a - 1) (K + 2)) (Nat.gcd p (q + 1)) *
        Nat.gcd (Nat.gcd (2 * tbar_a + 1) K) (Nat.gcd (p - 1) q) *
        Nat.gcd (Nat.gcd (2 * tbar_a) (K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
          Nat.gcd ((2 * wbar_a * b + Q₂) + (K + 2) * P₂) ((2 * sbar_a * b + Q₃) + (K + 2) * P₃)) ∧
       (Nat.gcd (Nat.gcd K (2 * u_c + 1)) (Nat.gcd p q) *
        Nat.gcd (Nat.gcd (K + 2) (2 * u_c + 1)) (Nat.gcd p (q + 1)) *
        Nat.gcd (Nat.gcd K (2 * u_c + 3)) (Nat.gcd (p - 1) q) *
        Nat.gcd (Nat.gcd (K + 1) (2 * u_c + 2)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
          Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)) ∧
        Nat.gcd (Nat.gcd (K + 2) (2 * r_c + 1)) (Nat.gcd p q) *
        Nat.gcd (Nat.gcd K (2 * r_c + 1)) (Nat.gcd p (q + 1)) *
        Nat.gcd (Nat.gcd (K + 2) (2 * r_c - 1)) (Nat.gcd (p - 1) q) *
        Nat.gcd (Nat.gcd (K + 1) (2 * r_c)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
          Nat.gcd ((K + 2) * Q₂ + (2 * v_c * d + P₂)) ((K + 2) * Q₃ + (2 * z_c * d + P₃)))) := by
    intro K
    refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · rw [← h_305_U0 K, ← (h_311_3 K).1.1.1.1.1, ← (h_312_2 K).1.1.1.1.1,
          ← (h_313_2 K).1.1.1.1, ← (h_313_3_2 K).1.1.1.1]
      exact h_four_raw _
    · rw [← (h_311_3 (K + 1)).1.1.1.2.1, ← (h_312_2 (K + 1)).1.1.1.2.1,
          ← (h_313_2 K).1.1.2.1, ← (h_313_3_2 K).1.1.1.2]
      exact h_four_raw _
    · rw [← (h_311_3 K).1.1.2.1.1, ← (h_313_2 K).1.2.1.1,
          ← (h_312_2 K).1.1.2.1.1, ← (h_313_3_2 K).1.1.2.1]
      exact h_four_raw _
    · rw [← h_305_W20 (K + 1), ← (h_311_3 (K + 1)).1.1.2.2.1, ← (h_313_2 K).1.2.2.1,
          ← (h_312_2 (K + 1)).1.1.2.2.1, ← (h_313_3_2 K).1.1.2.2]
      exact h_four_raw _
    · rw [← h_305_U1 K, ← (h_311_3 K).1.2.1.1.1, ← (h_312_2 K).1.2.1.1.1,
          ← (h_313_2 K).2.1.1.1, ← (h_313_3_2 K).1.2.1.1]
      exact h_four_raw _
    · rw [← (h_311_3 (K + 1)).1.2.1.2.1, ← (h_312_2 (K + 1)).1.2.1.2.1,
          ← (h_313_2 K).2.1.2.1, ← (h_313_3_2 K).1.2.1.2]
      exact h_four_raw _
    · rw [← (h_311_3 K).1.2.2.1.1, ← (h_313_2 K).2.2.1.1,
          ← (h_312_2 K).1.2.2.1.1, ← (h_313_3_2 K).1.2.2.1]
      exact h_four_raw _
    · rw [← (h_311_3 (K + 1)).1.2.2.2.1, ← (h_313_2 K).2.2.2.1,
          ← (h_312_2 (K + 1)).1.2.2.2.1, ← (h_313_3_2 K).1.2.2.2]
      exact h_four_raw _
    · rw [← h_305_U2 K, ← (h_311_3 K).2.1.1.1, ← (h_312_2 K).2.1.1.1,
          ← (h_part1_2 K).1.1.1, ← (h_313_3_2 K).2.1.1.1]
      exact h_four_raw _
    · rw [← (h_311_3 (K + 2)).2.1.2.1, ← (h_312_2 (K + 2)).2.1.2.1,
          ← (h_part1_2 K).1.2.1, ← (h_313_3_2 (K + 1)).2.1.2.1]
      exact h_four_raw _
    · rw [← (h_311_3 K).2.2.1.1, ← (h_part1_2 K).2.1.1,
          ← (h_312_2 K).2.2.1.1, ← (h_313_3_2 K).2.2.1.1]
      exact h_four_raw _
    · rw [← (h_311_3 (K + 2)).2.2.2.1, ← (h_part1_2 K).2.2.1,
          ← (h_312_2 (K + 2)).2.2.2.1, ← (h_313_3_2 (K + 1)).2.2.2.1]
      exact h_four_raw _
  exact ⟨⟨h_part1_1, h_part1_2⟩, h_part2, h_part3⟩

/-- **Three-Layer Super-Critical Lattice Collapse and Unconditional Absolute-Difference GCDs (Theorem 315)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, `q = ⌊α * p⌋₊ = c * d`:
1. **Super-Critical Exact `SL₂(ℤ)` Lattice Collapse (`p ≤ K`, `2 * p ≤ K`, `q ≤ K`, `2 * q ≤ K`)**:
   - For all `K ≥ p`, `Ū_{0,K} = L(b * (q_a + 1), K - p)` and `Ū_{1,K} = L(b * (q_a + 1) + 1, K - p)`,
   - For all `K ≥ 2 * p`, `Ū_{2,K} = L(2 * b * (q_a + 1) + 1, K - 2 * p)`, `2 * U₂⁰ + K * (P₂, P₃) = L(2 * b * (q_a + 1), K - 2 * p)`, and `2 * U₂° + K * (P₂, P₃) = L(2 * (b * (q_a + 1) + 1), K - 2 * p)`,
   - For all `K ≥ q`, `W_{0,K} = L(K - q, d * p_c)` and `W_{1,K} = L(K - q, d * p_c + 1)`,
   - For all `K ≥ 2 * q`, `W_{2,K} = L(K - 2 * q, 2 * d * p_c + 1)`, `K * (Q₂, Q₃) + 2 * W₁⁰ = L(K - 2 * q, 2 * d * p_c)`, and `K * (Q₂, Q₃) + 2 * W₁° = L(K - 2 * q, 2 * (d * p_c + 1))`.
2. **Unconditional Absolute-Difference Coordinate GCDs (for all `K : ℕ`)**:
   - `gcd(Ū_{0,K}) = gcd((p - K) + (K - p), b * (q_a + 1))`, `gcd(Ū_{1,K}) = gcd((p - K) + (K - p), b * (q_a + 1) + 1)`, `gcd(Ū_{2,K}) = gcd((2 * p - K) + (K - 2 * p), 2 * b * (q_a + 1) + 1)`,
   - `gcd(2 * U₂⁰ + K * (P₂, P₃)) = gcd((2 * p - K) + (K - 2 * p), 2 * b * (q_a + 1))`, `gcd(2 * U₂° + K * (P₂, P₃)) = gcd((2 * p - K) + (K - 2 * p), 2 * (b * (q_a + 1) + 1))`,
   - `gcd(W_{0,K}) = gcd((q - K) + (K - q), d * p_c)`, `gcd(W_{1,K}) = gcd((q - K) + (K - q), d * p_c + 1)`, `gcd(W_{2,K}) = gcd((2 * q - K) + (K - 2 * q), 2 * d * p_c + 1)`,
   - `gcd(K * (Q₂, Q₃) + 2 * W₁⁰) = gcd((2 * q - K) + (K - 2 * q), 2 * d * p_c)`, `gcd(K * (Q₂, Q₃) + 2 * W₁°) = gcd((2 * q - K) + (K - 2 * q), 2 * (d * p_c + 1))`.
3. **Unconditional Explicit Four-Fold Global Remainder Factorizations of `Ū` and `W` (for all `K : ℕ`)**:
   The four-fold product of the `(p, q)`, `(p, q + 1)`, `(p - 1, q)`, and `(2 * p - 1, 2 * q + 1)` joint GCDs divides:
   - `gcd((p - (K + 1)) + ((K + 1) - p), b * (q_a + 1))` (for `Ū_{0,K+1}`),
   - `gcd((p - (K + 1)) + ((K + 1) - p), b * (q_a + 1) + 1)` (for `Ū_{1,K+1}`),
   - `gcd((2 * p - (K + 2)) + ((K + 2) - 2 * p), 2 * b * (q_a + 1) + 1)` (for `Ū_{2,K+2}`),
   - `gcd((q - K) + (K - q), d * p_c)` (for `W_{0,K}`),
   - `gcd((q - K) + (K - q), d * p_c + 1)` (for `W_{1,K}`),
   - `gcd((2 * q - K) + (K - 2 * q), 2 * d * p_c + 1)` (for `W_{2,K}`). -/
theorem three_layer_super_critical_lattice_collapse_and_unconditional_abs_diff_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let w_a := (P₂ * a) % Q₂
    let s_a := (P₃ * a) % Q₃
    let wbar_a := Q₂ - w_a
    let sbar_a := Q₃ - s_a
    let tbar_a := b * (q_a + 1) - q
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let v_c := (Q₂ * c) % P₂
    let z_c := (Q₃ * c) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    let u_c := d * p_c - p
    q = c * d →
    -- 1. Super-critical exact SL₂(ℤ) lattice collapse (p ≤ K, 2*p ≤ K, q ≤ K, 2*q ≤ K)
    (((∀ K : ℕ, p ≤ K →
         (wbar_a * b + K * P₂ = Q₂ * (b * (q_a + 1)) + P₂ * (K - p) ∧
          sbar_a * b + K * P₃ = Q₃ * (b * (q_a + 1)) + P₃ * (K - p)) ∧
         ((wbar_a * b + Q₂) + K * P₂ = Q₂ * (b * (q_a + 1) + 1) + P₂ * (K - p) ∧
          (sbar_a * b + Q₃) + K * P₃ = Q₃ * (b * (q_a + 1) + 1) + P₃ * (K - p))) ∧
      (∀ K : ℕ, 2 * p ≤ K →
         ((2 * wbar_a * b + Q₂) + K * P₂ = Q₂ * (2 * b * (q_a + 1) + 1) + P₂ * (K - 2 * p) ∧
          (2 * sbar_a * b + Q₃) + K * P₃ = Q₃ * (2 * b * (q_a + 1) + 1) + P₃ * (K - 2 * p)) ∧
         (2 * (wbar_a * b) + K * P₂ = Q₂ * (2 * b * (q_a + 1)) + P₂ * (K - 2 * p) ∧
          2 * (sbar_a * b) + K * P₃ = Q₃ * (2 * b * (q_a + 1)) + P₃ * (K - 2 * p)) ∧
         (2 * (wbar_a * b + Q₂) + K * P₂ = Q₂ * (2 * (b * (q_a + 1) + 1)) + P₂ * (K - 2 * p) ∧
          2 * (sbar_a * b + Q₃) + K * P₃ = Q₃ * (2 * (b * (q_a + 1) + 1)) + P₃ * (K - 2 * p)))) ∧
     ((∀ K : ℕ, q ≤ K →
         (K * Q₂ + w_c * d = Q₂ * (K - q) + P₂ * (d * p_c) ∧
          K * Q₃ + s_c * d = Q₃ * (K - q) + P₃ * (d * p_c)) ∧
         (K * Q₂ + (w_c * d + P₂) = Q₂ * (K - q) + P₂ * (d * p_c + 1) ∧
          K * Q₃ + (s_c * d + P₃) = Q₃ * (K - q) + P₃ * (d * p_c + 1))) ∧
      (∀ K : ℕ, 2 * q ≤ K →
         (K * Q₂ + (2 * w_c * d + P₂) = Q₂ * (K - 2 * q) + P₂ * (2 * d * p_c + 1) ∧
          K * Q₃ + (2 * s_c * d + P₃) = Q₃ * (K - 2 * q) + P₃ * (2 * d * p_c + 1)) ∧
         (K * Q₂ + 2 * (w_c * d) = Q₂ * (K - 2 * q) + P₂ * (2 * d * p_c) ∧
          K * Q₃ + 2 * (s_c * d) = Q₃ * (K - 2 * q) + P₃ * (2 * d * p_c)) ∧
         (K * Q₂ + 2 * (w_c * d + P₂) = Q₂ * (K - 2 * q) + P₂ * (2 * (d * p_c + 1)) ∧
          K * Q₃ + 2 * (s_c * d + P₃) = Q₃ * (K - 2 * q) + P₃ * (2 * (d * p_c + 1)))))) ∧
    -- 2. Unconditional absolute-difference coordinate GCDs (for all K : ℕ)
    (∀ K : ℕ,
      ((Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃) =
          Nat.gcd ((p - K) + (K - p)) (b * (q_a + 1)) ∧
        Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃) =
          Nat.gcd ((p - K) + (K - p)) (b * (q_a + 1) + 1) ∧
        Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃) =
          Nat.gcd ((2 * p - K) + (K - 2 * p)) (2 * b * (q_a + 1) + 1)) ∧
       (Nat.gcd (2 * (wbar_a * b) + K * P₂) (2 * (sbar_a * b) + K * P₃) =
          Nat.gcd ((2 * p - K) + (K - 2 * p)) (2 * b * (q_a + 1)) ∧
        Nat.gcd (2 * (wbar_a * b + Q₂) + K * P₂) (2 * (sbar_a * b + Q₃) + K * P₃) =
          Nat.gcd ((2 * p - K) + (K - 2 * p)) (2 * (b * (q_a + 1) + 1)))) ∧
      ((Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d) =
          Nat.gcd ((q - K) + (K - q)) (d * p_c) ∧
        Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)) =
          Nat.gcd ((q - K) + (K - q)) (d * p_c + 1) ∧
        Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)) =
          Nat.gcd ((2 * q - K) + (K - 2 * q)) (2 * d * p_c + 1)) ∧
       (Nat.gcd (K * Q₂ + 2 * (w_c * d)) (K * Q₃ + 2 * (s_c * d)) =
          Nat.gcd ((2 * q - K) + (K - 2 * q)) (2 * d * p_c) ∧
        Nat.gcd (K * Q₂ + 2 * (w_c * d + P₂)) (K * Q₃ + 2 * (s_c * d + P₃)) =
          Nat.gcd ((2 * q - K) + (K - 2 * q)) (2 * (d * p_c + 1))))) ∧
    -- 3. Unconditional explicit four-fold global remainder factorizations of Ū and W (for all K : ℕ)
    (∀ K : ℕ,
      (Nat.gcd (Nat.gcd tbar_a (K + 1)) (Nat.gcd p q) *
       Nat.gcd (Nat.gcd (tbar_a - 1) (K + 1)) (Nat.gcd p (q + 1)) *
       Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd (p - 1) q) *
       Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
         Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (b * (q_a + 1)) ∧
       Nat.gcd (Nat.gcd (tbar_a + 1) (K + 1)) (Nat.gcd p q) *
       Nat.gcd (Nat.gcd tbar_a (K + 1)) (Nat.gcd p (q + 1)) *
       Nat.gcd (Nat.gcd (tbar_a + 1) K) (Nat.gcd (p - 1) q) *
       Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
         Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (b * (q_a + 1) + 1) ∧
       Nat.gcd (Nat.gcd (2 * tbar_a + 1) (K + 2)) (Nat.gcd p q) *
       Nat.gcd (Nat.gcd (2 * tbar_a - 1) (K + 2)) (Nat.gcd p (q + 1)) *
       Nat.gcd (Nat.gcd (2 * tbar_a + 1) K) (Nat.gcd (p - 1) q) *
       Nat.gcd (Nat.gcd (2 * tbar_a) (K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
         Nat.gcd ((2 * p - (K + 2)) + ((K + 2) - 2 * p)) (2 * b * (q_a + 1) + 1)) ∧
      (Nat.gcd (Nat.gcd K u_c) (Nat.gcd p q) *
       Nat.gcd (Nat.gcd (K + 1) u_c) (Nat.gcd p (q + 1)) *
       Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd (p - 1) q) *
       Nat.gcd (Nat.gcd (2 * K + 1) (2 * u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
         Nat.gcd ((q - K) + (K - q)) (d * p_c) ∧
       Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd p q) *
       Nat.gcd (Nat.gcd (K + 1) (u_c + 1)) (Nat.gcd p (q + 1)) *
       Nat.gcd (Nat.gcd K (u_c + 2)) (Nat.gcd (p - 1) q) *
       Nat.gcd (Nat.gcd (2 * K + 1) (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
         Nat.gcd ((q - K) + (K - q)) (d * p_c + 1) ∧
       Nat.gcd (Nat.gcd K (2 * u_c + 1)) (Nat.gcd p q) *
       Nat.gcd (Nat.gcd (K + 2) (2 * u_c + 1)) (Nat.gcd p (q + 1)) *
       Nat.gcd (Nat.gcd K (2 * u_c + 3)) (Nat.gcd (p - 1) q) *
       Nat.gcd (Nat.gcd (K + 1) (2 * u_c + 2)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
         Nat.gcd ((2 * q - K) + (K - 2 * q)) (2 * d * p_c + 1))) := by
  intro q q_a w_a s_a wbar_a sbar_a tbar_a k_c p_c v_c z_c w_c s_c u_c hq_fac
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u2_inv1 : (2 * wbar_a * b + Q₂) + 2 * p * P₂ = (2 * b * (q_a + 1) + 1) * Q₂ := h_277.1.2.1.1
  have h_u2_inv2 : (2 * sbar_a * b + Q₃) + 2 * p * P₃ = (2 * b * (q_a + 1) + 1) * Q₃ := h_277.1.2.1.2
  have h_w1_inv1 : (2 * w_c * d + P₂) + 2 * q * Q₂ = (2 * d * p_c + 1) * P₂ := h_277.1.2.2.1.1
  have h_w1_inv2 : (2 * s_c * d + P₃) + 2 * q * Q₃ = (2 * d * p_c + 1) * P₃ := h_277.1.2.2.1.2
  clear h_277
  have h_280 := single_shifted_cofactor_vectors_unimodular_inversion_and_inter_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u2o_inv1 : (wbar_a * b + Q₂) + p * P₂ = (b * (q_a + 1) + 1) * Q₂ := h_280.1.1.2.1
  have h_u2o_inv2 : (sbar_a * b + Q₃) + p * P₃ = (b * (q_a + 1) + 1) * Q₃ := h_280.1.1.2.2
  have h_w1o_inv1 : (w_c * d + P₂) + q * Q₂ = (d * p_c + 1) * P₂ := h_280.1.2.1.1
  have h_w1o_inv2 : (s_c * d + P₃) + q * Q₃ = (d * p_c + 1) * P₃ := h_280.1.2.1.2
  clear h_280
  have h_283 := unshifted_cofactor_vectors_unimodular_inversion_and_three_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u2z_inv1 : wbar_a * b + p * P₂ = b * (q_a + 1) * Q₂ := h_283.1.1.2.1
  have h_u2z_inv2 : sbar_a * b + p * P₃ = b * (q_a + 1) * Q₃ := h_283.1.1.2.2
  have h_w1z_inv1 : w_c * d + q * Q₂ = d * p_c * P₂ := h_283.1.2.1.1
  have h_w1z_inv2 : s_c * d + q * Q₃ = d * p_c * P₃ := h_283.1.2.1.2
  clear h_283
  have h_306 := three_layer_subtractive_convergent_shifted_cofactor_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_306_U1 := h_306.1.1
  have h_306_U2 := h_306.1.2
  have h_306_W1 := h_306.2.1.1
  have h_306_W2 := h_306.2.1.2
  clear h_306
  have h_314 := three_layer_universal_layer_two_cross_complementary_and_fourfold_factorizations_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_314_3 := h_314.2.2
  clear h_314
  -- 1. Super-critical exact SL₂(ℤ) lattice collapse
  have h_part1 :
      (((∀ K : ℕ, p ≤ K →
           (wbar_a * b + K * P₂ = Q₂ * (b * (q_a + 1)) + P₂ * (K - p) ∧
            sbar_a * b + K * P₃ = Q₃ * (b * (q_a + 1)) + P₃ * (K - p)) ∧
           ((wbar_a * b + Q₂) + K * P₂ = Q₂ * (b * (q_a + 1) + 1) + P₂ * (K - p) ∧
            (sbar_a * b + Q₃) + K * P₃ = Q₃ * (b * (q_a + 1) + 1) + P₃ * (K - p))) ∧
        (∀ K : ℕ, 2 * p ≤ K →
           ((2 * wbar_a * b + Q₂) + K * P₂ = Q₂ * (2 * b * (q_a + 1) + 1) + P₂ * (K - 2 * p) ∧
            (2 * sbar_a * b + Q₃) + K * P₃ = Q₃ * (2 * b * (q_a + 1) + 1) + P₃ * (K - 2 * p)) ∧
           (2 * (wbar_a * b) + K * P₂ = Q₂ * (2 * b * (q_a + 1)) + P₂ * (K - 2 * p) ∧
            2 * (sbar_a * b) + K * P₃ = Q₃ * (2 * b * (q_a + 1)) + P₃ * (K - 2 * p)) ∧
           (2 * (wbar_a * b + Q₂) + K * P₂ = Q₂ * (2 * (b * (q_a + 1) + 1)) + P₂ * (K - 2 * p) ∧
            2 * (sbar_a * b + Q₃) + K * P₃ = Q₃ * (2 * (b * (q_a + 1) + 1)) + P₃ * (K - 2 * p)))) ∧
       ((∀ K : ℕ, q ≤ K →
           (K * Q₂ + w_c * d = Q₂ * (K - q) + P₂ * (d * p_c) ∧
            K * Q₃ + s_c * d = Q₃ * (K - q) + P₃ * (d * p_c)) ∧
           (K * Q₂ + (w_c * d + P₂) = Q₂ * (K - q) + P₂ * (d * p_c + 1) ∧
            K * Q₃ + (s_c * d + P₃) = Q₃ * (K - q) + P₃ * (d * p_c + 1))) ∧
        (∀ K : ℕ, 2 * q ≤ K →
           (K * Q₂ + (2 * w_c * d + P₂) = Q₂ * (K - 2 * q) + P₂ * (2 * d * p_c + 1) ∧
            K * Q₃ + (2 * s_c * d + P₃) = Q₃ * (K - 2 * q) + P₃ * (2 * d * p_c + 1)) ∧
           (K * Q₂ + 2 * (w_c * d) = Q₂ * (K - 2 * q) + P₂ * (2 * d * p_c) ∧
            K * Q₃ + 2 * (s_c * d) = Q₃ * (K - 2 * q) + P₃ * (2 * d * p_c)) ∧
           (K * Q₂ + 2 * (w_c * d + P₂) = Q₂ * (K - 2 * q) + P₂ * (2 * (d * p_c + 1)) ∧
            K * Q₃ + 2 * (s_c * d + P₃) = Q₃ * (K - 2 * q) + P₃ * (2 * (d * p_c + 1)))))) := by
    refine ⟨⟨fun K hK => ?_, fun K hK => ?_⟩, ⟨fun K hK => ?_, fun K hK => ?_⟩⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
      rw [Nat.add_sub_cancel_left]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · calc wbar_a * b + (p + m) * P₂ = (wbar_a * b + p * P₂) + P₂ * m := by ring
          _ = Q₂ * (b * (q_a + 1)) + P₂ * m := by rw [h_u2z_inv1]; ring
      · calc sbar_a * b + (p + m) * P₃ = (sbar_a * b + p * P₃) + P₃ * m := by ring
          _ = Q₃ * (b * (q_a + 1)) + P₃ * m := by rw [h_u2z_inv2]; ring
      · calc (wbar_a * b + Q₂) + (p + m) * P₂ = ((wbar_a * b + Q₂) + p * P₂) + P₂ * m := by ring
          _ = Q₂ * (b * (q_a + 1) + 1) + P₂ * m := by rw [h_u2o_inv1]; ring
      · calc (sbar_a * b + Q₃) + (p + m) * P₃ = ((sbar_a * b + Q₃) + p * P₃) + P₃ * m := by ring
          _ = Q₃ * (b * (q_a + 1) + 1) + P₃ * m := by rw [h_u2o_inv2]; ring
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
      rw [Nat.add_sub_cancel_left]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · calc (2 * wbar_a * b + Q₂) + (2 * p + m) * P₂
            = ((2 * wbar_a * b + Q₂) + 2 * p * P₂) + P₂ * m := by ring
          _ = Q₂ * (2 * b * (q_a + 1) + 1) + P₂ * m := by rw [h_u2_inv1]; ring
      · calc (2 * sbar_a * b + Q₃) + (2 * p + m) * P₃
            = ((2 * sbar_a * b + Q₃) + 2 * p * P₃) + P₃ * m := by ring
          _ = Q₃ * (2 * b * (q_a + 1) + 1) + P₃ * m := by rw [h_u2_inv2]; ring
      · calc 2 * (wbar_a * b) + (2 * p + m) * P₂
            = 2 * (wbar_a * b + p * P₂) + P₂ * m := by ring
          _ = Q₂ * (2 * b * (q_a + 1)) + P₂ * m := by rw [h_u2z_inv1]; ring
      · calc 2 * (sbar_a * b) + (2 * p + m) * P₃
            = 2 * (sbar_a * b + p * P₃) + P₃ * m := by ring
          _ = Q₃ * (2 * b * (q_a + 1)) + P₃ * m := by rw [h_u2z_inv2]; ring
      · calc 2 * (wbar_a * b + Q₂) + (2 * p + m) * P₂
            = 2 * ((wbar_a * b + Q₂) + p * P₂) + P₂ * m := by ring
          _ = Q₂ * (2 * (b * (q_a + 1) + 1)) + P₂ * m := by rw [h_u2o_inv1]; ring
      · calc 2 * (sbar_a * b + Q₃) + (2 * p + m) * P₃
            = 2 * ((sbar_a * b + Q₃) + p * P₃) + P₃ * m := by ring
          _ = Q₃ * (2 * (b * (q_a + 1) + 1)) + P₃ * m := by rw [h_u2o_inv2]; ring
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
      rw [Nat.add_sub_cancel_left]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · calc (q + m) * Q₂ + w_c * d = Q₂ * m + (w_c * d + q * Q₂) := by ring
          _ = Q₂ * m + P₂ * (d * p_c) := by rw [h_w1z_inv1]; ring
      · calc (q + m) * Q₃ + s_c * d = Q₃ * m + (s_c * d + q * Q₃) := by ring
          _ = Q₃ * m + P₃ * (d * p_c) := by rw [h_w1z_inv2]; ring
      · calc (q + m) * Q₂ + (w_c * d + P₂) = Q₂ * m + ((w_c * d + P₂) + q * Q₂) := by ring
          _ = Q₂ * m + P₂ * (d * p_c + 1) := by rw [h_w1o_inv1]; ring
      · calc (q + m) * Q₃ + (s_c * d + P₃) = Q₃ * m + ((s_c * d + P₃) + q * Q₃) := by ring
          _ = Q₃ * m + P₃ * (d * p_c + 1) := by rw [h_w1o_inv2]; ring
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
      rw [Nat.add_sub_cancel_left]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · calc (2 * q + m) * Q₂ + (2 * w_c * d + P₂)
            = Q₂ * m + ((2 * w_c * d + P₂) + 2 * q * Q₂) := by ring
          _ = Q₂ * m + P₂ * (2 * d * p_c + 1) := by rw [h_w1_inv1]; ring
      · calc (2 * q + m) * Q₃ + (2 * s_c * d + P₃)
            = Q₃ * m + ((2 * s_c * d + P₃) + 2 * q * Q₃) := by ring
          _ = Q₃ * m + P₃ * (2 * d * p_c + 1) := by rw [h_w1_inv2]; ring
      · calc (2 * q + m) * Q₂ + 2 * (w_c * d)
            = Q₂ * m + 2 * (w_c * d + q * Q₂) := by ring
          _ = Q₂ * m + P₂ * (2 * d * p_c) := by rw [h_w1z_inv1]; ring
      · calc (2 * q + m) * Q₃ + 2 * (s_c * d)
            = Q₃ * m + 2 * (s_c * d + q * Q₃) := by ring
          _ = Q₃ * m + P₃ * (2 * d * p_c) := by rw [h_w1z_inv2]; ring
      · calc (2 * q + m) * Q₂ + 2 * (w_c * d + P₂)
            = Q₂ * m + 2 * ((w_c * d + P₂) + q * Q₂) := by ring
          _ = Q₂ * m + P₂ * (2 * (d * p_c + 1)) := by rw [h_w1o_inv1]; ring
      · calc (2 * q + m) * Q₃ + 2 * (s_c * d + P₃)
            = Q₃ * m + 2 * ((s_c * d + P₃) + q * Q₃) := by ring
          _ = Q₃ * m + P₃ * (2 * (d * p_c + 1)) := by rw [h_w1o_inv2]; ring
  -- 2. Unconditional absolute-difference coordinate GCDs (for all K : ℕ)
  have h_gcd_sl2 : ∀ u v : ℕ,
      Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · have h1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          P₃ * (Q₂ * u + P₂ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) P₃
      have h2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          P₂ * (Q₃ * u + P₃ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) P₂
      have h_id_u : P₂ * (Q₃ * u + P₃ * v) + u = P₃ * (Q₂ * u + P₂ * v) := by
        calc P₂ * (Q₃ * u + P₃ * v) + u = (Q₃ * P₂ + 1) * u + P₂ * P₃ * v := by ring
          _ = (P₃ * Q₂) * u + P₂ * P₃ * v := by rw [← h_det3]
          _ = P₃ * (Q₂ * u + P₂ * v) := by ring
      have hu : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ u :=
        (Nat.dvd_add_right h2).mp (h_id_u.symm ▸ h1)
      have h3 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          Q₃ * (Q₂ * u + P₂ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) Q₃
      have h4 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣
          Q₂ * (Q₃ * u + P₃ * v) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) Q₂
      have h_id_v : Q₃ * (Q₂ * u + P₂ * v) + v = Q₂ * (Q₃ * u + P₃ * v) := by
        calc Q₃ * (Q₂ * u + P₂ * v) + v = Q₂ * Q₃ * u + (Q₃ * P₂ + 1) * v := by ring
          _ = Q₂ * Q₃ * u + (P₃ * Q₂) * v := by rw [← h_det3]
          _ = Q₂ * (Q₃ * u + P₃ * v) := by ring
      have hv : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ v :=
        (Nat.dvd_add_right h3).mp (h_id_v.symm ▸ h4)
      exact Nat.dvd_gcd hu hv
    · exact Nat.dvd_gcd
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₂)
                 (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₂))
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₃)
                 (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₃))
  have h_part2 : ∀ K : ℕ,
      ((Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃) =
          Nat.gcd ((p - K) + (K - p)) (b * (q_a + 1)) ∧
        Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃) =
          Nat.gcd ((p - K) + (K - p)) (b * (q_a + 1) + 1) ∧
        Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃) =
          Nat.gcd ((2 * p - K) + (K - 2 * p)) (2 * b * (q_a + 1) + 1)) ∧
       (Nat.gcd (2 * (wbar_a * b) + K * P₂) (2 * (sbar_a * b) + K * P₃) =
          Nat.gcd ((2 * p - K) + (K - 2 * p)) (2 * b * (q_a + 1)) ∧
        Nat.gcd (2 * (wbar_a * b + Q₂) + K * P₂) (2 * (sbar_a * b + Q₃) + K * P₃) =
          Nat.gcd ((2 * p - K) + (K - 2 * p)) (2 * (b * (q_a + 1) + 1)))) ∧
      ((Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d) =
          Nat.gcd ((q - K) + (K - q)) (d * p_c) ∧
        Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)) =
          Nat.gcd ((q - K) + (K - q)) (d * p_c + 1) ∧
        Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)) =
          Nat.gcd ((2 * q - K) + (K - 2 * q)) (2 * d * p_c + 1)) ∧
       (Nat.gcd (K * Q₂ + 2 * (w_c * d)) (K * Q₃ + 2 * (s_c * d)) =
          Nat.gcd ((2 * q - K) + (K - 2 * q)) (2 * d * p_c) ∧
        Nat.gcd (K * Q₂ + 2 * (w_c * d + P₂)) (K * Q₃ + 2 * (s_c * d + P₃)) =
          Nat.gcd ((2 * q - K) + (K - 2 * q)) (2 * (d * p_c + 1)))) := by
    intro K
    refine ⟨?_, ?_⟩
    · have h_p :
          Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃) =
            Nat.gcd ((p - K) + (K - p)) (b * (q_a + 1)) ∧
          Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃) =
            Nat.gcd ((p - K) + (K - p)) (b * (q_a + 1) + 1) := by
        rcases le_total K p with hK | hK
        · rw [Nat.sub_eq_zero_of_le hK, add_zero]
          exact h_306_U1 K hK
        · rw [Nat.sub_eq_zero_of_le hK, zero_add]
          have hc := h_part1.1.1 K hK
          refine ⟨?_, ?_⟩
          · rw [hc.1.1, hc.1.2, h_gcd_sl2, Nat.gcd_comm]
          · rw [hc.2.1, hc.2.2, h_gcd_sl2, Nat.gcd_comm]
      have h_2p :
          Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃) =
            Nat.gcd ((2 * p - K) + (K - 2 * p)) (2 * b * (q_a + 1) + 1) ∧
          Nat.gcd (2 * (wbar_a * b) + K * P₂) (2 * (sbar_a * b) + K * P₃) =
            Nat.gcd ((2 * p - K) + (K - 2 * p)) (2 * b * (q_a + 1)) ∧
          Nat.gcd (2 * (wbar_a * b + Q₂) + K * P₂) (2 * (sbar_a * b + Q₃) + K * P₃) =
            Nat.gcd ((2 * p - K) + (K - 2 * p)) (2 * (b * (q_a + 1) + 1)) := by
        rcases le_total K (2 * p) with hK | hK
        · rw [Nat.sub_eq_zero_of_le hK, add_zero]
          exact h_306_U2 K hK
        · rw [Nat.sub_eq_zero_of_le hK, zero_add]
          have hc := h_part1.1.2 K hK
          refine ⟨?_, ?_, ?_⟩
          · rw [hc.1.1, hc.1.2, h_gcd_sl2, Nat.gcd_comm]
          · rw [hc.2.1.1, hc.2.1.2, h_gcd_sl2, Nat.gcd_comm]
          · rw [hc.2.2.1, hc.2.2.2, h_gcd_sl2, Nat.gcd_comm]
      exact ⟨⟨h_p.1, h_p.2, h_2p.1⟩, ⟨h_2p.2.1, h_2p.2.2⟩⟩
    · have h_q :
          Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d) =
            Nat.gcd ((q - K) + (K - q)) (d * p_c) ∧
          Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)) =
            Nat.gcd ((q - K) + (K - q)) (d * p_c + 1) := by
        rcases le_total K q with hK | hK
        · rw [Nat.sub_eq_zero_of_le hK, add_zero]
          exact h_306_W1 K hK
        · rw [Nat.sub_eq_zero_of_le hK, zero_add]
          have hc := h_part1.2.1 K hK
          refine ⟨?_, ?_⟩
          · rw [hc.1.1, hc.1.2, h_gcd_sl2]
          · rw [hc.2.1, hc.2.2, h_gcd_sl2]
      have h_2q :
          Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)) =
            Nat.gcd ((2 * q - K) + (K - 2 * q)) (2 * d * p_c + 1) ∧
          Nat.gcd (K * Q₂ + 2 * (w_c * d)) (K * Q₃ + 2 * (s_c * d)) =
            Nat.gcd ((2 * q - K) + (K - 2 * q)) (2 * d * p_c) ∧
          Nat.gcd (K * Q₂ + 2 * (w_c * d + P₂)) (K * Q₃ + 2 * (s_c * d + P₃)) =
            Nat.gcd ((2 * q - K) + (K - 2 * q)) (2 * (d * p_c + 1)) := by
        rcases le_total K (2 * q) with hK | hK
        · rw [Nat.sub_eq_zero_of_le hK, add_zero]
          exact h_306_W2 K hK
        · rw [Nat.sub_eq_zero_of_le hK, zero_add]
          have hc := h_part1.2.2 K hK
          refine ⟨?_, ?_, ?_⟩
          · rw [hc.1.1, hc.1.2, h_gcd_sl2]
          · rw [hc.2.1.1, hc.2.1.2, h_gcd_sl2]
          · rw [hc.2.2.1, hc.2.2.2, h_gcd_sl2]
      exact ⟨⟨h_q.1, h_q.2, h_2q.1⟩, ⟨h_2q.2.1, h_2q.2.2⟩⟩
  -- 3. Unconditional explicit four-fold global remainder factorizations of Ū and W
  have h_part3 : ∀ K : ℕ,
      (Nat.gcd (Nat.gcd tbar_a (K + 1)) (Nat.gcd p q) *
       Nat.gcd (Nat.gcd (tbar_a - 1) (K + 1)) (Nat.gcd p (q + 1)) *
       Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd (p - 1) q) *
       Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
         Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (b * (q_a + 1)) ∧
       Nat.gcd (Nat.gcd (tbar_a + 1) (K + 1)) (Nat.gcd p q) *
       Nat.gcd (Nat.gcd tbar_a (K + 1)) (Nat.gcd p (q + 1)) *
       Nat.gcd (Nat.gcd (tbar_a + 1) K) (Nat.gcd (p - 1) q) *
       Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
         Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (b * (q_a + 1) + 1) ∧
       Nat.gcd (Nat.gcd (2 * tbar_a + 1) (K + 2)) (Nat.gcd p q) *
       Nat.gcd (Nat.gcd (2 * tbar_a - 1) (K + 2)) (Nat.gcd p (q + 1)) *
       Nat.gcd (Nat.gcd (2 * tbar_a + 1) K) (Nat.gcd (p - 1) q) *
       Nat.gcd (Nat.gcd (2 * tbar_a) (K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
         Nat.gcd ((2 * p - (K + 2)) + ((K + 2) - 2 * p)) (2 * b * (q_a + 1) + 1)) ∧
      (Nat.gcd (Nat.gcd K u_c) (Nat.gcd p q) *
       Nat.gcd (Nat.gcd (K + 1) u_c) (Nat.gcd p (q + 1)) *
       Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd (p - 1) q) *
       Nat.gcd (Nat.gcd (2 * K + 1) (2 * u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
         Nat.gcd ((q - K) + (K - q)) (d * p_c) ∧
       Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd p q) *
       Nat.gcd (Nat.gcd (K + 1) (u_c + 1)) (Nat.gcd p (q + 1)) *
       Nat.gcd (Nat.gcd K (u_c + 2)) (Nat.gcd (p - 1) q) *
       Nat.gcd (Nat.gcd (2 * K + 1) (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
         Nat.gcd ((q - K) + (K - q)) (d * p_c + 1) ∧
       Nat.gcd (Nat.gcd K (2 * u_c + 1)) (Nat.gcd p q) *
       Nat.gcd (Nat.gcd (K + 2) (2 * u_c + 1)) (Nat.gcd p (q + 1)) *
       Nat.gcd (Nat.gcd K (2 * u_c + 3)) (Nat.gcd (p - 1) q) *
       Nat.gcd (Nat.gcd (K + 1) (2 * u_c + 2)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣
         Nat.gcd ((2 * q - K) + (K - 2 * q)) (2 * d * p_c + 1)) := by
    intro K
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [← (h_part2 (K + 1)).1.1.1]
      exact (h_314_3 K).1.1.1.2
    · rw [← (h_part2 (K + 1)).1.1.2.1]
      exact (h_314_3 K).1.2.1.2
    · rw [← (h_part2 (K + 2)).1.1.2.2]
      exact (h_314_3 K).2.1.2
    · rw [← (h_part2 K).2.1.1]
      exact (h_314_3 K).1.1.2.1
    · rw [← (h_part2 K).2.1.2.1]
      exact (h_314_3 K).1.2.2.1
    · rw [← (h_part2 K).2.1.2.2]
      exact (h_314_3 K).2.2.1
  exact ⟨h_part1, h_part2, h_part3⟩

/-- **Three-Layer Scaled-Quotient Global-Remainder GCDs and Four-Fold Pairwise-Coprime
    Factorizations** (Theorem 316):
    For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = c * d`, the 4 pairwise-coprime
    global remainder GCDs
    `G₀₀ = gcd(p, q)`, `G₀₁ = gcd(p, q + 1)`, `G₁₀ = gcd(p - 1, q)`,
    `G₂₂ = gcd(2 * p - 1, 2 * q + 1)`
    satisfy all 48 exact quotient-to-remainder GCD collapse identities and all 12 four-fold
    pairwise-coprime global remainder factorizations across the 12 three-layer scaled quotients:
    1. `(a, b)` scaled quotients `b * q_a`, `b * q_a - 1`, `2 * b * q_a - 1`,
       `b * (q_a + 1)`, `b * (q_a + 1) + 1`, `2 * b * (q_a + 1) + 1` (24 GCDs + 6 factorizations);
    2. `(c, d)` scaled quotients `d * p_c`, `d * p_c + 1`, `2 * d * p_c + 1`, `d * k_c`
       (16 unconditional GCDs + 4 factorizations), plus `d * k_c - 1` and `2 * d * k_c - 1`
       when `1 ≤ k_c` (8 GCDs + 2 factorizations). -/
theorem three_layer_scaled_quotient_global_remainder_gcds_and_fourfold_factorizations_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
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
    q = c * d →
    -- 1. (a, b) scaled quotients: 24 exact global-remainder GCDs and 6 four-fold factorizations
    ((((Nat.gcd (b * q_a) (Nat.gcd p q) = Nat.gcd t_a (Nat.gcd p q) ∧
        Nat.gcd (b * q_a) (Nat.gcd p (q + 1)) = Nat.gcd (t_a + 1) (Nat.gcd p (q + 1)) ∧
        Nat.gcd (b * q_a) (Nat.gcd (p - 1) q) = Nat.gcd t_a (Nat.gcd (p - 1) q) ∧
        Nat.gcd (b * q_a) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (2 * t_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd t_a (Nat.gcd p q) *
       Nat.gcd (t_a + 1) (Nat.gcd p (q + 1)) *
       Nat.gcd t_a (Nat.gcd (p - 1) q) *
       Nat.gcd (2 * t_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ b * q_a) ∧
      ((Nat.gcd (b * q_a - 1) (Nat.gcd p q) = Nat.gcd (t_a + 1) (Nat.gcd p q) ∧
        Nat.gcd (b * q_a - 1) (Nat.gcd p (q + 1)) = Nat.gcd (t_a + 2) (Nat.gcd p (q + 1)) ∧
        Nat.gcd (b * q_a - 1) (Nat.gcd (p - 1) q) = Nat.gcd (t_a + 1) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (b * q_a - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (2 * t_a + 3) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd (t_a + 1) (Nat.gcd p q) *
       Nat.gcd (t_a + 2) (Nat.gcd p (q + 1)) *
       Nat.gcd (t_a + 1) (Nat.gcd (p - 1) q) *
       Nat.gcd (2 * t_a + 3) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ b * q_a - 1) ∧
      ((Nat.gcd (2 * b * q_a - 1) (Nat.gcd p q) = Nat.gcd (2 * t_a + 1) (Nat.gcd p q) ∧
        Nat.gcd (2 * b * q_a - 1) (Nat.gcd p (q + 1)) = Nat.gcd (2 * t_a + 3) (Nat.gcd p (q + 1)) ∧
        Nat.gcd (2 * b * q_a - 1) (Nat.gcd (p - 1) q) = Nat.gcd (2 * t_a + 1) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (2 * b * q_a - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (t_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd (2 * t_a + 1) (Nat.gcd p q) *
       Nat.gcd (2 * t_a + 3) (Nat.gcd p (q + 1)) *
       Nat.gcd (2 * t_a + 1) (Nat.gcd (p - 1) q) *
       Nat.gcd (t_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ 2 * b * q_a - 1)) ∧
     (((Nat.gcd (b * (q_a + 1)) (Nat.gcd p q) = Nat.gcd tbar_a (Nat.gcd p q) ∧
        Nat.gcd (b * (q_a + 1)) (Nat.gcd p (q + 1)) = Nat.gcd (tbar_a - 1) (Nat.gcd p (q + 1)) ∧
        Nat.gcd (b * (q_a + 1)) (Nat.gcd (p - 1) q) = Nat.gcd tbar_a (Nat.gcd (p - 1) q) ∧
        Nat.gcd (b * (q_a + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (2 * tbar_a - 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd tbar_a (Nat.gcd p q) *
       Nat.gcd (tbar_a - 1) (Nat.gcd p (q + 1)) *
       Nat.gcd tbar_a (Nat.gcd (p - 1) q) *
       Nat.gcd (2 * tbar_a - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ b * (q_a + 1)) ∧
      ((Nat.gcd (b * (q_a + 1) + 1) (Nat.gcd p q) = Nat.gcd (tbar_a + 1) (Nat.gcd p q) ∧
        Nat.gcd (b * (q_a + 1) + 1) (Nat.gcd p (q + 1)) = Nat.gcd tbar_a (Nat.gcd p (q + 1)) ∧
        Nat.gcd (b * (q_a + 1) + 1) (Nat.gcd (p - 1) q) = Nat.gcd (tbar_a + 1) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (b * (q_a + 1) + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (2 * tbar_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd (tbar_a + 1) (Nat.gcd p q) *
       Nat.gcd tbar_a (Nat.gcd p (q + 1)) *
       Nat.gcd (tbar_a + 1) (Nat.gcd (p - 1) q) *
       Nat.gcd (2 * tbar_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ b * (q_a + 1) + 1) ∧
      ((Nat.gcd (2 * b * (q_a + 1) + 1) (Nat.gcd p q) = Nat.gcd (2 * tbar_a + 1) (Nat.gcd p q) ∧
        Nat.gcd (2 * b * (q_a + 1) + 1) (Nat.gcd p (q + 1)) = Nat.gcd (2 * tbar_a - 1) (Nat.gcd p (q + 1)) ∧
        Nat.gcd (2 * b * (q_a + 1) + 1) (Nat.gcd (p - 1) q) = Nat.gcd (2 * tbar_a + 1) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (2 * b * (q_a + 1) + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd tbar_a (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd (2 * tbar_a + 1) (Nat.gcd p q) *
       Nat.gcd (2 * tbar_a - 1) (Nat.gcd p (q + 1)) *
       Nat.gcd (2 * tbar_a + 1) (Nat.gcd (p - 1) q) *
       Nat.gcd tbar_a (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ 2 * b * (q_a + 1) + 1))) ∧
    -- 2. (c, d) scaled quotients: 24 exact global-remainder GCDs and 6 four-fold factorizations
    ((((Nat.gcd (d * p_c) (Nat.gcd p q) = Nat.gcd u_c (Nat.gcd p q) ∧
        Nat.gcd (d * p_c) (Nat.gcd p (q + 1)) = Nat.gcd u_c (Nat.gcd p (q + 1)) ∧
        Nat.gcd (d * p_c) (Nat.gcd (p - 1) q) = Nat.gcd (u_c + 1) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (d * p_c) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (2 * u_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd u_c (Nat.gcd p q) *
       Nat.gcd u_c (Nat.gcd p (q + 1)) *
       Nat.gcd (u_c + 1) (Nat.gcd (p - 1) q) *
       Nat.gcd (2 * u_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ d * p_c) ∧
      ((Nat.gcd (d * p_c + 1) (Nat.gcd p q) = Nat.gcd (u_c + 1) (Nat.gcd p q) ∧
        Nat.gcd (d * p_c + 1) (Nat.gcd p (q + 1)) = Nat.gcd (u_c + 1) (Nat.gcd p (q + 1)) ∧
        Nat.gcd (d * p_c + 1) (Nat.gcd (p - 1) q) = Nat.gcd (u_c + 2) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (d * p_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (2 * u_c + 3) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd (u_c + 1) (Nat.gcd p q) *
       Nat.gcd (u_c + 1) (Nat.gcd p (q + 1)) *
       Nat.gcd (u_c + 2) (Nat.gcd (p - 1) q) *
       Nat.gcd (2 * u_c + 3) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ d * p_c + 1) ∧
      ((Nat.gcd (2 * d * p_c + 1) (Nat.gcd p q) = Nat.gcd (2 * u_c + 1) (Nat.gcd p q) ∧
        Nat.gcd (2 * d * p_c + 1) (Nat.gcd p (q + 1)) = Nat.gcd (2 * u_c + 1) (Nat.gcd p (q + 1)) ∧
        Nat.gcd (2 * d * p_c + 1) (Nat.gcd (p - 1) q) = Nat.gcd (2 * u_c + 3) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (2 * d * p_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (u_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd (2 * u_c + 1) (Nat.gcd p q) *
       Nat.gcd (2 * u_c + 1) (Nat.gcd p (q + 1)) *
       Nat.gcd (2 * u_c + 3) (Nat.gcd (p - 1) q) *
       Nat.gcd (u_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ 2 * d * p_c + 1)) ∧
     (((Nat.gcd (d * k_c) (Nat.gcd p q) = Nat.gcd r_c (Nat.gcd p q) ∧
        Nat.gcd (d * k_c) (Nat.gcd p (q + 1)) = Nat.gcd r_c (Nat.gcd p (q + 1)) ∧
        Nat.gcd (d * k_c) (Nat.gcd (p - 1) q) = Nat.gcd (r_c - 1) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (d * k_c) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (2 * r_c - 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd r_c (Nat.gcd p q) *
       Nat.gcd r_c (Nat.gcd p (q + 1)) *
       Nat.gcd (r_c - 1) (Nat.gcd (p - 1) q) *
       Nat.gcd (2 * r_c - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ d * k_c) ∧
      (1 ≤ k_c →
       ((Nat.gcd (d * k_c - 1) (Nat.gcd p q) = Nat.gcd (r_c + 1) (Nat.gcd p q) ∧
         Nat.gcd (d * k_c - 1) (Nat.gcd p (q + 1)) = Nat.gcd (r_c + 1) (Nat.gcd p (q + 1)) ∧
         Nat.gcd (d * k_c - 1) (Nat.gcd (p - 1) q) = Nat.gcd r_c (Nat.gcd (p - 1) q) ∧
         Nat.gcd (d * k_c - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
           Nat.gcd (2 * r_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
        Nat.gcd (r_c + 1) (Nat.gcd p q) *
        Nat.gcd (r_c + 1) (Nat.gcd p (q + 1)) *
        Nat.gcd r_c (Nat.gcd (p - 1) q) *
        Nat.gcd (2 * r_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ d * k_c - 1) ∧
       ((Nat.gcd (2 * d * k_c - 1) (Nat.gcd p q) = Nat.gcd (2 * r_c + 1) (Nat.gcd p q) ∧
         Nat.gcd (2 * d * k_c - 1) (Nat.gcd p (q + 1)) = Nat.gcd (2 * r_c + 1) (Nat.gcd p (q + 1)) ∧
         Nat.gcd (2 * d * k_c - 1) (Nat.gcd (p - 1) q) = Nat.gcd (2 * r_c - 1) (Nat.gcd (p - 1) q) ∧
         Nat.gcd (2 * d * k_c - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
           Nat.gcd r_c (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
        Nat.gcd (2 * r_c + 1) (Nat.gcd p q) *
        Nat.gcd (2 * r_c + 1) (Nat.gcd p (q + 1)) *
        Nat.gcd (2 * r_c - 1) (Nat.gcd (p - 1) q) *
        Nat.gcd r_c (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ 2 * d * k_c - 1)))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (by rintro rfl; exact hp_ndvd (dvd_zero Q₂))
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_du := floor_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hd_pos hq_fac
  have h_p_uc : p + u_c = d * p_c := Nat.add_sub_of_le h_du.2.1.1.1
  clear h_du
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have h_tbar_add : q + tbar_a = b * (q_a + 1) := h_diag.1.1.2.2.2
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  have h_rc_add : d * k_c + r_c = p := h_diag.1.2.2.2.2
  clear h_diag
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have h_bqa_pos : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
  have h_2bqa : 2 * b * q_a = 2 * (b * q_a) := by ring
  have h_2bqa1 : 2 * b * (q_a + 1) = 2 * (b * (q_a + 1)) := by ring
  have h_2dpc : 2 * d * p_c = 2 * (d * p_c) := by ring
  have h_2dkc : 2 * d * k_c = 2 * (d * k_c) := by ring
  have h_314 := three_layer_universal_layer_two_cross_complementary_and_fourfold_factorizations_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_fourfold := h_314.2.1
  clear h_314
  -- Universal GCD collapse helpers
  have h_gcd_sum : ∀ X Y M D : ℕ, X + Y = M → D ∣ M → Nat.gcd X D = Nat.gcd Y D := by
    intro X Y M D hXY hDM
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right X D)
      have hM : Nat.gcd X D ∣ X + Y := hXY ▸ dvd_trans (Nat.gcd_dvd_right X D) hDM
      exact (Nat.dvd_add_right (Nat.gcd_dvd_left X D)).mp hM
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right Y D)
      have hM : Nat.gcd Y D ∣ X + Y := hXY ▸ dvd_trans (Nat.gcd_dvd_right Y D) hDM
      exact (Nat.dvd_add_left (Nat.gcd_dvd_left Y D)).mp hM
  have h_gcd_add : ∀ X Y M D : ℕ, X = M + Y → D ∣ M → Nat.gcd X D = Nat.gcd Y D := by
    intro X Y M D hXY hDM
    subst hXY
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (M + Y) D)
      have hM : Nat.gcd (M + Y) D ∣ M := dvd_trans (Nat.gcd_dvd_right (M + Y) D) hDM
      exact (Nat.dvd_add_right hM).mp (Nat.gcd_dvd_left (M + Y) D)
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right Y D)
      have hM : Nat.gcd Y D ∣ M := dvd_trans (Nat.gcd_dvd_right Y D) hDM
      exact dvd_add hM (Nat.gcd_dvd_left Y D)
  have h_odd_G22 : Nat.Coprime 2 (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    refine Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1)) ?_
    rw [Nat.coprime_two_left, Nat.odd_iff]
    omega
  have h_gcd_two : ∀ X : ℕ,
      Nat.gcd (2 * X) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd X (Nat.gcd (2 * p - 1) (2 * q + 1)) :=
    fun X => h_odd_G22.gcd_mul_left_cancel X
  -- Divisibility of G_ij into moduli
  have hG00_q : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
  have hG00_2q : Nat.gcd p q ∣ 2 * q := dvd_mul_of_dvd_right hG00_q 2
  have hG00_p : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
  have hG00_2p : Nat.gcd p q ∣ 2 * p := dvd_mul_of_dvd_right hG00_p 2
  have hG01_q1 : Nat.gcd p (q + 1) ∣ q + 1 := Nat.gcd_dvd_right p (q + 1)
  have hG01_2q1 : Nat.gcd p (q + 1) ∣ 2 * (q + 1) := dvd_mul_of_dvd_right hG01_q1 2
  have hG01_p : Nat.gcd p (q + 1) ∣ p := Nat.gcd_dvd_left p (q + 1)
  have hG01_2p : Nat.gcd p (q + 1) ∣ 2 * p := dvd_mul_of_dvd_right hG01_p 2
  have hG10_q : Nat.gcd (p - 1) q ∣ q := Nat.gcd_dvd_right (p - 1) q
  have hG10_2q : Nat.gcd (p - 1) q ∣ 2 * q := dvd_mul_of_dvd_right hG10_q 2
  have hG10_p1 : Nat.gcd (p - 1) q ∣ p - 1 := Nat.gcd_dvd_left (p - 1) q
  have hG10_2p1 : Nat.gcd (p - 1) q ∣ 2 * (p - 1) := dvd_mul_of_dvd_right hG10_p1 2
  have hG22_2q1 : Nat.gcd (2 * p - 1) (2 * q + 1) ∣ 2 * q + 1 :=
    Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1)
  have hG22_2p1 : Nat.gcd (2 * p - 1) (2 * q + 1) ∣ 2 * p - 1 :=
    Nat.gcd_dvd_left (2 * p - 1) (2 * q + 1)
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, ⟨⟨?_, ?_, ?_⟩, ⟨?_, fun hkc => ⟨?_, ?_⟩⟩⟩⟩
  · -- 1.1. b * q_a
    have h1 : Nat.gcd (b * q_a) (Nat.gcd p q) = Nat.gcd t_a (Nat.gcd p q) :=
      h_gcd_sum _ _ q _ h_bqa_ta hG00_q
    have h2 : Nat.gcd (b * q_a) (Nat.gcd p (q + 1)) = Nat.gcd (t_a + 1) (Nat.gcd p (q + 1)) :=
      h_gcd_sum _ _ (q + 1) _ (by omega) hG01_q1
    have h3 : Nat.gcd (b * q_a) (Nat.gcd (p - 1) q) = Nat.gcd t_a (Nat.gcd (p - 1) q) :=
      h_gcd_sum _ _ q _ h_bqa_ta hG10_q
    have h4 : Nat.gcd (b * q_a) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (2 * t_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rw [← h_gcd_two (b * q_a)]
      exact h_gcd_sum _ _ (2 * q + 1) _ (by omega) hG22_2q1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [← h1, ← h2, ← h3, ← h4]
    exact (h_fourfold (b * q_a)).2
  · -- 1.2. b * q_a - 1
    have h1 : Nat.gcd (b * q_a - 1) (Nat.gcd p q) = Nat.gcd (t_a + 1) (Nat.gcd p q) :=
      h_gcd_sum _ _ q _ (by omega) hG00_q
    have h2 : Nat.gcd (b * q_a - 1) (Nat.gcd p (q + 1)) = Nat.gcd (t_a + 2) (Nat.gcd p (q + 1)) :=
      h_gcd_sum _ _ (q + 1) _ (by omega) hG01_q1
    have h3 : Nat.gcd (b * q_a - 1) (Nat.gcd (p - 1) q) = Nat.gcd (t_a + 1) (Nat.gcd (p - 1) q) :=
      h_gcd_sum _ _ q _ (by omega) hG10_q
    have h4 : Nat.gcd (b * q_a - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (2 * t_a + 3) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rw [← h_gcd_two (b * q_a - 1)]
      exact h_gcd_sum _ _ (2 * q + 1) _ (by omega) hG22_2q1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [← h1, ← h2, ← h3, ← h4]
    exact (h_fourfold (b * q_a - 1)).2
  · -- 1.3. 2 * b * q_a - 1
    have h1 : Nat.gcd (2 * b * q_a - 1) (Nat.gcd p q) = Nat.gcd (2 * t_a + 1) (Nat.gcd p q) :=
      h_gcd_sum _ _ (2 * q) _ (by omega) hG00_2q
    have h2 : Nat.gcd (2 * b * q_a - 1) (Nat.gcd p (q + 1)) = Nat.gcd (2 * t_a + 3) (Nat.gcd p (q + 1)) :=
      h_gcd_sum _ _ (2 * (q + 1)) _ (by omega) hG01_2q1
    have h3 : Nat.gcd (2 * b * q_a - 1) (Nat.gcd (p - 1) q) = Nat.gcd (2 * t_a + 1) (Nat.gcd (p - 1) q) :=
      h_gcd_sum _ _ (2 * q) _ (by omega) hG10_2q
    have h4 : Nat.gcd (2 * b * q_a - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (t_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rw [← h_gcd_two (t_a + 1)]
      exact h_gcd_sum _ _ (2 * q + 1) _ (by omega) hG22_2q1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [← h1, ← h2, ← h3, ← h4]
    exact (h_fourfold (2 * b * q_a - 1)).2
  · -- 1.4. b * (q_a + 1)
    have h1 : Nat.gcd (b * (q_a + 1)) (Nat.gcd p q) = Nat.gcd tbar_a (Nat.gcd p q) :=
      h_gcd_add _ _ q _ h_tbar_add.symm hG00_q
    have h2 : Nat.gcd (b * (q_a + 1)) (Nat.gcd p (q + 1)) = Nat.gcd (tbar_a - 1) (Nat.gcd p (q + 1)) :=
      h_gcd_add _ _ (q + 1) _ (by omega) hG01_q1
    have h3 : Nat.gcd (b * (q_a + 1)) (Nat.gcd (p - 1) q) = Nat.gcd tbar_a (Nat.gcd (p - 1) q) :=
      h_gcd_add _ _ q _ h_tbar_add.symm hG10_q
    have h4 : Nat.gcd (b * (q_a + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (2 * tbar_a - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rw [← h_gcd_two (b * (q_a + 1))]
      exact h_gcd_add _ _ (2 * q + 1) _ (by omega) hG22_2q1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [← h1, ← h2, ← h3, ← h4]
    exact (h_fourfold (b * (q_a + 1))).2
  · -- 1.5. b * (q_a + 1) + 1
    have h1 : Nat.gcd (b * (q_a + 1) + 1) (Nat.gcd p q) = Nat.gcd (tbar_a + 1) (Nat.gcd p q) :=
      h_gcd_add _ _ q _ (by omega) hG00_q
    have h2 : Nat.gcd (b * (q_a + 1) + 1) (Nat.gcd p (q + 1)) = Nat.gcd tbar_a (Nat.gcd p (q + 1)) :=
      h_gcd_add _ _ (q + 1) _ (by omega) hG01_q1
    have h3 : Nat.gcd (b * (q_a + 1) + 1) (Nat.gcd (p - 1) q) = Nat.gcd (tbar_a + 1) (Nat.gcd (p - 1) q) :=
      h_gcd_add _ _ q _ (by omega) hG10_q
    have h4 : Nat.gcd (b * (q_a + 1) + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (2 * tbar_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rw [← h_gcd_two (b * (q_a + 1) + 1)]
      exact h_gcd_add _ _ (2 * q + 1) _ (by omega) hG22_2q1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [← h1, ← h2, ← h3, ← h4]
    exact (h_fourfold (b * (q_a + 1) + 1)).2
  · -- 1.6. 2 * b * (q_a + 1) + 1
    have h1 : Nat.gcd (2 * b * (q_a + 1) + 1) (Nat.gcd p q) = Nat.gcd (2 * tbar_a + 1) (Nat.gcd p q) :=
      h_gcd_add _ _ (2 * q) _ (by omega) hG00_2q
    have h2 : Nat.gcd (2 * b * (q_a + 1) + 1) (Nat.gcd p (q + 1)) =
        Nat.gcd (2 * tbar_a - 1) (Nat.gcd p (q + 1)) :=
      h_gcd_add _ _ (2 * (q + 1)) _ (by omega) hG01_2q1
    have h3 : Nat.gcd (2 * b * (q_a + 1) + 1) (Nat.gcd (p - 1) q) =
        Nat.gcd (2 * tbar_a + 1) (Nat.gcd (p - 1) q) :=
      h_gcd_add _ _ (2 * q) _ (by omega) hG10_2q
    have h4 : Nat.gcd (2 * b * (q_a + 1) + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd tbar_a (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rw [← h_gcd_two tbar_a]
      exact h_gcd_add _ _ (2 * q + 1) _ (by omega) hG22_2q1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [← h1, ← h2, ← h3, ← h4]
    exact (h_fourfold (2 * b * (q_a + 1) + 1)).2
  · -- 2.1. d * p_c
    have h1 : Nat.gcd (d * p_c) (Nat.gcd p q) = Nat.gcd u_c (Nat.gcd p q) :=
      h_gcd_add _ _ p _ h_p_uc.symm hG00_p
    have h2 : Nat.gcd (d * p_c) (Nat.gcd p (q + 1)) = Nat.gcd u_c (Nat.gcd p (q + 1)) :=
      h_gcd_add _ _ p _ h_p_uc.symm hG01_p
    have h3 : Nat.gcd (d * p_c) (Nat.gcd (p - 1) q) = Nat.gcd (u_c + 1) (Nat.gcd (p - 1) q) :=
      h_gcd_add _ _ (p - 1) _ (by omega) hG10_p1
    have h4 : Nat.gcd (d * p_c) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (2 * u_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rw [← h_gcd_two (d * p_c)]
      exact h_gcd_add _ _ (2 * p - 1) _ (by omega) hG22_2p1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [← h1, ← h2, ← h3, ← h4]
    exact (h_fourfold (d * p_c)).2
  · -- 2.2. d * p_c + 1
    have h1 : Nat.gcd (d * p_c + 1) (Nat.gcd p q) = Nat.gcd (u_c + 1) (Nat.gcd p q) :=
      h_gcd_add _ _ p _ (by omega) hG00_p
    have h2 : Nat.gcd (d * p_c + 1) (Nat.gcd p (q + 1)) = Nat.gcd (u_c + 1) (Nat.gcd p (q + 1)) :=
      h_gcd_add _ _ p _ (by omega) hG01_p
    have h3 : Nat.gcd (d * p_c + 1) (Nat.gcd (p - 1) q) = Nat.gcd (u_c + 2) (Nat.gcd (p - 1) q) :=
      h_gcd_add _ _ (p - 1) _ (by omega) hG10_p1
    have h4 : Nat.gcd (d * p_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (2 * u_c + 3) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rw [← h_gcd_two (d * p_c + 1)]
      exact h_gcd_add _ _ (2 * p - 1) _ (by omega) hG22_2p1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [← h1, ← h2, ← h3, ← h4]
    exact (h_fourfold (d * p_c + 1)).2
  · -- 2.3. 2 * d * p_c + 1
    have h1 : Nat.gcd (2 * d * p_c + 1) (Nat.gcd p q) = Nat.gcd (2 * u_c + 1) (Nat.gcd p q) :=
      h_gcd_add _ _ (2 * p) _ (by omega) hG00_2p
    have h2 : Nat.gcd (2 * d * p_c + 1) (Nat.gcd p (q + 1)) =
        Nat.gcd (2 * u_c + 1) (Nat.gcd p (q + 1)) :=
      h_gcd_add _ _ (2 * p) _ (by omega) hG01_2p
    have h3 : Nat.gcd (2 * d * p_c + 1) (Nat.gcd (p - 1) q) =
        Nat.gcd (2 * u_c + 3) (Nat.gcd (p - 1) q) :=
      h_gcd_add _ _ (2 * (p - 1)) _ (by omega) hG10_2p1
    have h4 : Nat.gcd (2 * d * p_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (u_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rw [← h_gcd_two (u_c + 1)]
      exact h_gcd_add _ _ (2 * p - 1) _ (by omega) hG22_2p1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [← h1, ← h2, ← h3, ← h4]
    exact (h_fourfold (2 * d * p_c + 1)).2
  · -- 2.4. d * k_c
    have h1 : Nat.gcd (d * k_c) (Nat.gcd p q) = Nat.gcd r_c (Nat.gcd p q) :=
      h_gcd_sum _ _ p _ h_rc_add hG00_p
    have h2 : Nat.gcd (d * k_c) (Nat.gcd p (q + 1)) = Nat.gcd r_c (Nat.gcd p (q + 1)) :=
      h_gcd_sum _ _ p _ h_rc_add hG01_p
    have h3 : Nat.gcd (d * k_c) (Nat.gcd (p - 1) q) = Nat.gcd (r_c - 1) (Nat.gcd (p - 1) q) :=
      h_gcd_sum _ _ (p - 1) _ (by omega) hG10_p1
    have h4 : Nat.gcd (d * k_c) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (2 * r_c - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rw [← h_gcd_two (d * k_c)]
      exact h_gcd_sum _ _ (2 * p - 1) _ (by omega) hG22_2p1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [← h1, ← h2, ← h3, ← h4]
    exact (h_fourfold (d * k_c)).2
  · -- 2.5. d * k_c - 1 (under 1 ≤ k_c)
    have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc
    have h1 : Nat.gcd (d * k_c - 1) (Nat.gcd p q) = Nat.gcd (r_c + 1) (Nat.gcd p q) :=
      h_gcd_sum _ _ p _ (by omega) hG00_p
    have h2 : Nat.gcd (d * k_c - 1) (Nat.gcd p (q + 1)) = Nat.gcd (r_c + 1) (Nat.gcd p (q + 1)) :=
      h_gcd_sum _ _ p _ (by omega) hG01_p
    have h3 : Nat.gcd (d * k_c - 1) (Nat.gcd (p - 1) q) = Nat.gcd r_c (Nat.gcd (p - 1) q) :=
      h_gcd_sum _ _ (p - 1) _ (by omega) hG10_p1
    have h4 : Nat.gcd (d * k_c - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (2 * r_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rw [← h_gcd_two (d * k_c - 1)]
      exact h_gcd_sum _ _ (2 * p - 1) _ (by omega) hG22_2p1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [← h1, ← h2, ← h3, ← h4]
    exact (h_fourfold (d * k_c - 1)).2
  · -- 2.6. 2 * d * k_c - 1 (under 1 ≤ k_c)
    have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc
    have h1 : Nat.gcd (2 * d * k_c - 1) (Nat.gcd p q) = Nat.gcd (2 * r_c + 1) (Nat.gcd p q) :=
      h_gcd_sum _ _ (2 * p) _ (by omega) hG00_2p
    have h2 : Nat.gcd (2 * d * k_c - 1) (Nat.gcd p (q + 1)) =
        Nat.gcd (2 * r_c + 1) (Nat.gcd p (q + 1)) :=
      h_gcd_sum _ _ (2 * p) _ (by omega) hG01_2p
    have h3 : Nat.gcd (2 * d * k_c - 1) (Nat.gcd (p - 1) q) =
        Nat.gcd (2 * r_c - 1) (Nat.gcd (p - 1) q) :=
      h_gcd_sum _ _ (2 * (p - 1)) _ (by omega) hG10_2p1
    have h4 : Nat.gcd (2 * d * k_c - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd r_c (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rw [← h_gcd_two r_c]
      exact h_gcd_sum _ _ (2 * p - 1) _ (by omega) hG22_2p1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [← h1, ← h2, ← h3, ← h4]
    exact (h_fourfold (2 * d * k_c - 1)).2

/-- **Three-Layer Exact Four-Fold and Three-Fold Global-Remainder GCD Decompositions**
    (Theorem 317):
    For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = c * d`, let
    `G₀₀ = gcd(p, q)`, `G₀₁ = gcd(p, q + 1)`, `G₁₀ = gcd(p - 1, q)`, and
    `G₂₂ = gcd(2 * p - 1, 2 * q + 1)`. Then:
    1. **Universal Multiplicative Exact GCD Principles**:
       - For every `X : ℕ`, `gcd(X, G₀₀ * G₀₁ * G₁₀ * G₂₂) = gcd(X, G₀₀) * gcd(X, G₀₁) * gcd(X, G₁₀) * gcd(X, G₂₂)`;
       - For every `x G : ℕ`, `gcd(x * (x + 1) * (2 * x + 1), G) = gcd(x, G) * gcd(x + 1, G) * gcd(2 * x + 1, G)`;
       - For every `x G : ℕ` with `1 ≤ x`, `gcd(x * (2 * x - 1) * (2 * x + 1), G) = gcd(x, G) * gcd(2 * x - 1, G) * gcd(2 * x + 1, G)`.
    2. **All 12 Exact Four-Fold Scaled-Quotient GCD Decompositions**:
       For each of the 12 scaled quotients `Q`, `gcd(Q, G₀₀ * G₀₁ * G₁₀ * G₂₂)` equals its
       exact 4-fold remainder-GCD product.
    3. **All 16 Exact Three-Fold Vertical Remainder GCD Decompositions and Scaled-Quotient-Triple
       Conservation Laws** across `G₀₀, G₀₁, G₁₀, G₂₂`. -/
theorem three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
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
    q = c * d →
    -- 1. Universal multiplicative exact GCD principles
    ((∀ X : ℕ,
        Nat.gcd X (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd X (Nat.gcd p q) * Nat.gcd X (Nat.gcd p (q + 1)) *
          Nat.gcd X (Nat.gcd (p - 1) q) * Nat.gcd X (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
     (∀ x G : ℕ,
        Nat.gcd (x * (x + 1) * (2 * x + 1)) G =
          Nat.gcd x G * Nat.gcd (x + 1) G * Nat.gcd (2 * x + 1) G ∧
        Nat.gcd x G * Nat.gcd (x + 1) G * Nat.gcd (2 * x + 1) G ∣ G) ∧
     (∀ x G : ℕ, 1 ≤ x →
        Nat.gcd (x * (2 * x - 1) * (2 * x + 1)) G =
          Nat.gcd x G * Nat.gcd (2 * x - 1) G * Nat.gcd (2 * x + 1) G ∧
        Nat.gcd x G * Nat.gcd (2 * x - 1) G * Nat.gcd (2 * x + 1) G ∣ G)) ∧
    -- 2. All 12 exact four-fold scaled-quotient GCD decompositions
    (((Nat.gcd (b * q_a) (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd t_a (Nat.gcd p q) * Nat.gcd (t_a + 1) (Nat.gcd p (q + 1)) *
         Nat.gcd t_a (Nat.gcd (p - 1) q) * Nat.gcd (2 * t_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
       Nat.gcd (b * q_a - 1) (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd (t_a + 1) (Nat.gcd p q) * Nat.gcd (t_a + 2) (Nat.gcd p (q + 1)) *
         Nat.gcd (t_a + 1) (Nat.gcd (p - 1) q) * Nat.gcd (2 * t_a + 3) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
       Nat.gcd (2 * b * q_a - 1) (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd (2 * t_a + 1) (Nat.gcd p q) * Nat.gcd (2 * t_a + 3) (Nat.gcd p (q + 1)) *
         Nat.gcd (2 * t_a + 1) (Nat.gcd (p - 1) q) * Nat.gcd (t_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
      (Nat.gcd (b * (q_a + 1)) (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd tbar_a (Nat.gcd p q) * Nat.gcd (tbar_a - 1) (Nat.gcd p (q + 1)) *
         Nat.gcd tbar_a (Nat.gcd (p - 1) q) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
       Nat.gcd (b * (q_a + 1) + 1) (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd (tbar_a + 1) (Nat.gcd p q) * Nat.gcd tbar_a (Nat.gcd p (q + 1)) *
         Nat.gcd (tbar_a + 1) (Nat.gcd (p - 1) q) * Nat.gcd (2 * tbar_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
       Nat.gcd (2 * b * (q_a + 1) + 1) (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd p q) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd p (q + 1)) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (p - 1) q) * Nat.gcd tbar_a (Nat.gcd (2 * p - 1) (2 * q + 1)))) ∧
     ((Nat.gcd (d * p_c) (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd u_c (Nat.gcd p q) * Nat.gcd u_c (Nat.gcd p (q + 1)) *
         Nat.gcd (u_c + 1) (Nat.gcd (p - 1) q) * Nat.gcd (2 * u_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
       Nat.gcd (d * p_c + 1) (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd (u_c + 1) (Nat.gcd p q) * Nat.gcd (u_c + 1) (Nat.gcd p (q + 1)) *
         Nat.gcd (u_c + 2) (Nat.gcd (p - 1) q) * Nat.gcd (2 * u_c + 3) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
       Nat.gcd (2 * d * p_c + 1) (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd (2 * u_c + 1) (Nat.gcd p q) * Nat.gcd (2 * u_c + 1) (Nat.gcd p (q + 1)) *
         Nat.gcd (2 * u_c + 3) (Nat.gcd (p - 1) q) * Nat.gcd (u_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
      (Nat.gcd (d * k_c) (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd r_c (Nat.gcd p q) * Nat.gcd r_c (Nat.gcd p (q + 1)) *
         Nat.gcd (r_c - 1) (Nat.gcd (p - 1) q) * Nat.gcd (2 * r_c - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
       (1 ≤ k_c →
        Nat.gcd (d * k_c - 1) (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (r_c + 1) (Nat.gcd p q) * Nat.gcd (r_c + 1) (Nat.gcd p (q + 1)) *
          Nat.gcd r_c (Nat.gcd (p - 1) q) * Nat.gcd (2 * r_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
        Nat.gcd (2 * d * k_c - 1) (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (2 * r_c + 1) (Nat.gcd p q) * Nat.gcd (2 * r_c + 1) (Nat.gcd p (q + 1)) *
          Nat.gcd (2 * r_c - 1) (Nat.gcd (p - 1) q) * Nat.gcd r_c (Nat.gcd (2 * p - 1) (2 * q + 1)))))) ∧
    -- 3. All 16 exact three-fold vertical remainder GCD decompositions & scaled-quotient-triple conservation laws
    (((Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (Nat.gcd p q) =
         Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (Nat.gcd p q) ∧
       Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (Nat.gcd p q) =
         Nat.gcd t_a (Nat.gcd p q) * Nat.gcd (t_a + 1) (Nat.gcd p q) * Nat.gcd (2 * t_a + 1) (Nat.gcd p q)) ∧
      (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) (Nat.gcd p q) =
         Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd p q) ∧
       Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd p q) =
         Nat.gcd tbar_a (Nat.gcd p q) * Nat.gcd (tbar_a + 1) (Nat.gcd p q) * Nat.gcd (2 * tbar_a + 1) (Nat.gcd p q)) ∧
      (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) (Nat.gcd p q) =
         Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (Nat.gcd p q) =
         Nat.gcd u_c (Nat.gcd p q) * Nat.gcd (u_c + 1) (Nat.gcd p q) * Nat.gcd (2 * u_c + 1) (Nat.gcd p q)) ∧
      (Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd p q) =
         Nat.gcd r_c (Nat.gcd p q) * Nat.gcd (r_c + 1) (Nat.gcd p q) * Nat.gcd (2 * r_c + 1) (Nat.gcd p q) ∧
       (1 ≤ k_c →
        Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (Nat.gcd p q) =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd p q)))) ∧
     ((Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (Nat.gcd p (q + 1)) =
         Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) (Nat.gcd p (q + 1)) ∧
       Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) (Nat.gcd p (q + 1)) =
         Nat.gcd (t_a + 1) (Nat.gcd p (q + 1)) * Nat.gcd (t_a + 2) (Nat.gcd p (q + 1)) *
         Nat.gcd (2 * t_a + 3) (Nat.gcd p (q + 1))) ∧
      (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) (Nat.gcd p (q + 1)) =
         Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (Nat.gcd p (q + 1)) ∧
       Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (Nat.gcd p (q + 1)) =
         Nat.gcd (tbar_a - 1) (Nat.gcd p (q + 1)) * Nat.gcd tbar_a (Nat.gcd p (q + 1)) *
         Nat.gcd (2 * tbar_a - 1) (Nat.gcd p (q + 1))) ∧
      (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) (Nat.gcd p (q + 1)) =
         Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (Nat.gcd p (q + 1)) ∧
       Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (Nat.gcd p (q + 1)) =
         Nat.gcd u_c (Nat.gcd p (q + 1)) * Nat.gcd (u_c + 1) (Nat.gcd p (q + 1)) *
         Nat.gcd (2 * u_c + 1) (Nat.gcd p (q + 1))) ∧
      (Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd p (q + 1)) =
         Nat.gcd r_c (Nat.gcd p (q + 1)) * Nat.gcd (r_c + 1) (Nat.gcd p (q + 1)) *
         Nat.gcd (2 * r_c + 1) (Nat.gcd p (q + 1)) ∧
       (1 ≤ k_c →
        Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (Nat.gcd p (q + 1)) =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd p (q + 1))))) ∧
     ((Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (Nat.gcd (p - 1) q) =
         Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (Nat.gcd (p - 1) q) ∧
       Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (Nat.gcd (p - 1) q) =
         Nat.gcd t_a (Nat.gcd (p - 1) q) * Nat.gcd (t_a + 1) (Nat.gcd (p - 1) q) *
         Nat.gcd (2 * t_a + 1) (Nat.gcd (p - 1) q)) ∧
      (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) (Nat.gcd (p - 1) q) =
         Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (p - 1) q) ∧
       Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (p - 1) q) =
         Nat.gcd tbar_a (Nat.gcd (p - 1) q) * Nat.gcd (tbar_a + 1) (Nat.gcd (p - 1) q) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (p - 1) q)) ∧
      (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) (Nat.gcd (p - 1) q) =
         Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) (Nat.gcd (p - 1) q) ∧
       Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) (Nat.gcd (p - 1) q) =
         Nat.gcd (u_c + 1) (Nat.gcd (p - 1) q) * Nat.gcd (u_c + 2) (Nat.gcd (p - 1) q) *
         Nat.gcd (2 * u_c + 3) (Nat.gcd (p - 1) q)) ∧
      (Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (Nat.gcd (p - 1) q) =
         Nat.gcd (r_c - 1) (Nat.gcd (p - 1) q) * Nat.gcd r_c (Nat.gcd (p - 1) q) *
         Nat.gcd (2 * r_c - 1) (Nat.gcd (p - 1) q) ∧
       (1 ≤ k_c →
        Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (Nat.gcd (p - 1) q) =
          Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (Nat.gcd (p - 1) q)))) ∧
     ((Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
       Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd (t_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) *
         Nat.gcd (2 * t_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) *
         Nat.gcd (2 * t_a + 3) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
      (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
       Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd tbar_a (Nat.gcd (2 * p - 1) (2 * q + 1)) *
         Nat.gcd (2 * tbar_a - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) *
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
      (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
       Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd (u_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) *
         Nat.gcd (2 * u_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) *
         Nat.gcd (2 * u_c + 3) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
      (Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd r_c (Nat.gcd (2 * p - 1) (2 * q + 1)) *
         Nat.gcd (2 * r_c - 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) *
         Nat.gcd (2 * r_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
       (1 ≤ k_c →
        Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)))))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have h_bqa_pos : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
  -- Core multiplicative GCD lemma for coprime factors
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
  -- Pairwise coprimality of G₀₀, G₀₁, G₁₀, G₂₂
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_wp : Nat.gcd ((P₂ * p) % Q₂) ((P₃ * p) % Q₃) = Nat.gcd p q := h_col.1.1.1.symm
  clear h_col
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_wbarp : Nat.gcd (Q₂ - (P₂ * p) % Q₂) (Q₃ - (P₃ * p) % Q₃) = Nat.gcd p (q + 1) :=
    h_sh.1.2.2.1.1.symm
  have h_gcd_vq : Nat.gcd ((Q₂ * q) % P₂) ((Q₃ * q) % P₃) = Nat.gcd (p - 1) q :=
    h_sh.1.2.2.2.2.2.2.1.1.symm
  clear h_sh
  have h_cgr := combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_comb : Nat.gcd ((Q₂ - (P₂ * p) % Q₂) + (Q₂ * q) % P₂)
      ((Q₃ - (P₃ * p) % Q₃) + (Q₃ * q) % P₃) = Nat.gcd (2 * p - 1) (2 * q + 1) :=
    h_cgr.1.2.1
  clear h_cgr
  have h_260 := combined_global_remainder_eleven_vector_grid_and_coprime_quartet_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cop_00_01 : Nat.Coprime (Nat.gcd p q) (Nat.gcd p (q + 1)) := by
    rw [← h_gcd_wp, ← h_gcd_wbarp]; exact h_260.1.1.1
  have h_cop_00_10 : Nat.Coprime (Nat.gcd p q) (Nat.gcd (p - 1) q) := by
    rw [← h_gcd_wp, ← h_gcd_vq]; exact h_260.1.1.2.1
  have h_cop_00_22 : Nat.Coprime (Nat.gcd p q) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [← h_gcd_wp, ← h_gcd_comb]; exact h_260.1.1.2.2
  have h_cop_01_10 : Nat.Coprime (Nat.gcd p (q + 1)) (Nat.gcd (p - 1) q) := by
    rw [← h_gcd_wbarp, ← h_gcd_vq]; exact h_260.1.2.1
  have h_cop_01_22 : Nat.Coprime (Nat.gcd p (q + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [← h_gcd_wbarp, ← h_gcd_comb]; exact h_260.1.2.2.1
  have h_cop_10_22 : Nat.Coprime (Nat.gcd (p - 1) q) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [← h_gcd_vq, ← h_gcd_comb]; exact h_260.1.2.2.2
  clear h_260 h_gcd_wp h_gcd_wbarp h_gcd_vq h_gcd_comb
  -- Part 1.1: 4-fold right multiplicative GCD
  have h_mul4 : ∀ X : ℕ,
      Nat.gcd X (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd X (Nat.gcd p q) * Nat.gcd X (Nat.gcd p (q + 1)) *
        Nat.gcd X (Nat.gcd (p - 1) q) * Nat.gcd X (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    intro X
    rw [h_gcd_mul_right X _ _ ((h_cop_00_22.mul_left h_cop_01_22).mul_left h_cop_10_22),
        h_gcd_mul_right X _ _ (h_cop_00_10.mul_left h_cop_01_10),
        h_gcd_mul_right X _ _ h_cop_00_01]
  -- Part 1.2: Form I (x, x + 1, 2 * x + 1)
  have h_formI : ∀ x G : ℕ,
      Nat.gcd (x * (x + 1) * (2 * x + 1)) G =
        Nat.gcd x G * Nat.gcd (x + 1) G * Nat.gcd (2 * x + 1) G ∧
      Nat.gcd x G * Nat.gcd (x + 1) G * Nat.gcd (2 * x + 1) G ∣ G := by
    intro x G
    have hc12 : Nat.Coprime x (x + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)
    have hc13 : Nat.Coprime x (2 * x + 1) := by
      rw [show 2 * x + 1 = 1 + 2 * x by ring, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right x
    have hc23 : Nat.Coprime (x + 1) (2 * x + 1) := by
      have h_id : (2 * x + 1) + 1 = 2 * (x + 1) := by ring
      refine Nat.coprime_of_dvd' (fun k hk hk1 hk2 => ?_)
      have hk_two : k ∣ 2 * (x + 1) := dvd_mul_of_dvd_right hk1 2
      exact (Nat.dvd_add_right hk2).mp (h_id.symm ▸ hk_two)
    have h_eq : Nat.gcd (x * (x + 1) * (2 * x + 1)) G =
        Nat.gcd x G * Nat.gcd (x + 1) G * Nat.gcd (2 * x + 1) G := by
      rw [h_gcd_mul_left (x * (x + 1)) (2 * x + 1) G (hc13.mul_left hc23),
          h_gcd_mul_left x (x + 1) G hc12]
    exact ⟨h_eq, h_eq ▸ Nat.gcd_dvd_right _ G⟩
  -- Part 1.3: Form II (x, 2 * x - 1, 2 * x + 1) for 1 ≤ x
  have h_formII : ∀ x G : ℕ, 1 ≤ x →
      Nat.gcd (x * (2 * x - 1) * (2 * x + 1)) G =
        Nat.gcd x G * Nat.gcd (2 * x - 1) G * Nat.gcd (2 * x + 1) G ∧
      Nat.gcd x G * Nat.gcd (2 * x - 1) G * Nat.gcd (2 * x + 1) G ∣ G := by
    intro x G hx
    have hc12 : Nat.Coprime x (2 * x - 1) := by
      have h_id : (2 * x - 1) + 1 = 2 * x := by omega
      refine Nat.coprime_of_dvd' (fun k hk hk1 hk2 => ?_)
      have hk_two : k ∣ 2 * x := dvd_mul_of_dvd_right hk1 2
      exact (Nat.dvd_add_right hk2).mp (h_id.symm ▸ hk_two)
    have hc13 : Nat.Coprime x (2 * x + 1) := by
      rw [show 2 * x + 1 = 1 + 2 * x by ring, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right x
    have hc23 : Nat.Coprime (2 * x - 1) (2 * x + 1) := by
      have h_id : (2 * x - 1) + 2 = 2 * x + 1 := by omega
      have h_odd : Nat.Coprime 2 (2 * x - 1) := by
        rw [Nat.coprime_two_left, Nat.odd_iff]; omega
      rw [← h_id, Nat.coprime_self_add_right]
      exact h_odd.symm
    have h_eq : Nat.gcd (x * (2 * x - 1) * (2 * x + 1)) G =
        Nat.gcd x G * Nat.gcd (2 * x - 1) G * Nat.gcd (2 * x + 1) G := by
      rw [h_gcd_mul_left (x * (2 * x - 1)) (2 * x + 1) G (hc13.mul_left hc23),
          h_gcd_mul_left x (2 * x - 1) G hc12]
    exact ⟨h_eq, h_eq ▸ Nat.gcd_dvd_right _ G⟩
  -- Extract Theorem 316
  have h_316 := three_layer_scaled_quotient_global_remainder_gcds_and_fourfold_factorizations_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ab1 := h_316.1.1.1.1
  have h_ab2 := h_316.1.1.2.1.1
  have h_ab3 := h_316.1.1.2.2.1
  have h_ab4 := h_316.1.2.1.1
  have h_ab5 := h_316.1.2.2.1.1
  have h_ab6 := h_316.1.2.2.2.1
  have h_cd1 := h_316.2.1.1.1
  have h_cd2 := h_316.2.1.2.1.1
  have h_cd3 := h_316.2.1.2.2.1
  have h_cd4 := h_316.2.2.1.1
  have h_cd56 := h_316.2.2.2
  clear h_316
  -- Helper rewrites for Form I triples
  have h_bqa_tr : (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1) =
      (b * q_a - 1) * ((b * q_a - 1) + 1) * (2 * (b * q_a - 1) + 1) := by
    have h1 : (b * q_a - 1) + 1 = b * q_a := Nat.sub_add_cancel h_bqa_pos
    have h2 : 2 * (b * q_a - 1) + 1 = 2 * b * q_a - 1 := by
      have heq : (2 * (b * q_a - 1) + 1) + 1 = 2 * b * q_a := by
        calc (2 * (b * q_a - 1) + 1) + 1 = 2 * ((b * q_a - 1) + 1) := by ring
          _ = 2 * (b * q_a) := by rw [h1]
          _ = 2 * b * q_a := by ring
      exact (Nat.add_sub_cancel (2 * (b * q_a - 1) + 1) 1).symm.trans (by rw [heq])
    rw [h1, h2]
  have h_bqa1_tr : (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1) =
      (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * (b * (q_a + 1)) + 1) := by ring
  have h_dpc_tr : (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1) =
      (d * p_c) * (d * p_c + 1) * (2 * (d * p_c) + 1) := by ring
  have h_ta1_tr : (t_a + 1) * (t_a + 2) * (2 * t_a + 3) =
      (t_a + 1) * ((t_a + 1) + 1) * (2 * (t_a + 1) + 1) := by ring
  have h_tbar1_tr : (tbar_a - 1) * tbar_a * (2 * tbar_a - 1) =
      (tbar_a - 1) * ((tbar_a - 1) + 1) * (2 * (tbar_a - 1) + 1) := by
    have h1 : (tbar_a - 1) + 1 = tbar_a := Nat.sub_add_cancel htbar_pos
    have h2 : 2 * (tbar_a - 1) + 1 = 2 * tbar_a - 1 := by
      have heq : (2 * (tbar_a - 1) + 1) + 1 = 2 * tbar_a := by
        calc (2 * (tbar_a - 1) + 1) + 1 = 2 * ((tbar_a - 1) + 1) := by ring
          _ = 2 * tbar_a := by rw [h1]
      exact (Nat.add_sub_cancel (2 * (tbar_a - 1) + 1) 1).symm.trans (by rw [heq])
    rw [h1, h2]
  have h_uc1_tr : (u_c + 1) * (u_c + 2) * (2 * u_c + 3) =
      (u_c + 1) * ((u_c + 1) + 1) * (2 * (u_c + 1) + 1) := by ring
  have h_rc1_tr : (r_c - 1) * r_c * (2 * r_c - 1) =
      (r_c - 1) * ((r_c - 1) + 1) * (2 * (r_c - 1) + 1) := by
    have h1 : (r_c - 1) + 1 = r_c := Nat.sub_add_cancel hr_pos
    have h2 : 2 * (r_c - 1) + 1 = 2 * r_c - 1 := by
      have heq : (2 * (r_c - 1) + 1) + 1 = 2 * r_c := by
        calc (2 * (r_c - 1) + 1) + 1 = 2 * ((r_c - 1) + 1) := by ring
          _ = 2 * r_c := by rw [h1]
      exact (Nat.add_sub_cancel (2 * (r_c - 1) + 1) 1).symm.trans (by rw [heq])
    rw [h1, h2]
  have h_ta_II : (t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3) =
      (t_a + 1) * (2 * (t_a + 1) - 1) * (2 * (t_a + 1) + 1) := by
    have h1 : 2 * (t_a + 1) - 1 = 2 * t_a + 1 := by omega
    have h2 : 2 * (t_a + 1) + 1 = 2 * t_a + 3 := by ring
    rw [h1, h2]
  have h_uc_II : (u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3) =
      (u_c + 1) * (2 * (u_c + 1) - 1) * (2 * (u_c + 1) + 1) := by
    have h1 : 2 * (u_c + 1) - 1 = 2 * u_c + 1 := by omega
    have h2 : 2 * (u_c + 1) + 1 = 2 * u_c + 3 := by ring
    rw [h1, h2]
  have h_dkc_formI : ∀ G : ℕ, 1 ≤ k_c →
      Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) G =
        Nat.gcd (d * k_c - 1) G * Nat.gcd (d * k_c) G * Nat.gcd (2 * d * k_c - 1) G := by
    intro G hkc
    have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc
    have h1 : (d * k_c - 1) + 1 = d * k_c := Nat.sub_add_cancel h_dkc_pos
    have h2 : 2 * (d * k_c - 1) + 1 = 2 * d * k_c - 1 := by
      have heq : (2 * (d * k_c - 1) + 1) + 1 = 2 * d * k_c := by
        calc (2 * (d * k_c - 1) + 1) + 1 = 2 * ((d * k_c - 1) + 1) := by ring
          _ = 2 * (d * k_c) := by rw [h1]
          _ = 2 * d * k_c := by ring
      exact (Nat.add_sub_cancel (2 * (d * k_c - 1) + 1) 1).symm.trans (by rw [heq])
    have hf := (h_formI (d * k_c - 1) G).1
    rw [h1, h2] at hf
    exact hf
  have h_bqa_formI : ∀ G : ℕ,
      Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) G =
        Nat.gcd (b * q_a - 1) G * Nat.gcd (b * q_a) G * Nat.gcd (2 * b * q_a - 1) G := by
    intro G
    have h1 : (b * q_a - 1) + 1 = b * q_a := Nat.sub_add_cancel h_bqa_pos
    have h2 : 2 * (b * q_a - 1) + 1 = 2 * b * q_a - 1 := by
      have heq : (2 * (b * q_a - 1) + 1) + 1 = 2 * b * q_a := by
        calc (2 * (b * q_a - 1) + 1) + 1 = 2 * ((b * q_a - 1) + 1) := by ring
          _ = 2 * (b * q_a) := by rw [h1]
          _ = 2 * b * q_a := by ring
      exact (Nat.add_sub_cancel (2 * (b * q_a - 1) + 1) 1).symm.trans (by rw [heq])
    have hf := (h_formI (b * q_a - 1) G).1
    rw [h1, h2] at hf
    exact hf
  refine ⟨⟨h_mul4, h_formI, h_formII⟩, ?_, ?_⟩
  · -- Part 2: 12 exact 4-fold scaled-quotient GCD decompositions
    refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩, ⟨⟨?_, ?_, ?_⟩, ⟨?_, fun hkc => ⟨?_, ?_⟩⟩⟩⟩
    · rw [h_mul4, h_ab1.1, h_ab1.2.1, h_ab1.2.2.1, h_ab1.2.2.2]
    · rw [h_mul4, h_ab2.1, h_ab2.2.1, h_ab2.2.2.1, h_ab2.2.2.2]
    · rw [h_mul4, h_ab3.1, h_ab3.2.1, h_ab3.2.2.1, h_ab3.2.2.2]
    · rw [h_mul4, h_ab4.1, h_ab4.2.1, h_ab4.2.2.1, h_ab4.2.2.2]
    · rw [h_mul4, h_ab5.1, h_ab5.2.1, h_ab5.2.2.1, h_ab5.2.2.2]
    · rw [h_mul4, h_ab6.1, h_ab6.2.1, h_ab6.2.2.1, h_ab6.2.2.2]
    · rw [h_mul4, h_cd1.1, h_cd1.2.1, h_cd1.2.2.1, h_cd1.2.2.2]
    · rw [h_mul4, h_cd2.1, h_cd2.2.1, h_cd2.2.2.1, h_cd2.2.2.2]
    · rw [h_mul4, h_cd3.1, h_cd3.2.1, h_cd3.2.2.1, h_cd3.2.2.2]
    · rw [h_mul4, h_cd4.1, h_cd4.2.1, h_cd4.2.2.1, h_cd4.2.2.2]
    · have h5 := (h_cd56 hkc).1.1
      rw [h_mul4, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2]
    · have h6 := (h_cd56 hkc).2.1
      rw [h_mul4, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2]
  · -- Part 3: 16 exact 3-fold vertical decompositions and conservation laws
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    -- 3.1. G₀₀ = gcd(p, q)
    · have hR := (h_formI t_a (Nat.gcd p q)).1
      refine ⟨?_, hR⟩
      rw [h_bqa_formI, hR, h_ab2.1, h_ab1.1, h_ab3.1]; ring
    · have hR := (h_formI tbar_a (Nat.gcd p q)).1
      refine ⟨?_, hR⟩
      rw [h_bqa1_tr, (h_formI (b * (q_a + 1)) (Nat.gcd p q)).1,
          show 2 * (b * (q_a + 1)) + 1 = 2 * b * (q_a + 1) + 1 by ring,
          hR, h_ab4.1, h_ab5.1, h_ab6.1]
    · have hR := (h_formI u_c (Nat.gcd p q)).1
      refine ⟨?_, hR⟩
      rw [h_dpc_tr, (h_formI (d * p_c) (Nat.gcd p q)).1,
          show 2 * (d * p_c) + 1 = 2 * d * p_c + 1 by ring,
          hR, h_cd1.1, h_cd2.1, h_cd3.1]
    · have hR := (h_formI r_c (Nat.gcd p q)).1
      refine ⟨hR, fun hkc => ?_⟩
      have h5 := (h_cd56 hkc).1.1
      have h6 := (h_cd56 hkc).2.1
      rw [h_dkc_formI _ hkc, hR, h5.1, h_cd4.1, h6.1]; ring
    -- 3.2. G₀₁ = gcd(p, q + 1)
    · have hR : Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) (Nat.gcd p (q + 1)) =
          Nat.gcd (t_a + 1) (Nat.gcd p (q + 1)) * Nat.gcd (t_a + 2) (Nat.gcd p (q + 1)) *
          Nat.gcd (2 * t_a + 3) (Nat.gcd p (q + 1)) := by
        rw [h_ta1_tr, (h_formI (t_a + 1) (Nat.gcd p (q + 1))).1]
        ring_nf
      refine ⟨?_, hR⟩
      rw [h_bqa_formI, hR, h_ab2.2.1, h_ab1.2.1, h_ab3.2.1]; ring
    · have hR : Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (Nat.gcd p (q + 1)) =
          Nat.gcd (tbar_a - 1) (Nat.gcd p (q + 1)) * Nat.gcd tbar_a (Nat.gcd p (q + 1)) *
          Nat.gcd (2 * tbar_a - 1) (Nat.gcd p (q + 1)) := by
        have hf := (h_formI (tbar_a - 1) (Nat.gcd p (q + 1))).1
        have h1 : (tbar_a - 1) + 1 = tbar_a := Nat.sub_add_cancel htbar_pos
        have h2 : 2 * (tbar_a - 1) + 1 = 2 * tbar_a - 1 := by omega
        rw [h1, h2] at hf; exact hf
      refine ⟨?_, hR⟩
      rw [h_bqa1_tr, (h_formI (b * (q_a + 1)) (Nat.gcd p (q + 1))).1,
          show 2 * (b * (q_a + 1)) + 1 = 2 * b * (q_a + 1) + 1 by ring,
          hR, h_ab4.2.1, h_ab5.2.1, h_ab6.2.1]
    · have hR := (h_formI u_c (Nat.gcd p (q + 1))).1
      refine ⟨?_, hR⟩
      rw [h_dpc_tr, (h_formI (d * p_c) (Nat.gcd p (q + 1))).1,
          show 2 * (d * p_c) + 1 = 2 * d * p_c + 1 by ring,
          hR, h_cd1.2.1, h_cd2.2.1, h_cd3.2.1]
    · have hR := (h_formI r_c (Nat.gcd p (q + 1))).1
      refine ⟨hR, fun hkc => ?_⟩
      have h5 := (h_cd56 hkc).1.1
      have h6 := (h_cd56 hkc).2.1
      rw [h_dkc_formI _ hkc, hR, h5.2.1, h_cd4.2.1, h6.2.1]; ring
    -- 3.3. G₁₀ = gcd(p - 1, q)
    · have hR := (h_formI t_a (Nat.gcd (p - 1) q)).1
      refine ⟨?_, hR⟩
      rw [h_bqa_formI, hR, h_ab2.2.2.1, h_ab1.2.2.1, h_ab3.2.2.1]; ring
    · have hR := (h_formI tbar_a (Nat.gcd (p - 1) q)).1
      refine ⟨?_, hR⟩
      rw [h_bqa1_tr, (h_formI (b * (q_a + 1)) (Nat.gcd (p - 1) q)).1,
          show 2 * (b * (q_a + 1)) + 1 = 2 * b * (q_a + 1) + 1 by ring,
          hR, h_ab4.2.2.1, h_ab5.2.2.1, h_ab6.2.2.1]
    · have hR : Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) (Nat.gcd (p - 1) q) =
          Nat.gcd (u_c + 1) (Nat.gcd (p - 1) q) * Nat.gcd (u_c + 2) (Nat.gcd (p - 1) q) *
          Nat.gcd (2 * u_c + 3) (Nat.gcd (p - 1) q) := by
        rw [h_uc1_tr, (h_formI (u_c + 1) (Nat.gcd (p - 1) q)).1]
        ring_nf
      refine ⟨?_, hR⟩
      rw [h_dpc_tr, (h_formI (d * p_c) (Nat.gcd (p - 1) q)).1,
          show 2 * (d * p_c) + 1 = 2 * d * p_c + 1 by ring,
          hR, h_cd1.2.2.1, h_cd2.2.2.1, h_cd3.2.2.1]
    · have hR : Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (Nat.gcd (p - 1) q) =
          Nat.gcd (r_c - 1) (Nat.gcd (p - 1) q) * Nat.gcd r_c (Nat.gcd (p - 1) q) *
          Nat.gcd (2 * r_c - 1) (Nat.gcd (p - 1) q) := by
        have hf := (h_formI (r_c - 1) (Nat.gcd (p - 1) q)).1
        have h1 : (r_c - 1) + 1 = r_c := Nat.sub_add_cancel hr_pos
        have h2 : 2 * (r_c - 1) + 1 = 2 * r_c - 1 := by omega
        rw [h1, h2] at hf; exact hf
      refine ⟨hR, fun hkc => ?_⟩
      have h5 := (h_cd56 hkc).1.1
      have h6 := (h_cd56 hkc).2.1
      rw [h_dkc_formI _ hkc, hR, h5.2.2.1, h_cd4.2.2.1, h6.2.2.1]; ring
    -- 3.4. G₂₂ = gcd(2 * p - 1, 2 * q + 1)
    · have hR : Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (t_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) *
          Nat.gcd (2 * t_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) *
          Nat.gcd (2 * t_a + 3) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
        have hf := (h_formII (t_a + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) (by omega)).1
        have h1 : 2 * (t_a + 1) - 1 = 2 * t_a + 1 := by omega
        have h2 : 2 * (t_a + 1) + 1 = 2 * t_a + 3 := by ring
        rw [h1, h2] at hf; exact hf
      refine ⟨?_, hR⟩
      rw [h_bqa_formI, hR, h_ab2.2.2.2, h_ab1.2.2.2, h_ab3.2.2.2]; ring
    · have hR := (h_formII tbar_a (Nat.gcd (2 * p - 1) (2 * q + 1)) htbar_pos).1
      refine ⟨?_, hR⟩
      rw [h_bqa1_tr, (h_formI (b * (q_a + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))).1,
          show 2 * (b * (q_a + 1)) + 1 = 2 * b * (q_a + 1) + 1 by ring,
          hR, h_ab4.2.2.2, h_ab5.2.2.2, h_ab6.2.2.2]; ring
    · have hR : Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (u_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) *
          Nat.gcd (2 * u_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) *
          Nat.gcd (2 * u_c + 3) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
        have hf := (h_formII (u_c + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) (by omega)).1
        have h1 : 2 * (u_c + 1) - 1 = 2 * u_c + 1 := by omega
        have h2 : 2 * (u_c + 1) + 1 = 2 * u_c + 3 := by ring
        rw [h1, h2] at hf; exact hf
      refine ⟨?_, hR⟩
      rw [h_dpc_tr, (h_formI (d * p_c) (Nat.gcd (2 * p - 1) (2 * q + 1))).1,
          show 2 * (d * p_c) + 1 = 2 * d * p_c + 1 by ring,
          hR, h_cd1.2.2.2, h_cd2.2.2.2, h_cd3.2.2.2]; ring
    · have hR := (h_formII r_c (Nat.gcd (2 * p - 1) (2 * q + 1)) hr_pos).1
      refine ⟨hR, fun hkc => ?_⟩
      have h5 := (h_cd56 hkc).1.1
      have h6 := (h_cd56 hkc).2.1
      rw [h_dkc_formI _ hkc, hR, h5.2.2.2, h_cd4.2.2.2, h6.2.2.2]; ring

/-- **Three-Layer Universal Exact Four-Fold Shifted-Cofactor and Twelve-Fold Triple-Product
    GCD Decompositions** (Theorem 318):
    For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = c * d`, let
    `G_tot = gcd(p, q) * gcd(p, q + 1) * gcd(p - 1, q) * gcd(2 * p - 1, 2 * q + 1)`. Then:
    1. **Universal Exact Four-Fold Shifted-Cofactor GCDs (for all `K : ℕ`)**:
       For all 12 convergent-shifted cofactor vectors across Layers 0, 1, and 2, the GCD of
       their coordinate GCD with `G_tot` equals the exact 4-fold product of their remainder-`K`
       global-remainder GCDs.
    2. **Exact Twelve-Fold Scaled-Quotient-Triple GCD Decompositions**:
       For each of the 4 scaled-quotient triples `(b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)`,
       `(b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)`,
       `(d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)`, and (for `1 ≤ k_c`)
       `(d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)`, its GCD with `G_tot` equals the
       4-fold product of its vertical remainder-triple GCDs across `G₀₀, G₀₁, G₁₀, G₂₂`
       (and equals the 3-fold product of its horizontal 4-fold scaled-quotient GCDs). -/
theorem three_layer_universal_exact_fourfold_shifted_cofactor_and_twelvefold_triple_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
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
    let v_c := (Q₂ * c) % P₂
    let z_c := (Q₃ * c) % P₃
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    q = c * d →
    -- 1. All 12 universal exact 4-fold shifted-cofactor GCD decompositions (for all K : ℕ)
    (∀ K : ℕ,
      (((Nat.gcd (Nat.gcd (b * q_a) (p + K))
           (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
           Nat.gcd (Nat.gcd t_a K) (Nat.gcd p q) *
           Nat.gcd (Nat.gcd (t_a + 1) K) (Nat.gcd p (q + 1)) *
           Nat.gcd (Nat.gcd t_a (K + 1)) (Nat.gcd (p - 1) q) *
           Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
         Nat.gcd (Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (b * (q_a + 1)))
           (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
           Nat.gcd (Nat.gcd tbar_a (K + 1)) (Nat.gcd p q) *
           Nat.gcd (Nat.gcd (tbar_a - 1) (K + 1)) (Nat.gcd p (q + 1)) *
           Nat.gcd (Nat.gcd tbar_a K) (Nat.gcd (p - 1) q) *
           Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
        (Nat.gcd (Nat.gcd ((q - K) + (K - q)) (d * p_c))
           (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
           Nat.gcd (Nat.gcd K u_c) (Nat.gcd p q) *
           Nat.gcd (Nat.gcd (K + 1) u_c) (Nat.gcd p (q + 1)) *
           Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd (p - 1) q) *
           Nat.gcd (Nat.gcd (2 * K + 1) (2 * u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
         Nat.gcd (Nat.gcd (d * k_c) (q + (K + 1)))
           (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
           Nat.gcd (Nat.gcd (K + 1) r_c) (Nat.gcd p q) *
           Nat.gcd (Nat.gcd K r_c) (Nat.gcd p (q + 1)) *
           Nat.gcd (Nat.gcd (K + 1) (r_c - 1)) (Nat.gcd (p - 1) q) *
           Nat.gcd (Nat.gcd (2 * K + 1) (2 * r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)))) ∧
       ((Nat.gcd (Nat.gcd (b * q_a - 1) (p + K))
           (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
           Nat.gcd (Nat.gcd (t_a + 1) K) (Nat.gcd p q) *
           Nat.gcd (Nat.gcd (t_a + 2) K) (Nat.gcd p (q + 1)) *
           Nat.gcd (Nat.gcd (t_a + 1) (K + 1)) (Nat.gcd (p - 1) q) *
           Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
         Nat.gcd (Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (b * (q_a + 1) + 1))
           (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
           Nat.gcd (Nat.gcd (tbar_a + 1) (K + 1)) (Nat.gcd p q) *
           Nat.gcd (Nat.gcd tbar_a (K + 1)) (Nat.gcd p (q + 1)) *
           Nat.gcd (Nat.gcd (tbar_a + 1) K) (Nat.gcd (p - 1) q) *
           Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
        (Nat.gcd (Nat.gcd ((q - K) + (K - q)) (d * p_c + 1))
           (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
           Nat.gcd (Nat.gcd K (u_c + 1)) (Nat.gcd p q) *
           Nat.gcd (Nat.gcd (K + 1) (u_c + 1)) (Nat.gcd p (q + 1)) *
           Nat.gcd (Nat.gcd K (u_c + 2)) (Nat.gcd (p - 1) q) *
           Nat.gcd (Nat.gcd (2 * K + 1) (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
         Nat.gcd (Nat.gcd ((K + 1) * Q₂ + (v_c * d + P₂)) ((K + 1) * Q₃ + (z_c * d + P₃)))
           (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
           Nat.gcd (Nat.gcd (K + 1) (r_c + 1)) (Nat.gcd p q) *
           Nat.gcd (Nat.gcd K (r_c + 1)) (Nat.gcd p (q + 1)) *
           Nat.gcd (Nat.gcd (K + 1) r_c) (Nat.gcd (p - 1) q) *
           Nat.gcd (Nat.gcd (2 * K + 1) (2 * r_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))))) ∧
      ((Nat.gcd (Nat.gcd (2 * b * q_a - 1) (2 * p + K))
          (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (Nat.gcd (2 * t_a + 1) K) (Nat.gcd p q) *
          Nat.gcd (Nat.gcd (2 * t_a + 3) K) (Nat.gcd p (q + 1)) *
          Nat.gcd (Nat.gcd (2 * t_a + 1) (K + 2)) (Nat.gcd (p - 1) q) *
          Nat.gcd (Nat.gcd (2 * t_a + 2) (K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
        Nat.gcd (Nat.gcd ((2 * p - (K + 2)) + ((K + 2) - 2 * p)) (2 * b * (q_a + 1) + 1))
          (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (Nat.gcd (2 * tbar_a + 1) (K + 2)) (Nat.gcd p q) *
          Nat.gcd (Nat.gcd (2 * tbar_a - 1) (K + 2)) (Nat.gcd p (q + 1)) *
          Nat.gcd (Nat.gcd (2 * tbar_a + 1) K) (Nat.gcd (p - 1) q) *
          Nat.gcd (Nat.gcd (2 * tbar_a) (K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       (Nat.gcd (Nat.gcd ((2 * q - K) + (K - 2 * q)) (2 * d * p_c + 1))
          (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (Nat.gcd K (2 * u_c + 1)) (Nat.gcd p q) *
          Nat.gcd (Nat.gcd (K + 2) (2 * u_c + 1)) (Nat.gcd p (q + 1)) *
          Nat.gcd (Nat.gcd K (2 * u_c + 3)) (Nat.gcd (p - 1) q) *
          Nat.gcd (Nat.gcd (K + 1) (2 * u_c + 2)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
        Nat.gcd (Nat.gcd ((K + 2) * Q₂ + (2 * v_c * d + P₂)) ((K + 2) * Q₃ + (2 * z_c * d + P₃)))
          (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (Nat.gcd (K + 2) (2 * r_c + 1)) (Nat.gcd p q) *
          Nat.gcd (Nat.gcd K (2 * r_c + 1)) (Nat.gcd p (q + 1)) *
          Nat.gcd (Nat.gcd (K + 2) (2 * r_c - 1)) (Nat.gcd (p - 1) q) *
          Nat.gcd (Nat.gcd (K + 1) (2 * r_c)) (Nat.gcd (2 * p - 1) (2 * q + 1))))) ∧
    -- 2. All 4 exact twelve-fold scaled-quotient-triple GCD decompositions
    ((Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1))
        (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (Nat.gcd p q) *
        Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) (Nat.gcd p (q + 1)) *
        Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (Nat.gcd (p - 1) q) *
        Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
      Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
        (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd p q) *
        Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (Nat.gcd p (q + 1)) *
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (p - 1) q) *
        Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
     (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
        (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (Nat.gcd p q) *
        Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (Nat.gcd p (q + 1)) *
        Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) (Nat.gcd (p - 1) q) *
        Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
      (1 ≤ k_c →
       Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1))
         (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd p q) *
         Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd p (q + 1)) *
         Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (Nat.gcd (p - 1) q) *
         Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))))) := by
  intro q q_a t_a tbar_a k_c p_c v_c z_c u_c r_c hq_fac
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_wp : Nat.gcd ((P₂ * p) % Q₂) ((P₃ * p) % Q₃) = Nat.gcd p q := h_col.1.1.1.symm
  clear h_col
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_wbarp : Nat.gcd (Q₂ - (P₂ * p) % Q₂) (Q₃ - (P₃ * p) % Q₃) = Nat.gcd p (q + 1) :=
    h_sh.1.2.2.1.1.symm
  have h_gcd_vq : Nat.gcd ((Q₂ * q) % P₂) ((Q₃ * q) % P₃) = Nat.gcd (p - 1) q :=
    h_sh.1.2.2.2.2.2.2.1.1.symm
  clear h_sh
  have h_cgr := combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_comb : Nat.gcd ((Q₂ - (P₂ * p) % Q₂) + (Q₂ * q) % P₂)
      ((Q₃ - (P₃ * p) % Q₃) + (Q₃ * q) % P₃) = Nat.gcd (2 * p - 1) (2 * q + 1) :=
    h_cgr.1.2.1
  clear h_cgr
  have h_305 := three_layer_convergent_shifted_cofactor_gcds_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_305_U0 := fun K => (h_305.2.1 K).1.1.1
  have h_305_U1 := fun K => (h_305.2.1 K).1.1.2.1
  have h_305_U2 := fun K => (h_305.2.1 K).1.1.2.2
  have h_305_W20 := fun K => (h_305.2.2 K).1.1
  clear h_305
  have h_311 := three_layer_universal_shifted_wp_decompositions_and_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_311_3 := h_311.2.2
  clear h_311
  have h_312 := three_layer_universal_shifted_complementary_remainder_decompositions_and_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_312_2 := h_312.2
  clear h_312
  have h_313 := three_layer_universal_cross_complementary_and_combined_remainder_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_313_2 := h_313.2.1
  have h_313_3_2 := h_313.2.2.2
  clear h_313
  have h_314 := three_layer_universal_layer_two_cross_complementary_and_fourfold_factorizations_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_314_1_2 := h_314.1.2
  clear h_314
  have h_315 := three_layer_super_critical_lattice_collapse_and_unconditional_abs_diff_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_315_2 := h_315.2.1
  clear h_315
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul4 := h_317.1.1
  have h_317_3 := h_317.2.2
  clear h_317
  have h_mul4_raw : ∀ X : ℕ,
      Nat.gcd X (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd X (Nat.gcd ((P₂ * p) % Q₂) ((P₃ * p) % Q₃)) *
        Nat.gcd X (Nat.gcd (Q₂ - (P₂ * p) % Q₂) (Q₃ - (P₃ * p) % Q₃)) *
        Nat.gcd X (Nat.gcd ((Q₂ * q) % P₂) ((Q₃ * q) % P₃)) *
        Nat.gcd X (Nat.gcd ((Q₂ - (P₂ * p) % Q₂) + (Q₂ * q) % P₂)
          ((Q₃ - (P₃ * p) % Q₃) + (Q₃ * q) % P₃)) := by
    intro X
    rw [h_gcd_wp, h_gcd_wbarp, h_gcd_vq, h_gcd_comb]
    exact h_mul4 X
  refine ⟨fun K => ?_, ?_⟩
  · refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · rw [← h_305_U0 K, ← (h_311_3 K).1.1.1.1.1, ← (h_312_2 K).1.1.1.1.1,
          ← (h_313_2 K).1.1.1.1, ← (h_313_3_2 K).1.1.1.1]
      exact h_mul4_raw _
    · rw [← (h_315_2 (K + 1)).1.1.1, ← (h_311_3 (K + 1)).1.1.1.2.1, ← (h_312_2 (K + 1)).1.1.1.2.1,
          ← (h_313_2 K).1.1.2.1, ← (h_313_3_2 K).1.1.1.2]
      exact h_mul4_raw _
    · rw [← (h_315_2 K).2.1.1, ← (h_311_3 K).1.1.2.1.1, ← (h_313_2 K).1.2.1.1,
          ← (h_312_2 K).1.1.2.1.1, ← (h_313_3_2 K).1.1.2.1]
      exact h_mul4_raw _
    · rw [← h_305_W20 (K + 1), ← (h_311_3 (K + 1)).1.1.2.2.1, ← (h_313_2 K).1.2.2.1,
          ← (h_312_2 (K + 1)).1.1.2.2.1, ← (h_313_3_2 K).1.1.2.2]
      exact h_mul4_raw _
    · rw [← h_305_U1 K, ← (h_311_3 K).1.2.1.1.1, ← (h_312_2 K).1.2.1.1.1,
          ← (h_313_2 K).2.1.1.1, ← (h_313_3_2 K).1.2.1.1]
      exact h_mul4_raw _
    · rw [← (h_315_2 (K + 1)).1.1.2.1, ← (h_311_3 (K + 1)).1.2.1.2.1, ← (h_312_2 (K + 1)).1.2.1.2.1,
          ← (h_313_2 K).2.1.2.1, ← (h_313_3_2 K).1.2.1.2]
      exact h_mul4_raw _
    · rw [← (h_315_2 K).2.1.2.1, ← (h_311_3 K).1.2.2.1.1, ← (h_313_2 K).2.2.1.1,
          ← (h_312_2 K).1.2.2.1.1, ← (h_313_3_2 K).1.2.2.1]
      exact h_mul4_raw _
    · rw [← (h_311_3 (K + 1)).1.2.2.2.1, ← (h_313_2 K).2.2.2.1,
          ← (h_312_2 (K + 1)).1.2.2.2.1, ← (h_313_3_2 K).1.2.2.2]
      exact h_mul4_raw _
    · rw [← h_305_U2 K, ← (h_311_3 K).2.1.1.1, ← (h_312_2 K).2.1.1.1,
          ← (h_314_1_2 K).1.1.1, ← (h_313_3_2 K).2.1.1.1]
      exact h_mul4_raw _
    · rw [← (h_315_2 (K + 2)).1.1.2.2, ← (h_311_3 (K + 2)).2.1.2.1, ← (h_312_2 (K + 2)).2.1.2.1,
          ← (h_314_1_2 K).1.2.1, ← (h_313_3_2 (K + 1)).2.1.2.1]
      exact h_mul4_raw _
    · rw [← (h_315_2 K).2.1.2.2, ← (h_311_3 K).2.2.1.1, ← (h_314_1_2 K).2.1.1,
          ← (h_312_2 K).2.2.1.1, ← (h_313_3_2 K).2.2.1.1]
      exact h_mul4_raw _
    · rw [← (h_311_3 (K + 2)).2.2.2.1, ← (h_314_1_2 K).2.2.1,
          ← (h_312_2 (K + 2)).2.2.2.1, ← (h_313_3_2 (K + 1)).2.2.2.1]
      exact h_mul4_raw _
  · refine ⟨⟨?_, ?_⟩, ⟨?_, fun hkc => ?_⟩⟩
    · rw [h_mul4, h_317_3.1.1.1, h_317_3.2.1.1.1, h_317_3.2.2.1.1.1, h_317_3.2.2.2.1.1]
    · rw [h_mul4, h_317_3.1.2.1.1, h_317_3.2.1.2.1.1, h_317_3.2.2.1.2.1.1, h_317_3.2.2.2.2.1.1]
    · rw [h_mul4, h_317_3.1.2.2.1.1, h_317_3.2.1.2.2.1.1, h_317_3.2.2.1.2.2.1.1, h_317_3.2.2.2.2.2.1.1]
    · rw [h_mul4, h_317_3.1.2.2.2.2 hkc, h_317_3.2.1.2.2.2.2 hkc,
          h_317_3.2.2.1.2.2.2.2 hkc, h_317_3.2.2.2.2.2.2.2 hkc]

/-- **Three-Layer Universal Shifted Primal and Floor Global-Remainder GCDs and Four-Fold
    Decompositions** (Theorem 319):
    For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, `q = c * d`, and every `K : ℕ`, the 8
    `K`-shifted primal and floor expressions
    `p + K`, `2 * p + K`, `(p - (K + 1)) + ((K + 1) - p)`, `(2 * p - (K + 2)) + ((K + 2) - 2 * p)`,
    `q + (K + 1)`, `2 * q + (K + 2)`, `(q - K) + (K - q)`, `(2 * q - K) + (K - 2 * q)`
    satisfy all 32 exact global-remainder GCD collapse identities and all 8 exact four-fold
    GCD decompositions against
    `G_tot = gcd(p, q) * gcd(p, q + 1) * gcd(p - 1, q) * gcd(2 * p - 1, 2 * q + 1)`. -/
theorem three_layer_universal_shifted_primal_and_floor_global_remainder_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    q = c * d →
    ∀ K : ℕ,
    -- 1. Primal K-shifted terms: p + K, 2 * p + K, |p - (K + 1)|, |2 * p - (K + 2)|
    ((((Nat.gcd (p + K) (Nat.gcd p q) = Nat.gcd K (Nat.gcd p q) ∧
        Nat.gcd (p + K) (Nat.gcd p (q + 1)) = Nat.gcd K (Nat.gcd p (q + 1)) ∧
        Nat.gcd (p + K) (Nat.gcd (p - 1) q) = Nat.gcd (K + 1) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (p + K) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (2 * K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd (p + K)
         (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd K (Nat.gcd p q) * Nat.gcd K (Nat.gcd p (q + 1)) *
         Nat.gcd (K + 1) (Nat.gcd (p - 1) q) * Nat.gcd (2 * K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
      ((Nat.gcd (2 * p + K) (Nat.gcd p q) = Nat.gcd K (Nat.gcd p q) ∧
        Nat.gcd (2 * p + K) (Nat.gcd p (q + 1)) = Nat.gcd K (Nat.gcd p (q + 1)) ∧
        Nat.gcd (2 * p + K) (Nat.gcd (p - 1) q) = Nat.gcd (K + 2) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (2 * p + K) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd (2 * p + K)
         (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd K (Nat.gcd p q) * Nat.gcd K (Nat.gcd p (q + 1)) *
         Nat.gcd (K + 2) (Nat.gcd (p - 1) q) * Nat.gcd (K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)))) ∧
     (((Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (Nat.gcd p q) = Nat.gcd (K + 1) (Nat.gcd p q) ∧
        Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (Nat.gcd p (q + 1)) = Nat.gcd (K + 1) (Nat.gcd p (q + 1)) ∧
        Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (Nat.gcd (p - 1) q) = Nat.gcd K (Nat.gcd (p - 1) q) ∧
        Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (2 * K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd ((p - (K + 1)) + ((K + 1) - p))
         (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd (K + 1) (Nat.gcd p q) * Nat.gcd (K + 1) (Nat.gcd p (q + 1)) *
         Nat.gcd K (Nat.gcd (p - 1) q) * Nat.gcd (2 * K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
      ((Nat.gcd ((2 * p - (K + 2)) + ((K + 2) - 2 * p)) (Nat.gcd p q) = Nat.gcd (K + 2) (Nat.gcd p q) ∧
        Nat.gcd ((2 * p - (K + 2)) + ((K + 2) - 2 * p)) (Nat.gcd p (q + 1)) = Nat.gcd (K + 2) (Nat.gcd p (q + 1)) ∧
        Nat.gcd ((2 * p - (K + 2)) + ((K + 2) - 2 * p)) (Nat.gcd (p - 1) q) = Nat.gcd K (Nat.gcd (p - 1) q) ∧
        Nat.gcd ((2 * p - (K + 2)) + ((K + 2) - 2 * p)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd ((2 * p - (K + 2)) + ((K + 2) - 2 * p))
         (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd (K + 2) (Nat.gcd p q) * Nat.gcd (K + 2) (Nat.gcd p (q + 1)) *
         Nat.gcd K (Nat.gcd (p - 1) q) * Nat.gcd (K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))))) ∧
    -- 2. Floor K-shifted terms: q + (K + 1), 2 * q + (K + 2), |q - K|, |2 * q - K|
    ((((Nat.gcd (q + (K + 1)) (Nat.gcd p q) = Nat.gcd (K + 1) (Nat.gcd p q) ∧
        Nat.gcd (q + (K + 1)) (Nat.gcd p (q + 1)) = Nat.gcd K (Nat.gcd p (q + 1)) ∧
        Nat.gcd (q + (K + 1)) (Nat.gcd (p - 1) q) = Nat.gcd (K + 1) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (q + (K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (2 * K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd (q + (K + 1))
         (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd (K + 1) (Nat.gcd p q) * Nat.gcd K (Nat.gcd p (q + 1)) *
         Nat.gcd (K + 1) (Nat.gcd (p - 1) q) * Nat.gcd (2 * K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
      ((Nat.gcd (2 * q + (K + 2)) (Nat.gcd p q) = Nat.gcd (K + 2) (Nat.gcd p q) ∧
        Nat.gcd (2 * q + (K + 2)) (Nat.gcd p (q + 1)) = Nat.gcd K (Nat.gcd p (q + 1)) ∧
        Nat.gcd (2 * q + (K + 2)) (Nat.gcd (p - 1) q) = Nat.gcd (K + 2) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (2 * q + (K + 2)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd (2 * q + (K + 2))
         (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd (K + 2) (Nat.gcd p q) * Nat.gcd K (Nat.gcd p (q + 1)) *
         Nat.gcd (K + 2) (Nat.gcd (p - 1) q) * Nat.gcd (K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)))) ∧
     (((Nat.gcd ((q - K) + (K - q)) (Nat.gcd p q) = Nat.gcd K (Nat.gcd p q) ∧
        Nat.gcd ((q - K) + (K - q)) (Nat.gcd p (q + 1)) = Nat.gcd (K + 1) (Nat.gcd p (q + 1)) ∧
        Nat.gcd ((q - K) + (K - q)) (Nat.gcd (p - 1) q) = Nat.gcd K (Nat.gcd (p - 1) q) ∧
        Nat.gcd ((q - K) + (K - q)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (2 * K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd ((q - K) + (K - q))
         (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd K (Nat.gcd p q) * Nat.gcd (K + 1) (Nat.gcd p (q + 1)) *
         Nat.gcd K (Nat.gcd (p - 1) q) * Nat.gcd (2 * K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
      ((Nat.gcd ((2 * q - K) + (K - 2 * q)) (Nat.gcd p q) = Nat.gcd K (Nat.gcd p q) ∧
        Nat.gcd ((2 * q - K) + (K - 2 * q)) (Nat.gcd p (q + 1)) = Nat.gcd (K + 2) (Nat.gcd p (q + 1)) ∧
        Nat.gcd ((2 * q - K) + (K - 2 * q)) (Nat.gcd (p - 1) q) = Nat.gcd K (Nat.gcd (p - 1) q) ∧
        Nat.gcd ((2 * q - K) + (K - 2 * q)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
       Nat.gcd ((2 * q - K) + (K - 2 * q))
         (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)) =
         Nat.gcd K (Nat.gcd p q) * Nat.gcd (K + 2) (Nat.gcd p (q + 1)) *
         Nat.gcd K (Nat.gcd (p - 1) q) * Nat.gcd (K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1))))) := by
  intro q hq_fac K
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (by rintro rfl; exact hp_ndvd (dvd_zero Q₂))
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul4 := h_317.1.1
  clear h_317
  -- Universal GCD collapse helpers
  have h_gcd_sum : ∀ X Y M D : ℕ, X + Y = M → D ∣ M → Nat.gcd X D = Nat.gcd Y D := by
    intro X Y M D hXY hDM
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right X D)
      have hM : Nat.gcd X D ∣ X + Y := hXY ▸ dvd_trans (Nat.gcd_dvd_right X D) hDM
      exact (Nat.dvd_add_right (Nat.gcd_dvd_left X D)).mp hM
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right Y D)
      have hM : Nat.gcd Y D ∣ X + Y := hXY ▸ dvd_trans (Nat.gcd_dvd_right Y D) hDM
      exact (Nat.dvd_add_left (Nat.gcd_dvd_left Y D)).mp hM
  have h_gcd_add : ∀ X Y M D : ℕ, X = M + Y → D ∣ M → Nat.gcd X D = Nat.gcd Y D := by
    intro X Y M D hXY hDM
    subst hXY
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (M + Y) D)
      have hM : Nat.gcd (M + Y) D ∣ M := dvd_trans (Nat.gcd_dvd_right (M + Y) D) hDM
      exact (Nat.dvd_add_right hM).mp (Nat.gcd_dvd_left (M + Y) D)
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right Y D)
      have hM : Nat.gcd Y D ∣ M := dvd_trans (Nat.gcd_dvd_right Y D) hDM
      exact dvd_add hM (Nat.gcd_dvd_left Y D)
  have h_odd_G22 : Nat.Coprime 2 (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    refine Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1)) ?_
    rw [Nat.coprime_two_left, Nat.odd_iff]
    omega
  have h_gcd_two : ∀ X : ℕ,
      Nat.gcd (2 * X) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd X (Nat.gcd (2 * p - 1) (2 * q + 1)) :=
    fun X => h_odd_G22.gcd_mul_left_cancel X
  -- Divisibility of G_ij into moduli
  have hG00_q : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
  have hG00_2q : Nat.gcd p q ∣ 2 * q := dvd_mul_of_dvd_right hG00_q 2
  have hG00_p : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
  have hG00_2p : Nat.gcd p q ∣ 2 * p := dvd_mul_of_dvd_right hG00_p 2
  have hG01_q1 : Nat.gcd p (q + 1) ∣ q + 1 := Nat.gcd_dvd_right p (q + 1)
  have hG01_2q1 : Nat.gcd p (q + 1) ∣ 2 * (q + 1) := dvd_mul_of_dvd_right hG01_q1 2
  have hG01_p : Nat.gcd p (q + 1) ∣ p := Nat.gcd_dvd_left p (q + 1)
  have hG01_2p : Nat.gcd p (q + 1) ∣ 2 * p := dvd_mul_of_dvd_right hG01_p 2
  have hG10_q : Nat.gcd (p - 1) q ∣ q := Nat.gcd_dvd_right (p - 1) q
  have hG10_2q : Nat.gcd (p - 1) q ∣ 2 * q := dvd_mul_of_dvd_right hG10_q 2
  have hG10_p1 : Nat.gcd (p - 1) q ∣ p - 1 := Nat.gcd_dvd_left (p - 1) q
  have hG10_2p1 : Nat.gcd (p - 1) q ∣ 2 * (p - 1) := dvd_mul_of_dvd_right hG10_p1 2
  have hG22_2q1 : Nat.gcd (2 * p - 1) (2 * q + 1) ∣ 2 * q + 1 :=
    Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1)
  have hG22_2p1 : Nat.gcd (2 * p - 1) (2 * q + 1) ∣ 2 * p - 1 :=
    Nat.gcd_dvd_left (2 * p - 1) (2 * q + 1)
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · -- 1.1. p + K
    have h1 : Nat.gcd (p + K) (Nat.gcd p q) = Nat.gcd K (Nat.gcd p q) :=
      h_gcd_add _ _ p _ rfl hG00_p
    have h2 : Nat.gcd (p + K) (Nat.gcd p (q + 1)) = Nat.gcd K (Nat.gcd p (q + 1)) :=
      h_gcd_add _ _ p _ rfl hG01_p
    have h3 : Nat.gcd (p + K) (Nat.gcd (p - 1) q) = Nat.gcd (K + 1) (Nat.gcd (p - 1) q) :=
      h_gcd_add _ _ (p - 1) _ (by omega) hG10_p1
    have h4 : Nat.gcd (p + K) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (2 * K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rw [← h_gcd_two (p + K)]
      exact h_gcd_add _ _ (2 * p - 1) _ (by omega) hG22_2p1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [h_mul4, h1, h2, h3, h4]
  · -- 1.2. 2 * p + K
    have h1 : Nat.gcd (2 * p + K) (Nat.gcd p q) = Nat.gcd K (Nat.gcd p q) :=
      h_gcd_add _ _ (2 * p) _ rfl hG00_2p
    have h2 : Nat.gcd (2 * p + K) (Nat.gcd p (q + 1)) = Nat.gcd K (Nat.gcd p (q + 1)) :=
      h_gcd_add _ _ (2 * p) _ rfl hG01_2p
    have h3 : Nat.gcd (2 * p + K) (Nat.gcd (p - 1) q) = Nat.gcd (K + 2) (Nat.gcd (p - 1) q) :=
      h_gcd_add _ _ (2 * (p - 1)) _ (by omega) hG10_2p1
    have h4 : Nat.gcd (2 * p + K) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) :=
      h_gcd_add _ _ (2 * p - 1) _ (by omega) hG22_2p1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [h_mul4, h1, h2, h3, h4]
  · -- 1.3. (p - (K + 1)) + ((K + 1) - p)
    have h_all :
        Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (Nat.gcd p q) = Nat.gcd (K + 1) (Nat.gcd p q) ∧
        Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (Nat.gcd p (q + 1)) = Nat.gcd (K + 1) (Nat.gcd p (q + 1)) ∧
        Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (Nat.gcd (p - 1) q) = Nat.gcd K (Nat.gcd (p - 1) q) ∧
        Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (2 * K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rcases le_total (K + 1) p with hK | hK
      · rw [Nat.sub_eq_zero_of_le hK, add_zero]
        refine ⟨h_gcd_sum _ _ p _ (by omega) hG00_p,
                h_gcd_sum _ _ p _ (by omega) hG01_p,
                h_gcd_sum _ _ (p - 1) _ (by omega) hG10_p1, ?_⟩
        rw [← h_gcd_two (p - (K + 1))]
        exact h_gcd_sum _ _ (2 * p - 1) _ (by omega) hG22_2p1
      · rw [Nat.sub_eq_zero_of_le hK, zero_add]
        refine ⟨(h_gcd_add (K + 1) ((K + 1) - p) p _ (by omega) hG00_p).symm,
                (h_gcd_add (K + 1) ((K + 1) - p) p _ (by omega) hG01_p).symm,
                (h_gcd_add K ((K + 1) - p) (p - 1) _ (by omega) hG10_p1).symm, ?_⟩
        rw [← h_gcd_two ((K + 1) - p)]
        exact (h_gcd_add (2 * K + 1) (2 * ((K + 1) - p)) (2 * p - 1) _ (by omega) hG22_2p1).symm
    refine ⟨h_all, ?_⟩
    rw [h_mul4, h_all.1, h_all.2.1, h_all.2.2.1, h_all.2.2.2]
  · -- 1.4. (2 * p - (K + 2)) + ((K + 2) - 2 * p)
    have h_all :
        Nat.gcd ((2 * p - (K + 2)) + ((K + 2) - 2 * p)) (Nat.gcd p q) = Nat.gcd (K + 2) (Nat.gcd p q) ∧
        Nat.gcd ((2 * p - (K + 2)) + ((K + 2) - 2 * p)) (Nat.gcd p (q + 1)) = Nat.gcd (K + 2) (Nat.gcd p (q + 1)) ∧
        Nat.gcd ((2 * p - (K + 2)) + ((K + 2) - 2 * p)) (Nat.gcd (p - 1) q) = Nat.gcd K (Nat.gcd (p - 1) q) ∧
        Nat.gcd ((2 * p - (K + 2)) + ((K + 2) - 2 * p)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rcases le_total (K + 2) (2 * p) with hK | hK
      · rw [Nat.sub_eq_zero_of_le hK, add_zero]
        exact ⟨h_gcd_sum _ _ (2 * p) _ (by omega) hG00_2p,
               h_gcd_sum _ _ (2 * p) _ (by omega) hG01_2p,
               h_gcd_sum _ _ (2 * (p - 1)) _ (by omega) hG10_2p1,
               h_gcd_sum _ _ (2 * p - 1) _ (by omega) hG22_2p1⟩
      · rw [Nat.sub_eq_zero_of_le hK, zero_add]
        exact ⟨(h_gcd_add (K + 2) ((K + 2) - 2 * p) (2 * p) _ (by omega) hG00_2p).symm,
               (h_gcd_add (K + 2) ((K + 2) - 2 * p) (2 * p) _ (by omega) hG01_2p).symm,
               (h_gcd_add K ((K + 2) - 2 * p) (2 * (p - 1)) _ (by omega) hG10_2p1).symm,
               (h_gcd_add (K + 1) ((K + 2) - 2 * p) (2 * p - 1) _ (by omega) hG22_2p1).symm⟩
    refine ⟨h_all, ?_⟩
    rw [h_mul4, h_all.1, h_all.2.1, h_all.2.2.1, h_all.2.2.2]
  · -- 2.1. q + (K + 1)
    have h1 : Nat.gcd (q + (K + 1)) (Nat.gcd p q) = Nat.gcd (K + 1) (Nat.gcd p q) :=
      h_gcd_add _ _ q _ rfl hG00_q
    have h2 : Nat.gcd (q + (K + 1)) (Nat.gcd p (q + 1)) = Nat.gcd K (Nat.gcd p (q + 1)) :=
      h_gcd_add _ _ (q + 1) _ (by omega) hG01_q1
    have h3 : Nat.gcd (q + (K + 1)) (Nat.gcd (p - 1) q) = Nat.gcd (K + 1) (Nat.gcd (p - 1) q) :=
      h_gcd_add _ _ q _ rfl hG10_q
    have h4 : Nat.gcd (q + (K + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (2 * K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rw [← h_gcd_two (q + (K + 1))]
      exact h_gcd_add _ _ (2 * q + 1) _ (by omega) hG22_2q1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [h_mul4, h1, h2, h3, h4]
  · -- 2.2. 2 * q + (K + 2)
    have h1 : Nat.gcd (2 * q + (K + 2)) (Nat.gcd p q) = Nat.gcd (K + 2) (Nat.gcd p q) :=
      h_gcd_add _ _ (2 * q) _ rfl hG00_2q
    have h2 : Nat.gcd (2 * q + (K + 2)) (Nat.gcd p (q + 1)) = Nat.gcd K (Nat.gcd p (q + 1)) :=
      h_gcd_add _ _ (2 * (q + 1)) _ (by omega) hG01_2q1
    have h3 : Nat.gcd (2 * q + (K + 2)) (Nat.gcd (p - 1) q) = Nat.gcd (K + 2) (Nat.gcd (p - 1) q) :=
      h_gcd_add _ _ (2 * q) _ rfl hG10_2q
    have h4 : Nat.gcd (2 * q + (K + 2)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
        Nat.gcd (K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) :=
      h_gcd_add _ _ (2 * q + 1) _ (by omega) hG22_2q1
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rw [h_mul4, h1, h2, h3, h4]
  · -- 2.3. (q - K) + (K - q)
    have h_all :
        Nat.gcd ((q - K) + (K - q)) (Nat.gcd p q) = Nat.gcd K (Nat.gcd p q) ∧
        Nat.gcd ((q - K) + (K - q)) (Nat.gcd p (q + 1)) = Nat.gcd (K + 1) (Nat.gcd p (q + 1)) ∧
        Nat.gcd ((q - K) + (K - q)) (Nat.gcd (p - 1) q) = Nat.gcd K (Nat.gcd (p - 1) q) ∧
        Nat.gcd ((q - K) + (K - q)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (2 * K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rcases le_total K q with hK | hK
      · rw [Nat.sub_eq_zero_of_le hK, add_zero]
        refine ⟨h_gcd_sum _ _ q _ (by omega) hG00_q,
                h_gcd_sum _ _ (q + 1) _ (by omega) hG01_q1,
                h_gcd_sum _ _ q _ (by omega) hG10_q, ?_⟩
        rw [← h_gcd_two (q - K)]
        exact h_gcd_sum _ _ (2 * q + 1) _ (by omega) hG22_2q1
      · rw [Nat.sub_eq_zero_of_le hK, zero_add]
        refine ⟨(h_gcd_add K (K - q) q _ (by omega) hG00_q).symm,
                (h_gcd_add (K + 1) (K - q) (q + 1) _ (by omega) hG01_q1).symm,
                (h_gcd_add K (K - q) q _ (by omega) hG10_q).symm, ?_⟩
        rw [← h_gcd_two (K - q)]
        exact (h_gcd_add (2 * K + 1) (2 * (K - q)) (2 * q + 1) _ (by omega) hG22_2q1).symm
    refine ⟨h_all, ?_⟩
    rw [h_mul4, h_all.1, h_all.2.1, h_all.2.2.1, h_all.2.2.2]
  · -- 2.4. (2 * q - K) + (K - 2 * q)
    have h_all :
        Nat.gcd ((2 * q - K) + (K - 2 * q)) (Nat.gcd p q) = Nat.gcd K (Nat.gcd p q) ∧
        Nat.gcd ((2 * q - K) + (K - 2 * q)) (Nat.gcd p (q + 1)) = Nat.gcd (K + 2) (Nat.gcd p (q + 1)) ∧
        Nat.gcd ((2 * q - K) + (K - 2 * q)) (Nat.gcd (p - 1) q) = Nat.gcd K (Nat.gcd (p - 1) q) ∧
        Nat.gcd ((2 * q - K) + (K - 2 * q)) (Nat.gcd (2 * p - 1) (2 * q + 1)) =
          Nat.gcd (K + 1) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
      rcases le_total K (2 * q) with hK | hK
      · rw [Nat.sub_eq_zero_of_le hK, add_zero]
        exact ⟨h_gcd_sum _ _ (2 * q) _ (by omega) hG00_2q,
               h_gcd_sum _ _ (2 * (q + 1)) _ (by omega) hG01_2q1,
               h_gcd_sum _ _ (2 * q) _ (by omega) hG10_2q,
               h_gcd_sum _ _ (2 * q + 1) _ (by omega) hG22_2q1⟩
      · rw [Nat.sub_eq_zero_of_le hK, zero_add]
        exact ⟨(h_gcd_add K (K - 2 * q) (2 * q) _ (by omega) hG00_2q).symm,
               (h_gcd_add (K + 2) (K - 2 * q) (2 * (q + 1)) _ (by omega) hG01_2q1).symm,
               (h_gcd_add K (K - 2 * q) (2 * q) _ (by omega) hG10_2q).symm,
               (h_gcd_add (K + 1) (K - 2 * q) (2 * q + 1) _ (by omega) hG22_2q1).symm⟩
    refine ⟨h_all, ?_⟩
    rw [h_mul4, h_all.1, h_all.2.1, h_all.2.2.1, h_all.2.2.2]

/-- **Three-Layer Vertical Even-Shift `(K, K, 2 * K)` and Consecutive-Shift Exact GCD
    Decompositions** (Theorem 320):
    For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, `q = c * d`, and every `K : ℕ`:
    1. **Layer-2 Even-Shift Parity Collapse & Vertical `(K, K, 2 * K)` Triple Products**:
       - `gcd(U_{2, 2 * K}) = gcd(2 * b * q_a - 1, p + K)` and
         `gcd(U_{1, K}) * gcd(U_{0, K}) * gcd(U_{2, 2 * K}) = gcd((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1), p + K)`;
       - `gcd(Ū_{2, 2 * K}) = gcd((p - K) + (K - p), 2 * b * (q_a + 1) + 1)` and
         `gcd(Ū_{0, K}) * gcd(Ū_{1, K}) * gcd(Ū_{2, 2 * K}) = gcd((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1), (p - K) + (K - p))`;
       - `gcd(W_{2, 2 * K}) = gcd((q - K) + (K - q), 2 * d * p_c + 1)` and
         `gcd(W_{0, K}) * gcd(W_{1, K}) * gcd(W_{2, 2 * K}) = gcd((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1), (q - K) + (K - q))`;
       - When `1 ≤ k_c`, `gcd(W̄_{2, 2 * K}) = gcd(2 * d * k_c - 1, q + K)` and
         `gcd(W̄_{1, K}) * gcd(W̄_{0, K}) * gcd(W̄_{2, 2 * K}) = gcd((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1), q + K)`.
    2. **Consecutive-Shift `(K, K + 1)` and `(2 * K, 2 * K + 2, 2 * K + 1)` Horizontal Products**:
       - `gcd(U_{0, K}) * gcd(U_{0, K + 1}) = gcd(b * q_a, (p + K) * (p + K + 1))`,
         `gcd(U_{1, K}) * gcd(U_{1, K + 1}) = gcd(b * q_a - 1, (p + K) * (p + K + 1))`,
         `gcd(U_{2, 2 * K}) * gcd(U_{2, 2 * K + 2}) * gcd(U_{2, 2 * K + 1}) = gcd(2 * b * q_a - 1, (p + K) * (p + K + 1) * (2 * (p + K) + 1))`;
       - `gcd(W̄_{0, K}) * gcd(W̄_{0, K + 1}) = gcd(d * k_c, (q + K) * (q + K + 1))`, and when `1 ≤ k_c`:
         `gcd(W̄_{1, K}) * gcd(W̄_{1, K + 1}) = gcd(d * k_c - 1, (q + K) * (q + K + 1))`,
         `gcd(W̄_{2, 2 * K}) * gcd(W̄_{2, 2 * K + 2}) * gcd(W̄_{2, 2 * K + 1}) = gcd(2 * d * k_c - 1, (q + K) * (q + K + 1) * (2 * (q + K) + 1))`. -/
theorem three_layer_vertical_even_shift_and_consecutive_shift_exact_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let w_a := (P₂ * a) % Q₂
    let s_a := (P₃ * a) % Q₃
    let wbar_a := Q₂ - w_a
    let sbar_a := Q₃ - s_a
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let v_c := (Q₂ * c) % P₂
    let z_c := (Q₃ * c) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    q = c * d →
    ∀ K : ℕ,
    -- 1. Layer-2 even-shift parity collapse & vertical (K, K, 2 * K) triple products
    (((Nat.gcd ((2 * w_a * b + Q₂) + (2 * K) * P₂) ((2 * s_a * b + Q₃) + (2 * K) * P₃) =
         Nat.gcd (2 * b * q_a - 1) (p + K) ∧
       Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃) *
       Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃) *
       Nat.gcd ((2 * w_a * b + Q₂) + (2 * K) * P₂) ((2 * s_a * b + Q₃) + (2 * K) * P₃) =
         Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (p + K)) ∧
      (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * K) * P₂) ((2 * sbar_a * b + Q₃) + (2 * K) * P₃) =
         Nat.gcd ((p - K) + (K - p)) (2 * b * (q_a + 1) + 1) ∧
       Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃) *
       Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃) *
       Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * K) * P₂) ((2 * sbar_a * b + Q₃) + (2 * K) * P₃) =
         Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
           ((p - K) + (K - p)))) ∧
     ((Nat.gcd ((2 * K) * Q₂ + (2 * w_c * d + P₂)) ((2 * K) * Q₃ + (2 * s_c * d + P₃)) =
         Nat.gcd ((q - K) + (K - q)) (2 * d * p_c + 1) ∧
       Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d) *
       Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)) *
       Nat.gcd ((2 * K) * Q₂ + (2 * w_c * d + P₂)) ((2 * K) * Q₃ + (2 * s_c * d + P₃)) =
         Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) ((q - K) + (K - q))) ∧
      (1 ≤ k_c →
       Nat.gcd ((2 * K) * Q₂ + (2 * v_c * d + P₂)) ((2 * K) * Q₃ + (2 * z_c * d + P₃)) =
         Nat.gcd (2 * d * k_c - 1) (q + K) ∧
       Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃)) *
       Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d) *
       Nat.gcd ((2 * K) * Q₂ + (2 * v_c * d + P₂)) ((2 * K) * Q₃ + (2 * z_c * d + P₃)) =
         Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (q + K)))) ∧
    -- 2. Consecutive-shift (K, K + 1) and (2 * K, 2 * K + 2, 2 * K + 1) horizontal products
    ((Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃) *
      Nat.gcd (w_a * b + (K + 1) * P₂) (s_a * b + (K + 1) * P₃) =
        Nat.gcd (b * q_a) ((p + K) * (p + K + 1)) ∧
      Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃) *
      Nat.gcd ((w_a * b + Q₂) + (K + 1) * P₂) ((s_a * b + Q₃) + (K + 1) * P₃) =
        Nat.gcd (b * q_a - 1) ((p + K) * (p + K + 1)) ∧
      Nat.gcd ((2 * w_a * b + Q₂) + (2 * K) * P₂) ((2 * s_a * b + Q₃) + (2 * K) * P₃) *
      Nat.gcd ((2 * w_a * b + Q₂) + (2 * K + 2) * P₂) ((2 * s_a * b + Q₃) + (2 * K + 2) * P₃) *
      Nat.gcd ((2 * w_a * b + Q₂) + (2 * K + 1) * P₂) ((2 * s_a * b + Q₃) + (2 * K + 1) * P₃) =
        Nat.gcd (2 * b * q_a - 1) ((p + K) * (p + K + 1) * (2 * (p + K) + 1))) ∧
     (Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d) *
      Nat.gcd ((K + 1) * Q₂ + v_c * d) ((K + 1) * Q₃ + z_c * d) =
        Nat.gcd (d * k_c) ((q + K) * (q + K + 1)) ∧
      (1 ≤ k_c →
       Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃)) *
       Nat.gcd ((K + 1) * Q₂ + (v_c * d + P₂)) ((K + 1) * Q₃ + (z_c * d + P₃)) =
         Nat.gcd (d * k_c - 1) ((q + K) * (q + K + 1)) ∧
       Nat.gcd ((2 * K) * Q₂ + (2 * v_c * d + P₂)) ((2 * K) * Q₃ + (2 * z_c * d + P₃)) *
       Nat.gcd ((2 * K + 2) * Q₂ + (2 * v_c * d + P₂)) ((2 * K + 2) * Q₃ + (2 * z_c * d + P₃)) *
       Nat.gcd ((2 * K + 1) * Q₂ + (2 * v_c * d + P₂)) ((2 * K + 1) * Q₃ + (2 * z_c * d + P₃)) =
         Nat.gcd (2 * d * k_c - 1) ((q + K) * (q + K + 1) * (2 * (q + K) + 1))))) := by
  intro q q_a w_a s_a wbar_a sbar_a k_c p_c v_c z_c w_c s_c hq_fac K
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have h_bqa_pos : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
  have h_305 := three_layer_convergent_shifted_cofactor_gcds_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_305_U0 := fun M => (h_305.2.1 M).1.1.1
  have h_305_U1 := fun M => (h_305.2.1 M).1.1.2.1
  have h_305_U2 := fun M => (h_305.2.1 M).1.1.2.2
  have h_305_W20 := fun M => (h_305.2.2 M).1.1
  clear h_305
  have h_306 := three_layer_subtractive_convergent_shifted_cofactor_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_306_Wbar := h_306.2.2.2
  clear h_306
  have h_315 := three_layer_super_critical_lattice_collapse_and_unconditional_abs_diff_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_315_2 := h_315.2.1
  clear h_315
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formI := h_317.1.2.1
  clear h_317
  -- Core multiplicative GCD helpers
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
  have h_consec : ∀ G x : ℕ, Nat.gcd G (x * (x + 1)) = Nat.gcd G x * Nat.gcd G (x + 1) := by
    intro G x
    exact h_gcd_mul_right G x (x + 1) (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x))
  have h_formI_right : ∀ G x : ℕ,
      Nat.gcd G (x * (x + 1) * (2 * x + 1)) =
        Nat.gcd G x * Nat.gcd G (x + 1) * Nat.gcd G (2 * x + 1) := by
    intro G x
    rw [Nat.gcd_comm G _, (h_formI x G).1,
        Nat.gcd_comm x G, Nat.gcd_comm (x + 1) G, Nat.gcd_comm (2 * x + 1) G]
  -- Odd cancellation helpers
  have h_odd_pos : ∀ m X : ℕ, Nat.gcd (2 * X) (2 * m + 1) = Nat.gcd X (2 * m + 1) := by
    intro m X
    have h_odd : Nat.Coprime 2 (2 * m + 1) := by
      rw [Nat.coprime_two_left, Nat.odd_iff]; omega
    exact h_odd.gcd_mul_left_cancel X
  have h_odd_neg : ∀ m X : ℕ, 1 ≤ m → Nat.gcd (2 * m - 1) (2 * X) = Nat.gcd (2 * m - 1) X := by
    intro m X hm
    have h_odd : Nat.Coprime 2 (2 * m - 1) := by
      rw [Nat.coprime_two_left, Nat.odd_iff]; omega
    rw [Nat.gcd_comm (2 * m - 1) (2 * X), h_odd.gcd_mul_left_cancel X, Nat.gcd_comm]
  -- Even-shift Layer 2 identities
  have h_U2_even : ∀ M : ℕ,
      Nat.gcd ((2 * w_a * b + Q₂) + (2 * M) * P₂) ((2 * s_a * b + Q₃) + (2 * M) * P₃) =
        Nat.gcd (2 * b * q_a - 1) (p + M) := by
    intro M
    rw [h_305_U2 (2 * M),
        show 2 * b * q_a = 2 * (b * q_a) by ring,
        show 2 * p + 2 * M = 2 * (p + M) by ring,
        h_odd_neg (b * q_a) (p + M) h_bqa_pos]
  have h_Ubar2_even : ∀ M : ℕ,
      Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * M) * P₂) ((2 * sbar_a * b + Q₃) + (2 * M) * P₃) =
        Nat.gcd ((p - M) + (M - p)) (2 * b * (q_a + 1) + 1) := by
    intro M
    rw [(h_315_2 (2 * M)).1.1.2.2,
        show (2 * p - 2 * M) + (2 * M - 2 * p) = 2 * ((p - M) + (M - p)) by omega,
        show 2 * b * (q_a + 1) + 1 = 2 * (b * (q_a + 1)) + 1 by ring,
        h_odd_pos (b * (q_a + 1)) ((p - M) + (M - p)),
        show 2 * (b * (q_a + 1)) + 1 = 2 * b * (q_a + 1) + 1 by ring]
  have h_W2_even : ∀ M : ℕ,
      Nat.gcd ((2 * M) * Q₂ + (2 * w_c * d + P₂)) ((2 * M) * Q₃ + (2 * s_c * d + P₃)) =
        Nat.gcd ((q - M) + (M - q)) (2 * d * p_c + 1) := by
    intro M
    rw [(h_315_2 (2 * M)).2.1.2.2,
        show (2 * q - 2 * M) + (2 * M - 2 * q) = 2 * ((q - M) + (M - q)) by omega,
        show 2 * d * p_c + 1 = 2 * (d * p_c) + 1 by ring,
        h_odd_pos (d * p_c) ((q - M) + (M - q)),
        show 2 * (d * p_c) + 1 = 2 * d * p_c + 1 by ring]
  have h_Wbar2_even : ∀ M : ℕ, 1 ≤ k_c →
      Nat.gcd ((2 * M) * Q₂ + (2 * v_c * d + P₂)) ((2 * M) * Q₃ + (2 * z_c * d + P₃)) =
        Nat.gcd (2 * d * k_c - 1) (q + M) := by
    intro M hkc
    have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc
    rw [(h_306_Wbar hkc (2 * M)).2.1,
        show 2 * d * k_c = 2 * (d * k_c) by ring,
        show 2 * q + 2 * M = 2 * (q + M) by ring,
        h_odd_neg (d * k_c) (q + M) h_dkc_pos]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, fun hkc => ?_⟩⟩, ⟨?_, ?_⟩⟩
  · -- 1.1.1. U vertical (K, K, 2 * K)
    refine ⟨h_U2_even K, ?_⟩
    rw [h_305_U1 K, h_305_U0 K, h_U2_even K]
    have h1 : (b * q_a - 1) + 1 = b * q_a := Nat.sub_add_cancel h_bqa_pos
    have h2 : 2 * (b * q_a - 1) + 1 = 2 * b * q_a - 1 := by
      have heq : (2 * (b * q_a - 1) + 1) + 1 = 2 * b * q_a := by
        calc (2 * (b * q_a - 1) + 1) + 1 = 2 * ((b * q_a - 1) + 1) := by ring
          _ = 2 * (b * q_a) := by rw [h1]
          _ = 2 * b * q_a := by ring
      exact (Nat.add_sub_cancel (2 * (b * q_a - 1) + 1) 1).symm.trans (by rw [heq])
    have hf := (h_formI (b * q_a - 1) (p + K)).1
    rw [h1, h2] at hf
    exact hf.symm
  · -- 1.1.2. Ū vertical (K, K, 2 * K)
    refine ⟨h_Ubar2_even K, ?_⟩
    rw [(h_315_2 K).1.1.1, (h_315_2 K).1.1.2.1, h_Ubar2_even K,
        Nat.gcd_comm ((p - K) + (K - p)) (b * (q_a + 1)),
        Nat.gcd_comm ((p - K) + (K - p)) (b * (q_a + 1) + 1),
        Nat.gcd_comm ((p - K) + (K - p)) (2 * b * (q_a + 1) + 1)]
    have hf := (h_formI (b * (q_a + 1)) ((p - K) + (K - p))).1
    rw [show 2 * (b * (q_a + 1)) + 1 = 2 * b * (q_a + 1) + 1 by ring] at hf
    exact hf.symm
  · -- 1.2.1. W vertical (K, K, 2 * K)
    refine ⟨h_W2_even K, ?_⟩
    rw [(h_315_2 K).2.1.1, (h_315_2 K).2.1.2.1, h_W2_even K,
        Nat.gcd_comm ((q - K) + (K - q)) (d * p_c),
        Nat.gcd_comm ((q - K) + (K - q)) (d * p_c + 1),
        Nat.gcd_comm ((q - K) + (K - q)) (2 * d * p_c + 1)]
    have hf := (h_formI (d * p_c) ((q - K) + (K - q))).1
    rw [show 2 * (d * p_c) + 1 = 2 * d * p_c + 1 by ring] at hf
    exact hf.symm
  · -- 1.2.2. W̄ vertical (K, K, 2 * K) under 1 ≤ k_c
    have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc
    refine ⟨h_Wbar2_even K hkc, ?_⟩
    rw [(h_306_Wbar hkc K).1, h_305_W20 K, h_Wbar2_even K hkc]
    have h1 : (d * k_c - 1) + 1 = d * k_c := Nat.sub_add_cancel h_dkc_pos
    have h2 : 2 * (d * k_c - 1) + 1 = 2 * d * k_c - 1 := by
      have heq : (2 * (d * k_c - 1) + 1) + 1 = 2 * d * k_c := by
        calc (2 * (d * k_c - 1) + 1) + 1 = 2 * ((d * k_c - 1) + 1) := by ring
          _ = 2 * (d * k_c) := by rw [h1]
          _ = 2 * d * k_c := by ring
      exact (Nat.add_sub_cancel (2 * (d * k_c - 1) + 1) 1).symm.trans (by rw [heq])
    have hf := (h_formI (d * k_c - 1) (q + K)).1
    rw [h1, h2] at hf
    exact hf.symm
  · -- 2.1. U consecutive-shift horizontal products
    refine ⟨?_, ?_, ?_⟩
    · rw [h_305_U0 K, h_305_U0 (K + 1),
          show p + (K + 1) = (p + K) + 1 by ring,
          ← h_consec (b * q_a) (p + K)]
    · rw [h_305_U1 K, h_305_U1 (K + 1),
          show p + (K + 1) = (p + K) + 1 by ring,
          ← h_consec (b * q_a - 1) (p + K)]
    · have h_even2 :
          Nat.gcd ((2 * w_a * b + Q₂) + (2 * K + 2) * P₂) ((2 * s_a * b + Q₃) + (2 * K + 2) * P₃) =
            Nat.gcd (2 * b * q_a - 1) (p + K + 1) := by
        rw [show 2 * K + 2 = 2 * (K + 1) by ring, h_U2_even (K + 1),
            show p + (K + 1) = p + K + 1 by ring]
      rw [h_U2_even K, h_even2, h_305_U2 (2 * K + 1),
          show 2 * p + (2 * K + 1) = 2 * (p + K) + 1 by ring,
          show p + K + 1 = (p + K) + 1 by ring,
          ← h_formI_right (2 * b * q_a - 1) (p + K)]
  · -- 2.2. W̄ consecutive-shift horizontal products
    refine ⟨?_, fun hkc => ⟨?_, ?_⟩⟩
    · rw [h_305_W20 K, h_305_W20 (K + 1),
          show q + (K + 1) = (q + K) + 1 by ring,
          ← h_consec (d * k_c) (q + K)]
    · rw [(h_306_Wbar hkc K).1, (h_306_Wbar hkc (K + 1)).1,
          show q + (K + 1) = (q + K) + 1 by ring,
          ← h_consec (d * k_c - 1) (q + K)]
    · have h_even2 :
          Nat.gcd ((2 * K + 2) * Q₂ + (2 * v_c * d + P₂)) ((2 * K + 2) * Q₃ + (2 * z_c * d + P₃)) =
            Nat.gcd (2 * d * k_c - 1) (q + K + 1) := by
        rw [show 2 * K + 2 = 2 * (K + 1) by ring, h_Wbar2_even (K + 1) hkc,
            show q + (K + 1) = q + K + 1 by ring]
      rw [h_Wbar2_even K hkc, h_even2, (h_306_Wbar hkc (2 * K + 1)).2.1,
          show 2 * q + (2 * K + 1) = 2 * (q + K) + 1 by ring,
          show q + K + 1 = (q + K) + 1 by ring,
          ← h_formI_right (2 * d * k_c - 1) (q + K)]

/-- **Three-Layer Unconditional Absolute-Difference Consecutive-Shift and Six-Fold Window Exact GCD Theorem**:
    For every irrational `α > 1`, `n ≥ 1`, and `(q, q_a, p, k_c, p_c, b, d)` in the convergents window
    with `q < Q₃`, across **all** shifts `K : ℕ` (unconditionally):
    1. **Universal Absolute-Difference Consecutive-Shift Coprimality and Exact GCD Principles**:
       For every `N, K, G : ℕ`, writing `Δ_N(M) = (N - M) + (M - N)` and
       `Δ_{2N}(2 * K + 1) = (2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N)`:
       - `Nat.Coprime (Δ_N(K)) (Δ_N(K + 1))`
       - `Nat.gcd (Δ_N(K)) G * Nat.gcd (Δ_N(K + 1)) G = Nat.gcd (Δ_N(K) * Δ_N(K + 1)) G`
       - `Nat.gcd (Δ_N(K)) G * Nat.gcd (Δ_N(K + 1)) G * Nat.gcd (Δ_{2N}(2 * K + 1)) G = Nat.gcd (Δ_N(K) * Δ_N(K + 1) * Δ_{2N}(2 * K + 1)) G`
    2. **Unconditional Consecutive-Shift Horizontal Product Exact GCDs for `Ū` and `W`**:
       - `gcd(Ū_{0,K}) * gcd(Ū_{0,K+1}) = gcd(Δ_p(K) * Δ_p(K+1), b * (q_a + 1))`
       - `gcd(Ū_{1,K}) * gcd(Ū_{1,K+1}) = gcd(Δ_p(K) * Δ_p(K+1), b * (q_a + 1) + 1)`
       - `gcd(Ū_{2,2*K}) * gcd(Ū_{2,2*K+2}) * gcd(Ū_{2,2*K+1}) = gcd(Δ_p(K) * Δ_p(K+1) * Δ_{2p}(2*K+1), 2 * b * (q_a + 1) + 1)`
       - `gcd(W_{0,K}) * gcd(W_{0,K+1}) = gcd(Δ_q(K) * Δ_q(K+1), d * p_c)`
       - `gcd(W_{1,K}) * gcd(W_{1,K+1}) = gcd(Δ_q(K) * Δ_q(K+1), d * p_c + 1)`
       - `gcd(W_{2,2*K}) * gcd(W_{2,2*K+2}) * gcd(W_{2,2*K+1}) = gcd(Δ_q(K) * Δ_q(K+1) * Δ_{2q}(2*K+1), 2 * d * p_c + 1)`
    3. **Six-Fold Consecutive-Window `(K, K + 1, 2 * K, 2 * K + 2)` Exact GCD Identities**:
       - `(gcd(U_{1,K}) * gcd(U_{0,K}) * gcd(U_{2,2*K})) * (gcd(U_{1,K+1}) * gcd(U_{0,K+1}) * gcd(U_{2,2*K+2})) = gcd((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1), (p + K) * (p + K + 1))`
       - `(gcd(Ū_{0,K}) * gcd(Ū_{1,K}) * gcd(Ū_{2,2*K})) * (gcd(Ū_{0,K+1}) * gcd(Ū_{1,K+1}) * gcd(Ū_{2,2*K+2})) = gcd((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1), Δ_p(K) * Δ_p(K + 1))`
       - `(gcd(W_{0,K}) * gcd(W_{1,K}) * gcd(W_{2,2*K})) * (gcd(W_{0,K+1}) * gcd(W_{1,K+1}) * gcd(W_{2,2*K+2})) = gcd((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1), Δ_q(K) * Δ_q(K + 1))`
       - `1 ≤ k_c → (gcd(W̄_{1,K}) * gcd(W̄_{0,K}) * gcd(W̄_{2,2*K})) * (gcd(W̄_{1,K+1}) * gcd(W̄_{0,K+1}) * gcd(W̄_{2,2*K+2})) = gcd((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1), (q + K) * (q + K + 1))` -/
theorem three_layer_unconditional_abs_diff_consecutive_and_sixfold_window_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let w_a := (P₂ * a) % Q₂
    let s_a := (P₃ * a) % Q₃
    let wbar_a := Q₂ - w_a
    let sbar_a := Q₃ - s_a
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let v_c := (Q₂ * c) % P₂
    let z_c := (Q₃ * c) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    q = c * d →
    ∀ K : ℕ,
        -- 1. Universal absolute-difference consecutive-shift exact GCD principles
        ((∀ N M G : ℕ,
            Nat.Coprime ((N - M) + (M - N)) ((N - (M + 1)) + ((M + 1) - N)) ∧
            Nat.gcd ((N - M) + (M - N)) G * Nat.gcd ((N - (M + 1)) + ((M + 1) - N)) G =
              Nat.gcd (((N - M) + (M - N)) * ((N - (M + 1)) + ((M + 1) - N))) G ∧
            Nat.gcd ((N - M) + (M - N)) G * Nat.gcd ((N - (M + 1)) + ((M + 1) - N)) G *
              Nat.gcd ((2 * N - (2 * M + 1)) + ((2 * M + 1) - 2 * N)) G =
                Nat.gcd (((N - M) + (M - N)) * ((N - (M + 1)) + ((M + 1) - N)) *
                  ((2 * N - (2 * M + 1)) + ((2 * M + 1) - 2 * N))) G) ∧
        -- 2. Unconditional consecutive-shift horizontal product exact GCDs for Ū and W
         ((Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃) *
            Nat.gcd (wbar_a * b + (K + 1) * P₂) (sbar_a * b + (K + 1) * P₃) =
              Nat.gcd (((p - K) + (K - p)) * ((p - (K + 1)) + ((K + 1) - p))) (b * (q_a + 1)) ∧
           Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃) *
            Nat.gcd ((wbar_a * b + Q₂) + (K + 1) * P₂) ((sbar_a * b + Q₃) + (K + 1) * P₃) =
              Nat.gcd (((p - K) + (K - p)) * ((p - (K + 1)) + ((K + 1) - p))) (b * (q_a + 1) + 1) ∧
           Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * K) * P₂) ((2 * sbar_a * b + Q₃) + (2 * K) * P₃) *
            Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * K + 2) * P₂) ((2 * sbar_a * b + Q₃) + (2 * K + 2) * P₃) *
            Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * K + 1) * P₂) ((2 * sbar_a * b + Q₃) + (2 * K + 1) * P₃) =
              Nat.gcd (((p - K) + (K - p)) * ((p - (K + 1)) + ((K + 1) - p)) *
                ((2 * p - (2 * K + 1)) + ((2 * K + 1) - 2 * p))) (2 * b * (q_a + 1) + 1)) ∧
          (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d) *
            Nat.gcd ((K + 1) * Q₂ + w_c * d) ((K + 1) * Q₃ + s_c * d) =
              Nat.gcd (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q))) (d * p_c) ∧
           Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)) *
            Nat.gcd ((K + 1) * Q₂ + (w_c * d + P₂)) ((K + 1) * Q₃ + (s_c * d + P₃)) =
              Nat.gcd (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q))) (d * p_c + 1) ∧
           Nat.gcd ((2 * K) * Q₂ + (2 * w_c * d + P₂)) ((2 * K) * Q₃ + (2 * s_c * d + P₃)) *
            Nat.gcd ((2 * K + 2) * Q₂ + (2 * w_c * d + P₂)) ((2 * K + 2) * Q₃ + (2 * s_c * d + P₃)) *
            Nat.gcd ((2 * K + 1) * Q₂ + (2 * w_c * d + P₂)) ((2 * K + 1) * Q₃ + (2 * s_c * d + P₃)) =
              Nat.gcd (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q)) *
                ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))) (2 * d * p_c + 1)))) ∧
        -- 3. Six-fold consecutive-window (K, K + 1, 2 * K, 2 * K + 2) exact GCD identities
        (((Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃) *
            Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃) *
            Nat.gcd ((2 * w_a * b + Q₂) + (2 * K) * P₂) ((2 * s_a * b + Q₃) + (2 * K) * P₃)) *
           (Nat.gcd ((w_a * b + Q₂) + (K + 1) * P₂) ((s_a * b + Q₃) + (K + 1) * P₃) *
            Nat.gcd (w_a * b + (K + 1) * P₂) (s_a * b + (K + 1) * P₃) *
            Nat.gcd ((2 * w_a * b + Q₂) + (2 * K + 2) * P₂) ((2 * s_a * b + Q₃) + (2 * K + 2) * P₃)) =
              Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) ((p + K) * (p + (K + 1))) ∧
          (Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃) *
            Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃) *
            Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * K) * P₂) ((2 * sbar_a * b + Q₃) + (2 * K) * P₃)) *
           (Nat.gcd (wbar_a * b + (K + 1) * P₂) (sbar_a * b + (K + 1) * P₃) *
            Nat.gcd ((wbar_a * b + Q₂) + (K + 1) * P₂) ((sbar_a * b + Q₃) + (K + 1) * P₃) *
            Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * K + 2) * P₂) ((2 * sbar_a * b + Q₃) + (2 * K + 2) * P₃)) =
              Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
                (((p - K) + (K - p)) * ((p - (K + 1)) + ((K + 1) - p)))) ∧
         ((Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d) *
            Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)) *
            Nat.gcd ((2 * K) * Q₂ + (2 * w_c * d + P₂)) ((2 * K) * Q₃ + (2 * s_c * d + P₃))) *
           (Nat.gcd ((K + 1) * Q₂ + w_c * d) ((K + 1) * Q₃ + s_c * d) *
            Nat.gcd ((K + 1) * Q₂ + (w_c * d + P₂)) ((K + 1) * Q₃ + (s_c * d + P₃)) *
            Nat.gcd ((2 * K + 2) * Q₂ + (2 * w_c * d + P₂)) ((2 * K + 2) * Q₃ + (2 * s_c * d + P₃))) =
              Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
                (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q))) ∧
          (1 ≤ k_c →
            (Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃)) *
              Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d) *
              Nat.gcd ((2 * K) * Q₂ + (2 * v_c * d + P₂)) ((2 * K) * Q₃ + (2 * z_c * d + P₃))) *
             (Nat.gcd ((K + 1) * Q₂ + (v_c * d + P₂)) ((K + 1) * Q₃ + (z_c * d + P₃)) *
              Nat.gcd ((K + 1) * Q₂ + v_c * d) ((K + 1) * Q₃ + z_c * d) *
              Nat.gcd ((2 * K + 2) * Q₂ + (2 * v_c * d + P₂)) ((2 * K + 2) * Q₃ + (2 * z_c * d + P₃))) =
                Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) ((q + K) * (q + (K + 1)))))) := by
  intro q q_a w_a s_a wbar_a sbar_a k_c p_c v_c z_c w_c s_c hq_fac K
  have h_315_2 := (three_layer_super_critical_lattice_collapse_and_unconditional_abs_diff_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac).2.1
  have h_317_1 := (three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac).1
  have h_formI := h_317_1.2.1
  clear h_317_1
  have h_320 := three_layer_vertical_even_shift_and_consecutive_shift_exact_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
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
  have h_gcd_mul_left : ∀ n m G : ℕ, Nat.Coprime n m →
      Nat.gcd n G * Nat.gcd m G = Nat.gcd (n * m) G := by
    intro n m G hcop
    rw [Nat.gcd_comm n G, Nat.gcd_comm m G, Nat.gcd_comm (n * m) G, h_gcd_mul_right G n m hcop]
  -- Universal absolute-difference consecutive-shift helper
  have h_abs_consec : ∀ N M G : ℕ,
      Nat.Coprime ((N - M) + (M - N)) ((N - (M + 1)) + ((M + 1) - N)) ∧
      Nat.gcd ((N - M) + (M - N)) G * Nat.gcd ((N - (M + 1)) + ((M + 1) - N)) G =
        Nat.gcd (((N - M) + (M - N)) * ((N - (M + 1)) + ((M + 1) - N))) G ∧
      Nat.gcd ((N - M) + (M - N)) G * Nat.gcd ((N - (M + 1)) + ((M + 1) - N)) G *
        Nat.gcd ((2 * N - (2 * M + 1)) + ((2 * M + 1) - 2 * N)) G =
          Nat.gcd (((N - M) + (M - N)) * ((N - (M + 1)) + ((M + 1) - N)) *
            ((2 * N - (2 * M + 1)) + ((2 * M + 1) - 2 * N))) G := by
    intro N M G
    rcases le_or_gt (M + 1) N with hle | hgt
    · -- Case M + 1 ≤ N: let x = N - (M + 1)
      have hx0 : (N - (M + 1)) + ((M + 1) - N) = N - (M + 1) := by omega
      have hx1 : (N - M) + (M - N) = (N - (M + 1)) + 1 := by omega
      have hx2 : (2 * N - (2 * M + 1)) + ((2 * M + 1) - 2 * N) = 2 * (N - (M + 1)) + 1 := by omega
      have hcop : Nat.Coprime ((N - M) + (M - N)) ((N - (M + 1)) + ((M + 1) - N)) := by
        rw [hx1, hx0]
        exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (N - (M + 1)))).symm
      refine ⟨hcop, h_gcd_mul_left _ _ G hcop, ?_⟩
      rw [hx1, hx0, hx2,
          Nat.mul_comm (Nat.gcd ((N - (M + 1)) + 1) G) (Nat.gcd (N - (M + 1)) G),
          Nat.mul_comm ((N - (M + 1)) + 1) (N - (M + 1)),
          ← (h_formI (N - (M + 1)) G).1]
    · -- Case N ≤ M: let x = M - N
      have hx0 : (N - M) + (M - N) = M - N := by omega
      have hx1 : (N - (M + 1)) + ((M + 1) - N) = (M - N) + 1 := by omega
      have hx2 : (2 * N - (2 * M + 1)) + ((2 * M + 1) - 2 * N) = 2 * (M - N) + 1 := by omega
      have hcop : Nat.Coprime ((N - M) + (M - N)) ((N - (M + 1)) + ((M + 1) - N)) := by
        rw [hx0, hx1]
        exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (M - N))
      refine ⟨hcop, h_gcd_mul_left _ _ G hcop, ?_⟩
      rw [hx0, hx1, hx2, ← (h_formI (M - N) G).1]
  refine ⟨⟨h_abs_consec, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, fun hkc => ?_⟩⟩⟩
  · -- 2.1. Ū consecutive-shift horizontal products
    refine ⟨?_, ?_, ?_⟩
    · rw [(h_315_2 K).1.1.1, (h_315_2 (K + 1)).1.1.1, (h_abs_consec p K (b * (q_a + 1))).2.1]
    · rw [(h_315_2 K).1.1.2.1, (h_315_2 (K + 1)).1.1.2.1, (h_abs_consec p K (b * (q_a + 1) + 1)).2.1]
    · have h_even2 :
          Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * K + 2) * P₂) ((2 * sbar_a * b + Q₃) + (2 * K + 2) * P₃) =
            Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) (2 * b * (q_a + 1) + 1) := by
        rw [show 2 * K + 2 = 2 * (K + 1) by ring, (h_320 (K + 1)).1.1.2.1]
      rw [(h_320 K).1.1.2.1, h_even2, (h_315_2 (2 * K + 1)).1.1.2.2,
          (h_abs_consec p K (2 * b * (q_a + 1) + 1)).2.2]
  · -- 2.2. W consecutive-shift horizontal products
    refine ⟨?_, ?_, ?_⟩
    · rw [(h_315_2 K).2.1.1, (h_315_2 (K + 1)).2.1.1, (h_abs_consec q K (d * p_c)).2.1]
    · rw [(h_315_2 K).2.1.2.1, (h_315_2 (K + 1)).2.1.2.1, (h_abs_consec q K (d * p_c + 1)).2.1]
    · have h_even2 :
          Nat.gcd ((2 * K + 2) * Q₂ + (2 * w_c * d + P₂)) ((2 * K + 2) * Q₃ + (2 * s_c * d + P₃)) =
            Nat.gcd ((q - (K + 1)) + ((K + 1) - q)) (2 * d * p_c + 1) := by
        rw [show 2 * K + 2 = 2 * (K + 1) by ring, (h_320 (K + 1)).1.2.1.1]
      rw [(h_320 K).1.2.1.1, h_even2, (h_315_2 (2 * K + 1)).2.1.2.2,
          (h_abs_consec q K (2 * d * p_c + 1)).2.2]
  · -- 3.1.1. U six-fold consecutive-window exact GCD
    have h_vert_K := (h_320 K).1.1.1.2
    have h_vert_K1 :
        Nat.gcd ((w_a * b + Q₂) + (K + 1) * P₂) ((s_a * b + Q₃) + (K + 1) * P₃) *
        Nat.gcd (w_a * b + (K + 1) * P₂) (s_a * b + (K + 1) * P₃) *
        Nat.gcd ((2 * w_a * b + Q₂) + (2 * K + 2) * P₂) ((2 * s_a * b + Q₃) + (2 * K + 2) * P₃) =
          Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (p + (K + 1)) := by
      rw [show 2 * K + 2 = 2 * (K + 1) by ring]
      exact (h_320 (K + 1)).1.1.1.2
    rw [h_vert_K, h_vert_K1]
    have hcop : Nat.Coprime (p + K) (p + (K + 1)) := by
      rw [show p + (K + 1) = (p + K) + 1 by ring]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (p + K))
    exact (h_gcd_mul_right ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (p + K) (p + (K + 1)) hcop).symm
  · -- 3.1.2. Ū six-fold consecutive-window exact GCD
    have h_vert_K := (h_320 K).1.1.2.2
    have h_vert_K1 :
        Nat.gcd (wbar_a * b + (K + 1) * P₂) (sbar_a * b + (K + 1) * P₃) *
        Nat.gcd ((wbar_a * b + Q₂) + (K + 1) * P₂) ((sbar_a * b + Q₃) + (K + 1) * P₃) *
        Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * K + 2) * P₂) ((2 * sbar_a * b + Q₃) + (2 * K + 2) * P₃) =
          Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
            ((p - (K + 1)) + ((K + 1) - p)) := by
      rw [show 2 * K + 2 = 2 * (K + 1) by ring]
      exact (h_320 (K + 1)).1.1.2.2
    rw [h_vert_K, h_vert_K1]
    exact (h_gcd_mul_right ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
      ((p - K) + (K - p)) ((p - (K + 1)) + ((K + 1) - p)) (h_abs_consec p K 0).1).symm
  · -- 3.2.1. W six-fold consecutive-window exact GCD
    have h_vert_K := (h_320 K).1.2.1.2
    have h_vert_K1 :
        Nat.gcd ((K + 1) * Q₂ + w_c * d) ((K + 1) * Q₃ + s_c * d) *
        Nat.gcd ((K + 1) * Q₂ + (w_c * d + P₂)) ((K + 1) * Q₃ + (s_c * d + P₃)) *
        Nat.gcd ((2 * K + 2) * Q₂ + (2 * w_c * d + P₂)) ((2 * K + 2) * Q₃ + (2 * s_c * d + P₃)) =
          Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
            ((q - (K + 1)) + ((K + 1) - q)) := by
      rw [show 2 * K + 2 = 2 * (K + 1) by ring]
      exact (h_320 (K + 1)).1.2.1.2
    rw [h_vert_K, h_vert_K1]
    exact (h_gcd_mul_right ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
      ((q - K) + (K - q)) ((q - (K + 1)) + ((K + 1) - q)) (h_abs_consec q K 0).1).symm
  · -- 3.2.2. W̄ six-fold consecutive-window exact GCD under 1 ≤ k_c
    have h_vert_K := ((h_320 K).1.2.2 hkc).2
    have h_vert_K1 :
        Nat.gcd ((K + 1) * Q₂ + (v_c * d + P₂)) ((K + 1) * Q₃ + (z_c * d + P₃)) *
        Nat.gcd ((K + 1) * Q₂ + v_c * d) ((K + 1) * Q₃ + z_c * d) *
        Nat.gcd ((2 * K + 2) * Q₂ + (2 * v_c * d + P₂)) ((2 * K + 2) * Q₃ + (2 * z_c * d + P₃)) =
          Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (q + (K + 1)) := by
      rw [show 2 * K + 2 = 2 * (K + 1) by ring]
      exact ((h_320 (K + 1)).1.2.2 hkc).2
    rw [h_vert_K, h_vert_K1]
    have hcop : Nat.Coprime (q + K) (q + (K + 1)) := by
      rw [show q + (K + 1) = (q + K) + 1 by ring]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q + K))
    exact (h_gcd_mul_right ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (q + K) (q + (K + 1)) hcop).symm

/-- **Three-Layer Odd-Shift Doubled Parity Collapse and Nine-Fold Consecutive-Window Exact GCD Theorem**:
    For every irrational `α > 1` and convergent window `P₂/Q₂, P₃/Q₃` with `p < Q₃`, `¬ Q₂ ∣ p`,
    `p = a * b`, `q = c * d`, across **all** shifts `K : ℕ` (unconditionally):
    1. **Doubled Layer-0 and Layer-1 Odd-Shift (`2 * K + 1`) Parity Collapse & Vertical Triple Products**:
       - `gcd(2 • U_{0, 2*K+1}) = gcd(b * q_a, 2 * (p + K) + 1)`,
         `gcd(2 • U_{1, 2*K+1}) = gcd(b * q_a - 1, 2 * (p + K) + 1)`, and
         `gcd(2 • U_{1, 2*K+1}) * gcd(2 • U_{0, 2*K+1}) * gcd(U_{2, 2*K+1}) = gcd((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1), 2 * (p + K) + 1)`;
       - `gcd(2 • Ū_{0, 2*K+1}) = gcd(Δ_{2p}(2 * K + 1), b * (q_a + 1))`,
         `gcd(2 • Ū_{1, 2*K+1}) = gcd(Δ_{2p}(2 * K + 1), b * (q_a + 1) + 1)`, and
         `gcd(2 • Ū_{0, 2*K+1}) * gcd(2 • Ū_{1, 2*K+1}) * gcd(Ū_{2, 2*K+1}) = gcd((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1), Δ_{2p}(2 * K + 1))`;
       - `gcd(2 • W_{0, 2*K+1}) = gcd(Δ_{2q}(2 * K + 1), d * p_c)`,
         `gcd(2 • W_{1, 2*K+1}) = gcd(Δ_{2q}(2 * K + 1), d * p_c + 1)`, and
         `gcd(2 • W_{0, 2*K+1}) * gcd(2 • W_{1, 2*K+1}) * gcd(W_{2, 2*K+1}) = gcd((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1), Δ_{2q}(2 * K + 1))`;
       - `gcd(2 • W̄_{0, 2*K+1}) = gcd(d * k_c, 2 * (q + K) + 1)`, and when `1 ≤ k_c`:
         `gcd(2 • W̄_{1, 2*K+1}) = gcd(d * k_c - 1, 2 * (q + K) + 1)` and
         `gcd(2 • W̄_{1, 2*K+1}) * gcd(2 • W̄_{0, 2*K+1}) * gcd(W̄_{2, 2*K+1}) = gcd((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1), 2 * (q + K) + 1)`.
    2. **Nine-Fold Full Consecutive-Window `(K, K + 1, 2 * K, 2 * K + 1, 2 * K + 2)` Exact GCD Identities**:
       - For `U`: the 9-fold window product equals `gcd((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1), (p + K) * (p + (K + 1)) * (2 * (p + K) + 1))`;
       - For `Ū`: the 9-fold window product equals `gcd((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1), Δ_p(K) * Δ_p(K + 1) * Δ_{2p}(2 * K + 1))`;
       - For `W`: the 9-fold window product equals `gcd((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1), Δ_q(K) * Δ_q(K + 1) * Δ_{2q}(2 * K + 1))`;
       - For `W̄` (`1 ≤ k_c`): the 9-fold window product equals `gcd((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1), (q + K) * (q + (K + 1)) * (2 * (q + K) + 1))`. -/
theorem three_layer_odd_shift_doubled_parity_collapse_and_ninefold_window_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let w_a := (P₂ * a) % Q₂
    let s_a := (P₃ * a) % Q₃
    let wbar_a := Q₂ - w_a
    let sbar_a := Q₃ - s_a
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let v_c := (Q₂ * c) % P₂
    let z_c := (Q₃ * c) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    q = c * d →
    ∀ K : ℕ,
      -- 1. Doubled Layer-0 and Layer-1 odd-shift (2 * K + 1) parity collapse & vertical triple products
      ((((Nat.gcd (2 * (w_a * b) + (2 * K + 1) * P₂) (2 * (s_a * b) + (2 * K + 1) * P₃) =
            Nat.gcd (b * q_a) (2 * (p + K) + 1) ∧
          Nat.gcd (2 * (w_a * b + Q₂) + (2 * K + 1) * P₂) (2 * (s_a * b + Q₃) + (2 * K + 1) * P₃) =
            Nat.gcd (b * q_a - 1) (2 * (p + K) + 1) ∧
          Nat.gcd (2 * (w_a * b + Q₂) + (2 * K + 1) * P₂) (2 * (s_a * b + Q₃) + (2 * K + 1) * P₃) *
          Nat.gcd (2 * (w_a * b) + (2 * K + 1) * P₂) (2 * (s_a * b) + (2 * K + 1) * P₃) *
          Nat.gcd ((2 * w_a * b + Q₂) + (2 * K + 1) * P₂) ((2 * s_a * b + Q₃) + (2 * K + 1) * P₃) =
            Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (2 * (p + K) + 1)) ∧
         (Nat.gcd (2 * (wbar_a * b) + (2 * K + 1) * P₂) (2 * (sbar_a * b) + (2 * K + 1) * P₃) =
            Nat.gcd ((2 * p - (2 * K + 1)) + ((2 * K + 1) - 2 * p)) (b * (q_a + 1)) ∧
          Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * K + 1) * P₂) (2 * (sbar_a * b + Q₃) + (2 * K + 1) * P₃) =
            Nat.gcd ((2 * p - (2 * K + 1)) + ((2 * K + 1) - 2 * p)) (b * (q_a + 1) + 1) ∧
          Nat.gcd (2 * (wbar_a * b) + (2 * K + 1) * P₂) (2 * (sbar_a * b) + (2 * K + 1) * P₃) *
          Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * K + 1) * P₂) (2 * (sbar_a * b + Q₃) + (2 * K + 1) * P₃) *
          Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * K + 1) * P₂) ((2 * sbar_a * b + Q₃) + (2 * K + 1) * P₃) =
            Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
              ((2 * p - (2 * K + 1)) + ((2 * K + 1) - 2 * p)))) ∧
        ((Nat.gcd ((2 * K + 1) * Q₂ + 2 * (w_c * d)) ((2 * K + 1) * Q₃ + 2 * (s_c * d)) =
            Nat.gcd ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q)) (d * p_c) ∧
          Nat.gcd ((2 * K + 1) * Q₂ + 2 * (w_c * d + P₂)) ((2 * K + 1) * Q₃ + 2 * (s_c * d + P₃)) =
            Nat.gcd ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q)) (d * p_c + 1) ∧
          Nat.gcd ((2 * K + 1) * Q₂ + 2 * (w_c * d)) ((2 * K + 1) * Q₃ + 2 * (s_c * d)) *
          Nat.gcd ((2 * K + 1) * Q₂ + 2 * (w_c * d + P₂)) ((2 * K + 1) * Q₃ + 2 * (s_c * d + P₃)) *
          Nat.gcd ((2 * K + 1) * Q₂ + (2 * w_c * d + P₂)) ((2 * K + 1) * Q₃ + (2 * s_c * d + P₃)) =
            Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
              ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))) ∧
         (Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d)) ((2 * K + 1) * Q₃ + 2 * (z_c * d)) =
            Nat.gcd (d * k_c) (2 * (q + K) + 1) ∧
          (1 ≤ k_c →
            Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d + P₂)) ((2 * K + 1) * Q₃ + 2 * (z_c * d + P₃)) =
              Nat.gcd (d * k_c - 1) (2 * (q + K) + 1) ∧
            Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d + P₂)) ((2 * K + 1) * Q₃ + 2 * (z_c * d + P₃)) *
            Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d)) ((2 * K + 1) * Q₃ + 2 * (z_c * d)) *
            Nat.gcd ((2 * K + 1) * Q₂ + (2 * v_c * d + P₂)) ((2 * K + 1) * Q₃ + (2 * z_c * d + P₃)) =
              Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (2 * (q + K) + 1))))) ∧
       -- 2. Nine-fold full consecutive-window (K, K + 1, 2 * K, 2 * K + 1, 2 * K + 2) exact GCD identities
       (((Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃) *
          Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃) *
          Nat.gcd ((2 * w_a * b + Q₂) + (2 * K) * P₂) ((2 * s_a * b + Q₃) + (2 * K) * P₃)) *
         (Nat.gcd ((w_a * b + Q₂) + (K + 1) * P₂) ((s_a * b + Q₃) + (K + 1) * P₃) *
          Nat.gcd (w_a * b + (K + 1) * P₂) (s_a * b + (K + 1) * P₃) *
          Nat.gcd ((2 * w_a * b + Q₂) + (2 * K + 2) * P₂) ((2 * s_a * b + Q₃) + (2 * K + 2) * P₃)) *
         (Nat.gcd (2 * (w_a * b + Q₂) + (2 * K + 1) * P₂) (2 * (s_a * b + Q₃) + (2 * K + 1) * P₃) *
          Nat.gcd (2 * (w_a * b) + (2 * K + 1) * P₂) (2 * (s_a * b) + (2 * K + 1) * P₃) *
          Nat.gcd ((2 * w_a * b + Q₂) + (2 * K + 1) * P₂) ((2 * s_a * b + Q₃) + (2 * K + 1) * P₃)) =
            Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1))
              ((p + K) * (p + (K + 1)) * (2 * (p + K) + 1)) ∧
         (Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃) *
          Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃) *
          Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * K) * P₂) ((2 * sbar_a * b + Q₃) + (2 * K) * P₃)) *
         (Nat.gcd (wbar_a * b + (K + 1) * P₂) (sbar_a * b + (K + 1) * P₃) *
          Nat.gcd ((wbar_a * b + Q₂) + (K + 1) * P₂) ((sbar_a * b + Q₃) + (K + 1) * P₃) *
          Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * K + 2) * P₂) ((2 * sbar_a * b + Q₃) + (2 * K + 2) * P₃)) *
         (Nat.gcd (2 * (wbar_a * b) + (2 * K + 1) * P₂) (2 * (sbar_a * b) + (2 * K + 1) * P₃) *
          Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * K + 1) * P₂) (2 * (sbar_a * b + Q₃) + (2 * K + 1) * P₃) *
          Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * K + 1) * P₂) ((2 * sbar_a * b + Q₃) + (2 * K + 1) * P₃)) =
            Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
              (((p - K) + (K - p)) * ((p - (K + 1)) + ((K + 1) - p)) *
                ((2 * p - (2 * K + 1)) + ((2 * K + 1) - 2 * p)))) ∧
        ((Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d) *
          Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)) *
          Nat.gcd ((2 * K) * Q₂ + (2 * w_c * d + P₂)) ((2 * K) * Q₃ + (2 * s_c * d + P₃))) *
         (Nat.gcd ((K + 1) * Q₂ + w_c * d) ((K + 1) * Q₃ + s_c * d) *
          Nat.gcd ((K + 1) * Q₂ + (w_c * d + P₂)) ((K + 1) * Q₃ + (s_c * d + P₃)) *
          Nat.gcd ((2 * K + 2) * Q₂ + (2 * w_c * d + P₂)) ((2 * K + 2) * Q₃ + (2 * s_c * d + P₃))) *
         (Nat.gcd ((2 * K + 1) * Q₂ + 2 * (w_c * d)) ((2 * K + 1) * Q₃ + 2 * (s_c * d)) *
          Nat.gcd ((2 * K + 1) * Q₂ + 2 * (w_c * d + P₂)) ((2 * K + 1) * Q₃ + 2 * (s_c * d + P₃)) *
          Nat.gcd ((2 * K + 1) * Q₂ + (2 * w_c * d + P₂)) ((2 * K + 1) * Q₃ + (2 * s_c * d + P₃))) =
            Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
              (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q)) *
                ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))) ∧
         (1 ≤ k_c →
           (Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃)) *
            Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d) *
            Nat.gcd ((2 * K) * Q₂ + (2 * v_c * d + P₂)) ((2 * K) * Q₃ + (2 * z_c * d + P₃))) *
           (Nat.gcd ((K + 1) * Q₂ + (v_c * d + P₂)) ((K + 1) * Q₃ + (z_c * d + P₃)) *
            Nat.gcd ((K + 1) * Q₂ + v_c * d) ((K + 1) * Q₃ + z_c * d) *
            Nat.gcd ((2 * K + 2) * Q₂ + (2 * v_c * d + P₂)) ((2 * K + 2) * Q₃ + (2 * z_c * d + P₃))) *
           (Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d + P₂)) ((2 * K + 1) * Q₃ + 2 * (z_c * d + P₃)) *
            Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d)) ((2 * K + 1) * Q₃ + 2 * (z_c * d)) *
            Nat.gcd ((2 * K + 1) * Q₂ + (2 * v_c * d + P₂)) ((2 * K + 1) * Q₃ + (2 * z_c * d + P₃))) =
              Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1))
                ((q + K) * (q + (K + 1)) * (2 * (q + K) + 1)))))) := by
  intro q q_a w_a s_a wbar_a sbar_a k_c p_c v_c z_c w_c s_c hq_fac K
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have h_bqa_pos : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
  have h_305 := three_layer_convergent_shifted_cofactor_gcds_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_305_U2 := fun M => (h_305.2.1 M).1.1.2.2
  have h_305_2U0 := fun M => (h_305.2.1 M).1.2.1
  have h_305_2U1 := fun M => (h_305.2.1 M).1.2.2
  have h_305_2Wbar0 := fun M => (h_305.2.2 M).1.2
  clear h_305
  have h_306 := three_layer_subtractive_convergent_shifted_cofactor_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_306_Wbar := h_306.2.2.2
  clear h_306
  have h_315_2 := (three_layer_super_critical_lattice_collapse_and_unconditional_abs_diff_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac).2.1
  have h_317_1 := (three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac).1
  have h_formI := h_317_1.2.1
  clear h_317_1
  have h_321 := three_layer_unconditional_abs_diff_consecutive_and_sixfold_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac K
  have h_abs_consec := h_321.1.1
  have h_six_U := h_321.2.1.1
  have h_six_Ubar := h_321.2.1.2
  have h_six_W := h_321.2.2.1
  have h_six_Wbar := h_321.2.2.2
  clear h_321
  have h_formI_right : ∀ G x : ℕ,
      Nat.gcd G (x * (x + 1) * (2 * x + 1)) =
        Nat.gcd G x * Nat.gcd G (x + 1) * Nat.gcd G (2 * x + 1) := by
    intro G x
    rw [Nat.gcd_comm G _, (h_formI x G).1,
        Nat.gcd_comm x G, Nat.gcd_comm (x + 1) G, Nat.gcd_comm (2 * x + 1) G]
  have h_odd_cancel_left : ∀ m X : ℕ, Nat.gcd (2 * X) (2 * m + 1) = Nat.gcd X (2 * m + 1) := by
    intro m X
    have h_odd : Nat.Coprime 2 (2 * m + 1) := by
      rw [Nat.coprime_two_left, Nat.odd_iff]; omega
    exact h_odd.gcd_mul_left_cancel X
  have h_odd_abs_cancel_right : ∀ N M X : ℕ,
      Nat.gcd ((2 * N - (2 * M + 1)) + ((2 * M + 1) - 2 * N)) (2 * X) =
        Nat.gcd ((2 * N - (2 * M + 1)) + ((2 * M + 1) - 2 * N)) X := by
    intro N M X
    have h_odd : Nat.Coprime 2 ((2 * N - (2 * M + 1)) + ((2 * M + 1) - 2 * N)) := by
      rw [Nat.coprime_two_left, Nat.odd_iff]; omega
    rw [Nat.gcd_comm _ (2 * X), h_odd.gcd_mul_left_cancel X, Nat.gcd_comm]
  -- Odd-shift (2 * K + 1) doubled Layer-0 and Layer-1 parity collapses
  have h_2U0_odd :
      Nat.gcd (2 * (w_a * b) + (2 * K + 1) * P₂) (2 * (s_a * b) + (2 * K + 1) * P₃) =
        Nat.gcd (b * q_a) (2 * (p + K) + 1) := by
    rw [h_305_2U0 (2 * K + 1),
        show 2 * b * q_a = 2 * (b * q_a) by ring,
        show 2 * p + (2 * K + 1) = 2 * (p + K) + 1 by ring,
        h_odd_cancel_left (p + K) (b * q_a)]
  have h_2U1_odd :
      Nat.gcd (2 * (w_a * b + Q₂) + (2 * K + 1) * P₂) (2 * (s_a * b + Q₃) + (2 * K + 1) * P₃) =
        Nat.gcd (b * q_a - 1) (2 * (p + K) + 1) := by
    rw [h_305_2U1 (2 * K + 1),
        show 2 * p + (2 * K + 1) = 2 * (p + K) + 1 by ring,
        h_odd_cancel_left (p + K) (b * q_a - 1)]
  have h_U_odd_vert :
      Nat.gcd (2 * (w_a * b + Q₂) + (2 * K + 1) * P₂) (2 * (s_a * b + Q₃) + (2 * K + 1) * P₃) *
      Nat.gcd (2 * (w_a * b) + (2 * K + 1) * P₂) (2 * (s_a * b) + (2 * K + 1) * P₃) *
      Nat.gcd ((2 * w_a * b + Q₂) + (2 * K + 1) * P₂) ((2 * s_a * b + Q₃) + (2 * K + 1) * P₃) =
        Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (2 * (p + K) + 1) := by
    rw [h_2U1_odd, h_2U0_odd, h_305_U2 (2 * K + 1),
        show 2 * p + (2 * K + 1) = 2 * (p + K) + 1 by ring]
    have h1 : (b * q_a - 1) + 1 = b * q_a := Nat.sub_add_cancel h_bqa_pos
    have h2 : 2 * (b * q_a - 1) + 1 = 2 * b * q_a - 1 := by
      have heq : (2 * (b * q_a - 1) + 1) + 1 = 2 * b * q_a := by
        calc (2 * (b * q_a - 1) + 1) + 1 = 2 * ((b * q_a - 1) + 1) := by ring
          _ = 2 * (b * q_a) := by rw [h1]
          _ = 2 * b * q_a := by ring
      exact (Nat.add_sub_cancel (2 * (b * q_a - 1) + 1) 1).symm.trans (by rw [heq])
    have hf := (h_formI (b * q_a - 1) (2 * (p + K) + 1)).1
    rw [h1, h2] at hf
    exact hf.symm
  have h_2Ubar0_odd :
      Nat.gcd (2 * (wbar_a * b) + (2 * K + 1) * P₂) (2 * (sbar_a * b) + (2 * K + 1) * P₃) =
        Nat.gcd ((2 * p - (2 * K + 1)) + ((2 * K + 1) - 2 * p)) (b * (q_a + 1)) := by
    rw [(h_315_2 (2 * K + 1)).1.2.1,
        show 2 * b * (q_a + 1) = 2 * (b * (q_a + 1)) by ring,
        h_odd_abs_cancel_right p K (b * (q_a + 1))]
  have h_2Ubar1_odd :
      Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * K + 1) * P₂) (2 * (sbar_a * b + Q₃) + (2 * K + 1) * P₃) =
        Nat.gcd ((2 * p - (2 * K + 1)) + ((2 * K + 1) - 2 * p)) (b * (q_a + 1) + 1) := by
    rw [(h_315_2 (2 * K + 1)).1.2.2,
        h_odd_abs_cancel_right p K (b * (q_a + 1) + 1)]
  have h_Ubar_odd_vert :
      Nat.gcd (2 * (wbar_a * b) + (2 * K + 1) * P₂) (2 * (sbar_a * b) + (2 * K + 1) * P₃) *
      Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * K + 1) * P₂) (2 * (sbar_a * b + Q₃) + (2 * K + 1) * P₃) *
      Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * K + 1) * P₂) ((2 * sbar_a * b + Q₃) + (2 * K + 1) * P₃) =
        Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
          ((2 * p - (2 * K + 1)) + ((2 * K + 1) - 2 * p)) := by
    rw [h_2Ubar0_odd, h_2Ubar1_odd, (h_315_2 (2 * K + 1)).1.1.2.2,
        Nat.gcd_comm _ (b * (q_a + 1)),
        Nat.gcd_comm _ (b * (q_a + 1) + 1),
        Nat.gcd_comm _ (2 * b * (q_a + 1) + 1)]
    have hf := (h_formI (b * (q_a + 1)) ((2 * p - (2 * K + 1)) + ((2 * K + 1) - 2 * p))).1
    rw [show 2 * (b * (q_a + 1)) + 1 = 2 * b * (q_a + 1) + 1 by ring] at hf
    exact hf.symm
  have h_2W0_odd :
      Nat.gcd ((2 * K + 1) * Q₂ + 2 * (w_c * d)) ((2 * K + 1) * Q₃ + 2 * (s_c * d)) =
        Nat.gcd ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q)) (d * p_c) := by
    rw [(h_315_2 (2 * K + 1)).2.2.1,
        show 2 * d * p_c = 2 * (d * p_c) by ring,
        h_odd_abs_cancel_right q K (d * p_c)]
  have h_2W1_odd :
      Nat.gcd ((2 * K + 1) * Q₂ + 2 * (w_c * d + P₂)) ((2 * K + 1) * Q₃ + 2 * (s_c * d + P₃)) =
        Nat.gcd ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q)) (d * p_c + 1) := by
    rw [(h_315_2 (2 * K + 1)).2.2.2,
        h_odd_abs_cancel_right q K (d * p_c + 1)]
  have h_W_odd_vert :
      Nat.gcd ((2 * K + 1) * Q₂ + 2 * (w_c * d)) ((2 * K + 1) * Q₃ + 2 * (s_c * d)) *
      Nat.gcd ((2 * K + 1) * Q₂ + 2 * (w_c * d + P₂)) ((2 * K + 1) * Q₃ + 2 * (s_c * d + P₃)) *
      Nat.gcd ((2 * K + 1) * Q₂ + (2 * w_c * d + P₂)) ((2 * K + 1) * Q₃ + (2 * s_c * d + P₃)) =
        Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
          ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q)) := by
    rw [h_2W0_odd, h_2W1_odd, (h_315_2 (2 * K + 1)).2.1.2.2,
        Nat.gcd_comm _ (d * p_c),
        Nat.gcd_comm _ (d * p_c + 1),
        Nat.gcd_comm _ (2 * d * p_c + 1)]
    have hf := (h_formI (d * p_c) ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))).1
    rw [show 2 * (d * p_c) + 1 = 2 * d * p_c + 1 by ring] at hf
    exact hf.symm
  have h_2Wbar0_odd :
      Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d)) ((2 * K + 1) * Q₃ + 2 * (z_c * d)) =
        Nat.gcd (d * k_c) (2 * (q + K) + 1) := by
    rw [h_305_2Wbar0 (2 * K + 1),
        show 2 * d * k_c = 2 * (d * k_c) by ring,
        show 2 * q + (2 * K + 1) = 2 * (q + K) + 1 by ring,
        h_odd_cancel_left (q + K) (d * k_c)]
  have h_2Wbar1_odd : 1 ≤ k_c →
      Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d + P₂)) ((2 * K + 1) * Q₃ + 2 * (z_c * d + P₃)) =
        Nat.gcd (d * k_c - 1) (2 * (q + K) + 1) ∧
      Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d + P₂)) ((2 * K + 1) * Q₃ + 2 * (z_c * d + P₃)) *
      Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d)) ((2 * K + 1) * Q₃ + 2 * (z_c * d)) *
      Nat.gcd ((2 * K + 1) * Q₂ + (2 * v_c * d + P₂)) ((2 * K + 1) * Q₃ + (2 * z_c * d + P₃)) =
        Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (2 * (q + K) + 1) := by
    intro hkc
    have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc
    have h_odd1 :
        Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d + P₂)) ((2 * K + 1) * Q₃ + 2 * (z_c * d + P₃)) =
          Nat.gcd (d * k_c - 1) (2 * (q + K) + 1) := by
      rw [(h_306_Wbar hkc (2 * K + 1)).2.2,
          show 2 * q + (2 * K + 1) = 2 * (q + K) + 1 by ring,
          h_odd_cancel_left (q + K) (d * k_c - 1)]
    refine ⟨h_odd1, ?_⟩
    rw [h_odd1, h_2Wbar0_odd, (h_306_Wbar hkc (2 * K + 1)).2.1,
        show 2 * q + (2 * K + 1) = 2 * (q + K) + 1 by ring]
    have h1 : (d * k_c - 1) + 1 = d * k_c := Nat.sub_add_cancel h_dkc_pos
    have h2 : 2 * (d * k_c - 1) + 1 = 2 * d * k_c - 1 := by
      have heq : (2 * (d * k_c - 1) + 1) + 1 = 2 * d * k_c := by
        calc (2 * (d * k_c - 1) + 1) + 1 = 2 * ((d * k_c - 1) + 1) := by ring
          _ = 2 * (d * k_c) := by rw [h1]
          _ = 2 * d * k_c := by ring
      exact (Nat.add_sub_cancel (2 * (d * k_c - 1) + 1) 1).symm.trans (by rw [heq])
    have hf := (h_formI (d * k_c - 1) (2 * (q + K) + 1)).1
    rw [h1, h2] at hf
    exact hf.symm
  refine ⟨⟨⟨⟨h_2U0_odd, h_2U1_odd, h_U_odd_vert⟩, ⟨h_2Ubar0_odd, h_2Ubar1_odd, h_Ubar_odd_vert⟩⟩,
           ⟨⟨h_2W0_odd, h_2W1_odd, h_W_odd_vert⟩, ⟨h_2Wbar0_odd, h_2Wbar1_odd⟩⟩⟩,
          ⟨⟨?_, ?_⟩, ⟨?_, fun hkc => ?_⟩⟩⟩
  · -- 2.1.1. U nine-fold consecutive-window exact GCD
    rw [h_six_U, h_U_odd_vert]
    have hcop : Nat.Coprime (p + K) (p + (K + 1)) := by
      rw [show p + (K + 1) = (p + K) + 1 by ring]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (p + K))
    have h_317_gcd_mul : ∀ x n m : ℕ, Nat.Coprime n m →
        Nat.gcd x (n * m) = Nat.gcd x n * Nat.gcd x m := by
      intro x n m hc
      apply Nat.dvd_antisymm
      · refine dvd_trans (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right x (n * m))) ?_
        exact Nat.mul_dvd_mul
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
      · refine Nat.dvd_gcd ?_ (Nat.mul_dvd_mul (Nat.gcd_dvd_right x n) (Nat.gcd_dvd_right x m))
        exact (hc.gcd_both x x).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left x n) (Nat.gcd_dvd_left x m)
    rw [h_317_gcd_mul _ (p + K) (p + (K + 1)) hcop,
        show p + (K + 1) = (p + K) + 1 by ring,
        ← h_formI_right ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (p + K)]
  · -- 2.1.2. Ū nine-fold consecutive-window exact GCD
    rw [h_six_Ubar, h_Ubar_odd_vert,
        Nat.gcd_comm ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) _,
        Nat.gcd_comm ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) _,
        Nat.gcd_comm ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) _,
        ← (h_abs_consec p K ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))).2.1,
        (h_abs_consec p K ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))).2.2]
  · -- 2.2.1. W nine-fold consecutive-window exact GCD
    rw [h_six_W, h_W_odd_vert,
        Nat.gcd_comm ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) _,
        Nat.gcd_comm ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) _,
        Nat.gcd_comm ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) _,
        ← (h_abs_consec q K ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))).2.1,
        (h_abs_consec q K ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))).2.2]
  · -- 2.2.2. W̄ nine-fold consecutive-window exact GCD under 1 ≤ k_c
    rw [h_six_Wbar hkc, (h_2Wbar1_odd hkc).2]
    have hcop : Nat.Coprime (q + K) (q + (K + 1)) := by
      rw [show q + (K + 1) = (q + K) + 1 by ring]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q + K))
    have h_317_gcd_mul : ∀ x n m : ℕ, Nat.Coprime n m →
        Nat.gcd x (n * m) = Nat.gcd x n * Nat.gcd x m := by
      intro x n m hc
      apply Nat.dvd_antisymm
      · refine dvd_trans (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right x (n * m))) ?_
        exact Nat.mul_dvd_mul
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
      · refine Nat.dvd_gcd ?_ (Nat.mul_dvd_mul (Nat.gcd_dvd_right x n) (Nat.gcd_dvd_right x m))
        exact (hc.gcd_both x x).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left x n) (Nat.gcd_dvd_left x m)
    rw [h_317_gcd_mul _ (q + K) (q + (K + 1)) hcop,
        show q + (K + 1) = (q + K) + 1 by ring,
        ← h_formI_right ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (q + K)]

/-- **Three-Layer Completed Horizontal Triples and Zero-Window Global-Remainder Exact GCD Theorem**:
    For every irrational `α > 1` and convergent window `P₂/Q₂, P₃/Q₃` with `p < Q₃`, `¬ Q₂ ∣ p`,
    `p = a * b`, `q = c * d`:
    1. **Completed Layer-0 and Layer-1 Horizontal `(K, K + 1, 2 * K + 1)` Form I Triple-Product Exact GCDs**
       (for all `K : ℕ`):
       - `gcd(U_{0, K}) * gcd(U_{0, K + 1}) * gcd(2 • U_{0, 2 * K + 1}) = gcd(b * q_a, (p + K) * (p + (K + 1)) * (2 * (p + K) + 1))`
         and `gcd(U_{1, K}) * gcd(U_{1, K + 1}) * gcd(2 • U_{1, 2 * K + 1}) = gcd(b * q_a - 1, (p + K) * (p + (K + 1)) * (2 * (p + K) + 1))`;
       - `gcd(Ū_{0, K}) * gcd(Ū_{0, K + 1}) * gcd(2 • Ū_{0, 2 * K + 1}) = gcd(Δ_p(K) * Δ_p(K + 1) * Δ_{2p}(2 * K + 1), b * (q_a + 1))`
         and `gcd(Ū_{1, K}) * gcd(Ū_{1, K + 1}) * gcd(2 • Ū_{1, 2 * K + 1}) = gcd(Δ_p(K) * Δ_p(K + 1) * Δ_{2p}(2 * K + 1), b * (q_a + 1) + 1)`;
       - `gcd(W_{0, K}) * gcd(W_{0, K + 1}) * gcd(2 • W_{0, 2 * K + 1}) = gcd(Δ_q(K) * Δ_q(K + 1) * Δ_{2q}(2 * K + 1), d * p_c)`
         and `gcd(W_{1, K}) * gcd(W_{1, K + 1}) * gcd(2 • W_{1, 2 * K + 1}) = gcd(Δ_q(K) * Δ_q(K + 1) * Δ_{2q}(2 * K + 1), d * p_c + 1)`;
       - `gcd(W̄_{0, K}) * gcd(W̄_{0, K + 1}) * gcd(2 • W̄_{0, 2 * K + 1}) = gcd(d * k_c, (q + K) * (q + (K + 1)) * (2 * (q + K) + 1))`
         and when `1 ≤ k_c`, `gcd(W̄_{1, K}) * gcd(W̄_{1, K + 1}) * gcd(2 • W̄_{1, 2 * K + 1}) = gcd(d * k_c - 1, (q + K) * (q + (K + 1)) * (2 * (q + K) + 1))`.
    2. **Global-Remainder Quartet Divisibility into Primal Form II and Floor Form I Triples & Exact 9-Fold Cross-Grid Factorization**:
       Writing `G_tot = gcd(p, q) * gcd(p, q + 1) * gcd(p - 1, q) * gcd(2 * p - 1, 2 * q + 1)`:
       - `gcd(p, q) * gcd(p, q + 1) ∣ p` and `gcd(p, q) * gcd(p - 1, q) ∣ q`;
       - `G_tot ∣ p * (p - 1) * (2 * p - 1)`, `G_tot ∣ q * (q + 1) * (2 * q + 1)`, and
         `G_tot ∣ gcd(p * (p - 1) * (2 * p - 1), q * (q + 1) * (2 * q + 1))`;
       - `gcd(p * (p - 1) * (2 * p - 1), q * (q + 1) * (2 * q + 1)) = (gcd(p, q) * gcd(p, q + 1) * gcd(p, 2 * q + 1)) * (gcd(p - 1, q) * gcd(p - 1, q + 1) * gcd(p - 1, 2 * q + 1)) * (gcd(2 * p - 1, q) * gcd(2 * p - 1, q + 1) * gcd(2 * p - 1, 2 * q + 1))`.
    3. **`K = 0` Fundamental Nine-Fold Window Specialization & Lossless Global-Remainder Absorption**:
       - `W_9(U, 0) = gcd((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1), p * (p + 1) * (2 * p + 1))` and
         `gcd(W_9(U, 0), gcd(p, q) * gcd(p, q + 1)) = gcd((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1), gcd(p, q) * gcd(p, q + 1))`;
       - `W_9(Ū, 0) = gcd((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1), p * (p - 1) * (2 * p - 1))` and
         `gcd(W_9(Ū, 0), G_tot) = gcd((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1), G_tot)`;
       - `W_9(W, 0) = gcd((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1), q * (q - 1) * (2 * q - 1))` and
         `gcd(W_9(W, 0), gcd(p, q) * gcd(p - 1, q)) = gcd((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1), gcd(p, q) * gcd(p - 1, q))`;
       - When `1 ≤ k_c`, `W_9(W̄, 0) = gcd((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1), q * (q + 1) * (2 * q + 1))` and
         `gcd(W_9(W̄, 0), G_tot) = gcd((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1), G_tot)`. -/
theorem three_layer_completed_horizontal_triples_and_zero_window_global_remainder_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let q_a := ⌊α * (a : ℝ)⌋₊
    let w_a := (P₂ * a) % Q₂
    let s_a := (P₃ * a) % Q₃
    let wbar_a := Q₂ - w_a
    let sbar_a := Q₃ - s_a
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let v_c := (Q₂ * c) % P₂
    let z_c := (Q₃ * c) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    let G_tot := Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd (p - 1) q * Nat.gcd (2 * p - 1) (2 * q + 1)
    q = c * d →
    -- 1. Completed Layer-0 and Layer-1 horizontal (K, K + 1, 2 * K + 1) Form I triple-product exact GCDs
    ((∀ K : ℕ,
        ((Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃) *
          Nat.gcd (w_a * b + (K + 1) * P₂) (s_a * b + (K + 1) * P₃) *
          Nat.gcd (2 * (w_a * b) + (2 * K + 1) * P₂) (2 * (s_a * b) + (2 * K + 1) * P₃) =
            Nat.gcd (b * q_a) ((p + K) * (p + (K + 1)) * (2 * (p + K) + 1)) ∧
          Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃) *
          Nat.gcd ((w_a * b + Q₂) + (K + 1) * P₂) ((s_a * b + Q₃) + (K + 1) * P₃) *
          Nat.gcd (2 * (w_a * b + Q₂) + (2 * K + 1) * P₂) (2 * (s_a * b + Q₃) + (2 * K + 1) * P₃) =
            Nat.gcd (b * q_a - 1) ((p + K) * (p + (K + 1)) * (2 * (p + K) + 1))) ∧
         (Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃) *
          Nat.gcd (wbar_a * b + (K + 1) * P₂) (sbar_a * b + (K + 1) * P₃) *
          Nat.gcd (2 * (wbar_a * b) + (2 * K + 1) * P₂) (2 * (sbar_a * b) + (2 * K + 1) * P₃) =
            Nat.gcd (((p - K) + (K - p)) * ((p - (K + 1)) + ((K + 1) - p)) *
              ((2 * p - (2 * K + 1)) + ((2 * K + 1) - 2 * p))) (b * (q_a + 1)) ∧
          Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃) *
          Nat.gcd ((wbar_a * b + Q₂) + (K + 1) * P₂) ((sbar_a * b + Q₃) + (K + 1) * P₃) *
          Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * K + 1) * P₂) (2 * (sbar_a * b + Q₃) + (2 * K + 1) * P₃) =
            Nat.gcd (((p - K) + (K - p)) * ((p - (K + 1)) + ((K + 1) - p)) *
              ((2 * p - (2 * K + 1)) + ((2 * K + 1) - 2 * p))) (b * (q_a + 1) + 1))) ∧
        ((Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d) *
          Nat.gcd ((K + 1) * Q₂ + w_c * d) ((K + 1) * Q₃ + s_c * d) *
          Nat.gcd ((2 * K + 1) * Q₂ + 2 * (w_c * d)) ((2 * K + 1) * Q₃ + 2 * (s_c * d)) =
            Nat.gcd (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q)) *
              ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))) (d * p_c) ∧
          Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)) *
          Nat.gcd ((K + 1) * Q₂ + (w_c * d + P₂)) ((K + 1) * Q₃ + (s_c * d + P₃)) *
          Nat.gcd ((2 * K + 1) * Q₂ + 2 * (w_c * d + P₂)) ((2 * K + 1) * Q₃ + 2 * (s_c * d + P₃)) =
            Nat.gcd (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q)) *
              ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))) (d * p_c + 1)) ∧
         (Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d) *
          Nat.gcd ((K + 1) * Q₂ + v_c * d) ((K + 1) * Q₃ + z_c * d) *
          Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d)) ((2 * K + 1) * Q₃ + 2 * (z_c * d)) =
            Nat.gcd (d * k_c) ((q + K) * (q + (K + 1)) * (2 * (q + K) + 1)) ∧
          (1 ≤ k_c →
            Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃)) *
            Nat.gcd ((K + 1) * Q₂ + (v_c * d + P₂)) ((K + 1) * Q₃ + (z_c * d + P₃)) *
            Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d + P₂)) ((2 * K + 1) * Q₃ + 2 * (z_c * d + P₃)) =
              Nat.gcd (d * k_c - 1) ((q + K) * (q + (K + 1)) * (2 * (q + K) + 1)))))) ∧
     -- 2. Global-remainder quartet divisibility & exact 9-fold 3x3 cross-grid factorization
     ((Nat.gcd p q * Nat.gcd p (q + 1) ∣ p ∧
       Nat.gcd p q * Nat.gcd (p - 1) q ∣ q) ∧
      (G_tot ∣ p * (p - 1) * (2 * p - 1) ∧
       G_tot ∣ q * (q + 1) * (2 * q + 1) ∧
       G_tot ∣ Nat.gcd (p * (p - 1) * (2 * p - 1)) (q * (q + 1) * (2 * q + 1))) ∧
      Nat.gcd (p * (p - 1) * (2 * p - 1)) (q * (q + 1) * (2 * q + 1)) =
        (Nat.gcd p q * Nat.gcd p (q + 1) * Nat.gcd p (2 * q + 1)) *
        (Nat.gcd (p - 1) q * Nat.gcd (p - 1) (q + 1) * Nat.gcd (p - 1) (2 * q + 1)) *
        (Nat.gcd (2 * p - 1) q * Nat.gcd (2 * p - 1) (q + 1) * Nat.gcd (2 * p - 1) (2 * q + 1)))) ∧
    -- 3. K = 0 fundamental nine-fold window specialization & lossless global-remainder absorption
    ((((Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) *
        Nat.gcd (w_a * b) (s_a * b) *
        Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) *
       (Nat.gcd ((w_a * b + Q₂) + P₂) ((s_a * b + Q₃) + P₃) *
        Nat.gcd (w_a * b + P₂) (s_a * b + P₃) *
        Nat.gcd ((2 * w_a * b + Q₂) + 2 * P₂) ((2 * s_a * b + Q₃) + 2 * P₃)) *
       (Nat.gcd (2 * (w_a * b + Q₂) + P₂) (2 * (s_a * b + Q₃) + P₃) *
        Nat.gcd (2 * (w_a * b) + P₂) (2 * (s_a * b) + P₃) *
        Nat.gcd ((2 * w_a * b + Q₂) + P₂) ((2 * s_a * b + Q₃) + P₃)) =
          Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (p * (p + 1) * (2 * p + 1)) ∧
       Nat.gcd
         ((Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) *
           Nat.gcd (w_a * b) (s_a * b) *
           Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) *
          (Nat.gcd ((w_a * b + Q₂) + P₂) ((s_a * b + Q₃) + P₃) *
           Nat.gcd (w_a * b + P₂) (s_a * b + P₃) *
           Nat.gcd ((2 * w_a * b + Q₂) + 2 * P₂) ((2 * s_a * b + Q₃) + 2 * P₃)) *
          (Nat.gcd (2 * (w_a * b + Q₂) + P₂) (2 * (s_a * b + Q₃) + P₃) *
           Nat.gcd (2 * (w_a * b) + P₂) (2 * (s_a * b) + P₃) *
           Nat.gcd ((2 * w_a * b + Q₂) + P₂) ((2 * s_a * b + Q₃) + P₃)))
         (Nat.gcd p q * Nat.gcd p (q + 1)) =
          Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (Nat.gcd p q * Nat.gcd p (q + 1))) ∧
      ((Nat.gcd (wbar_a * b) (sbar_a * b) *
        Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) *
        Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) *
       (Nat.gcd (wbar_a * b + P₂) (sbar_a * b + P₃) *
        Nat.gcd ((wbar_a * b + Q₂) + P₂) ((sbar_a * b + Q₃) + P₃) *
        Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * P₂) ((2 * sbar_a * b + Q₃) + 2 * P₃)) *
       (Nat.gcd (2 * (wbar_a * b) + P₂) (2 * (sbar_a * b) + P₃) *
        Nat.gcd (2 * (wbar_a * b + Q₂) + P₂) (2 * (sbar_a * b + Q₃) + P₃) *
        Nat.gcd ((2 * wbar_a * b + Q₂) + P₂) ((2 * sbar_a * b + Q₃) + P₃)) =
          Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
            (p * (p - 1) * (2 * p - 1)) ∧
       Nat.gcd
         ((Nat.gcd (wbar_a * b) (sbar_a * b) *
           Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) *
           Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) *
          (Nat.gcd (wbar_a * b + P₂) (sbar_a * b + P₃) *
           Nat.gcd ((wbar_a * b + Q₂) + P₂) ((sbar_a * b + Q₃) + P₃) *
           Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * P₂) ((2 * sbar_a * b + Q₃) + 2 * P₃)) *
          (Nat.gcd (2 * (wbar_a * b) + P₂) (2 * (sbar_a * b) + P₃) *
           Nat.gcd (2 * (wbar_a * b + Q₂) + P₂) (2 * (sbar_a * b + Q₃) + P₃) *
           Nat.gcd ((2 * wbar_a * b + Q₂) + P₂) ((2 * sbar_a * b + Q₃) + P₃)))
         G_tot =
          Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) G_tot)) ∧
     (((Nat.gcd (w_c * d) (s_c * d) *
        Nat.gcd (w_c * d + P₂) (s_c * d + P₃) *
        Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) *
       (Nat.gcd (Q₂ + w_c * d) (Q₃ + s_c * d) *
        Nat.gcd (Q₂ + (w_c * d + P₂)) (Q₃ + (s_c * d + P₃)) *
        Nat.gcd (2 * Q₂ + (2 * w_c * d + P₂)) (2 * Q₃ + (2 * s_c * d + P₃))) *
       (Nat.gcd (Q₂ + 2 * (w_c * d)) (Q₃ + 2 * (s_c * d)) *
        Nat.gcd (Q₂ + 2 * (w_c * d + P₂)) (Q₃ + 2 * (s_c * d + P₃)) *
        Nat.gcd (Q₂ + (2 * w_c * d + P₂)) (Q₃ + (2 * s_c * d + P₃))) =
          Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) (q * (q - 1) * (2 * q - 1)) ∧
       Nat.gcd
         ((Nat.gcd (w_c * d) (s_c * d) *
           Nat.gcd (w_c * d + P₂) (s_c * d + P₃) *
           Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) *
          (Nat.gcd (Q₂ + w_c * d) (Q₃ + s_c * d) *
           Nat.gcd (Q₂ + (w_c * d + P₂)) (Q₃ + (s_c * d + P₃)) *
           Nat.gcd (2 * Q₂ + (2 * w_c * d + P₂)) (2 * Q₃ + (2 * s_c * d + P₃))) *
          (Nat.gcd (Q₂ + 2 * (w_c * d)) (Q₃ + 2 * (s_c * d)) *
           Nat.gcd (Q₂ + 2 * (w_c * d + P₂)) (Q₃ + 2 * (s_c * d + P₃)) *
           Nat.gcd (Q₂ + (2 * w_c * d + P₂)) (Q₃ + (2 * s_c * d + P₃))))
         (Nat.gcd p q * Nat.gcd (p - 1) q) =
          Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) (Nat.gcd p q * Nat.gcd (p - 1) q)) ∧
      (1 ≤ k_c →
        (Nat.gcd (v_c * d + P₂) (z_c * d + P₃) *
         Nat.gcd (v_c * d) (z_c * d) *
         Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) *
        (Nat.gcd (Q₂ + (v_c * d + P₂)) (Q₃ + (z_c * d + P₃)) *
         Nat.gcd (Q₂ + v_c * d) (Q₃ + z_c * d) *
         Nat.gcd (2 * Q₂ + (2 * v_c * d + P₂)) (2 * Q₃ + (2 * z_c * d + P₃))) *
        (Nat.gcd (Q₂ + 2 * (v_c * d + P₂)) (Q₃ + 2 * (z_c * d + P₃)) *
         Nat.gcd (Q₂ + 2 * (v_c * d)) (Q₃ + 2 * (z_c * d)) *
         Nat.gcd (Q₂ + (2 * v_c * d + P₂)) (Q₃ + (2 * z_c * d + P₃))) =
           Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (q * (q + 1) * (2 * q + 1)) ∧
        Nat.gcd
          ((Nat.gcd (v_c * d + P₂) (z_c * d + P₃) *
            Nat.gcd (v_c * d) (z_c * d) *
            Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) *
           (Nat.gcd (Q₂ + (v_c * d + P₂)) (Q₃ + (z_c * d + P₃)) *
            Nat.gcd (Q₂ + v_c * d) (Q₃ + z_c * d) *
            Nat.gcd (2 * Q₂ + (2 * v_c * d + P₂)) (2 * Q₃ + (2 * z_c * d + P₃))) *
           (Nat.gcd (Q₂ + 2 * (v_c * d + P₂)) (Q₃ + 2 * (z_c * d + P₃)) *
            Nat.gcd (Q₂ + 2 * (v_c * d)) (Q₃ + 2 * (z_c * d)) *
            Nat.gcd (Q₂ + (2 * v_c * d + P₂)) (Q₃ + (2 * z_c * d + P₃))))
          G_tot =
            Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) G_tot))) := by
  intro q q_a w_a s_a wbar_a sbar_a k_c p_c v_c z_c w_c s_c G_tot hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_317_1 := (three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac).1
  have h_formI := h_317_1.2.1
  clear h_317_1
  have h_320 := three_layer_vertical_even_shift_and_consecutive_shift_exact_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_321 := three_layer_unconditional_abs_diff_consecutive_and_sixfold_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_322 := three_layer_odd_shift_doubled_parity_collapse_and_ninefold_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_mul_right : ∀ x n m : ℕ, Nat.Coprime n m →
      Nat.gcd x (n * m) = Nat.gcd x n * Nat.gcd x m := by
    intro x n m hc
    apply Nat.dvd_antisymm
    · refine dvd_trans (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right x (n * m))) ?_
      exact Nat.mul_dvd_mul
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
    · refine Nat.dvd_gcd ?_ (Nat.mul_dvd_mul (Nat.gcd_dvd_right x n) (Nat.gcd_dvd_right x m))
      exact (hc.gcd_both x x).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left x n) (Nat.gcd_dvd_left x m)
  have h_formI_right : ∀ G x : ℕ,
      Nat.gcd G (x * (x + 1) * (2 * x + 1)) =
        Nat.gcd G x * Nat.gcd G (x + 1) * Nat.gcd G (2 * x + 1) := by
    intro G x
    rw [Nat.gcd_comm G _, (h_formI x G).1,
        Nat.gcd_comm x G, Nat.gcd_comm (x + 1) G, Nat.gcd_comm (2 * x + 1) G]
  have h_gcd_absorb : ∀ Q M G : ℕ, G ∣ M → Nat.gcd (Nat.gcd Q M) G = Nat.gcd Q G := by
    intro Q M G hGM
    rw [Nat.gcd_assoc, Nat.gcd_eq_right hGM]
  have hc12 : Nat.Coprime p (p - 1) := by
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_pos).symm
    rw [hp1]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (p - 1))).symm
  -- Global-remainder quartet divisibilities
  have h_G00_01_dvd_p : Nat.gcd p q * Nat.gcd p (q + 1) ∣ p := by
    rw [Nat.gcd_comm p q, Nat.gcd_comm p (q + 1)]
    exact dvd_trans (dvd_mul_right _ _) (h_formI q p).2
  have h_G00_10_dvd_q : Nat.gcd p q * Nat.gcd (p - 1) q ∣ q := by
    rw [Nat.gcd_comm p q, Nat.gcd_comm (p - 1) q]
    exact (hc12.gcd_both q q).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left q p) (Nat.gcd_dvd_left q (p - 1))
  have h_Gtot_dvd_p : G_tot ∣ p * (p - 1) * (2 * p - 1) :=
    Nat.mul_dvd_mul
      (Nat.mul_dvd_mul h_G00_01_dvd_p (Nat.gcd_dvd_left (p - 1) q))
      (Nat.gcd_dvd_left (2 * p - 1) (2 * q + 1))
  have h_Gtot_dvd_q : G_tot ∣ q * (q + 1) * (2 * q + 1) := by
    have h_Gtot_comm :
        G_tot = (Nat.gcd p q * Nat.gcd (p - 1) q) * Nat.gcd p (q + 1) * Nat.gcd (2 * p - 1) (2 * q + 1) := by
      dsimp [G_tot]; ring
    rw [h_Gtot_comm]
    exact Nat.mul_dvd_mul
      (Nat.mul_dvd_mul h_G00_10_dvd_q (Nat.gcd_dvd_right p (q + 1)))
      (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1))
  refine ⟨⟨fun K => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
           ⟨⟨h_G00_01_dvd_p, h_G00_10_dvd_q⟩,
            ⟨h_Gtot_dvd_p, h_Gtot_dvd_q, Nat.dvd_gcd h_Gtot_dvd_p h_Gtot_dvd_q⟩, ?_⟩⟩,
          ⟨⟨?_, ?_⟩, ⟨?_, fun hkc => ?_⟩⟩⟩
  · -- 1.1.1. U Layer 0 & Layer 1 completed horizontal triples
    have hcop : Nat.Coprime (p + K) (p + K + 1) := by
      rw [show p + K + 1 = (p + K) + 1 by ring]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (p + K))
    refine ⟨?_, ?_⟩
    · rw [(h_320 K).2.1.1, (h_322 K).1.1.1.1,
          h_gcd_mul_right (b * q_a) (p + K) (p + K + 1) hcop,
          show p + (K + 1) = (p + K) + 1 by ring,
          show p + K + 1 = (p + K) + 1 by ring,
          ← h_formI_right (b * q_a) (p + K)]
    · rw [(h_320 K).2.1.2.1, (h_322 K).1.1.1.2.1,
          h_gcd_mul_right (b * q_a - 1) (p + K) (p + K + 1) hcop,
          show p + (K + 1) = (p + K) + 1 by ring,
          show p + K + 1 = (p + K) + 1 by ring,
          ← h_formI_right (b * q_a - 1) (p + K)]
  · -- 1.1.2. Ū Layer 0 & Layer 1 completed horizontal triples
    refine ⟨?_, ?_⟩
    · rw [(h_321 K).1.2.1.1, (h_322 K).1.1.2.1,
          ← ((h_321 K).1.1 p K (b * (q_a + 1))).2.1,
          ((h_321 K).1.1 p K (b * (q_a + 1))).2.2]
    · rw [(h_321 K).1.2.1.2.1, (h_322 K).1.1.2.2.1,
          ← ((h_321 K).1.1 p K (b * (q_a + 1) + 1)).2.1,
          ((h_321 K).1.1 p K (b * (q_a + 1) + 1)).2.2]
  · -- 1.2.1. W Layer 0 & Layer 1 completed horizontal triples
    refine ⟨?_, ?_⟩
    · rw [(h_321 K).1.2.2.1, (h_322 K).1.2.1.1,
          ← ((h_321 K).1.1 q K (d * p_c)).2.1,
          ((h_321 K).1.1 q K (d * p_c)).2.2]
    · rw [(h_321 K).1.2.2.2.1, (h_322 K).1.2.1.2.1,
          ← ((h_321 K).1.1 q K (d * p_c + 1)).2.1,
          ((h_321 K).1.1 q K (d * p_c + 1)).2.2]
  · -- 1.2.2. W̄ Layer 0 & Layer 1 completed horizontal triples
    have hcop : Nat.Coprime (q + K) (q + K + 1) := by
      rw [show q + K + 1 = (q + K) + 1 by ring]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q + K))
    refine ⟨?_, fun hkc => ?_⟩
    · rw [(h_320 K).2.2.1, (h_322 K).1.2.2.1,
          h_gcd_mul_right (d * k_c) (q + K) (q + K + 1) hcop,
          show q + (K + 1) = (q + K) + 1 by ring,
          show q + K + 1 = (q + K) + 1 by ring,
          ← h_formI_right (d * k_c) (q + K)]
    · rw [((h_320 K).2.2.2 hkc).1, ((h_322 K).1.2.2.2 hkc).1,
          h_gcd_mul_right (d * k_c - 1) (q + K) (q + K + 1) hcop,
          show q + (K + 1) = (q + K) + 1 by ring,
          show q + K + 1 = (q + K) + 1 by ring,
          ← h_formI_right (d * k_c - 1) (q + K)]
  · -- 2.3. Exact 9-fold 3x3 cross-grid factorization
    have hc13 : Nat.Coprime p (2 * p - 1) := by
      have h2p : 2 * p = (2 * p - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      have hc : Nat.Coprime (2 * p - 1) (2 * p) := by
        rw [h2p]
        exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (2 * p - 1))
      exact (hc.coprime_mul_left_right).symm
    have hc23 : Nat.Coprime (p - 1) (2 * p - 1) := by
      rw [show 2 * p - 1 = 1 + 2 * (p - 1) by omega, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right (p - 1)
    have h_gcd_mul_left : ∀ n m G : ℕ, Nat.Coprime n m →
        Nat.gcd (n * m) G = Nat.gcd n G * Nat.gcd m G := by
      intro n m G hc
      rw [Nat.gcd_comm (n * m) G, Nat.gcd_comm n G, Nat.gcd_comm m G, h_gcd_mul_right G n m hc]
    rw [h_gcd_mul_left (p * (p - 1)) (2 * p - 1) _ (hc13.mul_left hc23),
        h_gcd_mul_left p (p - 1) _ hc12,
        h_formI_right p q, h_formI_right (p - 1) q, h_formI_right (2 * p - 1) q]
  · -- 3.1.1. K = 0 nine-fold window for U
    have h_W9_U0 :
        (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) *
         Nat.gcd (w_a * b) (s_a * b) *
         Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) *
        (Nat.gcd ((w_a * b + Q₂) + P₂) ((s_a * b + Q₃) + P₃) *
         Nat.gcd (w_a * b + P₂) (s_a * b + P₃) *
         Nat.gcd ((2 * w_a * b + Q₂) + 2 * P₂) ((2 * s_a * b + Q₃) + 2 * P₃)) *
        (Nat.gcd (2 * (w_a * b + Q₂) + P₂) (2 * (s_a * b + Q₃) + P₃) *
         Nat.gcd (2 * (w_a * b) + P₂) (2 * (s_a * b) + P₃) *
         Nat.gcd ((2 * w_a * b + Q₂) + P₂) ((2 * s_a * b + Q₃) + P₃)) =
          Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (p * (p + 1) * (2 * p + 1)) := by
      have h0 := (h_322 0).2.1.1
      simpa using h0
    refine ⟨h_W9_U0, ?_⟩
    rw [h_W9_U0]
    exact h_gcd_absorb _ _ _ (dvd_trans h_G00_01_dvd_p (dvd_trans (dvd_mul_right p (p + 1)) (dvd_mul_right _ (2 * p + 1))))
  · -- 3.1.2. K = 0 nine-fold window for Ū
    have h_W9_Ubar0 :
        (Nat.gcd (wbar_a * b) (sbar_a * b) *
         Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) *
         Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) *
        (Nat.gcd (wbar_a * b + P₂) (sbar_a * b + P₃) *
         Nat.gcd ((wbar_a * b + Q₂) + P₂) ((sbar_a * b + Q₃) + P₃) *
         Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * P₂) ((2 * sbar_a * b + Q₃) + 2 * P₃)) *
        (Nat.gcd (2 * (wbar_a * b) + P₂) (2 * (sbar_a * b) + P₃) *
         Nat.gcd (2 * (wbar_a * b + Q₂) + P₂) (2 * (sbar_a * b + Q₃) + P₃) *
         Nat.gcd ((2 * wbar_a * b + Q₂) + P₂) ((2 * sbar_a * b + Q₃) + P₃)) =
          Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
            (p * (p - 1) * (2 * p - 1)) := by
      have h0 := (h_322 0).2.1.2
      have h_rhs :
          ((p - 0) + (0 - p)) * ((p - (0 + 1)) + ((0 + 1) - p)) *
            ((2 * p - (2 * 0 + 1)) + ((2 * 0 + 1) - 2 * p)) = p * (p - 1) * (2 * p - 1) := by
        rw [show (p - 0) + (0 - p) = p by omega,
            show (p - (0 + 1)) + ((0 + 1) - p) = p - 1 by omega,
            show (2 * p - (2 * 0 + 1)) + ((2 * 0 + 1) - 2 * p) = 2 * p - 1 by omega]
      rw [h_rhs] at h0
      simpa using h0
    refine ⟨h_W9_Ubar0, ?_⟩
    rw [h_W9_Ubar0]
    exact h_gcd_absorb _ _ _ h_Gtot_dvd_p
  · -- 3.2.1. K = 0 nine-fold window for W
    have h_W9_W0 :
        (Nat.gcd (w_c * d) (s_c * d) *
         Nat.gcd (w_c * d + P₂) (s_c * d + P₃) *
         Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) *
        (Nat.gcd (Q₂ + w_c * d) (Q₃ + s_c * d) *
         Nat.gcd (Q₂ + (w_c * d + P₂)) (Q₃ + (s_c * d + P₃)) *
         Nat.gcd (2 * Q₂ + (2 * w_c * d + P₂)) (2 * Q₃ + (2 * s_c * d + P₃))) *
        (Nat.gcd (Q₂ + 2 * (w_c * d)) (Q₃ + 2 * (s_c * d)) *
         Nat.gcd (Q₂ + 2 * (w_c * d + P₂)) (Q₃ + 2 * (s_c * d + P₃)) *
         Nat.gcd (Q₂ + (2 * w_c * d + P₂)) (Q₃ + (2 * s_c * d + P₃))) =
          Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) (q * (q - 1) * (2 * q - 1)) := by
      have h0 := (h_322 0).2.2.1
      have h_rhs :
          ((q - 0) + (0 - q)) * ((q - (0 + 1)) + ((0 + 1) - q)) *
            ((2 * q - (2 * 0 + 1)) + ((2 * 0 + 1) - 2 * q)) = q * (q - 1) * (2 * q - 1) := by
        rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
        · simp [hq0]
        · rw [show (q - 0) + (0 - q) = q by omega,
              show (q - (0 + 1)) + ((0 + 1) - q) = q - 1 by omega,
              show (2 * q - (2 * 0 + 1)) + ((2 * 0 + 1) - 2 * q) = 2 * q - 1 by omega]
      rw [h_rhs] at h0
      simpa [p_c, k_c] using h0
    refine ⟨h_W9_W0, ?_⟩
    rw [h_W9_W0]
    exact h_gcd_absorb _ _ _ (dvd_trans h_G00_10_dvd_q (dvd_trans (dvd_mul_right q (q - 1)) (dvd_mul_right _ (2 * q - 1))))
  · -- 3.2.2. K = 0 nine-fold window for W̄ under 1 ≤ k_c
    have h_W9_Wbar0 :
        (Nat.gcd (v_c * d + P₂) (z_c * d + P₃) *
         Nat.gcd (v_c * d) (z_c * d) *
         Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) *
        (Nat.gcd (Q₂ + (v_c * d + P₂)) (Q₃ + (z_c * d + P₃)) *
         Nat.gcd (Q₂ + v_c * d) (Q₃ + z_c * d) *
         Nat.gcd (2 * Q₂ + (2 * v_c * d + P₂)) (2 * Q₃ + (2 * z_c * d + P₃))) *
        (Nat.gcd (Q₂ + 2 * (v_c * d + P₂)) (Q₃ + 2 * (z_c * d + P₃)) *
         Nat.gcd (Q₂ + 2 * (v_c * d)) (Q₃ + 2 * (z_c * d)) *
         Nat.gcd (Q₂ + (2 * v_c * d + P₂)) (Q₃ + (2 * z_c * d + P₃))) =
          Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (q * (q + 1) * (2 * q + 1)) := by
      have h0 := (h_322 0).2.2.2 hkc
      simpa [k_c] using h0
    refine ⟨h_W9_Wbar0, ?_⟩
    rw [h_W9_Wbar0]
    exact h_gcd_absorb _ _ _ h_Gtot_dvd_q

/-- **Three-Layer Shifted Form I Triple Global-Remainder Exact GCD Theorem**:
    For every irrational `α > 1` and convergent window `P₂/Q₂, P₃/Q₃` with `p < Q₃`, `¬ Q₂ ∣ p`,
    `p = a * b`, `q = c * d`, across **all** shifts `K : ℕ` (unconditionally):
    Writing `G₀₀ = gcd(p, q)`, `G₀₁ = gcd(p, q + 1)`, `G₁₀ = gcd(p - 1, q)`,
    `G₂₂ = gcd(2 * p - 1, 2 * q + 1)`, and `G_tot = G₀₀ * G₀₁ * G₁₀ * G₂₂`:
    1. **Primal Shifted Form I Triples `T_p(K) = (p + K) * (p + (K + 1)) * (2 * (p + K) + 1)` and
       `T̄_p(K + 1) = Δ_p(K + 1) * Δ_p(K + 2) * Δ_{2p}(2 * K + 3)`**:
       - `gcd(T_p(K), G₀₀) = gcd(K * (K + 1) * (2 * K + 1), G₀₀)`,
         `gcd(T_p(K), G₀₁) = gcd(K * (K + 1) * (2 * K + 1), G₀₁)`,
         `gcd(T_p(K), G₁₀) = gcd((K + 1) * (K + 2) * (2 * K + 3), G₁₀)`,
         `gcd(T_p(K), G₂₂) = gcd((K + 1) * (2 * K + 1) * (2 * K + 3), G₂₂)`, and
         `gcd(T_p(K), G_tot)` equals the 4-fold product of these components;
       - `gcd(T̄_p(K + 1), G₀₀) = gcd((K + 1) * (K + 2) * (2 * K + 3), G₀₀)`,
         `gcd(T̄_p(K + 1), G₀₁) = gcd((K + 1) * (K + 2) * (2 * K + 3), G₀₁)`,
         `gcd(T̄_p(K + 1), G₁₀) = gcd(K * (K + 1) * (2 * K + 1), G₁₀)`,
         `gcd(T̄_p(K + 1), G₂₂) = gcd((K + 1) * (2 * K + 1) * (2 * K + 3), G₂₂)`, and
         `gcd(T̄_p(K + 1), G_tot)` equals the 4-fold product of these components.
    2. **Floor Shifted Form I Triples `T_q(K) = Δ_q(K) * Δ_q(K + 1) * Δ_{2q}(2 * K + 1)` and
       `T̄_q(K + 1) = (q + (K + 1)) * (q + (K + 2)) * (2 * (q + (K + 1)) + 1)`**:
       - `gcd(T_q(K), G₀₀) = gcd(K * (K + 1) * (2 * K + 1), G₀₀)`,
         `gcd(T_q(K), G₀₁) = gcd((K + 1) * (K + 2) * (2 * K + 3), G₀₁)`,
         `gcd(T_q(K), G₁₀) = gcd(K * (K + 1) * (2 * K + 1), G₁₀)`,
         `gcd(T_q(K), G₂₂) = gcd((K + 1) * (2 * K + 1) * (2 * K + 3), G₂₂)`, and
         `gcd(T_q(K), G_tot)` equals the 4-fold product of these components;
       - `gcd(T̄_q(K + 1), G₀₀) = gcd((K + 1) * (K + 2) * (2 * K + 3), G₀₀)`,
         `gcd(T̄_q(K + 1), G₀₁) = gcd(K * (K + 1) * (2 * K + 1), G₀₁)`,
         `gcd(T̄_q(K + 1), G₁₀) = gcd((K + 1) * (K + 2) * (2 * K + 3), G₁₀)`,
         `gcd(T̄_q(K + 1), G₂₂) = gcd((K + 1) * (2 * K + 1) * (2 * K + 3), G₂₂)`, and
         `gcd(T̄_q(K + 1), G_tot)` equals the 4-fold product of these components. -/
theorem three_layer_shifted_form_one_triple_global_remainder_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let G₀₀ := Nat.gcd p q
    let G₀₁ := Nat.gcd p (q + 1)
    let G₁₀ := Nat.gcd (p - 1) q
    let G₂₂ := Nat.gcd (2 * p - 1) (2 * q + 1)
    let G_tot := G₀₀ * G₀₁ * G₁₀ * G₂₂
    q = c * d →
    ∀ K : ℕ,
      -- 1. Primal shifted Form I triples: T_p(K) and T̄_p(K + 1)
      (((Nat.gcd ((p + K) * (p + (K + 1)) * (2 * (p + K) + 1)) G₀₀ =
           Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₀ ∧
         Nat.gcd ((p + K) * (p + (K + 1)) * (2 * (p + K) + 1)) G₀₁ =
           Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₁ ∧
         Nat.gcd ((p + K) * (p + (K + 1)) * (2 * (p + K) + 1)) G₁₀ =
           Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₁₀ ∧
         Nat.gcd ((p + K) * (p + (K + 1)) * (2 * (p + K) + 1)) G₂₂ =
           Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂) ∧
        Nat.gcd ((p + K) * (p + (K + 1)) * (2 * (p + K) + 1)) G_tot =
          Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₀ *
          Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₁ *
          Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₁₀ *
          Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂) ∧
       ((Nat.gcd (((p - (K + 1)) + ((K + 1) - p)) * ((p - (K + 2)) + ((K + 2) - p)) *
           ((2 * p - (2 * K + 3)) + ((2 * K + 3) - 2 * p))) G₀₀ =
           Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₀ ∧
         Nat.gcd (((p - (K + 1)) + ((K + 1) - p)) * ((p - (K + 2)) + ((K + 2) - p)) *
           ((2 * p - (2 * K + 3)) + ((2 * K + 3) - 2 * p))) G₀₁ =
           Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₁ ∧
         Nat.gcd (((p - (K + 1)) + ((K + 1) - p)) * ((p - (K + 2)) + ((K + 2) - p)) *
           ((2 * p - (2 * K + 3)) + ((2 * K + 3) - 2 * p))) G₁₀ =
           Nat.gcd (K * (K + 1) * (2 * K + 1)) G₁₀ ∧
         Nat.gcd (((p - (K + 1)) + ((K + 1) - p)) * ((p - (K + 2)) + ((K + 2) - p)) *
           ((2 * p - (2 * K + 3)) + ((2 * K + 3) - 2 * p))) G₂₂ =
           Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂) ∧
        Nat.gcd (((p - (K + 1)) + ((K + 1) - p)) * ((p - (K + 2)) + ((K + 2) - p)) *
          ((2 * p - (2 * K + 3)) + ((2 * K + 3) - 2 * p))) G_tot =
          Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₀ *
          Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₁ *
          Nat.gcd (K * (K + 1) * (2 * K + 1)) G₁₀ *
          Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂)) ∧
      -- 2. Floor shifted Form I triples: T_q(K) and T̄_q(K + 1)
      (((Nat.gcd (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q)) *
           ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))) G₀₀ =
           Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₀ ∧
         Nat.gcd (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q)) *
           ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))) G₀₁ =
           Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₁ ∧
         Nat.gcd (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q)) *
           ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))) G₁₀ =
           Nat.gcd (K * (K + 1) * (2 * K + 1)) G₁₀ ∧
         Nat.gcd (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q)) *
           ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))) G₂₂ =
           Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂) ∧
        Nat.gcd (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q)) *
          ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))) G_tot =
          Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₀ *
          Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₁ *
          Nat.gcd (K * (K + 1) * (2 * K + 1)) G₁₀ *
          Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂) ∧
       ((Nat.gcd ((q + (K + 1)) * (q + (K + 2)) * (2 * (q + (K + 1)) + 1)) G₀₀ =
           Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₀ ∧
         Nat.gcd ((q + (K + 1)) * (q + (K + 2)) * (2 * (q + (K + 1)) + 1)) G₀₁ =
           Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₁ ∧
         Nat.gcd ((q + (K + 1)) * (q + (K + 2)) * (2 * (q + (K + 1)) + 1)) G₁₀ =
           Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₁₀ ∧
         Nat.gcd ((q + (K + 1)) * (q + (K + 2)) * (2 * (q + (K + 1)) + 1)) G₂₂ =
           Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂) ∧
        Nat.gcd ((q + (K + 1)) * (q + (K + 2)) * (2 * (q + (K + 1)) + 1)) G_tot =
          Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₀ *
          Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₁ *
          Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₁₀ *
          Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂)) := by
  intro q G₀₀ G₀₁ G₁₀ G₂₂ G_tot hq_fac K
  have h_317_1 := (three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac).1
  have h_mul4 := h_317_1.1
  have h_formI := h_317_1.2.1
  have h_formII := h_317_1.2.2
  clear h_317_1
  have h_319 := three_layer_universal_shifted_primal_and_floor_global_remainder_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_321_abs := (three_layer_unconditional_abs_diff_consecutive_and_sixfold_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac 0).1.1
  have h_G22_odd : ∀ M : ℕ, Nat.gcd (2 * M) G₂₂ = Nat.gcd M G₂₂ := by
    intro M
    have h_odd2q : Nat.Coprime 2 (2 * q + 1) := by
      rw [Nat.coprime_two_left, Nat.odd_iff]; omega
    have h_oddG22 : Nat.Coprime 2 G₂₂ :=
      h_odd2q.coprime_dvd_right (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1))
    exact h_oddG22.gcd_mul_left_cancel M
  have h_formII_K1 : ∀ G : ℕ,
      Nat.gcd (2 * K + 1) G * Nat.gcd (2 * K + 3) G * Nat.gcd (K + 1) G =
        Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G := by
    intro G
    have hf := (h_formII (K + 1) G (Nat.succ_pos K)).1
    rw [show 2 * (K + 1) - 1 = 2 * K + 1 by omega,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring] at hf
    calc Nat.gcd (2 * K + 1) G * Nat.gcd (2 * K + 3) G * Nat.gcd (K + 1) G
        = Nat.gcd (K + 1) G * Nat.gcd (2 * K + 1) G * Nat.gcd (2 * K + 3) G := by ring
      _ = Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G := hf.symm
  -- 1.1. T_p(K) = (p + K) * (p + (K + 1)) * (2 * (p + K) + 1)
  have h_Tp_00 :
      Nat.gcd ((p + K) * (p + (K + 1)) * (2 * (p + K) + 1)) G₀₀ =
        Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₀ := by
    rw [show p + (K + 1) = (p + K) + 1 by ring,
        (h_formI (p + K) G₀₀).1,
        show (p + K) + 1 = p + (K + 1) by ring,
        show 2 * (p + K) + 1 = 2 * p + (2 * K + 1) by ring,
        (h_319 K).1.1.1.1.1, (h_319 (K + 1)).1.1.1.1.1, (h_319 (2 * K + 1)).1.1.2.1.1,
        ← (h_formI K G₀₀).1]
  have h_Tp_01 :
      Nat.gcd ((p + K) * (p + (K + 1)) * (2 * (p + K) + 1)) G₀₁ =
        Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₁ := by
    rw [show p + (K + 1) = (p + K) + 1 by ring,
        (h_formI (p + K) G₀₁).1,
        show (p + K) + 1 = p + (K + 1) by ring,
        show 2 * (p + K) + 1 = 2 * p + (2 * K + 1) by ring,
        (h_319 K).1.1.1.1.2.1, (h_319 (K + 1)).1.1.1.1.2.1, (h_319 (2 * K + 1)).1.1.2.1.2.1,
        ← (h_formI K G₀₁).1]
  have h_Tp_10 :
      Nat.gcd ((p + K) * (p + (K + 1)) * (2 * (p + K) + 1)) G₁₀ =
        Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₁₀ := by
    rw [show p + (K + 1) = (p + K) + 1 by ring,
        (h_formI (p + K) G₁₀).1,
        show (p + K) + 1 = p + (K + 1) by ring,
        show 2 * (p + K) + 1 = 2 * p + (2 * K + 1) by ring,
        (h_319 K).1.1.1.1.2.2.1, (h_319 (K + 1)).1.1.1.1.2.2.1, (h_319 (2 * K + 1)).1.1.2.1.2.2.1,
        show (K + 1) + 1 = (K + 1) + 1 by rfl,
        show (2 * K + 1) + 2 = 2 * (K + 1) + 1 by ring,
        ← (h_formI (K + 1) G₁₀).1,
        show (K + 1) + 1 = K + 2 by ring,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring]
  have h_Tp_22 :
      Nat.gcd ((p + K) * (p + (K + 1)) * (2 * (p + K) + 1)) G₂₂ =
        Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂ := by
    rw [show p + (K + 1) = (p + K) + 1 by ring,
        (h_formI (p + K) G₂₂).1,
        show (p + K) + 1 = p + (K + 1) by ring,
        show 2 * (p + K) + 1 = 2 * p + (2 * K + 1) by ring,
        (h_319 K).1.1.1.1.2.2.2, (h_319 (K + 1)).1.1.1.1.2.2.2, (h_319 (2 * K + 1)).1.1.2.1.2.2.2,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring,
        show (2 * K + 1) + 1 = 2 * (K + 1) by ring,
        h_G22_odd (K + 1),
        h_formII_K1 G₂₂]
  -- 1.2. T̄_p(K + 1) = Δ_p(K + 1) * Δ_p(K + 2) * Δ_{2p}(2 * K + 3)
  have h_Tbarp_expand : ∀ G : ℕ,
      Nat.gcd (((p - (K + 1)) + ((K + 1) - p)) * ((p - (K + 2)) + ((K + 2) - p)) *
        ((2 * p - (2 * K + 3)) + ((2 * K + 3) - 2 * p))) G =
        Nat.gcd ((p - (K + 1)) + ((K + 1) - p)) G *
        Nat.gcd ((p - ((K + 1) + 1)) + (((K + 1) + 1) - p)) G *
        Nat.gcd ((2 * p - ((2 * K + 1) + 2)) + (((2 * K + 1) + 2) - 2 * p)) G := by
    intro G
    have h_abs := (h_321_abs p (K + 1) G).2.2.symm
    rw [show (K + 1) + 1 = K + 2 by ring,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring] at h_abs
    rw [h_abs,
        show (K + 1) + 1 = K + 2 by ring,
        show (2 * K + 1) + 2 = 2 * K + 3 by ring]
  have h_Tbarp_00 :
      Nat.gcd (((p - (K + 1)) + ((K + 1) - p)) * ((p - (K + 2)) + ((K + 2) - p)) *
        ((2 * p - (2 * K + 3)) + ((2 * K + 3) - 2 * p))) G₀₀ =
        Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₀ := by
    rw [h_Tbarp_expand G₀₀,
        (h_319 K).1.2.1.1.1, (h_319 (K + 1)).1.2.1.1.1, (h_319 (2 * K + 1)).1.2.2.1.1,
        show (2 * K + 1) + 2 = 2 * (K + 1) + 1 by ring,
        ← (h_formI (K + 1) G₀₀).1,
        show (K + 1) + 1 = K + 2 by ring,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring]
  have h_Tbarp_01 :
      Nat.gcd (((p - (K + 1)) + ((K + 1) - p)) * ((p - (K + 2)) + ((K + 2) - p)) *
        ((2 * p - (2 * K + 3)) + ((2 * K + 3) - 2 * p))) G₀₁ =
        Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₁ := by
    rw [h_Tbarp_expand G₀₁,
        (h_319 K).1.2.1.1.2.1, (h_319 (K + 1)).1.2.1.1.2.1, (h_319 (2 * K + 1)).1.2.2.1.2.1,
        show (2 * K + 1) + 2 = 2 * (K + 1) + 1 by ring,
        ← (h_formI (K + 1) G₀₁).1,
        show (K + 1) + 1 = K + 2 by ring,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring]
  have h_Tbarp_10 :
      Nat.gcd (((p - (K + 1)) + ((K + 1) - p)) * ((p - (K + 2)) + ((K + 2) - p)) *
        ((2 * p - (2 * K + 3)) + ((2 * K + 3) - 2 * p))) G₁₀ =
        Nat.gcd (K * (K + 1) * (2 * K + 1)) G₁₀ := by
    rw [h_Tbarp_expand G₁₀,
        (h_319 K).1.2.1.1.2.2.1, (h_319 (K + 1)).1.2.1.1.2.2.1, (h_319 (2 * K + 1)).1.2.2.1.2.2.1,
        ← (h_formI K G₁₀).1]
  have h_Tbarp_22 :
      Nat.gcd (((p - (K + 1)) + ((K + 1) - p)) * ((p - (K + 2)) + ((K + 2) - p)) *
        ((2 * p - (2 * K + 3)) + ((2 * K + 3) - 2 * p))) G₂₂ =
        Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂ := by
    rw [h_Tbarp_expand G₂₂,
        (h_319 K).1.2.1.1.2.2.2, (h_319 (K + 1)).1.2.1.1.2.2.2, (h_319 (2 * K + 1)).1.2.2.1.2.2.2,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring,
        show (2 * K + 1) + 1 = 2 * (K + 1) by ring,
        h_G22_odd (K + 1),
        h_formII_K1 G₂₂]
  -- 2.1. T_q(K) = Δ_q(K) * Δ_q(K + 1) * Δ_{2q}(2 * K + 1)
  have h_Tq_00 :
      Nat.gcd (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q)) *
        ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))) G₀₀ =
        Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₀ := by
    rw [← (h_321_abs q K G₀₀).2.2,
        (h_319 K).2.2.1.1.1, (h_319 (K + 1)).2.2.1.1.1, (h_319 (2 * K + 1)).2.2.2.1.1,
        ← (h_formI K G₀₀).1]
  have h_Tq_01 :
      Nat.gcd (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q)) *
        ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))) G₀₁ =
        Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₁ := by
    rw [← (h_321_abs q K G₀₁).2.2,
        (h_319 K).2.2.1.1.2.1, (h_319 (K + 1)).2.2.1.1.2.1, (h_319 (2 * K + 1)).2.2.2.1.2.1,
        show (2 * K + 1) + 2 = 2 * (K + 1) + 1 by ring,
        ← (h_formI (K + 1) G₀₁).1,
        show (K + 1) + 1 = K + 2 by ring,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring]
  have h_Tq_10 :
      Nat.gcd (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q)) *
        ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))) G₁₀ =
        Nat.gcd (K * (K + 1) * (2 * K + 1)) G₁₀ := by
    rw [← (h_321_abs q K G₁₀).2.2,
        (h_319 K).2.2.1.1.2.2.1, (h_319 (K + 1)).2.2.1.1.2.2.1, (h_319 (2 * K + 1)).2.2.2.1.2.2.1,
        ← (h_formI K G₁₀).1]
  have h_Tq_22 :
      Nat.gcd (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q)) *
        ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q))) G₂₂ =
        Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂ := by
    rw [← (h_321_abs q K G₂₂).2.2,
        (h_319 K).2.2.1.1.2.2.2, (h_319 (K + 1)).2.2.1.1.2.2.2, (h_319 (2 * K + 1)).2.2.2.1.2.2.2,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring,
        show (2 * K + 1) + 1 = 2 * (K + 1) by ring,
        h_G22_odd (K + 1),
        h_formII_K1 G₂₂]
  -- 2.2. T̄_q(K + 1) = (q + (K + 1)) * (q + (K + 2)) * (2 * (q + (K + 1)) + 1)
  have h_Tbarq_expand : ∀ G : ℕ,
      Nat.gcd ((q + (K + 1)) * (q + (K + 2)) * (2 * (q + (K + 1)) + 1)) G =
        Nat.gcd (q + (K + 1)) G *
        Nat.gcd (q + ((K + 1) + 1)) G *
        Nat.gcd (2 * q + ((2 * K + 1) + 2)) G := by
    intro G
    rw [show q + (K + 2) = (q + (K + 1)) + 1 by ring,
        (h_formI (q + (K + 1)) G).1,
        show (q + (K + 1)) + 1 = q + ((K + 1) + 1) by ring,
        show 2 * (q + (K + 1)) + 1 = 2 * q + ((2 * K + 1) + 2) by ring]
  have h_Tbarq_00 :
      Nat.gcd ((q + (K + 1)) * (q + (K + 2)) * (2 * (q + (K + 1)) + 1)) G₀₀ =
        Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₀ := by
    rw [h_Tbarq_expand G₀₀,
        (h_319 K).2.1.1.1.1, (h_319 (K + 1)).2.1.1.1.1, (h_319 (2 * K + 1)).2.1.2.1.1,
        show (2 * K + 1) + 2 = 2 * (K + 1) + 1 by ring,
        ← (h_formI (K + 1) G₀₀).1,
        show (K + 1) + 1 = K + 2 by ring,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring]
  have h_Tbarq_01 :
      Nat.gcd ((q + (K + 1)) * (q + (K + 2)) * (2 * (q + (K + 1)) + 1)) G₀₁ =
        Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₁ := by
    rw [h_Tbarq_expand G₀₁,
        (h_319 K).2.1.1.1.2.1, (h_319 (K + 1)).2.1.1.1.2.1, (h_319 (2 * K + 1)).2.1.2.1.2.1,
        ← (h_formI K G₀₁).1]
  have h_Tbarq_10 :
      Nat.gcd ((q + (K + 1)) * (q + (K + 2)) * (2 * (q + (K + 1)) + 1)) G₁₀ =
        Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₁₀ := by
    rw [h_Tbarq_expand G₁₀,
        (h_319 K).2.1.1.1.2.2.1, (h_319 (K + 1)).2.1.1.1.2.2.1, (h_319 (2 * K + 1)).2.1.2.1.2.2.1,
        show (2 * K + 1) + 2 = 2 * (K + 1) + 1 by ring,
        ← (h_formI (K + 1) G₁₀).1,
        show (K + 1) + 1 = K + 2 by ring,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring]
  have h_Tbarq_22 :
      Nat.gcd ((q + (K + 1)) * (q + (K + 2)) * (2 * (q + (K + 1)) + 1)) G₂₂ =
        Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂ := by
    rw [h_Tbarq_expand G₂₂,
        (h_319 K).2.1.1.1.2.2.2, (h_319 (K + 1)).2.1.1.1.2.2.2, (h_319 (2 * K + 1)).2.1.2.1.2.2.2,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring,
        show (2 * K + 1) + 1 = 2 * (K + 1) by ring,
        h_G22_odd (K + 1),
        h_formII_K1 G₂₂]
  refine ⟨⟨⟨⟨h_Tp_00, h_Tp_01, h_Tp_10, h_Tp_22⟩,
            by rw [h_mul4, h_Tp_00, h_Tp_01, h_Tp_10, h_Tp_22]⟩,
           ⟨⟨h_Tbarp_00, h_Tbarp_01, h_Tbarp_10, h_Tbarp_22⟩,
            by rw [h_mul4, h_Tbarp_00, h_Tbarp_01, h_Tbarp_10, h_Tbarp_22]⟩⟩,
          ⟨⟨⟨h_Tq_00, h_Tq_01, h_Tq_10, h_Tq_22⟩,
            by rw [h_mul4, h_Tq_00, h_Tq_01, h_Tq_10, h_Tq_22]⟩,
           ⟨⟨h_Tbarq_00, h_Tbarq_01, h_Tbarq_10, h_Tbarq_22⟩,
            by rw [h_mul4, h_Tbarq_00, h_Tbarq_01, h_Tbarq_10, h_Tbarq_22]⟩⟩⟩

/-- **Three-Layer Nine-Fold Window Global-Remainder and Resonant-Shift Exact GCD Theorem**:
    For every irrational `α > 1` and convergent window `P₂/Q₂, P₃/Q₃` with `p < Q₃`, `¬ Q₂ ∣ p`,
    `p = a * b`, `q = c * d`:
    Writing `G₀₀ = gcd(p, q)`, `G₀₁ = gcd(p, q + 1)`, `G₁₀ = gcd(p - 1, q)`,
    `G₂₂ = gcd(2 * p - 1, 2 * q + 1)`, and `G_tot = G₀₀ * G₀₁ * G₁₀ * G₂₂`:
    1. **Universal Nine-Fold Window Pure-Remainder Decomposition** (for all `K : ℕ`):
       - `gcd(gcd(Q_U, T_p(K)), G_tot) =`
         `gcd(t_a * (t_a + 1) * (2 * t_a + 1), gcd(K * (K + 1) * (2 * K + 1), G₀₀)) *`
         `gcd((t_a + 1) * (t_a + 2) * (2 * t_a + 3), gcd(K * (K + 1) * (2 * K + 1), G₀₁)) *`
         `gcd(t_a * (t_a + 1) * (2 * t_a + 1), gcd((K + 1) * (K + 2) * (2 * K + 3), G₁₀)) *`
         `gcd((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3), gcd((K + 1) * (2 * K + 1) * (2 * K + 3), G₂₂))`;
       - `gcd(gcd(Q_Ubar, T̄_p(K + 1)), G_tot) =`
         `gcd(tbar_a * (tbar_a + 1) * (2 * tbar_a + 1), gcd((K + 1) * (K + 2) * (2 * K + 3), G₀₀)) *`
         `gcd((tbar_a - 1) * tbar_a * (2 * tbar_a - 1), gcd((K + 1) * (K + 2) * (2 * K + 3), G₀₁)) *`
         `gcd(tbar_a * (tbar_a + 1) * (2 * tbar_a + 1), gcd(K * (K + 1) * (2 * K + 1), G₁₀)) *`
         `gcd(tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1), gcd((K + 1) * (2 * K + 1) * (2 * K + 3), G₂₂))`;
       - `gcd(gcd(Q_W, T_q(K)), G_tot) =`
         `gcd(u_c * (u_c + 1) * (2 * u_c + 1), gcd(K * (K + 1) * (2 * K + 1), G₀₀)) *`
         `gcd(u_c * (u_c + 1) * (2 * u_c + 1), gcd((K + 1) * (K + 2) * (2 * K + 3), G₀₁)) *`
         `gcd((u_c + 1) * (u_c + 2) * (2 * u_c + 3), gcd(K * (K + 1) * (2 * K + 1), G₁₀)) *`
         `gcd((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3), gcd((K + 1) * (2 * K + 1) * (2 * K + 3), G₂₂))`;
       - When `1 ≤ k_c`, `gcd(gcd(Q_Wbar, T̄_q(K + 1)), G_tot) =`
         `gcd(r_c * (r_c + 1) * (2 * r_c + 1), gcd((K + 1) * (K + 2) * (2 * K + 3), G₀₀)) *`
         `gcd(r_c * (r_c + 1) * (2 * r_c + 1), gcd(K * (K + 1) * (2 * K + 1), G₀₁)) *`
         `gcd((r_c - 1) * r_c * (2 * r_c - 1), gcd((K + 1) * (K + 2) * (2 * K + 3), G₁₀)) *`
         `gcd(r_c * (2 * r_c - 1) * (2 * r_c + 1), gcd((K + 1) * (2 * K + 1) * (2 * K + 3), G₂₂))`.
    2. **Resonant-Shift (`K = t_a`, `K = tbar_a`, `K = u_c`, `K = r_c`) Diagonal Global-Remainder Resonance**:
       - At `K = t_a`: `gcd(gcd(Q_U, T_p(t_a)), G₀₀) = gcd(t_a * (t_a + 1) * (2 * t_a + 1), G₀₀)` and
         `gcd(gcd(Q_U, T_p(t_a)), G₂₂) = gcd((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3), G₂₂)`;
       - At `K = tbar_a`: `gcd(gcd(Q_Ubar, T̄_p(tbar_a)), G₀₀) = gcd(tbar_a * (tbar_a + 1) * (2 * tbar_a + 1), G₀₀)` and
         `gcd(gcd(Q_Ubar, T̄_p(tbar_a)), G₂₂) = gcd(tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1), G₂₂)`;
       - At `K = u_c`: `gcd(gcd(Q_W, T_q(u_c)), G₀₀) = gcd(u_c * (u_c + 1) * (2 * u_c + 1), G₀₀)` and
         `gcd(gcd(Q_W, T_q(u_c)), G₂₂) = gcd((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3), G₂₂)`;
       - At `K = r_c` (`1 ≤ k_c`): `gcd(gcd(Q_Wbar, T̄_q(r_c)), G₀₀) = gcd(r_c * (r_c + 1) * (2 * r_c + 1), G₀₀)` and
         `gcd(gcd(Q_Wbar, T̄_q(r_c)), G₂₂) = gcd(r_c * (2 * r_c - 1) * (2 * r_c + 1), G₂₂)`. -/
theorem three_layer_ninefold_window_global_remainder_and_resonant_shift_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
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
    q = c * d →
    -- 1. Universal nine-fold window pure-remainder decomposition for all K : ℕ
    ((∀ K : ℕ,
        (Nat.gcd (Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1))
          ((p + K) * (p + (K + 1)) * (2 * (p + K) + 1))) G_tot =
          Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₀) *
          Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) (Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₁) *
          Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₁₀) *
          Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂) ∧
         Nat.gcd (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
          (((p - (K + 1)) + ((K + 1) - p)) * ((p - (K + 2)) + ((K + 2) - p)) *
            ((2 * p - (2 * K + 3)) + ((2 * K + 3) - 2 * p)))) G_tot =
          Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₀) *
          Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₁) *
          Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (K * (K + 1) * (2 * K + 1)) G₁₀) *
          Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂)) ∧
        (Nat.gcd (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
          (((q - K) + (K - q)) * ((q - (K + 1)) + ((K + 1) - q)) *
            ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q)))) G_tot =
          Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₀) *
          Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₁) *
          Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) (Nat.gcd (K * (K + 1) * (2 * K + 1)) G₁₀) *
          Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂) ∧
         (1 ≤ k_c →
          Nat.gcd (Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1))
            ((q + (K + 1)) * (q + (K + 2)) * (2 * (q + (K + 1)) + 1))) G_tot =
            Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₀₀) *
            Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (K * (K + 1) * (2 * K + 1)) G₀₁) *
            Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) G₁₀) *
            Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) G₂₂)))) ∧
     -- 2. Resonant-shift (K = t_a, K = tbar_a, K = u_c, K = r_c) diagonal global-remainder resonance
     (((Nat.gcd (Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1))
          ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1))) G₀₀ =
          Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) G₀₀ ∧
        Nat.gcd (Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1))
          ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1))) G₂₂ =
          Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) G₂₂) ∧
       (Nat.gcd (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
          (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
            ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p)))) G₀₀ =
          Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) G₀₀ ∧
        Nat.gcd (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
          (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
            ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p)))) G₂₂ =
          Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) G₂₂)) ∧
      ((Nat.gcd (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
          (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
            ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q)))) G₀₀ =
          Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) G₀₀ ∧
        Nat.gcd (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
          (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
            ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q)))) G₂₂ =
          Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) G₂₂) ∧
       (1 ≤ k_c →
        Nat.gcd (Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1))
          ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1))) G₀₀ =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) G₀₀ ∧
        Nat.gcd (Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1))
          ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1))) G₂₂ =
          Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) G₂₂)))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul4 := h_317.1.1
  have h_317_G00 := h_317.2.2.1
  have h_317_G01 := h_317.2.2.2.1
  have h_317_G10 := h_317.2.2.2.2.1
  have h_317_G22 := h_317.2.2.2.2.2
  clear h_317
  have h_324 := three_layer_shifted_form_one_triple_global_remainder_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_3 : ∀ A B G : ℕ, Nat.gcd (Nat.gcd A B) G = Nat.gcd (Nat.gcd A G) (Nat.gcd B G) := by
    intro A B G
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ G) (Nat.gcd_dvd_left A B)) (Nat.gcd_dvd_right _ G))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ G) (Nat.gcd_dvd_right A B)) (Nat.gcd_dvd_right _ G))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left A G))
                     (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left B G)))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right A G))
  have h_gcd_both : ∀ A B C D G : ℕ,
      Nat.gcd A G = Nat.gcd C G → Nat.gcd B G = Nat.gcd D G →
      Nat.gcd (Nat.gcd A B) G = Nat.gcd C (Nat.gcd D G) := by
    intro A B C D G hA hB
    rw [h_gcd_3 A B G, hA, hB, ← h_gcd_3 C D G, Nat.gcd_assoc]
  have h_gcd_res : ∀ A B C G : ℕ,
      Nat.gcd A G = Nat.gcd C G → Nat.gcd B G = Nat.gcd C G →
      Nat.gcd (Nat.gcd A B) G = Nat.gcd C G := by
    intro A B C G hA hB
    rw [h_gcd_3 A B G, hA, hB, Nat.gcd_self]
  refine ⟨fun K => ⟨⟨?_, ?_⟩, ⟨?_, fun hkc => ?_⟩⟩,
          ⟨⟨?_, ?_⟩, ⟨?_, fun hkc => ?_⟩⟩⟩
  · -- 1.1.1. U nine-fold window pure-remainder decomposition
    rw [h_mul4,
        h_gcd_both _ _ _ _ G₀₀ h_317_G00.1.1 (h_324 K).1.1.1.1,
        h_gcd_both _ _ _ _ G₀₁ h_317_G01.1.1 (h_324 K).1.1.1.2.1,
        h_gcd_both _ _ _ _ G₁₀ h_317_G10.1.1 (h_324 K).1.1.1.2.2.1,
        h_gcd_both _ _ _ _ G₂₂ h_317_G22.1.1 (h_324 K).1.1.1.2.2.2]
  · -- 1.1.2. Ū nine-fold window pure-remainder decomposition
    rw [h_mul4,
        h_gcd_both _ _ _ _ G₀₀ h_317_G00.2.1.1 (h_324 K).1.2.1.1,
        h_gcd_both _ _ _ _ G₀₁ h_317_G01.2.1.1 (h_324 K).1.2.1.2.1,
        h_gcd_both _ _ _ _ G₁₀ h_317_G10.2.1.1 (h_324 K).1.2.1.2.2.1,
        h_gcd_both _ _ _ _ G₂₂ h_317_G22.2.1.1 (h_324 K).1.2.1.2.2.2]
  · -- 1.2.1. W nine-fold window pure-remainder decomposition
    rw [h_mul4,
        h_gcd_both _ _ _ _ G₀₀ h_317_G00.2.2.1.1 (h_324 K).2.1.1.1,
        h_gcd_both _ _ _ _ G₀₁ h_317_G01.2.2.1.1 (h_324 K).2.1.1.2.1,
        h_gcd_both _ _ _ _ G₁₀ h_317_G10.2.2.1.1 (h_324 K).2.1.1.2.2.1,
        h_gcd_both _ _ _ _ G₂₂ h_317_G22.2.2.1.1 (h_324 K).2.1.1.2.2.2]
  · -- 1.2.2. W̄ nine-fold window pure-remainder decomposition under 1 ≤ k_c
    rw [h_mul4,
        h_gcd_both _ _ _ _ G₀₀ (h_317_G00.2.2.2.2 hkc) (h_324 K).2.2.1.1,
        h_gcd_both _ _ _ _ G₀₁ (h_317_G01.2.2.2.2 hkc) (h_324 K).2.2.1.2.1,
        h_gcd_both _ _ _ _ G₁₀ (h_317_G10.2.2.2.2 hkc) (h_324 K).2.2.1.2.2.1,
        h_gcd_both _ _ _ _ G₂₂ (h_317_G22.2.2.2.2 hkc) (h_324 K).2.2.1.2.2.2]
  · -- 2.1.1. U resonant shift K = t_a
    exact ⟨h_gcd_res _ _ _ G₀₀ h_317_G00.1.1 (h_324 t_a).1.1.1.1,
           h_gcd_res _ _ _ G₂₂ h_317_G22.1.1 (h_324 t_a).1.1.1.2.2.2⟩
  · -- 2.1.2. Ū resonant shift K = tbar_a
    have h00 :
        Nat.gcd (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
          ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))) G₀₀ =
          Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) G₀₀ := by
      have h := (h_324 (tbar_a - 1)).1.2.1.1
      rwa [show (tbar_a - 1) + 1 = tbar_a by omega,
           show (tbar_a - 1) + 2 = tbar_a + 1 by omega,
           show 2 * (tbar_a - 1) + 3 = 2 * tbar_a + 1 by omega] at h
    have h22 :
        Nat.gcd (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
          ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))) G₂₂ =
          Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) G₂₂ := by
      have h := (h_324 (tbar_a - 1)).1.2.1.2.2.2
      rwa [show (tbar_a - 1) + 1 = tbar_a by omega,
           show (tbar_a - 1) + 2 = tbar_a + 1 by omega,
           show 2 * (tbar_a - 1) + 1 = 2 * tbar_a - 1 by omega,
           show 2 * (tbar_a - 1) + 3 = 2 * tbar_a + 1 by omega] at h
    exact ⟨h_gcd_res _ _ _ G₀₀ h_317_G00.2.1.1 h00,
           h_gcd_res _ _ _ G₂₂ h_317_G22.2.1.1 h22⟩
  · -- 2.2.1. W resonant shift K = u_c
    exact ⟨h_gcd_res _ _ _ G₀₀ h_317_G00.2.2.1.1 (h_324 u_c).2.1.1.1,
           h_gcd_res _ _ _ G₂₂ h_317_G22.2.2.1.1 (h_324 u_c).2.1.1.2.2.2⟩
  · -- 2.2.2. W̄ resonant shift K = r_c under 1 ≤ k_c
    have h00 :
        Nat.gcd ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)) G₀₀ =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) G₀₀ := by
      have h := (h_324 (r_c - 1)).2.2.1.1
      rwa [show (r_c - 1) + 1 = r_c by omega,
           show (r_c - 1) + 2 = r_c + 1 by omega,
           show 2 * (r_c - 1) + 3 = 2 * r_c + 1 by omega] at h
    have h22 :
        Nat.gcd ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)) G₂₂ =
          Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) G₂₂ := by
      have h := (h_324 (r_c - 1)).2.2.1.2.2.2
      rwa [show (r_c - 1) + 1 = r_c by omega,
           show (r_c - 1) + 2 = r_c + 1 by omega,
           show 2 * (r_c - 1) + 1 = 2 * r_c - 1 by omega,
           show 2 * (r_c - 1) + 3 = 2 * r_c + 1 by omega] at h
    exact ⟨h_gcd_res _ _ _ G₀₀ (h_317_G00.2.2.2.2 hkc) h00,
           h_gcd_res _ _ _ G₂₂ (h_317_G22.2.2.2.2 hkc) h22⟩

/-- **Three-Layer Adjacent Form I and Complete Resonant-Window Exact GCD Theorem**:
    For every irrational `α > 1` and convergent window `P₂/Q₂, P₃/Q₃` with `p < Q₃`, `¬ Q₂ ∣ p`,
    `p = a * b`, `q = c * d`:
    Writing `G₀₀ = gcd(p, q)`, `G₀₁ = gcd(p, q + 1)`, `G₁₀ = gcd(p - 1, q)`,
    `G₂₂ = gcd(2 * p - 1, 2 * q + 1)`, and `G_tot = G₀₀ * G₀₁ * G₁₀ * G₂₂`:
    1. **Universal Adjacent Form I Polynomial Identity and Exact GCD Collapse**:
       For every `x : ℕ`:
       - `(x + 2) * (2 * x + 3) = x * (2 * x + 1) + 6 * (x + 1)`
       - `Nat.Coprime (x + 1) (x * (2 * x + 1))`
       - `gcd(x * (2 * x + 1), (x + 2) * (2 * x + 3)) = gcd(x * (2 * x + 1), 6)`
       - `gcd(x * (x + 1) * (2 * x + 1), (x + 1) * (x + 2) * (2 * x + 3)) = (x + 1) * gcd(x * (2 * x + 1), 6)`.
    2. **Anti-Diagonal Resonant-Shift Global-Remainder Resonance (`G₀₁` and `G₁₀`)**:
       - For `U`: `gcd(gcd(Q_U, T_p(t_a + 1)), G₀₁) = gcd((t_a + 1) * (t_a + 2) * (2 * t_a + 3), G₀₁)`,
         and when `1 ≤ t_a`, `gcd(gcd(Q_U, T_p(t_a - 1)), G₁₀) = gcd(t_a * (t_a + 1) * (2 * t_a + 1), G₁₀)`;
       - For `Ū` (unconditionally):
         `gcd(gcd(Q_Ubar, T̄_p(tbar_a - 1)), G₀₁) = gcd((tbar_a - 1) * tbar_a * (2 * tbar_a - 1), G₀₁)` and
         `gcd(gcd(Q_Ubar, T̄_p(tbar_a + 1)), G₁₀) = gcd(tbar_a * (tbar_a + 1) * (2 * tbar_a + 1), G₁₀)`;
       - For `W`: `gcd(gcd(Q_W, T_q(u_c + 1)), G₁₀) = gcd((u_c + 1) * (u_c + 2) * (2 * u_c + 3), G₁₀)`,
         and when `1 ≤ u_c`, `gcd(gcd(Q_W, T_q(u_c - 1)), G₀₁) = gcd(u_c * (u_c + 1) * (2 * u_c + 1), G₀₁)`;
       - For `W̄` (`1 ≤ k_c`, unconditionally on `r_c`):
         `gcd(gcd(Q_Wbar, T̄_q(r_c - 1)), G₁₀) = gcd((r_c - 1) * r_c * (2 * r_c - 1), G₁₀)` and
         `gcd(gcd(Q_Wbar, T̄_q(r_c + 1)), G₀₁) = gcd(r_c * (r_c + 1) * (2 * r_c + 1), G₀₁)`.
    3. **Complete Four-Fold `G_tot` Decomposition at the Resonant Shifts `K ∈ {t_a, tbar_a, u_c, r_c}`**:
       - `gcd(gcd(Q_U, T_p(t_a)), G_tot) =`
         `gcd(t_a * (t_a + 1) * (2 * t_a + 1), G₀₀) *`
         `gcd((t_a + 1) * gcd(t_a * (2 * t_a + 1), 6), G₀₁) *`
         `gcd((t_a + 1) * gcd(t_a * (2 * t_a + 1), 6), G₁₀) *`
         `gcd((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3), G₂₂)`;
       - `gcd(gcd(Q_Ubar, T̄_p(tbar_a)), G_tot) =`
         `gcd(tbar_a * (tbar_a + 1) * (2 * tbar_a + 1), G₀₀) *`
         `gcd(tbar_a * gcd((tbar_a - 1) * (2 * tbar_a - 1), 6), G₀₁) *`
         `gcd(tbar_a * gcd((tbar_a - 1) * (2 * tbar_a - 1), 6), G₁₀) *`
         `gcd(tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1), G₂₂)`;
       - `gcd(gcd(Q_W, T_q(u_c)), G_tot) =`
         `gcd(u_c * (u_c + 1) * (2 * u_c + 1), G₀₀) *`
         `gcd((u_c + 1) * gcd(u_c * (2 * u_c + 1), 6), G₀₁) *`
         `gcd((u_c + 1) * gcd(u_c * (2 * u_c + 1), 6), G₁₀) *`
         `gcd((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3), G₂₂)`;
       - When `1 ≤ k_c`, `gcd(gcd(Q_Wbar, T̄_q(r_c)), G_tot) =`
         `gcd(r_c * (r_c + 1) * (2 * r_c + 1), G₀₀) *`
         `gcd(r_c * gcd((r_c - 1) * (2 * r_c - 1), 6), G₀₁) *`
         `gcd(r_c * gcd((r_c - 1) * (2 * r_c - 1), 6), G₁₀) *`
         `gcd(r_c * (2 * r_c - 1) * (2 * r_c + 1), G₂₂)`. -/
theorem three_layer_adjacent_form_one_and_complete_resonant_window_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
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
    q = c * d →
    -- 1. Universal adjacent Form I polynomial identity and exact GCD collapse
    ((∀ x : ℕ,
        (x + 2) * (2 * x + 3) = x * (2 * x + 1) + 6 * (x + 1) ∧
        Nat.Coprime (x + 1) (x * (2 * x + 1)) ∧
        Nat.gcd (x * (2 * x + 1)) ((x + 2) * (2 * x + 3)) = Nat.gcd (x * (2 * x + 1)) 6 ∧
        Nat.gcd (x * (x + 1) * (2 * x + 1)) ((x + 1) * (x + 2) * (2 * x + 3)) =
          (x + 1) * Nat.gcd (x * (2 * x + 1)) 6) ∧
     -- 2. Anti-diagonal resonant-shift global-remainder resonance (G₀₁ and G₁₀)
     (((Nat.gcd (Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1))
          ((p + (t_a + 1)) * (p + ((t_a + 1) + 1)) * (2 * (p + (t_a + 1)) + 1))) G₀₁ =
          Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) G₀₁ ∧
        (1 ≤ t_a →
          Nat.gcd (Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1))
            ((p + (t_a - 1)) * (p + ((t_a - 1) + 1)) * (2 * (p + (t_a - 1)) + 1))) G₁₀ =
            Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) G₁₀)) ∧
       (Nat.gcd (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
          (((p - (tbar_a - 1)) + ((tbar_a - 1) - p)) * ((p - tbar_a) + (tbar_a - p)) *
            ((2 * p - (2 * (tbar_a - 1) + 1)) + ((2 * (tbar_a - 1) + 1) - 2 * p)))) G₀₁ =
          Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) G₀₁ ∧
        Nat.gcd (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
          (((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) * ((p - (tbar_a + 2)) + ((tbar_a + 2) - p)) *
            ((2 * p - (2 * tbar_a + 3)) + ((2 * tbar_a + 3) - 2 * p)))) G₁₀ =
          Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) G₁₀)) ∧
      ((Nat.gcd (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
          (((q - (u_c + 1)) + ((u_c + 1) - q)) * ((q - ((u_c + 1) + 1)) + (((u_c + 1) + 1) - q)) *
            ((2 * q - (2 * (u_c + 1) + 1)) + ((2 * (u_c + 1) + 1) - 2 * q)))) G₁₀ =
          Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) G₁₀ ∧
        (1 ≤ u_c →
          Nat.gcd (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
            (((q - (u_c - 1)) + ((u_c - 1) - q)) * ((q - ((u_c - 1) + 1)) + (((u_c - 1) + 1) - q)) *
              ((2 * q - (2 * (u_c - 1) + 1)) + ((2 * (u_c - 1) + 1) - 2 * q)))) G₀₁ =
            Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) G₀₁)) ∧
       (1 ≤ k_c →
        Nat.gcd (Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1))
          ((q + (r_c - 1)) * (q + r_c) * (2 * (q + (r_c - 1)) + 1))) G₁₀ =
          Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) G₁₀ ∧
        Nat.gcd (Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1))
          ((q + (r_c + 1)) * (q + (r_c + 2)) * (2 * (q + (r_c + 1)) + 1))) G₀₁ =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) G₀₁)))) ∧
    -- 3. Complete four-fold G_tot decomposition at the resonant shifts K ∈ {t_a, tbar_a, u_c, r_c}
    ((Nat.gcd (Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1))
        ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1))) G_tot =
        Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) G₀₀ *
        Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₀₁ *
        Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₁₀ *
        Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) G₂₂ ∧
      Nat.gcd (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
        (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
          ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p)))) G_tot =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) G₀₀ *
        Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₀₁ *
        Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₁₀ *
        Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) G₂₂) ∧
     (Nat.gcd (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
        (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
          ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q)))) G_tot =
        Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) G₀₀ *
        Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₀₁ *
        Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₁₀ *
        Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) G₂₂ ∧
      (1 ≤ k_c →
        Nat.gcd (Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1))
          ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1))) G_tot =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) G₀₀ *
          Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₀₁ *
          Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₁₀ *
          Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) G₂₂))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_317_G01 := h_317.2.2.2.1
  have h_317_G10 := h_317.2.2.2.2.1
  clear h_317
  have h_324 := three_layer_shifted_form_one_triple_global_remainder_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_325 := three_layer_ninefold_window_global_remainder_and_resonant_shift_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  -- Part 1: Universal adjacent Form I polynomial identity and exact GCD collapse
  have h_adj_formI : ∀ x : ℕ,
      (x + 2) * (2 * x + 3) = x * (2 * x + 1) + 6 * (x + 1) ∧
      Nat.Coprime (x + 1) (x * (2 * x + 1)) ∧
      Nat.gcd (x * (2 * x + 1)) ((x + 2) * (2 * x + 3)) = Nat.gcd (x * (2 * x + 1)) 6 ∧
      Nat.gcd (x * (x + 1) * (2 * x + 1)) ((x + 1) * (x + 2) * (2 * x + 3)) =
        (x + 1) * Nat.gcd (x * (2 * x + 1)) 6 := by
    intro x
    have h_poly : (x + 2) * (2 * x + 3) = x * (2 * x + 1) + 6 * (x + 1) := by ring
    have hc1 : Nat.Coprime (x + 1) x :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)).symm
    have hc2 : Nat.Coprime (x + 1) (2 * x + 1) := by
      have h2x : 2 * (x + 1) = (2 * x + 1) + 1 := by ring
      have hc : Nat.Coprime (2 * x + 1) (2 * (x + 1)) := by
        rw [h2x]
        exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (2 * x + 1))
      exact hc.coprime_mul_left_right.symm
    have h_cop : Nat.Coprime (x + 1) (x * (2 * x + 1)) := hc1.mul_right hc2
    have h_gcd1 : Nat.gcd (x * (2 * x + 1)) ((x + 2) * (2 * x + 3)) = Nat.gcd (x * (2 * x + 1)) 6 := by
      rw [show (x + 2) * (2 * x + 3) = (x + 1) * 6 + x * (2 * x + 1) by ring,
          Nat.gcd_add_self_right,
          Nat.gcd_comm (x * (2 * x + 1)) ((x + 1) * 6),
          h_cop.gcd_mul_left_cancel 6,
          Nat.gcd_comm]
    have h_gcd2 :
        Nat.gcd (x * (x + 1) * (2 * x + 1)) ((x + 1) * (x + 2) * (2 * x + 3)) =
          (x + 1) * Nat.gcd (x * (2 * x + 1)) 6 := by
      rw [show x * (x + 1) * (2 * x + 1) = (x + 1) * (x * (2 * x + 1)) by ring,
          show (x + 1) * (x + 2) * (2 * x + 3) = (x + 1) * ((x + 2) * (2 * x + 3)) by ring,
          Nat.gcd_mul_left, h_gcd1]
    exact ⟨h_poly, h_cop, h_gcd1, h_gcd2⟩
  have h_gcd_3 : ∀ A B G : ℕ, Nat.gcd (Nat.gcd A B) G = Nat.gcd (Nat.gcd A G) (Nat.gcd B G) := by
    intro A B G
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ G) (Nat.gcd_dvd_left A B)) (Nat.gcd_dvd_right _ G))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ G) (Nat.gcd_dvd_right A B)) (Nat.gcd_dvd_right _ G))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left A G))
                     (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left B G)))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right A G))
  have h_gcd_res : ∀ A B C G : ℕ,
      Nat.gcd A G = Nat.gcd C G → Nat.gcd B G = Nat.gcd C G →
      Nat.gcd (Nat.gcd A B) G = Nat.gcd C G := by
    intro A B C G hA hB
    rw [h_gcd_3 A B G, hA, hB, Nat.gcd_self]
  have h_gcd_same : ∀ A G : ℕ, Nat.gcd A (Nat.gcd A G) = Nat.gcd A G := by
    intro A G; rw [← Nat.gcd_assoc A A G, Nat.gcd_self]
  have h_gcd_pair1 : ∀ A B C G : ℕ, Nat.gcd A B = C → Nat.gcd A (Nat.gcd B G) = Nat.gcd C G := by
    intro A B C G hAB; rw [← Nat.gcd_assoc A B G, hAB]
  have h_gcd_pair2 : ∀ A B C G : ℕ, Nat.gcd A B = C → Nat.gcd B (Nat.gcd A G) = Nat.gcd C G := by
    intro A B C G hAB; rw [← Nat.gcd_assoc B A G, Nat.gcd_comm B A, hAB]
  refine ⟨⟨h_adj_formI, ⟨⟨?_, ?_⟩, ⟨?_, fun hkc => ?_⟩⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, fun hkc => ?_⟩⟩⟩
  · -- 2.1.1. U anti-diagonal resonant shifts: K = t_a + 1 (G₀₁) and K = t_a - 1 (G₁₀)
    refine ⟨?_, fun hta => ?_⟩
    · have h01 :
          Nat.gcd ((p + (t_a + 1)) * (p + ((t_a + 1) + 1)) * (2 * (p + (t_a + 1)) + 1)) G₀₁ =
            Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) G₀₁ := by
        have h := (h_324 (t_a + 1)).1.1.1.2.1
        rwa [show (t_a + 1) + 1 = t_a + 2 by ring,
             show 2 * (t_a + 1) + 1 = 2 * t_a + 3 by ring] at h
      exact h_gcd_res _ _ _ G₀₁ h_317_G01.1.1 h01
    · have h10 :
          Nat.gcd ((p + (t_a - 1)) * (p + t_a) * (2 * (p + (t_a - 1)) + 1)) G₁₀ =
            Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) G₁₀ := by
        have h := (h_324 (t_a - 1)).1.1.1.2.2.1
        rwa [show (t_a - 1) + 1 = t_a by omega,
             show (t_a - 1) + 2 = t_a + 1 by omega,
             show 2 * (t_a - 1) + 3 = 2 * t_a + 1 by omega] at h
      rw [show (t_a - 1) + 1 = t_a by omega]
      exact h_gcd_res _ _ _ G₁₀ h_317_G10.1.1 h10
  · -- 2.1.2. Ū anti-diagonal resonant shifts: K = tbar_a - 1 (G₀₁) and K = tbar_a + 1 (G₁₀)
    refine ⟨?_, ?_⟩
    · have h01 :
          Nat.gcd (((p - (tbar_a - 1)) + ((tbar_a - 1) - p)) * ((p - tbar_a) + (tbar_a - p)) *
            ((2 * p - (2 * (tbar_a - 1) + 1)) + ((2 * (tbar_a - 1) + 1) - 2 * p))) G₀₁ =
            Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) G₀₁ := by
        rcases le_or_gt 2 tbar_a with htbar2 | htbar1
        · have h := (h_324 (tbar_a - 2)).1.2.1.2.1
          rw [show 2 * (tbar_a - 1) + 1 = 2 * tbar_a - 1 by omega]
          rwa [show (tbar_a - 2) + 1 = tbar_a - 1 by omega,
               show (tbar_a - 2) + 2 = tbar_a by omega,
               show 2 * (tbar_a - 2) + 3 = 2 * tbar_a - 1 by omega] at h
        · have htbar_eq : tbar_a = 1 := by omega
          rw [htbar_eq,
              show 1 - 1 = 0 by rfl,
              show (p - 0) + (0 - p) = p by omega,
              show (p - 1) + (1 - p) = p - 1 by omega,
              show (2 * p - (2 * 0 + 1)) + ((2 * 0 + 1) - 2 * p) = 2 * p - 1 by omega,
              show 0 * 1 * (2 * 1 - 1) = 0 by rfl,
              Nat.gcd_zero_left]
          exact Nat.gcd_eq_right (dvd_trans (Nat.gcd_dvd_left p (q + 1))
            (dvd_trans (dvd_mul_right p (p - 1)) (dvd_mul_right _ (2 * p - 1))))
      exact h_gcd_res _ _ _ G₀₁ h_317_G01.2.1.1 h01
    · exact h_gcd_res _ _ _ G₁₀ h_317_G10.2.1.1 (h_324 tbar_a).1.2.1.2.2.1
  · -- 2.2.1. W anti-diagonal resonant shifts: K = u_c + 1 (G₁₀) and K = u_c - 1 (G₀₁)
    refine ⟨?_, fun huc => ?_⟩
    · have h10 :
          Nat.gcd (((q - (u_c + 1)) + ((u_c + 1) - q)) * ((q - ((u_c + 1) + 1)) + (((u_c + 1) + 1) - q)) *
            ((2 * q - (2 * (u_c + 1) + 1)) + ((2 * (u_c + 1) + 1) - 2 * q))) G₁₀ =
            Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) G₁₀ := by
        have h := (h_324 (u_c + 1)).2.1.1.2.2.1
        rwa [show (u_c + 1) + 1 = u_c + 2 by ring,
             show 2 * (u_c + 1) + 1 = 2 * u_c + 3 by ring] at h
      exact h_gcd_res _ _ _ G₁₀ h_317_G10.2.2.1.1 h10
    · have h01 :
          Nat.gcd (((q - (u_c - 1)) + ((u_c - 1) - q)) * ((q - u_c) + (u_c - q)) *
            ((2 * q - (2 * (u_c - 1) + 1)) + ((2 * (u_c - 1) + 1) - 2 * q))) G₀₁ =
            Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) G₀₁ := by
        have h := (h_324 (u_c - 1)).2.1.1.2.1
        rwa [show (u_c - 1) + 1 = u_c by omega,
             show (u_c - 1) + 2 = u_c + 1 by omega,
             show 2 * (u_c - 1) + 3 = 2 * u_c + 1 by omega] at h
      rw [show (u_c - 1) + 1 = u_c by omega]
      exact h_gcd_res _ _ _ G₀₁ h_317_G01.2.2.1.1 h01
  · -- 2.2.2. W̄ anti-diagonal resonant shifts: K = r_c - 1 (G₁₀) and K = r_c + 1 (G₀₁) under 1 ≤ k_c
    refine ⟨?_, ?_⟩
    · have h10 :
          Nat.gcd ((q + (r_c - 1)) * (q + r_c) * (2 * (q + (r_c - 1)) + 1)) G₁₀ =
            Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) G₁₀ := by
        rcases le_or_gt 2 r_c with hrc2 | hrc1
        · have h := (h_324 (r_c - 2)).2.2.1.2.2.1
          rwa [show (r_c - 2) + 1 = r_c - 1 by omega,
               show (r_c - 2) + 2 = r_c by omega,
               show 2 * (r_c - 2) + 3 = 2 * r_c - 1 by omega] at h
        · have hrc_eq : r_c = 1 := by omega
          rw [hrc_eq,
              show 1 - 1 = 0 by rfl,
              show q + 0 = q by ring,
              show 0 * 1 * (2 * 1 - 1) = 0 by rfl,
              Nat.gcd_zero_left]
          exact Nat.gcd_eq_right (dvd_trans (Nat.gcd_dvd_right (p - 1) q)
            (dvd_trans (dvd_mul_right q (q + 1)) (dvd_mul_right _ (2 * q + 1))))
      exact h_gcd_res _ _ _ G₁₀ (h_317_G10.2.2.2.2 hkc) h10
    · exact h_gcd_res _ _ _ G₀₁ (h_317_G01.2.2.2.2 hkc) (h_324 r_c).2.2.1.2.1
  · -- 3.1.1. Complete G_tot decomposition at K = t_a for U
    rw [(h_325.1 t_a).1.1,
        h_gcd_same (t_a * (t_a + 1) * (2 * t_a + 1)) G₀₀,
        h_gcd_pair2 _ _ _ G₀₁ (h_adj_formI t_a).2.2.2,
        h_gcd_pair1 _ _ _ G₁₀ (h_adj_formI t_a).2.2.2,
        h_gcd_same ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) G₂₂]
  · -- 3.1.2. Complete G_tot decomposition at K = tbar_a for Ū
    have h := (h_325.1 (tbar_a - 1)).1.2
    rw [show (tbar_a - 1) + 1 = tbar_a by omega,
        show (tbar_a - 1) + 2 = tbar_a + 1 by omega,
        show 2 * (tbar_a - 1) + 3 = 2 * tbar_a + 1 by omega,
        show 2 * (tbar_a - 1) + 1 = 2 * tbar_a - 1 by omega] at h
    have h_adj_tbar :
        Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) =
          tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6 := by
      have hadj := (h_adj_formI (tbar_a - 1)).2.2.2
      rwa [show (tbar_a - 1) + 1 = tbar_a by omega,
           show (tbar_a - 1) + 2 = tbar_a + 1 by omega,
           show 2 * (tbar_a - 1) + 1 = 2 * tbar_a - 1 by omega,
           show 2 * (tbar_a - 1) + 3 = 2 * tbar_a + 1 by omega] at hadj
    rw [h,
        h_gcd_same (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) G₀₀,
        h_gcd_pair1 _ _ _ G₀₁ h_adj_tbar,
        h_gcd_pair2 _ _ _ G₁₀ h_adj_tbar,
        h_gcd_same (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) G₂₂]
  · -- 3.2.1. Complete G_tot decomposition at K = u_c for W
    rw [(h_325.1 u_c).2.1,
        h_gcd_same (u_c * (u_c + 1) * (2 * u_c + 1)) G₀₀,
        h_gcd_pair1 _ _ _ G₀₁ (h_adj_formI u_c).2.2.2,
        h_gcd_pair2 _ _ _ G₁₀ (h_adj_formI u_c).2.2.2,
        h_gcd_same ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) G₂₂]
  · -- 3.2.2. Complete G_tot decomposition at K = r_c for W̄ under 1 ≤ k_c
    have h := (h_325.1 (r_c - 1)).2.2 hkc
    rw [show (r_c - 1) + 1 = r_c by omega,
        show (r_c - 1) + 2 = r_c + 1 by omega,
        show 2 * (r_c - 1) + 3 = 2 * r_c + 1 by omega,
        show 2 * (r_c - 1) + 1 = 2 * r_c - 1 by omega] at h
    have h_adj_rc :
        Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (r_c * (r_c + 1) * (2 * r_c + 1)) =
          r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6 := by
      have hadj := (h_adj_formI (r_c - 1)).2.2.2
      rwa [show (r_c - 1) + 1 = r_c by omega,
           show (r_c - 1) + 2 = r_c + 1 by omega,
           show 2 * (r_c - 1) + 1 = 2 * r_c - 1 by omega,
           show 2 * (r_c - 1) + 3 = 2 * r_c + 1 by omega] at hadj
    rw [h,
        h_gcd_same (r_c * (r_c + 1) * (2 * r_c + 1)) G₀₀,
        h_gcd_pair2 _ _ _ G₀₁ h_adj_rc,
        h_gcd_pair1 _ _ _ G₁₀ h_adj_rc,
        h_gcd_same (r_c * (2 * r_c - 1) * (2 * r_c + 1)) G₂₂]

/-- **Three-Layer Form I Modulo-6 Exact Divisibility Dichotomy and Complete 12-Factor
Resonant-Window Multiplicative GCD Decomposition Theorem (Theorem 327)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Form I Modulo-6 Exact Divisibility and Coprime-Factorization Principle**:
   For every $x, G \in \mathbb{N}$:
   - $6 \mid x(x + 1)(2x + 1)$,
   - $\gcd(x + 1, \gcd(x(2x + 1), 6)) = 1$,
   - $\gcd(x + 1, 6) \cdot \gcd(x(2x + 1), 6) = 6$,
   - $\gcd((x + 1) \cdot \gcd(x(2x + 1), 6), G)
     = \gcd(x + 1, G) \cdot \gcd(x, \gcd(6, G)) \cdot \gcd(2x + 1, \gcd(6, G))$.
2. **Atomic Three-Fold Anti-Diagonal Resonant-Shift Decompositions on $G_{01}$ and $G_{10}$**:
   At each resonant shift $K \in \{t_a, \bar{t}_a, u_c, r_c\}$, the anti-diagonal global-remainder
   GCDs on $G_{01} = \gcd(p, q + 1)$ and $G_{10} = \gcd(p - 1, q)$ split into three pairwise-coprime
   atomic factors where the middle shift factor ($t_a + 1, \bar{t}_a, u_c + 1, r_c$) acts on the
   full remainder $G_{ij}$ and the outer factors act only on $\gcd(6, G_{ij})$.
3. **Complete 12-Factor Atomic Resonant-Window Multiplicative GCD Decomposition against $G_{\text{tot}}$**:
   At the resonant shifts $K \in \{t_a, \bar{t}_a, u_c, r_c\}$, the nine-fold full consecutive-window
   GCD against $G_{\text{tot}} = G_{00} G_{01} G_{10} G_{22}$ decomposes completely into the product
   of 12 atomic remainder GCD factors across $G_{00}, G_{01}, G_{10}, G_{22}$. -/
theorem three_layer_form_one_mod_six_dichotomy_and_twelvefold_resonant_window_gcds_of_lt_Q₃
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
    q = c * d →
    -- 1. Universal Form I modulo-6 exact divisibility and coprime-factorization principle
    ((∀ x G : ℕ,
        6 ∣ x * (x + 1) * (2 * x + 1) ∧
        Nat.Coprime (x + 1) (Nat.gcd (x * (2 * x + 1)) 6) ∧
        Nat.gcd (x + 1) 6 * Nat.gcd (x * (2 * x + 1)) 6 = 6 ∧
        Nat.gcd ((x + 1) * Nat.gcd (x * (2 * x + 1)) 6) G =
          Nat.gcd (x + 1) G * Nat.gcd x (Nat.gcd 6 G) * Nat.gcd (2 * x + 1) (Nat.gcd 6 G)) ∧
     -- 2. Atomic 3-fold anti-diagonal resonant-shift decompositions on G₀₁ and G₁₀
     (((Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₀₁ =
          Nat.gcd (t_a + 1) G₀₁ * Nat.gcd t_a (Nat.gcd 6 G₀₁) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₀₁) ∧
        Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₁₀ =
          Nat.gcd (t_a + 1) G₁₀ * Nat.gcd t_a (Nat.gcd 6 G₁₀) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₁₀)) ∧
       (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₀₁ =
          Nat.gcd tbar_a G₀₁ * Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₀₁) ∧
        Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₁₀ =
          Nat.gcd tbar_a G₁₀ * Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₁₀))) ∧
      ((Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₀₁ =
          Nat.gcd (u_c + 1) G₀₁ * Nat.gcd u_c (Nat.gcd 6 G₀₁) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₀₁) ∧
        Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₁₀ =
          Nat.gcd (u_c + 1) G₁₀ * Nat.gcd u_c (Nat.gcd 6 G₁₀) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₁₀)) ∧
       (Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₀₁ =
          Nat.gcd r_c G₀₁ * Nat.gcd (r_c - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₀₁) ∧
        Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₁₀ =
          Nat.gcd r_c G₁₀ * Nat.gcd (r_c - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₁₀))))) ∧
    -- 3. Complete 12-factor atomic resonant-window multiplicative GCD decompositions against G_tot
    ((Nat.gcd (Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1))
        ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1))) G_tot =
        (Nat.gcd t_a G₀₀ * Nat.gcd (t_a + 1) G₀₀ * Nat.gcd (2 * t_a + 1) G₀₀) *
        (Nat.gcd (t_a + 1) G₀₁ * Nat.gcd t_a (Nat.gcd 6 G₀₁) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₀₁)) *
        (Nat.gcd (t_a + 1) G₁₀ * Nat.gcd t_a (Nat.gcd 6 G₁₀) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₁₀)) *
        (Nat.gcd (t_a + 1) G₂₂ * Nat.gcd (2 * t_a + 1) G₂₂ * Nat.gcd (2 * t_a + 3) G₂₂) ∧
      Nat.gcd (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
        (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
          ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p)))) G_tot =
        (Nat.gcd tbar_a G₀₀ * Nat.gcd (tbar_a + 1) G₀₀ * Nat.gcd (2 * tbar_a + 1) G₀₀) *
        (Nat.gcd tbar_a G₀₁ * Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₀₁)) *
        (Nat.gcd tbar_a G₁₀ * Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₁₀)) *
        (Nat.gcd tbar_a G₂₂ * Nat.gcd (2 * tbar_a - 1) G₂₂ * Nat.gcd (2 * tbar_a + 1) G₂₂)) ∧
     (Nat.gcd (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
        (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
          ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q)))) G_tot =
        (Nat.gcd u_c G₀₀ * Nat.gcd (u_c + 1) G₀₀ * Nat.gcd (2 * u_c + 1) G₀₀) *
        (Nat.gcd (u_c + 1) G₀₁ * Nat.gcd u_c (Nat.gcd 6 G₀₁) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₀₁)) *
        (Nat.gcd (u_c + 1) G₁₀ * Nat.gcd u_c (Nat.gcd 6 G₁₀) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₁₀)) *
        (Nat.gcd (u_c + 1) G₂₂ * Nat.gcd (2 * u_c + 1) G₂₂ * Nat.gcd (2 * u_c + 3) G₂₂) ∧
      (1 ≤ k_c →
        Nat.gcd (Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1))
          ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1))) G_tot =
          (Nat.gcd r_c G₀₀ * Nat.gcd (r_c + 1) G₀₀ * Nat.gcd (2 * r_c + 1) G₀₀) *
          (Nat.gcd r_c G₀₁ * Nat.gcd (r_c - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₀₁)) *
          (Nat.gcd r_c G₁₀ * Nat.gcd (r_c - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₁₀)) *
          (Nat.gcd r_c G₂₂ * Nat.gcd (2 * r_c - 1) G₂₂ * Nat.gcd (2 * r_c + 1) G₂₂)))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formI := h_317.1.2.1
  have h_formII := h_317.1.2.2
  clear h_317
  have h_326 := three_layer_adjacent_form_one_and_complete_resonant_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_adj_formI := h_326.1.1
  have h_326_Gtot := h_326.2
  clear h_326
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
  -- 1. Universal Form I modulo-6 exact divisibility and coprime-factorization principle
  have h_mod6_formI : ∀ x G : ℕ,
      6 ∣ x * (x + 1) * (2 * x + 1) ∧
      Nat.Coprime (x + 1) (Nat.gcd (x * (2 * x + 1)) 6) ∧
      Nat.gcd (x + 1) 6 * Nat.gcd (x * (2 * x + 1)) 6 = 6 ∧
      Nat.gcd ((x + 1) * Nat.gcd (x * (2 * x + 1)) 6) G =
        Nat.gcd (x + 1) G * Nat.gcd x (Nat.gcd 6 G) * Nat.gcd (2 * x + 1) (Nat.gcd 6 G) := by
    intro x G
    have h_dvd6 : 6 ∣ x * (x + 1) * (2 * x + 1) := by
      apply Nat.dvd_of_mod_eq_zero
      have hx6 : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
      rw [Nat.mul_mod, Nat.mul_mod x (x + 1), Nat.add_mod x 1, Nat.add_mod (2 * x) 1, Nat.mul_mod 2 x]
      rcases hx6 with h | h | h | h | h | h <;> rw [h]
    have h_cop_x1 : Nat.Coprime (x + 1) (x * (2 * x + 1)) := (h_adj_formI x).2.1
    have h_cop_mod6 : Nat.Coprime (x + 1) (Nat.gcd (x * (2 * x + 1)) 6) :=
      h_cop_x1.coprime_dvd_right (Nat.gcd_dvd_left (x * (2 * x + 1)) 6)
    have h_prod_eq_6 : Nat.gcd (x + 1) 6 * Nat.gcd (x * (2 * x + 1)) 6 = 6 := by
      rw [← h_gcd_mul_left (x + 1) (x * (2 * x + 1)) 6 h_cop_x1,
          show (x + 1) * (x * (2 * x + 1)) = x * (x + 1) * (2 * x + 1) by ring]
      exact Nat.gcd_eq_right h_dvd6
    have hc_x : Nat.Coprime x (2 * x + 1) := by
      rw [show 2 * x + 1 = 1 + 2 * x by ring, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right x
    have h_decomp : Nat.gcd ((x + 1) * Nat.gcd (x * (2 * x + 1)) 6) G =
        Nat.gcd (x + 1) G * Nat.gcd x (Nat.gcd 6 G) * Nat.gcd (2 * x + 1) (Nat.gcd 6 G) := by
      rw [h_gcd_mul_left (x + 1) (Nat.gcd (x * (2 * x + 1)) 6) G h_cop_mod6,
          Nat.gcd_assoc (x * (2 * x + 1)) 6 G,
          h_gcd_mul_left x (2 * x + 1) (Nat.gcd 6 G) hc_x,
          ← mul_assoc]
    exact ⟨h_dvd6, h_cop_mod6, h_prod_eq_6, h_decomp⟩
  -- Helper for x = M - 1 when 1 ≤ M
  have h_mod6_sub1 : ∀ M G : ℕ, 1 ≤ M →
      Nat.gcd (M * Nat.gcd ((M - 1) * (2 * M - 1)) 6) G =
        Nat.gcd M G * Nat.gcd (M - 1) (Nat.gcd 6 G) * Nat.gcd (2 * M - 1) (Nat.gcd 6 G) := by
    intro M G hM
    have h := (h_mod6_formI (M - 1) G).2.2.2
    rwa [show (M - 1) + 1 = M by omega,
         show 2 * (M - 1) + 1 = 2 * M - 1 by omega] at h
  have h_formII_add1 : ∀ x G : ℕ,
      Nat.gcd ((x + 1) * (2 * x + 1) * (2 * x + 3)) G =
        Nat.gcd (x + 1) G * Nat.gcd (2 * x + 1) G * Nat.gcd (2 * x + 3) G := by
    intro x G
    have h := (h_formII (x + 1) G (by omega)).1
    rwa [show 2 * (x + 1) - 1 = 2 * x + 1 by omega,
         show 2 * (x + 1) + 1 = 2 * x + 3 by ring] at h
  refine ⟨⟨h_mod6_formI, ⟨⟨⟨(h_mod6_formI t_a G₀₁).2.2.2, (h_mod6_formI t_a G₁₀).2.2.2⟩,
    ⟨h_mod6_sub1 tbar_a G₀₁ htbar_pos, h_mod6_sub1 tbar_a G₁₀ htbar_pos⟩⟩,
    ⟨⟨(h_mod6_formI u_c G₀₁).2.2.2, (h_mod6_formI u_c G₁₀).2.2.2⟩,
    ⟨h_mod6_sub1 r_c G₀₁ hr_pos, h_mod6_sub1 r_c G₁₀ hr_pos⟩⟩⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, fun hkc => ?_⟩⟩⟩
  · -- 3.1.1. Complete 12-factor G_tot decomposition at K = t_a for U
    rw [h_326_Gtot.1.1,
        (h_formI t_a G₀₀).1,
        (h_mod6_formI t_a G₀₁).2.2.2,
        (h_mod6_formI t_a G₁₀).2.2.2,
        h_formII_add1 t_a G₂₂]
  · -- 3.1.2. Complete 12-factor G_tot decomposition at K = tbar_a for Ū
    rw [h_326_Gtot.1.2,
        (h_formI tbar_a G₀₀).1,
        h_mod6_sub1 tbar_a G₀₁ htbar_pos,
        h_mod6_sub1 tbar_a G₁₀ htbar_pos,
        (h_formII tbar_a G₂₂ htbar_pos).1]
  · -- 3.2.1. Complete 12-factor G_tot decomposition at K = u_c for W
    rw [h_326_Gtot.2.1,
        (h_formI u_c G₀₀).1,
        (h_mod6_formI u_c G₀₁).2.2.2,
        (h_mod6_formI u_c G₁₀).2.2.2,
        h_formII_add1 u_c G₂₂]
  · -- 3.2.2. Complete 12-factor G_tot decomposition at K = r_c for W̄ under 1 ≤ k_c
    rw [h_326_Gtot.2.2 hkc,
        (h_formI r_c G₀₀).1,
        h_mod6_sub1 r_c G₀₁ hr_pos,
        h_mod6_sub1 r_c G₁₀ hr_pos,
        (h_formII r_c G₂₂ hr_pos).1]

/-- **Three-Layer Complementary Remainder Reflection and Middle-Shift $G_{\text{tot}}$-Factored
Resonant-Window GCD Decomposition Theorem (Theorem 328)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Complementary Form I Reflection Principle**:
   For any $x, y, M \in \mathbb{N}$ with $1 \le y$ and $x + y = M$:
   - $(x + 1) + (y - 1) = M$ and $(2x + 1) + (2y - 1) = 2M$,
   - $\gcd(x, y) = \gcd(x, M) = \gcd(y, M)$,
   - $\gcd(x + 1, y - 1) = \gcd(x + 1, M) = \gcd(y - 1, M)$,
   - $\gcd(2x + 1, 2y - 1) = \gcd(2x + 1, M) = \gcd(2y - 1, M)$,
   - $\gcd(x(x + 1)(2x + 1), M) = \gcd((y - 1)y(2y - 1), M)
     = \gcd(x, y) \cdot \gcd(x + 1, y - 1) \cdot \gcd(2x + 1, 2y - 1)$.
2. **Primal ($t_a + \bar{t}_a = b$) and Floor ($u_c + r_c = d$) Complementary Form I Reflections**:
   The complementary remainder triples $(t_a, t_a + 1, 2 t_a + 1)$ and $(\bar{t}_a - 1, \bar{t}_a, 2 \bar{t}_a - 1)$
   are exact reflections under $x \mapsto b - x$, and $(u_c, u_c + 1, 2 u_c + 1)$ and
   $(r_c - 1, r_c, 2 r_c - 1)$ are exact reflections under $x \mapsto d - x$.
3. **Middle-Shift $G_{\text{tot}}$-Factored Resonant-Window Multiplicative GCD Decompositions**:
   At the resonant shifts $K \in \{t_a, \bar{t}_a, u_c, r_c\}$, the four middle-shift factors
   across $G_{00}, G_{01}, G_{10}, G_{22}$ recombine into the full global-remainder GCD
   $\gcd(t_a + 1, G_{\text{tot}})$, $\gcd(\bar{t}_a, G_{\text{tot}})$, $\gcd(u_c + 1, G_{\text{tot}})$,
   and $\gcd(r_c, G_{\text{tot}})$. -/
theorem three_layer_complementary_remainder_reflection_and_middle_shift_gcds_of_lt_Q₃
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
    q = c * d →
    -- 1. Universal complementary Form I reflection principle
    ((∀ x y M : ℕ, 1 ≤ y → x + y = M →
        ((x + 1) + (y - 1) = M ∧ (2 * x + 1) + (2 * y - 1) = 2 * M) ∧
        (Nat.gcd x y = Nat.gcd x M ∧ Nat.gcd x M = Nat.gcd y M) ∧
        (Nat.gcd (x + 1) (y - 1) = Nat.gcd (x + 1) M ∧ Nat.gcd (x + 1) M = Nat.gcd (y - 1) M) ∧
        (Nat.gcd (2 * x + 1) (2 * y - 1) = Nat.gcd (2 * x + 1) M ∧
         Nat.gcd (2 * x + 1) M = Nat.gcd (2 * y - 1) M) ∧
        (Nat.gcd (x * (x + 1) * (2 * x + 1)) M =
           Nat.gcd x y * Nat.gcd (x + 1) (y - 1) * Nat.gcd (2 * x + 1) (2 * y - 1) ∧
         Nat.gcd ((y - 1) * y * (2 * y - 1)) M =
           Nat.gcd x y * Nat.gcd (x + 1) (y - 1) * Nat.gcd (2 * x + 1) (2 * y - 1))) ∧
     -- 2. Primal (t_a + tbar_a = b) and floor (u_c + r_c = d) complementary Form I reflections
     ((((t_a + 1) + (tbar_a - 1) = b ∧ (2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b) ∧
       (Nat.gcd t_a tbar_a = Nat.gcd t_a b ∧ Nat.gcd t_a b = Nat.gcd tbar_a b) ∧
       (Nat.gcd (t_a + 1) (tbar_a - 1) = Nat.gcd (t_a + 1) b ∧
        Nat.gcd (t_a + 1) b = Nat.gcd (tbar_a - 1) b) ∧
       (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) = Nat.gcd (2 * t_a + 1) b ∧
        Nat.gcd (2 * t_a + 1) b = Nat.gcd (2 * tbar_a - 1) b) ∧
       (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) b =
          Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (tbar_a - 1) * Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) ∧
        Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) b =
          Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (tbar_a - 1) * Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1))) ∧
      (((u_c + 1) + (r_c - 1) = d ∧ (2 * u_c + 1) + (2 * r_c - 1) = 2 * d) ∧
       (Nat.gcd u_c r_c = Nat.gcd u_c d ∧ Nat.gcd u_c d = Nat.gcd r_c d) ∧
       (Nat.gcd (u_c + 1) (r_c - 1) = Nat.gcd (u_c + 1) d ∧
        Nat.gcd (u_c + 1) d = Nat.gcd (r_c - 1) d) ∧
       (Nat.gcd (2 * u_c + 1) (2 * r_c - 1) = Nat.gcd (2 * u_c + 1) d ∧
        Nat.gcd (2 * u_c + 1) d = Nat.gcd (2 * r_c - 1) d) ∧
       (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) d =
          Nat.gcd u_c r_c * Nat.gcd (u_c + 1) (r_c - 1) * Nat.gcd (2 * u_c + 1) (2 * r_c - 1) ∧
        Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) d =
          Nat.gcd u_c r_c * Nat.gcd (u_c + 1) (r_c - 1) * Nat.gcd (2 * u_c + 1) (2 * r_c - 1))))) ∧
    -- 3. Middle-shift G_tot-factored resonant-window multiplicative GCD decompositions
    ((Nat.gcd (Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1))
        ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1))) G_tot =
        Nat.gcd (t_a + 1) G_tot *
        (Nat.gcd t_a G₀₀ * Nat.gcd (2 * t_a + 1) G₀₀) *
        (Nat.gcd t_a (Nat.gcd 6 G₀₁) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₀₁)) *
        (Nat.gcd t_a (Nat.gcd 6 G₁₀) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₁₀)) *
        (Nat.gcd (2 * t_a + 1) G₂₂ * Nat.gcd (2 * t_a + 3) G₂₂) ∧
      Nat.gcd (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
        (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
          ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p)))) G_tot =
        Nat.gcd tbar_a G_tot *
        (Nat.gcd (tbar_a + 1) G₀₀ * Nat.gcd (2 * tbar_a + 1) G₀₀) *
        (Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₀₁)) *
        (Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₁₀)) *
        (Nat.gcd (2 * tbar_a - 1) G₂₂ * Nat.gcd (2 * tbar_a + 1) G₂₂)) ∧
     (Nat.gcd (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
        (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
          ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q)))) G_tot =
        Nat.gcd (u_c + 1) G_tot *
        (Nat.gcd u_c G₀₀ * Nat.gcd (2 * u_c + 1) G₀₀) *
        (Nat.gcd u_c (Nat.gcd 6 G₀₁) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₀₁)) *
        (Nat.gcd u_c (Nat.gcd 6 G₁₀) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₁₀)) *
        (Nat.gcd (2 * u_c + 1) G₂₂ * Nat.gcd (2 * u_c + 3) G₂₂) ∧
      (1 ≤ k_c →
        Nat.gcd (Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1))
          ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1))) G_tot =
          Nat.gcd r_c G_tot *
          (Nat.gcd (r_c + 1) G₀₀ * Nat.gcd (2 * r_c + 1) G₀₀) *
          (Nat.gcd (r_c - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₀₁)) *
          (Nat.gcd (r_c - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₁₀)) *
          (Nat.gcd (2 * r_c - 1) G₂₂ * Nat.gcd (2 * r_c + 1) G₂₂)))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have ht_sum : t_a + tbar_a = b := h_diag.1.1.1
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hur_sum : u_c + r_c = d := (add_comm u_c r_c).trans h_diag.1.2.1
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul4 := h_317.1.1
  have h_formI := h_317.1.2.1
  clear h_317
  have h_327 := three_layer_form_one_mod_six_dichotomy_and_twelvefold_resonant_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_327_Gtot := h_327.2
  clear h_327
  have h_gcd_two_mul : ∀ A M : ℕ, Nat.Coprime A 2 → Nat.gcd A (2 * M) = Nat.gcd A M := by
    intro A M hcop
    apply Nat.dvd_antisymm
    · have h_cop_g : Nat.Coprime (Nat.gcd A (2 * M)) 2 :=
        hcop.coprime_dvd_left (Nat.gcd_dvd_left A (2 * M))
      exact Nat.dvd_gcd (Nat.gcd_dvd_left A (2 * M))
        (h_cop_g.dvd_of_dvd_mul_left (Nat.gcd_dvd_right A (2 * M)))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left A M) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right A M) 2)
  -- 1. Universal complementary Form I reflection principle
  have h_refl_formI : ∀ x y M : ℕ, 1 ≤ y → x + y = M →
      ((x + 1) + (y - 1) = M ∧ (2 * x + 1) + (2 * y - 1) = 2 * M) ∧
      (Nat.gcd x y = Nat.gcd x M ∧ Nat.gcd x M = Nat.gcd y M) ∧
      (Nat.gcd (x + 1) (y - 1) = Nat.gcd (x + 1) M ∧ Nat.gcd (x + 1) M = Nat.gcd (y - 1) M) ∧
      (Nat.gcd (2 * x + 1) (2 * y - 1) = Nat.gcd (2 * x + 1) M ∧
       Nat.gcd (2 * x + 1) M = Nat.gcd (2 * y - 1) M) ∧
      (Nat.gcd (x * (x + 1) * (2 * x + 1)) M =
         Nat.gcd x y * Nat.gcd (x + 1) (y - 1) * Nat.gcd (2 * x + 1) (2 * y - 1) ∧
       Nat.gcd ((y - 1) * y * (2 * y - 1)) M =
         Nat.gcd x y * Nat.gcd (x + 1) (y - 1) * Nat.gcd (2 * x + 1) (2 * y - 1)) := by
    intro x y M hy hxy
    have h_add1 : (x + 1) + (y - 1) = M := by omega
    have h_add2 : (2 * x + 1) + (2 * y - 1) = 2 * M := by omega
    have h_g0_1 : Nat.gcd x y = Nat.gcd x M := by
      rw [← hxy, Nat.gcd_self_add_right]
    have h_g0_2 : Nat.gcd x M = Nat.gcd y M := by
      rw [← h_g0_1, Nat.gcd_comm x y, ← hxy, add_comm x y, Nat.gcd_self_add_right]
    have h_g1_1 : Nat.gcd (x + 1) (y - 1) = Nat.gcd (x + 1) M := by
      rw [← h_add1, Nat.gcd_self_add_right]
    have h_g1_2 : Nat.gcd (x + 1) M = Nat.gcd (y - 1) M := by
      rw [← h_g1_1, Nat.gcd_comm (x + 1) (y - 1), ← h_add1, add_comm (x + 1) (y - 1), Nat.gcd_self_add_right]
    have h_cop2_x : Nat.Coprime (2 * x + 1) 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]; omega
    have h_cop2_y : Nat.Coprime (2 * y - 1) 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]; omega
    have h_g2_1 : Nat.gcd (2 * x + 1) (2 * y - 1) = Nat.gcd (2 * x + 1) M := by
      calc Nat.gcd (2 * x + 1) (2 * y - 1)
          = Nat.gcd (2 * x + 1) ((2 * x + 1) + (2 * y - 1)) :=
            (Nat.gcd_self_add_right (2 * x + 1) (2 * y - 1)).symm
        _ = Nat.gcd (2 * x + 1) (2 * M) := by rw [h_add2]
        _ = Nat.gcd (2 * x + 1) M := h_gcd_two_mul (2 * x + 1) M h_cop2_x
    have h_g2_2 : Nat.gcd (2 * x + 1) M = Nat.gcd (2 * y - 1) M := by
      calc Nat.gcd (2 * x + 1) M
          = Nat.gcd (2 * y - 1) (2 * x + 1) := by rw [← h_g2_1, Nat.gcd_comm]
        _ = Nat.gcd (2 * y - 1) ((2 * y - 1) + (2 * x + 1)) :=
            (Nat.gcd_self_add_right (2 * y - 1) (2 * x + 1)).symm
        _ = Nat.gcd (2 * y - 1) (2 * M) := by rw [add_comm (2 * y - 1), h_add2]
        _ = Nat.gcd (2 * y - 1) M := h_gcd_two_mul (2 * y - 1) M h_cop2_y
    have h_tr_x : Nat.gcd (x * (x + 1) * (2 * x + 1)) M =
        Nat.gcd x y * Nat.gcd (x + 1) (y - 1) * Nat.gcd (2 * x + 1) (2 * y - 1) := by
      rw [(h_formI x M).1, h_g0_1, h_g1_1, h_g2_1]
    have h_tr_y : Nat.gcd ((y - 1) * y * (2 * y - 1)) M =
        Nat.gcd x y * Nat.gcd (x + 1) (y - 1) * Nat.gcd (2 * x + 1) (2 * y - 1) := by
      have hf := (h_formI (y - 1) M).1
      rw [show (y - 1) + 1 = y by omega,
          show 2 * (y - 1) + 1 = 2 * y - 1 by omega] at hf
      rw [hf, ← h_g0_2, ← h_g1_2, ← h_g2_2, ← h_g0_1, ← h_g1_1, ← h_g2_1]
      ring
    exact ⟨⟨h_add1, h_add2⟩, ⟨h_g0_1, h_g0_2⟩, ⟨h_g1_1, h_g1_2⟩, ⟨h_g2_1, h_g2_2⟩, ⟨h_tr_x, h_tr_y⟩⟩
  refine ⟨⟨h_refl_formI, ⟨h_refl_formI t_a tbar_a b htbar_pos ht_sum,
    h_refl_formI u_c r_c d hr_pos hur_sum⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, fun hkc => ?_⟩⟩⟩
  · -- 3.1.1. Middle-shift G_tot-factored decomposition at K = t_a for U
    rw [h_327_Gtot.1.1, h_mul4 (t_a + 1)]; ring
  · -- 3.1.2. Middle-shift G_tot-factored decomposition at K = tbar_a for Ū
    rw [h_327_Gtot.1.2, h_mul4 tbar_a]; ring
  · -- 3.2.1. Middle-shift G_tot-factored decomposition at K = u_c for W
    rw [h_327_Gtot.2.1, h_mul4 (u_c + 1)]; ring
  · -- 3.2.2. Middle-shift G_tot-factored decomposition at K = r_c for W̄ under 1 ≤ k_c
    rw [h_327_Gtot.2.2 hkc, h_mul4 r_c]; ring

/-- **Three-Layer Complementary Form II Reflection ($b + 1$, $d + 1$) and Upper Form I
Reflection ($b + 2$, $d + 2$) Theorem (Theorem 329)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Complementary Form II Reflection Principle across $M + 1$**:
   For any $x, y, M \in \mathbb{N}$ with $1 \le y$ and $x + y = M$:
   - $(x + 1) + y = M + 1$, $(2x + 1) + (2y + 1) = 2(M + 1)$, and $(2x + 3) + (2y - 1) = 2(M + 1)$,
   - $\gcd(x + 1, y) = \gcd(x + 1, M + 1) = \gcd(y, M + 1)$,
   - $\gcd(2x + 1, 2y + 1) = \gcd(2x + 1, M + 1) = \gcd(2y + 1, M + 1)$,
   - $\gcd(2x + 3, 2y - 1) = \gcd(2x + 3, M + 1) = \gcd(2y - 1, M + 1)$,
   - $\gcd((x + 1)(2x + 1)(2x + 3), M + 1) = \gcd(y(2y - 1)(2y + 1), M + 1)
     = \gcd(x + 1, y) \cdot \gcd(2x + 1, 2y + 1) \cdot \gcd(2x + 3, 2y - 1)$.
2. **Primal ($b + 1$) and Floor ($d + 1$) Complementary Form II Reflections**:
   The complementary Form II triples $((t_a + 1)(2 t_a + 1)(2 t_a + 3), \bar{t}_a(2 \bar{t}_a - 1)(2 \bar{t}_a + 1))$
   reflect across $b + 1$, and $((u_c + 1)(2 u_c + 1)(2 u_c + 3), r_c(2 r_c - 1)(2 r_c + 1))$ reflect across $d + 1$.
3. **Primal ($b + 2$) and Floor ($d + 2$) Upper Form I Reflections**:
   The upper Form I triples $((t_a + 1)(t_a + 2)(2 t_a + 3), \bar{t}_a(\bar{t}_a + 1)(2 \bar{t}_a + 1))$
   reflect across $b + 2$, and $((u_c + 1)(u_c + 2)(2 u_c + 3), r_c(r_c + 1)(2 r_c + 1))$ reflect across $d + 2$. -/
theorem three_layer_complementary_form_two_and_upper_form_one_reflections_of_lt_Q₃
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
    q = c * d →
    -- 1. Universal complementary Form II reflection principle across M + 1
    ((∀ x y M : ℕ, 1 ≤ y → x + y = M →
        ((x + 1) + y = M + 1 ∧ (2 * x + 1) + (2 * y + 1) = 2 * (M + 1) ∧
         (2 * x + 3) + (2 * y - 1) = 2 * (M + 1)) ∧
        (Nat.gcd (x + 1) y = Nat.gcd (x + 1) (M + 1) ∧
         Nat.gcd (x + 1) (M + 1) = Nat.gcd y (M + 1)) ∧
        (Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (M + 1) ∧
         Nat.gcd (2 * x + 1) (M + 1) = Nat.gcd (2 * y + 1) (M + 1)) ∧
        (Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * x + 3) (M + 1) ∧
         Nat.gcd (2 * x + 3) (M + 1) = Nat.gcd (2 * y - 1) (M + 1)) ∧
        (Nat.gcd ((x + 1) * (2 * x + 1) * (2 * x + 3)) (M + 1) =
           Nat.gcd (x + 1) y * Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) ∧
         Nat.gcd (y * (2 * y - 1) * (2 * y + 1)) (M + 1) =
           Nat.gcd (x + 1) y * Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1))) ∧
     -- 2. Primal (b + 1) and floor (d + 1) complementary Form II reflections
     ((((t_a + 1) + tbar_a = b + 1 ∧ (2 * t_a + 1) + (2 * tbar_a + 1) = 2 * (b + 1) ∧
        (2 * t_a + 3) + (2 * tbar_a - 1) = 2 * (b + 1)) ∧
       (Nat.gcd (t_a + 1) tbar_a = Nat.gcd (t_a + 1) (b + 1) ∧
        Nat.gcd (t_a + 1) (b + 1) = Nat.gcd tbar_a (b + 1)) ∧
       (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1) = Nat.gcd (2 * t_a + 1) (b + 1) ∧
        Nat.gcd (2 * t_a + 1) (b + 1) = Nat.gcd (2 * tbar_a + 1) (b + 1)) ∧
       (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1) = Nat.gcd (2 * t_a + 3) (b + 1) ∧
        Nat.gcd (2 * t_a + 3) (b + 1) = Nat.gcd (2 * tbar_a - 1) (b + 1)) ∧
       (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (b + 1) =
          Nat.gcd (t_a + 1) tbar_a * Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1) * Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1) ∧
        Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (b + 1) =
          Nat.gcd (t_a + 1) tbar_a * Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1) * Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1))) ∧
      (((u_c + 1) + r_c = d + 1 ∧ (2 * u_c + 1) + (2 * r_c + 1) = 2 * (d + 1) ∧
        (2 * u_c + 3) + (2 * r_c - 1) = 2 * (d + 1)) ∧
       (Nat.gcd (u_c + 1) r_c = Nat.gcd (u_c + 1) (d + 1) ∧
        Nat.gcd (u_c + 1) (d + 1) = Nat.gcd r_c (d + 1)) ∧
       (Nat.gcd (2 * u_c + 1) (2 * r_c + 1) = Nat.gcd (2 * u_c + 1) (d + 1) ∧
        Nat.gcd (2 * u_c + 1) (d + 1) = Nat.gcd (2 * r_c + 1) (d + 1)) ∧
       (Nat.gcd (2 * u_c + 3) (2 * r_c - 1) = Nat.gcd (2 * u_c + 3) (d + 1) ∧
        Nat.gcd (2 * u_c + 3) (d + 1) = Nat.gcd (2 * r_c - 1) (d + 1)) ∧
       (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (d + 1) =
          Nat.gcd (u_c + 1) r_c * Nat.gcd (2 * u_c + 1) (2 * r_c + 1) * Nat.gcd (2 * u_c + 3) (2 * r_c - 1) ∧
        Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (d + 1) =
          Nat.gcd (u_c + 1) r_c * Nat.gcd (2 * u_c + 1) (2 * r_c + 1) * Nat.gcd (2 * u_c + 3) (2 * r_c - 1))))) ∧
    -- 3. Primal (b + 2) and floor (d + 2) upper Form I reflections
    ((((t_a + 2) + tbar_a = b + 2 ∧ (2 * t_a + 3) + (2 * tbar_a + 1) = 2 * (b + 2)) ∧
      (Nat.gcd (t_a + 1) (tbar_a + 1) = Nat.gcd (t_a + 1) (b + 2) ∧
       Nat.gcd (t_a + 1) (b + 2) = Nat.gcd (tbar_a + 1) (b + 2)) ∧
      (Nat.gcd (t_a + 2) tbar_a = Nat.gcd (t_a + 2) (b + 2) ∧
       Nat.gcd (t_a + 2) (b + 2) = Nat.gcd tbar_a (b + 2)) ∧
      (Nat.gcd (2 * t_a + 3) (2 * tbar_a + 1) = Nat.gcd (2 * t_a + 3) (b + 2) ∧
       Nat.gcd (2 * t_a + 3) (b + 2) = Nat.gcd (2 * tbar_a + 1) (b + 2)) ∧
      (Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) (b + 2) =
         Nat.gcd (t_a + 1) (tbar_a + 1) * Nat.gcd (t_a + 2) tbar_a * Nat.gcd (2 * t_a + 3) (2 * tbar_a + 1) ∧
       Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (b + 2) =
         Nat.gcd (t_a + 1) (tbar_a + 1) * Nat.gcd (t_a + 2) tbar_a * Nat.gcd (2 * t_a + 3) (2 * tbar_a + 1))) ∧
     (((u_c + 2) + r_c = d + 2 ∧ (2 * u_c + 3) + (2 * r_c + 1) = 2 * (d + 2)) ∧
      (Nat.gcd (u_c + 1) (r_c + 1) = Nat.gcd (u_c + 1) (d + 2) ∧
       Nat.gcd (u_c + 1) (d + 2) = Nat.gcd (r_c + 1) (d + 2)) ∧
      (Nat.gcd (u_c + 2) r_c = Nat.gcd (u_c + 2) (d + 2) ∧
       Nat.gcd (u_c + 2) (d + 2) = Nat.gcd r_c (d + 2)) ∧
      (Nat.gcd (2 * u_c + 3) (2 * r_c + 1) = Nat.gcd (2 * u_c + 3) (d + 2) ∧
       Nat.gcd (2 * u_c + 3) (d + 2) = Nat.gcd (2 * r_c + 1) (d + 2)) ∧
      (Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) (d + 2) =
         Nat.gcd (u_c + 1) (r_c + 1) * Nat.gcd (u_c + 2) r_c * Nat.gcd (2 * u_c + 3) (2 * r_c + 1) ∧
       Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (d + 2) =
         Nat.gcd (u_c + 1) (r_c + 1) * Nat.gcd (u_c + 2) r_c * Nat.gcd (2 * u_c + 3) (2 * r_c + 1)))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have ht_sum : t_a + tbar_a = b := h_diag.1.1.1
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hur_sum : u_c + r_c = d := (add_comm u_c r_c).trans h_diag.1.2.1
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formII := h_317.1.2.2
  clear h_317
  have h_328 := three_layer_complementary_remainder_reflection_and_middle_shift_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_refl_formI := h_328.1.1
  clear h_328
  have h_gcd_two_mul : ∀ A M : ℕ, Nat.Coprime A 2 → Nat.gcd A (2 * M) = Nat.gcd A M := by
    intro A M hcop
    apply Nat.dvd_antisymm
    · have h_cop_g : Nat.Coprime (Nat.gcd A (2 * M)) 2 :=
        hcop.coprime_dvd_left (Nat.gcd_dvd_left A (2 * M))
      exact Nat.dvd_gcd (Nat.gcd_dvd_left A (2 * M))
        (h_cop_g.dvd_of_dvd_mul_left (Nat.gcd_dvd_right A (2 * M)))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left A M) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right A M) 2)
  -- 1. Universal complementary Form II reflection principle across M + 1
  have h_refl_formII : ∀ x y M : ℕ, 1 ≤ y → x + y = M →
      ((x + 1) + y = M + 1 ∧ (2 * x + 1) + (2 * y + 1) = 2 * (M + 1) ∧
       (2 * x + 3) + (2 * y - 1) = 2 * (M + 1)) ∧
      (Nat.gcd (x + 1) y = Nat.gcd (x + 1) (M + 1) ∧
       Nat.gcd (x + 1) (M + 1) = Nat.gcd y (M + 1)) ∧
      (Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (M + 1) ∧
       Nat.gcd (2 * x + 1) (M + 1) = Nat.gcd (2 * y + 1) (M + 1)) ∧
      (Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * x + 3) (M + 1) ∧
       Nat.gcd (2 * x + 3) (M + 1) = Nat.gcd (2 * y - 1) (M + 1)) ∧
      (Nat.gcd ((x + 1) * (2 * x + 1) * (2 * x + 3)) (M + 1) =
         Nat.gcd (x + 1) y * Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) ∧
       Nat.gcd (y * (2 * y - 1) * (2 * y + 1)) (M + 1) =
         Nat.gcd (x + 1) y * Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1)) := by
    intro x y M hy hxy
    have h_add1 : (x + 1) + y = M + 1 := by omega
    have h_add2 : (2 * x + 1) + (2 * y + 1) = 2 * (M + 1) := by omega
    have h_add3 : (2 * x + 3) + (2 * y - 1) = 2 * (M + 1) := by omega
    have h_g1_1 : Nat.gcd (x + 1) y = Nat.gcd (x + 1) (M + 1) := by
      rw [← h_add1, Nat.gcd_self_add_right]
    have h_g1_2 : Nat.gcd (x + 1) (M + 1) = Nat.gcd y (M + 1) := by
      rw [← h_g1_1, Nat.gcd_comm (x + 1) y, ← h_add1, add_comm (x + 1) y, Nat.gcd_self_add_right]
    have h_cop2_x1 : Nat.Coprime (2 * x + 1) 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]; omega
    have h_cop2_y1 : Nat.Coprime (2 * y + 1) 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]; omega
    have h_cop2_x3 : Nat.Coprime (2 * x + 3) 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]; omega
    have h_cop2_y_sub : Nat.Coprime (2 * y - 1) 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]; omega
    have h_g2_1 : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (M + 1) := by
      calc Nat.gcd (2 * x + 1) (2 * y + 1)
          = Nat.gcd (2 * x + 1) ((2 * x + 1) + (2 * y + 1)) :=
            (Nat.gcd_self_add_right (2 * x + 1) (2 * y + 1)).symm
        _ = Nat.gcd (2 * x + 1) (2 * (M + 1)) := by rw [h_add2]
        _ = Nat.gcd (2 * x + 1) (M + 1) := h_gcd_two_mul (2 * x + 1) (M + 1) h_cop2_x1
    have h_g2_2 : Nat.gcd (2 * x + 1) (M + 1) = Nat.gcd (2 * y + 1) (M + 1) := by
      calc Nat.gcd (2 * x + 1) (M + 1)
          = Nat.gcd (2 * y + 1) (2 * x + 1) := by rw [← h_g2_1, Nat.gcd_comm]
        _ = Nat.gcd (2 * y + 1) ((2 * y + 1) + (2 * x + 1)) :=
            (Nat.gcd_self_add_right (2 * y + 1) (2 * x + 1)).symm
        _ = Nat.gcd (2 * y + 1) (2 * (M + 1)) := by rw [add_comm (2 * y + 1), h_add2]
        _ = Nat.gcd (2 * y + 1) (M + 1) := h_gcd_two_mul (2 * y + 1) (M + 1) h_cop2_y1
    have h_g3_1 : Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * x + 3) (M + 1) := by
      calc Nat.gcd (2 * x + 3) (2 * y - 1)
          = Nat.gcd (2 * x + 3) ((2 * x + 3) + (2 * y - 1)) :=
            (Nat.gcd_self_add_right (2 * x + 3) (2 * y - 1)).symm
        _ = Nat.gcd (2 * x + 3) (2 * (M + 1)) := by rw [h_add3]
        _ = Nat.gcd (2 * x + 3) (M + 1) := h_gcd_two_mul (2 * x + 3) (M + 1) h_cop2_x3
    have h_g3_2 : Nat.gcd (2 * x + 3) (M + 1) = Nat.gcd (2 * y - 1) (M + 1) := by
      calc Nat.gcd (2 * x + 3) (M + 1)
          = Nat.gcd (2 * y - 1) (2 * x + 3) := by rw [← h_g3_1, Nat.gcd_comm]
        _ = Nat.gcd (2 * y - 1) ((2 * y - 1) + (2 * x + 3)) :=
            (Nat.gcd_self_add_right (2 * y - 1) (2 * x + 3)).symm
        _ = Nat.gcd (2 * y - 1) (2 * (M + 1)) := by rw [add_comm (2 * y - 1), h_add3]
        _ = Nat.gcd (2 * y - 1) (M + 1) := h_gcd_two_mul (2 * y - 1) (M + 1) h_cop2_y_sub
    have h_tr_x : Nat.gcd ((x + 1) * (2 * x + 1) * (2 * x + 3)) (M + 1) =
        Nat.gcd (x + 1) y * Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) := by
      have hf := (h_formII (x + 1) (M + 1) (by omega)).1
      rw [show 2 * (x + 1) - 1 = 2 * x + 1 by omega,
          show 2 * (x + 1) + 1 = 2 * x + 3 by ring] at hf
      rw [hf, h_g1_1, h_g2_1, h_g3_1]
    have h_tr_y : Nat.gcd (y * (2 * y - 1) * (2 * y + 1)) (M + 1) =
        Nat.gcd (x + 1) y * Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) := by
      rw [(h_formII y (M + 1) hy).1, ← h_g1_2, ← h_g2_2, ← h_g3_2, ← h_g1_1, ← h_g2_1, ← h_g3_1]
      ring
    exact ⟨⟨h_add1, h_add2, h_add3⟩, ⟨h_g1_1, h_g1_2⟩, ⟨h_g2_1, h_g2_2⟩, ⟨h_g3_1, h_g3_2⟩, ⟨h_tr_x, h_tr_y⟩⟩
  -- Helper for upper Form I reflection across M + 2
  have h_refl_upper_formI : ∀ x y M : ℕ, x + y = M →
      ((x + 2) + y = M + 2 ∧ (2 * x + 3) + (2 * y + 1) = 2 * (M + 2)) ∧
      (Nat.gcd (x + 1) (y + 1) = Nat.gcd (x + 1) (M + 2) ∧
       Nat.gcd (x + 1) (M + 2) = Nat.gcd (y + 1) (M + 2)) ∧
      (Nat.gcd (x + 2) y = Nat.gcd (x + 2) (M + 2) ∧
       Nat.gcd (x + 2) (M + 2) = Nat.gcd y (M + 2)) ∧
      (Nat.gcd (2 * x + 3) (2 * y + 1) = Nat.gcd (2 * x + 3) (M + 2) ∧
       Nat.gcd (2 * x + 3) (M + 2) = Nat.gcd (2 * y + 1) (M + 2)) ∧
      (Nat.gcd ((x + 1) * (x + 2) * (2 * x + 3)) (M + 2) =
         Nat.gcd (x + 1) (y + 1) * Nat.gcd (x + 2) y * Nat.gcd (2 * x + 3) (2 * y + 1) ∧
       Nat.gcd (y * (y + 1) * (2 * y + 1)) (M + 2) =
         Nat.gcd (x + 1) (y + 1) * Nat.gcd (x + 2) y * Nat.gcd (2 * x + 3) (2 * y + 1)) := by
    intro x y M hxy
    have h := h_refl_formI (x + 1) (y + 1) (M + 2) (by omega) (by omega)
    rwa [show (x + 1) + 1 = x + 2 by ring,
         show (y + 1) - 1 = y by omega,
         show 2 * (x + 1) + 1 = 2 * x + 3 by ring,
         show 2 * (y + 1) - 1 = 2 * y + 1 by omega] at h
  exact ⟨⟨h_refl_formII, ⟨h_refl_formII t_a tbar_a b htbar_pos ht_sum,
    h_refl_formII u_c r_c d hr_pos hur_sum⟩⟩,
    ⟨h_refl_upper_formI t_a tbar_a b ht_sum, h_refl_upper_formI u_c r_c d hur_sum⟩⟩

/-- **Three-Layer Joint Complementary Resonant-Window GCD Decomposition Theorem (Theorem 330)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Joint Complementary Remainder-Triple Reflection GCDs across $(b, b + 1, b + 2)$ and $(d, d + 1, d + 2)$**:
   The joint GCD of each pair of complementary lower Form I, Form II, and upper Form I remainder triples
   against $b, b + 1, b + 2$ (and $d, d + 1, d + 2$) factors into the product of the three pairwise
   complementary factor GCDs.
2. **Primal Joint Complementary Resonant-Window Global-Remainder Decompositions**:
   For the primal resonant windows $W_U(t_a)$ and $W_{\bar{U}}(\bar{t}_a)$, their individual anti-diagonal
   $G_{01}, G_{10}$ GCDs and their joint GCD $\gcd(W_U(t_a), W_{\bar{U}}(\bar{t}_a))$ across
   $G_{00}, G_{01}, G_{10}, G_{22}, G_{\text{tot}}$ collapse to pure remainder expressions in $(t_a, \bar{t}_a)$.
3. **Floor Joint Complementary Resonant-Window Global-Remainder Decompositions**:
   For the floor resonant windows $W_W(u_c)$ and $W_{\bar{W}}(r_c)$ (under $1 \le k_c$), their individual
   anti-diagonal $G_{01}, G_{10}$ GCDs and their joint GCD $\gcd(W_W(u_c), W_{\bar{W}}(r_c))$ across
   $G_{00}, G_{01}, G_{10}, G_{22}, G_{\text{tot}}$ collapse to pure remainder expressions in $(u_c, r_c)$. -/
theorem three_layer_joint_complementary_resonant_window_gcds_of_lt_Q₃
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
    let W_U := Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1))
      ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1))
    let W_Ubar := Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
      (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
        ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p)))
    let W_W := Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
      (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
        ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q)))
    let W_Wbar := Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1))
      ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1))
    q = c * d →
    -- 1. Joint complementary remainder-triple reflection GCDs across (b, b + 1, b + 2) and (d, d + 1, d + 2)
    (((Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1))) b =
         Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (tbar_a - 1) * Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) ∧
       Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))) (b + 1) =
         Nat.gcd (t_a + 1) tbar_a * Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1) * Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1) ∧
       Nat.gcd (Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) (b + 2) =
         Nat.gcd (t_a + 1) (tbar_a + 1) * Nat.gcd (t_a + 2) tbar_a * Nat.gcd (2 * t_a + 3) (2 * tbar_a + 1)) ∧
      (Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) ((r_c - 1) * r_c * (2 * r_c - 1))) d =
         Nat.gcd u_c r_c * Nat.gcd (u_c + 1) (r_c - 1) * Nat.gcd (2 * u_c + 1) (2 * r_c - 1) ∧
       Nat.gcd (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (r_c * (2 * r_c - 1) * (2 * r_c + 1))) (d + 1) =
         Nat.gcd (u_c + 1) r_c * Nat.gcd (2 * u_c + 1) (2 * r_c + 1) * Nat.gcd (2 * u_c + 3) (2 * r_c - 1) ∧
       Nat.gcd (Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) (r_c * (r_c + 1) * (2 * r_c + 1))) (d + 2) =
         Nat.gcd (u_c + 1) (r_c + 1) * Nat.gcd (u_c + 2) r_c * Nat.gcd (2 * u_c + 3) (2 * r_c + 1))) ∧
     -- 2. Primal joint complementary resonant-window global-remainder decompositions
     (((Nat.gcd W_U G₀₁ = Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₀₁ ∧
        Nat.gcd W_U G₁₀ = Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₁₀) ∧
       (Nat.gcd W_Ubar G₀₁ = Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₀₁ ∧
        Nat.gcd W_Ubar G₁₀ = Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₁₀)) ∧
      (Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ =
         Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) G₀₀ ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G₀₁ =
         Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
           (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)) G₀₁ ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G₁₀ =
         Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
           (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)) G₁₀ ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂ =
         Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
           (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))) G₂₂ ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G_tot =
         Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) G₀₀ *
         Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
           (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)) G₀₁ *
         Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
           (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)) G₁₀ *
         Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
           (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))) G₂₂))) ∧
    -- 3. Floor joint complementary resonant-window global-remainder decompositions
    ((Nat.gcd W_W G₀₁ = Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₀₁ ∧
      Nat.gcd W_W G₁₀ = Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₁₀) ∧
     (1 ≤ k_c →
      (Nat.gcd W_Wbar G₀₁ = Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₀₁ ∧
       Nat.gcd W_Wbar G₁₀ = Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₁₀) ∧
      (Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ =
         Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G₀₁ =
         Nat.gcd (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
           (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₀₁ ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G₁₀ =
         Nat.gcd (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
           (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₁₀ ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂ =
         Nat.gcd (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))
           (r_c * (2 * r_c - 1) * (2 * r_c + 1))) G₂₂ ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G_tot =
         Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ *
         Nat.gcd (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
           (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₀₁ *
         Nat.gcd (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
           (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₁₀ *
         Nat.gcd (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))
           (r_c * (2 * r_c - 1) * (2 * r_c + 1))) G₂₂))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot W_U W_Ubar W_W W_Wbar hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul4 := h_317.1.1
  have h_317_G01 := h_317.2.2.2.1
  have h_317_G10 := h_317.2.2.2.2.1
  clear h_317
  have h_324 := three_layer_shifted_form_one_triple_global_remainder_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_325 := three_layer_ninefold_window_global_remainder_and_resonant_shift_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_325_res := h_325.2
  clear h_325
  have h_326 := three_layer_adjacent_form_one_and_complete_resonant_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_adj_formI := h_326.1.1
  clear h_326
  have h_328 := three_layer_complementary_remainder_reflection_and_middle_shift_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_328_b := h_328.1.2.1.2.2.2.2
  have h_328_d := h_328.1.2.2.2.2.2.2
  clear h_328
  have h_329 := three_layer_complementary_form_two_and_upper_form_one_reflections_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_329_b1 := h_329.1.2.1.2.2.2.2
  have h_329_d1 := h_329.1.2.2.2.2.2.2
  have h_329_b2 := h_329.2.1.2.2.2.2
  have h_329_d2 := h_329.2.2.2.2.2.2
  clear h_329
  have h_gcd_3 : ∀ A B G : ℕ, Nat.gcd (Nat.gcd A B) G = Nat.gcd (Nat.gcd A G) (Nat.gcd B G) := by
    intro A B G
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ G) (Nat.gcd_dvd_left A B)) (Nat.gcd_dvd_right _ G))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ G) (Nat.gcd_dvd_right A B)) (Nat.gcd_dvd_right _ G))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left A G))
                     (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left B G)))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right A G))
  have h_gcd_eq : ∀ A B C G : ℕ, Nat.gcd A G = C → Nat.gcd B G = C → Nat.gcd (Nat.gcd A B) G = C := by
    intro A B C G hA hB; rw [h_gcd_3 A B G, hA, hB, Nat.gcd_self]
  have h_gcd_pair : ∀ A B C D G : ℕ,
      Nat.gcd A G = Nat.gcd C G → Nat.gcd B G = Nat.gcd D G →
      Nat.gcd (Nat.gcd A B) G = Nat.gcd (Nat.gcd C D) G := by
    intro A B C D G hA hB; rw [h_gcd_3 A B G, hA, hB, ← h_gcd_3 C D G]
  have h_gcd_adj1 : ∀ Q P A B C G : ℕ,
      Nat.gcd Q G = Nat.gcd A G → Nat.gcd P G = Nat.gcd B G → Nat.gcd A B = C →
      Nat.gcd (Nat.gcd Q P) G = Nat.gcd C G := by
    intro Q P A B C G hQ hP hAB; rw [h_gcd_3 Q P G, hQ, hP, ← h_gcd_3 A B G, hAB]
  have h_gcd_adj2 : ∀ Q P A B C G : ℕ,
      Nat.gcd Q G = Nat.gcd B G → Nat.gcd P G = Nat.gcd A G → Nat.gcd A B = C →
      Nat.gcd (Nat.gcd Q P) G = Nat.gcd C G := by
    intro Q P A B C G hQ hP hAB; rw [h_gcd_3 Q P G, hQ, hP, ← h_gcd_3 B A G, Nat.gcd_comm B A, hAB]
  have h_adj_tbar :
      Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) =
        tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6 := by
    have hadj := (h_adj_formI (tbar_a - 1)).2.2.2
    rwa [show (tbar_a - 1) + 1 = tbar_a by omega,
         show (tbar_a - 1) + 2 = tbar_a + 1 by omega,
         show 2 * (tbar_a - 1) + 1 = 2 * tbar_a - 1 by omega,
         show 2 * (tbar_a - 1) + 3 = 2 * tbar_a + 1 by omega] at hadj
  have h_adj_rc :
      Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (r_c * (r_c + 1) * (2 * r_c + 1)) =
        r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6 := by
    have hadj := (h_adj_formI (r_c - 1)).2.2.2
    rwa [show (r_c - 1) + 1 = r_c by omega,
         show (r_c - 1) + 2 = r_c + 1 by omega,
         show 2 * (r_c - 1) + 1 = 2 * r_c - 1 by omega,
         show 2 * (r_c - 1) + 3 = 2 * r_c + 1 by omega] at hadj
  -- Individual anti-diagonal resonant-shift GCDs for W_U, W_Ubar, W_W
  have h_WU_01 : Nat.gcd W_U G₀₁ = Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₀₁ :=
    h_gcd_adj2 _ _ _ _ _ G₀₁ h_317_G01.1.1 (h_324 t_a).1.1.1.2.1 (h_adj_formI t_a).2.2.2
  have h_WU_10 : Nat.gcd W_U G₁₀ = Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₁₀ :=
    h_gcd_adj1 _ _ _ _ _ G₁₀ h_317_G10.1.1 (h_324 t_a).1.1.1.2.2.1 (h_adj_formI t_a).2.2.2
  have h_WUbar_01 : Nat.gcd W_Ubar G₀₁ = Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₀₁ := by
    have h := (h_324 (tbar_a - 1)).1.2.1.2.1
    rw [show (tbar_a - 1) + 1 = tbar_a by omega,
        show (tbar_a - 1) + 2 = tbar_a + 1 by omega,
        show 2 * (tbar_a - 1) + 3 = 2 * tbar_a + 1 by omega] at h
    exact h_gcd_adj1 _ _ _ _ _ G₀₁ h_317_G01.2.1.1 h h_adj_tbar
  have h_WUbar_10 : Nat.gcd W_Ubar G₁₀ = Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₁₀ := by
    have h := (h_324 (tbar_a - 1)).1.2.1.2.2.1
    rw [show (tbar_a - 1) + 1 = tbar_a by omega,
        show (tbar_a - 1) + 2 = tbar_a + 1 by omega,
        show 2 * (tbar_a - 1) + 3 = 2 * tbar_a + 1 by omega,
        show 2 * (tbar_a - 1) + 1 = 2 * tbar_a - 1 by omega] at h
    exact h_gcd_adj2 _ _ _ _ _ G₁₀ h_317_G10.2.1.1 h h_adj_tbar
  have h_WW_01 : Nat.gcd W_W G₀₁ = Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₀₁ :=
    h_gcd_adj1 _ _ _ _ _ G₀₁ h_317_G01.2.2.1.1 (h_324 u_c).2.1.1.2.1 (h_adj_formI u_c).2.2.2
  have h_WW_10 : Nat.gcd W_W G₁₀ = Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₁₀ :=
    h_gcd_adj2 _ _ _ _ _ G₁₀ h_317_G10.2.2.1.1 (h_324 u_c).2.1.1.2.2.1 (h_adj_formI u_c).2.2.2
  refine ⟨⟨⟨⟨h_gcd_eq _ _ _ b h_328_b.1 h_328_b.2,
             h_gcd_eq _ _ _ (b + 1) h_329_b1.1 h_329_b1.2,
             h_gcd_eq _ _ _ (b + 2) h_329_b2.1 h_329_b2.2⟩,
            ⟨h_gcd_eq _ _ _ d h_328_d.1 h_328_d.2,
             h_gcd_eq _ _ _ (d + 1) h_329_d1.1 h_329_d1.2,
             h_gcd_eq _ _ _ (d + 2) h_329_d2.1 h_329_d2.2⟩⟩,
           ⟨⟨⟨h_WU_01, h_WU_10⟩, ⟨h_WUbar_01, h_WUbar_10⟩⟩, ?_⟩⟩,
          ⟨⟨h_WW_01, h_WW_10⟩, fun hkc => ?_⟩⟩
  · -- Part 2.2: Joint primal resonant-window decompositions across G₀₀, G₀₁, G₁₀, G₂₂, G_tot
    have h00 := h_gcd_pair _ _ _ _ G₀₀ h_325_res.1.1.1 h_325_res.1.2.1
    have h01 := h_gcd_pair _ _ _ _ G₀₁ h_WU_01 h_WUbar_01
    have h10 := h_gcd_pair _ _ _ _ G₁₀ h_WU_10 h_WUbar_10
    have h22 := h_gcd_pair _ _ _ _ G₂₂ h_325_res.1.1.2 h_325_res.1.2.2
    refine ⟨h00, h01, h10, h22, ?_⟩
    rw [h_mul4 (Nat.gcd W_U W_Ubar), h00, h01, h10, h22]
  · -- Part 3.2: Floor resonant-window decompositions under 1 ≤ k_c
    have h_WWbar_01 : Nat.gcd W_Wbar G₀₁ = Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₀₁ := by
      have h := (h_324 (r_c - 1)).2.2.1.2.1
      rw [show (r_c - 1) + 1 = r_c by omega,
          show (r_c - 1) + 2 = r_c + 1 by omega,
          show 2 * (r_c - 1) + 1 = 2 * r_c - 1 by omega] at h
      exact h_gcd_adj2 _ _ _ _ _ G₀₁ (h_317_G01.2.2.2.2 hkc) h h_adj_rc
    have h_WWbar_10 : Nat.gcd W_Wbar G₁₀ = Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₁₀ := by
      have h := (h_324 (r_c - 1)).2.2.1.2.2.1
      rw [show (r_c - 1) + 1 = r_c by omega,
          show (r_c - 1) + 2 = r_c + 1 by omega,
          show 2 * (r_c - 1) + 3 = 2 * r_c + 1 by omega] at h
      exact h_gcd_adj1 _ _ _ _ _ G₁₀ (h_317_G10.2.2.2.2 hkc) h h_adj_rc
    have h00 := h_gcd_pair _ _ _ _ G₀₀ h_325_res.2.1.1 (h_325_res.2.2 hkc).1
    have h01 := h_gcd_pair _ _ _ _ G₀₁ h_WW_01 h_WWbar_01
    have h10 := h_gcd_pair _ _ _ _ G₁₀ h_WW_10 h_WWbar_10
    have h22 := h_gcd_pair _ _ _ _ G₂₂ h_325_res.2.1.2 (h_325_res.2.2 hkc).2
    refine ⟨⟨h_WWbar_01, h_WWbar_10⟩, ⟨h00, h01, h10, h22, ?_⟩⟩
    rw [h_mul4 (Nat.gcd W_W W_Wbar), h00, h01, h10, h22]

/-- **Three-Layer Divisor Global-Remainder Absorption and Modulo-$b$/$d$ Triple Congruence
GCD Theorem (Theorem 331)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Primal Divisor $b$ Global-Remainder Absorption ($b \mid p$) and Modulo-$b$ Floor Triple Congruence**:
   - $\gcd(t_a, \bar{t}_a) = \gcd(b, q) = \gcd(b, G_{00})$ and $\gcd(t_a, \bar{t}_a) \mid G_{00}$,
   - $\gcd(t_a + 1, \bar{t}_a - 1) = \gcd(b, q + 1) = \gcd(b, G_{01})$ and $\gcd(t_a + 1, \bar{t}_a - 1) \mid G_{01}$,
   - $\gcd(2 t_a + 1, 2 \bar{t}_a - 1) = \gcd(b, 2q + 1)$,
   - $\gcd(b, G_{10}) = 1$ and $\gcd(b, G_{22}) = 1$,
   - $\gcd(b, G_{\text{tot}}) = \gcd(t_a, \bar{t}_a) \cdot \gcd(t_a + 1, \bar{t}_a - 1) = \gcd(b, q(q + 1))$,
   - $\gcd(t_a(t_a + 1)(2 t_a + 1), b) = \gcd((\bar{t}_a - 1)\bar{t}_a(2 \bar{t}_a - 1), b)
     = \gcd(b, q(q + 1)(2q + 1)) = \gcd(b, G_{\text{tot}}) \cdot \gcd(b, 2q + 1)$.
2. **Floor Divisor $d$ Global-Remainder Absorption ($d \mid q$) and Modulo-$d$ Primal Triple Congruence**:
   - $\gcd(u_c, r_c) = \gcd(p, d) = \gcd(d, G_{00})$ and $\gcd(u_c, r_c) \mid G_{00}$,
   - $\gcd(u_c + 1, r_c - 1) = \gcd(p - 1, d) = \gcd(d, G_{10})$ and $\gcd(u_c + 1, r_c - 1) \mid G_{10}$,
   - $\gcd(2 u_c + 1, 2 r_c - 1) = \gcd(2p - 1, d)$,
   - $\gcd(d, G_{01}) = 1$ and $\gcd(d, G_{22}) = 1$,
   - $\gcd(d, G_{\text{tot}}) = \gcd(u_c, r_c) \cdot \gcd(u_c + 1, r_c - 1) = \gcd(p(p - 1), d)$,
   - $\gcd(u_c(u_c + 1)(2 u_c + 1), d) = \gcd((r_c - 1)r_c(2 r_c - 1), d)
     = \gcd(p(p - 1)(2p - 1), d) = \gcd(d, G_{\text{tot}}) \cdot \gcd(2p - 1, d)$.
3. **Cross-Domain Complementary Remainder Coprimality and Divisibility Laws**:
   Every complementary remainder GCD $\gcd(t_a, \bar{t}_a)$, $\gcd(t_a + 1, \bar{t}_a - 1)$,
   $\gcd(2 t_a + 1, 2 \bar{t}_a - 1)$ is coprime to $G_{10}$ and $G_{22}$, and every complementary
   remainder GCD $\gcd(u_c, r_c)$, $\gcd(u_c + 1, r_c - 1)$, $\gcd(2 u_c + 1, 2 r_c - 1)$ is
   coprime to $G_{01}$ and $G_{22}$. -/
theorem three_layer_divisor_global_remainder_absorption_and_triple_congruence_gcds_of_lt_Q₃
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
    q = c * d →
    -- 1. Primal divisor b global-remainder absorption (b ∣ p) and mod-b floor triple congruence
    (((Nat.gcd t_a tbar_a = Nat.gcd b q ∧ Nat.gcd b q = Nat.gcd b G₀₀) ∧
      (Nat.gcd (t_a + 1) (tbar_a - 1) = Nat.gcd b (q + 1) ∧ Nat.gcd b (q + 1) = Nat.gcd b G₀₁) ∧
      Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) = Nat.gcd b (2 * q + 1) ∧
      (Nat.Coprime b G₁₀ ∧ Nat.Coprime b G₂₂) ∧
      (Nat.gcd b G_tot = Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (tbar_a - 1) ∧
       Nat.gcd b G_tot = Nat.gcd b (q * (q + 1))) ∧
      (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) b = Nat.gcd b (q * (q + 1) * (2 * q + 1)) ∧
       Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) b = Nat.gcd b (q * (q + 1) * (2 * q + 1)) ∧
       Nat.gcd b (q * (q + 1) * (2 * q + 1)) = Nat.gcd b G_tot * Nat.gcd b (2 * q + 1))) ∧
     -- 2. Floor divisor d global-remainder absorption (d ∣ q) and mod-d primal triple congruence
     ((Nat.gcd u_c r_c = Nat.gcd p d ∧ Nat.gcd p d = Nat.gcd d G₀₀) ∧
      (Nat.gcd (u_c + 1) (r_c - 1) = Nat.gcd (p - 1) d ∧ Nat.gcd (p - 1) d = Nat.gcd d G₁₀) ∧
      Nat.gcd (2 * u_c + 1) (2 * r_c - 1) = Nat.gcd (2 * p - 1) d ∧
      (Nat.Coprime d G₀₁ ∧ Nat.Coprime d G₂₂) ∧
      (Nat.gcd d G_tot = Nat.gcd u_c r_c * Nat.gcd (u_c + 1) (r_c - 1) ∧
       Nat.gcd d G_tot = Nat.gcd (p * (p - 1)) d) ∧
      (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) d = Nat.gcd (p * (p - 1) * (2 * p - 1)) d ∧
       Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) d = Nat.gcd (p * (p - 1) * (2 * p - 1)) d ∧
       Nat.gcd (p * (p - 1) * (2 * p - 1)) d = Nat.gcd d G_tot * Nat.gcd (2 * p - 1) d))) ∧
    -- 3. Cross-domain complementary remainder coprimality and divisibility laws across G₀₀, G₀₁, G₁₀, G₂₂
    (((Nat.gcd t_a tbar_a ∣ G₀₀ ∧ Nat.gcd (t_a + 1) (tbar_a - 1) ∣ G₀₁) ∧
      (Nat.gcd u_c r_c ∣ G₀₀ ∧ Nat.gcd (u_c + 1) (r_c - 1) ∣ G₁₀)) ∧
     ((Nat.Coprime (Nat.gcd t_a tbar_a) G₁₀ ∧
       Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) G₁₀ ∧
       Nat.Coprime (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) G₁₀) ∧
      (Nat.Coprime (Nat.gcd u_c r_c) G₀₁ ∧
       Nat.Coprime (Nat.gcd (u_c + 1) (r_c - 1)) G₀₁ ∧
       Nat.Coprime (Nat.gcd (2 * u_c + 1) (2 * r_c - 1)) G₀₁) ∧
      (Nat.Coprime (Nat.gcd t_a tbar_a) G₂₂ ∧
       Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) G₂₂ ∧
       Nat.Coprime (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) G₂₂) ∧
      (Nat.Coprime (Nat.gcd u_c r_c) G₂₂ ∧
       Nat.Coprime (Nat.gcd (u_c + 1) (r_c - 1)) G₂₂ ∧
       Nat.Coprime (Nat.gcd (2 * u_c + 1) (2 * r_c - 1)) G₂₂))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  have h_rc_add : d * k_c + r_c = p := h_diag.1.2.2.2.2
  clear h_diag
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul4 := h_317.1.1
  have h_formI := h_317.1.2.1
  clear h_317
  have h_328 := three_layer_complementary_remainder_reflection_and_middle_shift_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_328_pr := h_328.1.2.1
  have h_328_fl := h_328.1.2.2
  clear h_328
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
  -- 1. Primal divisor b global-remainder absorption (b ∣ p)
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have h_gcd_bp : Nat.gcd b p = b := Nat.gcd_eq_left hb_dvd_p
  have h_bq_G00 : Nat.gcd b q = Nat.gcd b G₀₀ := by
    rw [← Nat.gcd_assoc b p q, h_gcd_bp]
  have h_bq1_G01 : Nat.gcd b (q + 1) = Nat.gcd b G₀₁ := by
    rw [← Nat.gcd_assoc b p (q + 1), h_gcd_bp]
  have h_ta_bq : Nat.gcd t_a tbar_a = Nat.gcd b q := by
    calc Nat.gcd t_a tbar_a = Nat.gcd t_a b := h_328_pr.2.1.1
      _ = Nat.gcd b (t_a + q_a * b) := by rw [Nat.gcd_comm t_a b, Nat.gcd_add_mul_right_right]
      _ = Nat.gcd b q := by rw [show t_a + q_a * b = b * q_a + t_a by ring, h_bqa_ta]
  have h_ta1_bq1 : Nat.gcd (t_a + 1) (tbar_a - 1) = Nat.gcd b (q + 1) := by
    calc Nat.gcd (t_a + 1) (tbar_a - 1) = Nat.gcd (t_a + 1) b := h_328_pr.2.2.1.1
      _ = Nat.gcd b ((t_a + 1) + q_a * b) := by rw [Nat.gcd_comm (t_a + 1) b, Nat.gcd_add_mul_right_right]
      _ = Nat.gcd b (q + 1) := by rw [show (t_a + 1) + q_a * b = (b * q_a + t_a) + 1 by ring, h_bqa_ta]
  have h_2ta1_b2q1 : Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) = Nat.gcd b (2 * q + 1) := by
    calc Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) = Nat.gcd (2 * t_a + 1) b := h_328_pr.2.2.2.1.1
      _ = Nat.gcd b ((2 * t_a + 1) + (2 * q_a) * b) := by
        rw [Nat.gcd_comm (2 * t_a + 1) b, Nat.gcd_add_mul_right_right]
      _ = Nat.gcd b (2 * q + 1) := by
        rw [show (2 * t_a + 1) + (2 * q_a) * b = 2 * (b * q_a + t_a) + 1 by ring, h_bqa_ta]
  have hc_p_p1 : Nat.Coprime p (p - 1) := by
    refine Nat.coprime_of_dvd' (fun k hk hkp hkp1 => ?_)
    have hid : (p - 1) + 1 = p := by omega
    exact (Nat.dvd_add_right hkp1).mp (hid.symm ▸ hkp)
  have hc_p_2p1 : Nat.Coprime p (2 * p - 1) := by
    refine Nat.coprime_of_dvd' (fun k hk hkp hk2p => ?_)
    have hk2 : k ∣ 2 * p := dvd_mul_of_dvd_right hkp 2
    have hid : (2 * p - 1) + 1 = 2 * p := by omega
    exact (Nat.dvd_add_right hk2p).mp (hid.symm ▸ hk2)
  have hc_b_G10 : Nat.Coprime b G₁₀ :=
    (hc_p_p1.coprime_dvd_left hb_dvd_p).coprime_dvd_right (Nat.gcd_dvd_left (p - 1) q)
  have hc_b_G22 : Nat.Coprime b G₂₂ :=
    (hc_p_2p1.coprime_dvd_left hb_dvd_p).coprime_dvd_right (Nat.gcd_dvd_left (2 * p - 1) (2 * q + 1))
  have h_b_Gtot1 : Nat.gcd b G_tot = Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (tbar_a - 1) := by
    rw [h_mul4 b, ← h_bq_G00, ← h_ta_bq, ← h_bq1_G01, ← h_ta1_bq1,
        hc_b_G10.gcd_eq_one, hc_b_G22.gcd_eq_one, mul_one, mul_one]
  have hc_q_q1 : Nat.Coprime q (q + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right q)
  have h_b_Gtot2 : Nat.gcd b G_tot = Nat.gcd b (q * (q + 1)) := by
    rw [h_b_Gtot1, h_ta_bq, h_ta1_bq1, ← h_gcd_mul_right b q (q + 1) hc_q_q1]
  have h_b_qtr : Nat.gcd b (q * (q + 1) * (2 * q + 1)) =
      Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (tbar_a - 1) * Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) := by
    rw [Nat.gcd_comm b _, (h_formI q b).1, Nat.gcd_comm q b, Nat.gcd_comm (q + 1) b,
        Nat.gcd_comm (2 * q + 1) b, ← h_ta_bq, ← h_ta1_bq1, ← h_2ta1_b2q1]
  have h_b_tr1 : Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) b = Nat.gcd b (q * (q + 1) * (2 * q + 1)) :=
    h_328_pr.2.2.2.2.1.trans h_b_qtr.symm
  have h_b_tr2 : Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) b = Nat.gcd b (q * (q + 1) * (2 * q + 1)) :=
    h_328_pr.2.2.2.2.2.trans h_b_qtr.symm
  have h_b_tr3 : Nat.gcd b (q * (q + 1) * (2 * q + 1)) = Nat.gcd b G_tot * Nat.gcd b (2 * q + 1) := by
    rw [h_b_qtr, ← h_b_Gtot1, h_2ta1_b2q1]
  -- 2. Floor divisor d global-remainder absorption (d ∣ q)
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have h_gcd_qd : Nat.gcd q d = d := Nat.gcd_eq_right hd_dvd_q
  have h_pd_G00 : Nat.gcd p d = Nat.gcd d G₀₀ := by
    rw [Nat.gcd_comm d G₀₀, Nat.gcd_assoc p q d, h_gcd_qd]
  have h_p1d_G10 : Nat.gcd (p - 1) d = Nat.gcd d G₁₀ := by
    rw [Nat.gcd_comm d G₁₀, Nat.gcd_assoc (p - 1) q d, h_gcd_qd]
  have h_uc_pd : Nat.gcd u_c r_c = Nat.gcd p d := by
    calc Nat.gcd u_c r_c = Nat.gcd r_c d := h_328_fl.2.1.1.trans h_328_fl.2.1.2
      _ = Nat.gcd (r_c + k_c * d) d := by rw [Nat.gcd_add_mul_right_left]
      _ = Nat.gcd p d := by rw [show r_c + k_c * d = d * k_c + r_c by ring, h_rc_add]
  have h_rc1 : (r_c - 1) + 1 = r_c := Nat.sub_add_cancel hr_pos
  have h_uc1_p1d : Nat.gcd (u_c + 1) (r_c - 1) = Nat.gcd (p - 1) d := by
    have h_p1_eq : (r_c - 1) + k_c * d = p - 1 := by
      have heq : ((r_c - 1) + k_c * d) + 1 = p := by
        calc ((r_c - 1) + k_c * d) + 1 = d * k_c + ((r_c - 1) + 1) := by ring
          _ = d * k_c + r_c := by rw [h_rc1]
          _ = p := h_rc_add
      exact (Nat.add_sub_cancel ((r_c - 1) + k_c * d) 1).symm.trans (by rw [heq])
    calc Nat.gcd (u_c + 1) (r_c - 1) = Nat.gcd (r_c - 1) d := h_328_fl.2.2.1.1.trans h_328_fl.2.2.1.2
      _ = Nat.gcd ((r_c - 1) + k_c * d) d := by rw [Nat.gcd_add_mul_right_left]
      _ = Nat.gcd (p - 1) d := by rw [h_p1_eq]
  have h_2uc1_2p1d : Nat.gcd (2 * u_c + 1) (2 * r_c - 1) = Nat.gcd (2 * p - 1) d := by
    have h_2rc1 : (2 * r_c - 1) + 1 = 2 * r_c := by omega
    have h_2p1_eq : (2 * r_c - 1) + (2 * k_c) * d = 2 * p - 1 := by
      have heq : ((2 * r_c - 1) + (2 * k_c) * d) + 1 = 2 * p := by
        calc ((2 * r_c - 1) + (2 * k_c) * d) + 1 = 2 * d * k_c + ((2 * r_c - 1) + 1) := by ring
          _ = 2 * (d * k_c + r_c) := by rw [h_2rc1]; ring
          _ = 2 * p := by rw [h_rc_add]
      exact (Nat.add_sub_cancel ((2 * r_c - 1) + (2 * k_c) * d) 1).symm.trans (by rw [heq])
    calc Nat.gcd (2 * u_c + 1) (2 * r_c - 1) = Nat.gcd (2 * r_c - 1) d :=
          h_328_fl.2.2.2.1.1.trans h_328_fl.2.2.2.1.2
      _ = Nat.gcd ((2 * r_c - 1) + (2 * k_c) * d) d := by rw [Nat.gcd_add_mul_right_left]
      _ = Nat.gcd (2 * p - 1) d := by rw [h_2p1_eq]
  have hc_q_2q1 : Nat.Coprime q (2 * q + 1) := by
    rw [show 2 * q + 1 = 1 + 2 * q by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right q
  have hc_d_G01 : Nat.Coprime d G₀₁ :=
    (hc_q_q1.coprime_dvd_left hd_dvd_q).coprime_dvd_right (Nat.gcd_dvd_right p (q + 1))
  have hc_d_G22 : Nat.Coprime d G₂₂ :=
    (hc_q_2q1.coprime_dvd_left hd_dvd_q).coprime_dvd_right (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1))
  have h_d_Gtot1 : Nat.gcd d G_tot = Nat.gcd u_c r_c * Nat.gcd (u_c + 1) (r_c - 1) := by
    rw [h_mul4 d, ← h_pd_G00, ← h_uc_pd, hc_d_G01.gcd_eq_one, mul_one,
        ← h_p1d_G10, ← h_uc1_p1d, hc_d_G22.gcd_eq_one, mul_one]
  have h_d_Gtot2 : Nat.gcd d G_tot = Nat.gcd (p * (p - 1)) d := by
    rw [h_d_Gtot1, h_uc_pd, h_uc1_p1d, ← h_gcd_mul_left p (p - 1) d hc_p_p1]
  have h_d_ptr : Nat.gcd (p * (p - 1) * (2 * p - 1)) d =
      Nat.gcd u_c r_c * Nat.gcd (u_c + 1) (r_c - 1) * Nat.gcd (2 * u_c + 1) (2 * r_c - 1) := by
    have hf := (h_formI (p - 1) d).1
    rw [show (p - 1) + 1 = p by omega,
        show 2 * (p - 1) + 1 = 2 * p - 1 by omega,
        show (p - 1) * p = p * (p - 1) by ring] at hf
    rw [hf, mul_comm (Nat.gcd (p - 1) d) (Nat.gcd p d), ← h_uc_pd, ← h_uc1_p1d, ← h_2uc1_2p1d]
  have h_d_tr1 : Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) d = Nat.gcd (p * (p - 1) * (2 * p - 1)) d :=
    h_328_fl.2.2.2.2.1.trans h_d_ptr.symm
  have h_d_tr2 : Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) d = Nat.gcd (p * (p - 1) * (2 * p - 1)) d :=
    h_328_fl.2.2.2.2.2.trans h_d_ptr.symm
  have h_d_tr3 : Nat.gcd (p * (p - 1) * (2 * p - 1)) d = Nat.gcd d G_tot * Nat.gcd (2 * p - 1) d := by
    rw [h_d_ptr, ← h_d_Gtot1, h_2uc1_2p1d]
  -- 3. Cross-domain divisibility and coprimality laws
  have hdvd_ta_b : Nat.gcd t_a tbar_a ∣ b := h_328_pr.2.1.1 ▸ Nat.gcd_dvd_right t_a b
  have hdvd_ta1_b : Nat.gcd (t_a + 1) (tbar_a - 1) ∣ b := h_328_pr.2.2.1.1 ▸ Nat.gcd_dvd_right (t_a + 1) b
  have hdvd_2ta1_b : Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) ∣ b :=
    h_328_pr.2.2.2.1.1 ▸ Nat.gcd_dvd_right (2 * t_a + 1) b
  have hdvd_uc_d : Nat.gcd u_c r_c ∣ d := h_328_fl.2.1.1 ▸ Nat.gcd_dvd_right u_c d
  have hdvd_uc1_d : Nat.gcd (u_c + 1) (r_c - 1) ∣ d := h_328_fl.2.2.1.1 ▸ Nat.gcd_dvd_right (u_c + 1) d
  have hdvd_2uc1_d : Nat.gcd (2 * u_c + 1) (2 * r_c - 1) ∣ d :=
    h_328_fl.2.2.2.1.1 ▸ Nat.gcd_dvd_right (2 * u_c + 1) d
  exact ⟨⟨⟨⟨h_ta_bq, h_bq_G00⟩, ⟨h_ta1_bq1, h_bq1_G01⟩, h_2ta1_b2q1, ⟨hc_b_G10, hc_b_G22⟩,
           ⟨h_b_Gtot1, h_b_Gtot2⟩, ⟨h_b_tr1, h_b_tr2, h_b_tr3⟩⟩,
          ⟨⟨h_uc_pd, h_pd_G00⟩, ⟨h_uc1_p1d, h_p1d_G10⟩, h_2uc1_2p1d, ⟨hc_d_G01, hc_d_G22⟩,
           ⟨h_d_Gtot1, h_d_Gtot2⟩, ⟨h_d_tr1, h_d_tr2, h_d_tr3⟩⟩⟩,
         ⟨⟨⟨(h_ta_bq.trans h_bq_G00) ▸ Nat.gcd_dvd_right b G₀₀,
            (h_ta1_bq1.trans h_bq1_G01) ▸ Nat.gcd_dvd_right b G₀₁⟩,
           ⟨(h_uc_pd.trans h_pd_G00) ▸ Nat.gcd_dvd_right d G₀₀,
            (h_uc1_p1d.trans h_p1d_G10) ▸ Nat.gcd_dvd_right d G₁₀⟩⟩,
          ⟨⟨hc_b_G10.coprime_dvd_left hdvd_ta_b,
            hc_b_G10.coprime_dvd_left hdvd_ta1_b,
            hc_b_G10.coprime_dvd_left hdvd_2ta1_b⟩,
           ⟨hc_d_G01.coprime_dvd_left hdvd_uc_d,
            hc_d_G01.coprime_dvd_left hdvd_uc1_d,
            hc_d_G01.coprime_dvd_left hdvd_2uc1_d⟩,
           ⟨hc_b_G22.coprime_dvd_left hdvd_ta_b,
            hc_b_G22.coprime_dvd_left hdvd_ta1_b,
            hc_b_G22.coprime_dvd_left hdvd_2ta1_b⟩,
           ⟨hc_d_G22.coprime_dvd_left hdvd_uc_d,
            hc_d_G22.coprime_dvd_left hdvd_uc1_d,
            hc_d_G22.coprime_dvd_left hdvd_2uc1_d⟩⟩⟩⟩

/-- **Three-Layer Cross-Domain Complementary Remainder Orthogonality and Divisor GCD
Collapse Theorem (Theorem 332)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Cross-Domain Divisor Pair $\gcd(b, d)$ Absorption and $(0, 0)$ Remainder Collapse**:
   - $\gcd(b, d) \mid G_{00}$ and $\gcd(\gcd(b, d), G_{00}) = \gcd(\gcd(b, d), G_{\text{tot}}) = \gcd(b, d)$,
   - $\gcd(\gcd(t_a, \bar{t}_a), \gcd(u_c, r_c)) = \gcd(b, d)$,
   - $\gcd(\gcd(b, G_{\text{tot}}), \gcd(d, G_{\text{tot}})) = \gcd(b, d)$.
2. **Cross-Domain $3 \times 3$ Complementary Remainder Orthogonality**:
   Between $(A_0, A_1, A_2) = (\gcd(t_a, \bar{t}_a), \gcd(t_a + 1, \bar{t}_a - 1), \gcd(2 t_a + 1, 2 \bar{t}_a - 1))$
   and $(B_0, B_1, B_2) = (\gcd(u_c, r_c), \gcd(u_c + 1, r_c - 1), \gcd(2 u_c + 1, 2 r_c - 1))$,
   $A_1, A_2$ are coprime to $d$ (and hence to $B_0, B_1, B_2$), $B_1, B_2$ are coprime to $b$
   (and hence to $A_0, A_1, A_2$), so all 8 off-origin pairs $(i, j) \ne (0, 0)$ are coprime.
3. **Cross-Domain Full Modulo-$b$ and Modulo-$d$ Form I Triple Joint GCD Collapse to $\gcd(b, d)$**:
   $$\gcd\Big(\gcd\big(t_a(t_a + 1)(2 t_a + 1),\, b\big),\, \gcd\big(u_c(u_c + 1)(2 u_c + 1),\, d\big)\Big) = \gcd(b, d),$$
   $$\gcd\Big(\gcd\big((\bar{t}_a - 1)\bar{t}_a(2 \bar{t}_a - 1),\, b\big),\, \gcd\big((r_c - 1)r_c(2 r_c - 1),\, d\big)\Big) = \gcd(b, d),$$
   $$\gcd\Big(\gcd\big(b,\, q(q + 1)(2q + 1)\big),\, \gcd\big(p(p - 1)(2p - 1),\, d\big)\Big) = \gcd(b, d).$$ -/
theorem three_layer_cross_domain_complementary_orthogonality_and_divisor_gcd_collapse_of_lt_Q₃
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
    q = c * d →
    -- 1. Cross-domain divisor pair gcd(b, d) absorption and (0, 0) remainder collapse
    (((Nat.gcd b d ∣ G₀₀ ∧ Nat.gcd (Nat.gcd b d) G₀₀ = Nat.gcd b d ∧
       Nat.gcd (Nat.gcd b d) G_tot = Nat.gcd b d) ∧
      Nat.gcd (Nat.gcd t_a tbar_a) (Nat.gcd u_c r_c) = Nat.gcd b d ∧
      Nat.gcd (Nat.gcd b G_tot) (Nat.gcd d G_tot) = Nat.gcd b d) ∧
     -- 2. Cross-domain 3×3 complementary remainder orthogonality (all 8 off-origin pairs coprime)
     (((Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) d ∧
        Nat.Coprime (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) d) ∧
       (Nat.Coprime (Nat.gcd (u_c + 1) (r_c - 1)) b ∧
        Nat.Coprime (Nat.gcd (2 * u_c + 1) (2 * r_c - 1)) b)) ∧
      ((Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) (Nat.gcd u_c r_c) ∧
        Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) (Nat.gcd (u_c + 1) (r_c - 1)) ∧
        Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) (Nat.gcd (2 * u_c + 1) (2 * r_c - 1))) ∧
       (Nat.Coprime (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) (Nat.gcd u_c r_c) ∧
        Nat.Coprime (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) (Nat.gcd (u_c + 1) (r_c - 1)) ∧
        Nat.Coprime (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) (Nat.gcd (2 * u_c + 1) (2 * r_c - 1))) ∧
       (Nat.Coprime (Nat.gcd t_a tbar_a) (Nat.gcd (u_c + 1) (r_c - 1)) ∧
        Nat.Coprime (Nat.gcd t_a tbar_a) (Nat.gcd (2 * u_c + 1) (2 * r_c - 1)))))) ∧
    -- 3. Cross-domain full mod-b and mod-d Form I triple joint GCD collapse to gcd(b, d)
    (Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) b)
       (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) d) = Nat.gcd b d ∧
     Nat.gcd (Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) b)
       (Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) d) = Nat.gcd b d ∧
     Nat.gcd (Nat.gcd b (q * (q + 1) * (2 * q + 1)))
       (Nat.gcd (p * (p - 1) * (2 * p - 1)) d) = Nat.gcd b d) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_328 := three_layer_complementary_remainder_reflection_and_middle_shift_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_328_pr := h_328.1.2.1
  have h_328_fl := h_328.1.2.2
  clear h_328
  have h_331 := three_layer_divisor_global_remainder_absorption_and_triple_congruence_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_331_b := h_331.1.1
  have h_331_d := h_331.1.2
  clear h_331
  have h_gcd_3 : ∀ A B G : ℕ, Nat.gcd (Nat.gcd A B) G = Nat.gcd (Nat.gcd A G) (Nat.gcd B G) := by
    intro A B G
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ G) (Nat.gcd_dvd_left A B)) (Nat.gcd_dvd_right _ G))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ G) (Nat.gcd_dvd_right A B)) (Nat.gcd_dvd_right _ G))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left A G))
                     (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left B G)))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right A G))
  -- 1. Cross-domain divisor pair gcd(b, d) absorption
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have hbd_dvd_G00 : Nat.gcd b d ∣ G₀₀ :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left b d) hb_dvd_p) (dvd_trans (Nat.gcd_dvd_right b d) hd_dvd_q)
  have hbd_G00 : Nat.gcd (Nat.gcd b d) G₀₀ = Nat.gcd b d := Nat.gcd_eq_left hbd_dvd_G00
  have hbd_dvd_Gtot : Nat.gcd b d ∣ G_tot :=
    dvd_trans hbd_dvd_G00
      (dvd_trans (dvd_mul_right G₀₀ G₀₁) (dvd_trans (dvd_mul_right _ G₁₀) (dvd_mul_right _ G₂₂)))
  have hbd_Gtot : Nat.gcd (Nat.gcd b d) G_tot = Nat.gcd b d := Nat.gcd_eq_left hbd_dvd_Gtot
  have h_00_bd : Nat.gcd (Nat.gcd t_a tbar_a) (Nat.gcd u_c r_c) = Nat.gcd b d := by
    rw [h_331_b.1.1.trans h_331_b.1.2, h_331_d.1.1.trans h_331_d.1.2,
        ← h_gcd_3 b d G₀₀, hbd_G00]
  have h_Gtot_bd : Nat.gcd (Nat.gcd b G_tot) (Nat.gcd d G_tot) = Nat.gcd b d := by
    rw [← h_gcd_3 b d G_tot, hbd_Gtot]
  -- 2. Cross-domain 3×3 complementary remainder orthogonality
  have hc_q_q1 : Nat.Coprime q (q + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right q)
  have hc_q_2q1 : Nat.Coprime q (2 * q + 1) := by
    rw [show 2 * q + 1 = 1 + 2 * q by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right q
  have hc_p_p1 : Nat.Coprime p (p - 1) := by
    refine Nat.coprime_of_dvd' (fun k hk hkp hkp1 => ?_)
    have hid : (p - 1) + 1 = p := by omega
    exact (Nat.dvd_add_right hkp1).mp (hid.symm ▸ hkp)
  have hc_p_2p1 : Nat.Coprime p (2 * p - 1) := by
    refine Nat.coprime_of_dvd' (fun k hk hkp hk2p => ?_)
    have hk2 : k ∣ 2 * p := dvd_mul_of_dvd_right hkp 2
    have hid : (2 * p - 1) + 1 = 2 * p := by omega
    exact (Nat.dvd_add_right hk2p).mp (hid.symm ▸ hk2)
  have hc_ta1_d : Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) d := by
    rw [h_331_b.2.1.1]
    exact (hc_q_q1.symm.coprime_dvd_left (Nat.gcd_dvd_right b (q + 1))).coprime_dvd_right hd_dvd_q
  have hc_2ta1_d : Nat.Coprime (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) d := by
    rw [h_331_b.2.2.1]
    exact (hc_q_2q1.symm.coprime_dvd_left (Nat.gcd_dvd_right b (2 * q + 1))).coprime_dvd_right hd_dvd_q
  have hc_uc1_b : Nat.Coprime (Nat.gcd (u_c + 1) (r_c - 1)) b := by
    rw [h_331_d.2.1.1]
    exact (hc_p_p1.symm.coprime_dvd_left (Nat.gcd_dvd_left (p - 1) d)).coprime_dvd_right hb_dvd_p
  have hc_2uc1_b : Nat.Coprime (Nat.gcd (2 * u_c + 1) (2 * r_c - 1)) b := by
    rw [h_331_d.2.2.1]
    exact (hc_p_2p1.symm.coprime_dvd_left (Nat.gcd_dvd_left (2 * p - 1) d)).coprime_dvd_right hb_dvd_p
  have hdvd_ta_b : Nat.gcd t_a tbar_a ∣ b := h_328_pr.2.1.1 ▸ Nat.gcd_dvd_right t_a b
  have hdvd_uc_d : Nat.gcd u_c r_c ∣ d := h_328_fl.2.1.1 ▸ Nat.gcd_dvd_right u_c d
  have hdvd_uc1_d : Nat.gcd (u_c + 1) (r_c - 1) ∣ d := h_328_fl.2.2.1.1 ▸ Nat.gcd_dvd_right (u_c + 1) d
  have hdvd_2uc1_d : Nat.gcd (2 * u_c + 1) (2 * r_c - 1) ∣ d :=
    h_328_fl.2.2.2.1.1 ▸ Nat.gcd_dvd_right (2 * u_c + 1) d
  have hc_10 : Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) (Nat.gcd u_c r_c) :=
    hc_ta1_d.coprime_dvd_right hdvd_uc_d
  have hc_11 : Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) (Nat.gcd (u_c + 1) (r_c - 1)) :=
    hc_ta1_d.coprime_dvd_right hdvd_uc1_d
  have hc_12 : Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) (Nat.gcd (2 * u_c + 1) (2 * r_c - 1)) :=
    hc_ta1_d.coprime_dvd_right hdvd_2uc1_d
  have hc_20 : Nat.Coprime (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) (Nat.gcd u_c r_c) :=
    hc_2ta1_d.coprime_dvd_right hdvd_uc_d
  have hc_21 : Nat.Coprime (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) (Nat.gcd (u_c + 1) (r_c - 1)) :=
    hc_2ta1_d.coprime_dvd_right hdvd_uc1_d
  have hc_22 : Nat.Coprime (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) (Nat.gcd (2 * u_c + 1) (2 * r_c - 1)) :=
    hc_2ta1_d.coprime_dvd_right hdvd_2uc1_d
  have hc_01 : Nat.Coprime (Nat.gcd t_a tbar_a) (Nat.gcd (u_c + 1) (r_c - 1)) :=
    hc_uc1_b.symm.coprime_dvd_left hdvd_ta_b
  have hc_02 : Nat.Coprime (Nat.gcd t_a tbar_a) (Nat.gcd (2 * u_c + 1) (2 * r_c - 1)) :=
    hc_2uc1_b.symm.coprime_dvd_left hdvd_ta_b
  -- 3. Cross-domain full mod-b and mod-d Form I triple joint GCD collapse to gcd(b, d)
  have h_gcd_orth : ∀ A₀ A₁ B₀ B₁ : ℕ,
      Nat.Coprime A₁ (B₀ * B₁) → Nat.Coprime (A₀ * A₁) B₁ →
      Nat.gcd (A₀ * A₁) (B₀ * B₁) = Nat.gcd A₀ B₀ := by
    intro A₀ A₁ B₀ B₁ hcA₁ hcB₁
    apply Nat.dvd_antisymm
    · have hd1 : Nat.gcd (A₀ * A₁) (B₀ * B₁) ∣ A₀ * A₁ := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (A₀ * A₁) (B₀ * B₁) ∣ B₀ * B₁ := Nat.gcd_dvd_right _ _
      have hc1 : Nat.Coprime (Nat.gcd (A₀ * A₁) (B₀ * B₁)) A₁ :=
        hcA₁.symm.coprime_dvd_left hd2
      have hc2 : Nat.Coprime (Nat.gcd (A₀ * A₁) (B₀ * B₁)) B₁ :=
        hcB₁.coprime_dvd_left hd1
      exact Nat.dvd_gcd (hc1.dvd_of_dvd_mul_right hd1) (hc2.dvd_of_dvd_mul_right hd2)
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left A₀ B₀) (dvd_mul_right A₀ A₁))
        (dvd_trans (Nat.gcd_dvd_right A₀ B₀) (dvd_mul_right B₀ B₁))
  have h_tr_bd1 :
      Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) b)
        (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) d) = Nat.gcd b d := by
    rw [h_328_pr.2.2.2.2.1, h_328_fl.2.2.2.2.1,
        mul_assoc (Nat.gcd t_a tbar_a), mul_assoc (Nat.gcd u_c r_c),
        h_gcd_orth _ _ _ _
          ((hc_10.mul_right (hc_11.mul_right hc_12)).mul_left (hc_20.mul_right (hc_21.mul_right hc_22)))
          ((hc_01.mul_right hc_02).mul_left ((hc_11.mul_right hc_12).mul_left (hc_21.mul_right hc_22))),
        h_00_bd]
  have h_tr_bd2 :
      Nat.gcd (Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) b)
        (Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) d) = Nat.gcd b d := by
    rw [h_328_pr.2.2.2.2.2, h_328_fl.2.2.2.2.2,
        ← h_328_pr.2.2.2.2.1, ← h_328_fl.2.2.2.2.1, h_tr_bd1]
  have h_tr_bd3 :
      Nat.gcd (Nat.gcd b (q * (q + 1) * (2 * q + 1)))
        (Nat.gcd (p * (p - 1) * (2 * p - 1)) d) = Nat.gcd b d := by
    rw [← h_331_b.2.2.2.2.2.1, ← h_331_d.2.2.2.2.2.1, h_tr_bd1]
  exact ⟨⟨⟨⟨hbd_dvd_G00, hbd_G00, hbd_Gtot⟩, h_00_bd, h_Gtot_bd⟩,
          ⟨⟨⟨hc_ta1_d, hc_2ta1_d⟩, ⟨hc_uc1_b, hc_2uc1_b⟩⟩,
           ⟨⟨hc_10, hc_11, hc_12⟩, ⟨hc_20, hc_21, hc_22⟩, ⟨hc_01, hc_02⟩⟩⟩⟩,
         ⟨h_tr_bd1, h_tr_bd2, h_tr_bd3⟩⟩

/-- **Three-Layer Cross-Domain Resonant-Window Joint GCD Decomposition Theorem (Theorem 333)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Unconditional Cross-Domain Resonant-Window Joint GCDs $(W_U(t_a), W_W(u_c))$ and $(W_{\bar{U}}(\bar{t}_a), W_W(u_c))$**:
   Their joint GCDs across $G_{00}, G_{01}, G_{10}, G_{22}, G_{\text{tot}}$ collapse to pure
   cross-domain remainder GCDs in $(t_a, u_c)$ and $(\bar{t}_a, u_c)$.
2. **Conditional Cross-Domain Resonant-Window Joint GCDs $(W_U(t_a), W_{\bar{W}}(r_c))$ and $(W_{\bar{U}}(\bar{t}_a), W_{\bar{W}}(r_c))$**:
   Under $1 \le k_c$, their joint GCDs across $G_{00}, G_{01}, G_{10}, G_{22}, G_{\text{tot}}$
   collapse to pure cross-domain remainder GCDs in $(t_a, r_c)$ and $(\bar{t}_a, r_c)$.
3. **Complete Four-Branch Total Resonant-Window GCD $\gcd(\gcd(W_U, W_{\bar{U}}), \gcd(W_W, W_{\bar{W}}))$**:
   Under $1 \le k_c$, the simultaneous GCD of all four resonant windows across
   $G_{00}, G_{01}, G_{10}, G_{22}, G_{\text{tot}}$ decomposes into the 4-branch pure remainder
   GCDs in $(t_a, \bar{t}_a, u_c, r_c)$. -/
theorem three_layer_cross_domain_resonant_window_joint_gcds_of_lt_Q₃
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
    let W_U := Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1))
      ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1))
    let W_Ubar := Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
      (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
        ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p)))
    let W_W := Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
      (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
        ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q)))
    let W_Wbar := Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1))
      ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1))
    q = c * d →
    -- 1. Unconditional cross-domain resonant-window joint GCDs (W_U, W_W) and (W_Ubar, W_W)
    (((Nat.gcd (Nat.gcd W_U W_W) G₀₀ =
         Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (u_c * (u_c + 1) * (2 * u_c + 1))) G₀₀ ∧
       Nat.gcd (Nat.gcd W_U W_W) G₀₁ =
         Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
           ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₀₁ ∧
       Nat.gcd (Nat.gcd W_U W_W) G₁₀ =
         Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
           ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₁₀ ∧
       Nat.gcd (Nat.gcd W_U W_W) G₂₂ =
         Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
           ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))) G₂₂ ∧
       Nat.gcd (Nat.gcd W_U W_W) G_tot =
         Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (u_c * (u_c + 1) * (2 * u_c + 1))) G₀₀ *
         Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
           ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₀₁ *
         Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
           ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₁₀ *
         Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
           ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))) G₂₂) ∧
      (Nat.gcd (Nat.gcd W_Ubar W_W) G₀₀ =
         Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (u_c * (u_c + 1) * (2 * u_c + 1))) G₀₀ ∧
       Nat.gcd (Nat.gcd W_Ubar W_W) G₀₁ =
         Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
           ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₀₁ ∧
       Nat.gcd (Nat.gcd W_Ubar W_W) G₁₀ =
         Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
           ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₁₀ ∧
       Nat.gcd (Nat.gcd W_Ubar W_W) G₂₂ =
         Nat.gcd (Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))
           ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))) G₂₂ ∧
       Nat.gcd (Nat.gcd W_Ubar W_W) G_tot =
         Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (u_c * (u_c + 1) * (2 * u_c + 1))) G₀₀ *
         Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
           ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₀₁ *
         Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
           ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₁₀ *
         Nat.gcd (Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))
           ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))) G₂₂)) ∧
     -- 2. Conditional cross-domain resonant-window joint GCDs (W_U, W_Wbar) and (W_Ubar, W_Wbar)
     (1 ≤ k_c →
      (Nat.gcd (Nat.gcd W_U W_Wbar) G₀₀ =
         Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ ∧
       Nat.gcd (Nat.gcd W_U W_Wbar) G₀₁ =
         Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
           (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₀₁ ∧
       Nat.gcd (Nat.gcd W_U W_Wbar) G₁₀ =
         Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
           (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₁₀ ∧
       Nat.gcd (Nat.gcd W_U W_Wbar) G₂₂ =
         Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
           (r_c * (2 * r_c - 1) * (2 * r_c + 1))) G₂₂ ∧
       Nat.gcd (Nat.gcd W_U W_Wbar) G_tot =
         Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ *
         Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
           (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₀₁ *
         Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
           (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₁₀ *
         Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
           (r_c * (2 * r_c - 1) * (2 * r_c + 1))) G₂₂) ∧
      (Nat.gcd (Nat.gcd W_Ubar W_Wbar) G₀₀ =
         Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ ∧
       Nat.gcd (Nat.gcd W_Ubar W_Wbar) G₀₁ =
         Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
           (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₀₁ ∧
       Nat.gcd (Nat.gcd W_Ubar W_Wbar) G₁₀ =
         Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
           (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₁₀ ∧
       Nat.gcd (Nat.gcd W_Ubar W_Wbar) G₂₂ =
         Nat.gcd (Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))
           (r_c * (2 * r_c - 1) * (2 * r_c + 1))) G₂₂ ∧
       Nat.gcd (Nat.gcd W_Ubar W_Wbar) G_tot =
         Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ *
         Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
           (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₀₁ *
         Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
           (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₁₀ *
         Nat.gcd (Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))
           (r_c * (2 * r_c - 1) * (2 * r_c + 1))) G₂₂))) ∧
    -- 3. Complete 4-branch total resonant-window GCD across G₀₀, G₀₁, G₁₀, G₂₂, G_tot
    (1 ≤ k_c →
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G₀₀ =
        Nat.gcd (Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)))
          (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1)))) G₀₀ ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G₀₁ =
        Nat.gcd (Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
            (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6))
          (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6))) G₀₁ ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G₁₀ =
        Nat.gcd (Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
            (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6))
          (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6))) G₁₀ ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G₂₂ =
        Nat.gcd (Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
            (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)))
          (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))
            (r_c * (2 * r_c - 1) * (2 * r_c + 1)))) G₂₂ ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G_tot =
        Nat.gcd (Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)))
          (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1)))) G₀₀ *
        Nat.gcd (Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
            (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6))
          (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6))) G₀₁ *
        Nat.gcd (Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
            (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6))
          (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6))) G₁₀ *
        Nat.gcd (Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
            (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)))
          (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))
            (r_c * (2 * r_c - 1) * (2 * r_c + 1)))) G₂₂) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot W_U W_Ubar W_W W_Wbar hq_fac
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul4 := h_317.1.1
  clear h_317
  have h_325 := three_layer_ninefold_window_global_remainder_and_resonant_shift_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_325_res := h_325.2
  clear h_325
  have h_330 := three_layer_joint_complementary_resonant_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_330_pr := h_330.1.2
  have h_330_fl := h_330.2
  clear h_330
  have h_gcd_3 : ∀ A B G : ℕ, Nat.gcd (Nat.gcd A B) G = Nat.gcd (Nat.gcd A G) (Nat.gcd B G) := by
    intro A B G
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ G) (Nat.gcd_dvd_left A B)) (Nat.gcd_dvd_right _ G))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ G) (Nat.gcd_dvd_right A B)) (Nat.gcd_dvd_right _ G))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left A G))
                     (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left B G)))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right A G))
  have h_gcd_pair : ∀ A B C D G : ℕ,
      Nat.gcd A G = Nat.gcd C G → Nat.gcd B G = Nat.gcd D G →
      Nat.gcd (Nat.gcd A B) G = Nat.gcd (Nat.gcd C D) G := by
    intro A B C D G hA hB; rw [h_gcd_3 A B G, hA, hB, ← h_gcd_3 C D G]
  refine ⟨⟨⟨?_, ?_⟩, fun hkc => ⟨?_, ?_⟩⟩, fun hkc => ?_⟩
  · -- 1.1. (W_U, W_W)
    have h00 := h_gcd_pair _ _ _ _ G₀₀ h_325_res.1.1.1 h_325_res.2.1.1
    have h01 := h_gcd_pair _ _ _ _ G₀₁ h_330_pr.1.1.1 h_330_fl.1.1
    have h10 := h_gcd_pair _ _ _ _ G₁₀ h_330_pr.1.1.2 h_330_fl.1.2
    have h22 := h_gcd_pair _ _ _ _ G₂₂ h_325_res.1.1.2 h_325_res.2.1.2
    refine ⟨h00, h01, h10, h22, ?_⟩
    rw [h_mul4 (Nat.gcd W_U W_W), h00, h01, h10, h22]
  · -- 1.2. (W_Ubar, W_W)
    have h00 := h_gcd_pair _ _ _ _ G₀₀ h_325_res.1.2.1 h_325_res.2.1.1
    have h01 := h_gcd_pair _ _ _ _ G₀₁ h_330_pr.1.2.1 h_330_fl.1.1
    have h10 := h_gcd_pair _ _ _ _ G₁₀ h_330_pr.1.2.2 h_330_fl.1.2
    have h22 := h_gcd_pair _ _ _ _ G₂₂ h_325_res.1.2.2 h_325_res.2.1.2
    refine ⟨h00, h01, h10, h22, ?_⟩
    rw [h_mul4 (Nat.gcd W_Ubar W_W), h00, h01, h10, h22]
  · -- 2.1. (W_U, W_Wbar) under 1 ≤ k_c
    have h00 := h_gcd_pair _ _ _ _ G₀₀ h_325_res.1.1.1 (h_325_res.2.2 hkc).1
    have h01 := h_gcd_pair _ _ _ _ G₀₁ h_330_pr.1.1.1 (h_330_fl.2 hkc).1.1
    have h10 := h_gcd_pair _ _ _ _ G₁₀ h_330_pr.1.1.2 (h_330_fl.2 hkc).1.2
    have h22 := h_gcd_pair _ _ _ _ G₂₂ h_325_res.1.1.2 (h_325_res.2.2 hkc).2
    refine ⟨h00, h01, h10, h22, ?_⟩
    rw [h_mul4 (Nat.gcd W_U W_Wbar), h00, h01, h10, h22]
  · -- 2.2. (W_Ubar, W_Wbar) under 1 ≤ k_c
    have h00 := h_gcd_pair _ _ _ _ G₀₀ h_325_res.1.2.1 (h_325_res.2.2 hkc).1
    have h01 := h_gcd_pair _ _ _ _ G₀₁ h_330_pr.1.2.1 (h_330_fl.2 hkc).1.1
    have h10 := h_gcd_pair _ _ _ _ G₁₀ h_330_pr.1.2.2 (h_330_fl.2 hkc).1.2
    have h22 := h_gcd_pair _ _ _ _ G₂₂ h_325_res.1.2.2 (h_325_res.2.2 hkc).2
    refine ⟨h00, h01, h10, h22, ?_⟩
    rw [h_mul4 (Nat.gcd W_Ubar W_Wbar), h00, h01, h10, h22]
  · -- 3. Complete 4-branch total resonant-window GCD under 1 ≤ k_c
    have h00 := h_gcd_pair _ _ _ _ G₀₀ h_330_pr.2.1 (h_330_fl.2 hkc).2.1
    have h01 := h_gcd_pair _ _ _ _ G₀₁ h_330_pr.2.2.1 (h_330_fl.2 hkc).2.2.1
    have h10 := h_gcd_pair _ _ _ _ G₁₀ h_330_pr.2.2.2.1 (h_330_fl.2 hkc).2.2.2.1
    have h22 := h_gcd_pair _ _ _ _ G₂₂ h_330_pr.2.2.2.2.1 (h_330_fl.2 hkc).2.2.2.2.1
    refine ⟨h00, h01, h10, h22, ?_⟩
    rw [h_mul4 (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)), h00, h01, h10, h22]

/-- **Three-Layer Resonant-Window Divisor Reduction and Cross-Domain GCD Collapse Theorem (Theorem 334)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Modulo-$M$ Reduction of Shifted and Absolute-Difference Form I Triples when $M \mid N$**:
   For any $N, K, M \in \mathbb{N}$ with $M \mid N$:
   - $\gcd(N + K, M) = \gcd((N - K) + (K - N), M) = \gcd(K, M)$,
   - $\gcd((N + K)(N + (K + 1))(2(N + K) + 1), M) = \gcd(K(K + 1)(2K + 1), M)$,
   - $\gcd(((N - K) + (K - N))((N - (K + 1)) + ((K + 1) - N))((2N - (2K + 1)) + ((2K + 1) - 2N)), M)
     = \gcd(K(K + 1)(2K + 1), M)$.
2. **Exact Divisor Reduction of Individual and Joint Complementary Resonant Windows**:
   Unconditionally across all four resonant windows $W_U(t_a), W_{\bar{U}}(\bar{t}_a), W_W(u_c), W_{\bar{W}}(r_c)$:
   - $\gcd(W_U, b) = \gcd(t_a(t_a + 1)(2 t_a + 1), b) = \gcd((\bar{t}_a - 1)\bar{t}_a(2 \bar{t}_a - 1), b)
     = \gcd(b, q(q + 1)(2q + 1))$ and $\gcd(W_{\bar{U}}, b) = \gcd(\bar{t}_a(\bar{t}_a + 1)(2 \bar{t}_a + 1), b)$,
   - $\gcd(W_W, d) = \gcd(u_c(u_c + 1)(2 u_c + 1), d) = \gcd((r_c - 1)r_c(2 r_c - 1), d)
     = \gcd(p(p - 1)(2p - 1), d)$ and $\gcd(W_{\bar{W}}, d) = \gcd(r_c(r_c + 1)(2 r_c + 1), d)$,
   - Modulo $b$, $W_U$ and $W_{\bar{U}}$ reduce to adjacent Form I triples at $\bar{t}_a - 1$ and $\bar{t}_a$, so
     $$\gcd(\gcd(W_U, W_{\bar{U}}), b) = \gcd\big(\bar{t}_a \gcd((\bar{t}_a - 1)(2 \bar{t}_a - 1), 6),\, b\big)
       = \gcd(t_a, \bar{t}_a) \cdot \gcd(t_a + 1, \gcd(6, b)) \cdot \gcd(2 t_a + 1, \gcd(6, b)),$$
   - Modulo $d$, $W_W$ and $W_{\bar{W}}$ reduce to adjacent Form I triples at $r_c - 1$ and $r_c$, so
     $$\gcd(\gcd(W_W, W_{\bar{W}}), d) = \gcd\big(r_c \gcd((r_c - 1)(2 r_c - 1), 6),\, d\big)
       = \gcd(u_c, r_c) \cdot \gcd(u_c + 1, \gcd(6, d)) \cdot \gcd(2 u_c + 1, \gcd(6, d)).$$
3. **Cross-Domain Resonant-Window Divisor GCD Collapse to $\gcd(b, d)$**:
   $$\gcd\big(\gcd(W_U, b),\, \gcd(W_W, d)\big) = \gcd(b, d),$$
   $$\gcd\Big(\gcd(\gcd(W_U, W_{\bar{U}}), b),\, \gcd(\gcd(W_W, W_{\bar{W}}), d)\Big) = \gcd(b, d).$$ -/
theorem three_layer_resonant_window_divisor_reduction_and_cross_domain_gcd_of_lt_Q₃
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
    let W_U := Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1))
      ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1))
    let W_Ubar := Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
      (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
        ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p)))
    let W_W := Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
      (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
        ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q)))
    let W_Wbar := Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1))
      ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1))
    q = c * d →
    -- 1. Universal mod-M reduction of shifted and absolute-difference Form I triples when M ∣ N
    ((∀ N K M : ℕ, M ∣ N →
        (Nat.gcd (N + K) M = Nat.gcd K M ∧
         Nat.gcd ((N - K) + (K - N)) M = Nat.gcd K M) ∧
        Nat.gcd ((N + K) * (N + (K + 1)) * (2 * (N + K) + 1)) M =
          Nat.gcd (K * (K + 1) * (2 * K + 1)) M ∧
        Nat.gcd (((N - K) + (K - N)) * ((N - (K + 1)) + ((K + 1) - N)) *
          ((2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N))) M =
          Nat.gcd (K * (K + 1) * (2 * K + 1)) M) ∧
     -- 2. Exact divisor reduction of individual and joint complementary resonant windows
     (((Nat.gcd W_U b = Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) b ∧
        Nat.gcd W_U b = Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) b ∧
        Nat.gcd W_U b = Nat.gcd b (q * (q + 1) * (2 * q + 1))) ∧
       Nat.gcd W_Ubar b = Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) b ∧
       (Nat.gcd (Nat.gcd W_U W_Ubar) b =
          Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) b ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) b =
          Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (Nat.gcd 6 b) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 b))) ∧
      ((Nat.gcd W_W d = Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) d ∧
        Nat.gcd W_W d = Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) d ∧
        Nat.gcd W_W d = Nat.gcd (p * (p - 1) * (2 * p - 1)) d) ∧
       Nat.gcd W_Wbar d = Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) d ∧
       (Nat.gcd (Nat.gcd W_W W_Wbar) d =
          Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) d ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) d =
          Nat.gcd u_c r_c * Nat.gcd (u_c + 1) (Nat.gcd 6 d) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 d))))) ∧
    -- 3. Cross-domain resonant-window divisor GCD collapse to gcd(b, d)
    (Nat.gcd (Nat.gcd W_U b) (Nat.gcd W_W d) = Nat.gcd b d ∧
     Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) b) (Nat.gcd (Nat.gcd W_W W_Wbar) d) = Nat.gcd b d) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c W_U W_Ubar W_W W_Wbar hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formI := h_317.1.2.1
  clear h_317
  have h_321 := three_layer_unconditional_abs_diff_consecutive_and_sixfold_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac 0
  have h_abs_formI := h_321.1.1
  clear h_321
  have h_326 := three_layer_adjacent_form_one_and_complete_resonant_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_adj_formI := h_326.1.1
  clear h_326
  have h_327 := three_layer_form_one_mod_six_dichotomy_and_twelvefold_resonant_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mod6 := h_327.1.1
  clear h_327
  have h_328 := three_layer_complementary_remainder_reflection_and_middle_shift_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_328_pr := h_328.1.2.1
  have h_328_fl := h_328.1.2.2
  clear h_328
  have h_331 := three_layer_divisor_global_remainder_absorption_and_triple_congruence_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_331_b := h_331.1.1
  have h_331_d := h_331.1.2
  clear h_331
  have h_332 := three_layer_cross_domain_complementary_orthogonality_and_divisor_gcd_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_00_bd := h_332.1.1.2.1
  have h_tr_bd1 := h_332.2.1
  clear h_332
  -- 1. Universal mod-M reduction of shifted and absolute-difference Form I triples
  have h_mod_shift : ∀ N K M : ℕ, M ∣ N → Nat.gcd (N + K) M = Nat.gcd K M := by
    intro N K M hMN
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (N + K) M)
      exact (Nat.dvd_add_right (dvd_trans (Nat.gcd_dvd_right (N + K) M) hMN)).mp
        (Nat.gcd_dvd_left (N + K) M)
    · exact Nat.dvd_gcd
        (dvd_add (dvd_trans (Nat.gcd_dvd_right K M) hMN) (Nat.gcd_dvd_left K M))
        (Nat.gcd_dvd_right K M)
  have h_mod_abs : ∀ N K M : ℕ, M ∣ N → Nat.gcd ((N - K) + (K - N)) M = Nat.gcd K M := by
    intro N K M hMN
    rcases le_or_gt K N with hKN | hNK
    · have habs : (N - K) + (K - N) = N - K := by omega
      have hsum : (N - K) + K = N := by omega
      rw [habs]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (N - K) M)
        exact (Nat.dvd_add_right (Nat.gcd_dvd_left (N - K) M)).mp
          (hsum.symm ▸ dvd_trans (Nat.gcd_dvd_right (N - K) M) hMN)
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right K M)
        exact (Nat.dvd_add_left (Nat.gcd_dvd_left K M)).mp
          (hsum.symm ▸ dvd_trans (Nat.gcd_dvd_right K M) hMN)
    · have habs : (N - K) + (K - N) = K - N := by omega
      have hsum : (K - N) + N = K := by omega
      rw [habs]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (K - N) M)
        have hd : Nat.gcd (K - N) M ∣ (K - N) + N :=
          dvd_add (Nat.gcd_dvd_left (K - N) M)
            (dvd_trans (Nat.gcd_dvd_right (K - N) M) hMN)
        rwa [hsum] at hd
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right K M)
        exact (Nat.dvd_add_left (dvd_trans (Nat.gcd_dvd_right K M) hMN)).mp
          (hsum.symm ▸ Nat.gcd_dvd_left K M)
  have h_formI_shift : ∀ N K M : ℕ, M ∣ N →
      Nat.gcd ((N + K) * (N + (K + 1)) * (2 * (N + K) + 1)) M =
        Nat.gcd (K * (K + 1) * (2 * K + 1)) M := by
    intro N K M hMN
    have hM2N : M ∣ 2 * N := dvd_mul_of_dvd_right hMN 2
    have hf := (h_formI (N + K) M).1
    rw [show N + K + 1 = N + (K + 1) by ring] at hf
    rw [hf, (h_formI K M).1,
        h_mod_shift N K M hMN,
        h_mod_shift N (K + 1) M hMN,
        show 2 * (N + K) + 1 = 2 * N + (2 * K + 1) by ring,
        h_mod_shift (2 * N) (2 * K + 1) M hM2N]
  have h_formI_abs : ∀ N K M : ℕ, M ∣ N →
      Nat.gcd (((N - K) + (K - N)) * ((N - (K + 1)) + ((K + 1) - N)) *
        ((2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N))) M =
        Nat.gcd (K * (K + 1) * (2 * K + 1)) M := by
    intro N K M hMN
    have hM2N : M ∣ 2 * N := dvd_mul_of_dvd_right hMN 2
    rw [← (h_abs_formI N K M).2.2, (h_formI K M).1,
        h_mod_abs N K M hMN,
        h_mod_abs N (K + 1) M hMN,
        h_mod_abs (2 * N) (2 * K + 1) M hM2N]
  -- 2. Exact divisor reduction of individual and joint complementary resonant windows
  have h_gcd_dvd_left : ∀ A B M : ℕ, M ∣ A → Nat.gcd (Nat.gcd A B) M = Nat.gcd B M := by
    intro A B M hMA
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ M) (Nat.gcd_dvd_right A B))
        (Nat.gcd_dvd_right _ M)
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right B M) hMA) (Nat.gcd_dvd_left B M))
        (Nat.gcd_dvd_right B M)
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
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have hb_dvd_Q_U : b ∣ (b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1) :=
    dvd_trans ⟨q_a, rfl⟩
      (dvd_trans (dvd_mul_left (b * q_a) (b * q_a - 1)) (dvd_mul_right _ (2 * b * q_a - 1)))
  have hb_dvd_Q_Ubar : b ∣ (b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1) :=
    dvd_trans ⟨q_a + 1, rfl⟩
      (dvd_trans (dvd_mul_right (b * (q_a + 1)) _) (dvd_mul_right _ _))
  have hd_dvd_Q_W : d ∣ (d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1) :=
    dvd_trans ⟨p_c, rfl⟩
      (dvd_trans (dvd_mul_right (d * p_c) _) (dvd_mul_right _ _))
  have hd_dvd_Q_Wbar : d ∣ (d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1) :=
    dvd_trans ⟨k_c, rfl⟩
      (dvd_trans (dvd_mul_left (d * k_c) (d * k_c - 1)) (dvd_mul_right _ (2 * d * k_c - 1)))
  have h_WU_b1 : Nat.gcd W_U b = Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) b :=
    (h_gcd_dvd_left _ _ b hb_dvd_Q_U).trans (h_formI_shift p t_a b hb_dvd_p)
  have h_WU_b2 : Nat.gcd W_U b = Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) b :=
    h_WU_b1.trans (h_328_pr.2.2.2.2.1.trans h_328_pr.2.2.2.2.2.symm)
  have h_WU_b3 : Nat.gcd W_U b = Nat.gcd b (q * (q + 1) * (2 * q + 1)) :=
    h_WU_b1.trans h_331_b.2.2.2.2.2.1
  have h_WUbar_b : Nat.gcd W_Ubar b = Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) b :=
    (h_gcd_dvd_left _ _ b hb_dvd_Q_Ubar).trans (h_formI_abs p tbar_a b hb_dvd_p)
  have h_WW_d1 : Nat.gcd W_W d = Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) d :=
    (h_gcd_dvd_left _ _ d hd_dvd_Q_W).trans (h_formI_abs q u_c d hd_dvd_q)
  have h_WW_d2 : Nat.gcd W_W d = Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) d :=
    h_WW_d1.trans (h_328_fl.2.2.2.2.1.trans h_328_fl.2.2.2.2.2.symm)
  have h_WW_d3 : Nat.gcd W_W d = Nat.gcd (p * (p - 1) * (2 * p - 1)) d :=
    h_WW_d1.trans h_331_d.2.2.2.2.2.1
  have h_WWbar_d : Nat.gcd W_Wbar d = Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) d :=
    (h_gcd_dvd_left _ _ d hd_dvd_Q_Wbar).trans (h_formI_shift q r_c d hd_dvd_q)
  have h_adj_tbar :
      Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) =
        tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6 := by
    have hadj := (h_adj_formI (tbar_a - 1)).2.2.2
    rwa [show (tbar_a - 1) + 1 = tbar_a by omega,
         show (tbar_a - 1) + 2 = tbar_a + 1 by omega,
         show 2 * (tbar_a - 1) + 1 = 2 * tbar_a - 1 by omega,
         show 2 * (tbar_a - 1) + 3 = 2 * tbar_a + 1 by omega] at hadj
  have h_adj_rc :
      Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (r_c * (r_c + 1) * (2 * r_c + 1)) =
        r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6 := by
    have hadj := (h_adj_formI (r_c - 1)).2.2.2
    rwa [show (r_c - 1) + 1 = r_c by omega,
         show (r_c - 1) + 2 = r_c + 1 by omega,
         show 2 * (r_c - 1) + 1 = 2 * r_c - 1 by omega,
         show 2 * (r_c - 1) + 3 = 2 * r_c + 1 by omega] at hadj
  have h_WUUbar_b1 :
      Nat.gcd (Nat.gcd W_U W_Ubar) b =
        Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) b := by
    rw [h_gcd_3 W_U W_Ubar b, h_WU_b2, h_WUbar_b, ← h_gcd_3 _ _ b, h_adj_tbar]
  have h_WWWbar_d1 :
      Nat.gcd (Nat.gcd W_W W_Wbar) d =
        Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) d := by
    rw [h_gcd_3 W_W W_Wbar d, h_WW_d2, h_WWbar_d, ← h_gcd_3 _ _ d, h_adj_rc]
  have h_mod6_sub1 : ∀ y M : ℕ, 1 ≤ y →
      Nat.gcd (y * Nat.gcd ((y - 1) * (2 * y - 1)) 6) M =
        Nat.gcd y M * Nat.gcd (y - 1) (Nat.gcd 6 M) * Nat.gcd (2 * y - 1) (Nat.gcd 6 M) := by
    intro y M hy
    have h := (h_mod6 (y - 1) M).2.2.2
    rwa [show (y - 1) + 1 = y by omega,
         show 2 * (y - 1) + 1 = 2 * y - 1 by omega] at h
  have h_refl_gcd6 : ∀ u v M : ℕ, u + v = M →
      Nat.gcd v (Nat.gcd 6 M) = Nat.gcd u (Nat.gcd 6 M) := by
    intro u v M huv
    have hdvd : Nat.gcd 6 M ∣ M := Nat.gcd_dvd_right 6 M
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right v (Nat.gcd 6 M))
      exact (Nat.dvd_add_left (Nat.gcd_dvd_left v (Nat.gcd 6 M))).mp
        (huv.symm ▸ dvd_trans (Nat.gcd_dvd_right v (Nat.gcd 6 M)) hdvd)
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right u (Nat.gcd 6 M))
      exact (Nat.dvd_add_right (Nat.gcd_dvd_left u (Nat.gcd 6 M))).mp
        (huv.symm ▸ dvd_trans (Nat.gcd_dvd_right u (Nat.gcd 6 M)) hdvd)
  have h_refl_gcd6_2 : ∀ u v M : ℕ, u + v = 2 * M →
      Nat.gcd v (Nat.gcd 6 M) = Nat.gcd u (Nat.gcd 6 M) := by
    intro u v M huv
    have hdvd : Nat.gcd 6 M ∣ 2 * M := dvd_mul_of_dvd_right (Nat.gcd_dvd_right 6 M) 2
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right v (Nat.gcd 6 M))
      exact (Nat.dvd_add_left (Nat.gcd_dvd_left v (Nat.gcd 6 M))).mp
        (huv.symm ▸ dvd_trans (Nat.gcd_dvd_right v (Nat.gcd 6 M)) hdvd)
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right u (Nat.gcd 6 M))
      exact (Nat.dvd_add_right (Nat.gcd_dvd_left u (Nat.gcd 6 M))).mp
        (huv.symm ▸ dvd_trans (Nat.gcd_dvd_right u (Nat.gcd 6 M)) hdvd)
  have h_WUUbar_b2 :
      Nat.gcd (Nat.gcd W_U W_Ubar) b =
        Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (Nat.gcd 6 b) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 b) := by
    rw [h_WUUbar_b1, h_mod6_sub1 tbar_a b htbar_pos,
        ← h_328_pr.2.1.2, ← h_328_pr.2.1.1,
        h_refl_gcd6 (t_a + 1) (tbar_a - 1) b h_328_pr.1.1,
        h_refl_gcd6_2 (2 * t_a + 1) (2 * tbar_a - 1) b h_328_pr.1.2]
  have h_WWWbar_d2 :
      Nat.gcd (Nat.gcd W_W W_Wbar) d =
        Nat.gcd u_c r_c * Nat.gcd (u_c + 1) (Nat.gcd 6 d) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 d) := by
    rw [h_WWWbar_d1, h_mod6_sub1 r_c d hr_pos,
        ← h_328_fl.2.1.2, ← h_328_fl.2.1.1,
        h_refl_gcd6 (u_c + 1) (r_c - 1) d h_328_fl.1.1,
        h_refl_gcd6_2 (2 * u_c + 1) (2 * r_c - 1) d h_328_fl.1.2]
  -- 3. Cross-domain resonant-window divisor GCD collapse to gcd(b, d)
  have h_cd_WU_WW : Nat.gcd (Nat.gcd W_U b) (Nat.gcd W_W d) = Nat.gcd b d := by
    rw [h_WU_b1, h_WW_d1, h_tr_bd1]
  have h_cd_all :
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) b) (Nat.gcd (Nat.gcd W_W W_Wbar) d) = Nat.gcd b d := by
    apply Nat.dvd_antisymm
    · rw [← h_cd_WU_WW]
      exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ _)
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ b) (Nat.gcd_dvd_left W_U W_Ubar))
                       (Nat.gcd_dvd_right _ b)))
        (dvd_trans (Nat.gcd_dvd_right _ _)
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ d) (Nat.gcd_dvd_left W_W W_Wbar))
                       (Nat.gcd_dvd_right _ d)))
    · rw [← h_00_bd, h_WUUbar_b2, h_WWWbar_d2]
      exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ _)
          (dvd_trans (dvd_mul_right (Nat.gcd t_a tbar_a) _) (dvd_mul_right _ _)))
        (dvd_trans (Nat.gcd_dvd_right _ _)
          (dvd_trans (dvd_mul_right (Nat.gcd u_c r_c) _) (dvd_mul_right _ _)))
  exact ⟨⟨fun N K M hMN => ⟨⟨h_mod_shift N K M hMN, h_mod_abs N K M hMN⟩,
            h_formI_shift N K M hMN, h_formI_abs N K M hMN⟩,
          ⟨⟨⟨h_WU_b1, h_WU_b2, h_WU_b3⟩, h_WUbar_b, ⟨h_WUUbar_b1, h_WUUbar_b2⟩⟩,
           ⟨⟨h_WW_d1, h_WW_d2, h_WW_d3⟩, h_WWbar_d, ⟨h_WWWbar_d1, h_WWWbar_d2⟩⟩⟩⟩,
         ⟨h_cd_WU_WW, h_cd_all⟩⟩

/-- **Three-Layer Primal-Floor Dual-Domain $(p, q, q + 1, p - 1)$ Triple Reduction Theorem (Theorem 335)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Modulo-$(N + 1)$ and Modulo-$(N - 1)$ Absolute-Difference Form I Reductions**:
   - For all $N, K, M \in \mathbb{N}$ with $M \mid N + 1$:
     $\gcd((N - K) + (K - N), M) = \gcd(K + 1, M)$ and
     $\gcd(\Delta_N(K)\Delta_N(K + 1)\Delta_{2N}(2K + 1), M) = \gcd((K + 1)(K + 2)(2K + 3), M)$.
   - For all $N, K, M \in \mathbb{N}$ with $1 \le N$, $1 \le K$, and $M \mid N - 1$:
     $\gcd(\Delta_N(K)\Delta_N(K + 1)\Delta_{2N}(2K + 1), M) = \gcd((K - 1)K(2K - 1), M)$.
2. **All 8 Primal and Floor Component Triple Reductions Modulo $p$ and Modulo $q$**:
   - Modulo $p$: the shifted primal triples of $W_U, W_{\bar{U}}$ and the scaled-quotient triples of
     $W_W, W_{\bar{W}}$ (under $1 \le k_c$) reduce to $T(t_a), T(\bar{t}_a), T(u_c), T(r_c)$.
   - Modulo $q$: the scaled-quotient triples of $W_U, W_{\bar{U}}$ and the shifted floor triples of
     $W_W, W_{\bar{W}}$ reduce to $T(t_a), T(\bar{t}_a), T(u_c), T(r_c)$.
3. **All 8 Primal and Floor Component Triple Reductions Modulo $q + 1$ and Modulo $p - 1$**:
   - Modulo $q + 1$: the scaled-quotient triples of $W_U, W_{\bar{U}}$ and the shifted floor triples of
     $W_W, W_{\bar{W}}$ reduce to $T(t_a + 1), T(\bar{t}_a - 1), T(u_c + 1), T(r_c - 1)$.
   - Modulo $p - 1$: the shifted primal triples of $W_U, W_{\bar{U}}$ and the scaled-quotient triples of
     $W_W, W_{\bar{W}}$ (under $1 \le k_c$) reduce to $T(t_a + 1), T(\bar{t}_a - 1), T(u_c + 1), T(r_c - 1)$. -/
theorem three_layer_primal_floor_dual_domain_triple_reductions_of_lt_Q₃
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
    q = c * d →
    -- 1. Universal mod-(N + 1) and mod-(N - 1) absolute-difference Form I reductions
    (((∀ N K M : ℕ, M ∣ N + 1 →
         Nat.gcd ((N - K) + (K - N)) M = Nat.gcd (K + 1) M ∧
         Nat.gcd (((N - K) + (K - N)) * ((N - (K + 1)) + ((K + 1) - N)) *
           ((2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N))) M =
           Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) M) ∧
      (∀ N K M : ℕ, 1 ≤ N → 1 ≤ K → M ∣ N - 1 →
         Nat.gcd (((N - K) + (K - N)) * ((N - (K + 1)) + ((K + 1) - N)) *
           ((2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N))) M =
           Nat.gcd ((K - 1) * K * (2 * K - 1)) M)) ∧
     -- 2. All 8 component triple reductions modulo p and modulo q
     (((Nat.gcd ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)) p =
          Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) p ∧
        Nat.gcd (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
          ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))) p =
          Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) p) ∧
       (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) p =
          Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) p ∧
        (1 ≤ k_c →
          Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) p =
            Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) p))) ∧
      ((Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) q =
          Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) q ∧
        Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) q =
          Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) q) ∧
       (Nat.gcd (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
          ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q))) q =
          Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) q ∧
        Nat.gcd ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)) q =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) q)))) ∧
    -- 3. All 8 component triple reductions modulo q + 1 and modulo p - 1
    (((Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (q + 1) =
         Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) (q + 1) ∧
       Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) (q + 1) =
         Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (q + 1)) ∧
      (Nat.gcd (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
         ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q))) (q + 1) =
         Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) (q + 1) ∧
       Nat.gcd ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)) (q + 1) =
         Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (q + 1))) ∧
     ((Nat.gcd ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)) (p - 1) =
         Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) (p - 1) ∧
       Nat.gcd (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
         ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))) (p - 1) =
         Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (p - 1)) ∧
      (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) (p - 1) =
         Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) (p - 1) ∧
       (1 ≤ k_c →
         Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (p - 1) =
           Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (p - 1))))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have h_bqa_pos : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : t_a + b * q_a = q :=
    (Nat.add_comm t_a (b * q_a)).trans (Nat.add_sub_of_le h_pr.1.1.1)
  have h_q_tbar : b * (q_a + 1) = q + tbar_a :=
    (Nat.add_sub_of_le (le_of_lt h_pr.1.1.2.1)).symm
  clear h_pr
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hur_sum : u_c + r_c = d := (Nat.add_comm u_c r_c).trans h_diag.1.2.1
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  have h_rc_dkc : r_c + d * k_c = p :=
    (Nat.add_comm r_c (d * k_c)).trans h_diag.1.2.2.2.2
  clear h_diag
  have h_dpc_eq : d * p_c = p + u_c := by
    calc d * p_c = d * (k_c + 1) := rfl
      _ = d * k_c + d := by ring
      _ = d * k_c + (u_c + r_c) := by rw [hur_sum]
      _ = (r_c + d * k_c) + u_c := by ring
      _ = p + u_c := by rw [h_rc_dkc]
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formI := h_317.1.2.1
  clear h_317
  have h_321 := three_layer_unconditional_abs_diff_consecutive_and_sixfold_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac 0
  have h_abs_formI := h_321.1.1
  clear h_321
  have h_328 := three_layer_complementary_remainder_reflection_and_middle_shift_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_refl := h_328.1.1
  clear h_328
  have h_334 := three_layer_resonant_window_divisor_reduction_and_cross_domain_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_334_1 := h_334.1.1
  clear h_334
  have h_formI_shift := fun N K M hMN => (h_334_1 N K M hMN).2.1
  have h_formI_abs := fun N K M hMN => (h_334_1 N K M hMN).2.2
  -- 1. Universal mod-(N + 1) and mod-(N - 1) absolute-difference Form I reductions
  have h_mod_abs_add1 : ∀ N K M : ℕ, M ∣ N + 1 →
      Nat.gcd ((N - K) + (K - N)) M = Nat.gcd (K + 1) M := by
    intro N K M hMN
    rcases le_or_gt K N with hKN | hNK
    · have habs : (N - K) + (K - N) = N - K := by omega
      have hsum : (N - K) + (K + 1) = N + 1 := by omega
      rw [habs]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (N - K) M)
        exact (Nat.dvd_add_right (Nat.gcd_dvd_left (N - K) M)).mp
          (hsum.symm ▸ dvd_trans (Nat.gcd_dvd_right (N - K) M) hMN)
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (K + 1) M)
        exact (Nat.dvd_add_left (Nat.gcd_dvd_left (K + 1) M)).mp
          (hsum.symm ▸ dvd_trans (Nat.gcd_dvd_right (K + 1) M) hMN)
    · have habs : (N - K) + (K - N) = K - N := by omega
      have hsum : (K - N) + (N + 1) = K + 1 := by omega
      rw [habs]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (K - N) M)
        have hd : Nat.gcd (K - N) M ∣ (K - N) + (N + 1) :=
          dvd_add (Nat.gcd_dvd_left (K - N) M)
            (dvd_trans (Nat.gcd_dvd_right (K - N) M) hMN)
        rwa [hsum] at hd
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (K + 1) M)
        exact (Nat.dvd_add_left (dvd_trans (Nat.gcd_dvd_right (K + 1) M) hMN)).mp
          (hsum.symm ▸ Nat.gcd_dvd_left (K + 1) M)
  have h_formI_abs_add1 : ∀ N K M : ℕ, M ∣ N + 1 →
      Nat.gcd (((N - K) + (K - N)) * ((N - (K + 1)) + ((K + 1) - N)) *
        ((2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N))) M =
        Nat.gcd ((K + 1) * (K + 2) * (2 * K + 3)) M := by
    intro N K M hMN
    have hM2N : M ∣ (2 * N + 1) + 1 := by
      rw [show (2 * N + 1) + 1 = 2 * (N + 1) by ring]
      exact dvd_mul_of_dvd_right hMN 2
    have habs2 : (2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N) =
        ((2 * N + 1) - (2 * K + 2)) + ((2 * K + 2) - (2 * N + 1)) := by omega
    have hf := (h_formI (K + 1) M).1
    rw [show K + 1 + 1 = K + 2 by ring,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring] at hf
    rw [← (h_abs_formI N K M).2.2, hf,
        h_mod_abs_add1 N K M hMN,
        h_mod_abs_add1 N (K + 1) M hMN,
        habs2, h_mod_abs_add1 (2 * N + 1) (2 * K + 2) M hM2N]
  have h_formI_abs_sub1 : ∀ N K M : ℕ, 1 ≤ N → 1 ≤ K → M ∣ N - 1 →
      Nat.gcd (((N - K) + (K - N)) * ((N - (K + 1)) + ((K + 1) - N)) *
        ((2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N))) M =
        Nat.gcd ((K - 1) * K * (2 * K - 1)) M := by
    intro N K M hN hK hMN
    have h := h_formI_abs (N - 1) (K - 1) M hMN
    rwa [show ((N - 1) - (K - 1)) + ((K - 1) - (N - 1)) = (N - K) + (K - N) by omega,
         show (K - 1) + 1 = K by omega,
         show ((N - 1) - K) + (K - (N - 1)) = (N - (K + 1)) + ((K + 1) - N) by omega,
         show 2 * (K - 1) + 1 = 2 * K - 1 by omega,
         show (2 * (N - 1) - (2 * K - 1)) + ((2 * K - 1) - 2 * (N - 1)) =
           (2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N) by omega] at h
  -- 2. All 8 component triple reductions modulo p and modulo q
  have h_p_WU :
      Nat.gcd ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)) p =
        Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) p :=
    h_formI_shift p t_a p (dvd_refl p)
  have h_p_WUbar :
      Nat.gcd (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
        ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))) p =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) p :=
    h_formI_abs p tbar_a p (dvd_refl p)
  have h_p_WW :
      Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) p =
        Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) p := by
    rw [show 2 * d * p_c + 1 = 2 * (d * p_c) + 1 by ring,
        h_dpc_eq,
        show (p + u_c) + 1 = p + (u_c + 1) by ring]
    exact h_formI_shift p u_c p (dvd_refl p)
  have h_p_WWbar : 1 ≤ k_c →
      Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) p =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) p := by
    intro hkc
    have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc
    have hr := h_refl r_c (d * k_c) p h_dkc_pos h_rc_dkc
    rw [← mul_assoc 2 d k_c] at hr
    exact hr.2.2.2.2.2.trans hr.2.2.2.2.1.symm
  have h_q_WU :
      Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) q =
        Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) q := by
    have hr := h_refl t_a (b * q_a) q h_bqa_pos h_bqa_ta
    rw [← mul_assoc 2 b q_a] at hr
    exact hr.2.2.2.2.2.trans hr.2.2.2.2.1.symm
  have h_q_WUbar :
      Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) q =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) q := by
    rw [show 2 * b * (q_a + 1) + 1 = 2 * (b * (q_a + 1)) + 1 by ring,
        h_q_tbar,
        show (q + tbar_a) + 1 = q + (tbar_a + 1) by ring]
    exact h_formI_shift q tbar_a q (dvd_refl q)
  have h_q_WW :
      Nat.gcd (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
        ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q))) q =
        Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) q :=
    h_formI_abs q u_c q (dvd_refl q)
  have h_q_WWbar :
      Nat.gcd ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)) q =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) q :=
    h_formI_shift q r_c q (dvd_refl q)
  -- 3. All 8 component triple reductions modulo q + 1 and modulo p - 1
  have h_q1_WU :
      Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (q + 1) =
        Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) (q + 1) := by
    have h_sum1 : (t_a + 1) + b * q_a = q + 1 := by
      calc (t_a + 1) + b * q_a = (t_a + b * q_a) + 1 := by ring
        _ = q + 1 := by rw [h_bqa_ta]
    have hr := h_refl (t_a + 1) (b * q_a) (q + 1) h_bqa_pos h_sum1
    rw [← mul_assoc 2 b q_a,
        show (t_a + 1) + 1 = t_a + 2 by ring,
        show 2 * (t_a + 1) + 1 = 2 * t_a + 3 by ring] at hr
    exact hr.2.2.2.2.2.trans hr.2.2.2.2.1.symm
  have h_q1_WUbar :
      Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) (q + 1) =
        Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (q + 1) := by
    have ht1 : (tbar_a - 1) + 1 = tbar_a := Nat.sub_add_cancel htbar_pos
    have ht2 : 2 * (tbar_a - 1) + 1 = 2 * tbar_a - 1 := by omega
    have h_eq1 : b * (q_a + 1) = (q + 1) + (tbar_a - 1) := by
      calc b * (q_a + 1) = q + tbar_a := h_q_tbar
        _ = q + ((tbar_a - 1) + 1) := by rw [ht1]
        _ = (q + 1) + (tbar_a - 1) := by ring
    have h := h_formI_shift (q + 1) (tbar_a - 1) (q + 1) (dvd_refl (q + 1))
    rw [ht1, ht2] at h
    rw [show 2 * b * (q_a + 1) + 1 = 2 * (b * (q_a + 1)) + 1 by ring,
        h_eq1,
        show ((q + 1) + (tbar_a - 1)) + 1 = (q + 1) + tbar_a by omega]
    exact h
  have h_q1_WW :
      Nat.gcd (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
        ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q))) (q + 1) =
        Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) (q + 1) :=
    h_formI_abs_add1 q u_c (q + 1) (dvd_refl (q + 1))
  have h_q1_WWbar :
      Nat.gcd ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)) (q + 1) =
        Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (q + 1) := by
    have hr1 : (r_c - 1) + 1 = r_c := Nat.sub_add_cancel hr_pos
    have hr2 : 2 * (r_c - 1) + 1 = 2 * r_c - 1 := by omega
    have h := h_formI_shift (q + 1) (r_c - 1) (q + 1) (dvd_refl (q + 1))
    rw [hr1, hr2] at h
    rw [show q + r_c = (q + 1) + (r_c - 1) by omega,
        show q + (r_c + 1) = (q + 1) + r_c by ring]
    exact h
  have h_p1_WU :
      Nat.gcd ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)) (p - 1) =
        Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) (p - 1) := by
    have h := h_formI_shift (p - 1) (t_a + 1) (p - 1) (dvd_refl (p - 1))
    rw [show (t_a + 1) + 1 = t_a + 2 by ring,
        show 2 * (t_a + 1) + 1 = 2 * t_a + 3 by ring] at h
    rw [show p + t_a = (p - 1) + (t_a + 1) by omega,
        show p + (t_a + 1) = (p - 1) + (t_a + 2) by omega]
    exact h
  have h_p1_WUbar :
      Nat.gcd (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
        ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))) (p - 1) =
        Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (p - 1) :=
    h_formI_abs_sub1 p tbar_a (p - 1) hp_pos htbar_pos (dvd_refl (p - 1))
  have h_p1_WW :
      Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) (p - 1) =
        Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) (p - 1) := by
    rw [show 2 * d * p_c + 1 = 2 * (d * p_c) + 1 by ring,
        h_dpc_eq,
        show (p + u_c) + 1 = (p - 1) + (u_c + 2) by omega,
        show p + u_c = (p - 1) + (u_c + 1) by omega]
    have h := h_formI_shift (p - 1) (u_c + 1) (p - 1) (dvd_refl (p - 1))
    rwa [show (u_c + 1) + 1 = u_c + 2 by ring,
         show 2 * (u_c + 1) + 1 = 2 * u_c + 3 by ring] at h
  have h_p1_WWbar : 1 ≤ k_c →
      Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (p - 1) =
        Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (p - 1) := by
    intro hkc
    have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc
    have hr1 : (r_c - 1) + 1 = r_c := Nat.sub_add_cancel hr_pos
    have hr2 : 2 * (r_c - 1) + 1 = 2 * r_c - 1 := by omega
    have h_sum1 : (r_c - 1) + d * k_c = p - 1 := by
      have heq : ((r_c - 1) + d * k_c) + 1 = p := by
        calc ((r_c - 1) + d * k_c) + 1 = ((r_c - 1) + 1) + d * k_c := by ring
          _ = r_c + d * k_c := by rw [hr1]
          _ = p := h_rc_dkc
      exact (Nat.add_sub_cancel ((r_c - 1) + d * k_c) 1).symm.trans (by rw [heq])
    have hr := h_refl (r_c - 1) (d * k_c) (p - 1) h_dkc_pos h_sum1
    rw [← mul_assoc 2 d k_c, hr1, hr2] at hr
    exact hr.2.2.2.2.2.trans hr.2.2.2.2.1.symm
  exact ⟨⟨⟨fun N K M hMN => ⟨h_mod_abs_add1 N K M hMN, h_formI_abs_add1 N K M hMN⟩,
            h_formI_abs_sub1⟩,
          ⟨⟨⟨h_p_WU, h_p_WUbar⟩, ⟨h_p_WW, h_p_WWbar⟩⟩,
           ⟨⟨h_q_WU, h_q_WUbar⟩, ⟨h_q_WW, h_q_WWbar⟩⟩⟩⟩,
         ⟨⟨⟨h_q1_WU, h_q1_WUbar⟩, ⟨h_q1_WW, h_q1_WWbar⟩⟩,
          ⟨⟨h_p1_WU, h_p1_WUbar⟩, ⟨h_p1_WW, h_p1_WWbar⟩⟩⟩⟩

/-- **Three-Layer Doubled-Diagonal $(2p - 1, 2q + 1)$ Form II Triple Reduction Theorem (Theorem 336)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Shifted, Absolute-Difference, and Complementary Form I to Form II Reductions
   Modulo $2N - 1$ and Modulo $2N + 1$**:
   - For $1 \le N$: $\gcd((N + K)(N + (K + 1))(2(N + K) + 1), 2N - 1) = \gcd((K + 1)(2K + 1)(2K + 3), 2N - 1)$,
     and for $1 \le K$: $\gcd((N + K)(N + (K + 1))(2(N + K) + 1), 2N + 1) = \gcd(K(2K - 1)(2K + 1), 2N + 1)$.
   - For $1 \le N, 1 \le K$:
     $\gcd(\Delta_N(K)\Delta_N(K + 1)\Delta_{2N}(2K + 1), 2N - 1) = \gcd(K(2K - 1)(2K + 1), 2N - 1)$,
     and for all $N, K$:
     $\gcd(\Delta_N(K)\Delta_N(K + 1)\Delta_{2N}(2K + 1), 2N + 1) = \gcd((K + 1)(2K + 1)(2K + 3), 2N + 1)$.
   - For $K + Y = N$ with $1 \le Y$:
     $\gcd((Y - 1)Y(2Y - 1), 2N + 1) = \gcd((K + 1)(2K + 1)(2K + 3), 2N + 1)$,
     and if $1 \le K$:
     $\gcd((Y - 1)Y(2Y - 1), 2N - 1) = \gcd(K(2K - 1)(2K + 1), 2N - 1)$.
2. **All 4 Primal and Floor Component Triple Reductions Modulo $2p - 1$**:
   The shifted primal triples of $W_U, W_{\bar{U}}$ and the scaled-quotient triples of $W_W, W_{\bar{W}}$
   (under $1 \le k_c$) reduce modulo $2p - 1$ to the Form II remainder triples at
   $t_a + 1, \bar{t}_a, u_c + 1, r_c$.
3. **All 4 Primal and Floor Component Triple Reductions Modulo $2q + 1$**:
   The scaled-quotient triples of $W_U, W_{\bar{U}}$ and the shifted floor triples of $W_W, W_{\bar{W}}$
   reduce modulo $2q + 1$ to the Form II remainder triples at $t_a + 1, \bar{t}_a, u_c + 1, r_c$. -/
theorem three_layer_doubled_diagonal_form_two_triple_reductions_of_lt_Q₃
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
    q = c * d →
    -- 1. Universal Form I to Form II reductions modulo 2N - 1 and modulo 2N + 1
    ((((∀ N K : ℕ, 1 ≤ N →
          Nat.gcd ((N + K) * (N + (K + 1)) * (2 * (N + K) + 1)) (2 * N - 1) =
            Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) (2 * N - 1)) ∧
       (∀ N K : ℕ, 1 ≤ K →
          Nat.gcd ((N + K) * (N + (K + 1)) * (2 * (N + K) + 1)) (2 * N + 1) =
            Nat.gcd (K * (2 * K - 1) * (2 * K + 1)) (2 * N + 1))) ∧
      ((∀ N K : ℕ, 1 ≤ N → 1 ≤ K →
          Nat.gcd (((N - K) + (K - N)) * ((N - (K + 1)) + ((K + 1) - N)) *
            ((2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N))) (2 * N - 1) =
            Nat.gcd (K * (2 * K - 1) * (2 * K + 1)) (2 * N - 1)) ∧
       (∀ N K : ℕ,
          Nat.gcd (((N - K) + (K - N)) * ((N - (K + 1)) + ((K + 1) - N)) *
            ((2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N))) (2 * N + 1) =
            Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) (2 * N + 1))) ∧
      ((∀ N K Y : ℕ, 1 ≤ K → 1 ≤ Y → K + Y = N →
          Nat.gcd ((Y - 1) * Y * (2 * Y - 1)) (2 * N - 1) =
            Nat.gcd (K * (2 * K - 1) * (2 * K + 1)) (2 * N - 1)) ∧
       (∀ N K Y : ℕ, 1 ≤ Y → K + Y = N →
          Nat.gcd ((Y - 1) * Y * (2 * Y - 1)) (2 * N + 1) =
            Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) (2 * N + 1)))) ∧
     -- 2. All 4 primal and floor component triple reductions modulo 2p - 1
     ((Nat.gcd ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)) (2 * p - 1) =
         Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (2 * p - 1) ∧
       Nat.gcd (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
         ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))) (2 * p - 1) =
         Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (2 * p - 1)) ∧
      (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) (2 * p - 1) =
         Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (2 * p - 1) ∧
       (1 ≤ k_c →
         Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (2 * p - 1) =
           Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (2 * p - 1))))) ∧
    -- 3. All 4 primal and floor component triple reductions modulo 2q + 1
    ((Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (2 * q + 1) =
        Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (2 * q + 1) ∧
      Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) (2 * q + 1) =
        Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (2 * q + 1)) ∧
     (Nat.gcd (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
        ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q))) (2 * q + 1) =
        Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (2 * q + 1) ∧
      Nat.gcd ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)) (2 * q + 1) =
        Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (2 * q + 1))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have h_bqa_pos : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : t_a + b * q_a = q :=
    (Nat.add_comm t_a (b * q_a)).trans (Nat.add_sub_of_le h_pr.1.1.1)
  have h_q_tbar : b * (q_a + 1) = q + tbar_a :=
    (Nat.add_sub_of_le (le_of_lt h_pr.1.1.2.1)).symm
  clear h_pr
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hur_sum : u_c + r_c = d := (Nat.add_comm u_c r_c).trans h_diag.1.2.1
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  have h_rc_dkc : r_c + d * k_c = p :=
    (Nat.add_comm r_c (d * k_c)).trans h_diag.1.2.2.2.2
  clear h_diag
  have h_dpc_eq : d * p_c = p + u_c := by
    calc d * p_c = d * (k_c + 1) := rfl
      _ = d * k_c + d := by ring
      _ = d * k_c + (u_c + r_c) := by rw [hur_sum]
      _ = (r_c + d * k_c) + u_c := by ring
      _ = p + u_c := by rw [h_rc_dkc]
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formI := h_317.1.2.1
  have h_formII := h_317.1.2.2
  clear h_317
  have h_321 := three_layer_unconditional_abs_diff_consecutive_and_sixfold_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac 0
  have h_abs_formI := h_321.1.1
  clear h_321
  have h_334 := three_layer_resonant_window_divisor_reduction_and_cross_domain_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mod_shift := fun N K M hMN => (h_334.1.1 N K M hMN).1.1
  have h_mod_abs := fun N K M hMN => (h_334.1.1 N K M hMN).1.2
  clear h_334
  have h_gcd_sum : ∀ A B M : ℕ, A + B = M → Nat.gcd A M = Nat.gcd B M := by
    intro A B M hAB
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right A M)
      exact (Nat.dvd_add_right (Nat.gcd_dvd_left A M)).mp (hAB.symm ▸ Nat.gcd_dvd_right A M)
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right B M)
      exact (Nat.dvd_add_left (Nat.gcd_dvd_left B M)).mp (hAB.symm ▸ Nat.gcd_dvd_right B M)
  have h_odd_sub1 : ∀ N X : ℕ, 1 ≤ N → Nat.gcd (2 * X) (2 * N - 1) = Nat.gcd X (2 * N - 1) := by
    intro N X hN
    have hcop : Nat.Coprime 2 (2 * N - 1) := by
      rw [Nat.coprime_two_left, Nat.odd_iff]; omega
    exact hcop.gcd_mul_left_cancel X
  have h_odd_add1 : ∀ N X : ℕ, Nat.gcd (2 * X) (2 * N + 1) = Nat.gcd X (2 * N + 1) := by
    intro N X
    have hcop : Nat.Coprime 2 (2 * N + 1) := by
      rw [Nat.coprime_two_left, Nat.odd_iff]; omega
    exact hcop.gcd_mul_left_cancel X
  -- 1.1. Universal shifted Form I modulo 2N - 1 and modulo 2N + 1
  have h_shift_2N1 : ∀ N K : ℕ, 1 ≤ N →
      Nat.gcd ((N + K) * (N + (K + 1)) * (2 * (N + K) + 1)) (2 * N - 1) =
        Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) (2 * N - 1) := by
    intro N K hN
    have hf1 := (h_formI (N + K) (2 * N - 1)).1
    rw [show N + K + 1 = N + (K + 1) by ring] at hf1
    have hf2 := (h_formII (K + 1) (2 * N - 1) (by omega)).1
    rw [show 2 * (K + 1) - 1 = 2 * K + 1 by omega,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring] at hf2
    have h1 : Nat.gcd (N + K) (2 * N - 1) = Nat.gcd (2 * K + 1) (2 * N - 1) := by
      rw [← h_odd_sub1 N (N + K) hN,
          show 2 * (N + K) = (2 * N - 1) + (2 * K + 1) by omega]
      exact h_mod_shift (2 * N - 1) (2 * K + 1) (2 * N - 1) (dvd_refl _)
    have h2 : Nat.gcd (N + (K + 1)) (2 * N - 1) = Nat.gcd (2 * K + 3) (2 * N - 1) := by
      rw [← h_odd_sub1 N (N + (K + 1)) hN,
          show 2 * (N + (K + 1)) = (2 * N - 1) + (2 * K + 3) by omega]
      exact h_mod_shift (2 * N - 1) (2 * K + 3) (2 * N - 1) (dvd_refl _)
    have h3 : Nat.gcd (2 * (N + K) + 1) (2 * N - 1) = Nat.gcd (K + 1) (2 * N - 1) := by
      rw [show 2 * (N + K) + 1 = (2 * N - 1) + 2 * (K + 1) by omega,
          h_mod_shift (2 * N - 1) (2 * (K + 1)) (2 * N - 1) (dvd_refl _),
          h_odd_sub1 N (K + 1) hN]
    rw [hf1, hf2, h1, h2, h3]; ring
  have h_shift_2N_add1 : ∀ N K : ℕ, 1 ≤ K →
      Nat.gcd ((N + K) * (N + (K + 1)) * (2 * (N + K) + 1)) (2 * N + 1) =
        Nat.gcd (K * (2 * K - 1) * (2 * K + 1)) (2 * N + 1) := by
    intro N K hK
    have hf1 := (h_formI (N + K) (2 * N + 1)).1
    rw [show N + K + 1 = N + (K + 1) by ring] at hf1
    have hf2 := (h_formII K (2 * N + 1) hK).1
    have h1 : Nat.gcd (N + K) (2 * N + 1) = Nat.gcd (2 * K - 1) (2 * N + 1) := by
      rw [← h_odd_add1 N (N + K),
          show 2 * (N + K) = (2 * N + 1) + (2 * K - 1) by omega]
      exact h_mod_shift (2 * N + 1) (2 * K - 1) (2 * N + 1) (dvd_refl _)
    have h2 : Nat.gcd (N + (K + 1)) (2 * N + 1) = Nat.gcd (2 * K + 1) (2 * N + 1) := by
      rw [← h_odd_add1 N (N + (K + 1)),
          show 2 * (N + (K + 1)) = (2 * N + 1) + (2 * K + 1) by ring]
      exact h_mod_shift (2 * N + 1) (2 * K + 1) (2 * N + 1) (dvd_refl _)
    have h3 : Nat.gcd (2 * (N + K) + 1) (2 * N + 1) = Nat.gcd K (2 * N + 1) := by
      rw [show 2 * (N + K) + 1 = (2 * N + 1) + 2 * K by ring,
          h_mod_shift (2 * N + 1) (2 * K) (2 * N + 1) (dvd_refl _),
          h_odd_add1 N K]
    rw [hf1, hf2, h1, h2, h3]; ring
  -- 1.2. Universal absolute-difference Form I modulo 2N - 1 and modulo 2N + 1
  have h_abs_2N1 : ∀ N K : ℕ, 1 ≤ N → 1 ≤ K →
      Nat.gcd (((N - K) + (K - N)) * ((N - (K + 1)) + ((K + 1) - N)) *
        ((2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N))) (2 * N - 1) =
        Nat.gcd (K * (2 * K - 1) * (2 * K + 1)) (2 * N - 1) := by
    intro N K hN hK
    have hf2 := (h_formII K (2 * N - 1) hK).1
    have h1 : Nat.gcd ((N - K) + (K - N)) (2 * N - 1) = Nat.gcd (2 * K - 1) (2 * N - 1) := by
      rw [← h_odd_sub1 N ((N - K) + (K - N)) hN,
          show 2 * ((N - K) + (K - N)) =
            ((2 * N - 1) - (2 * K - 1)) + ((2 * K - 1) - (2 * N - 1)) by omega]
      exact h_mod_abs (2 * N - 1) (2 * K - 1) (2 * N - 1) (dvd_refl _)
    have h2 : Nat.gcd ((N - (K + 1)) + ((K + 1) - N)) (2 * N - 1) =
        Nat.gcd (2 * K + 1) (2 * N - 1) := by
      rw [← h_odd_sub1 N ((N - (K + 1)) + ((K + 1) - N)) hN,
          show 2 * ((N - (K + 1)) + ((K + 1) - N)) =
            ((2 * N - 1) - (2 * K + 1)) + ((2 * K + 1) - (2 * N - 1)) by omega]
      exact h_mod_abs (2 * N - 1) (2 * K + 1) (2 * N - 1) (dvd_refl _)
    have h3 : Nat.gcd ((2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N)) (2 * N - 1) =
        Nat.gcd K (2 * N - 1) := by
      rw [show (2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N) =
            ((2 * N - 1) - 2 * K) + (2 * K - (2 * N - 1)) by omega,
          h_mod_abs (2 * N - 1) (2 * K) (2 * N - 1) (dvd_refl _),
          h_odd_sub1 N K hN]
    rw [← (h_abs_formI N K (2 * N - 1)).2.2, hf2, h1, h2, h3]; ring
  have h_abs_2N_add1 : ∀ N K : ℕ,
      Nat.gcd (((N - K) + (K - N)) * ((N - (K + 1)) + ((K + 1) - N)) *
        ((2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N))) (2 * N + 1) =
        Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) (2 * N + 1) := by
    intro N K
    have hf2 := (h_formII (K + 1) (2 * N + 1) (by omega)).1
    rw [show 2 * (K + 1) - 1 = 2 * K + 1 by omega,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring] at hf2
    have h1 : Nat.gcd ((N - K) + (K - N)) (2 * N + 1) = Nat.gcd (2 * K + 1) (2 * N + 1) := by
      rw [← h_odd_add1 N ((N - K) + (K - N)),
          show 2 * ((N - K) + (K - N)) =
            ((2 * N + 1) - (2 * K + 1)) + ((2 * K + 1) - (2 * N + 1)) by omega]
      exact h_mod_abs (2 * N + 1) (2 * K + 1) (2 * N + 1) (dvd_refl _)
    have h2 : Nat.gcd ((N - (K + 1)) + ((K + 1) - N)) (2 * N + 1) =
        Nat.gcd (2 * K + 3) (2 * N + 1) := by
      rw [← h_odd_add1 N ((N - (K + 1)) + ((K + 1) - N)),
          show 2 * ((N - (K + 1)) + ((K + 1) - N)) =
            ((2 * N + 1) - (2 * K + 3)) + ((2 * K + 3) - (2 * N + 1)) by omega]
      exact h_mod_abs (2 * N + 1) (2 * K + 3) (2 * N + 1) (dvd_refl _)
    have h3 : Nat.gcd ((2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N)) (2 * N + 1) =
        Nat.gcd (K + 1) (2 * N + 1) := by
      rw [show (2 * N - (2 * K + 1)) + ((2 * K + 1) - 2 * N) =
            ((2 * N + 1) - 2 * (K + 1)) + (2 * (K + 1) - (2 * N + 1)) by omega,
          h_mod_abs (2 * N + 1) (2 * (K + 1)) (2 * N + 1) (dvd_refl _),
          h_odd_add1 N (K + 1)]
    rw [← (h_abs_formI N K (2 * N + 1)).2.2, hf2, h1, h2, h3]; ring
  -- 1.3. Universal complementary Form I reflections modulo 2N - 1 and modulo 2N + 1
  have h_refl_2N1 : ∀ N K Y : ℕ, 1 ≤ K → 1 ≤ Y → K + Y = N →
      Nat.gcd ((Y - 1) * Y * (2 * Y - 1)) (2 * N - 1) =
        Nat.gcd (K * (2 * K - 1) * (2 * K + 1)) (2 * N - 1) := by
    intro N K Y hK hY hKY
    have hN : 1 ≤ N := by omega
    have hf1 := (h_formI (Y - 1) (2 * N - 1)).1
    rw [show (Y - 1) + 1 = Y by omega,
        show 2 * (Y - 1) + 1 = 2 * Y - 1 by omega] at hf1
    have hf2 := (h_formII K (2 * N - 1) hK).1
    have h1 : Nat.gcd (Y - 1) (2 * N - 1) = Nat.gcd (2 * K + 1) (2 * N - 1) := by
      rw [← h_odd_sub1 N (Y - 1) hN]
      exact h_gcd_sum (2 * (Y - 1)) (2 * K + 1) (2 * N - 1) (by omega)
    have h2 : Nat.gcd Y (2 * N - 1) = Nat.gcd (2 * K - 1) (2 * N - 1) := by
      rw [← h_odd_sub1 N Y hN]
      exact h_gcd_sum (2 * Y) (2 * K - 1) (2 * N - 1) (by omega)
    have h3 : Nat.gcd (2 * Y - 1) (2 * N - 1) = Nat.gcd K (2 * N - 1) := by
      rw [h_gcd_sum (2 * Y - 1) (2 * K) (2 * N - 1) (by omega),
          h_odd_sub1 N K hN]
    rw [hf1, hf2, h1, h2, h3]; ring
  have h_refl_2N_add1 : ∀ N K Y : ℕ, 1 ≤ Y → K + Y = N →
      Nat.gcd ((Y - 1) * Y * (2 * Y - 1)) (2 * N + 1) =
        Nat.gcd ((K + 1) * (2 * K + 1) * (2 * K + 3)) (2 * N + 1) := by
    intro N K Y hY hKY
    have hf1 := (h_formI (Y - 1) (2 * N + 1)).1
    rw [show (Y - 1) + 1 = Y by omega,
        show 2 * (Y - 1) + 1 = 2 * Y - 1 by omega] at hf1
    have hf2 := (h_formII (K + 1) (2 * N + 1) (by omega)).1
    rw [show 2 * (K + 1) - 1 = 2 * K + 1 by omega,
        show 2 * (K + 1) + 1 = 2 * K + 3 by ring] at hf2
    have h1 : Nat.gcd (Y - 1) (2 * N + 1) = Nat.gcd (2 * K + 3) (2 * N + 1) := by
      rw [← h_odd_add1 N (Y - 1)]
      exact h_gcd_sum (2 * (Y - 1)) (2 * K + 3) (2 * N + 1) (by omega)
    have h2 : Nat.gcd Y (2 * N + 1) = Nat.gcd (2 * K + 1) (2 * N + 1) := by
      rw [← h_odd_add1 N Y]
      exact h_gcd_sum (2 * Y) (2 * K + 1) (2 * N + 1) (by omega)
    have h3 : Nat.gcd (2 * Y - 1) (2 * N + 1) = Nat.gcd (K + 1) (2 * N + 1) := by
      rw [h_gcd_sum (2 * Y - 1) (2 * (K + 1)) (2 * N + 1) (by omega),
          h_odd_add1 N (K + 1)]
    rw [hf1, hf2, h1, h2, h3]; ring
  -- 2. All 4 component triple reductions modulo 2p - 1
  have h_2p1_WU := h_shift_2N1 p t_a hp_pos
  have h_2p1_WUbar := h_abs_2N1 p tbar_a hp_pos htbar_pos
  have h_2p1_WW :
      Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) (2 * p - 1) =
        Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (2 * p - 1) := by
    rw [show 2 * d * p_c + 1 = 2 * (d * p_c) + 1 by ring,
        h_dpc_eq,
        show (p + u_c) + 1 = p + (u_c + 1) by ring]
    exact h_shift_2N1 p u_c hp_pos
  have h_2p1_WWbar : 1 ≤ k_c →
      Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (2 * p - 1) =
        Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (2 * p - 1) := by
    intro hkc
    have h := h_refl_2N1 p r_c (d * k_c) hr_pos (Nat.mul_pos hd_pos hkc) h_rc_dkc
    rwa [← mul_assoc 2 d k_c] at h
  -- 3. All 4 component triple reductions modulo 2q + 1
  have h_2q1_WU :
      Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (2 * q + 1) =
        Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (2 * q + 1) := by
    have h := h_refl_2N_add1 q t_a (b * q_a) h_bqa_pos h_bqa_ta
    rwa [← mul_assoc 2 b q_a] at h
  have h_2q1_WUbar :
      Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) (2 * q + 1) =
        Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (2 * q + 1) := by
    rw [show 2 * b * (q_a + 1) + 1 = 2 * (b * (q_a + 1)) + 1 by ring,
        h_q_tbar,
        show (q + tbar_a) + 1 = q + (tbar_a + 1) by ring]
    exact h_shift_2N_add1 q tbar_a htbar_pos
  have h_2q1_WW := h_abs_2N_add1 q u_c
  have h_2q1_WWbar := h_shift_2N_add1 q r_c hr_pos
  exact ⟨⟨⟨⟨h_shift_2N1, h_shift_2N_add1⟩,
            ⟨h_abs_2N1, h_abs_2N_add1⟩,
            ⟨h_refl_2N1, h_refl_2N_add1⟩⟩,
          ⟨⟨h_2p1_WU, h_2p1_WUbar⟩, ⟨h_2p1_WW, h_2p1_WWbar⟩⟩⟩,
         ⟨⟨h_2q1_WU, h_2q1_WUbar⟩, ⟨h_2q1_WW, h_2q1_WWbar⟩⟩⟩

/-- **Three-Layer Full Primal and Floor Triple Decompositions and 24-Coordinate Resonant-Window
Projection Theorem (Theorem 337)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Multiplicative GCD Decompositions against $p(p - 1)(2p - 1)$ and $q(q + 1)(2q + 1)$**:
   For every $X \in \mathbb{N}$:
   - $\gcd(X, p(p - 1)(2p - 1)) = \gcd(X, p) \cdot \gcd(X, p - 1) \cdot \gcd(X, 2p - 1)$,
   - $\gcd(X, q(q + 1)(2q + 1)) = \gcd(X, q) \cdot \gcd(X, q + 1) \cdot \gcd(X, 2q + 1)$.
2. **Exact 3-Factor Pure-Remainder Decompositions of All 8 Component Triples against
   $p(p - 1)(2p - 1)$ and $q(q + 1)(2q + 1)$**:
   - Against $p(p - 1)(2p - 1)$: the shifted primal triples of $W_U, W_{\bar{U}}$ and the scaled-quotient
     triples of $W_W, W_{\bar{W}}$ (under $1 \le k_c$) factor into 3 pure-remainder GCDs on $(p, p - 1, 2p - 1)$.
   - Against $q(q + 1)(2q + 1)$: the scaled-quotient triples of $W_U, W_{\bar{U}}$ and the shifted floor
     triples of $W_W, W_{\bar{W}}$ factor into 3 pure-remainder GCDs on $(q, q + 1, 2q + 1)$.
3. **Complete 24-Coordinate Resonant-Window Projections across $(p, p - 1, 2p - 1)$ and $(q, q + 1, 2q + 1)$**:
   Each of $W_U, W_{\bar{U}}, W_W, W_{\bar{W}}$ (under $1 \le k_c$ for $W_{\bar{W}}$ on $p, p - 1, 2p - 1$)
   projects onto $(p, p - 1, 2p - 1)$ and $(q, q + 1, 2q + 1)$ by replacing its corresponding component
   triple with its pure remainder Form I / Form II triple. -/
theorem three_layer_full_primal_and_floor_triple_decompositions_and_window_projections_of_lt_Q₃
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
    let W_U := Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1))
      ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1))
    let W_Ubar := Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1))
      (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
        ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p)))
    let W_W := Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1))
      (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
        ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q)))
    let W_Wbar := Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1))
      ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1))
    q = c * d →
    -- 1. Universal multiplicative GCD decompositions against p(p - 1)(2p - 1) and q(q + 1)(2q + 1)
    ((∀ X : ℕ,
        Nat.gcd X (p * (p - 1) * (2 * p - 1)) =
          Nat.gcd X p * Nat.gcd X (p - 1) * Nat.gcd X (2 * p - 1) ∧
        Nat.gcd X (q * (q + 1) * (2 * q + 1)) =
          Nat.gcd X q * Nat.gcd X (q + 1) * Nat.gcd X (2 * q + 1)) ∧
     -- 2. Exact 3-factor pure-remainder decompositions of all 8 component triples
     (((Nat.gcd ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1)) (p * (p - 1) * (2 * p - 1)) =
          Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) p *
          Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) (p - 1) *
          Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (2 * p - 1) ∧
        Nat.gcd (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) *
          ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p))) (p * (p - 1) * (2 * p - 1)) =
          Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) p *
          Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (p - 1) *
          Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (2 * p - 1)) ∧
       (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) (p * (p - 1) * (2 * p - 1)) =
          Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) p *
          Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) (p - 1) *
          Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (2 * p - 1) ∧
        (1 ≤ k_c →
          Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (p * (p - 1) * (2 * p - 1)) =
            Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) p *
            Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (p - 1) *
            Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (2 * p - 1)))) ∧
      ((Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (q * (q + 1) * (2 * q + 1)) =
          Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) q *
          Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) (q + 1) *
          Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (2 * q + 1) ∧
        Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) (q * (q + 1) * (2 * q + 1)) =
          Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) q *
          Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (q + 1) *
          Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (2 * q + 1)) ∧
       (Nat.gcd (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) *
          ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q))) (q * (q + 1) * (2 * q + 1)) =
          Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) q *
          Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) (q + 1) *
          Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (2 * q + 1) ∧
        Nat.gcd ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1)) (q * (q + 1) * (2 * q + 1)) =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) q *
          Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (q + 1) *
          Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (2 * q + 1))))) ∧
    -- 3. Complete 24-coordinate resonant-window projections across (p, p - 1, 2p - 1) and (q, q + 1, 2q + 1)
    (((Nat.gcd W_U p =
         Nat.gcd (Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) (t_a * (t_a + 1) * (2 * t_a + 1))) p ∧
       Nat.gcd W_U (p - 1) =
         Nat.gcd (Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) ((t_a + 1) * (t_a + 2) * (2 * t_a + 3))) (p - 1) ∧
       Nat.gcd W_U (2 * p - 1) =
         Nat.gcd (Nat.gcd ((b * q_a - 1) * (b * q_a) * (2 * b * q_a - 1)) ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))) (2 * p - 1)) ∧
      (Nat.gcd W_Ubar p =
         Nat.gcd (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) p ∧
       Nat.gcd W_Ubar (p - 1) =
         Nat.gcd (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1))) (p - 1) ∧
       Nat.gcd W_Ubar (2 * p - 1) =
         Nat.gcd (Nat.gcd ((b * (q_a + 1)) * (b * (q_a + 1) + 1) * (2 * b * (q_a + 1) + 1)) (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))) (2 * p - 1)) ∧
      (Nat.gcd W_W p =
         Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1))
           (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) * ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q)))) p ∧
       Nat.gcd W_W (p - 1) =
         Nat.gcd (Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3))
           (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) * ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q)))) (p - 1) ∧
       Nat.gcd W_W (2 * p - 1) =
         Nat.gcd (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))
           (((q - u_c) + (u_c - q)) * ((q - (u_c + 1)) + ((u_c + 1) - q)) * ((2 * q - (2 * u_c + 1)) + ((2 * u_c + 1) - 2 * q)))) (2 * p - 1)) ∧
      (1 ≤ k_c →
       Nat.gcd W_Wbar p =
         Nat.gcd (Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1))) p ∧
       Nat.gcd W_Wbar (p - 1) =
         Nat.gcd (Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1))) (p - 1) ∧
       Nat.gcd W_Wbar (2 * p - 1) =
         Nat.gcd (Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) ((q + r_c) * (q + (r_c + 1)) * (2 * (q + r_c) + 1))) (2 * p - 1))) ∧
     ((Nat.gcd W_U q =
         Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1))) q ∧
       Nat.gcd W_U (q + 1) =
         Nat.gcd (Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1))) (q + 1) ∧
       Nat.gcd W_U (2 * q + 1) =
         Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) ((p + t_a) * (p + (t_a + 1)) * (2 * (p + t_a) + 1))) (2 * q + 1)) ∧
      (Nat.gcd W_Ubar q =
         Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))
           (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) * ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p)))) q ∧
       Nat.gcd W_Ubar (q + 1) =
         Nat.gcd (Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1))
           (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) * ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p)))) (q + 1) ∧
       Nat.gcd W_Ubar (2 * q + 1) =
         Nat.gcd (Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))
           (((p - tbar_a) + (tbar_a - p)) * ((p - (tbar_a + 1)) + ((tbar_a + 1) - p)) * ((2 * p - (2 * tbar_a + 1)) + ((2 * tbar_a + 1) - 2 * p)))) (2 * q + 1)) ∧
      (Nat.gcd W_W q =
         Nat.gcd (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) (u_c * (u_c + 1) * (2 * u_c + 1))) q ∧
       Nat.gcd W_W (q + 1) =
         Nat.gcd (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) ((u_c + 1) * (u_c + 2) * (2 * u_c + 3))) (q + 1) ∧
       Nat.gcd W_W (2 * q + 1) =
         Nat.gcd (Nat.gcd ((d * p_c) * (d * p_c + 1) * (2 * d * p_c + 1)) ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))) (2 * q + 1)) ∧
      (Nat.gcd W_Wbar q =
         Nat.gcd (Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) q ∧
       Nat.gcd W_Wbar (q + 1) =
         Nat.gcd (Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) ((r_c - 1) * r_c * (2 * r_c - 1))) (q + 1) ∧
       Nat.gcd W_Wbar (2 * q + 1) =
         Nat.gcd (Nat.gcd ((d * k_c - 1) * (d * k_c) * (2 * d * k_c - 1)) (r_c * (2 * r_c - 1) * (2 * r_c + 1))) (2 * q + 1)))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c W_U W_Ubar W_W W_Wbar hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formI := h_317.1.2.1
  clear h_317
  have h_335 := three_layer_primal_floor_dual_domain_triple_reductions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_335_p := h_335.1.2.1
  have h_335_q := h_335.1.2.2
  have h_335_q1 := h_335.2.1
  have h_335_p1 := h_335.2.2
  clear h_335
  have h_336 := three_layer_doubled_diagonal_form_two_triple_reductions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_336_2p1 := h_336.1.2
  have h_336_2q1 := h_336.2
  clear h_336
  -- 1. Universal multiplicative GCD decompositions against p(p - 1)(2p - 1) and q(q + 1)(2q + 1)
  have h_mul_p : ∀ X : ℕ,
      Nat.gcd X (p * (p - 1) * (2 * p - 1)) =
        Nat.gcd X p * Nat.gcd X (p - 1) * Nat.gcd X (2 * p - 1) := by
    intro X
    have hf := (h_formI (p - 1) X).1
    rw [show (p - 1) + 1 = p by omega,
        show 2 * (p - 1) + 1 = 2 * p - 1 by omega,
        Nat.mul_comm (p - 1) p] at hf
    rw [Nat.gcd_comm X (p * (p - 1) * (2 * p - 1)), hf,
        Nat.gcd_comm (p - 1) X, Nat.gcd_comm p X, Nat.gcd_comm (2 * p - 1) X]
    ring
  have h_mul_q : ∀ X : ℕ,
      Nat.gcd X (q * (q + 1) * (2 * q + 1)) =
        Nat.gcd X q * Nat.gcd X (q + 1) * Nat.gcd X (2 * q + 1) := by
    intro X
    rw [Nat.gcd_comm X (q * (q + 1) * (2 * q + 1)), (h_formI q X).1,
        Nat.gcd_comm q X, Nat.gcd_comm (q + 1) X, Nat.gcd_comm (2 * q + 1) X]
  -- 2. Exact 3-factor pure-remainder decompositions of all 8 component triples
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
  have h_proj_right : ∀ A B C M : ℕ,
      Nat.gcd B M = Nat.gcd C M →
      Nat.gcd (Nat.gcd A B) M = Nat.gcd (Nat.gcd A C) M := by
    intro A B C M hBC; rw [h_gcd_3 A B M, hBC, ← h_gcd_3 A C M]
  have h_proj_left : ∀ A B C M : ℕ,
      Nat.gcd A M = Nat.gcd C M →
      Nat.gcd (Nat.gcd A B) M = Nat.gcd (Nat.gcd C B) M := by
    intro A B C M hAC; rw [h_gcd_3 A B M, hAC, ← h_gcd_3 C B M]
  refine ⟨⟨fun X => ⟨h_mul_p X, h_mul_q X⟩,
           ⟨⟨⟨by rw [h_mul_p, h_335_p.1.1, h_335_p1.1.1, h_336_2p1.1.1],
              by rw [h_mul_p, h_335_p.1.2, h_335_p1.1.2, h_336_2p1.1.2]⟩,
             ⟨by rw [h_mul_p, h_335_p.2.1, h_335_p1.2.1, h_336_2p1.2.1],
              fun hkc => by rw [h_mul_p, h_335_p.2.2 hkc, h_335_p1.2.2 hkc, h_336_2p1.2.2 hkc]⟩⟩,
            ⟨⟨by rw [h_mul_q, h_335_q.1.1, h_335_q1.1.1, h_336_2q1.1.1],
              by rw [h_mul_q, h_335_q.1.2, h_335_q1.1.2, h_336_2q1.1.2]⟩,
             ⟨by rw [h_mul_q, h_335_q.2.1, h_335_q1.2.1, h_336_2q1.2.1],
              by rw [h_mul_q, h_335_q.2.2, h_335_q1.2.2, h_336_2q1.2.2]⟩⟩⟩⟩,
          ⟨⟨⟨h_proj_right _ _ _ p h_335_p.1.1,
             h_proj_right _ _ _ (p - 1) h_335_p1.1.1,
             h_proj_right _ _ _ (2 * p - 1) h_336_2p1.1.1⟩,
            ⟨h_proj_right _ _ _ p h_335_p.1.2,
             h_proj_right _ _ _ (p - 1) h_335_p1.1.2,
             h_proj_right _ _ _ (2 * p - 1) h_336_2p1.1.2⟩,
            ⟨h_proj_left _ _ _ p h_335_p.2.1,
             h_proj_left _ _ _ (p - 1) h_335_p1.2.1,
             h_proj_left _ _ _ (2 * p - 1) h_336_2p1.2.1⟩,
            fun hkc =>
              ⟨h_proj_left _ _ _ p (h_335_p.2.2 hkc),
               h_proj_left _ _ _ (p - 1) (h_335_p1.2.2 hkc),
               h_proj_left _ _ _ (2 * p - 1) (h_336_2p1.2.2 hkc)⟩⟩,
           ⟨⟨h_proj_left _ _ _ q h_335_q.1.1,
             h_proj_left _ _ _ (q + 1) h_335_q1.1.1,
             h_proj_left _ _ _ (2 * q + 1) h_336_2q1.1.1⟩,
            ⟨h_proj_left _ _ _ q h_335_q.1.2,
             h_proj_left _ _ _ (q + 1) h_335_q1.1.2,
             h_proj_left _ _ _ (2 * q + 1) h_336_2q1.1.2⟩,
            ⟨h_proj_right _ _ _ q h_335_q.2.1,
             h_proj_right _ _ _ (q + 1) h_335_q1.2.1,
             h_proj_right _ _ _ (2 * q + 1) h_336_2q1.2.1⟩,
            ⟨h_proj_right _ _ _ q h_335_q.2.2,
             h_proj_right _ _ _ (q + 1) h_335_q1.2.2,
             h_proj_right _ _ _ (2 * q + 1) h_336_2q1.2.2⟩⟩⟩⟩

/-- **Three-Layer Complementary Component-Triple Joint Primal/Floor Decompositions and
Divisor Absorption Theorem (Theorem 338)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Joint Complementary Component-Triple Decompositions against $p(p - 1)(2p - 1)$**:
   The joint GCDs $\gcd(S_U, S_{\bar{U}})$ and $\gcd(Q_W, Q_{\bar{W}})$ (under $1 \le k_c$) against
   $p(p - 1)(2p - 1)$ factor into the 3-fold products of joint complementary remainder-triple GCDs
   on $(p, p - 1, 2p - 1)$.
2. **Joint Complementary Component-Triple Decompositions against $q(q + 1)(2q + 1)$**:
   The joint GCDs $\gcd(Q_U, Q_{\bar{U}})$ and $\gcd(S_W, S_{\bar{W}})$ against
   $q(q + 1)(2q + 1)$ factor into the 3-fold products of joint complementary remainder-triple GCDs
   on $(q, q + 1, 2q + 1)$.
3. **Exact Divisor Absorption and Adjacent Form I Collapse of Complementary Component Triples**:
   - $b \mid \gcd(Q_U, Q_{\bar{U}})$ with $\gcd(\gcd(Q_U, Q_{\bar{U}}), b) = b$, and
     $d \mid \gcd(Q_W, Q_{\bar{W}})$ with $\gcd(\gcd(Q_W, Q_{\bar{W}}), d) = d$;
   - $\gcd(\gcd(S_U, S_{\bar{U}}), b) = \gcd(\gcd(W_U, W_{\bar{U}}), b)
     = \gcd(\bar{t}_a \gcd((\bar{t}_a - 1)(2 \bar{t}_a - 1), 6), b)$,
     and $\gcd(\gcd(S_W, S_{\bar{W}}), d) = \gcd(\gcd(W_W, W_{\bar{W}}), d)
     = \gcd(r_c \gcd((r_c - 1)(2 r_c - 1), 6), d)$. -/
theorem three_layer_complementary_component_triple_joint_decompositions_of_lt_Q₃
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
    -- 1. Joint complementary component-triple decompositions against p(p - 1)(2p - 1)
    ((Nat.gcd (Nat.gcd S_U S_Ubar) (p * (p - 1) * (2 * p - 1)) =
        Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) p *
        Nat.gcd (Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1))) (p - 1) *
        Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))) (2 * p - 1) ∧
      (1 ≤ k_c →
       Nat.gcd (Nat.gcd Q_W Q_Wbar) (p * (p - 1) * (2 * p - 1)) =
         Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) p *
         Nat.gcd (Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) ((r_c - 1) * r_c * (2 * r_c - 1))) (p - 1) *
         Nat.gcd (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (r_c * (2 * r_c - 1) * (2 * r_c + 1))) (2 * p - 1))) ∧
     -- 2. Joint complementary component-triple decompositions against q(q + 1)(2q + 1)
     (Nat.gcd (Nat.gcd Q_U Q_Ubar) (q * (q + 1) * (2 * q + 1)) =
        Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) q *
        Nat.gcd (Nat.gcd ((t_a + 1) * (t_a + 2) * (2 * t_a + 3)) ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1))) (q + 1) *
        Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))) (2 * q + 1) ∧
      Nat.gcd (Nat.gcd S_W S_Wbar) (q * (q + 1) * (2 * q + 1)) =
        Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) q *
        Nat.gcd (Nat.gcd ((u_c + 1) * (u_c + 2) * (2 * u_c + 3)) ((r_c - 1) * r_c * (2 * r_c - 1))) (q + 1) *
        Nat.gcd (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (r_c * (2 * r_c - 1) * (2 * r_c + 1))) (2 * q + 1))) ∧
    -- 3. Exact divisor absorption and adjacent Form I collapse of complementary component triples
    (((b ∣ Nat.gcd Q_U Q_Ubar ∧ Nat.gcd (Nat.gcd Q_U Q_Ubar) b = b) ∧
      (d ∣ Nat.gcd Q_W Q_Wbar ∧ Nat.gcd (Nat.gcd Q_W Q_Wbar) d = d)) ∧
     ((Nat.gcd (Nat.gcd S_U S_Ubar) b = Nat.gcd (Nat.gcd W_U W_Ubar) b ∧
       Nat.gcd (Nat.gcd S_U S_Ubar) b =
         Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) b) ∧
      (Nat.gcd (Nat.gcd S_W S_Wbar) d = Nat.gcd (Nat.gcd W_W W_Wbar) d ∧
       Nat.gcd (Nat.gcd S_W S_Wbar) d =
         Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) d))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_334 := three_layer_resonant_window_divisor_reduction_and_cross_domain_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_334_pr := h_334.1.2.1
  have h_334_fl := h_334.1.2.2
  clear h_334
  have h_335 := three_layer_primal_floor_dual_domain_triple_reductions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_335_p := h_335.1.2.1
  have h_335_q := h_335.1.2.2
  have h_335_q1 := h_335.2.1
  have h_335_p1 := h_335.2.2
  clear h_335
  have h_336 := three_layer_doubled_diagonal_form_two_triple_reductions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_336_2p1 := h_336.1.2
  have h_336_2q1 := h_336.2
  clear h_336
  have h_337 := three_layer_full_primal_and_floor_triple_decompositions_and_window_projections_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul_pq := h_337.1.1
  clear h_337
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
  have h_gcd_pair : ∀ A B C D M : ℕ,
      Nat.gcd A M = Nat.gcd C M → Nat.gcd B M = Nat.gcd D M →
      Nat.gcd (Nat.gcd A B) M = Nat.gcd (Nat.gcd C D) M := by
    intro A B C D M hA hB; rw [h_gcd_3 A B M, hA, hB, ← h_gcd_3 C D M]
  have hb_dvd_Q_U : b ∣ Q_U :=
    dvd_trans ⟨q_a, rfl⟩
      (dvd_trans (dvd_mul_left (b * q_a) (b * q_a - 1)) (dvd_mul_right _ (2 * b * q_a - 1)))
  have hb_dvd_Q_Ubar : b ∣ Q_Ubar :=
    dvd_trans ⟨q_a + 1, rfl⟩
      (dvd_trans (dvd_mul_right (b * (q_a + 1)) _) (dvd_mul_right _ _))
  have hd_dvd_Q_W : d ∣ Q_W :=
    dvd_trans ⟨p_c, rfl⟩
      (dvd_trans (dvd_mul_right (d * p_c) _) (dvd_mul_right _ _))
  have hd_dvd_Q_Wbar : d ∣ Q_Wbar :=
    dvd_trans ⟨k_c, rfl⟩
      (dvd_trans (dvd_mul_left (d * k_c) (d * k_c - 1)) (dvd_mul_right _ (2 * d * k_c - 1)))
  have hb_dvd_QUUbar : b ∣ Nat.gcd Q_U Q_Ubar := Nat.dvd_gcd hb_dvd_Q_U hb_dvd_Q_Ubar
  have hd_dvd_QWWbar : d ∣ Nat.gcd Q_W Q_Wbar := Nat.dvd_gcd hd_dvd_Q_W hd_dvd_Q_Wbar
  have h_gcd_dvd_left : ∀ A B M : ℕ, M ∣ A → Nat.gcd (Nat.gcd A B) M = Nat.gcd B M := by
    intro A B M hMA
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ M) (Nat.gcd_dvd_right A B))
        (Nat.gcd_dvd_right _ M)
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right B M) hMA) (Nat.gcd_dvd_left B M))
        (Nat.gcd_dvd_right B M)
  have h_SUUbar_WU : Nat.gcd (Nat.gcd S_U S_Ubar) b = Nat.gcd (Nat.gcd W_U W_Ubar) b := by
    rw [h_gcd_3 S_U S_Ubar b, h_gcd_3 W_U W_Ubar b,
        h_gcd_dvd_left Q_U S_U b hb_dvd_Q_U,
        h_gcd_dvd_left Q_Ubar S_Ubar b hb_dvd_Q_Ubar]
  have h_SWWbar_WW : Nat.gcd (Nat.gcd S_W S_Wbar) d = Nat.gcd (Nat.gcd W_W W_Wbar) d := by
    rw [h_gcd_3 S_W S_Wbar d, h_gcd_3 W_W W_Wbar d,
        h_gcd_dvd_left Q_W S_W d hd_dvd_Q_W,
        h_gcd_dvd_left Q_Wbar S_Wbar d hd_dvd_Q_Wbar]
  refine ⟨⟨⟨by rw [(h_mul_pq (Nat.gcd S_U S_Ubar)).1,
                   h_gcd_pair _ _ _ _ p h_335_p.1.1 h_335_p.1.2,
                   h_gcd_pair _ _ _ _ (p - 1) h_335_p1.1.1 h_335_p1.1.2,
                   h_gcd_pair _ _ _ _ (2 * p - 1) h_336_2p1.1.1 h_336_2p1.1.2],
            fun hkc => by
              rw [(h_mul_pq (Nat.gcd Q_W Q_Wbar)).1,
                  h_gcd_pair _ _ _ _ p h_335_p.2.1 (h_335_p.2.2 hkc),
                  h_gcd_pair _ _ _ _ (p - 1) h_335_p1.2.1 (h_335_p1.2.2 hkc),
                  h_gcd_pair _ _ _ _ (2 * p - 1) h_336_2p1.2.1 (h_336_2p1.2.2 hkc)]⟩,
           ⟨by rw [(h_mul_pq (Nat.gcd Q_U Q_Ubar)).2,
                   h_gcd_pair _ _ _ _ q h_335_q.1.1 h_335_q.1.2,
                   h_gcd_pair _ _ _ _ (q + 1) h_335_q1.1.1 h_335_q1.1.2,
                   h_gcd_pair _ _ _ _ (2 * q + 1) h_336_2q1.1.1 h_336_2q1.1.2],
            by rw [(h_mul_pq (Nat.gcd S_W S_Wbar)).2,
                   h_gcd_pair _ _ _ _ q h_335_q.2.1 h_335_q.2.2,
                   h_gcd_pair _ _ _ _ (q + 1) h_335_q1.2.1 h_335_q1.2.2,
                   h_gcd_pair _ _ _ _ (2 * q + 1) h_336_2q1.2.1 h_336_2q1.2.2]⟩⟩,
          ⟨⟨⟨hb_dvd_QUUbar, Nat.gcd_eq_right hb_dvd_QUUbar⟩,
            ⟨hd_dvd_QWWbar, Nat.gcd_eq_right hd_dvd_QWWbar⟩⟩,
           ⟨⟨h_SUUbar_WU, h_SUUbar_WU.trans h_334_pr.2.2.1⟩,
            ⟨h_SWWbar_WW, h_SWWbar_WW.trans h_334_fl.2.2.1⟩⟩⟩⟩

end Erdos972
