import Submission.QuotientRemainderGcd

/-!
# Resonant-Window Layer-0 Divisor Concentration and Cross-Divisor Sieve for Erdős Problem 972
-/

set_option linter.style.longLine false

namespace Erdos972

/-- **Three-Layer Layer-0 Divisor Concentration and Upper-Layer Divisor Coprimality Theorem (Theorem 339)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Upper-Layer (Layer-1 and Layer-2) Divisor Coprimality across All Shifts $K \in \mathbb{N}$**:
   - $\gcd(b q_a - 1, b) = \gcd(2 b q_a - 1, b) = \gcd(b(q_a + 1) + 1, b) = \gcd(2b(q_a + 1) + 1, b) = 1$,
   - $\gcd(d p_c + 1, d) = \gcd(2 d p_c + 1, d) = 1$, and under $1 \le k_c$,
     $\gcd(d k_c - 1, d) = \gcd(2 d k_c - 1, d) = 1$,
   - For all $K \in \mathbb{N}$, all Layer-1 and Layer-2 shifted cofactor GCDs of $U$ and $\bar{U}$
     are coprime to $b$, and all Layer-1 and Layer-2 shifted cofactor GCDs of $W$ and $\bar{W}$
     (under $1 \le k_c$) are coprime to $d$.
2. **Universal Layer-0 Divisor Concentration across All Shifts $K \in \mathbb{N}$**:
   For every $K \in \mathbb{N}$:
   - $\gcd(\gcd(U_{0, K}), b) = \gcd(\gcd(\bar{U}_{0, K}), b) = \gcd(K, b)$ and
     $\gcd(\gcd(2 \bullet U_{0, 2K + 1}), b) = \gcd(\gcd(2 \bullet \bar{U}_{0, 2K + 1}), b) = \gcd(2K + 1, b)$,
   - $\gcd(\gcd(W_{0, K}), d) = \gcd(\gcd(\bar{W}_{0, K}), d) = \gcd(K, d)$ and
     $\gcd(\gcd(2 \bullet W_{0, 2K + 1}), d) = \gcd(\gcd(2 \bullet \bar{W}_{0, 2K + 1}), d) = \gcd(2K + 1, d)$.
3. **Exact Layer-0 Resonant-Shift Factorization of $(b, q, q + 1, 2q + 1)$ and $(d, p, p - 1, 2p - 1)$**:
   - At $K = t_a$ ($U$) and $K = \bar{t}_a$ ($\bar{U}$):
     $\gcd(\gcd(U_{0, t_a}), b) = \gcd(\gcd(\bar{U}_{0, \bar{t}_a}), b) = \gcd(t_a, \bar{t}_a) = \gcd(b, q)$,
     $\gcd(\gcd(U_{0, t_a + 1}), b) = \gcd(\gcd(\bar{U}_{0, \bar{t}_a - 1}), b) = \gcd(t_a + 1, \bar{t}_a - 1) = \gcd(b, q + 1)$,
     $\gcd(\gcd(2 \bullet U_{0, 2 t_a + 1}), b) = \gcd(\gcd(2 \bullet \bar{U}_{0, 2 \bar{t}_a - 1}), b) = \gcd(2 t_a + 1, 2 \bar{t}_a - 1) = \gcd(b, 2q + 1)$;
   - At $K = u_c$ ($W$) and $K = r_c$ ($\bar{W}$):
     $\gcd(\gcd(W_{0, u_c}), d) = \gcd(\gcd(\bar{W}_{0, r_c}), d) = \gcd(u_c, r_c) = \gcd(p, d)$,
     $\gcd(\gcd(W_{0, u_c + 1}), d) = \gcd(\gcd(\bar{W}_{0, r_c - 1}), d) = \gcd(u_c + 1, r_c - 1) = \gcd(p - 1, d)$,
     $\gcd(\gcd(2 \bullet W_{0, 2 u_c + 1}), d) = \gcd(\gcd(2 \bullet \bar{W}_{0, 2 r_c - 1}), d) = \gcd(2 u_c + 1, 2 r_c - 1) = \gcd(2p - 1, d)$. -/
theorem three_layer_layer_zero_divisor_concentration_and_upper_layer_coprimality_of_lt_Q₃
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
    -- 1. Universal upper-layer (Layer-1 and Layer-2) divisor coprimality across all shifts K : ℕ
    ((((Nat.Coprime (b * q_a - 1) b ∧ Nat.Coprime (2 * b * q_a - 1) b ∧
        Nat.Coprime (b * (q_a + 1) + 1) b ∧ Nat.Coprime (2 * b * (q_a + 1) + 1) b) ∧
       (Nat.Coprime (d * p_c + 1) d ∧ Nat.Coprime (2 * d * p_c + 1) d ∧
        (1 ≤ k_c → Nat.Coprime (d * k_c - 1) d ∧ Nat.Coprime (2 * d * k_c - 1) d))) ∧
      (∀ K : ℕ,
        (Nat.Coprime (Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃)) b ∧
         Nat.Coprime (Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃)) b ∧
         Nat.Coprime (Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃)) b ∧
         Nat.Coprime (Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃)) b) ∧
        (Nat.Coprime (Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃))) d ∧
         Nat.Coprime (Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃))) d ∧
         (1 ≤ k_c →
           Nat.Coprime (Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃))) d ∧
           Nat.Coprime (Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃))) d)))) ∧
     -- 2. Universal Layer-0 divisor concentration across all shifts K : ℕ
     (∀ K : ℕ,
        (Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃)) b = Nat.gcd K b ∧
         Nat.gcd (Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃)) b = Nat.gcd K b ∧
         Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * K + 1) * P₂) (2 * (s_a * b) + (2 * K + 1) * P₃)) b =
           Nat.gcd (2 * K + 1) b ∧
         Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * K + 1) * P₂) (2 * (sbar_a * b) + (2 * K + 1) * P₃)) b =
           Nat.gcd (2 * K + 1) b) ∧
        (Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d)) d = Nat.gcd K d ∧
         Nat.gcd (Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d)) d = Nat.gcd K d ∧
         Nat.gcd (Nat.gcd ((2 * K + 1) * Q₂ + 2 * (w_c * d)) ((2 * K + 1) * Q₃ + 2 * (s_c * d))) d =
           Nat.gcd (2 * K + 1) d ∧
         Nat.gcd (Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d)) ((2 * K + 1) * Q₃ + 2 * (z_c * d))) d =
           Nat.gcd (2 * K + 1) d))) ∧
    -- 3. Exact Layer-0 resonant-shift factorization of (b, q, q + 1, 2q + 1) and (d, p, p - 1, 2p - 1)
    (((Nat.gcd (Nat.gcd (w_a * b + t_a * P₂) (s_a * b + t_a * P₃)) b = Nat.gcd b q ∧
       Nat.gcd (Nat.gcd (wbar_a * b + tbar_a * P₂) (sbar_a * b + tbar_a * P₃)) b = Nat.gcd b q) ∧
      (Nat.gcd (Nat.gcd (w_a * b + (t_a + 1) * P₂) (s_a * b + (t_a + 1) * P₃)) b = Nat.gcd b (q + 1) ∧
       Nat.gcd (Nat.gcd (wbar_a * b + (tbar_a - 1) * P₂) (sbar_a * b + (tbar_a - 1) * P₃)) b =
         Nat.gcd b (q + 1)) ∧
      (Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * t_a + 1) * P₂) (2 * (s_a * b) + (2 * t_a + 1) * P₃)) b =
         Nat.gcd b (2 * q + 1) ∧
       Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * tbar_a - 1) * P₂)
         (2 * (sbar_a * b) + (2 * tbar_a - 1) * P₃)) b = Nat.gcd b (2 * q + 1))) ∧
     ((Nat.gcd (Nat.gcd (u_c * Q₂ + w_c * d) (u_c * Q₃ + s_c * d)) d = Nat.gcd p d ∧
       Nat.gcd (Nat.gcd (r_c * Q₂ + v_c * d) (r_c * Q₃ + z_c * d)) d = Nat.gcd p d) ∧
      (Nat.gcd (Nat.gcd ((u_c + 1) * Q₂ + w_c * d) ((u_c + 1) * Q₃ + s_c * d)) d =
         Nat.gcd (p - 1) d ∧
       Nat.gcd (Nat.gcd ((r_c - 1) * Q₂ + v_c * d) ((r_c - 1) * Q₃ + z_c * d)) d =
         Nat.gcd (p - 1) d) ∧
      (Nat.gcd (Nat.gcd ((2 * u_c + 1) * Q₂ + 2 * (w_c * d))
         ((2 * u_c + 1) * Q₃ + 2 * (s_c * d))) d = Nat.gcd (2 * p - 1) d ∧
       Nat.gcd (Nat.gcd ((2 * r_c - 1) * Q₂ + 2 * (v_c * d))
         ((2 * r_c - 1) * Q₃ + 2 * (z_c * d))) d = Nat.gcd (2 * p - 1) d))) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have h_bqa_pos : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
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
  have h_322 := three_layer_odd_shift_doubled_parity_collapse_and_ninefold_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_322_U0 := fun M => (h_322 M).1.1.1.1
  have h_322_Ubar0 := fun M => (h_322 M).1.1.2.1
  have h_322_W0 := fun M => (h_322 M).1.2.1.1
  have h_322_Wbar0 := fun M => (h_322 M).1.2.2.1
  clear h_322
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
  have h_334 := three_layer_resonant_window_divisor_reduction_and_cross_domain_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mod_shift := fun N K M hMN => (h_334.1.1 N K M hMN).1.1
  have h_mod_abs := fun N K M hMN => (h_334.1.1 N K M hMN).1.2
  clear h_334
  -- 1. Universal upper-layer divisor coprimality
  have h_cop_sub1 : ∀ M Q : ℕ, 1 ≤ M * Q → Nat.Coprime (M * Q - 1) M := by
    intro M Q hMQ
    refine Nat.coprime_of_dvd' (fun k hk hk1 hkM => ?_)
    have hkMQ : k ∣ M * Q := dvd_mul_of_dvd_left hkM Q
    have hid : (M * Q - 1) + 1 = M * Q := Nat.sub_add_cancel hMQ
    exact (Nat.dvd_add_right hk1).mp (hid.symm ▸ hkMQ)
  have h_cop_2sub1 : ∀ M Q : ℕ, 1 ≤ M * Q → Nat.Coprime (2 * M * Q - 1) M := by
    intro M Q hMQ
    refine Nat.coprime_of_dvd' (fun k hk hk1 hkM => ?_)
    have hk2MQ : k ∣ 2 * M * Q := by
      rw [show 2 * M * Q = M * (2 * Q) by ring]
      exact dvd_mul_of_dvd_left hkM (2 * Q)
    have hid : (2 * M * Q - 1) + 1 = 2 * M * Q :=
      Nat.sub_add_cancel (by rw [mul_assoc]; omega)
    exact (Nat.dvd_add_right hk1).mp (hid.symm ▸ hk2MQ)
  have h_cop_add1 : ∀ M Q : ℕ, Nat.Coprime (M * Q + 1) M := by
    intro M Q
    refine Nat.coprime_of_dvd' (fun k hk hk1 hkM => ?_)
    have hkMQ : k ∣ M * Q := dvd_mul_of_dvd_left hkM Q
    exact (Nat.dvd_add_right hkMQ).mp hk1
  have h_cop_2add1 : ∀ M Q : ℕ, Nat.Coprime (2 * M * Q + 1) M := by
    intro M Q
    refine Nat.coprime_of_dvd' (fun k hk hk1 hkM => ?_)
    have hk2MQ : k ∣ 2 * M * Q := by
      rw [show 2 * M * Q = M * (2 * Q) by ring]
      exact dvd_mul_of_dvd_left hkM (2 * Q)
    exact (Nat.dvd_add_right hk2MQ).mp hk1
  have hc_bqa1 : Nat.Coprime (b * q_a - 1) b := h_cop_sub1 b q_a h_bqa_pos
  have hc_2bqa1 : Nat.Coprime (2 * b * q_a - 1) b := h_cop_2sub1 b q_a h_bqa_pos
  have hc_bqa_add1 : Nat.Coprime (b * (q_a + 1) + 1) b := h_cop_add1 b (q_a + 1)
  have hc_2bqa_add1 : Nat.Coprime (2 * b * (q_a + 1) + 1) b := h_cop_2add1 b (q_a + 1)
  have hc_dpc1 : Nat.Coprime (d * p_c + 1) d := h_cop_add1 d p_c
  have hc_2dpc1 : Nat.Coprime (2 * d * p_c + 1) d := h_cop_2add1 d p_c
  have hc_dkc : 1 ≤ k_c → Nat.Coprime (d * k_c - 1) d ∧ Nat.Coprime (2 * d * k_c - 1) d :=
    fun hkc => ⟨h_cop_sub1 d k_c (Nat.mul_pos hd_pos hkc),
                h_cop_2sub1 d k_c (Nat.mul_pos hd_pos hkc)⟩
  -- 2. Universal Layer-0 divisor concentration across all shifts K : ℕ
  have h_gcd_dvd_left : ∀ A B M : ℕ, M ∣ A → Nat.gcd (Nat.gcd A B) M = Nat.gcd B M := by
    intro A B M hMA
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ M) (Nat.gcd_dvd_right A B))
        (Nat.gcd_dvd_right _ M)
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right B M) hMA) (Nat.gcd_dvd_left B M))
        (Nat.gcd_dvd_right B M)
  have h_gcd_dvd_right : ∀ A B M : ℕ, M ∣ B → Nat.gcd (Nat.gcd A B) M = Nat.gcd A M := by
    intro A B M hMB
    rw [Nat.gcd_comm A B, h_gcd_dvd_left B A M hMB]
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have hb_dvd_2p : b ∣ 2 * p := dvd_mul_of_dvd_right hb_dvd_p 2
  have hd_dvd_2q : d ∣ 2 * q := dvd_mul_of_dvd_right hd_dvd_q 2
  have h_L0_U : ∀ K : ℕ,
      Nat.gcd (Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃)) b = Nat.gcd K b := by
    intro K
    rw [h_305_U0 K, h_gcd_dvd_left (b * q_a) (p + K) b ⟨q_a, rfl⟩,
        h_mod_shift p K b hb_dvd_p]
  have h_L0_Ubar : ∀ K : ℕ,
      Nat.gcd (Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃)) b = Nat.gcd K b := by
    intro K
    rw [(h_315_2 K).1.1.1,
        h_gcd_dvd_right ((p - K) + (K - p)) (b * (q_a + 1)) b ⟨q_a + 1, rfl⟩,
        h_mod_abs p K b hb_dvd_p]
  have h_L0_2U : ∀ K : ℕ,
      Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * K + 1) * P₂) (2 * (s_a * b) + (2 * K + 1) * P₃)) b =
        Nat.gcd (2 * K + 1) b := by
    intro K
    rw [h_322_U0 K, h_gcd_dvd_left (b * q_a) (2 * (p + K) + 1) b ⟨q_a, rfl⟩,
        show 2 * (p + K) + 1 = 2 * p + (2 * K + 1) by ring,
        h_mod_shift (2 * p) (2 * K + 1) b hb_dvd_2p]
  have h_L0_2Ubar : ∀ K : ℕ,
      Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * K + 1) * P₂) (2 * (sbar_a * b) + (2 * K + 1) * P₃)) b =
        Nat.gcd (2 * K + 1) b := by
    intro K
    rw [h_322_Ubar0 K,
        h_gcd_dvd_right ((2 * p - (2 * K + 1)) + ((2 * K + 1) - 2 * p)) (b * (q_a + 1)) b ⟨q_a + 1, rfl⟩,
        h_mod_abs (2 * p) (2 * K + 1) b hb_dvd_2p]
  have h_L0_W : ∀ K : ℕ,
      Nat.gcd (Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d)) d = Nat.gcd K d := by
    intro K
    rw [(h_315_2 K).2.1.1,
        h_gcd_dvd_right ((q - K) + (K - q)) (d * p_c) d ⟨p_c, rfl⟩,
        h_mod_abs q K d hd_dvd_q]
  have h_L0_Wbar : ∀ K : ℕ,
      Nat.gcd (Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d)) d = Nat.gcd K d := by
    intro K
    rw [h_305_W20 K, h_gcd_dvd_left (d * k_c) (q + K) d ⟨k_c, rfl⟩,
        h_mod_shift q K d hd_dvd_q]
  have h_L0_2W : ∀ K : ℕ,
      Nat.gcd (Nat.gcd ((2 * K + 1) * Q₂ + 2 * (w_c * d)) ((2 * K + 1) * Q₃ + 2 * (s_c * d))) d =
        Nat.gcd (2 * K + 1) d := by
    intro K
    rw [h_322_W0 K,
        h_gcd_dvd_right ((2 * q - (2 * K + 1)) + ((2 * K + 1) - 2 * q)) (d * p_c) d ⟨p_c, rfl⟩,
        h_mod_abs (2 * q) (2 * K + 1) d hd_dvd_2q]
  have h_L0_2Wbar : ∀ K : ℕ,
      Nat.gcd (Nat.gcd ((2 * K + 1) * Q₂ + 2 * (v_c * d)) ((2 * K + 1) * Q₃ + 2 * (z_c * d))) d =
        Nat.gcd (2 * K + 1) d := by
    intro K
    rw [h_322_Wbar0 K, h_gcd_dvd_left (d * k_c) (2 * (q + K) + 1) d ⟨k_c, rfl⟩,
        show 2 * (q + K) + 1 = 2 * q + (2 * K + 1) by ring,
        h_mod_shift (2 * q) (2 * K + 1) d hd_dvd_2q]
  -- 3. Exact Layer-0 resonant-shift factorization
  have h_res_U_0 : Nat.gcd (Nat.gcd (w_a * b + t_a * P₂) (s_a * b + t_a * P₃)) b = Nat.gcd b q := by
    rw [h_L0_U t_a, ← h_328_pr.2.1.1, h_331_b.1.1]
  have h_res_Ubar_0 :
      Nat.gcd (Nat.gcd (wbar_a * b + tbar_a * P₂) (sbar_a * b + tbar_a * P₃)) b = Nat.gcd b q := by
    rw [h_L0_Ubar tbar_a, ← h_328_pr.2.1.2, ← h_328_pr.2.1.1, h_331_b.1.1]
  have h_res_U_1 :
      Nat.gcd (Nat.gcd (w_a * b + (t_a + 1) * P₂) (s_a * b + (t_a + 1) * P₃)) b = Nat.gcd b (q + 1) := by
    rw [h_L0_U (t_a + 1), ← h_328_pr.2.2.1.1, h_331_b.2.1.1]
  have h_res_Ubar_1 :
      Nat.gcd (Nat.gcd (wbar_a * b + (tbar_a - 1) * P₂) (sbar_a * b + (tbar_a - 1) * P₃)) b =
        Nat.gcd b (q + 1) := by
    rw [h_L0_Ubar (tbar_a - 1), ← h_328_pr.2.2.1.2, ← h_328_pr.2.2.1.1, h_331_b.2.1.1]
  have h_res_2U :
      Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * t_a + 1) * P₂) (2 * (s_a * b) + (2 * t_a + 1) * P₃)) b =
        Nat.gcd b (2 * q + 1) := by
    rw [h_L0_2U t_a, ← h_328_pr.2.2.2.1.1, h_331_b.2.2.1]
  have h_res_2Ubar :
      Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * tbar_a - 1) * P₂)
        (2 * (sbar_a * b) + (2 * tbar_a - 1) * P₃)) b = Nat.gcd b (2 * q + 1) := by
    have h2 : 2 * (tbar_a - 1) + 1 = 2 * tbar_a - 1 := by omega
    rw [← h2, h_L0_2Ubar (tbar_a - 1), h2, ← h_328_pr.2.2.2.1.2, ← h_328_pr.2.2.2.1.1, h_331_b.2.2.1]
  have h_res_W_0 : Nat.gcd (Nat.gcd (u_c * Q₂ + w_c * d) (u_c * Q₃ + s_c * d)) d = Nat.gcd p d := by
    rw [h_L0_W u_c, ← h_328_fl.2.1.1, h_331_d.1.1]
  have h_res_Wbar_0 : Nat.gcd (Nat.gcd (r_c * Q₂ + v_c * d) (r_c * Q₃ + z_c * d)) d = Nat.gcd p d := by
    rw [h_L0_Wbar r_c, ← h_328_fl.2.1.2, ← h_328_fl.2.1.1, h_331_d.1.1]
  have h_res_W_1 :
      Nat.gcd (Nat.gcd ((u_c + 1) * Q₂ + w_c * d) ((u_c + 1) * Q₃ + s_c * d)) d = Nat.gcd (p - 1) d := by
    rw [h_L0_W (u_c + 1), ← h_328_fl.2.2.1.1, h_331_d.2.1.1]
  have h_res_Wbar_1 :
      Nat.gcd (Nat.gcd ((r_c - 1) * Q₂ + v_c * d) ((r_c - 1) * Q₃ + z_c * d)) d = Nat.gcd (p - 1) d := by
    rw [h_L0_Wbar (r_c - 1), ← h_328_fl.2.2.1.2, ← h_328_fl.2.2.1.1, h_331_d.2.1.1]
  have h_res_2W :
      Nat.gcd (Nat.gcd ((2 * u_c + 1) * Q₂ + 2 * (w_c * d)) ((2 * u_c + 1) * Q₃ + 2 * (s_c * d))) d =
        Nat.gcd (2 * p - 1) d := by
    rw [h_L0_2W u_c, ← h_328_fl.2.2.2.1.1, h_331_d.2.2.1]
  have h_res_2Wbar :
      Nat.gcd (Nat.gcd ((2 * r_c - 1) * Q₂ + 2 * (v_c * d)) ((2 * r_c - 1) * Q₃ + 2 * (z_c * d))) d =
        Nat.gcd (2 * p - 1) d := by
    have h2 : 2 * (r_c - 1) + 1 = 2 * r_c - 1 := by omega
    rw [← h2, h_L0_2Wbar (r_c - 1), h2, ← h_328_fl.2.2.2.1.2, ← h_328_fl.2.2.2.1.1, h_331_d.2.2.1]
  refine ⟨⟨⟨⟨⟨hc_bqa1, hc_2bqa1, hc_bqa_add1, hc_2bqa_add1⟩,
             ⟨hc_dpc1, hc_2dpc1, hc_dkc⟩⟩,
            fun K =>
              ⟨⟨by rw [h_305_U1 K]; exact hc_bqa1.coprime_dvd_left (Nat.gcd_dvd_left _ _),
                by rw [h_305_U2 K]; exact hc_2bqa1.coprime_dvd_left (Nat.gcd_dvd_left _ _),
                by rw [(h_315_2 K).1.1.2.1]; exact hc_bqa_add1.coprime_dvd_left (Nat.gcd_dvd_right _ _),
                by rw [(h_315_2 K).1.1.2.2]; exact hc_2bqa_add1.coprime_dvd_left (Nat.gcd_dvd_right _ _)⟩,
               ⟨by rw [(h_315_2 K).2.1.2.1]; exact hc_dpc1.coprime_dvd_left (Nat.gcd_dvd_right _ _),
                by rw [(h_315_2 K).2.1.2.2]; exact hc_2dpc1.coprime_dvd_left (Nat.gcd_dvd_right _ _),
                fun hkc =>
                  ⟨by rw [(h_306_Wbar hkc K).1]; exact (hc_dkc hkc).1.coprime_dvd_left (Nat.gcd_dvd_left _ _),
                   by rw [(h_306_Wbar hkc K).2.1]; exact (hc_dkc hkc).2.coprime_dvd_left (Nat.gcd_dvd_left _ _)⟩⟩⟩⟩,
           fun K => ⟨⟨h_L0_U K, h_L0_Ubar K, h_L0_2U K, h_L0_2Ubar K⟩,
                     ⟨h_L0_W K, h_L0_Wbar K, h_L0_2W K, h_L0_2Wbar K⟩⟩⟩,
          ⟨⟨⟨h_res_U_0, h_res_Ubar_0⟩, ⟨h_res_U_1, h_res_Ubar_1⟩, ⟨h_res_2U, h_res_2Ubar⟩⟩,
           ⟨⟨h_res_W_0, h_res_Wbar_0⟩, ⟨h_res_W_1, h_res_Wbar_1⟩, ⟨h_res_2W, h_res_2Wbar⟩⟩⟩⟩

/-- **Three-Layer Cross-Divisor and Common-Divisor $\gcd(b, d)$ Resonant-Window Absorption Theorem (Theorem 340)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Common-Divisor $\gcd(b, d)$ Divisibility and Absorption across All Remainders,
   Component Triples, and Resonant Windows**:
   - $\gcd(b, d)$ divides all four remainders $t_a, \bar{t}_a, u_c, r_c$,
   - $\gcd(b, d)$ divides all eight component triples $Q_U, S_U, Q_{\bar{U}}, S_{\bar{U}}, Q_W, S_W, Q_{\bar{W}}, S_{\bar{W}}$,
   - $\gcd(b, d)$ divides all four resonant windows $W_U, W_{\bar{U}}, W_W, W_{\bar{W}}$ and their
     4-branch joint GCD $\gcd(\gcd(W_U, W_{\bar{U}}), \gcd(W_W, W_{\bar{W}}))$, with exact GCD equal to $\gcd(b, d)$.
2. **Cross-Divisor ($d$ on $U, \bar{U}$ and $b$ on $W, \bar{W}$) and Codivisor ($a, c$) Reductions**:
   Modulo any divisor of $p$ (in particular $b$ and $a$) or any divisor of $q$ (in particular $d$ and $c$),
   the corresponding component triples and resonant windows reduce to pure remainder Form I triples.
3. **Cross-Divisor / Same-Divisor Intersection Collapse to $\gcd(b, d)$**:
   $$\gcd\big(\gcd(Q_U, d),\, \gcd(W_U, b)\big) = \gcd\big(t_a(t_a + 1)(2 t_a + 1),\, \gcd(b, d)\big) = \gcd(b, d),$$
   $$\gcd\big(\gcd(Q_{\bar{U}}, d),\, \gcd(W_{\bar{U}}, b)\big) = \gcd\big(\bar{t}_a(\bar{t}_a + 1)(2 \bar{t}_a + 1),\, \gcd(b, d)\big) = \gcd(b, d),$$
   $$\gcd\big(\gcd(Q_W, b),\, \gcd(W_W, d)\big) = \gcd\big(u_c(u_c + 1)(2 u_c + 1),\, \gcd(b, d)\big) = \gcd(b, d),$$
   and under $1 \le k_c$:
   $$\gcd\big(\gcd(Q_{\bar{W}}, b),\, \gcd(W_{\bar{W}}, d)\big) = \gcd\big(r_c(r_c + 1)(2 r_c + 1),\, \gcd(b, d)\big) = \gcd(b, d).$$ -/
theorem three_layer_cross_divisor_and_common_divisor_resonant_window_absorption_of_lt_Q₃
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
    -- 1. Universal common-divisor gcd(b, d) divisibility and absorption
    (((Nat.gcd b d ∣ t_a ∧ Nat.gcd b d ∣ tbar_a ∧ Nat.gcd b d ∣ u_c ∧ Nat.gcd b d ∣ r_c) ∧
      ((Nat.gcd b d ∣ Q_U ∧ Nat.gcd b d ∣ S_U ∧ Nat.gcd b d ∣ Q_Ubar ∧ Nat.gcd b d ∣ S_Ubar) ∧
       (Nat.gcd b d ∣ Q_W ∧ Nat.gcd b d ∣ S_W ∧ Nat.gcd b d ∣ Q_Wbar ∧ Nat.gcd b d ∣ S_Wbar)) ∧
      ((Nat.gcd b d ∣ W_U ∧ Nat.gcd b d ∣ W_Ubar ∧ Nat.gcd b d ∣ W_W ∧ Nat.gcd b d ∣ W_Wbar ∧
        Nat.gcd b d ∣ Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) ∧
       (Nat.gcd W_U (Nat.gcd b d) = Nat.gcd b d ∧
        Nat.gcd W_Ubar (Nat.gcd b d) = Nat.gcd b d ∧
        Nat.gcd W_W (Nat.gcd b d) = Nat.gcd b d ∧
        Nat.gcd W_Wbar (Nat.gcd b d) = Nat.gcd b d ∧
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) (Nat.gcd b d) = Nat.gcd b d))) ∧
     -- 2. Cross-divisor (d on U, Ubar and b on W, Wbar) and codivisor (a, c) reductions
     ((((Nat.gcd Q_U d = Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) d ∧
         Nat.gcd Q_Ubar d = Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) d) ∧
        (Nat.gcd W_U d = Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) S_U) d ∧
         Nat.gcd W_Ubar d = Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) S_Ubar) d)) ∧
       ((Nat.gcd Q_W b = Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) b ∧
         (1 ≤ k_c → Nat.gcd Q_Wbar b = Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) b)) ∧
        (Nat.gcd W_W b = Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) S_W) b ∧
         (1 ≤ k_c → Nat.gcd W_Wbar b = Nat.gcd (Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) S_Wbar) b)))) ∧
      (((Nat.gcd S_U a = Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) a ∧
         Nat.gcd S_Ubar a = Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) a ∧
         Nat.gcd Q_W a = Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) a ∧
         (1 ≤ k_c → Nat.gcd Q_Wbar a = Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) a)) ∧
        (Nat.gcd W_U a = Nat.gcd (Nat.gcd Q_U (t_a * (t_a + 1) * (2 * t_a + 1))) a ∧
         Nat.gcd W_Ubar a = Nat.gcd (Nat.gcd Q_Ubar (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) a ∧
         Nat.gcd W_W a = Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) S_W) a ∧
         (1 ≤ k_c → Nat.gcd W_Wbar a = Nat.gcd (Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) S_Wbar) a))) ∧
       ((Nat.gcd Q_U c = Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) c ∧
         Nat.gcd Q_Ubar c = Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) c ∧
         Nat.gcd S_W c = Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) c ∧
         Nat.gcd S_Wbar c = Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) c) ∧
        (Nat.gcd W_U c = Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) S_U) c ∧
         Nat.gcd W_Ubar c = Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) S_Ubar) c ∧
         Nat.gcd W_W c = Nat.gcd (Nat.gcd Q_W (u_c * (u_c + 1) * (2 * u_c + 1))) c ∧
         Nat.gcd W_Wbar c = Nat.gcd (Nat.gcd Q_Wbar (r_c * (r_c + 1) * (2 * r_c + 1))) c))))) ∧
    -- 3. Cross-divisor / same-divisor intersection collapse to gcd(b, d)
    ((Nat.gcd (Nat.gcd Q_U d) (Nat.gcd W_U b) =
        Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (Nat.gcd b d) ∧
      Nat.gcd (Nat.gcd Q_U d) (Nat.gcd W_U b) = Nat.gcd b d) ∧
     (Nat.gcd (Nat.gcd Q_Ubar d) (Nat.gcd W_Ubar b) =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd b d) ∧
      Nat.gcd (Nat.gcd Q_Ubar d) (Nat.gcd W_Ubar b) = Nat.gcd b d) ∧
     (Nat.gcd (Nat.gcd Q_W b) (Nat.gcd W_W d) =
        Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (Nat.gcd b d) ∧
      Nat.gcd (Nat.gcd Q_W b) (Nat.gcd W_W d) = Nat.gcd b d) ∧
     (1 ≤ k_c →
      Nat.gcd (Nat.gcd Q_Wbar b) (Nat.gcd W_Wbar d) =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd b d) ∧
      Nat.gcd (Nat.gcd Q_Wbar b) (Nat.gcd W_Wbar d) = Nat.gcd b d)) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_332 := three_layer_cross_domain_complementary_orthogonality_and_divisor_gcd_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_00_bd := h_332.1.1.2.1
  clear h_332
  have h_334 := three_layer_resonant_window_divisor_reduction_and_cross_domain_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mod_abs := fun N K M hMN => (h_334.1.1 N K M hMN).1.2
  have h_334_pr := h_334.1.2.1
  have h_334_fl := h_334.1.2.2
  clear h_334
  have h_335 := three_layer_primal_floor_dual_domain_triple_reductions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_335_p := h_335.1.2.1
  have h_335_q := h_335.1.2.2
  clear h_335
  have h_337 := three_layer_full_primal_and_floor_triple_decompositions_and_window_projections_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_337_p := h_337.2.1
  have h_337_q := h_337.2.2
  clear h_337
  -- 1. Universal common-divisor gcd(b, d) divisibility and absorption
  have hbd_dvd_ta : Nat.gcd b d ∣ t_a :=
    h_00_bd ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left t_a tbar_a)
  have hbd_dvd_tbar : Nat.gcd b d ∣ tbar_a :=
    h_00_bd ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right t_a tbar_a)
  have hbd_dvd_uc : Nat.gcd b d ∣ u_c :=
    h_00_bd ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left u_c r_c)
  have hbd_dvd_rc : Nat.gcd b d ∣ r_c :=
    h_00_bd ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right u_c r_c)
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have ha_dvd_p : a ∣ p := ⟨b, hp_fac⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have hc_dvd_q : c ∣ q := ⟨d, hq_fac⟩
  have hbd_dvd_b : Nat.gcd b d ∣ b := Nat.gcd_dvd_left b d
  have hbd_dvd_d : Nat.gcd b d ∣ d := Nat.gcd_dvd_right b d
  have hbd_dvd_p : Nat.gcd b d ∣ p := dvd_trans hbd_dvd_b hb_dvd_p
  have hbd_dvd_q : Nat.gcd b d ∣ q := dvd_trans hbd_dvd_d hd_dvd_q
  have hbd_dvd_QU : Nat.gcd b d ∣ Q_U :=
    dvd_trans hbd_dvd_b (dvd_trans ⟨q_a, rfl⟩
      (dvd_trans (dvd_mul_left (b * q_a) (b * q_a - 1)) (dvd_mul_right _ (2 * b * q_a - 1))))
  have hbd_dvd_SU : Nat.gcd b d ∣ S_U :=
    dvd_trans (dvd_add hbd_dvd_p hbd_dvd_ta)
      (dvd_trans (dvd_mul_right (p + t_a) _) (dvd_mul_right _ _))
  have hbd_dvd_QUbar : Nat.gcd b d ∣ Q_Ubar :=
    dvd_trans hbd_dvd_b (dvd_trans ⟨q_a + 1, rfl⟩
      (dvd_trans (dvd_mul_right (b * (q_a + 1)) _) (dvd_mul_right _ _)))
  have hbd_dvd_SUbar : Nat.gcd b d ∣ S_Ubar := by
    have hdvd_abs : Nat.gcd b d ∣ (p - tbar_a) + (tbar_a - p) := by
      have heq : Nat.gcd ((p - tbar_a) + (tbar_a - p)) (Nat.gcd b d) = Nat.gcd b d :=
        (h_mod_abs p tbar_a (Nat.gcd b d) hbd_dvd_p).trans (Nat.gcd_eq_right hbd_dvd_tbar)
      exact heq ▸ Nat.gcd_dvd_left _ _
    exact dvd_trans hdvd_abs (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
  have hbd_dvd_QW : Nat.gcd b d ∣ Q_W :=
    dvd_trans hbd_dvd_d (dvd_trans ⟨p_c, rfl⟩
      (dvd_trans (dvd_mul_right (d * p_c) _) (dvd_mul_right _ _)))
  have hbd_dvd_SW : Nat.gcd b d ∣ S_W := by
    have hdvd_abs : Nat.gcd b d ∣ (q - u_c) + (u_c - q) := by
      have heq : Nat.gcd ((q - u_c) + (u_c - q)) (Nat.gcd b d) = Nat.gcd b d :=
        (h_mod_abs q u_c (Nat.gcd b d) hbd_dvd_q).trans (Nat.gcd_eq_right hbd_dvd_uc)
      exact heq ▸ Nat.gcd_dvd_left _ _
    exact dvd_trans hdvd_abs (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
  have hbd_dvd_QWbar : Nat.gcd b d ∣ Q_Wbar :=
    dvd_trans hbd_dvd_d (dvd_trans ⟨k_c, rfl⟩
      (dvd_trans (dvd_mul_left (d * k_c) (d * k_c - 1)) (dvd_mul_right _ (2 * d * k_c - 1))))
  have hbd_dvd_SWbar : Nat.gcd b d ∣ S_Wbar :=
    dvd_trans (dvd_add hbd_dvd_q hbd_dvd_rc)
      (dvd_trans (dvd_mul_right (q + r_c) _) (dvd_mul_right _ _))
  have hbd_dvd_WU : Nat.gcd b d ∣ W_U := Nat.dvd_gcd hbd_dvd_QU hbd_dvd_SU
  have hbd_dvd_WUbar : Nat.gcd b d ∣ W_Ubar := Nat.dvd_gcd hbd_dvd_QUbar hbd_dvd_SUbar
  have hbd_dvd_WW : Nat.gcd b d ∣ W_W := Nat.dvd_gcd hbd_dvd_QW hbd_dvd_SW
  have hbd_dvd_WWbar : Nat.gcd b d ∣ W_Wbar := Nat.dvd_gcd hbd_dvd_QWbar hbd_dvd_SWbar
  have hbd_dvd_Wall : Nat.gcd b d ∣ Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar) :=
    Nat.dvd_gcd (Nat.dvd_gcd hbd_dvd_WU hbd_dvd_WUbar) (Nat.dvd_gcd hbd_dvd_WW hbd_dvd_WWbar)
  -- 2. Cross-divisor and codivisor reductions via descent
  have h_gcd_dvd_mod : ∀ A B M D : ℕ, D ∣ M →
      Nat.gcd A M = Nat.gcd B M → Nat.gcd A D = Nat.gcd B D := by
    intro A B M D hDM hAB
    have h_assoc : ∀ X : ℕ, Nat.gcd X D = Nat.gcd (Nat.gcd X M) D := by
      intro X
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd
          (Nat.dvd_gcd (Nat.gcd_dvd_left X D) (dvd_trans (Nat.gcd_dvd_right X D) hDM))
          (Nat.gcd_dvd_right X D)
      · exact Nat.dvd_gcd
          (dvd_trans (Nat.gcd_dvd_left _ D) (Nat.gcd_dvd_left X M))
          (Nat.gcd_dvd_right _ D)
    rw [h_assoc A, hAB, ← h_assoc B]
  have h_QU_d := h_gcd_dvd_mod _ _ q d hd_dvd_q h_335_q.1.1
  have h_QUbar_d := h_gcd_dvd_mod _ _ q d hd_dvd_q h_335_q.1.2
  have h_WU_d := h_gcd_dvd_mod _ _ q d hd_dvd_q h_337_q.1.1
  have h_WUbar_d := h_gcd_dvd_mod _ _ q d hd_dvd_q h_337_q.2.1.1
  have h_QW_b := h_gcd_dvd_mod _ _ p b hb_dvd_p h_335_p.2.1
  have h_QWbar_b := fun hkc => h_gcd_dvd_mod _ _ p b hb_dvd_p (h_335_p.2.2 hkc)
  have h_WW_b := h_gcd_dvd_mod _ _ p b hb_dvd_p h_337_p.2.2.1.1
  have h_WWbar_b := fun hkc => h_gcd_dvd_mod _ _ p b hb_dvd_p (h_337_p.2.2.2 hkc).1
  have h_SU_a := h_gcd_dvd_mod _ _ p a ha_dvd_p h_335_p.1.1
  have h_SUbar_a := h_gcd_dvd_mod _ _ p a ha_dvd_p h_335_p.1.2
  have h_QW_a := h_gcd_dvd_mod _ _ p a ha_dvd_p h_335_p.2.1
  have h_QWbar_a := fun hkc => h_gcd_dvd_mod _ _ p a ha_dvd_p (h_335_p.2.2 hkc)
  have h_WU_a := h_gcd_dvd_mod _ _ p a ha_dvd_p h_337_p.1.1
  have h_WUbar_a := h_gcd_dvd_mod _ _ p a ha_dvd_p h_337_p.2.1.1
  have h_WW_a := h_gcd_dvd_mod _ _ p a ha_dvd_p h_337_p.2.2.1.1
  have h_WWbar_a := fun hkc => h_gcd_dvd_mod _ _ p a ha_dvd_p (h_337_p.2.2.2 hkc).1
  have h_QU_c := h_gcd_dvd_mod _ _ q c hc_dvd_q h_335_q.1.1
  have h_QUbar_c := h_gcd_dvd_mod _ _ q c hc_dvd_q h_335_q.1.2
  have h_SW_c := h_gcd_dvd_mod _ _ q c hc_dvd_q h_335_q.2.1
  have h_SWbar_c := h_gcd_dvd_mod _ _ q c hc_dvd_q h_335_q.2.2
  have h_WU_c := h_gcd_dvd_mod _ _ q c hc_dvd_q h_337_q.1.1
  have h_WUbar_c := h_gcd_dvd_mod _ _ q c hc_dvd_q h_337_q.2.1.1
  have h_WW_c := h_gcd_dvd_mod _ _ q c hc_dvd_q h_337_q.2.2.1.1
  have h_WWbar_c := h_gcd_dvd_mod _ _ q c hc_dvd_q h_337_q.2.2.2.1
  -- 3. Cross-divisor / same-divisor intersection collapse to gcd(b, d)
  have h_gcd_right : ∀ X B D : ℕ, Nat.gcd (Nat.gcd X D) (Nat.gcd X B) = Nat.gcd X (Nat.gcd B D) := by
    intro X B D
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left X D))
        (Nat.dvd_gcd
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right X B))
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right X D)))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left X _) (dvd_trans (Nat.gcd_dvd_right X _) (Nat.gcd_dvd_right B D)))
        (Nat.dvd_gcd (Nat.gcd_dvd_left X _) (dvd_trans (Nat.gcd_dvd_right X _) (Nat.gcd_dvd_left B D)))
  have h_T_bd : ∀ K : ℕ, Nat.gcd b d ∣ K →
      Nat.gcd (K * (K + 1) * (2 * K + 1)) (Nat.gcd b d) = Nat.gcd b d := by
    intro K hK
    exact Nat.gcd_eq_right (dvd_trans hK (dvd_trans (dvd_mul_right K _) (dvd_mul_right _ _)))
  have h_int_U1 :
      Nat.gcd (Nat.gcd Q_U d) (Nat.gcd W_U b) =
        Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (Nat.gcd b d) := by
    rw [h_QU_d, h_334_pr.1.1, h_gcd_right]
  have h_int_Ubar1 :
      Nat.gcd (Nat.gcd Q_Ubar d) (Nat.gcd W_Ubar b) =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd b d) := by
    rw [h_QUbar_d, h_334_pr.2.1, h_gcd_right]
  have h_int_W1 :
      Nat.gcd (Nat.gcd Q_W b) (Nat.gcd W_W d) =
        Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (Nat.gcd b d) := by
    rw [h_QW_b, h_334_fl.1.1, h_gcd_right, Nat.gcd_comm d b]
  have h_int_Wbar1 : 1 ≤ k_c →
      Nat.gcd (Nat.gcd Q_Wbar b) (Nat.gcd W_Wbar d) =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd b d) := by
    intro hkc
    rw [h_QWbar_b hkc, h_334_fl.2.1, h_gcd_right, Nat.gcd_comm d b]
  exact ⟨⟨⟨⟨hbd_dvd_ta, hbd_dvd_tbar, hbd_dvd_uc, hbd_dvd_rc⟩,
            ⟨⟨hbd_dvd_QU, hbd_dvd_SU, hbd_dvd_QUbar, hbd_dvd_SUbar⟩,
             ⟨hbd_dvd_QW, hbd_dvd_SW, hbd_dvd_QWbar, hbd_dvd_SWbar⟩⟩,
            ⟨⟨hbd_dvd_WU, hbd_dvd_WUbar, hbd_dvd_WW, hbd_dvd_WWbar, hbd_dvd_Wall⟩,
             ⟨Nat.gcd_eq_right hbd_dvd_WU,
              Nat.gcd_eq_right hbd_dvd_WUbar,
              Nat.gcd_eq_right hbd_dvd_WW,
              Nat.gcd_eq_right hbd_dvd_WWbar,
              Nat.gcd_eq_right hbd_dvd_Wall⟩⟩⟩,
          ⟨⟨⟨⟨h_QU_d, h_QUbar_d⟩, ⟨h_WU_d, h_WUbar_d⟩⟩,
            ⟨⟨h_QW_b, h_QWbar_b⟩, ⟨h_WW_b, h_WWbar_b⟩⟩⟩,
           ⟨⟨⟨h_SU_a, h_SUbar_a, h_QW_a, h_QWbar_a⟩,
             ⟨h_WU_a, h_WUbar_a, h_WW_a, h_WWbar_a⟩⟩,
            ⟨⟨h_QU_c, h_QUbar_c, h_SW_c, h_SWbar_c⟩,
             ⟨h_WU_c, h_WUbar_c, h_WW_c, h_WWbar_c⟩⟩⟩⟩⟩,
         ⟨⟨h_int_U1, h_int_U1.trans (h_T_bd t_a hbd_dvd_ta)⟩,
          ⟨h_int_Ubar1, h_int_Ubar1.trans (h_T_bd tbar_a hbd_dvd_tbar)⟩,
          ⟨h_int_W1, h_int_W1.trans (h_T_bd u_c hbd_dvd_uc)⟩,
          fun hkc => ⟨h_int_Wbar1 hkc, (h_int_Wbar1 hkc).trans (h_T_bd r_c hbd_dvd_rc)⟩⟩⟩

/-- **Three-Layer Complementary Resonant-Window Divisor Congruences and Fourfold Cross-Domain
Collapse Theorem (Theorem 341)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Primal Complementary Resonant-Window ($W_{\bar{U}}$) Modulo-$b$ Congruence to $q(q - 1)(2q - 1)$**:
   - $\gcd(\bar{t}_a, b) = \gcd(b, q)$, $\gcd(\bar{t}_a + 1, b) = \gcd(b, q - 1)$,
     $\gcd(2 \bar{t}_a + 1, b) = \gcd(b, 2q - 1)$,
   - $\gcd(W_{\bar{U}}, b) = \gcd(\bar{t}_a(\bar{t}_a + 1)(2 \bar{t}_a + 1), b)
     = \gcd(b, q) \cdot \gcd(b, q - 1) \cdot \gcd(b, 2q - 1) = \gcd(b, q(q - 1)(2q - 1))$,
   - $\gcd(\gcd(W_U, W_{\bar{U}}), b) = \gcd(b, q \gcd((q - 1)(2q - 1), 6))
     = \gcd(b, q) \cdot \gcd(q + 1, \gcd(6, b)) \cdot \gcd(2q + 1, \gcd(6, b))$.
2. **Floor Complementary Resonant-Window ($W_{\bar{W}}$) Modulo-$d$ Congruence to $p(p + 1)(2p + 1)$**:
   - $\gcd(r_c, d) = \gcd(p, d)$, $\gcd(r_c + 1, d) = \gcd(p + 1, d)$,
     $\gcd(2 r_c + 1, d) = \gcd(2p + 1, d)$,
   - $\gcd(W_{\bar{W}}, d) = \gcd(r_c(r_c + 1)(2 r_c + 1), d)
     = \gcd(p, d) \cdot \gcd(p + 1, d) \cdot \gcd(2p + 1, d) = \gcd(p(p + 1)(2p + 1), d)$,
   - $\gcd(\gcd(W_W, W_{\bar{W}}), d) = \gcd(p \gcd((p - 1)(2p - 1), 6), d)
     = \gcd(p, d) \cdot \gcd(p - 1, \gcd(6, d)) \cdot \gcd(2p - 1, \gcd(6, d))$.
3. **Complete Fourfold Cross-Domain Resonant-Window Divisor GCD Collapse to $\gcd(b, d)$**:
   All four cross-domain pairs $(\gcd(W_{\text{primal}}, b), \gcd(W_{\text{floor}}, d))$ for
   $W_{\text{primal}} \in \{W_U, W_{\bar{U}}\}$ and $W_{\text{floor}} \in \{W_W, W_{\bar{W}}\}$
   collapse identically to $\gcd(b, d)$. -/
theorem three_layer_complementary_window_divisor_congruences_and_fourfold_cross_domain_collapse_of_lt_Q₃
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
    -- 1. Primal complementary resonant-window (W_Ubar) mod-b congruence to q(q - 1)(2q - 1)
    (((Nat.gcd tbar_a b = Nat.gcd b q ∧
       Nat.gcd (tbar_a + 1) b = Nat.gcd b (q - 1) ∧
       Nat.gcd (2 * tbar_a + 1) b = Nat.gcd b (2 * q - 1)) ∧
      (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) b =
         Nat.gcd b q * Nat.gcd b (q - 1) * Nat.gcd b (2 * q - 1) ∧
       Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) b =
         Nat.gcd b (q * (q - 1) * (2 * q - 1)) ∧
       Nat.gcd W_Ubar b = Nat.gcd b (q * (q - 1) * (2 * q - 1))) ∧
      (Nat.gcd (Nat.gcd W_U W_Ubar) b =
         Nat.gcd b (q * Nat.gcd ((q - 1) * (2 * q - 1)) 6) ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) b =
         Nat.gcd b q * Nat.gcd (q + 1) (Nat.gcd 6 b) * Nat.gcd (2 * q + 1) (Nat.gcd 6 b))) ∧
     -- 2. Floor complementary resonant-window (W_Wbar) mod-d congruence to p(p + 1)(2p + 1)
     ((Nat.gcd r_c d = Nat.gcd p d ∧
       Nat.gcd (r_c + 1) d = Nat.gcd (p + 1) d ∧
       Nat.gcd (2 * r_c + 1) d = Nat.gcd (2 * p + 1) d) ∧
      (Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) d =
         Nat.gcd p d * Nat.gcd (p + 1) d * Nat.gcd (2 * p + 1) d ∧
       Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) d =
         Nat.gcd (p * (p + 1) * (2 * p + 1)) d ∧
       Nat.gcd W_Wbar d = Nat.gcd (p * (p + 1) * (2 * p + 1)) d) ∧
      (Nat.gcd (Nat.gcd W_W W_Wbar) d =
         Nat.gcd (p * Nat.gcd ((p - 1) * (2 * p - 1)) 6) d ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) d =
         Nat.gcd p d * Nat.gcd (p - 1) (Nat.gcd 6 d) * Nat.gcd (2 * p - 1) (Nat.gcd 6 d)))) ∧
    -- 3. Complete fourfold cross-domain resonant-window divisor GCD collapse to gcd(b, d)
    ((Nat.Coprime (Nat.gcd b (q - 1)) d ∧
      Nat.Coprime (Nat.gcd b (2 * q - 1)) d ∧
      Nat.Coprime (Nat.gcd (p + 1) d) b ∧
      Nat.Coprime (Nat.gcd (2 * p + 1) d) b) ∧
     (Nat.gcd (Nat.gcd W_U b) (Nat.gcd W_W d) = Nat.gcd b d ∧
      Nat.gcd (Nat.gcd W_Ubar b) (Nat.gcd W_Wbar d) = Nat.gcd b d ∧
      Nat.gcd (Nat.gcd W_U b) (Nat.gcd W_Wbar d) = Nat.gcd b d ∧
      Nat.gcd (Nat.gcd W_Ubar b) (Nat.gcd W_W d) = Nat.gcd b d)) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c W_U W_Ubar W_W W_Wbar hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have h_bqa_pos : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have hq_pos : 1 ≤ q := le_trans h_bqa_pos h_pr.1.1.1
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  have h_q_tbar : tbar_a + q = (q_a + 1) * b := by
    have h1 : q + tbar_a = b * (q_a + 1) := Nat.add_sub_of_le (le_of_lt h_pr.1.1.2.1)
    calc tbar_a + q = q + tbar_a := Nat.add_comm tbar_a q
      _ = b * (q_a + 1) := h1
      _ = (q_a + 1) * b := Nat.mul_comm b (q_a + 1)
  clear h_pr
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  have h_rc_dkc : r_c + k_c * d = p := by
    calc r_c + k_c * d = d * k_c + r_c := by ring
      _ = p := h_diag.1.2.2.2.2
  clear h_diag
  have hq1_id : (q - 1) + 1 = q := Nat.sub_add_cancel hq_pos
  have hq2_id : (q - 1) + 2 = q + 1 := by omega
  have h2q1_sub : 2 * (q - 1) + 1 = 2 * q - 1 := by omega
  have h2q3_sub : 2 * (q - 1) + 3 = 2 * q + 1 := by omega
  have h2q1_id : (2 * q - 1) + 1 = 2 * q := by omega
  have hp1_id : (p - 1) + 1 = p := Nat.sub_add_cancel hp_pos
  have hp2_id : (p - 1) + 2 = p + 1 := by omega
  have h2p1_sub : 2 * (p - 1) + 1 = 2 * p - 1 := by omega
  have h2p3_sub : 2 * (p - 1) + 3 = 2 * p + 1 := by omega
  have h_bqa_ta1 : b * q_a + (t_a + 1) = q + 1 := by
    calc b * q_a + (t_a + 1) = (b * q_a + t_a) + 1 := by ring
      _ = q + 1 := by rw [h_bqa_ta]
  have h_2bqa_2ta1 : 2 * (b * q_a) + (2 * t_a + 1) = 2 * q + 1 := by
    calc 2 * (b * q_a) + (2 * t_a + 1) = 2 * (b * q_a + t_a) + 1 := by ring
      _ = 2 * q + 1 := by rw [h_bqa_ta]
  have h_dkc_r1 : d * k_c + (r_c - 1) = p - 1 := by omega
  have h_2dkc_2r1 : 2 * (d * k_c) + (2 * r_c - 1) = 2 * p - 1 := by omega
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formI := h_317.1.2.1
  clear h_317
  have h_326 := three_layer_adjacent_form_one_and_complete_resonant_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_adj_formI := h_326.1.1
  clear h_326
  have h_328 := three_layer_complementary_remainder_reflection_and_middle_shift_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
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
  have h_332_cop := h_332.1.2.1
  clear h_332
  have h_334 := three_layer_resonant_window_divisor_reduction_and_cross_domain_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mod_shift := fun N K M hMN => (h_334.1.1 N K M hMN).1.1
  have h_334_pr := h_334.1.2.1
  have h_334_fl := h_334.1.2.2
  have h_cd_WU_WW := h_334.2.1
  clear h_334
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
  have h_gcd_sum_mul : ∀ u v Q M : ℕ, u + v = Q * M → Nat.gcd u M = Nat.gcd M v := by
    intro u v Q M huv
    rw [Nat.gcd_comm M v]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right u M)
      exact (Nat.dvd_add_right (Nat.gcd_dvd_left u M)).mp
        (huv.symm ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_right u M) Q)
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right v M)
      exact (Nat.dvd_add_left (Nat.gcd_dvd_left v M)).mp
        (huv.symm ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_right v M) Q)
  have h_gcd_sum_dvd : ∀ u v S M : ℕ, u + v = S → M ∣ S → Nat.gcd u M = Nat.gcd v M := by
    intro u v S M huv hMS
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right u M)
      exact (Nat.dvd_add_right (Nat.gcd_dvd_left u M)).mp
        (huv.symm ▸ dvd_trans (Nat.gcd_dvd_right u M) hMS)
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right v M)
      exact (Nat.dvd_add_left (Nat.gcd_dvd_left v M)).mp
        (huv.symm ▸ dvd_trans (Nat.gcd_dvd_right v M) hMS)
  -- 1. Primal complementary resonant-window (W_Ubar) mod-b congruence to q(q - 1)(2q - 1)
  have h_tbar_bq : Nat.gcd tbar_a b = Nat.gcd b q :=
    h_gcd_sum_mul tbar_a q (q_a + 1) b h_q_tbar
  have h_tbar1_sum : (tbar_a + 1) + (q - 1) = (q_a + 1) * b := by
    calc (tbar_a + 1) + (q - 1) = tbar_a + ((q - 1) + 1) := by ring
      _ = tbar_a + q := by rw [hq1_id]
      _ = (q_a + 1) * b := h_q_tbar
  have h_tbar1_bq1 : Nat.gcd (tbar_a + 1) b = Nat.gcd b (q - 1) :=
    h_gcd_sum_mul (tbar_a + 1) (q - 1) (q_a + 1) b h_tbar1_sum
  have h_2tbar1_sum : (2 * tbar_a + 1) + (2 * q - 1) = (2 * (q_a + 1)) * b := by
    calc (2 * tbar_a + 1) + (2 * q - 1) = 2 * tbar_a + ((2 * q - 1) + 1) := by ring
      _ = 2 * tbar_a + 2 * q := by rw [h2q1_id]
      _ = 2 * (tbar_a + q) := by ring
      _ = 2 * ((q_a + 1) * b) := by rw [h_q_tbar]
      _ = (2 * (q_a + 1)) * b := by ring
  have h_2tbar1_b2q1 : Nat.gcd (2 * tbar_a + 1) b = Nat.gcd b (2 * q - 1) :=
    h_gcd_sum_mul (2 * tbar_a + 1) (2 * q - 1) (2 * (q_a + 1)) b h_2tbar1_sum
  have h_tbar_tr1 :
      Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) b =
        Nat.gcd b q * Nat.gcd b (q - 1) * Nat.gcd b (2 * q - 1) := by
    rw [(h_formI tbar_a b).1, h_tbar_bq, h_tbar1_bq1, h_2tbar1_b2q1]
  have h_q_lower_formI :
      Nat.gcd b (q * (q - 1) * (2 * q - 1)) =
        Nat.gcd b q * Nat.gcd b (q - 1) * Nat.gcd b (2 * q - 1) := by
    have hf := (h_formI (q - 1) b).1
    rw [hq1_id, h2q1_sub, Nat.mul_comm (q - 1) q] at hf
    rw [Nat.gcd_comm b _, hf, Nat.gcd_comm (q - 1) b, Nat.gcd_comm q b, Nat.gcd_comm (2 * q - 1) b]
    ring
  have h_tbar_tr2 :
      Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) b =
        Nat.gcd b (q * (q - 1) * (2 * q - 1)) :=
    h_tbar_tr1.trans h_q_lower_formI.symm
  have h_WUbar_b_q : Nat.gcd W_Ubar b = Nat.gcd b (q * (q - 1) * (2 * q - 1)) :=
    h_334_pr.2.1.trans h_tbar_tr2
  have h_WUUbar_b_q1 :
      Nat.gcd (Nat.gcd W_U W_Ubar) b =
        Nat.gcd b (q * Nat.gcd ((q - 1) * (2 * q - 1)) 6) := by
    have hadj := (h_adj_formI (q - 1)).2.2.2
    rw [hq1_id, hq2_id, h2q1_sub, h2q3_sub, Nat.mul_comm (q - 1) q] at hadj
    rw [h_gcd_3 W_U W_Ubar b, h_334_pr.1.2.2, h_WUbar_b_q,
        Nat.gcd_comm b (q * (q + 1) * (2 * q + 1)),
        Nat.gcd_comm b (q * (q - 1) * (2 * q - 1)),
        ← h_gcd_3 _ _ b, Nat.gcd_comm (q * (q + 1) * (2 * q + 1)) _, hadj,
        Nat.gcd_comm _ b]
  have h_WUUbar_b_q2 :
      Nat.gcd (Nat.gcd W_U W_Ubar) b =
        Nat.gcd b q * Nat.gcd (q + 1) (Nat.gcd 6 b) * Nat.gcd (2 * q + 1) (Nat.gcd 6 b) := by
    have h_q1 : Nat.gcd (t_a + 1) (Nat.gcd 6 b) = Nat.gcd (q + 1) (Nat.gcd 6 b) := by
      have hdvd : Nat.gcd 6 b ∣ b * q_a :=
        dvd_trans (Nat.gcd_dvd_right 6 b) (dvd_mul_right b q_a)
      exact (h_mod_shift (b * q_a) (t_a + 1) (Nat.gcd 6 b) hdvd).symm.trans (by rw [h_bqa_ta1])
    have h_2q1 : Nat.gcd (2 * t_a + 1) (Nat.gcd 6 b) = Nat.gcd (2 * q + 1) (Nat.gcd 6 b) := by
      have hdvd : Nat.gcd 6 b ∣ 2 * (b * q_a) :=
        dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right 6 b) (dvd_mul_right b q_a)) 2
      exact (h_mod_shift (2 * (b * q_a)) (2 * t_a + 1) (Nat.gcd 6 b) hdvd).symm.trans (by rw [h_2bqa_2ta1])
    rw [h_334_pr.2.2.2, h_331_b.1.1, h_q1, h_2q1]
  -- 2. Floor complementary resonant-window (W_Wbar) mod-d congruence to p(p + 1)(2p + 1)
  have h_rc_pd : Nat.gcd r_c d = Nat.gcd p d := by
    rw [← h_328_fl.2.1.2, ← h_328_fl.2.1.1, h_331_d.1.1]
  have h_rc1_p1d : Nat.gcd (r_c + 1) d = Nat.gcd (p + 1) d := by
    have heq : d * k_c + (r_c + 1) = p + 1 := by
      calc d * k_c + (r_c + 1) = (r_c + k_c * d) + 1 := by ring
        _ = p + 1 := by rw [h_rc_dkc]
    exact (h_mod_shift (d * k_c) (r_c + 1) d ⟨k_c, rfl⟩).symm.trans (by rw [heq])
  have h_2rc1_2p1d : Nat.gcd (2 * r_c + 1) d = Nat.gcd (2 * p + 1) d := by
    have heq : 2 * (d * k_c) + (2 * r_c + 1) = 2 * p + 1 := by
      calc 2 * (d * k_c) + (2 * r_c + 1) = 2 * (r_c + k_c * d) + 1 := by ring
        _ = 2 * p + 1 := by rw [h_rc_dkc]
    exact (h_mod_shift (2 * (d * k_c)) (2 * r_c + 1) d
      (dvd_mul_of_dvd_right ⟨k_c, rfl⟩ 2)).symm.trans (by rw [heq])
  have h_rc_tr1 :
      Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) d =
        Nat.gcd p d * Nat.gcd (p + 1) d * Nat.gcd (2 * p + 1) d := by
    rw [(h_formI r_c d).1, h_rc_pd, h_rc1_p1d, h_2rc1_2p1d]
  have h_rc_tr2 :
      Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) d =
        Nat.gcd (p * (p + 1) * (2 * p + 1)) d :=
    h_rc_tr1.trans (h_formI p d).1.symm
  have h_WWbar_d_p : Nat.gcd W_Wbar d = Nat.gcd (p * (p + 1) * (2 * p + 1)) d :=
    h_334_fl.2.1.trans h_rc_tr2
  have h_WWWbar_d_p1 :
      Nat.gcd (Nat.gcd W_W W_Wbar) d =
        Nat.gcd (p * Nat.gcd ((p - 1) * (2 * p - 1)) 6) d := by
    have hadj := (h_adj_formI (p - 1)).2.2.2
    rw [hp1_id, hp2_id, h2p1_sub, h2p3_sub, Nat.mul_comm (p - 1) p] at hadj
    rw [h_gcd_3 W_W W_Wbar d, h_334_fl.1.2.2, h_WWbar_d_p, ← h_gcd_3 _ _ d, hadj]
  have h_WWWbar_d_p2 :
      Nat.gcd (Nat.gcd W_W W_Wbar) d =
        Nat.gcd p d * Nat.gcd (p - 1) (Nat.gcd 6 d) * Nat.gcd (2 * p - 1) (Nat.gcd 6 d) := by
    have h_p1 : Nat.gcd (u_c + 1) (Nat.gcd 6 d) = Nat.gcd (p - 1) (Nat.gcd 6 d) := by
      have hdvd : Nat.gcd 6 d ∣ d * k_c :=
        dvd_trans (Nat.gcd_dvd_right 6 d) (dvd_mul_right d k_c)
      have h_r1 : Nat.gcd (r_c - 1) (Nat.gcd 6 d) = Nat.gcd (p - 1) (Nat.gcd 6 d) :=
        (h_mod_shift (d * k_c) (r_c - 1) (Nat.gcd 6 d) hdvd).symm.trans (by rw [h_dkc_r1])
      have h_ur1 : Nat.gcd (u_c + 1) (Nat.gcd 6 d) = Nat.gcd (r_c - 1) (Nat.gcd 6 d) :=
        h_gcd_sum_dvd (u_c + 1) (r_c - 1) d (Nat.gcd 6 d) h_328_fl.1.1 (Nat.gcd_dvd_right 6 d)
      exact h_ur1.trans h_r1
    have h_2p1 : Nat.gcd (2 * u_c + 1) (Nat.gcd 6 d) = Nat.gcd (2 * p - 1) (Nat.gcd 6 d) := by
      have hdvd : Nat.gcd 6 d ∣ 2 * (d * k_c) :=
        dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right 6 d) (dvd_mul_right d k_c)) 2
      have h_2r1 : Nat.gcd (2 * r_c - 1) (Nat.gcd 6 d) = Nat.gcd (2 * p - 1) (Nat.gcd 6 d) :=
        (h_mod_shift (2 * (d * k_c)) (2 * r_c - 1) (Nat.gcd 6 d) hdvd).symm.trans (by rw [h_2dkc_2r1])
      have h_2ur1 : Nat.gcd (2 * u_c + 1) (Nat.gcd 6 d) = Nat.gcd (2 * r_c - 1) (Nat.gcd 6 d) :=
        h_gcd_sum_dvd (2 * u_c + 1) (2 * r_c - 1) (2 * d) (Nat.gcd 6 d) h_328_fl.1.2
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right 6 d) 2)
      exact h_2ur1.trans h_2r1
    rw [h_334_fl.2.2.2, h_331_d.1.1, h_p1, h_2p1]
  -- 3. Complete fourfold cross-domain resonant-window divisor GCD collapse to gcd(b, d)
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have hc_q_q1 : Nat.Coprime q (q - 1) := by
    have h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q - 1))
    rw [hq1_id] at h
    exact h.symm
  have hc_q_2q1 : Nat.Coprime q (2 * q - 1) := by
    refine Nat.coprime_of_dvd' (fun k hk hkq hk2q => ?_)
    have hk2 : k ∣ 2 * q := dvd_mul_of_dvd_right hkq 2
    exact (Nat.dvd_add_right hk2q).mp (h2q1_id.symm ▸ hk2)
  have hc_p_p1 : Nat.Coprime p (p + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)
  have hc_p_2p1 : Nat.Coprime p (2 * p + 1) := by
    refine Nat.coprime_of_dvd' (fun k hk hkp hk2p => ?_)
    have hk2 : k ∣ 2 * p := dvd_mul_of_dvd_right hkp 2
    exact (Nat.dvd_add_right hk2).mp hk2p
  have hc_bq1_d : Nat.Coprime (Nat.gcd b (q - 1)) d :=
    (hc_q_q1.symm.coprime_dvd_left (Nat.gcd_dvd_right b (q - 1))).coprime_dvd_right hd_dvd_q
  have hc_b2q1_d : Nat.Coprime (Nat.gcd b (2 * q - 1)) d :=
    (hc_q_2q1.symm.coprime_dvd_left (Nat.gcd_dvd_right b (2 * q - 1))).coprime_dvd_right hd_dvd_q
  have hc_p1d_b : Nat.Coprime (Nat.gcd (p + 1) d) b :=
    (hc_p_p1.symm.coprime_dvd_left (Nat.gcd_dvd_left (p + 1) d)).coprime_dvd_right hb_dvd_p
  have hc_2p1d_b : Nat.Coprime (Nat.gcd (2 * p + 1) d) b :=
    (hc_p_2p1.symm.coprime_dvd_left (Nat.gcd_dvd_left (2 * p + 1) d)).coprime_dvd_right hb_dvd_p
  have hc_bq_add1_d : Nat.Coprime (Nat.gcd b (q + 1)) d := by
    rw [← h_331_b.2.1.1]; exact h_332_cop.1.1
  have hc_b2q_add1_d : Nat.Coprime (Nat.gcd b (2 * q + 1)) d := by
    rw [← h_331_b.2.2.1]; exact h_332_cop.1.2
  have hc_p_sub1_d_b : Nat.Coprime (Nat.gcd (p - 1) d) b := by
    rw [← h_331_d.2.1.1]; exact h_332_cop.2.1
  have hc_2p_sub1_d_b : Nat.Coprime (Nat.gcd (2 * p - 1) d) b := by
    rw [← h_331_d.2.2.1]; exact h_332_cop.2.2
  have h_orth_3x3 : ∀ A₁ A₂ B₁ B₂ : ℕ,
      A₁ ∣ b → A₂ ∣ b → Nat.Coprime A₁ d → Nat.Coprime A₂ d →
      B₁ ∣ d → B₂ ∣ d → Nat.Coprime B₁ b → Nat.Coprime B₂ b →
      Nat.gcd (Nat.gcd b q * A₁ * A₂) (Nat.gcd p d * B₁ * B₂) = Nat.gcd b d := by
    intro A₁ A₂ B₁ B₂ hA₁b hA₂b hcA₁d hcA₂d hB₁d hB₂d hcB₁b hcB₂b
    have h_bq_pd : Nat.gcd (Nat.gcd b q) (Nat.gcd p d) = Nat.gcd b d := by
      rw [← h_331_b.1.1, ← h_331_d.1.1, h_00_bd]
    have hcA_d : Nat.Coprime (A₁ * A₂) d := hcA₁d.mul_left hcA₂d
    have hcB_b : Nat.Coprime (B₁ * B₂) b := hcB₁b.mul_left hcB₂b
    have hcA_B : Nat.Coprime (A₁ * A₂) (Nat.gcd p d * (B₁ * B₂)) :=
      (hcA_d.coprime_dvd_right (Nat.gcd_dvd_right p d)).mul_right
        ((hcA_d.coprime_dvd_right hB₁d).mul_right (hcA_d.coprime_dvd_right hB₂d))
    have hcAB_B : Nat.Coprime (Nat.gcd b q * (A₁ * A₂)) (B₁ * B₂) :=
      (hcB_b.symm.coprime_dvd_left (Nat.gcd_dvd_left b q)).mul_left
        ((hcB_b.symm.coprime_dvd_left hA₁b).mul_left (hcB_b.symm.coprime_dvd_left hA₂b))
    rw [mul_assoc (Nat.gcd b q), mul_assoc (Nat.gcd p d)]
    apply Nat.dvd_antisymm
    · rw [← h_bq_pd]
      have hd1 : Nat.gcd (Nat.gcd b q * (A₁ * A₂)) (Nat.gcd p d * (B₁ * B₂)) ∣
          Nat.gcd b q * (A₁ * A₂) := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (Nat.gcd b q * (A₁ * A₂)) (Nat.gcd p d * (B₁ * B₂)) ∣
          Nat.gcd p d * (B₁ * B₂) := Nat.gcd_dvd_right _ _
      have hc1 := hcA_B.symm.coprime_dvd_left hd2
      have hc2 := hcAB_B.coprime_dvd_left hd1
      exact Nat.dvd_gcd (hc1.dvd_of_dvd_mul_right hd1) (hc2.dvd_of_dvd_mul_right hd2)
    · rw [← h_bq_pd]
      exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_right (Nat.gcd b q) (A₁ * A₂)))
        (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_right (Nat.gcd p d) (B₁ * B₂)))
  have h_cd_Ubar_Wbar : Nat.gcd (Nat.gcd W_Ubar b) (Nat.gcd W_Wbar d) = Nat.gcd b d := by
    rw [h_334_pr.2.1, h_tbar_tr1, h_334_fl.2.1, h_rc_tr1]
    exact h_orth_3x3 _ _ _ _
      (Nat.gcd_dvd_left b (q - 1)) (Nat.gcd_dvd_left b (2 * q - 1)) hc_bq1_d hc_b2q1_d
      (Nat.gcd_dvd_right (p + 1) d) (Nat.gcd_dvd_right (2 * p + 1) d) hc_p1d_b hc_2p1d_b
  have h_cd_U_Wbar : Nat.gcd (Nat.gcd W_U b) (Nat.gcd W_Wbar d) = Nat.gcd b d := by
    rw [h_334_pr.1.2.2, Nat.gcd_comm b _, (h_formI q b).1,
        Nat.gcd_comm q b, Nat.gcd_comm (q + 1) b, Nat.gcd_comm (2 * q + 1) b,
        h_334_fl.2.1, h_rc_tr1]
    exact h_orth_3x3 _ _ _ _
      (Nat.gcd_dvd_left b (q + 1)) (Nat.gcd_dvd_left b (2 * q + 1)) hc_bq_add1_d hc_b2q_add1_d
      (Nat.gcd_dvd_right (p + 1) d) (Nat.gcd_dvd_right (2 * p + 1) d) hc_p1d_b hc_2p1d_b
  have h_cd_Ubar_W : Nat.gcd (Nat.gcd W_Ubar b) (Nat.gcd W_W d) = Nat.gcd b d := by
    rw [h_334_pr.2.1, h_tbar_tr1, h_334_fl.1.1, h_328_fl.2.2.2.2.1,
        h_331_d.1.1, h_331_d.2.1.1, h_331_d.2.2.1]
    exact h_orth_3x3 _ _ _ _
      (Nat.gcd_dvd_left b (q - 1)) (Nat.gcd_dvd_left b (2 * q - 1)) hc_bq1_d hc_b2q1_d
      (Nat.gcd_dvd_right (p - 1) d) (Nat.gcd_dvd_right (2 * p - 1) d) hc_p_sub1_d_b hc_2p_sub1_d_b
  exact ⟨⟨⟨⟨h_tbar_bq, h_tbar1_bq1, h_2tbar1_b2q1⟩,
            ⟨h_tbar_tr1, h_tbar_tr2, h_WUbar_b_q⟩,
            ⟨h_WUUbar_b_q1, h_WUUbar_b_q2⟩⟩,
          ⟨⟨h_rc_pd, h_rc1_p1d, h_2rc1_2p1d⟩,
           ⟨h_rc_tr1, h_rc_tr2, h_WWbar_d_p⟩,
           ⟨h_WWWbar_d_p1, h_WWWbar_d_p2⟩⟩⟩,
         ⟨⟨hc_bq1_d, hc_b2q1_d, hc_p1d_b, hc_2p1d_b⟩,
          ⟨h_cd_WU_WW, h_cd_Ubar_Wbar, h_cd_U_Wbar, h_cd_Ubar_W⟩⟩⟩

/-- **Three-Layer Complementary $(q - 1, 2q - 1, p + 1, 2p + 1)$ Triple Reductions and
Resonant-Window Projections Theorem (Theorem 342)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Multiplicative GCD Decompositions against $q(q - 1)(2q - 1)$ and $p(p + 1)(2p + 1)$**:
   For every $M \in \mathbb{N}$:
   - $\gcd(M, q(q - 1)(2q - 1)) = \gcd(M, q) \cdot \gcd(M, q - 1) \cdot \gcd(M, 2q - 1)$,
   - $\gcd(M, p(p + 1)(2p + 1)) = \gcd(M, p) \cdot \gcd(M, p + 1) \cdot \gcd(M, 2p + 1)$.
2. **All 8 Component Triple Reductions Modulo $(q - 1, 2q - 1)$ and Modulo $(p + 1, 2p + 1)$**:
   - Modulo $q - 1$ and $2q - 1$: $Q_{\bar{U}}, S_{\bar{W}}$ shift up to $\bar{t}_a + 1, r_c + 1$,
     while $S_W$ and (under $1 \le t_a$) $Q_U$ shift down to $u_c - 1, t_a - 1$ (Form I mod $q - 1$)
     and $u_c, t_a$ (Form II mod $2q - 1$).
   - Modulo $p + 1$ and $2p + 1$: $S_{\bar{U}}$ and (under $1 \le k_c$) $Q_{\bar{W}}$ shift up to
     $\bar{t}_a + 1, r_c + 1$, while $Q_W$ and (under $1 \le t_a$) $S_U$ shift down to
     $u_c - 1, t_a - 1$ (Form I mod $p + 1$) and $u_c, t_a$ (Form II mod $2p + 1$).
3. **Three-Factor Pure-Remainder Decompositions Modulo $q(q - 1)(2q - 1)$ and $p(p + 1)(2p + 1)$**:
   The component triples $Q_{\bar{U}}, S_{\bar{W}}, S_W$ decompose into 3 pure-remainder GCD factors
   modulo $q(q - 1)(2q - 1)$, and $S_{\bar{U}}, Q_W, Q_{\bar{W}}$ decompose into 3 pure-remainder
   GCD factors modulo $p(p + 1)(2p + 1)$. -/
theorem three_layer_complementary_triple_reductions_and_window_projections_of_lt_Q₃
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
    q = c * d →
    -- 1. Universal multiplicative GCD decompositions against q(q - 1)(2q - 1) and p(p + 1)(2p + 1)
    (((∀ M : ℕ,
         Nat.gcd M (q * (q - 1) * (2 * q - 1)) =
           Nat.gcd M q * Nat.gcd M (q - 1) * Nat.gcd M (2 * q - 1)) ∧
      (∀ M : ℕ,
         Nat.gcd M (p * (p + 1) * (2 * p + 1)) =
           Nat.gcd M p * Nat.gcd M (p + 1) * Nat.gcd M (2 * p + 1))) ∧
     -- 2. All 8 component triple reductions modulo (q - 1, 2q - 1) and modulo (p + 1, 2p + 1)
     (((Nat.gcd Q_Ubar (q - 1) =
          Nat.gcd ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3)) (q - 1) ∧
        Nat.gcd S_Wbar (q - 1) =
          Nat.gcd ((r_c + 1) * (r_c + 2) * (2 * r_c + 3)) (q - 1) ∧
        (1 ≤ u_c →
          Nat.gcd S_W (q - 1) =
            Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) (q - 1)) ∧
        (1 ≤ t_a →
          Nat.gcd Q_U (q - 1) =
            Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) (q - 1))) ∧
       (Nat.gcd Q_Ubar (2 * q - 1) =
          Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) (2 * q - 1) ∧
        Nat.gcd S_Wbar (2 * q - 1) =
          Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) (2 * q - 1) ∧
        (1 ≤ u_c →
          Nat.gcd S_W (2 * q - 1) =
            Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (2 * q - 1)) ∧
        (1 ≤ t_a →
          Nat.gcd Q_U (2 * q - 1) =
            Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (2 * q - 1)))) ∧
      ((Nat.gcd S_Ubar (p + 1) =
          Nat.gcd ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3)) (p + 1) ∧
        (1 ≤ u_c →
          Nat.gcd Q_W (p + 1) =
            Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) (p + 1)) ∧
        (1 ≤ k_c →
          Nat.gcd Q_Wbar (p + 1) =
            Nat.gcd ((r_c + 1) * (r_c + 2) * (2 * r_c + 3)) (p + 1)) ∧
        (1 ≤ t_a →
          Nat.gcd S_U (p + 1) =
            Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) (p + 1))) ∧
       (Nat.gcd S_Ubar (2 * p + 1) =
          Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) (2 * p + 1) ∧
        (1 ≤ u_c →
          Nat.gcd Q_W (2 * p + 1) =
            Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (2 * p + 1)) ∧
        (1 ≤ k_c →
          Nat.gcd Q_Wbar (2 * p + 1) =
            Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) (2 * p + 1)) ∧
        (1 ≤ t_a →
          Nat.gcd S_U (2 * p + 1) =
            Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (2 * p + 1)))))) ∧
    -- 3. Three-factor pure-remainder decompositions modulo q(q - 1)(2q - 1) and p(p + 1)(2p + 1)
    ((Nat.gcd Q_Ubar (q * (q - 1) * (2 * q - 1)) =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) q *
          Nat.gcd ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3)) (q - 1) *
          Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) (2 * q - 1) ∧
      Nat.gcd S_Wbar (q * (q - 1) * (2 * q - 1)) =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) q *
          Nat.gcd ((r_c + 1) * (r_c + 2) * (2 * r_c + 3)) (q - 1) *
          Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) (2 * q - 1) ∧
      (1 ≤ u_c →
        Nat.gcd S_W (q * (q - 1) * (2 * q - 1)) =
          Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) q *
            Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) (q - 1) *
            Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (2 * q - 1)) ∧
      (1 ≤ t_a →
        Nat.gcd Q_U (q * (q - 1) * (2 * q - 1)) =
          Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) q *
            Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) (q - 1) *
            Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (2 * q - 1))) ∧
     (Nat.gcd S_Ubar (p * (p + 1) * (2 * p + 1)) =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) p *
          Nat.gcd ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3)) (p + 1) *
          Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) (2 * p + 1) ∧
      (1 ≤ u_c →
        Nat.gcd Q_W (p * (p + 1) * (2 * p + 1)) =
          Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) p *
            Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) (p + 1) *
            Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (2 * p + 1)) ∧
      (1 ≤ k_c →
        Nat.gcd Q_Wbar (p * (p + 1) * (2 * p + 1)) =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) p *
            Nat.gcd ((r_c + 1) * (r_c + 2) * (2 * r_c + 3)) (p + 1) *
            Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) (2 * p + 1)) ∧
      (1 ≤ t_a →
        Nat.gcd S_U (p * (p + 1) * (2 * p + 1)) =
          Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) p *
            Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) (p + 1) *
            Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (2 * p + 1)))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have h_bqa_pos : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have hq_pos : 1 ≤ q := le_trans h_bqa_pos h_pr.1.1.1
  have h_ta_bqa : t_a + b * q_a = q :=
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
  have hq1_id : (q - 1) + 1 = q := Nat.sub_add_cancel hq_pos
  have h2q1_sub : 2 * (q - 1) + 1 = 2 * q - 1 := by omega
  have hu1_id : 1 ≤ u_c → (u_c - 1) + 1 = u_c := Nat.sub_add_cancel
  have h2u1_sub : 1 ≤ u_c → 2 * (u_c - 1) + 1 = 2 * u_c - 1 := by intro _; omega
  have h_bqa_q1_tbar1 : b * (q_a + 1) = (q - 1) + (tbar_a + 1) := by omega
  have h_q_rc_q1 : q + r_c = (q - 1) + (r_c + 1) := by omega
  have h_dpc_p1_u1 : 1 ≤ u_c → d * p_c = (p + 1) + (u_c - 1) := by intro _; omega
  have h_rc1_dkc : (r_c + 1) + d * k_c = p + 1 := by omega
  have h_ta1_bqa : 1 ≤ t_a → (t_a - 1) + b * q_a = q - 1 := by intro _; omega
  have h_p_ta_p1 : 1 ≤ t_a → p + t_a = (p + 1) + (t_a - 1) := by intro _; omega
  have h_ta1_id : 1 ≤ t_a → (t_a - 1) + 1 = t_a := Nat.sub_add_cancel
  have h_2ta1_sub : 1 ≤ t_a → 2 * (t_a - 1) + 1 = 2 * t_a - 1 := by intro _; omega
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formI := h_317.1.2.1
  clear h_317
  have h_328 := three_layer_complementary_remainder_reflection_and_middle_shift_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_refl := h_328.1.1
  clear h_328
  have h_334 := three_layer_resonant_window_divisor_reduction_and_cross_domain_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formI_shift := fun N K M hMN => (h_334.1.1 N K M hMN).2.1
  clear h_334
  have h_335 := three_layer_primal_floor_dual_domain_triple_reductions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_abs_add1 := fun N K M hMN => (h_335.1.1.1 N K M hMN).2
  have h_abs_sub1 := h_335.1.1.2
  have h_335_p := h_335.1.2.1
  have h_335_q := h_335.1.2.2
  clear h_335
  have h_336 := three_layer_doubled_diagonal_form_two_triple_reductions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_336_1 := h_336.1.1
  clear h_336
  -- 1. Universal multiplicative GCD decompositions against q(q - 1)(2q - 1) and p(p + 1)(2p + 1)
  have h_mul_q_lower : ∀ M : ℕ,
      Nat.gcd M (q * (q - 1) * (2 * q - 1)) =
        Nat.gcd M q * Nat.gcd M (q - 1) * Nat.gcd M (2 * q - 1) := by
    intro M
    have hf := (h_formI (q - 1) M).1
    rw [hq1_id, h2q1_sub, Nat.mul_comm (q - 1) q] at hf
    rw [Nat.gcd_comm M _, hf, Nat.gcd_comm (q - 1) M, Nat.gcd_comm q M, Nat.gcd_comm (2 * q - 1) M]
    ring
  have h_mul_p_upper : ∀ M : ℕ,
      Nat.gcd M (p * (p + 1) * (2 * p + 1)) =
        Nat.gcd M p * Nat.gcd M (p + 1) * Nat.gcd M (2 * p + 1) := by
    intro M
    rw [Nat.gcd_comm M _, (h_formI p M).1,
        Nat.gcd_comm p M, Nat.gcd_comm (p + 1) M, Nat.gcd_comm (2 * p + 1) M]
  -- 2.1. Component triple reductions modulo q - 1
  have h_q1_QUbar :
      Nat.gcd Q_Ubar (q - 1) =
        Nat.gcd ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3)) (q - 1) := by
    dsimp only [Q_Ubar]
    rw [show 2 * b * (q_a + 1) + 1 = 2 * (b * (q_a + 1)) + 1 by ring,
        h_bqa_q1_tbar1,
        show ((q - 1) + (tbar_a + 1)) + 1 = (q - 1) + (tbar_a + 1 + 1) by ring]
    have h := h_formI_shift (q - 1) (tbar_a + 1) (q - 1) (dvd_refl (q - 1))
    rwa [show tbar_a + 1 + 1 = tbar_a + 2 by ring,
         show 2 * (tbar_a + 1) + 1 = 2 * tbar_a + 3 by ring] at h
  have h_q1_SWbar :
      Nat.gcd S_Wbar (q - 1) =
        Nat.gcd ((r_c + 1) * (r_c + 2) * (2 * r_c + 3)) (q - 1) := by
    dsimp only [S_Wbar]
    rw [show q + (r_c + 1) = (q + r_c) + 1 by ring,
        h_q_rc_q1,
        show ((q - 1) + (r_c + 1)) + 1 = (q - 1) + (r_c + 1 + 1) by ring]
    have h := h_formI_shift (q - 1) (r_c + 1) (q - 1) (dvd_refl (q - 1))
    rwa [show r_c + 1 + 1 = r_c + 2 by ring,
         show 2 * (r_c + 1) + 1 = 2 * r_c + 3 by ring] at h
  have h_q1_SW : 1 ≤ u_c →
      Nat.gcd S_W (q - 1) =
        Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) (q - 1) :=
    fun hu => h_abs_sub1 q u_c (q - 1) hq_pos hu (dvd_refl (q - 1))
  have h_q1_QU : 1 ≤ t_a →
      Nat.gcd Q_U (q - 1) =
        Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) (q - 1) := by
    intro hta
    have hr := h_refl (t_a - 1) (b * q_a) (q - 1) h_bqa_pos (h_ta1_bqa hta)
    rw [← mul_assoc 2 b q_a] at hr
    rw [hr.2.2.2.2.2, ← hr.2.2.2.2.1, h_ta1_id hta, h_2ta1_sub hta]
  -- 2.2. Component triple reductions modulo 2q - 1
  have h_2q1_QUbar :
      Nat.gcd Q_Ubar (2 * q - 1) =
        Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) (2 * q - 1) := by
    dsimp only [Q_Ubar]
    rw [show 2 * b * (q_a + 1) + 1 = 2 * (b * (q_a + 1)) + 1 by ring,
        h_q_tbar,
        show (q + tbar_a) + 1 = q + (tbar_a + 1) by ring]
    exact h_336_1.1.1 q tbar_a hq_pos
  have h_2q1_SWbar :
      Nat.gcd S_Wbar (2 * q - 1) =
        Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) (2 * q - 1) :=
    h_336_1.1.1 q r_c hq_pos
  have h_2q1_SW : 1 ≤ u_c →
      Nat.gcd S_W (2 * q - 1) =
        Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (2 * q - 1) :=
    fun hu => h_336_1.2.1.1 q u_c hq_pos hu
  have h_2q1_QU : 1 ≤ t_a →
      Nat.gcd Q_U (2 * q - 1) =
        Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (2 * q - 1) := by
    intro hta
    have h := h_336_1.2.2.1 q t_a (b * q_a) hta h_bqa_pos h_ta_bqa
    rwa [← mul_assoc 2 b q_a] at h
  -- 2.3. Component triple reductions modulo p + 1
  have h_p1_SUbar :
      Nat.gcd S_Ubar (p + 1) =
        Nat.gcd ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3)) (p + 1) :=
    h_abs_add1 p tbar_a (p + 1) (dvd_refl (p + 1))
  have h_p1_QW : 1 ≤ u_c →
      Nat.gcd Q_W (p + 1) =
        Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) (p + 1) := by
    intro hu
    dsimp only [Q_W]
    rw [show 2 * d * p_c + 1 = 2 * (d * p_c) + 1 by ring,
        h_dpc_p1_u1 hu,
        show ((p + 1) + (u_c - 1)) + 1 = (p + 1) + (u_c - 1 + 1) by ring,
        hu1_id hu]
    have h := h_formI_shift (p + 1) (u_c - 1) (p + 1) (dvd_refl (p + 1))
    rwa [hu1_id hu, h2u1_sub hu] at h
  have h_p1_QWbar : 1 ≤ k_c →
      Nat.gcd Q_Wbar (p + 1) =
        Nat.gcd ((r_c + 1) * (r_c + 2) * (2 * r_c + 3)) (p + 1) := by
    intro hkc
    have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc
    have hr := h_refl (r_c + 1) (d * k_c) (p + 1) h_dkc_pos h_rc1_dkc
    rw [← mul_assoc 2 d k_c] at hr
    rw [hr.2.2.2.2.2, ← hr.2.2.2.2.1,
        show r_c + 1 + 1 = r_c + 2 by ring,
        show 2 * (r_c + 1) + 1 = 2 * r_c + 3 by ring]
  have h_p1_SU : 1 ≤ t_a →
      Nat.gcd S_U (p + 1) =
        Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) (p + 1) := by
    intro hta
    dsimp only [S_U]
    rw [show p + (t_a + 1) = (p + t_a) + 1 by ring,
        h_p_ta_p1 hta,
        show ((p + 1) + (t_a - 1)) + 1 = (p + 1) + (t_a - 1 + 1) by ring,
        h_ta1_id hta]
    have h := h_formI_shift (p + 1) (t_a - 1) (p + 1) (dvd_refl (p + 1))
    rwa [h_ta1_id hta, h_2ta1_sub hta] at h
  -- 2.4. Component triple reductions modulo 2p + 1
  have h_2p1_SUbar :
      Nat.gcd S_Ubar (2 * p + 1) =
        Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) (2 * p + 1) :=
    h_336_1.2.1.2 p tbar_a
  have h_2p1_QW : 1 ≤ u_c →
      Nat.gcd Q_W (2 * p + 1) =
        Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (2 * p + 1) := by
    intro hu
    dsimp only [Q_W]
    rw [show 2 * d * p_c + 1 = 2 * (d * p_c) + 1 by ring,
        h_dpc_eq,
        show (p + u_c) + 1 = p + (u_c + 1) by ring]
    exact h_336_1.1.2 p u_c hu
  have h_2p1_QWbar : 1 ≤ k_c →
      Nat.gcd Q_Wbar (2 * p + 1) =
        Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) (2 * p + 1) := by
    intro hkc
    have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc
    have h := h_336_1.2.2.2 p r_c (d * k_c) h_dkc_pos h_rc_dkc
    rwa [← mul_assoc 2 d k_c] at h
  have h_2p1_SU : 1 ≤ t_a →
      Nat.gcd S_U (2 * p + 1) =
        Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (2 * p + 1) :=
    fun hta => h_336_1.1.2 p t_a hta
  -- 3. Three-factor pure-remainder decompositions modulo q(q - 1)(2q - 1) and p(p + 1)(2p + 1)
  have h_full_QUbar :
      Nat.gcd Q_Ubar (q * (q - 1) * (2 * q - 1)) =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) q *
          Nat.gcd ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3)) (q - 1) *
          Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) (2 * q - 1) := by
    rw [h_mul_q_lower Q_Ubar, h_335_q.1.2, h_q1_QUbar, h_2q1_QUbar]
  have h_full_SWbar :
      Nat.gcd S_Wbar (q * (q - 1) * (2 * q - 1)) =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) q *
          Nat.gcd ((r_c + 1) * (r_c + 2) * (2 * r_c + 3)) (q - 1) *
          Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) (2 * q - 1) := by
    rw [h_mul_q_lower S_Wbar, h_335_q.2.2, h_q1_SWbar, h_2q1_SWbar]
  have h_full_SW : 1 ≤ u_c →
      Nat.gcd S_W (q * (q - 1) * (2 * q - 1)) =
        Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) q *
          Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) (q - 1) *
          Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (2 * q - 1) := by
    intro hu
    rw [h_mul_q_lower S_W, h_335_q.2.1, h_q1_SW hu, h_2q1_SW hu]
  have h_full_QU : 1 ≤ t_a →
      Nat.gcd Q_U (q * (q - 1) * (2 * q - 1)) =
        Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) q *
          Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) (q - 1) *
          Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (2 * q - 1) := by
    intro hta
    rw [h_mul_q_lower Q_U, h_335_q.1.1, h_q1_QU hta, h_2q1_QU hta]
  have h_full_SUbar :
      Nat.gcd S_Ubar (p * (p + 1) * (2 * p + 1)) =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) p *
          Nat.gcd ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3)) (p + 1) *
          Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) (2 * p + 1) := by
    rw [h_mul_p_upper S_Ubar, h_335_p.1.2, h_p1_SUbar, h_2p1_SUbar]
  have h_full_QW : 1 ≤ u_c →
      Nat.gcd Q_W (p * (p + 1) * (2 * p + 1)) =
        Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) p *
          Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) (p + 1) *
          Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (2 * p + 1) := by
    intro hu
    rw [h_mul_p_upper Q_W, h_335_p.2.1, h_p1_QW hu, h_2p1_QW hu]
  have h_full_QWbar : 1 ≤ k_c →
      Nat.gcd Q_Wbar (p * (p + 1) * (2 * p + 1)) =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) p *
          Nat.gcd ((r_c + 1) * (r_c + 2) * (2 * r_c + 3)) (p + 1) *
          Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) (2 * p + 1) := by
    intro hkc
    rw [h_mul_p_upper Q_Wbar, h_335_p.2.2 hkc, h_p1_QWbar hkc, h_2p1_QWbar hkc]
  have h_full_SU : 1 ≤ t_a →
      Nat.gcd S_U (p * (p + 1) * (2 * p + 1)) =
        Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) p *
          Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) (p + 1) *
          Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (2 * p + 1) := by
    intro hta
    rw [h_mul_p_upper S_U, h_335_p.1.1, h_p1_SU hta, h_2p1_SU hta]
  exact ⟨⟨⟨h_mul_q_lower, h_mul_p_upper⟩,
          ⟨⟨⟨h_q1_QUbar, h_q1_SWbar, h_q1_SW, h_q1_QU⟩,
            ⟨h_2q1_QUbar, h_2q1_SWbar, h_2q1_SW, h_2q1_QU⟩⟩,
           ⟨⟨h_p1_SUbar, h_p1_QW, h_p1_QWbar, h_p1_SU⟩,
            ⟨h_2p1_SUbar, h_2p1_QW, h_2p1_QWbar, h_2p1_SU⟩⟩⟩⟩,
         ⟨⟨h_full_QUbar, h_full_SWbar, h_full_SW, h_full_QU⟩,
          ⟨h_full_SUbar, h_full_QW, h_full_QWbar, h_full_SU⟩⟩⟩

/-- **Three-Layer Complementary Resonant-Window Coordinate Projections and Joint Decompositions
Theorem (Theorem 343)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Coordinate Projections of $W_{\bar{U}}$ and $W_{\bar{W}}$ across $(p, p - 1, 2p - 1)$ and $(q, q + 1, 2q + 1)$**:
   - $\gcd(W_{\bar{U}}, p(p - 1)(2p - 1))$ and $\gcd(W_{\bar{U}}, q(q + 1)(2q + 1))$ split into 3 coordinate
     projections across $(p, p - 1, 2p - 1)$ and $(q, q + 1, 2q + 1)$ with pure $\bar{t}_a$-remainder triples.
   - $\gcd(W_{\bar{W}}, p(p - 1)(2p - 1))$ and $\gcd(W_{\bar{W}}, q(q + 1)(2q + 1))$ split into 3 coordinate
     projections across $(p, p - 1, 2p - 1)$ (under $1 \le k_c$) and $(q, q + 1, 2q + 1)$ with pure
     $r_c$-remainder triples.
2. **Coordinate Projections of $W_{\bar{U}}$ and $W_{\bar{W}}$ across $(q, q - 1, 2q - 1)$ and $(p, p + 1, 2p + 1)$**:
   - $\gcd(W_{\bar{U}}, q(q - 1)(2q - 1))$ and $\gcd(W_{\bar{U}}, p(p + 1)(2p + 1))$ split into 3 coordinate
     projections across $(q, q - 1, 2q - 1)$ and $(p, p + 1, 2p + 1)$ with pure $(\bar{t}_a, \bar{t}_a + 1)$
     remainder triples.
   - $\gcd(W_{\bar{W}}, q(q - 1)(2q - 1))$ and $\gcd(W_{\bar{W}}, p(p + 1)(2p + 1))$ split into 3 coordinate
     projections across $(q, q - 1, 2q - 1)$ and $(p, p + 1, 2p + 1)$ (under $1 \le k_c$) with pure
     $(r_c, r_c + 1)$ remainder triples.
3. **Joint Complementary Component-Triple Decompositions Modulo $q(q - 1)(2q - 1)$ and $p(p + 1)(2p + 1)$**:
   The joint GCDs $\gcd(Q_U, Q_{\bar{U}}), \gcd(S_W, S_{\bar{W}})$ modulo $q(q - 1)(2q - 1)$ and
   $\gcd(S_U, S_{\bar{U}}), \gcd(Q_W, Q_{\bar{W}})$ modulo $p(p + 1)(2p + 1)$ decompose into products
   of three pure-remainder coordinate GCDs. -/
theorem three_layer_complementary_window_coordinate_projections_and_joint_decompositions_of_lt_Q₃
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
    let W_Ubar := Nat.gcd Q_Ubar S_Ubar
    let W_Wbar := Nat.gcd Q_Wbar S_Wbar
    q = c * d →
    -- 1. Coordinate projections of W_Ubar and W_Wbar across (p, p - 1, 2p - 1) and (q, q + 1, 2q + 1)
    ((((Nat.gcd W_Ubar (p * (p - 1) * (2 * p - 1)) =
          Nat.gcd W_Ubar p * Nat.gcd W_Ubar (p - 1) * Nat.gcd W_Ubar (2 * p - 1) ∧
        Nat.gcd W_Ubar (q * (q + 1) * (2 * q + 1)) =
          Nat.gcd W_Ubar q * Nat.gcd W_Ubar (q + 1) * Nat.gcd W_Ubar (2 * q + 1)) ∧
       ((Nat.gcd W_Ubar p =
           Nat.gcd (Nat.gcd Q_Ubar p) (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) p) ∧
         Nat.gcd W_Ubar (p - 1) =
           Nat.gcd (Nat.gcd Q_Ubar (p - 1)) (Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (p - 1)) ∧
         Nat.gcd W_Ubar (2 * p - 1) =
           Nat.gcd (Nat.gcd Q_Ubar (2 * p - 1)) (Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (2 * p - 1))) ∧
        (Nat.gcd W_Ubar q =
           Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) q) (Nat.gcd S_Ubar q) ∧
         Nat.gcd W_Ubar (q + 1) =
           Nat.gcd (Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (q + 1)) (Nat.gcd S_Ubar (q + 1)) ∧
         Nat.gcd W_Ubar (2 * q + 1) =
           Nat.gcd (Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (2 * q + 1)) (Nat.gcd S_Ubar (2 * q + 1))))) ∧
      ((Nat.gcd W_Wbar (p * (p - 1) * (2 * p - 1)) =
          Nat.gcd W_Wbar p * Nat.gcd W_Wbar (p - 1) * Nat.gcd W_Wbar (2 * p - 1) ∧
        Nat.gcd W_Wbar (q * (q + 1) * (2 * q + 1)) =
          Nat.gcd W_Wbar q * Nat.gcd W_Wbar (q + 1) * Nat.gcd W_Wbar (2 * q + 1)) ∧
       ((1 ≤ k_c →
           Nat.gcd W_Wbar p =
             Nat.gcd (Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) p) (Nat.gcd S_Wbar p) ∧
           Nat.gcd W_Wbar (p - 1) =
             Nat.gcd (Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (p - 1)) (Nat.gcd S_Wbar (p - 1)) ∧
           Nat.gcd W_Wbar (2 * p - 1) =
             Nat.gcd (Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (2 * p - 1)) (Nat.gcd S_Wbar (2 * p - 1))) ∧
        (Nat.gcd W_Wbar q =
           Nat.gcd (Nat.gcd Q_Wbar q) (Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) q) ∧
         Nat.gcd W_Wbar (q + 1) =
           Nat.gcd (Nat.gcd Q_Wbar (q + 1)) (Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (q + 1)) ∧
         Nat.gcd W_Wbar (2 * q + 1) =
           Nat.gcd (Nat.gcd Q_Wbar (2 * q + 1)) (Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (2 * q + 1)))))) ∧
     -- 2. Coordinate projections of W_Ubar and W_Wbar across (q, q - 1, 2q - 1) and (p, p + 1, 2p + 1)
     (((Nat.gcd W_Ubar (q * (q - 1) * (2 * q - 1)) =
          Nat.gcd W_Ubar q * Nat.gcd W_Ubar (q - 1) * Nat.gcd W_Ubar (2 * q - 1) ∧
        Nat.gcd W_Ubar (p * (p + 1) * (2 * p + 1)) =
          Nat.gcd W_Ubar p * Nat.gcd W_Ubar (p + 1) * Nat.gcd W_Ubar (2 * p + 1)) ∧
       ((Nat.gcd W_Ubar (q - 1) =
           Nat.gcd (Nat.gcd ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3)) (q - 1)) (Nat.gcd S_Ubar (q - 1)) ∧
         Nat.gcd W_Ubar (2 * q - 1) =
           Nat.gcd (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) (2 * q - 1)) (Nat.gcd S_Ubar (2 * q - 1))) ∧
        (Nat.gcd W_Ubar (p + 1) =
           Nat.gcd (Nat.gcd Q_Ubar (p + 1)) (Nat.gcd ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3)) (p + 1)) ∧
         Nat.gcd W_Ubar (2 * p + 1) =
           Nat.gcd (Nat.gcd Q_Ubar (2 * p + 1)) (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) (2 * p + 1))))) ∧
      ((Nat.gcd W_Wbar (q * (q - 1) * (2 * q - 1)) =
          Nat.gcd W_Wbar q * Nat.gcd W_Wbar (q - 1) * Nat.gcd W_Wbar (2 * q - 1) ∧
        Nat.gcd W_Wbar (p * (p + 1) * (2 * p + 1)) =
          Nat.gcd W_Wbar p * Nat.gcd W_Wbar (p + 1) * Nat.gcd W_Wbar (2 * p + 1)) ∧
       ((Nat.gcd W_Wbar (q - 1) =
           Nat.gcd (Nat.gcd Q_Wbar (q - 1)) (Nat.gcd ((r_c + 1) * (r_c + 2) * (2 * r_c + 3)) (q - 1)) ∧
         Nat.gcd W_Wbar (2 * q - 1) =
           Nat.gcd (Nat.gcd Q_Wbar (2 * q - 1)) (Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) (2 * q - 1))) ∧
        (1 ≤ k_c →
           Nat.gcd W_Wbar (p + 1) =
             Nat.gcd (Nat.gcd ((r_c + 1) * (r_c + 2) * (2 * r_c + 3)) (p + 1)) (Nat.gcd S_Wbar (p + 1)) ∧
           Nat.gcd W_Wbar (2 * p + 1) =
             Nat.gcd (Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) (2 * p + 1)) (Nat.gcd S_Wbar (2 * p + 1))))))) ∧
    -- 3. Joint complementary component-triple decompositions modulo q(q - 1)(2q - 1) and p(p + 1)(2p + 1)
    ((1 ≤ t_a →
        Nat.gcd (Nat.gcd Q_U Q_Ubar) (q * (q - 1) * (2 * q - 1)) =
          Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) q *
            Nat.gcd (Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3))) (q - 1) *
            Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))) (2 * q - 1)) ∧
     (1 ≤ u_c →
        Nat.gcd (Nat.gcd S_W S_Wbar) (q * (q - 1) * (2 * q - 1)) =
          Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) q *
            Nat.gcd (Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) ((r_c + 1) * (r_c + 2) * (2 * r_c + 3))) (q - 1) *
            Nat.gcd (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) (2 * q - 1)) ∧
     (1 ≤ t_a →
        Nat.gcd (Nat.gcd S_U S_Ubar) (p * (p + 1) * (2 * p + 1)) =
          Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) p *
            Nat.gcd (Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3))) (p + 1) *
            Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))) (2 * p + 1)) ∧
     (1 ≤ u_c → 1 ≤ k_c →
        Nat.gcd (Nat.gcd Q_W Q_Wbar) (p * (p + 1) * (2 * p + 1)) =
          Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) p *
            Nat.gcd (Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) ((r_c + 1) * (r_c + 2) * (2 * r_c + 3))) (p + 1) *
            Nat.gcd (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) (2 * p + 1))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_Ubar W_Wbar hq_fac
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
  have h_mul_p_lower := fun X => (h_337.1.1 X).1
  have h_mul_q_upper := fun X => (h_337.1.1 X).2
  clear h_337
  have h_342 := three_layer_complementary_triple_reductions_and_window_projections_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul_q_lower := h_342.1.1.1
  have h_mul_p_upper := h_342.1.1.2
  have h_342_q1 := h_342.1.2.1.1
  have h_342_2q1 := h_342.1.2.1.2
  have h_342_p1 := h_342.1.2.2.1
  have h_342_2p1 := h_342.1.2.2.2
  clear h_342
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
  -- 1. Coordinate projections of W_Ubar and W_Wbar across (p, p - 1, 2p - 1) and (q, q + 1, 2q + 1)
  have h_WUbar_p :
      Nat.gcd W_Ubar p =
        Nat.gcd (Nat.gcd Q_Ubar p) (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) p) := by
    rw [h_gcd_3 Q_Ubar S_Ubar p, h_335_p.1.2]
  have h_WUbar_p1 :
      Nat.gcd W_Ubar (p - 1) =
        Nat.gcd (Nat.gcd Q_Ubar (p - 1)) (Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (p - 1)) := by
    rw [h_gcd_3 Q_Ubar S_Ubar (p - 1), h_335_p1.1.2]
  have h_WUbar_2p1 :
      Nat.gcd W_Ubar (2 * p - 1) =
        Nat.gcd (Nat.gcd Q_Ubar (2 * p - 1)) (Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (2 * p - 1)) := by
    rw [h_gcd_3 Q_Ubar S_Ubar (2 * p - 1), h_336_2p1.1.2]
  have h_WUbar_q :
      Nat.gcd W_Ubar q =
        Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) q) (Nat.gcd S_Ubar q) := by
    rw [h_gcd_3 Q_Ubar S_Ubar q, h_335_q.1.2]
  have h_WUbar_q1 :
      Nat.gcd W_Ubar (q + 1) =
        Nat.gcd (Nat.gcd ((tbar_a - 1) * tbar_a * (2 * tbar_a - 1)) (q + 1)) (Nat.gcd S_Ubar (q + 1)) := by
    rw [h_gcd_3 Q_Ubar S_Ubar (q + 1), h_335_q1.1.2]
  have h_WUbar_2q1 :
      Nat.gcd W_Ubar (2 * q + 1) =
        Nat.gcd (Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (2 * q + 1)) (Nat.gcd S_Ubar (2 * q + 1)) := by
    rw [h_gcd_3 Q_Ubar S_Ubar (2 * q + 1), h_336_2q1.1.2]
  have h_WWbar_p_all : 1 ≤ k_c →
      Nat.gcd W_Wbar p =
        Nat.gcd (Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) p) (Nat.gcd S_Wbar p) ∧
      Nat.gcd W_Wbar (p - 1) =
        Nat.gcd (Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (p - 1)) (Nat.gcd S_Wbar (p - 1)) ∧
      Nat.gcd W_Wbar (2 * p - 1) =
        Nat.gcd (Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (2 * p - 1)) (Nat.gcd S_Wbar (2 * p - 1)) := by
    intro hkc
    refine ⟨?_, ?_, ?_⟩
    · rw [h_gcd_3 Q_Wbar S_Wbar p, h_335_p.2.2 hkc]
    · rw [h_gcd_3 Q_Wbar S_Wbar (p - 1), h_335_p1.2.2 hkc]
    · rw [h_gcd_3 Q_Wbar S_Wbar (2 * p - 1), h_336_2p1.2.2 hkc]
  have h_WWbar_q :
      Nat.gcd W_Wbar q =
        Nat.gcd (Nat.gcd Q_Wbar q) (Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) q) := by
    rw [h_gcd_3 Q_Wbar S_Wbar q, h_335_q.2.2]
  have h_WWbar_q1 :
      Nat.gcd W_Wbar (q + 1) =
        Nat.gcd (Nat.gcd Q_Wbar (q + 1)) (Nat.gcd ((r_c - 1) * r_c * (2 * r_c - 1)) (q + 1)) := by
    rw [h_gcd_3 Q_Wbar S_Wbar (q + 1), h_335_q1.2.2]
  have h_WWbar_2q1 :
      Nat.gcd W_Wbar (2 * q + 1) =
        Nat.gcd (Nat.gcd Q_Wbar (2 * q + 1)) (Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (2 * q + 1)) := by
    rw [h_gcd_3 Q_Wbar S_Wbar (2 * q + 1), h_336_2q1.2.2]
  -- 2. Coordinate projections of W_Ubar and W_Wbar across (q, q - 1, 2q - 1) and (p, p + 1, 2p + 1)
  have h_WUbar_q_sub1 :
      Nat.gcd W_Ubar (q - 1) =
        Nat.gcd (Nat.gcd ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3)) (q - 1)) (Nat.gcd S_Ubar (q - 1)) := by
    rw [h_gcd_3 Q_Ubar S_Ubar (q - 1), h_342_q1.1]
  have h_WUbar_2q_sub1 :
      Nat.gcd W_Ubar (2 * q - 1) =
        Nat.gcd (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) (2 * q - 1)) (Nat.gcd S_Ubar (2 * q - 1)) := by
    rw [h_gcd_3 Q_Ubar S_Ubar (2 * q - 1), h_342_2q1.1]
  have h_WUbar_p_add1 :
      Nat.gcd W_Ubar (p + 1) =
        Nat.gcd (Nat.gcd Q_Ubar (p + 1)) (Nat.gcd ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3)) (p + 1)) := by
    rw [h_gcd_3 Q_Ubar S_Ubar (p + 1), h_342_p1.1]
  have h_WUbar_2p_add1 :
      Nat.gcd W_Ubar (2 * p + 1) =
        Nat.gcd (Nat.gcd Q_Ubar (2 * p + 1)) (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) (2 * p + 1)) := by
    rw [h_gcd_3 Q_Ubar S_Ubar (2 * p + 1), h_342_2p1.1]
  have h_WWbar_q_sub1 :
      Nat.gcd W_Wbar (q - 1) =
        Nat.gcd (Nat.gcd Q_Wbar (q - 1)) (Nat.gcd ((r_c + 1) * (r_c + 2) * (2 * r_c + 3)) (q - 1)) := by
    rw [h_gcd_3 Q_Wbar S_Wbar (q - 1), h_342_q1.2.1]
  have h_WWbar_2q_sub1 :
      Nat.gcd W_Wbar (2 * q - 1) =
        Nat.gcd (Nat.gcd Q_Wbar (2 * q - 1)) (Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) (2 * q - 1)) := by
    rw [h_gcd_3 Q_Wbar S_Wbar (2 * q - 1), h_342_2q1.2.1]
  have h_WWbar_p_add1_all : 1 ≤ k_c →
      Nat.gcd W_Wbar (p + 1) =
        Nat.gcd (Nat.gcd ((r_c + 1) * (r_c + 2) * (2 * r_c + 3)) (p + 1)) (Nat.gcd S_Wbar (p + 1)) ∧
      Nat.gcd W_Wbar (2 * p + 1) =
        Nat.gcd (Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) (2 * p + 1)) (Nat.gcd S_Wbar (2 * p + 1)) := by
    intro hkc
    refine ⟨?_, ?_⟩
    · rw [h_gcd_3 Q_Wbar S_Wbar (p + 1), h_342_p1.2.2.1 hkc]
    · rw [h_gcd_3 Q_Wbar S_Wbar (2 * p + 1), h_342_2p1.2.2.1 hkc]
  -- 3. Joint complementary component-triple decompositions modulo q(q - 1)(2q - 1) and p(p + 1)(2p + 1)
  have h_joint_QU_q_lower : 1 ≤ t_a →
      Nat.gcd (Nat.gcd Q_U Q_Ubar) (q * (q - 1) * (2 * q - 1)) =
        Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) q *
          Nat.gcd (Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3))) (q - 1) *
          Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))) (2 * q - 1) := by
    intro hta
    rw [h_mul_q_lower (Nat.gcd Q_U Q_Ubar),
        h_gcd_3 Q_U Q_Ubar q, h_335_q.1.1, h_335_q.1.2, ← h_gcd_3 _ _ q,
        h_gcd_3 Q_U Q_Ubar (q - 1), h_342_q1.2.2.2 hta, h_342_q1.1, ← h_gcd_3 _ _ (q - 1),
        h_gcd_3 Q_U Q_Ubar (2 * q - 1), h_342_2q1.2.2.2 hta, h_342_2q1.1, ← h_gcd_3 _ _ (2 * q - 1)]
  have h_joint_SW_q_lower : 1 ≤ u_c →
      Nat.gcd (Nat.gcd S_W S_Wbar) (q * (q - 1) * (2 * q - 1)) =
        Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) q *
          Nat.gcd (Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) ((r_c + 1) * (r_c + 2) * (2 * r_c + 3))) (q - 1) *
          Nat.gcd (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) (2 * q - 1) := by
    intro hu
    rw [h_mul_q_lower (Nat.gcd S_W S_Wbar),
        h_gcd_3 S_W S_Wbar q, h_335_q.2.1, h_335_q.2.2, ← h_gcd_3 _ _ q,
        h_gcd_3 S_W S_Wbar (q - 1), h_342_q1.2.2.1 hu, h_342_q1.2.1, ← h_gcd_3 _ _ (q - 1),
        h_gcd_3 S_W S_Wbar (2 * q - 1), h_342_2q1.2.2.1 hu, h_342_2q1.2.1, ← h_gcd_3 _ _ (2 * q - 1)]
  have h_joint_SU_p_upper : 1 ≤ t_a →
      Nat.gcd (Nat.gcd S_U S_Ubar) (p * (p + 1) * (2 * p + 1)) =
        Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) p *
          Nat.gcd (Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) ((tbar_a + 1) * (tbar_a + 2) * (2 * tbar_a + 3))) (p + 1) *
          Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))) (2 * p + 1) := by
    intro hta
    rw [h_mul_p_upper (Nat.gcd S_U S_Ubar),
        h_gcd_3 S_U S_Ubar p, h_335_p.1.1, h_335_p.1.2, ← h_gcd_3 _ _ p,
        h_gcd_3 S_U S_Ubar (p + 1), h_342_p1.2.2.2 hta, h_342_p1.1, ← h_gcd_3 _ _ (p + 1),
        h_gcd_3 S_U S_Ubar (2 * p + 1), h_342_2p1.2.2.2 hta, h_342_2p1.1, ← h_gcd_3 _ _ (2 * p + 1)]
  have h_joint_QW_p_upper : 1 ≤ u_c → 1 ≤ k_c →
      Nat.gcd (Nat.gcd Q_W Q_Wbar) (p * (p + 1) * (2 * p + 1)) =
        Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) p *
          Nat.gcd (Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) ((r_c + 1) * (r_c + 2) * (2 * r_c + 3))) (p + 1) *
          Nat.gcd (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) (2 * p + 1) := by
    intro hu hkc
    rw [h_mul_p_upper (Nat.gcd Q_W Q_Wbar),
        h_gcd_3 Q_W Q_Wbar p, h_335_p.2.1, h_335_p.2.2 hkc, ← h_gcd_3 _ _ p,
        h_gcd_3 Q_W Q_Wbar (p + 1), h_342_p1.2.1 hu, h_342_p1.2.2.1 hkc, ← h_gcd_3 _ _ (p + 1),
        h_gcd_3 Q_W Q_Wbar (2 * p + 1), h_342_2p1.2.1 hu, h_342_2p1.2.2.1 hkc, ← h_gcd_3 _ _ (2 * p + 1)]
  exact ⟨⟨⟨⟨⟨h_mul_p_lower W_Ubar, h_mul_q_upper W_Ubar⟩,
             ⟨⟨h_WUbar_p, h_WUbar_p1, h_WUbar_2p1⟩,
              ⟨h_WUbar_q, h_WUbar_q1, h_WUbar_2q1⟩⟩⟩,
           ⟨⟨h_mul_p_lower W_Wbar, h_mul_q_upper W_Wbar⟩,
            ⟨h_WWbar_p_all, ⟨h_WWbar_q, h_WWbar_q1, h_WWbar_2q1⟩⟩⟩⟩,
          ⟨⟨⟨h_mul_q_lower W_Ubar, h_mul_p_upper W_Ubar⟩,
            ⟨⟨h_WUbar_q_sub1, h_WUbar_2q_sub1⟩,
             ⟨h_WUbar_p_add1, h_WUbar_2p_add1⟩⟩⟩,
           ⟨⟨h_mul_q_lower W_Wbar, h_mul_p_upper W_Wbar⟩,
            ⟨⟨h_WWbar_q_sub1, h_WWbar_2q_sub1⟩,
             h_WWbar_p_add1_all⟩⟩⟩⟩,
         ⟨h_joint_QU_q_lower, h_joint_SW_q_lower, h_joint_SU_p_upper, h_joint_QW_p_upper⟩⟩
/-- **Three-Layer Resonant-Window Four-Layer Global $G_{\text{tot}}$ Decomposition Theorem (Theorem 344)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Diagonal ($G_{00} = \gcd(p, q)$) and Doubled-Diagonal ($G_{22} = \gcd(2p - 1, 2q + 1)$)
   Exact Two-Half Coincidence and Three-Factor Decompositions**:
   - Modulo $G_{00}$, both halves of each resonant window $W_U, W_{\bar{U}}, W_W, W_{\bar{W}}$
     coincide identically with the Form I remainder triple at $t_a, \bar{t}_a, u_c, r_c$.
   - Modulo $G_{22}$, both halves of each resonant window $W_U, W_{\bar{U}}, W_W, W_{\bar{W}}$
     coincide identically with the Form II remainder triple at $t_a + 1, \bar{t}_a, u_c + 1, r_c$.
2. **Anti-Diagonal ($G_{01} = \gcd(p, q + 1)$ and $G_{10} = \gcd(p - 1, q)$) Adjacent Form I
   Collapse and Atomic Modulo-6 Decompositions**:
   Modulo $G_{01}$ and modulo $G_{10}$, the two halves of each resonant window reduce to adjacent
   Form I triples (in opposite order on $G_{01}$ vs. $G_{10}$), so their GCD collapses identically
   to the atomic modulo-6 product $\gcd(\text{mid}, G) \cdot \gcd(\text{left}, \gcd(6, G)) \cdot \gcd(\text{right}, \gcd(6, G))$.
3. **Four-Layer Multiplicative $G_{\text{tot}}$ Decomposition of All Four Resonant Windows**:
   For each $W \in \{W_U, W_{\bar{U}}, W_W, W_{\bar{W}}\}$,
   $\gcd(W, G_{\text{tot}}) = \gcd(W, G_{00}) \cdot \gcd(W, G_{01}) \cdot \gcd(W, G_{10}) \cdot \gcd(W, G_{22})$. -/
theorem three_layer_resonant_window_four_layer_global_tot_decomposition_of_lt_Q₃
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
    -- 1. Diagonal (G₀₀) and doubled-diagonal (G₂₂) two-half coincidence and 3-factor decompositions
    ((((Nat.gcd W_U G₀₀ = Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) G₀₀ ∧
        Nat.gcd W_U G₀₀ = Nat.gcd t_a G₀₀ * Nat.gcd (t_a + 1) G₀₀ * Nat.gcd (2 * t_a + 1) G₀₀) ∧
       (Nat.gcd W_Ubar G₀₀ = Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) G₀₀ ∧
        Nat.gcd W_Ubar G₀₀ = Nat.gcd tbar_a G₀₀ * Nat.gcd (tbar_a + 1) G₀₀ * Nat.gcd (2 * tbar_a + 1) G₀₀) ∧
       (Nat.gcd W_W G₀₀ = Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) G₀₀ ∧
        Nat.gcd W_W G₀₀ = Nat.gcd u_c G₀₀ * Nat.gcd (u_c + 1) G₀₀ * Nat.gcd (2 * u_c + 1) G₀₀) ∧
       (1 ≤ k_c →
        Nat.gcd W_Wbar G₀₀ = Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) G₀₀ ∧
        Nat.gcd W_Wbar G₀₀ = Nat.gcd r_c G₀₀ * Nat.gcd (r_c + 1) G₀₀ * Nat.gcd (2 * r_c + 1) G₀₀)) ∧
      ((Nat.gcd W_U G₂₂ = Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) G₂₂ ∧
        Nat.gcd W_U G₂₂ = Nat.gcd (t_a + 1) G₂₂ * Nat.gcd (2 * t_a + 1) G₂₂ * Nat.gcd (2 * t_a + 3) G₂₂) ∧
       (Nat.gcd W_Ubar G₂₂ = Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) G₂₂ ∧
        Nat.gcd W_Ubar G₂₂ = Nat.gcd tbar_a G₂₂ * Nat.gcd (2 * tbar_a - 1) G₂₂ * Nat.gcd (2 * tbar_a + 1) G₂₂) ∧
       (Nat.gcd W_W G₂₂ = Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) G₂₂ ∧
        Nat.gcd W_W G₂₂ = Nat.gcd (u_c + 1) G₂₂ * Nat.gcd (2 * u_c + 1) G₂₂ * Nat.gcd (2 * u_c + 3) G₂₂) ∧
       (1 ≤ k_c →
        Nat.gcd W_Wbar G₂₂ = Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) G₂₂ ∧
        Nat.gcd W_Wbar G₂₂ = Nat.gcd r_c G₂₂ * Nat.gcd (2 * r_c - 1) G₂₂ * Nat.gcd (2 * r_c + 1) G₂₂))) ∧
     -- 2. Anti-diagonal (G₀₁ and G₁₀) adjacent Form I collapse and atomic modulo-6 decompositions
     (((Nat.gcd W_U G₀₁ = Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₀₁ ∧
        Nat.gcd W_U G₀₁ =
          Nat.gcd (t_a + 1) G₀₁ * Nat.gcd t_a (Nat.gcd 6 G₀₁) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₀₁)) ∧
       (Nat.gcd W_U G₁₀ = Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₁₀ ∧
        Nat.gcd W_U G₁₀ =
          Nat.gcd (t_a + 1) G₁₀ * Nat.gcd t_a (Nat.gcd 6 G₁₀) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₁₀))) ∧
      ((Nat.gcd W_Ubar G₀₁ = Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₀₁ ∧
        Nat.gcd W_Ubar G₀₁ =
          Nat.gcd tbar_a G₀₁ * Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₀₁)) ∧
       (Nat.gcd W_Ubar G₁₀ = Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₁₀ ∧
        Nat.gcd W_Ubar G₁₀ =
          Nat.gcd tbar_a G₁₀ * Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₁₀))) ∧
      ((Nat.gcd W_W G₀₁ = Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₀₁ ∧
        Nat.gcd W_W G₀₁ =
          Nat.gcd (u_c + 1) G₀₁ * Nat.gcd u_c (Nat.gcd 6 G₀₁) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₀₁)) ∧
       (Nat.gcd W_W G₁₀ = Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₁₀ ∧
        Nat.gcd W_W G₁₀ =
          Nat.gcd (u_c + 1) G₁₀ * Nat.gcd u_c (Nat.gcd 6 G₁₀) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₁₀))) ∧
      (1 ≤ k_c →
       (Nat.gcd W_Wbar G₀₁ = Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₀₁ ∧
        Nat.gcd W_Wbar G₀₁ =
          Nat.gcd r_c G₀₁ * Nat.gcd (r_c - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₀₁)) ∧
       (Nat.gcd W_Wbar G₁₀ = Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₁₀ ∧
        Nat.gcd W_Wbar G₁₀ =
          Nat.gcd r_c G₁₀ * Nat.gcd (r_c - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₁₀))))) ∧
    -- 3. Four-layer multiplicative G_tot decomposition of all four resonant windows
    (Nat.gcd W_U G_tot =
       Nat.gcd W_U G₀₀ * Nat.gcd W_U G₀₁ * Nat.gcd W_U G₁₀ * Nat.gcd W_U G₂₂ ∧
     Nat.gcd W_Ubar G_tot =
       Nat.gcd W_Ubar G₀₀ * Nat.gcd W_Ubar G₀₁ * Nat.gcd W_Ubar G₁₀ * Nat.gcd W_Ubar G₂₂ ∧
     Nat.gcd W_W G_tot =
       Nat.gcd W_W G₀₀ * Nat.gcd W_W G₀₁ * Nat.gcd W_W G₁₀ * Nat.gcd W_W G₂₂ ∧
     Nat.gcd W_Wbar G_tot =
       Nat.gcd W_Wbar G₀₀ * Nat.gcd W_Wbar G₀₁ * Nat.gcd W_Wbar G₁₀ * Nat.gcd W_Wbar G₂₂) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have htbar1_id : (tbar_a - 1) + 1 = tbar_a := Nat.sub_add_cancel htbar_pos
  have htbar2_id : (tbar_a - 1) + 2 = tbar_a + 1 := by omega
  have h2tbar1_sub : 2 * (tbar_a - 1) + 1 = 2 * tbar_a - 1 := by omega
  have h2tbar3_sub : 2 * (tbar_a - 1) + 3 = 2 * tbar_a + 1 := by omega
  have hr1_id : (r_c - 1) + 1 = r_c := Nat.sub_add_cancel hr_pos
  have hr2_id : (r_c - 1) + 2 = r_c + 1 := by omega
  have h2r1_sub : 2 * (r_c - 1) + 1 = 2 * r_c - 1 := by omega
  have h2r3_sub : 2 * (r_c - 1) + 3 = 2 * r_c + 1 := by omega
  have hta1_pos : 1 ≤ t_a + 1 := Nat.succ_pos t_a
  have h2ta1_eq : 2 * (t_a + 1) - 1 = 2 * t_a + 1 := by omega
  have h2ta3_eq : 2 * (t_a + 1) + 1 = 2 * t_a + 3 := by ring
  have huc1_pos : 1 ≤ u_c + 1 := Nat.succ_pos u_c
  have h2uc1_eq : 2 * (u_c + 1) - 1 = 2 * u_c + 1 := by omega
  have h2uc3_eq : 2 * (u_c + 1) + 1 = 2 * u_c + 3 := by ring
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul_tot := h_317.1.1
  have h_formI := h_317.1.2.1
  have h_formII := h_317.1.2.2
  clear h_317
  have h_326 := three_layer_adjacent_form_one_and_complete_resonant_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_adj_formI := h_326.1.1
  clear h_326
  have h_327 := three_layer_form_one_mod_six_dichotomy_and_twelvefold_resonant_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mod6 := h_327.1.1
  clear h_327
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
  have h_gcd_dvd_mod : ∀ X N M : ℕ, M ∣ N → Nat.gcd X M = Nat.gcd (Nat.gcd X N) M := by
    intro X N M hMN
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left X M) (dvd_trans (Nat.gcd_dvd_right X M) hMN))
        (Nat.gcd_dvd_right X M)
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ M) (Nat.gcd_dvd_left X N))
        (Nat.gcd_dvd_right _ M)
  have h_coincide : ∀ A B N₁ N₂ T M : ℕ, M ∣ N₁ → M ∣ N₂ →
      Nat.gcd A N₁ = Nat.gcd T N₁ → Nat.gcd B N₂ = Nat.gcd T N₂ →
      Nat.gcd (Nat.gcd A B) M = Nat.gcd T M := by
    intro A B N₁ N₂ T M hM1 hM2 hA hB
    rw [h_gcd_3 A B M,
        h_gcd_dvd_mod A N₁ M hM1, hA, ← h_gcd_dvd_mod T N₁ M hM1,
        h_gcd_dvd_mod B N₂ M hM2, hB, ← h_gcd_dvd_mod T N₂ M hM2,
        Nat.gcd_self]
  -- 1.1. Diagonal (G₀₀) two-half coincidence and 3-factor decompositions
  have h_WU_00_1 : Nat.gcd W_U G₀₀ = Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) G₀₀ :=
    h_coincide Q_U S_U q p _ G₀₀ (Nat.gcd_dvd_right p q) (Nat.gcd_dvd_left p q)
      h_335_q.1.1 h_335_p.1.1
  have h_WU_00_2 : Nat.gcd W_U G₀₀ = Nat.gcd t_a G₀₀ * Nat.gcd (t_a + 1) G₀₀ * Nat.gcd (2 * t_a + 1) G₀₀ :=
    h_WU_00_1.trans (h_formI t_a G₀₀).1
  have h_WUbar_00_1 : Nat.gcd W_Ubar G₀₀ = Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) G₀₀ :=
    h_coincide Q_Ubar S_Ubar q p _ G₀₀ (Nat.gcd_dvd_right p q) (Nat.gcd_dvd_left p q)
      h_335_q.1.2 h_335_p.1.2
  have h_WUbar_00_2 : Nat.gcd W_Ubar G₀₀ = Nat.gcd tbar_a G₀₀ * Nat.gcd (tbar_a + 1) G₀₀ * Nat.gcd (2 * tbar_a + 1) G₀₀ :=
    h_WUbar_00_1.trans (h_formI tbar_a G₀₀).1
  have h_WW_00_1 : Nat.gcd W_W G₀₀ = Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) G₀₀ :=
    h_coincide Q_W S_W p q _ G₀₀ (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q)
      h_335_p.2.1 h_335_q.2.1
  have h_WW_00_2 : Nat.gcd W_W G₀₀ = Nat.gcd u_c G₀₀ * Nat.gcd (u_c + 1) G₀₀ * Nat.gcd (2 * u_c + 1) G₀₀ :=
    h_WW_00_1.trans (h_formI u_c G₀₀).1
  have h_WWbar_00 : 1 ≤ k_c →
      Nat.gcd W_Wbar G₀₀ = Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) G₀₀ ∧
      Nat.gcd W_Wbar G₀₀ = Nat.gcd r_c G₀₀ * Nat.gcd (r_c + 1) G₀₀ * Nat.gcd (2 * r_c + 1) G₀₀ := by
    intro hkc
    have h1 := h_coincide Q_Wbar S_Wbar p q _ G₀₀ (Nat.gcd_dvd_left p q) (Nat.gcd_dvd_right p q)
      (h_335_p.2.2 hkc) h_335_q.2.2
    exact ⟨h1, h1.trans (h_formI r_c G₀₀).1⟩
  -- 1.2. Doubled-diagonal (G₂₂) two-half coincidence and 3-factor decompositions
  have h_WU_22_1 : Nat.gcd W_U G₂₂ = Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) G₂₂ :=
    h_coincide Q_U S_U (2 * q + 1) (2 * p - 1) _ G₂₂
      (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1)) (Nat.gcd_dvd_left (2 * p - 1) (2 * q + 1))
      h_336_2q1.1.1 h_336_2p1.1.1
  have h_WU_22_2 : Nat.gcd W_U G₂₂ = Nat.gcd (t_a + 1) G₂₂ * Nat.gcd (2 * t_a + 1) G₂₂ * Nat.gcd (2 * t_a + 3) G₂₂ := by
    have hf := (h_formII (t_a + 1) G₂₂ hta1_pos).1
    rw [h2ta1_eq, h2ta3_eq] at hf
    exact h_WU_22_1.trans hf
  have h_WUbar_22_1 : Nat.gcd W_Ubar G₂₂ = Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) G₂₂ :=
    h_coincide Q_Ubar S_Ubar (2 * q + 1) (2 * p - 1) _ G₂₂
      (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1)) (Nat.gcd_dvd_left (2 * p - 1) (2 * q + 1))
      h_336_2q1.1.2 h_336_2p1.1.2
  have h_WUbar_22_2 : Nat.gcd W_Ubar G₂₂ = Nat.gcd tbar_a G₂₂ * Nat.gcd (2 * tbar_a - 1) G₂₂ * Nat.gcd (2 * tbar_a + 1) G₂₂ :=
    h_WUbar_22_1.trans (h_formII tbar_a G₂₂ htbar_pos).1
  have h_WW_22_1 : Nat.gcd W_W G₂₂ = Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) G₂₂ :=
    h_coincide Q_W S_W (2 * p - 1) (2 * q + 1) _ G₂₂
      (Nat.gcd_dvd_left (2 * p - 1) (2 * q + 1)) (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1))
      h_336_2p1.2.1 h_336_2q1.2.1
  have h_WW_22_2 : Nat.gcd W_W G₂₂ = Nat.gcd (u_c + 1) G₂₂ * Nat.gcd (2 * u_c + 1) G₂₂ * Nat.gcd (2 * u_c + 3) G₂₂ := by
    have hf := (h_formII (u_c + 1) G₂₂ huc1_pos).1
    rw [h2uc1_eq, h2uc3_eq] at hf
    exact h_WW_22_1.trans hf
  have h_WWbar_22 : 1 ≤ k_c →
      Nat.gcd W_Wbar G₂₂ = Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) G₂₂ ∧
      Nat.gcd W_Wbar G₂₂ = Nat.gcd r_c G₂₂ * Nat.gcd (2 * r_c - 1) G₂₂ * Nat.gcd (2 * r_c + 1) G₂₂ := by
    intro hkc
    have h1 := h_coincide Q_Wbar S_Wbar (2 * p - 1) (2 * q + 1) _ G₂₂
      (Nat.gcd_dvd_left (2 * p - 1) (2 * q + 1)) (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1))
      (h_336_2p1.2.2 hkc) h_336_2q1.2.2
    exact ⟨h1, h1.trans (h_formII r_c G₂₂ hr_pos).1⟩
  -- 2. Anti-diagonal (G₀₁ and G₁₀) adjacent Form I collapse and atomic modulo-6 decompositions
  have h_adj_collapse : ∀ A B N₁ N₂ x G : ℕ, G ∣ N₁ → G ∣ N₂ →
      Nat.gcd A N₁ = Nat.gcd (x * (x + 1) * (2 * x + 1)) N₁ →
      Nat.gcd B N₂ = Nat.gcd ((x + 1) * (x + 2) * (2 * x + 3)) N₂ →
      Nat.gcd (Nat.gcd A B) G = Nat.gcd ((x + 1) * Nat.gcd (x * (2 * x + 1)) 6) G ∧
      Nat.gcd (Nat.gcd B A) G = Nat.gcd ((x + 1) * Nat.gcd (x * (2 * x + 1)) 6) G := by
    intro A B N₁ N₂ x G hG1 hG2 hA hB
    have h1 : Nat.gcd (Nat.gcd A B) G = Nat.gcd ((x + 1) * Nat.gcd (x * (2 * x + 1)) 6) G := by
      rw [h_gcd_3 A B G,
          h_gcd_dvd_mod A N₁ G hG1, hA, ← h_gcd_dvd_mod _ N₁ G hG1,
          h_gcd_dvd_mod B N₂ G hG2, hB, ← h_gcd_dvd_mod _ N₂ G hG2,
          ← h_gcd_3 _ _ G, (h_adj_formI x).2.2.2]
    exact ⟨h1, by rw [Nat.gcd_comm B A]; exact h1⟩
  have h_WU_01_1 : Nat.gcd W_U G₀₁ = Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₀₁ :=
    (h_adj_collapse S_U Q_U p (q + 1) t_a G₀₁
      (Nat.gcd_dvd_left p (q + 1)) (Nat.gcd_dvd_right p (q + 1))
      h_335_p.1.1 h_335_q1.1.1).2
  have h_WU_01_2 :
      Nat.gcd W_U G₀₁ =
        Nat.gcd (t_a + 1) G₀₁ * Nat.gcd t_a (Nat.gcd 6 G₀₁) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₀₁) :=
    h_WU_01_1.trans (h_mod6 t_a G₀₁).2.2.2
  have h_WU_10_1 : Nat.gcd W_U G₁₀ = Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₁₀ :=
    (h_adj_collapse Q_U S_U q (p - 1) t_a G₁₀
      (Nat.gcd_dvd_right (p - 1) q) (Nat.gcd_dvd_left (p - 1) q)
      h_335_q.1.1 h_335_p1.1.1).1
  have h_WU_10_2 :
      Nat.gcd W_U G₁₀ =
        Nat.gcd (t_a + 1) G₁₀ * Nat.gcd t_a (Nat.gcd 6 G₁₀) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₁₀) :=
    h_WU_10_1.trans (h_mod6 t_a G₁₀).2.2.2
  have h_WUbar_01_1 : Nat.gcd W_Ubar G₀₁ = Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₀₁ := by
    have h := (h_adj_collapse Q_Ubar S_Ubar (q + 1) p (tbar_a - 1) G₀₁
      (Nat.gcd_dvd_right p (q + 1)) (Nat.gcd_dvd_left p (q + 1))
      (by rw [htbar1_id, h2tbar1_sub]; exact h_335_q1.1.2)
      (by rw [htbar1_id, htbar2_id, h2tbar3_sub]; exact h_335_p.1.2)).1
    rwa [htbar1_id, h2tbar1_sub] at h
  have h_WUbar_01_2 :
      Nat.gcd W_Ubar G₀₁ =
        Nat.gcd tbar_a G₀₁ * Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₀₁) := by
    have hm := (h_mod6 (tbar_a - 1) G₀₁).2.2.2
    rw [htbar1_id, h2tbar1_sub] at hm
    exact h_WUbar_01_1.trans hm
  have h_WUbar_10_1 : Nat.gcd W_Ubar G₁₀ = Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₁₀ := by
    have h := (h_adj_collapse S_Ubar Q_Ubar (p - 1) q (tbar_a - 1) G₁₀
      (Nat.gcd_dvd_left (p - 1) q) (Nat.gcd_dvd_right (p - 1) q)
      (by rw [htbar1_id, h2tbar1_sub]; exact h_335_p1.1.2)
      (by rw [htbar1_id, htbar2_id, h2tbar3_sub]; exact h_335_q.1.2)).2
    rwa [htbar1_id, h2tbar1_sub] at h
  have h_WUbar_10_2 :
      Nat.gcd W_Ubar G₁₀ =
        Nat.gcd tbar_a G₁₀ * Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₁₀) := by
    have hm := (h_mod6 (tbar_a - 1) G₁₀).2.2.2
    rw [htbar1_id, h2tbar1_sub] at hm
    exact h_WUbar_10_1.trans hm
  have h_WW_01_1 : Nat.gcd W_W G₀₁ = Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₀₁ :=
    (h_adj_collapse Q_W S_W p (q + 1) u_c G₀₁
      (Nat.gcd_dvd_left p (q + 1)) (Nat.gcd_dvd_right p (q + 1))
      h_335_p.2.1 h_335_q1.2.1).1
  have h_WW_01_2 :
      Nat.gcd W_W G₀₁ =
        Nat.gcd (u_c + 1) G₀₁ * Nat.gcd u_c (Nat.gcd 6 G₀₁) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₀₁) :=
    h_WW_01_1.trans (h_mod6 u_c G₀₁).2.2.2
  have h_WW_10_1 : Nat.gcd W_W G₁₀ = Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₁₀ :=
    (h_adj_collapse S_W Q_W q (p - 1) u_c G₁₀
      (Nat.gcd_dvd_right (p - 1) q) (Nat.gcd_dvd_left (p - 1) q)
      h_335_q.2.1 h_335_p1.2.1).2
  have h_WW_10_2 :
      Nat.gcd W_W G₁₀ =
        Nat.gcd (u_c + 1) G₁₀ * Nat.gcd u_c (Nat.gcd 6 G₁₀) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₁₀) :=
    h_WW_10_1.trans (h_mod6 u_c G₁₀).2.2.2
  have h_WWbar_01_10 : 1 ≤ k_c →
      (Nat.gcd W_Wbar G₀₁ = Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₀₁ ∧
       Nat.gcd W_Wbar G₀₁ =
         Nat.gcd r_c G₀₁ * Nat.gcd (r_c - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₀₁)) ∧
      (Nat.gcd W_Wbar G₁₀ = Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₁₀ ∧
       Nat.gcd W_Wbar G₁₀ =
         Nat.gcd r_c G₁₀ * Nat.gcd (r_c - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₁₀)) := by
    intro hkc
    have h01_1 : Nat.gcd W_Wbar G₀₁ = Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₀₁ := by
      have h := (h_adj_collapse S_Wbar Q_Wbar (q + 1) p (r_c - 1) G₀₁
        (Nat.gcd_dvd_right p (q + 1)) (Nat.gcd_dvd_left p (q + 1))
        (by rw [hr1_id, h2r1_sub]; exact h_335_q1.2.2)
        (by rw [hr1_id, hr2_id, h2r3_sub]; exact h_335_p.2.2 hkc)).2
      rwa [hr1_id, h2r1_sub] at h
    have hm01 := (h_mod6 (r_c - 1) G₀₁).2.2.2
    rw [hr1_id, h2r1_sub] at hm01
    have h10_1 : Nat.gcd W_Wbar G₁₀ = Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₁₀ := by
      have h := (h_adj_collapse Q_Wbar S_Wbar (p - 1) q (r_c - 1) G₁₀
        (Nat.gcd_dvd_left (p - 1) q) (Nat.gcd_dvd_right (p - 1) q)
        (by rw [hr1_id, h2r1_sub]; exact h_335_p1.2.2 hkc)
        (by rw [hr1_id, hr2_id, h2r3_sub]; exact h_335_q.2.2)).1
      rwa [hr1_id, h2r1_sub] at h
    have hm10 := (h_mod6 (r_c - 1) G₁₀).2.2.2
    rw [hr1_id, h2r1_sub] at hm10
    exact ⟨⟨h01_1, h01_1.trans hm01⟩, ⟨h10_1, h10_1.trans hm10⟩⟩
  exact ⟨⟨⟨⟨⟨h_WU_00_1, h_WU_00_2⟩,
             ⟨h_WUbar_00_1, h_WUbar_00_2⟩,
             ⟨h_WW_00_1, h_WW_00_2⟩,
             h_WWbar_00⟩,
            ⟨⟨h_WU_22_1, h_WU_22_2⟩,
             ⟨h_WUbar_22_1, h_WUbar_22_2⟩,
             ⟨h_WW_22_1, h_WW_22_2⟩,
             h_WWbar_22⟩⟩,
           ⟨⟨⟨h_WU_01_1, h_WU_01_2⟩, ⟨h_WU_10_1, h_WU_10_2⟩⟩,
            ⟨⟨h_WUbar_01_1, h_WUbar_01_2⟩, ⟨h_WUbar_10_1, h_WUbar_10_2⟩⟩,
            ⟨⟨h_WW_01_1, h_WW_01_2⟩, ⟨h_WW_10_1, h_WW_10_2⟩⟩,
            h_WWbar_01_10⟩⟩,
         ⟨h_mul_tot W_U, h_mul_tot W_Ubar, h_mul_tot W_W, h_mul_tot W_Wbar⟩⟩

/-- **Three-Layer Complementary Global Cross-Domain Decomposition and Divisor-$G_{\text{tot}}$
Absorption Theorem (Theorem 345)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Complementary Doubled-Diagonal ($G_{22}' = \gcd(2p + 1, 2q - 1)$) Two-Half Coincidence and
   Three-Factor Decompositions**:
   Modulo $G_{22}' = \gcd(2p + 1, 2q - 1)$, both halves of each resonant window
   $W_{\bar{U}}, W_{\bar{W}}, W_W, W_U$ coincide identically with the Form II remainder triple at
   $\bar{t}_a + 1, r_c + 1, u_c, t_a$.
2. **Complementary Anti-Diagonal ($G_{01}' = \gcd(p, q - 1)$ and $G_{10}' = \gcd(p + 1, q)$)
   Adjacent Form I Collapse and Atomic Modulo-6 Decompositions**:
   Modulo $G_{01}'$ and modulo $G_{10}'$, the two halves of each resonant window reduce to adjacent
   Form I triples (at $\bar{t}_a, r_c, u_c - 1, t_a - 1$) and collapse to the atomic modulo-6 product.
3. **Exact Divisor-$G_{\text{tot}}$ Factorization of $\gcd(W_U, b)$ and $\gcd(W_W, d)$, and
   Complete Absorption of $\gcd(b, G_{\text{tot}})$ and $\gcd(d, G_{\text{tot}})$**:
   - $\gcd(W_U, b) = \gcd(b, G_{\text{tot}}) \cdot \gcd(b, 2q + 1)$, $\gcd(b, G_{\text{tot}}) \mid W_U$,
     and $\gcd(W_U, \gcd(b, G_{\text{tot}})) = \gcd(b, G_{\text{tot}}) = \gcd(b, q(q + 1))$,
   - $\gcd(W_W, d) = \gcd(d, G_{\text{tot}}) \cdot \gcd(2p - 1, d)$, $\gcd(d, G_{\text{tot}}) \mid W_W$,
     and $\gcd(W_W, \gcd(d, G_{\text{tot}})) = \gcd(d, G_{\text{tot}}) = \gcd(p(p - 1), d)$,
   - $\gcd(\gcd(b, G_{\text{tot}}), \gcd(d, G_{\text{tot}})) = \gcd(b, d)$. -/
theorem three_layer_complementary_global_cross_domain_decomposition_and_divisor_tot_absorption_of_lt_Q₃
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
    -- 1. Complementary doubled-diagonal (G₂₂' = gcd(2p + 1, 2q - 1)) two-half coincidence and 3-factor decompositions
    (((Nat.gcd W_Ubar G₂₂' = Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) G₂₂' ∧
       Nat.gcd W_Ubar G₂₂' = Nat.gcd (tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 3) G₂₂') ∧
      (1 ≤ k_c →
       Nat.gcd W_Wbar G₂₂' = Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) G₂₂' ∧
       Nat.gcd W_Wbar G₂₂' = Nat.gcd (r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 3) G₂₂') ∧
      (1 ≤ u_c →
       Nat.gcd W_W G₂₂' = Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) G₂₂' ∧
       Nat.gcd W_W G₂₂' = Nat.gcd u_c G₂₂' * Nat.gcd (2 * u_c - 1) G₂₂' * Nat.gcd (2 * u_c + 1) G₂₂') ∧
      (1 ≤ t_a →
       Nat.gcd W_U G₂₂' = Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) G₂₂' ∧
       Nat.gcd W_U G₂₂' = Nat.gcd t_a G₂₂' * Nat.gcd (2 * t_a - 1) G₂₂' * Nat.gcd (2 * t_a + 1) G₂₂')) ∧
     -- 2. Complementary anti-diagonal (G₀₁' = gcd(p, q - 1) and G₁₀' = gcd(p + 1, q)) adjacent Form I collapse
     (((Nat.gcd W_Ubar G₀₁' = Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6) G₀₁' ∧
        Nat.gcd W_Ubar G₀₁' =
          Nat.gcd (tbar_a + 1) G₀₁' * Nat.gcd tbar_a (Nat.gcd 6 G₀₁') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₀₁')) ∧
       (Nat.gcd W_Ubar G₁₀' = Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6) G₁₀' ∧
        Nat.gcd W_Ubar G₁₀' =
          Nat.gcd (tbar_a + 1) G₁₀' * Nat.gcd tbar_a (Nat.gcd 6 G₁₀') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₁₀'))) ∧
      (1 ≤ k_c →
       (Nat.gcd W_Wbar G₀₁' = Nat.gcd ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6) G₀₁' ∧
        Nat.gcd W_Wbar G₀₁' =
          Nat.gcd (r_c + 1) G₀₁' * Nat.gcd r_c (Nat.gcd 6 G₀₁') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₀₁')) ∧
       (Nat.gcd W_Wbar G₁₀' = Nat.gcd ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6) G₁₀' ∧
        Nat.gcd W_Wbar G₁₀' =
          Nat.gcd (r_c + 1) G₁₀' * Nat.gcd r_c (Nat.gcd 6 G₁₀') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₁₀'))) ∧
      (1 ≤ u_c →
       (Nat.gcd W_W G₀₁' = Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6) G₀₁' ∧
        Nat.gcd W_W G₀₁' =
          Nat.gcd u_c G₀₁' * Nat.gcd (u_c - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₀₁')) ∧
       (Nat.gcd W_W G₁₀' = Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6) G₁₀' ∧
        Nat.gcd W_W G₁₀' =
          Nat.gcd u_c G₁₀' * Nat.gcd (u_c - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₁₀'))) ∧
      (1 ≤ t_a →
       (Nat.gcd W_U G₀₁' = Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6) G₀₁' ∧
        Nat.gcd W_U G₀₁' =
          Nat.gcd t_a G₀₁' * Nat.gcd (t_a - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₀₁')) ∧
       (Nat.gcd W_U G₁₀' = Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6) G₁₀' ∧
        Nat.gcd W_U G₁₀' =
          Nat.gcd t_a G₁₀' * Nat.gcd (t_a - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₁₀'))))) ∧
    -- 3. Exact divisor-G_tot factorization and complete absorption
    ((Nat.gcd W_U b = Nat.gcd b G_tot * Nat.gcd b (2 * q + 1) ∧
      Nat.gcd b G_tot ∣ W_U ∧
      Nat.gcd W_U (Nat.gcd b G_tot) = Nat.gcd b G_tot ∧
      Nat.gcd W_U (Nat.gcd b G_tot) = Nat.gcd b (q * (q + 1))) ∧
     (Nat.gcd W_W d = Nat.gcd d G_tot * Nat.gcd (2 * p - 1) d ∧
      Nat.gcd d G_tot ∣ W_W ∧
      Nat.gcd W_W (Nat.gcd d G_tot) = Nat.gcd d G_tot ∧
      Nat.gcd W_W (Nat.gcd d G_tot) = Nat.gcd (p * (p - 1)) d) ∧
     Nat.gcd (Nat.gcd b G_tot) (Nat.gcd d G_tot) = Nat.gcd b d) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot G₀₁' G₁₀' G₂₂'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have htbar1_pos : 1 ≤ tbar_a + 1 := Nat.succ_pos tbar_a
  have h2tbar1_eq : 2 * (tbar_a + 1) - 1 = 2 * tbar_a + 1 := by omega
  have h2tbar3_eq : 2 * (tbar_a + 1) + 1 = 2 * tbar_a + 3 := by ring
  have hr1_pos : 1 ≤ r_c + 1 := Nat.succ_pos r_c
  have h2r1_eq : 2 * (r_c + 1) - 1 = 2 * r_c + 1 := by omega
  have h2r3_eq : 2 * (r_c + 1) + 1 = 2 * r_c + 3 := by ring
  have hu1_id : 1 ≤ u_c → (u_c - 1) + 1 = u_c := Nat.sub_add_cancel
  have hu2_id : 1 ≤ u_c → (u_c - 1) + 2 = u_c + 1 := by intro _; omega
  have h2u1_sub : 1 ≤ u_c → 2 * (u_c - 1) + 1 = 2 * u_c - 1 := by intro _; omega
  have h2u3_sub : 1 ≤ u_c → 2 * (u_c - 1) + 3 = 2 * u_c + 1 := by intro _; omega
  have hta1_id : 1 ≤ t_a → (t_a - 1) + 1 = t_a := Nat.sub_add_cancel
  have hta2_id : 1 ≤ t_a → (t_a - 1) + 2 = t_a + 1 := by intro _; omega
  have h2ta1_sub : 1 ≤ t_a → 2 * (t_a - 1) + 1 = 2 * t_a - 1 := by intro _; omega
  have h2ta3_sub : 1 ≤ t_a → 2 * (t_a - 1) + 3 = 2 * t_a + 1 := by intro _; omega
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formII := h_317.1.2.2
  clear h_317
  have h_326 := three_layer_adjacent_form_one_and_complete_resonant_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_adj_formI := h_326.1.1
  clear h_326
  have h_327 := three_layer_form_one_mod_six_dichotomy_and_twelvefold_resonant_window_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mod6 := h_327.1.1
  clear h_327
  have h_331 := three_layer_divisor_global_remainder_absorption_and_triple_congruence_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_331_b := h_331.1.1
  have h_331_d := h_331.1.2
  clear h_331
  have h_332 := three_layer_cross_domain_complementary_orthogonality_and_divisor_gcd_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_Gtot_bd := h_332.1.1.2.2
  clear h_332
  have h_334 := three_layer_resonant_window_divisor_reduction_and_cross_domain_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_334_pr := h_334.1.2.1
  have h_334_fl := h_334.1.2.2
  clear h_334
  have h_335 := three_layer_primal_floor_dual_domain_triple_reductions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_335_p := h_335.1.2.1
  have h_335_q := h_335.1.2.2
  clear h_335
  have h_342 := three_layer_complementary_triple_reductions_and_window_projections_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_342_q1 := h_342.1.2.1.1
  have h_342_2q1 := h_342.1.2.1.2
  have h_342_p1 := h_342.1.2.2.1
  have h_342_2p1 := h_342.1.2.2.2
  clear h_342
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
  have h_gcd_dvd_mod : ∀ X N M : ℕ, M ∣ N → Nat.gcd X M = Nat.gcd (Nat.gcd X N) M := by
    intro X N M hMN
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left X M) (dvd_trans (Nat.gcd_dvd_right X M) hMN))
        (Nat.gcd_dvd_right X M)
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ M) (Nat.gcd_dvd_left X N))
        (Nat.gcd_dvd_right _ M)
  have h_coincide : ∀ A B N₁ N₂ T M : ℕ, M ∣ N₁ → M ∣ N₂ →
      Nat.gcd A N₁ = Nat.gcd T N₁ → Nat.gcd B N₂ = Nat.gcd T N₂ →
      Nat.gcd (Nat.gcd A B) M = Nat.gcd T M := by
    intro A B N₁ N₂ T M hM1 hM2 hA hB
    rw [h_gcd_3 A B M,
        h_gcd_dvd_mod A N₁ M hM1, hA, ← h_gcd_dvd_mod T N₁ M hM1,
        h_gcd_dvd_mod B N₂ M hM2, hB, ← h_gcd_dvd_mod T N₂ M hM2,
        Nat.gcd_self]
  have h_adj_collapse : ∀ A B N₁ N₂ x G : ℕ, G ∣ N₁ → G ∣ N₂ →
      Nat.gcd A N₁ = Nat.gcd (x * (x + 1) * (2 * x + 1)) N₁ →
      Nat.gcd B N₂ = Nat.gcd ((x + 1) * (x + 2) * (2 * x + 3)) N₂ →
      Nat.gcd (Nat.gcd A B) G = Nat.gcd ((x + 1) * Nat.gcd (x * (2 * x + 1)) 6) G ∧
      Nat.gcd (Nat.gcd B A) G = Nat.gcd ((x + 1) * Nat.gcd (x * (2 * x + 1)) 6) G := by
    intro A B N₁ N₂ x G hG1 hG2 hA hB
    have h1 : Nat.gcd (Nat.gcd A B) G = Nat.gcd ((x + 1) * Nat.gcd (x * (2 * x + 1)) 6) G := by
      rw [h_gcd_3 A B G,
          h_gcd_dvd_mod A N₁ G hG1, hA, ← h_gcd_dvd_mod _ N₁ G hG1,
          h_gcd_dvd_mod B N₂ G hG2, hB, ← h_gcd_dvd_mod _ N₂ G hG2,
          ← h_gcd_3 _ _ G, (h_adj_formI x).2.2.2]
    exact ⟨h1, by rw [Nat.gcd_comm B A]; exact h1⟩
  -- 1. Complementary doubled-diagonal (G₂₂' = gcd(2p + 1, 2q - 1)) two-half coincidence
  have h_WUbar_22' :
      Nat.gcd W_Ubar G₂₂' = Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) G₂₂' ∧
      Nat.gcd W_Ubar G₂₂' = Nat.gcd (tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 3) G₂₂' := by
    have h1 := h_coincide Q_Ubar S_Ubar (2 * q - 1) (2 * p + 1) _ G₂₂'
      (Nat.gcd_dvd_right (2 * p + 1) (2 * q - 1)) (Nat.gcd_dvd_left (2 * p + 1) (2 * q - 1))
      h_342_2q1.1 h_342_2p1.1
    have hf := (h_formII (tbar_a + 1) G₂₂' htbar1_pos).1
    rw [h2tbar1_eq, h2tbar3_eq] at hf
    exact ⟨h1, h1.trans hf⟩
  have h_WWbar_22' : 1 ≤ k_c →
      Nat.gcd W_Wbar G₂₂' = Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) G₂₂' ∧
      Nat.gcd W_Wbar G₂₂' = Nat.gcd (r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 3) G₂₂' := by
    intro hkc
    have h1 := h_coincide Q_Wbar S_Wbar (2 * p + 1) (2 * q - 1) _ G₂₂'
      (Nat.gcd_dvd_left (2 * p + 1) (2 * q - 1)) (Nat.gcd_dvd_right (2 * p + 1) (2 * q - 1))
      (h_342_2p1.2.2.1 hkc) h_342_2q1.2.1
    have hf := (h_formII (r_c + 1) G₂₂' hr1_pos).1
    rw [h2r1_eq, h2r3_eq] at hf
    exact ⟨h1, h1.trans hf⟩
  have h_WW_22' : 1 ≤ u_c →
      Nat.gcd W_W G₂₂' = Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) G₂₂' ∧
      Nat.gcd W_W G₂₂' = Nat.gcd u_c G₂₂' * Nat.gcd (2 * u_c - 1) G₂₂' * Nat.gcd (2 * u_c + 1) G₂₂' := by
    intro hu
    have h1 := h_coincide Q_W S_W (2 * p + 1) (2 * q - 1) _ G₂₂'
      (Nat.gcd_dvd_left (2 * p + 1) (2 * q - 1)) (Nat.gcd_dvd_right (2 * p + 1) (2 * q - 1))
      (h_342_2p1.2.1 hu) (h_342_2q1.2.2.1 hu)
    exact ⟨h1, h1.trans (h_formII u_c G₂₂' hu).1⟩
  have h_WU_22' : 1 ≤ t_a →
      Nat.gcd W_U G₂₂' = Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) G₂₂' ∧
      Nat.gcd W_U G₂₂' = Nat.gcd t_a G₂₂' * Nat.gcd (2 * t_a - 1) G₂₂' * Nat.gcd (2 * t_a + 1) G₂₂' := by
    intro hta
    have h1 := h_coincide Q_U S_U (2 * q - 1) (2 * p + 1) _ G₂₂'
      (Nat.gcd_dvd_right (2 * p + 1) (2 * q - 1)) (Nat.gcd_dvd_left (2 * p + 1) (2 * q - 1))
      (h_342_2q1.2.2.2 hta) (h_342_2p1.2.2.2 hta)
    exact ⟨h1, h1.trans (h_formII t_a G₂₂' hta).1⟩
  -- 2. Complementary anti-diagonal (G₀₁' and G₁₀') adjacent Form I collapse
  have h_WUbar_01'_10' :
      (Nat.gcd W_Ubar G₀₁' = Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6) G₀₁' ∧
       Nat.gcd W_Ubar G₀₁' =
         Nat.gcd (tbar_a + 1) G₀₁' * Nat.gcd tbar_a (Nat.gcd 6 G₀₁') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₀₁')) ∧
      (Nat.gcd W_Ubar G₁₀' = Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6) G₁₀' ∧
       Nat.gcd W_Ubar G₁₀' =
         Nat.gcd (tbar_a + 1) G₁₀' * Nat.gcd tbar_a (Nat.gcd 6 G₁₀') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₁₀')) := by
    have h01 := (h_adj_collapse S_Ubar Q_Ubar p (q - 1) tbar_a G₀₁'
      (Nat.gcd_dvd_left p (q - 1)) (Nat.gcd_dvd_right p (q - 1))
      h_335_p.1.2 h_342_q1.1).2
    have h10 := (h_adj_collapse Q_Ubar S_Ubar q (p + 1) tbar_a G₁₀'
      (Nat.gcd_dvd_right (p + 1) q) (Nat.gcd_dvd_left (p + 1) q)
      h_335_q.1.2 h_342_p1.1).1
    exact ⟨⟨h01, h01.trans (h_mod6 tbar_a G₀₁').2.2.2⟩, ⟨h10, h10.trans (h_mod6 tbar_a G₁₀').2.2.2⟩⟩
  have h_WWbar_01'_10' : 1 ≤ k_c →
      (Nat.gcd W_Wbar G₀₁' = Nat.gcd ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6) G₀₁' ∧
       Nat.gcd W_Wbar G₀₁' =
         Nat.gcd (r_c + 1) G₀₁' * Nat.gcd r_c (Nat.gcd 6 G₀₁') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₀₁')) ∧
      (Nat.gcd W_Wbar G₁₀' = Nat.gcd ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6) G₁₀' ∧
       Nat.gcd W_Wbar G₁₀' =
         Nat.gcd (r_c + 1) G₁₀' * Nat.gcd r_c (Nat.gcd 6 G₁₀') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₁₀')) := by
    intro hkc
    have h01 := (h_adj_collapse Q_Wbar S_Wbar p (q - 1) r_c G₀₁'
      (Nat.gcd_dvd_left p (q - 1)) (Nat.gcd_dvd_right p (q - 1))
      (h_335_p.2.2 hkc) h_342_q1.2.1).1
    have h10 := (h_adj_collapse S_Wbar Q_Wbar q (p + 1) r_c G₁₀'
      (Nat.gcd_dvd_right (p + 1) q) (Nat.gcd_dvd_left (p + 1) q)
      h_335_q.2.2 (h_342_p1.2.2.1 hkc)).2
    exact ⟨⟨h01, h01.trans (h_mod6 r_c G₀₁').2.2.2⟩, ⟨h10, h10.trans (h_mod6 r_c G₁₀').2.2.2⟩⟩
  have h_WW_01'_10' : 1 ≤ u_c →
      (Nat.gcd W_W G₀₁' = Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6) G₀₁' ∧
       Nat.gcd W_W G₀₁' =
         Nat.gcd u_c G₀₁' * Nat.gcd (u_c - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₀₁')) ∧
      (Nat.gcd W_W G₁₀' = Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6) G₁₀' ∧
       Nat.gcd W_W G₁₀' =
         Nat.gcd u_c G₁₀' * Nat.gcd (u_c - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₁₀')) := by
    intro hu
    have h01_1 : Nat.gcd W_W G₀₁' = Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6) G₀₁' := by
      have h := (h_adj_collapse S_W Q_W (q - 1) p (u_c - 1) G₀₁'
        (Nat.gcd_dvd_right p (q - 1)) (Nat.gcd_dvd_left p (q - 1))
        (by rw [hu1_id hu, h2u1_sub hu]; exact h_342_q1.2.2.1 hu)
        (by rw [hu1_id hu, hu2_id hu, h2u3_sub hu]; exact h_335_p.2.1)).2
      rwa [hu1_id hu, h2u1_sub hu] at h
    have hm01 := (h_mod6 (u_c - 1) G₀₁').2.2.2
    rw [hu1_id hu, h2u1_sub hu] at hm01
    have h10_1 : Nat.gcd W_W G₁₀' = Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6) G₁₀' := by
      have h := (h_adj_collapse Q_W S_W (p + 1) q (u_c - 1) G₁₀'
        (Nat.gcd_dvd_left (p + 1) q) (Nat.gcd_dvd_right (p + 1) q)
        (by rw [hu1_id hu, h2u1_sub hu]; exact h_342_p1.2.1 hu)
        (by rw [hu1_id hu, hu2_id hu, h2u3_sub hu]; exact h_335_q.2.1)).1
      rwa [hu1_id hu, h2u1_sub hu] at h
    have hm10 := (h_mod6 (u_c - 1) G₁₀').2.2.2
    rw [hu1_id hu, h2u1_sub hu] at hm10
    exact ⟨⟨h01_1, h01_1.trans hm01⟩, ⟨h10_1, h10_1.trans hm10⟩⟩
  have h_WU_01'_10' : 1 ≤ t_a →
      (Nat.gcd W_U G₀₁' = Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6) G₀₁' ∧
       Nat.gcd W_U G₀₁' =
         Nat.gcd t_a G₀₁' * Nat.gcd (t_a - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₀₁')) ∧
      (Nat.gcd W_U G₁₀' = Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6) G₁₀' ∧
       Nat.gcd W_U G₁₀' =
         Nat.gcd t_a G₁₀' * Nat.gcd (t_a - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₁₀')) := by
    intro hta
    have h01_1 : Nat.gcd W_U G₀₁' = Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6) G₀₁' := by
      have h := (h_adj_collapse Q_U S_U (q - 1) p (t_a - 1) G₀₁'
        (Nat.gcd_dvd_right p (q - 1)) (Nat.gcd_dvd_left p (q - 1))
        (by rw [hta1_id hta, h2ta1_sub hta]; exact h_342_q1.2.2.2 hta)
        (by rw [hta1_id hta, hta2_id hta, h2ta3_sub hta]; exact h_335_p.1.1)).1
      rwa [hta1_id hta, h2ta1_sub hta] at h
    have hm01 := (h_mod6 (t_a - 1) G₀₁').2.2.2
    rw [hta1_id hta, h2ta1_sub hta] at hm01
    have h10_1 : Nat.gcd W_U G₁₀' = Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6) G₁₀' := by
      have h := (h_adj_collapse S_U Q_U (p + 1) q (t_a - 1) G₁₀'
        (Nat.gcd_dvd_left (p + 1) q) (Nat.gcd_dvd_right (p + 1) q)
        (by rw [hta1_id hta, h2ta1_sub hta]; exact h_342_p1.2.2.2 hta)
        (by rw [hta1_id hta, hta2_id hta, h2ta3_sub hta]; exact h_335_q.1.1)).2
      rwa [hta1_id hta, h2ta1_sub hta] at h
    have hm10 := (h_mod6 (t_a - 1) G₁₀').2.2.2
    rw [hta1_id hta, h2ta1_sub hta] at hm10
    exact ⟨⟨h01_1, h01_1.trans hm01⟩, ⟨h10_1, h10_1.trans hm10⟩⟩
  -- 3. Exact divisor-G_tot factorization and complete absorption
  have h_WU_b_tot : Nat.gcd W_U b = Nat.gcd b G_tot * Nat.gcd b (2 * q + 1) :=
    h_334_pr.1.2.2.trans h_331_b.2.2.2.2.2.2.2
  have h_bGtot_dvd_WUb : Nat.gcd b G_tot ∣ Nat.gcd W_U b := by
    rw [h_WU_b_tot]; exact dvd_mul_right (Nat.gcd b G_tot) (Nat.gcd b (2 * q + 1))
  have h_bGtot_dvd_WU : Nat.gcd b G_tot ∣ W_U :=
    dvd_trans h_bGtot_dvd_WUb (Nat.gcd_dvd_left W_U b)
  have h_WU_bGtot_1 : Nat.gcd W_U (Nat.gcd b G_tot) = Nat.gcd b G_tot :=
    Nat.gcd_eq_right h_bGtot_dvd_WU
  have h_WU_bGtot_2 : Nat.gcd W_U (Nat.gcd b G_tot) = Nat.gcd b (q * (q + 1)) :=
    h_WU_bGtot_1.trans h_331_b.2.2.2.2.1.2
  have h_WW_d_tot : Nat.gcd W_W d = Nat.gcd d G_tot * Nat.gcd (2 * p - 1) d :=
    h_334_fl.1.2.2.trans h_331_d.2.2.2.2.2.2.2
  have h_dGtot_dvd_WWd : Nat.gcd d G_tot ∣ Nat.gcd W_W d := by
    rw [h_WW_d_tot]; exact dvd_mul_right (Nat.gcd d G_tot) (Nat.gcd (2 * p - 1) d)
  have h_dGtot_dvd_WW : Nat.gcd d G_tot ∣ W_W :=
    dvd_trans h_dGtot_dvd_WWd (Nat.gcd_dvd_left W_W d)
  have h_WW_dGtot_1 : Nat.gcd W_W (Nat.gcd d G_tot) = Nat.gcd d G_tot :=
    Nat.gcd_eq_right h_dGtot_dvd_WW
  have h_WW_dGtot_2 : Nat.gcd W_W (Nat.gcd d G_tot) = Nat.gcd (p * (p - 1)) d :=
    h_WW_dGtot_1.trans h_331_d.2.2.2.2.1.2
  exact ⟨⟨⟨h_WUbar_22', h_WWbar_22', h_WW_22', h_WU_22'⟩,
          ⟨h_WUbar_01'_10', h_WWbar_01'_10', h_WW_01'_10', h_WU_01'_10'⟩⟩,
         ⟨⟨h_WU_b_tot, h_bGtot_dvd_WU, h_WU_bGtot_1, h_WU_bGtot_2⟩,
          ⟨h_WW_d_tot, h_dGtot_dvd_WW, h_WW_dGtot_1, h_WW_dGtot_2⟩,
          h_Gtot_bd⟩⟩

/-- **Three-Layer Complementary Quartet Coprimality and Resonant-Window $G_{\text{tot}}'$
Absorption Theorem (Theorem 346)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Complementary Global Quartet $(G_{00}, G_{01}', G_{10}', G_{22}')$ Pairwise Coprimality and
   Universal Four-Fold Multiplicative Decomposition**:
   - The four global GCDs $G_{00} = \gcd(p, q)$, $G_{01}' = \gcd(p, q - 1)$,
     $G_{10}' = \gcd(p + 1, q)$, and $G_{22}' = \gcd(2p + 1, 2q - 1)$ are pairwise coprime,
   - For all $X \in \mathbb{N}$,
     $\gcd(X, G_{\text{tot}}') = \gcd(X, G_{00}) \cdot \gcd(X, G_{01}') \cdot \gcd(X, G_{10}') \cdot \gcd(X, G_{22}')$,
   - $G_{\text{tot}}' \mid p(p + 1)(2p + 1)$, $G_{\text{tot}}' \mid q(q - 1)(2q - 1)$, and
     $G_{\text{tot}}' \mid \gcd(p(p + 1)(2p + 1), q(q - 1)(2q - 1))$.
2. **Exact Divisor-$G_{\text{tot}}'$ Absorption for $b \mid p$ and $d \mid q$, and Complete
   Complementary Resonant-Window Absorption**:
   - $\gcd(b, G_{00}) = \gcd(b, q)$, $\gcd(b, G_{01}') = \gcd(b, q - 1)$,
     $\operatorname{Coprime}(b, G_{10}')$, $\operatorname{Coprime}(b, G_{22}')$,
   - $\gcd(b, G_{\text{tot}}') = \gcd(\bar{t}_a, b) \cdot \gcd(\bar{t}_a + 1, b)
     = \gcd(b, q) \cdot \gcd(b, q - 1) = \gcd(b, q(q - 1))$,
   - $\gcd(W_{\bar{U}}, b) = \gcd(b, G_{\text{tot}}') \cdot \gcd(b, 2q - 1)$,
     $\gcd(b, G_{\text{tot}}') \mid W_{\bar{U}}$, and
     $\gcd(W_{\bar{U}}, \gcd(b, G_{\text{tot}}')) = \gcd(b, G_{\text{tot}}') = \gcd(b, q(q - 1))$,
   - $\gcd(d, G_{00}) = \gcd(p, d)$, $\gcd(d, G_{10}') = \gcd(p + 1, d)$,
     $\operatorname{Coprime}(d, G_{01}')$, $\operatorname{Coprime}(d, G_{22}')$,
   - $\gcd(d, G_{\text{tot}}') = \gcd(r_c, d) \cdot \gcd(r_c + 1, d)
     = \gcd(p, d) \cdot \gcd(p + 1, d) = \gcd(p(p + 1), d)$,
   - $\gcd(W_{\bar{W}}, d) = \gcd(d, G_{\text{tot}}') \cdot \gcd(2p + 1, d)$,
     $\gcd(d, G_{\text{tot}}') \mid W_{\bar{W}}$, and
     $\gcd(W_{\bar{W}}, \gcd(d, G_{\text{tot}}')) = \gcd(d, G_{\text{tot}}') = \gcd(p(p + 1), d)$,
   - $\gcd(\gcd(b, G_{\text{tot}}'), \gcd(d, G_{\text{tot}}')) = \gcd(b, d)$.
3. **Four-Layer Multiplicative $G_{\text{tot}}'$ Decompositions of All Four Resonant Windows**:
   For each $W \in \{W_U, W_{\bar{U}}, W_W, W_{\bar{W}}\}$,
   $\gcd(W, G_{\text{tot}}') = \gcd(W, G_{00}) \cdot \gcd(W, G_{01}') \cdot \gcd(W, G_{10}') \cdot \gcd(W, G_{22}')$,
   with explicit pure-remainder 4-layer product formulas across $G_{00}, G_{01}', G_{10}', G_{22}'$. -/
theorem three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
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
    let G₀₁' := Nat.gcd p (q - 1)
    let G₁₀' := Nat.gcd (p + 1) q
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let G_tot' := G₀₀ * G₀₁' * G₁₀' * G₂₂'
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
    -- 1. Complementary global quartet pairwise coprimality and universal 4-fold multiplicative decomposition
    (((Nat.Coprime G₀₀ G₀₁' ∧ Nat.Coprime G₀₀ G₁₀' ∧ Nat.Coprime G₀₀ G₂₂') ∧
      (Nat.Coprime G₀₁' G₁₀' ∧ Nat.Coprime G₀₁' G₂₂' ∧ Nat.Coprime G₁₀' G₂₂')) ∧
     (∀ X : ℕ, Nat.gcd X G_tot' = Nat.gcd X G₀₀ * Nat.gcd X G₀₁' * Nat.gcd X G₁₀' * Nat.gcd X G₂₂') ∧
     (G_tot' ∣ p * (p + 1) * (2 * p + 1) ∧
      G_tot' ∣ q * (q - 1) * (2 * q - 1) ∧
      G_tot' ∣ Nat.gcd (p * (p + 1) * (2 * p + 1)) (q * (q - 1) * (2 * q - 1)))) ∧
    -- 2. Exact divisor-G_tot' absorption for b ∣ p and d ∣ q, and complementary window absorption
    ((((Nat.gcd b G₀₀ = Nat.gcd b q ∧ Nat.gcd b G₀₁' = Nat.gcd b (q - 1) ∧
        Nat.Coprime b G₁₀' ∧ Nat.Coprime b G₂₂') ∧
       (Nat.gcd b G_tot' = Nat.gcd tbar_a b * Nat.gcd (tbar_a + 1) b ∧
        Nat.gcd b G_tot' = Nat.gcd b q * Nat.gcd b (q - 1) ∧
        Nat.gcd b G_tot' = Nat.gcd b (q * (q - 1))) ∧
       (Nat.gcd W_Ubar b = Nat.gcd b G_tot' * Nat.gcd b (2 * q - 1) ∧
        Nat.gcd b G_tot' ∣ W_Ubar ∧
        Nat.gcd W_Ubar (Nat.gcd b G_tot') = Nat.gcd b G_tot' ∧
        Nat.gcd W_Ubar (Nat.gcd b G_tot') = Nat.gcd b (q * (q - 1)))) ∧
      ((Nat.gcd d G₀₀ = Nat.gcd p d ∧ Nat.gcd d G₁₀' = Nat.gcd (p + 1) d ∧
        Nat.Coprime d G₀₁' ∧ Nat.Coprime d G₂₂') ∧
       (Nat.gcd d G_tot' = Nat.gcd r_c d * Nat.gcd (r_c + 1) d ∧
        Nat.gcd d G_tot' = Nat.gcd p d * Nat.gcd (p + 1) d ∧
        Nat.gcd d G_tot' = Nat.gcd (p * (p + 1)) d) ∧
       (Nat.gcd W_Wbar d = Nat.gcd d G_tot' * Nat.gcd (2 * p + 1) d ∧
        Nat.gcd d G_tot' ∣ W_Wbar ∧
        Nat.gcd W_Wbar (Nat.gcd d G_tot') = Nat.gcd d G_tot' ∧
        Nat.gcd W_Wbar (Nat.gcd d G_tot') = Nat.gcd (p * (p + 1)) d)) ∧
      Nat.gcd (Nat.gcd b G_tot') (Nat.gcd d G_tot') = Nat.gcd b d) ∧
     -- 3. Four-layer multiplicative G_tot' decompositions of all 4 resonant windows
     ((Nat.gcd W_Ubar G_tot' =
         Nat.gcd W_Ubar G₀₀ * Nat.gcd W_Ubar G₀₁' * Nat.gcd W_Ubar G₁₀' * Nat.gcd W_Ubar G₂₂' ∧
       Nat.gcd W_Wbar G_tot' =
         Nat.gcd W_Wbar G₀₀ * Nat.gcd W_Wbar G₀₁' * Nat.gcd W_Wbar G₁₀' * Nat.gcd W_Wbar G₂₂' ∧
       Nat.gcd W_W G_tot' =
         Nat.gcd W_W G₀₀ * Nat.gcd W_W G₀₁' * Nat.gcd W_W G₁₀' * Nat.gcd W_W G₂₂' ∧
       Nat.gcd W_U G_tot' =
         Nat.gcd W_U G₀₀ * Nat.gcd W_U G₀₁' * Nat.gcd W_U G₁₀' * Nat.gcd W_U G₂₂') ∧
      (Nat.gcd W_Ubar G_tot' =
         Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) G₀₀ *
         Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6) G₀₁' *
         Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6) G₁₀' *
         Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) G₂₂' ∧
       (1 ≤ k_c →
        Nat.gcd W_Wbar G_tot' =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) G₀₀ *
          Nat.gcd ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6) G₀₁' *
          Nat.gcd ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6) G₁₀' *
          Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) G₂₂') ∧
       (1 ≤ u_c →
        Nat.gcd W_W G_tot' =
          Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) G₀₀ *
          Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6) G₀₁' *
          Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6) G₁₀' *
          Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) G₂₂') ∧
       (1 ≤ t_a →
        Nat.gcd W_U G_tot' =
          Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) G₀₀ *
          Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6) G₀₁' *
          Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6) G₁₀' *
          Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) G₂₂')))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁' G₁₀' G₂₂' G_tot'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have hq_pos : 1 ≤ q := by
    have hbqa : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
    omega
  have hq1_add : (q - 1) + 1 = q := by omega
  have h2q1_add : (2 * q - 1) + 1 = 2 * q := by omega
  have h_341 := three_layer_complementary_window_divisor_congruences_and_fourfold_cross_domain_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_341_b := h_341.1.1
  have h_341_d := h_341.1.2
  clear h_341
  have h_344 := three_layer_resonant_window_four_layer_global_tot_decomposition_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_344_G00 := h_344.1.1.1
  clear h_344
  have h_345 := three_layer_complementary_global_cross_domain_decomposition_and_divisor_tot_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_345_22' := h_345.1.1
  have h_345_01'_10' := h_345.1.2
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
  -- 1. Complementary global quartet pairwise coprimality
  have hc_q1_q : Nat.Coprime (q - 1) q := by
    rw [← hq1_add]
    exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (q - 1))
  have hc_q_q1 : Nat.Coprime q (q - 1) := hc_q1_q.symm
  have hc_p_p1 : Nat.Coprime p (p + 1) :=
    (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right p)
  have hc_p_2p1 : Nat.Coprime p (2 * p + 1) := by
    rw [show 2 * p + 1 = 1 + 2 * p by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right p
  have hc_2q1_q : Nat.Coprime (2 * q - 1) q := by
    rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd (2 * q - 1) q ∣ 2 * q - 1 := Nat.gcd_dvd_left (2 * q - 1) q
    have h2 : Nat.gcd (2 * q - 1) q ∣ (2 * q - 1) + 1 := by
      rw [h2q1_add]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right (2 * q - 1) q) 2
    exact (Nat.dvd_add_right h1).mp h2
  have hc_q_2q1 : Nat.Coprime q (2 * q - 1) := hc_2q1_q.symm
  have hc_00_01' : Nat.Coprime G₀₀ G₀₁' :=
    (hc_q_q1.coprime_dvd_left (Nat.gcd_dvd_right p q)).coprime_dvd_right (Nat.gcd_dvd_right p (q - 1))
  have hc_00_10' : Nat.Coprime G₀₀ G₁₀' :=
    (hc_p_p1.coprime_dvd_left (Nat.gcd_dvd_left p q)).coprime_dvd_right (Nat.gcd_dvd_left (p + 1) q)
  have hc_00_22' : Nat.Coprime G₀₀ G₂₂' :=
    (hc_p_2p1.coprime_dvd_left (Nat.gcd_dvd_left p q)).coprime_dvd_right (Nat.gcd_dvd_left (2 * p + 1) (2 * q - 1))
  have hc_01'_10' : Nat.Coprime G₀₁' G₁₀' :=
    (hc_p_p1.coprime_dvd_left (Nat.gcd_dvd_left p (q - 1))).coprime_dvd_right (Nat.gcd_dvd_left (p + 1) q)
  have hc_01'_22' : Nat.Coprime G₀₁' G₂₂' :=
    (hc_p_2p1.coprime_dvd_left (Nat.gcd_dvd_left p (q - 1))).coprime_dvd_right (Nat.gcd_dvd_left (2 * p + 1) (2 * q - 1))
  have hc_10'_22' : Nat.Coprime G₁₀' G₂₂' :=
    (hc_q_2q1.coprime_dvd_left (Nat.gcd_dvd_right (p + 1) q)).coprime_dvd_right (Nat.gcd_dvd_right (2 * p + 1) (2 * q - 1))
  have hc_0001'_10' : Nat.Coprime (G₀₀ * G₀₁') G₁₀' := hc_00_10'.mul_left hc_01'_10'
  have hc_0001'10'_22' : Nat.Coprime (G₀₀ * G₀₁' * G₁₀') G₂₂' :=
    (hc_00_22'.mul_left hc_01'_22').mul_left hc_10'_22'
  have h_mul4' : ∀ X : ℕ,
      Nat.gcd X G_tot' = Nat.gcd X G₀₀ * Nat.gcd X G₀₁' * Nat.gcd X G₁₀' * Nat.gcd X G₂₂' := by
    intro X
    dsimp only [G_tot']
    rw [h_gcd_mul_right X (G₀₀ * G₀₁' * G₁₀') G₂₂' hc_0001'10'_22',
        h_gcd_mul_right X (G₀₀ * G₀₁') G₁₀' hc_0001'_10',
        h_gcd_mul_right X G₀₀ G₀₁' hc_00_01']
  have h_Gtot'_dvd_p : G_tot' ∣ p * (p + 1) * (2 * p + 1) := by
    have h00 : G₀₀ ∣ p * (p + 1) * (2 * p + 1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left p q) (p + 1)) (2 * p + 1)
    have h01' : G₀₁' ∣ p * (p + 1) * (2 * p + 1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left p (q - 1)) (p + 1)) (2 * p + 1)
    have h10' : G₁₀' ∣ p * (p + 1) * (2 * p + 1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left (p + 1) q) p) (2 * p + 1)
    have h22' : G₂₂' ∣ p * (p + 1) * (2 * p + 1) :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left (2 * p + 1) (2 * q - 1)) (p * (p + 1))
    exact hc_0001'10'_22'.mul_dvd_of_dvd_of_dvd
      (hc_0001'_10'.mul_dvd_of_dvd_of_dvd (hc_00_01'.mul_dvd_of_dvd_of_dvd h00 h01') h10') h22'
  have h_Gtot'_dvd_q : G_tot' ∣ q * (q - 1) * (2 * q - 1) := by
    have h00 : G₀₀ ∣ q * (q - 1) * (2 * q - 1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right p q) (q - 1)) (2 * q - 1)
    have h01' : G₀₁' ∣ q * (q - 1) * (2 * q - 1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right p (q - 1)) q) (2 * q - 1)
    have h10' : G₁₀' ∣ q * (q - 1) * (2 * q - 1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (p + 1) q) (q - 1)) (2 * q - 1)
    have h22' : G₂₂' ∣ q * (q - 1) * (2 * q - 1) :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right (2 * p + 1) (2 * q - 1)) (q * (q - 1))
    exact hc_0001'10'_22'.mul_dvd_of_dvd_of_dvd
      (hc_0001'_10'.mul_dvd_of_dvd_of_dvd (hc_00_01'.mul_dvd_of_dvd_of_dvd h00 h01') h10') h22'
  have h_Gtot'_dvd_gcd : G_tot' ∣ Nat.gcd (p * (p + 1) * (2 * p + 1)) (q * (q - 1) * (2 * q - 1)) :=
    Nat.dvd_gcd h_Gtot'_dvd_p h_Gtot'_dvd_q
  -- 2. Exact divisor-G_tot' absorption for b ∣ p and d ∣ q
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have h_gcd_bp : Nat.gcd b p = b := Nat.gcd_eq_left hb_dvd_p
  have h_b_G00 : Nat.gcd b G₀₀ = Nat.gcd b q := by
    rw [← Nat.gcd_assoc b p q, h_gcd_bp]
  have h_b_G01' : Nat.gcd b G₀₁' = Nat.gcd b (q - 1) := by
    rw [← Nat.gcd_assoc b p (q - 1), h_gcd_bp]
  have hc_b_G10' : Nat.Coprime b G₁₀' :=
    (hc_p_p1.coprime_dvd_left hb_dvd_p).coprime_dvd_right (Nat.gcd_dvd_left (p + 1) q)
  have hc_b_G22' : Nat.Coprime b G₂₂' :=
    (hc_p_2p1.coprime_dvd_left hb_dvd_p).coprime_dvd_right (Nat.gcd_dvd_left (2 * p + 1) (2 * q - 1))
  have h_b_Gtot'_2 : Nat.gcd b G_tot' = Nat.gcd b q * Nat.gcd b (q - 1) := by
    rw [h_mul4' b, h_b_G00, h_b_G01', hc_b_G10'.gcd_eq_one, mul_one, hc_b_G22'.gcd_eq_one, mul_one]
  have h_b_Gtot'_1 : Nat.gcd b G_tot' = Nat.gcd tbar_a b * Nat.gcd (tbar_a + 1) b := by
    rw [h_b_Gtot'_2, ← h_341_b.1.1, ← h_341_b.1.2.1]
  have h_b_Gtot'_3 : Nat.gcd b G_tot' = Nat.gcd b (q * (q - 1)) := by
    rw [h_b_Gtot'_2, ← h_gcd_mul_right b q (q - 1) hc_q_q1]
  have h_WUbar_b_tot' : Nat.gcd W_Ubar b = Nat.gcd b G_tot' * Nat.gcd b (2 * q - 1) := by
    rw [h_341_b.2.1.2.2, ← h_341_b.2.1.2.1, h_341_b.2.1.1, ← h_b_Gtot'_2]
  have h_bGtot'_dvd_WUbar : Nat.gcd b G_tot' ∣ W_Ubar := by
    have hdvd : Nat.gcd b G_tot' ∣ Nat.gcd W_Ubar b := by
      rw [h_WUbar_b_tot']; exact dvd_mul_right (Nat.gcd b G_tot') (Nat.gcd b (2 * q - 1))
    exact dvd_trans hdvd (Nat.gcd_dvd_left W_Ubar b)
  have h_WUbar_bGtot'_1 : Nat.gcd W_Ubar (Nat.gcd b G_tot') = Nat.gcd b G_tot' :=
    Nat.gcd_eq_right h_bGtot'_dvd_WUbar
  have h_WUbar_bGtot'_2 : Nat.gcd W_Ubar (Nat.gcd b G_tot') = Nat.gcd b (q * (q - 1)) :=
    h_WUbar_bGtot'_1.trans h_b_Gtot'_3
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have h_gcd_qd : Nat.gcd q d = d := Nat.gcd_eq_right hd_dvd_q
  have h_d_G00 : Nat.gcd d G₀₀ = Nat.gcd p d := by
    rw [Nat.gcd_comm d G₀₀, Nat.gcd_assoc p q d, h_gcd_qd]
  have h_d_G10' : Nat.gcd d G₁₀' = Nat.gcd (p + 1) d := by
    rw [Nat.gcd_comm d G₁₀', Nat.gcd_assoc (p + 1) q d, h_gcd_qd]
  have hc_d_G01' : Nat.Coprime d G₀₁' :=
    (hc_q_q1.coprime_dvd_left hd_dvd_q).coprime_dvd_right (Nat.gcd_dvd_right p (q - 1))
  have hc_d_G22' : Nat.Coprime d G₂₂' :=
    (hc_q_2q1.coprime_dvd_left hd_dvd_q).coprime_dvd_right (Nat.gcd_dvd_right (2 * p + 1) (2 * q - 1))
  have h_d_Gtot'_2 : Nat.gcd d G_tot' = Nat.gcd p d * Nat.gcd (p + 1) d := by
    rw [h_mul4' d, h_d_G00, hc_d_G01'.gcd_eq_one, mul_one, h_d_G10', hc_d_G22'.gcd_eq_one, mul_one]
  have h_d_Gtot'_1 : Nat.gcd d G_tot' = Nat.gcd r_c d * Nat.gcd (r_c + 1) d := by
    rw [h_d_Gtot'_2, ← h_341_d.1.1, ← h_341_d.1.2.1]
  have h_d_Gtot'_3 : Nat.gcd d G_tot' = Nat.gcd (p * (p + 1)) d := by
    rw [h_d_Gtot'_2, ← h_gcd_mul_left p (p + 1) d hc_p_p1]
  have h_WWbar_d_tot' : Nat.gcd W_Wbar d = Nat.gcd d G_tot' * Nat.gcd (2 * p + 1) d := by
    rw [h_341_d.2.1.2.2, ← h_341_d.2.1.2.1, h_341_d.2.1.1, ← h_d_Gtot'_2]
  have h_dGtot'_dvd_WWbar : Nat.gcd d G_tot' ∣ W_Wbar := by
    have hdvd : Nat.gcd d G_tot' ∣ Nat.gcd W_Wbar d := by
      rw [h_WWbar_d_tot']; exact dvd_mul_right (Nat.gcd d G_tot') (Nat.gcd (2 * p + 1) d)
    exact dvd_trans hdvd (Nat.gcd_dvd_left W_Wbar d)
  have h_WWbar_dGtot'_1 : Nat.gcd W_Wbar (Nat.gcd d G_tot') = Nat.gcd d G_tot' :=
    Nat.gcd_eq_right h_dGtot'_dvd_WWbar
  have h_WWbar_dGtot'_2 : Nat.gcd W_Wbar (Nat.gcd d G_tot') = Nat.gcd (p * (p + 1)) d :=
    h_WWbar_dGtot'_1.trans h_d_Gtot'_3
  have h_Gtot'_bd : Nat.gcd (Nat.gcd b G_tot') (Nat.gcd d G_tot') = Nat.gcd b d := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left b G_tot'))
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left d G_tot'))
    · have hbd_G00 : Nat.gcd b d ∣ G₀₀ :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left b d) hb_dvd_p)
          (dvd_trans (Nat.gcd_dvd_right b d) hd_dvd_q)
      have hbd_Gtot' : Nat.gcd b d ∣ G_tot' :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hbd_G00 G₀₁') G₁₀') G₂₂'
      exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left b d) hbd_Gtot')
        (Nat.dvd_gcd (Nat.gcd_dvd_right b d) hbd_Gtot')
  -- 3. Four-layer multiplicative G_tot' decompositions of all 4 resonant windows
  have h_WUbar_tot' :
      Nat.gcd W_Ubar G_tot' =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) G₀₀ *
        Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6) G₀₁' *
        Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6) G₁₀' *
        Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) G₂₂' := by
    rw [h_mul4' W_Ubar, h_344_G00.2.1.1, h_345_01'_10'.1.1.1, h_345_01'_10'.1.2.1, h_345_22'.1.1]
  have h_WWbar_tot' : 1 ≤ k_c →
      Nat.gcd W_Wbar G_tot' =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) G₀₀ *
        Nat.gcd ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6) G₀₁' *
        Nat.gcd ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6) G₁₀' *
        Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) G₂₂' := by
    intro hkc
    rw [h_mul4' W_Wbar, (h_344_G00.2.2.2 hkc).1,
        (h_345_01'_10'.2.1 hkc).1.1, (h_345_01'_10'.2.1 hkc).2.1, (h_345_22'.2.1 hkc).1]
  have h_WW_tot' : 1 ≤ u_c →
      Nat.gcd W_W G_tot' =
        Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) G₀₀ *
        Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6) G₀₁' *
        Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6) G₁₀' *
        Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) G₂₂' := by
    intro hu
    rw [h_mul4' W_W, h_344_G00.2.2.1.1,
        (h_345_01'_10'.2.2.1 hu).1.1, (h_345_01'_10'.2.2.1 hu).2.1, (h_345_22'.2.2.1 hu).1]
  have h_WU_tot' : 1 ≤ t_a →
      Nat.gcd W_U G_tot' =
        Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) G₀₀ *
        Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6) G₀₁' *
        Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6) G₁₀' *
        Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) G₂₂' := by
    intro hta
    rw [h_mul4' W_U, h_344_G00.1.1,
        (h_345_01'_10'.2.2.2 hta).1.1, (h_345_01'_10'.2.2.2 hta).2.1, (h_345_22'.2.2.2 hta).1]
  exact ⟨⟨⟨⟨hc_00_01', hc_00_10', hc_00_22'⟩, ⟨hc_01'_10', hc_01'_22', hc_10'_22'⟩⟩,
          h_mul4',
          ⟨h_Gtot'_dvd_p, h_Gtot'_dvd_q, h_Gtot'_dvd_gcd⟩⟩,
         ⟨⟨⟨⟨h_b_G00, h_b_G01', hc_b_G10', hc_b_G22'⟩,
            ⟨h_b_Gtot'_1, h_b_Gtot'_2, h_b_Gtot'_3⟩,
            ⟨h_WUbar_b_tot', h_bGtot'_dvd_WUbar, h_WUbar_bGtot'_1, h_WUbar_bGtot'_2⟩⟩,
           ⟨⟨h_d_G00, h_d_G10', hc_d_G01', hc_d_G22'⟩,
            ⟨h_d_Gtot'_1, h_d_Gtot'_2, h_d_Gtot'_3⟩,
            ⟨h_WWbar_d_tot', h_dGtot'_dvd_WWbar, h_WWbar_dGtot'_1, h_WWbar_dGtot'_2⟩⟩,
           h_Gtot'_bd⟩,
          ⟨⟨h_mul4' W_Ubar, h_mul4' W_Wbar, h_mul4' W_W, h_mul4' W_U⟩,
           ⟨h_WUbar_tot', h_WWbar_tot', h_WW_tot', h_WU_tot'⟩⟩⟩⟩

/-- **Three-Layer Joint Complementary Resonant-Window $G_{\text{tot}}'$ Decomposition and
Cross-Quartet Divisor Collapse Theorem (Theorem 347)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Same-Divisor Cross-Quartet Intersection ($G_{\text{tot}}$ vs. $G_{\text{tot}}'$) and Parity Factor**:
   - $\gcd(\gcd(b, G_{\text{tot}}), \gcd(b, G_{\text{tot}}')) = \gcd(b, q) \cdot \gcd(b, \gcd(q + 1, 2))
     = \gcd(b, G_{00}) \cdot \gcd(b, \gcd(q + 1, 2))$,
   - $\gcd(\gcd(d, G_{\text{tot}}), \gcd(d, G_{\text{tot}}')) = \gcd(p, d) \cdot \gcd(\gcd(p + 1, 2), d)
     = \gcd(d, G_{00}) \cdot \gcd(\gcd(p + 1, 2), d)$.
2. **Complete Fourfold Cross-Quartet and Absorbed Resonant-Window Cross-Domain Collapse to $\gcd(b, d)$**:
   - All four cross-domain pairs between $\{\gcd(b, G_{\text{tot}}), \gcd(b, G_{\text{tot}}')\}$
     and $\{\gcd(d, G_{\text{tot}}), \gcd(d, G_{\text{tot}}')\}$ collapse identically to $\gcd(b, d)$,
   - All four absorbed resonant-window pairs between
     $\{\gcd(W_U, \gcd(b, G_{\text{tot}})), \gcd(W_{\bar{U}}, \gcd(b, G_{\text{tot}}'))\}$ and
     $\{\gcd(W_W, \gcd(d, G_{\text{tot}})), \gcd(W_{\bar{W}}, \gcd(d, G_{\text{tot}}'))\}$
     collapse identically to $\gcd(b, d)$.
3. **Joint Complementary and Cross-Domain Resonant-Window Decompositions across
   $(G_{00}, G_{01}', G_{10}', G_{22}', G_{\text{tot}}')$**:
   - Under $1 \le k_c$, the complementary cross-domain pair $\gcd(W_{\bar{U}}, W_{\bar{W}})$
     decomposes into pure remainders $(\bar{t}_a, r_c)$ across $G_{00}, G_{01}', G_{10}', G_{22}', G_{\text{tot}}'$,
   - Under $1 \le t_a$, the primal complementary pair $\gcd(W_U, W_{\bar{U}})$ decomposes into
     pure remainders $(t_a, \bar{t}_a)$ across $G_{00}, G_{01}', G_{10}', G_{22}', G_{\text{tot}}'$,
   - Under $1 \le k_c$ and $1 \le u_c$, the floor complementary pair $\gcd(W_W, W_{\bar{W}})$
     decomposes into pure remainders $(u_c, r_c)$ across $G_{00}, G_{01}', G_{10}', G_{22}', G_{\text{tot}}'$. -/
theorem three_layer_joint_complementary_window_tot_prime_and_cross_quartet_divisor_collapse_of_lt_Q₃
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
    -- 1. Same-divisor cross-quartet intersection (G_tot vs. G_tot') and parity factor
    (((Nat.gcd (Nat.gcd b G_tot) (Nat.gcd b G_tot') = Nat.gcd b q * Nat.gcd b (Nat.gcd (q + 1) 2) ∧
       Nat.gcd (Nat.gcd b G_tot) (Nat.gcd b G_tot') = Nat.gcd b G₀₀ * Nat.gcd b (Nat.gcd (q + 1) 2)) ∧
      (Nat.gcd (Nat.gcd d G_tot) (Nat.gcd d G_tot') = Nat.gcd p d * Nat.gcd (Nat.gcd (p + 1) 2) d ∧
       Nat.gcd (Nat.gcd d G_tot) (Nat.gcd d G_tot') = Nat.gcd d G₀₀ * Nat.gcd (Nat.gcd (p + 1) 2) d)) ∧
     -- 2. Complete fourfold cross-quartet and absorbed resonant-window cross-domain collapse to gcd(b, d)
     ((Nat.gcd (Nat.gcd b G_tot) (Nat.gcd d G_tot) = Nat.gcd b d ∧
       Nat.gcd (Nat.gcd b G_tot) (Nat.gcd d G_tot') = Nat.gcd b d ∧
       Nat.gcd (Nat.gcd b G_tot') (Nat.gcd d G_tot) = Nat.gcd b d ∧
       Nat.gcd (Nat.gcd b G_tot') (Nat.gcd d G_tot') = Nat.gcd b d) ∧
      (Nat.gcd (Nat.gcd W_U (Nat.gcd b G_tot)) (Nat.gcd W_W (Nat.gcd d G_tot)) = Nat.gcd b d ∧
       Nat.gcd (Nat.gcd W_U (Nat.gcd b G_tot)) (Nat.gcd W_Wbar (Nat.gcd d G_tot')) = Nat.gcd b d ∧
       Nat.gcd (Nat.gcd W_Ubar (Nat.gcd b G_tot')) (Nat.gcd W_W (Nat.gcd d G_tot)) = Nat.gcd b d ∧
       Nat.gcd (Nat.gcd W_Ubar (Nat.gcd b G_tot')) (Nat.gcd W_Wbar (Nat.gcd d G_tot')) = Nat.gcd b d))) ∧
    -- 3. Joint complementary and cross-domain resonant-window decompositions across (G₀₀, G₀₁', G₁₀', G₂₂', G_tot')
    ((1 ≤ k_c →
       Nat.gcd (Nat.gcd W_Ubar W_Wbar) G₀₀ =
         Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ ∧
       Nat.gcd (Nat.gcd W_Ubar W_Wbar) G₀₁' =
         Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
           ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₀₁' ∧
       Nat.gcd (Nat.gcd W_Ubar W_Wbar) G₁₀' =
         Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
           ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₁₀' ∧
       Nat.gcd (Nat.gcd W_Ubar W_Wbar) G₂₂' =
         Nat.gcd (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))
           ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) G₂₂' ∧
       Nat.gcd (Nat.gcd W_Ubar W_Wbar) G_tot' =
         Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ *
         Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
           ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₀₁' *
         Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
           ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₁₀' *
         Nat.gcd (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))
           ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) G₂₂') ∧
     (1 ≤ t_a →
       Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ =
         Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) G₀₀ ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G₀₁' =
         Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
           ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)) G₀₁' ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G₁₀' =
         Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
           ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)) G₁₀' ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G₂₂' =
         Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
           ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))) G₂₂' ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G_tot' =
         Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) G₀₀ *
         Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
           ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)) G₀₁' *
         Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
           ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)) G₁₀' *
         Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
           ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))) G₂₂') ∧
     (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ =
         Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G₀₁' =
         Nat.gcd (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
           ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₀₁' ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G₁₀' =
         Nat.gcd (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
           ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₁₀' ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G₂₂' =
         Nat.gcd (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1))
           ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) G₂₂' ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G_tot' =
         Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ *
         Nat.gcd (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
           ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₀₁' *
         Nat.gcd (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
           ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₁₀' *
         Nat.gcd (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1))
           ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) G₂₂')) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot G₀₁' G₁₀' G₂₂' G_tot'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have hq_pos : 1 ≤ q := by
    have hbqa : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
    omega
  have hp_add2 : (p - 1) + 2 = p + 1 := by omega
  have hq_add2 : (q - 1) + 2 = q + 1 := by omega
  have hp1_add : (p - 1) + 1 = p := by omega
  have hq1_add : (q - 1) + 1 = q := by omega
  have h_331 := three_layer_divisor_global_remainder_absorption_and_triple_congruence_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_331_b := h_331.1.1
  have h_331_d := h_331.1.2
  clear h_331
  have h_344 := three_layer_resonant_window_four_layer_global_tot_decomposition_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_344_G00 := h_344.1.1.1
  clear h_344
  have h_345 := three_layer_complementary_global_cross_domain_decomposition_and_divisor_tot_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_345_22' := h_345.1.1
  have h_345_01'_10' := h_345.1.2
  have h_345_abs := h_345.2
  clear h_345
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul4' := h_346.1.2.1
  have h_346_abs := h_346.2.1
  clear h_346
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
  have h_gcd_common_left : ∀ A B C : ℕ, Nat.Coprime A B → Nat.Coprime A C →
      Nat.gcd (A * B) (A * C) = A * Nat.gcd B C := by
    intro A B C _ _
    exact Nat.gcd_mul_left A B C
  -- 1. Same-divisor cross-quartet intersection (G_tot vs. G_tot') and parity factor
  have h_b_Gtot_eq : Nat.gcd b G_tot = Nat.gcd b q * Nat.gcd b (q + 1) := by
    rw [h_331_b.2.2.2.2.1.1, h_331_b.1.1, h_331_b.2.1.1]
  have h_d_Gtot_eq : Nat.gcd d G_tot = Nat.gcd p d * Nat.gcd (p - 1) d := by
    rw [h_331_d.2.2.2.2.1.1, h_331_d.1.1, h_331_d.2.1.1]
  have h_gcd_q1_qsub1 : Nat.gcd (q + 1) (q - 1) = Nat.gcd (q + 1) 2 := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left (q + 1) (q - 1)) ?_
      have h1 : Nat.gcd (q + 1) (q - 1) ∣ (q - 1) + 2 := by
        rw [hq_add2]; exact Nat.gcd_dvd_left (q + 1) (q - 1)
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right (q + 1) (q - 1))).mp h1
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left (q + 1) 2) ?_
      have h1 : Nat.gcd (q + 1) 2 ∣ (q - 1) + 2 := by
        rw [hq_add2]; exact Nat.gcd_dvd_left (q + 1) 2
      exact (Nat.dvd_add_left (Nat.gcd_dvd_right (q + 1) 2)).mp h1
  have h_gcd_psub1_p1 : Nat.gcd (p - 1) (p + 1) = Nat.gcd (p + 1) 2 := by
    rw [Nat.gcd_comm (p - 1) (p + 1)]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left (p + 1) (p - 1)) ?_
      have h1 : Nat.gcd (p + 1) (p - 1) ∣ (p - 1) + 2 := by
        rw [hp_add2]; exact Nat.gcd_dvd_left (p + 1) (p - 1)
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right (p + 1) (p - 1))).mp h1
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left (p + 1) 2) ?_
      have h1 : Nat.gcd (p + 1) 2 ∣ (p - 1) + 2 := by
        rw [hp_add2]; exact Nat.gcd_dvd_left (p + 1) 2
      exact (Nat.dvd_add_left (Nat.gcd_dvd_right (p + 1) 2)).mp h1
  have h_b_cross_1 :
      Nat.gcd (Nat.gcd b G_tot) (Nat.gcd b G_tot') = Nat.gcd b q * Nat.gcd b (Nat.gcd (q + 1) 2) := by
    rw [h_b_Gtot_eq, h_346_abs.1.2.1.2.1, Nat.gcd_mul_left (Nat.gcd b q)]
    have h_rhs : Nat.gcd (Nat.gcd b (q + 1)) (Nat.gcd b (q - 1)) = Nat.gcd b (Nat.gcd (q + 1) 2) := by
      rw [Nat.gcd_comm b (q + 1), Nat.gcd_comm b (q - 1), ← h_gcd_3 (q + 1) (q - 1) b,
          h_gcd_q1_qsub1, Nat.gcd_comm _ b]
    rw [h_rhs]
  have h_b_cross_2 :
      Nat.gcd (Nat.gcd b G_tot) (Nat.gcd b G_tot') = Nat.gcd b G₀₀ * Nat.gcd b (Nat.gcd (q + 1) 2) := by
    rw [h_b_cross_1, h_331_b.1.2]
  have h_d_cross_1 :
      Nat.gcd (Nat.gcd d G_tot) (Nat.gcd d G_tot') = Nat.gcd p d * Nat.gcd (Nat.gcd (p + 1) 2) d := by
    rw [h_d_Gtot_eq, h_346_abs.2.1.2.1.2.1, Nat.gcd_mul_left (Nat.gcd p d)]
    have h_rhs : Nat.gcd (Nat.gcd (p - 1) d) (Nat.gcd (p + 1) d) = Nat.gcd (Nat.gcd (p + 1) 2) d := by
      rw [← h_gcd_3 (p - 1) (p + 1) d, h_gcd_psub1_p1]
    rw [h_rhs]
  have h_d_cross_2 :
      Nat.gcd (Nat.gcd d G_tot) (Nat.gcd d G_tot') = Nat.gcd d G₀₀ * Nat.gcd (Nat.gcd (p + 1) 2) d := by
    rw [h_d_cross_1, h_331_d.1.2]
  -- 2. Complete fourfold cross-quartet and absorbed resonant-window cross-domain collapse to gcd(b, d)
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have hbd_G00 : Nat.gcd b d ∣ G₀₀ :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left b d) hb_dvd_p)
      (dvd_trans (Nat.gcd_dvd_right b d) hd_dvd_q)
  have hbd_Gtot : Nat.gcd b d ∣ G_tot :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hbd_G00 G₀₁) G₁₀) G₂₂
  have hbd_Gtot' : Nat.gcd b d ∣ G_tot' :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hbd_G00 G₀₁') G₁₀') G₂₂'
  have h_bd_pair : ∀ G_b G_d : ℕ, Nat.gcd b d ∣ G_b → Nat.gcd b d ∣ G_d →
      Nat.gcd (Nat.gcd b G_b) (Nat.gcd d G_d) = Nat.gcd b d := by
    intro G_b G_d hbG hdG
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left b G_b))
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left d G_d))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left b d) hbG)
        (Nat.dvd_gcd (Nat.gcd_dvd_right b d) hdG)
  have h_cq_11 := h_bd_pair G_tot G_tot hbd_Gtot hbd_Gtot
  have h_cq_12 := h_bd_pair G_tot G_tot' hbd_Gtot hbd_Gtot'
  have h_cq_21 := h_bd_pair G_tot' G_tot hbd_Gtot' hbd_Gtot
  have h_cq_22 := h_bd_pair G_tot' G_tot' hbd_Gtot' hbd_Gtot'
  have h_abs_11 : Nat.gcd (Nat.gcd W_U (Nat.gcd b G_tot)) (Nat.gcd W_W (Nat.gcd d G_tot)) = Nat.gcd b d := by
    rw [h_345_abs.1.2.2.1, h_345_abs.2.1.2.2.1, h_cq_11]
  have h_abs_12 : Nat.gcd (Nat.gcd W_U (Nat.gcd b G_tot)) (Nat.gcd W_Wbar (Nat.gcd d G_tot')) = Nat.gcd b d := by
    rw [h_345_abs.1.2.2.1, h_346_abs.2.1.2.2.2.2.1, h_cq_12]
  have h_abs_21 : Nat.gcd (Nat.gcd W_Ubar (Nat.gcd b G_tot')) (Nat.gcd W_W (Nat.gcd d G_tot)) = Nat.gcd b d := by
    rw [h_346_abs.1.2.2.2.2.1, h_345_abs.2.1.2.2.1, h_cq_21]
  have h_abs_22 : Nat.gcd (Nat.gcd W_Ubar (Nat.gcd b G_tot')) (Nat.gcd W_Wbar (Nat.gcd d G_tot')) = Nat.gcd b d := by
    rw [h_346_abs.1.2.2.2.2.1, h_346_abs.2.1.2.2.2.2.1, h_cq_22]
  -- 3. Joint complementary and cross-domain resonant-window decompositions across (G₀₀, G₀₁', G₁₀', G₂₂', G_tot')
  refine ⟨⟨⟨⟨h_b_cross_1, h_b_cross_2⟩, ⟨h_d_cross_1, h_d_cross_2⟩⟩,
           ⟨⟨h_cq_11, h_cq_12, h_cq_21, h_cq_22⟩,
            ⟨h_abs_11, h_abs_12, h_abs_21, h_abs_22⟩⟩⟩,
          ⟨fun hkc => ?_, fun hta => ?_, fun hkc hu => ?_⟩⟩
  · -- 3.1. Complementary cross-domain pair (W_Ubar, W_Wbar) under 1 ≤ k_c
    have h00 := h_gcd_pair W_Ubar W_Wbar _ _ G₀₀ h_344_G00.2.1.1 (h_344_G00.2.2.2 hkc).1
    have h01' := h_gcd_pair W_Ubar W_Wbar _ _ G₀₁' h_345_01'_10'.1.1.1 (h_345_01'_10'.2.1 hkc).1.1
    have h10' := h_gcd_pair W_Ubar W_Wbar _ _ G₁₀' h_345_01'_10'.1.2.1 (h_345_01'_10'.2.1 hkc).2.1
    have h22' := h_gcd_pair W_Ubar W_Wbar _ _ G₂₂' h_345_22'.1.1 (h_345_22'.2.1 hkc).1
    refine ⟨h00, h01', h10', h22', ?_⟩
    rw [h_mul4' (Nat.gcd W_Ubar W_Wbar), h00, h01', h10', h22']
  · -- 3.2. Primal complementary pair (W_U, W_Ubar) under 1 ≤ t_a
    have h00 := h_gcd_pair W_U W_Ubar _ _ G₀₀ h_344_G00.1.1 h_344_G00.2.1.1
    have h01' := h_gcd_pair W_U W_Ubar _ _ G₀₁' (h_345_01'_10'.2.2.2 hta).1.1 h_345_01'_10'.1.1.1
    have h10' := h_gcd_pair W_U W_Ubar _ _ G₁₀' (h_345_01'_10'.2.2.2 hta).2.1 h_345_01'_10'.1.2.1
    have h22' := h_gcd_pair W_U W_Ubar _ _ G₂₂' (h_345_22'.2.2.2 hta).1 h_345_22'.1.1
    refine ⟨h00, h01', h10', h22', ?_⟩
    rw [h_mul4' (Nat.gcd W_U W_Ubar), h00, h01', h10', h22']
  · -- 3.3. Floor complementary pair (W_W, W_Wbar) under 1 ≤ k_c and 1 ≤ u_c
    have h00 := h_gcd_pair W_W W_Wbar _ _ G₀₀ h_344_G00.2.2.1.1 (h_344_G00.2.2.2 hkc).1
    have h01' := h_gcd_pair W_W W_Wbar _ _ G₀₁' (h_345_01'_10'.2.2.1 hu).1.1 (h_345_01'_10'.2.1 hkc).1.1
    have h10' := h_gcd_pair W_W W_Wbar _ _ G₁₀' (h_345_01'_10'.2.2.1 hu).2.1 (h_345_01'_10'.2.1 hkc).2.1
    have h22' := h_gcd_pair W_W W_Wbar _ _ G₂₂' (h_345_22'.2.2.1 hu).1 (h_345_22'.2.1 hkc).1
    refine ⟨h00, h01', h10', h22', ?_⟩
    rw [h_mul4' (Nat.gcd W_W W_Wbar), h00, h01', h10', h22']

/-- **Three-Layer Cross-Domain Resonant-Window $G_{\text{tot}}'$ Decomposition and
Consecutive-Triple Divisor Synthesis Theorem (Theorem 348)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Remaining Cross-Domain Resonant-Window Pairs $(W_{\bar{U}}, W_W)$, $(W_U, W_{\bar{W}})$,
   $(W_U, W_W)$ across $(G_{00}, G_{01}', G_{10}', G_{22}', G_{\text{tot}}')$**:
   - Under $1 \le u_c$, $\gcd(W_{\bar{U}}, W_W)$ decomposes into pure remainders $(\bar{t}_a, u_c)$,
   - Under $1 \le k_c$ and $1 \le t_a$, $\gcd(W_U, W_{\bar{W}})$ decomposes into pure remainders $(t_a, r_c)$,
   - Under $1 \le t_a$ and $1 \le u_c$, $\gcd(W_U, W_W)$ decomposes into pure remainders $(t_a, u_c)$.
2. **Complete Four-Branch Total Resonant-Window GCD $\gcd(\gcd(W_U, W_{\bar{U}}), \gcd(W_W, W_{\bar{W}}))$
   across $(G_{00}, G_{01}', G_{10}', G_{22}', G_{\text{tot}}')$**:
   Under $1 \le k_c$, $1 \le t_a$, and $1 \le u_c$, the simultaneous GCD of all four resonant
   windows across $G_{00}, G_{01}', G_{10}', G_{22}', G_{\text{tot}}'$ decomposes into the 4-branch
   pure remainder GCDs in $(t_a, \bar{t}_a, u_c, r_c)$.
3. **Symmetric Consecutive-Triple $(q - 1)q(q + 1)$ and $(p - 1)p(p + 1)$ Divisor Product and
   Joint Complementary Window Diagonal Absorption**:
   - $\gcd(b, G_{\text{tot}}) \cdot \gcd(b, G_{\text{tot}}')
     = \gcd(b, q)^2 \cdot \gcd(b, q + 1) \cdot \gcd(b, q - 1)
     = \gcd(W_U, \gcd(b, G_{\text{tot}})) \cdot \gcd(W_{\bar{U}}, \gcd(b, G_{\text{tot}}'))$,
   - $\gcd(d, G_{\text{tot}}) \cdot \gcd(d, G_{\text{tot}}')
     = \gcd(p, d)^2 \cdot \gcd(p - 1, d) \cdot \gcd(p + 1, d)
     = \gcd(W_W, \gcd(d, G_{\text{tot}})) \cdot \gcd(W_{\bar{W}}, \gcd(d, G_{\text{tot}}'))$,
   - $\gcd(b, G_{00}) \mid \gcd(W_U, W_{\bar{U}})$ and
     $\gcd(\gcd(W_U, W_{\bar{U}}), \gcd(b, G_{00})) = \gcd(b, G_{00}) = \gcd(b, q)$,
   - $\gcd(d, G_{00}) \mid \gcd(W_W, W_{\bar{W}})$ and
     $\gcd(\gcd(W_W, W_{\bar{W}}), \gcd(d, G_{00})) = \gcd(d, G_{00}) = \gcd(p, d)$,
   - $\gcd(\gcd(\gcd(W_U, W_{\bar{U}}), \gcd(b, G_{00})), \gcd(\gcd(W_W, W_{\bar{W}}), \gcd(d, G_{00}))) = \gcd(b, d)$. -/
theorem three_layer_cross_domain_window_tot_prime_and_consecutive_triple_divisor_synthesis_of_lt_Q₃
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
    -- 1. Remaining cross-domain resonant-window pairs (W_Ubar, W_W), (W_U, W_Wbar), (W_U, W_W) across G_tot'
    (((1 ≤ u_c →
        Nat.gcd (Nat.gcd W_Ubar W_W) G₀₀ =
          Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (u_c * (u_c + 1) * (2 * u_c + 1))) G₀₀ ∧
        Nat.gcd (Nat.gcd W_Ubar W_W) G₀₁' =
          Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
            (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₀₁' ∧
        Nat.gcd (Nat.gcd W_Ubar W_W) G₁₀' =
          Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
            (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₁₀' ∧
        Nat.gcd (Nat.gcd W_Ubar W_W) G₂₂' =
          Nat.gcd (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))
            (u_c * (2 * u_c - 1) * (2 * u_c + 1))) G₂₂' ∧
        Nat.gcd (Nat.gcd W_Ubar W_W) G_tot' =
          Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (u_c * (u_c + 1) * (2 * u_c + 1))) G₀₀ *
          Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
            (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₀₁' *
          Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
            (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₁₀' *
          Nat.gcd (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))
            (u_c * (2 * u_c - 1) * (2 * u_c + 1))) G₂₂') ∧
       (1 ≤ k_c → 1 ≤ t_a →
        Nat.gcd (Nat.gcd W_U W_Wbar) G₀₀ =
          Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ ∧
        Nat.gcd (Nat.gcd W_U W_Wbar) G₀₁' =
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₀₁' ∧
        Nat.gcd (Nat.gcd W_U W_Wbar) G₁₀' =
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₁₀' ∧
        Nat.gcd (Nat.gcd W_U W_Wbar) G₂₂' =
          Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
            ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) G₂₂' ∧
        Nat.gcd (Nat.gcd W_U W_Wbar) G_tot' =
          Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ *
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₀₁' *
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₁₀' *
          Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
            ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) G₂₂') ∧
       (1 ≤ t_a → 1 ≤ u_c →
        Nat.gcd (Nat.gcd W_U W_W) G₀₀ =
          Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (u_c * (u_c + 1) * (2 * u_c + 1))) G₀₀ ∧
        Nat.gcd (Nat.gcd W_U W_W) G₀₁' =
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₀₁' ∧
        Nat.gcd (Nat.gcd W_U W_W) G₁₀' =
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₁₀' ∧
        Nat.gcd (Nat.gcd W_U W_W) G₂₂' =
          Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
            (u_c * (2 * u_c - 1) * (2 * u_c + 1))) G₂₂' ∧
        Nat.gcd (Nat.gcd W_U W_W) G_tot' =
          Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (u_c * (u_c + 1) * (2 * u_c + 1))) G₀₀ *
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₀₁' *
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₁₀' *
          Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
            (u_c * (2 * u_c - 1) * (2 * u_c + 1))) G₂₂')) ∧
     -- 2. Complete 4-branch total resonant-window GCD across (G₀₀, G₀₁', G₁₀', G₂₂', G_tot')
     (1 ≤ k_c → 1 ≤ t_a → 1 ≤ u_c →
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G₀₀ =
         Nat.gcd (Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)))
           (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1)))) G₀₀ ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G₀₁' =
         Nat.gcd (Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
             ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6))
           (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
             ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6))) G₀₁' ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G₁₀' =
         Nat.gcd (Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
             ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6))
           (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
             ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6))) G₁₀' ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G₂₂' =
         Nat.gcd (Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
             ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)))
           (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1))
             ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)))) G₂₂' ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G_tot' =
         Nat.gcd (Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)))
           (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1)))) G₀₀ *
         Nat.gcd (Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
             ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6))
           (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
             ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6))) G₀₁' *
         Nat.gcd (Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
             ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6))
           (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
             ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6))) G₁₀' *
         Nat.gcd (Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
             ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)))
           (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1))
             ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)))) G₂₂')) ∧
    -- 3. Symmetric consecutive-triple divisor product and joint window diagonal absorption
    (((Nat.gcd b G_tot * Nat.gcd b G_tot' =
         Nat.gcd b q * Nat.gcd b q * Nat.gcd b (q + 1) * Nat.gcd b (q - 1) ∧
       Nat.gcd (W_U) (Nat.gcd b G_tot) * Nat.gcd (W_Ubar) (Nat.gcd b G_tot') =
         Nat.gcd b q * Nat.gcd b q * Nat.gcd b (q + 1) * Nat.gcd b (q - 1)) ∧
      (Nat.gcd d G_tot * Nat.gcd d G_tot' =
         Nat.gcd p d * Nat.gcd p d * Nat.gcd (p - 1) d * Nat.gcd (p + 1) d ∧
       Nat.gcd (W_W) (Nat.gcd d G_tot) * Nat.gcd (W_Wbar) (Nat.gcd d G_tot') =
         Nat.gcd p d * Nat.gcd p d * Nat.gcd (p - 1) d * Nat.gcd (p + 1) d)) ∧
     ((Nat.gcd b G₀₀ ∣ Nat.gcd W_U W_Ubar ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd b G₀₀) = Nat.gcd b G₀₀ ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd b G₀₀) = Nat.gcd b q) ∧
      (Nat.gcd d G₀₀ ∣ Nat.gcd W_W W_Wbar ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd d G₀₀) = Nat.gcd d G₀₀ ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd d G₀₀) = Nat.gcd p d) ∧
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd b G₀₀))
        (Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd d G₀₀)) = Nat.gcd b d)) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot G₀₁' G₁₀' G₂₂' G_tot'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_331 := three_layer_divisor_global_remainder_absorption_and_triple_congruence_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_331_b := h_331.1.1
  have h_331_d := h_331.1.2
  clear h_331
  have h_344 := three_layer_resonant_window_four_layer_global_tot_decomposition_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_344_G00 := h_344.1.1.1
  clear h_344
  have h_345 := three_layer_complementary_global_cross_domain_decomposition_and_divisor_tot_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_345_22' := h_345.1.1
  have h_345_01'_10' := h_345.1.2
  have h_345_abs := h_345.2
  clear h_345
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul4' := h_346.1.2.1
  have h_346_abs := h_346.2.1
  clear h_346
  have h_347 := three_layer_joint_complementary_window_tot_prime_and_cross_quartet_divisor_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_347_pr := h_347.2.2.1
  have h_347_fl := h_347.2.2.2
  clear h_347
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
  -- 3. Symmetric consecutive-triple divisor product and joint window diagonal absorption
  have h_b_Gtot_eq : Nat.gcd b G_tot = Nat.gcd b q * Nat.gcd b (q + 1) := by
    rw [h_331_b.2.2.2.2.1.1, h_331_b.1.1, h_331_b.2.1.1]
  have h_d_Gtot_eq : Nat.gcd d G_tot = Nat.gcd p d * Nat.gcd (p - 1) d := by
    rw [h_331_d.2.2.2.2.1.1, h_331_d.1.1, h_331_d.2.1.1]
  have h_b_prod_1 :
      Nat.gcd b G_tot * Nat.gcd b G_tot' =
        Nat.gcd b q * Nat.gcd b q * Nat.gcd b (q + 1) * Nat.gcd b (q - 1) := by
    rw [h_b_Gtot_eq, h_346_abs.1.2.1.2.1]; ring
  have h_b_prod_2 :
      Nat.gcd W_U (Nat.gcd b G_tot) * Nat.gcd W_Ubar (Nat.gcd b G_tot') =
        Nat.gcd b q * Nat.gcd b q * Nat.gcd b (q + 1) * Nat.gcd b (q - 1) := by
    rw [h_345_abs.1.2.2.1, h_346_abs.1.2.2.2.2.1, h_b_prod_1]
  have h_d_prod_1 :
      Nat.gcd d G_tot * Nat.gcd d G_tot' =
        Nat.gcd p d * Nat.gcd p d * Nat.gcd (p - 1) d * Nat.gcd (p + 1) d := by
    rw [h_d_Gtot_eq, h_346_abs.2.1.2.1.2.1]; ring
  have h_d_prod_2 :
      Nat.gcd W_W (Nat.gcd d G_tot) * Nat.gcd W_Wbar (Nat.gcd d G_tot') =
        Nat.gcd p d * Nat.gcd p d * Nat.gcd (p - 1) d * Nat.gcd (p + 1) d := by
    rw [h_345_abs.2.1.2.2.1, h_346_abs.2.1.2.2.2.2.1, h_d_prod_1]
  have h_bG00_dvd_bGtot : Nat.gcd b G₀₀ ∣ Nat.gcd b G_tot := by
    rw [← h_331_b.1.2, h_b_Gtot_eq]
    exact dvd_mul_right (Nat.gcd b q) (Nat.gcd b (q + 1))
  have h_bG00_dvd_bGtot' : Nat.gcd b G₀₀ ∣ Nat.gcd b G_tot' := by
    rw [← h_331_b.1.2, h_346_abs.1.2.1.2.1]
    exact dvd_mul_right (Nat.gcd b q) (Nat.gcd b (q - 1))
  have h_bG00_dvd_Wpr : Nat.gcd b G₀₀ ∣ Nat.gcd W_U W_Ubar :=
    Nat.dvd_gcd (dvd_trans h_bG00_dvd_bGtot h_345_abs.1.2.1)
      (dvd_trans h_bG00_dvd_bGtot' h_346_abs.1.2.2.2.1)
  have h_Wpr_bG00_1 : Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd b G₀₀) = Nat.gcd b G₀₀ :=
    Nat.gcd_eq_right h_bG00_dvd_Wpr
  have h_Wpr_bG00_2 : Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd b G₀₀) = Nat.gcd b q :=
    h_Wpr_bG00_1.trans h_331_b.1.2.symm
  have h_dG00_dvd_dGtot : Nat.gcd d G₀₀ ∣ Nat.gcd d G_tot := by
    rw [← h_331_d.1.2, h_d_Gtot_eq]
    exact dvd_mul_right (Nat.gcd p d) (Nat.gcd (p - 1) d)
  have h_dG00_dvd_dGtot' : Nat.gcd d G₀₀ ∣ Nat.gcd d G_tot' := by
    rw [← h_331_d.1.2, h_346_abs.2.1.2.1.2.1]
    exact dvd_mul_right (Nat.gcd p d) (Nat.gcd (p + 1) d)
  have h_dG00_dvd_Wfl : Nat.gcd d G₀₀ ∣ Nat.gcd W_W W_Wbar :=
    Nat.dvd_gcd (dvd_trans h_dG00_dvd_dGtot h_345_abs.2.1.2.1)
      (dvd_trans h_dG00_dvd_dGtot' h_346_abs.2.1.2.2.2.1)
  have h_Wfl_dG00_1 : Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd d G₀₀) = Nat.gcd d G₀₀ :=
    Nat.gcd_eq_right h_dG00_dvd_Wfl
  have h_Wfl_dG00_2 : Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd d G₀₀) = Nat.gcd p d :=
    h_Wfl_dG00_1.trans h_331_d.1.2.symm
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have hbd_G00 : Nat.gcd b d ∣ G₀₀ :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left b d) hb_dvd_p)
      (dvd_trans (Nat.gcd_dvd_right b d) hd_dvd_q)
  have h_Wpr_Wfl_bd :
      Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd b G₀₀))
        (Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd d G₀₀)) = Nat.gcd b d := by
    rw [h_Wpr_bG00_1, h_Wfl_dG00_1]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left b G₀₀))
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left d G₀₀))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left b d) hbd_G00)
        (Nat.dvd_gcd (Nat.gcd_dvd_right b d) hbd_G00)
  refine ⟨⟨⟨fun hu => ?_, fun hkc hta => ?_, fun hta hu => ?_⟩, fun hkc hta hu => ?_⟩,
          ⟨⟨⟨h_b_prod_1, h_b_prod_2⟩, ⟨h_d_prod_1, h_d_prod_2⟩⟩,
           ⟨⟨h_bG00_dvd_Wpr, h_Wpr_bG00_1, h_Wpr_bG00_2⟩,
            ⟨h_dG00_dvd_Wfl, h_Wfl_dG00_1, h_Wfl_dG00_2⟩,
            h_Wpr_Wfl_bd⟩⟩⟩
  · -- 1.1. (W_Ubar, W_W) under 1 ≤ u_c
    have h00 := h_gcd_pair W_Ubar W_W _ _ G₀₀ h_344_G00.2.1.1 h_344_G00.2.2.1.1
    have h01' := h_gcd_pair W_Ubar W_W _ _ G₀₁' h_345_01'_10'.1.1.1 (h_345_01'_10'.2.2.1 hu).1.1
    have h10' := h_gcd_pair W_Ubar W_W _ _ G₁₀' h_345_01'_10'.1.2.1 (h_345_01'_10'.2.2.1 hu).2.1
    have h22' := h_gcd_pair W_Ubar W_W _ _ G₂₂' h_345_22'.1.1 (h_345_22'.2.2.1 hu).1
    refine ⟨h00, h01', h10', h22', ?_⟩
    rw [h_mul4' (Nat.gcd W_Ubar W_W), h00, h01', h10', h22']
  · -- 1.2. (W_U, W_Wbar) under 1 ≤ k_c and 1 ≤ t_a
    have h00 := h_gcd_pair W_U W_Wbar _ _ G₀₀ h_344_G00.1.1 (h_344_G00.2.2.2 hkc).1
    have h01' := h_gcd_pair W_U W_Wbar _ _ G₀₁' (h_345_01'_10'.2.2.2 hta).1.1 (h_345_01'_10'.2.1 hkc).1.1
    have h10' := h_gcd_pair W_U W_Wbar _ _ G₁₀' (h_345_01'_10'.2.2.2 hta).2.1 (h_345_01'_10'.2.1 hkc).2.1
    have h22' := h_gcd_pair W_U W_Wbar _ _ G₂₂' (h_345_22'.2.2.2 hta).1 (h_345_22'.2.1 hkc).1
    refine ⟨h00, h01', h10', h22', ?_⟩
    rw [h_mul4' (Nat.gcd W_U W_Wbar), h00, h01', h10', h22']
  · -- 1.3. (W_U, W_W) under 1 ≤ t_a and 1 ≤ u_c
    have h00 := h_gcd_pair W_U W_W _ _ G₀₀ h_344_G00.1.1 h_344_G00.2.2.1.1
    have h01' := h_gcd_pair W_U W_W _ _ G₀₁' (h_345_01'_10'.2.2.2 hta).1.1 (h_345_01'_10'.2.2.1 hu).1.1
    have h10' := h_gcd_pair W_U W_W _ _ G₁₀' (h_345_01'_10'.2.2.2 hta).2.1 (h_345_01'_10'.2.2.1 hu).2.1
    have h22' := h_gcd_pair W_U W_W _ _ G₂₂' (h_345_22'.2.2.2 hta).1 (h_345_22'.2.2.1 hu).1
    refine ⟨h00, h01', h10', h22', ?_⟩
    rw [h_mul4' (Nat.gcd W_U W_W), h00, h01', h10', h22']
  · -- 2. Complete 4-branch total resonant-window GCD under 1 ≤ k_c, 1 ≤ t_a, 1 ≤ u_c
    have hpr := h_347_pr hta
    have hfl := h_347_fl hkc hu
    have h00 := h_gcd_pair (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar) _ _ G₀₀ hpr.1 hfl.1
    have h01' := h_gcd_pair (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar) _ _ G₀₁' hpr.2.1 hfl.2.1
    have h10' := h_gcd_pair (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar) _ _ G₁₀' hpr.2.2.1 hfl.2.2.1
    have h22' := h_gcd_pair (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar) _ _ G₂₂' hpr.2.2.2.1 hfl.2.2.2.1
    refine ⟨h00, h01', h10', h22', ?_⟩
    rw [h_mul4' (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)), h00, h01', h10', h22']

/-- **Three-Layer Seven-Component Global Remainder Grid and Cross-Quartet Intersection
Theorem (Theorem 349)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Cross-Quartet $3 \times 3$ Orthogonality and Parity-2 Diagonal Collapse between
   $(G_{01}, G_{10}, G_{22})$ and $(G_{01}', G_{10}', G_{22}')$**:
   - All 6 off-diagonal pairs $(G_{01}, G_{10}')$, $(G_{01}, G_{22}')$, $(G_{10}, G_{01}')$,
     $(G_{10}, G_{22}')$, $(G_{22}, G_{01}')$, $(G_{22}, G_{10}')$ and the doubled-diagonal
     pair $(G_{22}, G_{22}')$ are coprime,
   - $\gcd(G_{01}, G_{01}') = \gcd(p, \gcd(q + 1, 2))$ and
     $\gcd(G_{10}, G_{10}') = \gcd(\gcd(p + 1, 2), q)$,
   - $\operatorname{Coprime}(\gcd(G_{01}, G_{01}'), \gcd(G_{10}, G_{10}'))$,
     $\gcd(G_{01}, G_{01}') \mid 2$, $\gcd(G_{10}, G_{10}') \mid 2$, and
     $\gcd(G_{01}, G_{01}') \cdot \gcd(G_{10}, G_{10}') \mid 2$.
2. **Exact Global Quartet Intersection $\gcd(G_{\text{tot}}, G_{\text{tot}}')$ and Universal
   Multiplicative Decomposition**:
   - $\gcd(G_{01} G_{10} G_{22}, G_{01}' G_{10}' G_{22}')
     = \gcd(G_{01}, G_{01}') \cdot \gcd(G_{10}, G_{10}')
     = \gcd(p, \gcd(q + 1, 2)) \cdot \gcd(\gcd(p + 1, 2), q)$,
   - $\gcd(G_{\text{tot}}, G_{\text{tot}}')
     = G_{00} \cdot \gcd(G_{01}, G_{01}') \cdot \gcd(G_{10}, G_{10}')
     = G_{00} \cdot \gcd(p, \gcd(q + 1, 2)) \cdot \gcd(\gcd(p + 1, 2), q)$,
   - For all $X \in \mathbb{N}$,
     $\gcd(X, \gcd(G_{\text{tot}}, G_{\text{tot}}'))
     = \gcd(X, G_{00}) \cdot \gcd(X, \gcd(G_{01}, G_{01}')) \cdot \gcd(X, \gcd(G_{10}, G_{10}'))$,
   - When $\operatorname{Coprime}(p, 2)$ and $\operatorname{Coprime}(q, 2)$,
     $\gcd(G_{01}, G_{01}') = 1$, $\gcd(G_{10}, G_{10}') = 1$,
     $\operatorname{Coprime}(G_{01} G_{10} G_{22}, G_{01}' G_{10}' G_{22}')$, and
     $\gcd(G_{\text{tot}}, G_{\text{tot}}') = G_{00}$.
3. **Resonant-Window Cross-Quartet Intersection $\gcd(\gcd(W, G_{\text{tot}}), \gcd(W, G_{\text{tot}}'))$**:
   For each $W \in \{W_U, W_{\bar{U}}, W_W, W_{\bar{W}}\}$,
   $\gcd(\gcd(W, G_{\text{tot}}), \gcd(W, G_{\text{tot}}'))
   = \gcd(W, G_{00}) \cdot \gcd(W, \gcd(G_{01}, G_{01}')) \cdot \gcd(W, \gcd(G_{10}, G_{10}'))$,
   and when $\operatorname{Coprime}(p, 2)$ and $\operatorname{Coprime}(q, 2)$,
   $\gcd(\gcd(W, G_{\text{tot}}), \gcd(W, G_{\text{tot}}')) = \gcd(W, G_{00})$. -/
theorem three_layer_seven_component_global_grid_and_cross_quartet_intersection_of_lt_Q₃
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
    -- 1. Cross-quartet 3x3 orthogonality and parity-2 diagonal collapse
    ((((Nat.Coprime G₀₁ G₁₀' ∧ Nat.Coprime G₀₁ G₂₂') ∧
       (Nat.Coprime G₁₀ G₀₁' ∧ Nat.Coprime G₁₀ G₂₂') ∧
       (Nat.Coprime G₂₂ G₀₁' ∧ Nat.Coprime G₂₂ G₁₀' ∧ Nat.Coprime G₂₂ G₂₂')) ∧
      (Nat.gcd G₀₁ G₀₁' = Nat.gcd p (Nat.gcd (q + 1) 2) ∧
       Nat.gcd G₁₀ G₁₀' = Nat.gcd (Nat.gcd (p + 1) 2) q ∧
       Nat.Coprime (Nat.gcd G₀₁ G₀₁') (Nat.gcd G₁₀ G₁₀') ∧
       Nat.gcd G₀₁ G₀₁' ∣ 2 ∧
       Nat.gcd G₁₀ G₁₀' ∣ 2 ∧
       Nat.gcd G₀₁ G₀₁' * Nat.gcd G₁₀ G₁₀' ∣ 2)) ∧
     -- 2. Exact global quartet intersection gcd(G_tot, G_tot') and universal multiplicative decomposition
     ((Nat.gcd (G₀₁ * G₁₀ * G₂₂) (G₀₁' * G₁₀' * G₂₂') = Nat.gcd G₀₁ G₀₁' * Nat.gcd G₁₀ G₁₀' ∧
       Nat.gcd (G₀₁ * G₁₀ * G₂₂) (G₀₁' * G₁₀' * G₂₂') =
         Nat.gcd p (Nat.gcd (q + 1) 2) * Nat.gcd (Nat.gcd (p + 1) 2) q) ∧
      (Nat.gcd G_tot G_tot' = G₀₀ * Nat.gcd G₀₁ G₀₁' * Nat.gcd G₁₀ G₁₀' ∧
       Nat.gcd G_tot G_tot' = G₀₀ * Nat.gcd p (Nat.gcd (q + 1) 2) * Nat.gcd (Nat.gcd (p + 1) 2) q) ∧
      (∀ X : ℕ, Nat.gcd X (Nat.gcd G_tot G_tot') =
        Nat.gcd X G₀₀ * Nat.gcd X (Nat.gcd G₀₁ G₀₁') * Nat.gcd X (Nat.gcd G₁₀ G₁₀')) ∧
      (Nat.Coprime p 2 → Nat.Coprime q 2 →
       Nat.gcd G₀₁ G₀₁' = 1 ∧
       Nat.gcd G₁₀ G₁₀' = 1 ∧
       Nat.Coprime (G₀₁ * G₁₀ * G₂₂) (G₀₁' * G₁₀' * G₂₂') ∧
       Nat.gcd G_tot G_tot' = G₀₀))) ∧
    -- 3. Resonant-window cross-quartet intersection across all 4 windows
    ((∀ X : ℕ, Nat.gcd (Nat.gcd X G_tot) (Nat.gcd X G_tot') =
        Nat.gcd X G₀₀ * Nat.gcd X (Nat.gcd G₀₁ G₀₁') * Nat.gcd X (Nat.gcd G₁₀ G₁₀')) ∧
     (Nat.gcd (Nat.gcd W_U G_tot) (Nat.gcd W_U G_tot') =
        Nat.gcd W_U G₀₀ * Nat.gcd W_U (Nat.gcd G₀₁ G₀₁') * Nat.gcd W_U (Nat.gcd G₁₀ G₁₀') ∧
      Nat.gcd (Nat.gcd W_Ubar G_tot) (Nat.gcd W_Ubar G_tot') =
        Nat.gcd W_Ubar G₀₀ * Nat.gcd W_Ubar (Nat.gcd G₀₁ G₀₁') * Nat.gcd W_Ubar (Nat.gcd G₁₀ G₁₀') ∧
      Nat.gcd (Nat.gcd W_W G_tot) (Nat.gcd W_W G_tot') =
        Nat.gcd W_W G₀₀ * Nat.gcd W_W (Nat.gcd G₀₁ G₀₁') * Nat.gcd W_W (Nat.gcd G₁₀ G₁₀') ∧
      Nat.gcd (Nat.gcd W_Wbar G_tot) (Nat.gcd W_Wbar G_tot') =
        Nat.gcd W_Wbar G₀₀ * Nat.gcd W_Wbar (Nat.gcd G₀₁ G₀₁') * Nat.gcd W_Wbar (Nat.gcd G₁₀ G₁₀')) ∧
     (Nat.Coprime p 2 → Nat.Coprime q 2 →
      Nat.gcd (Nat.gcd W_U G_tot) (Nat.gcd W_U G_tot') = Nat.gcd W_U G₀₀ ∧
      Nat.gcd (Nat.gcd W_Ubar G_tot) (Nat.gcd W_Ubar G_tot') = Nat.gcd W_Ubar G₀₀ ∧
      Nat.gcd (Nat.gcd W_W G_tot) (Nat.gcd W_W G_tot') = Nat.gcd W_W G₀₀ ∧
      Nat.gcd (Nat.gcd W_Wbar G_tot) (Nat.gcd W_Wbar G_tot') = Nat.gcd W_Wbar G₀₀)) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot G₀₁' G₁₀' G₂₂' G_tot'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have hq_pos : 1 ≤ q := by
    have hbqa : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
    omega
  have hp1_add : (p - 1) + 1 = p := by omega
  have hq1_add : (q - 1) + 1 = q := by omega
  have hp_add2 : (p - 1) + 2 = p + 1 := by omega
  have hq_add2 : (q - 1) + 2 = q + 1 := by omega
  have h2p1_add : (2 * p - 1) + 1 = 2 * p := by omega
  have h2q1_add : (2 * q - 1) + 1 = 2 * q := by omega
  have h2p_add2 : (2 * p - 1) + 2 = 2 * p + 1 := by omega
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
  have h_gcd_cancel_coprime : ∀ A B C D : ℕ, Nat.Coprime B (C * D) → Nat.Coprime A D →
      Nat.gcd (A * B) (C * D) = Nat.gcd A C := by
    intro A B C D hB hA
    apply Nat.dvd_antisymm
    · have h1 : Nat.gcd (A * B) (C * D) ∣ A * B := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (A * B) (C * D) ∣ C * D := Nat.gcd_dvd_right _ _
      have hcB : Nat.Coprime (Nat.gcd (A * B) (C * D)) B := hB.symm.coprime_dvd_left h2
      have hdA : Nat.gcd (A * B) (C * D) ∣ A := hcB.dvd_of_dvd_mul_right h1
      have hcD : Nat.Coprime (Nat.gcd (A * B) (C * D)) D := hA.coprime_dvd_left hdA
      have hdC : Nat.gcd (A * B) (C * D) ∣ C := hcD.dvd_of_dvd_mul_right h2
      exact Nat.dvd_gcd hdA hdC
    · exact Nat.dvd_gcd
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_left A C) B)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right A C) D)
  have h_gcd_diag_pair : ∀ A₁ A₂ B₁ B₂ : ℕ,
      Nat.Coprime A₁ A₂ → Nat.Coprime A₁ B₂ → Nat.Coprime A₂ B₁ →
      Nat.gcd (A₁ * A₂) (B₁ * B₂) = Nat.gcd A₁ B₁ * Nat.gcd A₂ B₂ := by
    intro A₁ A₂ B₁ B₂ hA12 hA1B2 hA2B1
    rw [h_gcd_mul_left A₁ A₂ (B₁ * B₂) hA12,
        ← mul_one A₁,
        h_gcd_cancel_coprime A₁ 1 B₁ B₂ (Nat.coprime_one_left _) hA1B2,
        mul_one,
        mul_comm B₁ B₂,
        ← mul_one A₂,
        h_gcd_cancel_coprime A₂ 1 B₂ B₁ (Nat.coprime_one_left _) hA2B1,
        mul_one]
  -- 1. Cross-quartet 3x3 orthogonality and parity-2 diagonal collapse
  have hc_p_p1 : Nat.Coprime p (p + 1) :=
    (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right p)
  have hc_p1_p : Nat.Coprime (p - 1) p := by
    rw [← hp1_add]
    exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (p - 1))
  have hc_p_2p1 : Nat.Coprime p (2 * p + 1) := by
    rw [show 2 * p + 1 = 1 + 2 * p by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right p
  have hc_2p1_p : Nat.Coprime (2 * p - 1) p := by
    rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd (2 * p - 1) p ∣ 2 * p - 1 := Nat.gcd_dvd_left (2 * p - 1) p
    have h2 : Nat.gcd (2 * p - 1) p ∣ (2 * p - 1) + 1 := by
      rw [h2p1_add]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right (2 * p - 1) p) 2
    exact (Nat.dvd_add_right h1).mp h2
  have hc_q_2q1 : Nat.Coprime q (2 * q + 1) := by
    rw [show 2 * q + 1 = 1 + 2 * q by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right q
  have hc_2q1_q : Nat.Coprime (2 * q - 1) q := by
    rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd (2 * q - 1) q ∣ 2 * q - 1 := Nat.gcd_dvd_left (2 * q - 1) q
    have h2 : Nat.gcd (2 * q - 1) q ∣ (2 * q - 1) + 1 := by
      rw [h2q1_add]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right (2 * q - 1) q) 2
    exact (Nat.dvd_add_right h1).mp h2
  have hc_2p_sub_add : Nat.Coprime (2 * p - 1) (2 * p + 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd (2 * p - 1) (2 * p + 1) ∣ 2 * p - 1 := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (2 * p - 1) (2 * p + 1) ∣ (2 * p - 1) + 2 := by
      rw [h2p_add2]; exact Nat.gcd_dvd_right _ _
    have hd2 : Nat.gcd (2 * p - 1) (2 * p + 1) ∣ 2 := (Nat.dvd_add_right h1).mp h2
    have h2p : Nat.gcd (2 * p - 1) (2 * p + 1) ∣ 2 * p := dvd_mul_of_dvd_left hd2 p
    have h2p1 : Nat.gcd (2 * p - 1) (2 * p + 1) ∣ 2 * p + 1 := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right h2p).mp h2p1
  have hc_01_10 : Nat.Coprime G₀₁ G₁₀ :=
    (hc_p1_p.symm.coprime_dvd_left (Nat.gcd_dvd_left p (q + 1))).coprime_dvd_right (Nat.gcd_dvd_left (p - 1) q)
  have hc_01_10' : Nat.Coprime G₀₁ G₁₀' :=
    (hc_p_p1.coprime_dvd_left (Nat.gcd_dvd_left p (q + 1))).coprime_dvd_right (Nat.gcd_dvd_left (p + 1) q)
  have hc_01_22' : Nat.Coprime G₀₁ G₂₂' :=
    (hc_p_2p1.coprime_dvd_left (Nat.gcd_dvd_left p (q + 1))).coprime_dvd_right (Nat.gcd_dvd_left (2 * p + 1) (2 * q - 1))
  have hc_10_01' : Nat.Coprime G₁₀ G₀₁' :=
    (hc_p1_p.coprime_dvd_left (Nat.gcd_dvd_left (p - 1) q)).coprime_dvd_right (Nat.gcd_dvd_left p (q - 1))
  have hc_10_22' : Nat.Coprime G₁₀ G₂₂' :=
    (hc_2q1_q.symm.coprime_dvd_left (Nat.gcd_dvd_right (p - 1) q)).coprime_dvd_right (Nat.gcd_dvd_right (2 * p + 1) (2 * q - 1))
  have hc_22_01' : Nat.Coprime G₂₂ G₀₁' :=
    (hc_2p1_p.coprime_dvd_left (Nat.gcd_dvd_left (2 * p - 1) (2 * q + 1))).coprime_dvd_right (Nat.gcd_dvd_left p (q - 1))
  have hc_22_10' : Nat.Coprime G₂₂ G₁₀' :=
    (hc_q_2q1.symm.coprime_dvd_left (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1))).coprime_dvd_right (Nat.gcd_dvd_right (p + 1) q)
  have hc_22_22' : Nat.Coprime G₂₂ G₂₂' :=
    (hc_2p_sub_add.coprime_dvd_left (Nat.gcd_dvd_left (2 * p - 1) (2 * q + 1))).coprime_dvd_right (Nat.gcd_dvd_left (2 * p + 1) (2 * q - 1))
  have h_gcd_q1_qsub1 : Nat.gcd (q + 1) (q - 1) = Nat.gcd (q + 1) 2 := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left (q + 1) (q - 1)) ?_
      have h1 : Nat.gcd (q + 1) (q - 1) ∣ (q - 1) + 2 := by
        rw [hq_add2]; exact Nat.gcd_dvd_left (q + 1) (q - 1)
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right (q + 1) (q - 1))).mp h1
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left (q + 1) 2) ?_
      have h1 : Nat.gcd (q + 1) 2 ∣ (q - 1) + 2 := by
        rw [hq_add2]; exact Nat.gcd_dvd_left (q + 1) 2
      exact (Nat.dvd_add_left (Nat.gcd_dvd_right (q + 1) 2)).mp h1
  have h_gcd_psub1_p1 : Nat.gcd (p - 1) (p + 1) = Nat.gcd (p + 1) 2 := by
    rw [Nat.gcd_comm (p - 1) (p + 1)]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left (p + 1) (p - 1)) ?_
      have h1 : Nat.gcd (p + 1) (p - 1) ∣ (p - 1) + 2 := by
        rw [hp_add2]; exact Nat.gcd_dvd_left (p + 1) (p - 1)
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right (p + 1) (p - 1))).mp h1
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left (p + 1) 2) ?_
      have h1 : Nat.gcd (p + 1) 2 ∣ (p - 1) + 2 := by
        rw [hp_add2]; exact Nat.gcd_dvd_left (p + 1) 2
      exact (Nat.dvd_add_left (Nat.gcd_dvd_right (p + 1) 2)).mp h1
  have h_01_01'_eq : Nat.gcd G₀₁ G₀₁' = Nat.gcd p (Nat.gcd (q + 1) 2) := by
    dsimp only [G₀₁, G₀₁']
    rw [Nat.gcd_comm p (q + 1), Nat.gcd_comm p (q - 1), ← h_gcd_3 (q + 1) (q - 1) p,
        h_gcd_q1_qsub1, Nat.gcd_comm _ p]
  have h_10_10'_eq : Nat.gcd G₁₀ G₁₀' = Nat.gcd (Nat.gcd (p + 1) 2) q := by
    dsimp only [G₁₀, G₁₀']
    rw [← h_gcd_3 (p - 1) (p + 1) q, h_gcd_psub1_p1]
  have hc_diag01_diag10 : Nat.Coprime (Nat.gcd G₀₁ G₀₁') (Nat.gcd G₁₀ G₁₀') :=
    (hc_01_10.coprime_dvd_left (Nat.gcd_dvd_left G₀₁ G₀₁')).coprime_dvd_right (Nat.gcd_dvd_left G₁₀ G₁₀')
  have hd_diag01_2 : Nat.gcd G₀₁ G₀₁' ∣ 2 := by
    rw [h_01_01'_eq]
    exact dvd_trans (Nat.gcd_dvd_right p (Nat.gcd (q + 1) 2)) (Nat.gcd_dvd_right (q + 1) 2)
  have hd_diag10_2 : Nat.gcd G₁₀ G₁₀' ∣ 2 := by
    rw [h_10_10'_eq]
    exact dvd_trans (Nat.gcd_dvd_left (Nat.gcd (p + 1) 2) q) (Nat.gcd_dvd_right (p + 1) 2)
  have hd_prod_2 : Nat.gcd G₀₁ G₀₁' * Nat.gcd G₁₀ G₁₀' ∣ 2 :=
    hc_diag01_diag10.mul_dvd_of_dvd_of_dvd hd_diag01_2 hd_diag10_2
  -- 2. Exact global quartet intersection gcd(G_tot, G_tot') and universal multiplicative decomposition
  have h_off_gcd_1 :
      Nat.gcd (G₀₁ * G₁₀ * G₂₂) (G₀₁' * G₁₀' * G₂₂') = Nat.gcd G₀₁ G₀₁' * Nat.gcd G₁₀ G₁₀' := by
    rw [h_gcd_cancel_coprime (G₀₁ * G₁₀) G₂₂ (G₀₁' * G₁₀') G₂₂'
          ((hc_22_01'.mul_right hc_22_10').mul_right hc_22_22')
          (hc_01_22'.mul_left hc_10_22'),
        h_gcd_diag_pair G₀₁ G₁₀ G₀₁' G₁₀' hc_01_10 hc_01_10' hc_10_01']
  have h_off_gcd_2 :
      Nat.gcd (G₀₁ * G₁₀ * G₂₂) (G₀₁' * G₁₀' * G₂₂') =
        Nat.gcd p (Nat.gcd (q + 1) 2) * Nat.gcd (Nat.gcd (p + 1) 2) q := by
    rw [h_off_gcd_1, h_01_01'_eq, h_10_10'_eq]
  have h_Gtot_Gtot'_1 : Nat.gcd G_tot G_tot' = G₀₀ * Nat.gcd G₀₁ G₀₁' * Nat.gcd G₁₀ G₁₀' := by
    dsimp only [G_tot, G_tot']
    rw [show G₀₀ * G₀₁ * G₁₀ * G₂₂ = G₀₀ * (G₀₁ * G₁₀ * G₂₂) by ring,
        show G₀₀ * G₀₁' * G₁₀' * G₂₂' = G₀₀ * (G₀₁' * G₁₀' * G₂₂') by ring,
        Nat.gcd_mul_left G₀₀, h_off_gcd_1, mul_assoc]
  have h_Gtot_Gtot'_2 :
      Nat.gcd G_tot G_tot' = G₀₀ * Nat.gcd p (Nat.gcd (q + 1) 2) * Nat.gcd (Nat.gcd (p + 1) 2) q := by
    rw [h_Gtot_Gtot'_1, h_01_01'_eq, h_10_10'_eq]
  have hc_00_01 : Nat.Coprime G₀₀ G₀₁ := by
    have hcq : Nat.Coprime q (q + 1) := (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right q)
    exact (hcq.coprime_dvd_left (Nat.gcd_dvd_right p q)).coprime_dvd_right (Nat.gcd_dvd_right p (q + 1))
  have hc_00_10 : Nat.Coprime G₀₀ G₁₀ :=
    (hc_p1_p.symm.coprime_dvd_left (Nat.gcd_dvd_left p q)).coprime_dvd_right (Nat.gcd_dvd_left (p - 1) q)
  have hc_00_diag01 : Nat.Coprime G₀₀ (Nat.gcd G₀₁ G₀₁') :=
    hc_00_01.coprime_dvd_right (Nat.gcd_dvd_left G₀₁ G₀₁')
  have hc_00_diag10 : Nat.Coprime G₀₀ (Nat.gcd G₁₀ G₁₀') :=
    hc_00_10.coprime_dvd_right (Nat.gcd_dvd_left G₁₀ G₁₀')
  have h_mul_inter : ∀ X : ℕ,
      Nat.gcd X (Nat.gcd G_tot G_tot') =
        Nat.gcd X G₀₀ * Nat.gcd X (Nat.gcd G₀₁ G₀₁') * Nat.gcd X (Nat.gcd G₁₀ G₁₀') := by
    intro X
    rw [h_Gtot_Gtot'_1,
        h_gcd_mul_right X (G₀₀ * Nat.gcd G₀₁ G₀₁') (Nat.gcd G₁₀ G₁₀') (hc_00_diag10.mul_left hc_diag01_diag10),
        h_gcd_mul_right X G₀₀ (Nat.gcd G₀₁ G₀₁') hc_00_diag01]
  have h_odd_case : Nat.Coprime p 2 → Nat.Coprime q 2 →
      Nat.gcd G₀₁ G₀₁' = 1 ∧
      Nat.gcd G₁₀ G₁₀' = 1 ∧
      Nat.Coprime (G₀₁ * G₁₀ * G₂₂) (G₀₁' * G₁₀' * G₂₂') ∧
      Nat.gcd G_tot G_tot' = G₀₀ := by
    intro hp2 hq2
    have h1 : Nat.gcd G₀₁ G₀₁' = 1 := by
      rw [h_01_01'_eq]
      exact (hp2.coprime_dvd_right (Nat.gcd_dvd_right (q + 1) 2)).gcd_eq_one
    have h2 : Nat.gcd G₁₀ G₁₀' = 1 := by
      rw [h_10_10'_eq]
      exact (hq2.symm.coprime_dvd_left (Nat.gcd_dvd_right (p + 1) 2)).gcd_eq_one
    have h3 : Nat.Coprime (G₀₁ * G₁₀ * G₂₂) (G₀₁' * G₁₀' * G₂₂') := by
      rw [Nat.Coprime, h_off_gcd_1, h1, h2, mul_one]
    have h4 : Nat.gcd G_tot G_tot' = G₀₀ := by
      rw [h_Gtot_Gtot'_1, h1, h2, mul_one, mul_one]
    exact ⟨h1, h2, h3, h4⟩
  -- 3. Resonant-window cross-quartet intersection across all 4 windows
  have h_X_inter : ∀ X : ℕ,
      Nat.gcd (Nat.gcd X G_tot) (Nat.gcd X G_tot') =
        Nat.gcd X G₀₀ * Nat.gcd X (Nat.gcd G₀₁ G₀₁') * Nat.gcd X (Nat.gcd G₁₀ G₁₀') := by
    intro X
    rw [Nat.gcd_comm X G_tot, Nat.gcd_comm X G_tot', ← h_gcd_3 G_tot G_tot' X,
        Nat.gcd_comm (Nat.gcd G_tot G_tot') X, h_mul_inter X]
  have h_W_odd : Nat.Coprime p 2 → Nat.Coprime q 2 →
      Nat.gcd (Nat.gcd W_U G_tot) (Nat.gcd W_U G_tot') = Nat.gcd W_U G₀₀ ∧
      Nat.gcd (Nat.gcd W_Ubar G_tot) (Nat.gcd W_Ubar G_tot') = Nat.gcd W_Ubar G₀₀ ∧
      Nat.gcd (Nat.gcd W_W G_tot) (Nat.gcd W_W G_tot') = Nat.gcd W_W G₀₀ ∧
      Nat.gcd (Nat.gcd W_Wbar G_tot) (Nat.gcd W_Wbar G_tot') = Nat.gcd W_Wbar G₀₀ := by
    intro hp2 hq2
    have hodd := h_odd_case hp2 hq2
    have hX : ∀ X : ℕ, Nat.gcd (Nat.gcd X G_tot) (Nat.gcd X G_tot') = Nat.gcd X G₀₀ := by
      intro X
      rw [h_X_inter X, hodd.1, hodd.2.1, Nat.gcd_one_right, mul_one, mul_one]
    exact ⟨hX W_U, hX W_Ubar, hX W_W, hX W_Wbar⟩
  exact ⟨⟨⟨⟨⟨hc_01_10', hc_01_22'⟩, ⟨hc_10_01', hc_10_22'⟩, ⟨hc_22_01', hc_22_10', hc_22_22'⟩⟩,
           ⟨h_01_01'_eq, h_10_10'_eq, hc_diag01_diag10, hd_diag01_2, hd_diag10_2, hd_prod_2⟩⟩,
          ⟨⟨h_off_gcd_1, h_off_gcd_2⟩,
           ⟨h_Gtot_Gtot'_1, h_Gtot_Gtot'_2⟩,
           h_mul_inter,
           h_odd_case⟩⟩,
         ⟨h_X_inter,
          ⟨h_X_inter W_U, h_X_inter W_Ubar, h_X_inter W_W, h_X_inter W_Wbar⟩,
          h_W_odd⟩⟩

/-- **Three-Layer Twelve-Fold Atomic and Middle-Shift Resonant-Window $G_{\text{tot}}'$
Decomposition Theorem (Theorem 350)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Complete 12-Factor Atomic Resonant-Window Multiplicative GCD Decompositions against $G_{\text{tot}}'$**:
   Each of the four resonant windows $W_{\bar{U}}$, $W_{\bar{W}}$ (under $1 \le k_c$),
   $W_W$ (under $1 \le u_c$), and $W_U$ (under $1 \le t_a$) factors into the product of 12
   atomic remainder-to-global GCDs across $G_{00}, G_{01}', G_{10}', G_{22}'$.
2. **Middle-Shift $G_{\text{tot}}'$-Factored Resonant-Window Multiplicative GCD Decompositions**:
   Across $G_{00}, G_{01}', G_{10}', G_{22}'$, the four middle-shift factors recombine into
   $\gcd(\bar{t}_a + 1, G_{\text{tot}}')$ for $W_{\bar{U}}$, $\gcd(r_c + 1, G_{\text{tot}}')$
   for $W_{\bar{W}}$, $\gcd(u_c, G_{\text{tot}}')$ for $W_W$, and $\gcd(t_a, G_{\text{tot}}')$ for $W_U$.
3. **Dual Middle-Shift Conservation across $(G_{\text{tot}}, G_{\text{tot}}')$**:
   - $\gcd(t_a + 1, G_{\text{tot}}) \mid \gcd(W_U, G_{\text{tot}})$ and (under $1 \le t_a$)
     $\gcd(t_a, G_{\text{tot}}') \mid \gcd(W_U, G_{\text{tot}}')$,
   - $\gcd(\bar{t}_a, G_{\text{tot}}) \mid \gcd(W_{\bar{U}}, G_{\text{tot}})$ and
     $\gcd(\bar{t}_a + 1, G_{\text{tot}}') \mid \gcd(W_{\bar{U}}, G_{\text{tot}}')$,
   - $\gcd(u_c + 1, G_{\text{tot}}) \mid \gcd(W_W, G_{\text{tot}})$ and (under $1 \le u_c$)
     $\gcd(u_c, G_{\text{tot}}') \mid \gcd(W_W, G_{\text{tot}}')$,
   - under $1 \le k_c$, $\gcd(r_c, G_{\text{tot}}) \mid \gcd(W_{\bar{W}}, G_{\text{tot}})$ and
     $\gcd(r_c + 1, G_{\text{tot}}') \mid \gcd(W_{\bar{W}}, G_{\text{tot}}')$. -/
theorem three_layer_twelvefold_atomic_and_middle_shift_window_tot_prime_decompositions_of_lt_Q₃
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
    -- 1. Complete 12-factor atomic resonant-window multiplicative GCD decompositions against G_tot'
    ((Nat.gcd W_Ubar G_tot' =
        (Nat.gcd tbar_a G₀₀ * Nat.gcd (tbar_a + 1) G₀₀ * Nat.gcd (2 * tbar_a + 1) G₀₀) *
        (Nat.gcd (tbar_a + 1) G₀₁' * Nat.gcd tbar_a (Nat.gcd 6 G₀₁') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₀₁')) *
        (Nat.gcd (tbar_a + 1) G₁₀' * Nat.gcd tbar_a (Nat.gcd 6 G₁₀') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₁₀')) *
        (Nat.gcd (tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 3) G₂₂') ∧
      (1 ≤ k_c →
       Nat.gcd W_Wbar G_tot' =
         (Nat.gcd r_c G₀₀ * Nat.gcd (r_c + 1) G₀₀ * Nat.gcd (2 * r_c + 1) G₀₀) *
         (Nat.gcd (r_c + 1) G₀₁' * Nat.gcd r_c (Nat.gcd 6 G₀₁') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₀₁')) *
         (Nat.gcd (r_c + 1) G₁₀' * Nat.gcd r_c (Nat.gcd 6 G₁₀') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₁₀')) *
         (Nat.gcd (r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 3) G₂₂')) ∧
      (1 ≤ u_c →
       Nat.gcd W_W G_tot' =
         (Nat.gcd u_c G₀₀ * Nat.gcd (u_c + 1) G₀₀ * Nat.gcd (2 * u_c + 1) G₀₀) *
         (Nat.gcd u_c G₀₁' * Nat.gcd (u_c - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₀₁')) *
         (Nat.gcd u_c G₁₀' * Nat.gcd (u_c - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₁₀')) *
         (Nat.gcd u_c G₂₂' * Nat.gcd (2 * u_c - 1) G₂₂' * Nat.gcd (2 * u_c + 1) G₂₂')) ∧
      (1 ≤ t_a →
       Nat.gcd W_U G_tot' =
         (Nat.gcd t_a G₀₀ * Nat.gcd (t_a + 1) G₀₀ * Nat.gcd (2 * t_a + 1) G₀₀) *
         (Nat.gcd t_a G₀₁' * Nat.gcd (t_a - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₀₁')) *
         (Nat.gcd t_a G₁₀' * Nat.gcd (t_a - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₁₀')) *
         (Nat.gcd t_a G₂₂' * Nat.gcd (2 * t_a - 1) G₂₂' * Nat.gcd (2 * t_a + 1) G₂₂'))) ∧
     -- 2. Middle-shift G_tot'-factored resonant-window multiplicative GCD decompositions
     (Nat.gcd W_Ubar G_tot' =
        Nat.gcd (tbar_a + 1) G_tot' *
        (Nat.gcd tbar_a G₀₀ * Nat.gcd (2 * tbar_a + 1) G₀₀) *
        (Nat.gcd tbar_a (Nat.gcd 6 G₀₁') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₀₁')) *
        (Nat.gcd tbar_a (Nat.gcd 6 G₁₀') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₁₀')) *
        (Nat.gcd (2 * tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 3) G₂₂') ∧
      (1 ≤ k_c →
       Nat.gcd W_Wbar G_tot' =
         Nat.gcd (r_c + 1) G_tot' *
         (Nat.gcd r_c G₀₀ * Nat.gcd (2 * r_c + 1) G₀₀) *
         (Nat.gcd r_c (Nat.gcd 6 G₀₁') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₀₁')) *
         (Nat.gcd r_c (Nat.gcd 6 G₁₀') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₁₀')) *
         (Nat.gcd (2 * r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 3) G₂₂')) ∧
      (1 ≤ u_c →
       Nat.gcd W_W G_tot' =
         Nat.gcd u_c G_tot' *
         (Nat.gcd (u_c + 1) G₀₀ * Nat.gcd (2 * u_c + 1) G₀₀) *
         (Nat.gcd (u_c - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₀₁')) *
         (Nat.gcd (u_c - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₁₀')) *
         (Nat.gcd (2 * u_c - 1) G₂₂' * Nat.gcd (2 * u_c + 1) G₂₂')) ∧
      (1 ≤ t_a →
       Nat.gcd W_U G_tot' =
         Nat.gcd t_a G_tot' *
         (Nat.gcd (t_a + 1) G₀₀ * Nat.gcd (2 * t_a + 1) G₀₀) *
         (Nat.gcd (t_a - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₀₁')) *
         (Nat.gcd (t_a - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₁₀')) *
         (Nat.gcd (2 * t_a - 1) G₂₂' * Nat.gcd (2 * t_a + 1) G₂₂')))) ∧
    -- 3. Dual middle-shift conservation across (G_tot, G_tot')
    (((Nat.gcd (t_a + 1) G_tot ∣ Nat.gcd W_U G_tot ∧
       (1 ≤ t_a → Nat.gcd t_a G_tot' ∣ Nat.gcd W_U G_tot')) ∧
      (Nat.gcd tbar_a G_tot ∣ Nat.gcd W_Ubar G_tot ∧
       Nat.gcd (tbar_a + 1) G_tot' ∣ Nat.gcd W_Ubar G_tot')) ∧
     ((Nat.gcd (u_c + 1) G_tot ∣ Nat.gcd W_W G_tot ∧
       (1 ≤ u_c → Nat.gcd u_c G_tot' ∣ Nat.gcd W_W G_tot')) ∧
      (1 ≤ k_c →
       Nat.gcd r_c G_tot ∣ Nat.gcd W_Wbar G_tot ∧
       Nat.gcd (r_c + 1) G_tot' ∣ Nat.gcd W_Wbar G_tot'))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot G₀₁' G₁₀' G₂₂' G_tot'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_328 := three_layer_complementary_remainder_reflection_and_middle_shift_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_328_mid := h_328.2
  clear h_328
  have h_344 := three_layer_resonant_window_four_layer_global_tot_decomposition_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_344_G00 := h_344.1.1.1
  clear h_344
  have h_345 := three_layer_complementary_global_cross_domain_decomposition_and_divisor_tot_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_345_22' := h_345.1.1
  have h_345_01'_10' := h_345.1.2
  clear h_345
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul4' := h_346.1.2.1
  clear h_346
  -- 1. Complete 12-factor atomic resonant-window multiplicative GCD decompositions against G_tot'
  have h_12_WUbar :
      Nat.gcd W_Ubar G_tot' =
        (Nat.gcd tbar_a G₀₀ * Nat.gcd (tbar_a + 1) G₀₀ * Nat.gcd (2 * tbar_a + 1) G₀₀) *
        (Nat.gcd (tbar_a + 1) G₀₁' * Nat.gcd tbar_a (Nat.gcd 6 G₀₁') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₀₁')) *
        (Nat.gcd (tbar_a + 1) G₁₀' * Nat.gcd tbar_a (Nat.gcd 6 G₁₀') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₁₀')) *
        (Nat.gcd (tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 3) G₂₂') := by
    rw [h_mul4' W_Ubar, h_344_G00.2.1.2, h_345_01'_10'.1.1.2, h_345_01'_10'.1.2.2, h_345_22'.1.2]
  have h_12_WWbar : 1 ≤ k_c →
      Nat.gcd W_Wbar G_tot' =
        (Nat.gcd r_c G₀₀ * Nat.gcd (r_c + 1) G₀₀ * Nat.gcd (2 * r_c + 1) G₀₀) *
        (Nat.gcd (r_c + 1) G₀₁' * Nat.gcd r_c (Nat.gcd 6 G₀₁') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₀₁')) *
        (Nat.gcd (r_c + 1) G₁₀' * Nat.gcd r_c (Nat.gcd 6 G₁₀') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₁₀')) *
        (Nat.gcd (r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 3) G₂₂') := by
    intro hkc
    rw [h_mul4' W_Wbar, (h_344_G00.2.2.2 hkc).2,
        (h_345_01'_10'.2.1 hkc).1.2, (h_345_01'_10'.2.1 hkc).2.2, (h_345_22'.2.1 hkc).2]
  have h_12_WW : 1 ≤ u_c →
      Nat.gcd W_W G_tot' =
        (Nat.gcd u_c G₀₀ * Nat.gcd (u_c + 1) G₀₀ * Nat.gcd (2 * u_c + 1) G₀₀) *
        (Nat.gcd u_c G₀₁' * Nat.gcd (u_c - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₀₁')) *
        (Nat.gcd u_c G₁₀' * Nat.gcd (u_c - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₁₀')) *
        (Nat.gcd u_c G₂₂' * Nat.gcd (2 * u_c - 1) G₂₂' * Nat.gcd (2 * u_c + 1) G₂₂') := by
    intro hu
    rw [h_mul4' W_W, h_344_G00.2.2.1.2,
        (h_345_01'_10'.2.2.1 hu).1.2, (h_345_01'_10'.2.2.1 hu).2.2, (h_345_22'.2.2.1 hu).2]
  have h_12_WU : 1 ≤ t_a →
      Nat.gcd W_U G_tot' =
        (Nat.gcd t_a G₀₀ * Nat.gcd (t_a + 1) G₀₀ * Nat.gcd (2 * t_a + 1) G₀₀) *
        (Nat.gcd t_a G₀₁' * Nat.gcd (t_a - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₀₁')) *
        (Nat.gcd t_a G₁₀' * Nat.gcd (t_a - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₁₀')) *
        (Nat.gcd t_a G₂₂' * Nat.gcd (2 * t_a - 1) G₂₂' * Nat.gcd (2 * t_a + 1) G₂₂') := by
    intro hta
    rw [h_mul4' W_U, h_344_G00.1.2,
        (h_345_01'_10'.2.2.2 hta).1.2, (h_345_01'_10'.2.2.2 hta).2.2, (h_345_22'.2.2.2 hta).2]
  -- 2. Middle-shift G_tot'-factored resonant-window multiplicative GCD decompositions
  have h_mid_WUbar :
      Nat.gcd W_Ubar G_tot' =
        Nat.gcd (tbar_a + 1) G_tot' *
        (Nat.gcd tbar_a G₀₀ * Nat.gcd (2 * tbar_a + 1) G₀₀) *
        (Nat.gcd tbar_a (Nat.gcd 6 G₀₁') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₀₁')) *
        (Nat.gcd tbar_a (Nat.gcd 6 G₁₀') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₁₀')) *
        (Nat.gcd (2 * tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 3) G₂₂') := by
    rw [h_12_WUbar, h_mul4' (tbar_a + 1)]; ring
  have h_mid_WWbar : 1 ≤ k_c →
      Nat.gcd W_Wbar G_tot' =
        Nat.gcd (r_c + 1) G_tot' *
        (Nat.gcd r_c G₀₀ * Nat.gcd (2 * r_c + 1) G₀₀) *
        (Nat.gcd r_c (Nat.gcd 6 G₀₁') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₀₁')) *
        (Nat.gcd r_c (Nat.gcd 6 G₁₀') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₁₀')) *
        (Nat.gcd (2 * r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 3) G₂₂') := by
    intro hkc
    rw [h_12_WWbar hkc, h_mul4' (r_c + 1)]; ring
  have h_mid_WW : 1 ≤ u_c →
      Nat.gcd W_W G_tot' =
        Nat.gcd u_c G_tot' *
        (Nat.gcd (u_c + 1) G₀₀ * Nat.gcd (2 * u_c + 1) G₀₀) *
        (Nat.gcd (u_c - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₀₁')) *
        (Nat.gcd (u_c - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₁₀')) *
        (Nat.gcd (2 * u_c - 1) G₂₂' * Nat.gcd (2 * u_c + 1) G₂₂') := by
    intro hu
    rw [h_12_WW hu, h_mul4' u_c]; ring
  have h_mid_WU : 1 ≤ t_a →
      Nat.gcd W_U G_tot' =
        Nat.gcd t_a G_tot' *
        (Nat.gcd (t_a + 1) G₀₀ * Nat.gcd (2 * t_a + 1) G₀₀) *
        (Nat.gcd (t_a - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₀₁')) *
        (Nat.gcd (t_a - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₁₀')) *
        (Nat.gcd (2 * t_a - 1) G₂₂' * Nat.gcd (2 * t_a + 1) G₂₂') := by
    intro hta
    rw [h_12_WU hta, h_mul4' t_a]; ring
  -- 3. Dual middle-shift conservation across (G_tot, G_tot')
  have h_dvd_mul4 : ∀ M A B C D W : ℕ, W = M * A * B * C * D → M ∣ W := by
    intro M A B C D W hW
    rw [hW]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right M A) B) C) D
  exact ⟨⟨⟨h_12_WUbar, h_12_WWbar, h_12_WW, h_12_WU⟩,
          ⟨h_mid_WUbar, h_mid_WWbar, h_mid_WW, h_mid_WU⟩⟩,
         ⟨⟨⟨h_dvd_mul4 _ _ _ _ _ _ h_328_mid.1.1,
            fun hta => h_dvd_mul4 _ _ _ _ _ _ (h_mid_WU hta)⟩,
           ⟨h_dvd_mul4 _ _ _ _ _ _ h_328_mid.1.2,
            h_dvd_mul4 _ _ _ _ _ _ h_mid_WUbar⟩⟩,
          ⟨⟨h_dvd_mul4 _ _ _ _ _ _ h_328_mid.2.1,
            fun hu => h_dvd_mul4 _ _ _ _ _ _ (h_mid_WW hu)⟩,
           fun hkc => ⟨h_dvd_mul4 _ _ _ _ _ _ (h_328_mid.2.2 hkc),
                       h_dvd_mul4 _ _ _ _ _ _ (h_mid_WWbar hkc)⟩⟩⟩⟩

/-- **Three-Layer Complementary Reflection and Cross-Domain $3 \times 3$ Orthogonality across
$G_{\text{tot}}'$ Theorem (Theorem 351)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Primal ($\bar{t}_a + t_a = b$) and Floor ($r_c + u_c = d$) Upper-Shifted Complementary Reflections**:
   - Under $1 \le t_a$, $(\bar{t}_a + 1, \bar{t}_a, 2 \bar{t}_a + 1)$ and $(t_a - 1, t_a, 2 t_a - 1)$
     are exact reflections under $x \mapsto b - x$, and
     $\gcd((t_a - 1) t_a (2 t_a - 1), b) = \gcd(\bar{t}_a (\bar{t}_a + 1)(2 \bar{t}_a + 1), b)
     = \gcd(b, q(q - 1)(2q - 1)) = \gcd(b, G_{\text{tot}}') \cdot \gcd(b, 2q - 1)$.
   - Under $1 \le u_c$, $(r_c + 1, r_c, 2 r_c + 1)$ and $(u_c - 1, u_c, 2 u_c - 1)$
     are exact reflections under $x \mapsto d - x$, and
     $\gcd((u_c - 1) u_c (2 u_c - 1), d) = \gcd(r_c (r_c + 1)(2 r_c + 1), d)
     = \gcd(p(p + 1)(2p + 1), d) = \gcd(d, G_{\text{tot}}') \cdot \gcd(2p + 1, d)$.
2. **Unconditional Complementary Remainder Divisibility and Coprimality across $(G_{00}, G_{01}', G_{10}', G_{22}')$**:
   - $\gcd(\bar{t}_a, b) \mid G_{00}$, $\gcd(\bar{t}_a + 1, b) \mid G_{01}'$,
     $\gcd(r_c, d) \mid G_{00}$, $\gcd(r_c + 1, d) \mid G_{10}'$,
   - $(\gcd(\bar{t}_a, b), \gcd(\bar{t}_a + 1, b), \gcd(2 \bar{t}_a + 1, b))$ are coprime to $G_{10}'$ and $G_{22}'$,
   - $(\gcd(r_c, d), \gcd(r_c + 1, d), \gcd(2 r_c + 1, d))$ are coprime to $G_{01}'$ and $G_{22}'$.
3. **Cross-Domain $3 \times 3$ Complementary Remainder Orthogonality and Triple GCD Collapse to $\gcd(b, d)$**:
   Between $(A_0', A_1', A_2') = (\gcd(\bar{t}_a, b), \gcd(\bar{t}_a + 1, b), \gcd(2 \bar{t}_a + 1, b))$
   and $(B_0', B_1', B_2') = (\gcd(r_c, d), \gcd(r_c + 1, d), \gcd(2 r_c + 1, d))$,
   $A_1', A_2'$ are coprime to $d$, $B_1', B_2'$ are coprime to $b$, all 8 off-origin pairs
   $(i, j) \ne (0, 0)$ are coprime, $\gcd(A_0', B_0') = \gcd(b, d)$, and the joint GCD of the
   full mod-$b$ and mod-$d$ complementary Form I triples collapses to $\gcd(b, d)$. -/
theorem three_layer_complementary_reflection_and_cross_domain_orthogonality_prime_of_lt_Q₃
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
    let G₀₁' := Nat.gcd p (q - 1)
    let G₁₀' := Nat.gcd (p + 1) q
    let G₂₂' := Nat.gcd (2 * p + 1) (2 * q - 1)
    let G_tot' := G₀₀ * G₀₁' * G₁₀' * G₂₂'
    q = c * d →
    -- 1. Primal (tbar_a + t_a = b) and floor (r_c + u_c = d) upper-shifted complementary reflections
    (((1 ≤ t_a →
       ((tbar_a + 1) + (t_a - 1) = b ∧ (2 * tbar_a + 1) + (2 * t_a - 1) = 2 * b) ∧
       (Nat.gcd (tbar_a + 1) (t_a - 1) = Nat.gcd (tbar_a + 1) b ∧
        Nat.gcd (tbar_a + 1) b = Nat.gcd (t_a - 1) b ∧
        Nat.gcd (tbar_a + 1) b = Nat.gcd b G₀₁') ∧
       (Nat.gcd (2 * tbar_a + 1) (2 * t_a - 1) = Nat.gcd (2 * tbar_a + 1) b ∧
        Nat.gcd (2 * tbar_a + 1) b = Nat.gcd (2 * t_a - 1) b ∧
        Nat.gcd (2 * tbar_a + 1) b = Nat.gcd b (2 * q - 1)) ∧
       (Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) b =
          Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) b ∧
        Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) b =
          Nat.gcd b (q * (q - 1) * (2 * q - 1)) ∧
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) b =
          Nat.gcd b G_tot' * Nat.gcd b (2 * q - 1))) ∧
      (1 ≤ u_c →
       ((r_c + 1) + (u_c - 1) = d ∧ (2 * r_c + 1) + (2 * u_c - 1) = 2 * d) ∧
       (Nat.gcd (r_c + 1) (u_c - 1) = Nat.gcd (r_c + 1) d ∧
        Nat.gcd (r_c + 1) d = Nat.gcd (u_c - 1) d ∧
        Nat.gcd (r_c + 1) d = Nat.gcd d G₁₀') ∧
       (Nat.gcd (2 * r_c + 1) (2 * u_c - 1) = Nat.gcd (2 * r_c + 1) d ∧
        Nat.gcd (2 * r_c + 1) d = Nat.gcd (2 * u_c - 1) d ∧
        Nat.gcd (2 * r_c + 1) d = Nat.gcd (2 * p + 1) d) ∧
       (Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) d =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) d ∧
        Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) d =
          Nat.gcd (p * (p + 1) * (2 * p + 1)) d ∧
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) d =
          Nat.gcd d G_tot' * Nat.gcd (2 * p + 1) d))) ∧
     -- 2. Unconditional complementary remainder divisibility and coprimality across (G₀₀, G₀₁', G₁₀', G₂₂')
     (((Nat.gcd tbar_a b ∣ G₀₀ ∧ Nat.gcd (tbar_a + 1) b ∣ G₀₁') ∧
       (Nat.gcd r_c d ∣ G₀₀ ∧ Nat.gcd (r_c + 1) d ∣ G₁₀')) ∧
      ((Nat.Coprime (Nat.gcd tbar_a b) G₁₀' ∧
        Nat.Coprime (Nat.gcd (tbar_a + 1) b) G₁₀' ∧
        Nat.Coprime (Nat.gcd (2 * tbar_a + 1) b) G₁₀') ∧
       (Nat.Coprime (Nat.gcd r_c d) G₀₁' ∧
        Nat.Coprime (Nat.gcd (r_c + 1) d) G₀₁' ∧
        Nat.Coprime (Nat.gcd (2 * r_c + 1) d) G₀₁') ∧
       (Nat.Coprime (Nat.gcd tbar_a b) G₂₂' ∧
        Nat.Coprime (Nat.gcd (tbar_a + 1) b) G₂₂' ∧
        Nat.Coprime (Nat.gcd (2 * tbar_a + 1) b) G₂₂') ∧
       (Nat.Coprime (Nat.gcd r_c d) G₂₂' ∧
        Nat.Coprime (Nat.gcd (r_c + 1) d) G₂₂' ∧
        Nat.Coprime (Nat.gcd (2 * r_c + 1) d) G₂₂')))) ∧
    -- 3. Cross-domain 3x3 complementary remainder orthogonality and triple GCD collapse to gcd(b, d)
    ((((Nat.Coprime (Nat.gcd (tbar_a + 1) b) d ∧ Nat.Coprime (Nat.gcd (2 * tbar_a + 1) b) d) ∧
       (Nat.Coprime (Nat.gcd (r_c + 1) d) b ∧ Nat.Coprime (Nat.gcd (2 * r_c + 1) d) b)) ∧
      ((Nat.Coprime (Nat.gcd (tbar_a + 1) b) (Nat.gcd r_c d) ∧
        Nat.Coprime (Nat.gcd (tbar_a + 1) b) (Nat.gcd (r_c + 1) d) ∧
        Nat.Coprime (Nat.gcd (tbar_a + 1) b) (Nat.gcd (2 * r_c + 1) d)) ∧
       (Nat.Coprime (Nat.gcd (2 * tbar_a + 1) b) (Nat.gcd r_c d) ∧
        Nat.Coprime (Nat.gcd (2 * tbar_a + 1) b) (Nat.gcd (r_c + 1) d) ∧
        Nat.Coprime (Nat.gcd (2 * tbar_a + 1) b) (Nat.gcd (2 * r_c + 1) d)) ∧
       (Nat.Coprime (Nat.gcd tbar_a b) (Nat.gcd (r_c + 1) d) ∧
        Nat.Coprime (Nat.gcd tbar_a b) (Nat.gcd (2 * r_c + 1) d)))) ∧
     (Nat.gcd (Nat.gcd tbar_a b) (Nat.gcd r_c d) = Nat.gcd b d ∧
      Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) b)
        (Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) d) = Nat.gcd b d ∧
      Nat.gcd (Nat.gcd b (q * (q - 1) * (2 * q - 1)))
        (Nat.gcd (p * (p + 1) * (2 * p + 1)) d) = Nat.gcd b d)) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁' G₁₀' G₂₂' G_tot' hq_fac
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_diag.1.1.1
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  clear h_diag
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have hq_pos : 1 ≤ q := by
    have hbqa : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
    omega
  have hq1_add : (q - 1) + 1 = q := by omega
  have h2q1_add : (2 * q - 1) + 1 = 2 * q := by omega
  have h_tbar_ta : tbar_a + t_a = b := by omega
  have h_328 := three_layer_complementary_remainder_reflection_and_middle_shift_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_refl := h_328.1.1
  have h_328_pr := h_328.1.2.1
  have h_328_fl := h_328.1.2.2
  clear h_328
  have h_332 := three_layer_cross_domain_complementary_orthogonality_and_divisor_gcd_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_00_bd := h_332.1.1.2.1
  clear h_332
  have h_341 := three_layer_complementary_window_divisor_congruences_and_fourfold_cross_domain_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_341_b := h_341.1.1
  have h_341_d := h_341.1.2
  clear h_341
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_346_abs := h_346.2.1
  clear h_346
  have h_gcd_orth : ∀ A₀ A' B₀ B' : ℕ, Nat.Coprime A' B₀ → Nat.Coprime A₀ B' → Nat.Coprime A' B' →
      Nat.gcd (A₀ * A') (B₀ * B') = Nat.gcd A₀ B₀ := by
    intro A₀ A' B₀ B' hc1 hc2 hc3
    apply Nat.dvd_antisymm
    · have h1 : Nat.gcd (A₀ * A') (B₀ * B') ∣ A₀ * A' := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (A₀ * A') (B₀ * B') ∣ B₀ * B' := Nat.gcd_dvd_right _ _
      have hcA' : Nat.Coprime (Nat.gcd (A₀ * A') (B₀ * B')) A' :=
        (hc1.mul_right hc3).symm.coprime_dvd_left h2
      have hdA0 : Nat.gcd (A₀ * A') (B₀ * B') ∣ A₀ := hcA'.dvd_of_dvd_mul_right h1
      have hcB' : Nat.Coprime (Nat.gcd (A₀ * A') (B₀ * B')) B' :=
        hc2.coprime_dvd_left hdA0
      have hdB0 : Nat.gcd (A₀ * A') (B₀ * B') ∣ B₀ := hcB'.dvd_of_dvd_mul_right h2
      exact Nat.dvd_gcd hdA0 hdB0
    · exact Nat.dvd_gcd
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_left A₀ B₀) A')
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right A₀ B₀) B')
  -- 1. Primal (tbar_a + t_a = b) and floor (r_c + u_c = d) upper-shifted complementary reflections
  have h_tbar1_bG01' : Nat.gcd (tbar_a + 1) b = Nat.gcd b G₀₁' :=
    h_341_b.1.2.1.trans h_346_abs.1.1.2.1.symm
  have h_rc1_dG10' : Nat.gcd (r_c + 1) d = Nat.gcd d G₁₀' :=
    h_341_d.1.2.1.trans h_346_abs.2.1.1.2.1.symm
  have h_tbar_tr_Gtot' :
      Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) b =
        Nat.gcd b G_tot' * Nat.gcd b (2 * q - 1) := by
    rw [h_341_b.2.1.1, ← h_346_abs.1.2.1.2.1]
  have h_rc_tr_Gtot' :
      Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) d =
        Nat.gcd d G_tot' * Nat.gcd (2 * p + 1) d := by
    rw [h_341_d.2.1.1, ← h_346_abs.2.1.2.1.2.1]
  have h_pr_refl : 1 ≤ t_a →
      ((tbar_a + 1) + (t_a - 1) = b ∧ (2 * tbar_a + 1) + (2 * t_a - 1) = 2 * b) ∧
      (Nat.gcd (tbar_a + 1) (t_a - 1) = Nat.gcd (tbar_a + 1) b ∧
       Nat.gcd (tbar_a + 1) b = Nat.gcd (t_a - 1) b ∧
       Nat.gcd (tbar_a + 1) b = Nat.gcd b G₀₁') ∧
      (Nat.gcd (2 * tbar_a + 1) (2 * t_a - 1) = Nat.gcd (2 * tbar_a + 1) b ∧
       Nat.gcd (2 * tbar_a + 1) b = Nat.gcd (2 * t_a - 1) b ∧
       Nat.gcd (2 * tbar_a + 1) b = Nat.gcd b (2 * q - 1)) ∧
      (Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) b =
         Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) b ∧
       Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) b =
         Nat.gcd b (q * (q - 1) * (2 * q - 1)) ∧
       Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) b =
         Nat.gcd b G_tot' * Nat.gcd b (2 * q - 1)) := by
    intro hta
    have hr := h_refl tbar_a t_a b hta h_tbar_ta
    have htr_eq : Nat.gcd ((t_a - 1) * t_a * (2 * t_a - 1)) b =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) b :=
      hr.2.2.2.2.2.trans hr.2.2.2.2.1.symm
    exact ⟨hr.1,
           ⟨hr.2.2.1.1, hr.2.2.1.2, h_tbar1_bG01'⟩,
           ⟨hr.2.2.2.1.1, hr.2.2.2.1.2, h_341_b.1.2.2⟩,
           ⟨htr_eq, htr_eq.trans h_341_b.2.1.2.1, h_tbar_tr_Gtot'⟩⟩
  have h_fl_refl : 1 ≤ u_c →
      ((r_c + 1) + (u_c - 1) = d ∧ (2 * r_c + 1) + (2 * u_c - 1) = 2 * d) ∧
      (Nat.gcd (r_c + 1) (u_c - 1) = Nat.gcd (r_c + 1) d ∧
       Nat.gcd (r_c + 1) d = Nat.gcd (u_c - 1) d ∧
       Nat.gcd (r_c + 1) d = Nat.gcd d G₁₀') ∧
      (Nat.gcd (2 * r_c + 1) (2 * u_c - 1) = Nat.gcd (2 * r_c + 1) d ∧
       Nat.gcd (2 * r_c + 1) d = Nat.gcd (2 * u_c - 1) d ∧
       Nat.gcd (2 * r_c + 1) d = Nat.gcd (2 * p + 1) d) ∧
      (Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) d =
         Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) d ∧
       Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) d =
         Nat.gcd (p * (p + 1) * (2 * p + 1)) d ∧
       Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) d =
         Nat.gcd d G_tot' * Nat.gcd (2 * p + 1) d) := by
    intro hu
    have hr := h_refl r_c u_c d hu h_rc_uc
    have htr_eq : Nat.gcd ((u_c - 1) * u_c * (2 * u_c - 1)) d =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) d :=
      hr.2.2.2.2.2.trans hr.2.2.2.2.1.symm
    exact ⟨hr.1,
           ⟨hr.2.2.1.1, hr.2.2.1.2, h_rc1_dG10'⟩,
           ⟨hr.2.2.2.1.1, hr.2.2.2.1.2, h_341_d.1.2.2⟩,
           ⟨htr_eq, htr_eq.trans h_341_d.2.1.2.1, h_rc_tr_Gtot'⟩⟩
  -- 2. Unconditional complementary remainder divisibility and coprimality across (G₀₀, G₀₁', G₁₀', G₂₂')
  have h_tbar_bG00 : Nat.gcd tbar_a b = Nat.gcd b G₀₀ :=
    h_341_b.1.1.trans h_346_abs.1.1.1.symm
  have h_rc_dG00 : Nat.gcd r_c d = Nat.gcd d G₀₀ :=
    h_341_d.1.1.trans h_346_abs.2.1.1.1.symm
  have hdvd_tbar_G00 : Nat.gcd tbar_a b ∣ G₀₀ := h_tbar_bG00 ▸ Nat.gcd_dvd_right b G₀₀
  have hdvd_tbar1_G01' : Nat.gcd (tbar_a + 1) b ∣ G₀₁' := h_tbar1_bG01' ▸ Nat.gcd_dvd_right b G₀₁'
  have hdvd_rc_G00 : Nat.gcd r_c d ∣ G₀₀ := h_rc_dG00 ▸ Nat.gcd_dvd_right d G₀₀
  have hdvd_rc1_G10' : Nat.gcd (r_c + 1) d ∣ G₁₀' := h_rc1_dG10' ▸ Nat.gcd_dvd_right d G₁₀'
  have hc_b_G10' := h_346_abs.1.1.2.2.1
  have hc_b_G22' := h_346_abs.1.1.2.2.2
  have hc_d_G01' := h_346_abs.2.1.1.2.2.1
  have hc_d_G22' := h_346_abs.2.1.1.2.2.2
  -- 3. Cross-domain 3x3 complementary remainder orthogonality and triple GCD collapse to gcd(b, d)
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have hc_q1_q : Nat.Coprime (q - 1) q := by
    rw [← hq1_add]
    exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (q - 1))
  have hc_2q1_q : Nat.Coprime (2 * q - 1) q := by
    rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd (2 * q - 1) q ∣ 2 * q - 1 := Nat.gcd_dvd_left (2 * q - 1) q
    have h2 : Nat.gcd (2 * q - 1) q ∣ (2 * q - 1) + 1 := by
      rw [h2q1_add]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right (2 * q - 1) q) 2
    exact (Nat.dvd_add_right h1).mp h2
  have hc_p1_p : Nat.Coprime (p + 1) p :=
    ((Nat.coprime_self_add_right).mpr (Nat.coprime_one_right p)).symm
  have hc_2p1_p : Nat.Coprime (2 * p + 1) p := by
    rw [show 2 * p + 1 = 1 + 2 * p by ring, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left p
  have hc_tbar1_d : Nat.Coprime (Nat.gcd (tbar_a + 1) b) d := by
    rw [h_341_b.1.2.1]
    exact (hc_q1_q.coprime_dvd_left (Nat.gcd_dvd_right b (q - 1))).coprime_dvd_right hd_dvd_q
  have hc_2tbar1_d : Nat.Coprime (Nat.gcd (2 * tbar_a + 1) b) d := by
    rw [h_341_b.1.2.2]
    exact (hc_2q1_q.coprime_dvd_left (Nat.gcd_dvd_right b (2 * q - 1))).coprime_dvd_right hd_dvd_q
  have hc_rc1_b : Nat.Coprime (Nat.gcd (r_c + 1) d) b := by
    rw [h_341_d.1.2.1]
    exact (hc_p1_p.coprime_dvd_left (Nat.gcd_dvd_left (p + 1) d)).coprime_dvd_right hb_dvd_p
  have hc_2rc1_b : Nat.Coprime (Nat.gcd (2 * r_c + 1) d) b := by
    rw [h_341_d.1.2.2]
    exact (hc_2p1_p.coprime_dvd_left (Nat.gcd_dvd_left (2 * p + 1) d)).coprime_dvd_right hb_dvd_p
  have hc_10' : Nat.Coprime (Nat.gcd (tbar_a + 1) b) (Nat.gcd r_c d) :=
    hc_tbar1_d.coprime_dvd_right (Nat.gcd_dvd_right r_c d)
  have hc_11' : Nat.Coprime (Nat.gcd (tbar_a + 1) b) (Nat.gcd (r_c + 1) d) :=
    hc_tbar1_d.coprime_dvd_right (Nat.gcd_dvd_right (r_c + 1) d)
  have hc_12' : Nat.Coprime (Nat.gcd (tbar_a + 1) b) (Nat.gcd (2 * r_c + 1) d) :=
    hc_tbar1_d.coprime_dvd_right (Nat.gcd_dvd_right (2 * r_c + 1) d)
  have hc_20' : Nat.Coprime (Nat.gcd (2 * tbar_a + 1) b) (Nat.gcd r_c d) :=
    hc_2tbar1_d.coprime_dvd_right (Nat.gcd_dvd_right r_c d)
  have hc_21' : Nat.Coprime (Nat.gcd (2 * tbar_a + 1) b) (Nat.gcd (r_c + 1) d) :=
    hc_2tbar1_d.coprime_dvd_right (Nat.gcd_dvd_right (r_c + 1) d)
  have hc_22' : Nat.Coprime (Nat.gcd (2 * tbar_a + 1) b) (Nat.gcd (2 * r_c + 1) d) :=
    hc_2tbar1_d.coprime_dvd_right (Nat.gcd_dvd_right (2 * r_c + 1) d)
  have hc_01' : Nat.Coprime (Nat.gcd tbar_a b) (Nat.gcd (r_c + 1) d) :=
    hc_rc1_b.symm.coprime_dvd_left (Nat.gcd_dvd_right tbar_a b)
  have hc_02' : Nat.Coprime (Nat.gcd tbar_a b) (Nat.gcd (2 * r_c + 1) d) :=
    hc_2rc1_b.symm.coprime_dvd_left (Nat.gcd_dvd_right tbar_a b)
  have h_00'_bd : Nat.gcd (Nat.gcd tbar_a b) (Nat.gcd r_c d) = Nat.gcd b d := by
    rw [← h_328_pr.2.1.2, ← h_328_pr.2.1.1, ← h_328_fl.2.1.2, ← h_328_fl.2.1.1, h_00_bd]
  have h_tr'_bd1 :
      Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) b)
        (Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) d) = Nat.gcd b d := by
    rw [h_341_b.2.1.1, ← h_341_b.1.1, ← h_341_b.1.2.1, ← h_341_b.1.2.2,
        h_341_d.2.1.1, ← h_341_d.1.1, ← h_341_d.1.2.1, ← h_341_d.1.2.2,
        mul_assoc (Nat.gcd tbar_a b), mul_assoc (Nat.gcd r_c d),
        h_gcd_orth _ _ _ _
          (hc_10'.mul_left hc_20')
          (hc_01'.mul_right hc_02')
          ((hc_11'.mul_right hc_12').mul_left (hc_21'.mul_right hc_22')),
        h_00'_bd]
  have h_tr'_bd2 :
      Nat.gcd (Nat.gcd b (q * (q - 1) * (2 * q - 1)))
        (Nat.gcd (p * (p + 1) * (2 * p + 1)) d) = Nat.gcd b d := by
    rw [← h_341_b.2.1.2.1, ← h_341_d.2.1.2.1, h_tr'_bd1]
  exact ⟨⟨⟨h_pr_refl, h_fl_refl⟩,
          ⟨⟨⟨hdvd_tbar_G00, hdvd_tbar1_G01'⟩, ⟨hdvd_rc_G00, hdvd_rc1_G10'⟩⟩,
           ⟨⟨hc_b_G10'.coprime_dvd_left (Nat.gcd_dvd_right tbar_a b),
             hc_b_G10'.coprime_dvd_left (Nat.gcd_dvd_right (tbar_a + 1) b),
             hc_b_G10'.coprime_dvd_left (Nat.gcd_dvd_right (2 * tbar_a + 1) b)⟩,
            ⟨hc_d_G01'.coprime_dvd_left (Nat.gcd_dvd_right r_c d),
             hc_d_G01'.coprime_dvd_left (Nat.gcd_dvd_right (r_c + 1) d),
             hc_d_G01'.coprime_dvd_left (Nat.gcd_dvd_right (2 * r_c + 1) d)⟩,
            ⟨hc_b_G22'.coprime_dvd_left (Nat.gcd_dvd_right tbar_a b),
             hc_b_G22'.coprime_dvd_left (Nat.gcd_dvd_right (tbar_a + 1) b),
             hc_b_G22'.coprime_dvd_left (Nat.gcd_dvd_right (2 * tbar_a + 1) b)⟩,
            ⟨hc_d_G22'.coprime_dvd_left (Nat.gcd_dvd_right r_c d),
             hc_d_G22'.coprime_dvd_left (Nat.gcd_dvd_right (r_c + 1) d),
             hc_d_G22'.coprime_dvd_left (Nat.gcd_dvd_right (2 * r_c + 1) d)⟩⟩⟩⟩,
         ⟨⟨⟨⟨hc_tbar1_d, hc_2tbar1_d⟩, ⟨hc_rc1_b, hc_2rc1_b⟩⟩,
           ⟨⟨hc_10', hc_11', hc_12'⟩, ⟨hc_20', hc_21', hc_22'⟩, ⟨hc_01', hc_02'⟩⟩⟩,
          ⟨h_00'_bd, h_tr'_bd1, h_tr'_bd2⟩⟩⟩

/-- **Three-Layer Seven-Component Odd Global Ensemble and Consecutive-Triple Absorption
Theorem (Theorem 352)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$, let
$G_{\text{all}} := G_{00} \cdot G_{01} \cdot G_{01}' \cdot G_{10} \cdot G_{10}' \cdot G_{22} \cdot G_{22}'$:
1. **Unconditional Global Ensemble Identities and Cross-Domain Divisor Collapse**:
   - $G_{\text{tot}} \cdot G_{\text{tot}}' = G_{00} \cdot G_{\text{all}}$,
   - $\gcd(\gcd(b, G_{\text{all}}), \gcd(d, G_{\text{all}})) = \gcd(b, d)$.
2. **Odd-$(p, q)$ Seven-Component Pairwise Coprimality and Universal 7-Fold Multiplicative Decomposition**:
   When $\operatorname{Coprime}(p, 2)$ and $\operatorname{Coprime}(q, 2)$:
   - $\operatorname{Coprime}(G_{00}, G_{01} G_{10} G_{22})$, $\operatorname{Coprime}(G_{00}, G_{01}' G_{10}' G_{22}')$,
     and $\operatorname{Coprime}(G_{01} G_{10} G_{22}, G_{01}' G_{10}' G_{22}')$,
   - For all $X \in \mathbb{N}$,
     $\gcd(X, G_{\text{all}}) = \gcd(X, G_{00}) \cdot \gcd(X, G_{01}) \cdot \gcd(X, G_{01}') \cdot \gcd(X, G_{10}) \cdot \gcd(X, G_{10}') \cdot \gcd(X, G_{22}) \cdot \gcd(X, G_{22}')$,
   - For all $X \in \mathbb{N}$,
     $\gcd(X, G_{\text{tot}}) \cdot \gcd(X, G_{\text{tot}}') = \gcd(X, G_{00}) \cdot \gcd(X, G_{\text{all}})$,
   - $G_{\text{all}} \mid p(p - 1)(p + 1)(2p - 1)(2p + 1)$ and
     $G_{\text{all}} \mid q(q - 1)(q + 1)(2q - 1)(2q + 1)$.
3. **Odd-$(p, q)$ Consecutive-Triple Divisor Factorization and Complete Joint Resonant-Window Product Absorption**:
   When $\operatorname{Coprime}(p, 2)$ and $\operatorname{Coprime}(q, 2)$:
   - $\gcd(b, G_{\text{all}}) = \gcd(b, q) \cdot \gcd(b, q + 1) \cdot \gcd(b, q - 1) = \gcd(b, q(q - 1)(q + 1))$,
   - $\gcd(b, G_{\text{all}}) \mid W_U \cdot W_{\bar{U}}$ and
     $\gcd(W_U \cdot W_{\bar{U}}, \gcd(b, G_{\text{all}})) = \gcd(b, G_{\text{all}}) = \gcd(b, q(q - 1)(q + 1))$,
   - $\gcd(d, G_{\text{all}}) = \gcd(p, d) \cdot \gcd(p - 1, d) \cdot \gcd(p + 1, d) = \gcd(p(p - 1)(p + 1), d)$,
   - $\gcd(d, G_{\text{all}}) \mid W_W \cdot W_{\bar{W}}$ and
     $\gcd(W_W \cdot W_{\bar{W}}, \gcd(d, G_{\text{all}})) = \gcd(d, G_{\text{all}}) = \gcd(p(p - 1)(p + 1), d)$,
   - $\gcd(\gcd(W_U \cdot W_{\bar{U}}, \gcd(b, G_{\text{all}})), \gcd(W_W \cdot W_{\bar{W}}, \gcd(d, G_{\text{all}}))) = \gcd(b, d)$. -/
theorem three_layer_seven_component_odd_global_ensemble_and_consecutive_triple_absorption_of_lt_Q₃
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
    -- 1. Unconditional global ensemble identities and cross-domain divisor collapse
    ((G_tot * G_tot' = G₀₀ * G_all ∧
      Nat.gcd (Nat.gcd b G_all) (Nat.gcd d G_all) = Nat.gcd b d) ∧
     -- 2. Odd-(p, q) 7-component pairwise coprimality and universal 7-fold multiplicative decomposition
     (Nat.Coprime p 2 → Nat.Coprime q 2 →
      (Nat.Coprime G₀₀ (G₀₁ * G₁₀ * G₂₂) ∧
       Nat.Coprime G₀₀ (G₀₁' * G₁₀' * G₂₂') ∧
       Nat.Coprime (G₀₁ * G₁₀ * G₂₂) (G₀₁' * G₁₀' * G₂₂')) ∧
      (∀ X : ℕ,
        Nat.gcd X G_all =
          Nat.gcd X G₀₀ * Nat.gcd X G₀₁ * Nat.gcd X G₀₁' *
          Nat.gcd X G₁₀ * Nat.gcd X G₁₀' * Nat.gcd X G₂₂ * Nat.gcd X G₂₂') ∧
      (∀ X : ℕ,
        Nat.gcd X G_tot * Nat.gcd X G_tot' = Nat.gcd X G₀₀ * Nat.gcd X G_all) ∧
      (G_all ∣ p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1) ∧
       G_all ∣ q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)))) ∧
    -- 3. Odd-(p, q) consecutive-triple divisor factorization and complete joint resonant-window product absorption
    (Nat.Coprime p 2 → Nat.Coprime q 2 →
      ((Nat.gcd b G_all = Nat.gcd b q * Nat.gcd b (q + 1) * Nat.gcd b (q - 1) ∧
        Nat.gcd b G_all = Nat.gcd b (q * (q - 1) * (q + 1)) ∧
        Nat.gcd b G_all ∣ W_U * W_Ubar ∧
        Nat.gcd (W_U * W_Ubar) (Nat.gcd b G_all) = Nat.gcd b G_all ∧
        Nat.gcd (W_U * W_Ubar) (Nat.gcd b G_all) = Nat.gcd b (q * (q - 1) * (q + 1))) ∧
       (Nat.gcd d G_all = Nat.gcd p d * Nat.gcd (p - 1) d * Nat.gcd (p + 1) d ∧
        Nat.gcd d G_all = Nat.gcd (p * (p - 1) * (p + 1)) d ∧
        Nat.gcd d G_all ∣ W_W * W_Wbar ∧
        Nat.gcd (W_W * W_Wbar) (Nat.gcd d G_all) = Nat.gcd d G_all ∧
        Nat.gcd (W_W * W_Wbar) (Nat.gcd d G_all) = Nat.gcd (p * (p - 1) * (p + 1)) d)) ∧
      Nat.gcd (Nat.gcd (W_U * W_Ubar) (Nat.gcd b G_all))
        (Nat.gcd (W_W * W_Wbar) (Nat.gcd d G_all)) = Nat.gcd b d) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot G₀₁' G₁₀' G₂₂' G_tot' G_all
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have hq_pos : 1 ≤ q := by
    have hbqa : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
    omega
  have hp1_add : (p - 1) + 1 = p := by omega
  have hq1_add : (q - 1) + 1 = q := by omega
  have hp_add2 : (p - 1) + 2 = p + 1 := by omega
  have hq_add2 : (q - 1) + 2 = q + 1 := by omega
  have h_260 := combined_global_remainder_eleven_vector_grid_and_coprime_quartet_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  clear h_260
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul4 := h_317.1.1
  clear h_317
  have h_323 := three_layer_completed_horizontal_triples_and_zero_window_global_remainder_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_Gtot_dvd_p := h_323.1.2.2.1.1
  have h_Gtot_dvd_q := h_323.1.2.2.1.2.1
  clear h_323
  have h_331 := three_layer_divisor_global_remainder_absorption_and_triple_congruence_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_331_b := h_331.1.1
  have h_331_d := h_331.1.2
  clear h_331
  have h_345 := three_layer_complementary_global_cross_domain_decomposition_and_divisor_tot_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_345_abs := h_345.2
  clear h_345
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cop' := h_346.1.1
  have h_mul4' := h_346.1.2.1
  have h_Gtot'_dvd_p := h_346.1.2.2.1
  have h_Gtot'_dvd_q := h_346.1.2.2.2.1
  have h_346_abs := h_346.2.1
  clear h_346
  have h_349 := three_layer_seven_component_global_grid_and_cross_quartet_intersection_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_349_1 := h_349.1.1
  have h_349_odd := h_349.1.2.2.2.2
  clear h_349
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
  -- 1. Unconditional global ensemble identities and cross-domain divisor collapse
  have h_Gtot_mul_Gtot' : G_tot * G_tot' = G₀₀ * G_all := by
    dsimp only [G_tot, G_tot', G_all]; ring
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have hbd_G00 : Nat.gcd b d ∣ G₀₀ :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left b d) hb_dvd_p)
      (dvd_trans (Nat.gcd_dvd_right b d) hd_dvd_q)
  have hbd_Gall : Nat.gcd b d ∣ G_all := by
    dsimp only [G_all]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hbd_G00 G₀₁) G₀₁') G₁₀) G₁₀') G₂₂) G₂₂'
  have h_Gall_bd : Nat.gcd (Nat.gcd b G_all) (Nat.gcd d G_all) = Nat.gcd b d := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left b G_all))
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left d G_all))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left b d) hbd_Gall)
        (Nat.dvd_gcd (Nat.gcd_dvd_right b d) hbd_Gall)
  -- 2. Odd-(p, q) 7-component pairwise coprimality and universal 7-fold multiplicative decomposition
  have hc_q_q1 : Nat.Coprime q (q + 1) :=
    (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right q)
  have hc_p1_p : Nat.Coprime (p - 1) p := by
    rw [← hp1_add]
    exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (p - 1))
  have hc_q_2q1 : Nat.Coprime q (2 * q + 1) := by
    rw [show 2 * q + 1 = 1 + 2 * q by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right q
  have hc_00_01 : Nat.Coprime G₀₀ G₀₁ :=
    (hc_q_q1.coprime_dvd_left (Nat.gcd_dvd_right p q)).coprime_dvd_right (Nat.gcd_dvd_right p (q + 1))
  have hc_00_10 : Nat.Coprime G₀₀ G₁₀ :=
    (hc_p1_p.symm.coprime_dvd_left (Nat.gcd_dvd_left p q)).coprime_dvd_right (Nat.gcd_dvd_left (p - 1) q)
  have hc_00_22 : Nat.Coprime G₀₀ G₂₂ :=
    (hc_q_2q1.coprime_dvd_left (Nat.gcd_dvd_right p q)).coprime_dvd_right (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1))
  have hc_00_off : Nat.Coprime G₀₀ (G₀₁ * G₁₀ * G₂₂) :=
    (hc_00_01.mul_right hc_00_10).mul_right hc_00_22
  have hc_00_off' : Nat.Coprime G₀₀ (G₀₁' * G₁₀' * G₂₂') :=
    (h_cop'.1.1.mul_right h_cop'.1.2.1).mul_right h_cop'.1.2.2
  have h_Gall_split : G_all = G_tot * (G₀₁' * G₁₀' * G₂₂') := by
    dsimp only [G_all, G_tot]; ring
  have h_Gtot'_split : G_tot' = G₀₀ * (G₀₁' * G₁₀' * G₂₂') := by
    dsimp only [G_tot']; ring
  have h_part2 : Nat.Coprime p 2 → Nat.Coprime q 2 →
      (Nat.Coprime G₀₀ (G₀₁ * G₁₀ * G₂₂) ∧
       Nat.Coprime G₀₀ (G₀₁' * G₁₀' * G₂₂') ∧
       Nat.Coprime (G₀₁ * G₁₀ * G₂₂) (G₀₁' * G₁₀' * G₂₂')) ∧
      (∀ X : ℕ,
        Nat.gcd X G_all =
          Nat.gcd X G₀₀ * Nat.gcd X G₀₁ * Nat.gcd X G₀₁' *
          Nat.gcd X G₁₀ * Nat.gcd X G₁₀' * Nat.gcd X G₂₂ * Nat.gcd X G₂₂') ∧
      (∀ X : ℕ,
        Nat.gcd X G_tot * Nat.gcd X G_tot' = Nat.gcd X G₀₀ * Nat.gcd X G_all) ∧
      (G_all ∣ p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1) ∧
       G_all ∣ q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) := by
    intro hp2 hq2
    have hodd := h_349_odd hp2 hq2
    have hc_Gtot_off' : Nat.Coprime G_tot (G₀₁' * G₁₀' * G₂₂') := by
      rw [show G_tot = G₀₀ * (G₀₁ * G₁₀ * G₂₂) by dsimp only [G_tot]; ring]
      exact hc_00_off'.mul_left hodd.2.2.1
    have h_mul_off' : ∀ X : ℕ,
        Nat.gcd X (G₀₁' * G₁₀' * G₂₂') = Nat.gcd X G₀₁' * Nat.gcd X G₁₀' * Nat.gcd X G₂₂' := by
      intro X
      rw [h_gcd_mul_right X (G₀₁' * G₁₀') G₂₂' (h_cop'.2.2.1.mul_left h_cop'.2.2.2),
          h_gcd_mul_right X G₀₁' G₁₀' h_cop'.2.1]
    have h_mul7 : ∀ X : ℕ,
        Nat.gcd X G_all =
          Nat.gcd X G₀₀ * Nat.gcd X G₀₁ * Nat.gcd X G₀₁' *
          Nat.gcd X G₁₀ * Nat.gcd X G₁₀' * Nat.gcd X G₂₂ * Nat.gcd X G₂₂' := by
      intro X
      rw [h_Gall_split, h_gcd_mul_right X G_tot (G₀₁' * G₁₀' * G₂₂') hc_Gtot_off',
          h_mul4 X, h_mul_off' X]
      ring
    have h_prod_X : ∀ X : ℕ,
        Nat.gcd X G_tot * Nat.gcd X G_tot' = Nat.gcd X G₀₀ * Nat.gcd X G_all := by
      intro X
      rw [h_mul4 X, h_mul4' X, h_mul7 X]; ring
    have hd_Gtot_p5 : G_tot ∣ p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1) := by
      have heq : p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1) =
          (p * (p - 1) * (2 * p - 1)) * ((p + 1) * (2 * p + 1)) := by ring
      rw [heq]; exact dvd_mul_of_dvd_left h_Gtot_dvd_p _
    have hd_off'_p5 : G₀₁' * G₁₀' * G₂₂' ∣ p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1) := by
      have hd1 : G₀₁' * G₁₀' * G₂₂' ∣ G_tot' := ⟨G₀₀, by rw [h_Gtot'_split, mul_comm]⟩
      have heq : p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1) =
          (p * (p + 1) * (2 * p + 1)) * ((p - 1) * (2 * p - 1)) := by ring
      rw [heq]; exact dvd_mul_of_dvd_left (dvd_trans hd1 h_Gtot'_dvd_p) _
    have hd_Gall_p5 : G_all ∣ p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1) := by
      rw [h_Gall_split]
      exact hc_Gtot_off'.mul_dvd_of_dvd_of_dvd hd_Gtot_p5 hd_off'_p5
    have hd_Gtot_q5 : G_tot ∣ q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1) := by
      have heq : q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1) =
          (q * (q + 1) * (2 * q + 1)) * ((q - 1) * (2 * q - 1)) := by ring
      rw [heq]; exact dvd_mul_of_dvd_left h_Gtot_dvd_q _
    have hd_off'_q5 : G₀₁' * G₁₀' * G₂₂' ∣ q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1) := by
      have hd1 : G₀₁' * G₁₀' * G₂₂' ∣ G_tot' := ⟨G₀₀, by rw [h_Gtot'_split, mul_comm]⟩
      have heq : q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1) =
          (q * (q - 1) * (2 * q - 1)) * ((q + 1) * (2 * q + 1)) := by ring
      rw [heq]; exact dvd_mul_of_dvd_left (dvd_trans hd1 h_Gtot'_dvd_q) _
    have hd_Gall_q5 : G_all ∣ q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1) := by
      rw [h_Gall_split]
      exact hc_Gtot_off'.mul_dvd_of_dvd_of_dvd hd_Gtot_q5 hd_off'_q5
    exact ⟨⟨hc_00_off, hc_00_off', hodd.2.2.1⟩, h_mul7, h_prod_X, ⟨hd_Gall_p5, hd_Gall_q5⟩⟩
  -- 3. Odd-(p, q) consecutive-triple divisor factorization and complete joint window product absorption
  have h_part3 : Nat.Coprime p 2 → Nat.Coprime q 2 →
      ((Nat.gcd b G_all = Nat.gcd b q * Nat.gcd b (q + 1) * Nat.gcd b (q - 1) ∧
        Nat.gcd b G_all = Nat.gcd b (q * (q - 1) * (q + 1)) ∧
        Nat.gcd b G_all ∣ W_U * W_Ubar ∧
        Nat.gcd (W_U * W_Ubar) (Nat.gcd b G_all) = Nat.gcd b G_all ∧
        Nat.gcd (W_U * W_Ubar) (Nat.gcd b G_all) = Nat.gcd b (q * (q - 1) * (q + 1))) ∧
       (Nat.gcd d G_all = Nat.gcd p d * Nat.gcd (p - 1) d * Nat.gcd (p + 1) d ∧
        Nat.gcd d G_all = Nat.gcd (p * (p - 1) * (p + 1)) d ∧
        Nat.gcd d G_all ∣ W_W * W_Wbar ∧
        Nat.gcd (W_W * W_Wbar) (Nat.gcd d G_all) = Nat.gcd d G_all ∧
        Nat.gcd (W_W * W_Wbar) (Nat.gcd d G_all) = Nat.gcd (p * (p - 1) * (p + 1)) d)) ∧
      Nat.gcd (Nat.gcd (W_U * W_Ubar) (Nat.gcd b G_all))
        (Nat.gcd (W_W * W_Wbar) (Nat.gcd d G_all)) = Nat.gcd b d := by
    intro hp2 hq2
    have hp2_res := h_part2 hp2 hq2
    have h_mul7 := hp2_res.2.1
    have hodd := h_349_odd hp2 hq2
    have h_gcd_mul_cop : ∀ x n m : ℕ, Nat.Coprime (Nat.gcd x n) (Nat.gcd x m) →
        Nat.gcd x (n * m) = Nat.gcd x n * Nat.gcd x m := by
      intro x n m hcop
      apply Nat.dvd_antisymm
      · refine dvd_trans (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right x (n * m))) ?_
        exact Nat.mul_dvd_mul
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
      · refine Nat.dvd_gcd ?_ (Nat.mul_dvd_mul (Nat.gcd_dvd_right x n) (Nat.gcd_dvd_right x m))
        exact hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left x n) (Nat.gcd_dvd_left x m)
    -- Primal b
    have h_b_Gall_1 : Nat.gcd b G_all = Nat.gcd b q * Nat.gcd b (q + 1) * Nat.gcd b (q - 1) := by
      rw [h_mul7 b,
          ← h_331_b.1.2, ← h_331_b.2.1.2, h_346_abs.1.1.2.1,
          h_331_b.2.2.2.1.1.gcd_eq_one, mul_one,
          h_346_abs.1.1.2.2.1.gcd_eq_one, mul_one,
          h_331_b.2.2.2.1.2.gcd_eq_one, mul_one,
          h_346_abs.1.1.2.2.2.gcd_eq_one, mul_one]
    have hc_bq_bq1 : Nat.Coprime (Nat.gcd b q) (Nat.gcd b (q + 1)) := by
      have hc_q_q1 : Nat.Coprime q (q + 1) := by simp
      exact (hc_q_q1.coprime_dvd_left (Nat.gcd_dvd_right b q)).coprime_dvd_right
        (Nat.gcd_dvd_right b (q + 1))
    have hc_bqsub1_bq1 : Nat.Coprime (Nat.gcd b (q - 1)) (Nat.gcd b (q + 1)) := by
      rw [← h_346_abs.1.1.2.1, h_331_b.2.1.2]
      exact (Nat.Coprime.symm (hodd.1 : Nat.Coprime G₀₁ G₀₁')).gcd_both b b
    have hc_bqqsub1_bq1 : Nat.Coprime (Nat.gcd b (q * (q - 1))) (Nat.gcd b (q + 1)) := by
      rw [← h_346_abs.1.2.1.2.2, h_346_abs.1.2.1.2.1]
      exact hc_bq_bq1.mul_left hc_bqsub1_bq1
    have h_b_Gall_2 : Nat.gcd b G_all = Nat.gcd b (q * (q - 1) * (q + 1)) := by
      rw [h_gcd_mul_cop b (q * (q - 1)) (q + 1) hc_bqqsub1_bq1,
          ← h_346_abs.1.2.1.2.2, h_346_abs.1.2.1.2.1, h_b_Gall_1]
      ring
    have h_b_Gtot_eq : Nat.gcd b G_tot = Nat.gcd b q * Nat.gcd b (q + 1) := by
      rw [h_331_b.2.2.2.2.1.1, h_331_b.1.1, h_331_b.2.1.1]
    have hd_bGall_W : Nat.gcd b G_all ∣ W_U * W_Ubar := by
      have h_split : Nat.gcd b G_all = Nat.gcd b G_tot * Nat.gcd b G₀₁' := by
        rw [h_b_Gall_1, h_b_Gtot_eq, h_346_abs.1.1.2.1]
      rw [h_split]
      have hd1 : Nat.gcd b G_tot ∣ W_U := h_345_abs.1.2.1
      have hd2 : Nat.gcd b G₀₁' ∣ W_Ubar := by
        refine dvd_trans ?_ h_346_abs.1.2.2.2.1
        refine Nat.dvd_gcd (Nat.gcd_dvd_left b G₀₁') (dvd_trans (Nat.gcd_dvd_right b G₀₁') ?_)
        exact ⟨G₀₀ * G₁₀' * G₂₂', by ring⟩
      exact Nat.mul_dvd_mul hd1 hd2
    have h_abs_b_1 : Nat.gcd (W_U * W_Ubar) (Nat.gcd b G_all) = Nat.gcd b G_all :=
      Nat.gcd_eq_right hd_bGall_W
    have h_abs_b_2 : Nat.gcd (W_U * W_Ubar) (Nat.gcd b G_all) = Nat.gcd b (q * (q - 1) * (q + 1)) := by
      rw [h_abs_b_1, h_b_Gall_2]
    -- Floor d
    have h_d_Gall_1 : Nat.gcd d G_all = Nat.gcd p d * Nat.gcd (p - 1) d * Nat.gcd (p + 1) d := by
      rw [h_mul7 d,
          ← h_331_d.1.2, h_331_d.2.2.2.1.1.gcd_eq_one, mul_one,
          h_346_abs.2.1.1.2.2.1.gcd_eq_one, mul_one,
          ← h_331_d.2.1.2, h_346_abs.2.1.1.2.1,
          h_331_d.2.2.2.1.2.gcd_eq_one, mul_one,
          h_346_abs.2.1.1.2.2.2.gcd_eq_one, mul_one]
    have h_d_Gtot_eq : Nat.gcd d G_tot = Nat.gcd p d * Nat.gcd (p - 1) d := by
      rw [h_331_d.2.2.2.2.1.1, h_331_d.1.1, h_331_d.2.1.1]
    have hc_pd_p1d : Nat.Coprime (Nat.gcd p d) (Nat.gcd (p + 1) d) := by
      have hc_p_p1 : Nat.Coprime p (p + 1) := by simp
      exact (hc_p_p1.coprime_dvd_left (Nat.gcd_dvd_left p d)).coprime_dvd_right
        (Nat.gcd_dvd_left (p + 1) d)
    have hc_psub1d_p1d : Nat.Coprime (Nat.gcd (p - 1) d) (Nat.gcd (p + 1) d) := by
      rw [h_331_d.2.1.2, ← h_346_abs.2.1.1.2.1]
      exact Nat.Coprime.gcd_both d d hodd.2.1
    have hc_ppsub1d_p1d : Nat.Coprime (Nat.gcd (p * (p - 1)) d) (Nat.gcd (p + 1) d) := by
      rw [← h_331_d.2.2.2.2.1.2, h_d_Gtot_eq]
      exact hc_pd_p1d.mul_left hc_psub1d_p1d
    have h_d_Gall_2 : Nat.gcd d G_all = Nat.gcd (p * (p - 1) * (p + 1)) d := by
      rw [Nat.gcd_comm (p * (p - 1) * (p + 1)) d,
          h_gcd_mul_cop d (p * (p - 1)) (p + 1) (by
            rwa [Nat.gcd_comm d (p * (p - 1)), Nat.gcd_comm d (p + 1)]),
          Nat.gcd_comm d (p * (p - 1)), ← h_331_d.2.2.2.2.1.2, h_d_Gtot_eq,
          Nat.gcd_comm d (p + 1), h_d_Gall_1]
    have hd_dGall_W : Nat.gcd d G_all ∣ W_W * W_Wbar := by
      have h_split : Nat.gcd d G_all = Nat.gcd d G_tot * Nat.gcd d G₁₀' := by
        rw [h_d_Gall_1, h_d_Gtot_eq, h_346_abs.2.1.1.2.1]
      rw [h_split]
      have hd1 : Nat.gcd d G_tot ∣ W_W := h_345_abs.2.1.2.1
      have hd2 : Nat.gcd d G₁₀' ∣ W_Wbar := by
        refine dvd_trans ?_ h_346_abs.2.1.2.2.2.1
        refine Nat.dvd_gcd (Nat.gcd_dvd_left d G₁₀') (dvd_trans (Nat.gcd_dvd_right d G₁₀') ?_)
        exact ⟨G₀₀ * G₀₁' * G₂₂', by ring⟩
      exact Nat.mul_dvd_mul hd1 hd2
    have h_abs_d_1 : Nat.gcd (W_W * W_Wbar) (Nat.gcd d G_all) = Nat.gcd d G_all :=
      Nat.gcd_eq_right hd_dGall_W
    have h_abs_d_2 : Nat.gcd (W_W * W_Wbar) (Nat.gcd d G_all) = Nat.gcd (p * (p - 1) * (p + 1)) d := by
      rw [h_abs_d_1, h_d_Gall_2]
    have h_abs_bd :
        Nat.gcd (Nat.gcd (W_U * W_Ubar) (Nat.gcd b G_all))
          (Nat.gcd (W_W * W_Wbar) (Nat.gcd d G_all)) = Nat.gcd b d := by
      rw [h_abs_b_1, h_abs_d_1, h_Gall_bd]
    exact ⟨⟨⟨h_b_Gall_1, h_b_Gall_2, hd_bGall_W, h_abs_b_1, h_abs_b_2⟩,
            ⟨h_d_Gall_1, h_d_Gall_2, hd_dGall_W, h_abs_d_1, h_abs_d_2⟩⟩,
           h_abs_bd⟩
  exact ⟨⟨⟨h_Gtot_mul_Gtot', h_Gall_bd⟩, h_part2⟩, h_part3⟩

/-- **Three-Layer Consecutive-Remainder Triple Divisor Reduction and Odd Window Ensemble
Theorem (Theorem 353)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Unconditional Consecutive-Remainder Triple Additive Conservation and Divisor GCD Reductions**:
   - $((q - 1) q (q + 1) + (\bar{t}_a - 1) \bar{t}_a (\bar{t}_a + 1)) + b (q_a + 1) (\bar{t}_a + 1) (q + 1)
     = b (q_a + 1) (q (q + 1) + (\bar{t}_a + 1) \bar{t}_a)$,
   - $\gcd(b, q(q - 1)(q + 1)) = \gcd(b, (\bar{t}_a - 1) \bar{t}_a (\bar{t}_a + 1))$,
   - When $1 \le t_a$:
     $((t_a - 1) t_a (t_a + 1) + (\bar{t}_a - 1) \bar{t}_a (\bar{t}_a + 1)) + b (\bar{t}_a + 1) (t_a + 1)
     = b (t_a (t_a + 1) + (\bar{t}_a + 1) \bar{t}_a)$,
     $\gcd(b, q(q - 1)(q + 1)) = \gcd(b, (t_a - 1) t_a (t_a + 1))$, and
     $\gcd(b, (t_a - 1) t_a (t_a + 1)) = \gcd(b, (\bar{t}_a - 1) \bar{t}_a (\bar{t}_a + 1))$,
   - $\gcd(p(p - 1)(p + 1), d) = \gcd((r_c - 1) r_c (r_c + 1), d)$,
   - When $1 \le u_c$:
     $((p - 1) p (p + 1) + (u_c - 1) u_c (u_c + 1)) + d p_c (u_c + 1) (p + 1)
     = d p_c (p (p + 1) + (u_c + 1) u_c)$,
     $((r_c - 1) r_c (r_c + 1) + (u_c - 1) u_c (u_c + 1)) + d (u_c + 1) (r_c + 1)
     = d (r_c (r_c + 1) + (u_c + 1) u_c)$,
     $\gcd(p(p - 1)(p + 1), d) = \gcd((u_c - 1) u_c (u_c + 1), d)$, and
     $\gcd((r_c - 1) r_c (r_c + 1), d) = \gcd((u_c - 1) u_c (u_c + 1), d)$,
   - $\gcd(\gcd(b, (\bar{t}_a - 1) \bar{t}_a (\bar{t}_a + 1)), \gcd((r_c - 1) r_c (r_c + 1), d)) = \gcd(b, d)$.
2. **Odd-$(p, q)$ Centered-Remainder Triple Factorization of $\gcd(b, G_{\text{all}})$ and $\gcd(d, G_{\text{all}})$**:
   When $\operatorname{Coprime}(p, 2)$ and $\operatorname{Coprime}(q, 2)$:
   - $\gcd(b, G_{\text{all}}) = \gcd(b, (\bar{t}_a - 1) \bar{t}_a (\bar{t}_a + 1))
     = \gcd(b, \bar{t}_a) \cdot \gcd(b, \bar{t}_a - 1) \cdot \gcd(b, \bar{t}_a + 1)$,
   - When $1 \le t_a$,
     $\gcd(b, G_{\text{all}}) = \gcd(b, (t_a - 1) t_a (t_a + 1))
     = \gcd(t_a, \bar{t}_a) \cdot \gcd(t_a + 1, \bar{t}_a - 1) \cdot \gcd(t_a - 1, \bar{t}_a + 1)$,
   - $\gcd(d, G_{\text{all}}) = \gcd((r_c - 1) r_c (r_c + 1), d)
     = \gcd(r_c, d) \cdot \gcd(r_c - 1, d) \cdot \gcd(r_c + 1, d)$,
   - When $1 \le u_c$,
     $\gcd(d, G_{\text{all}}) = \gcd((u_c - 1) u_c (u_c + 1), d)
     = \gcd(r_c, u_c) \cdot \gcd(r_c - 1, u_c + 1) \cdot \gcd(r_c + 1, u_c - 1)$.
3. **Odd-$(p, q)$ Seven-Component Resonant-Window Decompositions $\gcd(W, G_{\text{all}})$ and Cross-Quartet Window Product Laws**:
   When $\operatorname{Coprime}(p, 2)$ and $\operatorname{Coprime}(q, 2)$:
   - For each $W \in \{W_U, W_{\bar{U}}, W_W, W_{\bar{W}}\}$,
     $\gcd(W, G_{\text{tot}}) \cdot \gcd(W, G_{\text{tot}}') = \gcd(W, G_{00}) \cdot \gcd(W, G_{\text{all}})$,
   - Explicit 7-component remainder-polynomial formulas for $\gcd(W_{\bar{U}}, G_{\text{all}})$ (unconditionally),
     $\gcd(W_U, G_{\text{all}})$ (for $1 \le t_a$), $\gcd(W_W, G_{\text{all}})$ (for $1 \le u_c$),
     and $\gcd(W_{\bar{W}}, G_{\text{all}})$ (for $1 \le k_c$). -/
theorem three_layer_consecutive_remainder_triple_divisor_reduction_and_odd_window_ensemble_of_lt_Q₃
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
    -- 1. Unconditional consecutive-remainder triple additive conservation and divisor GCD reductions
    ((((((q - 1) * q * (q + 1) + (tbar_a - 1) * tbar_a * (tbar_a + 1)) +
          b * (q_a + 1) * (tbar_a + 1) * (q + 1) =
          b * (q_a + 1) * (q * (q + 1) + (tbar_a + 1) * tbar_a) ∧
        Nat.gcd b (q * (q - 1) * (q + 1)) = Nat.gcd b ((tbar_a - 1) * tbar_a * (tbar_a + 1))) ∧
       (1 ≤ t_a →
        ((t_a - 1) * t_a * (t_a + 1) + (tbar_a - 1) * tbar_a * (tbar_a + 1)) +
          b * (tbar_a + 1) * (t_a + 1) =
          b * (t_a * (t_a + 1) + (tbar_a + 1) * tbar_a) ∧
        Nat.gcd b (q * (q - 1) * (q + 1)) = Nat.gcd b ((t_a - 1) * t_a * (t_a + 1)) ∧
        Nat.gcd b ((t_a - 1) * t_a * (t_a + 1)) = Nat.gcd b ((tbar_a - 1) * tbar_a * (tbar_a + 1)))) ∧
      (Nat.gcd (p * (p - 1) * (p + 1)) d = Nat.gcd ((r_c - 1) * r_c * (r_c + 1)) d ∧
       (1 ≤ u_c →
        ((p - 1) * p * (p + 1) + (u_c - 1) * u_c * (u_c + 1)) +
          d * p_c * (u_c + 1) * (p + 1) =
          d * p_c * (p * (p + 1) + (u_c + 1) * u_c) ∧
        ((r_c - 1) * r_c * (r_c + 1) + (u_c - 1) * u_c * (u_c + 1)) +
          d * (u_c + 1) * (r_c + 1) =
          d * (r_c * (r_c + 1) + (u_c + 1) * u_c) ∧
        Nat.gcd (p * (p - 1) * (p + 1)) d = Nat.gcd ((u_c - 1) * u_c * (u_c + 1)) d ∧
        Nat.gcd ((r_c - 1) * r_c * (r_c + 1)) d = Nat.gcd ((u_c - 1) * u_c * (u_c + 1)) d)) ∧
      Nat.gcd (Nat.gcd b ((tbar_a - 1) * tbar_a * (tbar_a + 1)))
        (Nat.gcd ((r_c - 1) * r_c * (r_c + 1)) d) = Nat.gcd b d) ∧
     -- 2. Odd-(p, q) centered-remainder triple factorization of gcd(b, G_all) and gcd(d, G_all)
     (Nat.Coprime p 2 → Nat.Coprime q 2 →
      ((Nat.gcd b G_all = Nat.gcd b ((tbar_a - 1) * tbar_a * (tbar_a + 1)) ∧
        Nat.gcd b G_all = Nat.gcd b tbar_a * Nat.gcd b (tbar_a - 1) * Nat.gcd b (tbar_a + 1)) ∧
       (1 ≤ t_a →
        Nat.gcd b G_all = Nat.gcd b ((t_a - 1) * t_a * (t_a + 1)) ∧
        Nat.gcd b G_all =
          Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (tbar_a - 1) * Nat.gcd (t_a - 1) (tbar_a + 1))) ∧
      ((Nat.gcd d G_all = Nat.gcd ((r_c - 1) * r_c * (r_c + 1)) d ∧
        Nat.gcd d G_all = Nat.gcd r_c d * Nat.gcd (r_c - 1) d * Nat.gcd (r_c + 1) d) ∧
       (1 ≤ u_c →
        Nat.gcd d G_all = Nat.gcd ((u_c - 1) * u_c * (u_c + 1)) d ∧
        Nat.gcd d G_all =
          Nat.gcd r_c u_c * Nat.gcd (r_c - 1) (u_c + 1) * Nat.gcd (r_c + 1) (u_c - 1))))) ∧
    -- 3. Odd-(p, q) 7-component resonant-window decompositions gcd(W, G_all) and cross-quartet window product laws
    (Nat.Coprime p 2 → Nat.Coprime q 2 →
      (Nat.gcd W_U G_tot * Nat.gcd W_U G_tot' = Nat.gcd W_U G₀₀ * Nat.gcd W_U G_all ∧
       Nat.gcd W_Ubar G_tot * Nat.gcd W_Ubar G_tot' = Nat.gcd W_Ubar G₀₀ * Nat.gcd W_Ubar G_all ∧
       Nat.gcd W_W G_tot * Nat.gcd W_W G_tot' = Nat.gcd W_W G₀₀ * Nat.gcd W_W G_all ∧
       Nat.gcd W_Wbar G_tot * Nat.gcd W_Wbar G_tot' = Nat.gcd W_Wbar G₀₀ * Nat.gcd W_Wbar G_all) ∧
      (Nat.gcd W_Ubar G_all =
         Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) G₀₀ *
         Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₀₁ *
         Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6) G₀₁' *
         Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₁₀ *
         Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6) G₁₀' *
         Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) G₂₂ *
         Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) G₂₂' ∧
       (1 ≤ t_a →
        Nat.gcd W_U G_all =
          Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) G₀₀ *
          Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₀₁ *
          Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6) G₀₁' *
          Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₁₀ *
          Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6) G₁₀' *
          Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) G₂₂ *
          Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) G₂₂') ∧
       (1 ≤ u_c →
        Nat.gcd W_W G_all =
          Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) G₀₀ *
          Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₀₁ *
          Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6) G₀₁' *
          Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₁₀ *
          Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6) G₁₀' *
          Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) G₂₂ *
          Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) G₂₂') ∧
       (1 ≤ k_c →
        Nat.gcd W_Wbar G_all =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) G₀₀ *
          Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₀₁ *
          Nat.gcd ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6) G₀₁' *
          Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₁₀ *
          Nat.gcd ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6) G₁₀' *
          Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) G₂₂ *
          Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) G₂₂'))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot G₀₁' G₁₀' G₂₂' G_tot' G_all
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_diag.1.1.1
  have h_tbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have h_bqa1_tbar : q + tbar_a = b * (q_a + 1) := by
    calc q + tbar_a = (b * q_a + t_a) + tbar_a := by rw [h_bqa_ta]
      _ = b * q_a + (t_a + tbar_a) := by ring
      _ = b * q_a + b := by rw [h_ta_tbar]
      _ = b * (q_a + 1) := by ring
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  have h_rc_pos : 1 ≤ r_c := h_diag.1.2.2.1
  have h_dkc_rc : d * k_c + r_c = p := h_diag.1.2.2.2.2
  have h_dpc_uc : p + u_c = d * p_c := by
    dsimp only [p_c]
    calc p + u_c = (d * k_c + r_c) + u_c := by rw [h_dkc_rc]
      _ = d * k_c + (r_c + u_c) := by ring
      _ = d * k_c + d := by rw [h_rc_uc]
      _ = d * (k_c + 1) := by ring
  clear h_diag
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have hq_pos : 1 ≤ q := by
    have hbqa : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
    omega
  have h_344 := three_layer_resonant_window_four_layer_global_tot_decomposition_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_344_G00 := h_344.1.1.1
  have h_344_G22 := h_344.1.1.2
  have h_344_01_10 := h_344.1.2
  clear h_344
  have h_345 := three_layer_complementary_global_cross_domain_decomposition_and_divisor_tot_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_345_22' := h_345.1.1
  have h_345_01'_10' := h_345.1.2
  clear h_345
  have h_352 := three_layer_seven_component_odd_global_ensemble_and_consecutive_triple_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_352_2 := h_352.1.2
  have h_352_3 := h_352.2
  clear h_352
  -- Helper lemmas for triple reflection and shift
  have h_triple_sum : ∀ x₁ y₁ x₂ y₂ x₃ y₃ B : ℕ,
      x₁ + y₁ = B → x₂ + y₂ = B → x₃ + y₃ = B →
      (x₁ * x₂ * x₃ + y₃ * y₂ * y₁) + B * y₁ * x₃ = B * (x₂ * x₃ + y₁ * y₂) := by
    intro x₁ y₁ x₂ y₂ x₃ y₃ B h1 h2 h3
    calc (x₁ * x₂ * x₃ + y₃ * y₂ * y₁) + B * y₁ * x₃
      _ = (x₁ * x₂ * x₃ + y₃ * y₂ * y₁) + (x₂ + y₂) * y₁ * x₃ := by rw [h2]
      _ = (x₁ + y₁) * x₂ * x₃ + y₁ * y₂ * (x₃ + y₃) := by ring
      _ = B * x₂ * x₃ + y₁ * y₂ * B := by rw [h1, h3]
      _ = B * (x₂ * x₃ + y₁ * y₂) := by ring
  have h_gcd_triple_reflect : ∀ m x₁ y₁ x₂ y₂ x₃ y₃ B : ℕ,
      m ∣ B → x₁ + y₁ = B → x₂ + y₂ = B → x₃ + y₃ = B →
      Nat.gcd m (x₁ * x₂ * x₃) = Nat.gcd m (y₃ * y₂ * y₁) := by
    intro m x₁ y₁ x₂ y₂ x₃ y₃ B hm h1 h2 h3
    have hsum := h_triple_sum x₁ y₁ x₂ y₂ x₃ y₃ B h1 h2 h3
    have hd_rhs : B ∣ (x₁ * x₂ * x₃ + y₃ * y₂ * y₁) + B * y₁ * x₃ :=
      ⟨x₂ * x₃ + y₁ * y₂, hsum⟩
    have hd_sum : m ∣ x₁ * x₂ * x₃ + y₃ * y₂ * y₁ :=
      (Nat.dvd_add_left (dvd_trans hm ⟨y₁ * x₃, by ring⟩)).mp (dvd_trans hm hd_rhs)
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right m (x₁ * x₂ * x₃))).mp
        (dvd_trans (Nat.gcd_dvd_left _ _) hd_sum)
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      exact (Nat.dvd_add_left (Nat.gcd_dvd_right m (y₃ * y₂ * y₁))).mp
        (dvd_trans (Nat.gcd_dvd_left _ _) hd_sum)
  have h_gcd_triple_shift : ∀ m r₁ r₂ r₃ A : ℕ,
      m ∣ A →
      Nat.gcd m ((A + r₁) * (A + r₂) * (A + r₃)) = Nat.gcd m (r₁ * r₂ * r₃) := by
    intro m r₁ r₂ r₃ A ⟨k, hk⟩
    have heq : (A + r₁) * (A + r₂) * (A + r₃) =
        r₁ * r₂ * r₃ + (k * (A * A + A * (r₁ + r₂ + r₃) + (r₁ * r₂ + r₁ * r₃ + r₂ * r₃))) * m := by
      rw [hk]; ring
    rw [heq, Nat.gcd_comm m _, Nat.gcd_add_mul_right_left, Nat.gcd_comm]
  -- 1. Unconditional consecutive-remainder triple additive conservation and divisor GCD reductions
  have h_q1_tbar1 : (q - 1) + (tbar_a + 1) = b * (q_a + 1) := by omega
  have h_q1_tbar_sub1 : (q + 1) + (tbar_a - 1) = b * (q_a + 1) := by omega
  have h_sum_q_tbar :
      ((q - 1) * q * (q + 1) + (tbar_a - 1) * tbar_a * (tbar_a + 1)) +
        b * (q_a + 1) * (tbar_a + 1) * (q + 1) =
        b * (q_a + 1) * (q * (q + 1) + (tbar_a + 1) * tbar_a) :=
    h_triple_sum (q - 1) (tbar_a + 1) q tbar_a (q + 1) (tbar_a - 1) (b * (q_a + 1))
      h_q1_tbar1 h_bqa1_tbar h_q1_tbar_sub1
  have h_gcd_b_q_tbar :
      Nat.gcd b (q * (q - 1) * (q + 1)) = Nat.gcd b ((tbar_a - 1) * tbar_a * (tbar_a + 1)) := by
    have h := h_gcd_triple_reflect b (q - 1) (tbar_a + 1) q tbar_a (q + 1) (tbar_a - 1) (b * (q_a + 1))
      ⟨q_a + 1, rfl⟩ h_q1_tbar1 h_bqa1_tbar h_q1_tbar_sub1
    have h1 : (q - 1) * q * (q + 1) = q * (q - 1) * (q + 1) := by ring
    rwa [h1] at h
  have h_ta_case : 1 ≤ t_a →
      ((t_a - 1) * t_a * (t_a + 1) + (tbar_a - 1) * tbar_a * (tbar_a + 1)) +
        b * (tbar_a + 1) * (t_a + 1) =
        b * (t_a * (t_a + 1) + (tbar_a + 1) * tbar_a) ∧
      Nat.gcd b (q * (q - 1) * (q + 1)) = Nat.gcd b ((t_a - 1) * t_a * (t_a + 1)) ∧
      Nat.gcd b ((t_a - 1) * t_a * (t_a + 1)) = Nat.gcd b ((tbar_a - 1) * tbar_a * (tbar_a + 1)) := by
    intro hta
    have h1 : (t_a - 1) + (tbar_a + 1) = b := by omega
    have h3 : (t_a + 1) + (tbar_a - 1) = b := by omega
    have hsum := h_triple_sum (t_a - 1) (tbar_a + 1) t_a tbar_a (t_a + 1) (tbar_a - 1) b
      h1 h_ta_tbar h3
    have h_refl := h_gcd_triple_reflect b (t_a - 1) (tbar_a + 1) t_a tbar_a (t_a + 1) (tbar_a - 1) b
      (dvd_refl b) h1 h_ta_tbar h3
    exact ⟨hsum, h_gcd_b_q_tbar.trans h_refl.symm, h_refl⟩
  have h_gcd_d_p_rc :
      Nat.gcd (p * (p - 1) * (p + 1)) d = Nat.gcd ((r_c - 1) * r_c * (r_c + 1)) d := by
    have hp_sub1 : d * k_c + (r_c - 1) = p - 1 := by omega
    have hp_add1 : d * k_c + (r_c + 1) = p + 1 := by omega
    have h := h_gcd_triple_shift d (r_c - 1) r_c (r_c + 1) (d * k_c) ⟨k_c, rfl⟩
    rw [hp_sub1, h_dkc_rc, hp_add1] at h
    have h1 : (p - 1) * p * (p + 1) = p * (p - 1) * (p + 1) := by ring
    rw [h1] at h
    rw [Nat.gcd_comm _ d, h, Nat.gcd_comm]
  have h_uc_case : 1 ≤ u_c →
      ((p - 1) * p * (p + 1) + (u_c - 1) * u_c * (u_c + 1)) +
        d * p_c * (u_c + 1) * (p + 1) =
        d * p_c * (p * (p + 1) + (u_c + 1) * u_c) ∧
      ((r_c - 1) * r_c * (r_c + 1) + (u_c - 1) * u_c * (u_c + 1)) +
        d * (u_c + 1) * (r_c + 1) =
        d * (r_c * (r_c + 1) + (u_c + 1) * u_c) ∧
      Nat.gcd (p * (p - 1) * (p + 1)) d = Nat.gcd ((u_c - 1) * u_c * (u_c + 1)) d ∧
      Nat.gcd ((r_c - 1) * r_c * (r_c + 1)) d = Nat.gcd ((u_c - 1) * u_c * (u_c + 1)) d := by
    intro hu
    have hp1_uc1 : (p - 1) + (u_c + 1) = d * p_c := by omega
    have hp1_uc_sub1 : (p + 1) + (u_c - 1) = d * p_c := by omega
    have hsum1 := h_triple_sum (p - 1) (u_c + 1) p u_c (p + 1) (u_c - 1) (d * p_c)
      hp1_uc1 h_dpc_uc hp1_uc_sub1
    have hrc1_uc1 : (r_c - 1) + (u_c + 1) = d := by omega
    have hrc1_uc_sub1 : (r_c + 1) + (u_c - 1) = d := by omega
    have hsum2 := h_triple_sum (r_c - 1) (u_c + 1) r_c u_c (r_c + 1) (u_c - 1) d
      hrc1_uc1 h_rc_uc hrc1_uc_sub1
    have h_refl :
        Nat.gcd ((r_c - 1) * r_c * (r_c + 1)) d = Nat.gcd ((u_c - 1) * u_c * (u_c + 1)) d := by
      have h := h_gcd_triple_reflect d (r_c - 1) (u_c + 1) r_c u_c (r_c + 1) (u_c - 1) d
        (dvd_refl d) hrc1_uc1 h_rc_uc hrc1_uc_sub1
      rw [Nat.gcd_comm _ d, h, Nat.gcd_comm]
    exact ⟨hsum1, hsum2, h_gcd_d_p_rc.trans h_refl, h_refl⟩
  have h_bd_collapse :
      Nat.gcd (Nat.gcd b ((tbar_a - 1) * tbar_a * (tbar_a + 1)))
        (Nat.gcd ((r_c - 1) * r_c * (r_c + 1)) d) = Nat.gcd b d := by
    rw [← h_gcd_b_q_tbar, ← h_gcd_d_p_rc]
    have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
    have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left b _))
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ d))
    · refine Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left b d) ?_)
        (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right b d))
      · exact dvd_trans (Nat.gcd_dvd_right b d)
          (dvd_trans hd_dvd_q ⟨(q - 1) * (q + 1), by ring⟩)
      · exact dvd_trans (Nat.gcd_dvd_left b d)
          (dvd_trans hb_dvd_p ⟨(p - 1) * (p + 1), by ring⟩)
  -- 2. Odd-(p, q) centered-remainder triple factorization of gcd(b, G_all) and gcd(d, G_all)
  have h_part2 : Nat.Coprime p 2 → Nat.Coprime q 2 →
      ((Nat.gcd b G_all = Nat.gcd b ((tbar_a - 1) * tbar_a * (tbar_a + 1)) ∧
        Nat.gcd b G_all = Nat.gcd b tbar_a * Nat.gcd b (tbar_a - 1) * Nat.gcd b (tbar_a + 1)) ∧
       (1 ≤ t_a →
        Nat.gcd b G_all = Nat.gcd b ((t_a - 1) * t_a * (t_a + 1)) ∧
        Nat.gcd b G_all =
          Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (tbar_a - 1) * Nat.gcd (t_a - 1) (tbar_a + 1))) ∧
      ((Nat.gcd d G_all = Nat.gcd ((r_c - 1) * r_c * (r_c + 1)) d ∧
        Nat.gcd d G_all = Nat.gcd r_c d * Nat.gcd (r_c - 1) d * Nat.gcd (r_c + 1) d) ∧
       (1 ≤ u_c →
        Nat.gcd d G_all = Nat.gcd ((u_c - 1) * u_c * (u_c + 1)) d ∧
        Nat.gcd d G_all =
          Nat.gcd r_c u_c * Nat.gcd (r_c - 1) (u_c + 1) * Nat.gcd (r_c + 1) (u_c - 1))) := by
    intro hp2 hq2
    have h352 := h_352_3 hp2 hq2
    have h_gcd_sum_mul : ∀ m x y k : ℕ, x + y = m * k → Nat.gcd m x = Nat.gcd m y := by
      intro m x y k hxy
      have hd : m ∣ x + y := ⟨k, hxy⟩
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left m x)
          ((Nat.dvd_add_right (Nat.gcd_dvd_right m x)).mp (dvd_trans (Nat.gcd_dvd_left m x) hd))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left m y)
          ((Nat.dvd_add_left (Nat.gcd_dvd_right m y)).mp (dvd_trans (Nat.gcd_dvd_left m y) hd))
    -- b
    have hb_1 : Nat.gcd b G_all = Nat.gcd b ((tbar_a - 1) * tbar_a * (tbar_a + 1)) :=
      h352.1.1.2.1.trans h_gcd_b_q_tbar
    have hb_tbar_eq : Nat.gcd b q = Nat.gcd b tbar_a :=
      h_gcd_sum_mul b q tbar_a (q_a + 1) h_bqa1_tbar
    have hb_tbar_sub1_eq : Nat.gcd b (q + 1) = Nat.gcd b (tbar_a - 1) :=
      h_gcd_sum_mul b (q + 1) (tbar_a - 1) (q_a + 1) h_q1_tbar_sub1
    have hb_tbar_add1_eq : Nat.gcd b (q - 1) = Nat.gcd b (tbar_a + 1) :=
      h_gcd_sum_mul b (q - 1) (tbar_a + 1) (q_a + 1) h_q1_tbar1
    have hb_2 : Nat.gcd b G_all = Nat.gcd b tbar_a * Nat.gcd b (tbar_a - 1) * Nat.gcd b (tbar_a + 1) := by
      rw [h352.1.1.1, hb_tbar_eq, hb_tbar_sub1_eq, hb_tbar_add1_eq]
    have hb_ta : 1 ≤ t_a →
        Nat.gcd b G_all = Nat.gcd b ((t_a - 1) * t_a * (t_a + 1)) ∧
        Nat.gcd b G_all =
          Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (tbar_a - 1) * Nat.gcd (t_a - 1) (tbar_a + 1) := by
      intro hta
      refine ⟨h352.1.1.2.1.trans (h_ta_case hta).2.1, ?_⟩
      have h0 : Nat.gcd b tbar_a = Nat.gcd t_a tbar_a := by
        rw [← h_ta_tbar, Nat.gcd_add_self_left]
      have h1_sum : (t_a + 1) + (tbar_a - 1) = b := by omega
      have h1 : Nat.gcd b (tbar_a - 1) = Nat.gcd (t_a + 1) (tbar_a - 1) := by
        rw [← h1_sum, Nat.gcd_add_self_left]
      have h2_sum : (t_a - 1) + (tbar_a + 1) = b := by omega
      have h2 : Nat.gcd b (tbar_a + 1) = Nat.gcd (t_a - 1) (tbar_a + 1) := by
        rw [← h2_sum, Nat.gcd_add_self_left]
      rw [hb_2, h0, h1, h2]
    -- d
    have hd_1 : Nat.gcd d G_all = Nat.gcd ((r_c - 1) * r_c * (r_c + 1)) d :=
      h352.1.2.2.1.trans h_gcd_d_p_rc
    have hd_rc_eq : Nat.gcd p d = Nat.gcd r_c d := by
      have hp : p = r_c + k_c * d := by linarith only [h_dkc_rc, Nat.mul_comm d k_c]
      rw [hp, Nat.gcd_add_mul_right_left]
    have hd_rc_sub1_eq : Nat.gcd (p - 1) d = Nat.gcd (r_c - 1) d := by
      have hp1_0 : d * k_c + (r_c - 1) = p - 1 := by omega
      have hp1 : p - 1 = (r_c - 1) + k_c * d := by linarith only [hp1_0, Nat.mul_comm d k_c]
      rw [hp1, Nat.gcd_add_mul_right_left]
    have hd_rc_add1_eq : Nat.gcd (p + 1) d = Nat.gcd (r_c + 1) d := by
      have hp1_0 : d * k_c + (r_c + 1) = p + 1 := by omega
      have hp1 : p + 1 = (r_c + 1) + k_c * d := by linarith only [hp1_0, Nat.mul_comm d k_c]
      rw [hp1, Nat.gcd_add_mul_right_left]
    have hd_2 : Nat.gcd d G_all = Nat.gcd r_c d * Nat.gcd (r_c - 1) d * Nat.gcd (r_c + 1) d := by
      rw [h352.1.2.1, hd_rc_eq, hd_rc_sub1_eq, hd_rc_add1_eq]
    have hd_uc : 1 ≤ u_c →
        Nat.gcd d G_all = Nat.gcd ((u_c - 1) * u_c * (u_c + 1)) d ∧
        Nat.gcd d G_all =
          Nat.gcd r_c u_c * Nat.gcd (r_c - 1) (u_c + 1) * Nat.gcd (r_c + 1) (u_c - 1) := by
      intro hu
      refine ⟨h352.1.2.2.1.trans (h_uc_case hu).2.2.1, ?_⟩
      have h0_sum : u_c + r_c = d := by omega
      have h0 : Nat.gcd r_c d = Nat.gcd r_c u_c := by
        rw [← h0_sum, Nat.gcd_add_self_right]
      have h1_sum : (u_c + 1) + (r_c - 1) = d := by omega
      have h1 : Nat.gcd (r_c - 1) d = Nat.gcd (r_c - 1) (u_c + 1) := by
        rw [← h1_sum, Nat.gcd_add_self_right]
      have h2_sum : (u_c - 1) + (r_c + 1) = d := by omega
      have h2 : Nat.gcd (r_c + 1) d = Nat.gcd (r_c + 1) (u_c - 1) := by
        rw [← h2_sum, Nat.gcd_add_self_right]
      rw [hd_2, h0, h1, h2]
    exact ⟨⟨⟨hb_1, hb_2⟩, hb_ta⟩, ⟨⟨hd_1, hd_2⟩, hd_uc⟩⟩
  -- 3. Odd-(p, q) 7-component resonant-window decompositions gcd(W, G_all) and cross-quartet window product laws
  have h_part3 : Nat.Coprime p 2 → Nat.Coprime q 2 →
      (Nat.gcd W_U G_tot * Nat.gcd W_U G_tot' = Nat.gcd W_U G₀₀ * Nat.gcd W_U G_all ∧
       Nat.gcd W_Ubar G_tot * Nat.gcd W_Ubar G_tot' = Nat.gcd W_Ubar G₀₀ * Nat.gcd W_Ubar G_all ∧
       Nat.gcd W_W G_tot * Nat.gcd W_W G_tot' = Nat.gcd W_W G₀₀ * Nat.gcd W_W G_all ∧
       Nat.gcd W_Wbar G_tot * Nat.gcd W_Wbar G_tot' = Nat.gcd W_Wbar G₀₀ * Nat.gcd W_Wbar G_all) ∧
      (Nat.gcd W_Ubar G_all =
         Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) G₀₀ *
         Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₀₁ *
         Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6) G₀₁' *
         Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6) G₁₀ *
         Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6) G₁₀' *
         Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) G₂₂ *
         Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) G₂₂' ∧
       (1 ≤ t_a →
        Nat.gcd W_U G_all =
          Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) G₀₀ *
          Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₀₁ *
          Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6) G₀₁' *
          Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6) G₁₀ *
          Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6) G₁₀' *
          Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) G₂₂ *
          Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) G₂₂') ∧
       (1 ≤ u_c →
        Nat.gcd W_W G_all =
          Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) G₀₀ *
          Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₀₁ *
          Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6) G₀₁' *
          Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6) G₁₀ *
          Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6) G₁₀' *
          Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) G₂₂ *
          Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) G₂₂') ∧
       (1 ≤ k_c →
        Nat.gcd W_Wbar G_all =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) G₀₀ *
          Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₀₁ *
          Nat.gcd ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6) G₀₁' *
          Nat.gcd (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6) G₁₀ *
          Nat.gcd ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6) G₁₀' *
          Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) G₂₂ *
          Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) G₂₂')) := by
    intro hp2 hq2
    have h352 := h_352_2 hp2 hq2
    have h_mul7 := h352.2.1
    have h_prod := h352.2.2.1
    refine ⟨⟨h_prod W_U, h_prod W_Ubar, h_prod W_W, h_prod W_Wbar⟩,
            ⟨?_, fun hta => ?_, fun hu => ?_, fun hkc => ?_⟩⟩
    · rw [h_mul7 W_Ubar, h_344_G00.2.1.1,
          h_344_01_10.2.1.1.1, h_345_01'_10'.1.1.1,
          h_344_01_10.2.1.2.1, h_345_01'_10'.1.2.1,
          h_344_G22.2.1.1, h_345_22'.1.1]
    · rw [h_mul7 W_U, h_344_G00.1.1,
          h_344_01_10.1.1.1, (h_345_01'_10'.2.2.2 hta).1.1,
          h_344_01_10.1.2.1, (h_345_01'_10'.2.2.2 hta).2.1,
          h_344_G22.1.1, (h_345_22'.2.2.2 hta).1]
    · rw [h_mul7 W_W, h_344_G00.2.2.1.1,
          h_344_01_10.2.2.1.1.1, (h_345_01'_10'.2.2.1 hu).1.1,
          h_344_01_10.2.2.1.2.1, (h_345_01'_10'.2.2.1 hu).2.1,
          h_344_G22.2.2.1.1, (h_345_22'.2.2.1 hu).1]
    · rw [h_mul7 W_Wbar, (h_344_G00.2.2.2 hkc).1,
          (h_344_01_10.2.2.2 hkc).1.1, (h_345_01'_10'.2.1 hkc).1.1,
          (h_344_01_10.2.2.2 hkc).2.1, (h_345_01'_10'.2.1 hkc).2.1,
          (h_344_G22.2.2.2 hkc).1, (h_345_22'.2.1 hkc).1]
  exact ⟨⟨⟨⟨⟨h_sum_q_tbar, h_gcd_b_q_tbar⟩, h_ta_case⟩,
           ⟨h_gcd_d_p_rc, h_uc_case⟩,
           h_bd_collapse⟩,
          h_part2⟩,
         h_part3⟩

/-- **Three-Layer Doubled-Remainder Pair and Joint Window Ensemble Theorem (Theorem 354)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Unconditional Doubled-Remainder Pair Coprimality and Divisor GCD Decompositions**:
   - $\operatorname{Coprime}(2q - 1, 2q + 1)$ and $\operatorname{Coprime}(2p - 1, 2p + 1)$,
   - $\gcd(b, (2q - 1)(2q + 1)) = \gcd(b, 2q - 1) \cdot \gcd(b, 2q + 1)
     = \gcd(b, 2\bar{t}_a + 1) \cdot \gcd(b, 2\bar{t}_a - 1) = \gcd(b, (2\bar{t}_a - 1)(2\bar{t}_a + 1))$,
   - When $1 \le t_a$,
     $\gcd(b, (2q - 1)(2q + 1)) = \gcd(2t_a - 1, 2\bar{t}_a + 1) \cdot \gcd(2t_a + 1, 2\bar{t}_a - 1)
     = \gcd(b, (2t_a - 1)(2t_a + 1))$,
   - $\gcd((2p - 1)(2p + 1), d) = \gcd(2p - 1, d) \cdot \gcd(2p + 1, d)
     = \gcd(2r_c - 1, d) \cdot \gcd(2r_c + 1, d) = \gcd((2r_c - 1)(2r_c + 1), d)$,
   - When $1 \le u_c$,
     $\gcd((2p - 1)(2p + 1), d) = \gcd(2r_c - 1, 2u_c + 1) \cdot \gcd(2r_c + 1, 2u_c - 1)
     = \gcd((2u_c - 1)(2u_c + 1), d)$.
2. **Unconditional and Odd-$(p, q)$ Complementary Window Divisor Product Identities**:
   - $\gcd(W_U, b) \cdot \gcd(W_{\bar{U}}, b)
     = \gcd(b, G_{\text{tot}}) \cdot \gcd(b, G_{\text{tot}}') \cdot \gcd(b, (2q - 1)(2q + 1))
     = \gcd(b, q) \cdot \gcd(b, q) \cdot \gcd(b, q + 1) \cdot \gcd(b, q - 1) \cdot \gcd(b, 2q + 1) \cdot \gcd(b, 2q - 1)$,
   - $\gcd(W_W, d) \cdot \gcd(W_{\bar{W}}, d)
     = \gcd(d, G_{\text{tot}}) \cdot \gcd(d, G_{\text{tot}}') \cdot \gcd((2p - 1)(2p + 1), d)
     = \gcd(p, d) \cdot \gcd(p, d) \cdot \gcd(p - 1, d) \cdot \gcd(p + 1, d) \cdot \gcd(2p - 1, d) \cdot \gcd(2p + 1, d)$,
   - When $\operatorname{Coprime}(p, 2)$ and $\operatorname{Coprime}(q, 2)$:
     $\gcd(W_U, b) \cdot \gcd(W_{\bar{U}}, b)
     = \gcd(b, G_{00}) \cdot \gcd(b, G_{\text{all}}) \cdot \gcd(b, (2q - 1)(2q + 1))
     = \gcd(b, q) \cdot \gcd(b, q(q - 1)(q + 1)) \cdot \gcd(b, (2q - 1)(2q + 1))$ and
     $\gcd(W_W, d) \cdot \gcd(W_{\bar{W}}, d)
     = \gcd(d, G_{00}) \cdot \gcd(d, G_{\text{all}}) \cdot \gcd((2p - 1)(2p + 1), d)
     = \gcd(p, d) \cdot \gcd(p(p - 1)(p + 1), d) \cdot \gcd((2p - 1)(2p + 1), d)$.
3. **Odd-$(p, q)$ Joint Complementary Resonant-Window Decompositions across $G_{\text{all}}$**:
   When $\operatorname{Coprime}(p, 2)$ and $\operatorname{Coprime}(q, 2)$:
   - Cross-quartet joint window product laws for $\gcd(W_{\bar{U}}, W_{\bar{W}})$,
     $\gcd(W_U, W_{\bar{U}})$, and $\gcd(W_W, W_{\bar{W}})$,
   - Explicit 7-component remainder-polynomial formulas for $\gcd(\gcd(W_{\bar{U}}, W_{\bar{W}}), G_{\text{all}})$
     (for $1 \le k_c$), $\gcd(\gcd(W_U, W_{\bar{U}}), G_{\text{all}})$ (for $1 \le t_a$),
     and $\gcd(\gcd(W_W, W_{\bar{W}}), G_{\text{all}})$ (for $1 \le k_c$ and $1 \le u_c$). -/
theorem three_layer_doubled_remainder_pair_and_joint_window_ensemble_of_lt_Q₃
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
    -- 1. Unconditional doubled-remainder pair coprimality and divisor GCD decompositions
    ((((Nat.Coprime (2 * q - 1) (2 * q + 1) ∧ Nat.Coprime (2 * p - 1) (2 * p + 1)) ∧
       (Nat.gcd b ((2 * q - 1) * (2 * q + 1)) = Nat.gcd b (2 * q - 1) * Nat.gcd b (2 * q + 1) ∧
        Nat.gcd b ((2 * q - 1) * (2 * q + 1)) = Nat.gcd b (2 * tbar_a + 1) * Nat.gcd b (2 * tbar_a - 1) ∧
        Nat.gcd b ((2 * q - 1) * (2 * q + 1)) = Nat.gcd b ((2 * tbar_a - 1) * (2 * tbar_a + 1)) ∧
        (1 ≤ t_a →
         Nat.gcd b ((2 * q - 1) * (2 * q + 1)) =
           Nat.gcd (2 * t_a - 1) (2 * tbar_a + 1) * Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) ∧
         Nat.gcd b ((2 * q - 1) * (2 * q + 1)) = Nat.gcd b ((2 * t_a - 1) * (2 * t_a + 1)))) ∧
       (Nat.gcd ((2 * p - 1) * (2 * p + 1)) d = Nat.gcd (2 * p - 1) d * Nat.gcd (2 * p + 1) d ∧
        Nat.gcd ((2 * p - 1) * (2 * p + 1)) d = Nat.gcd (2 * r_c - 1) d * Nat.gcd (2 * r_c + 1) d ∧
        Nat.gcd ((2 * p - 1) * (2 * p + 1)) d = Nat.gcd ((2 * r_c - 1) * (2 * r_c + 1)) d ∧
        (1 ≤ u_c →
         Nat.gcd ((2 * p - 1) * (2 * p + 1)) d =
           Nat.gcd (2 * r_c - 1) (2 * u_c + 1) * Nat.gcd (2 * r_c + 1) (2 * u_c - 1) ∧
         Nat.gcd ((2 * p - 1) * (2 * p + 1)) d = Nat.gcd ((2 * u_c - 1) * (2 * u_c + 1)) d))) ∧
      -- 2. Unconditional and odd-(p, q) complementary window divisor product identities
      ((Nat.gcd W_U b * Nat.gcd W_Ubar b =
          Nat.gcd b G_tot * Nat.gcd b G_tot' * Nat.gcd b ((2 * q - 1) * (2 * q + 1)) ∧
        Nat.gcd W_U b * Nat.gcd W_Ubar b =
          Nat.gcd b q * Nat.gcd b q * Nat.gcd b (q + 1) * Nat.gcd b (q - 1) *
          Nat.gcd b (2 * q + 1) * Nat.gcd b (2 * q - 1)) ∧
       (Nat.gcd W_W d * Nat.gcd W_Wbar d =
          Nat.gcd d G_tot * Nat.gcd d G_tot' * Nat.gcd ((2 * p - 1) * (2 * p + 1)) d ∧
        Nat.gcd W_W d * Nat.gcd W_Wbar d =
          Nat.gcd p d * Nat.gcd p d * Nat.gcd (p - 1) d * Nat.gcd (p + 1) d *
          Nat.gcd (2 * p - 1) d * Nat.gcd (2 * p + 1) d) ∧
       (Nat.Coprime p 2 → Nat.Coprime q 2 →
        (Nat.gcd W_U b * Nat.gcd W_Ubar b =
           Nat.gcd b G₀₀ * Nat.gcd b G_all * Nat.gcd b ((2 * q - 1) * (2 * q + 1)) ∧
         Nat.gcd W_U b * Nat.gcd W_Ubar b =
           Nat.gcd b q * Nat.gcd b (q * (q - 1) * (q + 1)) * Nat.gcd b ((2 * q - 1) * (2 * q + 1))) ∧
        (Nat.gcd W_W d * Nat.gcd W_Wbar d =
           Nat.gcd d G₀₀ * Nat.gcd d G_all * Nat.gcd ((2 * p - 1) * (2 * p + 1)) d ∧
         Nat.gcd W_W d * Nat.gcd W_Wbar d =
           Nat.gcd p d * Nat.gcd (p * (p - 1) * (p + 1)) d * Nat.gcd ((2 * p - 1) * (2 * p + 1)) d)))) ∧
     -- 3. Odd-(p, q) joint complementary resonant-window decompositions across G_all
     (Nat.Coprime p 2 → Nat.Coprime q 2 →
      (Nat.gcd (Nat.gcd W_Ubar W_Wbar) G_tot * Nat.gcd (Nat.gcd W_Ubar W_Wbar) G_tot' =
         Nat.gcd (Nat.gcd W_Ubar W_Wbar) G₀₀ * Nat.gcd (Nat.gcd W_Ubar W_Wbar) G_all ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G_tot * Nat.gcd (Nat.gcd W_U W_Ubar) G_tot' =
         Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ * Nat.gcd (Nat.gcd W_U W_Ubar) G_all ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G_tot * Nat.gcd (Nat.gcd W_W W_Wbar) G_tot' =
         Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ * Nat.gcd (Nat.gcd W_W W_Wbar) G_all) ∧
      ((1 ≤ k_c →
        Nat.gcd (Nat.gcd W_Ubar W_Wbar) G_all =
          Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ *
          Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₀₁ *
          Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₀₁' *
          Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₁₀ *
          Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₁₀' *
          Nat.gcd (Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))
            (r_c * (2 * r_c - 1) * (2 * r_c + 1))) G₂₂ *
          Nat.gcd (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))
            ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) G₂₂') ∧
       (1 ≤ t_a →
        Nat.gcd (Nat.gcd W_U W_Ubar) G_all =
          Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) G₀₀ *
          Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
            (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)) G₀₁ *
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)) G₀₁' *
          Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
            (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)) G₁₀ *
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)) G₁₀' *
          Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
            (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))) G₂₂ *
          Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
            ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))) G₂₂') ∧
       (1 ≤ k_c → 1 ≤ u_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) G_all =
          Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ *
          Nat.gcd (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₀₁ *
          Nat.gcd (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₀₁' *
          Nat.gcd (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₁₀ *
          Nat.gcd (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₁₀' *
          Nat.gcd (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))
            (r_c * (2 * r_c - 1) * (2 * r_c + 1))) G₂₂ *
          Nat.gcd (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1))
            ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) G₂₂')))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot G₀₁' G₁₀' G₂₂' G_tot' G_all
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_diag.1.1.1
  have h_tbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have h_bqa1_tbar : q + tbar_a = b * (q_a + 1) := by
    calc q + tbar_a = (b * q_a + t_a) + tbar_a := by rw [h_bqa_ta]
      _ = b * q_a + (t_a + tbar_a) := by ring
      _ = b * q_a + b := by rw [h_ta_tbar]
      _ = b * (q_a + 1) := by ring
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  have h_rc_pos : 1 ≤ r_c := h_diag.1.2.2.1
  have h_dkc_rc : d * k_c + r_c = p := h_diag.1.2.2.2.2
  clear h_diag
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have hq_pos : 1 ≤ q := by
    have hbqa : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
    omega
  have h_331 := three_layer_divisor_global_remainder_absorption_and_triple_congruence_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_331_b := h_331.1.1
  have h_331_d := h_331.1.2
  clear h_331
  have h_344 := three_layer_resonant_window_four_layer_global_tot_decomposition_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_344_G22 := h_344.1.1.2
  have h_344_01_10 := h_344.1.2
  clear h_344
  have h_345 := three_layer_complementary_global_cross_domain_decomposition_and_divisor_tot_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_345_abs := h_345.2
  clear h_345
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_346_abs := h_346.2.1
  clear h_346
  have h_347 := three_layer_joint_complementary_window_tot_prime_and_cross_quartet_divisor_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_347_UbWb := h_347.2.1
  have h_347_pr := h_347.2.2.1
  have h_347_fl := h_347.2.2.2
  clear h_347
  have h_348 := three_layer_cross_domain_window_tot_prime_and_consecutive_triple_divisor_synthesis_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_348_prod := h_348.2.1
  clear h_348
  have h_352 := three_layer_seven_component_odd_global_ensemble_and_consecutive_triple_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_352_2 := h_352.1.2
  have h_352_3 := h_352.2
  clear h_352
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
  have h_cop_2n : ∀ n : ℕ, 1 ≤ n → Nat.Coprime (2 * n - 1) (2 * n + 1) := by
    intro n hn
    have h1 : 2 * n - 1 = 1 + (n - 1) * 2 := by omega
    have hc2 : Nat.Coprime (2 * n - 1) 2 := by
      rw [h1, Nat.Coprime, Nat.gcd_add_mul_right_left]; rfl
    have h2 : 2 * n + 1 = 2 + (2 * n - 1) := by omega
    rw [h2, Nat.Coprime, Nat.gcd_add_self_right]
    exact hc2
  have h_gcd_sum_mul : ∀ m x y k : ℕ, x + y = m * k → Nat.gcd m x = Nat.gcd m y := by
    intro m x y k hxy
    have hd : m ∣ x + y := ⟨k, hxy⟩
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left m x)
        ((Nat.dvd_add_right (Nat.gcd_dvd_right m x)).mp (dvd_trans (Nat.gcd_dvd_left m x) hd))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left m y)
        ((Nat.dvd_add_left (Nat.gcd_dvd_right m y)).mp (dvd_trans (Nat.gcd_dvd_left m y) hd))
  -- 1. Unconditional doubled-remainder pair coprimality and divisor GCD decompositions
  have hc_2q : Nat.Coprime (2 * q - 1) (2 * q + 1) := h_cop_2n q hq_pos
  have hc_2p : Nat.Coprime (2 * p - 1) (2 * p + 1) := h_cop_2n p hp_pos
  have hc_2tbar : Nat.Coprime (2 * tbar_a - 1) (2 * tbar_a + 1) := h_cop_2n tbar_a h_tbar_pos
  have hc_2rc : Nat.Coprime (2 * r_c - 1) (2 * r_c + 1) := h_cop_2n r_c h_rc_pos
  -- Primal b with (2q - 1)(2q + 1)
  have hb_2q_1 : Nat.gcd b ((2 * q - 1) * (2 * q + 1)) = Nat.gcd b (2 * q - 1) * Nat.gcd b (2 * q + 1) :=
    h_gcd_mul_right b (2 * q - 1) (2 * q + 1) hc_2q
  have h_2q_tbar : 2 * q + 2 * tbar_a = b * (2 * (q_a + 1)) := by
    calc 2 * q + 2 * tbar_a = 2 * (q + tbar_a) := by ring
      _ = 2 * (b * (q_a + 1)) := by rw [h_bqa1_tbar]
      _ = b * (2 * (q_a + 1)) := by ring
  have h_2q_sub1_tbar : (2 * q - 1) + (2 * tbar_a + 1) = b * (2 * (q_a + 1)) := by omega
  have h_2q_add1_tbar : (2 * q + 1) + (2 * tbar_a - 1) = b * (2 * (q_a + 1)) := by omega
  have hb_2q_sub1 : Nat.gcd b (2 * q - 1) = Nat.gcd b (2 * tbar_a + 1) :=
    h_gcd_sum_mul b (2 * q - 1) (2 * tbar_a + 1) (2 * (q_a + 1)) h_2q_sub1_tbar
  have hb_2q_add1 : Nat.gcd b (2 * q + 1) = Nat.gcd b (2 * tbar_a - 1) :=
    h_gcd_sum_mul b (2 * q + 1) (2 * tbar_a - 1) (2 * (q_a + 1)) h_2q_add1_tbar
  have hb_2q_2 :
      Nat.gcd b ((2 * q - 1) * (2 * q + 1)) = Nat.gcd b (2 * tbar_a + 1) * Nat.gcd b (2 * tbar_a - 1) := by
    rw [hb_2q_1, hb_2q_sub1, hb_2q_add1]
  have hb_2q_3 :
      Nat.gcd b ((2 * q - 1) * (2 * q + 1)) = Nat.gcd b ((2 * tbar_a - 1) * (2 * tbar_a + 1)) := by
    rw [hb_2q_2, h_gcd_mul_right b (2 * tbar_a - 1) (2 * tbar_a + 1) hc_2tbar, mul_comm]
  have hb_2q_ta : 1 ≤ t_a →
      Nat.gcd b ((2 * q - 1) * (2 * q + 1)) =
        Nat.gcd (2 * t_a - 1) (2 * tbar_a + 1) * Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) ∧
      Nat.gcd b ((2 * q - 1) * (2 * q + 1)) = Nat.gcd b ((2 * t_a - 1) * (2 * t_a + 1)) := by
    intro hta
    have hc_2ta : Nat.Coprime (2 * t_a - 1) (2 * t_a + 1) := h_cop_2n t_a hta
    have hs1 : (2 * t_a - 1) + (2 * tbar_a + 1) = 2 * b := by omega
    have hs2 : (2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b := by omega
    have h_2q_sub1_ta : 2 * q - 1 = (2 * t_a - 1) + (2 * q_a) * b := by
      have h0 : 2 * (b * q_a) + (2 * t_a - 1) = 2 * q - 1 := by omega
      linarith only [h0, show 2 * (b * q_a) = (2 * q_a) * b by ring]
    have h_2q_add1_ta : 2 * q + 1 = (2 * t_a + 1) + (2 * q_a) * b := by
      have h0 : 2 * (b * q_a) + (2 * t_a + 1) = 2 * q + 1 := by omega
      linarith only [h0, show 2 * (b * q_a) = (2 * q_a) * b by ring]
    have h_b_2ta_sub1 : Nat.gcd b (2 * q - 1) = Nat.gcd b (2 * t_a - 1) := by
      rw [h_2q_sub1_ta, Nat.gcd_comm b _, Nat.gcd_add_mul_right_left, Nat.gcd_comm]
    have h_b_2ta_add1 : Nat.gcd b (2 * q + 1) = Nat.gcd b (2 * t_a + 1) := by
      rw [h_2q_add1_ta, Nat.gcd_comm b _, Nat.gcd_add_mul_right_left, Nat.gcd_comm]
    have h_pair1 : Nat.gcd b (2 * q - 1) = Nat.gcd (2 * t_a - 1) (2 * tbar_a + 1) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd ?_ ?_
        · rw [h_b_2ta_sub1]; exact Nat.gcd_dvd_right b (2 * t_a - 1)
        · rw [hb_2q_sub1]; exact Nat.gcd_dvd_right b (2 * tbar_a + 1)
      · rw [h_b_2ta_sub1]
        refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left _ _)
        have hd_2b : Nat.gcd (2 * t_a - 1) (2 * tbar_a + 1) ∣ 2 * b := by
          rw [← hs1]; exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have hc2 : Nat.Coprime (Nat.gcd (2 * t_a - 1) (2 * tbar_a + 1)) 2 := by
          have h1 : 2 * t_a - 1 = 1 + (t_a - 1) * 2 := by omega
          have hc : Nat.Coprime (2 * t_a - 1) 2 := by
            rw [h1, Nat.Coprime, Nat.gcd_add_mul_right_left]; rfl
          exact hc.coprime_dvd_left (Nat.gcd_dvd_left _ _)
        rw [Nat.mul_comm 2 b] at hd_2b
        exact hc2.dvd_of_dvd_mul_right hd_2b
    have h_pair2 : Nat.gcd b (2 * q + 1) = Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) := h_331_b.2.2.1.symm
    refine ⟨by rw [hb_2q_1, h_pair1, h_pair2], ?_⟩
    rw [hb_2q_1, h_b_2ta_sub1, h_b_2ta_add1, ← h_gcd_mul_right b (2 * t_a - 1) (2 * t_a + 1) hc_2ta]
  -- Floor d with (2p - 1)(2p + 1)
  have hd_2p_1 : Nat.gcd ((2 * p - 1) * (2 * p + 1)) d = Nat.gcd (2 * p - 1) d * Nat.gcd (2 * p + 1) d :=
    h_gcd_mul_left (2 * p - 1) (2 * p + 1) d hc_2p
  have h_2p_sub1_rc : 2 * p - 1 = (2 * r_c - 1) + (2 * k_c) * d := by
    have h0 : 2 * (d * k_c) + (2 * r_c - 1) = 2 * p - 1 := by omega
    linarith only [h0, show 2 * (d * k_c) = (2 * k_c) * d by ring]
  have h_2p_add1_rc : 2 * p + 1 = (2 * r_c + 1) + (2 * k_c) * d := by
    have h0 : 2 * (d * k_c) + (2 * r_c + 1) = 2 * p + 1 := by omega
    linarith only [h0, show 2 * (d * k_c) = (2 * k_c) * d by ring]
  have hd_2p_sub1 : Nat.gcd (2 * p - 1) d = Nat.gcd (2 * r_c - 1) d := by
    rw [h_2p_sub1_rc, Nat.gcd_add_mul_right_left]
  have hd_2p_add1 : Nat.gcd (2 * p + 1) d = Nat.gcd (2 * r_c + 1) d := by
    rw [h_2p_add1_rc, Nat.gcd_add_mul_right_left]
  have hd_2p_2 :
      Nat.gcd ((2 * p - 1) * (2 * p + 1)) d = Nat.gcd (2 * r_c - 1) d * Nat.gcd (2 * r_c + 1) d := by
    rw [hd_2p_1, hd_2p_sub1, hd_2p_add1]
  have hd_2p_3 :
      Nat.gcd ((2 * p - 1) * (2 * p + 1)) d = Nat.gcd ((2 * r_c - 1) * (2 * r_c + 1)) d := by
    rw [hd_2p_2, ← h_gcd_mul_left (2 * r_c - 1) (2 * r_c + 1) d hc_2rc]
  have hd_2p_uc : 1 ≤ u_c →
      Nat.gcd ((2 * p - 1) * (2 * p + 1)) d =
        Nat.gcd (2 * r_c - 1) (2 * u_c + 1) * Nat.gcd (2 * r_c + 1) (2 * u_c - 1) ∧
      Nat.gcd ((2 * p - 1) * (2 * p + 1)) d = Nat.gcd ((2 * u_c - 1) * (2 * u_c + 1)) d := by
    intro hu
    have hc_2uc : Nat.Coprime (2 * u_c - 1) (2 * u_c + 1) := h_cop_2n u_c hu
    have hs1 : (2 * r_c - 1) + (2 * u_c + 1) = d * 2 := by omega
    have hs2 : (2 * r_c + 1) + (2 * u_c - 1) = d * 2 := by omega
    have h_d_2uc_add1 : Nat.gcd (2 * r_c - 1) d = Nat.gcd (2 * u_c + 1) d := by
      rw [Nat.gcd_comm _ d, h_gcd_sum_mul d (2 * r_c - 1) (2 * u_c + 1) 2 hs1, Nat.gcd_comm]
    have h_d_2uc_sub1 : Nat.gcd (2 * r_c + 1) d = Nat.gcd (2 * u_c - 1) d := by
      rw [Nat.gcd_comm _ d, h_gcd_sum_mul d (2 * r_c + 1) (2 * u_c - 1) 2 hs2, Nat.gcd_comm]
    have h_pair1 : Nat.gcd (2 * p - 1) d = Nat.gcd (2 * r_c - 1) (2 * u_c + 1) := by
      rw [← h_331_d.2.2.1, Nat.gcd_comm]
    have h_pair2 : Nat.gcd (2 * p + 1) d = Nat.gcd (2 * r_c + 1) (2 * u_c - 1) := by
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd ?_ ?_
        · rw [hd_2p_add1]; exact Nat.gcd_dvd_left (2 * r_c + 1) d
        · rw [hd_2p_add1, h_d_2uc_sub1]; exact Nat.gcd_dvd_left (2 * u_c - 1) d
      · rw [hd_2p_add1]
        refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
        have hd_2d : Nat.gcd (2 * r_c + 1) (2 * u_c - 1) ∣ d * 2 := by
          rw [← hs2]; exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have hc2 : Nat.Coprime (Nat.gcd (2 * r_c + 1) (2 * u_c - 1)) 2 := by
          have h1 : 2 * u_c - 1 = 1 + (u_c - 1) * 2 := by omega
          have hc : Nat.Coprime (2 * u_c - 1) 2 := by
            rw [h1, Nat.Coprime, Nat.gcd_add_mul_right_left]; rfl
          exact hc.coprime_dvd_left (Nat.gcd_dvd_right _ _)
        exact hc2.dvd_of_dvd_mul_right hd_2d
    refine ⟨by rw [hd_2p_1, h_pair1, h_pair2], ?_⟩
    rw [hd_2p_2, h_d_2uc_add1, h_d_2uc_sub1, mul_comm,
        ← h_gcd_mul_left (2 * u_c - 1) (2 * u_c + 1) d hc_2uc]
  -- 2. Unconditional and odd-(p, q) complementary window divisor product identities
  have h_WU_b_prod_1 :
      Nat.gcd W_U b * Nat.gcd W_Ubar b =
        Nat.gcd b G_tot * Nat.gcd b G_tot' * Nat.gcd b ((2 * q - 1) * (2 * q + 1)) := by
    rw [h_345_abs.1.1, h_346_abs.1.2.2.1, hb_2q_1]; ring
  have h_WU_b_prod_2 :
      Nat.gcd W_U b * Nat.gcd W_Ubar b =
        Nat.gcd b q * Nat.gcd b q * Nat.gcd b (q + 1) * Nat.gcd b (q - 1) *
        Nat.gcd b (2 * q + 1) * Nat.gcd b (2 * q - 1) := by
    rw [h_WU_b_prod_1, h_348_prod.1.1, hb_2q_1]; ring
  have h_WW_d_prod_1 :
      Nat.gcd W_W d * Nat.gcd W_Wbar d =
        Nat.gcd d G_tot * Nat.gcd d G_tot' * Nat.gcd ((2 * p - 1) * (2 * p + 1)) d := by
    rw [h_345_abs.2.1.1, h_346_abs.2.1.2.2.1, hd_2p_1]; ring
  have h_WW_d_prod_2 :
      Nat.gcd W_W d * Nat.gcd W_Wbar d =
        Nat.gcd p d * Nat.gcd p d * Nat.gcd (p - 1) d * Nat.gcd (p + 1) d *
        Nat.gcd (2 * p - 1) d * Nat.gcd (2 * p + 1) d := by
    rw [h_WW_d_prod_1, h_348_prod.2.1, hd_2p_1]; ring
  have h_odd_div_prod : Nat.Coprime p 2 → Nat.Coprime q 2 →
      (Nat.gcd W_U b * Nat.gcd W_Ubar b =
         Nat.gcd b G₀₀ * Nat.gcd b G_all * Nat.gcd b ((2 * q - 1) * (2 * q + 1)) ∧
       Nat.gcd W_U b * Nat.gcd W_Ubar b =
         Nat.gcd b q * Nat.gcd b (q * (q - 1) * (q + 1)) * Nat.gcd b ((2 * q - 1) * (2 * q + 1))) ∧
      (Nat.gcd W_W d * Nat.gcd W_Wbar d =
         Nat.gcd d G₀₀ * Nat.gcd d G_all * Nat.gcd ((2 * p - 1) * (2 * p + 1)) d ∧
       Nat.gcd W_W d * Nat.gcd W_Wbar d =
         Nat.gcd p d * Nat.gcd (p * (p - 1) * (p + 1)) d * Nat.gcd ((2 * p - 1) * (2 * p + 1)) d) := by
    intro hp2 hq2
    have h2 := h_352_2 hp2 hq2
    have h3 := h_352_3 hp2 hq2
    have hb1 : Nat.gcd W_U b * Nat.gcd W_Ubar b =
        Nat.gcd b G₀₀ * Nat.gcd b G_all * Nat.gcd b ((2 * q - 1) * (2 * q + 1)) := by
      rw [h_WU_b_prod_1, h2.2.2.1 b]
    have hb2 : Nat.gcd W_U b * Nat.gcd W_Ubar b =
        Nat.gcd b q * Nat.gcd b (q * (q - 1) * (q + 1)) * Nat.gcd b ((2 * q - 1) * (2 * q + 1)) := by
      rw [hb1, ← h_331_b.1.2, h3.1.1.2.1]
    have hd1 : Nat.gcd W_W d * Nat.gcd W_Wbar d =
        Nat.gcd d G₀₀ * Nat.gcd d G_all * Nat.gcd ((2 * p - 1) * (2 * p + 1)) d := by
      rw [h_WW_d_prod_1, h2.2.2.1 d]
    have hd2 : Nat.gcd W_W d * Nat.gcd W_Wbar d =
        Nat.gcd p d * Nat.gcd (p * (p - 1) * (p + 1)) d * Nat.gcd ((2 * p - 1) * (2 * p + 1)) d := by
      rw [hd1, ← h_331_d.1.2, h3.1.2.2.1]
    exact ⟨⟨hb1, hb2⟩, ⟨hd1, hd2⟩⟩
  -- 3. Odd-(p, q) joint complementary resonant-window decompositions across G_all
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
  have h_part3 : Nat.Coprime p 2 → Nat.Coprime q 2 →
      (Nat.gcd (Nat.gcd W_Ubar W_Wbar) G_tot * Nat.gcd (Nat.gcd W_Ubar W_Wbar) G_tot' =
         Nat.gcd (Nat.gcd W_Ubar W_Wbar) G₀₀ * Nat.gcd (Nat.gcd W_Ubar W_Wbar) G_all ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) G_tot * Nat.gcd (Nat.gcd W_U W_Ubar) G_tot' =
         Nat.gcd (Nat.gcd W_U W_Ubar) G₀₀ * Nat.gcd (Nat.gcd W_U W_Ubar) G_all ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) G_tot * Nat.gcd (Nat.gcd W_W W_Wbar) G_tot' =
         Nat.gcd (Nat.gcd W_W W_Wbar) G₀₀ * Nat.gcd (Nat.gcd W_W W_Wbar) G_all) ∧
      ((1 ≤ k_c →
        Nat.gcd (Nat.gcd W_Ubar W_Wbar) G_all =
          Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ *
          Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₀₁ *
          Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₀₁' *
          Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₁₀ *
          Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₁₀' *
          Nat.gcd (Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))
            (r_c * (2 * r_c - 1) * (2 * r_c + 1))) G₂₂ *
          Nat.gcd (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))
            ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) G₂₂') ∧
       (1 ≤ t_a →
        Nat.gcd (Nat.gcd W_U W_Ubar) G_all =
          Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))) G₀₀ *
          Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
            (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)) G₀₁ *
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)) G₀₁' *
          Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
            (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)) G₁₀ *
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)) G₁₀' *
          Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
            (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))) G₂₂ *
          Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
            ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))) G₂₂') ∧
       (1 ≤ k_c → 1 ≤ u_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) G_all =
          Nat.gcd (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ *
          Nat.gcd (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₀₁ *
          Nat.gcd (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₀₁' *
          Nat.gcd (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₁₀ *
          Nat.gcd (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₁₀' *
          Nat.gcd (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))
            (r_c * (2 * r_c - 1) * (2 * r_c + 1))) G₂₂ *
          Nat.gcd (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1))
            ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) G₂₂')) := by
    intro hp2 hq2
    have h2 := h_352_2 hp2 hq2
    have h_mul7 := h2.2.1
    have h_prod := h2.2.2.1
    refine ⟨⟨h_prod (Nat.gcd W_Ubar W_Wbar),
             h_prod (Nat.gcd W_U W_Ubar),
             h_prod (Nat.gcd W_W W_Wbar)⟩,
            ⟨fun hkc => ?_, fun hta => ?_, fun hkc hu => ?_⟩⟩
    · have h := h_347_UbWb hkc
      have h01 := h_gcd_pair W_Ubar W_Wbar _ _ G₀₁ h_344_01_10.2.1.1.1 (h_344_01_10.2.2.2 hkc).1.1
      have h10 := h_gcd_pair W_Ubar W_Wbar _ _ G₁₀ h_344_01_10.2.1.2.1 (h_344_01_10.2.2.2 hkc).2.1
      have h22 := h_gcd_pair W_Ubar W_Wbar _ _ G₂₂ h_344_G22.2.1.1 (h_344_G22.2.2.2 hkc).1
      rw [h_mul7 (Nat.gcd W_Ubar W_Wbar), h.1, h01, h.2.1, h10, h.2.2.1, h22, h.2.2.2.1]
    · have h := h_347_pr hta
      have h01 := h_gcd_pair W_U W_Ubar _ _ G₀₁ h_344_01_10.1.1.1 h_344_01_10.2.1.1.1
      have h10 := h_gcd_pair W_U W_Ubar _ _ G₁₀ h_344_01_10.1.2.1 h_344_01_10.2.1.2.1
      have h22 := h_gcd_pair W_U W_Ubar _ _ G₂₂ h_344_G22.1.1 h_344_G22.2.1.1
      rw [h_mul7 (Nat.gcd W_U W_Ubar), h.1, h01, h.2.1, h10, h.2.2.1, h22, h.2.2.2.1]
    · have h := h_347_fl hkc hu
      have h01 := h_gcd_pair W_W W_Wbar _ _ G₀₁ h_344_01_10.2.2.1.1.1 (h_344_01_10.2.2.2 hkc).1.1
      have h10 := h_gcd_pair W_W W_Wbar _ _ G₁₀ h_344_01_10.2.2.1.2.1 (h_344_01_10.2.2.2 hkc).2.1
      have h22 := h_gcd_pair W_W W_Wbar _ _ G₂₂ h_344_G22.2.2.1.1 (h_344_G22.2.2.2 hkc).1
      rw [h_mul7 (Nat.gcd W_W W_Wbar), h.1, h01, h.2.1, h10, h.2.2.1, h22, h.2.2.2.1]
  exact ⟨⟨⟨⟨hc_2q, hc_2p⟩,
           ⟨hb_2q_1, hb_2q_2, hb_2q_3, hb_2q_ta⟩,
           ⟨hd_2p_1, hd_2p_2, hd_2p_3, hd_2p_uc⟩⟩,
          ⟨⟨h_WU_b_prod_1, h_WU_b_prod_2⟩,
           ⟨h_WW_d_prod_1, h_WW_d_prod_2⟩,
           h_odd_div_prod⟩⟩,
         h_part3⟩

/-- **Three-Layer Five-Fold Consecutive-Doubled Polynomial and Six-Coprime Absorption
Theorem (Theorem 355)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Unconditional Consecutive-vs-Doubled Polynomial Bézout Identities and Modulo-3 Intersection Collapse**:
   - $(2q - 1)(2q + 1) + 1 = 4 q^2$, $4 (q - 1)(q + 1) + 3 = (2q - 1)(2q + 1)$,
     $\operatorname{Coprime}(q, (2q - 1)(2q + 1))$, and
     $\gcd(q(q - 1)(q + 1), (2q - 1)(2q + 1)) = \gcd((q - 1)(q + 1), 3) = \gcd((2q - 1)(2q + 1), 3)$,
   - $(2p - 1)(2p + 1) + 1 = 4 p^2$, $4 (p - 1)(p + 1) + 3 = (2p - 1)(2p + 1)$,
     $\operatorname{Coprime}(p, (2p - 1)(2p + 1))$, and
     $\gcd(p(p - 1)(p + 1), (2p - 1)(2p + 1)) = \gcd((p - 1)(p + 1), 3) = \gcd((2p - 1)(2p + 1), 3)$,
   - $\gcd(\gcd(b, q(q - 1)(q + 1)), \gcd(b, (2q - 1)(2q + 1)))
     = \gcd(b, \gcd((q - 1)(q + 1), 3)) = \gcd(b, \gcd((2q - 1)(2q + 1), 3)) \mid 3$,
   - $\gcd(\gcd(p(p - 1)(p + 1), d), \gcd((2p - 1)(2p + 1), d))
     = \gcd(\gcd((p - 1)(p + 1), 3), d) = \gcd(\gcd((2p - 1)(2p + 1), 3), d) \mid 3$,
   - $\gcd(\gcd(b, q(q - 1)(q + 1)(2q - 1)(2q + 1)), \gcd(p(p - 1)(p + 1)(2p - 1)(2p + 1), d)) = \gcd(b, d)$.
2. **Five-Fold Consecutive-Doubled Remainder Polynomial Reductions**:
   - $\gcd(b, q(q - 1)(q + 1)(2q - 1)(2q + 1))
     = \gcd(b, (\bar{t}_a - 1) \bar{t}_a (\bar{t}_a + 1) (2\bar{t}_a - 1) (2\bar{t}_a + 1))$,
   - When $1 \le t_a$,
     $\gcd(b, q(q - 1)(q + 1)(2q - 1)(2q + 1))
     = \gcd(b, (t_a - 1) t_a (t_a + 1) (2t_a - 1) (2t_a + 1))$,
   - $\gcd(p(p - 1)(p + 1)(2p - 1)(2p + 1), d)
     = \gcd((r_c - 1) r_c (r_c + 1) (2r_c - 1) (2r_c + 1), d)$,
   - When $1 \le u_c$,
     $\gcd(p(p - 1)(p + 1)(2p - 1)(2p + 1), d)
     = \gcd((u_c - 1) u_c (u_c + 1) (2u_c - 1) (2u_c + 1), d)$.
3. **Six-Coprime ($(p, 6) = (q, 6) = 1$) Five-Fold Divisor Factorization and Joint Window Product Absorption**:
   When $\operatorname{Coprime}(p, 2)$, $\operatorname{Coprime}(q, 2)$,
   $\operatorname{Coprime}(p, 3)$, and $\operatorname{Coprime}(q, 3)$:
   - $\operatorname{Coprime}(\gcd(b, G_{\text{all}}), \gcd(b, (2q - 1)(2q + 1)))$,
     $\gcd(b, q(q - 1)(q + 1)(2q - 1)(2q + 1))
     = \gcd(b, G_{\text{all}}) \cdot \gcd(b, (2q - 1)(2q + 1))
     = \gcd(b, q) \cdot \gcd(b, q + 1) \cdot \gcd(b, q - 1) \cdot \gcd(b, 2q - 1) \cdot \gcd(b, 2q + 1)$,
     $\gcd(W_U, b) \cdot \gcd(W_{\bar{U}}, b)
     = \gcd(b, q) \cdot \gcd(b, q(q - 1)(q + 1)(2q - 1)(2q + 1))$,
     $\gcd(b, q(q - 1)(q + 1)(2q - 1)(2q + 1)) \mid W_U \cdot W_{\bar{U}}$, and
     $\gcd(W_U \cdot W_{\bar{U}}, \gcd(b, q(q - 1)(q + 1)(2q - 1)(2q + 1)))
     = \gcd(b, q(q - 1)(q + 1)(2q - 1)(2q + 1))$,
   - $\operatorname{Coprime}(\gcd(d, G_{\text{all}}), \gcd((2p - 1)(2p + 1), d))$,
     $\gcd(p(p - 1)(p + 1)(2p - 1)(2p + 1), d)
     = \gcd(d, G_{\text{all}}) \cdot \gcd((2p - 1)(2p + 1), d)
     = \gcd(p, d) \cdot \gcd(p - 1, d) \cdot \gcd(p + 1, d) \cdot \gcd(2p - 1, d) \cdot \gcd(2p + 1, d)$,
     $\gcd(W_W, d) \cdot \gcd(W_{\bar{W}}, d)
     = \gcd(p, d) \cdot \gcd(p(p - 1)(p + 1)(2p - 1)(2p + 1), d)$,
     $\gcd(p(p - 1)(p + 1)(2p - 1)(2p + 1), d) \mid W_W \cdot W_{\bar{W}}$, and
     $\gcd(W_W \cdot W_{\bar{W}}, \gcd(p(p - 1)(p + 1)(2p - 1)(2p + 1), d))
     = \gcd(p(p - 1)(p + 1)(2p - 1)(2p + 1), d)$. -/
theorem three_layer_fivefold_consecutive_doubled_polynomial_and_six_coprime_absorption_of_lt_Q₃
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
    -- 1. Unconditional consecutive-vs-doubled polynomial Bézout identities and modulo-3 intersection collapse
    (((((2 * q - 1) * (2 * q + 1) + 1 = 4 * q * q ∧
        4 * (q - 1) * (q + 1) + 3 = (2 * q - 1) * (2 * q + 1) ∧
        Nat.Coprime q ((2 * q - 1) * (2 * q + 1)) ∧
        Nat.gcd (q * (q - 1) * (q + 1)) ((2 * q - 1) * (2 * q + 1)) = Nat.gcd ((q - 1) * (q + 1)) 3 ∧
        Nat.gcd (q * (q - 1) * (q + 1)) ((2 * q - 1) * (2 * q + 1)) = Nat.gcd ((2 * q - 1) * (2 * q + 1)) 3) ∧
       ((2 * p - 1) * (2 * p + 1) + 1 = 4 * p * p ∧
        4 * (p - 1) * (p + 1) + 3 = (2 * p - 1) * (2 * p + 1) ∧
        Nat.Coprime p ((2 * p - 1) * (2 * p + 1)) ∧
        Nat.gcd (p * (p - 1) * (p + 1)) ((2 * p - 1) * (2 * p + 1)) = Nat.gcd ((p - 1) * (p + 1)) 3 ∧
        Nat.gcd (p * (p - 1) * (p + 1)) ((2 * p - 1) * (2 * p + 1)) = Nat.gcd ((2 * p - 1) * (2 * p + 1)) 3)) ∧
      ((Nat.gcd (Nat.gcd b (q * (q - 1) * (q + 1))) (Nat.gcd b ((2 * q - 1) * (2 * q + 1))) =
          Nat.gcd b (Nat.gcd ((q - 1) * (q + 1)) 3) ∧
        Nat.gcd (Nat.gcd b (q * (q - 1) * (q + 1))) (Nat.gcd b ((2 * q - 1) * (2 * q + 1))) =
          Nat.gcd b (Nat.gcd ((2 * q - 1) * (2 * q + 1)) 3) ∧
        Nat.gcd (Nat.gcd b (q * (q - 1) * (q + 1))) (Nat.gcd b ((2 * q - 1) * (2 * q + 1))) ∣ 3) ∧
       (Nat.gcd (Nat.gcd (p * (p - 1) * (p + 1)) d) (Nat.gcd ((2 * p - 1) * (2 * p + 1)) d) =
          Nat.gcd (Nat.gcd ((p - 1) * (p + 1)) 3) d ∧
        Nat.gcd (Nat.gcd (p * (p - 1) * (p + 1)) d) (Nat.gcd ((2 * p - 1) * (2 * p + 1)) d) =
          Nat.gcd (Nat.gcd ((2 * p - 1) * (2 * p + 1)) 3) d ∧
        Nat.gcd (Nat.gcd (p * (p - 1) * (p + 1)) d) (Nat.gcd ((2 * p - 1) * (2 * p + 1)) d) ∣ 3) ∧
       Nat.gcd (Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)))
         (Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d) = Nat.gcd b d)) ∧
     -- 2. Five-fold consecutive-doubled remainder polynomial reductions
     ((Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) =
         Nat.gcd b ((tbar_a - 1) * tbar_a * (tbar_a + 1) * (2 * tbar_a - 1) * (2 * tbar_a + 1)) ∧
       (1 ≤ t_a →
        Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) =
          Nat.gcd b ((t_a - 1) * t_a * (t_a + 1) * (2 * t_a - 1) * (2 * t_a + 1)))) ∧
      (Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d =
         Nat.gcd ((r_c - 1) * r_c * (r_c + 1) * (2 * r_c - 1) * (2 * r_c + 1)) d ∧
       (1 ≤ u_c →
        Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d =
          Nat.gcd ((u_c - 1) * u_c * (u_c + 1) * (2 * u_c - 1) * (2 * u_c + 1)) d)))) ∧
    -- 3. Six-coprime ((p, 6) = (q, 6) = 1) five-fold divisor factorization and joint window product absorption
    (Nat.Coprime p 2 → Nat.Coprime q 2 → Nat.Coprime p 3 → Nat.Coprime q 3 →
      ((Nat.Coprime (Nat.gcd b G_all) (Nat.gcd b ((2 * q - 1) * (2 * q + 1))) ∧
        Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) =
          Nat.gcd b G_all * Nat.gcd b ((2 * q - 1) * (2 * q + 1)) ∧
        Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) =
          Nat.gcd b q * Nat.gcd b (q + 1) * Nat.gcd b (q - 1) *
          Nat.gcd b (2 * q - 1) * Nat.gcd b (2 * q + 1) ∧
        Nat.gcd W_U b * Nat.gcd W_Ubar b =
          Nat.gcd b q * Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) ∧
        Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) ∣ W_U * W_Ubar ∧
        Nat.gcd (W_U * W_Ubar) (Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1))) =
          Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1))) ∧
       (Nat.Coprime (Nat.gcd d G_all) (Nat.gcd ((2 * p - 1) * (2 * p + 1)) d) ∧
        Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d =
          Nat.gcd d G_all * Nat.gcd ((2 * p - 1) * (2 * p + 1)) d ∧
        Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d =
          Nat.gcd p d * Nat.gcd (p - 1) d * Nat.gcd (p + 1) d *
          Nat.gcd (2 * p - 1) d * Nat.gcd (2 * p + 1) d ∧
        Nat.gcd W_W d * Nat.gcd W_Wbar d =
          Nat.gcd p d * Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d ∧
        Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d ∣ W_W * W_Wbar ∧
        Nat.gcd (W_W * W_Wbar) (Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d) =
          Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G₀₁' G₁₀' G₂₂' G_all
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_diag.1.1.1
  have h_tbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have h_bqa1_tbar : q + tbar_a = b * (q_a + 1) := by
    calc q + tbar_a = (b * q_a + t_a) + tbar_a := by rw [h_bqa_ta]
      _ = b * q_a + (t_a + tbar_a) := by ring
      _ = b * q_a + b := by rw [h_ta_tbar]
      _ = b * (q_a + 1) := by ring
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  have h_rc_pos : 1 ≤ r_c := h_diag.1.2.2.1
  have h_dkc_rc : d * k_c + r_c = p := h_diag.1.2.2.2.2
  have h_dpc_uc : p + u_c = d * p_c := by
    dsimp only [p_c]
    calc p + u_c = (d * k_c + r_c) + u_c := by rw [h_dkc_rc]
      _ = d * k_c + (r_c + u_c) := by ring
      _ = d * k_c + d := by rw [h_rc_uc]
      _ = d * (k_c + 1) := by ring
  clear h_diag
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have hq_pos : 1 ≤ q := by
    have hbqa : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
    omega
  have h_352 := three_layer_seven_component_odd_global_ensemble_and_consecutive_triple_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_352_3 := h_352.2
  clear h_352
  have h_354 := three_layer_doubled_remainder_pair_and_joint_window_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_354_1 := h_354.1.1
  have h_354_2 := h_354.1.2
  clear h_354
  -- General Bézout lemma for n ≥ 1
  have h_bezout_n : ∀ n : ℕ, 1 ≤ n →
      (2 * n - 1) * (2 * n + 1) + 1 = 4 * n * n ∧
      4 * (n - 1) * (n + 1) + 3 = (2 * n - 1) * (2 * n + 1) ∧
      Nat.Coprime n ((2 * n - 1) * (2 * n + 1)) ∧
      Nat.gcd (n * (n - 1) * (n + 1)) ((2 * n - 1) * (2 * n + 1)) = Nat.gcd ((n - 1) * (n + 1)) 3 ∧
      Nat.gcd (n * (n - 1) * (n + 1)) ((2 * n - 1) * (2 * n + 1)) = Nat.gcd ((2 * n - 1) * (2 * n + 1)) 3 := by
    intro n hn
    have hm : n = (n - 1) + 1 := by omega
    have hm1 : n + 1 = (n - 1) + 2 := by omega
    have hm2 : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
    have hm3 : 2 * n + 1 = 2 * (n - 1) + 3 := by omega
    have hid1 : (2 * n - 1) * (2 * n + 1) + 1 = 4 * n * n := by
      rw [hm2, hm3]
      calc (2 * (n - 1) + 1) * (2 * (n - 1) + 3) + 1
        _ = 4 * ((n - 1) + 1) * ((n - 1) + 1) := by ring
        _ = 4 * n * n := by rw [← hm]
    have hid2 : 4 * (n - 1) * (n + 1) + 3 = (2 * n - 1) * (2 * n + 1) := by
      rw [hm1, hm2, hm3]; ring
    have hcop_n : Nat.Coprime n ((2 * n - 1) * (2 * n + 1)) := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hd_n : Nat.gcd n ((2 * n - 1) * (2 * n + 1)) ∣ 4 * n * n :=
        dvd_trans (Nat.gcd_dvd_left _ _) ⟨4 * n, by ring⟩
      rw [← hid1] at hd_n
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp hd_n
    have hcop_4 : Nat.Coprime 4 ((2 * n - 1) * (2 * n + 1)) := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hd_4 : Nat.gcd 4 ((2 * n - 1) * (2 * n + 1)) ∣ 4 * n * n :=
        dvd_trans (Nat.gcd_dvd_left _ _) ⟨n * n, by ring⟩
      rw [← hid1] at hd_4
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp hd_4
    have hgcd_drop_n :
        Nat.gcd (n * (n - 1) * (n + 1)) ((2 * n - 1) * (2 * n + 1)) =
          Nat.gcd ((n - 1) * (n + 1)) ((2 * n - 1) * (2 * n + 1)) := by
      have hmul : n * (n - 1) * (n + 1) = n * ((n - 1) * (n + 1)) := by ring
      rw [hmul]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        have hc : Nat.Coprime (Nat.gcd (n * ((n - 1) * (n + 1))) ((2 * n - 1) * (2 * n + 1))) n :=
          hcop_n.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
        exact hc.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
      · exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) n) (Nat.gcd_dvd_right _ _)
    have hgcd_3_left :
        Nat.gcd ((n - 1) * (n + 1)) ((2 * n - 1) * (2 * n + 1)) = Nat.gcd ((n - 1) * (n + 1)) 3 := by
      have heq : (2 * n - 1) * (2 * n + 1) = 3 + 4 * ((n - 1) * (n + 1)) := by linarith only [hid2]
      rw [heq, Nat.gcd_add_mul_right_right]
    have hgcd_3_right :
        Nat.gcd ((n - 1) * (n + 1)) ((2 * n - 1) * (2 * n + 1)) = Nat.gcd ((2 * n - 1) * (2 * n + 1)) 3 := by
      apply Nat.dvd_antisymm
      · rw [hgcd_3_left]
        exact Nat.dvd_gcd (by rw [← hgcd_3_left]; exact Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      · rw [hgcd_3_left]
        refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        have hd4 : Nat.gcd ((2 * n - 1) * (2 * n + 1)) 3 ∣ 4 * ((n - 1) * (n + 1)) := by
          have hd_sum : Nat.gcd ((2 * n - 1) * (2 * n + 1)) 3 ∣ 4 * (n - 1) * (n + 1) + 3 := by
            rw [hid2]; exact Nat.gcd_dvd_left _ _
          have hd_mul := (Nat.dvd_add_left (Nat.gcd_dvd_right _ 3)).mp hd_sum
          rwa [show 4 * (n - 1) * (n + 1) = 4 * ((n - 1) * (n + 1)) by ring] at hd_mul
        have hc4 : Nat.Coprime (Nat.gcd ((2 * n - 1) * (2 * n + 1)) 3) 4 :=
          hcop_4.symm.coprime_dvd_left (Nat.gcd_dvd_left _ _)
        exact hc4.dvd_of_dvd_mul_left hd4
    exact ⟨hid1, hid2, hcop_n, hgcd_drop_n.trans hgcd_3_left, hgcd_drop_n.trans hgcd_3_right⟩
  -- 1. Unconditional consecutive-vs-doubled polynomial Bézout identities and modulo-3 intersection collapse
  have h_bez_q := h_bezout_n q hq_pos
  have h_bez_p := h_bezout_n p hp_pos
  have h_gcd_inter_right : ∀ x A B : ℕ,
      Nat.gcd (Nat.gcd x A) (Nat.gcd x B) = Nat.gcd x (Nat.gcd A B) := by
    intro x A B
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left x A))
        (Nat.dvd_gcd
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right x A))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right x B)))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left x _) (dvd_trans (Nat.gcd_dvd_right x _) (Nat.gcd_dvd_left A B)))
        (Nat.dvd_gcd (Nat.gcd_dvd_left x _) (dvd_trans (Nat.gcd_dvd_right x _) (Nat.gcd_dvd_right A B)))
  have h_b_inter_1 :
      Nat.gcd (Nat.gcd b (q * (q - 1) * (q + 1))) (Nat.gcd b ((2 * q - 1) * (2 * q + 1))) =
        Nat.gcd b (Nat.gcd ((q - 1) * (q + 1)) 3) := by
    rw [h_gcd_inter_right, h_bez_q.2.2.2.1]
  have h_b_inter_2 :
      Nat.gcd (Nat.gcd b (q * (q - 1) * (q + 1))) (Nat.gcd b ((2 * q - 1) * (2 * q + 1))) =
        Nat.gcd b (Nat.gcd ((2 * q - 1) * (2 * q + 1)) 3) := by
    rw [h_gcd_inter_right, h_bez_q.2.2.2.2]
  have h_b_inter_dvd3 :
      Nat.gcd (Nat.gcd b (q * (q - 1) * (q + 1))) (Nat.gcd b ((2 * q - 1) * (2 * q + 1))) ∣ 3 := by
    rw [h_b_inter_1]
    exact dvd_trans (Nat.gcd_dvd_right b _) (Nat.gcd_dvd_right _ 3)
  have h_d_inter_1 :
      Nat.gcd (Nat.gcd (p * (p - 1) * (p + 1)) d) (Nat.gcd ((2 * p - 1) * (2 * p + 1)) d) =
        Nat.gcd (Nat.gcd ((p - 1) * (p + 1)) 3) d := by
    rw [Nat.gcd_comm _ d, Nat.gcd_comm ((2 * p - 1) * (2 * p + 1)) d,
        h_gcd_inter_right, h_bez_p.2.2.2.1, Nat.gcd_comm]
  have h_d_inter_2 :
      Nat.gcd (Nat.gcd (p * (p - 1) * (p + 1)) d) (Nat.gcd ((2 * p - 1) * (2 * p + 1)) d) =
        Nat.gcd (Nat.gcd ((2 * p - 1) * (2 * p + 1)) 3) d := by
    rw [Nat.gcd_comm _ d, Nat.gcd_comm ((2 * p - 1) * (2 * p + 1)) d,
        h_gcd_inter_right, h_bez_p.2.2.2.2, Nat.gcd_comm]
  have h_d_inter_dvd3 :
      Nat.gcd (Nat.gcd (p * (p - 1) * (p + 1)) d) (Nat.gcd ((2 * p - 1) * (2 * p + 1)) d) ∣ 3 := by
    rw [h_d_inter_1]
    exact dvd_trans (Nat.gcd_dvd_left _ d) (Nat.gcd_dvd_right _ 3)
  have h_bd_5fold_collapse :
      Nat.gcd (Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)))
        (Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d) = Nat.gcd b d := by
    have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
    have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left b _))
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ d))
    · refine Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left b d) ?_)
        (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right b d))
      · exact dvd_trans (Nat.gcd_dvd_right b d)
          (dvd_trans hd_dvd_q ⟨(q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1), by ring⟩)
      · exact dvd_trans (Nat.gcd_dvd_left b d)
          (dvd_trans hb_dvd_p ⟨(p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1), by ring⟩)
  -- 2. Five-fold consecutive-doubled remainder polynomial reductions
  have h_5fold_shift : ∀ m r₁ r₂ r₃ r₄ r₅ A : ℕ,
      m ∣ A →
      Nat.gcd m ((A + r₁) * (A + r₂) * (A + r₃) * (2 * A + r₄) * (2 * A + r₅)) =
        Nat.gcd m (r₁ * r₂ * r₃ * r₄ * r₅) := by
    intro m r₁ r₂ r₃ r₄ r₅ A ⟨k, hk⟩
    have heq : (A + r₁) * (A + r₂) * (A + r₃) * (2 * A + r₄) * (2 * A + r₅) =
        r₁ * r₂ * r₃ * r₄ * r₅ +
        (k * (((A + r₁) * (A + r₂) * (A + r₃)) * (4 * A + 2 * (r₄ + r₅)) +
              (A * A + A * (r₁ + r₂ + r₃) + (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)) * (r₄ * r₅))) * m := by
      rw [hk]; ring
    rw [heq, Nat.gcd_comm m _, Nat.gcd_add_mul_right_left, Nat.gcd_comm]
  have h_5fold_reflect : ∀ m x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ x₅ y₅ B : ℕ,
      m ∣ B →
      x₁ + y₁ = B → x₂ + y₂ = B → x₃ + y₃ = B → x₄ + y₄ = 2 * B → x₅ + y₅ = 2 * B →
      Nat.gcd m (x₁ * x₂ * x₃ * x₄ * x₅) = Nat.gcd m (y₃ * y₂ * y₁ * y₅ * y₄) := by
    intro m x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄ x₅ y₅ B hm h1 h2 h3 h4 h5
    have hsum :
        (x₁ * x₂ * x₃ * x₄ * x₅ + y₃ * y₂ * y₁ * y₅ * y₄) +
          B * (y₁ * x₃ * x₄ * x₅ + 2 * y₁ * y₂ * y₃ * x₅) =
          B * (x₂ * x₃ * x₄ * x₅ + y₁ * y₂ * x₄ * x₅ + 2 * y₁ * y₂ * y₃ * y₄) := by
      calc (x₁ * x₂ * x₃ * x₄ * x₅ + y₃ * y₂ * y₁ * y₅ * y₄) +
             B * (y₁ * x₃ * x₄ * x₅ + 2 * y₁ * y₂ * y₃ * x₅)
        _ = (x₁ * x₂ * x₃ * x₄ * x₅ + y₃ * y₂ * y₁ * y₅ * y₄) +
              (x₂ + y₂) * y₁ * x₃ * x₄ * x₅ + (2 * B) * y₁ * y₂ * y₃ * x₅ := by
          rw [h2]; ring
        _ = (x₁ * x₂ * x₃ * x₄ * x₅ + y₃ * y₂ * y₁ * y₅ * y₄) +
              (x₂ + y₂) * y₁ * x₃ * x₄ * x₅ + (x₄ + y₄) * y₁ * y₂ * y₃ * x₅ := by
          rw [h4]
        _ = (x₁ + y₁) * x₂ * x₃ * x₄ * x₅ +
              y₁ * y₂ * (x₃ + y₃) * x₄ * x₅ +
              y₁ * y₂ * y₃ * y₄ * (x₅ + y₅) := by ring
        _ = B * x₂ * x₃ * x₄ * x₅ +
              y₁ * y₂ * B * x₄ * x₅ +
              y₁ * y₂ * y₃ * y₄ * (2 * B) := by rw [h1, h3, h5]
        _ = B * (x₂ * x₃ * x₄ * x₅ + y₁ * y₂ * x₄ * x₅ + 2 * y₁ * y₂ * y₃ * y₄) := by ring
    have hd_rhs : B ∣ (x₁ * x₂ * x₃ * x₄ * x₅ + y₃ * y₂ * y₁ * y₅ * y₄) +
        B * (y₁ * x₃ * x₄ * x₅ + 2 * y₁ * y₂ * y₃ * x₅) :=
      ⟨x₂ * x₃ * x₄ * x₅ + y₁ * y₂ * x₄ * x₅ + 2 * y₁ * y₂ * y₃ * y₄, hsum⟩
    have hd_sum : m ∣ x₁ * x₂ * x₃ * x₄ * x₅ + y₃ * y₂ * y₁ * y₅ * y₄ :=
      (Nat.dvd_add_left (dvd_trans hm ⟨y₁ * x₃ * x₄ * x₅ + 2 * y₁ * y₂ * y₃ * x₅, by ring⟩)).mp
        (dvd_trans hm hd_rhs)
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right m (x₁ * x₂ * x₃ * x₄ * x₅))).mp
        (dvd_trans (Nat.gcd_dvd_left _ _) hd_sum)
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      exact (Nat.dvd_add_left (Nat.gcd_dvd_right m (y₃ * y₂ * y₁ * y₅ * y₄))).mp
        (dvd_trans (Nat.gcd_dvd_left _ _) hd_sum)
  have h_q1_tbar1 : (q - 1) + (tbar_a + 1) = b * (q_a + 1) := by omega
  have h_q1_tbar_sub1 : (q + 1) + (tbar_a - 1) = b * (q_a + 1) := by omega
  have h_2q_tbar : 2 * q + 2 * tbar_a = 2 * (b * (q_a + 1)) := by
    calc 2 * q + 2 * tbar_a = 2 * (q + tbar_a) := by ring
      _ = 2 * (b * (q_a + 1)) := by rw [h_bqa1_tbar]
  have h_2q_sub1_tbar : (2 * q - 1) + (2 * tbar_a + 1) = 2 * (b * (q_a + 1)) := by omega
  have h_2q_add1_tbar : (2 * q + 1) + (2 * tbar_a - 1) = 2 * (b * (q_a + 1)) := by omega
  have h_b_5fold_tbar :
      Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) =
        Nat.gcd b ((tbar_a - 1) * tbar_a * (tbar_a + 1) * (2 * tbar_a - 1) * (2 * tbar_a + 1)) := by
    have h := h_5fold_reflect b (q - 1) (tbar_a + 1) q tbar_a (q + 1) (tbar_a - 1)
      (2 * q - 1) (2 * tbar_a + 1) (2 * q + 1) (2 * tbar_a - 1) (b * (q_a + 1))
      ⟨q_a + 1, rfl⟩ h_q1_tbar1 h_bqa1_tbar h_q1_tbar_sub1 h_2q_sub1_tbar h_2q_add1_tbar
    have h1 : (q - 1) * q * (q + 1) * (2 * q - 1) * (2 * q + 1) =
        q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1) := by ring
    rwa [h1] at h
  have h_b_5fold_ta : 1 ≤ t_a →
      Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) =
        Nat.gcd b ((t_a - 1) * t_a * (t_a + 1) * (2 * t_a - 1) * (2 * t_a + 1)) := by
    intro hta
    have h1 : (t_a - 1) + (tbar_a + 1) = b := by omega
    have h3 : (t_a + 1) + (tbar_a - 1) = b := by omega
    have h4 : (2 * t_a - 1) + (2 * tbar_a + 1) = 2 * b := by omega
    have h5 : (2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b := by omega
    have h_refl := h_5fold_reflect b (t_a - 1) (tbar_a + 1) t_a tbar_a (t_a + 1) (tbar_a - 1)
      (2 * t_a - 1) (2 * tbar_a + 1) (2 * t_a + 1) (2 * tbar_a - 1) b
      (dvd_refl b) h1 h_ta_tbar h3 h4 h5
    exact h_b_5fold_tbar.trans h_refl.symm
  have h_d_5fold_rc :
      Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d =
        Nat.gcd ((r_c - 1) * r_c * (r_c + 1) * (2 * r_c - 1) * (2 * r_c + 1)) d := by
    have hp1 : d * k_c + (r_c - 1) = p - 1 := by omega
    have hp3 : d * k_c + (r_c + 1) = p + 1 := by omega
    have hp4 : 2 * (d * k_c) + (2 * r_c - 1) = 2 * p - 1 := by omega
    have hp5 : 2 * (d * k_c) + (2 * r_c + 1) = 2 * p + 1 := by omega
    have h := h_5fold_shift d (r_c - 1) r_c (r_c + 1) (2 * r_c - 1) (2 * r_c + 1) (d * k_c) ⟨k_c, rfl⟩
    rw [hp1, h_dkc_rc, hp3, hp4, hp5] at h
    have h1 : (p - 1) * p * (p + 1) * (2 * p - 1) * (2 * p + 1) =
        p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1) := by ring
    rw [h1] at h
    rw [Nat.gcd_comm _ d, h, Nat.gcd_comm]
  have h_d_5fold_uc : 1 ≤ u_c →
      Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d =
        Nat.gcd ((u_c - 1) * u_c * (u_c + 1) * (2 * u_c - 1) * (2 * u_c + 1)) d := by
    intro hu
    have h1 : (r_c - 1) + (u_c + 1) = d := by omega
    have h3 : (r_c + 1) + (u_c - 1) = d := by omega
    have h4 : (2 * r_c - 1) + (2 * u_c + 1) = 2 * d := by omega
    have h5 : (2 * r_c + 1) + (2 * u_c - 1) = 2 * d := by omega
    have h_refl := h_5fold_reflect d (r_c - 1) (u_c + 1) r_c u_c (r_c + 1) (u_c - 1)
      (2 * r_c - 1) (2 * u_c + 1) (2 * r_c + 1) (2 * u_c - 1) d
      (dvd_refl d) h1 h_rc_uc h3 h4 h5
    rw [h_d_5fold_rc, Nat.gcd_comm _ d, h_refl, Nat.gcd_comm]
  -- 3. Six-coprime ((p, 6) = (q, 6) = 1) five-fold divisor factorization and joint window product absorption
  have h_gcd_mul_cop : ∀ x n m : ℕ, Nat.Coprime (Nat.gcd x n) (Nat.gcd x m) →
      Nat.gcd x (n * m) = Nat.gcd x n * Nat.gcd x m := by
    intro x n m hcop
    apply Nat.dvd_antisymm
    · refine dvd_trans (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right x (n * m))) ?_
      exact Nat.mul_dvd_mul
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
    · refine Nat.dvd_gcd ?_ (Nat.mul_dvd_mul (Nat.gcd_dvd_right x n) (Nat.gcd_dvd_right x m))
      exact hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left x n) (Nat.gcd_dvd_left x m)
  have h_part3 : Nat.Coprime p 2 → Nat.Coprime q 2 → Nat.Coprime p 3 → Nat.Coprime q 3 →
      ((Nat.Coprime (Nat.gcd b G_all) (Nat.gcd b ((2 * q - 1) * (2 * q + 1))) ∧
        Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) =
          Nat.gcd b G_all * Nat.gcd b ((2 * q - 1) * (2 * q + 1)) ∧
        Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) =
          Nat.gcd b q * Nat.gcd b (q + 1) * Nat.gcd b (q - 1) *
          Nat.gcd b (2 * q - 1) * Nat.gcd b (2 * q + 1) ∧
        Nat.gcd W_U b * Nat.gcd W_Ubar b =
          Nat.gcd b q * Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) ∧
        Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) ∣ W_U * W_Ubar ∧
        Nat.gcd (W_U * W_Ubar) (Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1))) =
          Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1))) ∧
       (Nat.Coprime (Nat.gcd d G_all) (Nat.gcd ((2 * p - 1) * (2 * p + 1)) d) ∧
        Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d =
          Nat.gcd d G_all * Nat.gcd ((2 * p - 1) * (2 * p + 1)) d ∧
        Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d =
          Nat.gcd p d * Nat.gcd (p - 1) d * Nat.gcd (p + 1) d *
          Nat.gcd (2 * p - 1) d * Nat.gcd (2 * p + 1) d ∧
        Nat.gcd W_W d * Nat.gcd W_Wbar d =
          Nat.gcd p d * Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d ∧
        Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d ∣ W_W * W_Wbar ∧
        Nat.gcd (W_W * W_Wbar) (Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d) =
          Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d)) := by
    intro hp2 hq2 hp3 hq3
    have h352 := h_352_3 hp2 hq2
    have h354_odd := h_354_2.2.2 hp2 hq2
    have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
    have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
    have hcb3 : Nat.Coprime b 3 := hp3.coprime_dvd_left hb_dvd_p
    have hcd3 : Nat.Coprime d 3 := hq3.coprime_dvd_left hd_dvd_q
    -- Primal b
    have hc_b_inter : Nat.Coprime (Nat.gcd b (q * (q - 1) * (q + 1))) (Nat.gcd b ((2 * q - 1) * (2 * q + 1))) := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hdb : Nat.gcd (Nat.gcd b (q * (q - 1) * (q + 1))) (Nat.gcd b ((2 * q - 1) * (2 * q + 1))) ∣ b :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left b _)
      have hd1 := Nat.dvd_gcd hdb h_b_inter_dvd3
      rwa [hcb3.gcd_eq_one] at hd1
    have hc_b_Gall_2q : Nat.Coprime (Nat.gcd b G_all) (Nat.gcd b ((2 * q - 1) * (2 * q + 1))) := by
      rwa [h352.1.1.2.1]
    have h_b_5fold_1 :
        Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) =
          Nat.gcd b G_all * Nat.gcd b ((2 * q - 1) * (2 * q + 1)) := by
      have hmul : q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1) =
          (q * (q - 1) * (q + 1)) * ((2 * q - 1) * (2 * q + 1)) := by ring
      rw [hmul, h_gcd_mul_cop b _ _ hc_b_inter, ← h352.1.1.2.1]
    have h_b_5fold_2 :
        Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) =
          Nat.gcd b q * Nat.gcd b (q + 1) * Nat.gcd b (q - 1) *
          Nat.gcd b (2 * q - 1) * Nat.gcd b (2 * q + 1) := by
      rw [h_b_5fold_1, h352.1.1.1, h_354_1.2.1.1]; ring
    have h_WU_b_prod :
        Nat.gcd W_U b * Nat.gcd W_Ubar b =
          Nat.gcd b q * Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) := by
      rw [h354_odd.1.2, h_b_5fold_1, h352.1.1.2.1]; ring
    have hd_b5_W :
        Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) ∣ W_U * W_Ubar := by
      have hd_prod : Nat.gcd b q * Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) ∣ W_U * W_Ubar := by
        rw [← h_WU_b_prod]
        exact Nat.mul_dvd_mul (Nat.gcd_dvd_left W_U b) (Nat.gcd_dvd_left W_Ubar b)
      exact dvd_trans (dvd_mul_left _ (Nat.gcd b q)) hd_prod
    have h_abs_b5 :
        Nat.gcd (W_U * W_Ubar) (Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1))) =
          Nat.gcd b (q * (q - 1) * (q + 1) * (2 * q - 1) * (2 * q + 1)) :=
      Nat.gcd_eq_right hd_b5_W
    -- Floor d
    have hc_d_inter : Nat.Coprime (Nat.gcd (p * (p - 1) * (p + 1)) d) (Nat.gcd ((2 * p - 1) * (2 * p + 1)) d) := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hdd : Nat.gcd (Nat.gcd (p * (p - 1) * (p + 1)) d) (Nat.gcd ((2 * p - 1) * (2 * p + 1)) d) ∣ d :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ d)
      have hd1 := Nat.dvd_gcd hdd h_d_inter_dvd3
      rwa [hcd3.gcd_eq_one] at hd1
    have hc_d_Gall_2p : Nat.Coprime (Nat.gcd d G_all) (Nat.gcd ((2 * p - 1) * (2 * p + 1)) d) := by
      rwa [h352.1.2.2.1]
    have h_d_5fold_1 :
        Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d =
          Nat.gcd d G_all * Nat.gcd ((2 * p - 1) * (2 * p + 1)) d := by
      have hmul : p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1) =
          (p * (p - 1) * (p + 1)) * ((2 * p - 1) * (2 * p + 1)) := by ring
      rw [hmul, Nat.gcd_comm _ d,
          h_gcd_mul_cop d _ _ (by
            rwa [Nat.gcd_comm d (p * (p - 1) * (p + 1)), Nat.gcd_comm d ((2 * p - 1) * (2 * p + 1))]),
          Nat.gcd_comm d (p * (p - 1) * (p + 1)), ← h352.1.2.2.1,
          Nat.gcd_comm d ((2 * p - 1) * (2 * p + 1))]
    have h_d_5fold_2 :
        Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d =
          Nat.gcd p d * Nat.gcd (p - 1) d * Nat.gcd (p + 1) d *
          Nat.gcd (2 * p - 1) d * Nat.gcd (2 * p + 1) d := by
      rw [h_d_5fold_1, h352.1.2.1, h_354_1.2.2.1]; ring
    have h_WW_d_prod :
        Nat.gcd W_W d * Nat.gcd W_Wbar d =
          Nat.gcd p d * Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d := by
      rw [h354_odd.2.2, h_d_5fold_1, h352.1.2.2.1]; ring
    have hd_d5_W :
        Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d ∣ W_W * W_Wbar := by
      have hd_prod : Nat.gcd p d * Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d ∣ W_W * W_Wbar := by
        rw [← h_WW_d_prod]
        exact Nat.mul_dvd_mul (Nat.gcd_dvd_left W_W d) (Nat.gcd_dvd_left W_Wbar d)
      exact dvd_trans (dvd_mul_left _ (Nat.gcd p d)) hd_prod
    have h_abs_d5 :
        Nat.gcd (W_W * W_Wbar) (Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d) =
          Nat.gcd (p * (p - 1) * (p + 1) * (2 * p - 1) * (2 * p + 1)) d :=
      Nat.gcd_eq_right hd_d5_W
    exact ⟨⟨hc_b_Gall_2q, h_b_5fold_1, h_b_5fold_2, h_WU_b_prod, hd_b5_W, h_abs_b5⟩,
           ⟨hc_d_Gall_2p, h_d_5fold_1, h_d_5fold_2, h_WW_d_prod, hd_d5_W, h_abs_d5⟩⟩
  exact ⟨⟨⟨⟨h_bez_q, h_bez_p⟩,
           ⟨⟨h_b_inter_1, h_b_inter_2, h_b_inter_dvd3⟩,
            ⟨h_d_inter_1, h_d_inter_2, h_d_inter_dvd3⟩,
            h_bd_5fold_collapse⟩⟩,
          ⟨⟨h_b_5fold_tbar, h_b_5fold_ta⟩, ⟨h_d_5fold_rc, h_d_5fold_uc⟩⟩⟩,
         h_part3⟩

/-- **Three-Layer Cross-Domain Resonant-Window Pairs, Twenty-One-Factor Atomic Ensemble, and
Dual Middle-Shift Factorization Theorem (Theorem 356)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Remaining Cross-Domain Resonant-Window Pairs $(W_{\bar{U}}, W_W)$, $(W_U, W_{\bar{W}})$,
   $(W_U, W_W)$ and Complete Four-Branch Total Resonant Window across $G_{\text{all}}$ (Odd $(p, q)$)**:
   When $\operatorname{Coprime}(p, 2)$ and $\operatorname{Coprime}(q, 2)$:
   - $\gcd(\gcd(W_{\bar{U}}, W_W), G_{\text{tot}}) \cdot \gcd(\gcd(W_{\bar{U}}, W_W), G_{\text{tot}}')
     = \gcd(\gcd(W_{\bar{U}}, W_W), G_{00}) \cdot \gcd(\gcd(W_{\bar{U}}, W_W), G_{\text{all}})$,
     $\gcd(\gcd(W_U, W_{\bar{W}}), G_{\text{tot}}) \cdot \gcd(\gcd(W_U, W_{\bar{W}}), G_{\text{tot}}')
     = \gcd(\gcd(W_U, W_{\bar{W}}), G_{00}) \cdot \gcd(\gcd(W_U, W_{\bar{W}}), G_{\text{all}})$,
     $\gcd(\gcd(W_U, W_W), G_{\text{tot}}) \cdot \gcd(\gcd(W_U, W_W), G_{\text{tot}}')
     = \gcd(\gcd(W_U, W_W), G_{00}) \cdot \gcd(\gcd(W_U, W_W), G_{\text{all}})$, and
     $\gcd(\gcd(\gcd(W_U, W_{\bar{U}}), \gcd(W_W, W_{\bar{W}})), G_{\text{tot}}) \cdot
      \gcd(\gcd(\gcd(W_U, W_{\bar{U}}), \gcd(W_W, W_{\bar{W}})), G_{\text{tot}}')
     = \gcd(\gcd(\gcd(W_U, W_{\bar{U}}), \gcd(W_W, W_{\bar{W}})), G_{00}) \cdot
       \gcd(\gcd(\gcd(W_U, W_{\bar{U}}), \gcd(W_W, W_{\bar{W}})), G_{\text{all}})$,
   - Under $1 \le u_c$, $\gcd(\gcd(W_{\bar{U}}, W_W), G_{\text{all}})$ factors across
     $(G_{00}, G_{01}, G_{01}', G_{10}, G_{10}', G_{22}, G_{22}')$ into pure-remainder GCDs in $(\bar{t}_a, u_c)$,
   - Under $1 \le k_c$ and $1 \le t_a$, $\gcd(\gcd(W_U, W_{\bar{W}}), G_{\text{all}})$ factors into
     pure-remainder GCDs in $(t_a, r_c)$,
   - Under $1 \le t_a$ and $1 \le u_c$, $\gcd(\gcd(W_U, W_W), G_{\text{all}})$ factors into
     pure-remainder GCDs in $(t_a, u_c)$,
   - Under $1 \le k_c$, $1 \le t_a$, and $1 \le u_c$,
     $\gcd(\gcd(\gcd(W_U, W_{\bar{U}}), \gcd(W_W, W_{\bar{W}})), G_{\text{all}})$ factors into
     4-branch pure-remainder GCDs in $(t_a, \bar{t}_a, u_c, r_c)$.
2. **Complete 21-Factor Atomic Resonant-Window Multiplicative GCD Decompositions against $G_{\text{all}}$**:
   When $\operatorname{Coprime}(p, 2)$ and $\operatorname{Coprime}(q, 2)$, each of the four resonant
   windows $W_{\bar{U}}$, $W_{\bar{W}}$ (under $1 \le k_c$), $W_W$ (under $1 \le u_c$), and $W_U$
   (under $1 \le t_a$) factors against $G_{\text{all}}$ into the product of 21 atomic remainder-to-global
   GCDs across $G_{00}, G_{01}, G_{01}', G_{10}, G_{10}', G_{22}, G_{22}'$.
3. **Unconditional Dual Middle-Shift Coprime Product Divisibility and Odd-$(p, q)$ Dual Middle-Shift
   Factorization across $G_{\text{all}}$**:
   - Unconditionally:
     $\operatorname{Coprime}(\gcd(\bar{t}_a, G_{\text{tot}}), \gcd(\bar{t}_a + 1, G_{\text{tot}}'))$ and
     $\gcd(\bar{t}_a, G_{\text{tot}}) \cdot \gcd(\bar{t}_a + 1, G_{\text{tot}}') \mid \gcd(W_{\bar{U}}, G_{\text{all}})$;
     under $1 \le k_c$,
     $\operatorname{Coprime}(\gcd(r_c, G_{\text{tot}}), \gcd(r_c + 1, G_{\text{tot}}'))$ and
     $\gcd(r_c, G_{\text{tot}}) \cdot \gcd(r_c + 1, G_{\text{tot}}') \mid \gcd(W_{\bar{W}}, G_{\text{all}})$;
     under $1 \le u_c$,
     $\operatorname{Coprime}(\gcd(u_c + 1, G_{\text{tot}}), \gcd(u_c, G_{\text{tot}}'))$ and
     $\gcd(u_c + 1, G_{\text{tot}}) \cdot \gcd(u_c, G_{\text{tot}}') \mid \gcd(W_W, G_{\text{all}})$;
     under $1 \le t_a$,
     $\operatorname{Coprime}(\gcd(t_a + 1, G_{\text{tot}}), \gcd(t_a, G_{\text{tot}}'))$ and
     $\gcd(t_a + 1, G_{\text{tot}}) \cdot \gcd(t_a, G_{\text{tot}}') \mid \gcd(W_U, G_{\text{all}})$.
   - When $\operatorname{Coprime}(p, 2)$ and $\operatorname{Coprime}(q, 2)$, the 8 middle-shift
     factors across $G_{00}, G_{01}, G_{01}', G_{10}, G_{10}', G_{22}, G_{22}'$ recombine into
     $\gcd(\bar{t}_a, G_{\text{tot}}) \cdot \gcd(\bar{t}_a + 1, G_{\text{tot}}')$ for $W_{\bar{U}}$,
     $\gcd(r_c, G_{\text{tot}}) \cdot \gcd(r_c + 1, G_{\text{tot}}')$ for $W_{\bar{W}}$ (under $1 \le k_c$),
     $\gcd(u_c + 1, G_{\text{tot}}) \cdot \gcd(u_c, G_{\text{tot}}')$ for $W_W$ (under $1 \le u_c$), and
     $\gcd(t_a + 1, G_{\text{tot}}) \cdot \gcd(t_a, G_{\text{tot}}')$ for $W_U$ (under $1 \le t_a$). -/
theorem three_layer_cross_domain_window_and_twentyone_factor_atomic_ensemble_of_lt_Q₃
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
    -- 1. Remaining cross-domain resonant-window pairs and 4-branch total window across G_all (odd p, q)
    ((Nat.Coprime p 2 → Nat.Coprime q 2 →
        (Nat.gcd (Nat.gcd W_Ubar W_W) G_tot * Nat.gcd (Nat.gcd W_Ubar W_W) G_tot' =
           Nat.gcd (Nat.gcd W_Ubar W_W) G₀₀ * Nat.gcd (Nat.gcd W_Ubar W_W) G_all ∧
         Nat.gcd (Nat.gcd W_U W_Wbar) G_tot * Nat.gcd (Nat.gcd W_U W_Wbar) G_tot' =
           Nat.gcd (Nat.gcd W_U W_Wbar) G₀₀ * Nat.gcd (Nat.gcd W_U W_Wbar) G_all ∧
         Nat.gcd (Nat.gcd W_U W_W) G_tot * Nat.gcd (Nat.gcd W_U W_W) G_tot' =
           Nat.gcd (Nat.gcd W_U W_W) G₀₀ * Nat.gcd (Nat.gcd W_U W_W) G_all ∧
         Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G_tot *
           Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G_tot' =
           Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G₀₀ *
           Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G_all) ∧
        ((1 ≤ u_c →
          Nat.gcd (Nat.gcd W_Ubar W_W) G_all =
            Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (u_c * (u_c + 1) * (2 * u_c + 1))) G₀₀ *
            Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
              ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₀₁ *
            Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
              (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₀₁' *
            Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
              ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₁₀ *
            Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
              (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₁₀' *
            Nat.gcd (Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))
              ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))) G₂₂ *
            Nat.gcd (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))
              (u_c * (2 * u_c - 1) * (2 * u_c + 1))) G₂₂') ∧
         (1 ≤ k_c → 1 ≤ t_a →
          Nat.gcd (Nat.gcd W_U W_Wbar) G_all =
            Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ *
            Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
              (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₀₁ *
            Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
              ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₀₁' *
            Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
              (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₁₀ *
            Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
              ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₁₀' *
            Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
              (r_c * (2 * r_c - 1) * (2 * r_c + 1))) G₂₂ *
            Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
              ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) G₂₂') ∧
         (1 ≤ t_a → 1 ≤ u_c →
          Nat.gcd (Nat.gcd W_U W_W) G_all =
            Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (u_c * (u_c + 1) * (2 * u_c + 1))) G₀₀ *
            Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
              ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₀₁ *
            Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
              (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₀₁' *
            Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
              ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₁₀ *
            Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
              (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₁₀' *
            Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
              ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))) G₂₂ *
            Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
              (u_c * (2 * u_c - 1) * (2 * u_c + 1))) G₂₂') ∧
         (1 ≤ k_c → 1 ≤ t_a → 1 ≤ u_c →
          Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G_all =
            Nat.gcd (Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)))
              (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1)))) G₀₀ *
            Nat.gcd (Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
              (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6))
              (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
              (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6))) G₀₁ *
            Nat.gcd (Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
              ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6))
              (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
              ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6))) G₀₁' *
            Nat.gcd (Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
              (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6))
              (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
              (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6))) G₁₀ *
            Nat.gcd (Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
              ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6))
              (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
              ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6))) G₁₀' *
            Nat.gcd (Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
              (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)))
              (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))
              (r_c * (2 * r_c - 1) * (2 * r_c + 1)))) G₂₂ *
            Nat.gcd (Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
              ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)))
              (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1))
              ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)))) G₂₂'))) ∧
     -- 2. Complete 21-factor atomic resonant-window decompositions against G_all (odd p, q)
     (Nat.Coprime p 2 → Nat.Coprime q 2 →
       Nat.gcd W_Ubar G_all =
         (Nat.gcd tbar_a G₀₀ * Nat.gcd (tbar_a + 1) G₀₀ * Nat.gcd (2 * tbar_a + 1) G₀₀) *
         (Nat.gcd tbar_a G₀₁ * Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₀₁)) *
         (Nat.gcd (tbar_a + 1) G₀₁' * Nat.gcd tbar_a (Nat.gcd 6 G₀₁') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₀₁')) *
         (Nat.gcd tbar_a G₁₀ * Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₁₀)) *
         (Nat.gcd (tbar_a + 1) G₁₀' * Nat.gcd tbar_a (Nat.gcd 6 G₁₀') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₁₀')) *
         (Nat.gcd tbar_a G₂₂ * Nat.gcd (2 * tbar_a - 1) G₂₂ * Nat.gcd (2 * tbar_a + 1) G₂₂) *
         (Nat.gcd (tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 3) G₂₂') ∧
       (1 ≤ k_c →
        Nat.gcd W_Wbar G_all =
          (Nat.gcd r_c G₀₀ * Nat.gcd (r_c + 1) G₀₀ * Nat.gcd (2 * r_c + 1) G₀₀) *
          (Nat.gcd r_c G₀₁ * Nat.gcd (r_c - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₀₁)) *
          (Nat.gcd (r_c + 1) G₀₁' * Nat.gcd r_c (Nat.gcd 6 G₀₁') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₀₁')) *
          (Nat.gcd r_c G₁₀ * Nat.gcd (r_c - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₁₀)) *
          (Nat.gcd (r_c + 1) G₁₀' * Nat.gcd r_c (Nat.gcd 6 G₁₀') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₁₀')) *
          (Nat.gcd r_c G₂₂ * Nat.gcd (2 * r_c - 1) G₂₂ * Nat.gcd (2 * r_c + 1) G₂₂) *
          (Nat.gcd (r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 3) G₂₂')) ∧
       (1 ≤ u_c →
        Nat.gcd W_W G_all =
          (Nat.gcd u_c G₀₀ * Nat.gcd (u_c + 1) G₀₀ * Nat.gcd (2 * u_c + 1) G₀₀) *
          (Nat.gcd (u_c + 1) G₀₁ * Nat.gcd u_c (Nat.gcd 6 G₀₁) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₀₁)) *
          (Nat.gcd u_c G₀₁' * Nat.gcd (u_c - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₀₁')) *
          (Nat.gcd (u_c + 1) G₁₀ * Nat.gcd u_c (Nat.gcd 6 G₁₀) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₁₀)) *
          (Nat.gcd u_c G₁₀' * Nat.gcd (u_c - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₁₀')) *
          (Nat.gcd (u_c + 1) G₂₂ * Nat.gcd (2 * u_c + 1) G₂₂ * Nat.gcd (2 * u_c + 3) G₂₂) *
          (Nat.gcd u_c G₂₂' * Nat.gcd (2 * u_c - 1) G₂₂' * Nat.gcd (2 * u_c + 1) G₂₂')) ∧
       (1 ≤ t_a →
        Nat.gcd W_U G_all =
          (Nat.gcd t_a G₀₀ * Nat.gcd (t_a + 1) G₀₀ * Nat.gcd (2 * t_a + 1) G₀₀) *
          (Nat.gcd (t_a + 1) G₀₁ * Nat.gcd t_a (Nat.gcd 6 G₀₁) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₀₁)) *
          (Nat.gcd t_a G₀₁' * Nat.gcd (t_a - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₀₁')) *
          (Nat.gcd (t_a + 1) G₁₀ * Nat.gcd t_a (Nat.gcd 6 G₁₀) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₁₀)) *
          (Nat.gcd t_a G₁₀' * Nat.gcd (t_a - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₁₀')) *
          (Nat.gcd (t_a + 1) G₂₂ * Nat.gcd (2 * t_a + 1) G₂₂ * Nat.gcd (2 * t_a + 3) G₂₂) *
          (Nat.gcd t_a G₂₂' * Nat.gcd (2 * t_a - 1) G₂₂' * Nat.gcd (2 * t_a + 1) G₂₂')))) ∧
    -- 3. Unconditional dual middle-shift coprime product divisibility and odd-(p, q) factorization across G_all
    (((Nat.Coprime (Nat.gcd tbar_a G_tot) (Nat.gcd (tbar_a + 1) G_tot') ∧
       Nat.gcd tbar_a G_tot * Nat.gcd (tbar_a + 1) G_tot' ∣ Nat.gcd W_Ubar G_all) ∧
      (1 ≤ k_c →
       Nat.Coprime (Nat.gcd r_c G_tot) (Nat.gcd (r_c + 1) G_tot') ∧
       Nat.gcd r_c G_tot * Nat.gcd (r_c + 1) G_tot' ∣ Nat.gcd W_Wbar G_all) ∧
      (1 ≤ u_c →
       Nat.Coprime (Nat.gcd (u_c + 1) G_tot) (Nat.gcd u_c G_tot') ∧
       Nat.gcd (u_c + 1) G_tot * Nat.gcd u_c G_tot' ∣ Nat.gcd W_W G_all) ∧
      (1 ≤ t_a →
       Nat.Coprime (Nat.gcd (t_a + 1) G_tot) (Nat.gcd t_a G_tot') ∧
       Nat.gcd (t_a + 1) G_tot * Nat.gcd t_a G_tot' ∣ Nat.gcd W_U G_all)) ∧
     (Nat.Coprime p 2 → Nat.Coprime q 2 →
       Nat.gcd W_Ubar G_all =
         Nat.gcd tbar_a G_tot * Nat.gcd (tbar_a + 1) G_tot' *
         Nat.gcd (2 * tbar_a + 1) G₀₀ *
         (Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₀₁)) *
         (Nat.gcd tbar_a (Nat.gcd 6 G₀₁') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₀₁')) *
         (Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₁₀)) *
         (Nat.gcd tbar_a (Nat.gcd 6 G₁₀') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₁₀')) *
         (Nat.gcd (2 * tbar_a - 1) G₂₂ * Nat.gcd (2 * tbar_a + 1) G₂₂) *
         (Nat.gcd (2 * tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 3) G₂₂') ∧
       (1 ≤ k_c →
        Nat.gcd W_Wbar G_all =
          Nat.gcd r_c G_tot * Nat.gcd (r_c + 1) G_tot' *
          Nat.gcd (2 * r_c + 1) G₀₀ *
          (Nat.gcd (r_c - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₀₁)) *
          (Nat.gcd r_c (Nat.gcd 6 G₀₁') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₀₁')) *
          (Nat.gcd (r_c - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₁₀)) *
          (Nat.gcd r_c (Nat.gcd 6 G₁₀') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₁₀')) *
          (Nat.gcd (2 * r_c - 1) G₂₂ * Nat.gcd (2 * r_c + 1) G₂₂) *
          (Nat.gcd (2 * r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 3) G₂₂')) ∧
       (1 ≤ u_c →
        Nat.gcd W_W G_all =
          Nat.gcd (u_c + 1) G_tot * Nat.gcd u_c G_tot' *
          Nat.gcd (2 * u_c + 1) G₀₀ *
          (Nat.gcd u_c (Nat.gcd 6 G₀₁) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₀₁)) *
          (Nat.gcd (u_c - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₀₁')) *
          (Nat.gcd u_c (Nat.gcd 6 G₁₀) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₁₀)) *
          (Nat.gcd (u_c - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₁₀')) *
          (Nat.gcd (2 * u_c + 1) G₂₂ * Nat.gcd (2 * u_c + 3) G₂₂) *
          (Nat.gcd (2 * u_c - 1) G₂₂' * Nat.gcd (2 * u_c + 1) G₂₂')) ∧
       (1 ≤ t_a →
        Nat.gcd W_U G_all =
          Nat.gcd (t_a + 1) G_tot * Nat.gcd t_a G_tot' *
          Nat.gcd (2 * t_a + 1) G₀₀ *
          (Nat.gcd t_a (Nat.gcd 6 G₀₁) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₀₁)) *
          (Nat.gcd (t_a - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₀₁')) *
          (Nat.gcd t_a (Nat.gcd 6 G₁₀) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₁₀)) *
          (Nat.gcd (t_a - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₁₀')) *
          (Nat.gcd (2 * t_a + 1) G₂₂ * Nat.gcd (2 * t_a + 3) G₂₂) *
          (Nat.gcd (2 * t_a - 1) G₂₂' * Nat.gcd (2 * t_a + 1) G₂₂')))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot G₀₁' G₁₀' G₂₂' G_tot' G_all
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul4 := h_317.1.1
  clear h_317
  have h_344 := three_layer_resonant_window_four_layer_global_tot_decomposition_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_344_G00 := h_344.1.1.1
  have h_344_G22 := h_344.1.1.2
  have h_344_01_10 := h_344.1.2
  clear h_344
  have h_345 := three_layer_complementary_global_cross_domain_decomposition_and_divisor_tot_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_345_22' := h_345.1.1
  have h_345_01'_10' := h_345.1.2
  clear h_345
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul4' := h_346.1.2.1
  clear h_346
  have h_347 := three_layer_joint_complementary_window_tot_prime_and_cross_quartet_divisor_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_347_pr := h_347.2.2.1
  have h_347_fl := h_347.2.2.2
  clear h_347
  have h_348 := three_layer_cross_domain_window_tot_prime_and_consecutive_triple_divisor_synthesis_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_348_1 := h_348.1.1
  have h_348_2 := h_348.1.2
  clear h_348
  have h_350 := three_layer_twelvefold_atomic_and_middle_shift_window_tot_prime_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_350_3 := h_350.2
  clear h_350
  have h_352 := three_layer_seven_component_odd_global_ensemble_and_consecutive_triple_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_352_2 := h_352.1.2
  clear h_352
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
  -- 1. Remaining cross-domain resonant-window pairs and 4-branch total window across G_all (odd p, q)
  have h_part1 : Nat.Coprime p 2 → Nat.Coprime q 2 →
      (Nat.gcd (Nat.gcd W_Ubar W_W) G_tot * Nat.gcd (Nat.gcd W_Ubar W_W) G_tot' =
         Nat.gcd (Nat.gcd W_Ubar W_W) G₀₀ * Nat.gcd (Nat.gcd W_Ubar W_W) G_all ∧
       Nat.gcd (Nat.gcd W_U W_Wbar) G_tot * Nat.gcd (Nat.gcd W_U W_Wbar) G_tot' =
         Nat.gcd (Nat.gcd W_U W_Wbar) G₀₀ * Nat.gcd (Nat.gcd W_U W_Wbar) G_all ∧
       Nat.gcd (Nat.gcd W_U W_W) G_tot * Nat.gcd (Nat.gcd W_U W_W) G_tot' =
         Nat.gcd (Nat.gcd W_U W_W) G₀₀ * Nat.gcd (Nat.gcd W_U W_W) G_all ∧
       Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G_tot *
         Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G_tot' =
         Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G₀₀ *
         Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G_all) ∧
      ((1 ≤ u_c →
        Nat.gcd (Nat.gcd W_Ubar W_W) G_all =
          Nat.gcd (Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (u_c * (u_c + 1) * (2 * u_c + 1))) G₀₀ *
          Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
            ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₀₁ *
          Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
            (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₀₁' *
          Nat.gcd (Nat.gcd (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6)
            ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₁₀ *
          Nat.gcd (Nat.gcd ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6)
            (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₁₀' *
          Nat.gcd (Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))
            ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))) G₂₂ *
          Nat.gcd (Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))
            (u_c * (2 * u_c - 1) * (2 * u_c + 1))) G₂₂') ∧
       (1 ≤ k_c → 1 ≤ t_a →
        Nat.gcd (Nat.gcd W_U W_Wbar) G_all =
          Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (r_c * (r_c + 1) * (2 * r_c + 1))) G₀₀ *
          Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₀₁ *
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₀₁' *
          Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6)) G₁₀ *
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6)) G₁₀' *
          Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
            (r_c * (2 * r_c - 1) * (2 * r_c + 1))) G₂₂ *
          Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
            ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))) G₂₂') ∧
       (1 ≤ t_a → 1 ≤ u_c →
        Nat.gcd (Nat.gcd W_U W_W) G_all =
          Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (u_c * (u_c + 1) * (2 * u_c + 1))) G₀₀ *
          Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
            ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₀₁ *
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₀₁' *
          Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
            ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)) G₁₀ *
          Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)) G₁₀' *
          Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
            ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))) G₂₂ *
          Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
            (u_c * (2 * u_c - 1) * (2 * u_c + 1))) G₂₂') ∧
       (1 ≤ k_c → 1 ≤ t_a → 1 ≤ u_c →
        Nat.gcd (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)) G_all =
          Nat.gcd (Nat.gcd (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)))
            (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (r_c * (r_c + 1) * (2 * r_c + 1)))) G₀₀ *
          Nat.gcd (Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
            (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6))
            (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6))) G₀₁ *
          Nat.gcd (Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6))
            (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6))) G₀₁' *
          Nat.gcd (Nat.gcd (Nat.gcd ((t_a + 1) * Nat.gcd (t_a * (2 * t_a + 1)) 6)
            (tbar_a * Nat.gcd ((tbar_a - 1) * (2 * tbar_a - 1)) 6))
            (Nat.gcd ((u_c + 1) * Nat.gcd (u_c * (2 * u_c + 1)) 6)
            (r_c * Nat.gcd ((r_c - 1) * (2 * r_c - 1)) 6))) G₁₀ *
          Nat.gcd (Nat.gcd (Nat.gcd (t_a * Nat.gcd ((t_a - 1) * (2 * t_a - 1)) 6)
            ((tbar_a + 1) * Nat.gcd (tbar_a * (2 * tbar_a + 1)) 6))
            (Nat.gcd (u_c * Nat.gcd ((u_c - 1) * (2 * u_c - 1)) 6)
            ((r_c + 1) * Nat.gcd (r_c * (2 * r_c + 1)) 6))) G₁₀' *
          Nat.gcd (Nat.gcd (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
            (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)))
            (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))
            (r_c * (2 * r_c - 1) * (2 * r_c + 1)))) G₂₂ *
          Nat.gcd (Nat.gcd (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1))
            ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)))
            (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1))
            ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)))) G₂₂')) := by
    intro hp2 hq2
    have h2 := h_352_2 hp2 hq2
    have h_mul7 := h2.2.1
    have h_prod := h2.2.2.1
    refine ⟨⟨h_prod (Nat.gcd W_Ubar W_W),
             h_prod (Nat.gcd W_U W_Wbar),
             h_prod (Nat.gcd W_U W_W),
             h_prod (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar))⟩,
            ⟨fun hu => ?_, fun hkc hta => ?_, fun hta hu => ?_, fun hkc hta hu => ?_⟩⟩
    · have h := h_348_1.1 hu
      have h01 := h_gcd_pair W_Ubar W_W _ _ G₀₁ h_344_01_10.2.1.1.1 h_344_01_10.2.2.1.1.1
      have h10 := h_gcd_pair W_Ubar W_W _ _ G₁₀ h_344_01_10.2.1.2.1 h_344_01_10.2.2.1.2.1
      have h22 := h_gcd_pair W_Ubar W_W _ _ G₂₂ h_344_G22.2.1.1 h_344_G22.2.2.1.1
      rw [h_mul7 (Nat.gcd W_Ubar W_W), h.1, h01, h.2.1, h10, h.2.2.1, h22, h.2.2.2.1]
    · have h := h_348_1.2.1 hkc hta
      have h01 := h_gcd_pair W_U W_Wbar _ _ G₀₁ h_344_01_10.1.1.1 (h_344_01_10.2.2.2 hkc).1.1
      have h10 := h_gcd_pair W_U W_Wbar _ _ G₁₀ h_344_01_10.1.2.1 (h_344_01_10.2.2.2 hkc).2.1
      have h22 := h_gcd_pair W_U W_Wbar _ _ G₂₂ h_344_G22.1.1 (h_344_G22.2.2.2 hkc).1
      rw [h_mul7 (Nat.gcd W_U W_Wbar), h.1, h01, h.2.1, h10, h.2.2.1, h22, h.2.2.2.1]
    · have h := h_348_1.2.2 hta hu
      have h01 := h_gcd_pair W_U W_W _ _ G₀₁ h_344_01_10.1.1.1 h_344_01_10.2.2.1.1.1
      have h10 := h_gcd_pair W_U W_W _ _ G₁₀ h_344_01_10.1.2.1 h_344_01_10.2.2.1.2.1
      have h22 := h_gcd_pair W_U W_W _ _ G₂₂ h_344_G22.1.1 h_344_G22.2.2.1.1
      rw [h_mul7 (Nat.gcd W_U W_W), h.1, h01, h.2.1, h10, h.2.2.1, h22, h.2.2.2.1]
    · have h := h_348_2 hkc hta hu
      have h_pr_01 := h_gcd_pair W_U W_Ubar _ _ G₀₁ h_344_01_10.1.1.1 h_344_01_10.2.1.1.1
      have h_fl_01 := h_gcd_pair W_W W_Wbar _ _ G₀₁ h_344_01_10.2.2.1.1.1 (h_344_01_10.2.2.2 hkc).1.1
      have h01 := h_gcd_pair (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar) _ _ G₀₁ h_pr_01 h_fl_01
      have h_pr_10 := h_gcd_pair W_U W_Ubar _ _ G₁₀ h_344_01_10.1.2.1 h_344_01_10.2.1.2.1
      have h_fl_10 := h_gcd_pair W_W W_Wbar _ _ G₁₀ h_344_01_10.2.2.1.2.1 (h_344_01_10.2.2.2 hkc).2.1
      have h10 := h_gcd_pair (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar) _ _ G₁₀ h_pr_10 h_fl_10
      have h_pr_22 := h_gcd_pair W_U W_Ubar _ _ G₂₂ h_344_G22.1.1 h_344_G22.2.1.1
      have h_fl_22 := h_gcd_pair W_W W_Wbar _ _ G₂₂ h_344_G22.2.2.1.1 (h_344_G22.2.2.2 hkc).1
      have h22 := h_gcd_pair (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar) _ _ G₂₂ h_pr_22 h_fl_22
      rw [h_mul7 (Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd W_W W_Wbar)),
          h.1, h01, h.2.1, h10, h.2.2.1, h22, h.2.2.2.1]
  -- 2. Complete 21-factor atomic resonant-window decompositions against G_all (odd p, q)
  have h_part2 : Nat.Coprime p 2 → Nat.Coprime q 2 →
      Nat.gcd W_Ubar G_all =
        (Nat.gcd tbar_a G₀₀ * Nat.gcd (tbar_a + 1) G₀₀ * Nat.gcd (2 * tbar_a + 1) G₀₀) *
        (Nat.gcd tbar_a G₀₁ * Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₀₁)) *
        (Nat.gcd (tbar_a + 1) G₀₁' * Nat.gcd tbar_a (Nat.gcd 6 G₀₁') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₀₁')) *
        (Nat.gcd tbar_a G₁₀ * Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₁₀)) *
        (Nat.gcd (tbar_a + 1) G₁₀' * Nat.gcd tbar_a (Nat.gcd 6 G₁₀') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₁₀')) *
        (Nat.gcd tbar_a G₂₂ * Nat.gcd (2 * tbar_a - 1) G₂₂ * Nat.gcd (2 * tbar_a + 1) G₂₂) *
        (Nat.gcd (tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 3) G₂₂') ∧
      (1 ≤ k_c →
       Nat.gcd W_Wbar G_all =
         (Nat.gcd r_c G₀₀ * Nat.gcd (r_c + 1) G₀₀ * Nat.gcd (2 * r_c + 1) G₀₀) *
         (Nat.gcd r_c G₀₁ * Nat.gcd (r_c - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₀₁)) *
         (Nat.gcd (r_c + 1) G₀₁' * Nat.gcd r_c (Nat.gcd 6 G₀₁') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₀₁')) *
         (Nat.gcd r_c G₁₀ * Nat.gcd (r_c - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₁₀)) *
         (Nat.gcd (r_c + 1) G₁₀' * Nat.gcd r_c (Nat.gcd 6 G₁₀') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₁₀')) *
         (Nat.gcd r_c G₂₂ * Nat.gcd (2 * r_c - 1) G₂₂ * Nat.gcd (2 * r_c + 1) G₂₂) *
         (Nat.gcd (r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 3) G₂₂')) ∧
      (1 ≤ u_c →
       Nat.gcd W_W G_all =
         (Nat.gcd u_c G₀₀ * Nat.gcd (u_c + 1) G₀₀ * Nat.gcd (2 * u_c + 1) G₀₀) *
         (Nat.gcd (u_c + 1) G₀₁ * Nat.gcd u_c (Nat.gcd 6 G₀₁) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₀₁)) *
         (Nat.gcd u_c G₀₁' * Nat.gcd (u_c - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₀₁')) *
         (Nat.gcd (u_c + 1) G₁₀ * Nat.gcd u_c (Nat.gcd 6 G₁₀) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₁₀)) *
         (Nat.gcd u_c G₁₀' * Nat.gcd (u_c - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₁₀')) *
         (Nat.gcd (u_c + 1) G₂₂ * Nat.gcd (2 * u_c + 1) G₂₂ * Nat.gcd (2 * u_c + 3) G₂₂) *
         (Nat.gcd u_c G₂₂' * Nat.gcd (2 * u_c - 1) G₂₂' * Nat.gcd (2 * u_c + 1) G₂₂')) ∧
      (1 ≤ t_a →
       Nat.gcd W_U G_all =
         (Nat.gcd t_a G₀₀ * Nat.gcd (t_a + 1) G₀₀ * Nat.gcd (2 * t_a + 1) G₀₀) *
         (Nat.gcd (t_a + 1) G₀₁ * Nat.gcd t_a (Nat.gcd 6 G₀₁) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₀₁)) *
         (Nat.gcd t_a G₀₁' * Nat.gcd (t_a - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₀₁')) *
         (Nat.gcd (t_a + 1) G₁₀ * Nat.gcd t_a (Nat.gcd 6 G₁₀) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₁₀)) *
         (Nat.gcd t_a G₁₀' * Nat.gcd (t_a - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₁₀')) *
         (Nat.gcd (t_a + 1) G₂₂ * Nat.gcd (2 * t_a + 1) G₂₂ * Nat.gcd (2 * t_a + 3) G₂₂) *
         (Nat.gcd t_a G₂₂' * Nat.gcd (2 * t_a - 1) G₂₂' * Nat.gcd (2 * t_a + 1) G₂₂')) := by
    intro hp2 hq2
    have h_mul7 := (h_352_2 hp2 hq2).2.1
    refine ⟨?_, fun hkc => ?_, fun hu => ?_, fun hta => ?_⟩
    · rw [h_mul7 W_Ubar, h_344_G00.2.1.2,
          h_344_01_10.2.1.1.2, h_345_01'_10'.1.1.2,
          h_344_01_10.2.1.2.2, h_345_01'_10'.1.2.2,
          h_344_G22.2.1.2, h_345_22'.1.2]
    · rw [h_mul7 W_Wbar, (h_344_G00.2.2.2 hkc).2,
          (h_344_01_10.2.2.2 hkc).1.2, (h_345_01'_10'.2.1 hkc).1.2,
          (h_344_01_10.2.2.2 hkc).2.2, (h_345_01'_10'.2.1 hkc).2.2,
          (h_344_G22.2.2.2 hkc).2, (h_345_22'.2.1 hkc).2]
    · rw [h_mul7 W_W, h_344_G00.2.2.1.2,
          h_344_01_10.2.2.1.1.2, (h_345_01'_10'.2.2.1 hu).1.2,
          h_344_01_10.2.2.1.2.2, (h_345_01'_10'.2.2.1 hu).2.2,
          h_344_G22.2.2.1.2, (h_345_22'.2.2.1 hu).2]
    · rw [h_mul7 W_U, h_344_G00.1.2,
          h_344_01_10.1.1.2, (h_345_01'_10'.2.2.2 hta).1.2,
          h_344_01_10.1.2.2, (h_345_01'_10'.2.2.2 hta).2.2,
          h_344_G22.1.2, (h_345_22'.2.2.2 hta).2]
  -- 3. Unconditional dual middle-shift coprime product divisibility and odd-(p, q) factorization across G_all
  have h_Gtot_dvd_Gall : G_tot ∣ G_all := by
    dsimp only [G_tot, G_all]
    exact ⟨G₀₁' * G₁₀' * G₂₂', by ring⟩
  have h_Gtot'_dvd_Gall : G_tot' ∣ G_all := by
    dsimp only [G_tot', G_all]
    exact ⟨G₀₁ * G₁₀ * G₂₂, by ring⟩
  have h_gcd_mono_right : ∀ X A B : ℕ, A ∣ B → Nat.gcd X A ∣ Nat.gcd X B := by
    intro X A B hAB
    exact Nat.dvd_gcd (Nat.gcd_dvd_left X A) (dvd_trans (Nat.gcd_dvd_right X A) hAB)
  have h_cop_succ : ∀ x A B : ℕ, Nat.Coprime (Nat.gcd x A) (Nat.gcd (x + 1) B) := by
    intro x A B
    have hc : Nat.Coprime x (x + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)
    exact (hc.coprime_dvd_left (Nat.gcd_dvd_left x A)).coprime_dvd_right (Nat.gcd_dvd_left (x + 1) B)
  have hc_mid_Ubar : Nat.Coprime (Nat.gcd tbar_a G_tot) (Nat.gcd (tbar_a + 1) G_tot') :=
    h_cop_succ tbar_a G_tot G_tot'
  have hd_mid_Ubar : Nat.gcd tbar_a G_tot * Nat.gcd (tbar_a + 1) G_tot' ∣ Nat.gcd W_Ubar G_all :=
    hc_mid_Ubar.mul_dvd_of_dvd_of_dvd
      (dvd_trans h_350_3.1.2.1 (h_gcd_mono_right W_Ubar G_tot G_all h_Gtot_dvd_Gall))
      (dvd_trans h_350_3.1.2.2 (h_gcd_mono_right W_Ubar G_tot' G_all h_Gtot'_dvd_Gall))
  have h_mid_Wbar : 1 ≤ k_c →
      Nat.Coprime (Nat.gcd r_c G_tot) (Nat.gcd (r_c + 1) G_tot') ∧
      Nat.gcd r_c G_tot * Nat.gcd (r_c + 1) G_tot' ∣ Nat.gcd W_Wbar G_all := by
    intro hkc
    have hc := h_cop_succ r_c G_tot G_tot'
    exact ⟨hc, hc.mul_dvd_of_dvd_of_dvd
      (dvd_trans (h_350_3.2.2 hkc).1 (h_gcd_mono_right W_Wbar G_tot G_all h_Gtot_dvd_Gall))
      (dvd_trans (h_350_3.2.2 hkc).2 (h_gcd_mono_right W_Wbar G_tot' G_all h_Gtot'_dvd_Gall))⟩
  have h_mid_W : 1 ≤ u_c →
      Nat.Coprime (Nat.gcd (u_c + 1) G_tot) (Nat.gcd u_c G_tot') ∧
      Nat.gcd (u_c + 1) G_tot * Nat.gcd u_c G_tot' ∣ Nat.gcd W_W G_all := by
    intro hu
    have hc := (h_cop_succ u_c G_tot' G_tot).symm
    exact ⟨hc, hc.mul_dvd_of_dvd_of_dvd
      (dvd_trans h_350_3.2.1.1 (h_gcd_mono_right W_W G_tot G_all h_Gtot_dvd_Gall))
      (dvd_trans (h_350_3.2.1.2 hu) (h_gcd_mono_right W_W G_tot' G_all h_Gtot'_dvd_Gall))⟩
  have h_mid_U : 1 ≤ t_a →
      Nat.Coprime (Nat.gcd (t_a + 1) G_tot) (Nat.gcd t_a G_tot') ∧
      Nat.gcd (t_a + 1) G_tot * Nat.gcd t_a G_tot' ∣ Nat.gcd W_U G_all := by
    intro hta
    have hc := (h_cop_succ t_a G_tot' G_tot).symm
    exact ⟨hc, hc.mul_dvd_of_dvd_of_dvd
      (dvd_trans h_350_3.1.1.1 (h_gcd_mono_right W_U G_tot G_all h_Gtot_dvd_Gall))
      (dvd_trans (h_350_3.1.1.2 hta) (h_gcd_mono_right W_U G_tot' G_all h_Gtot'_dvd_Gall))⟩
  have h_part3_odd : Nat.Coprime p 2 → Nat.Coprime q 2 →
      Nat.gcd W_Ubar G_all =
        Nat.gcd tbar_a G_tot * Nat.gcd (tbar_a + 1) G_tot' *
        Nat.gcd (2 * tbar_a + 1) G₀₀ *
        (Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₀₁)) *
        (Nat.gcd tbar_a (Nat.gcd 6 G₀₁') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₀₁')) *
        (Nat.gcd (tbar_a - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * tbar_a - 1) (Nat.gcd 6 G₁₀)) *
        (Nat.gcd tbar_a (Nat.gcd 6 G₁₀') * Nat.gcd (2 * tbar_a + 1) (Nat.gcd 6 G₁₀')) *
        (Nat.gcd (2 * tbar_a - 1) G₂₂ * Nat.gcd (2 * tbar_a + 1) G₂₂) *
        (Nat.gcd (2 * tbar_a + 1) G₂₂' * Nat.gcd (2 * tbar_a + 3) G₂₂') ∧
      (1 ≤ k_c →
       Nat.gcd W_Wbar G_all =
         Nat.gcd r_c G_tot * Nat.gcd (r_c + 1) G_tot' *
         Nat.gcd (2 * r_c + 1) G₀₀ *
         (Nat.gcd (r_c - 1) (Nat.gcd 6 G₀₁) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₀₁)) *
         (Nat.gcd r_c (Nat.gcd 6 G₀₁') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₀₁')) *
         (Nat.gcd (r_c - 1) (Nat.gcd 6 G₁₀) * Nat.gcd (2 * r_c - 1) (Nat.gcd 6 G₁₀)) *
         (Nat.gcd r_c (Nat.gcd 6 G₁₀') * Nat.gcd (2 * r_c + 1) (Nat.gcd 6 G₁₀')) *
         (Nat.gcd (2 * r_c - 1) G₂₂ * Nat.gcd (2 * r_c + 1) G₂₂) *
         (Nat.gcd (2 * r_c + 1) G₂₂' * Nat.gcd (2 * r_c + 3) G₂₂')) ∧
      (1 ≤ u_c →
       Nat.gcd W_W G_all =
         Nat.gcd (u_c + 1) G_tot * Nat.gcd u_c G_tot' *
         Nat.gcd (2 * u_c + 1) G₀₀ *
         (Nat.gcd u_c (Nat.gcd 6 G₀₁) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₀₁)) *
         (Nat.gcd (u_c - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₀₁')) *
         (Nat.gcd u_c (Nat.gcd 6 G₁₀) * Nat.gcd (2 * u_c + 1) (Nat.gcd 6 G₁₀)) *
         (Nat.gcd (u_c - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * u_c - 1) (Nat.gcd 6 G₁₀')) *
         (Nat.gcd (2 * u_c + 1) G₂₂ * Nat.gcd (2 * u_c + 3) G₂₂) *
         (Nat.gcd (2 * u_c - 1) G₂₂' * Nat.gcd (2 * u_c + 1) G₂₂')) ∧
      (1 ≤ t_a →
       Nat.gcd W_U G_all =
         Nat.gcd (t_a + 1) G_tot * Nat.gcd t_a G_tot' *
         Nat.gcd (2 * t_a + 1) G₀₀ *
         (Nat.gcd t_a (Nat.gcd 6 G₀₁) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₀₁)) *
         (Nat.gcd (t_a - 1) (Nat.gcd 6 G₀₁') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₀₁')) *
         (Nat.gcd t_a (Nat.gcd 6 G₁₀) * Nat.gcd (2 * t_a + 1) (Nat.gcd 6 G₁₀)) *
         (Nat.gcd (t_a - 1) (Nat.gcd 6 G₁₀') * Nat.gcd (2 * t_a - 1) (Nat.gcd 6 G₁₀')) *
         (Nat.gcd (2 * t_a + 1) G₂₂ * Nat.gcd (2 * t_a + 3) G₂₂) *
         (Nat.gcd (2 * t_a - 1) G₂₂' * Nat.gcd (2 * t_a + 1) G₂₂')) := by
    intro hp2 hq2
    have h21 := h_part2 hp2 hq2
    refine ⟨?_, fun hkc => ?_, fun hu => ?_, fun hta => ?_⟩
    · rw [h21.1, h_mul4 tbar_a, h_mul4' (tbar_a + 1)]; ring
    · rw [h21.2.1 hkc, h_mul4 r_c, h_mul4' (r_c + 1)]; ring
    · rw [h21.2.2.1 hu, h_mul4 (u_c + 1), h_mul4' u_c]; ring
    · rw [h21.2.2.2 hta, h_mul4 (t_a + 1), h_mul4' t_a]; ring
  exact ⟨⟨h_part1, h_part2⟩, ⟨⟨⟨hc_mid_Ubar, hd_mid_Ubar⟩, h_mid_Wbar, h_mid_W, h_mid_U⟩, h_part3_odd⟩⟩

/-- **Three-Layer Six-Coprime Anti-Diagonal Collapse and Five-Factor Resonant-Window
Ensemble Theorem (Theorem 357)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Unconditional Shifted Complementary Sum Conservation ($(t_a + 1) + \bar{t}_a = b + 1$ and
   $(u_c + 1) + r_c = d + 1$)**:
   - $(t_a + 1) + \bar{t}_a = b + 1$ and $t_a + (\bar{t}_a + 1) = b + 1$,
     $\gcd(t_a + 1, \bar{t}_a) = \gcd(t_a + 1, b + 1) = \gcd(\bar{t}_a, b + 1)$,
     $\gcd(t_a, \bar{t}_a + 1) = \gcd(t_a, b + 1) = \gcd(\bar{t}_a + 1, b + 1)$,
     $\operatorname{Coprime}(\gcd(t_a + 1, \bar{t}_a), \gcd(t_a, \bar{t}_a + 1))$, and
     $\gcd(t_a + 1, \bar{t}_a) \cdot \gcd(t_a, \bar{t}_a + 1)
     = \gcd(\bar{t}_a(\bar{t}_a + 1), b + 1) = \gcd(t_a(t_a + 1), b + 1) \mid b + 1$,
   - $(u_c + 1) + r_c = d + 1$ and $u_c + (r_c + 1) = d + 1$,
     $\gcd(u_c + 1, r_c) = \gcd(u_c + 1, d + 1) = \gcd(r_c, d + 1)$,
     $\gcd(u_c, r_c + 1) = \gcd(u_c, d + 1) = \gcd(r_c + 1, d + 1)$,
     $\operatorname{Coprime}(\gcd(u_c + 1, r_c), \gcd(u_c, r_c + 1))$, and
     $\gcd(u_c + 1, r_c) \cdot \gcd(u_c, r_c + 1)
     = \gcd(r_c(r_c + 1), d + 1) = \gcd(u_c(u_c + 1), d + 1) \mid d + 1$.
2. **Six-Coprime Anti-Diagonal Modulo-6 Trivialization and Pure Shift Projection**:
   When $\operatorname{Coprime}(p, 2)$, $\operatorname{Coprime}(q, 2)$,
   $\operatorname{Coprime}(p, 3)$, and $\operatorname{Coprime}(q, 3)$:
   - $\gcd(6, G_{00}) = 1$, $\gcd(6, G_{01}) = 1$, $\gcd(6, G_{01}') = 1$,
     $\gcd(6, G_{10}) = 1$, and $\gcd(6, G_{10}') = 1$,
   - On $(G_{01}, G_{10}, G_{01}', G_{10}')$, each resonant window $W_{\bar{U}}$, $W_{\bar{W}}$
     (under $1 \le k_c$), $W_W$ (under $1 \le u_c$), and $W_U$ (under $1 \le t_a$) collapses to a
     single linear remainder shift GCD, and the joint complementary windows satisfy:
     - under $1 \le t_a$:
       $\gcd(\gcd(W_U, W_{\bar{U}}), G_{01} G_{01}' G_{10} G_{10}')
       = \gcd(\bar{t}_a, \gcd(b + 1, G_{01})) \cdot \gcd(\bar{t}_a + 1, \gcd(b + 1, G_{01}')) \cdot
         \gcd(\bar{t}_a, \gcd(b + 1, G_{10})) \cdot \gcd(\bar{t}_a + 1, \gcd(b + 1, G_{10}'))$,
     - under $1 \le k_c$ and $1 \le u_c$:
       $\gcd(\gcd(W_W, W_{\bar{W}}), G_{01} G_{01}' G_{10} G_{10}')
       = \gcd(r_c, \gcd(d + 1, G_{01})) \cdot \gcd(r_c + 1, \gcd(d + 1, G_{01}')) \cdot
         \gcd(r_c, \gcd(d + 1, G_{10})) \cdot \gcd(r_c + 1, \gcd(d + 1, G_{10}'))$.
3. **Unconditional Diagonal-Doubled Triple $(G_{00}, G_{22}, G_{22}')$ Multiplicativity and
   Six-Coprime Five-Factor Resonant-Window Decomposition against $G_{\text{all}}$**:
   - Unconditionally:
     $\forall X \in \mathbb{N}, \gcd(X, G_{00} G_{22} G_{22}') = \gcd(X, G_{00}) \cdot \gcd(X, G_{22}) \cdot \gcd(X, G_{22}')$.
   - When $\operatorname{Coprime}(p, 2)$, $\operatorname{Coprime}(q, 2)$,
     $\operatorname{Coprime}(p, 3)$, and $\operatorname{Coprime}(q, 3)$, the 21-factor decomposition
     of $\gcd(W, G_{\text{all}})$ collapses to 5 factors for all four windows $W_{\bar{U}}$,
     $W_{\bar{W}}$ (under $1 \le k_c$), $W_W$ (under $1 \le u_c$), and $W_U$ (under $1 \le t_a$). -/
theorem three_layer_six_coprime_anti_diagonal_collapse_and_five_factor_window_ensemble_of_lt_Q₃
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
    -- 1. Unconditional shifted complementary sum conservation (b + 1 and d + 1)
    (((((t_a + 1) + tbar_a = b + 1 ∧ t_a + (tbar_a + 1) = b + 1) ∧
       (Nat.gcd (t_a + 1) tbar_a = Nat.gcd (t_a + 1) (b + 1) ∧
        Nat.gcd (t_a + 1) tbar_a = Nat.gcd tbar_a (b + 1)) ∧
       (Nat.gcd t_a (tbar_a + 1) = Nat.gcd t_a (b + 1) ∧
        Nat.gcd t_a (tbar_a + 1) = Nat.gcd (tbar_a + 1) (b + 1)) ∧
       Nat.Coprime (Nat.gcd (t_a + 1) tbar_a) (Nat.gcd t_a (tbar_a + 1)) ∧
       Nat.gcd (t_a + 1) tbar_a * Nat.gcd t_a (tbar_a + 1) = Nat.gcd (tbar_a * (tbar_a + 1)) (b + 1) ∧
       Nat.gcd (t_a + 1) tbar_a * Nat.gcd t_a (tbar_a + 1) = Nat.gcd (t_a * (t_a + 1)) (b + 1) ∧
       Nat.gcd (t_a + 1) tbar_a * Nat.gcd t_a (tbar_a + 1) ∣ b + 1) ∧
      (((u_c + 1) + r_c = d + 1 ∧ u_c + (r_c + 1) = d + 1) ∧
       (Nat.gcd (u_c + 1) r_c = Nat.gcd (u_c + 1) (d + 1) ∧
        Nat.gcd (u_c + 1) r_c = Nat.gcd r_c (d + 1)) ∧
       (Nat.gcd u_c (r_c + 1) = Nat.gcd u_c (d + 1) ∧
        Nat.gcd u_c (r_c + 1) = Nat.gcd (r_c + 1) (d + 1)) ∧
       Nat.Coprime (Nat.gcd (u_c + 1) r_c) (Nat.gcd u_c (r_c + 1)) ∧
       Nat.gcd (u_c + 1) r_c * Nat.gcd u_c (r_c + 1) = Nat.gcd (r_c * (r_c + 1)) (d + 1) ∧
       Nat.gcd (u_c + 1) r_c * Nat.gcd u_c (r_c + 1) = Nat.gcd (u_c * (u_c + 1)) (d + 1) ∧
       Nat.gcd (u_c + 1) r_c * Nat.gcd u_c (r_c + 1) ∣ d + 1)) ∧
     -- 2. Six-coprime anti-diagonal modulo-6 trivialization and pure shift projection
     (Nat.Coprime p 2 → Nat.Coprime q 2 → Nat.Coprime p 3 → Nat.Coprime q 3 →
       (Nat.gcd 6 G₀₀ = 1 ∧ Nat.gcd 6 G₀₁ = 1 ∧ Nat.gcd 6 G₀₁' = 1 ∧
        Nat.gcd 6 G₁₀ = 1 ∧ Nat.gcd 6 G₁₀' = 1) ∧
       ((Nat.gcd W_Ubar G₀₁ = Nat.gcd tbar_a G₀₁ ∧
         Nat.gcd W_Ubar G₁₀ = Nat.gcd tbar_a G₁₀ ∧
         Nat.gcd W_Ubar G₀₁' = Nat.gcd (tbar_a + 1) G₀₁' ∧
         Nat.gcd W_Ubar G₁₀' = Nat.gcd (tbar_a + 1) G₁₀') ∧
        (1 ≤ k_c →
         Nat.gcd W_Wbar G₀₁ = Nat.gcd r_c G₀₁ ∧
         Nat.gcd W_Wbar G₁₀ = Nat.gcd r_c G₁₀ ∧
         Nat.gcd W_Wbar G₀₁' = Nat.gcd (r_c + 1) G₀₁' ∧
         Nat.gcd W_Wbar G₁₀' = Nat.gcd (r_c + 1) G₁₀') ∧
        (1 ≤ u_c →
         Nat.gcd W_W G₀₁ = Nat.gcd (u_c + 1) G₀₁ ∧
         Nat.gcd W_W G₁₀ = Nat.gcd (u_c + 1) G₁₀ ∧
         Nat.gcd W_W G₀₁' = Nat.gcd u_c G₀₁' ∧
         Nat.gcd W_W G₁₀' = Nat.gcd u_c G₁₀') ∧
        (1 ≤ t_a →
         Nat.gcd W_U G₀₁ = Nat.gcd (t_a + 1) G₀₁ ∧
         Nat.gcd W_U G₁₀ = Nat.gcd (t_a + 1) G₁₀ ∧
         Nat.gcd W_U G₀₁' = Nat.gcd t_a G₀₁' ∧
         Nat.gcd W_U G₁₀' = Nat.gcd t_a G₁₀')) ∧
       ((1 ≤ t_a →
         Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
           Nat.gcd tbar_a (Nat.gcd (b + 1) G₀₁) *
           Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G₀₁') *
           Nat.gcd tbar_a (Nat.gcd (b + 1) G₁₀) *
           Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G₁₀')) ∧
        (1 ≤ k_c → 1 ≤ u_c →
         Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
           Nat.gcd r_c (Nat.gcd (d + 1) G₀₁) *
           Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G₀₁') *
           Nat.gcd r_c (Nat.gcd (d + 1) G₁₀) *
           Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G₁₀'))))) ∧
    -- 3. Unconditional (G₀₀, G₂₂, G₂₂') multiplicativity and 6-coprime 5-factor window decomposition
    ((∀ X : ℕ, Nat.gcd X (G₀₀ * G₂₂ * G₂₂') = Nat.gcd X G₀₀ * Nat.gcd X G₂₂ * Nat.gcd X G₂₂') ∧
     (Nat.Coprime p 2 → Nat.Coprime q 2 → Nat.Coprime p 3 → Nat.Coprime q 3 →
       Nat.gcd W_Ubar G_all =
         Nat.gcd tbar_a G_tot * Nat.gcd (tbar_a + 1) G_tot' *
         Nat.gcd (2 * tbar_a + 1) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (2 * tbar_a - 1) G₂₂ * Nat.gcd (2 * tbar_a + 3) G₂₂' ∧
       (1 ≤ k_c →
        Nat.gcd W_Wbar G_all =
          Nat.gcd r_c G_tot * Nat.gcd (r_c + 1) G_tot' *
          Nat.gcd (2 * r_c + 1) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (2 * r_c - 1) G₂₂ * Nat.gcd (2 * r_c + 3) G₂₂') ∧
       (1 ≤ u_c →
        Nat.gcd W_W G_all =
          Nat.gcd (u_c + 1) G_tot * Nat.gcd u_c G_tot' *
          Nat.gcd (2 * u_c + 1) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (2 * u_c + 3) G₂₂ * Nat.gcd (2 * u_c - 1) G₂₂') ∧
       (1 ≤ t_a →
        Nat.gcd W_U G_all =
          Nat.gcd (t_a + 1) G_tot * Nat.gcd t_a G_tot' *
          Nat.gcd (2 * t_a + 1) (G₀₀ * G₂₂ * G₂₂') *
          Nat.gcd (2 * t_a + 3) G₂₂ * Nat.gcd (2 * t_a - 1) G₂₂'))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot G₀₁' G₁₀' G₂₂' G_tot' G_all
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have hc_p1_p : Nat.Coprime (p - 1) p := by
    have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp_pos
    rw [← hp1]
    exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (p - 1))
  have hc_01_10 : Nat.Coprime G₀₁ G₁₀ :=
    (hc_p1_p.symm.coprime_dvd_left (Nat.gcd_dvd_left p (q + 1))).coprime_dvd_right (Nat.gcd_dvd_left (p - 1) q)
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_diag.1.1.1
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  clear h_diag
  have hc_q_2q1 : Nat.Coprime q (2 * q + 1) := by
    rw [show 2 * q + 1 = 1 + 2 * q by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right q
  have hc_00_22 : Nat.Coprime G₀₀ G₂₂ :=
    (hc_q_2q1.coprime_dvd_left (Nat.gcd_dvd_right p q)).coprime_dvd_right (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1))
  have h_344 := three_layer_resonant_window_four_layer_global_tot_decomposition_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_344_01_10 := h_344.1.2
  clear h_344
  have h_345 := three_layer_complementary_global_cross_domain_decomposition_and_divisor_tot_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_345_01'_10' := h_345.1.2
  clear h_345
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_00_22' : Nat.Coprime G₀₀ G₂₂' := h_346.1.1.1.2.2
  have hc_01'_10' : Nat.Coprime G₀₁' G₁₀' := h_346.1.1.2.1
  clear h_346
  have h_349 := three_layer_seven_component_global_grid_and_cross_quartet_intersection_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_22_22' : Nat.Coprime G₂₂ G₂₂' := h_349.1.1.1.2.2.2.2
  clear h_349
  have h_352 := three_layer_seven_component_odd_global_ensemble_and_consecutive_triple_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_352_2 := h_352.1.2
  clear h_352
  have h_356 := three_layer_cross_domain_window_and_twentyone_factor_atomic_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_356_3_odd := h_356.2.2
  clear h_356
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
  -- 1. Unconditional shifted complementary sum conservation (b + 1 and d + 1)
  have h_shift_sum : ∀ x y M : ℕ, x + y = M →
      ((x + 1) + y = M + 1 ∧ x + (y + 1) = M + 1) ∧
      (Nat.gcd (x + 1) y = Nat.gcd (x + 1) (M + 1) ∧
       Nat.gcd (x + 1) y = Nat.gcd y (M + 1)) ∧
      (Nat.gcd x (y + 1) = Nat.gcd x (M + 1) ∧
       Nat.gcd x (y + 1) = Nat.gcd (y + 1) (M + 1)) ∧
      Nat.Coprime (Nat.gcd (x + 1) y) (Nat.gcd x (y + 1)) ∧
      Nat.gcd (x + 1) y * Nat.gcd x (y + 1) = Nat.gcd (y * (y + 1)) (M + 1) ∧
      Nat.gcd (x + 1) y * Nat.gcd x (y + 1) = Nat.gcd (x * (x + 1)) (M + 1) ∧
      Nat.gcd (x + 1) y * Nat.gcd x (y + 1) ∣ M + 1 := by
    intro x y M hxy
    have hs1 : (x + 1) + y = M + 1 := by
      calc (x + 1) + y = (x + y) + 1 := by ring
        _ = M + 1 := by rw [hxy]
    have hs2 : x + (y + 1) = M + 1 := by
      calc x + (y + 1) = (x + y) + 1 := by ring
        _ = M + 1 := by rw [hxy]
    have hg1_l : Nat.gcd (x + 1) y = Nat.gcd (x + 1) (M + 1) := by
      rw [← hs1, Nat.add_comm (x + 1) y, Nat.gcd_add_self_right]
    have hg1_r : Nat.gcd (x + 1) y = Nat.gcd y (M + 1) := by
      rw [← hs1, Nat.gcd_comm (x + 1) y, Nat.gcd_add_self_right]
    have hg2_l : Nat.gcd x (y + 1) = Nat.gcd x (M + 1) := by
      rw [← hs2, Nat.add_comm x (y + 1), Nat.gcd_add_self_right]
    have hg2_r : Nat.gcd x (y + 1) = Nat.gcd (y + 1) (M + 1) := by
      rw [← hs2, Nat.gcd_comm x (y + 1), Nat.gcd_add_self_right]
    have hcop_x : Nat.Coprime (x + 1) x := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)).symm
    have hcop_y : Nat.Coprime y (y + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right y)
    have hcop_g : Nat.Coprime (Nat.gcd (x + 1) y) (Nat.gcd x (y + 1)) :=
      (hcop_x.coprime_dvd_left (Nat.gcd_dvd_left (x + 1) y)).coprime_dvd_right (Nat.gcd_dvd_left x (y + 1))
    have hprod_y : Nat.gcd (x + 1) y * Nat.gcd x (y + 1) = Nat.gcd (y * (y + 1)) (M + 1) := by
      rw [hg1_r, hg2_r, ← h_gcd_mul_left y (y + 1) (M + 1) hcop_y]
    have hprod_x : Nat.gcd (x + 1) y * Nat.gcd x (y + 1) = Nat.gcd (x * (x + 1)) (M + 1) := by
      rw [hg1_l, hg2_l, Nat.mul_comm (Nat.gcd (x + 1) (M + 1)) (Nat.gcd x (M + 1)),
          ← h_gcd_mul_left x (x + 1) (M + 1) hcop_x.symm]
    have hdvd : Nat.gcd (x + 1) y * Nat.gcd x (y + 1) ∣ M + 1 := by
      rw [hprod_y]; exact Nat.gcd_dvd_right _ (M + 1)
    exact ⟨⟨hs1, hs2⟩, ⟨hg1_l, hg1_r⟩, ⟨hg2_l, hg2_r⟩, hcop_g, hprod_y, hprod_x, hdvd⟩
  have h_shift_b := h_shift_sum t_a tbar_a b h_ta_tbar
  have h_shift_d := h_shift_sum u_c r_c d ((Nat.add_comm u_c r_c).trans h_rc_uc)
  -- 2. Six-coprime anti-diagonal modulo-6 trivialization and pure shift projection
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
  have h_gcd_assoc_right : ∀ A B G : ℕ,
      Nat.gcd (Nat.gcd A G) (Nat.gcd B G) = Nat.gcd (Nat.gcd A B) G :=
    fun A B G => (h_gcd_3 A B G).symm
  have h_part2 : Nat.Coprime p 2 → Nat.Coprime q 2 → Nat.Coprime p 3 → Nat.Coprime q 3 →
      (Nat.gcd 6 G₀₀ = 1 ∧ Nat.gcd 6 G₀₁ = 1 ∧ Nat.gcd 6 G₀₁' = 1 ∧
       Nat.gcd 6 G₁₀ = 1 ∧ Nat.gcd 6 G₁₀' = 1) ∧
      ((Nat.gcd W_Ubar G₀₁ = Nat.gcd tbar_a G₀₁ ∧
        Nat.gcd W_Ubar G₁₀ = Nat.gcd tbar_a G₁₀ ∧
        Nat.gcd W_Ubar G₀₁' = Nat.gcd (tbar_a + 1) G₀₁' ∧
        Nat.gcd W_Ubar G₁₀' = Nat.gcd (tbar_a + 1) G₁₀') ∧
       (1 ≤ k_c →
        Nat.gcd W_Wbar G₀₁ = Nat.gcd r_c G₀₁ ∧
        Nat.gcd W_Wbar G₁₀ = Nat.gcd r_c G₁₀ ∧
        Nat.gcd W_Wbar G₀₁' = Nat.gcd (r_c + 1) G₀₁' ∧
        Nat.gcd W_Wbar G₁₀' = Nat.gcd (r_c + 1) G₁₀') ∧
       (1 ≤ u_c →
        Nat.gcd W_W G₀₁ = Nat.gcd (u_c + 1) G₀₁ ∧
        Nat.gcd W_W G₁₀ = Nat.gcd (u_c + 1) G₁₀ ∧
        Nat.gcd W_W G₀₁' = Nat.gcd u_c G₀₁' ∧
        Nat.gcd W_W G₁₀' = Nat.gcd u_c G₁₀') ∧
       (1 ≤ t_a →
        Nat.gcd W_U G₀₁ = Nat.gcd (t_a + 1) G₀₁ ∧
        Nat.gcd W_U G₁₀ = Nat.gcd (t_a + 1) G₁₀ ∧
        Nat.gcd W_U G₀₁' = Nat.gcd t_a G₀₁' ∧
        Nat.gcd W_U G₁₀' = Nat.gcd t_a G₁₀')) ∧
      ((1 ≤ t_a →
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
          Nat.gcd tbar_a (Nat.gcd (b + 1) G₀₁) *
          Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G₀₁') *
          Nat.gcd tbar_a (Nat.gcd (b + 1) G₁₀) *
          Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G₁₀')) ∧
       (1 ≤ k_c → 1 ≤ u_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
          Nat.gcd r_c (Nat.gcd (d + 1) G₀₁) *
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G₀₁') *
          Nat.gcd r_c (Nat.gcd (d + 1) G₁₀) *
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G₁₀'))) := by
    intro hp2 hq2 hp3 hq3
    have h6_eq : (6 : ℕ) = 2 * 3 := rfl
    have hcp6 : Nat.Coprime 6 p := by rw [h6_eq]; exact (hp2.mul_right hp3).symm
    have hcq6 : Nat.Coprime 6 q := by rw [h6_eq]; exact (hq2.mul_right hq3).symm
    have hg00 : Nat.gcd 6 G₀₀ = 1 := (hcp6.coprime_dvd_right (Nat.gcd_dvd_left p q)).gcd_eq_one
    have hg01 : Nat.gcd 6 G₀₁ = 1 := (hcp6.coprime_dvd_right (Nat.gcd_dvd_left p (q + 1))).gcd_eq_one
    have hg01' : Nat.gcd 6 G₀₁' = 1 := (hcp6.coprime_dvd_right (Nat.gcd_dvd_left p (q - 1))).gcd_eq_one
    have hg10 : Nat.gcd 6 G₁₀ = 1 := (hcq6.coprime_dvd_right (Nat.gcd_dvd_right (p - 1) q)).gcd_eq_one
    have hg10' : Nat.gcd 6 G₁₀' = 1 := (hcq6.coprime_dvd_right (Nat.gcd_dvd_right (p + 1) q)).gcd_eq_one
    have h_WUbar_01 : Nat.gcd W_Ubar G₀₁ = Nat.gcd tbar_a G₀₁ := by
      rw [h_344_01_10.2.1.1.2, hg01, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
    have h_WUbar_10 : Nat.gcd W_Ubar G₁₀ = Nat.gcd tbar_a G₁₀ := by
      rw [h_344_01_10.2.1.2.2, hg10, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
    have h_WUbar_01' : Nat.gcd W_Ubar G₀₁' = Nat.gcd (tbar_a + 1) G₀₁' := by
      rw [h_345_01'_10'.1.1.2, hg01', Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
    have h_WUbar_10' : Nat.gcd W_Ubar G₁₀' = Nat.gcd (tbar_a + 1) G₁₀' := by
      rw [h_345_01'_10'.1.2.2, hg10', Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
    have h_WWbar : 1 ≤ k_c →
        Nat.gcd W_Wbar G₀₁ = Nat.gcd r_c G₀₁ ∧
        Nat.gcd W_Wbar G₁₀ = Nat.gcd r_c G₁₀ ∧
        Nat.gcd W_Wbar G₀₁' = Nat.gcd (r_c + 1) G₀₁' ∧
        Nat.gcd W_Wbar G₁₀' = Nat.gcd (r_c + 1) G₁₀' := by
      intro hkc
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [(h_344_01_10.2.2.2 hkc).1.2, hg01, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
      · rw [(h_344_01_10.2.2.2 hkc).2.2, hg10, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
      · rw [(h_345_01'_10'.2.1 hkc).1.2, hg01', Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
      · rw [(h_345_01'_10'.2.1 hkc).2.2, hg10', Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
    have h_WW : 1 ≤ u_c →
        Nat.gcd W_W G₀₁ = Nat.gcd (u_c + 1) G₀₁ ∧
        Nat.gcd W_W G₁₀ = Nat.gcd (u_c + 1) G₁₀ ∧
        Nat.gcd W_W G₀₁' = Nat.gcd u_c G₀₁' ∧
        Nat.gcd W_W G₁₀' = Nat.gcd u_c G₁₀' := by
      intro hu
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h_344_01_10.2.2.1.1.2, hg01, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
      · rw [h_344_01_10.2.2.1.2.2, hg10, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
      · rw [(h_345_01'_10'.2.2.1 hu).1.2, hg01', Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
      · rw [(h_345_01'_10'.2.2.1 hu).2.2, hg10', Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
    have h_WU : 1 ≤ t_a →
        Nat.gcd W_U G₀₁ = Nat.gcd (t_a + 1) G₀₁ ∧
        Nat.gcd W_U G₁₀ = Nat.gcd (t_a + 1) G₁₀ ∧
        Nat.gcd W_U G₀₁' = Nat.gcd t_a G₀₁' ∧
        Nat.gcd W_U G₁₀' = Nat.gcd t_a G₁₀' := by
      intro hta
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h_344_01_10.1.1.2, hg01, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
      · rw [h_344_01_10.1.2.2, hg10, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
      · rw [(h_345_01'_10'.2.2.2 hta).1.2, hg01', Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
      · rw [(h_345_01'_10'.2.2.2 hta).2.2, hg10', Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
    -- Multiplicativity across G₀₁ * G₀₁' * G₁₀ * G₁₀' when p, q are odd
    have hc_cross : Nat.Coprime (G₀₁ * G₁₀) (G₀₁' * G₁₀') :=
      ((h_352_2 hp2 hq2).1.2.2.coprime_dvd_left ⟨G₂₂, rfl⟩).coprime_dvd_right ⟨G₂₂', rfl⟩
    have h_mul_anti : ∀ X : ℕ,
        Nat.gcd X (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
          Nat.gcd X G₀₁ * Nat.gcd X G₀₁' * Nat.gcd X G₁₀ * Nat.gcd X G₁₀' := by
      intro X
      have heq : G₀₁ * G₀₁' * G₁₀ * G₁₀' = (G₀₁ * G₁₀) * (G₀₁' * G₁₀') := by ring
      rw [heq, h_gcd_mul_right X (G₀₁ * G₁₀) (G₀₁' * G₁₀') hc_cross,
          h_gcd_mul_right X G₀₁ G₁₀ hc_01_10,
          h_gcd_mul_right X G₀₁' G₁₀' hc_01'_10']
      ring
    have h_gcd_shift_id : ∀ x y M G : ℕ, Nat.gcd x y = Nat.gcd y M →
        Nat.gcd (Nat.gcd x G) (Nat.gcd y G) = Nat.gcd y (Nat.gcd M G) := by
      intro x y M G hxy
      rw [h_gcd_assoc_right x y G, hxy, Nat.gcd_assoc]
    have h_joint_pr : 1 ≤ t_a →
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
          Nat.gcd tbar_a (Nat.gcd (b + 1) G₀₁) *
          Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G₀₁') *
          Nat.gcd tbar_a (Nat.gcd (b + 1) G₁₀) *
          Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G₁₀') := by
      intro hta
      have hU := h_WU hta
      rw [h_mul_anti (Nat.gcd W_U W_Ubar),
          h_gcd_3 W_U W_Ubar G₀₁, hU.1, h_WUbar_01,
          h_gcd_shift_id (t_a + 1) tbar_a (b + 1) G₀₁ h_shift_b.2.1.2,
          h_gcd_3 W_U W_Ubar G₀₁', hU.2.2.1, h_WUbar_01',
          h_gcd_shift_id t_a (tbar_a + 1) (b + 1) G₀₁' h_shift_b.2.2.1.2,
          h_gcd_3 W_U W_Ubar G₁₀, hU.2.1, h_WUbar_10,
          h_gcd_shift_id (t_a + 1) tbar_a (b + 1) G₁₀ h_shift_b.2.1.2,
          h_gcd_3 W_U W_Ubar G₁₀', hU.2.2.2, h_WUbar_10',
          h_gcd_shift_id t_a (tbar_a + 1) (b + 1) G₁₀' h_shift_b.2.2.1.2]
    have h_joint_fl : 1 ≤ k_c → 1 ≤ u_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
          Nat.gcd r_c (Nat.gcd (d + 1) G₀₁) *
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G₀₁') *
          Nat.gcd r_c (Nat.gcd (d + 1) G₁₀) *
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G₁₀') := by
      intro hkc hu
      have hW := h_WW hu
      have hWb := h_WWbar hkc
      rw [h_mul_anti (Nat.gcd W_W W_Wbar),
          h_gcd_3 W_W W_Wbar G₀₁, hW.1, hWb.1,
          h_gcd_shift_id (u_c + 1) r_c (d + 1) G₀₁ h_shift_d.2.1.2,
          h_gcd_3 W_W W_Wbar G₀₁', hW.2.2.1, hWb.2.2.1,
          h_gcd_shift_id u_c (r_c + 1) (d + 1) G₀₁' h_shift_d.2.2.1.2,
          h_gcd_3 W_W W_Wbar G₁₀, hW.2.1, hWb.2.1,
          h_gcd_shift_id (u_c + 1) r_c (d + 1) G₁₀ h_shift_d.2.1.2,
          h_gcd_3 W_W W_Wbar G₁₀', hW.2.2.2, hWb.2.2.2,
          h_gcd_shift_id u_c (r_c + 1) (d + 1) G₁₀' h_shift_d.2.2.1.2]
    exact ⟨⟨hg00, hg01, hg01', hg10, hg10'⟩,
           ⟨⟨h_WUbar_01, h_WUbar_10, h_WUbar_01', h_WUbar_10'⟩, h_WWbar, h_WW, h_WU⟩,
           ⟨h_joint_pr, h_joint_fl⟩⟩
  -- 3. Unconditional (G₀₀, G₂₂, G₂₂') multiplicativity and 6-coprime 5-factor window decomposition
  have h_mul_diag3 : ∀ X : ℕ,
      Nat.gcd X (G₀₀ * G₂₂ * G₂₂') = Nat.gcd X G₀₀ * Nat.gcd X G₂₂ * Nat.gcd X G₂₂' := by
    intro X
    have hc2 : Nat.Coprime (G₀₀ * G₂₂) G₂₂' := hc_00_22'.mul_left hc_22_22'
    rw [h_gcd_mul_right X (G₀₀ * G₂₂) G₂₂' hc2, h_gcd_mul_right X G₀₀ G₂₂ hc_00_22]
  have h_part3 : Nat.Coprime p 2 → Nat.Coprime q 2 → Nat.Coprime p 3 → Nat.Coprime q 3 →
      Nat.gcd W_Ubar G_all =
        Nat.gcd tbar_a G_tot * Nat.gcd (tbar_a + 1) G_tot' *
        Nat.gcd (2 * tbar_a + 1) (G₀₀ * G₂₂ * G₂₂') *
        Nat.gcd (2 * tbar_a - 1) G₂₂ * Nat.gcd (2 * tbar_a + 3) G₂₂' ∧
      (1 ≤ k_c →
       Nat.gcd W_Wbar G_all =
         Nat.gcd r_c G_tot * Nat.gcd (r_c + 1) G_tot' *
         Nat.gcd (2 * r_c + 1) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (2 * r_c - 1) G₂₂ * Nat.gcd (2 * r_c + 3) G₂₂') ∧
      (1 ≤ u_c →
       Nat.gcd W_W G_all =
         Nat.gcd (u_c + 1) G_tot * Nat.gcd u_c G_tot' *
         Nat.gcd (2 * u_c + 1) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (2 * u_c + 3) G₂₂ * Nat.gcd (2 * u_c - 1) G₂₂') ∧
      (1 ≤ t_a →
       Nat.gcd W_U G_all =
         Nat.gcd (t_a + 1) G_tot * Nat.gcd t_a G_tot' *
         Nat.gcd (2 * t_a + 1) (G₀₀ * G₂₂ * G₂₂') *
         Nat.gcd (2 * t_a + 3) G₂₂ * Nat.gcd (2 * t_a - 1) G₂₂') := by
    intro hp2 hq2 hp3 hq3
    have hg6 := (h_part2 hp2 hq2 hp3 hq3).1
    have h356 := h_356_3_odd hp2 hq2
    refine ⟨?_, fun hkc => ?_, fun hu => ?_, fun hta => ?_⟩
    · rw [h356.1, hg6.2.1, hg6.2.2.1, hg6.2.2.2.1, hg6.2.2.2.2,
          Nat.gcd_one_right, Nat.gcd_one_right, Nat.gcd_one_right, Nat.gcd_one_right,
          h_mul_diag3 (2 * tbar_a + 1)]
      dsimp only [q, q_a, t_a, tbar_a, k_c, p_c, u_c, r_c, G₀₀, G₀₁, G₁₀, G₂₂, G_tot, G₀₁', G₁₀', G₂₂', G_tot']
      ring
    · rw [h356.2.1 hkc, hg6.2.1, hg6.2.2.1, hg6.2.2.2.1, hg6.2.2.2.2,
          Nat.gcd_one_right, Nat.gcd_one_right, Nat.gcd_one_right, Nat.gcd_one_right,
          h_mul_diag3 (2 * r_c + 1)]
      dsimp only [q, q_a, t_a, tbar_a, k_c, p_c, u_c, r_c, G₀₀, G₀₁, G₁₀, G₂₂, G_tot, G₀₁', G₁₀', G₂₂', G_tot']
      ring
    · rw [h356.2.2.1 hu, hg6.2.1, hg6.2.2.1, hg6.2.2.2.1, hg6.2.2.2.2,
          Nat.gcd_one_right, Nat.gcd_one_right, Nat.gcd_one_right, Nat.gcd_one_right,
          h_mul_diag3 (2 * u_c + 1)]
      dsimp only [q, q_a, t_a, tbar_a, k_c, p_c, u_c, r_c, G₀₀, G₀₁, G₁₀, G₂₂, G_tot, G₀₁', G₁₀', G₂₂', G_tot']
      ring
    · rw [h356.2.2.2 hta, hg6.2.1, hg6.2.2.1, hg6.2.2.2.1, hg6.2.2.2.2,
          Nat.gcd_one_right, Nat.gcd_one_right, Nat.gcd_one_right, Nat.gcd_one_right,
          h_mul_diag3 (2 * t_a + 1)]
      dsimp only [q, q_a, t_a, tbar_a, k_c, p_c, u_c, r_c, G₀₀, G₀₁, G₁₀, G₂₂, G_tot, G₀₁', G₁₀', G₂₂', G_tot']
      ring
  exact ⟨⟨⟨h_shift_b, h_shift_d⟩, h_part2⟩, ⟨h_mul_diag3, h_part3⟩⟩

/-- **Three-Layer Unconditional Form II Divisor Factorization, Window Absorption, and
Shifted Doubled-Remainder Conservation Theorem (Theorem 358)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Unconditional Form II $n(2n - 1)(2n + 1)$ Multiplicativity, Remainder Reduction, and
   Diagonal-Doubled Ensemble Projection**:
   - $\forall X \in \mathbb{N}$,
     $\gcd(X, q(2q - 1)(2q + 1)) = \gcd(X, q) \cdot \gcd(X, 2q - 1) \cdot \gcd(X, 2q + 1)$ and
     $\gcd(X, p(2p - 1)(2p + 1)) = \gcd(X, p) \cdot \gcd(X, 2p - 1) \cdot \gcd(X, 2p + 1)$,
   - $G_{00} \cdot G_{22} \cdot G_{22}' \mid p(2p - 1)(2p + 1)$,
     $G_{00} \cdot G_{22} \cdot G_{22}' \mid q(2q - 1)(2q + 1)$,
     $\gcd(b, G_{00} G_{22} G_{22}') = \gcd(b, G_{00}) = \gcd(b, q)$, and
     $\gcd(d, G_{00} G_{22} G_{22}') = \gcd(d, G_{00}) = \gcd(p, d)$,
   - $\gcd(b, q(2q - 1)(2q + 1)) = \gcd(b, q) \cdot \gcd(b, 2q - 1) \cdot \gcd(b, 2q + 1)
     = \gcd(b, \bar{t}_a(2\bar{t}_a - 1)(2\bar{t}_a + 1))$
     (and $= \gcd(b, t_a(2t_a - 1)(2t_a + 1))$ under $1 \le t_a$),
   - $\gcd(p(2p - 1)(2p + 1), d) = \gcd(p, d) \cdot \gcd(2p - 1, d) \cdot \gcd(2p + 1, d)
     = \gcd(r_c(2r_c - 1)(2r_c + 1), d)$
     (and $= \gcd(u_c(2u_c - 1)(2u_c + 1), d)$ under $1 \le u_c$).
2. **Unconditional Single-Window and Joint-Window Form II Divisor Absorption**:
   - $\gcd(b, q(2q + 1)) = \gcd(b, q) \cdot \gcd(b, 2q + 1) \mid \gcd(W_U, b) \mid W_U$,
     $\gcd(b, q(2q - 1)) = \gcd(b, q) \cdot \gcd(b, 2q - 1) \mid \gcd(W_{\bar{U}}, b) \mid W_{\bar{U}}$,
     $\gcd(b, q) \cdot \gcd(b, q(2q - 1)(2q + 1)) \mid \gcd(W_U, b) \cdot \gcd(W_{\bar{U}}, b)$,
     $\gcd(b, q(2q - 1)(2q + 1)) \mid W_U \cdot W_{\bar{U}}$, and
     $\gcd(W_U \cdot W_{\bar{U}}, \gcd(b, q(2q - 1)(2q + 1))) = \gcd(b, q(2q - 1)(2q + 1))$,
   - $\gcd(p(2p - 1), d) = \gcd(p, d) \cdot \gcd(2p - 1, d) \mid \gcd(W_W, d) \mid W_W$,
     $\gcd(p(2p + 1), d) = \gcd(p, d) \cdot \gcd(2p + 1, d) \mid \gcd(W_{\bar{W}}, d) \mid W_{\bar{W}}$,
     $\gcd(p, d) \cdot \gcd(p(2p - 1)(2p + 1), d) \mid \gcd(W_W, d) \cdot \gcd(W_{\bar{W}}, d)$,
     $\gcd(p(2p - 1)(2p + 1), d) \mid W_W \cdot W_{\bar{W}}$, and
     $\gcd(W_W \cdot W_{\bar{W}}, \gcd(p(2p - 1)(2p + 1), d)) = \gcd(p(2p - 1)(2p + 1), d)$.
3. **Unconditional Shifted Doubled-Remainder Conservation ($(2t_a + 1) + (2\bar{t}_a + 1) = 2(b + 1)$
   and $(2u_c + 1) + (2r_c + 1) = 2(d + 1)$)**:
   - $(2t_a + 1) + (2\bar{t}_a + 1) = 2(b + 1)$ and $(2t_a + 3) + (2\bar{t}_a - 1) = 2(b + 1)$,
     $\gcd(2t_a + 1, 2\bar{t}_a + 1) = \gcd(2t_a + 1, b + 1) = \gcd(2\bar{t}_a + 1, b + 1)$,
     $\gcd(2t_a + 3, 2\bar{t}_a - 1) = \gcd(2t_a + 3, b + 1) = \gcd(2\bar{t}_a - 1, b + 1)$,
     $\operatorname{Coprime}(\gcd(2t_a + 1, 2\bar{t}_a + 1), \gcd(2t_a + 3, 2\bar{t}_a - 1))$, and
     $\gcd(2t_a + 1, 2\bar{t}_a + 1) \cdot \gcd(2t_a + 3, 2\bar{t}_a - 1)
     = \gcd((2\bar{t}_a - 1)(2\bar{t}_a + 1), b + 1) = \gcd((2t_a + 1)(2t_a + 3), b + 1) \mid b + 1$,
   - $(2u_c + 1) + (2r_c + 1) = 2(d + 1)$ and $(2u_c + 3) + (2r_c - 1) = 2(d + 1)$,
     $\gcd(2u_c + 1, 2r_c + 1) = \gcd(2u_c + 1, d + 1) = \gcd(2r_c + 1, d + 1)$,
     $\gcd(2u_c + 3, 2r_c - 1) = \gcd(2u_c + 3, d + 1) = \gcd(2r_c - 1, d + 1)$,
     $\operatorname{Coprime}(\gcd(2u_c + 1, 2r_c + 1), \gcd(2u_c + 3, 2r_c - 1))$, and
     $\gcd(2u_c + 1, 2r_c + 1) \cdot \gcd(2u_c + 3, 2r_c - 1)
     = \gcd((2r_c - 1)(2r_c + 1), d + 1) = \gcd((2u_c + 1)(2u_c + 3), d + 1) \mid d + 1$. -/
theorem three_layer_unconditional_form_two_divisor_factorization_and_shifted_doubled_conservation_of_lt_Q₃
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
    -- 1. Unconditional Form II multiplicativity, remainder reduction, and (G₀₀, G₂₂, G₂₂') projection
    ((((∀ X : ℕ,
          Nat.gcd X (q * (2 * q - 1) * (2 * q + 1)) =
            Nat.gcd X q * Nat.gcd X (2 * q - 1) * Nat.gcd X (2 * q + 1) ∧
          Nat.gcd X (p * (2 * p - 1) * (2 * p + 1)) =
            Nat.gcd X p * Nat.gcd X (2 * p - 1) * Nat.gcd X (2 * p + 1)) ∧
       (G₀₀ * G₂₂ * G₂₂' ∣ p * (2 * p - 1) * (2 * p + 1) ∧
        G₀₀ * G₂₂ * G₂₂' ∣ q * (2 * q - 1) * (2 * q + 1) ∧
        Nat.gcd b (G₀₀ * G₂₂ * G₂₂') = Nat.gcd b G₀₀ ∧
        Nat.gcd b (G₀₀ * G₂₂ * G₂₂') = Nat.gcd b q ∧
        Nat.gcd d (G₀₀ * G₂₂ * G₂₂') = Nat.gcd d G₀₀ ∧
        Nat.gcd d (G₀₀ * G₂₂ * G₂₂') = Nat.gcd p d)) ∧
      ((Nat.gcd b (q * (2 * q - 1) * (2 * q + 1)) =
          Nat.gcd b q * Nat.gcd b (2 * q - 1) * Nat.gcd b (2 * q + 1) ∧
        Nat.gcd b (q * (2 * q - 1) * (2 * q + 1)) =
          Nat.gcd b (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) ∧
        (1 ≤ t_a →
         Nat.gcd b (q * (2 * q - 1) * (2 * q + 1)) =
           Nat.gcd b (t_a * (2 * t_a - 1) * (2 * t_a + 1)))) ∧
       (Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d =
          Nat.gcd p d * Nat.gcd (2 * p - 1) d * Nat.gcd (2 * p + 1) d ∧
        Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d =
          Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) d ∧
        (1 ≤ u_c →
         Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d =
           Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) d)))) ∧
     -- 2. Unconditional single-window and joint-window Form II divisor absorption
     (((Nat.gcd b (q * (2 * q + 1)) = Nat.gcd b q * Nat.gcd b (2 * q + 1) ∧
        Nat.gcd b (q * (2 * q + 1)) ∣ Nat.gcd W_U b ∧
        Nat.gcd b (q * (2 * q + 1)) ∣ W_U) ∧
       (Nat.gcd b (q * (2 * q - 1)) = Nat.gcd b q * Nat.gcd b (2 * q - 1) ∧
        Nat.gcd b (q * (2 * q - 1)) ∣ Nat.gcd W_Ubar b ∧
        Nat.gcd b (q * (2 * q - 1)) ∣ W_Ubar) ∧
       Nat.gcd b q * Nat.gcd b (q * (2 * q - 1) * (2 * q + 1)) ∣ Nat.gcd W_U b * Nat.gcd W_Ubar b ∧
       Nat.gcd b (q * (2 * q - 1) * (2 * q + 1)) ∣ W_U * W_Ubar ∧
       Nat.gcd (W_U * W_Ubar) (Nat.gcd b (q * (2 * q - 1) * (2 * q + 1))) =
         Nat.gcd b (q * (2 * q - 1) * (2 * q + 1))) ∧
      ((Nat.gcd (p * (2 * p - 1)) d = Nat.gcd p d * Nat.gcd (2 * p - 1) d ∧
        Nat.gcd (p * (2 * p - 1)) d ∣ Nat.gcd W_W d ∧
        Nat.gcd (p * (2 * p - 1)) d ∣ W_W) ∧
       (Nat.gcd (p * (2 * p + 1)) d = Nat.gcd p d * Nat.gcd (2 * p + 1) d ∧
        Nat.gcd (p * (2 * p + 1)) d ∣ Nat.gcd W_Wbar d ∧
        Nat.gcd (p * (2 * p + 1)) d ∣ W_Wbar) ∧
       Nat.gcd p d * Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d ∣ Nat.gcd W_W d * Nat.gcd W_Wbar d ∧
       Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d ∣ W_W * W_Wbar ∧
       Nat.gcd (W_W * W_Wbar) (Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d) =
         Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d))) ∧
    -- 3. Unconditional shifted doubled-remainder conservation (b + 1 and d + 1)
    ((((2 * t_a + 1) + (2 * tbar_a + 1) = 2 * (b + 1) ∧
       (2 * t_a + 3) + (2 * tbar_a - 1) = 2 * (b + 1)) ∧
      (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1) = Nat.gcd (2 * t_a + 1) (b + 1) ∧
       Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1) = Nat.gcd (2 * tbar_a + 1) (b + 1)) ∧
      (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1) = Nat.gcd (2 * t_a + 3) (b + 1) ∧
       Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1) = Nat.gcd (2 * tbar_a - 1) (b + 1)) ∧
      Nat.Coprime (Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) (Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) ∧
      Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1) * Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1) =
        Nat.gcd ((2 * tbar_a - 1) * (2 * tbar_a + 1)) (b + 1) ∧
      Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1) * Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1) =
        Nat.gcd ((2 * t_a + 1) * (2 * t_a + 3)) (b + 1) ∧
      Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1) * Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1) ∣ b + 1) ∧
     (((2 * u_c + 1) + (2 * r_c + 1) = 2 * (d + 1) ∧
       (2 * u_c + 3) + (2 * r_c - 1) = 2 * (d + 1)) ∧
      (Nat.gcd (2 * u_c + 1) (2 * r_c + 1) = Nat.gcd (2 * u_c + 1) (d + 1) ∧
       Nat.gcd (2 * u_c + 1) (2 * r_c + 1) = Nat.gcd (2 * r_c + 1) (d + 1)) ∧
      (Nat.gcd (2 * u_c + 3) (2 * r_c - 1) = Nat.gcd (2 * u_c + 3) (d + 1) ∧
       Nat.gcd (2 * u_c + 3) (2 * r_c - 1) = Nat.gcd (2 * r_c - 1) (d + 1)) ∧
      Nat.Coprime (Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) (Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) ∧
      Nat.gcd (2 * u_c + 1) (2 * r_c + 1) * Nat.gcd (2 * u_c + 3) (2 * r_c - 1) =
        Nat.gcd ((2 * r_c - 1) * (2 * r_c + 1)) (d + 1) ∧
      Nat.gcd (2 * u_c + 1) (2 * r_c + 1) * Nat.gcd (2 * u_c + 3) (2 * r_c - 1) =
        Nat.gcd ((2 * u_c + 1) * (2 * u_c + 3)) (d + 1) ∧
      Nat.gcd (2 * u_c + 1) (2 * r_c + 1) * Nat.gcd (2 * u_c + 3) (2 * r_c - 1) ∣ d + 1)) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₂₂ G₂₂'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_diag.1.1.1
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  have hrc_pos : 1 ≤ r_c := h_diag.1.2.2.1
  have h_dkc_rc : d * k_c + r_c = p := h_diag.1.2.2.2.2
  clear h_diag
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_b_ta : Nat.gcd b q = Nat.gcd b t_a := by
    rw [← h_bqa_ta, mul_comm b q_a, Nat.add_comm (q_a * b) t_a,
        Nat.gcd_comm b _, Nat.gcd_add_mul_right_left, Nat.gcd_comm]
  have h_b_tbar : Nat.gcd b q = Nat.gcd b tbar_a := by
    rw [h_b_ta, ← h_ta_tbar, Nat.gcd_comm (t_a + tbar_a) t_a, Nat.add_comm t_a tbar_a,
        Nat.gcd_add_self_right, Nat.gcd_comm t_a tbar_a, ← Nat.gcd_add_self_right,
        Nat.add_comm tbar_a t_a, Nat.gcd_comm]
  have h_d_rc : Nat.gcd p d = Nat.gcd r_c d := by
    rw [← h_dkc_rc, mul_comm d k_c, Nat.add_comm (k_c * d) r_c, Nat.gcd_add_mul_right_left]
  have h_d_uc : Nat.gcd p d = Nat.gcd u_c d := by
    rw [h_d_rc, ← h_rc_uc, Nat.add_comm r_c u_c, Nat.gcd_add_self_right,
        Nat.gcd_comm r_c u_c, ← Nat.gcd_add_self_right, Nat.add_comm u_c r_c]
  have hq_pos : 1 ≤ q := by
    have hbqa : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
    omega
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formII := h_317.1.2.2
  clear h_317
  have h_331 := three_layer_divisor_global_remainder_absorption_and_triple_congruence_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_bq_G00 : Nat.gcd b q = Nat.gcd b G₀₀ := h_331.1.1.1.2
  have h_pd_G00 : Nat.gcd p d = Nat.gcd d G₀₀ := h_331.1.2.1.2
  have hc_b_G22 : Nat.Coprime b G₂₂ := h_331.1.1.2.2.2.1.2
  have hc_d_G22 : Nat.Coprime d G₂₂ := h_331.1.2.2.2.2.1.2
  clear h_331
  have h_334 := three_layer_resonant_window_divisor_reduction_and_cross_domain_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_WU_b : Nat.gcd b W_U = Nat.gcd b (q * (q + 1) * (2 * q + 1)) := by
    rw [Nat.gcd_comm b W_U]; exact h_334.1.2.1.1.2.2
  have h_WW_d : Nat.gcd W_W d = Nat.gcd (p * (p - 1) * (2 * p - 1)) d := h_334.1.2.2.1.2.2
  clear h_334
  have h_341 := three_layer_complementary_window_divisor_congruences_and_fourfold_cross_domain_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_WUbar_b : Nat.gcd W_Ubar b = Nat.gcd (q * (q - 1) * (2 * q - 1)) b := by
    rw [Nat.gcd_comm (q * (q - 1) * (2 * q - 1)) b]; exact h_341.1.1.2.1.2.2
  have h_WWbar_d : Nat.gcd W_Wbar d = Nat.gcd (p * (p + 1) * (2 * p + 1)) d := h_341.1.2.2.1.2.2
  clear h_341
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_00_22' : Nat.Coprime G₀₀ G₂₂' := h_346.1.1.1.2.2
  have hc_b_G22' : Nat.Coprime b G₂₂' := h_346.2.1.1.1.2.2.2
  have hc_d_G22' : Nat.Coprime d G₂₂' := h_346.2.1.2.1.1.2.2.2
  clear h_346
  have h_349 := three_layer_seven_component_global_grid_and_cross_quartet_intersection_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_22_22' : Nat.Coprime G₂₂ G₂₂' := h_349.1.1.1.2.2.2.2
  clear h_349
  have h_354 := three_layer_doubled_remainder_pair_and_joint_window_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_354_1 := h_354.1.1
  have h_354_2 := h_354.1.2
  clear h_354
  have h_357 := three_layer_six_coprime_anti_diagonal_collapse_and_five_factor_window_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul_diag3 := h_357.2.1
  clear h_357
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
  -- 1. Unconditional Form II multiplicativity, remainder reduction, and (G₀₀, G₂₂, G₂₂') projection
  have h_mul_formII_q : ∀ X : ℕ,
      Nat.gcd X (q * (2 * q - 1) * (2 * q + 1)) =
        Nat.gcd X q * Nat.gcd X (2 * q - 1) * Nat.gcd X (2 * q + 1) := by
    intro X
    rw [Nat.gcd_comm X _, (h_formII q X hq_pos).1,
        Nat.gcd_comm q X, Nat.gcd_comm (2 * q - 1) X, Nat.gcd_comm (2 * q + 1) X]
  have h_mul_formII_p : ∀ X : ℕ,
      Nat.gcd X (p * (2 * p - 1) * (2 * p + 1)) =
        Nat.gcd X p * Nat.gcd X (2 * p - 1) * Nat.gcd X (2 * p + 1) := by
    intro X
    rw [Nat.gcd_comm X _, (h_formII p X hp_pos).1,
        Nat.gcd_comm p X, Nat.gcd_comm (2 * p - 1) X, Nat.gcd_comm (2 * p + 1) X]
  have hc_q_2q1 : Nat.Coprime q (2 * q + 1) := by
    rw [show 2 * q + 1 = 1 + 2 * q by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right q
  have hc_00_22 : Nat.Coprime G₀₀ G₂₂ :=
    (hc_q_2q1.coprime_dvd_left (Nat.gcd_dvd_right p q)).coprime_dvd_right (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1))
  have hc_0022_22' : Nat.Coprime (G₀₀ * G₂₂) G₂₂' := hc_00_22'.mul_left hc_22_22'
  have hd_diag3_p : G₀₀ * G₂₂ * G₂₂' ∣ p * (2 * p - 1) * (2 * p + 1) := by
    have hd00 : G₀₀ ∣ p * (2 * p - 1) * (2 * p + 1) :=
      dvd_trans (Nat.gcd_dvd_left p q) ⟨(2 * p - 1) * (2 * p + 1), by ring⟩
    have hd22 : G₂₂ ∣ p * (2 * p - 1) * (2 * p + 1) :=
      dvd_trans (Nat.gcd_dvd_left (2 * p - 1) (2 * q + 1)) ⟨p * (2 * p + 1), by ring⟩
    have hd22' : G₂₂' ∣ p * (2 * p - 1) * (2 * p + 1) :=
      dvd_trans (Nat.gcd_dvd_left (2 * p + 1) (2 * q - 1)) ⟨p * (2 * p - 1), by ring⟩
    exact hc_0022_22'.mul_dvd_of_dvd_of_dvd (hc_00_22.mul_dvd_of_dvd_of_dvd hd00 hd22) hd22'
  have hd_diag3_q : G₀₀ * G₂₂ * G₂₂' ∣ q * (2 * q - 1) * (2 * q + 1) := by
    have hd00 : G₀₀ ∣ q * (2 * q - 1) * (2 * q + 1) :=
      dvd_trans (Nat.gcd_dvd_right p q) ⟨(2 * q - 1) * (2 * q + 1), by ring⟩
    have hd22 : G₂₂ ∣ q * (2 * q - 1) * (2 * q + 1) :=
      dvd_trans (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1)) ⟨q * (2 * q - 1), by ring⟩
    have hd22' : G₂₂' ∣ q * (2 * q - 1) * (2 * q + 1) :=
      dvd_trans (Nat.gcd_dvd_right (2 * p + 1) (2 * q - 1)) ⟨q * (2 * q + 1), by ring⟩
    exact hc_0022_22'.mul_dvd_of_dvd_of_dvd (hc_00_22.mul_dvd_of_dvd_of_dvd hd00 hd22) hd22'
  have h_b_diag3_1 : Nat.gcd b (G₀₀ * G₂₂ * G₂₂') = Nat.gcd b G₀₀ := by
    rw [h_mul_diag3 b, hc_b_G22.gcd_eq_one, hc_b_G22'.gcd_eq_one, mul_one, mul_one]
  have h_b_diag3_2 : Nat.gcd b (G₀₀ * G₂₂ * G₂₂') = Nat.gcd b q :=
    h_b_diag3_1.trans h_bq_G00.symm
  have h_d_diag3_1 : Nat.gcd d (G₀₀ * G₂₂ * G₂₂') = Nat.gcd d G₀₀ := by
    rw [h_mul_diag3 d, hc_d_G22.gcd_eq_one, hc_d_G22'.gcd_eq_one, mul_one, mul_one]
  have h_d_diag3_2 : Nat.gcd d (G₀₀ * G₂₂ * G₂₂') = Nat.gcd p d :=
    h_d_diag3_1.trans h_pd_G00.symm
  have h_b_formII_1 :
      Nat.gcd b (q * (2 * q - 1) * (2 * q + 1)) =
        Nat.gcd b q * Nat.gcd b (2 * q - 1) * Nat.gcd b (2 * q + 1) :=
    h_mul_formII_q b
  have h_b_formII_tbar :
      Nat.gcd b (q * (2 * q - 1) * (2 * q + 1)) =
        Nat.gcd b (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) := by
    have hc_2tbar : Nat.Coprime (2 * tbar_a - 1) (2 * tbar_a + 1) := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have h1 : Nat.gcd (2 * tbar_a - 1) (2 * tbar_a + 1) ∣ 2 * tbar_a - 1 := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (2 * tbar_a - 1) (2 * tbar_a + 1) ∣ (2 * tbar_a - 1) + 2 := by
        rw [show (2 * tbar_a - 1) + 2 = 2 * tbar_a + 1 by omega]; exact Nat.gcd_dvd_right _ _
      have hd2 : Nat.gcd (2 * tbar_a - 1) (2 * tbar_a + 1) ∣ 2 := (Nat.dvd_add_right h1).mp h2
      have h2t : Nat.gcd (2 * tbar_a - 1) (2 * tbar_a + 1) ∣ 2 * tbar_a := dvd_mul_of_dvd_left hd2 tbar_a
      exact (Nat.dvd_add_right h2t).mp (Nat.gcd_dvd_right _ _)
    have h_2q_tbar : Nat.gcd b ((2 * q - 1) * (2 * q + 1)) =
        Nat.gcd b (2 * tbar_a - 1) * Nat.gcd b (2 * tbar_a + 1) := by
      exact h_354_1.2.1.2.2.1.trans (h_gcd_mul_right b (2 * tbar_a - 1) (2 * tbar_a + 1) hc_2tbar)
    have h_rhs : Nat.gcd b (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) =
        Nat.gcd b tbar_a * (Nat.gcd b (2 * tbar_a - 1) * Nat.gcd b (2 * tbar_a + 1)) := by
      rw [Nat.gcd_comm b _, (h_formII tbar_a b htbar_pos).1,
          Nat.gcd_comm tbar_a b, Nat.gcd_comm (2 * tbar_a - 1) b, Nat.gcd_comm (2 * tbar_a + 1) b,
          mul_assoc]
    rw [h_b_formII_1, mul_assoc, ← h_354_1.2.1.1, h_2q_tbar, h_b_tbar, h_rhs]
  have h_b_formII_ta : 1 ≤ t_a →
      Nat.gcd b (q * (2 * q - 1) * (2 * q + 1)) =
        Nat.gcd b (t_a * (2 * t_a - 1) * (2 * t_a + 1)) := by
    intro hta
    have hc_2ta : Nat.Coprime (2 * t_a - 1) (2 * t_a + 1) := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have h1 : Nat.gcd (2 * t_a - 1) (2 * t_a + 1) ∣ 2 * t_a - 1 := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (2 * t_a - 1) (2 * t_a + 1) ∣ (2 * t_a - 1) + 2 := by
        rw [show (2 * t_a - 1) + 2 = 2 * t_a + 1 by omega]; exact Nat.gcd_dvd_right _ _
      have hd2 : Nat.gcd (2 * t_a - 1) (2 * t_a + 1) ∣ 2 := (Nat.dvd_add_right h1).mp h2
      have h2t : Nat.gcd (2 * t_a - 1) (2 * t_a + 1) ∣ 2 * t_a := dvd_mul_of_dvd_left hd2 t_a
      exact (Nat.dvd_add_right h2t).mp (Nat.gcd_dvd_right _ _)
    have h_2q_ta : Nat.gcd b ((2 * q - 1) * (2 * q + 1)) =
        Nat.gcd b (2 * t_a - 1) * Nat.gcd b (2 * t_a + 1) :=
      (h_354_1.2.1.2.2.2 hta).2.trans (h_gcd_mul_right b (2 * t_a - 1) (2 * t_a + 1) hc_2ta)
    have h_rhs : Nat.gcd b (t_a * (2 * t_a - 1) * (2 * t_a + 1)) =
        Nat.gcd b t_a * (Nat.gcd b (2 * t_a - 1) * Nat.gcd b (2 * t_a + 1)) := by
      rw [Nat.gcd_comm b _, (h_formII t_a b hta).1,
          Nat.gcd_comm t_a b, Nat.gcd_comm (2 * t_a - 1) b, Nat.gcd_comm (2 * t_a + 1) b,
          mul_assoc]
    rw [h_b_formII_1, mul_assoc, ← h_354_1.2.1.1, h_2q_ta, h_b_ta, h_rhs]
  have h_d_formII_1 :
      Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d =
        Nat.gcd p d * Nat.gcd (2 * p - 1) d * Nat.gcd (2 * p + 1) d :=
    (h_formII p d hp_pos).1
  have h_d_formII_rc :
      Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d =
        Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) d := by
    have hc_2rc : Nat.Coprime (2 * r_c - 1) (2 * r_c + 1) := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have h1 : Nat.gcd (2 * r_c - 1) (2 * r_c + 1) ∣ 2 * r_c - 1 := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (2 * r_c - 1) (2 * r_c + 1) ∣ (2 * r_c - 1) + 2 := by
        rw [show (2 * r_c - 1) + 2 = 2 * r_c + 1 by omega]; exact Nat.gcd_dvd_right _ _
      have hd2 : Nat.gcd (2 * r_c - 1) (2 * r_c + 1) ∣ 2 := (Nat.dvd_add_right h1).mp h2
      have h2r : Nat.gcd (2 * r_c - 1) (2 * r_c + 1) ∣ 2 * r_c := dvd_mul_of_dvd_left hd2 r_c
      exact (Nat.dvd_add_right h2r).mp (Nat.gcd_dvd_right _ _)
    have h_2p_rc : Nat.gcd ((2 * p - 1) * (2 * p + 1)) d =
        Nat.gcd (2 * r_c - 1) d * Nat.gcd (2 * r_c + 1) d :=
      h_354_1.2.2.2.2.1.trans (h_gcd_mul_left (2 * r_c - 1) (2 * r_c + 1) d hc_2rc)
    have h_rhs : Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) d =
        Nat.gcd r_c d * (Nat.gcd (2 * r_c - 1) d * Nat.gcd (2 * r_c + 1) d) := by
      rw [(h_formII r_c d hrc_pos).1, mul_assoc]
    rw [h_d_formII_1, mul_assoc, ← h_354_1.2.2.1, h_2p_rc, h_d_rc, h_rhs]
  have h_d_formII_uc : 1 ≤ u_c →
      Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d =
        Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) d := by
    intro hu
    have hc_2uc : Nat.Coprime (2 * u_c - 1) (2 * u_c + 1) := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have h1 : Nat.gcd (2 * u_c - 1) (2 * u_c + 1) ∣ 2 * u_c - 1 := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (2 * u_c - 1) (2 * u_c + 1) ∣ (2 * u_c - 1) + 2 := by
        rw [show (2 * u_c - 1) + 2 = 2 * u_c + 1 by omega]; exact Nat.gcd_dvd_right _ _
      have hd2 : Nat.gcd (2 * u_c - 1) (2 * u_c + 1) ∣ 2 := (Nat.dvd_add_right h1).mp h2
      have h2u : Nat.gcd (2 * u_c - 1) (2 * u_c + 1) ∣ 2 * u_c := dvd_mul_of_dvd_left hd2 u_c
      exact (Nat.dvd_add_right h2u).mp (Nat.gcd_dvd_right _ _)
    have h_2p_uc : Nat.gcd ((2 * p - 1) * (2 * p + 1)) d =
        Nat.gcd (2 * u_c - 1) d * Nat.gcd (2 * u_c + 1) d :=
      (h_354_1.2.2.2.2.2 hu).2.trans (h_gcd_mul_left (2 * u_c - 1) (2 * u_c + 1) d hc_2uc)
    have h_rhs : Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) d =
        Nat.gcd u_c d * (Nat.gcd (2 * u_c - 1) d * Nat.gcd (2 * u_c + 1) d) := by
      rw [(h_formII u_c d hu).1, mul_assoc]
    rw [h_d_formII_1, mul_assoc, ← h_354_1.2.2.1, h_2p_uc, h_d_uc, h_rhs]
  -- 2. Unconditional single-window and joint-window Form II divisor absorption
  have hc_q_2q_sub1 : Nat.Coprime q (2 * q - 1) := by
    have hq_eq : 2 * q = (2 * q - 1) + 1 := by omega
    have hc2q : Nat.Coprime (2 * q - 1) (2 * q) := by
      rw [hq_eq]
      exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (2 * q - 1))
    exact (hc2q.coprime_dvd_right ⟨2, by ring⟩).symm
  have hc_p_2p_sub1 : Nat.Coprime p (2 * p - 1) := by
    have hp_eq : 2 * p = (2 * p - 1) + 1 := by omega
    have hc2p : Nat.Coprime (2 * p - 1) (2 * p) := by
      rw [hp_eq]
      exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (2 * p - 1))
    exact (hc2p.coprime_dvd_right ⟨2, by ring⟩).symm
  have hc_p_2p1 : Nat.Coprime p (2 * p + 1) := by
    rw [show 2 * p + 1 = 1 + 2 * p by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right p
  have h_b_q_2q1_eq : Nat.gcd b (q * (2 * q + 1)) = Nat.gcd b q * Nat.gcd b (2 * q + 1) :=
    h_gcd_mul_right b q (2 * q + 1) hc_q_2q1
  have hd_b_q2q1_WU_b : Nat.gcd b (q * (2 * q + 1)) ∣ Nat.gcd W_U b := by
    rw [Nat.gcd_comm W_U b, h_WU_b]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left b _)
      (dvd_trans (Nat.gcd_dvd_right b _) ⟨q + 1, by ring⟩)
  have hd_b_q2q1_WU : Nat.gcd b (q * (2 * q + 1)) ∣ W_U :=
    dvd_trans hd_b_q2q1_WU_b (Nat.gcd_dvd_left W_U b)
  have h_b_q_2q_sub1_eq : Nat.gcd b (q * (2 * q - 1)) = Nat.gcd b q * Nat.gcd b (2 * q - 1) :=
    h_gcd_mul_right b q (2 * q - 1) hc_q_2q_sub1
  have hd_b_q2q_sub1_WUbar_b : Nat.gcd b (q * (2 * q - 1)) ∣ Nat.gcd W_Ubar b := by
    rw [h_WUbar_b, Nat.gcd_comm _ b]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left b _)
      (dvd_trans (Nat.gcd_dvd_right b _) ⟨q - 1, by ring⟩)
  have hd_b_q2q_sub1_WUbar : Nat.gcd b (q * (2 * q - 1)) ∣ W_Ubar :=
    dvd_trans hd_b_q2q_sub1_WUbar_b (Nat.gcd_dvd_left W_Ubar b)
  have hd_b_formII_prod :
      Nat.gcd b q * Nat.gcd b (q * (2 * q - 1) * (2 * q + 1)) ∣ Nat.gcd W_U b * Nat.gcd W_Ubar b := by
    have heq : Nat.gcd b q * Nat.gcd b (q * (2 * q - 1) * (2 * q + 1)) =
        Nat.gcd b (q * (2 * q + 1)) * Nat.gcd b (q * (2 * q - 1)) := by
      rw [h_b_formII_1, h_b_q_2q1_eq, h_b_q_2q_sub1_eq]; ring
    rw [heq]
    exact Nat.mul_dvd_mul hd_b_q2q1_WU_b hd_b_q2q_sub1_WUbar_b
  have hd_b_formII_W : Nat.gcd b (q * (2 * q - 1) * (2 * q + 1)) ∣ W_U * W_Ubar :=
    dvd_trans (dvd_mul_left _ (Nat.gcd b q))
      (dvd_trans hd_b_formII_prod (Nat.mul_dvd_mul (Nat.gcd_dvd_left W_U b) (Nat.gcd_dvd_left W_Ubar b)))
  have h_abs_b_formII :
      Nat.gcd (W_U * W_Ubar) (Nat.gcd b (q * (2 * q - 1) * (2 * q + 1))) =
        Nat.gcd b (q * (2 * q - 1) * (2 * q + 1)) :=
    Nat.gcd_eq_right hd_b_formII_W
  have h_d_p_2p_sub1_eq : Nat.gcd (p * (2 * p - 1)) d = Nat.gcd p d * Nat.gcd (2 * p - 1) d :=
    h_gcd_mul_left p (2 * p - 1) d hc_p_2p_sub1
  have hd_d_p2p_sub1_WW_d : Nat.gcd (p * (2 * p - 1)) d ∣ Nat.gcd W_W d := by
    rw [h_WW_d]
    exact Nat.dvd_gcd
      (dvd_trans (Nat.gcd_dvd_left _ d) ⟨p - 1, by ring⟩)
      (Nat.gcd_dvd_right _ d)
  have hd_d_p2p_sub1_WW : Nat.gcd (p * (2 * p - 1)) d ∣ W_W :=
    dvd_trans hd_d_p2p_sub1_WW_d (Nat.gcd_dvd_left W_W d)
  have h_d_p_2p1_eq : Nat.gcd (p * (2 * p + 1)) d = Nat.gcd p d * Nat.gcd (2 * p + 1) d :=
    h_gcd_mul_left p (2 * p + 1) d hc_p_2p1
  have hd_d_p2p1_WWbar_d : Nat.gcd (p * (2 * p + 1)) d ∣ Nat.gcd W_Wbar d := by
    rw [h_WWbar_d]
    exact Nat.dvd_gcd
      (dvd_trans (Nat.gcd_dvd_left _ d) ⟨p + 1, by ring⟩)
      (Nat.gcd_dvd_right _ d)
  have hd_d_p2p1_WWbar : Nat.gcd (p * (2 * p + 1)) d ∣ W_Wbar :=
    dvd_trans hd_d_p2p1_WWbar_d (Nat.gcd_dvd_left W_Wbar d)
  have hd_d_formII_prod :
      Nat.gcd p d * Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d ∣ Nat.gcd W_W d * Nat.gcd W_Wbar d := by
    have heq : Nat.gcd p d * Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d =
        Nat.gcd (p * (2 * p - 1)) d * Nat.gcd (p * (2 * p + 1)) d := by
      rw [h_d_formII_1, h_d_p_2p_sub1_eq, h_d_p_2p1_eq]; ring
    rw [heq]
    exact Nat.mul_dvd_mul hd_d_p2p_sub1_WW_d hd_d_p2p1_WWbar_d
  have hd_d_formII_W : Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d ∣ W_W * W_Wbar :=
    dvd_trans (dvd_mul_left _ (Nat.gcd p d))
      (dvd_trans hd_d_formII_prod (Nat.mul_dvd_mul (Nat.gcd_dvd_left W_W d) (Nat.gcd_dvd_left W_Wbar d)))
  have h_abs_d_formII :
      Nat.gcd (W_W * W_Wbar) (Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d) =
        Nat.gcd (p * (2 * p - 1) * (2 * p + 1)) d :=
    Nat.gcd_eq_right hd_d_formII_W
  -- 3. Unconditional shifted doubled-remainder conservation (b + 1 and d + 1)
  have h_odd_2k1 : ∀ k : ℕ, Nat.Coprime (2 * k + 1) 2 := by
    intro k
    rw [show 2 * k + 1 = 1 + k * 2 by ring, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left 2
  have h_odd_2k3 : ∀ k : ℕ, Nat.Coprime (2 * k + 3) 2 := by
    intro k
    have h := h_odd_2k1 (k + 1)
    rwa [show 2 * (k + 1) + 1 = 2 * k + 3 by ring] at h
  have h_odd_2k_sub1 : ∀ k : ℕ, 1 ≤ k → Nat.Coprime (2 * k - 1) 2 := by
    intro k hk
    have h := h_odd_2k1 (k - 1)
    rwa [show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at h
  have h_cop_2k1_2k3 : ∀ k : ℕ, Nat.Coprime (2 * k + 1) (2 * k + 3) := by
    intro k
    rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd (2 * k + 1) (2 * k + 3) ∣ 2 * k + 1 := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (2 * k + 1) (2 * k + 3) ∣ (2 * k + 1) + 2 := by
      rw [show (2 * k + 1) + 2 = 2 * k + 3 by ring]; exact Nat.gcd_dvd_right _ _
    have hd2 : Nat.gcd (2 * k + 1) (2 * k + 3) ∣ 2 := (Nat.dvd_add_right h1).mp h2
    have hcop2 := (h_odd_2k1 k).coprime_dvd_left (Nat.gcd_dvd_left (2 * k + 1) (2 * k + 3))
    exact (Nat.dvd_gcd (dvd_refl _) hd2).trans (by rw [hcop2.gcd_eq_one])
  have h_cop_2k_sub1_2k1 : ∀ k : ℕ, 1 ≤ k → Nat.Coprime (2 * k - 1) (2 * k + 1) := by
    intro k hk
    have h := h_cop_2k1_2k3 (k - 1)
    rwa [show 2 * (k - 1) + 1 = 2 * k - 1 by omega,
         show 2 * (k - 1) + 3 = 2 * k + 1 by omega] at h
  have h_gcd_drop_two : ∀ A B : ℕ, Nat.Coprime A 2 → Nat.gcd A (2 * B) = Nat.gcd A B := by
    intro A B hc
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      have hc1 : Nat.Coprime (Nat.gcd A (2 * B)) 2 :=
        hc.coprime_dvd_left (Nat.gcd_dvd_left A (2 * B))
      exact hc1.dvd_of_dvd_mul_left (Nat.gcd_dvd_right A (2 * B))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left A B) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right A B) 2)
  have h_doubled_shift_sum : ∀ x y M : ℕ, 1 ≤ y → x + y = M →
      ((2 * x + 1) + (2 * y + 1) = 2 * (M + 1) ∧
       (2 * x + 3) + (2 * y - 1) = 2 * (M + 1)) ∧
      (Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (M + 1) ∧
       Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (M + 1)) ∧
      (Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * x + 3) (M + 1) ∧
       Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * y - 1) (M + 1)) ∧
      Nat.Coprime (Nat.gcd (2 * x + 1) (2 * y + 1)) (Nat.gcd (2 * x + 3) (2 * y - 1)) ∧
      Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) =
        Nat.gcd ((2 * y - 1) * (2 * y + 1)) (M + 1) ∧
      Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) =
        Nat.gcd ((2 * x + 1) * (2 * x + 3)) (M + 1) ∧
      Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) ∣ M + 1 := by
    intro x y M hy hxy
    have hy1 : (y - 1) + 1 = y := Nat.sub_add_cancel hy
    have h2y1 : 2 * y - 1 = 2 * (y - 1) + 1 := by omega
    have hs1 : (2 * x + 1) + (2 * y + 1) = 2 * (M + 1) := by
      calc (2 * x + 1) + (2 * y + 1) = 2 * (x + y) + 2 := by ring
        _ = 2 * M + 2 := by rw [hxy]
        _ = 2 * (M + 1) := by ring
    have hs2 : (2 * x + 3) + (2 * y - 1) = 2 * (M + 1) := by
      rw [h2y1]
      calc (2 * x + 3) + (2 * (y - 1) + 1) = 2 * (x + ((y - 1) + 1)) + 2 := by ring
        _ = 2 * (x + y) + 2 := by rw [hy1]
        _ = 2 * M + 2 := by rw [hxy]
        _ = 2 * (M + 1) := by ring
    have hg1_l : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (M + 1) := by
      have h : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (2 * (M + 1)) := by
        rw [← hs1, Nat.add_comm (2 * x + 1) (2 * y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * x + 1) (M + 1) (h_odd_2k1 x))
    have hg1_r : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (M + 1) := by
      have h : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (2 * (M + 1)) := by
        rw [← hs1, Nat.gcd_comm (2 * x + 1) (2 * y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * y + 1) (M + 1) (h_odd_2k1 y))
    have hg2_l : Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * x + 3) (M + 1) := by
      have h : Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * x + 3) (2 * (M + 1)) := by
        rw [← hs2, Nat.add_comm (2 * x + 3) (2 * y - 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * x + 3) (M + 1) (h_odd_2k3 x))
    have hg2_r : Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * y - 1) (M + 1) := by
      have h : Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * y - 1) (2 * (M + 1)) := by
        rw [← hs2, Nat.gcd_comm (2 * x + 3) (2 * y - 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * y - 1) (M + 1) (h_odd_2k_sub1 y hy))
    have hcop_x := h_cop_2k1_2k3 x
    have hcop_y := h_cop_2k_sub1_2k1 y hy
    have hcop_g : Nat.Coprime (Nat.gcd (2 * x + 1) (2 * y + 1)) (Nat.gcd (2 * x + 3) (2 * y - 1)) :=
      (hcop_x.coprime_dvd_left (Nat.gcd_dvd_left (2 * x + 1) _)).coprime_dvd_right
        (Nat.gcd_dvd_left (2 * x + 3) _)
    have hprod_y :
        Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) =
          Nat.gcd ((2 * y - 1) * (2 * y + 1)) (M + 1) := by
      rw [hg1_r, hg2_r, Nat.mul_comm (Nat.gcd (2 * y + 1) (M + 1)) (Nat.gcd (2 * y - 1) (M + 1)),
          ← h_gcd_mul_left (2 * y - 1) (2 * y + 1) (M + 1) hcop_y]
    have hprod_x :
        Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) =
          Nat.gcd ((2 * x + 1) * (2 * x + 3)) (M + 1) := by
      rw [hg1_l, hg2_l, ← h_gcd_mul_left (2 * x + 1) (2 * x + 3) (M + 1) hcop_x]
    have hdvd : Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) ∣ M + 1 := by
      rw [hprod_x]; exact Nat.gcd_dvd_right _ (M + 1)
    exact ⟨⟨hs1, hs2⟩, ⟨hg1_l, hg1_r⟩, ⟨hg2_l, hg2_r⟩, hcop_g, hprod_y, hprod_x, hdvd⟩
  have h_dshift_b := h_doubled_shift_sum t_a tbar_a b htbar_pos h_ta_tbar
  have h_dshift_d := h_doubled_shift_sum u_c r_c d hrc_pos ((Nat.add_comm u_c r_c).trans h_rc_uc)
  exact ⟨⟨⟨⟨fun X => ⟨h_mul_formII_q X, h_mul_formII_p X⟩,
            ⟨hd_diag3_p, hd_diag3_q, h_b_diag3_1, h_b_diag3_2, h_d_diag3_1, h_d_diag3_2⟩⟩,
           ⟨⟨h_b_formII_1, h_b_formII_tbar, h_b_formII_ta⟩,
            ⟨h_d_formII_1, h_d_formII_rc, h_d_formII_uc⟩⟩⟩,
          ⟨⟨⟨h_b_q_2q1_eq, hd_b_q2q1_WU_b, hd_b_q2q1_WU⟩,
            ⟨h_b_q_2q_sub1_eq, hd_b_q2q_sub1_WUbar_b, hd_b_q2q_sub1_WUbar⟩,
            hd_b_formII_prod, hd_b_formII_W, h_abs_b_formII⟩,
           ⟨⟨h_d_p_2p_sub1_eq, hd_d_p2p_sub1_WW_d, hd_d_p2p_sub1_WW⟩,
            ⟨h_d_p_2p1_eq, hd_d_p2p1_WWbar_d, hd_d_p2p1_WWbar⟩,
            hd_d_formII_prod, hd_d_formII_W, h_abs_d_formII⟩⟩⟩,
         ⟨h_dshift_b, h_dshift_d⟩⟩

/-- **Three-Layer Three-Shift ($M, M + 1, M + 2$) Cross-Complement Factorization and
Joint Resonant-Window Collapse Theorem (Theorem 359)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Three-Shift ($M, M + 1, M + 2$) Consecutive-Product Cross-Complement Laws**:
   For any $x, y, M \in \mathbb{N}$ with $x + y = M$:
   - Consecutive product $x(x + 1)$ vs. $y(y + 1)$:
     $$\gcd(x(x + 1), y(y + 1)) = \gcd(x, y) \cdot \gcd(x, y + 1) \cdot \gcd(x + 1, y) \cdot \gcd(x + 1, y + 1)$$
     $$= \gcd(y, M) \cdot \gcd(y(y + 1), M + 1) \cdot \gcd(y + 1, M + 2)
       = \gcd(x, M) \cdot \gcd(x(x + 1), M + 1) \cdot \gcd(x + 1, M + 2).$$
   - Doubled consecutive product $(2x + 1)(2x + 3)$ vs. $(2y - 1)(2y + 1)$ (for $1 \le y$):
     $$\gcd((2x + 1)(2x + 3), (2y - 1)(2y + 1))
       = \gcd(2x + 1, 2y - 1) \cdot \gcd(2x + 1, 2y + 1) \cdot \gcd(2x + 3, 2y - 1) \cdot \gcd(2x + 3, 2y + 1)$$
     $$= \gcd(2y - 1, M) \cdot \gcd((2y - 1)(2y + 1), M + 1) \cdot \gcd(2y + 1, M + 2)$$
     $$= \gcd(2x + 1, M) \cdot \gcd((2x + 1)(2x + 3), M + 1) \cdot \gcd(2x + 3, M + 2),$$
     and the three factors $\gcd(2y - 1, M)$, $\gcd((2y - 1)(2y + 1), M + 1)$, $\gcd(2y + 1, M + 2)$
     are pairwise coprime and divide $M$, $M + 1$, $M + 2$, so their product divides $M(M + 1)(M + 2)$.
2. **Primal ($b, b + 1, b + 2$) and Floor ($d, d + 1, d + 2$) Cross-Complement Factorizations and
   $G_{22}, G_{22}'$ Divisor Vanishing**:
   - Unconditionally,
     $$\gcd(t_a(t_a + 1), \bar{t}_a(\bar{t}_a + 1)) = \gcd(b, q) \cdot \gcd(\bar{t}_a(\bar{t}_a + 1), b + 1) \cdot \gcd(\bar{t}_a + 1, b + 2),$$
     $$\gcd((2t_a + 1)(2t_a + 3), (2\bar{t}_a - 1)(2\bar{t}_a + 1))
       = \gcd(b, 2q + 1) \cdot \gcd((2\bar{t}_a - 1)(2\bar{t}_a + 1), b + 1) \cdot \gcd(2\bar{t}_a + 1, b + 2),$$
     and since $\text{Coprime}(b, G_{22})$, the $b$-factor $\gcd(b, 2q + 1)$ vanishes on $G_{22}$:
     $$\gcd\big(\gcd((2t_a + 1)(2t_a + 3), (2\bar{t}_a - 1)(2\bar{t}_a + 1)),\, G_{22}\big)
       = \gcd\big((2\bar{t}_a - 1)(2\bar{t}_a + 1),\, \gcd(b + 1, G_{22})\big) \cdot \gcd\big(2\bar{t}_a + 1,\, \gcd(b + 2, G_{22})\big).$$
   - Under $1 \le t_a$, since $\text{Coprime}(b, G_{22}')$, the $b$-factor $\gcd(b, 2q - 1)$ vanishes on $G_{22}'$:
     $$\gcd((2t_a - 1)(2t_a + 1), (2\bar{t}_a + 1)(2\bar{t}_a + 3))
       = \gcd(b, 2q - 1) \cdot \gcd((2\bar{t}_a + 1)(2\bar{t}_a + 3), b + 1) \cdot \gcd(2t_a + 1, b + 2),$$
     $$\gcd\big(\gcd((2t_a - 1)(2t_a + 1), (2\bar{t}_a + 1)(2\bar{t}_a + 3)),\, G_{22}'\big)
       = \gcd\big((2\bar{t}_a + 1)(2\bar{t}_a + 3),\, \gcd(b + 1, G_{22}')\big) \cdot \gcd\big(2t_a + 1,\, \gcd(b + 2, G_{22}')\big).$$
   - And the exact duals for $d$ ($u_c + r_c = d$) across $(d, d + 1, d + 2)$ and $G_{22}, G_{22}'$.
3. **Six-Coprime Anti-Diagonal $(b + 1)$ and $(d + 1)$ Collapse of Joint Complementary Resonant Windows**:
   Under $\gcd(p, 6) = 1$ and $\gcd(q, 6) = 1$:
   - $\gcd(\gcd(W_U, W_{\bar{U}}), G_{01} G_{10}) = \gcd(\bar{t}_a, \gcd(b + 1, G_{01} G_{10})) = \gcd(t_a + 1, \gcd(b + 1, G_{01} G_{10})) \mid \gcd(b + 1, G_{01} G_{10})$,
   - Under $1 \le t_a$:
     $\gcd(\gcd(W_U, W_{\bar{U}}), G_{01}' G_{10}') = \gcd(\bar{t}_a + 1, \gcd(b + 1, G_{01}' G_{10}')) = \gcd(t_a, \gcd(b + 1, G_{01}' G_{10}')) \mid \gcd(b + 1, G_{01}' G_{10}')$,
     and $\gcd(\gcd(W_U, W_{\bar{U}}), G_{01} G_{01}' G_{10} G_{10}') \mid \gcd(\bar{t}_a(\bar{t}_a + 1), \gcd(b + 1, G_{01} G_{01}' G_{10} G_{10}')) \mid \gcd(b + 1, G_{01} G_{01}' G_{10} G_{10}')$,
   - And the exact floor duals for $\gcd(W_W, W_{\bar{W}})$ dividing $\gcd(d + 1, G_{01} G_{01}' G_{10} G_{10}')$. -/
theorem three_layer_three_shift_complement_factorization_and_joint_window_collapse_of_lt_Q₃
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
    -- 1. Universal three-shift (M, M + 1, M + 2) consecutive-product cross-complement laws
    (((∀ x y M : ℕ, x + y = M →
         Nat.gcd (x * (x + 1)) (y * (y + 1)) =
           Nat.gcd x y * Nat.gcd x (y + 1) * Nat.gcd (x + 1) y * Nat.gcd (x + 1) (y + 1) ∧
         Nat.gcd (x * (x + 1)) (y * (y + 1)) =
           Nat.gcd y M * Nat.gcd (y * (y + 1)) (M + 1) * Nat.gcd (y + 1) (M + 2) ∧
         Nat.gcd (x * (x + 1)) (y * (y + 1)) =
           Nat.gcd x M * Nat.gcd (x * (x + 1)) (M + 1) * Nat.gcd (x + 1) (M + 2)) ∧
      (∀ x y M : ℕ, 1 ≤ y → x + y = M →
         Nat.gcd ((2 * x + 1) * (2 * x + 3)) ((2 * y - 1) * (2 * y + 1)) =
           Nat.gcd (2 * x + 1) (2 * y - 1) * Nat.gcd (2 * x + 1) (2 * y + 1) *
           Nat.gcd (2 * x + 3) (2 * y - 1) * Nat.gcd (2 * x + 3) (2 * y + 1) ∧
         Nat.gcd ((2 * x + 1) * (2 * x + 3)) ((2 * y - 1) * (2 * y + 1)) =
           Nat.gcd (2 * y - 1) M * Nat.gcd ((2 * y - 1) * (2 * y + 1)) (M + 1) *
           Nat.gcd (2 * y + 1) (M + 2) ∧
         Nat.gcd ((2 * x + 1) * (2 * x + 3)) ((2 * y - 1) * (2 * y + 1)) =
           Nat.gcd (2 * x + 1) M * Nat.gcd ((2 * x + 1) * (2 * x + 3)) (M + 1) *
           Nat.gcd (2 * x + 3) (M + 2) ∧
         (Nat.Coprime (Nat.gcd (2 * y - 1) M) (Nat.gcd ((2 * y - 1) * (2 * y + 1)) (M + 1)) ∧
          Nat.Coprime (Nat.gcd ((2 * y - 1) * (2 * y + 1)) (M + 1)) (Nat.gcd (2 * y + 1) (M + 2)) ∧
          Nat.Coprime (Nat.gcd (2 * y - 1) M) (Nat.gcd (2 * y + 1) (M + 2))) ∧
         Nat.gcd ((2 * x + 1) * (2 * x + 3)) ((2 * y - 1) * (2 * y + 1)) ∣ M * (M + 1) * (M + 2))) ∧
     -- 2. Primal (b, b + 1, b + 2) and floor (d, d + 1, d + 2) cross-complement factorizations and G₂₂, G₂₂' divisor vanishing
     (((Nat.gcd (t_a * (t_a + 1)) (tbar_a * (tbar_a + 1)) =
          Nat.gcd b q * Nat.gcd (tbar_a * (tbar_a + 1)) (b + 1) * Nat.gcd (tbar_a + 1) (b + 2) ∧
        Nat.gcd ((2 * t_a + 1) * (2 * t_a + 3)) ((2 * tbar_a - 1) * (2 * tbar_a + 1)) =
          Nat.gcd b (2 * q + 1) * Nat.gcd ((2 * tbar_a - 1) * (2 * tbar_a + 1)) (b + 1) *
          Nat.gcd (2 * tbar_a + 1) (b + 2) ∧
        Nat.gcd (Nat.gcd ((2 * t_a + 1) * (2 * t_a + 3)) ((2 * tbar_a - 1) * (2 * tbar_a + 1))) G₂₂ =
          Nat.gcd ((2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) *
          Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂)) ∧
       (1 ≤ t_a →
        Nat.gcd ((2 * t_a - 1) * (2 * t_a + 1)) ((2 * tbar_a + 1) * (2 * tbar_a + 3)) =
          Nat.gcd b (2 * q - 1) * Nat.gcd ((2 * tbar_a + 1) * (2 * tbar_a + 3)) (b + 1) *
          Nat.gcd (2 * t_a + 1) (b + 2) ∧
        Nat.gcd (Nat.gcd ((2 * t_a - 1) * (2 * t_a + 1)) ((2 * tbar_a + 1) * (2 * tbar_a + 3))) G₂₂' =
          Nat.gcd ((2 * tbar_a + 1) * (2 * tbar_a + 3)) (Nat.gcd (b + 1) G₂₂') *
          Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂'))) ∧
      ((Nat.gcd (u_c * (u_c + 1)) (r_c * (r_c + 1)) =
          Nat.gcd p d * Nat.gcd (r_c * (r_c + 1)) (d + 1) * Nat.gcd (r_c + 1) (d + 2) ∧
        Nat.gcd ((2 * u_c + 1) * (2 * u_c + 3)) ((2 * r_c - 1) * (2 * r_c + 1)) =
          Nat.gcd (2 * p - 1) d * Nat.gcd ((2 * r_c - 1) * (2 * r_c + 1)) (d + 1) *
          Nat.gcd (2 * r_c + 1) (d + 2) ∧
        Nat.gcd (Nat.gcd ((2 * u_c + 1) * (2 * u_c + 3)) ((2 * r_c - 1) * (2 * r_c + 1))) G₂₂ =
          Nat.gcd ((2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂)) ∧
       (1 ≤ u_c →
        Nat.gcd ((2 * u_c - 1) * (2 * u_c + 1)) ((2 * r_c + 1) * (2 * r_c + 3)) =
          Nat.gcd (2 * p + 1) d * Nat.gcd ((2 * r_c + 1) * (2 * r_c + 3)) (d + 1) *
          Nat.gcd (2 * u_c + 1) (d + 2) ∧
        Nat.gcd (Nat.gcd ((2 * u_c - 1) * (2 * u_c + 1)) ((2 * r_c + 1) * (2 * r_c + 3))) G₂₂' =
          Nat.gcd ((2 * r_c + 1) * (2 * r_c + 3)) (Nat.gcd (d + 1) G₂₂') *
          Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂'))))) ∧
    -- 3. Six-coprime anti-diagonal (b + 1) and (d + 1) collapse of joint complementary resonant windows
    (Nat.Coprime p 6 → Nat.Coprime q 6 →
      ((Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₁₀) =
          Nat.gcd tbar_a (Nat.gcd (b + 1) (G₀₁ * G₁₀)) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₁₀) =
          Nat.gcd (t_a + 1) (Nat.gcd (b + 1) (G₀₁ * G₁₀)) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₁₀) ∣ Nat.gcd (b + 1) (G₀₁ * G₁₀)) ∧
       (1 ≤ t_a →
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁' * G₁₀') =
          Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁' * G₁₀') =
          Nat.gcd t_a (Nat.gcd (b + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁' * G₁₀') ∣ Nat.gcd (b + 1) (G₀₁' * G₁₀') ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
          Nat.gcd tbar_a (Nat.gcd (b + 1) (G₀₁ * G₁₀)) *
          Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣
          Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀'))) ∧
      ((1 ≤ k_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₁₀) =
          Nat.gcd r_c (Nat.gcd (d + 1) (G₀₁ * G₁₀)) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₁₀) =
          Nat.gcd (u_c + 1) (Nat.gcd (d + 1) (G₀₁ * G₁₀)) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₁₀) ∣ Nat.gcd (d + 1) (G₀₁ * G₁₀)) ∧
       (1 ≤ k_c → 1 ≤ u_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁' * G₁₀') =
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁' * G₁₀') =
          Nat.gcd u_c (Nat.gcd (d + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁' * G₁₀') ∣ Nat.gcd (d + 1) (G₀₁' * G₁₀') ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
          Nat.gcd r_c (Nat.gcd (d + 1) (G₀₁ * G₁₀)) *
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣
          Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀')))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₁ G₁₀ G₂₂ G₀₁' G₁₀' G₂₂'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_diag.1.1.1
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  have hrc_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_uc_rc : u_c + r_c = d := (Nat.add_comm u_c r_c).trans h_rc_uc
  have h_331 := three_layer_divisor_global_remainder_absorption_and_triple_congruence_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_2ta1_b2q1 : Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) = Nat.gcd b (2 * q + 1) := h_331.1.1.2.2.1
  have hc_b_G22 : Nat.Coprime b G₂₂ := h_331.1.1.2.2.2.1.2
  have h_2uc1_2p1d : Nat.gcd (2 * u_c + 1) (2 * r_c - 1) = Nat.gcd (2 * p - 1) d := h_331.1.2.2.2.1
  have hc_d_G22 : Nat.Coprime d G₂₂ := h_331.1.2.2.2.2.1.2
  clear h_331
  have h_341 := three_layer_complementary_window_divisor_congruences_and_fourfold_cross_domain_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_bq : Nat.gcd tbar_a b = Nat.gcd b q := h_341.1.1.1.1
  have h_2tbar1_b : Nat.gcd (2 * tbar_a + 1) b = Nat.gcd b (2 * q - 1) := h_341.1.1.1.2.2
  have h_rc_pd : Nat.gcd r_c d = Nat.gcd p d := h_341.1.2.1.1
  have h_2rc1_d : Nat.gcd (2 * r_c + 1) d = Nat.gcd (2 * p + 1) d := h_341.1.2.1.2.2
  clear h_341
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_b_G22' : Nat.Coprime b G₂₂' := h_346.2.1.1.1.2.2.2
  have hc_d_G22' : Nat.Coprime d G₂₂' := h_346.2.1.2.1.1.2.2.2
  clear h_346
  have h_357 := three_layer_six_coprime_anti_diagonal_collapse_and_five_factor_window_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_357_anti := h_357.1.2
  clear h_357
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
  have h_cop_2k1_2k3 : ∀ k : ℕ, Nat.Coprime (2 * k + 1) (2 * k + 3) := by
    intro k
    rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd (2 * k + 1) (2 * k + 3) ∣ 2 * k + 1 := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (2 * k + 1) (2 * k + 3) ∣ (2 * k + 1) + 2 := by
      rw [show (2 * k + 1) + 2 = 2 * k + 3 by ring]
      exact Nat.gcd_dvd_right _ _
    have hd2 : Nat.gcd (2 * k + 1) (2 * k + 3) ∣ 2 := (Nat.dvd_add_right h1).mp h2
    exact dvd_trans (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd2) (by rw [(h_odd_2k1 k).gcd_eq_one])
  have h_cop_2k_sub1_2k1 : ∀ k : ℕ, 1 ≤ k → Nat.Coprime (2 * k - 1) (2 * k + 1) := by
    intro k hk
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega,
        show 2 * k + 1 = 2 * (k - 1) + 3 by omega]
    exact h_cop_2k1_2k3 (k - 1)
  have h_shift_sum : ∀ x y M : ℕ, x + y = M →
      ((x + 1) + y = M + 1 ∧ x + (y + 1) = M + 1) ∧
      (Nat.gcd (x + 1) y = Nat.gcd (x + 1) (M + 1) ∧
       Nat.gcd (x + 1) y = Nat.gcd y (M + 1)) ∧
      (Nat.gcd x (y + 1) = Nat.gcd x (M + 1) ∧
       Nat.gcd x (y + 1) = Nat.gcd (y + 1) (M + 1)) ∧
      Nat.Coprime (Nat.gcd (x + 1) y) (Nat.gcd x (y + 1)) ∧
      Nat.gcd (x + 1) y * Nat.gcd x (y + 1) = Nat.gcd (y * (y + 1)) (M + 1) ∧
      Nat.gcd (x + 1) y * Nat.gcd x (y + 1) = Nat.gcd (x * (x + 1)) (M + 1) ∧
      Nat.gcd (x + 1) y * Nat.gcd x (y + 1) ∣ M + 1 := by
    intro x y M hxy
    have hs1 : (x + 1) + y = M + 1 := by omega
    have hs2 : x + (y + 1) = M + 1 := by omega
    have hg1_l : Nat.gcd (x + 1) y = Nat.gcd (x + 1) (M + 1) := by
      rw [← hs1, Nat.add_comm (x + 1) y, Nat.gcd_add_self_right]
    have hg1_r : Nat.gcd (x + 1) y = Nat.gcd y (M + 1) := by
      rw [← hs1, Nat.gcd_comm (x + 1) y, Nat.gcd_add_self_right]
    have hg2_l : Nat.gcd x (y + 1) = Nat.gcd x (M + 1) := by
      rw [← hs2, Nat.add_comm x (y + 1), Nat.gcd_add_self_right]
    have hg2_r : Nat.gcd x (y + 1) = Nat.gcd (y + 1) (M + 1) := by
      rw [← hs2, Nat.gcd_comm x (y + 1), Nat.gcd_add_self_right]
    have hcop_x : Nat.Coprime (x + 1) x := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)).symm
    have hcop_y : Nat.Coprime y (y + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right y)
    have hcop_g : Nat.Coprime (Nat.gcd (x + 1) y) (Nat.gcd x (y + 1)) :=
      (hcop_x.coprime_dvd_left (Nat.gcd_dvd_left (x + 1) y)).coprime_dvd_right (Nat.gcd_dvd_left x (y + 1))
    have hprod_y : Nat.gcd (x + 1) y * Nat.gcd x (y + 1) = Nat.gcd (y * (y + 1)) (M + 1) := by
      rw [hg1_r, hg2_r, ← h_gcd_mul_left y (y + 1) (M + 1) hcop_y]
    have hprod_x : Nat.gcd (x + 1) y * Nat.gcd x (y + 1) = Nat.gcd (x * (x + 1)) (M + 1) := by
      rw [hg1_l, hg2_l, Nat.mul_comm (Nat.gcd (x + 1) (M + 1)) (Nat.gcd x (M + 1)),
          ← h_gcd_mul_left x (x + 1) (M + 1) hcop_x.symm]
    have hdvd : Nat.gcd (x + 1) y * Nat.gcd x (y + 1) ∣ M + 1 := by
      rw [hprod_y]; exact Nat.gcd_dvd_right _ (M + 1)
    exact ⟨⟨hs1, hs2⟩, ⟨hg1_l, hg1_r⟩, ⟨hg2_l, hg2_r⟩, hcop_g, hprod_y, hprod_x, hdvd⟩
  have h_dshift_sum : ∀ x y M : ℕ, 1 ≤ y → x + y = M →
      ((2 * x + 1) + (2 * y + 1) = 2 * (M + 1) ∧
       (2 * x + 3) + (2 * y - 1) = 2 * (M + 1)) ∧
      (Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (M + 1) ∧
       Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (M + 1)) ∧
      (Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * x + 3) (M + 1) ∧
       Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * y - 1) (M + 1)) ∧
      Nat.Coprime (Nat.gcd (2 * x + 1) (2 * y + 1)) (Nat.gcd (2 * x + 3) (2 * y - 1)) ∧
      Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) =
        Nat.gcd ((2 * y - 1) * (2 * y + 1)) (M + 1) ∧
      Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) =
        Nat.gcd ((2 * x + 1) * (2 * x + 3)) (M + 1) ∧
      Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) ∣ M + 1 := by
    intro x y M hy hxy
    have hs1 : (2 * x + 1) + (2 * y + 1) = 2 * (M + 1) := by omega
    have hs2 : (2 * x + 3) + (2 * y - 1) = 2 * (M + 1) := by omega
    have hg1_l : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (M + 1) := by
      have h : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (2 * (M + 1)) := by
        rw [← hs1, Nat.add_comm (2 * x + 1) (2 * y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * x + 1) (M + 1) (h_odd_2k1 x))
    have hg1_r : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (M + 1) := by
      have h : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (2 * (M + 1)) := by
        rw [← hs1, Nat.gcd_comm (2 * x + 1) (2 * y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * y + 1) (M + 1) (h_odd_2k1 y))
    have hg2_l : Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * x + 3) (M + 1) := by
      have h : Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * x + 3) (2 * (M + 1)) := by
        rw [← hs2, Nat.add_comm (2 * x + 3) (2 * y - 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * x + 3) (M + 1) (h_odd_2k3 x))
    have hg2_r : Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * y - 1) (M + 1) := by
      have h : Nat.gcd (2 * x + 3) (2 * y - 1) = Nat.gcd (2 * y - 1) (2 * (M + 1)) := by
        rw [← hs2, Nat.gcd_comm (2 * x + 3) (2 * y - 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * y - 1) (M + 1) (h_odd_2k_sub1 y hy))
    have hcop_x := h_cop_2k1_2k3 x
    have hcop_y := h_cop_2k_sub1_2k1 y hy
    have hcop_g : Nat.Coprime (Nat.gcd (2 * x + 1) (2 * y + 1)) (Nat.gcd (2 * x + 3) (2 * y - 1)) :=
      (hcop_x.coprime_dvd_left (Nat.gcd_dvd_left (2 * x + 1) _)).coprime_dvd_right
        (Nat.gcd_dvd_left (2 * x + 3) _)
    have hprod_y :
        Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) =
          Nat.gcd ((2 * y - 1) * (2 * y + 1)) (M + 1) := by
      rw [hg1_r, hg2_r, Nat.mul_comm (Nat.gcd (2 * y + 1) (M + 1)) (Nat.gcd (2 * y - 1) (M + 1)),
          ← h_gcd_mul_left (2 * y - 1) (2 * y + 1) (M + 1) hcop_y]
    have hprod_x :
        Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) =
          Nat.gcd ((2 * x + 1) * (2 * x + 3)) (M + 1) := by
      rw [hg1_l, hg2_l, ← h_gcd_mul_left (2 * x + 1) (2 * x + 3) (M + 1) hcop_x]
    have hdvd : Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1) ∣ M + 1 := by
      rw [hprod_x]; exact Nat.gcd_dvd_right _ (M + 1)
    exact ⟨⟨hs1, hs2⟩, ⟨hg1_l, hg1_r⟩, ⟨hg2_l, hg2_r⟩, hcop_g, hprod_y, hprod_x, hdvd⟩
  -- 1. Universal three-shift consecutive-product cross-complement laws
  have h_part1_consec : ∀ x y M : ℕ, x + y = M →
      Nat.gcd (x * (x + 1)) (y * (y + 1)) =
        Nat.gcd x y * Nat.gcd x (y + 1) * Nat.gcd (x + 1) y * Nat.gcd (x + 1) (y + 1) ∧
      Nat.gcd (x * (x + 1)) (y * (y + 1)) =
        Nat.gcd y M * Nat.gcd (y * (y + 1)) (M + 1) * Nat.gcd (y + 1) (M + 2) ∧
      Nat.gcd (x * (x + 1)) (y * (y + 1)) =
        Nat.gcd x M * Nat.gcd (x * (x + 1)) (M + 1) * Nat.gcd (x + 1) (M + 2) := by
    intro x y M hxy
    have hcx : Nat.Coprime x (x + 1) :=
      (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right x)
    have hcy : Nat.Coprime y (y + 1) :=
      (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right y)
    have h4 : Nat.gcd (x * (x + 1)) (y * (y + 1)) =
        Nat.gcd x y * Nat.gcd x (y + 1) * Nat.gcd (x + 1) y * Nat.gcd (x + 1) (y + 1) := by
      rw [h_gcd_mul_left x (x + 1) (y * (y + 1)) hcx,
          h_gcd_mul_right x y (y + 1) hcy,
          h_gcd_mul_right (x + 1) y (y + 1) hcy]
      ring
    have hg0_y : Nat.gcd x y = Nat.gcd y M := by
      rw [← hxy, Nat.gcd_comm x y, Nat.gcd_add_self_right]
    have hg0_x : Nat.gcd x y = Nat.gcd x M := by
      rw [← hxy, Nat.add_comm x y, Nat.gcd_add_self_right]
    have h_sh := h_shift_sum x y M hxy
    have hs2 : (x + 1) + (y + 1) = M + 2 := by omega
    have hg2_y : Nat.gcd (x + 1) (y + 1) = Nat.gcd (y + 1) (M + 2) := by
      rw [← hs2, Nat.gcd_comm (x + 1) (y + 1), Nat.gcd_add_self_right]
    have hg2_x : Nat.gcd (x + 1) (y + 1) = Nat.gcd (x + 1) (M + 2) := by
      rw [← hs2, Nat.add_comm (x + 1) (y + 1), Nat.gcd_add_self_right]
    have h_y : Nat.gcd (x * (x + 1)) (y * (y + 1)) =
        Nat.gcd y M * Nat.gcd (y * (y + 1)) (M + 1) * Nat.gcd (y + 1) (M + 2) := by
      calc Nat.gcd (x * (x + 1)) (y * (y + 1))
          = Nat.gcd x y * (Nat.gcd (x + 1) y * Nat.gcd x (y + 1)) * Nat.gcd (x + 1) (y + 1) := by
            rw [h4]; ring
        _ = Nat.gcd y M * Nat.gcd (y * (y + 1)) (M + 1) * Nat.gcd (y + 1) (M + 2) := by
            rw [hg0_y, h_sh.2.2.2.2.1, hg2_y]
    have h_x : Nat.gcd (x * (x + 1)) (y * (y + 1)) =
        Nat.gcd x M * Nat.gcd (x * (x + 1)) (M + 1) * Nat.gcd (x + 1) (M + 2) := by
      calc Nat.gcd (x * (x + 1)) (y * (y + 1))
          = Nat.gcd x y * (Nat.gcd (x + 1) y * Nat.gcd x (y + 1)) * Nat.gcd (x + 1) (y + 1) := by
            rw [h4]; ring
        _ = Nat.gcd x M * Nat.gcd (x * (x + 1)) (M + 1) * Nat.gcd (x + 1) (M + 2) := by
            rw [hg0_x, h_sh.2.2.2.2.2.1, hg2_x]
    exact ⟨h4, h_y, h_x⟩
  have h_part1_doubled : ∀ x y M : ℕ, 1 ≤ y → x + y = M →
      Nat.gcd ((2 * x + 1) * (2 * x + 3)) ((2 * y - 1) * (2 * y + 1)) =
        Nat.gcd (2 * x + 1) (2 * y - 1) * Nat.gcd (2 * x + 1) (2 * y + 1) *
        Nat.gcd (2 * x + 3) (2 * y - 1) * Nat.gcd (2 * x + 3) (2 * y + 1) ∧
      Nat.gcd ((2 * x + 1) * (2 * x + 3)) ((2 * y - 1) * (2 * y + 1)) =
        Nat.gcd (2 * y - 1) M * Nat.gcd ((2 * y - 1) * (2 * y + 1)) (M + 1) *
        Nat.gcd (2 * y + 1) (M + 2) ∧
      Nat.gcd ((2 * x + 1) * (2 * x + 3)) ((2 * y - 1) * (2 * y + 1)) =
        Nat.gcd (2 * x + 1) M * Nat.gcd ((2 * x + 1) * (2 * x + 3)) (M + 1) *
        Nat.gcd (2 * x + 3) (M + 2) ∧
      (Nat.Coprime (Nat.gcd (2 * y - 1) M) (Nat.gcd ((2 * y - 1) * (2 * y + 1)) (M + 1)) ∧
       Nat.Coprime (Nat.gcd ((2 * y - 1) * (2 * y + 1)) (M + 1)) (Nat.gcd (2 * y + 1) (M + 2)) ∧
       Nat.Coprime (Nat.gcd (2 * y - 1) M) (Nat.gcd (2 * y + 1) (M + 2))) ∧
      Nat.gcd ((2 * x + 1) * (2 * x + 3)) ((2 * y - 1) * (2 * y + 1)) ∣ M * (M + 1) * (M + 2) := by
    intro x y M hy hxy
    have hcx := h_cop_2k1_2k3 x
    have hcy := h_cop_2k_sub1_2k1 y hy
    have h4 : Nat.gcd ((2 * x + 1) * (2 * x + 3)) ((2 * y - 1) * (2 * y + 1)) =
        Nat.gcd (2 * x + 1) (2 * y - 1) * Nat.gcd (2 * x + 1) (2 * y + 1) *
        Nat.gcd (2 * x + 3) (2 * y - 1) * Nat.gcd (2 * x + 3) (2 * y + 1) := by
      rw [h_gcd_mul_left (2 * x + 1) (2 * x + 3) ((2 * y - 1) * (2 * y + 1)) hcx,
          h_gcd_mul_right (2 * x + 1) (2 * y - 1) (2 * y + 1) hcy,
          h_gcd_mul_right (2 * x + 3) (2 * y - 1) (2 * y + 1) hcy]
      ring
    have hs0 : (2 * x + 1) + (2 * y - 1) = 2 * M := by omega
    have hg0_y : Nat.gcd (2 * x + 1) (2 * y - 1) = Nat.gcd (2 * y - 1) M := by
      have h : Nat.gcd (2 * x + 1) (2 * y - 1) = Nat.gcd (2 * y - 1) (2 * M) := by
        rw [← hs0, Nat.gcd_comm (2 * x + 1) (2 * y - 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * y - 1) M (h_odd_2k_sub1 y hy))
    have hg0_x : Nat.gcd (2 * x + 1) (2 * y - 1) = Nat.gcd (2 * x + 1) M := by
      have h : Nat.gcd (2 * x + 1) (2 * y - 1) = Nat.gcd (2 * x + 1) (2 * M) := by
        rw [← hs0, Nat.add_comm (2 * x + 1) (2 * y - 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * x + 1) M (h_odd_2k1 x))
    have h_dsh := h_dshift_sum x y M hy hxy
    have hs2 : (2 * x + 3) + (2 * y + 1) = 2 * (M + 2) := by omega
    have hg2_y : Nat.gcd (2 * x + 3) (2 * y + 1) = Nat.gcd (2 * y + 1) (M + 2) := by
      have h : Nat.gcd (2 * x + 3) (2 * y + 1) = Nat.gcd (2 * y + 1) (2 * (M + 2)) := by
        rw [← hs2, Nat.gcd_comm (2 * x + 3) (2 * y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * y + 1) (M + 2) (h_odd_2k1 y))
    have hg2_x : Nat.gcd (2 * x + 3) (2 * y + 1) = Nat.gcd (2 * x + 3) (M + 2) := by
      have h : Nat.gcd (2 * x + 3) (2 * y + 1) = Nat.gcd (2 * x + 3) (2 * (M + 2)) := by
        rw [← hs2, Nat.add_comm (2 * x + 3) (2 * y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * x + 3) (M + 2) (h_odd_2k3 x))
    have h_y : Nat.gcd ((2 * x + 1) * (2 * x + 3)) ((2 * y - 1) * (2 * y + 1)) =
        Nat.gcd (2 * y - 1) M * Nat.gcd ((2 * y - 1) * (2 * y + 1)) (M + 1) *
        Nat.gcd (2 * y + 1) (M + 2) := by
      calc Nat.gcd ((2 * x + 1) * (2 * x + 3)) ((2 * y - 1) * (2 * y + 1))
          = Nat.gcd (2 * x + 1) (2 * y - 1) *
            (Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1)) *
            Nat.gcd (2 * x + 3) (2 * y + 1) := by rw [h4]; ring
        _ = Nat.gcd (2 * y - 1) M * Nat.gcd ((2 * y - 1) * (2 * y + 1)) (M + 1) *
            Nat.gcd (2 * y + 1) (M + 2) := by
            rw [hg0_y, h_dsh.2.2.2.2.1, hg2_y]
    have h_x : Nat.gcd ((2 * x + 1) * (2 * x + 3)) ((2 * y - 1) * (2 * y + 1)) =
        Nat.gcd (2 * x + 1) M * Nat.gcd ((2 * x + 1) * (2 * x + 3)) (M + 1) *
        Nat.gcd (2 * x + 3) (M + 2) := by
      calc Nat.gcd ((2 * x + 1) * (2 * x + 3)) ((2 * y - 1) * (2 * y + 1))
          = Nat.gcd (2 * x + 1) (2 * y - 1) *
            (Nat.gcd (2 * x + 1) (2 * y + 1) * Nat.gcd (2 * x + 3) (2 * y - 1)) *
            Nat.gcd (2 * x + 3) (2 * y + 1) := by rw [h4]; ring
        _ = Nat.gcd (2 * x + 1) M * Nat.gcd ((2 * x + 1) * (2 * x + 3)) (M + 1) *
            Nat.gcd (2 * x + 3) (M + 2) := by
            rw [hg0_x, h_dsh.2.2.2.2.2.1, hg2_x]
    have hc_M_M1 : Nat.Coprime M (M + 1) :=
      (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right M)
    have hc_M1_M2 : Nat.Coprime (M + 1) (M + 2) := by
      rw [show M + 2 = (M + 1) + 1 by ring]
      exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (M + 1))
    have hc_01 : Nat.Coprime (Nat.gcd (2 * y - 1) M) (Nat.gcd ((2 * y - 1) * (2 * y + 1)) (M + 1)) :=
      (hc_M_M1.coprime_dvd_left (Nat.gcd_dvd_right _ M)).coprime_dvd_right (Nat.gcd_dvd_right _ (M + 1))
    have hc_12 : Nat.Coprime (Nat.gcd ((2 * y - 1) * (2 * y + 1)) (M + 1)) (Nat.gcd (2 * y + 1) (M + 2)) :=
      (hc_M1_M2.coprime_dvd_left (Nat.gcd_dvd_right _ (M + 1))).coprime_dvd_right (Nat.gcd_dvd_right _ (M + 2))
    have hc_02 : Nat.Coprime (Nat.gcd (2 * y - 1) M) (Nat.gcd (2 * y + 1) (M + 2)) := by
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have hd1 : Nat.gcd (Nat.gcd (2 * y - 1) M) (Nat.gcd (2 * y + 1) (M + 2)) ∣ 2 * y - 1 :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left (2 * y - 1) M)
      have hdM : Nat.gcd (Nat.gcd (2 * y - 1) M) (Nat.gcd (2 * y + 1) (M + 2)) ∣ M :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right (2 * y - 1) M)
      have hdM2 : Nat.gcd (Nat.gcd (2 * y - 1) M) (Nat.gcd (2 * y + 1) (M + 2)) ∣ M + 2 :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right (2 * y + 1) (M + 2))
      have hd2 : Nat.gcd (Nat.gcd (2 * y - 1) M) (Nat.gcd (2 * y + 1) (M + 2)) ∣ 2 :=
        (Nat.dvd_add_right hdM).mp hdM2
      exact dvd_trans (Nat.dvd_gcd hd1 hd2) (by rw [(h_odd_2k_sub1 y hy).gcd_eq_one])
    have hdvd : Nat.gcd ((2 * x + 1) * (2 * x + 3)) ((2 * y - 1) * (2 * y + 1)) ∣ M * (M + 1) * (M + 2) := by
      rw [h_y]
      exact Nat.mul_dvd_mul
        (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ M) (Nat.gcd_dvd_right _ (M + 1)))
        (Nat.gcd_dvd_right _ (M + 2))
    exact ⟨h4, h_y, h_x, ⟨hc_01, hc_12, hc_02⟩, hdvd⟩
  -- 2. Primal and floor cross-complement factorizations and G₂₂, G₂₂' divisor vanishing
  have h_pr_consec :
      Nat.gcd (t_a * (t_a + 1)) (tbar_a * (tbar_a + 1)) =
        Nat.gcd b q * Nat.gcd (tbar_a * (tbar_a + 1)) (b + 1) * Nat.gcd (tbar_a + 1) (b + 2) := by
    have h := (h_part1_consec t_a tbar_a b h_ta_tbar).2.1
    rwa [h_tbar_bq] at h
  have h_pr_doubled1_raw := h_part1_doubled t_a tbar_a b htbar_pos h_ta_tbar
  have h_2tbar_sub1_b : Nat.gcd (2 * tbar_a - 1) b = Nat.gcd b (2 * q + 1) := by
    have h := (h_dshift_sum t_a tbar_a b htbar_pos h_ta_tbar)
    clear h
    have hs0 : (2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b := by omega
    have hg : Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) = Nat.gcd (2 * tbar_a - 1) b := by
      have h1 : Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) = Nat.gcd (2 * tbar_a - 1) (2 * b) := by
        rw [← hs0, Nat.gcd_comm (2 * t_a + 1) (2 * tbar_a - 1), Nat.gcd_add_self_right]
      exact h1.trans (h_gcd_drop_two (2 * tbar_a - 1) b (h_odd_2k_sub1 tbar_a htbar_pos))
    exact hg.symm.trans h_2ta1_b2q1
  have h_pr_doubled1 :
      Nat.gcd ((2 * t_a + 1) * (2 * t_a + 3)) ((2 * tbar_a - 1) * (2 * tbar_a + 1)) =
        Nat.gcd b (2 * q + 1) * Nat.gcd ((2 * tbar_a - 1) * (2 * tbar_a + 1)) (b + 1) *
        Nat.gcd (2 * tbar_a + 1) (b + 2) := by
    have h := h_pr_doubled1_raw.2.1
    rwa [h_2tbar_sub1_b] at h
  have h_pr_doubled1_G22 :
      Nat.gcd (Nat.gcd ((2 * t_a + 1) * (2 * t_a + 3)) ((2 * tbar_a - 1) * (2 * tbar_a + 1))) G₂₂ =
        Nat.gcd ((2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) *
        Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 2) G₂₂) := by
    have hc := h_pr_doubled1_raw.2.2.2.1
    have hc_01_2 : Nat.Coprime
        (Nat.gcd (2 * tbar_a - 1) b * Nat.gcd ((2 * tbar_a - 1) * (2 * tbar_a + 1)) (b + 1))
        (Nat.gcd (2 * tbar_a + 1) (b + 2)) :=
      hc.2.2.mul_left hc.2.1
    rw [h_pr_doubled1_raw.2.1,
        h_gcd_mul_left _ _ G₂₂ hc_01_2,
        h_gcd_mul_left _ _ G₂₂ hc.1,
        (hc_b_G22.coprime_dvd_left (Nat.gcd_dvd_right (2 * tbar_a - 1) b)).gcd_eq_one,
        one_mul, Nat.gcd_assoc, Nat.gcd_assoc]
  have h_pr_doubled2 : 1 ≤ t_a →
      Nat.gcd ((2 * t_a - 1) * (2 * t_a + 1)) ((2 * tbar_a + 1) * (2 * tbar_a + 3)) =
        Nat.gcd b (2 * q - 1) * Nat.gcd ((2 * tbar_a + 1) * (2 * tbar_a + 3)) (b + 1) *
        Nat.gcd (2 * t_a + 1) (b + 2) ∧
      Nat.gcd (Nat.gcd ((2 * t_a - 1) * (2 * t_a + 1)) ((2 * tbar_a + 1) * (2 * tbar_a + 3))) G₂₂' =
        Nat.gcd ((2 * tbar_a + 1) * (2 * tbar_a + 3)) (Nat.gcd (b + 1) G₂₂') *
        Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂') := by
    intro hta
    have h_tbar_ta : tbar_a + t_a = b := (Nat.add_comm tbar_a t_a).trans h_ta_tbar
    have h_raw := h_part1_doubled tbar_a t_a b hta h_tbar_ta
    have h_dsh := h_dshift_sum tbar_a t_a b hta h_tbar_ta
    have h_1 : Nat.gcd ((2 * t_a - 1) * (2 * t_a + 1)) ((2 * tbar_a + 1) * (2 * tbar_a + 3)) =
        Nat.gcd b (2 * q - 1) * Nat.gcd ((2 * tbar_a + 1) * (2 * tbar_a + 3)) (b + 1) *
        Nat.gcd (2 * t_a + 1) (b + 2) := by
      rw [Nat.gcd_comm ((2 * t_a - 1) * (2 * t_a + 1)) _, h_raw.2.2.1, h_2tbar1_b]
      have hg2 : Nat.gcd (2 * tbar_a + 3) (b + 2) = Nat.gcd (2 * t_a + 1) (b + 2) := by
        rw [← h_raw.2.1] at h_raw
        have hs2 : (2 * tbar_a + 3) + (2 * t_a + 1) = 2 * (b + 2) := by omega
        have h_l : Nat.gcd (2 * tbar_a + 3) (2 * t_a + 1) = Nat.gcd (2 * tbar_a + 3) (b + 2) := by
          have h0 : Nat.gcd (2 * tbar_a + 3) (2 * t_a + 1) = Nat.gcd (2 * tbar_a + 3) (2 * (b + 2)) := by
            rw [← hs2, Nat.add_comm (2 * tbar_a + 3) (2 * t_a + 1), Nat.gcd_add_self_right]
          exact h0.trans (h_gcd_drop_two (2 * tbar_a + 3) (b + 2) (h_odd_2k3 tbar_a))
        have h_r : Nat.gcd (2 * tbar_a + 3) (2 * t_a + 1) = Nat.gcd (2 * t_a + 1) (b + 2) := by
          have h0 : Nat.gcd (2 * tbar_a + 3) (2 * t_a + 1) = Nat.gcd (2 * t_a + 1) (2 * (b + 2)) := by
            rw [← hs2, Nat.gcd_comm (2 * tbar_a + 3) (2 * t_a + 1), Nat.gcd_add_self_right]
          exact h0.trans (h_gcd_drop_two (2 * t_a + 1) (b + 2) (h_odd_2k1 t_a))
        exact h_l.symm.trans h_r
      rw [hg2]
    have h_2 : Nat.gcd (Nat.gcd ((2 * t_a - 1) * (2 * t_a + 1)) ((2 * tbar_a + 1) * (2 * tbar_a + 3))) G₂₂' =
        Nat.gcd ((2 * tbar_a + 1) * (2 * tbar_a + 3)) (Nat.gcd (b + 1) G₂₂') *
        Nat.gcd (2 * t_a + 1) (Nat.gcd (b + 2) G₂₂') := by
      have hc := h_raw.2.2.2.1
      have hc_01_2 : Nat.Coprime
          (Nat.gcd (2 * t_a - 1) b * Nat.gcd ((2 * t_a - 1) * (2 * t_a + 1)) (b + 1))
          (Nat.gcd (2 * t_a + 1) (b + 2)) :=
        hc.2.2.mul_left hc.2.1
      have h_mid_eq : Nat.gcd ((2 * t_a - 1) * (2 * t_a + 1)) (b + 1) =
          Nat.gcd ((2 * tbar_a + 1) * (2 * tbar_a + 3)) (b + 1) :=
        h_dsh.2.2.2.2.1.symm.trans h_dsh.2.2.2.2.2.1
      rw [Nat.gcd_comm ((2 * t_a - 1) * (2 * t_a + 1)) _, h_raw.2.1,
          h_gcd_mul_left _ _ G₂₂' hc_01_2,
          h_gcd_mul_left _ _ G₂₂' hc.1,
          (hc_b_G22'.coprime_dvd_left (Nat.gcd_dvd_right (2 * t_a - 1) b)).gcd_eq_one,
          one_mul, h_mid_eq, Nat.gcd_assoc, Nat.gcd_assoc]
    exact ⟨h_1, h_2⟩
  have h_fl_consec :
      Nat.gcd (u_c * (u_c + 1)) (r_c * (r_c + 1)) =
        Nat.gcd p d * Nat.gcd (r_c * (r_c + 1)) (d + 1) * Nat.gcd (r_c + 1) (d + 2) := by
    have h := (h_part1_consec u_c r_c d h_uc_rc).2.1
    rwa [h_rc_pd] at h
  have h_fl_doubled1_raw := h_part1_doubled u_c r_c d hrc_pos h_uc_rc
  have h_2rc_sub1_d : Nat.gcd (2 * r_c - 1) d = Nat.gcd (2 * p - 1) d := by
    have hs0 : (2 * u_c + 1) + (2 * r_c - 1) = 2 * d := by omega
    have hg : Nat.gcd (2 * u_c + 1) (2 * r_c - 1) = Nat.gcd (2 * r_c - 1) d := by
      have h1 : Nat.gcd (2 * u_c + 1) (2 * r_c - 1) = Nat.gcd (2 * r_c - 1) (2 * d) := by
        rw [← hs0, Nat.gcd_comm (2 * u_c + 1) (2 * r_c - 1), Nat.gcd_add_self_right]
      exact h1.trans (h_gcd_drop_two (2 * r_c - 1) d (h_odd_2k_sub1 r_c hrc_pos))
    exact hg.symm.trans h_2uc1_2p1d
  have h_fl_doubled1 :
      Nat.gcd ((2 * u_c + 1) * (2 * u_c + 3)) ((2 * r_c - 1) * (2 * r_c + 1)) =
        Nat.gcd (2 * p - 1) d * Nat.gcd ((2 * r_c - 1) * (2 * r_c + 1)) (d + 1) *
        Nat.gcd (2 * r_c + 1) (d + 2) := by
    have h := h_fl_doubled1_raw.2.1
    rwa [h_2rc_sub1_d] at h
  have h_fl_doubled1_G22 :
      Nat.gcd (Nat.gcd ((2 * u_c + 1) * (2 * u_c + 3)) ((2 * r_c - 1) * (2 * r_c + 1))) G₂₂ =
        Nat.gcd ((2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) *
        Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 2) G₂₂) := by
    have hc := h_fl_doubled1_raw.2.2.2.1
    have hc_01_2 : Nat.Coprime
        (Nat.gcd (2 * r_c - 1) d * Nat.gcd ((2 * r_c - 1) * (2 * r_c + 1)) (d + 1))
        (Nat.gcd (2 * r_c + 1) (d + 2)) :=
      hc.2.2.mul_left hc.2.1
    rw [h_fl_doubled1_raw.2.1,
        h_gcd_mul_left _ _ G₂₂ hc_01_2,
        h_gcd_mul_left _ _ G₂₂ hc.1,
        (hc_d_G22.coprime_dvd_left (Nat.gcd_dvd_right (2 * r_c - 1) d)).gcd_eq_one,
        one_mul, Nat.gcd_assoc, Nat.gcd_assoc]
  have h_fl_doubled2 : 1 ≤ u_c →
      Nat.gcd ((2 * u_c - 1) * (2 * u_c + 1)) ((2 * r_c + 1) * (2 * r_c + 3)) =
        Nat.gcd (2 * p + 1) d * Nat.gcd ((2 * r_c + 1) * (2 * r_c + 3)) (d + 1) *
        Nat.gcd (2 * u_c + 1) (d + 2) ∧
      Nat.gcd (Nat.gcd ((2 * u_c - 1) * (2 * u_c + 1)) ((2 * r_c + 1) * (2 * r_c + 3))) G₂₂' =
        Nat.gcd ((2 * r_c + 1) * (2 * r_c + 3)) (Nat.gcd (d + 1) G₂₂') *
        Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂') := by
    intro huc
    have h_raw := h_part1_doubled r_c u_c d huc h_rc_uc
    have h_dsh := h_dshift_sum r_c u_c d huc h_rc_uc
    have h_1 : Nat.gcd ((2 * u_c - 1) * (2 * u_c + 1)) ((2 * r_c + 1) * (2 * r_c + 3)) =
        Nat.gcd (2 * p + 1) d * Nat.gcd ((2 * r_c + 1) * (2 * r_c + 3)) (d + 1) *
        Nat.gcd (2 * u_c + 1) (d + 2) := by
      rw [Nat.gcd_comm ((2 * u_c - 1) * (2 * u_c + 1)) _, h_raw.2.2.1, h_2rc1_d]
      have hg2 : Nat.gcd (2 * r_c + 3) (d + 2) = Nat.gcd (2 * u_c + 1) (d + 2) := by
        have hs2 : (2 * r_c + 3) + (2 * u_c + 1) = 2 * (d + 2) := by omega
        have h_l : Nat.gcd (2 * r_c + 3) (2 * u_c + 1) = Nat.gcd (2 * r_c + 3) (d + 2) := by
          have h0 : Nat.gcd (2 * r_c + 3) (2 * u_c + 1) = Nat.gcd (2 * r_c + 3) (2 * (d + 2)) := by
            rw [← hs2, Nat.add_comm (2 * r_c + 3) (2 * u_c + 1), Nat.gcd_add_self_right]
          exact h0.trans (h_gcd_drop_two (2 * r_c + 3) (d + 2) (h_odd_2k3 r_c))
        have h_r : Nat.gcd (2 * r_c + 3) (2 * u_c + 1) = Nat.gcd (2 * u_c + 1) (d + 2) := by
          have h0 : Nat.gcd (2 * r_c + 3) (2 * u_c + 1) = Nat.gcd (2 * u_c + 1) (2 * (d + 2)) := by
            rw [← hs2, Nat.gcd_comm (2 * r_c + 3) (2 * u_c + 1), Nat.gcd_add_self_right]
          exact h0.trans (h_gcd_drop_two (2 * u_c + 1) (d + 2) (h_odd_2k1 u_c))
        exact h_l.symm.trans h_r
      rw [hg2]
    have h_2 : Nat.gcd (Nat.gcd ((2 * u_c - 1) * (2 * u_c + 1)) ((2 * r_c + 1) * (2 * r_c + 3))) G₂₂' =
        Nat.gcd ((2 * r_c + 1) * (2 * r_c + 3)) (Nat.gcd (d + 1) G₂₂') *
        Nat.gcd (2 * u_c + 1) (Nat.gcd (d + 2) G₂₂') := by
      have hc := h_raw.2.2.2.1
      have hc_01_2 : Nat.Coprime
          (Nat.gcd (2 * u_c - 1) d * Nat.gcd ((2 * u_c - 1) * (2 * u_c + 1)) (d + 1))
          (Nat.gcd (2 * u_c + 1) (d + 2)) :=
        hc.2.2.mul_left hc.2.1
      have h_mid_eq : Nat.gcd ((2 * u_c - 1) * (2 * u_c + 1)) (d + 1) =
          Nat.gcd ((2 * r_c + 1) * (2 * r_c + 3)) (d + 1) :=
        h_dsh.2.2.2.2.1.symm.trans h_dsh.2.2.2.2.2.1
      rw [Nat.gcd_comm ((2 * u_c - 1) * (2 * u_c + 1)) _, h_raw.2.1,
          h_gcd_mul_left _ _ G₂₂' hc_01_2,
          h_gcd_mul_left _ _ G₂₂' hc.1,
          (hc_d_G22'.coprime_dvd_left (Nat.gcd_dvd_right (2 * u_c - 1) d)).gcd_eq_one,
          one_mul, h_mid_eq, Nat.gcd_assoc, Nat.gcd_assoc]
    exact ⟨h_1, h_2⟩
  -- 3. Six-coprime anti-diagonal (b + 1) and (d + 1) collapse of joint complementary resonant windows
  have h_part3 : Nat.Coprime p 6 → Nat.Coprime q 6 →
      ((Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₁₀) =
          Nat.gcd tbar_a (Nat.gcd (b + 1) (G₀₁ * G₁₀)) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₁₀) =
          Nat.gcd (t_a + 1) (Nat.gcd (b + 1) (G₀₁ * G₁₀)) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₁₀) ∣ Nat.gcd (b + 1) (G₀₁ * G₁₀)) ∧
       (1 ≤ t_a →
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁' * G₁₀') =
          Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁' * G₁₀') =
          Nat.gcd t_a (Nat.gcd (b + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁' * G₁₀') ∣ Nat.gcd (b + 1) (G₀₁' * G₁₀') ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
          Nat.gcd tbar_a (Nat.gcd (b + 1) (G₀₁ * G₁₀)) *
          Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣
          Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀'))) ∧
      ((1 ≤ k_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₁₀) =
          Nat.gcd r_c (Nat.gcd (d + 1) (G₀₁ * G₁₀)) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₁₀) =
          Nat.gcd (u_c + 1) (Nat.gcd (d + 1) (G₀₁ * G₁₀)) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₁₀) ∣ Nat.gcd (d + 1) (G₀₁ * G₁₀)) ∧
       (1 ≤ k_c → 1 ≤ u_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁' * G₁₀') =
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁' * G₁₀') =
          Nat.gcd u_c (Nat.gcd (d + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁' * G₁₀') ∣ Nat.gcd (d + 1) (G₀₁' * G₁₀') ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
          Nat.gcd r_c (Nat.gcd (d + 1) (G₀₁ * G₁₀)) *
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣
          Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀'))) := by
    intro hp6 hq6
    have hp2 : Nat.Coprime p 2 := hp6.coprime_dvd_right ⟨3, rfl⟩
    have hq2 : Nat.Coprime q 2 := hq6.coprime_dvd_right ⟨3, rfl⟩
    have hp3 : Nat.Coprime p 3 := hp6.coprime_dvd_right ⟨2, by ring⟩
    have hq3 : Nat.Coprime q 3 := hq6.coprime_dvd_right ⟨2, by ring⟩
    have hc_p1_p : Nat.Coprime (p - 1) p := by
      have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp_pos
      rw [← hp1]
      exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (p - 1))
    have hc_01_10 : Nat.Coprime G₀₁ G₁₀ :=
      (hc_p1_p.symm.coprime_dvd_left (Nat.gcd_dvd_left p (q + 1))).coprime_dvd_right (Nat.gcd_dvd_left (p - 1) q)
    have h_344 := three_layer_resonant_window_four_layer_global_tot_decomposition_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have h_344_01_10 := h_344.1.2
    clear h_344
    have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have hc_01'_10' : Nat.Coprime G₀₁' G₁₀' := h_346.1.1.2.1
    clear h_346
    have h_352 := three_layer_seven_component_odd_global_ensemble_and_consecutive_triple_absorption_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have hc_anti_cross : Nat.Coprime (G₀₁ * G₁₀) (G₀₁' * G₁₀') :=
      ((h_352.1.2 hp2 hq2).1.2.2.coprime_dvd_left ⟨Nat.gcd (2 * p - 1) (2 * q + 1), rfl⟩).coprime_dvd_right
        ⟨Nat.gcd (2 * p + 1) (2 * q - 1), rfl⟩
    clear h_352
    have h_anti_full := h_357_anti hp2 hq2 hp3 hq3
    have hg01 : Nat.gcd 6 G₀₁ = 1 := h_anti_full.1.2.1
    have hg10 : Nat.gcd 6 G₁₀ = 1 := h_anti_full.1.2.2.2.1
    have h_anti := h_anti_full.2.1
    have h_sh_b := h_shift_sum t_a tbar_a b h_ta_tbar
    have h_sh_d := h_shift_sum u_c r_c d h_uc_rc
    have h_WU_01 : Nat.gcd W_U G₀₁ = Nat.gcd (t_a + 1) G₀₁ := by
      rw [h_344_01_10.1.1.2, hg01, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
    have h_WU_10 : Nat.gcd W_U G₁₀ = Nat.gcd (t_a + 1) G₁₀ := by
      rw [h_344_01_10.1.2.2, hg10, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
    have h_WU_0110 : Nat.gcd W_U (G₀₁ * G₁₀) = Nat.gcd (t_a + 1) (G₀₁ * G₁₀) := by
      rw [h_gcd_mul_right W_U G₀₁ G₁₀ hc_01_10, h_WU_01, h_WU_10,
          ← h_gcd_mul_right (t_a + 1) G₀₁ G₁₀ hc_01_10]
    have h_WUbar_0110 : Nat.gcd W_Ubar (G₀₁ * G₁₀) = Nat.gcd tbar_a (G₀₁ * G₁₀) := by
      rw [h_gcd_mul_right W_Ubar G₀₁ G₁₀ hc_01_10,
          h_anti.1.1, h_anti.1.2.1,
          ← h_gcd_mul_right tbar_a G₀₁ G₁₀ hc_01_10]
    have h_WUUbar_0110_1 :
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₁₀) =
          Nat.gcd tbar_a (Nat.gcd (b + 1) (G₀₁ * G₁₀)) := by
      rw [h_gcd_3 W_U W_Ubar (G₀₁ * G₁₀), h_WU_0110, h_WUbar_0110,
          ← h_gcd_3 (t_a + 1) tbar_a (G₀₁ * G₁₀), h_sh_b.2.1.2, Nat.gcd_assoc]
    have h_WUUbar_0110_2 :
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₁₀) =
          Nat.gcd (t_a + 1) (Nat.gcd (b + 1) (G₀₁ * G₁₀)) := by
      rw [h_gcd_3 W_U W_Ubar (G₀₁ * G₁₀), h_WU_0110, h_WUbar_0110,
          ← h_gcd_3 (t_a + 1) tbar_a (G₀₁ * G₁₀), h_sh_b.2.1.1, Nat.gcd_assoc]
    have h_WUUbar_0110_dvd :
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₁₀) ∣ Nat.gcd (b + 1) (G₀₁ * G₁₀) := by
      rw [h_WUUbar_0110_1]; exact Nat.gcd_dvd_right tbar_a _
    have h_WUUbar_prime : 1 ≤ t_a →
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁' * G₁₀') =
          Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁' * G₁₀') =
          Nat.gcd t_a (Nat.gcd (b + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁' * G₁₀') ∣ Nat.gcd (b + 1) (G₀₁' * G₁₀') ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
          Nat.gcd tbar_a (Nat.gcd (b + 1) (G₀₁ * G₁₀)) *
          Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣
          Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀') := by
      intro hta
      have h_WU_01'10' : Nat.gcd W_U (G₀₁' * G₁₀') = Nat.gcd t_a (G₀₁' * G₁₀') := by
        rw [h_gcd_mul_right W_U G₀₁' G₁₀' hc_01'_10',
            (h_anti.2.2.2 hta).2.2.1, (h_anti.2.2.2 hta).2.2.2,
            ← h_gcd_mul_right t_a G₀₁' G₁₀' hc_01'_10']
      have h_WUbar_01'10' : Nat.gcd W_Ubar (G₀₁' * G₁₀') = Nat.gcd (tbar_a + 1) (G₀₁' * G₁₀') := by
        rw [h_gcd_mul_right W_Ubar G₀₁' G₁₀' hc_01'_10',
            h_anti.1.2.2.1, h_anti.1.2.2.2,
            ← h_gcd_mul_right (tbar_a + 1) G₀₁' G₁₀' hc_01'_10']
      have h1 : Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁' * G₁₀') =
          Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) (G₀₁' * G₁₀')) := by
        rw [h_gcd_3 W_U W_Ubar (G₀₁' * G₁₀'), h_WU_01'10', h_WUbar_01'10',
            ← h_gcd_3 t_a (tbar_a + 1) (G₀₁' * G₁₀'), h_sh_b.2.2.1.2, Nat.gcd_assoc]
      have h2 : Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁' * G₁₀') =
          Nat.gcd t_a (Nat.gcd (b + 1) (G₀₁' * G₁₀')) := by
        rw [h_gcd_3 W_U W_Ubar (G₀₁' * G₁₀'), h_WU_01'10', h_WUbar_01'10',
            ← h_gcd_3 t_a (tbar_a + 1) (G₀₁' * G₁₀'), h_sh_b.2.2.1.1, Nat.gcd_assoc]
      have hd1 : Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁' * G₁₀') ∣ Nat.gcd (b + 1) (G₀₁' * G₁₀') := by
        rw [h1]; exact Nat.gcd_dvd_right (tbar_a + 1) _
      have h_perm : G₀₁ * G₀₁' * G₁₀ * G₁₀' = (G₀₁ * G₁₀) * (G₀₁' * G₁₀') := by ring
      have h_all : Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
          Nat.gcd tbar_a (Nat.gcd (b + 1) (G₀₁ * G₁₀)) *
          Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) (G₀₁' * G₁₀')) := by
        rw [h_perm, h_gcd_mul_right _ (G₀₁ * G₁₀) (G₀₁' * G₁₀') hc_anti_cross,
            h_WUUbar_0110_1, h1]
      have hd_all : Nat.gcd (Nat.gcd W_U W_Ubar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣
          Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀') := by
        rw [h_all, h_perm, h_gcd_mul_right (b + 1) (G₀₁ * G₁₀) (G₀₁' * G₁₀') hc_anti_cross]
        exact Nat.mul_dvd_mul (Nat.gcd_dvd_right tbar_a _) (Nat.gcd_dvd_right (tbar_a + 1) _)
      exact ⟨h1, h2, hd1, h_all, hd_all⟩
    have h_WWWbar_0110 : 1 ≤ k_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₁₀) =
          Nat.gcd r_c (Nat.gcd (d + 1) (G₀₁ * G₁₀)) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₁₀) =
          Nat.gcd (u_c + 1) (Nat.gcd (d + 1) (G₀₁ * G₁₀)) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₁₀) ∣ Nat.gcd (d + 1) (G₀₁ * G₁₀) := by
      intro hkc
      have h_WW_01 : Nat.gcd W_W G₀₁ = Nat.gcd (u_c + 1) G₀₁ := by
        rw [h_344_01_10.2.2.1.1.2, hg01, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
      have h_WW_10 : Nat.gcd W_W G₁₀ = Nat.gcd (u_c + 1) G₁₀ := by
        rw [h_344_01_10.2.2.1.2.2, hg10, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
      have h_WW_0110 : Nat.gcd W_W (G₀₁ * G₁₀) = Nat.gcd (u_c + 1) (G₀₁ * G₁₀) := by
        rw [h_gcd_mul_right W_W G₀₁ G₁₀ hc_01_10, h_WW_01, h_WW_10,
            ← h_gcd_mul_right (u_c + 1) G₀₁ G₁₀ hc_01_10]
      have h_WWbar_0110 : Nat.gcd W_Wbar (G₀₁ * G₁₀) = Nat.gcd r_c (G₀₁ * G₁₀) := by
        rw [h_gcd_mul_right W_Wbar G₀₁ G₁₀ hc_01_10,
            (h_anti.2.1 hkc).1, (h_anti.2.1 hkc).2.1,
            ← h_gcd_mul_right r_c G₀₁ G₁₀ hc_01_10]
      have h1 : Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₁₀) =
          Nat.gcd r_c (Nat.gcd (d + 1) (G₀₁ * G₁₀)) := by
        rw [h_gcd_3 W_W W_Wbar (G₀₁ * G₁₀), h_WW_0110, h_WWbar_0110,
            ← h_gcd_3 (u_c + 1) r_c (G₀₁ * G₁₀), h_sh_d.2.1.2, Nat.gcd_assoc]
      have h2 : Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₁₀) =
          Nat.gcd (u_c + 1) (Nat.gcd (d + 1) (G₀₁ * G₁₀)) := by
        rw [h_gcd_3 W_W W_Wbar (G₀₁ * G₁₀), h_WW_0110, h_WWbar_0110,
            ← h_gcd_3 (u_c + 1) r_c (G₀₁ * G₁₀), h_sh_d.2.1.1, Nat.gcd_assoc]
      have hd1 : Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₁₀) ∣ Nat.gcd (d + 1) (G₀₁ * G₁₀) := by
        rw [h1]; exact Nat.gcd_dvd_right r_c _
      exact ⟨h1, h2, hd1⟩
    have h_WWWbar_prime : 1 ≤ k_c → 1 ≤ u_c →
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁' * G₁₀') =
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁' * G₁₀') =
          Nat.gcd u_c (Nat.gcd (d + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁' * G₁₀') ∣ Nat.gcd (d + 1) (G₀₁' * G₁₀') ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
          Nat.gcd r_c (Nat.gcd (d + 1) (G₀₁ * G₁₀)) *
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) (G₀₁' * G₁₀')) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣
          Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀') := by
      intro hkc huc
      have h_WW_01'10' : Nat.gcd W_W (G₀₁' * G₁₀') = Nat.gcd u_c (G₀₁' * G₁₀') := by
        rw [h_gcd_mul_right W_W G₀₁' G₁₀' hc_01'_10',
            (h_anti.2.2.1 huc).2.2.1, (h_anti.2.2.1 huc).2.2.2,
            ← h_gcd_mul_right u_c G₀₁' G₁₀' hc_01'_10']
      have h_WWbar_01'10' : Nat.gcd W_Wbar (G₀₁' * G₁₀') = Nat.gcd (r_c + 1) (G₀₁' * G₁₀') := by
        rw [h_gcd_mul_right W_Wbar G₀₁' G₁₀' hc_01'_10',
            (h_anti.2.1 hkc).2.2.1, (h_anti.2.1 hkc).2.2.2,
            ← h_gcd_mul_right (r_c + 1) G₀₁' G₁₀' hc_01'_10']
      have h1 : Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁' * G₁₀') =
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) (G₀₁' * G₁₀')) := by
        rw [h_gcd_3 W_W W_Wbar (G₀₁' * G₁₀'), h_WW_01'10', h_WWbar_01'10',
            ← h_gcd_3 u_c (r_c + 1) (G₀₁' * G₁₀'), h_sh_d.2.2.1.2, Nat.gcd_assoc]
      have h2 : Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁' * G₁₀') =
          Nat.gcd u_c (Nat.gcd (d + 1) (G₀₁' * G₁₀')) := by
        rw [h_gcd_3 W_W W_Wbar (G₀₁' * G₁₀'), h_WW_01'10', h_WWbar_01'10',
            ← h_gcd_3 u_c (r_c + 1) (G₀₁' * G₁₀'), h_sh_d.2.2.1.1, Nat.gcd_assoc]
      have hd1 : Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁' * G₁₀') ∣ Nat.gcd (d + 1) (G₀₁' * G₁₀') := by
        rw [h1]; exact Nat.gcd_dvd_right (r_c + 1) _
      have h_perm : G₀₁ * G₀₁' * G₁₀ * G₁₀' = (G₀₁ * G₁₀) * (G₀₁' * G₁₀') := by ring
      have h_all : Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') =
          Nat.gcd r_c (Nat.gcd (d + 1) (G₀₁ * G₁₀)) *
          Nat.gcd (r_c + 1) (Nat.gcd (d + 1) (G₀₁' * G₁₀')) := by
        rw [h_perm, h_gcd_mul_right _ (G₀₁ * G₁₀) (G₀₁' * G₁₀') hc_anti_cross,
            (h_WWWbar_0110 hkc).1, h1]
      have hd_all : Nat.gcd (Nat.gcd W_W W_Wbar) (G₀₁ * G₀₁' * G₁₀ * G₁₀') ∣
          Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀') := by
        rw [h_all, h_perm, h_gcd_mul_right (d + 1) (G₀₁ * G₁₀) (G₀₁' * G₁₀') hc_anti_cross]
        exact Nat.mul_dvd_mul (Nat.gcd_dvd_right r_c _) (Nat.gcd_dvd_right (r_c + 1) _)
      exact ⟨h1, h2, hd1, h_all, hd_all⟩
    exact ⟨⟨⟨h_WUUbar_0110_1, h_WUUbar_0110_2, h_WUUbar_0110_dvd⟩, h_WUUbar_prime⟩,
           ⟨h_WWWbar_0110, h_WWWbar_prime⟩⟩
  exact ⟨⟨⟨h_part1_consec, h_part1_doubled⟩,
          ⟨⟨⟨h_pr_consec, h_pr_doubled1, h_pr_doubled1_G22⟩, h_pr_doubled2⟩,
           ⟨⟨h_fl_consec, h_fl_doubled1, h_fl_doubled1_G22⟩, h_fl_doubled2⟩⟩⟩,
         h_part3⟩

/-- **Three-Layer Form II Reflection Principle and Shifted Divisor ($b + 1, d + 1$) Resonant-Window
Invariance Theorem (Theorem 360)**:
Given consecutive convergent denominators $Q_2 \le Q_3$ with $P_3 Q_2 - Q_3 P_2 = 1$,
$\alpha \in [P_2/Q_2, P_2/Q_2 + 1/(Q_2 Q_3))$, and $p < Q_3$ with $Q_2 \nmid p$,
$p = a b$, and $q = \lfloor \alpha p \rfloor = c d$:
1. **Universal Form II Reflection Principle under $X + Y = N$**:
   For any $X, Y, N \in \mathbb{N}$ with $1 \le X$, $1 \le Y$, and $X + Y = N$:
   - $(2X - 1) + (2Y + 1) = 2N$ and $(2X + 1) + (2Y - 1) = 2N$,
   - $\gcd(X, Y) = \gcd(X, N) = \gcd(Y, N)$,
   - $\gcd(2X - 1, 2Y + 1) = \gcd(2X - 1, N) = \gcd(2Y + 1, N)$,
   - $\gcd(2X + 1, 2Y - 1) = \gcd(2X + 1, N) = \gcd(2Y - 1, N)$,
   - $\gcd(X(2X - 1)(2X + 1), N) = \gcd(Y(2Y - 1)(2Y + 1), N)
     = \gcd(X, Y) \cdot \gcd(2X - 1, 2Y + 1) \cdot \gcd(2X + 1, 2Y - 1) \mid N$.
2. **Unconditional Shifted Divisor ($b + 1$ and $d + 1$) Form II Reflection and $(G_{22}, G_{22}')$
   Resonant-Window Invariance**:
   - Primal shifted Form II reflections at $b + 1$:
     - Unconditionally (for $X = t_a + 1, Y = \bar{t}_a$, $X + Y = b + 1$):
       $$\gcd((t_a + 1)(2t_a + 1)(2t_a + 3), b + 1) = \gcd(\bar{t}_a(2\bar{t}_a - 1)(2\bar{t}_a + 1), b + 1)
         = \gcd(t_a + 1, \bar{t}_a) \cdot \gcd(2t_a + 1, 2\bar{t}_a + 1) \cdot \gcd(2t_a + 3, 2\bar{t}_a - 1),$$
       and on $G_{22}$:
       $$\gcd(W_U, \gcd(b + 1, G_{22})) = \gcd(W_{\bar{U}}, \gcd(b + 1, G_{22}))
         = \gcd(\gcd(W_U, W_{\bar{U}}), \gcd(b + 1, G_{22}))
         = \gcd(\bar{t}_a(2\bar{t}_a - 1)(2\bar{t}_a + 1), \gcd(b + 1, G_{22})).$$
     - Under $1 \le t_a$ (for $X' = t_a, Y' = \bar{t}_a + 1$, $X' + Y' = b + 1$):
       $$\gcd(t_a(2t_a - 1)(2t_a + 1), b + 1) = \gcd((\bar{t}_a + 1)(2\bar{t}_a + 1)(2\bar{t}_a + 3), b + 1)
         = \gcd(t_a, \bar{t}_a + 1) \cdot \gcd(2t_a - 1, 2\bar{t}_a + 3) \cdot \gcd(2t_a + 1, 2\bar{t}_a + 1),$$
       and on $G_{22}'$ and $G_{22} G_{22}'$:
       $$\gcd(W_U, \gcd(b + 1, G_{22}')) = \gcd(W_{\bar{U}}, \gcd(b + 1, G_{22}'))
         = \gcd(\gcd(W_U, W_{\bar{U}}), \gcd(b + 1, G_{22}'))
         = \gcd(t_a(2t_a - 1)(2t_a + 1), \gcd(b + 1, G_{22}')),$$
       $$\gcd(W_U, \gcd(b + 1, G_{22} G_{22}')) = \gcd(W_{\bar{U}}, \gcd(b + 1, G_{22} G_{22}'))
         = \gcd(\gcd(W_U, W_{\bar{U}}), \gcd(b + 1, G_{22} G_{22}')).$$
   - And the exact floor duals for $W_W$ and $W_{\bar{W}}$ modulo $d + 1$ across $G_{22}$, $G_{22}'$,
     and $G_{22} G_{22}'$.
3. **Six-Coprime Off-Origin 6-Component ($G_{01} G_{01}' G_{10} G_{10}' G_{22} G_{22}'$) Shifted Divisor
   ($b + 1$ and $d + 1$) Window Invariance**:
   Under $\gcd(p, 6) = 1$ and $\gcd(q, 6) = 1$:
   - On $G_{01} G_{10} G_{22}$:
     $$\gcd(W_U, \gcd(b + 1, G_{01} G_{10} G_{22})) = \gcd(W_{\bar{U}}, \gcd(b + 1, G_{01} G_{10} G_{22}))
       = \gcd(\gcd(W_U, W_{\bar{U}}), \gcd(b + 1, G_{01} G_{10} G_{22})),$$
   - Under $1 \le t_a$, on $G_{01}' G_{10}' G_{22}'$ and on all 6 off-origin components
     $G_{01} G_{01}' G_{10} G_{10}' G_{22} G_{22}'$:
     $$\gcd(W_U, \gcd(b + 1, G_{01}' G_{10}' G_{22}')) = \gcd(W_{\bar{U}}, \gcd(b + 1, G_{01}' G_{10}' G_{22}'))
       = \gcd(\gcd(W_U, W_{\bar{U}}), \gcd(b + 1, G_{01}' G_{10}' G_{22}')),$$
     $$\gcd(W_U, \gcd(b + 1, G_{01} G_{01}' G_{10} G_{10}' G_{22} G_{22}'))
       = \gcd(W_{\bar{U}}, \gcd(b + 1, G_{01} G_{01}' G_{10} G_{10}' G_{22} G_{22}'))
       = \gcd(\gcd(W_U, W_{\bar{U}}), \gcd(b + 1, G_{01} G_{01}' G_{10} G_{10}' G_{22} G_{22}')),$$
   - And the exact floor duals for $W_W$ and $W_{\bar{W}}$ modulo $d + 1$. -/
theorem three_layer_form_two_reflection_and_shifted_divisor_window_invariance_of_lt_Q₃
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
    -- 1. Universal Form II reflection principle under X + Y = N
    ((∀ X Y N : ℕ, 1 ≤ X → 1 ≤ Y → X + Y = N →
        ((2 * X - 1) + (2 * Y + 1) = 2 * N ∧ (2 * X + 1) + (2 * Y - 1) = 2 * N) ∧
        (Nat.gcd X Y = Nat.gcd X N ∧ Nat.gcd X Y = Nat.gcd Y N) ∧
        (Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * X - 1) N ∧
         Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * Y + 1) N) ∧
        (Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * X + 1) N ∧
         Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * Y - 1) N) ∧
        (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) N =
           Nat.gcd X Y * Nat.gcd (2 * X - 1) (2 * Y + 1) * Nat.gcd (2 * X + 1) (2 * Y - 1) ∧
         Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) N =
           Nat.gcd X Y * Nat.gcd (2 * X - 1) (2 * Y + 1) * Nat.gcd (2 * X + 1) (2 * Y - 1) ∧
         Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) N =
           Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) N)) ∧
     -- 2. Unconditional shifted divisor (b + 1 and d + 1) Form II reflection and (G₂₂, G₂₂') window invariance
     ((((Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (b + 1) =
           Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (b + 1) ∧
         Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (b + 1) =
           Nat.gcd (t_a + 1) tbar_a * Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1) *
           Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) ∧
        (Nat.gcd W_U (Nat.gcd (b + 1) G₂₂) =
           Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) ∧
         Nat.gcd W_Ubar (Nat.gcd (b + 1) G₂₂) =
           Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) ∧
         Nat.gcd W_U (Nat.gcd (b + 1) G₂₂) = Nat.gcd W_Ubar (Nat.gcd (b + 1) G₂₂) ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G₂₂) =
           Nat.gcd W_U (Nat.gcd (b + 1) G₂₂))) ∧
       (1 ≤ t_a →
        (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (b + 1) =
           Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) (b + 1) ∧
         Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (b + 1) =
           Nat.gcd t_a (tbar_a + 1) * Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3) *
           Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) ∧
        (Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') =
           Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂') ∧
         Nat.gcd W_Ubar (Nat.gcd (b + 1) G₂₂') =
           Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂') ∧
         Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') = Nat.gcd W_Ubar (Nat.gcd (b + 1) G₂₂') ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G₂₂') =
           Nat.gcd W_U (Nat.gcd (b + 1) G₂₂')) ∧
        (Nat.gcd W_U (Nat.gcd (b + 1) (G₂₂ * G₂₂')) =
           Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₂₂ * G₂₂')) ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₂₂ * G₂₂')) =
           Nat.gcd W_U (Nat.gcd (b + 1) (G₂₂ * G₂₂'))))) ∧
      (((Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (d + 1) =
           Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (d + 1) ∧
         Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (d + 1) =
           Nat.gcd (u_c + 1) r_c * Nat.gcd (2 * u_c + 1) (2 * r_c + 1) *
           Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) ∧
        (1 ≤ k_c →
         Nat.gcd W_W (Nat.gcd (d + 1) G₂₂) =
           Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) ∧
         Nat.gcd W_Wbar (Nat.gcd (d + 1) G₂₂) =
           Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) ∧
         Nat.gcd W_W (Nat.gcd (d + 1) G₂₂) = Nat.gcd W_Wbar (Nat.gcd (d + 1) G₂₂) ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G₂₂) =
           Nat.gcd W_W (Nat.gcd (d + 1) G₂₂))) ∧
       (1 ≤ u_c →
        (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (d + 1) =
           Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) (d + 1) ∧
         Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (d + 1) =
           Nat.gcd u_c (r_c + 1) * Nat.gcd (2 * u_c - 1) (2 * r_c + 3) *
           Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) ∧
        (1 ≤ k_c →
         (Nat.gcd W_W (Nat.gcd (d + 1) G₂₂') =
            Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂') ∧
          Nat.gcd W_Wbar (Nat.gcd (d + 1) G₂₂') =
            Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂') ∧
          Nat.gcd W_W (Nat.gcd (d + 1) G₂₂') = Nat.gcd W_Wbar (Nat.gcd (d + 1) G₂₂') ∧
          Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G₂₂') =
            Nat.gcd W_W (Nat.gcd (d + 1) G₂₂')) ∧
         (Nat.gcd W_W (Nat.gcd (d + 1) (G₂₂ * G₂₂')) =
            Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₂₂ * G₂₂')) ∧
          Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₂₂ * G₂₂')) =
            Nat.gcd W_W (Nat.gcd (d + 1) (G₂₂ * G₂₂')))))))) ∧
    -- 3. Six-coprime off-origin 6-component (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') shifted divisor window invariance
    (Nat.Coprime p 6 → Nat.Coprime q 6 →
      ((Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁ * G₁₀ * G₂₂)) =
          Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₁ * G₁₀ * G₂₂)) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₁ * G₁₀ * G₂₂)) =
          Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁ * G₁₀ * G₂₂))) ∧
       (1 ≤ t_a →
        (Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁' * G₁₀' * G₂₂')) =
           Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₁' * G₁₀' * G₂₂')) ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₁' * G₁₀' * G₂₂')) =
           Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁' * G₁₀' * G₂₂'))) ∧
        (Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) =
           Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) =
           Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂'))))) ∧
      ((1 ≤ k_c →
        Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁ * G₁₀ * G₂₂)) =
          Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₁ * G₁₀ * G₂₂)) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₁ * G₁₀ * G₂₂)) =
          Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁ * G₁₀ * G₂₂))) ∧
       (1 ≤ k_c → 1 ≤ u_c →
        (Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁' * G₁₀' * G₂₂')) =
           Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₁' * G₁₀' * G₂₂')) ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₁' * G₁₀' * G₂₂')) =
           Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁' * G₁₀' * G₂₂'))) ∧
        (Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) =
           Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) =
           Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')))))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₁ G₁₀ G₂₂ G₀₁' G₁₀' G₂₂'
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_diag.1.1.1
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  have hrc_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_uc_rc : u_c + r_c = d := (Nat.add_comm u_c r_c).trans h_rc_uc
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formII := h_317.1.2.2
  clear h_317
  have h_344 := three_layer_resonant_window_four_layer_global_tot_decomposition_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_344_22 := h_344.1.1.2
  have h_344_01_10 := h_344.1.2
  clear h_344
  have h_345 := three_layer_complementary_global_cross_domain_decomposition_and_divisor_tot_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_345_22' := h_345.1.1
  clear h_345
  have h_349 := three_layer_seven_component_global_grid_and_cross_quartet_intersection_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_22_22' : Nat.Coprime G₂₂ G₂₂' := h_349.1.1.1.2.2.2.2
  clear h_349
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
  have h_odd_2k1 : ∀ k : ℕ, Nat.Coprime (2 * k + 1) 2 := by
    intro k
    have h1 : Nat.Coprime 1 2 := Nat.coprime_one_left 2
    rwa [show 2 * k + 1 = 1 + k * 2 by ring, Nat.coprime_add_mul_right_left]
  have h_odd_2k_sub1 : ∀ k : ℕ, 1 ≤ k → Nat.Coprime (2 * k - 1) 2 := by
    intro k hk
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega]
    exact h_odd_2k1 (k - 1)
  have h_inv_of_gcd_eq : ∀ W₁ W₂ A B M G : ℕ,
      Nat.gcd W₁ G = Nat.gcd A G →
      Nat.gcd W₂ G = Nat.gcd B G →
      Nat.gcd A M = Nat.gcd B M →
      Nat.gcd W₁ (Nat.gcd M G) = Nat.gcd B (Nat.gcd M G) ∧
      Nat.gcd W₂ (Nat.gcd M G) = Nat.gcd B (Nat.gcd M G) ∧
      Nat.gcd W₁ (Nat.gcd M G) = Nat.gcd W₂ (Nat.gcd M G) ∧
      Nat.gcd (Nat.gcd W₁ W₂) (Nat.gcd M G) = Nat.gcd W₁ (Nat.gcd M G) := by
    intro W₁ W₂ A B M G hW₁ hW₂ hAB
    have h1 : Nat.gcd W₁ (Nat.gcd M G) = Nat.gcd B (Nat.gcd M G) := by
      rw [Nat.gcd_comm M G, ← Nat.gcd_assoc, hW₁, Nat.gcd_assoc A G M,
          Nat.gcd_comm G M, ← Nat.gcd_assoc A M G, hAB, Nat.gcd_assoc]
    have h2 : Nat.gcd W₂ (Nat.gcd M G) = Nat.gcd B (Nat.gcd M G) := by
      rw [Nat.gcd_comm M G, ← Nat.gcd_assoc, hW₂, Nat.gcd_assoc, Nat.gcd_comm G M]
    have h12 : Nat.gcd W₁ (Nat.gcd M G) = Nat.gcd W₂ (Nat.gcd M G) := h1.trans h2.symm
    have h_joint : Nat.gcd (Nat.gcd W₁ W₂) (Nat.gcd M G) = Nat.gcd W₁ (Nat.gcd M G) := by
      rw [h_gcd_3 W₁ W₂ (Nat.gcd M G), ← h12, Nat.gcd_self]
    exact ⟨h1, h2, h12, h_joint⟩
  have h_inv_mul : ∀ W₁ W₂ M G₁ G₂ : ℕ,
      Nat.Coprime G₁ G₂ →
      Nat.gcd W₁ (Nat.gcd M G₁) = Nat.gcd W₂ (Nat.gcd M G₁) →
      Nat.gcd W₁ (Nat.gcd M G₂) = Nat.gcd W₂ (Nat.gcd M G₂) →
      Nat.gcd W₁ (Nat.gcd M (G₁ * G₂)) = Nat.gcd W₂ (Nat.gcd M (G₁ * G₂)) ∧
      Nat.gcd (Nat.gcd W₁ W₂) (Nat.gcd M (G₁ * G₂)) = Nat.gcd W₁ (Nat.gcd M (G₁ * G₂)) := by
    intro W₁ W₂ M G₁ G₂ hcop h1 h2
    have hcop_M : Nat.Coprime (Nat.gcd M G₁) (Nat.gcd M G₂) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right M G₁)).coprime_dvd_right (Nat.gcd_dvd_right M G₂)
    have h_eq : Nat.gcd W₁ (Nat.gcd M (G₁ * G₂)) = Nat.gcd W₂ (Nat.gcd M (G₁ * G₂)) := by
      rw [h_gcd_mul_right M G₁ G₂ hcop,
          h_gcd_mul_right W₁ (Nat.gcd M G₁) (Nat.gcd M G₂) hcop_M,
          h_gcd_mul_right W₂ (Nat.gcd M G₁) (Nat.gcd M G₂) hcop_M,
          h1, h2]
    have h_joint : Nat.gcd (Nat.gcd W₁ W₂) (Nat.gcd M (G₁ * G₂)) = Nat.gcd W₁ (Nat.gcd M (G₁ * G₂)) := by
      rw [h_gcd_3 W₁ W₂ (Nat.gcd M (G₁ * G₂)), ← h_eq, Nat.gcd_self]
    exact ⟨h_eq, h_joint⟩
  -- 1. Universal Form II reflection principle under X + Y = N
  have h_part1 : ∀ X Y N : ℕ, 1 ≤ X → 1 ≤ Y → X + Y = N →
      ((2 * X - 1) + (2 * Y + 1) = 2 * N ∧ (2 * X + 1) + (2 * Y - 1) = 2 * N) ∧
      (Nat.gcd X Y = Nat.gcd X N ∧ Nat.gcd X Y = Nat.gcd Y N) ∧
      (Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * X - 1) N ∧
       Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * Y + 1) N) ∧
      (Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * X + 1) N ∧
       Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * Y - 1) N) ∧
      (Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) N =
         Nat.gcd X Y * Nat.gcd (2 * X - 1) (2 * Y + 1) * Nat.gcd (2 * X + 1) (2 * Y - 1) ∧
       Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) N =
         Nat.gcd X Y * Nat.gcd (2 * X - 1) (2 * Y + 1) * Nat.gcd (2 * X + 1) (2 * Y - 1) ∧
       Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) N =
         Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) N) := by
    intro X Y N hX hY hXY
    have hs1 : (2 * X - 1) + (2 * Y + 1) = 2 * N := by omega
    have hs2 : (2 * X + 1) + (2 * Y - 1) = 2 * N := by omega
    have hg0_X : Nat.gcd X Y = Nat.gcd X N := by
      rw [← hXY, Nat.add_comm X Y, Nat.gcd_add_self_right]
    have hg0_Y : Nat.gcd X Y = Nat.gcd Y N := by
      rw [← hXY, Nat.gcd_comm X Y, Nat.gcd_add_self_right]
    have hg1_X : Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * X - 1) N := by
      have h : Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * X - 1) (2 * N) := by
        rw [← hs1, Nat.add_comm (2 * X - 1) (2 * Y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * X - 1) N (h_odd_2k_sub1 X hX))
    have hg1_Y : Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * Y + 1) N := by
      have h : Nat.gcd (2 * X - 1) (2 * Y + 1) = Nat.gcd (2 * Y + 1) (2 * N) := by
        rw [← hs1, Nat.gcd_comm (2 * X - 1) (2 * Y + 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * Y + 1) N (h_odd_2k1 Y))
    have hg2_X : Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * X + 1) N := by
      have h : Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * X + 1) (2 * N) := by
        rw [← hs2, Nat.add_comm (2 * X + 1) (2 * Y - 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * X + 1) N (h_odd_2k1 X))
    have hg2_Y : Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * Y - 1) N := by
      have h : Nat.gcd (2 * X + 1) (2 * Y - 1) = Nat.gcd (2 * Y - 1) (2 * N) := by
        rw [← hs2, Nat.gcd_comm (2 * X + 1) (2 * Y - 1), Nat.gcd_add_self_right]
      exact h.trans (h_gcd_drop_two (2 * Y - 1) N (h_odd_2k_sub1 Y hY))
    have hF_X : Nat.gcd (X * (2 * X - 1) * (2 * X + 1)) N =
        Nat.gcd X Y * Nat.gcd (2 * X - 1) (2 * Y + 1) * Nat.gcd (2 * X + 1) (2 * Y - 1) := by
      rw [(h_formII X N hX).1, ← hg0_X, ← hg1_X, ← hg2_X]
    have hF_Y : Nat.gcd (Y * (2 * Y - 1) * (2 * Y + 1)) N =
        Nat.gcd X Y * Nat.gcd (2 * X - 1) (2 * Y + 1) * Nat.gcd (2 * X + 1) (2 * Y - 1) := by
      rw [(h_formII Y N hY).1, ← hg0_Y, ← hg2_Y, ← hg1_Y]
      ring
    exact ⟨⟨hs1, hs2⟩, ⟨hg0_X, hg0_Y⟩, ⟨hg1_X, hg1_Y⟩, ⟨hg2_X, hg2_Y⟩, ⟨hF_X, hF_Y, hF_X.trans hF_Y.symm⟩⟩
  -- 2. Unconditional shifted divisor (b + 1 and d + 1) Form II reflection and (G₂₂, G₂₂') window invariance
  have h_pr_b1_G22 :
      (Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (b + 1) =
         Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (b + 1) ∧
       Nat.gcd ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3)) (b + 1) =
         Nat.gcd (t_a + 1) tbar_a * Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1) *
         Nat.gcd (2 * t_a + 3) (2 * tbar_a - 1)) ∧
      (Nat.gcd W_U (Nat.gcd (b + 1) G₂₂) =
         Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) ∧
       Nat.gcd W_Ubar (Nat.gcd (b + 1) G₂₂) =
         Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) ∧
       Nat.gcd W_U (Nat.gcd (b + 1) G₂₂) = Nat.gcd W_Ubar (Nat.gcd (b + 1) G₂₂) ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G₂₂) =
         Nat.gcd W_U (Nat.gcd (b + 1) G₂₂)) := by
    have h_ref := h_part1 (t_a + 1) tbar_a (b + 1) (Nat.succ_pos t_a) htbar_pos (by omega)
    rw [show 2 * (t_a + 1) - 1 = 2 * t_a + 1 by omega,
        show 2 * (t_a + 1) + 1 = 2 * t_a + 3 by ring] at h_ref
    have h_inv := h_inv_of_gcd_eq W_U W_Ubar
      ((t_a + 1) * (2 * t_a + 1) * (2 * t_a + 3))
      (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1))
      (b + 1) G₂₂ h_344_22.1.1 h_344_22.2.1.1 h_ref.2.2.2.2.2.2
    exact ⟨⟨h_ref.2.2.2.2.2.2, h_ref.2.2.2.2.1⟩, h_inv⟩
  have h_pr_b1_G22' : 1 ≤ t_a →
      (Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (b + 1) =
         Nat.gcd ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3)) (b + 1) ∧
       Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (b + 1) =
         Nat.gcd t_a (tbar_a + 1) * Nat.gcd (2 * t_a - 1) (2 * tbar_a + 3) *
         Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) ∧
      (Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') =
         Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂') ∧
       Nat.gcd W_Ubar (Nat.gcd (b + 1) G₂₂') =
         Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂') ∧
       Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') = Nat.gcd W_Ubar (Nat.gcd (b + 1) G₂₂') ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G₂₂') =
         Nat.gcd W_U (Nat.gcd (b + 1) G₂₂')) ∧
      (Nat.gcd W_U (Nat.gcd (b + 1) (G₂₂ * G₂₂')) =
         Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₂₂ * G₂₂')) ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₂₂ * G₂₂')) =
         Nat.gcd W_U (Nat.gcd (b + 1) (G₂₂ * G₂₂'))) := by
    intro hta
    have h_ref := h_part1 t_a (tbar_a + 1) (b + 1) hta (Nat.succ_pos tbar_a) (by omega)
    rw [show 2 * (tbar_a + 1) - 1 = 2 * tbar_a + 1 by omega,
        show 2 * (tbar_a + 1) + 1 = 2 * tbar_a + 3 by ring] at h_ref
    have h_inv_symm := h_inv_of_gcd_eq W_Ubar W_U
      ((tbar_a + 1) * (2 * tbar_a + 1) * (2 * tbar_a + 3))
      (t_a * (2 * t_a - 1) * (2 * t_a + 1))
      (b + 1) G₂₂' h_345_22'.1.1 (h_345_22'.2.2.2 hta).1 h_ref.2.2.2.2.2.2.symm
    have h_inv :
        Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') =
          Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂') ∧
        Nat.gcd W_Ubar (Nat.gcd (b + 1) G₂₂') =
          Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂') ∧
        Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') = Nat.gcd W_Ubar (Nat.gcd (b + 1) G₂₂') ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G₂₂') =
          Nat.gcd W_U (Nat.gcd (b + 1) G₂₂') := by
      refine ⟨h_inv_symm.2.1, h_inv_symm.1, h_inv_symm.2.2.1.symm, ?_⟩
      rw [Nat.gcd_comm W_U W_Ubar, h_inv_symm.2.2.2, h_inv_symm.2.2.1]
    have h_prod := h_inv_mul W_U W_Ubar (b + 1) G₂₂ G₂₂' hc_22_22' h_pr_b1_G22.2.2.2.1 h_inv.2.2.1
    exact ⟨⟨h_ref.2.2.2.2.2.2, h_ref.2.2.2.2.1⟩, h_inv, h_prod⟩
  have h_fl_d1_G22 :
      (Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (d + 1) =
         Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (d + 1) ∧
       Nat.gcd ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3)) (d + 1) =
         Nat.gcd (u_c + 1) r_c * Nat.gcd (2 * u_c + 1) (2 * r_c + 1) *
         Nat.gcd (2 * u_c + 3) (2 * r_c - 1)) ∧
      (1 ≤ k_c →
       Nat.gcd W_W (Nat.gcd (d + 1) G₂₂) =
         Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) ∧
       Nat.gcd W_Wbar (Nat.gcd (d + 1) G₂₂) =
         Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) ∧
       Nat.gcd W_W (Nat.gcd (d + 1) G₂₂) = Nat.gcd W_Wbar (Nat.gcd (d + 1) G₂₂) ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G₂₂) =
         Nat.gcd W_W (Nat.gcd (d + 1) G₂₂)) := by
    have h_ref := h_part1 (u_c + 1) r_c (d + 1) (Nat.succ_pos u_c) hrc_pos (by omega)
    rw [show 2 * (u_c + 1) - 1 = 2 * u_c + 1 by omega,
        show 2 * (u_c + 1) + 1 = 2 * u_c + 3 by ring] at h_ref
    refine ⟨⟨h_ref.2.2.2.2.2.2, h_ref.2.2.2.2.1⟩, fun hkc => ?_⟩
    exact h_inv_of_gcd_eq W_W W_Wbar
      ((u_c + 1) * (2 * u_c + 1) * (2 * u_c + 3))
      (r_c * (2 * r_c - 1) * (2 * r_c + 1))
      (d + 1) G₂₂ h_344_22.2.2.1.1 (h_344_22.2.2.2 hkc).1 h_ref.2.2.2.2.2.2
  have h_fl_d1_G22' : 1 ≤ u_c →
      (Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (d + 1) =
         Nat.gcd ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3)) (d + 1) ∧
       Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (d + 1) =
         Nat.gcd u_c (r_c + 1) * Nat.gcd (2 * u_c - 1) (2 * r_c + 3) *
         Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) ∧
      (1 ≤ k_c →
       (Nat.gcd W_W (Nat.gcd (d + 1) G₂₂') =
          Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂') ∧
        Nat.gcd W_Wbar (Nat.gcd (d + 1) G₂₂') =
          Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂') ∧
        Nat.gcd W_W (Nat.gcd (d + 1) G₂₂') = Nat.gcd W_Wbar (Nat.gcd (d + 1) G₂₂') ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G₂₂') =
          Nat.gcd W_W (Nat.gcd (d + 1) G₂₂')) ∧
       (Nat.gcd W_W (Nat.gcd (d + 1) (G₂₂ * G₂₂')) =
          Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₂₂ * G₂₂')) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₂₂ * G₂₂')) =
          Nat.gcd W_W (Nat.gcd (d + 1) (G₂₂ * G₂₂')))) := by
    intro huc
    have h_ref := h_part1 u_c (r_c + 1) (d + 1) huc (Nat.succ_pos r_c) (by omega)
    rw [show 2 * (r_c + 1) - 1 = 2 * r_c + 1 by omega,
        show 2 * (r_c + 1) + 1 = 2 * r_c + 3 by ring] at h_ref
    refine ⟨⟨h_ref.2.2.2.2.2.2, h_ref.2.2.2.2.1⟩, fun hkc => ?_⟩
    have h_inv_symm := h_inv_of_gcd_eq W_Wbar W_W
      ((r_c + 1) * (2 * r_c + 1) * (2 * r_c + 3))
      (u_c * (2 * u_c - 1) * (2 * u_c + 1))
      (d + 1) G₂₂' (h_345_22'.2.1 hkc).1 (h_345_22'.2.2.1 huc).1 h_ref.2.2.2.2.2.2.symm
    have h_inv :
        Nat.gcd W_W (Nat.gcd (d + 1) G₂₂') =
          Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂') ∧
        Nat.gcd W_Wbar (Nat.gcd (d + 1) G₂₂') =
          Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂') ∧
        Nat.gcd W_W (Nat.gcd (d + 1) G₂₂') = Nat.gcd W_Wbar (Nat.gcd (d + 1) G₂₂') ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G₂₂') =
          Nat.gcd W_W (Nat.gcd (d + 1) G₂₂') := by
      refine ⟨h_inv_symm.2.1, h_inv_symm.1, h_inv_symm.2.2.1.symm, ?_⟩
      rw [Nat.gcd_comm W_W W_Wbar, h_inv_symm.2.2.2, h_inv_symm.2.2.1]
    have h_prod := h_inv_mul W_W W_Wbar (d + 1) G₂₂ G₂₂' hc_22_22' (h_fl_d1_G22.2 hkc).2.2.1 h_inv.2.2.1
    exact ⟨h_inv, h_prod⟩
  -- 3. Six-coprime off-origin 6-component shifted divisor window invariance
  have h_part3 : Nat.Coprime p 6 → Nat.Coprime q 6 →
      ((Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁ * G₁₀ * G₂₂)) =
          Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₁ * G₁₀ * G₂₂)) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₁ * G₁₀ * G₂₂)) =
          Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁ * G₁₀ * G₂₂))) ∧
       (1 ≤ t_a →
        (Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁' * G₁₀' * G₂₂')) =
           Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₁' * G₁₀' * G₂₂')) ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₁' * G₁₀' * G₂₂')) =
           Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁' * G₁₀' * G₂₂'))) ∧
        (Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) =
           Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) =
           Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂'))))) ∧
      ((1 ≤ k_c →
        Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁ * G₁₀ * G₂₂)) =
          Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₁ * G₁₀ * G₂₂)) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₁ * G₁₀ * G₂₂)) =
          Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁ * G₁₀ * G₂₂))) ∧
       (1 ≤ k_c → 1 ≤ u_c →
        (Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁' * G₁₀' * G₂₂')) =
           Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₁' * G₁₀' * G₂₂')) ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₁' * G₁₀' * G₂₂')) =
           Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁' * G₁₀' * G₂₂'))) ∧
        (Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) =
           Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) =
           Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂'))))) := by
    intro hp6 hq6
    have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
    have hp2 : Nat.Coprime p 2 := hp6.coprime_dvd_right ⟨3, rfl⟩
    have hq2 : Nat.Coprime q 2 := hq6.coprime_dvd_right ⟨3, rfl⟩
    have hp3 : Nat.Coprime p 3 := hp6.coprime_dvd_right ⟨2, by ring⟩
    have hq3 : Nat.Coprime q 3 := hq6.coprime_dvd_right ⟨2, by ring⟩
    have hc_p1_p : Nat.Coprime (p - 1) p := by
      have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp_pos
      rw [← hp1]
      exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (p - 1))
    have hc_01_10 : Nat.Coprime G₀₁ G₁₀ :=
      (hc_p1_p.symm.coprime_dvd_left (Nat.gcd_dvd_left p (q + 1))).coprime_dvd_right (Nat.gcd_dvd_left (p - 1) q)
    have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have h_mul_tot := h_317.1.1
    clear h_317
    have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have hc_01'_10' : Nat.Coprime G₀₁' G₁₀' := h_346.1.1.2.1
    have hc_01'_22' : Nat.Coprime G₀₁' G₂₂' := h_346.1.1.2.2.1
    have hc_10'_22' : Nat.Coprime G₁₀' G₂₂' := h_346.1.1.2.2.2
    clear h_346
    have hc_0110'_22' : Nat.Coprime (G₀₁' * G₁₀') G₂₂' := hc_01'_22'.mul_left hc_10'_22'
    have h_352 := three_layer_seven_component_odd_global_ensemble_and_consecutive_triple_absorption_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have hc_tot_tot' : Nat.Coprime (G₀₁ * G₁₀ * G₂₂) (G₀₁' * G₁₀' * G₂₂') :=
      (h_352.1.2 hp2 hq2).1.2.2
    clear h_352
    have h_349 := three_layer_seven_component_global_grid_and_cross_quartet_intersection_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have hc_01_22 : Nat.Coprime G₀₁ G₂₂ := by
      have hc_p_2p1 : Nat.Coprime p (2 * p - 1) := by
        rw [Nat.Coprime]
        apply Nat.dvd_one.mp
        have h1 : Nat.gcd p (2 * p - 1) ∣ 2 * p := dvd_mul_of_dvd_right (Nat.gcd_dvd_left p _) 2
        have h2 : Nat.gcd p (2 * p - 1) ∣ 2 * p - 1 := Nat.gcd_dvd_right p _
        have h3 : (2 * p - 1) + 1 = 2 * p := by omega
        exact (Nat.dvd_add_right h2).mp (h3 ▸ h1)
      exact (hc_p_2p1.coprime_dvd_left (Nat.gcd_dvd_left p (q + 1))).coprime_dvd_right
        (Nat.gcd_dvd_left (2 * p - 1) (2 * q + 1))
    have hc_10_22 : Nat.Coprime G₁₀ G₂₂ := by
      have hc_q_2q1 : Nat.Coprime q (2 * q + 1) := by
        rw [show 2 * q + 1 = 1 + 2 * q by ring, Nat.coprime_add_mul_right_right]
        exact Nat.coprime_one_right q
      exact (hc_q_2q1.coprime_dvd_left (Nat.gcd_dvd_right (p - 1) q)).coprime_dvd_right
        (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1))
    clear h_349
    have hc_0110_22 : Nat.Coprime (G₀₁ * G₁₀) G₂₂ := hc_01_22.mul_left hc_10_22
    have h_357 := three_layer_six_coprime_anti_diagonal_collapse_and_five_factor_window_ensemble_of_lt_Q₃
      hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
    have h_anti_full := h_357.1.2 hp2 hq2 hp3 hq3
    clear h_357
    have hg01 : Nat.gcd 6 G₀₁ = 1 := h_anti_full.1.2.1
    have hg10 : Nat.gcd 6 G₁₀ = 1 := h_anti_full.1.2.2.2.1
    have h_anti := h_anti_full.2.1
    have h_WU_0110 : Nat.gcd W_U (G₀₁ * G₁₀) = Nat.gcd (t_a + 1) (G₀₁ * G₁₀) := by
      have h01 : Nat.gcd W_U G₀₁ = Nat.gcd (t_a + 1) G₀₁ := by
        rw [h_344_01_10.1.1.2, hg01, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
      have h10 : Nat.gcd W_U G₁₀ = Nat.gcd (t_a + 1) G₁₀ := by
        rw [h_344_01_10.1.2.2, hg10, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
      rw [h_gcd_mul_right W_U G₀₁ G₁₀ hc_01_10, h01, h10, ← h_gcd_mul_right (t_a + 1) G₀₁ G₁₀ hc_01_10]
    have h_WUbar_0110 : Nat.gcd W_Ubar (G₀₁ * G₁₀) = Nat.gcd tbar_a (G₀₁ * G₁₀) := by
      rw [h_gcd_mul_right W_Ubar G₀₁ G₁₀ hc_01_10, h_anti.1.1, h_anti.1.2.1,
          ← h_gcd_mul_right tbar_a G₀₁ G₁₀ hc_01_10]
    have h_gcd_sum_eq : ∀ u v S : ℕ, u + v = S → Nat.gcd u S = Nat.gcd v S := by
      intro u v S hS
      have h1 : Nat.gcd u v = Nat.gcd u S := by
        rw [← hS, Nat.add_comm u v, Nat.gcd_add_self_right]
      have h2 : Nat.gcd u v = Nat.gcd v S := by
        rw [← hS, Nat.gcd_comm u v, Nat.gcd_add_self_right]
      exact h1.symm.trans h2
    have h_ta1_tbar_b1 : Nat.gcd (t_a + 1) (b + 1) = Nat.gcd tbar_a (b + 1) :=
      h_gcd_sum_eq (t_a + 1) tbar_a (b + 1) (by omega)
    have h_inv_b_0110 := h_inv_of_gcd_eq W_U W_Ubar (t_a + 1) tbar_a (b + 1) (G₀₁ * G₁₀)
      h_WU_0110 h_WUbar_0110 h_ta1_tbar_b1
    have h_inv_b_011022 := h_inv_mul W_U W_Ubar (b + 1) (G₀₁ * G₁₀) G₂₂ hc_0110_22
      h_inv_b_0110.2.2.1 h_pr_b1_G22.2.2.2.1
    have h_pr_prime : 1 ≤ t_a →
        (Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁' * G₁₀' * G₂₂')) =
           Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₁' * G₁₀' * G₂₂')) ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₁' * G₁₀' * G₂₂')) =
           Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁' * G₁₀' * G₂₂'))) ∧
        (Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) =
           Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) =
           Nat.gcd W_U (Nat.gcd (b + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂'))) := by
      intro hta
      have h_WU_01'10' : Nat.gcd W_U (G₀₁' * G₁₀') = Nat.gcd t_a (G₀₁' * G₁₀') := by
        rw [h_gcd_mul_right W_U G₀₁' G₁₀' hc_01'_10',
            (h_anti.2.2.2 hta).2.2.1, (h_anti.2.2.2 hta).2.2.2,
            ← h_gcd_mul_right t_a G₀₁' G₁₀' hc_01'_10']
      have h_WUbar_01'10' : Nat.gcd W_Ubar (G₀₁' * G₁₀') = Nat.gcd (tbar_a + 1) (G₀₁' * G₁₀') := by
        rw [h_gcd_mul_right W_Ubar G₀₁' G₁₀' hc_01'_10',
            h_anti.1.2.2.1, h_anti.1.2.2.2,
            ← h_gcd_mul_right (tbar_a + 1) G₀₁' G₁₀' hc_01'_10']
      have h_ta_tbar1_b1 : Nat.gcd t_a (b + 1) = Nat.gcd (tbar_a + 1) (b + 1) :=
        h_gcd_sum_eq t_a (tbar_a + 1) (b + 1) (by omega)
      have h_inv_b_01'10' := h_inv_of_gcd_eq W_U W_Ubar t_a (tbar_a + 1) (b + 1) (G₀₁' * G₁₀')
        h_WU_01'10' h_WUbar_01'10' h_ta_tbar1_b1
      have h_inv_b_01'10'22' := h_inv_mul W_U W_Ubar (b + 1) (G₀₁' * G₁₀') G₂₂' hc_0110'_22'
        h_inv_b_01'10'.2.2.1 (h_pr_b1_G22' hta).2.1.2.2.1
      have h_perm : G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂' =
          (G₀₁ * G₁₀ * G₂₂) * (G₀₁' * G₁₀' * G₂₂') := by ring
      have h_inv_all := h_inv_mul W_U W_Ubar (b + 1) (G₀₁ * G₁₀ * G₂₂) (G₀₁' * G₁₀' * G₂₂')
        hc_tot_tot' h_inv_b_011022.1 h_inv_b_01'10'22'.1
      rw [← h_perm] at h_inv_all
      exact ⟨h_inv_b_01'10'22', h_inv_all⟩
    have h_fl_011022 : 1 ≤ k_c →
        Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁ * G₁₀ * G₂₂)) =
          Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₁ * G₁₀ * G₂₂)) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₁ * G₁₀ * G₂₂)) =
          Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁ * G₁₀ * G₂₂)) := by
      intro hkc
      have h_WW_0110 : Nat.gcd W_W (G₀₁ * G₁₀) = Nat.gcd (u_c + 1) (G₀₁ * G₁₀) := by
        have h01 : Nat.gcd W_W G₀₁ = Nat.gcd (u_c + 1) G₀₁ := by
          rw [h_344_01_10.2.2.1.1.2, hg01, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
        have h10 : Nat.gcd W_W G₁₀ = Nat.gcd (u_c + 1) G₁₀ := by
          rw [h_344_01_10.2.2.1.2.2, hg10, Nat.gcd_one_right, Nat.gcd_one_right, mul_one, mul_one]
        rw [h_gcd_mul_right W_W G₀₁ G₁₀ hc_01_10, h01, h10, ← h_gcd_mul_right (u_c + 1) G₀₁ G₁₀ hc_01_10]
      have h_WWbar_0110 : Nat.gcd W_Wbar (G₀₁ * G₁₀) = Nat.gcd r_c (G₀₁ * G₁₀) := by
        rw [h_gcd_mul_right W_Wbar G₀₁ G₁₀ hc_01_10, (h_anti.2.1 hkc).1, (h_anti.2.1 hkc).2.1,
            ← h_gcd_mul_right r_c G₀₁ G₁₀ hc_01_10]
      have h_uc1_rc_d1 : Nat.gcd (u_c + 1) (d + 1) = Nat.gcd r_c (d + 1) :=
        h_gcd_sum_eq (u_c + 1) r_c (d + 1) (by omega)
      have h_inv_d_0110 := h_inv_of_gcd_eq W_W W_Wbar (u_c + 1) r_c (d + 1) (G₀₁ * G₁₀)
        h_WW_0110 h_WWbar_0110 h_uc1_rc_d1
      exact h_inv_mul W_W W_Wbar (d + 1) (G₀₁ * G₁₀) G₂₂ hc_0110_22
        h_inv_d_0110.2.2.1 (h_fl_d1_G22.2 hkc).2.2.1
    have h_fl_prime : 1 ≤ k_c → 1 ≤ u_c →
        (Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁' * G₁₀' * G₂₂')) =
           Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₁' * G₁₀' * G₂₂')) ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₁' * G₁₀' * G₂₂')) =
           Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁' * G₁₀' * G₂₂'))) ∧
        (Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) =
           Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')) =
           Nat.gcd W_W (Nat.gcd (d + 1) (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂'))) := by
      intro hkc huc
      have h_WW_01'10' : Nat.gcd W_W (G₀₁' * G₁₀') = Nat.gcd u_c (G₀₁' * G₁₀') := by
        rw [h_gcd_mul_right W_W G₀₁' G₁₀' hc_01'_10',
            (h_anti.2.2.1 huc).2.2.1, (h_anti.2.2.1 huc).2.2.2,
            ← h_gcd_mul_right u_c G₀₁' G₁₀' hc_01'_10']
      have h_WWbar_01'10' : Nat.gcd W_Wbar (G₀₁' * G₁₀') = Nat.gcd (r_c + 1) (G₀₁' * G₁₀') := by
        rw [h_gcd_mul_right W_Wbar G₀₁' G₁₀' hc_01'_10',
            (h_anti.2.1 hkc).2.2.1, (h_anti.2.1 hkc).2.2.2,
            ← h_gcd_mul_right (r_c + 1) G₀₁' G₁₀' hc_01'_10']
      have h_uc_rc1_d1 : Nat.gcd u_c (d + 1) = Nat.gcd (r_c + 1) (d + 1) :=
        h_gcd_sum_eq u_c (r_c + 1) (d + 1) (by omega)
      have h_inv_d_01'10' := h_inv_of_gcd_eq W_W W_Wbar u_c (r_c + 1) (d + 1) (G₀₁' * G₁₀')
        h_WW_01'10' h_WWbar_01'10' h_uc_rc1_d1
      have h_inv_d_01'10'22' := h_inv_mul W_W W_Wbar (d + 1) (G₀₁' * G₁₀') G₂₂' hc_0110'_22'
        h_inv_d_01'10'.2.2.1 ((h_fl_d1_G22' huc).2 hkc).1.2.2.1
      have h_perm : G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂' =
          (G₀₁ * G₁₀ * G₂₂) * (G₀₁' * G₁₀' * G₂₂') := by ring
      have h_inv_all := h_inv_mul W_W W_Wbar (d + 1) (G₀₁ * G₁₀ * G₂₂) (G₀₁' * G₁₀' * G₂₂')
        hc_tot_tot' (h_fl_011022 hkc).1 h_inv_d_01'10'22'.1
      rw [← h_perm] at h_inv_all
      exact ⟨h_inv_d_01'10'22', h_inv_all⟩
    exact ⟨⟨h_inv_b_011022, h_pr_prime⟩, ⟨h_fl_011022, h_fl_prime⟩⟩
  exact ⟨⟨h_part1, ⟨⟨h_pr_b1_G22, h_pr_b1_G22'⟩, ⟨h_fl_d1_G22, h_fl_d1_G22'⟩⟩⟩, h_part3⟩

/-- **Form I Shifted Reflection and Full-Ensemble Shifted-Divisor Window Invariance**:
Under the standard three-layer hypotheses with `p = a * b`, `q = c * d`, and resonant windows
`W_U, W_Ubar, W_W, W_Wbar`:
1. **Universal Form I Shifted Reflection Principle and Three-Shift Target Decomposition (`x + y = M`)**:
   For any `x, y, M, G : ℕ` with `x + y = M`:
   - `x + (y + 1) = M + 1 ∧ (x + 1) + y = M + 1 ∧ (2 * x + 1) + (2 * y + 1) = 2 * (M + 1)`,
   - `gcd(x, M + 1) = gcd(y + 1, M + 1) = gcd(x, y + 1)`,
   - `gcd(x + 1, M + 1) = gcd(y, M + 1) = gcd(x + 1, y)`,
   - `gcd(2 * x + 1, M + 1) = gcd(2 * y + 1, M + 1) = gcd(2 * x + 1, 2 * y + 1)`,
   - `gcd(x(x + 1)(2x + 1), M + 1) = gcd(y(y + 1)(2y + 1), M + 1) = gcd(x, y + 1) * gcd(x + 1, y) * gcd(2x + 1, 2y + 1)`,
   - `gcd(gcd(x(x + 1), y(y + 1)), G) = gcd(y, gcd(M, G)) * gcd(y(y + 1), gcd(M + 1, G)) * gcd(y + 1, gcd(M + 2, G))`.
2. **Unconditional Origin `G₀₀` and `(G₀₀ * G₂₂, G₀₀ * G₂₂ * G₂₂')` Shifted-Divisor Window Invariance**:
   - Primal (`b + 1`):
     `gcd(t_a(t_a + 1)(2t_a + 1), b + 1) = gcd(tbar_a(tbar_a + 1)(2tbar_a + 1), b + 1) = gcd(t_a, tbar_a + 1) * gcd(t_a + 1, tbar_a) * gcd(2t_a + 1, 2tbar_a + 1)`,
     `gcd(W_U, gcd(b + 1, G₀₀)) = gcd(W_Ubar, gcd(b + 1, G₀₀)) = gcd(gcd(W_U, W_Ubar), gcd(b + 1, G₀₀)) = gcd(tbar_a(tbar_a + 1)(2tbar_a + 1), gcd(b + 1, G₀₀))`,
     and window invariance across `G₀₀ * G₂₂` (unconditionally) and `G₀₀ * G₂₂ * G₂₂'` (for `1 ≤ t_a`).
   - Floor (`d + 1`):
     `gcd(u_c(u_c + 1)(2u_c + 1), d + 1) = gcd(r_c(r_c + 1)(2r_c + 1), d + 1) = gcd(u_c, r_c + 1) * gcd(u_c + 1, r_c) * gcd(2u_c + 1, 2r_c + 1)`,
     and for `1 ≤ k_c`:
     `gcd(W_W, gcd(d + 1, G₀₀)) = gcd(W_Wbar, gcd(d + 1, G₀₀)) = gcd(gcd(W_W, W_Wbar), gcd(d + 1, G₀₀)) = gcd(r_c(r_c + 1)(2r_c + 1), gcd(d + 1, G₀₀))`,
     and window invariance across `G₀₀ * G₂₂` (for `1 ≤ k_c`) and `G₀₀ * G₂₂ * G₂₂'` (for `1 ≤ k_c` and `1 ≤ u_c`).
3. **6-Coprime (`Coprime p 6 → Coprime q 6`) Full 7-Component (`G_tot, G_tot', G_all`) Shifted-Divisor Window Invariance**:
   When `Coprime p 6` and `Coprime q 6`:
   - `gcd(W_U, gcd(b + 1, G)) = gcd(W_Ubar, gcd(b + 1, G)) = gcd(gcd(W_U, W_Ubar), gcd(b + 1, G))`
     holds for `G = G_tot` unconditionally, and for `G = G_tot'` and `G = G_all` when `1 ≤ t_a`.
   - `gcd(W_W, gcd(d + 1, G)) = gcd(W_Wbar, gcd(d + 1, G)) = gcd(gcd(W_W, W_Wbar), gcd(d + 1, G))`
     holds for `G = G_tot` when `1 ≤ k_c`, and for `G = G_tot'` and `G = G_all` when `1 ≤ k_c` and `1 ≤ u_c`. -/
theorem three_layer_form_one_shifted_reflection_and_full_ensemble_window_invariance_of_lt_Q₃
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
    -- 1. Universal Form I shifted reflection principle and three-shift target decomposition under x + y = M
    ((∀ x y M G : ℕ, x + y = M →
        (x + (y + 1) = M + 1 ∧ (x + 1) + y = M + 1 ∧ (2 * x + 1) + (2 * y + 1) = 2 * (M + 1)) ∧
        (Nat.gcd x (M + 1) = Nat.gcd (y + 1) (M + 1) ∧ Nat.gcd x (M + 1) = Nat.gcd x (y + 1)) ∧
        (Nat.gcd (x + 1) (M + 1) = Nat.gcd y (M + 1) ∧ Nat.gcd (x + 1) (M + 1) = Nat.gcd (x + 1) y) ∧
        (Nat.gcd (2 * x + 1) (M + 1) = Nat.gcd (2 * y + 1) (M + 1) ∧
         Nat.gcd (2 * x + 1) (M + 1) = Nat.gcd (2 * x + 1) (2 * y + 1)) ∧
        (Nat.gcd (x * (x + 1) * (2 * x + 1)) (M + 1) =
           Nat.gcd x (y + 1) * Nat.gcd (x + 1) y * Nat.gcd (2 * x + 1) (2 * y + 1) ∧
         Nat.gcd (y * (y + 1) * (2 * y + 1)) (M + 1) =
           Nat.gcd x (y + 1) * Nat.gcd (x + 1) y * Nat.gcd (2 * x + 1) (2 * y + 1) ∧
         Nat.gcd (x * (x + 1) * (2 * x + 1)) (M + 1) =
           Nat.gcd (y * (y + 1) * (2 * y + 1)) (M + 1)) ∧
        Nat.gcd (Nat.gcd (x * (x + 1)) (y * (y + 1))) G =
          Nat.gcd y (Nat.gcd M G) * Nat.gcd (y * (y + 1)) (Nat.gcd (M + 1) G) *
          Nat.gcd (y + 1) (Nat.gcd (M + 2) G)) ∧
     -- 2. Unconditional origin G₀₀ and (G₀₀ * G₂₂, G₀₀ * G₂₂ * G₂₂') shifted-divisor window invariance
     (((Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (b + 1) =
          Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (b + 1) ∧
        Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (b + 1) =
          Nat.gcd t_a (tbar_a + 1) * Nat.gcd (t_a + 1) tbar_a * Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) ∧
       (Nat.gcd W_U (Nat.gcd (b + 1) G₀₀) =
          Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₀₀) ∧
        Nat.gcd W_Ubar (Nat.gcd (b + 1) G₀₀) =
          Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₀₀) ∧
        Nat.gcd W_U (Nat.gcd (b + 1) G₀₀) = Nat.gcd W_Ubar (Nat.gcd (b + 1) G₀₀) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G₀₀) =
          Nat.gcd W_U (Nat.gcd (b + 1) G₀₀)) ∧
       (Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂)) =
          Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₀ * G₂₂)) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₀ * G₂₂)) =
          Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂))) ∧
       (1 ≤ t_a →
        Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
          Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
          Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')))) ∧
      ((Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (d + 1) =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (d + 1) ∧
        Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (d + 1) =
          Nat.gcd u_c (r_c + 1) * Nat.gcd (u_c + 1) r_c * Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) ∧
       (1 ≤ k_c →
        (Nat.gcd W_W (Nat.gcd (d + 1) G₀₀) =
           Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) ∧
         Nat.gcd W_Wbar (Nat.gcd (d + 1) G₀₀) =
           Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) ∧
         Nat.gcd W_W (Nat.gcd (d + 1) G₀₀) = Nat.gcd W_Wbar (Nat.gcd (d + 1) G₀₀) ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G₀₀) =
           Nat.gcd W_W (Nat.gcd (d + 1) G₀₀)) ∧
        (Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂)) =
           Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₀ * G₂₂)) ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₀ * G₂₂)) =
           Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂)))) ∧
       (1 ≤ k_c → 1 ≤ u_c →
        Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
          Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
          Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')))))) ∧
    -- 3. 6-coprime full 7-component (G_tot, G_tot', G_all) shifted-divisor window invariance
    (Nat.Coprime p 6 → Nat.Coprime q 6 →
      ((Nat.gcd W_U (Nat.gcd (b + 1) G_tot) =
          Nat.gcd W_Ubar (Nat.gcd (b + 1) G_tot) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_tot) =
          Nat.gcd W_U (Nat.gcd (b + 1) G_tot)) ∧
       (1 ≤ t_a →
        (Nat.gcd W_U (Nat.gcd (b + 1) G_tot') =
           Nat.gcd W_Ubar (Nat.gcd (b + 1) G_tot') ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_tot') =
           Nat.gcd W_U (Nat.gcd (b + 1) G_tot')) ∧
        (Nat.gcd W_U (Nat.gcd (b + 1) G_all) =
           Nat.gcd W_Ubar (Nat.gcd (b + 1) G_all) ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_all) =
           Nat.gcd W_U (Nat.gcd (b + 1) G_all)))) ∧
      ((1 ≤ k_c →
        Nat.gcd W_W (Nat.gcd (d + 1) G_tot) =
          Nat.gcd W_Wbar (Nat.gcd (d + 1) G_tot) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_tot) =
          Nat.gcd W_W (Nat.gcd (d + 1) G_tot)) ∧
       (1 ≤ k_c → 1 ≤ u_c →
        (Nat.gcd W_W (Nat.gcd (d + 1) G_tot') =
           Nat.gcd W_Wbar (Nat.gcd (d + 1) G_tot') ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_tot') =
           Nat.gcd W_W (Nat.gcd (d + 1) G_tot')) ∧
        (Nat.gcd W_W (Nat.gcd (d + 1) G_all) =
           Nat.gcd W_Wbar (Nat.gcd (d + 1) G_all) ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_all) =
           Nat.gcd W_W (Nat.gcd (d + 1) G_all))))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot G₀₁' G₁₀' G₂₂' G_tot' G_all
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_add : t_a + tbar_a = b := h_diag.1.1.1
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  clear h_diag
  have h_uc_add : u_c + r_c = d := (Nat.add_comm u_c r_c).trans h_rc_uc
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formI := h_317.1.2.1
  clear h_317
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun hp0 => hp_ndvd (hp0 ▸ dvd_zero Q₂))
  have hc_q_q1 : Nat.Coprime q (q + 1) :=
    (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right q)
  have hc_00_01 : Nat.Coprime G₀₀ G₀₁ :=
    (hc_q_q1.coprime_dvd_left (Nat.gcd_dvd_right p q)).coprime_dvd_right
      (Nat.gcd_dvd_right p (q + 1))
  have hc_p1_p : Nat.Coprime (p - 1) p := by
    rw [← Nat.sub_add_cancel hp_pos]
    exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (p - 1))
  have hc_00_10 : Nat.Coprime G₀₀ G₁₀ :=
    (hc_p1_p.symm.coprime_dvd_left (Nat.gcd_dvd_left p q)).coprime_dvd_right
      (Nat.gcd_dvd_left (p - 1) q)
  have h_344 := three_layer_resonant_window_four_layer_global_tot_decomposition_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_344_00 := h_344.1.1.1
  clear h_344
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_00_01' : Nat.Coprime G₀₀ G₀₁' := h_346.1.1.1.1
  have hc_00_10' : Nat.Coprime G₀₀ G₁₀' := h_346.1.1.1.2.1
  have hc_00_22' : Nat.Coprime G₀₀ G₂₂' := h_346.1.1.1.2.2
  clear h_346
  have h_349 := three_layer_seven_component_global_grid_and_cross_quartet_intersection_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_22_22' : Nat.Coprime G₂₂ G₂₂' := h_349.1.1.1.2.2.2.2
  clear h_349
  have hc_q_2q1 : Nat.Coprime q (2 * q + 1) := by
    rw [show 2 * q + 1 = 1 + 2 * q by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right q
  have hc_00_22 : Nat.Coprime G₀₀ G₂₂ :=
    (hc_q_2q1.coprime_dvd_left (Nat.gcd_dvd_right p q)).coprime_dvd_right
      (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1))
  have h_359 := three_layer_three_shift_complement_factorization_and_joint_window_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_359_1 := h_359.1.1.1
  clear h_359
  have h_360 := three_layer_form_two_reflection_and_shifted_divisor_window_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_360_pr_G22 := h_360.1.2.1.1
  have h_360_pr_G22' := h_360.1.2.1.2
  have h_360_fl_G22 := h_360.1.2.2.1
  have h_360_fl_G22' := h_360.1.2.2.2
  have h_360_part3 := h_360.2
  clear h_360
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
  have h_gcd_3 : ∀ A B G : ℕ,
      Nat.gcd (Nat.gcd A B) G = Nat.gcd (Nat.gcd A G) (Nat.gcd B G) := by
    intro A B G
    calc Nat.gcd (Nat.gcd A B) G
        = Nat.gcd A (Nat.gcd B G) := Nat.gcd_assoc A B G
      _ = Nat.gcd A (Nat.gcd (Nat.gcd G G) B) := by rw [Nat.gcd_self G, Nat.gcd_comm B G]
      _ = Nat.gcd A (Nat.gcd G (Nat.gcd G B)) := by rw [Nat.gcd_assoc G G B]
      _ = Nat.gcd (Nat.gcd A G) (Nat.gcd B G) := by
            rw [← Nat.gcd_assoc A G (Nat.gcd G B), Nat.gcd_comm G B]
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
  have h_inv_of_gcd_eq : ∀ W₁ W₂ A B M G : ℕ,
      Nat.gcd W₁ G = Nat.gcd A G →
      Nat.gcd W₂ G = Nat.gcd B G →
      Nat.gcd A M = Nat.gcd B M →
      Nat.gcd W₁ (Nat.gcd M G) = Nat.gcd B (Nat.gcd M G) ∧
      Nat.gcd W₂ (Nat.gcd M G) = Nat.gcd B (Nat.gcd M G) ∧
      Nat.gcd W₁ (Nat.gcd M G) = Nat.gcd W₂ (Nat.gcd M G) ∧
      Nat.gcd (Nat.gcd W₁ W₂) (Nat.gcd M G) = Nat.gcd W₁ (Nat.gcd M G) := by
    intro W₁ W₂ A B M G hW₁ hW₂ hAB
    have h1 : Nat.gcd W₁ (Nat.gcd M G) = Nat.gcd B (Nat.gcd M G) := by
      rw [Nat.gcd_comm M G, ← Nat.gcd_assoc, hW₁, Nat.gcd_assoc A G M,
          Nat.gcd_comm G M, ← Nat.gcd_assoc A M G, hAB, Nat.gcd_assoc]
    have h2 : Nat.gcd W₂ (Nat.gcd M G) = Nat.gcd B (Nat.gcd M G) := by
      rw [Nat.gcd_comm M G, ← Nat.gcd_assoc, hW₂, Nat.gcd_assoc, Nat.gcd_comm G M]
    have h12 : Nat.gcd W₁ (Nat.gcd M G) = Nat.gcd W₂ (Nat.gcd M G) := h1.trans h2.symm
    have h_joint : Nat.gcd (Nat.gcd W₁ W₂) (Nat.gcd M G) = Nat.gcd W₁ (Nat.gcd M G) := by
      rw [h_gcd_3 W₁ W₂ (Nat.gcd M G), ← h12, Nat.gcd_self]
    exact ⟨h1, h2, h12, h_joint⟩
  have h_inv_mul : ∀ W₁ W₂ M G₁ G₂ : ℕ,
      Nat.Coprime G₁ G₂ →
      Nat.gcd W₁ (Nat.gcd M G₁) = Nat.gcd W₂ (Nat.gcd M G₁) →
      Nat.gcd W₁ (Nat.gcd M G₂) = Nat.gcd W₂ (Nat.gcd M G₂) →
      Nat.gcd W₁ (Nat.gcd M (G₁ * G₂)) = Nat.gcd W₂ (Nat.gcd M (G₁ * G₂)) ∧
      Nat.gcd (Nat.gcd W₁ W₂) (Nat.gcd M (G₁ * G₂)) = Nat.gcd W₁ (Nat.gcd M (G₁ * G₂)) := by
    intro W₁ W₂ M G₁ G₂ hcop h1 h2
    have hcop_M : Nat.Coprime (Nat.gcd M G₁) (Nat.gcd M G₂) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right M G₁)).coprime_dvd_right (Nat.gcd_dvd_right M G₂)
    have h_eq : Nat.gcd W₁ (Nat.gcd M (G₁ * G₂)) = Nat.gcd W₂ (Nat.gcd M (G₁ * G₂)) := by
      rw [h_gcd_mul_right M G₁ G₂ hcop,
          h_gcd_mul_right W₁ (Nat.gcd M G₁) (Nat.gcd M G₂) hcop_M,
          h_gcd_mul_right W₂ (Nat.gcd M G₁) (Nat.gcd M G₂) hcop_M,
          h1, h2]
    have h_joint : Nat.gcd (Nat.gcd W₁ W₂) (Nat.gcd M (G₁ * G₂)) = Nat.gcd W₁ (Nat.gcd M (G₁ * G₂)) := by
      rw [h_gcd_3 W₁ W₂ (Nat.gcd M (G₁ * G₂)), ← h_eq, Nat.gcd_self]
    exact ⟨h_eq, h_joint⟩
  -- 1. Universal Form I shifted reflection principle and three-shift target decomposition under x + y = M
  have h_part1 : ∀ x y M G : ℕ, x + y = M →
      (x + (y + 1) = M + 1 ∧ (x + 1) + y = M + 1 ∧ (2 * x + 1) + (2 * y + 1) = 2 * (M + 1)) ∧
      (Nat.gcd x (M + 1) = Nat.gcd (y + 1) (M + 1) ∧ Nat.gcd x (M + 1) = Nat.gcd x (y + 1)) ∧
      (Nat.gcd (x + 1) (M + 1) = Nat.gcd y (M + 1) ∧ Nat.gcd (x + 1) (M + 1) = Nat.gcd (x + 1) y) ∧
      (Nat.gcd (2 * x + 1) (M + 1) = Nat.gcd (2 * y + 1) (M + 1) ∧
       Nat.gcd (2 * x + 1) (M + 1) = Nat.gcd (2 * x + 1) (2 * y + 1)) ∧
      (Nat.gcd (x * (x + 1) * (2 * x + 1)) (M + 1) =
         Nat.gcd x (y + 1) * Nat.gcd (x + 1) y * Nat.gcd (2 * x + 1) (2 * y + 1) ∧
       Nat.gcd (y * (y + 1) * (2 * y + 1)) (M + 1) =
         Nat.gcd x (y + 1) * Nat.gcd (x + 1) y * Nat.gcd (2 * x + 1) (2 * y + 1) ∧
       Nat.gcd (x * (x + 1) * (2 * x + 1)) (M + 1) =
         Nat.gcd (y * (y + 1) * (2 * y + 1)) (M + 1)) ∧
      Nat.gcd (Nat.gcd (x * (x + 1)) (y * (y + 1))) G =
        Nat.gcd y (Nat.gcd M G) * Nat.gcd (y * (y + 1)) (Nat.gcd (M + 1) G) *
        Nat.gcd (y + 1) (Nat.gcd (M + 2) G) := by
    intro x y M G hxy
    have hs1 : x + (y + 1) = M + 1 := by omega
    have hs2 : (x + 1) + y = M + 1 := by omega
    have hs3 : (2 * x + 1) + (2 * y + 1) = 2 * (M + 1) := by omega
    have hg1_x : Nat.gcd x (M + 1) = Nat.gcd x (y + 1) := by
      rw [← hs1, Nat.add_comm x (y + 1), Nat.gcd_add_self_right]
    have hg1_y1 : Nat.gcd (y + 1) (M + 1) = Nat.gcd x (y + 1) := by
      rw [← hs1, Nat.gcd_add_self_right, Nat.gcd_comm]
    have hg2_x1 : Nat.gcd (x + 1) (M + 1) = Nat.gcd (x + 1) y := by
      rw [← hs2, Nat.add_comm (x + 1) y, Nat.gcd_add_self_right]
    have hg2_y : Nat.gcd y (M + 1) = Nat.gcd (x + 1) y := by
      rw [← hs2, Nat.gcd_add_self_right, Nat.gcd_comm]
    have hg3_x : Nat.gcd (2 * x + 1) (M + 1) = Nat.gcd (2 * x + 1) (2 * y + 1) := by
      have h : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * x + 1) (2 * (M + 1)) := by
        rw [← hs3, Nat.add_comm (2 * x + 1) (2 * y + 1), Nat.gcd_add_self_right]
      exact (h.trans (h_gcd_drop_two (2 * x + 1) (M + 1) (h_odd_2k1 x))).symm
    have hg3_y : Nat.gcd (2 * y + 1) (M + 1) = Nat.gcd (2 * x + 1) (2 * y + 1) := by
      have h : Nat.gcd (2 * x + 1) (2 * y + 1) = Nat.gcd (2 * y + 1) (2 * (M + 1)) := by
        rw [← hs3, Nat.gcd_comm (2 * x + 1) (2 * y + 1), Nat.gcd_add_self_right]
      exact (h.trans (h_gcd_drop_two (2 * y + 1) (M + 1) (h_odd_2k1 y))).symm
    have hF1_x : Nat.gcd (x * (x + 1) * (2 * x + 1)) (M + 1) =
        Nat.gcd x (y + 1) * Nat.gcd (x + 1) y * Nat.gcd (2 * x + 1) (2 * y + 1) := by
      rw [(h_formI x (M + 1)).1, hg1_x, hg2_x1, hg3_x]
    have hF1_y : Nat.gcd (y * (y + 1) * (2 * y + 1)) (M + 1) =
        Nat.gcd x (y + 1) * Nat.gcd (x + 1) y * Nat.gcd (2 * x + 1) (2 * y + 1) := by
      rw [(h_formI y (M + 1)).1, hg2_y, hg1_y1, hg3_y]
      ring
    have h_359_xy := h_359_1 x y M hxy
    have hc_M_M1 : Nat.Coprime M (M + 1) :=
      (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right M)
    have hc_M1_M2 : Nat.Coprime (M + 1) (M + 2) :=
      (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right (M + 1))
    have hc_y_y1 : Nat.Coprime y (y + 1) :=
      (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right y)
    have hc12 : Nat.Coprime (Nat.gcd y M) (Nat.gcd (y * (y + 1)) (M + 1)) :=
      (hc_M_M1.coprime_dvd_left (Nat.gcd_dvd_right y M)).coprime_dvd_right (Nat.gcd_dvd_right _ (M + 1))
    have hc23 : Nat.Coprime (Nat.gcd (y * (y + 1)) (M + 1)) (Nat.gcd (y + 1) (M + 2)) :=
      (hc_M1_M2.coprime_dvd_left (Nat.gcd_dvd_right _ (M + 1))).coprime_dvd_right (Nat.gcd_dvd_right (y + 1) (M + 2))
    have hc13 : Nat.Coprime (Nat.gcd y M) (Nat.gcd (y + 1) (M + 2)) :=
      (hc_y_y1.coprime_dvd_left (Nat.gcd_dvd_left y M)).coprime_dvd_right (Nat.gcd_dvd_left (y + 1) (M + 2))
    have h_target : Nat.gcd (Nat.gcd (x * (x + 1)) (y * (y + 1))) G =
        Nat.gcd y (Nat.gcd M G) * Nat.gcd (y * (y + 1)) (Nat.gcd (M + 1) G) *
        Nat.gcd (y + 1) (Nat.gcd (M + 2) G) := by
      rw [h_359_xy.2.1,
          h_gcd_mul_left (Nat.gcd y M * Nat.gcd (y * (y + 1)) (M + 1)) (Nat.gcd (y + 1) (M + 2)) G
            (hc13.mul_left hc23),
          h_gcd_mul_left (Nat.gcd y M) (Nat.gcd (y * (y + 1)) (M + 1)) G hc12,
          Nat.gcd_assoc, Nat.gcd_assoc, Nat.gcd_assoc]
    exact ⟨⟨hs1, hs2, hs3⟩, ⟨hg1_x.trans hg1_y1.symm, hg1_x⟩, ⟨hg2_x1.trans hg2_y.symm, hg2_x1⟩,
           ⟨hg3_x.trans hg3_y.symm, hg3_x⟩,
           ⟨hF1_x, hF1_y, hF1_x.trans hF1_y.symm⟩, h_target⟩
  -- 2. Unconditional origin G₀₀ and (G₀₀ * G₂₂, G₀₀ * G₂₂ * G₂₂') shifted-divisor window invariance
  have h_part2_pr :
      (Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (b + 1) =
         Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (b + 1) ∧
       Nat.gcd (t_a * (t_a + 1) * (2 * t_a + 1)) (b + 1) =
         Nat.gcd t_a (tbar_a + 1) * Nat.gcd (t_a + 1) tbar_a * Nat.gcd (2 * t_a + 1) (2 * tbar_a + 1)) ∧
      (Nat.gcd W_U (Nat.gcd (b + 1) G₀₀) =
         Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₀₀) ∧
       Nat.gcd W_Ubar (Nat.gcd (b + 1) G₀₀) =
         Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₀₀) ∧
       Nat.gcd W_U (Nat.gcd (b + 1) G₀₀) = Nat.gcd W_Ubar (Nat.gcd (b + 1) G₀₀) ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G₀₀) =
         Nat.gcd W_U (Nat.gcd (b + 1) G₀₀)) ∧
      (Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂)) =
         Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₀ * G₂₂)) ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₀ * G₂₂)) =
         Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂))) ∧
      (1 ≤ t_a →
       Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
         Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
         Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂'))) := by
    have h_ref := h_part1 t_a tbar_a b G₀₀ h_ta_add
    have h_inv_00 := h_inv_of_gcd_eq W_U W_Ubar
      (t_a * (t_a + 1) * (2 * t_a + 1))
      (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1))
      (b + 1) G₀₀ h_344_00.1.1 h_344_00.2.1.1 h_ref.2.2.2.2.1.2.2
    have h_inv_0022 := h_inv_mul W_U W_Ubar (b + 1) G₀₀ G₂₂ hc_00_22
      h_inv_00.2.2.1 h_360_pr_G22.2.2.2.1
    have h_inv_002222' : 1 ≤ t_a →
        Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
          Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
          Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) := by
      intro hta
      exact h_inv_mul W_U W_Ubar (b + 1) (G₀₀ * G₂₂) G₂₂' (hc_00_22'.mul_left hc_22_22')
        h_inv_0022.1 (h_360_pr_G22' hta).2.1.2.2.1
    exact ⟨⟨h_ref.2.2.2.2.1.2.2, h_ref.2.2.2.2.1.1⟩, h_inv_00, h_inv_0022, h_inv_002222'⟩
  have h_part2_fl :
      (Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (d + 1) =
         Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (d + 1) ∧
       Nat.gcd (u_c * (u_c + 1) * (2 * u_c + 1)) (d + 1) =
         Nat.gcd u_c (r_c + 1) * Nat.gcd (u_c + 1) r_c * Nat.gcd (2 * u_c + 1) (2 * r_c + 1)) ∧
      (1 ≤ k_c →
       (Nat.gcd W_W (Nat.gcd (d + 1) G₀₀) =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) ∧
        Nat.gcd W_Wbar (Nat.gcd (d + 1) G₀₀) =
          Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) ∧
        Nat.gcd W_W (Nat.gcd (d + 1) G₀₀) = Nat.gcd W_Wbar (Nat.gcd (d + 1) G₀₀) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G₀₀) =
          Nat.gcd W_W (Nat.gcd (d + 1) G₀₀)) ∧
       (Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂)) =
          Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₀ * G₂₂)) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₀ * G₂₂)) =
          Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂)))) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
         Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
         Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂'))) := by
    have h_ref := h_part1 u_c r_c d G₀₀ h_uc_add
    have h_fl_1 : 1 ≤ k_c →
        (Nat.gcd W_W (Nat.gcd (d + 1) G₀₀) =
           Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) ∧
         Nat.gcd W_Wbar (Nat.gcd (d + 1) G₀₀) =
           Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) ∧
         Nat.gcd W_W (Nat.gcd (d + 1) G₀₀) = Nat.gcd W_Wbar (Nat.gcd (d + 1) G₀₀) ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G₀₀) =
           Nat.gcd W_W (Nat.gcd (d + 1) G₀₀)) ∧
        (Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂)) =
           Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₀ * G₂₂)) ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₀ * G₂₂)) =
           Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂))) := by
      intro hkc
      have h_inv_00 := h_inv_of_gcd_eq W_W W_Wbar
        (u_c * (u_c + 1) * (2 * u_c + 1))
        (r_c * (r_c + 1) * (2 * r_c + 1))
        (d + 1) G₀₀ h_344_00.2.2.1.1 (h_344_00.2.2.2 hkc).1 h_ref.2.2.2.2.1.2.2
      have h_inv_0022 := h_inv_mul W_W W_Wbar (d + 1) G₀₀ G₂₂ hc_00_22
        h_inv_00.2.2.1 (h_360_fl_G22.2 hkc).2.2.1
      exact ⟨h_inv_00, h_inv_0022⟩
    have h_fl_2 : 1 ≤ k_c → 1 ≤ u_c →
        Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
          Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
          Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) := by
      intro hkc huc
      exact h_inv_mul W_W W_Wbar (d + 1) (G₀₀ * G₂₂) G₂₂' (hc_00_22'.mul_left hc_22_22')
        (h_fl_1 hkc).2.1 ((h_360_fl_G22' huc).2 hkc).1.2.2.1
    exact ⟨⟨h_ref.2.2.2.2.1.2.2, h_ref.2.2.2.2.1.1⟩, h_fl_1, h_fl_2⟩
  -- 3. 6-coprime full 7-component (G_tot, G_tot', G_all) shifted-divisor window invariance
  have h_part3 : Nat.Coprime p 6 → Nat.Coprime q 6 →
      ((Nat.gcd W_U (Nat.gcd (b + 1) G_tot) =
          Nat.gcd W_Ubar (Nat.gcd (b + 1) G_tot) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_tot) =
          Nat.gcd W_U (Nat.gcd (b + 1) G_tot)) ∧
       (1 ≤ t_a →
        (Nat.gcd W_U (Nat.gcd (b + 1) G_tot') =
           Nat.gcd W_Ubar (Nat.gcd (b + 1) G_tot') ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_tot') =
           Nat.gcd W_U (Nat.gcd (b + 1) G_tot')) ∧
        (Nat.gcd W_U (Nat.gcd (b + 1) G_all) =
           Nat.gcd W_Ubar (Nat.gcd (b + 1) G_all) ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_all) =
           Nat.gcd W_U (Nat.gcd (b + 1) G_all)))) ∧
      ((1 ≤ k_c →
        Nat.gcd W_W (Nat.gcd (d + 1) G_tot) =
          Nat.gcd W_Wbar (Nat.gcd (d + 1) G_tot) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_tot) =
          Nat.gcd W_W (Nat.gcd (d + 1) G_tot)) ∧
       (1 ≤ k_c → 1 ≤ u_c →
        (Nat.gcd W_W (Nat.gcd (d + 1) G_tot') =
           Nat.gcd W_Wbar (Nat.gcd (d + 1) G_tot') ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_tot') =
           Nat.gcd W_W (Nat.gcd (d + 1) G_tot')) ∧
        (Nat.gcd W_W (Nat.gcd (d + 1) G_all) =
           Nat.gcd W_Wbar (Nat.gcd (d + 1) G_all) ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_all) =
           Nat.gcd W_W (Nat.gcd (d + 1) G_all)))) := by
    intro hp6 hq6
    have hc_00_011022 : Nat.Coprime G₀₀ (G₀₁ * G₁₀ * G₂₂) :=
      (hc_00_01.mul_right hc_00_10).mul_right hc_00_22
    have hc_00_01'10'22' : Nat.Coprime G₀₀ (G₀₁' * G₁₀' * G₂₂') :=
      (hc_00_01'.mul_right hc_00_10').mul_right hc_00_22'
    have h_Gtot_eq : G_tot = G₀₀ * (G₀₁ * G₁₀ * G₂₂) := by
      show G₀₀ * G₀₁ * G₁₀ * G₂₂ = G₀₀ * (G₀₁ * G₁₀ * G₂₂)
      ring
    have h_Gtot'_eq : G_tot' = G₀₀ * (G₀₁' * G₁₀' * G₂₂') := by
      show G₀₀ * G₀₁' * G₁₀' * G₂₂' = G₀₀ * (G₀₁' * G₁₀' * G₂₂')
      ring
    have h_Gall_eq : G_all = G₀₀ * (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') := by
      show G₀₀ * G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂' =
        G₀₀ * (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂')
      ring
    have hc_00_off : Nat.Coprime G₀₀ (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') := by
      rw [show G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂' =
            (G₀₁ * G₁₀ * G₂₂) * (G₀₁' * G₁₀' * G₂₂') by ring]
      exact hc_00_011022.mul_right hc_00_01'10'22'
    have h_off := h_360_part3 hp6 hq6
    have h_pr_tot :
        Nat.gcd W_U (Nat.gcd (b + 1) G_tot) = Nat.gcd W_Ubar (Nat.gcd (b + 1) G_tot) ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_tot) =
          Nat.gcd W_U (Nat.gcd (b + 1) G_tot) := by
      rw [h_Gtot_eq]
      exact h_inv_mul W_U W_Ubar (b + 1) G₀₀ (G₀₁ * G₁₀ * G₂₂) hc_00_011022
        h_part2_pr.2.1.2.2.1 h_off.1.1.1
    have h_pr_prime : 1 ≤ t_a →
        (Nat.gcd W_U (Nat.gcd (b + 1) G_tot') =
           Nat.gcd W_Ubar (Nat.gcd (b + 1) G_tot') ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_tot') =
           Nat.gcd W_U (Nat.gcd (b + 1) G_tot')) ∧
        (Nat.gcd W_U (Nat.gcd (b + 1) G_all) =
           Nat.gcd W_Ubar (Nat.gcd (b + 1) G_all) ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_all) =
           Nat.gcd W_U (Nat.gcd (b + 1) G_all)) := by
      intro hta
      have h_tot' :
          Nat.gcd W_U (Nat.gcd (b + 1) G_tot') = Nat.gcd W_Ubar (Nat.gcd (b + 1) G_tot') ∧
          Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_tot') =
            Nat.gcd W_U (Nat.gcd (b + 1) G_tot') := by
        rw [h_Gtot'_eq]
        exact h_inv_mul W_U W_Ubar (b + 1) G₀₀ (G₀₁' * G₁₀' * G₂₂') hc_00_01'10'22'
          h_part2_pr.2.1.2.2.1 (h_off.1.2 hta).1.1
      have h_all :
          Nat.gcd W_U (Nat.gcd (b + 1) G_all) = Nat.gcd W_Ubar (Nat.gcd (b + 1) G_all) ∧
          Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_all) =
            Nat.gcd W_U (Nat.gcd (b + 1) G_all) := by
        rw [h_Gall_eq]
        exact h_inv_mul W_U W_Ubar (b + 1) G₀₀ (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') hc_00_off
          h_part2_pr.2.1.2.2.1 (h_off.1.2 hta).2.1
      exact ⟨h_tot', h_all⟩
    have h_fl_tot : 1 ≤ k_c →
        Nat.gcd W_W (Nat.gcd (d + 1) G_tot) = Nat.gcd W_Wbar (Nat.gcd (d + 1) G_tot) ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_tot) =
          Nat.gcd W_W (Nat.gcd (d + 1) G_tot) := by
      intro hkc
      rw [h_Gtot_eq]
      exact h_inv_mul W_W W_Wbar (d + 1) G₀₀ (G₀₁ * G₁₀ * G₂₂) hc_00_011022
        (h_part2_fl.2.1 hkc).1.2.2.1 (h_off.2.1 hkc).1
    have h_fl_prime : 1 ≤ k_c → 1 ≤ u_c →
        (Nat.gcd W_W (Nat.gcd (d + 1) G_tot') =
           Nat.gcd W_Wbar (Nat.gcd (d + 1) G_tot') ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_tot') =
           Nat.gcd W_W (Nat.gcd (d + 1) G_tot')) ∧
        (Nat.gcd W_W (Nat.gcd (d + 1) G_all) =
           Nat.gcd W_Wbar (Nat.gcd (d + 1) G_all) ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_all) =
           Nat.gcd W_W (Nat.gcd (d + 1) G_all)) := by
      intro hkc huc
      have h_tot' :
          Nat.gcd W_W (Nat.gcd (d + 1) G_tot') = Nat.gcd W_Wbar (Nat.gcd (d + 1) G_tot') ∧
          Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_tot') =
            Nat.gcd W_W (Nat.gcd (d + 1) G_tot') := by
        rw [h_Gtot'_eq]
        exact h_inv_mul W_W W_Wbar (d + 1) G₀₀ (G₀₁' * G₁₀' * G₂₂') hc_00_01'10'22'
          (h_part2_fl.2.1 hkc).1.2.2.1 (h_off.2.2 hkc huc).1.1
      have h_all :
          Nat.gcd W_W (Nat.gcd (d + 1) G_all) = Nat.gcd W_Wbar (Nat.gcd (d + 1) G_all) ∧
          Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_all) =
            Nat.gcd W_W (Nat.gcd (d + 1) G_all) := by
        rw [h_Gall_eq]
        exact h_inv_mul W_W W_Wbar (d + 1) G₀₀ (G₀₁ * G₀₁' * G₁₀ * G₁₀' * G₂₂ * G₂₂') hc_00_off
          (h_part2_fl.2.1 hkc).1.2.2.1 (h_off.2.2 hkc huc).2.1
      exact ⟨h_tot', h_all⟩
    exact ⟨⟨h_pr_tot, h_pr_prime⟩, ⟨h_fl_tot, h_fl_prime⟩⟩
  exact ⟨⟨h_part1, ⟨h_part2_pr, h_part2_fl⟩⟩, h_part3⟩

/-- **Atomic Shifted-Divisor Factorization and Joint Window Ensemble**:
Under the standard three-layer hypotheses with `p = a * b`, `q = c * d`, and resonant windows
`W_U, W_Ubar, W_W, W_Wbar`:
1. **Unconditional Three-Factor `(G₀₀, G₂₂, G₂₂')` Shifted-Divisor Window Factorization**:
   - For any `X, M : ℕ`:
     `gcd(X, gcd(M, G₀₀ * G₂₂ * G₂₂')) = gcd(X, gcd(M, G₀₀)) * gcd(X, gcd(M, G₂₂)) * gcd(X, gcd(M, G₂₂'))`.
   - Primal (`1 ≤ t_a`):
     For `W ∈ {W_U, W_Ubar, gcd(W_U, W_Ubar)}`,
     `gcd(W, gcd(b + 1, G₀₀ * G₂₂ * G₂₂')) = gcd(tbar_a(tbar_a + 1)(2tbar_a + 1), gcd(b + 1, G₀₀)) * gcd(tbar_a(2tbar_a - 1)(2tbar_a + 1), gcd(b + 1, G₂₂)) * gcd(t_a(2t_a - 1)(2t_a + 1), gcd(b + 1, G₂₂'))`.
   - Floor (`1 ≤ k_c → 1 ≤ u_c`):
     For `W ∈ {W_W, W_Wbar, gcd(W_W, W_Wbar)}`,
     `gcd(W, gcd(d + 1, G₀₀ * G₂₂ * G₂₂')) = gcd(r_c(r_c + 1)(2r_c + 1), gcd(d + 1, G₀₀)) * gcd(r_c(2r_c - 1)(2r_c + 1), gcd(d + 1, G₂₂)) * gcd(u_c(2u_c - 1)(2u_c + 1), gcd(d + 1, G₂₂'))`.
2. **6-Coprime (`Coprime p 6 → Coprime q 6`) Universal Modulus `M` and Shifted-Divisor (`b + 1`, `d + 1`) Five-Factor Atomic Window Factorization**:
   When `Coprime p 6` and `Coprime q 6`:
   - For any `M : ℕ`:
     `gcd(W_Ubar, gcd(M, G_all)) = gcd(tbar_a, gcd(M, G_tot)) * gcd(tbar_a + 1, gcd(M, G_tot')) * gcd(2tbar_a + 1, gcd(M, G₀₀ * G₂₂ * G₂₂')) * gcd(2tbar_a - 1, gcd(M, G₂₂)) * gcd(2tbar_a + 3, gcd(M, G₂₂'))`,
     and similarly for `W_Wbar` (`1 ≤ k_c`), `W_W` (`1 ≤ u_c`), and `W_U` (`1 ≤ t_a`).
   - At `M = b + 1` (`1 ≤ t_a`), all three windows `W_U, W_Ubar, gcd(W_U, W_Ubar)` share the identical 5-factor atomic factorization:
     `gcd(W_U, gcd(b + 1, G_all)) = gcd(W_Ubar, gcd(b + 1, G_all)) = gcd(gcd(W_U, W_Ubar), gcd(b + 1, G_all)) = gcd(tbar_a, gcd(b + 1, G_tot)) * gcd(tbar_a + 1, gcd(b + 1, G_tot')) * gcd(2tbar_a + 1, gcd(b + 1, G₀₀ * G₂₂ * G₂₂')) * gcd(2tbar_a - 1, gcd(b + 1, G₂₂)) * gcd(2tbar_a + 3, gcd(b + 1, G₂₂'))`.
   - At `M = d + 1` (`1 ≤ k_c → 1 ≤ u_c`), all three windows `W_W, W_Wbar, gcd(W_W, W_Wbar)` share the identical 5-factor atomic factorization:
     `gcd(W_W, gcd(d + 1, G_all)) = gcd(W_Wbar, gcd(d + 1, G_all)) = gcd(gcd(W_W, W_Wbar), gcd(d + 1, G_all)) = gcd(r_c, gcd(d + 1, G_tot)) * gcd(r_c + 1, gcd(d + 1, G_tot')) * gcd(2r_c + 1, gcd(d + 1, G₀₀ * G₂₂ * G₂₂')) * gcd(2r_c - 1, gcd(d + 1, G₂₂)) * gcd(2r_c + 3, gcd(d + 1, G₂₂'))`. -/
theorem three_layer_atomic_shifted_divisor_factorization_and_joint_window_ensemble_of_lt_Q₃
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
    -- 1. Unconditional three-factor (G₀₀, G₂₂, G₂₂') shifted-divisor window factorization
    ((∀ X M : ℕ,
        Nat.gcd X (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) =
          Nat.gcd X (Nat.gcd M G₀₀) * Nat.gcd X (Nat.gcd M G₂₂) * Nat.gcd X (Nat.gcd M G₂₂')) ∧
     ((1 ≤ t_a →
       Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
         Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₀₀) *
         Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) *
         Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂') ∧
       Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
         Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₀₀) *
         Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) *
         Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂') ∧
       Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
         Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₀₀) *
         Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) *
         Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂')) ∧
      (1 ≤ k_c → 1 ≤ u_c →
       Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
         Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) *
         Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) *
         Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂') ∧
       Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
         Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) *
         Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) *
         Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂') ∧
       Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
         Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) *
         Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) *
         Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂')))) ∧
    -- 2. 6-coprime universal modulus M and shifted-divisor (b + 1, d + 1) 5-factor atomic window factorization
    (Nat.Coprime p 6 → Nat.Coprime q 6 →
      ((∀ M : ℕ,
          Nat.gcd W_Ubar (Nat.gcd M G_all) =
            Nat.gcd tbar_a (Nat.gcd M G_tot) * Nat.gcd (tbar_a + 1) (Nat.gcd M G_tot') *
            Nat.gcd (2 * tbar_a + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
            Nat.gcd (2 * tbar_a - 1) (Nat.gcd M G₂₂) * Nat.gcd (2 * tbar_a + 3) (Nat.gcd M G₂₂') ∧
          (1 ≤ k_c →
           Nat.gcd W_Wbar (Nat.gcd M G_all) =
             Nat.gcd r_c (Nat.gcd M G_tot) * Nat.gcd (r_c + 1) (Nat.gcd M G_tot') *
             Nat.gcd (2 * r_c + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
             Nat.gcd (2 * r_c - 1) (Nat.gcd M G₂₂) * Nat.gcd (2 * r_c + 3) (Nat.gcd M G₂₂')) ∧
          (1 ≤ u_c →
           Nat.gcd W_W (Nat.gcd M G_all) =
             Nat.gcd (u_c + 1) (Nat.gcd M G_tot) * Nat.gcd u_c (Nat.gcd M G_tot') *
             Nat.gcd (2 * u_c + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
             Nat.gcd (2 * u_c + 3) (Nat.gcd M G₂₂) * Nat.gcd (2 * u_c - 1) (Nat.gcd M G₂₂')) ∧
          (1 ≤ t_a →
           Nat.gcd W_U (Nat.gcd M G_all) =
             Nat.gcd (t_a + 1) (Nat.gcd M G_tot) * Nat.gcd t_a (Nat.gcd M G_tot') *
             Nat.gcd (2 * t_a + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
             Nat.gcd (2 * t_a + 3) (Nat.gcd M G₂₂) * Nat.gcd (2 * t_a - 1) (Nat.gcd M G₂₂'))) ∧
       ((1 ≤ t_a →
         Nat.gcd W_U (Nat.gcd (b + 1) G_all) =
           Nat.gcd tbar_a (Nat.gcd (b + 1) G_tot) * Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G_tot') *
           Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * tbar_a - 1) (Nat.gcd (b + 1) G₂₂) * Nat.gcd (2 * tbar_a + 3) (Nat.gcd (b + 1) G₂₂') ∧
         Nat.gcd W_Ubar (Nat.gcd (b + 1) G_all) =
           Nat.gcd tbar_a (Nat.gcd (b + 1) G_tot) * Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G_tot') *
           Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * tbar_a - 1) (Nat.gcd (b + 1) G₂₂) * Nat.gcd (2 * tbar_a + 3) (Nat.gcd (b + 1) G₂₂') ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_all) =
           Nat.gcd tbar_a (Nat.gcd (b + 1) G_tot) * Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G_tot') *
           Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * tbar_a - 1) (Nat.gcd (b + 1) G₂₂) * Nat.gcd (2 * tbar_a + 3) (Nat.gcd (b + 1) G₂₂')) ∧
        (1 ≤ k_c → 1 ≤ u_c →
         Nat.gcd W_W (Nat.gcd (d + 1) G_all) =
           Nat.gcd r_c (Nat.gcd (d + 1) G_tot) * Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G_tot') *
           Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * r_c - 1) (Nat.gcd (d + 1) G₂₂) * Nat.gcd (2 * r_c + 3) (Nat.gcd (d + 1) G₂₂') ∧
         Nat.gcd W_Wbar (Nat.gcd (d + 1) G_all) =
           Nat.gcd r_c (Nat.gcd (d + 1) G_tot) * Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G_tot') *
           Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * r_c - 1) (Nat.gcd (d + 1) G₂₂) * Nat.gcd (2 * r_c + 3) (Nat.gcd (d + 1) G₂₂') ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_all) =
           Nat.gcd r_c (Nat.gcd (d + 1) G_tot) * Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G_tot') *
           Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * r_c - 1) (Nat.gcd (d + 1) G₂₂) * Nat.gcd (2 * r_c + 3) (Nat.gcd (d + 1) G₂₂'))))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c G₀₀ G₀₁ G₁₀ G₂₂ G_tot G₀₁' G₁₀' G₂₂' G_tot' G_all
    Q_U S_U Q_Ubar S_Ubar Q_W S_W Q_Wbar S_Wbar W_U W_Ubar W_W W_Wbar hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hrc_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_317 := three_layer_exact_fourfold_and_threefold_global_remainder_gcd_decompositions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_formI := h_317.1.2.1
  have h_formII := h_317.1.2.2
  clear h_317
  have h_346 := three_layer_complementary_quartet_coprimality_and_window_tot_prime_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_00_22' : Nat.Coprime G₀₀ G₂₂' := h_346.1.1.1.2.2
  clear h_346
  have h_349 := three_layer_seven_component_global_grid_and_cross_quartet_intersection_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hc_22_22' : Nat.Coprime G₂₂ G₂₂' := h_349.1.1.1.2.2.2.2
  clear h_349
  have hc_q_2q1 : Nat.Coprime q (2 * q + 1) := by
    rw [show 2 * q + 1 = 1 + 2 * q by ring, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right q
  have hc_00_22 : Nat.Coprime G₀₀ G₂₂ :=
    (hc_q_2q1.coprime_dvd_left (Nat.gcd_dvd_right p q)).coprime_dvd_right
      (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1))
  have h_352 := three_layer_seven_component_odd_global_ensemble_and_consecutive_triple_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_352_odd := h_352.1.2
  clear h_352
  have h_357 := three_layer_six_coprime_anti_diagonal_collapse_and_five_factor_window_ensemble_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_mul_002222' := h_357.2.1
  have h_357_five := h_357.2.2
  clear h_357
  have h_360 := three_layer_form_two_reflection_and_shifted_divisor_window_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_360_pr_G22 := h_360.1.2.1.1
  have h_360_pr_G22' := h_360.1.2.1.2
  have h_360_fl_G22 := h_360.1.2.2.1
  have h_360_fl_G22' := h_360.1.2.2.2
  clear h_360
  have h_361 := three_layer_form_one_shifted_reflection_and_full_ensemble_window_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_361_pr := h_361.1.2.1
  have h_361_fl := h_361.1.2.2
  have h_361_part3 := h_361.2
  clear h_361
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
  -- 1. Unconditional three-factor (G₀₀, G₂₂, G₂₂') shifted-divisor window factorization
  have h_part1_mul : ∀ X M : ℕ,
      Nat.gcd X (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) =
        Nat.gcd X (Nat.gcd M G₀₀) * Nat.gcd X (Nat.gcd M G₂₂) * Nat.gcd X (Nat.gcd M G₂₂') := by
    intro X M
    have hc1 : Nat.Coprime (Nat.gcd M G₀₀) (Nat.gcd M G₂₂) :=
      (hc_00_22.coprime_dvd_left (Nat.gcd_dvd_right M G₀₀)).coprime_dvd_right (Nat.gcd_dvd_right M G₂₂)
    have hc2 : Nat.Coprime (Nat.gcd M G₀₀) (Nat.gcd M G₂₂') :=
      (hc_00_22'.coprime_dvd_left (Nat.gcd_dvd_right M G₀₀)).coprime_dvd_right (Nat.gcd_dvd_right M G₂₂')
    have hc3 : Nat.Coprime (Nat.gcd M G₂₂) (Nat.gcd M G₂₂') :=
      (hc_22_22'.coprime_dvd_left (Nat.gcd_dvd_right M G₂₂)).coprime_dvd_right (Nat.gcd_dvd_right M G₂₂')
    rw [h_mul_002222' M,
        h_gcd_mul_right X (Nat.gcd M G₀₀ * Nat.gcd M G₂₂) (Nat.gcd M G₂₂') (hc2.mul_left hc3),
        h_gcd_mul_right X (Nat.gcd M G₀₀) (Nat.gcd M G₂₂) hc1]
  have h_part1_pr : 1 ≤ t_a →
      Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₀₀) *
        Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) *
        Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂') ∧
      Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₀₀) *
        Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) *
        Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂') ∧
      Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₀₀) *
        Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) *
        Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂') := by
    intro hta
    have h1 : Nat.gcd W_U (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₀₀) *
        Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) *
        Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂') := by
      rw [h_part1_mul W_U (b + 1), h_361_pr.2.1.1, h_360_pr_G22.2.1, (h_360_pr_G22' hta).2.1.1]
    have h2 : Nat.gcd W_Ubar (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₀₀) *
        Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) *
        Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂') :=
      (h_361_pr.2.2.2 hta).1.symm.trans h1
    have h3 : Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) =
        Nat.gcd (tbar_a * (tbar_a + 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₀₀) *
        Nat.gcd (tbar_a * (2 * tbar_a - 1) * (2 * tbar_a + 1)) (Nat.gcd (b + 1) G₂₂) *
        Nat.gcd (t_a * (2 * t_a - 1) * (2 * t_a + 1)) (Nat.gcd (b + 1) G₂₂') :=
      (h_361_pr.2.2.2 hta).2.trans h1
    exact ⟨h1, h2, h3⟩
  have h_part1_fl : 1 ≤ k_c → 1 ≤ u_c →
      Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) *
        Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) *
        Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂') ∧
      Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) *
        Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) *
        Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂') ∧
      Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) *
        Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) *
        Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂') := by
    intro hkc huc
    have h1 : Nat.gcd W_W (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) *
        Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) *
        Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂') := by
      rw [h_part1_mul W_W (d + 1), (h_361_fl.2.1 hkc).1.1, (h_360_fl_G22.2 hkc).1,
          ((h_360_fl_G22' huc).2 hkc).1.1]
    have h2 : Nat.gcd W_Wbar (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) *
        Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) *
        Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂') :=
      (h_361_fl.2.2 hkc huc).1.symm.trans h1
    have h3 : Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) =
        Nat.gcd (r_c * (r_c + 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₀₀) *
        Nat.gcd (r_c * (2 * r_c - 1) * (2 * r_c + 1)) (Nat.gcd (d + 1) G₂₂) *
        Nat.gcd (u_c * (2 * u_c - 1) * (2 * u_c + 1)) (Nat.gcd (d + 1) G₂₂') :=
      (h_361_fl.2.2 hkc huc).2.trans h1
    exact ⟨h1, h2, h3⟩
  -- 2. 6-coprime universal modulus M and shifted-divisor (b + 1, d + 1) 5-factor atomic window factorization
  have h_five_factor_mod : ∀ x G₁ G₂ G₃ H₁ H₂ M : ℕ,
      1 ≤ x →
      Nat.Coprime G₁ H₂ →
      Nat.Coprime G₂ H₁ →
      Nat.Coprime H₁ H₂ →
      Nat.gcd
        (Nat.gcd x G₁ * Nat.gcd (x + 1) G₂ * Nat.gcd (2 * x + 1) G₃ *
         Nat.gcd (2 * x - 1) H₁ * Nat.gcd (2 * x + 3) H₂) M =
        Nat.gcd x (Nat.gcd M G₁) * Nat.gcd (x + 1) (Nat.gcd M G₂) *
        Nat.gcd (2 * x + 1) (Nat.gcd M G₃) * Nat.gcd (2 * x - 1) (Nat.gcd M H₁) *
        Nat.gcd (2 * x + 3) (Nat.gcd M H₂) := by
    intro x G₁ G₂ G₃ H₁ H₂ M hx hcG1H2 hcG2H1 hcH1H2
    have hc_x_x1 : Nat.Coprime x (x + 1) :=
      (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right x)
    have hc_x_2x1 : Nat.Coprime x (2 * x + 1) := by
      rw [show 2 * x + 1 = 1 + 2 * x by ring, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right x
    have hc_x1_2x1 : Nat.Coprime (x + 1) (2 * x + 1) := by
      rw [show 2 * x + 1 = x + (x + 1) by ring, Nat.coprime_add_self_right]
      exact hc_x_x1.symm
    have hc_k_2k_sub1 : ∀ k : ℕ, 1 ≤ k → Nat.Coprime k (2 * k - 1) := by
      intro k hk
      rw [Nat.Coprime]
      apply Nat.dvd_one.mp
      have h1 : Nat.gcd k (2 * k - 1) ∣ 2 * k := dvd_mul_of_dvd_right (Nat.gcd_dvd_left k _) 2
      have h2 : Nat.gcd k (2 * k - 1) ∣ 2 * k - 1 := Nat.gcd_dvd_right k _
      have h3 : (2 * k - 1) + 1 = 2 * k := by omega
      exact (Nat.dvd_add_right h2).mp (h3 ▸ h1)
    have hc_2k_sub1_2k1 : ∀ k : ℕ, 1 ≤ k → Nat.Coprime (2 * k - 1) (2 * k + 1) := by
      intro k hk
      rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, Nat.coprime_self_add_right,
          show 2 * k - 1 = 1 + (k - 1) * 2 by omega, Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left 2
    have hc_x_2x_sub1 : Nat.Coprime x (2 * x - 1) := hc_k_2k_sub1 x hx
    have hc_2x_sub1_2x1 : Nat.Coprime (2 * x - 1) (2 * x + 1) := hc_2k_sub1_2k1 x hx
    have hc_x1_2x3 : Nat.Coprime (x + 1) (2 * x + 3) := by
      rw [show 2 * x + 3 = 1 + 2 * (x + 1) by ring, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right (x + 1)
    have hc_2x1_2x3 : Nat.Coprime (2 * x + 1) (2 * x + 3) := by
      have h := hc_2k_sub1_2k1 (x + 1) (Nat.succ_pos x)
      rwa [show 2 * (x + 1) - 1 = 2 * x + 1 by omega,
           show 2 * (x + 1) + 1 = 2 * x + 3 by ring] at h
    have hc12 : Nat.Coprime (Nat.gcd x G₁) (Nat.gcd (x + 1) G₂) :=
      (hc_x_x1.coprime_dvd_left (Nat.gcd_dvd_left x G₁)).coprime_dvd_right (Nat.gcd_dvd_left (x + 1) G₂)
    have hc13 : Nat.Coprime (Nat.gcd x G₁) (Nat.gcd (2 * x + 1) G₃) :=
      (hc_x_2x1.coprime_dvd_left (Nat.gcd_dvd_left x G₁)).coprime_dvd_right (Nat.gcd_dvd_left (2 * x + 1) G₃)
    have hc23 : Nat.Coprime (Nat.gcd (x + 1) G₂) (Nat.gcd (2 * x + 1) G₃) :=
      (hc_x1_2x1.coprime_dvd_left (Nat.gcd_dvd_left (x + 1) G₂)).coprime_dvd_right (Nat.gcd_dvd_left (2 * x + 1) G₃)
    have hc14 : Nat.Coprime (Nat.gcd x G₁) (Nat.gcd (2 * x - 1) H₁) :=
      (hc_x_2x_sub1.coprime_dvd_left (Nat.gcd_dvd_left x G₁)).coprime_dvd_right (Nat.gcd_dvd_left (2 * x - 1) H₁)
    have hc24 : Nat.Coprime (Nat.gcd (x + 1) G₂) (Nat.gcd (2 * x - 1) H₁) :=
      (hcG2H1.coprime_dvd_left (Nat.gcd_dvd_right (x + 1) G₂)).coprime_dvd_right (Nat.gcd_dvd_right (2 * x - 1) H₁)
    have hc34 : Nat.Coprime (Nat.gcd (2 * x + 1) G₃) (Nat.gcd (2 * x - 1) H₁) :=
      (hc_2x_sub1_2x1.symm.coprime_dvd_left (Nat.gcd_dvd_left (2 * x + 1) G₃)).coprime_dvd_right (Nat.gcd_dvd_left (2 * x - 1) H₁)
    have hc15 : Nat.Coprime (Nat.gcd x G₁) (Nat.gcd (2 * x + 3) H₂) :=
      (hcG1H2.coprime_dvd_left (Nat.gcd_dvd_right x G₁)).coprime_dvd_right (Nat.gcd_dvd_right (2 * x + 3) H₂)
    have hc25 : Nat.Coprime (Nat.gcd (x + 1) G₂) (Nat.gcd (2 * x + 3) H₂) :=
      (hc_x1_2x3.coprime_dvd_left (Nat.gcd_dvd_left (x + 1) G₂)).coprime_dvd_right (Nat.gcd_dvd_left (2 * x + 3) H₂)
    have hc35 : Nat.Coprime (Nat.gcd (2 * x + 1) G₃) (Nat.gcd (2 * x + 3) H₂) :=
      (hc_2x1_2x3.coprime_dvd_left (Nat.gcd_dvd_left (2 * x + 1) G₃)).coprime_dvd_right (Nat.gcd_dvd_left (2 * x + 3) H₂)
    have hc45 : Nat.Coprime (Nat.gcd (2 * x - 1) H₁) (Nat.gcd (2 * x + 3) H₂) :=
      (hcH1H2.coprime_dvd_left (Nat.gcd_dvd_right (2 * x - 1) H₁)).coprime_dvd_right (Nat.gcd_dvd_right (2 * x + 3) H₂)
    have hc12_3 : Nat.Coprime (Nat.gcd x G₁ * Nat.gcd (x + 1) G₂) (Nat.gcd (2 * x + 1) G₃) :=
      hc13.mul_left hc23
    have hc123_4 : Nat.Coprime (Nat.gcd x G₁ * Nat.gcd (x + 1) G₂ * Nat.gcd (2 * x + 1) G₃)
        (Nat.gcd (2 * x - 1) H₁) :=
      (hc14.mul_left hc24).mul_left hc34
    have hc1234_5 : Nat.Coprime
        (Nat.gcd x G₁ * Nat.gcd (x + 1) G₂ * Nat.gcd (2 * x + 1) G₃ * Nat.gcd (2 * x - 1) H₁)
        (Nat.gcd (2 * x + 3) H₂) :=
      ((hc15.mul_left hc25).mul_left hc35).mul_left hc45
    rw [h_gcd_mul_left _ _ M hc1234_5,
        h_gcd_mul_left _ _ M hc123_4,
        h_gcd_mul_left _ _ M hc12_3,
        h_gcd_mul_left _ _ M hc12,
        Nat.gcd_assoc, Nat.gcd_comm G₁ M,
        Nat.gcd_assoc, Nat.gcd_comm G₂ M,
        Nat.gcd_assoc, Nat.gcd_comm G₃ M,
        Nat.gcd_assoc, Nat.gcd_comm H₁ M,
        Nat.gcd_assoc, Nat.gcd_comm H₂ M]
  have h_part2 : Nat.Coprime p 6 → Nat.Coprime q 6 →
      ((∀ M : ℕ,
          Nat.gcd W_Ubar (Nat.gcd M G_all) =
            Nat.gcd tbar_a (Nat.gcd M G_tot) * Nat.gcd (tbar_a + 1) (Nat.gcd M G_tot') *
            Nat.gcd (2 * tbar_a + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
            Nat.gcd (2 * tbar_a - 1) (Nat.gcd M G₂₂) * Nat.gcd (2 * tbar_a + 3) (Nat.gcd M G₂₂') ∧
          (1 ≤ k_c →
           Nat.gcd W_Wbar (Nat.gcd M G_all) =
             Nat.gcd r_c (Nat.gcd M G_tot) * Nat.gcd (r_c + 1) (Nat.gcd M G_tot') *
             Nat.gcd (2 * r_c + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
             Nat.gcd (2 * r_c - 1) (Nat.gcd M G₂₂) * Nat.gcd (2 * r_c + 3) (Nat.gcd M G₂₂')) ∧
          (1 ≤ u_c →
           Nat.gcd W_W (Nat.gcd M G_all) =
             Nat.gcd (u_c + 1) (Nat.gcd M G_tot) * Nat.gcd u_c (Nat.gcd M G_tot') *
             Nat.gcd (2 * u_c + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
             Nat.gcd (2 * u_c + 3) (Nat.gcd M G₂₂) * Nat.gcd (2 * u_c - 1) (Nat.gcd M G₂₂')) ∧
          (1 ≤ t_a →
           Nat.gcd W_U (Nat.gcd M G_all) =
             Nat.gcd (t_a + 1) (Nat.gcd M G_tot) * Nat.gcd t_a (Nat.gcd M G_tot') *
             Nat.gcd (2 * t_a + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
             Nat.gcd (2 * t_a + 3) (Nat.gcd M G₂₂) * Nat.gcd (2 * t_a - 1) (Nat.gcd M G₂₂'))) ∧
       ((1 ≤ t_a →
         Nat.gcd W_U (Nat.gcd (b + 1) G_all) =
           Nat.gcd tbar_a (Nat.gcd (b + 1) G_tot) * Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G_tot') *
           Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * tbar_a - 1) (Nat.gcd (b + 1) G₂₂) * Nat.gcd (2 * tbar_a + 3) (Nat.gcd (b + 1) G₂₂') ∧
         Nat.gcd W_Ubar (Nat.gcd (b + 1) G_all) =
           Nat.gcd tbar_a (Nat.gcd (b + 1) G_tot) * Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G_tot') *
           Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * tbar_a - 1) (Nat.gcd (b + 1) G₂₂) * Nat.gcd (2 * tbar_a + 3) (Nat.gcd (b + 1) G₂₂') ∧
         Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_all) =
           Nat.gcd tbar_a (Nat.gcd (b + 1) G_tot) * Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G_tot') *
           Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * tbar_a - 1) (Nat.gcd (b + 1) G₂₂) * Nat.gcd (2 * tbar_a + 3) (Nat.gcd (b + 1) G₂₂')) ∧
        (1 ≤ k_c → 1 ≤ u_c →
         Nat.gcd W_W (Nat.gcd (d + 1) G_all) =
           Nat.gcd r_c (Nat.gcd (d + 1) G_tot) * Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G_tot') *
           Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * r_c - 1) (Nat.gcd (d + 1) G₂₂) * Nat.gcd (2 * r_c + 3) (Nat.gcd (d + 1) G₂₂') ∧
         Nat.gcd W_Wbar (Nat.gcd (d + 1) G_all) =
           Nat.gcd r_c (Nat.gcd (d + 1) G_tot) * Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G_tot') *
           Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * r_c - 1) (Nat.gcd (d + 1) G₂₂) * Nat.gcd (2 * r_c + 3) (Nat.gcd (d + 1) G₂₂') ∧
         Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_all) =
           Nat.gcd r_c (Nat.gcd (d + 1) G_tot) * Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G_tot') *
           Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * r_c - 1) (Nat.gcd (d + 1) G₂₂) * Nat.gcd (2 * r_c + 3) (Nat.gcd (d + 1) G₂₂')))) := by
    intro hp6 hq6
    have hp2 : Nat.Coprime p 2 := hp6.coprime_dvd_right ⟨3, rfl⟩
    have hq2 : Nat.Coprime q 2 := hq6.coprime_dvd_right ⟨3, rfl⟩
    have hp3 : Nat.Coprime p 3 := hp6.coprime_dvd_right ⟨2, by ring⟩
    have hq3 : Nat.Coprime q 3 := hq6.coprime_dvd_right ⟨2, by ring⟩
    have h_five := h_357_five hp2 hq2 hp3 hq3
    have hc_tot_tot' : Nat.Coprime (G₀₁ * G₁₀ * G₂₂) (G₀₁' * G₁₀' * G₂₂') :=
      (h_352_odd hp2 hq2).1.2.2
    have hc_Gtot_22' : Nat.Coprime G_tot G₂₂' := by
      rw [show G_tot = G₀₀ * (G₀₁ * G₁₀ * G₂₂) by show G₀₀ * G₀₁ * G₁₀ * G₂₂ = _; ring]
      exact hc_00_22'.mul_left (hc_tot_tot'.coprime_dvd_right (dvd_mul_left G₂₂' (G₀₁' * G₁₀')))
    have hc_Gtot'_22 : Nat.Coprime G_tot' G₂₂ := by
      rw [show G_tot' = G₀₀ * (G₀₁' * G₁₀' * G₂₂') by show G₀₀ * G₀₁' * G₁₀' * G₂₂' = _; ring]
      exact hc_00_22.mul_left (hc_tot_tot'.symm.coprime_dvd_right (dvd_mul_left G₂₂ (G₀₁ * G₁₀)))
    have h_mod_M : ∀ M : ℕ,
        Nat.gcd W_Ubar (Nat.gcd M G_all) =
          Nat.gcd tbar_a (Nat.gcd M G_tot) * Nat.gcd (tbar_a + 1) (Nat.gcd M G_tot') *
          Nat.gcd (2 * tbar_a + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
          Nat.gcd (2 * tbar_a - 1) (Nat.gcd M G₂₂) * Nat.gcd (2 * tbar_a + 3) (Nat.gcd M G₂₂') ∧
        (1 ≤ k_c →
         Nat.gcd W_Wbar (Nat.gcd M G_all) =
           Nat.gcd r_c (Nat.gcd M G_tot) * Nat.gcd (r_c + 1) (Nat.gcd M G_tot') *
           Nat.gcd (2 * r_c + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * r_c - 1) (Nat.gcd M G₂₂) * Nat.gcd (2 * r_c + 3) (Nat.gcd M G₂₂')) ∧
        (1 ≤ u_c →
         Nat.gcd W_W (Nat.gcd M G_all) =
           Nat.gcd (u_c + 1) (Nat.gcd M G_tot) * Nat.gcd u_c (Nat.gcd M G_tot') *
           Nat.gcd (2 * u_c + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * u_c + 3) (Nat.gcd M G₂₂) * Nat.gcd (2 * u_c - 1) (Nat.gcd M G₂₂')) ∧
        (1 ≤ t_a →
         Nat.gcd W_U (Nat.gcd M G_all) =
           Nat.gcd (t_a + 1) (Nat.gcd M G_tot) * Nat.gcd t_a (Nat.gcd M G_tot') *
           Nat.gcd (2 * t_a + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
           Nat.gcd (2 * t_a + 3) (Nat.gcd M G₂₂) * Nat.gcd (2 * t_a - 1) (Nat.gcd M G₂₂')) := by
      intro M
      have h_Ubar : Nat.gcd W_Ubar (Nat.gcd M G_all) =
          Nat.gcd tbar_a (Nat.gcd M G_tot) * Nat.gcd (tbar_a + 1) (Nat.gcd M G_tot') *
          Nat.gcd (2 * tbar_a + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
          Nat.gcd (2 * tbar_a - 1) (Nat.gcd M G₂₂) * Nat.gcd (2 * tbar_a + 3) (Nat.gcd M G₂₂') := by
        rw [Nat.gcd_comm M G_all, ← Nat.gcd_assoc, h_five.1]
        exact h_five_factor_mod tbar_a G_tot G_tot' (G₀₀ * G₂₂ * G₂₂') G₂₂ G₂₂' M
          htbar_pos hc_Gtot_22' hc_Gtot'_22 hc_22_22'
      have h_Wbar : 1 ≤ k_c →
          Nat.gcd W_Wbar (Nat.gcd M G_all) =
            Nat.gcd r_c (Nat.gcd M G_tot) * Nat.gcd (r_c + 1) (Nat.gcd M G_tot') *
            Nat.gcd (2 * r_c + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
            Nat.gcd (2 * r_c - 1) (Nat.gcd M G₂₂) * Nat.gcd (2 * r_c + 3) (Nat.gcd M G₂₂') := by
        intro hkc
        rw [Nat.gcd_comm M G_all, ← Nat.gcd_assoc, h_five.2.1 hkc]
        exact h_five_factor_mod r_c G_tot G_tot' (G₀₀ * G₂₂ * G₂₂') G₂₂ G₂₂' M
          hrc_pos hc_Gtot_22' hc_Gtot'_22 hc_22_22'
      have h_W : 1 ≤ u_c →
          Nat.gcd W_W (Nat.gcd M G_all) =
            Nat.gcd (u_c + 1) (Nat.gcd M G_tot) * Nat.gcd u_c (Nat.gcd M G_tot') *
            Nat.gcd (2 * u_c + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
            Nat.gcd (2 * u_c + 3) (Nat.gcd M G₂₂) * Nat.gcd (2 * u_c - 1) (Nat.gcd M G₂₂') := by
        intro huc
        have h_eq : Nat.gcd W_W G_all =
            Nat.gcd u_c G_tot' * Nat.gcd (u_c + 1) G_tot *
            Nat.gcd (2 * u_c + 1) (G₀₀ * G₂₂ * G₂₂') *
            Nat.gcd (2 * u_c - 1) G₂₂' * Nat.gcd (2 * u_c + 3) G₂₂ := by
          rw [h_five.2.2.1 huc]; ring
        have hm := h_five_factor_mod u_c G_tot' G_tot (G₀₀ * G₂₂ * G₂₂') G₂₂' G₂₂ M
          huc hc_Gtot'_22 hc_Gtot_22' hc_22_22'.symm
        rw [Nat.gcd_comm M G_all, ← Nat.gcd_assoc, h_eq, hm]
        ring
      have h_U : 1 ≤ t_a →
          Nat.gcd W_U (Nat.gcd M G_all) =
            Nat.gcd (t_a + 1) (Nat.gcd M G_tot) * Nat.gcd t_a (Nat.gcd M G_tot') *
            Nat.gcd (2 * t_a + 1) (Nat.gcd M (G₀₀ * G₂₂ * G₂₂')) *
            Nat.gcd (2 * t_a + 3) (Nat.gcd M G₂₂) * Nat.gcd (2 * t_a - 1) (Nat.gcd M G₂₂') := by
        intro hta
        have h_eq : Nat.gcd W_U G_all =
            Nat.gcd t_a G_tot' * Nat.gcd (t_a + 1) G_tot *
            Nat.gcd (2 * t_a + 1) (G₀₀ * G₂₂ * G₂₂') *
            Nat.gcd (2 * t_a - 1) G₂₂' * Nat.gcd (2 * t_a + 3) G₂₂ := by
          rw [h_five.2.2.2 hta]; ring
        have hm := h_five_factor_mod t_a G_tot' G_tot (G₀₀ * G₂₂ * G₂₂') G₂₂' G₂₂ M
          hta hc_Gtot'_22 hc_Gtot_22' hc_22_22'.symm
        rw [Nat.gcd_comm M G_all, ← Nat.gcd_assoc, h_eq, hm]
        ring
      exact ⟨h_Ubar, h_Wbar, h_W, h_U⟩
    have h_inv_all := h_361_part3 hp6 hq6
    have h_b1_all : 1 ≤ t_a →
        Nat.gcd W_U (Nat.gcd (b + 1) G_all) =
          Nat.gcd tbar_a (Nat.gcd (b + 1) G_tot) * Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G_tot') *
          Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) *
          Nat.gcd (2 * tbar_a - 1) (Nat.gcd (b + 1) G₂₂) * Nat.gcd (2 * tbar_a + 3) (Nat.gcd (b + 1) G₂₂') ∧
        Nat.gcd W_Ubar (Nat.gcd (b + 1) G_all) =
          Nat.gcd tbar_a (Nat.gcd (b + 1) G_tot) * Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G_tot') *
          Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) *
          Nat.gcd (2 * tbar_a - 1) (Nat.gcd (b + 1) G₂₂) * Nat.gcd (2 * tbar_a + 3) (Nat.gcd (b + 1) G₂₂') ∧
        Nat.gcd (Nat.gcd W_U W_Ubar) (Nat.gcd (b + 1) G_all) =
          Nat.gcd tbar_a (Nat.gcd (b + 1) G_tot) * Nat.gcd (tbar_a + 1) (Nat.gcd (b + 1) G_tot') *
          Nat.gcd (2 * tbar_a + 1) (Nat.gcd (b + 1) (G₀₀ * G₂₂ * G₂₂')) *
          Nat.gcd (2 * tbar_a - 1) (Nat.gcd (b + 1) G₂₂) * Nat.gcd (2 * tbar_a + 3) (Nat.gcd (b + 1) G₂₂') := by
      intro hta
      have h_Ubar := (h_mod_M (b + 1)).1
      have h_U := (h_inv_all.1.2 hta).2.1.trans h_Ubar
      have h_joint := (h_inv_all.1.2 hta).2.2.trans h_U
      exact ⟨h_U, h_Ubar, h_joint⟩
    have h_d1_all : 1 ≤ k_c → 1 ≤ u_c →
        Nat.gcd W_W (Nat.gcd (d + 1) G_all) =
          Nat.gcd r_c (Nat.gcd (d + 1) G_tot) * Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G_tot') *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) *
          Nat.gcd (2 * r_c - 1) (Nat.gcd (d + 1) G₂₂) * Nat.gcd (2 * r_c + 3) (Nat.gcd (d + 1) G₂₂') ∧
        Nat.gcd W_Wbar (Nat.gcd (d + 1) G_all) =
          Nat.gcd r_c (Nat.gcd (d + 1) G_tot) * Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G_tot') *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) *
          Nat.gcd (2 * r_c - 1) (Nat.gcd (d + 1) G₂₂) * Nat.gcd (2 * r_c + 3) (Nat.gcd (d + 1) G₂₂') ∧
        Nat.gcd (Nat.gcd W_W W_Wbar) (Nat.gcd (d + 1) G_all) =
          Nat.gcd r_c (Nat.gcd (d + 1) G_tot) * Nat.gcd (r_c + 1) (Nat.gcd (d + 1) G_tot') *
          Nat.gcd (2 * r_c + 1) (Nat.gcd (d + 1) (G₀₀ * G₂₂ * G₂₂')) *
          Nat.gcd (2 * r_c - 1) (Nat.gcd (d + 1) G₂₂) * Nat.gcd (2 * r_c + 3) (Nat.gcd (d + 1) G₂₂') := by
      intro hkc huc
      have h_Wbar := (h_mod_M (d + 1)).2.1 hkc
      have h_W := (h_inv_all.2.2 hkc huc).2.1.trans h_Wbar
      have h_joint := (h_inv_all.2.2 hkc huc).2.2.trans h_W
      exact ⟨h_W, h_Wbar, h_joint⟩
    exact ⟨h_mod_M, ⟨h_b1_all, h_d1_all⟩⟩
  exact ⟨⟨h_part1_mul, ⟨h_part1_pr, h_part1_fl⟩⟩, h_part2⟩

end Erdos972
