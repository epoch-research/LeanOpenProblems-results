import Submission.ContinuedFractionFloor

/-!
# Cross-Domain Sieve & Four-Quadrant Conservation for Erdős Problem 972

This module continues the structural cross-domain cofactor, unimodular determinant,
and sieve theory on `[1, Q₃)` from `Submission.ContinuedFractionFloor`.
-/

namespace Erdos972

/-- **Cross-Domain Four-Quadrant, Half-Quadrant, and Diagonal Sum Conservation on `[1, Q₃)`**:
Under the standard hypotheses on `[1, Q₃)` with `p = a * b` (`0 < b`) and
`q = ⌊α * p⌋₊ = c * d` (`0 < d`), let `q_a = ⌊α * a⌋₊`, `k_c = ⌊(1 / α) * c⌋₊`, `p_c = k_c + 1`:
1. **Four-Quadrant Cross-Domain Product Sum Conservation Laws**:
   - `w_a * w_c + w_a * v_c + wbar_a * w_c + wbar_a * v_c = Q₂ * P₂`
   - `w_a * s_c + w_a * z_c + wbar_a * s_c + wbar_a * z_c = Q₂ * P₃`
   - `s_a * w_c + s_a * v_c + sbar_a * w_c + sbar_a * v_c = Q₃ * P₂`
   - `s_a * s_c + s_a * z_c + sbar_a * s_c + sbar_a * z_c = Q₃ * P₃`
   - `(w_a * s_c + w_a * z_c + wbar_a * s_c + wbar_a * z_c) = (s_a * w_c + s_a * v_c + sbar_a * w_c + sbar_a * v_c) + 1`
2. **Half-Quadrant (Row & Column) Cross-Domain Sum Identities**:
   - Primal row sums:
     `w_a * w_c + wbar_a * w_c = Q₂ * w_c`, `w_a * v_c + wbar_a * v_c = Q₂ * v_c`,
     `w_a * s_c + wbar_a * s_c = Q₂ * s_c`, `w_a * z_c + wbar_a * z_c = Q₂ * z_c`,
     `s_a * w_c + sbar_a * w_c = Q₃ * w_c`, `s_a * v_c + sbar_a * v_c = Q₃ * v_c`,
     `s_a * s_c + sbar_a * s_c = Q₃ * s_c`, `s_a * z_c + sbar_a * z_c = Q₃ * z_c`.
   - Dual column sums:
     `w_a * w_c + w_a * v_c = w_a * P₂`, `wbar_a * w_c + wbar_a * v_c = wbar_a * P₂`,
     `w_a * s_c + w_a * z_c = w_a * P₃`, `wbar_a * s_c + wbar_a * z_c = wbar_a * P₃`,
     `s_a * w_c + s_a * v_c = s_a * P₂`, `sbar_a * w_c + sbar_a * v_c = sbar_a * P₂`,
     `s_a * s_c + s_a * z_c = s_a * P₃`, `sbar_a * s_c + sbar_a * z_c = sbar_a * P₃`.
3. **Cross-Corner Factor Exchange Identities (`d`, `b`, and `b * d` levels)**:
   - `(s_a * v_c + sbar_a * w_c) * d + a * tbar_a + (q_a + 1) * u_c = (w_a * z_c + wbar_a * s_c) * d + a * t_a + q_a * r_c`
   - `(s_a * v_c + sbar_a * w_c) * b + p_c * tbar_a + c * u_c = (w_a * z_c + wbar_a * s_c) * b + k_c * t_a + c * r_c`
   - `(s_a * v_c + sbar_a * w_c) * (b * d) + p * tbar_a + q * u_c + tbar_a * u_c + t_a * r_c = (w_a * z_c + wbar_a * s_c) * (b * d) + p * t_a + q * r_c`
   - `(w_a * s_c + wbar_a * z_c) * d + a * tbar_a + q_a * u_c = (s_a * w_c + sbar_a * v_c) * d + a * t_a + (q_a + 1) * r_c`
   - `(w_a * s_c + wbar_a * z_c) * b + c * u_c + k_c * tbar_a = (s_a * w_c + sbar_a * v_c) * b + p_c * t_a + c * r_c`
   - `(w_a * s_c + wbar_a * z_c) * (b * d) + p * tbar_a + q * u_c = (s_a * w_c + sbar_a * v_c) * (b * d) + p * t_a + q * r_c + t_a * u_c + tbar_a * r_c`
4. **Diagonal and Anti-Diagonal Quadratic Product Sum Conservation on `b * d`**:
   - `(w_a * w_c + wbar_a * v_c) * (b * d) + (Q₂ * tbar_a + P₂ * r_c) * w_p = P₂ * Q₂ * (t_a * u_c + tbar_a * r_c) + (Q₂ * t_a + P₂ * u_c + 2 * w_p) * w_p`
   - `(w_a * v_c + wbar_a * w_c) * (b * d) + (Q₂ * t_a + P₂ * u_c + 2 * w_p) * w_p = P₂ * Q₂ * (t_a * r_c + tbar_a * u_c) + (Q₂ * tbar_a + P₂ * r_c) * w_p`
   - `(s_a * s_c + sbar_a * z_c) * (b * d) + (Q₃ * tbar_a + P₃ * r_c) * s_p = P₃ * Q₃ * (t_a * u_c + tbar_a * r_c) + (Q₃ * t_a + P₃ * u_c + 2 * s_p) * s_p`
   - `(s_a * z_c + sbar_a * s_c) * (b * d) + (Q₃ * t_a + P₃ * u_c + 2 * s_p) * s_p = P₃ * Q₃ * (t_a * r_c + tbar_a * u_c) + (Q₃ * tbar_a + P₃ * r_c) * s_p` -/
theorem cross_domain_four_quadrant_and_diagonal_sum_conservation_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α)
    (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ (Q₂ ∣ p))
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) (hq_fac : ⌊α * (p : ℝ)⌋₊ = c * d) :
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
    (w_a * w_c + w_a * v_c + wbar_a * w_c + wbar_a * v_c = Q₂ * P₂ ∧
     w_a * s_c + w_a * z_c + wbar_a * s_c + wbar_a * z_c = Q₂ * P₃ ∧
     s_a * w_c + s_a * v_c + sbar_a * w_c + sbar_a * v_c = Q₃ * P₂ ∧
     s_a * s_c + s_a * z_c + sbar_a * s_c + sbar_a * z_c = Q₃ * P₃ ∧
     w_a * s_c + w_a * z_c + wbar_a * s_c + wbar_a * z_c =
       s_a * w_c + s_a * v_c + sbar_a * w_c + sbar_a * v_c + 1) ∧
    ((w_a * w_c + wbar_a * w_c = Q₂ * w_c ∧ w_a * v_c + wbar_a * v_c = Q₂ * v_c ∧
      w_a * s_c + wbar_a * s_c = Q₂ * s_c ∧ w_a * z_c + wbar_a * z_c = Q₂ * z_c ∧
      s_a * w_c + sbar_a * w_c = Q₃ * w_c ∧ s_a * v_c + sbar_a * v_c = Q₃ * v_c ∧
      s_a * s_c + sbar_a * s_c = Q₃ * s_c ∧ s_a * z_c + sbar_a * z_c = Q₃ * z_c) ∧
     (w_a * w_c + w_a * v_c = w_a * P₂ ∧ wbar_a * w_c + wbar_a * v_c = wbar_a * P₂ ∧
      w_a * s_c + w_a * z_c = w_a * P₃ ∧ wbar_a * s_c + wbar_a * z_c = wbar_a * P₃ ∧
      s_a * w_c + s_a * v_c = s_a * P₂ ∧ sbar_a * w_c + sbar_a * v_c = sbar_a * P₂ ∧
      s_a * s_c + s_a * z_c = s_a * P₃ ∧ sbar_a * s_c + sbar_a * z_c = sbar_a * P₃)) ∧
    ((s_a * v_c + sbar_a * w_c) * d + a * tbar_a + (q_a + 1) * u_c =
       (w_a * z_c + wbar_a * s_c) * d + a * t_a + q_a * r_c ∧
     (s_a * v_c + sbar_a * w_c) * b + p_c * tbar_a + c * u_c =
       (w_a * z_c + wbar_a * s_c) * b + k_c * t_a + c * r_c ∧
     (s_a * v_c + sbar_a * w_c) * (b * d) + p * tbar_a + q * u_c + tbar_a * u_c + t_a * r_c =
       (w_a * z_c + wbar_a * s_c) * (b * d) + p * t_a + q * r_c ∧
     (w_a * s_c + wbar_a * z_c) * d + a * tbar_a + q_a * u_c =
       (s_a * w_c + sbar_a * v_c) * d + a * t_a + (q_a + 1) * r_c ∧
     (w_a * s_c + wbar_a * z_c) * b + c * u_c + k_c * tbar_a =
       (s_a * w_c + sbar_a * v_c) * b + p_c * t_a + c * r_c ∧
     (w_a * s_c + wbar_a * z_c) * (b * d) + p * tbar_a + q * u_c =
       (s_a * w_c + sbar_a * v_c) * (b * d) + p * t_a + q * r_c + t_a * u_c + tbar_a * r_c) ∧
    ((w_a * w_c + wbar_a * v_c) * (b * d) + (Q₂ * tbar_a + P₂ * r_c) * w_p =
       P₂ * Q₂ * (t_a * u_c + tbar_a * r_c) + (Q₂ * t_a + P₂ * u_c + 2 * w_p) * w_p ∧
     (w_a * v_c + wbar_a * w_c) * (b * d) + (Q₂ * t_a + P₂ * u_c + 2 * w_p) * w_p =
       P₂ * Q₂ * (t_a * r_c + tbar_a * u_c) + (Q₂ * tbar_a + P₂ * r_c) * w_p ∧
     (s_a * s_c + sbar_a * z_c) * (b * d) + (Q₃ * tbar_a + P₃ * r_c) * s_p =
       P₃ * Q₃ * (t_a * u_c + tbar_a * r_c) + (Q₃ * t_a + P₃ * u_c + 2 * s_p) * s_p ∧
     (s_a * z_c + sbar_a * s_c) * (b * d) + (Q₃ * t_a + P₃ * u_c + 2 * s_p) * s_p =
       P₃ * Q₃ * (t_a * r_c + tbar_a * u_c) + (Q₃ * tbar_a + P₃ * r_c) * s_p) := by
  intro q q_a w_a w_p s_a s_p wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c
  change q = c * d at hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by nlinarith [h_det3, Nat.mul_pos hQ₃ hP₂]
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hp_fac; omega)
  have ha_lt_Q₃ : a < Q₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_right a hb_pos) (hp_fac ▸ hp_lt)
  have ha_ndvd : ¬ (Q₂ ∣ a) := fun hd => hp_ndvd (hp_fac ▸ dvd_mul_of_dvd_left hd b)
  obtain ⟨⟨_, hq_P₃⟩, _, _⟩ :=
    floor_eq_div_even_and_odd_of_lt_Q₃ hQ₂ hQ₃ hα_lo hα_hi h_det3 hp_lt
  change q = (P₃ * p) / Q₃ at hq_P₃
  have hq_lt_P₃ : q < P₃ := by
    rw [hq_P₃]
    exact (Nat.div_lt_iff_lt_mul hQ₃).mpr (Nat.mul_lt_mul_of_pos_left hp_lt hP₃)
  have hc_lt_P₃ : c < P₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_right c hd_pos) (hq_fac ▸ hq_lt_P₃)
  have hq_ndvd_P₂ : ¬ (P₂ ∣ q) := by
    obtain ⟨h_dvd_iff, _⟩ :=
      even_convergent_dvd_iff_dvd_floor_of_lt_Q₃ hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt
    exact fun hd => hp_ndvd (h_dvd_iff.mpr hd)
  have hc_ndvd_P₂ : ¬ (P₂ ∣ c) := fun hd => hq_ndvd_P₂ (hq_fac ▸ dvd_mul_of_dvd_left hd d)
  have h_fl := primal_dual_floor_reciprocity_of_lt_Q₃_P₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 ha_pos ha_lt_Q₃ hc_lt_P₃ hc_ndvd_P₂
  have h_cl := primal_dual_ceiling_reciprocity_and_box_conservation_of_lt_Q₃_P₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 ha_lt_Q₃ ha_ndvd hc_lt_P₃ hc_ndvd_P₂
  have h_cd := cross_domain_factor_determinant_and_anti_diagonal_conservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_un := cross_domain_unshifted_quadratic_product_balances_and_unit_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_wz_le_sv : w_a * z_c ≤ s_a * v_c := le_of_lt h_fl.2.2.1.2.1.2
  have h_sw_le_ws : sbar_a * w_c ≤ wbar_a * s_c := le_of_lt h_cl.2.2.1.2.1.2.2
  clear h_fl h_cl
  have h_c1_d : (s_a * v_c - w_a * z_c) * d = a * t_a + q_a * r_c := h_cd.1.1.1.1
  have h_c1_b : (s_a * v_c - w_a * z_c) * b = k_c * t_a + c * r_c := h_cd.1.1.1.2.1
  have h_c1_bd : (s_a * v_c - w_a * z_c) * b * d + t_a * r_c = p * t_a + q * r_c :=
    h_cd.1.1.1.2.2.2
  have h_c2_d : (wbar_a * s_c - sbar_a * w_c) * d = a * tbar_a + (q_a + 1) * u_c := h_cd.1.1.2.1
  have h_c2_b : (wbar_a * s_c - sbar_a * w_c) * b = p_c * tbar_a + c * u_c := h_cd.1.1.2.2.1
  have h_c2_bd : (wbar_a * s_c - sbar_a * w_c) * b * d = p * tbar_a + q * u_c + tbar_a * u_c :=
    h_cd.1.1.2.2.2.1
  have h_c3_d : w_a * s_c * d + q_a * u_c = s_a * w_c * d + a * t_a := h_cd.1.2.1.1
  have h_c3_b : w_a * s_c * b + c * u_c = s_a * w_c * b + p_c * t_a := h_cd.1.2.1.2.1
  have h_c3_bd : w_a * s_c * b * d + q * u_c = s_a * w_c * b * d + p * t_a + t_a * u_c :=
    h_cd.1.2.1.2.2.1
  have h_c4_d : wbar_a * z_c * d + a * tbar_a = sbar_a * v_c * d + (q_a + 1) * r_c := h_cd.1.2.2.1
  have h_c4_b : wbar_a * z_c * b + k_c * tbar_a = sbar_a * v_c * b + c * r_c := h_cd.1.2.2.2.1
  have h_c4_bd : wbar_a * z_c * b * d + p * tbar_a =
      sbar_a * v_c * b * d + q * r_c + tbar_a * r_c := h_cd.1.2.2.2.2.1
  clear h_cd
  have h_p2_w : wbar_a * v_c * (b * d) + (Q₂ * tbar_a + P₂ * r_c) * w_p =
      P₂ * Q₂ * (tbar_a * r_c) + w_p * w_p := h_un.1.1.1
  have h_p2_s : sbar_a * z_c * (b * d) + (Q₃ * tbar_a + P₃ * r_c) * s_p =
      P₃ * Q₃ * (tbar_a * r_c) + s_p * s_p := h_un.1.1.2
  have h_p3_w : w_a * v_c * (b * d) + Q₂ * w_p * t_a + w_p * w_p =
      P₂ * Q₂ * (t_a * r_c) + P₂ * w_p * r_c := h_un.2.1.1.1
  have h_p3_s : s_a * z_c * (b * d) + Q₃ * s_p * t_a + s_p * s_p =
      P₃ * Q₃ * (t_a * r_c) + P₃ * s_p * r_c := h_un.2.1.1.2
  have h_p4_w : wbar_a * w_c * (b * d) + P₂ * w_p * u_c + w_p * w_p =
      P₂ * Q₂ * (tbar_a * u_c) + Q₂ * w_p * tbar_a := h_un.2.2.1.1.1
  have h_p4_s : sbar_a * s_c * (b * d) + P₃ * s_p * u_c + s_p * s_p =
      P₃ * Q₃ * (tbar_a * u_c) + Q₃ * s_p * tbar_a := h_un.2.2.1.1.2
  clear h_un
  have h_six := cross_domain_sixteen_product_additive_expansions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_p1_w : w_a * w_c * (b * d) =
      P₂ * Q₂ * (t_a * u_c) + (Q₂ * t_a + P₂ * u_c) * w_p + w_p * w_p := h_six.1.1.1
  have h_p1_s : s_a * s_c * (b * d) =
      P₃ * Q₃ * (t_a * u_c) + (Q₃ * t_a + P₃ * u_c) * s_p + s_p * s_p := h_six.1.1.2
  clear h_six
  -- 1 & 2. Four-quadrant and half-quadrant sum conservation laws
  have h_wa_wbar : w_a + wbar_a = Q₂ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₂).le
  have h_sa_sbar : s_a + sbar_a = Q₃ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₃).le
  have h_wc_vc : w_c + v_c = P₂ := Nat.sub_add_cancel (Nat.mod_lt _ hP₂).le
  have h_sc_zc : s_c + z_c = P₃ := Nat.sub_add_cancel (Nat.mod_lt _ hP₃).le
  have h_fq1 : w_a * w_c + w_a * v_c + wbar_a * w_c + wbar_a * v_c = Q₂ * P₂ := by
    calc w_a * w_c + w_a * v_c + wbar_a * w_c + wbar_a * v_c
      _ = (w_a + wbar_a) * (w_c + v_c) := by ring
      _ = Q₂ * P₂ := by rw [h_wa_wbar, h_wc_vc]
  have h_fq2 : w_a * s_c + w_a * z_c + wbar_a * s_c + wbar_a * z_c = Q₂ * P₃ := by
    calc w_a * s_c + w_a * z_c + wbar_a * s_c + wbar_a * z_c
      _ = (w_a + wbar_a) * (s_c + z_c) := by ring
      _ = Q₂ * P₃ := by rw [h_wa_wbar, h_sc_zc]
  have h_fq3 : s_a * w_c + s_a * v_c + sbar_a * w_c + sbar_a * v_c = Q₃ * P₂ := by
    calc s_a * w_c + s_a * v_c + sbar_a * w_c + sbar_a * v_c
      _ = (s_a + sbar_a) * (w_c + v_c) := by ring
      _ = Q₃ * P₂ := by rw [h_sa_sbar, h_wc_vc]
  have h_fq4 : s_a * s_c + s_a * z_c + sbar_a * s_c + sbar_a * z_c = Q₃ * P₃ := by
    calc s_a * s_c + s_a * z_c + sbar_a * s_c + sbar_a * z_c
      _ = (s_a + sbar_a) * (s_c + z_c) := by ring
      _ = Q₃ * P₃ := by rw [h_sa_sbar, h_sc_zc]
  have h_fq_det : w_a * s_c + w_a * z_c + wbar_a * s_c + wbar_a * z_c =
      s_a * w_c + s_a * v_c + sbar_a * w_c + sbar_a * v_c + 1 := by
    have h_comm : Q₂ * P₃ = P₃ * Q₂ := mul_comm Q₂ P₃
    linarith only [h_fq2, h_fq3, h_det3, h_comm]
  have h_row1 : w_a * w_c + wbar_a * w_c = Q₂ * w_c := by rw [← add_mul, h_wa_wbar]
  have h_row2 : w_a * v_c + wbar_a * v_c = Q₂ * v_c := by rw [← add_mul, h_wa_wbar]
  have h_row3 : w_a * s_c + wbar_a * s_c = Q₂ * s_c := by rw [← add_mul, h_wa_wbar]
  have h_row4 : w_a * z_c + wbar_a * z_c = Q₂ * z_c := by rw [← add_mul, h_wa_wbar]
  have h_row5 : s_a * w_c + sbar_a * w_c = Q₃ * w_c := by rw [← add_mul, h_sa_sbar]
  have h_row6 : s_a * v_c + sbar_a * v_c = Q₃ * v_c := by rw [← add_mul, h_sa_sbar]
  have h_row7 : s_a * s_c + sbar_a * s_c = Q₃ * s_c := by rw [← add_mul, h_sa_sbar]
  have h_row8 : s_a * z_c + sbar_a * z_c = Q₃ * z_c := by rw [← add_mul, h_sa_sbar]
  have h_col1 : w_a * w_c + w_a * v_c = w_a * P₂ := by rw [← mul_add, h_wc_vc]
  have h_col2 : wbar_a * w_c + wbar_a * v_c = wbar_a * P₂ := by rw [← mul_add, h_wc_vc]
  have h_col3 : w_a * s_c + w_a * z_c = w_a * P₃ := by rw [← mul_add, h_sc_zc]
  have h_col4 : wbar_a * s_c + wbar_a * z_c = wbar_a * P₃ := by rw [← mul_add, h_sc_zc]
  have h_col5 : s_a * w_c + s_a * v_c = s_a * P₂ := by rw [← mul_add, h_wc_vc]
  have h_col6 : sbar_a * w_c + sbar_a * v_c = sbar_a * P₂ := by rw [← mul_add, h_wc_vc]
  have h_col7 : s_a * s_c + s_a * z_c = s_a * P₃ := by rw [← mul_add, h_sc_zc]
  have h_col8 : sbar_a * s_c + sbar_a * z_c = sbar_a * P₃ := by rw [← mul_add, h_sc_zc]
  -- 3. Cross-corner factor exchange identities
  have h_sv_sub : s_a * v_c - w_a * z_c + w_a * z_c = s_a * v_c := Nat.sub_add_cancel h_wz_le_sv
  have h_ws_sub : wbar_a * s_c - sbar_a * w_c + sbar_a * w_c = wbar_a * s_c :=
    Nat.sub_add_cancel h_sw_le_ws
  have h_sv_d : (s_a * v_c - w_a * z_c) * d + w_a * z_c * d = s_a * v_c * d := by
    rw [← add_mul, h_sv_sub]
  have h_sv_b : (s_a * v_c - w_a * z_c) * b + w_a * z_c * b = s_a * v_c * b := by
    rw [← add_mul, h_sv_sub]
  have h_sv_bd : (s_a * v_c - w_a * z_c) * b * d + w_a * z_c * (b * d) = s_a * v_c * (b * d) := by
    have : (s_a * v_c - w_a * z_c) * b * d = (s_a * v_c - w_a * z_c) * (b * d) := by ring
    rw [this, ← add_mul, h_sv_sub]
  have h_ws_d : (wbar_a * s_c - sbar_a * w_c) * d + sbar_a * w_c * d = wbar_a * s_c * d := by
    rw [← add_mul, h_ws_sub]
  have h_ws_b : (wbar_a * s_c - sbar_a * w_c) * b + sbar_a * w_c * b = wbar_a * s_c * b := by
    rw [← add_mul, h_ws_sub]
  have h_ws_bd :
      (wbar_a * s_c - sbar_a * w_c) * b * d + sbar_a * w_c * (b * d) = wbar_a * s_c * (b * d) := by
    have : (wbar_a * s_c - sbar_a * w_c) * b * d = (wbar_a * s_c - sbar_a * w_c) * (b * d) := by ring
    rw [this, ← add_mul, h_ws_sub]
  have h_ex1 : (s_a * v_c + sbar_a * w_c) * d + a * tbar_a + (q_a + 1) * u_c =
      (w_a * z_c + wbar_a * s_c) * d + a * t_a + q_a * r_c := by
    have h1 : (s_a * v_c + sbar_a * w_c) * d = s_a * v_c * d + sbar_a * w_c * d := by ring
    have h2 : (w_a * z_c + wbar_a * s_c) * d = w_a * z_c * d + wbar_a * s_c * d := by ring
    linarith only [h_c1_d, h_c2_d, h_sv_d, h_ws_d, h1, h2]
  have h_ex2 : (s_a * v_c + sbar_a * w_c) * b + p_c * tbar_a + c * u_c =
      (w_a * z_c + wbar_a * s_c) * b + k_c * t_a + c * r_c := by
    have h1 : (s_a * v_c + sbar_a * w_c) * b = s_a * v_c * b + sbar_a * w_c * b := by ring
    have h2 : (w_a * z_c + wbar_a * s_c) * b = w_a * z_c * b + wbar_a * s_c * b := by ring
    linarith only [h_c1_b, h_c2_b, h_sv_b, h_ws_b, h1, h2]
  have h_ex3 :
      (s_a * v_c + sbar_a * w_c) * (b * d) + p * tbar_a + q * u_c + tbar_a * u_c + t_a * r_c =
      (w_a * z_c + wbar_a * s_c) * (b * d) + p * t_a + q * r_c := by
    have h1 : (s_a * v_c + sbar_a * w_c) * (b * d) =
        s_a * v_c * (b * d) + sbar_a * w_c * (b * d) := by ring
    have h2 : (w_a * z_c + wbar_a * s_c) * (b * d) =
        w_a * z_c * (b * d) + wbar_a * s_c * (b * d) := by ring
    linarith only [h_c1_bd, h_c2_bd, h_sv_bd, h_ws_bd, h1, h2]
  have h_ex4 : (w_a * s_c + wbar_a * z_c) * d + a * tbar_a + q_a * u_c =
      (s_a * w_c + sbar_a * v_c) * d + a * t_a + (q_a + 1) * r_c := by
    have h1 : (w_a * s_c + wbar_a * z_c) * d = w_a * s_c * d + wbar_a * z_c * d := by ring
    have h2 : (s_a * w_c + sbar_a * v_c) * d = s_a * w_c * d + sbar_a * v_c * d := by ring
    linarith only [h_c3_d, h_c4_d, h1, h2]
  have h_ex5 : (w_a * s_c + wbar_a * z_c) * b + c * u_c + k_c * tbar_a =
      (s_a * w_c + sbar_a * v_c) * b + p_c * t_a + c * r_c := by
    have h1 : (w_a * s_c + wbar_a * z_c) * b = w_a * s_c * b + wbar_a * z_c * b := by ring
    have h2 : (s_a * w_c + sbar_a * v_c) * b = s_a * w_c * b + sbar_a * v_c * b := by ring
    linarith only [h_c3_b, h_c4_b, h1, h2]
  have h_ex6 : (w_a * s_c + wbar_a * z_c) * (b * d) + p * tbar_a + q * u_c =
      (s_a * w_c + sbar_a * v_c) * (b * d) + p * t_a + q * r_c + t_a * u_c + tbar_a * r_c := by
    have h1 : (w_a * s_c + wbar_a * z_c) * (b * d) =
        w_a * s_c * b * d + wbar_a * z_c * b * d := by ring
    have h2 : (s_a * w_c + sbar_a * v_c) * (b * d) =
        s_a * w_c * b * d + sbar_a * v_c * b * d := by ring
    linarith only [h_c3_bd, h_c4_bd, h1, h2]
  -- 4. Diagonal and anti-diagonal quadratic product sum conservation on `b * d`
  have h_qsum1 : (w_a * w_c + wbar_a * v_c) * (b * d) + (Q₂ * tbar_a + P₂ * r_c) * w_p =
      P₂ * Q₂ * (t_a * u_c + tbar_a * r_c) + (Q₂ * t_a + P₂ * u_c + 2 * w_p) * w_p := by
    have h1 : (w_a * w_c + wbar_a * v_c) * (b * d) =
        w_a * w_c * (b * d) + wbar_a * v_c * (b * d) := by ring
    have h2 : P₂ * Q₂ * (t_a * u_c + tbar_a * r_c) =
        P₂ * Q₂ * (t_a * u_c) + P₂ * Q₂ * (tbar_a * r_c) := by ring
    have h3 : (Q₂ * t_a + P₂ * u_c + 2 * w_p) * w_p =
        (Q₂ * t_a + P₂ * u_c) * w_p + w_p * w_p + w_p * w_p := by ring
    linarith only [h_p1_w, h_p2_w, h1, h2, h3]
  have h_qsum2 : (w_a * v_c + wbar_a * w_c) * (b * d) + (Q₂ * t_a + P₂ * u_c + 2 * w_p) * w_p =
      P₂ * Q₂ * (t_a * r_c + tbar_a * u_c) + (Q₂ * tbar_a + P₂ * r_c) * w_p := by
    have h1 : (w_a * v_c + wbar_a * w_c) * (b * d) =
        w_a * v_c * (b * d) + wbar_a * w_c * (b * d) := by ring
    have h2 : (Q₂ * t_a + P₂ * u_c + 2 * w_p) * w_p =
        Q₂ * w_p * t_a + P₂ * w_p * u_c + w_p * w_p + w_p * w_p := by ring
    have h3 : P₂ * Q₂ * (t_a * r_c + tbar_a * u_c) =
        P₂ * Q₂ * (t_a * r_c) + P₂ * Q₂ * (tbar_a * u_c) := by ring
    have h4 : (Q₂ * tbar_a + P₂ * r_c) * w_p = P₂ * w_p * r_c + Q₂ * w_p * tbar_a := by ring
    linarith only [h_p3_w, h_p4_w, h1, h2, h3, h4]
  have h_qsum3 : (s_a * s_c + sbar_a * z_c) * (b * d) + (Q₃ * tbar_a + P₃ * r_c) * s_p =
      P₃ * Q₃ * (t_a * u_c + tbar_a * r_c) + (Q₃ * t_a + P₃ * u_c + 2 * s_p) * s_p := by
    have h1 : (s_a * s_c + sbar_a * z_c) * (b * d) =
        s_a * s_c * (b * d) + sbar_a * z_c * (b * d) := by ring
    have h2 : P₃ * Q₃ * (t_a * u_c + tbar_a * r_c) =
        P₃ * Q₃ * (t_a * u_c) + P₃ * Q₃ * (tbar_a * r_c) := by ring
    have h3 : (Q₃ * t_a + P₃ * u_c + 2 * s_p) * s_p =
        (Q₃ * t_a + P₃ * u_c) * s_p + s_p * s_p + s_p * s_p := by ring
    linarith only [h_p1_s, h_p2_s, h1, h2, h3]
  have h_qsum4 : (s_a * z_c + sbar_a * s_c) * (b * d) + (Q₃ * t_a + P₃ * u_c + 2 * s_p) * s_p =
      P₃ * Q₃ * (t_a * r_c + tbar_a * u_c) + (Q₃ * tbar_a + P₃ * r_c) * s_p := by
    have h1 : (s_a * z_c + sbar_a * s_c) * (b * d) =
        s_a * z_c * (b * d) + sbar_a * s_c * (b * d) := by ring
    have h2 : (Q₃ * t_a + P₃ * u_c + 2 * s_p) * s_p =
        Q₃ * s_p * t_a + P₃ * s_p * u_c + s_p * s_p + s_p * s_p := by ring
    have h3 : P₃ * Q₃ * (t_a * r_c + tbar_a * u_c) =
        P₃ * Q₃ * (t_a * r_c) + P₃ * Q₃ * (tbar_a * u_c) := by ring
    have h4 : (Q₃ * tbar_a + P₃ * r_c) * s_p = P₃ * s_p * r_c + Q₃ * s_p * tbar_a := by ring
    linarith only [h_p3_s, h_p4_s, h1, h2, h3, h4]
  exact ⟨⟨h_fq1, h_fq2, h_fq3, h_fq4, h_fq_det⟩,
    ⟨⟨h_row1, h_row2, h_row3, h_row4, h_row5, h_row6, h_row7, h_row8⟩,
     ⟨h_col1, h_col2, h_col3, h_col4, h_col5, h_col6, h_col7, h_col8⟩⟩,
    ⟨h_ex1, h_ex2, h_ex3, h_ex4, h_ex5, h_ex6⟩,
    ⟨h_qsum1, h_qsum2, h_qsum3, h_qsum4⟩⟩

/-- **Unimodular and Cross-Domain Cofactor-Sum Determinant Bridge on `[1, Q₃)`**:
Under the standard hypotheses on `[1, Q₃)` with `p = a * b` (`0 < b`) and
`q = ⌊α * p⌋₊ = c * d` (`0 < d`), let `U₁ = (w_a * b + v_q, s_a * b + z_q)` and
`U₂ = (w_c * d + wbar_p, s_c * d + sbar_p)` be the two unimodular cofactor-remainder
vectors, and let `V₁ = (w_a * b + v_c * d, s_a * b + z_c * d)` and
`V₂ = (wbar_a * b + w_c * d, sbar_a * b + s_c * d)` be the two cross-domain
cofactor-sum vectors:
1. **Linear Offset Decomposition between `V₁, V₂` and `U₁, U₂`**:
   - `w_a * b + v_c * d = (w_a * b + v_q) + P₂ * (r_c - 1) ∧ s_a * b + z_c * d = (s_a * b + z_q) + P₃ * (r_c - 1)`
   - `wbar_a * b + w_c * d = (w_c * d + wbar_p) + Q₂ * (tbar_a - 1) ∧ sbar_a * b + s_c * d = (s_c * d + sbar_p) + Q₃ * (tbar_a - 1)`
2. **Six 2×2 Cross-Determinants between `{U₁, U₂}` and `{V₁, V₂, V₁ + V₂}`**:
   - `(s_a * b + z_c * d) * (w_a * b + v_q) = (w_a * b + v_c * d) * (s_a * b + z_q) + t_a * (r_c - 1)`
   - `(wbar_a * b + w_c * d) * (s_c * d + sbar_p) = (sbar_a * b + s_c * d) * (w_c * d + wbar_p) + (tbar_a - 1) * u_c`
   - `(w_a * b + v_q) * (sbar_a * b + s_c * d) + tbar_a = (s_a * b + z_q) * (wbar_a * b + w_c * d) + t_a * u_c`
   - `(w_a * b + v_c * d) * (s_c * d + sbar_p) + r_c = (s_a * b + z_c * d) * (w_c * d + wbar_p) + t_a * u_c`
   - `(w_a * b + v_q) * (Q₃ * b + P₃ * d) + b = (s_a * b + z_q) * (Q₂ * b + P₂ * d) + d * t_a`
   - `(w_c * d + wbar_p) * (Q₃ * b + P₃ * d) + b * u_c = (s_c * d + sbar_p) * (Q₂ * b + P₂ * d) + d`
3. **Collinearity and Divisibility Equivalence Criteria**:
   - `(b ∣ q ∨ d ∣ p - 1) ↔ (s_a * b + z_c * d) * (w_a * b + v_q) = (w_a * b + v_c * d) * (s_a * b + z_q)`
   - `(b ∣ q + 1 ∨ d ∣ p) ↔ (wbar_a * b + w_c * d) * (s_c * d + sbar_p) = (sbar_a * b + s_c * d) * (w_c * d + wbar_p)`
   - `d ∣ p - 1 ↔ (w_a * b + v_c * d = w_a * b + v_q ∧ s_a * b + z_c * d = s_a * b + z_q)`
   - `b ∣ q + 1 ↔ (wbar_a * b + w_c * d = w_c * d + wbar_p ∧ sbar_a * b + s_c * d = s_c * d + sbar_p)` -/
theorem unimodular_and_cofactor_sum_determinant_bridge_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α)
    (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ (Q₂ ∣ p))
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) (hq_fac : ⌊α * (p : ℝ)⌋₊ = c * d) :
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
    ((w_a * b + v_c * d = (w_a * b + v_q) + P₂ * (r_c - 1) ∧
      s_a * b + z_c * d = (s_a * b + z_q) + P₃ * (r_c - 1)) ∧
     (wbar_a * b + w_c * d = (w_c * d + wbar_p) + Q₂ * (tbar_a - 1) ∧
      sbar_a * b + s_c * d = (s_c * d + sbar_p) + Q₃ * (tbar_a - 1))) ∧
    ((s_a * b + z_c * d) * (w_a * b + v_q) =
       (w_a * b + v_c * d) * (s_a * b + z_q) + t_a * (r_c - 1) ∧
     (wbar_a * b + w_c * d) * (s_c * d + sbar_p) =
       (sbar_a * b + s_c * d) * (w_c * d + wbar_p) + (tbar_a - 1) * u_c ∧
     (w_a * b + v_q) * (sbar_a * b + s_c * d) + tbar_a =
       (s_a * b + z_q) * (wbar_a * b + w_c * d) + t_a * u_c ∧
     (w_a * b + v_c * d) * (s_c * d + sbar_p) + r_c =
       (s_a * b + z_c * d) * (w_c * d + wbar_p) + t_a * u_c ∧
     (w_a * b + v_q) * (Q₃ * b + P₃ * d) + b =
       (s_a * b + z_q) * (Q₂ * b + P₂ * d) + d * t_a ∧
     (w_c * d + wbar_p) * (Q₃ * b + P₃ * d) + b * u_c =
       (s_c * d + sbar_p) * (Q₂ * b + P₂ * d) + d) ∧
    (((b ∣ q ∨ d ∣ p - 1) ↔
        (s_a * b + z_c * d) * (w_a * b + v_q) = (w_a * b + v_c * d) * (s_a * b + z_q)) ∧
     ((b ∣ q + 1 ∨ d ∣ p) ↔
        (wbar_a * b + w_c * d) * (s_c * d + sbar_p) =
          (sbar_a * b + s_c * d) * (w_c * d + wbar_p)) ∧
     (d ∣ p - 1 ↔
        (w_a * b + v_c * d = w_a * b + v_q ∧ s_a * b + z_c * d = s_a * b + z_q)) ∧
     (b ∣ q + 1 ↔
        (wbar_a * b + w_c * d = w_c * d + wbar_p ∧ sbar_a * b + s_c * d = s_c * d + sbar_p))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_du := floor_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hd_pos hq_fac
  have h_comp := complementary_cofactor_coord_bridge_and_balance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_unit := unit_remainder_cofactor_dvd_and_slope_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sh := shifted_cofactor_coord_bridge_and_additive_duality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_uni := unimodular_cofactor_remainder_vectors_and_cross_determinant_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  have h_wab : w_a * b = Q₂ * t_a + w_p := h_pr.1.2.1.1
  have h_sab : s_a * b = Q₃ * t_a + s_p := h_pr.1.2.1.2
  have h_dvd_q_iff : b ∣ q ↔ b * q_a = q := h_pr.2.1.1
  clear h_pr
  have h_p_uc : p + u_c = d * p_c := Nat.add_sub_of_le h_du.2.1.1.1
  have h_wcd : w_c * d = P₂ * u_c + w_p := h_du.2.1.2.1.1
  have h_scd : s_c * d = P₃ * u_c + s_p := h_du.2.1.2.1.2
  have h_dvd_p_iff : d ∣ p ↔ d * p_c = p := h_du.2.2.1.1
  clear h_du
  have h_wbara : wbar_a * b + w_p = Q₂ * tbar_a := h_comp.1.1.1
  have h_sbara : sbar_a * b + s_p = Q₃ * tbar_a := h_comp.1.1.2
  have h_vcd : v_c * d + w_p = P₂ * r_c := h_comp.2.1.1.1
  have h_zcd : z_c * d + s_p = P₃ * r_c := h_comp.2.1.1.2
  clear h_comp
  have h_dvd_q1_tbar : b ∣ q + 1 ↔ tbar_a = 1 := h_unit.1.1
  have h_dvd_p1_rc : d ∣ p - 1 ↔ r_c = 1 := h_unit.2.1.1
  clear h_unit
  have htbar_pos : 1 ≤ tbar_a := h_diag.1.1.2.1
  have hrc_pos : 1 ≤ r_c := h_diag.1.2.2.1
  clear h_diag
  have h_wbara_tbar1 : wbar_a * b = Q₂ * (tbar_a - 1) + wbar_p := h_sh.1.2.1.1
  have h_sbara_tbar1 : sbar_a * b = Q₃ * (tbar_a - 1) + sbar_p := h_sh.1.2.1.2
  have h_vcd_r1 : v_c * d = P₂ * (r_c - 1) + v_q := h_sh.2.1.2.1.1
  have h_zcd_r1 : z_c * d = P₃ * (r_c - 1) + z_q := h_sh.2.1.2.1.2
  clear h_sh
  have h_u1_w : w_a * b + v_q = Q₂ * t_a + P₂ := h_uni.1.1.1
  have h_u1_s : s_a * b + z_q = Q₃ * t_a + P₃ := h_uni.1.1.2
  have h_u2_w : w_c * d + wbar_p = P₂ * u_c + Q₂ := h_uni.2.1.1.1
  have h_u2_s : s_c * d + sbar_p = P₃ * u_c + Q₃ := h_uni.2.1.1.2
  clear h_uni
  have h_v1_w : w_a * b + v_c * d = Q₂ * t_a + P₂ * r_c := by linarith only [h_wab, h_vcd]
  have h_v1_s : s_a * b + z_c * d = Q₃ * t_a + P₃ * r_c := by linarith only [h_sab, h_zcd]
  have h_v2_w : wbar_a * b + w_c * d = Q₂ * tbar_a + P₂ * u_c := by linarith only [h_wbara, h_wcd]
  have h_v2_s : sbar_a * b + s_c * d = Q₃ * tbar_a + P₃ * u_c := by linarith only [h_sbara, h_scd]
  -- 1. Linear offset decompositions
  have h_off1_w : w_a * b + v_c * d = (w_a * b + v_q) + P₂ * (r_c - 1) := by
    linarith only [h_vcd_r1]
  have h_off1_s : s_a * b + z_c * d = (s_a * b + z_q) + P₃ * (r_c - 1) := by
    linarith only [h_zcd_r1]
  have h_off2_w : wbar_a * b + w_c * d = (w_c * d + wbar_p) + Q₂ * (tbar_a - 1) := by
    linarith only [h_wbara_tbar1]
  have h_off2_s : sbar_a * b + s_c * d = (s_c * d + sbar_p) + Q₃ * (tbar_a - 1) := by
    linarith only [h_sbara_tbar1]
  -- 2. Six 2×2 cross-determinants
  have h_det1 : (s_a * b + z_c * d) * (w_a * b + v_q) =
      (w_a * b + v_c * d) * (s_a * b + z_q) + t_a * (r_c - 1) := by
    calc (s_a * b + z_c * d) * (w_a * b + v_q)
      _ = ((s_a * b + z_q) + P₃ * (r_c - 1)) * (Q₂ * t_a + P₂) := by rw [h_off1_s, h_u1_w]
      _ = (Q₂ * t_a + P₂) * (s_a * b + z_q) + (P₃ * Q₂) * (t_a * (r_c - 1)) + P₃ * P₂ * (r_c - 1) := by ring
      _ = (Q₂ * t_a + P₂) * (s_a * b + z_q) + (Q₃ * P₂ + 1) * (t_a * (r_c - 1)) + P₃ * P₂ * (r_c - 1) := by
          rw [h_det3]
      _ = (w_a * b + v_q) * (s_a * b + z_q) + P₂ * (r_c - 1) * (Q₃ * t_a + P₃) + t_a * (r_c - 1) := by
          rw [← h_u1_w]; ring
      _ = ((w_a * b + v_q) + P₂ * (r_c - 1)) * (s_a * b + z_q) + t_a * (r_c - 1) := by
          rw [← h_u1_s]; ring
      _ = (w_a * b + v_c * d) * (s_a * b + z_q) + t_a * (r_c - 1) := by rw [← h_off1_w]
  have h_det2 : (wbar_a * b + w_c * d) * (s_c * d + sbar_p) =
      (sbar_a * b + s_c * d) * (w_c * d + wbar_p) + (tbar_a - 1) * u_c := by
    calc (wbar_a * b + w_c * d) * (s_c * d + sbar_p)
      _ = ((w_c * d + wbar_p) + Q₂ * (tbar_a - 1)) * (P₃ * u_c + Q₃) := by rw [h_off2_w, h_u2_s]
      _ = (P₃ * u_c + Q₃) * (w_c * d + wbar_p) + (P₃ * Q₂) * ((tbar_a - 1) * u_c) + Q₂ * Q₃ * (tbar_a - 1) := by ring
      _ = (P₃ * u_c + Q₃) * (w_c * d + wbar_p) + (Q₃ * P₂ + 1) * ((tbar_a - 1) * u_c) + Q₂ * Q₃ * (tbar_a - 1) := by
          rw [h_det3]
      _ = (s_c * d + sbar_p) * (w_c * d + wbar_p) + Q₃ * (tbar_a - 1) * (P₂ * u_c + Q₂) + (tbar_a - 1) * u_c := by
          rw [← h_u2_s]; ring
      _ = ((s_c * d + sbar_p) + Q₃ * (tbar_a - 1)) * (w_c * d + wbar_p) + (tbar_a - 1) * u_c := by
          rw [← h_u2_w]; ring
      _ = (sbar_a * b + s_c * d) * (w_c * d + wbar_p) + (tbar_a - 1) * u_c := by rw [← h_off2_s]
  have h_det3_uv : (w_a * b + v_q) * (sbar_a * b + s_c * d) + tbar_a =
      (s_a * b + z_q) * (wbar_a * b + w_c * d) + t_a * u_c := by
    calc (w_a * b + v_q) * (sbar_a * b + s_c * d) + tbar_a
      _ = (Q₂ * t_a + P₂) * (Q₃ * tbar_a + P₃ * u_c) + tbar_a := by rw [h_u1_w, h_v2_s]
      _ = Q₂ * Q₃ * t_a * tbar_a + (P₃ * Q₂) * (t_a * u_c) + (Q₃ * P₂ + 1) * tbar_a + P₂ * P₃ * u_c := by ring
      _ = Q₂ * Q₃ * t_a * tbar_a + (Q₃ * P₂ + 1) * (t_a * u_c) + (P₃ * Q₂) * tbar_a + P₂ * P₃ * u_c := by
          rw [h_det3]
      _ = (Q₃ * t_a + P₃) * (Q₂ * tbar_a + P₂ * u_c) + t_a * u_c := by ring
      _ = (s_a * b + z_q) * (wbar_a * b + w_c * d) + t_a * u_c := by rw [← h_u1_s, ← h_v2_w]
  have h_det4_uv : (w_a * b + v_c * d) * (s_c * d + sbar_p) + r_c =
      (s_a * b + z_c * d) * (w_c * d + wbar_p) + t_a * u_c := by
    calc (w_a * b + v_c * d) * (s_c * d + sbar_p) + r_c
      _ = (Q₂ * t_a + P₂ * r_c) * (P₃ * u_c + Q₃) + r_c := by rw [h_v1_w, h_u2_s]
      _ = (P₃ * Q₂) * (t_a * u_c) + Q₂ * Q₃ * t_a + P₂ * P₃ * r_c * u_c + (Q₃ * P₂ + 1) * r_c := by ring
      _ = (Q₃ * P₂ + 1) * (t_a * u_c) + Q₂ * Q₃ * t_a + P₂ * P₃ * r_c * u_c + (P₃ * Q₂) * r_c := by
          rw [h_det3]
      _ = (Q₃ * t_a + P₃ * r_c) * (P₂ * u_c + Q₂) + t_a * u_c := by ring
      _ = (s_a * b + z_c * d) * (w_c * d + wbar_p) + t_a * u_c := by rw [← h_v1_s, ← h_u2_w]
  have h_det5_tot : (w_a * b + v_q) * (Q₃ * b + P₃ * d) + b =
      (s_a * b + z_q) * (Q₂ * b + P₂ * d) + d * t_a := by
    calc (w_a * b + v_q) * (Q₃ * b + P₃ * d) + b
      _ = (Q₂ * t_a + P₂) * (Q₃ * b + P₃ * d) + b := by rw [h_u1_w]
      _ = Q₂ * Q₃ * t_a * b + (P₃ * Q₂) * (d * t_a) + (Q₃ * P₂ + 1) * b + P₂ * P₃ * d := by ring
      _ = Q₂ * Q₃ * t_a * b + (Q₃ * P₂ + 1) * (d * t_a) + (P₃ * Q₂) * b + P₂ * P₃ * d := by
          rw [h_det3]
      _ = (Q₃ * t_a + P₃) * (Q₂ * b + P₂ * d) + d * t_a := by ring
      _ = (s_a * b + z_q) * (Q₂ * b + P₂ * d) + d * t_a := by rw [← h_u1_s]
  have h_det6_tot : (w_c * d + wbar_p) * (Q₃ * b + P₃ * d) + b * u_c =
      (s_c * d + sbar_p) * (Q₂ * b + P₂ * d) + d := by
    calc (w_c * d + wbar_p) * (Q₃ * b + P₃ * d) + b * u_c
      _ = (P₂ * u_c + Q₂) * (Q₃ * b + P₃ * d) + b * u_c := by rw [h_u2_w]
      _ = (Q₃ * P₂ + 1) * (b * u_c) + P₂ * P₃ * u_c * d + Q₂ * Q₃ * b + (P₃ * Q₂) * d := by ring
      _ = (P₃ * Q₂) * (b * u_c) + P₂ * P₃ * u_c * d + Q₂ * Q₃ * b + (Q₃ * P₂ + 1) * d := by
          rw [h_det3]
      _ = (P₃ * u_c + Q₃) * (Q₂ * b + P₂ * d) + d := by ring
      _ = (s_c * d + sbar_p) * (Q₂ * b + P₂ * d) + d := by rw [← h_u2_s]
  -- 3. Collinearity and divisibility equivalence criteria
  have h_ta_zero_iff : b ∣ q ↔ t_a = 0 := by
    rw [h_dvd_q_iff]
    constructor <;> intro h <;> linarith only [h_bqa_ta, h]
  have h_uc_zero_iff : d ∣ p ↔ u_c = 0 := by
    rw [h_dvd_p_iff]
    constructor <;> intro h <;> linarith only [h_p_uc, h]
  have h_rc1_zero_iff : d ∣ p - 1 ↔ r_c - 1 = 0 := by
    rw [h_dvd_p1_rc]; omega
  have h_tbar1_zero_iff : b ∣ q + 1 ↔ tbar_a - 1 = 0 := by
    rw [h_dvd_q1_tbar]; omega
  have h_col1 : (b ∣ q ∨ d ∣ p - 1) ↔
      (s_a * b + z_c * d) * (w_a * b + v_q) = (w_a * b + v_c * d) * (s_a * b + z_q) := by
    rw [h_ta_zero_iff, h_rc1_zero_iff, ← Nat.mul_eq_zero]
    constructor <;> intro h <;> linarith only [h_det1, h]
  have h_col2 : (b ∣ q + 1 ∨ d ∣ p) ↔
      (wbar_a * b + w_c * d) * (s_c * d + sbar_p) =
        (sbar_a * b + s_c * d) * (w_c * d + wbar_p) := by
    rw [h_tbar1_zero_iff, h_uc_zero_iff, ← Nat.mul_eq_zero]
    constructor <;> intro h <;> linarith only [h_det2, h]
  have h_eq1 : d ∣ p - 1 ↔
      (w_a * b + v_c * d = w_a * b + v_q ∧ s_a * b + z_c * d = s_a * b + z_q) := by
    rw [h_rc1_zero_iff]
    constructor
    · intro h0
      exact ⟨by rw [h_off1_w, h0, mul_zero, add_zero],
        by rw [h_off1_s, h0, mul_zero, add_zero]⟩
    · rintro ⟨h1, _⟩
      have h_mul0 : P₂ * (r_c - 1) = 0 := by linarith only [h_off1_w, h1]
      exact (Nat.mul_eq_zero.mp h_mul0).resolve_left (Nat.ne_of_gt hP₂)
  have h_eq2 : b ∣ q + 1 ↔
      (wbar_a * b + w_c * d = w_c * d + wbar_p ∧ sbar_a * b + s_c * d = s_c * d + sbar_p) := by
    rw [h_tbar1_zero_iff]
    constructor
    · intro h0
      exact ⟨by rw [h_off2_w, h0, mul_zero, add_zero],
        by rw [h_off2_s, h0, mul_zero, add_zero]⟩
    · rintro ⟨h1, _⟩
      have h_mul0 : Q₂ * (tbar_a - 1) = 0 := by linarith only [h_off2_w, h1]
      exact (Nat.mul_eq_zero.mp h_mul0).resolve_left (Nat.ne_of_gt hQ₂)
  exact ⟨⟨⟨h_off1_w, h_off1_s⟩, ⟨h_off2_w, h_off2_s⟩⟩,
    ⟨h_det1, h_det2, h_det3_uv, h_det4_uv, h_det5_tot, h_det6_tot⟩,
    ⟨h_col1, h_col2, h_eq1, h_eq2⟩⟩

/-- **Diagonal Cross-Domain Cofactor-Sum Vectors and Determinant Conservation on `[1, Q₃)`**:
Under the standard hypotheses on `[1, Q₃)` with `p = a * b` (`0 < b`) and
`q = ⌊α * p⌋₊ = c * d` (`0 < d`), consider the two diagonal cross-domain cofactor-sum vectors
`D₁ = (w_a * b + w_c * d, s_a * b + s_c * d)` and
`D₂ = (wbar_a * b + v_c * d, sbar_a * b + z_c * d)`:
1. **Exact Coordinate Decompositions and Sum Conservation**:
   - `w_a * b + w_c * d = Q₂ * t_a + P₂ * u_c + 2 * w_p ∧ s_a * b + s_c * d = Q₃ * t_a + P₃ * u_c + 2 * s_p`
   - `wbar_a * b + v_c * d + 2 * w_p = Q₂ * tbar_a + P₂ * r_c ∧ sbar_a * b + z_c * d + 2 * s_p = Q₃ * tbar_a + P₃ * r_c`
   - `wbar_a * b + v_c * d = Q₂ * (tbar_a - 1) + P₂ * (r_c - 1) + wbar_p + v_q ∧ sbar_a * b + z_c * d = Q₃ * (tbar_a - 1) + P₃ * (r_c - 1) + sbar_p + z_q`
   - `(w_a * b + w_c * d) + (wbar_a * b + v_c * d) = Q₂ * b + P₂ * d ∧ (s_a * b + s_c * d) + (sbar_a * b + z_c * d) = Q₃ * b + P₃ * d`
2. **Uniform-Sign Convergent Determinant Equations for `D₁` and `D₂`**:
   - `(s_a * b + s_c * d) * Q₂ = (w_a * b + w_c * d) * Q₃ + 2 * p + u_c`
   - `(s_a * b + s_c * d) * P₂ = (w_a * b + w_c * d) * P₃ + q + b * q_a`
   - `(s_a * b + s_c * d) * P₂ + t_a = (w_a * b + w_c * d) * P₃ + 2 * q`
   - `(wbar_a * b + v_c * d) * Q₃ = (sbar_a * b + z_c * d) * Q₂ + p + d * k_c`
   - `(wbar_a * b + v_c * d) * Q₃ + r_c = (sbar_a * b + z_c * d) * Q₂ + 2 * p`
   - `(wbar_a * b + v_c * d) * P₃ = (sbar_a * b + z_c * d) * P₂ + 2 * q + tbar_a`
3. **2×2 Cross-Determinant of `(D₁, D₂)` and Strict Positivity**:
   - `(s_a * b + s_c * d) * (wbar_a * b + v_c * d) = (w_a * b + w_c * d) * (sbar_a * b + z_c * d) + p * b + q * d + (p_c + q_a) * (b * d)`
   - `(s_a * b + s_c * d) * (wbar_a * b + v_c * d) + t_a * r_c = (w_a * b + w_c * d) * (sbar_a * b + z_c * d) + 2 * p * b + 2 * q * d + tbar_a * u_c`
   - `(w_a * b + w_c * d) * (sbar_a * b + z_c * d) < (s_a * b + s_c * d) * (wbar_a * b + v_c * d)`
4. **Diagonal Cofactor-Sum Rewrite of Quadratic Cross-Domain Product Sums**:
   - `(w_a * w_c + wbar_a * v_c) * (b * d) + (wbar_a * b + v_c * d + 2 * w_p) * w_p = P₂ * Q₂ * (t_a * u_c + tbar_a * r_c) + (w_a * b + w_c * d) * w_p`
   - `(w_a * v_c + wbar_a * w_c) * (b * d) + (w_a * b + w_c * d) * w_p = P₂ * Q₂ * (t_a * r_c + tbar_a * u_c) + (wbar_a * b + v_c * d + 2 * w_p) * w_p`
   - `(s_a * s_c + sbar_a * z_c) * (b * d) + (sbar_a * b + z_c * d + 2 * s_p) * s_p = P₃ * Q₃ * (t_a * u_c + tbar_a * r_c) + (s_a * b + s_c * d) * s_p`
   - `(s_a * z_c + sbar_a * s_c) * (b * d) + (s_a * b + s_c * d) * s_p = P₃ * Q₃ * (t_a * r_c + tbar_a * u_c) + (sbar_a * b + z_c * d + 2 * s_p) * s_p` -/
theorem diagonal_cofactor_sum_vectors_and_determinant_conservation_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α)
    (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ (Q₂ ∣ p))
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) (hq_fac : ⌊α * (p : ℝ)⌋₊ = c * d) :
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
    ((w_a * b + w_c * d = Q₂ * t_a + P₂ * u_c + 2 * w_p ∧
      s_a * b + s_c * d = Q₃ * t_a + P₃ * u_c + 2 * s_p) ∧
     (wbar_a * b + v_c * d + 2 * w_p = Q₂ * tbar_a + P₂ * r_c ∧
      sbar_a * b + z_c * d + 2 * s_p = Q₃ * tbar_a + P₃ * r_c) ∧
     (wbar_a * b + v_c * d = Q₂ * (tbar_a - 1) + P₂ * (r_c - 1) + wbar_p + v_q ∧
      sbar_a * b + z_c * d = Q₃ * (tbar_a - 1) + P₃ * (r_c - 1) + sbar_p + z_q) ∧
     ((w_a * b + w_c * d) + (wbar_a * b + v_c * d) = Q₂ * b + P₂ * d ∧
      (s_a * b + s_c * d) + (sbar_a * b + z_c * d) = Q₃ * b + P₃ * d)) ∧
    (((s_a * b + s_c * d) * Q₂ = (w_a * b + w_c * d) * Q₃ + 2 * p + u_c ∧
      (s_a * b + s_c * d) * P₂ = (w_a * b + w_c * d) * P₃ + q + b * q_a ∧
      (s_a * b + s_c * d) * P₂ + t_a = (w_a * b + w_c * d) * P₃ + 2 * q) ∧
     ((wbar_a * b + v_c * d) * Q₃ = (sbar_a * b + z_c * d) * Q₂ + p + d * k_c ∧
      (wbar_a * b + v_c * d) * Q₃ + r_c = (sbar_a * b + z_c * d) * Q₂ + 2 * p ∧
      (wbar_a * b + v_c * d) * P₃ = (sbar_a * b + z_c * d) * P₂ + 2 * q + tbar_a)) ∧
    ((s_a * b + s_c * d) * (wbar_a * b + v_c * d) =
       (w_a * b + w_c * d) * (sbar_a * b + z_c * d) + p * b + q * d + (p_c + q_a) * (b * d) ∧
     (s_a * b + s_c * d) * (wbar_a * b + v_c * d) + t_a * r_c =
       (w_a * b + w_c * d) * (sbar_a * b + z_c * d) + 2 * p * b + 2 * q * d + tbar_a * u_c ∧
     (w_a * b + w_c * d) * (sbar_a * b + z_c * d) <
       (s_a * b + s_c * d) * (wbar_a * b + v_c * d)) ∧
    ((w_a * w_c + wbar_a * v_c) * (b * d) + (wbar_a * b + v_c * d + 2 * w_p) * w_p =
       P₂ * Q₂ * (t_a * u_c + tbar_a * r_c) + (w_a * b + w_c * d) * w_p ∧
     (w_a * v_c + wbar_a * w_c) * (b * d) + (w_a * b + w_c * d) * w_p =
       P₂ * Q₂ * (t_a * r_c + tbar_a * u_c) + (wbar_a * b + v_c * d + 2 * w_p) * w_p ∧
     (s_a * s_c + sbar_a * z_c) * (b * d) + (sbar_a * b + z_c * d + 2 * s_p) * s_p =
       P₃ * Q₃ * (t_a * u_c + tbar_a * r_c) + (s_a * b + s_c * d) * s_p ∧
     (s_a * z_c + sbar_a * s_c) * (b * d) + (s_a * b + s_c * d) * s_p =
       P₃ * Q₃ * (t_a * r_c + tbar_a * u_c) + (sbar_a * b + z_c * d + 2 * s_p) * s_p) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c
  change q = c * d at hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by nlinarith [h_det3, Nat.mul_pos hQ₃ hP₂]
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hp_fac; omega)
  have ha_lt_Q₃ : a < Q₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_right a hb_pos) (hp_fac ▸ hp_lt)
  have ha_ndvd : ¬ (Q₂ ∣ a) := fun hd => hp_ndvd (hp_fac ▸ dvd_mul_of_dvd_left hd b)
  obtain ⟨⟨_, hq_P₃⟩, _, _⟩ :=
    floor_eq_div_even_and_odd_of_lt_Q₃ hQ₂ hQ₃ hα_lo hα_hi h_det3 hp_lt
  change q = (P₃ * p) / Q₃ at hq_P₃
  have hq_lt_P₃ : q < P₃ := by
    rw [hq_P₃]
    exact (Nat.div_lt_iff_lt_mul hQ₃).mpr (Nat.mul_lt_mul_of_pos_left hp_lt hP₃)
  have hc_lt_P₃ : c < P₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_right c hd_pos) (hq_fac ▸ hq_lt_P₃)
  have hq_ndvd_P₂ : ¬ (P₂ ∣ q) := by
    obtain ⟨h_dvd_iff, _⟩ :=
      even_convergent_dvd_iff_dvd_floor_of_lt_Q₃ hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt
    exact fun hd => hp_ndvd (h_dvd_iff.mpr hd)
  have hc_ndvd_P₂ : ¬ (P₂ ∣ c) := fun hd => hq_ndvd_P₂ (hq_fac ▸ dvd_mul_of_dvd_left hd d)
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_du := floor_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hd_pos hq_fac
  have h_comp := complementary_cofactor_coord_bridge_and_balance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sh := shifted_cofactor_coord_bridge_and_additive_duality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_fl := primal_dual_floor_reciprocity_of_lt_Q₃_P₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 ha_pos ha_lt_Q₃ hc_lt_P₃ hc_ndvd_P₂
  have h_cl := primal_dual_ceiling_reciprocity_and_box_conservation_of_lt_Q₃_P₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 ha_lt_Q₃ ha_ndvd hc_lt_P₃ hc_ndvd_P₂
  have h_cd := cross_domain_factor_determinant_and_anti_diagonal_conservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_un := cross_domain_unshifted_quadratic_product_balances_and_unit_collapse_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_six := cross_domain_sixteen_product_additive_expansions_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  have h_wab : w_a * b = Q₂ * t_a + w_p := h_pr.1.2.1.1
  have h_sab : s_a * b = Q₃ * t_a + s_p := h_pr.1.2.1.2
  clear h_pr
  have h_p_uc : p + u_c = d * p_c := Nat.add_sub_of_le h_du.2.1.1.1
  have h_wcd : w_c * d = P₂ * u_c + w_p := h_du.2.1.2.1.1
  have h_scd : s_c * d = P₃ * u_c + s_p := h_du.2.1.2.1.2
  clear h_du
  have h_wbara : wbar_a * b + w_p = Q₂ * tbar_a := h_comp.1.1.1
  have h_sbara : sbar_a * b + s_p = Q₃ * tbar_a := h_comp.1.1.2
  have h_vcd : v_c * d + w_p = P₂ * r_c := h_comp.2.1.1.1
  have h_zcd : z_c * d + s_p = P₃ * r_c := h_comp.2.1.1.2
  clear h_comp
  have h_ta_tbar : t_a + tbar_a = b := h_diag.1.1.1
  have h_tbar_add : q + tbar_a = b * (q_a + 1) := h_diag.1.1.2.2.2
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  have h_rc_add : d * k_c + r_c = p := h_diag.1.2.2.2.2
  clear h_diag
  have h_wbara_tbar1 : wbar_a * b = Q₂ * (tbar_a - 1) + wbar_p := h_sh.1.2.1.1
  have h_sbara_tbar1 : sbar_a * b = Q₃ * (tbar_a - 1) + sbar_p := h_sh.1.2.1.2
  have h_vcd_r1 : v_c * d = P₂ * (r_c - 1) + v_q := h_sh.2.1.2.1.1
  have h_zcd_r1 : z_c * d = P₃ * (r_c - 1) + z_q := h_sh.2.1.2.1.2
  clear h_sh
  have hs_a_Q₂ : s_a * Q₂ = w_a * Q₃ + a := h_fl.1.2.2.1.1
  have hs_a_P₂ : s_a * P₂ = w_a * P₃ + q_a := h_fl.1.2.2.1.2.1
  have h_vcQ₃ : v_c * Q₃ = z_c * Q₂ + k_c := h_fl.1.2.2.1.2.2.1
  have h_vcP₃ : v_c * P₃ = z_c * P₂ + c := h_fl.1.2.2.1.2.2.2
  have h_wz_le_sv : w_a * z_c ≤ s_a * v_c := le_of_lt h_fl.2.2.1.2.1.2
  clear h_fl
  have h_wbar_Q₃ : wbar_a * Q₃ = sbar_a * Q₂ + a := h_cl.1.2.1.1
  have h_wbar_P₃ : wbar_a * P₃ = sbar_a * P₂ + (q_a + 1) := h_cl.1.2.1.2
  have h_sw_le_ws : sbar_a * w_c ≤ wbar_a * s_c := le_of_lt h_cl.2.2.1.2.1.2.2
  clear h_cl
  have h_c1_bd : (s_a * v_c - w_a * z_c) * b * d + t_a * r_c = p * t_a + q * r_c :=
    h_cd.1.1.1.2.2.2
  have h_c2_bd : (wbar_a * s_c - sbar_a * w_c) * b * d = p * tbar_a + q * u_c + tbar_a * u_c :=
    h_cd.1.1.2.2.2.1
  clear h_cd
  have h_p2_w : wbar_a * v_c * (b * d) + (Q₂ * tbar_a + P₂ * r_c) * w_p =
      P₂ * Q₂ * (tbar_a * r_c) + w_p * w_p := h_un.1.1.1
  have h_p2_s : sbar_a * z_c * (b * d) + (Q₃ * tbar_a + P₃ * r_c) * s_p =
      P₃ * Q₃ * (tbar_a * r_c) + s_p * s_p := h_un.1.1.2
  have h_p3_w : w_a * v_c * (b * d) + Q₂ * w_p * t_a + w_p * w_p =
      P₂ * Q₂ * (t_a * r_c) + P₂ * w_p * r_c := h_un.2.1.1.1
  have h_p3_s : s_a * z_c * (b * d) + Q₃ * s_p * t_a + s_p * s_p =
      P₃ * Q₃ * (t_a * r_c) + P₃ * s_p * r_c := h_un.2.1.1.2
  have h_p4_w : wbar_a * w_c * (b * d) + P₂ * w_p * u_c + w_p * w_p =
      P₂ * Q₂ * (tbar_a * u_c) + Q₂ * w_p * tbar_a := h_un.2.2.1.1.1
  have h_p4_s : sbar_a * s_c * (b * d) + P₃ * s_p * u_c + s_p * s_p =
      P₃ * Q₃ * (tbar_a * u_c) + Q₃ * s_p * tbar_a := h_un.2.2.1.1.2
  clear h_un
  have h_p1_w : w_a * w_c * (b * d) =
      P₂ * Q₂ * (t_a * u_c) + (Q₂ * t_a + P₂ * u_c) * w_p + w_p * w_p := h_six.1.1.1
  have h_p1_s : s_a * s_c * (b * d) =
      P₃ * Q₃ * (t_a * u_c) + (Q₃ * t_a + P₃ * u_c) * s_p + s_p * s_p := h_six.1.1.2
  clear h_six
  -- 1. Coordinate decompositions and sum conservation
  have h_d1_w : w_a * b + w_c * d = Q₂ * t_a + P₂ * u_c + 2 * w_p := by
    linarith only [h_wab, h_wcd]
  have h_d1_s : s_a * b + s_c * d = Q₃ * t_a + P₃ * u_c + 2 * s_p := by
    linarith only [h_sab, h_scd]
  have h_d2_w : wbar_a * b + v_c * d + 2 * w_p = Q₂ * tbar_a + P₂ * r_c := by
    linarith only [h_wbara, h_vcd]
  have h_d2_s : sbar_a * b + z_c * d + 2 * s_p = Q₃ * tbar_a + P₃ * r_c := by
    linarith only [h_sbara, h_zcd]
  have h_d2_sh_w : wbar_a * b + v_c * d = Q₂ * (tbar_a - 1) + P₂ * (r_c - 1) + wbar_p + v_q := by
    linarith only [h_wbara_tbar1, h_vcd_r1]
  have h_d2_sh_s : sbar_a * b + z_c * d = Q₃ * (tbar_a - 1) + P₃ * (r_c - 1) + sbar_p + z_q := by
    linarith only [h_sbara_tbar1, h_zcd_r1]
  have h_wa_wbar : w_a + wbar_a = Q₂ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₂).le
  have h_sa_sbar : s_a + sbar_a = Q₃ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₃).le
  have h_wc_vc : w_c + v_c = P₂ := Nat.sub_add_cancel (Nat.mod_lt _ hP₂).le
  have h_sc_zc : s_c + z_c = P₃ := Nat.sub_add_cancel (Nat.mod_lt _ hP₃).le
  have h_sa_wbara : s_a * wbar_a = w_a * sbar_a + a := by
    have h1 : s_a * (w_a + wbar_a) = s_a * Q₂ := by rw [h_wa_wbar]
    have h2 : w_a * (s_a + sbar_a) = w_a * Q₃ := by rw [h_sa_sbar]
    have h3 : s_a * (w_a + wbar_a) = s_a * w_a + s_a * wbar_a := by ring
    have h4 : w_a * (s_a + sbar_a) = s_a * w_a + w_a * sbar_a := by ring
    linarith only [hs_a_Q₂, h1, h2, h3, h4]
  have h_sc_vc : s_c * v_c = w_c * z_c + c := by
    have h1 : v_c * (s_c + z_c) = v_c * P₃ := by rw [h_sc_zc]
    have h2 : z_c * (w_c + v_c) = z_c * P₂ := by rw [h_wc_vc]
    have h3 : v_c * (s_c + z_c) = s_c * v_c + v_c * z_c := by ring
    have h4 : z_c * (w_c + v_c) = w_c * z_c + v_c * z_c := by ring
    linarith only [h_vcP₃, h1, h2, h3, h4]
  have h_scQ₂ : s_c * Q₂ = w_c * Q₃ + p_c := by
    have h1 : (s_c + z_c) * Q₂ = P₃ * Q₂ := by rw [h_sc_zc]
    have h2 : Q₃ * (w_c + v_c) = Q₃ * P₂ := by rw [h_wc_vc]
    have h3 : (s_c + z_c) * Q₂ = s_c * Q₂ + z_c * Q₂ := by ring
    have h4 : Q₃ * (w_c + v_c) = w_c * Q₃ + v_c * Q₃ := by ring
    have h5 : p_c = k_c + 1 := rfl
    linarith only [h_det3, h_vcQ₃, h1, h2, h3, h4, h5]
  have h_scP₂ : s_c * P₂ = w_c * P₃ + c := by
    have h1 : (s_c + z_c) * P₂ = (w_c + v_c) * P₃ := by rw [h_sc_zc, h_wc_vc, mul_comm]
    have h2 : (s_c + z_c) * P₂ = s_c * P₂ + z_c * P₂ := by ring
    have h3 : (w_c + v_c) * P₃ = w_c * P₃ + v_c * P₃ := by ring
    linarith only [h_vcP₃, h1, h2, h3]
  have h_sv_sub : s_a * v_c - w_a * z_c + w_a * z_c = s_a * v_c := Nat.sub_add_cancel h_wz_le_sv
  have h_ws_sub : wbar_a * s_c - sbar_a * w_c + sbar_a * w_c = wbar_a * s_c :=
    Nat.sub_add_cancel h_sw_le_ws
  have h_sv_bd : (s_a * v_c - w_a * z_c) * b * d + w_a * z_c * (b * d) = s_a * v_c * (b * d) := by
    have : (s_a * v_c - w_a * z_c) * b * d = (s_a * v_c - w_a * z_c) * (b * d) := by ring
    rw [this, ← add_mul, h_sv_sub]
  have h_ws_bd :
      (wbar_a * s_c - sbar_a * w_c) * b * d + sbar_a * w_c * (b * d) = wbar_a * s_c * (b * d) := by
    have : (wbar_a * s_c - sbar_a * w_c) * b * d = (wbar_a * s_c - sbar_a * w_c) * (b * d) := by ring
    rw [this, ← add_mul, h_ws_sub]
  have h_qsum1 : (w_a * w_c + wbar_a * v_c) * (b * d) + (Q₂ * tbar_a + P₂ * r_c) * w_p =
      P₂ * Q₂ * (t_a * u_c + tbar_a * r_c) + (Q₂ * t_a + P₂ * u_c + 2 * w_p) * w_p := by
    have h1 : (w_a * w_c + wbar_a * v_c) * (b * d) =
        w_a * w_c * (b * d) + wbar_a * v_c * (b * d) := by ring
    have h2 : P₂ * Q₂ * (t_a * u_c + tbar_a * r_c) =
        P₂ * Q₂ * (t_a * u_c) + P₂ * Q₂ * (tbar_a * r_c) := by ring
    have h3 : (Q₂ * t_a + P₂ * u_c + 2 * w_p) * w_p =
        (Q₂ * t_a + P₂ * u_c) * w_p + w_p * w_p + w_p * w_p := by ring
    linarith only [h_p1_w, h_p2_w, h1, h2, h3]
  have h_qsum2 : (w_a * v_c + wbar_a * w_c) * (b * d) + (Q₂ * t_a + P₂ * u_c + 2 * w_p) * w_p =
      P₂ * Q₂ * (t_a * r_c + tbar_a * u_c) + (Q₂ * tbar_a + P₂ * r_c) * w_p := by
    have h1 : (w_a * v_c + wbar_a * w_c) * (b * d) =
        w_a * v_c * (b * d) + wbar_a * w_c * (b * d) := by ring
    have h2 : (Q₂ * t_a + P₂ * u_c + 2 * w_p) * w_p =
        Q₂ * w_p * t_a + P₂ * w_p * u_c + w_p * w_p + w_p * w_p := by ring
    have h3 : P₂ * Q₂ * (t_a * r_c + tbar_a * u_c) =
        P₂ * Q₂ * (t_a * r_c) + P₂ * Q₂ * (tbar_a * u_c) := by ring
    have h4 : (Q₂ * tbar_a + P₂ * r_c) * w_p = P₂ * w_p * r_c + Q₂ * w_p * tbar_a := by ring
    linarith only [h_p3_w, h_p4_w, h1, h2, h3, h4]
  have h_qsum3 : (s_a * s_c + sbar_a * z_c) * (b * d) + (Q₃ * tbar_a + P₃ * r_c) * s_p =
      P₃ * Q₃ * (t_a * u_c + tbar_a * r_c) + (Q₃ * t_a + P₃ * u_c + 2 * s_p) * s_p := by
    have h1 : (s_a * s_c + sbar_a * z_c) * (b * d) =
        s_a * s_c * (b * d) + sbar_a * z_c * (b * d) := by ring
    have h2 : P₃ * Q₃ * (t_a * u_c + tbar_a * r_c) =
        P₃ * Q₃ * (t_a * u_c) + P₃ * Q₃ * (tbar_a * r_c) := by ring
    have h3 : (Q₃ * t_a + P₃ * u_c + 2 * s_p) * s_p =
        (Q₃ * t_a + P₃ * u_c) * s_p + s_p * s_p + s_p * s_p := by ring
    linarith only [h_p1_s, h_p2_s, h1, h2, h3]
  have h_qsum4 : (s_a * z_c + sbar_a * s_c) * (b * d) + (Q₃ * t_a + P₃ * u_c + 2 * s_p) * s_p =
      P₃ * Q₃ * (t_a * r_c + tbar_a * u_c) + (Q₃ * tbar_a + P₃ * r_c) * s_p := by
    have h1 : (s_a * z_c + sbar_a * s_c) * (b * d) =
        s_a * z_c * (b * d) + sbar_a * s_c * (b * d) := by ring
    have h2 : (Q₃ * t_a + P₃ * u_c + 2 * s_p) * s_p =
        Q₃ * s_p * t_a + P₃ * s_p * u_c + s_p * s_p + s_p * s_p := by ring
    have h3 : P₃ * Q₃ * (t_a * r_c + tbar_a * u_c) =
        P₃ * Q₃ * (t_a * r_c) + P₃ * Q₃ * (tbar_a * u_c) := by ring
    have h4 : (Q₃ * tbar_a + P₃ * r_c) * s_p = P₃ * s_p * r_c + Q₃ * s_p * tbar_a := by ring
    linarith only [h_p3_s, h_p4_s, h1, h2, h3, h4]
  have h_sum_w : (w_a * b + w_c * d) + (wbar_a * b + v_c * d) = Q₂ * b + P₂ * d := by
    calc (w_a * b + w_c * d) + (wbar_a * b + v_c * d)
      _ = (w_a + wbar_a) * b + (w_c + v_c) * d := by ring
      _ = Q₂ * b + P₂ * d := by rw [h_wa_wbar, h_wc_vc]
  have h_sum_s : (s_a * b + s_c * d) + (sbar_a * b + z_c * d) = Q₃ * b + P₃ * d := by
    calc (s_a * b + s_c * d) + (sbar_a * b + z_c * d)
      _ = (s_a + sbar_a) * b + (s_c + z_c) * d := by ring
      _ = Q₃ * b + P₃ * d := by rw [h_sa_sbar, h_sc_zc]
  -- 2. Uniform-sign convergent determinant equations for `D₁` and `D₂`
  have h_d1_detQ : (s_a * b + s_c * d) * Q₂ = (w_a * b + w_c * d) * Q₃ + 2 * p + u_c := by
    have h1 : (s_a * Q₂) * b + (s_c * Q₂) * d = (w_a * Q₃ + a) * b + (w_c * Q₃ + p_c) * d := by
      rw [hs_a_Q₂, h_scQ₂]
    have h2 : a * b = p := hp_fac.symm
    have h3 : p_c * d = p + u_c := by linarith only [h_p_uc, mul_comm d p_c]
    calc (s_a * b + s_c * d) * Q₂
      _ = (s_a * Q₂) * b + (s_c * Q₂) * d := by ring
      _ = (w_a * Q₃ + a) * b + (w_c * Q₃ + p_c) * d := h1
      _ = (w_a * b + w_c * d) * Q₃ + a * b + p_c * d := by ring
      _ = (w_a * b + w_c * d) * Q₃ + 2 * p + u_c := by linarith only [h2, h3]
  have h_d1_detP1 : (s_a * b + s_c * d) * P₂ = (w_a * b + w_c * d) * P₃ + q + b * q_a := by
    calc (s_a * b + s_c * d) * P₂
      _ = (s_a * P₂) * b + (s_c * P₂) * d := by ring
      _ = (w_a * P₃ + q_a) * b + (w_c * P₃ + c) * d := by rw [hs_a_P₂, h_scP₂]
      _ = (w_a * b + w_c * d) * P₃ + c * d + b * q_a := by ring
      _ = (w_a * b + w_c * d) * P₃ + q + b * q_a := by rw [← hq_fac]
  have h_d1_detP2 : (s_a * b + s_c * d) * P₂ + t_a = (w_a * b + w_c * d) * P₃ + 2 * q := by
    linarith only [h_d1_detP1, h_bqa_ta]
  have h_d2_detQ1 : (wbar_a * b + v_c * d) * Q₃ = (sbar_a * b + z_c * d) * Q₂ + p + d * k_c := by
    calc (wbar_a * b + v_c * d) * Q₃
      _ = (wbar_a * Q₃) * b + (v_c * Q₃) * d := by ring
      _ = (sbar_a * Q₂ + a) * b + (z_c * Q₂ + k_c) * d := by rw [h_wbar_Q₃, h_vcQ₃]
      _ = (sbar_a * b + z_c * d) * Q₂ + a * b + d * k_c := by ring
      _ = (sbar_a * b + z_c * d) * Q₂ + p + d * k_c := by rw [← hp_fac]
  have h_d2_detQ2 : (wbar_a * b + v_c * d) * Q₃ + r_c = (sbar_a * b + z_c * d) * Q₂ + 2 * p := by
    linarith only [h_d2_detQ1, h_rc_add]
  have h_d2_detP : (wbar_a * b + v_c * d) * P₃ = (sbar_a * b + z_c * d) * P₂ + 2 * q + tbar_a := by
    have h1 : (wbar_a * P₃) * b + (v_c * P₃) * d =
        (sbar_a * P₂ + (q_a + 1)) * b + (z_c * P₂ + c) * d := by
      rw [h_wbar_P₃, h_vcP₃]
    have h2 : (q_a + 1) * b = q + tbar_a := by linarith only [h_tbar_add, mul_comm b (q_a + 1)]
    have h3 : c * d = q := hq_fac.symm
    calc (wbar_a * b + v_c * d) * P₃
      _ = (wbar_a * P₃) * b + (v_c * P₃) * d := by ring
      _ = (sbar_a * P₂ + (q_a + 1)) * b + (z_c * P₂ + c) * d := h1
      _ = (sbar_a * b + z_c * d) * P₂ + (q_a + 1) * b + c * d := by ring
      _ = (sbar_a * b + z_c * d) * P₂ + 2 * q + tbar_a := by linarith only [h2, h3]
  -- 3. 2×2 Cross-determinant of `(D₁, D₂)` and strict positivity
  have h_pb : a * (b * b) = p * b := by rw [← mul_assoc, ← hp_fac]
  have h_qd : c * (d * d) = q * d := by rw [← mul_assoc, ← hq_fac]
  have h_pcqa_bd : (p_c + q_a) * (b * d) + t_a * r_c = p * b + q * d + tbar_a * u_c := by
    have h_pb_split : p * t_a + p * tbar_a = p * b := by
      calc p * t_a + p * tbar_a = p * (t_a + tbar_a) := by ring
        _ = p * b := by rw [h_ta_tbar]
    have h_qd_split : q * r_c + q * u_c = q * d := by
      calc q * r_c + q * u_c = q * (r_c + u_c) := by ring
        _ = q * d := by rw [h_rc_uc]
    have h_pc_bd : p_c * (b * d) = p * b + b * u_c := by
      calc p_c * (b * d) = b * (d * p_c) := by ring
        _ = b * (p + u_c) := by rw [← h_p_uc]
        _ = p * b + b * u_c := by ring
    have h_qa_bd : q_a * (b * d) + d * t_a = q * d := by
      calc q_a * (b * d) + d * t_a = (b * q_a + t_a) * d := by ring
        _ = q * d := by rw [h_bqa_ta]
    have h_bu_dt : b * u_c + t_a * r_c = d * t_a + tbar_a * u_c := by
      calc b * u_c + t_a * r_c = (t_a + tbar_a) * u_c + t_a * r_c := by rw [← h_ta_tbar]
        _ = (r_c + u_c) * t_a + tbar_a * u_c := by ring
        _ = d * t_a + tbar_a * u_c := by rw [h_rc_uc]
    have h_add : (p_c + q_a) * (b * d) = p_c * (b * d) + q_a * (b * d) := by ring
    linarith only [h_pc_bd, h_qa_bd, h_bu_dt, h_add]
  have h_d12_det2 : (s_a * b + s_c * d) * (wbar_a * b + v_c * d) + t_a * r_c =
      (w_a * b + w_c * d) * (sbar_a * b + z_c * d) + 2 * p * b + 2 * q * d + tbar_a * u_c := by
    have h_exp1 : (s_a * b + s_c * d) * (wbar_a * b + v_c * d) =
        (s_a * wbar_a) * (b * b) + (s_c * v_c) * (d * d) +
          (s_a * v_c + wbar_a * s_c) * (b * d) := by ring
    have h_exp2 : (w_a * b + w_c * d) * (sbar_a * b + z_c * d) =
        (w_a * sbar_a) * (b * b) + (w_c * z_c) * (d * d) +
          (w_a * z_c + sbar_a * w_c) * (b * d) := by ring
    have h_bb : (s_a * wbar_a) * (b * b) = (w_a * sbar_a) * (b * b) + p * b := by
      calc (s_a * wbar_a) * (b * b) = (w_a * sbar_a + a) * (b * b) := by rw [h_sa_wbara]
        _ = (w_a * sbar_a) * (b * b) + a * (b * b) := by ring
        _ = (w_a * sbar_a) * (b * b) + p * b := by rw [h_pb]
    have h_dd : (s_c * v_c) * (d * d) = (w_c * z_c) * (d * d) + q * d := by
      calc (s_c * v_c) * (d * d) = (w_c * z_c + c) * (d * d) := by rw [h_sc_vc]
        _ = (w_c * z_c) * (d * d) + c * (d * d) := by ring
        _ = (w_c * z_c) * (d * d) + q * d := by rw [h_qd]
    have h_pb_split : p * t_a + p * tbar_a = p * b := by
      calc p * t_a + p * tbar_a = p * (t_a + tbar_a) := by ring
        _ = p * b := by rw [h_ta_tbar]
    have h_qd_split : q * r_c + q * u_c = q * d := by
      calc q * r_c + q * u_c = q * (r_c + u_c) := by ring
        _ = q * d := by rw [h_rc_uc]
    have h_bd_swap :
        (s_a * v_c + wbar_a * s_c) * (b * d) + t_a * r_c =
        (w_a * z_c + sbar_a * w_c) * (b * d) + p * t_a + p * tbar_a + q * r_c + q * u_c + tbar_a * u_c := by
      have h1 : (s_a * v_c + wbar_a * s_c) * (b * d) =
          s_a * v_c * (b * d) + wbar_a * s_c * (b * d) := by ring
      have h2 : (w_a * z_c + sbar_a * w_c) * (b * d) =
          w_a * z_c * (b * d) + sbar_a * w_c * (b * d) := by ring
      linarith only [h_c1_bd, h_c2_bd, h_sv_bd, h_ws_bd, h1, h2]
    have h_2pb : 2 * p * b = p * b + p * b := by ring
    have h_2qd : 2 * q * d = q * d + q * d := by ring
    linarith only [h_exp1, h_exp2, h_bb, h_dd, h_pb_split, h_qd_split, h_bd_swap, h_2pb, h_2qd]
  have h_d12_det1 : (s_a * b + s_c * d) * (wbar_a * b + v_c * d) =
      (w_a * b + w_c * d) * (sbar_a * b + z_c * d) + p * b + q * d + (p_c + q_a) * (b * d) := by
    have h_2pb : 2 * p * b = p * b + p * b := by ring
    have h_2qd : 2 * q * d = q * d + q * d := by ring
    linarith only [h_d12_det2, h_pcqa_bd, h_2pb, h_2qd]
  have h_d12_lt : (w_a * b + w_c * d) * (sbar_a * b + z_c * d) <
      (s_a * b + s_c * d) * (wbar_a * b + v_c * d) := by
    have h_pb_pos : 0 < p * b := Nat.mul_pos hp_pos hb_pos
    have h_qd_nn : 0 ≤ q * d := Nat.zero_le _
    have h_pcqa_nn : 0 ≤ (p_c + q_a) * (b * d) := Nat.zero_le _
    linarith only [h_d12_det1, h_pb_pos, h_qd_nn, h_pcqa_nn]
  -- 4. Diagonal cofactor-sum rewrite of quadratic cross-domain product sums
  have h_q1 : (w_a * w_c + wbar_a * v_c) * (b * d) + (wbar_a * b + v_c * d + 2 * w_p) * w_p =
      P₂ * Q₂ * (t_a * u_c + tbar_a * r_c) + (w_a * b + w_c * d) * w_p := by
    rw [h_d2_w, h_d1_w]
    exact h_qsum1
  have h_q2 : (w_a * v_c + wbar_a * w_c) * (b * d) + (w_a * b + w_c * d) * w_p =
      P₂ * Q₂ * (t_a * r_c + tbar_a * u_c) + (wbar_a * b + v_c * d + 2 * w_p) * w_p := by
    rw [h_d1_w, h_d2_w]
    exact h_qsum2
  have h_q3 : (s_a * s_c + sbar_a * z_c) * (b * d) + (sbar_a * b + z_c * d + 2 * s_p) * s_p =
      P₃ * Q₃ * (t_a * u_c + tbar_a * r_c) + (s_a * b + s_c * d) * s_p := by
    rw [h_d2_s, h_d1_s]
    exact h_qsum3
  have h_q4 : (s_a * z_c + sbar_a * s_c) * (b * d) + (s_a * b + s_c * d) * s_p =
      P₃ * Q₃ * (t_a * r_c + tbar_a * u_c) + (sbar_a * b + z_c * d + 2 * s_p) * s_p := by
    rw [h_d1_s, h_d2_s]
    exact h_qsum4
  exact ⟨⟨⟨h_d1_w, h_d1_s⟩, ⟨h_d2_w, h_d2_s⟩, ⟨h_d2_sh_w, h_d2_sh_s⟩, ⟨h_sum_w, h_sum_s⟩⟩,
    ⟨⟨h_d1_detQ, h_d1_detP1, h_d1_detP2⟩, ⟨h_d2_detQ1, h_d2_detQ2, h_d2_detP⟩⟩,
    ⟨h_d12_det1, h_d12_det2, h_d12_lt⟩,
    ⟨h_q1, h_q2, h_q3, h_q4⟩⟩

/-- **Diagonal-Unimodular and Diagonal-OffDiagonal Cross-Determinant & Slope Separation Theorem**:
    Under the hypotheses of `diagonal_cofactor_sum_vectors_and_determinant_conservation_of_lt_Q₃`,
    the exterior diagonal cofactor-sum vectors
    $$D_1 = (w_a b + w_c d,\ s_a b + s_c d), \qquad
      D_2 = (\bar{w}_a b + v_c d,\ \bar{s}_a b + z_c d)$$
    satisfy exact additive bridge laws and 8 subtraction-free 2×2 cross-determinant identities
    against the unimodular vectors $U_1 = (w_a b + v_q, s_a b + z_q)$,
    $U_2 = (w_c d + \bar{w}_p, s_c d + \bar{s}_p)$ and the interior off-diagonal cofactor-sum
    vectors $V_1 = (w_a b + v_c d, s_a b + z_c d)$, $V_2 = (\bar{w}_a b + w_c d, \bar{s}_a b + s_c d)$:
    1. **Unimodular-Diagonal Additive Bridge Laws**:
       $$U_1 + U_2 = D_1 + (\bar{w}_p + v_q,\ \bar{s}_p + z_q)
         = \big(Q_2 (t_a + 1) + P_2 (u_c + 1),\ Q_3 (t_a + 1) + P_3 (u_c + 1)\big),$$
       $$D_1 + D_2 = U_1 + U_2 + \big(Q_2 (\bar{t}_a - 1) + P_2 (r_c - 1),\ Q_3 (\bar{t}_a - 1) + P_3 (r_c - 1)\big).$$
    2. **Cross-Determinants and Strict Slope Separation of $D_1$ above $\{U_1, U_2, V_1, V_2\}$**:
       $$(s_a b + s_c d)(w_a b + v_q) = (w_a b + w_c d)(s_a b + z_q) + (2 p + u_c) t_a + q + b q_a,$$
       $$(s_a b + s_c d)(w_c d + \bar{w}_p) = (w_a b + w_c d)(s_c d + \bar{s}_p) + 2 p + (q + b q_a + 1) u_c,$$
       $$(s_a b + s_c d)(w_a b + v_c d) = (w_a b + w_c d)(s_a b + z_c d) + (2 p + u_c) t_a + (q + b q_a) r_c,$$
       $$(s_a b + s_c d)(\bar{w}_a b + w_c d) = (w_a b + w_c d)(\bar{s}_a b + s_c d) + (2 p + u_c) \bar{t}_a + (q + b q_a) u_c,$$
       with $(w_a b + w_c d) Y < (s_a b + s_c d) X$ for all $(X, Y) \in \{U_1, U_2, V_1, V_2\}$.
    3. **Cross-Determinants and Strict Slope Separation of $D_2$ below $\{U_1, U_2, V_1, V_2\}$**:
       $$(\bar{w}_a b + v_c d)(s_a b + z_q) = (\bar{s}_a b + z_c d)(w_a b + v_q) + (p + d k_c) t_a + 2 q + \bar{t}_a,$$
       $$(\bar{w}_a b + v_c d)(s_c d + \bar{s}_p) = (\bar{s}_a b + z_c d)(w_c d + \bar{w}_p) + p + d k_c + (2 q + \bar{t}_a) u_c,$$
       $$(\bar{w}_a b + v_c d)(s_a b + z_c d) = (\bar{s}_a b + z_c d)(w_a b + v_c d) + (p + d k_c) t_a + (2 q + \bar{t}_a) r_c,$$
       $$(\bar{w}_a b + v_c d)(\bar{s}_a b + s_c d) = (\bar{s}_a b + z_c d)(\bar{w}_a b + w_c d) + (p + d k_c) \bar{t}_a + (2 q + \bar{t}_a) u_c,$$
       with $(\bar{s}_a b + z_c d) X < (\bar{w}_a b + v_c d) Y$ for all $(X, Y) \in \{U_1, U_2, V_1, V_2\}$. -/
theorem diagonal_unimodular_and_off_diagonal_cross_determinant_of_lt_Q₃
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
    -- 1. Unimodular-Diagonal additive bridge laws
    (((w_a * b + v_q) + (w_c * d + wbar_p) = (w_a * b + w_c * d) + (wbar_p + v_q) ∧
      (s_a * b + z_q) + (s_c * d + sbar_p) = (s_a * b + s_c * d) + (sbar_p + z_q)) ∧
     ((w_a * b + v_q) + (w_c * d + wbar_p) = Q₂ * (t_a + 1) + P₂ * (u_c + 1) ∧
      (s_a * b + z_q) + (s_c * d + sbar_p) = Q₃ * (t_a + 1) + P₃ * (u_c + 1)) ∧
     ((w_a * b + w_c * d) + (wbar_a * b + v_c * d) =
        (w_a * b + v_q) + (w_c * d + wbar_p) + Q₂ * (tbar_a - 1) + P₂ * (r_c - 1) ∧
      (s_a * b + s_c * d) + (sbar_a * b + z_c * d) =
        (s_a * b + z_q) + (s_c * d + sbar_p) + Q₃ * (tbar_a - 1) + P₃ * (r_c - 1))) ∧
    -- 2. Cross-determinants and strict slope separation of D₁ above {U₁, U₂, V₁, V₂}
    (((s_a * b + s_c * d) * (w_a * b + v_q) =
        (w_a * b + w_c * d) * (s_a * b + z_q) + (2 * p + u_c) * t_a + q + b * q_a ∧
      (w_a * b + w_c * d) * (s_a * b + z_q) < (s_a * b + s_c * d) * (w_a * b + v_q)) ∧
     ((s_a * b + s_c * d) * (w_c * d + wbar_p) =
        (w_a * b + w_c * d) * (s_c * d + sbar_p) + 2 * p + (q + b * q_a + 1) * u_c ∧
      (w_a * b + w_c * d) * (s_c * d + sbar_p) < (s_a * b + s_c * d) * (w_c * d + wbar_p)) ∧
     ((s_a * b + s_c * d) * (w_a * b + v_c * d) =
        (w_a * b + w_c * d) * (s_a * b + z_c * d) + (2 * p + u_c) * t_a + (q + b * q_a) * r_c ∧
      (w_a * b + w_c * d) * (s_a * b + z_c * d) < (s_a * b + s_c * d) * (w_a * b + v_c * d)) ∧
     ((s_a * b + s_c * d) * (wbar_a * b + w_c * d) =
        (w_a * b + w_c * d) * (sbar_a * b + s_c * d) + (2 * p + u_c) * tbar_a + (q + b * q_a) * u_c ∧
      (w_a * b + w_c * d) * (sbar_a * b + s_c * d) < (s_a * b + s_c * d) * (wbar_a * b + w_c * d))) ∧
    -- 3. Cross-determinants and strict slope separation of D₂ below {U₁, U₂, V₁, V₂}
    (((wbar_a * b + v_c * d) * (s_a * b + z_q) =
        (sbar_a * b + z_c * d) * (w_a * b + v_q) + (p + d * k_c) * t_a + 2 * q + tbar_a ∧
      (sbar_a * b + z_c * d) * (w_a * b + v_q) < (wbar_a * b + v_c * d) * (s_a * b + z_q)) ∧
     ((wbar_a * b + v_c * d) * (s_c * d + sbar_p) =
        (sbar_a * b + z_c * d) * (w_c * d + wbar_p) + p + d * k_c + (2 * q + tbar_a) * u_c ∧
      (sbar_a * b + z_c * d) * (w_c * d + wbar_p) < (wbar_a * b + v_c * d) * (s_c * d + sbar_p)) ∧
     ((wbar_a * b + v_c * d) * (s_a * b + z_c * d) =
        (sbar_a * b + z_c * d) * (w_a * b + v_c * d) + (p + d * k_c) * t_a + (2 * q + tbar_a) * r_c ∧
      (sbar_a * b + z_c * d) * (w_a * b + v_c * d) < (wbar_a * b + v_c * d) * (s_a * b + z_c * d)) ∧
     ((wbar_a * b + v_c * d) * (sbar_a * b + s_c * d) =
        (sbar_a * b + z_c * d) * (wbar_a * b + w_c * d) + (p + d * k_c) * tbar_a + (2 * q + tbar_a) * u_c ∧
      (sbar_a * b + z_c * d) * (wbar_a * b + w_c * d) < (wbar_a * b + v_c * d) * (sbar_a * b + s_c * d))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have hq_pos : 0 < q := by
    have ⟨⟨hq_div, _⟩, _, _⟩ := floor_eq_div_even_and_odd_of_lt_Q₃ hQ₂ hQ₃ hα_lo hα_hi h_det3 hp_lt
    have h1 : Q₂ ≤ P₂ * p := le_trans hQ₂_le_P₂ (Nat.le_mul_of_pos_right P₂ hp_pos)
    have hq_ge : 1 ≤ P₂ * p / Q₂ := (Nat.le_div_iff_mul_le hQ₂).2 (by simpa using h1)
    change 0 < ⌊α * (p : ℝ)⌋₊
    omega
  have h_uni := unimodular_cofactor_remainder_vectors_and_cross_determinant_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_w : w_a * b + v_q = Q₂ * t_a + P₂ := h_uni.1.1.1
  have h_u1_s : s_a * b + z_q = Q₃ * t_a + P₃ := h_uni.1.1.2
  have h_u2_w : w_c * d + wbar_p = P₂ * u_c + Q₂ := h_uni.2.1.1.1
  have h_u2_s : s_c * d + sbar_p = P₃ * u_c + Q₃ := h_uni.2.1.1.2
  clear h_uni
  have h_br := unimodular_and_cofactor_sum_determinant_bridge_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_v1_w : w_a * b + v_c * d = (w_a * b + v_q) + P₂ * (r_c - 1) := h_br.1.1.1
  have h_v1_s : s_a * b + z_c * d = (s_a * b + z_q) + P₃ * (r_c - 1) := h_br.1.1.2
  have h_v2_w : wbar_a * b + w_c * d = (w_c * d + wbar_p) + Q₂ * (tbar_a - 1) := h_br.1.2.1
  have h_v2_s : sbar_a * b + s_c * d = (s_c * d + sbar_p) + Q₃ * (tbar_a - 1) := h_br.1.2.2
  clear h_br
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_ge : 1 ≤ tbar_a := h_jd.1.1.2.1
  have h_rc_ge : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_diag := diagonal_cofactor_sum_vectors_and_determinant_conservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_d2_sh_w : wbar_a * b + v_c * d = Q₂ * (tbar_a - 1) + P₂ * (r_c - 1) + wbar_p + v_q :=
    h_diag.1.2.2.1.1
  have h_d2_sh_s : sbar_a * b + z_c * d = Q₃ * (tbar_a - 1) + P₃ * (r_c - 1) + sbar_p + z_q :=
    h_diag.1.2.2.1.2
  have h_d1_detQ : (s_a * b + s_c * d) * Q₂ = (w_a * b + w_c * d) * Q₃ + 2 * p + u_c :=
    h_diag.2.1.1.1
  have h_d1_detP1 : (s_a * b + s_c * d) * P₂ = (w_a * b + w_c * d) * P₃ + q + b * q_a :=
    h_diag.2.1.1.2.1
  have h_d2_detQ1 : (wbar_a * b + v_c * d) * Q₃ = (sbar_a * b + z_c * d) * Q₂ + p + d * k_c :=
    h_diag.2.1.2.1
  have h_d2_detP : (wbar_a * b + v_c * d) * P₃ = (sbar_a * b + z_c * d) * P₂ + 2 * q + tbar_a :=
    h_diag.2.1.2.2.2
  clear h_diag
  have h_rc1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel h_rc_ge
  have h_tbar1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel h_tbar_ge
  -- 1. Unimodular-Diagonal additive bridge laws
  have h_br1_w : (w_a * b + v_q) + (w_c * d + wbar_p) = (w_a * b + w_c * d) + (wbar_p + v_q) := by
    ring
  have h_br1_s : (s_a * b + z_q) + (s_c * d + sbar_p) = (s_a * b + s_c * d) + (sbar_p + z_q) := by
    ring
  have h_br2_w : (w_a * b + v_q) + (w_c * d + wbar_p) = Q₂ * (t_a + 1) + P₂ * (u_c + 1) := by
    rw [h_u1_w, h_u2_w]; ring
  have h_br2_s : (s_a * b + z_q) + (s_c * d + sbar_p) = Q₃ * (t_a + 1) + P₃ * (u_c + 1) := by
    rw [h_u1_s, h_u2_s]; ring
  have h_br3_w : (w_a * b + w_c * d) + (wbar_a * b + v_c * d) =
      (w_a * b + v_q) + (w_c * d + wbar_p) + Q₂ * (tbar_a - 1) + P₂ * (r_c - 1) := by
    linarith only [h_d2_sh_w, h_br1_w]
  have h_br3_s : (s_a * b + s_c * d) + (sbar_a * b + z_c * d) =
      (s_a * b + z_q) + (s_c * d + sbar_p) + Q₃ * (tbar_a - 1) + P₃ * (r_c - 1) := by
    linarith only [h_d2_sh_s, h_br1_s]
  -- 2. Cross-determinants of D₁ above {U₁, U₂, V₁, V₂}
  have h_d1_u1 : (s_a * b + s_c * d) * (w_a * b + v_q) =
      (w_a * b + w_c * d) * (s_a * b + z_q) + (2 * p + u_c) * t_a + q + b * q_a := by
    calc (s_a * b + s_c * d) * (w_a * b + v_q)
        = (s_a * b + s_c * d) * (Q₂ * t_a + P₂) := by rw [h_u1_w]
      _ = ((s_a * b + s_c * d) * Q₂) * t_a + (s_a * b + s_c * d) * P₂ := by ring
      _ = ((w_a * b + w_c * d) * Q₃ + 2 * p + u_c) * t_a +
            ((w_a * b + w_c * d) * P₃ + q + b * q_a) := by rw [h_d1_detQ, h_d1_detP1]
      _ = (w_a * b + w_c * d) * (Q₃ * t_a + P₃) + (2 * p + u_c) * t_a + q + b * q_a := by ring
      _ = (w_a * b + w_c * d) * (s_a * b + z_q) + (2 * p + u_c) * t_a + q + b * q_a := by
        rw [← h_u1_s]
  have h_d1_u1_lt : (w_a * b + w_c * d) * (s_a * b + z_q) <
      (s_a * b + s_c * d) * (w_a * b + v_q) := by
    have h1 : 0 ≤ (2 * p + u_c) * t_a := Nat.zero_le _
    have h2 : 0 ≤ b * q_a := Nat.zero_le _
    linarith only [h_d1_u1, hq_pos, h1, h2]
  have h_d1_u2 : (s_a * b + s_c * d) * (w_c * d + wbar_p) =
      (w_a * b + w_c * d) * (s_c * d + sbar_p) + 2 * p + (q + b * q_a + 1) * u_c := by
    calc (s_a * b + s_c * d) * (w_c * d + wbar_p)
        = (s_a * b + s_c * d) * (P₂ * u_c + Q₂) := by rw [h_u2_w]
      _ = ((s_a * b + s_c * d) * P₂) * u_c + (s_a * b + s_c * d) * Q₂ := by ring
      _ = ((w_a * b + w_c * d) * P₃ + q + b * q_a) * u_c +
            ((w_a * b + w_c * d) * Q₃ + 2 * p + u_c) := by rw [h_d1_detP1, h_d1_detQ]
      _ = (w_a * b + w_c * d) * (P₃ * u_c + Q₃) + 2 * p + (q + b * q_a + 1) * u_c := by ring
      _ = (w_a * b + w_c * d) * (s_c * d + sbar_p) + 2 * p + (q + b * q_a + 1) * u_c := by
        rw [← h_u2_s]
  have h_d1_u2_lt : (w_a * b + w_c * d) * (s_c * d + sbar_p) <
      (s_a * b + s_c * d) * (w_c * d + wbar_p) := by
    have h1 : 0 < 2 * p := by linarith only [hp_pos]
    have h2 : 0 ≤ (q + b * q_a + 1) * u_c := Nat.zero_le _
    linarith only [h_d1_u2, h1, h2]
  have h_d1_v1 : (s_a * b + s_c * d) * (w_a * b + v_c * d) =
      (w_a * b + w_c * d) * (s_a * b + z_c * d) + (2 * p + u_c) * t_a + (q + b * q_a) * r_c := by
    calc (s_a * b + s_c * d) * (w_a * b + v_c * d)
        = (s_a * b + s_c * d) * ((w_a * b + v_q) + P₂ * (r_c - 1)) := by rw [h_v1_w]
      _ = (s_a * b + s_c * d) * (w_a * b + v_q) +
            ((s_a * b + s_c * d) * P₂) * (r_c - 1) := by ring
      _ = ((w_a * b + w_c * d) * (s_a * b + z_q) + (2 * p + u_c) * t_a + q + b * q_a) +
            ((w_a * b + w_c * d) * P₃ + q + b * q_a) * (r_c - 1) := by rw [h_d1_u1, h_d1_detP1]
      _ = (w_a * b + w_c * d) * ((s_a * b + z_q) + P₃ * (r_c - 1)) +
            (2 * p + u_c) * t_a + (q + b * q_a) * (r_c - 1 + 1) := by ring
      _ = (w_a * b + w_c * d) * (s_a * b + z_c * d) +
            (2 * p + u_c) * t_a + (q + b * q_a) * r_c := by rw [← h_v1_s, h_rc1]
  have h_d1_v1_lt : (w_a * b + w_c * d) * (s_a * b + z_c * d) <
      (s_a * b + s_c * d) * (w_a * b + v_c * d) := by
    have h1 : 0 ≤ (2 * p + u_c) * t_a := Nat.zero_le _
    have h2 : 0 < q + b * q_a := by
      have : 0 ≤ b * q_a := Nat.zero_le _
      linarith only [hq_pos, this]
    have h3 : 0 < r_c := by linarith only [h_rc_ge]
    have h4 : 0 < (q + b * q_a) * r_c := Nat.mul_pos h2 h3
    linarith only [h_d1_v1, h1, h4]
  have h_d1_v2 : (s_a * b + s_c * d) * (wbar_a * b + w_c * d) =
      (w_a * b + w_c * d) * (sbar_a * b + s_c * d) + (2 * p + u_c) * tbar_a + (q + b * q_a) * u_c := by
    calc (s_a * b + s_c * d) * (wbar_a * b + w_c * d)
        = (s_a * b + s_c * d) * ((w_c * d + wbar_p) + Q₂ * (tbar_a - 1)) := by rw [h_v2_w]
      _ = (s_a * b + s_c * d) * (w_c * d + wbar_p) +
            ((s_a * b + s_c * d) * Q₂) * (tbar_a - 1) := by ring
      _ = ((w_a * b + w_c * d) * (s_c * d + sbar_p) + 2 * p + (q + b * q_a + 1) * u_c) +
            ((w_a * b + w_c * d) * Q₃ + 2 * p + u_c) * (tbar_a - 1) := by rw [h_d1_u2, h_d1_detQ]
      _ = (w_a * b + w_c * d) * ((s_c * d + sbar_p) + Q₃ * (tbar_a - 1)) +
            (2 * p + u_c) * (tbar_a - 1 + 1) + (q + b * q_a) * u_c := by ring
      _ = (w_a * b + w_c * d) * (sbar_a * b + s_c * d) +
            (2 * p + u_c) * tbar_a + (q + b * q_a) * u_c := by rw [← h_v2_s, h_tbar1]
  have h_d1_v2_lt : (w_a * b + w_c * d) * (sbar_a * b + s_c * d) <
      (s_a * b + s_c * d) * (wbar_a * b + w_c * d) := by
    have h1 : 0 < 2 * p + u_c := by
      have : 0 ≤ u_c := Nat.zero_le _
      linarith only [hp_pos, this]
    have h2 : 0 < tbar_a := by linarith only [h_tbar_ge]
    have h3 : 0 < (2 * p + u_c) * tbar_a := Nat.mul_pos h1 h2
    have h4 : 0 ≤ (q + b * q_a) * u_c := Nat.zero_le _
    linarith only [h_d1_v2, h3, h4]
  -- 3. Cross-determinants of D₂ below {U₁, U₂, V₁, V₂}
  have h_d2_u1 : (wbar_a * b + v_c * d) * (s_a * b + z_q) =
      (sbar_a * b + z_c * d) * (w_a * b + v_q) + (p + d * k_c) * t_a + 2 * q + tbar_a := by
    calc (wbar_a * b + v_c * d) * (s_a * b + z_q)
        = (wbar_a * b + v_c * d) * (Q₃ * t_a + P₃) := by rw [h_u1_s]
      _ = ((wbar_a * b + v_c * d) * Q₃) * t_a + (wbar_a * b + v_c * d) * P₃ := by ring
      _ = ((sbar_a * b + z_c * d) * Q₂ + p + d * k_c) * t_a +
            ((sbar_a * b + z_c * d) * P₂ + 2 * q + tbar_a) := by rw [h_d2_detQ1, h_d2_detP]
      _ = (sbar_a * b + z_c * d) * (Q₂ * t_a + P₂) + (p + d * k_c) * t_a + 2 * q + tbar_a := by
        ring
      _ = (sbar_a * b + z_c * d) * (w_a * b + v_q) + (p + d * k_c) * t_a + 2 * q + tbar_a := by
        rw [← h_u1_w]
  have h_d2_u1_lt : (sbar_a * b + z_c * d) * (w_a * b + v_q) <
      (wbar_a * b + v_c * d) * (s_a * b + z_q) := by
    have h1 : 0 ≤ (p + d * k_c) * t_a := Nat.zero_le _
    have h2 : 0 ≤ 2 * q := Nat.zero_le _
    linarith only [h_d2_u1, h1, h2, h_tbar_ge]
  have h_d2_u2 : (wbar_a * b + v_c * d) * (s_c * d + sbar_p) =
      (sbar_a * b + z_c * d) * (w_c * d + wbar_p) + p + d * k_c + (2 * q + tbar_a) * u_c := by
    calc (wbar_a * b + v_c * d) * (s_c * d + sbar_p)
        = (wbar_a * b + v_c * d) * (P₃ * u_c + Q₃) := by rw [h_u2_s]
      _ = ((wbar_a * b + v_c * d) * P₃) * u_c + (wbar_a * b + v_c * d) * Q₃ := by ring
      _ = ((sbar_a * b + z_c * d) * P₂ + 2 * q + tbar_a) * u_c +
            ((sbar_a * b + z_c * d) * Q₂ + p + d * k_c) := by rw [h_d2_detP, h_d2_detQ1]
      _ = (sbar_a * b + z_c * d) * (P₂ * u_c + Q₂) + p + d * k_c + (2 * q + tbar_a) * u_c := by
        ring
      _ = (sbar_a * b + z_c * d) * (w_c * d + wbar_p) + p + d * k_c + (2 * q + tbar_a) * u_c := by
        rw [← h_u2_w]
  have h_d2_u2_lt : (sbar_a * b + z_c * d) * (w_c * d + wbar_p) <
      (wbar_a * b + v_c * d) * (s_c * d + sbar_p) := by
    have h1 : 0 ≤ d * k_c := Nat.zero_le _
    have h2 : 0 ≤ (2 * q + tbar_a) * u_c := Nat.zero_le _
    linarith only [h_d2_u2, hp_pos, h1, h2]
  have h_d2_v1 : (wbar_a * b + v_c * d) * (s_a * b + z_c * d) =
      (sbar_a * b + z_c * d) * (w_a * b + v_c * d) + (p + d * k_c) * t_a + (2 * q + tbar_a) * r_c := by
    calc (wbar_a * b + v_c * d) * (s_a * b + z_c * d)
        = (wbar_a * b + v_c * d) * ((s_a * b + z_q) + P₃ * (r_c - 1)) := by rw [h_v1_s]
      _ = (wbar_a * b + v_c * d) * (s_a * b + z_q) +
            ((wbar_a * b + v_c * d) * P₃) * (r_c - 1) := by ring
      _ = ((sbar_a * b + z_c * d) * (w_a * b + v_q) + (p + d * k_c) * t_a + 2 * q + tbar_a) +
            ((sbar_a * b + z_c * d) * P₂ + 2 * q + tbar_a) * (r_c - 1) := by rw [h_d2_u1, h_d2_detP]
      _ = (sbar_a * b + z_c * d) * ((w_a * b + v_q) + P₂ * (r_c - 1)) +
            (p + d * k_c) * t_a + (2 * q + tbar_a) * (r_c - 1 + 1) := by ring
      _ = (sbar_a * b + z_c * d) * (w_a * b + v_c * d) +
            (p + d * k_c) * t_a + (2 * q + tbar_a) * r_c := by rw [← h_v1_w, h_rc1]
  have h_d2_v1_lt : (sbar_a * b + z_c * d) * (w_a * b + v_c * d) <
      (wbar_a * b + v_c * d) * (s_a * b + z_c * d) := by
    have h1 : 0 ≤ (p + d * k_c) * t_a := Nat.zero_le _
    have h2 : 0 < 2 * q + tbar_a := by
      have : 0 ≤ 2 * q := Nat.zero_le _
      linarith only [h_tbar_ge, this]
    have h3 : 0 < r_c := by linarith only [h_rc_ge]
    have h4 : 0 < (2 * q + tbar_a) * r_c := Nat.mul_pos h2 h3
    linarith only [h_d2_v1, h1, h4]
  have h_d2_v2 : (wbar_a * b + v_c * d) * (sbar_a * b + s_c * d) =
      (sbar_a * b + z_c * d) * (wbar_a * b + w_c * d) + (p + d * k_c) * tbar_a + (2 * q + tbar_a) * u_c := by
    calc (wbar_a * b + v_c * d) * (sbar_a * b + s_c * d)
        = (wbar_a * b + v_c * d) * ((s_c * d + sbar_p) + Q₃ * (tbar_a - 1)) := by rw [h_v2_s]
      _ = (wbar_a * b + v_c * d) * (s_c * d + sbar_p) +
            ((wbar_a * b + v_c * d) * Q₃) * (tbar_a - 1) := by ring
      _ = ((sbar_a * b + z_c * d) * (w_c * d + wbar_p) + p + d * k_c + (2 * q + tbar_a) * u_c) +
            ((sbar_a * b + z_c * d) * Q₂ + p + d * k_c) * (tbar_a - 1) := by
        rw [h_d2_u2, h_d2_detQ1]
      _ = (sbar_a * b + z_c * d) * ((w_c * d + wbar_p) + Q₂ * (tbar_a - 1)) +
            (p + d * k_c) * (tbar_a - 1 + 1) + (2 * q + tbar_a) * u_c := by ring
      _ = (sbar_a * b + z_c * d) * (wbar_a * b + w_c * d) +
            (p + d * k_c) * tbar_a + (2 * q + tbar_a) * u_c := by rw [← h_v2_w, h_tbar1]
  have h_d2_v2_lt : (sbar_a * b + z_c * d) * (wbar_a * b + w_c * d) <
      (wbar_a * b + v_c * d) * (sbar_a * b + s_c * d) := by
    have h1 : 0 < p + d * k_c := by
      have : 0 ≤ d * k_c := Nat.zero_le _
      linarith only [hp_pos, this]
    have h2 : 0 < tbar_a := by linarith only [h_tbar_ge]
    have h3 : 0 < (p + d * k_c) * tbar_a := Nat.mul_pos h1 h2
    have h4 : 0 ≤ (2 * q + tbar_a) * u_c := Nat.zero_le _
    linarith only [h_d2_v2, h3, h4]
  exact ⟨⟨⟨h_br1_w, h_br1_s⟩, ⟨h_br2_w, h_br2_s⟩, ⟨h_br3_w, h_br3_s⟩⟩,
    ⟨⟨h_d1_u1, h_d1_u1_lt⟩, ⟨h_d1_u2, h_d1_u2_lt⟩, ⟨h_d1_v1, h_d1_v1_lt⟩, ⟨h_d1_v2, h_d1_v2_lt⟩⟩,
    ⟨⟨h_d2_u1, h_d2_u1_lt⟩, ⟨h_d2_u2, h_d2_u2_lt⟩, ⟨h_d2_v1, h_d2_v1_lt⟩, ⟨h_d2_v2, h_d2_v2_lt⟩⟩⟩

/-- **Cofactor-Parallelogram Edge-Sum Uncoupling & Primal-Dual Determinant Decomposition Theorem**:
    Under the hypotheses of `diagonal_cofactor_sum_vectors_and_determinant_conservation_of_lt_Q₃`,
    the four adjacent-vertex edge-sum vectors of the cofactor-sum parallelogram
    $\{D_1, V_1, D_2, V_2\}$ uncouple the primal ($p = a b$) and dual ($q = c d$) remainders:
    1. **Primal-Uncoupled ($c$-Independent) Edge-Sum Vectors $E_1 = D_1 + V_1$ and $E_2 = D_2 + V_2$**:
       $$(w_a b + w_c d) + (w_a b + v_c d) = 2 w_a b + P_2 d, \qquad
         (s_a b + s_c d) + (s_a b + z_c d) = 2 s_a b + P_3 d,$$
       $$(\bar{w}_a b + v_c d) + (\bar{w}_a b + w_c d) = 2 \bar{w}_a b + P_2 d, \qquad
         (\bar{s}_a b + z_c d) + (\bar{s}_a b + s_c d) = 2 \bar{s}_a b + P_3 d.$$
    2. **Dual-Uncoupled ($a$-Independent) Edge-Sum Vectors $F_1 = D_1 + V_2$ and $F_2 = D_2 + V_1$**:
       $$(w_a b + w_c d) + (\bar{w}_a b + w_c d) = Q_2 b + 2 w_c d, \qquad
         (s_a b + s_c d) + (\bar{s}_a b + s_c d) = Q_3 b + 2 s_c d,$$
       $$(\bar{w}_a b + v_c d) + (w_a b + v_c d) = Q_2 b + 2 v_c d, \qquad
         (\bar{s}_a b + z_c d) + (s_a b + z_c d) = Q_3 b + 2 z_c d.$$
    3. **Convergent Determinant Equations of $E_1, E_2, F_1, F_2$**:
       $$(2 s_a b + P_3 d) Q_2 = (2 w_a b + P_2 d) Q_3 + 2 p + d, \qquad
         (2 s_a b + P_3 d) P_2 = (2 w_a b + P_2 d) P_3 + 2 b q_a,$$
       $$(2 \bar{w}_a b + P_2 d) Q_3 + d = (2 \bar{s}_a b + P_3 d) Q_2 + 2 p, \qquad
         (2 \bar{w}_a b + P_2 d) P_3 = (2 \bar{s}_a b + P_3 d) P_2 + 2 b (q_a + 1),$$
       $$(Q_3 b + 2 s_c d) Q_2 = (Q_2 b + 2 w_c d) Q_3 + 2 d p_c, \qquad
         (Q_3 b + 2 s_c d) P_2 + b = (Q_2 b + 2 w_c d) P_3 + 2 q,$$
       $$(Q_2 b + 2 v_c d) Q_3 = (Q_3 b + 2 z_c d) Q_2 + 2 d k_c, \qquad
         (Q_2 b + 2 v_c d) P_3 = (Q_3 b + 2 z_c d) P_2 + 2 q + b.$$
    4. **Primal-Dual Orthogonal Decomposition of the Diagonal Cross-Determinant $4 \det(D_2, D_1)$**:
       $$(2 s_a b + P_3 d)(2 \bar{w}_a b + P_2 d) =
         (2 w_a b + P_2 d)(2 \bar{s}_a b + P_3 d) + 4 p b + 2 (2 q_a + 1)(b d),$$
       $$(Q_3 b + 2 s_c d)(Q_2 b + 2 v_c d) =
         (Q_2 b + 2 w_c d)(Q_3 b + 2 z_c d) + 4 q d + 2 (p_c + k_c)(b d),$$
       and adding the two uncoupled edge-sum cross-determinants recovers $4 \det(D_2, D_1)$:
       $$\big(4 p b + 2 (2 q_a + 1)(b d)\big) + \big(4 q d + 2 (p_c + k_c)(b d)\big)
         = 4 \big(p b + q d + (p_c + q_a)(b d)\big)
         = 4 \big((s_a b + s_c d)(\bar{w}_a b + v_c d) - (w_a b + w_c d)(\bar{s}_a b + z_c d)\big).$$ -/
theorem cofactor_parallelogram_edge_sum_uncoupling_and_determinant_decomposition_of_lt_Q₃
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
    let k_c := ⌊(1 / α) * (c : ℝ)⌋₊
    let p_c := k_c + 1
    let v_c := (Q₂ * c) % P₂
    let z_c := (Q₃ * c) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    q = c * d →
    -- 1. Primal-uncoupled and dual-uncoupled edge-sum vector identities
    ((((w_a * b + w_c * d) + (w_a * b + v_c * d) = 2 * w_a * b + P₂ * d ∧
       (s_a * b + s_c * d) + (s_a * b + z_c * d) = 2 * s_a * b + P₃ * d) ∧
      ((wbar_a * b + v_c * d) + (wbar_a * b + w_c * d) = 2 * wbar_a * b + P₂ * d ∧
       (sbar_a * b + z_c * d) + (sbar_a * b + s_c * d) = 2 * sbar_a * b + P₃ * d)) ∧
     (((w_a * b + w_c * d) + (wbar_a * b + w_c * d) = Q₂ * b + 2 * w_c * d ∧
       (s_a * b + s_c * d) + (sbar_a * b + s_c * d) = Q₃ * b + 2 * s_c * d) ∧
      ((wbar_a * b + v_c * d) + (w_a * b + v_c * d) = Q₂ * b + 2 * v_c * d ∧
       (sbar_a * b + z_c * d) + (s_a * b + z_c * d) = Q₃ * b + 2 * z_c * d))) ∧
    -- 2. Convergent determinant equations of E₁, E₂, F₁, F₂
    ((((2 * s_a * b + P₃ * d) * Q₂ = (2 * w_a * b + P₂ * d) * Q₃ + 2 * p + d ∧
       (2 * s_a * b + P₃ * d) * P₂ = (2 * w_a * b + P₂ * d) * P₃ + 2 * b * q_a) ∧
      ((2 * wbar_a * b + P₂ * d) * Q₃ + d = (2 * sbar_a * b + P₃ * d) * Q₂ + 2 * p ∧
       (2 * wbar_a * b + P₂ * d) * P₃ = (2 * sbar_a * b + P₃ * d) * P₂ + 2 * b * (q_a + 1))) ∧
     (((Q₃ * b + 2 * s_c * d) * Q₂ = (Q₂ * b + 2 * w_c * d) * Q₃ + 2 * d * p_c ∧
       (Q₃ * b + 2 * s_c * d) * P₂ + b = (Q₂ * b + 2 * w_c * d) * P₃ + 2 * q) ∧
      ((Q₂ * b + 2 * v_c * d) * Q₃ = (Q₃ * b + 2 * z_c * d) * Q₂ + 2 * d * k_c ∧
       (Q₂ * b + 2 * v_c * d) * P₃ = (Q₃ * b + 2 * z_c * d) * P₂ + 2 * q + b))) ∧
    -- 3. Uncoupled edge-sum 2×2 cross-determinants and orthogonal decomposition of 4 det(D₂, D₁)
    (((2 * s_a * b + P₃ * d) * (2 * wbar_a * b + P₂ * d) =
        (2 * w_a * b + P₂ * d) * (2 * sbar_a * b + P₃ * d) + 4 * p * b + 2 * (2 * q_a + 1) * (b * d) ∧
      (2 * w_a * b + P₂ * d) * (2 * sbar_a * b + P₃ * d) <
        (2 * s_a * b + P₃ * d) * (2 * wbar_a * b + P₂ * d)) ∧
     ((Q₃ * b + 2 * s_c * d) * (Q₂ * b + 2 * v_c * d) =
        (Q₂ * b + 2 * w_c * d) * (Q₃ * b + 2 * z_c * d) + 4 * q * d + 2 * (p_c + k_c) * (b * d) ∧
      (Q₂ * b + 2 * w_c * d) * (Q₃ * b + 2 * z_c * d) <
        (Q₃ * b + 2 * s_c * d) * (Q₂ * b + 2 * v_c * d)) ∧
     ((4 * p * b + 2 * (2 * q_a + 1) * (b * d)) + (4 * q * d + 2 * (p_c + k_c) * (b * d)) =
        4 * (p * b + q * d + (p_c + q_a) * (b * d)) ∧
      4 * ((s_a * b + s_c * d) * (wbar_a * b + v_c * d)) =
        4 * ((w_a * b + w_c * d) * (sbar_a * b + z_c * d)) +
          (4 * p * b + 2 * (2 * q_a + 1) * (b * d)) + (4 * q * d + 2 * (p_c + k_c) * (b * d)))) := by
  intro q q_a w_a s_a wbar_a sbar_a k_c p_c v_c z_c w_c s_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by nlinarith [h_det3, Nat.mul_pos hQ₃ hP₂]
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hp_fac; omega)
  have ha_lt_Q₃ : a < Q₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_right a hb_pos) (hp_fac ▸ hp_lt)
  have ha_ndvd : ¬ (Q₂ ∣ a) := fun hd => hp_ndvd (hp_fac ▸ dvd_mul_of_dvd_left hd b)
  obtain ⟨⟨hq_div, hq_P₃⟩, _, _⟩ :=
    floor_eq_div_even_and_odd_of_lt_Q₃ hQ₂ hQ₃ hα_lo hα_hi h_det3 hp_lt
  change q = (P₃ * p) / Q₃ at hq_P₃
  have hq_pos : 0 < q := by
    have h1 : Q₂ ≤ P₂ * p := le_trans hQ₂_le_P₂ (Nat.le_mul_of_pos_right P₂ hp_pos)
    have hq_ge : 1 ≤ P₂ * p / Q₂ := (Nat.le_div_iff_mul_le hQ₂).2 (by simpa using h1)
    change 0 < ⌊α * (p : ℝ)⌋₊
    omega
  have hq_lt_P₃ : q < P₃ := by
    rw [hq_P₃]
    exact (Nat.div_lt_iff_lt_mul hQ₃).mpr (Nat.mul_lt_mul_of_pos_left hp_lt hP₃)
  have hc_lt_P₃ : c < P₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_right c hd_pos) (hq_fac ▸ hq_lt_P₃)
  have hq_ndvd_P₂ : ¬ (P₂ ∣ q) := by
    obtain ⟨h_dvd_iff, _⟩ :=
      even_convergent_dvd_iff_dvd_floor_of_lt_Q₃ hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt
    exact fun hd => hp_ndvd (h_dvd_iff.mpr hd)
  have hc_ndvd_P₂ : ¬ (P₂ ∣ c) := fun hd => hq_ndvd_P₂ (hq_fac ▸ dvd_mul_of_dvd_left hd d)
  have h_fl := primal_dual_floor_reciprocity_of_lt_Q₃_P₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 ha_pos ha_lt_Q₃ hc_lt_P₃ hc_ndvd_P₂
  have hs_a_Q₂ : s_a * Q₂ = w_a * Q₃ + a := h_fl.1.2.2.1.1
  have hs_a_P₂ : s_a * P₂ = w_a * P₃ + q_a := h_fl.1.2.2.1.2.1
  have h_vcQ₃ : v_c * Q₃ = z_c * Q₂ + k_c := h_fl.1.2.2.1.2.2.1
  have h_vcP₃ : v_c * P₃ = z_c * P₂ + c := h_fl.1.2.2.1.2.2.2
  clear h_fl
  have h_cl := primal_dual_ceiling_reciprocity_and_box_conservation_of_lt_Q₃_P₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 ha_lt_Q₃ ha_ndvd hc_lt_P₃ hc_ndvd_P₂
  have h_wbar_Q₃ : wbar_a * Q₃ = sbar_a * Q₂ + a := h_cl.1.2.1.1
  have h_wbar_P₃ : wbar_a * P₃ = sbar_a * P₂ + (q_a + 1) := h_cl.1.2.1.2
  clear h_cl
  have h_diag := diagonal_cofactor_sum_vectors_and_determinant_conservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_d12_det1 : (s_a * b + s_c * d) * (wbar_a * b + v_c * d) =
      (w_a * b + w_c * d) * (sbar_a * b + z_c * d) + p * b + q * d + (p_c + q_a) * (b * d) :=
    h_diag.2.2.1.1
  clear h_diag
  have h_wa_wbar : w_a + wbar_a = Q₂ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₂).le
  have h_sa_sbar : s_a + sbar_a = Q₃ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₃).le
  have h_wc_vc : w_c + v_c = P₂ := Nat.sub_add_cancel (Nat.mod_lt _ hP₂).le
  have h_sc_zc : s_c + z_c = P₃ := Nat.sub_add_cancel (Nat.mod_lt _ hP₃).le
  have h_scQ₂ : s_c * Q₂ = w_c * Q₃ + p_c := by
    have h1 : (s_c + z_c) * Q₂ = P₃ * Q₂ := by rw [h_sc_zc]
    have h2 : Q₃ * (w_c + v_c) = Q₃ * P₂ := by rw [h_wc_vc]
    have h3 : (s_c + z_c) * Q₂ = s_c * Q₂ + z_c * Q₂ := by ring
    have h4 : Q₃ * (w_c + v_c) = w_c * Q₃ + v_c * Q₃ := by ring
    have h5 : p_c = k_c + 1 := rfl
    linarith only [h_det3, h_vcQ₃, h1, h2, h3, h4, h5]
  have h_scP₂ : s_c * P₂ = w_c * P₃ + c := by
    have h1 : (s_c + z_c) * P₂ = (w_c + v_c) * P₃ := by rw [h_sc_zc, h_wc_vc, mul_comm]
    have h2 : (s_c + z_c) * P₂ = s_c * P₂ + z_c * P₂ := by ring
    have h3 : (w_c + v_c) * P₃ = w_c * P₃ + v_c * P₃ := by ring
    linarith only [h_vcP₃, h1, h2, h3]
  -- 1. Uncoupled edge-sum vector identities
  have h_e1_w : (w_a * b + w_c * d) + (w_a * b + v_c * d) = 2 * w_a * b + P₂ * d := by
    calc (w_a * b + w_c * d) + (w_a * b + v_c * d)
        = 2 * w_a * b + (w_c + v_c) * d := by ring
      _ = 2 * w_a * b + P₂ * d := by rw [h_wc_vc]
  have h_e1_s : (s_a * b + s_c * d) + (s_a * b + z_c * d) = 2 * s_a * b + P₃ * d := by
    calc (s_a * b + s_c * d) + (s_a * b + z_c * d)
        = 2 * s_a * b + (s_c + z_c) * d := by ring
      _ = 2 * s_a * b + P₃ * d := by rw [h_sc_zc]
  have h_e2_w : (wbar_a * b + v_c * d) + (wbar_a * b + w_c * d) = 2 * wbar_a * b + P₂ * d := by
    calc (wbar_a * b + v_c * d) + (wbar_a * b + w_c * d)
        = 2 * wbar_a * b + (w_c + v_c) * d := by ring
      _ = 2 * wbar_a * b + P₂ * d := by rw [h_wc_vc]
  have h_e2_s : (sbar_a * b + z_c * d) + (sbar_a * b + s_c * d) = 2 * sbar_a * b + P₃ * d := by
    calc (sbar_a * b + z_c * d) + (sbar_a * b + s_c * d)
        = 2 * sbar_a * b + (s_c + z_c) * d := by ring
      _ = 2 * sbar_a * b + P₃ * d := by rw [h_sc_zc]
  have h_f1_w : (w_a * b + w_c * d) + (wbar_a * b + w_c * d) = Q₂ * b + 2 * w_c * d := by
    calc (w_a * b + w_c * d) + (wbar_a * b + w_c * d)
        = (w_a + wbar_a) * b + 2 * w_c * d := by ring
      _ = Q₂ * b + 2 * w_c * d := by rw [h_wa_wbar]
  have h_f1_s : (s_a * b + s_c * d) + (sbar_a * b + s_c * d) = Q₃ * b + 2 * s_c * d := by
    calc (s_a * b + s_c * d) + (sbar_a * b + s_c * d)
        = (s_a + sbar_a) * b + 2 * s_c * d := by ring
      _ = Q₃ * b + 2 * s_c * d := by rw [h_sa_sbar]
  have h_f2_w : (wbar_a * b + v_c * d) + (w_a * b + v_c * d) = Q₂ * b + 2 * v_c * d := by
    calc (wbar_a * b + v_c * d) + (w_a * b + v_c * d)
        = (w_a + wbar_a) * b + 2 * v_c * d := by ring
      _ = Q₂ * b + 2 * v_c * d := by rw [h_wa_wbar]
  have h_f2_s : (sbar_a * b + z_c * d) + (s_a * b + z_c * d) = Q₃ * b + 2 * z_c * d := by
    calc (sbar_a * b + z_c * d) + (s_a * b + z_c * d)
        = (s_a + sbar_a) * b + 2 * z_c * d := by ring
      _ = Q₃ * b + 2 * z_c * d := by rw [h_sa_sbar]
  -- 2. Convergent determinant equations of E₁, E₂, F₁, F₂
  have h_e1_detQ : (2 * s_a * b + P₃ * d) * Q₂ = (2 * w_a * b + P₂ * d) * Q₃ + 2 * p + d := by
    calc (2 * s_a * b + P₃ * d) * Q₂
        = 2 * (s_a * Q₂) * b + (P₃ * Q₂) * d := by ring
      _ = 2 * (w_a * Q₃ + a) * b + (Q₃ * P₂ + 1) * d := by rw [hs_a_Q₂, h_det3]
      _ = (2 * w_a * b + P₂ * d) * Q₃ + 2 * (a * b) + d := by ring
      _ = (2 * w_a * b + P₂ * d) * Q₃ + 2 * p + d := by rw [← hp_fac]
  have h_e1_detP : (2 * s_a * b + P₃ * d) * P₂ = (2 * w_a * b + P₂ * d) * P₃ + 2 * b * q_a := by
    calc (2 * s_a * b + P₃ * d) * P₂
        = 2 * (s_a * P₂) * b + P₃ * P₂ * d := by ring
      _ = 2 * (w_a * P₃ + q_a) * b + P₃ * P₂ * d := by rw [hs_a_P₂]
      _ = (2 * w_a * b + P₂ * d) * P₃ + 2 * b * q_a := by ring
  have h_e2_detQ : (2 * wbar_a * b + P₂ * d) * Q₃ + d = (2 * sbar_a * b + P₃ * d) * Q₂ + 2 * p := by
    calc (2 * wbar_a * b + P₂ * d) * Q₃ + d
        = 2 * (wbar_a * Q₃) * b + (Q₃ * P₂ + 1) * d := by ring
      _ = 2 * (sbar_a * Q₂ + a) * b + (P₃ * Q₂) * d := by rw [h_wbar_Q₃, ← h_det3]
      _ = (2 * sbar_a * b + P₃ * d) * Q₂ + 2 * (a * b) := by ring
      _ = (2 * sbar_a * b + P₃ * d) * Q₂ + 2 * p := by rw [← hp_fac]
  have h_e2_detP : (2 * wbar_a * b + P₂ * d) * P₃ =
      (2 * sbar_a * b + P₃ * d) * P₂ + 2 * b * (q_a + 1) := by
    calc (2 * wbar_a * b + P₂ * d) * P₃
        = 2 * (wbar_a * P₃) * b + P₂ * P₃ * d := by ring
      _ = 2 * (sbar_a * P₂ + (q_a + 1)) * b + P₂ * P₃ * d := by rw [h_wbar_P₃]
      _ = (2 * sbar_a * b + P₃ * d) * P₂ + 2 * b * (q_a + 1) := by ring
  have h_f1_detQ : (Q₃ * b + 2 * s_c * d) * Q₂ = (Q₂ * b + 2 * w_c * d) * Q₃ + 2 * d * p_c := by
    calc (Q₃ * b + 2 * s_c * d) * Q₂
        = Q₃ * Q₂ * b + 2 * (s_c * Q₂) * d := by ring
      _ = Q₃ * Q₂ * b + 2 * (w_c * Q₃ + p_c) * d := by rw [h_scQ₂]
      _ = (Q₂ * b + 2 * w_c * d) * Q₃ + 2 * d * p_c := by ring
  have h_f1_detP : (Q₃ * b + 2 * s_c * d) * P₂ + b = (Q₂ * b + 2 * w_c * d) * P₃ + 2 * q := by
    calc (Q₃ * b + 2 * s_c * d) * P₂ + b
        = (Q₃ * P₂ + 1) * b + 2 * (s_c * P₂) * d := by ring
      _ = (P₃ * Q₂) * b + 2 * (w_c * P₃ + c) * d := by rw [← h_det3, h_scP₂]
      _ = (Q₂ * b + 2 * w_c * d) * P₃ + 2 * (c * d) := by ring
      _ = (Q₂ * b + 2 * w_c * d) * P₃ + 2 * q := by rw [← hq_fac]
  have h_f2_detQ : (Q₂ * b + 2 * v_c * d) * Q₃ = (Q₃ * b + 2 * z_c * d) * Q₂ + 2 * d * k_c := by
    calc (Q₂ * b + 2 * v_c * d) * Q₃
        = Q₂ * Q₃ * b + 2 * (v_c * Q₃) * d := by ring
      _ = Q₂ * Q₃ * b + 2 * (z_c * Q₂ + k_c) * d := by rw [h_vcQ₃]
      _ = (Q₃ * b + 2 * z_c * d) * Q₂ + 2 * d * k_c := by ring
  have h_f2_detP : (Q₂ * b + 2 * v_c * d) * P₃ = (Q₃ * b + 2 * z_c * d) * P₂ + 2 * q + b := by
    calc (Q₂ * b + 2 * v_c * d) * P₃
        = (P₃ * Q₂) * b + 2 * (v_c * P₃) * d := by ring
      _ = (Q₃ * P₂ + 1) * b + 2 * (z_c * P₂ + c) * d := by rw [h_det3, h_vcP₃]
      _ = (Q₃ * b + 2 * z_c * d) * P₂ + 2 * (c * d) + b := by ring
      _ = (Q₃ * b + 2 * z_c * d) * P₂ + 2 * q + b := by rw [← hq_fac]
  -- 3. Uncoupled edge-sum 2×2 cross-determinants and orthogonal decomposition of 4 det(D₂, D₁)
  have h_sa_wbara : s_a * wbar_a = w_a * sbar_a + a := by
    have h1 : s_a * (w_a + wbar_a) = s_a * Q₂ := by rw [h_wa_wbar]
    have h2 : w_a * (s_a + sbar_a) = w_a * Q₃ := by rw [h_sa_sbar]
    have h3 : s_a * (w_a + wbar_a) = s_a * w_a + s_a * wbar_a := by ring
    have h4 : w_a * (s_a + sbar_a) = s_a * w_a + w_a * sbar_a := by ring
    linarith only [hs_a_Q₂, h1, h2, h3, h4]
  have h_sc_vc : s_c * v_c = w_c * z_c + c := by
    have h1 : v_c * (s_c + z_c) = v_c * P₃ := by rw [h_sc_zc]
    have h2 : z_c * (w_c + v_c) = z_c * P₂ := by rw [h_wc_vc]
    have h3 : v_c * (s_c + z_c) = s_c * v_c + v_c * z_c := by ring
    have h4 : z_c * (w_c + v_c) = w_c * z_c + v_c * z_c := by ring
    linarith only [h_vcP₃, h1, h2, h3, h4]
  have h_pb : a * (b * b) = p * b := by rw [← mul_assoc, ← hp_fac]
  have h_qd : c * (d * d) = q * d := by rw [← mul_assoc, ← hq_fac]
  have h_e12_det : (2 * s_a * b + P₃ * d) * (2 * wbar_a * b + P₂ * d) =
      (2 * w_a * b + P₂ * d) * (2 * sbar_a * b + P₃ * d) + 4 * p * b + 2 * (2 * q_a + 1) * (b * d) := by
    have h_exp1 : (2 * s_a * b + P₃ * d) * (2 * wbar_a * b + P₂ * d) =
        4 * (s_a * wbar_a) * (b * b) + 2 * ((s_a * P₂) + (wbar_a * P₃)) * (b * d) + P₃ * P₂ * (d * d) := by
      ring
    have h_exp2 : (2 * w_a * b + P₂ * d) * (2 * sbar_a * b + P₃ * d) =
        4 * (w_a * sbar_a) * (b * b) + 2 * (w_a * P₃ + sbar_a * P₂) * (b * d) + P₃ * P₂ * (d * d) := by
      ring
    have h_bb : 4 * (s_a * wbar_a) * (b * b) = 4 * (w_a * sbar_a) * (b * b) + 4 * p * b := by
      calc 4 * (s_a * wbar_a) * (b * b)
          = 4 * (w_a * sbar_a + a) * (b * b) := by rw [h_sa_wbara]
        _ = 4 * (w_a * sbar_a) * (b * b) + 4 * (a * (b * b)) := by ring
        _ = 4 * (w_a * sbar_a) * (b * b) + 4 * p * b := by rw [h_pb]; ring
    have h_bd : 2 * ((s_a * P₂) + (wbar_a * P₃)) * (b * d) =
        2 * (w_a * P₃ + sbar_a * P₂) * (b * d) + 2 * (2 * q_a + 1) * (b * d) := by
      rw [hs_a_P₂, h_wbar_P₃]; ring
    linarith only [h_exp1, h_exp2, h_bb, h_bd]
  have h_e12_lt : (2 * w_a * b + P₂ * d) * (2 * sbar_a * b + P₃ * d) <
      (2 * s_a * b + P₃ * d) * (2 * wbar_a * b + P₂ * d) := by
    have h1 : 0 < 4 * p * b := by
      have : 0 < p * b := Nat.mul_pos hp_pos hb_pos
      linarith only [this]
    have h2 : 0 ≤ 2 * (2 * q_a + 1) * (b * d) := Nat.zero_le _
    linarith only [h_e12_det, h1, h2]
  have h_f12_det : (Q₃ * b + 2 * s_c * d) * (Q₂ * b + 2 * v_c * d) =
      (Q₂ * b + 2 * w_c * d) * (Q₃ * b + 2 * z_c * d) + 4 * q * d + 2 * (p_c + k_c) * (b * d) := by
    have h_exp1 : (Q₃ * b + 2 * s_c * d) * (Q₂ * b + 2 * v_c * d) =
        Q₃ * Q₂ * (b * b) + 2 * ((s_c * Q₂) + (v_c * Q₃)) * (b * d) + 4 * (s_c * v_c) * (d * d) := by
      ring
    have h_exp2 : (Q₂ * b + 2 * w_c * d) * (Q₃ * b + 2 * z_c * d) =
        Q₃ * Q₂ * (b * b) + 2 * (w_c * Q₃ + z_c * Q₂) * (b * d) + 4 * (w_c * z_c) * (d * d) := by
      ring
    have h_dd : 4 * (s_c * v_c) * (d * d) = 4 * (w_c * z_c) * (d * d) + 4 * q * d := by
      calc 4 * (s_c * v_c) * (d * d)
          = 4 * (w_c * z_c + c) * (d * d) := by rw [h_sc_vc]
        _ = 4 * (w_c * z_c) * (d * d) + 4 * (c * (d * d)) := by ring
        _ = 4 * (w_c * z_c) * (d * d) + 4 * q * d := by rw [h_qd]; ring
    have h_bd : 2 * ((s_c * Q₂) + (v_c * Q₃)) * (b * d) =
        2 * (w_c * Q₃ + z_c * Q₂) * (b * d) + 2 * (p_c + k_c) * (b * d) := by
      rw [h_scQ₂, h_vcQ₃]; ring
    linarith only [h_exp1, h_exp2, h_dd, h_bd]
  have h_f12_lt : (Q₂ * b + 2 * w_c * d) * (Q₃ * b + 2 * z_c * d) <
      (Q₃ * b + 2 * s_c * d) * (Q₂ * b + 2 * v_c * d) := by
    have h1 : 0 < 4 * q * d := by
      have : 0 < q * d := Nat.mul_pos hq_pos hd_pos
      linarith only [this]
    have h2 : 0 ≤ 2 * (p_c + k_c) * (b * d) := Nat.zero_le _
    linarith only [h_f12_det, h1, h2]
  have h_orth1 : (4 * p * b + 2 * (2 * q_a + 1) * (b * d)) + (4 * q * d + 2 * (p_c + k_c) * (b * d)) =
      4 * (p * b + q * d + (p_c + q_a) * (b * d)) := by
    have h_pc : p_c = k_c + 1 := rfl
    rw [h_pc]; ring
  have h_orth2 : 4 * ((s_a * b + s_c * d) * (wbar_a * b + v_c * d)) =
      4 * ((w_a * b + w_c * d) * (sbar_a * b + z_c * d)) +
        (4 * p * b + 2 * (2 * q_a + 1) * (b * d)) + (4 * q * d + 2 * (p_c + k_c) * (b * d)) := by
    have h_mul4 : 4 * ((s_a * b + s_c * d) * (wbar_a * b + v_c * d)) =
        4 * ((w_a * b + w_c * d) * (sbar_a * b + z_c * d)) +
          4 * (p * b + q * d + (p_c + q_a) * (b * d)) := by
      rw [h_d12_det1]; ring
    linarith only [h_mul4, h_orth1]
  exact ⟨⟨⟨⟨h_e1_w, h_e1_s⟩, ⟨h_e2_w, h_e2_s⟩⟩, ⟨⟨h_f1_w, h_f1_s⟩, ⟨h_f2_w, h_f2_s⟩⟩⟩,
    ⟨⟨⟨h_e1_detQ, h_e1_detP⟩, ⟨h_e2_detQ, h_e2_detP⟩⟩,
     ⟨⟨h_f1_detQ, h_f1_detP⟩, ⟨h_f2_detQ, h_f2_detP⟩⟩⟩,
    ⟨⟨h_e12_det, h_e12_lt⟩, ⟨h_f12_det, h_f12_lt⟩, ⟨h_orth1, h_orth2⟩⟩⟩

/-- **Single-Multiplier Uncoupled Cofactor Vectors & Midpoint Cross-Determinant Theorem**:
    Under the hypotheses of `diagonal_cofactor_sum_vectors_and_determinant_conservation_of_lt_Q₃`,
    the single-multiplier uncoupled cofactor vectors
    $$A_1 = (w_a b + P_2 d,\ s_a b + P_3 d), \qquad
      A_2 = (\bar{w}_a b + P_2 d,\ \bar{s}_a b + P_3 d),$$
    $$B_1 = (Q_2 b + w_c d,\ Q_3 b + s_c d), \qquad
      B_2 = (Q_2 b + v_c d,\ Q_3 b + z_c d)$$
    satisfy:
    1. **Universal Midpoint-Shifted Decomposition of $\{D_1, V_1, V_2, D_2\}$**:
       With $M = (Q_2 b + P_2 d,\ Q_3 b + P_3 d)$,
       $$A_1 + B_1 = D_1 + M, \quad A_1 + B_2 = V_1 + M, \quad
         A_2 + B_1 = V_2 + M, \quad A_2 + B_2 = D_2 + M.$$
    2. **Convergent Determinant Equations of $A_1, A_2, B_1, B_2$**:
       $$(s_a b + P_3 d) Q_2 = (w_a b + P_2 d) Q_3 + p + d, \qquad
         (s_a b + P_3 d) P_2 = (w_a b + P_2 d) P_3 + b q_a,$$
       $$(\bar{w}_a b + P_2 d) Q_3 + d = (\bar{s}_a b + P_3 d) Q_2 + p, \qquad
         (\bar{w}_a b + P_2 d) P_3 = (\bar{s}_a b + P_3 d) P_2 + b (q_a + 1),$$
       $$(Q_3 b + s_c d) Q_2 = (Q_2 b + w_c d) Q_3 + d p_c, \qquad
         (Q_3 b + s_c d) P_2 + b = (Q_2 b + w_c d) P_3 + q,$$
       $$(Q_2 b + v_c d) Q_3 = (Q_3 b + z_c d) Q_2 + d k_c, \qquad
         (Q_2 b + v_c d) P_3 = (Q_3 b + z_c d) P_2 + q + b.$$
    3. **Uncoupled Pairwise 2×2 Cross-Determinants of $(A_1, A_2)$ and $(B_1, B_2)$**:
       $$(s_a b + P_3 d)(\bar{w}_a b + P_2 d) =
         (w_a b + P_2 d)(\bar{s}_a b + P_3 d) + p b + (2 q_a + 1)(b d),$$
       $$(Q_3 b + s_c d)(Q_2 b + v_c d) =
         (Q_2 b + w_c d)(Q_3 b + z_c d) + q d + (p_c + k_c)(b d).$$
    4. **Midpoint 2×2 Cross-Determinants of $A_1, A_2, B_1, B_2$ with $M$ and Exact Synthesis of $\det(D_2, D_1)$**:
       $$(s_a b + P_3 d)(Q_2 b + P_2 d) = (w_a b + P_2 d)(Q_3 b + P_3 d) + p b + (q_a + 1)(b d)
         = (w_a b + P_2 d)(Q_3 b + P_3 d) + p b + q d + d \bar{t}_a,$$
       $$(\bar{w}_a b + P_2 d)(Q_3 b + P_3 d) = (\bar{s}_a b + P_3 d)(Q_2 b + P_2 d) + p b + q_a (b d),$$
       $$(\bar{w}_a b + P_2 d)(Q_3 b + P_3 d) + d t_a = (\bar{s}_a b + P_3 d)(Q_2 b + P_2 d) + p b + q d,$$
       $$(Q_3 b + s_c d)(Q_2 b + P_2 d) = (Q_2 b + w_c d)(Q_3 b + P_3 d) + q d + k_c (b d),$$
       $$(Q_3 b + s_c d)(Q_2 b + P_2 d) + b r_c = (Q_2 b + w_c d)(Q_3 b + P_3 d) + p b + q d,$$
       $$(Q_2 b + v_c d)(Q_3 b + P_3 d) = (Q_3 b + z_c d)(Q_2 b + P_2 d) + q d + p_c (b d)
         = (Q_3 b + z_c d)(Q_2 b + P_2 d) + p b + q d + b u_c,$$
       and both uncoupled pairs $(A_2, B_2)$ and $(A_1, B_1)$ synthesize $\det(D_2, D_1)$ without factor 4:
       $$\big(p b + q_a (b d)\big) + \big(q d + p_c (b d)\big)
         = \big(p b + (q_a + 1)(b d)\big) + \big(q d + k_c (b d)\big)
         = p b + q d + (p_c + q_a)(b d).$$ -/
theorem uncoupled_cofactor_vectors_and_midpoint_determinant_conservation_of_lt_Q₃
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
    -- 1. Universal midpoint-shifted decomposition of {D₁, V₁, V₂, D₂}
    ((((w_a * b + P₂ * d) + (Q₂ * b + w_c * d) = (w_a * b + w_c * d) + (Q₂ * b + P₂ * d) ∧
       (s_a * b + P₃ * d) + (Q₃ * b + s_c * d) = (s_a * b + s_c * d) + (Q₃ * b + P₃ * d)) ∧
      ((w_a * b + P₂ * d) + (Q₂ * b + v_c * d) = (w_a * b + v_c * d) + (Q₂ * b + P₂ * d) ∧
       (s_a * b + P₃ * d) + (Q₃ * b + z_c * d) = (s_a * b + z_c * d) + (Q₃ * b + P₃ * d))) ∧
     (((wbar_a * b + P₂ * d) + (Q₂ * b + w_c * d) = (wbar_a * b + w_c * d) + (Q₂ * b + P₂ * d) ∧
       (sbar_a * b + P₃ * d) + (Q₃ * b + s_c * d) = (sbar_a * b + s_c * d) + (Q₃ * b + P₃ * d)) ∧
      ((wbar_a * b + P₂ * d) + (Q₂ * b + v_c * d) = (wbar_a * b + v_c * d) + (Q₂ * b + P₂ * d) ∧
       (sbar_a * b + P₃ * d) + (Q₃ * b + z_c * d) = (sbar_a * b + z_c * d) + (Q₃ * b + P₃ * d)))) ∧
    -- 2. Convergent determinant equations of A₁, A₂, B₁, B₂
    ((((s_a * b + P₃ * d) * Q₂ = (w_a * b + P₂ * d) * Q₃ + p + d ∧
       (s_a * b + P₃ * d) * P₂ = (w_a * b + P₂ * d) * P₃ + b * q_a) ∧
      ((wbar_a * b + P₂ * d) * Q₃ + d = (sbar_a * b + P₃ * d) * Q₂ + p ∧
       (wbar_a * b + P₂ * d) * P₃ = (sbar_a * b + P₃ * d) * P₂ + b * (q_a + 1))) ∧
     (((Q₃ * b + s_c * d) * Q₂ = (Q₂ * b + w_c * d) * Q₃ + d * p_c ∧
       (Q₃ * b + s_c * d) * P₂ + b = (Q₂ * b + w_c * d) * P₃ + q) ∧
      ((Q₂ * b + v_c * d) * Q₃ = (Q₃ * b + z_c * d) * Q₂ + d * k_c ∧
       (Q₂ * b + v_c * d) * P₃ = (Q₃ * b + z_c * d) * P₂ + q + b))) ∧
    -- 3. Uncoupled pairwise 2×2 cross-determinants of (A₁, A₂) and (B₁, B₂)
    (((s_a * b + P₃ * d) * (wbar_a * b + P₂ * d) =
        (w_a * b + P₂ * d) * (sbar_a * b + P₃ * d) + p * b + (2 * q_a + 1) * (b * d) ∧
      (w_a * b + P₂ * d) * (sbar_a * b + P₃ * d) <
        (s_a * b + P₃ * d) * (wbar_a * b + P₂ * d)) ∧
     ((Q₃ * b + s_c * d) * (Q₂ * b + v_c * d) =
        (Q₂ * b + w_c * d) * (Q₃ * b + z_c * d) + q * d + (p_c + k_c) * (b * d) ∧
      (Q₂ * b + w_c * d) * (Q₃ * b + z_c * d) <
        (Q₃ * b + s_c * d) * (Q₂ * b + v_c * d))) ∧
    -- 4. Midpoint 2×2 cross-determinants of A₁, A₂, B₁, B₂ with M and synthesis of det(D₂, D₁)
    ((((s_a * b + P₃ * d) * (Q₂ * b + P₂ * d) =
         (w_a * b + P₂ * d) * (Q₃ * b + P₃ * d) + p * b + (q_a + 1) * (b * d) ∧
       (s_a * b + P₃ * d) * (Q₂ * b + P₂ * d) =
         (w_a * b + P₂ * d) * (Q₃ * b + P₃ * d) + p * b + q * d + d * tbar_a) ∧
      ((wbar_a * b + P₂ * d) * (Q₃ * b + P₃ * d) =
         (sbar_a * b + P₃ * d) * (Q₂ * b + P₂ * d) + p * b + q_a * (b * d) ∧
       (wbar_a * b + P₂ * d) * (Q₃ * b + P₃ * d) + d * t_a =
         (sbar_a * b + P₃ * d) * (Q₂ * b + P₂ * d) + p * b + q * d)) ∧
     (((Q₃ * b + s_c * d) * (Q₂ * b + P₂ * d) =
         (Q₂ * b + w_c * d) * (Q₃ * b + P₃ * d) + q * d + k_c * (b * d) ∧
       (Q₃ * b + s_c * d) * (Q₂ * b + P₂ * d) + b * r_c =
         (Q₂ * b + w_c * d) * (Q₃ * b + P₃ * d) + p * b + q * d) ∧
      ((Q₂ * b + v_c * d) * (Q₃ * b + P₃ * d) =
         (Q₃ * b + z_c * d) * (Q₂ * b + P₂ * d) + q * d + p_c * (b * d) ∧
       (Q₂ * b + v_c * d) * (Q₃ * b + P₃ * d) =
         (Q₃ * b + z_c * d) * (Q₂ * b + P₂ * d) + p * b + q * d + b * u_c)) ∧
     ((p * b + q_a * (b * d)) + (q * d + p_c * (b * d)) =
        p * b + q * d + (p_c + q_a) * (b * d) ∧
      (p * b + (q_a + 1) * (b * d)) + (q * d + k_c * (b * d)) =
        p * b + q * d + (p_c + q_a) * (b * d))) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by nlinarith [h_det3, Nat.mul_pos hQ₃ hP₂]
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hp_fac; omega)
  have ha_lt_Q₃ : a < Q₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_right a hb_pos) (hp_fac ▸ hp_lt)
  have ha_ndvd : ¬ (Q₂ ∣ a) := fun hd => hp_ndvd (hp_fac ▸ dvd_mul_of_dvd_left hd b)
  obtain ⟨⟨hq_div, hq_P₃⟩, _, _⟩ :=
    floor_eq_div_even_and_odd_of_lt_Q₃ hQ₂ hQ₃ hα_lo hα_hi h_det3 hp_lt
  change q = (P₃ * p) / Q₃ at hq_P₃
  have hq_pos : 0 < q := by
    have h1 : Q₂ ≤ P₂ * p := le_trans hQ₂_le_P₂ (Nat.le_mul_of_pos_right P₂ hp_pos)
    have hq_ge : 1 ≤ P₂ * p / Q₂ := (Nat.le_div_iff_mul_le hQ₂).2 (by simpa using h1)
    change 0 < ⌊α * (p : ℝ)⌋₊
    omega
  have hq_lt_P₃ : q < P₃ := by
    rw [hq_P₃]
    exact (Nat.div_lt_iff_lt_mul hQ₃).mpr (Nat.mul_lt_mul_of_pos_left hp_lt hP₃)
  have hc_lt_P₃ : c < P₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_right c hd_pos) (hq_fac ▸ hq_lt_P₃)
  have hq_ndvd_P₂ : ¬ (P₂ ∣ q) := by
    obtain ⟨h_dvd_iff, _⟩ :=
      even_convergent_dvd_iff_dvd_floor_of_lt_Q₃ hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt
    exact fun hd => hp_ndvd (h_dvd_iff.mpr hd)
  have hc_ndvd_P₂ : ¬ (P₂ ∣ c) := fun hd => hq_ndvd_P₂ (hq_fac ▸ dvd_mul_of_dvd_left hd d)
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_du := floor_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hd_pos hq_fac
  have h_p_uc : p + u_c = d * p_c := Nat.add_sub_of_le h_du.2.1.1.1
  clear h_du
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_add : q + tbar_a = b * (q_a + 1) := h_jd.1.1.2.2.2
  have h_rc_add : d * k_c + r_c = p := h_jd.1.2.2.2.2
  clear h_jd
  have h_fl := primal_dual_floor_reciprocity_of_lt_Q₃_P₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 ha_pos ha_lt_Q₃ hc_lt_P₃ hc_ndvd_P₂
  have hs_a_Q₂ : s_a * Q₂ = w_a * Q₃ + a := h_fl.1.2.2.1.1
  have hs_a_P₂ : s_a * P₂ = w_a * P₃ + q_a := h_fl.1.2.2.1.2.1
  have h_vcQ₃ : v_c * Q₃ = z_c * Q₂ + k_c := h_fl.1.2.2.1.2.2.1
  have h_vcP₃ : v_c * P₃ = z_c * P₂ + c := h_fl.1.2.2.1.2.2.2
  clear h_fl
  have h_cl := primal_dual_ceiling_reciprocity_and_box_conservation_of_lt_Q₃_P₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 ha_lt_Q₃ ha_ndvd hc_lt_P₃ hc_ndvd_P₂
  have h_wbar_Q₃ : wbar_a * Q₃ = sbar_a * Q₂ + a := h_cl.1.2.1.1
  have h_wbar_P₃ : wbar_a * P₃ = sbar_a * P₂ + (q_a + 1) := h_cl.1.2.1.2
  clear h_cl
  have h_wa_wbar : w_a + wbar_a = Q₂ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₂).le
  have h_sa_sbar : s_a + sbar_a = Q₃ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₃).le
  have h_wc_vc : w_c + v_c = P₂ := Nat.sub_add_cancel (Nat.mod_lt _ hP₂).le
  have h_sc_zc : s_c + z_c = P₃ := Nat.sub_add_cancel (Nat.mod_lt _ hP₃).le
  have h_scQ₂ : s_c * Q₂ = w_c * Q₃ + p_c := by
    have h1 : (s_c + z_c) * Q₂ = P₃ * Q₂ := by rw [h_sc_zc]
    have h2 : Q₃ * (w_c + v_c) = Q₃ * P₂ := by rw [h_wc_vc]
    have h3 : (s_c + z_c) * Q₂ = s_c * Q₂ + z_c * Q₂ := by ring
    have h4 : Q₃ * (w_c + v_c) = w_c * Q₃ + v_c * Q₃ := by ring
    have h5 : p_c = k_c + 1 := rfl
    linarith only [h_det3, h_vcQ₃, h1, h2, h3, h4, h5]
  have h_scP₂ : s_c * P₂ = w_c * P₃ + c := by
    have h1 : (s_c + z_c) * P₂ = (w_c + v_c) * P₃ := by rw [h_sc_zc, h_wc_vc, mul_comm]
    have h2 : (s_c + z_c) * P₂ = s_c * P₂ + z_c * P₂ := by ring
    have h3 : (w_c + v_c) * P₃ = w_c * P₃ + v_c * P₃ := by ring
    linarith only [h_vcP₃, h1, h2, h3]
  -- 1. Universal midpoint-shifted decomposition of {D₁, V₁, V₂, D₂}
  have h_m1_w : (w_a * b + P₂ * d) + (Q₂ * b + w_c * d) = (w_a * b + w_c * d) + (Q₂ * b + P₂ * d) := by
    ring
  have h_m1_s : (s_a * b + P₃ * d) + (Q₃ * b + s_c * d) = (s_a * b + s_c * d) + (Q₃ * b + P₃ * d) := by
    ring
  have h_m2_w : (w_a * b + P₂ * d) + (Q₂ * b + v_c * d) = (w_a * b + v_c * d) + (Q₂ * b + P₂ * d) := by
    ring
  have h_m2_s : (s_a * b + P₃ * d) + (Q₃ * b + z_c * d) = (s_a * b + z_c * d) + (Q₃ * b + P₃ * d) := by
    ring
  have h_m3_w : (wbar_a * b + P₂ * d) + (Q₂ * b + w_c * d) = (wbar_a * b + w_c * d) + (Q₂ * b + P₂ * d) := by
    ring
  have h_m3_s : (sbar_a * b + P₃ * d) + (Q₃ * b + s_c * d) = (sbar_a * b + s_c * d) + (Q₃ * b + P₃ * d) := by
    ring
  have h_m4_w : (wbar_a * b + P₂ * d) + (Q₂ * b + v_c * d) = (wbar_a * b + v_c * d) + (Q₂ * b + P₂ * d) := by
    ring
  have h_m4_s : (sbar_a * b + P₃ * d) + (Q₃ * b + z_c * d) = (sbar_a * b + z_c * d) + (Q₃ * b + P₃ * d) := by
    ring
  -- 2. Convergent determinant equations of A₁, A₂, B₁, B₂
  have h_a1_detQ : (s_a * b + P₃ * d) * Q₂ = (w_a * b + P₂ * d) * Q₃ + p + d := by
    calc (s_a * b + P₃ * d) * Q₂
        = (s_a * Q₂) * b + (P₃ * Q₂) * d := by ring
      _ = (w_a * Q₃ + a) * b + (Q₃ * P₂ + 1) * d := by rw [hs_a_Q₂, h_det3]
      _ = (w_a * b + P₂ * d) * Q₃ + a * b + d := by ring
      _ = (w_a * b + P₂ * d) * Q₃ + p + d := by rw [← hp_fac]
  have h_a1_detP : (s_a * b + P₃ * d) * P₂ = (w_a * b + P₂ * d) * P₃ + b * q_a := by
    calc (s_a * b + P₃ * d) * P₂
        = (s_a * P₂) * b + P₃ * P₂ * d := by ring
      _ = (w_a * P₃ + q_a) * b + P₃ * P₂ * d := by rw [hs_a_P₂]
      _ = (w_a * b + P₂ * d) * P₃ + b * q_a := by ring
  have h_a2_detQ : (wbar_a * b + P₂ * d) * Q₃ + d = (sbar_a * b + P₃ * d) * Q₂ + p := by
    calc (wbar_a * b + P₂ * d) * Q₃ + d
        = (wbar_a * Q₃) * b + (Q₃ * P₂ + 1) * d := by ring
      _ = (sbar_a * Q₂ + a) * b + (P₃ * Q₂) * d := by rw [h_wbar_Q₃, ← h_det3]
      _ = (sbar_a * b + P₃ * d) * Q₂ + a * b := by ring
      _ = (sbar_a * b + P₃ * d) * Q₂ + p := by rw [← hp_fac]
  have h_a2_detP : (wbar_a * b + P₂ * d) * P₃ = (sbar_a * b + P₃ * d) * P₂ + b * (q_a + 1) := by
    calc (wbar_a * b + P₂ * d) * P₃
        = (wbar_a * P₃) * b + P₂ * P₃ * d := by ring
      _ = (sbar_a * P₂ + (q_a + 1)) * b + P₂ * P₃ * d := by rw [h_wbar_P₃]
      _ = (sbar_a * b + P₃ * d) * P₂ + b * (q_a + 1) := by ring
  have h_b1_detQ : (Q₃ * b + s_c * d) * Q₂ = (Q₂ * b + w_c * d) * Q₃ + d * p_c := by
    calc (Q₃ * b + s_c * d) * Q₂
        = Q₃ * Q₂ * b + (s_c * Q₂) * d := by ring
      _ = Q₃ * Q₂ * b + (w_c * Q₃ + p_c) * d := by rw [h_scQ₂]
      _ = (Q₂ * b + w_c * d) * Q₃ + d * p_c := by ring
  have h_b1_detP : (Q₃ * b + s_c * d) * P₂ + b = (Q₂ * b + w_c * d) * P₃ + q := by
    calc (Q₃ * b + s_c * d) * P₂ + b
        = (Q₃ * P₂ + 1) * b + (s_c * P₂) * d := by ring
      _ = (P₃ * Q₂) * b + (w_c * P₃ + c) * d := by rw [← h_det3, h_scP₂]
      _ = (Q₂ * b + w_c * d) * P₃ + c * d := by ring
      _ = (Q₂ * b + w_c * d) * P₃ + q := by rw [← hq_fac]
  have h_b2_detQ : (Q₂ * b + v_c * d) * Q₃ = (Q₃ * b + z_c * d) * Q₂ + d * k_c := by
    calc (Q₂ * b + v_c * d) * Q₃
        = Q₂ * Q₃ * b + (v_c * Q₃) * d := by ring
      _ = Q₂ * Q₃ * b + (z_c * Q₂ + k_c) * d := by rw [h_vcQ₃]
      _ = (Q₃ * b + z_c * d) * Q₂ + d * k_c := by ring
  have h_b2_detP : (Q₂ * b + v_c * d) * P₃ = (Q₃ * b + z_c * d) * P₂ + q + b := by
    calc (Q₂ * b + v_c * d) * P₃
        = (P₃ * Q₂) * b + (v_c * P₃) * d := by ring
      _ = (Q₃ * P₂ + 1) * b + (z_c * P₂ + c) * d := by rw [h_det3, h_vcP₃]
      _ = (Q₃ * b + z_c * d) * P₂ + c * d + b := by ring
      _ = (Q₃ * b + z_c * d) * P₂ + q + b := by rw [← hq_fac]
  -- 3. Uncoupled pairwise 2×2 cross-determinants of (A₁, A₂) and (B₁, B₂)
  have h_sa_wbara : s_a * wbar_a = w_a * sbar_a + a := by
    have h1 : s_a * (w_a + wbar_a) = s_a * Q₂ := by rw [h_wa_wbar]
    have h2 : w_a * (s_a + sbar_a) = w_a * Q₃ := by rw [h_sa_sbar]
    have h3 : s_a * (w_a + wbar_a) = s_a * w_a + s_a * wbar_a := by ring
    have h4 : w_a * (s_a + sbar_a) = s_a * w_a + w_a * sbar_a := by ring
    linarith only [hs_a_Q₂, h1, h2, h3, h4]
  have h_sc_vc : s_c * v_c = w_c * z_c + c := by
    have h1 : v_c * (s_c + z_c) = v_c * P₃ := by rw [h_sc_zc]
    have h2 : z_c * (w_c + v_c) = z_c * P₂ := by rw [h_wc_vc]
    have h3 : v_c * (s_c + z_c) = s_c * v_c + v_c * z_c := by ring
    have h4 : z_c * (w_c + v_c) = w_c * z_c + v_c * z_c := by ring
    linarith only [h_vcP₃, h1, h2, h3, h4]
  have h_pb : a * (b * b) = p * b := by rw [← mul_assoc, ← hp_fac]
  have h_qd : c * (d * d) = q * d := by rw [← mul_assoc, ← hq_fac]
  have h_a12_det : (s_a * b + P₃ * d) * (wbar_a * b + P₂ * d) =
      (w_a * b + P₂ * d) * (sbar_a * b + P₃ * d) + p * b + (2 * q_a + 1) * (b * d) := by
    have h_exp1 : (s_a * b + P₃ * d) * (wbar_a * b + P₂ * d) =
        (s_a * wbar_a) * (b * b) + ((s_a * P₂) + (wbar_a * P₃)) * (b * d) + P₃ * P₂ * (d * d) := by
      ring
    have h_exp2 : (w_a * b + P₂ * d) * (sbar_a * b + P₃ * d) =
        (w_a * sbar_a) * (b * b) + (w_a * P₃ + sbar_a * P₂) * (b * d) + P₃ * P₂ * (d * d) := by
      ring
    have h_bb : (s_a * wbar_a) * (b * b) = (w_a * sbar_a) * (b * b) + p * b := by
      calc (s_a * wbar_a) * (b * b)
          = (w_a * sbar_a + a) * (b * b) := by rw [h_sa_wbara]
        _ = (w_a * sbar_a) * (b * b) + a * (b * b) := by ring
        _ = (w_a * sbar_a) * (b * b) + p * b := by rw [h_pb]
    have h_bd : ((s_a * P₂) + (wbar_a * P₃)) * (b * d) =
        (w_a * P₃ + sbar_a * P₂) * (b * d) + (2 * q_a + 1) * (b * d) := by
      rw [hs_a_P₂, h_wbar_P₃]; ring
    linarith only [h_exp1, h_exp2, h_bb, h_bd]
  have h_a12_lt : (w_a * b + P₂ * d) * (sbar_a * b + P₃ * d) <
      (s_a * b + P₃ * d) * (wbar_a * b + P₂ * d) := by
    have h1 : 0 < p * b := Nat.mul_pos hp_pos hb_pos
    have h2 : 0 ≤ (2 * q_a + 1) * (b * d) := Nat.zero_le _
    linarith only [h_a12_det, h1, h2]
  have h_b12_det : (Q₃ * b + s_c * d) * (Q₂ * b + v_c * d) =
      (Q₂ * b + w_c * d) * (Q₃ * b + z_c * d) + q * d + (p_c + k_c) * (b * d) := by
    have h_exp1 : (Q₃ * b + s_c * d) * (Q₂ * b + v_c * d) =
        Q₃ * Q₂ * (b * b) + ((s_c * Q₂) + (v_c * Q₃)) * (b * d) + (s_c * v_c) * (d * d) := by
      ring
    have h_exp2 : (Q₂ * b + w_c * d) * (Q₃ * b + z_c * d) =
        Q₃ * Q₂ * (b * b) + (w_c * Q₃ + z_c * Q₂) * (b * d) + (w_c * z_c) * (d * d) := by
      ring
    have h_dd : (s_c * v_c) * (d * d) = (w_c * z_c) * (d * d) + q * d := by
      calc (s_c * v_c) * (d * d)
          = (w_c * z_c + c) * (d * d) := by rw [h_sc_vc]
        _ = (w_c * z_c) * (d * d) + c * (d * d) := by ring
        _ = (w_c * z_c) * (d * d) + q * d := by rw [h_qd]
    have h_bd : ((s_c * Q₂) + (v_c * Q₃)) * (b * d) =
        (w_c * Q₃ + z_c * Q₂) * (b * d) + (p_c + k_c) * (b * d) := by
      rw [h_scQ₂, h_vcQ₃]; ring
    linarith only [h_exp1, h_exp2, h_dd, h_bd]
  have h_b12_lt : (Q₂ * b + w_c * d) * (Q₃ * b + z_c * d) <
      (Q₃ * b + s_c * d) * (Q₂ * b + v_c * d) := by
    have h1 : 0 < q * d := Nat.mul_pos hq_pos hd_pos
    have h2 : 0 ≤ (p_c + k_c) * (b * d) := Nat.zero_le _
    linarith only [h_b12_det, h1, h2]
  -- 4. Midpoint 2×2 cross-determinants of A₁, A₂, B₁, B₂ with M
  have h_a1_m1 : (s_a * b + P₃ * d) * (Q₂ * b + P₂ * d) =
      (w_a * b + P₂ * d) * (Q₃ * b + P₃ * d) + p * b + (q_a + 1) * (b * d) := by
    calc (s_a * b + P₃ * d) * (Q₂ * b + P₂ * d)
        = ((s_a * b + P₃ * d) * Q₂) * b + ((s_a * b + P₃ * d) * P₂) * d := by ring
      _ = ((w_a * b + P₂ * d) * Q₃ + p + d) * b +
            ((w_a * b + P₂ * d) * P₃ + b * q_a) * d := by rw [h_a1_detQ, h_a1_detP]
      _ = (w_a * b + P₂ * d) * (Q₃ * b + P₃ * d) + p * b + (q_a + 1) * (b * d) := by ring
  have h_a1_m2 : (s_a * b + P₃ * d) * (Q₂ * b + P₂ * d) =
      (w_a * b + P₂ * d) * (Q₃ * b + P₃ * d) + p * b + q * d + d * tbar_a := by
    have h1 : (q_a + 1) * (b * d) = (b * (q_a + 1)) * d := by ring
    have h2 : (b * (q_a + 1)) * d = (q + tbar_a) * d := by rw [← h_tbar_add]
    have h3 : (q + tbar_a) * d = q * d + d * tbar_a := by ring
    linarith only [h_a1_m1, h1, h2, h3]
  have h_a2_m1 : (wbar_a * b + P₂ * d) * (Q₃ * b + P₃ * d) =
      (sbar_a * b + P₃ * d) * (Q₂ * b + P₂ * d) + p * b + q_a * (b * d) := by
    have h1 : (wbar_a * b + P₂ * d) * (Q₃ * b + P₃ * d) + d * b =
        ((wbar_a * b + P₂ * d) * Q₃ + d) * b + ((wbar_a * b + P₂ * d) * P₃) * d := by ring
    have h2 : ((wbar_a * b + P₂ * d) * Q₃ + d) * b + ((wbar_a * b + P₂ * d) * P₃) * d =
        (sbar_a * b + P₃ * d) * (Q₂ * b + P₂ * d) + p * b + q_a * (b * d) + d * b := by
      rw [h_a2_detQ, h_a2_detP]; ring
    linarith only [h1, h2]
  have h_a2_m2 : (wbar_a * b + P₂ * d) * (Q₃ * b + P₃ * d) + d * t_a =
      (sbar_a * b + P₃ * d) * (Q₂ * b + P₂ * d) + p * b + q * d := by
    have h1 : q_a * (b * d) + d * t_a = (b * q_a + t_a) * d := by ring
    have h2 : (b * q_a + t_a) * d = q * d := by rw [h_bqa_ta]
    linarith only [h_a2_m1, h1, h2]
  have h_b1_m1 : (Q₃ * b + s_c * d) * (Q₂ * b + P₂ * d) =
      (Q₂ * b + w_c * d) * (Q₃ * b + P₃ * d) + q * d + k_c * (b * d) := by
    have h1 : (Q₃ * b + s_c * d) * (Q₂ * b + P₂ * d) + b * d =
        ((Q₃ * b + s_c * d) * Q₂) * b + ((Q₃ * b + s_c * d) * P₂ + b) * d := by ring
    have h_pc : p_c = k_c + 1 := rfl
    have h2 : ((Q₃ * b + s_c * d) * Q₂) * b + ((Q₃ * b + s_c * d) * P₂ + b) * d =
        (Q₂ * b + w_c * d) * (Q₃ * b + P₃ * d) + q * d + k_c * (b * d) + b * d := by
      rw [h_b1_detQ, h_b1_detP, h_pc]; ring
    linarith only [h1, h2]
  have h_b1_m2 : (Q₃ * b + s_c * d) * (Q₂ * b + P₂ * d) + b * r_c =
      (Q₂ * b + w_c * d) * (Q₃ * b + P₃ * d) + p * b + q * d := by
    have h1 : k_c * (b * d) + b * r_c = b * (d * k_c + r_c) := by ring
    have h2 : b * (d * k_c + r_c) = p * b := by rw [h_rc_add, mul_comm]
    linarith only [h_b1_m1, h1, h2]
  have h_b2_m1 : (Q₂ * b + v_c * d) * (Q₃ * b + P₃ * d) =
      (Q₃ * b + z_c * d) * (Q₂ * b + P₂ * d) + q * d + p_c * (b * d) := by
    have h_pc : p_c = k_c + 1 := rfl
    calc (Q₂ * b + v_c * d) * (Q₃ * b + P₃ * d)
        = ((Q₂ * b + v_c * d) * Q₃) * b + ((Q₂ * b + v_c * d) * P₃) * d := by ring
      _ = ((Q₃ * b + z_c * d) * Q₂ + d * k_c) * b +
            ((Q₃ * b + z_c * d) * P₂ + q + b) * d := by rw [h_b2_detQ, h_b2_detP]
      _ = (Q₃ * b + z_c * d) * (Q₂ * b + P₂ * d) + q * d + (k_c + 1) * (b * d) := by ring
      _ = (Q₃ * b + z_c * d) * (Q₂ * b + P₂ * d) + q * d + p_c * (b * d) := by rw [← h_pc]
  have h_b2_m2 : (Q₂ * b + v_c * d) * (Q₃ * b + P₃ * d) =
      (Q₃ * b + z_c * d) * (Q₂ * b + P₂ * d) + p * b + q * d + b * u_c := by
    have h1 : p_c * (b * d) = b * (d * p_c) := by ring
    have h2 : b * (d * p_c) = b * (p + u_c) := by rw [← h_p_uc]
    have h3 : b * (p + u_c) = p * b + b * u_c := by ring
    linarith only [h_b2_m1, h1, h2, h3]
  have h_syn1 : (p * b + q_a * (b * d)) + (q * d + p_c * (b * d)) =
      p * b + q * d + (p_c + q_a) * (b * d) := by ring
  have h_syn2 : (p * b + (q_a + 1) * (b * d)) + (q * d + k_c * (b * d)) =
      p * b + q * d + (p_c + q_a) * (b * d) := by
    have h_pc : p_c = k_c + 1 := rfl
    rw [h_pc]; ring
  exact ⟨⟨⟨⟨h_m1_w, h_m1_s⟩, ⟨h_m2_w, h_m2_s⟩⟩, ⟨⟨h_m3_w, h_m3_s⟩, ⟨h_m4_w, h_m4_s⟩⟩⟩,
    ⟨⟨⟨h_a1_detQ, h_a1_detP⟩, ⟨h_a2_detQ, h_a2_detP⟩⟩,
     ⟨⟨h_b1_detQ, h_b1_detP⟩, ⟨h_b2_detQ, h_b2_detP⟩⟩⟩,
    ⟨⟨h_a12_det, h_a12_lt⟩, ⟨h_b12_det, h_b12_lt⟩⟩,
    ⟨⟨⟨h_a1_m1, h_a1_m2⟩, ⟨h_a2_m1, h_a2_m2⟩⟩,
     ⟨⟨h_b1_m1, h_b1_m2⟩, ⟨h_b2_m1, h_b2_m2⟩⟩,
     ⟨h_syn1, h_syn2⟩⟩⟩

/-- **Cross-Domain Uncoupled Cofactor Determinant & Primal-Dual Mirror Theorem**:
    Under the hypotheses of `uncoupled_cofactor_vectors_and_midpoint_determinant_conservation_of_lt_Q₃`,
    the four cross-domain 2×2 determinants between the primal uncoupled cofactor family
    $\{A_1, A_2\} = \{(w_a b + P_2 d, s_a b + P_3 d), (\bar{w}_a b + P_2 d, \bar{s}_a b + P_3 d)\}$
    and the dual uncoupled cofactor family
    $\{B_1, B_2\} = \{(Q_2 b + w_c d, Q_3 b + s_c d), (Q_2 b + v_c d, Q_3 b + z_c d)\}$
    satisfy exact primal-dual mirror identities:
    1. **Cross-Determinant and Strict Slope Separation of $(A_1, B_2)$**:
       $$(s_a b + P_3 d)(Q_2 b + v_c d) =
         (w_a b + P_2 d)(Q_3 b + z_c d) + p b + q d + (s_a v_c - w_a z_c + 1)(b d),$$
       $$(s_a b + P_3 d)(Q_2 b + v_c d) + t_a r_c =
         (w_a b + P_2 d)(Q_3 b + z_c d) + p (b + t_a) + q (d + r_c) + b d,$$
       with $(w_a b + P_2 d)(Q_3 b + z_c d) < (s_a b + P_3 d)(Q_2 b + v_c d)$.
    2. **Cross-Determinant and Strict Slope Separation of $(A_2, B_1)$**:
       $$(\bar{w}_a b + P_2 d)(Q_3 b + s_c d) =
         (\bar{s}_a b + P_3 d)(Q_2 b + w_c d) + p b + q d + (\bar{w}_a s_c - \bar{s}_a w_c - 1)(b d),$$
       $$(\bar{w}_a b + P_2 d)(Q_3 b + s_c d) + b d =
         (\bar{s}_a b + P_3 d)(Q_2 b + w_c d) + p (b + \bar{t}_a) + q (d + u_c) + \bar{t}_a u_c,$$
       with $(\bar{s}_a b + P_3 d)(Q_2 b + w_c d) < (\bar{w}_a b + P_2 d)(Q_3 b + s_c d)$.
    3. **Primal-Dual Mirror Cross-Determinants of $(A_1, B_1)$ and $(A_2, B_2)$**:
       $$(s_a b + P_3 d)(Q_2 b + w_c d) + q r_c =
         (w_a b + P_2 d)(Q_3 b + s_c d) + (p + d) \bar{t}_a + t_a r_c,$$
       $$(\bar{s}_a b + P_3 d)(Q_2 b + v_c d) + p t_a =
         (\bar{w}_a b + P_2 d)(Q_3 b + z_c d) + (q + b) u_c + t_a r_c.$$ -/
theorem uncoupled_cross_domain_determinants_and_mirror_symmetry_of_lt_Q₃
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
    -- 1. Cross-determinant and strict slope separation of (A₁, B₂)
    ((s_a * b + P₃ * d) * (Q₂ * b + v_c * d) =
       (w_a * b + P₂ * d) * (Q₃ * b + z_c * d) + p * b + q * d + (s_a * v_c - w_a * z_c + 1) * (b * d) ∧
     (s_a * b + P₃ * d) * (Q₂ * b + v_c * d) + t_a * r_c =
       (w_a * b + P₂ * d) * (Q₃ * b + z_c * d) + p * (b + t_a) + q * (d + r_c) + b * d ∧
     (w_a * b + P₂ * d) * (Q₃ * b + z_c * d) < (s_a * b + P₃ * d) * (Q₂ * b + v_c * d)) ∧
    -- 2. Cross-determinant and strict slope separation of (A₂, B₁)
    ((wbar_a * b + P₂ * d) * (Q₃ * b + s_c * d) =
       (sbar_a * b + P₃ * d) * (Q₂ * b + w_c * d) + p * b + q * d + (wbar_a * s_c - sbar_a * w_c - 1) * (b * d) ∧
     (wbar_a * b + P₂ * d) * (Q₃ * b + s_c * d) + b * d =
       (sbar_a * b + P₃ * d) * (Q₂ * b + w_c * d) + p * (b + tbar_a) + q * (d + u_c) + tbar_a * u_c ∧
     (sbar_a * b + P₃ * d) * (Q₂ * b + w_c * d) < (wbar_a * b + P₂ * d) * (Q₃ * b + s_c * d)) ∧
    -- 3. Primal-dual mirror cross-determinants of (A₁, B₁) and (A₂, B₂)
    ((s_a * b + P₃ * d) * (Q₂ * b + w_c * d) + q * r_c =
       (w_a * b + P₂ * d) * (Q₃ * b + s_c * d) + (p + d) * tbar_a + t_a * r_c ∧
     (sbar_a * b + P₃ * d) * (Q₂ * b + v_c * d) + p * t_a =
       (wbar_a * b + P₂ * d) * (Q₃ * b + z_c * d) + (q + b) * u_c + t_a * r_c) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by nlinarith [h_det3, Nat.mul_pos hQ₃ hP₂]
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hp_fac; omega)
  have ha_lt_Q₃ : a < Q₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_right a hb_pos) (hp_fac ▸ hp_lt)
  have ha_ndvd : ¬ (Q₂ ∣ a) := fun hd => hp_ndvd (hp_fac ▸ dvd_mul_of_dvd_left hd b)
  obtain ⟨⟨_, hq_P₃⟩, _, _⟩ :=
    floor_eq_div_even_and_odd_of_lt_Q₃ hQ₂ hQ₃ hα_lo hα_hi h_det3 hp_lt
  change q = (P₃ * p) / Q₃ at hq_P₃
  have hq_lt_P₃ : q < P₃ := by
    rw [hq_P₃]
    exact (Nat.div_lt_iff_lt_mul hQ₃).mpr (Nat.mul_lt_mul_of_pos_left hp_lt hP₃)
  have hc_lt_P₃ : c < P₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_right c hd_pos) (hq_fac ▸ hq_lt_P₃)
  have hq_ndvd_P₂ : ¬ (P₂ ∣ q) := by
    obtain ⟨h_dvd_iff, _⟩ :=
      even_convergent_dvd_iff_dvd_floor_of_lt_Q₃ hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt
    exact fun hd => hp_ndvd (h_dvd_iff.mpr hd)
  have hc_ndvd_P₂ : ¬ (P₂ ∣ c) := fun hd => hq_ndvd_P₂ (hq_fac ▸ dvd_mul_of_dvd_left hd d)
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_jd.1.1.1
  have h_rc_uc : r_c + u_c = d := h_jd.1.2.1
  clear h_jd
  have h_fl := primal_dual_floor_reciprocity_of_lt_Q₃_P₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 ha_pos ha_lt_Q₃ hc_lt_P₃ hc_ndvd_P₂
  have hs_a_Q₂ : s_a * Q₂ = w_a * Q₃ + a := h_fl.1.2.2.1.1
  have h_vcP₃ : v_c * P₃ = z_c * P₂ + c := h_fl.1.2.2.1.2.2.2
  have h_wz_le_sv : w_a * z_c ≤ s_a * v_c := le_of_lt h_fl.2.2.1.2.1.2
  clear h_fl
  have h_cl := primal_dual_ceiling_reciprocity_and_box_conservation_of_lt_Q₃_P₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 ha_lt_Q₃ ha_ndvd hc_lt_P₃ hc_ndvd_P₂
  have h_wbar_Q₃ : wbar_a * Q₃ = sbar_a * Q₂ + a := h_cl.1.2.1.1
  have h_sw_lt_ws : sbar_a * w_c < wbar_a * s_c := h_cl.2.2.1.2.1.2.2
  clear h_cl
  have h_cd := cross_domain_factor_determinant_and_anti_diagonal_conservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_c1_bd : (s_a * v_c - w_a * z_c) * b * d + t_a * r_c = p * t_a + q * r_c :=
    h_cd.1.1.1.2.2.2
  have h_c2_bd : (wbar_a * s_c - sbar_a * w_c) * b * d = p * tbar_a + q * u_c + tbar_a * u_c :=
    h_cd.1.1.2.2.2.1
  clear h_cd
  have h_unc := uncoupled_cofactor_vectors_and_midpoint_determinant_conservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_a1_detQ : (s_a * b + P₃ * d) * Q₂ = (w_a * b + P₂ * d) * Q₃ + p + d := h_unc.2.1.1.1.1
  have h_b2_detP : (Q₂ * b + v_c * d) * P₃ = (Q₃ * b + z_c * d) * P₂ + q + b := h_unc.2.1.2.2.2
  have h_a1_m2 : (s_a * b + P₃ * d) * (Q₂ * b + P₂ * d) =
      (w_a * b + P₂ * d) * (Q₃ * b + P₃ * d) + p * b + q * d + d * tbar_a := h_unc.2.2.2.1.1.2
  have h_b2_m2 : (Q₂ * b + v_c * d) * (Q₃ * b + P₃ * d) =
      (Q₃ * b + z_c * d) * (Q₂ * b + P₂ * d) + p * b + q * d + b * u_c := h_unc.2.2.2.2.1.2.2
  clear h_unc
  have h_wa_wbar : w_a + wbar_a = Q₂ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₂).le
  have h_sa_sbar : s_a + sbar_a = Q₃ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₃).le
  have h_wc_vc : w_c + v_c = P₂ := Nat.sub_add_cancel (Nat.mod_lt _ hP₂).le
  have h_sc_zc : s_c + z_c = P₃ := Nat.sub_add_cancel (Nat.mod_lt _ hP₃).le
  have h_scP₂ : s_c * P₂ = w_c * P₃ + c := by
    have h1 : (s_c + z_c) * P₂ = (w_c + v_c) * P₃ := by rw [h_sc_zc, h_wc_vc, mul_comm]
    have h2 : (s_c + z_c) * P₂ = s_c * P₂ + z_c * P₂ := by ring
    have h3 : (w_c + v_c) * P₃ = w_c * P₃ + v_c * P₃ := by ring
    linarith only [h_vcP₃, h1, h2, h3]
  have h_pb : a * (b * b) = p * b := by rw [← mul_assoc, ← hp_fac]
  have h_qd : c * (d * d) = q * d := by rw [← mul_assoc, ← hq_fac]
  have h_sv_sub : s_a * v_c - w_a * z_c + w_a * z_c = s_a * v_c := Nat.sub_add_cancel h_wz_le_sv
  have h_ws_ge1 : 1 ≤ wbar_a * s_c - sbar_a * w_c := Nat.sub_pos_of_lt h_sw_lt_ws
  have h_ws_sub1 : (wbar_a * s_c - sbar_a * w_c - 1) + 1 + sbar_a * w_c = wbar_a * s_c := by
    rw [Nat.sub_add_cancel h_ws_ge1, Nat.sub_add_cancel (le_of_lt h_sw_lt_ws)]
  have h_ws_sub : wbar_a * s_c - sbar_a * w_c + sbar_a * w_c = wbar_a * s_c :=
    Nat.sub_add_cancel (le_of_lt h_sw_lt_ws)
  -- 1. Cross-determinant and strict slope separation of (A₁, B₂)
  have h_a1_b2_1 : (s_a * b + P₃ * d) * (Q₂ * b + v_c * d) =
      (w_a * b + P₂ * d) * (Q₃ * b + z_c * d) + p * b + q * d +
        (s_a * v_c - w_a * z_c + 1) * (b * d) := by
    have h_exp1 : (s_a * b + P₃ * d) * (Q₂ * b + v_c * d) =
        (s_a * Q₂) * (b * b) + (v_c * P₃) * (d * d) + (s_a * v_c + P₃ * Q₂) * (b * d) := by ring
    have h_exp2 : (w_a * b + P₂ * d) * (Q₃ * b + z_c * d) =
        (w_a * Q₃) * (b * b) + (z_c * P₂) * (d * d) + (w_a * z_c + Q₃ * P₂) * (b * d) := by ring
    have h_bb : (s_a * Q₂) * (b * b) = (w_a * Q₃) * (b * b) + p * b := by
      calc (s_a * Q₂) * (b * b) = (w_a * Q₃ + a) * (b * b) := by rw [hs_a_Q₂]
        _ = (w_a * Q₃) * (b * b) + a * (b * b) := by ring
        _ = (w_a * Q₃) * (b * b) + p * b := by rw [h_pb]
    have h_dd : (v_c * P₃) * (d * d) = (z_c * P₂) * (d * d) + q * d := by
      calc (v_c * P₃) * (d * d) = (z_c * P₂ + c) * (d * d) := by rw [h_vcP₃]
        _ = (z_c * P₂) * (d * d) + c * (d * d) := by ring
        _ = (z_c * P₂) * (d * d) + q * d := by rw [h_qd]
    have h_bd : (s_a * v_c + P₃ * Q₂) * (b * d) =
        (w_a * z_c + Q₃ * P₂) * (b * d) + (s_a * v_c - w_a * z_c + 1) * (b * d) := by
      calc (s_a * v_c + P₃ * Q₂) * (b * d)
          = ((s_a * v_c - w_a * z_c + w_a * z_c) + (Q₃ * P₂ + 1)) * (b * d) := by
            rw [h_sv_sub, h_det3]
        _ = (w_a * z_c + Q₃ * P₂) * (b * d) + (s_a * v_c - w_a * z_c + 1) * (b * d) := by ring
    linarith only [h_exp1, h_exp2, h_bb, h_dd, h_bd]
  have h_a1_b2_2 : (s_a * b + P₃ * d) * (Q₂ * b + v_c * d) + t_a * r_c =
      (w_a * b + P₂ * d) * (Q₃ * b + z_c * d) + p * (b + t_a) + q * (d + r_c) + b * d := by
    have h1 : (s_a * v_c - w_a * z_c + 1) * (b * d) =
        (s_a * v_c - w_a * z_c) * b * d + b * d := by ring
    have h2 : p * (b + t_a) + q * (d + r_c) = p * b + p * t_a + q * d + q * r_c := by ring
    linarith only [h_a1_b2_1, h_c1_bd, h1, h2]
  have h_a1_b2_lt : (w_a * b + P₂ * d) * (Q₃ * b + z_c * d) <
      (s_a * b + P₃ * d) * (Q₂ * b + v_c * d) := by
    have h1 : 0 < p * b := Nat.mul_pos hp_pos hb_pos
    have h2 : 0 ≤ q * d := Nat.zero_le _
    have h3 : 0 ≤ (s_a * v_c - w_a * z_c + 1) * (b * d) := Nat.zero_le _
    linarith only [h_a1_b2_1, h1, h2, h3]
  -- 2. Cross-determinant and strict slope separation of (A₂, B₁)
  have h_a2_b1_1 : (wbar_a * b + P₂ * d) * (Q₃ * b + s_c * d) =
      (sbar_a * b + P₃ * d) * (Q₂ * b + w_c * d) + p * b + q * d +
        (wbar_a * s_c - sbar_a * w_c - 1) * (b * d) := by
    have h_exp1 : (wbar_a * b + P₂ * d) * (Q₃ * b + s_c * d) =
        (wbar_a * Q₃) * (b * b) + (s_c * P₂) * (d * d) + (wbar_a * s_c + Q₃ * P₂) * (b * d) := by
      ring
    have h_exp2 : (sbar_a * b + P₃ * d) * (Q₂ * b + w_c * d) =
        (sbar_a * Q₂) * (b * b) + (w_c * P₃) * (d * d) + (sbar_a * w_c + P₃ * Q₂) * (b * d) := by
      ring
    have h_bb : (wbar_a * Q₃) * (b * b) = (sbar_a * Q₂) * (b * b) + p * b := by
      calc (wbar_a * Q₃) * (b * b) = (sbar_a * Q₂ + a) * (b * b) := by rw [h_wbar_Q₃]
        _ = (sbar_a * Q₂) * (b * b) + a * (b * b) := by ring
        _ = (sbar_a * Q₂) * (b * b) + p * b := by rw [h_pb]
    have h_dd : (s_c * P₂) * (d * d) = (w_c * P₃) * (d * d) + q * d := by
      calc (s_c * P₂) * (d * d) = (w_c * P₃ + c) * (d * d) := by rw [h_scP₂]
        _ = (w_c * P₃) * (d * d) + c * (d * d) := by ring
        _ = (w_c * P₃) * (d * d) + q * d := by rw [h_qd]
    have h_bd : (wbar_a * s_c + Q₃ * P₂) * (b * d) =
        (sbar_a * w_c + P₃ * Q₂) * (b * d) + (wbar_a * s_c - sbar_a * w_c - 1) * (b * d) := by
      calc (wbar_a * s_c + Q₃ * P₂) * (b * d)
          = (((wbar_a * s_c - sbar_a * w_c - 1) + 1 + sbar_a * w_c) + Q₃ * P₂) * (b * d) := by
            rw [h_ws_sub1]
        _ = (sbar_a * w_c + (Q₃ * P₂ + 1)) * (b * d) +
              (wbar_a * s_c - sbar_a * w_c - 1) * (b * d) := by ring
        _ = (sbar_a * w_c + P₃ * Q₂) * (b * d) +
              (wbar_a * s_c - sbar_a * w_c - 1) * (b * d) := by rw [← h_det3]
    linarith only [h_exp1, h_exp2, h_bb, h_dd, h_bd]
  have h_a2_b1_2 : (wbar_a * b + P₂ * d) * (Q₃ * b + s_c * d) + b * d =
      (sbar_a * b + P₃ * d) * (Q₂ * b + w_c * d) + p * (b + tbar_a) + q * (d + u_c) + tbar_a * u_c := by
    have h1 : (wbar_a * s_c - sbar_a * w_c - 1) * (b * d) + b * d =
        (wbar_a * s_c - sbar_a * w_c) * b * d := by
      calc (wbar_a * s_c - sbar_a * w_c - 1) * (b * d) + b * d
          = ((wbar_a * s_c - sbar_a * w_c - 1) + 1) * (b * d) := by ring
        _ = (wbar_a * s_c - sbar_a * w_c) * (b * d) := by rw [Nat.sub_add_cancel h_ws_ge1]
        _ = (wbar_a * s_c - sbar_a * w_c) * b * d := by ring
    have h2 : p * (b + tbar_a) + q * (d + u_c) = p * b + p * tbar_a + q * d + q * u_c := by ring
    linarith only [h_a2_b1_1, h_c2_bd, h1, h2]
  have h_a2_b1_lt : (sbar_a * b + P₃ * d) * (Q₂ * b + w_c * d) <
      (wbar_a * b + P₂ * d) * (Q₃ * b + s_c * d) := by
    have h1 : 0 < p * b := Nat.mul_pos hp_pos hb_pos
    have h2 : 0 ≤ q * d := Nat.zero_le _
    have h3 : 0 ≤ (wbar_a * s_c - sbar_a * w_c - 1) * (b * d) := Nat.zero_le _
    linarith only [h_a2_b1_1, h1, h2, h3]
  -- 3. Primal-dual mirror cross-determinants of (A₁, B₁) and (A₂, B₂)
  have h_a1_b1 : (s_a * b + P₃ * d) * (Q₂ * b + w_c * d) + q * r_c =
      (w_a * b + P₂ * d) * (Q₃ * b + s_c * d) + (p + d) * tbar_a + t_a * r_c := by
    have h_sum_b_w : (Q₂ * b + w_c * d) + (Q₂ * b + v_c * d) = (Q₂ * b + P₂ * d) + Q₂ * b := by
      calc (Q₂ * b + w_c * d) + (Q₂ * b + v_c * d)
          = (Q₂ * b + (w_c + v_c) * d) + Q₂ * b := by ring
        _ = (Q₂ * b + P₂ * d) + Q₂ * b := by rw [h_wc_vc]
    have h_sum_b_s : (Q₃ * b + s_c * d) + (Q₃ * b + z_c * d) = (Q₃ * b + P₃ * d) + Q₃ * b := by
      calc (Q₃ * b + s_c * d) + (Q₃ * b + z_c * d)
          = (Q₃ * b + (s_c + z_c) * d) + Q₃ * b := by ring
        _ = (Q₃ * b + P₃ * d) + Q₃ * b := by rw [h_sc_zc]
    have h_tot1 : (s_a * b + P₃ * d) * (Q₂ * b + w_c * d) +
        (s_a * b + P₃ * d) * (Q₂ * b + v_c * d) =
        (s_a * b + P₃ * d) * (Q₂ * b + P₂ * d) + ((s_a * b + P₃ * d) * Q₂) * b := by
      calc (s_a * b + P₃ * d) * (Q₂ * b + w_c * d) + (s_a * b + P₃ * d) * (Q₂ * b + v_c * d)
          = (s_a * b + P₃ * d) * ((Q₂ * b + w_c * d) + (Q₂ * b + v_c * d)) := by ring
        _ = (s_a * b + P₃ * d) * ((Q₂ * b + P₂ * d) + Q₂ * b) := by rw [h_sum_b_w]
        _ = (s_a * b + P₃ * d) * (Q₂ * b + P₂ * d) + ((s_a * b + P₃ * d) * Q₂) * b := by ring
    have h_tot2 : (w_a * b + P₂ * d) * (Q₃ * b + s_c * d) +
        (w_a * b + P₂ * d) * (Q₃ * b + z_c * d) =
        (w_a * b + P₂ * d) * (Q₃ * b + P₃ * d) + ((w_a * b + P₂ * d) * Q₃) * b := by
      calc (w_a * b + P₂ * d) * (Q₃ * b + s_c * d) + (w_a * b + P₂ * d) * (Q₃ * b + z_c * d)
          = (w_a * b + P₂ * d) * ((Q₃ * b + s_c * d) + (Q₃ * b + z_c * d)) := by ring
        _ = (w_a * b + P₂ * d) * ((Q₃ * b + P₃ * d) + Q₃ * b) := by rw [h_sum_b_s]
        _ = (w_a * b + P₂ * d) * (Q₃ * b + P₃ * d) + ((w_a * b + P₂ * d) * Q₃) * b := by ring
    have h_detQ_b : ((s_a * b + P₃ * d) * Q₂) * b =
        ((w_a * b + P₂ * d) * Q₃) * b + p * b + b * d := by
      rw [h_a1_detQ]; ring
    have h_pb_split : p * (b + t_a) + (p + d) * tbar_a = p * b + p * b + d * tbar_a := by
      calc p * (b + t_a) + (p + d) * tbar_a
          = p * b + p * (t_a + tbar_a) + d * tbar_a := by ring
        _ = p * b + p * b + d * tbar_a := by rw [h_ta_tbar]
    have h_qd_split : q * (d + r_c) = q * d + q * r_c := by ring
    linarith only [h_tot1, h_tot2, h_a1_m2, h_detQ_b, h_a1_b2_2, h_pb_split, h_qd_split]
  have h_a2_b2 : (sbar_a * b + P₃ * d) * (Q₂ * b + v_c * d) + p * t_a =
      (wbar_a * b + P₂ * d) * (Q₃ * b + z_c * d) + (q + b) * u_c + t_a * r_c := by
    have h_sum_a_w : (w_a * b + P₂ * d) + (wbar_a * b + P₂ * d) = (Q₂ * b + P₂ * d) + P₂ * d := by
      calc (w_a * b + P₂ * d) + (wbar_a * b + P₂ * d)
          = ((w_a + wbar_a) * b + P₂ * d) + P₂ * d := by ring
        _ = (Q₂ * b + P₂ * d) + P₂ * d := by rw [h_wa_wbar]
    have h_sum_a_s : (s_a * b + P₃ * d) + (sbar_a * b + P₃ * d) = (Q₃ * b + P₃ * d) + P₃ * d := by
      calc (s_a * b + P₃ * d) + (sbar_a * b + P₃ * d)
          = ((s_a + sbar_a) * b + P₃ * d) + P₃ * d := by ring
        _ = (Q₃ * b + P₃ * d) + P₃ * d := by rw [h_sa_sbar]
    have h_tot1 : (s_a * b + P₃ * d) * (Q₂ * b + v_c * d) +
        (sbar_a * b + P₃ * d) * (Q₂ * b + v_c * d) =
        (Q₂ * b + v_c * d) * (Q₃ * b + P₃ * d) + ((Q₂ * b + v_c * d) * P₃) * d := by
      calc (s_a * b + P₃ * d) * (Q₂ * b + v_c * d) + (sbar_a * b + P₃ * d) * (Q₂ * b + v_c * d)
          = ((s_a * b + P₃ * d) + (sbar_a * b + P₃ * d)) * (Q₂ * b + v_c * d) := by ring
        _ = ((Q₃ * b + P₃ * d) + P₃ * d) * (Q₂ * b + v_c * d) := by rw [h_sum_a_s]
        _ = (Q₂ * b + v_c * d) * (Q₃ * b + P₃ * d) + ((Q₂ * b + v_c * d) * P₃) * d := by ring
    have h_tot2 : (w_a * b + P₂ * d) * (Q₃ * b + z_c * d) +
        (wbar_a * b + P₂ * d) * (Q₃ * b + z_c * d) =
        (Q₃ * b + z_c * d) * (Q₂ * b + P₂ * d) + ((Q₃ * b + z_c * d) * P₂) * d := by
      calc (w_a * b + P₂ * d) * (Q₃ * b + z_c * d) + (wbar_a * b + P₂ * d) * (Q₃ * b + z_c * d)
          = ((w_a * b + P₂ * d) + (wbar_a * b + P₂ * d)) * (Q₃ * b + z_c * d) := by ring
        _ = ((Q₂ * b + P₂ * d) + P₂ * d) * (Q₃ * b + z_c * d) := by rw [h_sum_a_w]
        _ = (Q₃ * b + z_c * d) * (Q₂ * b + P₂ * d) + ((Q₃ * b + z_c * d) * P₂) * d := by ring
    have h_detP_d : ((Q₂ * b + v_c * d) * P₃) * d =
        ((Q₃ * b + z_c * d) * P₂) * d + q * d + b * d := by
      rw [h_b2_detP]; ring
    have h_qd_split : q * (d + r_c) + (q + b) * u_c = q * d + q * d + b * u_c := by
      calc q * (d + r_c) + (q + b) * u_c
          = q * d + q * (r_c + u_c) + b * u_c := by ring
        _ = q * d + q * d + b * u_c := by rw [h_rc_uc]
    have h_pb_split : p * (b + t_a) = p * b + p * t_a := by ring
    linarith only [h_tot1, h_tot2, h_b2_m2, h_detP_d, h_a1_b2_2, h_qd_split, h_pb_split]
  exact ⟨⟨h_a1_b2_1, h_a1_b2_2, h_a1_b2_lt⟩,
    ⟨h_a2_b1_1, h_a2_b1_2, h_a2_b1_lt⟩,
    ⟨h_a1_b1, h_a2_b2⟩⟩

/-- **Uncoupled-Unimodular Decomposition & Cross-Determinant Mirror System**:
    Under the hypotheses of `uncoupled_cofactor_vectors_and_midpoint_determinant_conservation_of_lt_Q₃`,
    the uncoupled cofactor vectors
    $$A_1 = (w_a b + P_2 d,\ s_a b + P_3 d), \qquad
      A_2 = (\bar{w}_a b + P_2 d,\ \bar{s}_a b + P_3 d),$$
    $$B_1 = (Q_2 b + w_c d,\ Q_3 b + s_c d), \qquad
      B_2 = (Q_2 b + v_c d,\ Q_3 b + z_c d)$$
    satisfy exact convergent decompositions and 8 cross-determinants with the unimodular
    vectors $U_1 = (w_a b + v_q, s_a b + z_q)$ and $U_2 = (w_c d + \bar{w}_p, s_c d + \bar{s}_p)$:
    1. **Convergent & Shifted-Remainder Decompositions of $A_1, A_2, B_1, B_2$**:
       $$A_1 = (Q_2 t_a + P_2 d + w_p,\ Q_3 t_a + P_3 d + s_p), \qquad
         A_1 + (v_q, z_q) = U_1 + (P_2 d, P_3 d),$$
       $$A_2 + (w_p, s_p) = (Q_2 \bar{t}_a + P_2 d,\ Q_3 \bar{t}_a + P_3 d), \qquad
         A_2 = \big(Q_2 (\bar{t}_a - 1) + P_2 d + \bar{w}_p,\ Q_3 (\bar{t}_a - 1) + P_3 d + \bar{s}_p\big),$$
       $$B_1 = (Q_2 b + P_2 u_c + w_p,\ Q_3 b + P_3 u_c + s_p), \qquad
         B_1 + (\bar{w}_p, \bar{s}_p) = U_2 + (Q_2 b, Q_3 b),$$
       $$B_2 + (w_p, s_p) = (Q_2 b + P_2 r_c,\ Q_3 b + P_3 r_c), \qquad
         B_2 = \big(Q_2 b + P_2 (r_c - 1) + v_q,\ Q_3 b + P_3 (r_c - 1) + z_q\big).$$
    2. **Subtraction-Free Cross-Determinants and Strict Slope Separation of $A_1$ above $\{U_1, U_2\}$
       and $B_2$ below $\{U_1, U_2\}$**:
       $$(s_a b + P_3 d)(w_a b + v_q) = (w_a b + P_2 d)(s_a b + z_q) + (p + d) t_a + b q_a
         = (w_a b + P_2 d)(s_a b + z_q) + (p + d - 1) t_a + q,$$
       $$(s_a b + P_3 d)(w_c d + \bar{w}_p) = (w_a b + P_2 d)(s_c d + \bar{s}_p) + p + d + b q_a u_c,$$
       $$(Q_2 b + v_c d)(s_a b + z_q) = (Q_3 b + z_c d)(w_a b + v_q) + q + b + d k_c t_a,$$
       $$(Q_2 b + v_c d)(s_c d + \bar{s}_p) = (Q_3 b + z_c d)(w_c d + \bar{w}_p) + d k_c + (q + b) u_c,$$
       $$(Q_2 b + v_c d)(s_c d + \bar{s}_p) + r_c = (Q_3 b + z_c d)(w_c d + \bar{w}_p) + p + (q + b) u_c.$$
    3. **Primal-Dual Mirror Cross-Determinants of $A_2$ and $B_1$ with $\{U_1, U_2\}$**:
       $$(\bar{w}_a b + P_2 d)(s_a b + z_q) + d t_a =
         (\bar{s}_a b + P_3 d)(w_a b + v_q) + p t_a + q + \bar{t}_a,$$
       $$(\bar{w}_a b + P_2 d)(s_c d + \bar{s}_p) + d =
         (\bar{s}_a b + P_3 d)(w_c d + \bar{w}_p) + p + (q + \bar{t}_a) u_c,$$
       $$(Q_3 b + s_c d)(w_a b + v_q) + b =
         (Q_2 b + w_c d)(s_a b + z_q) + q + (p + u_c) t_a,$$
       $$(Q_3 b + s_c d)(w_c d + \bar{w}_p) + b u_c =
         (Q_2 b + w_c d)(s_c d + \bar{s}_p) + q u_c + p + u_c.$$ -/
theorem uncoupled_unimodular_decompositions_and_cross_determinants_of_lt_Q₃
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
    -- 1. Convergent & shifted-remainder decompositions of A₁, A₂, B₁, B₂
    ((((w_a * b + P₂ * d = Q₂ * t_a + P₂ * d + w_p ∧
        s_a * b + P₃ * d = Q₃ * t_a + P₃ * d + s_p) ∧
       ((w_a * b + P₂ * d) + v_q = (w_a * b + v_q) + P₂ * d ∧
        (s_a * b + P₃ * d) + z_q = (s_a * b + z_q) + P₃ * d)) ∧
      (((wbar_a * b + P₂ * d) + w_p = Q₂ * tbar_a + P₂ * d ∧
        (sbar_a * b + P₃ * d) + s_p = Q₃ * tbar_a + P₃ * d) ∧
       (wbar_a * b + P₂ * d = Q₂ * (tbar_a - 1) + P₂ * d + wbar_p ∧
        sbar_a * b + P₃ * d = Q₃ * (tbar_a - 1) + P₃ * d + sbar_p))) ∧
     (((Q₂ * b + w_c * d = Q₂ * b + P₂ * u_c + w_p ∧
        Q₃ * b + s_c * d = Q₃ * b + P₃ * u_c + s_p) ∧
       ((Q₂ * b + w_c * d) + wbar_p = (w_c * d + wbar_p) + Q₂ * b ∧
        (Q₃ * b + s_c * d) + sbar_p = (s_c * d + sbar_p) + Q₃ * b)) ∧
      (((Q₂ * b + v_c * d) + w_p = Q₂ * b + P₂ * r_c ∧
        (Q₃ * b + z_c * d) + s_p = Q₃ * b + P₃ * r_c) ∧
       (Q₂ * b + v_c * d = Q₂ * b + P₂ * (r_c - 1) + v_q ∧
        Q₃ * b + z_c * d = Q₃ * b + P₃ * (r_c - 1) + z_q)))) ∧
    -- 2. Subtraction-free cross-determinants of A₁ and B₂ with {U₁, U₂}
    ((((s_a * b + P₃ * d) * (w_a * b + v_q) =
         (w_a * b + P₂ * d) * (s_a * b + z_q) + (p + d) * t_a + b * q_a ∧
       (s_a * b + P₃ * d) * (w_a * b + v_q) =
         (w_a * b + P₂ * d) * (s_a * b + z_q) + (p + d - 1) * t_a + q ∧
       (w_a * b + P₂ * d) * (s_a * b + z_q) < (s_a * b + P₃ * d) * (w_a * b + v_q)) ∧
      ((s_a * b + P₃ * d) * (w_c * d + wbar_p) =
         (w_a * b + P₂ * d) * (s_c * d + sbar_p) + p + d + b * q_a * u_c ∧
       (w_a * b + P₂ * d) * (s_c * d + sbar_p) < (s_a * b + P₃ * d) * (w_c * d + wbar_p))) ∧
     (((Q₂ * b + v_c * d) * (s_a * b + z_q) =
         (Q₃ * b + z_c * d) * (w_a * b + v_q) + q + b + d * k_c * t_a ∧
       (Q₃ * b + z_c * d) * (w_a * b + v_q) < (Q₂ * b + v_c * d) * (s_a * b + z_q)) ∧
      ((Q₂ * b + v_c * d) * (s_c * d + sbar_p) =
         (Q₃ * b + z_c * d) * (w_c * d + wbar_p) + d * k_c + (q + b) * u_c ∧
       (Q₂ * b + v_c * d) * (s_c * d + sbar_p) + r_c =
         (Q₃ * b + z_c * d) * (w_c * d + wbar_p) + p + (q + b) * u_c))) ∧
    -- 3. Primal-dual mirror cross-determinants of A₂ and B₁ with {U₁, U₂}
    (((wbar_a * b + P₂ * d) * (s_a * b + z_q) + d * t_a =
        (sbar_a * b + P₃ * d) * (w_a * b + v_q) + p * t_a + q + tbar_a ∧
      (wbar_a * b + P₂ * d) * (s_c * d + sbar_p) + d =
        (sbar_a * b + P₃ * d) * (w_c * d + wbar_p) + p + (q + tbar_a) * u_c) ∧
     ((Q₃ * b + s_c * d) * (w_a * b + v_q) + b =
        (Q₂ * b + w_c * d) * (s_a * b + z_q) + q + (p + u_c) * t_a ∧
      (Q₃ * b + s_c * d) * (w_c * d + wbar_p) + b * u_c =
        (Q₂ * b + w_c * d) * (s_c * d + sbar_p) + q * u_c + p + u_c)) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have hq_pos : 0 < q := by
    have ⟨⟨hq_div, _⟩, _, _⟩ := floor_eq_div_even_and_odd_of_lt_Q₃ hQ₂ hQ₃ hα_lo hα_hi h_det3 hp_lt
    have h1 : Q₂ ≤ P₂ * p := le_trans hQ₂_le_P₂ (Nat.le_mul_of_pos_right P₂ hp_pos)
    have hq_ge : 1 ≤ P₂ * p / Q₂ := (Nat.le_div_iff_mul_le hQ₂).2 (by simpa using h1)
    change 0 < ⌊α * (p : ℝ)⌋₊
    omega
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  have h_wab : w_a * b = Q₂ * t_a + w_p := h_pr.1.2.1.1
  have h_sab : s_a * b = Q₃ * t_a + s_p := h_pr.1.2.1.2
  clear h_pr
  have h_du := floor_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hd_pos hq_fac
  have h_p_uc : p + u_c = d * p_c := Nat.add_sub_of_le h_du.2.1.1.1
  have h_wcd : w_c * d = P₂ * u_c + w_p := h_du.2.1.2.1.1
  have h_scd : s_c * d = P₃ * u_c + s_p := h_du.2.1.2.1.2
  clear h_du
  have h_comp := complementary_cofactor_coord_bridge_and_balance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_wbara : wbar_a * b + w_p = Q₂ * tbar_a := h_comp.1.1.1
  have h_sbara : sbar_a * b + s_p = Q₃ * tbar_a := h_comp.1.1.2
  have h_vcd : v_c * d + w_p = P₂ * r_c := h_comp.2.1.1.1
  have h_zcd : z_c * d + s_p = P₃ * r_c := h_comp.2.1.1.2
  clear h_comp
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_add : q + tbar_a = b * (q_a + 1) := h_jd.1.1.2.2.2
  have h_rc_add : d * k_c + r_c = p := h_jd.1.2.2.2.2
  clear h_jd
  have h_sh := shifted_cofactor_coord_bridge_and_additive_duality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_wbara_tbar1 : wbar_a * b = Q₂ * (tbar_a - 1) + wbar_p := h_sh.1.2.1.1
  have h_sbara_tbar1 : sbar_a * b = Q₃ * (tbar_a - 1) + sbar_p := h_sh.1.2.1.2
  have h_vcd_r1 : v_c * d = P₂ * (r_c - 1) + v_q := h_sh.2.1.2.1.1
  have h_zcd_r1 : z_c * d = P₃ * (r_c - 1) + z_q := h_sh.2.1.2.1.2
  clear h_sh
  have h_uni := unimodular_cofactor_remainder_vectors_and_cross_determinant_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_w : w_a * b + v_q = Q₂ * t_a + P₂ := h_uni.1.1.1
  have h_u1_s : s_a * b + z_q = Q₃ * t_a + P₃ := h_uni.1.1.2
  have h_u2_w : w_c * d + wbar_p = P₂ * u_c + Q₂ := h_uni.2.1.1.1
  have h_u2_s : s_c * d + sbar_p = P₃ * u_c + Q₃ := h_uni.2.1.1.2
  clear h_uni
  have h_unc := uncoupled_cofactor_vectors_and_midpoint_determinant_conservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_a1_detQ : (s_a * b + P₃ * d) * Q₂ = (w_a * b + P₂ * d) * Q₃ + p + d := h_unc.2.1.1.1.1
  have h_a1_detP : (s_a * b + P₃ * d) * P₂ = (w_a * b + P₂ * d) * P₃ + b * q_a := h_unc.2.1.1.1.2
  have h_a2_detQ : (wbar_a * b + P₂ * d) * Q₃ + d = (sbar_a * b + P₃ * d) * Q₂ + p :=
    h_unc.2.1.1.2.1
  have h_a2_detP : (wbar_a * b + P₂ * d) * P₃ = (sbar_a * b + P₃ * d) * P₂ + b * (q_a + 1) :=
    h_unc.2.1.1.2.2
  have h_b1_detQ : (Q₃ * b + s_c * d) * Q₂ = (Q₂ * b + w_c * d) * Q₃ + d * p_c :=
    h_unc.2.1.2.1.1
  have h_b1_detP : (Q₃ * b + s_c * d) * P₂ + b = (Q₂ * b + w_c * d) * P₃ + q :=
    h_unc.2.1.2.1.2
  have h_b2_detQ : (Q₂ * b + v_c * d) * Q₃ = (Q₃ * b + z_c * d) * Q₂ + d * k_c :=
    h_unc.2.1.2.2.1
  have h_b2_detP : (Q₂ * b + v_c * d) * P₃ = (Q₃ * b + z_c * d) * P₂ + q + b :=
    h_unc.2.1.2.2.2
  clear h_unc
  -- 1. Convergent & shifted-remainder decompositions of A₁, A₂, B₁, B₂
  have h_a1_cw : w_a * b + P₂ * d = Q₂ * t_a + P₂ * d + w_p := by linarith only [h_wab]
  have h_a1_cs : s_a * b + P₃ * d = Q₃ * t_a + P₃ * d + s_p := by linarith only [h_sab]
  have h_a1_uw : (w_a * b + P₂ * d) + v_q = (w_a * b + v_q) + P₂ * d := by ring
  have h_a1_us : (s_a * b + P₃ * d) + z_q = (s_a * b + z_q) + P₃ * d := by ring
  have h_a2_cw : (wbar_a * b + P₂ * d) + w_p = Q₂ * tbar_a + P₂ * d := by linarith only [h_wbara]
  have h_a2_cs : (sbar_a * b + P₃ * d) + s_p = Q₃ * tbar_a + P₃ * d := by linarith only [h_sbara]
  have h_a2_sw : wbar_a * b + P₂ * d = Q₂ * (tbar_a - 1) + P₂ * d + wbar_p := by
    linarith only [h_wbara_tbar1]
  have h_a2_ss : sbar_a * b + P₃ * d = Q₃ * (tbar_a - 1) + P₃ * d + sbar_p := by
    linarith only [h_sbara_tbar1]
  have h_b1_cw : Q₂ * b + w_c * d = Q₂ * b + P₂ * u_c + w_p := by linarith only [h_wcd]
  have h_b1_cs : Q₃ * b + s_c * d = Q₃ * b + P₃ * u_c + s_p := by linarith only [h_scd]
  have h_b1_uw : (Q₂ * b + w_c * d) + wbar_p = (w_c * d + wbar_p) + Q₂ * b := by ring
  have h_b1_us : (Q₃ * b + s_c * d) + sbar_p = (s_c * d + sbar_p) + Q₃ * b := by ring
  have h_b2_cw : (Q₂ * b + v_c * d) + w_p = Q₂ * b + P₂ * r_c := by linarith only [h_vcd]
  have h_b2_cs : (Q₃ * b + z_c * d) + s_p = Q₃ * b + P₃ * r_c := by linarith only [h_zcd]
  have h_b2_sw : Q₂ * b + v_c * d = Q₂ * b + P₂ * (r_c - 1) + v_q := by linarith only [h_vcd_r1]
  have h_b2_ss : Q₃ * b + z_c * d = Q₃ * b + P₃ * (r_c - 1) + z_q := by linarith only [h_zcd_r1]
  -- 2. Subtraction-free cross-determinants of A₁ and B₂ with {U₁, U₂}
  have h_a1_u1_1 : (s_a * b + P₃ * d) * (w_a * b + v_q) =
      (w_a * b + P₂ * d) * (s_a * b + z_q) + (p + d) * t_a + b * q_a := by
    calc (s_a * b + P₃ * d) * (w_a * b + v_q)
        = (s_a * b + P₃ * d) * (Q₂ * t_a + P₂) := by rw [h_u1_w]
      _ = ((s_a * b + P₃ * d) * Q₂) * t_a + (s_a * b + P₃ * d) * P₂ := by ring
      _ = ((w_a * b + P₂ * d) * Q₃ + p + d) * t_a +
            ((w_a * b + P₂ * d) * P₃ + b * q_a) := by rw [h_a1_detQ, h_a1_detP]
      _ = (w_a * b + P₂ * d) * (Q₃ * t_a + P₃) + (p + d) * t_a + b * q_a := by ring
      _ = (w_a * b + P₂ * d) * (s_a * b + z_q) + (p + d) * t_a + b * q_a := by rw [← h_u1_s]
  have h_a1_u1_2 : (s_a * b + P₃ * d) * (w_a * b + v_q) =
      (w_a * b + P₂ * d) * (s_a * b + z_q) + (p + d - 1) * t_a + q := by
    have h_pd_ge1 : 1 ≤ p + d := le_add_of_le_left hp_pos
    have h_pd_sub : p + d - 1 + 1 = p + d := Nat.sub_add_cancel h_pd_ge1
    have h1 : (p + d) * t_a + b * q_a = (p + d - 1) * t_a + (b * q_a + t_a) := by
      calc (p + d) * t_a + b * q_a
          = (p + d - 1 + 1) * t_a + b * q_a := by rw [h_pd_sub]
        _ = (p + d - 1) * t_a + (b * q_a + t_a) := by ring
    rw [h_a1_u1_1, add_assoc (_ * _), h1, h_bqa_ta, ← add_assoc]
  have h_a1_u1_lt : (w_a * b + P₂ * d) * (s_a * b + z_q) <
      (s_a * b + P₃ * d) * (w_a * b + v_q) := by
    have h1 : 0 ≤ (p + d - 1) * t_a := Nat.zero_le _
    linarith only [h_a1_u1_2, h1, hq_pos]
  have h_a1_u2 : (s_a * b + P₃ * d) * (w_c * d + wbar_p) =
      (w_a * b + P₂ * d) * (s_c * d + sbar_p) + p + d + b * q_a * u_c := by
    calc (s_a * b + P₃ * d) * (w_c * d + wbar_p)
        = (s_a * b + P₃ * d) * (P₂ * u_c + Q₂) := by rw [h_u2_w]
      _ = ((s_a * b + P₃ * d) * P₂) * u_c + (s_a * b + P₃ * d) * Q₂ := by ring
      _ = ((w_a * b + P₂ * d) * P₃ + b * q_a) * u_c +
            ((w_a * b + P₂ * d) * Q₃ + p + d) := by rw [h_a1_detP, h_a1_detQ]
      _ = (w_a * b + P₂ * d) * (P₃ * u_c + Q₃) + p + d + b * q_a * u_c := by ring
      _ = (w_a * b + P₂ * d) * (s_c * d + sbar_p) + p + d + b * q_a * u_c := by rw [← h_u2_s]
  have h_a1_u2_lt : (w_a * b + P₂ * d) * (s_c * d + sbar_p) <
      (s_a * b + P₃ * d) * (w_c * d + wbar_p) := by
    have h1 : 0 ≤ b * q_a * u_c := Nat.zero_le _
    linarith only [h_a1_u2, hp_pos, hd_pos, h1]
  have h_b2_u1 : (Q₂ * b + v_c * d) * (s_a * b + z_q) =
      (Q₃ * b + z_c * d) * (w_a * b + v_q) + q + b + d * k_c * t_a := by
    calc (Q₂ * b + v_c * d) * (s_a * b + z_q)
        = (Q₂ * b + v_c * d) * (Q₃ * t_a + P₃) := by rw [h_u1_s]
      _ = ((Q₂ * b + v_c * d) * Q₃) * t_a + (Q₂ * b + v_c * d) * P₃ := by ring
      _ = ((Q₃ * b + z_c * d) * Q₂ + d * k_c) * t_a +
            ((Q₃ * b + z_c * d) * P₂ + q + b) := by rw [h_b2_detQ, h_b2_detP]
      _ = (Q₃ * b + z_c * d) * (Q₂ * t_a + P₂) + q + b + d * k_c * t_a := by ring
      _ = (Q₃ * b + z_c * d) * (w_a * b + v_q) + q + b + d * k_c * t_a := by rw [← h_u1_w]
  have h_b2_u1_lt : (Q₃ * b + z_c * d) * (w_a * b + v_q) <
      (Q₂ * b + v_c * d) * (s_a * b + z_q) := by
    have h1 : 0 ≤ d * k_c * t_a := Nat.zero_le _
    linarith only [h_b2_u1, hq_pos, hb_pos, h1]
  have h_b2_u2_1 : (Q₂ * b + v_c * d) * (s_c * d + sbar_p) =
      (Q₃ * b + z_c * d) * (w_c * d + wbar_p) + d * k_c + (q + b) * u_c := by
    calc (Q₂ * b + v_c * d) * (s_c * d + sbar_p)
        = (Q₂ * b + v_c * d) * (P₃ * u_c + Q₃) := by rw [h_u2_s]
      _ = ((Q₂ * b + v_c * d) * P₃) * u_c + (Q₂ * b + v_c * d) * Q₃ := by ring
      _ = ((Q₃ * b + z_c * d) * P₂ + q + b) * u_c +
            ((Q₃ * b + z_c * d) * Q₂ + d * k_c) := by rw [h_b2_detP, h_b2_detQ]
      _ = (Q₃ * b + z_c * d) * (P₂ * u_c + Q₂) + d * k_c + (q + b) * u_c := by ring
      _ = (Q₃ * b + z_c * d) * (w_c * d + wbar_p) + d * k_c + (q + b) * u_c := by rw [← h_u2_w]
  have h_b2_u2_2 : (Q₂ * b + v_c * d) * (s_c * d + sbar_p) + r_c =
      (Q₃ * b + z_c * d) * (w_c * d + wbar_p) + p + (q + b) * u_c := by
    linarith only [h_b2_u2_1, h_rc_add]
  -- 3. Primal-dual mirror cross-determinants of A₂ and B₁ with {U₁, U₂}
  have h_a2_u1 : (wbar_a * b + P₂ * d) * (s_a * b + z_q) + d * t_a =
      (sbar_a * b + P₃ * d) * (w_a * b + v_q) + p * t_a + q + tbar_a := by
    calc (wbar_a * b + P₂ * d) * (s_a * b + z_q) + d * t_a
        = (wbar_a * b + P₂ * d) * (Q₃ * t_a + P₃) + d * t_a := by rw [h_u1_s]
      _ = ((wbar_a * b + P₂ * d) * Q₃ + d) * t_a + (wbar_a * b + P₂ * d) * P₃ := by ring
      _ = ((sbar_a * b + P₃ * d) * Q₂ + p) * t_a +
            ((sbar_a * b + P₃ * d) * P₂ + b * (q_a + 1)) := by rw [h_a2_detQ, h_a2_detP]
      _ = ((sbar_a * b + P₃ * d) * Q₂ + p) * t_a +
            ((sbar_a * b + P₃ * d) * P₂ + (q + tbar_a)) := by rw [← h_tbar_add]
      _ = (sbar_a * b + P₃ * d) * (Q₂ * t_a + P₂) + p * t_a + q + tbar_a := by ring
      _ = (sbar_a * b + P₃ * d) * (w_a * b + v_q) + p * t_a + q + tbar_a := by rw [← h_u1_w]
  have h_a2_u2 : (wbar_a * b + P₂ * d) * (s_c * d + sbar_p) + d =
      (sbar_a * b + P₃ * d) * (w_c * d + wbar_p) + p + (q + tbar_a) * u_c := by
    calc (wbar_a * b + P₂ * d) * (s_c * d + sbar_p) + d
        = (wbar_a * b + P₂ * d) * (P₃ * u_c + Q₃) + d := by rw [h_u2_s]
      _ = ((wbar_a * b + P₂ * d) * P₃) * u_c + ((wbar_a * b + P₂ * d) * Q₃ + d) := by ring
      _ = ((sbar_a * b + P₃ * d) * P₂ + b * (q_a + 1)) * u_c +
            ((sbar_a * b + P₃ * d) * Q₂ + p) := by rw [h_a2_detP, h_a2_detQ]
      _ = ((sbar_a * b + P₃ * d) * P₂ + (q + tbar_a)) * u_c +
            ((sbar_a * b + P₃ * d) * Q₂ + p) := by rw [← h_tbar_add]
      _ = (sbar_a * b + P₃ * d) * (P₂ * u_c + Q₂) + p + (q + tbar_a) * u_c := by ring
      _ = (sbar_a * b + P₃ * d) * (w_c * d + wbar_p) + p + (q + tbar_a) * u_c := by rw [← h_u2_w]
  have h_b1_u1 : (Q₃ * b + s_c * d) * (w_a * b + v_q) + b =
      (Q₂ * b + w_c * d) * (s_a * b + z_q) + q + (p + u_c) * t_a := by
    calc (Q₃ * b + s_c * d) * (w_a * b + v_q) + b
        = (Q₃ * b + s_c * d) * (Q₂ * t_a + P₂) + b := by rw [h_u1_w]
      _ = ((Q₃ * b + s_c * d) * Q₂) * t_a + ((Q₃ * b + s_c * d) * P₂ + b) := by ring
      _ = ((Q₂ * b + w_c * d) * Q₃ + d * p_c) * t_a +
            ((Q₂ * b + w_c * d) * P₃ + q) := by rw [h_b1_detQ, h_b1_detP]
      _ = ((Q₂ * b + w_c * d) * Q₃ + (p + u_c)) * t_a +
            ((Q₂ * b + w_c * d) * P₃ + q) := by rw [← h_p_uc]
      _ = (Q₂ * b + w_c * d) * (Q₃ * t_a + P₃) + q + (p + u_c) * t_a := by ring
      _ = (Q₂ * b + w_c * d) * (s_a * b + z_q) + q + (p + u_c) * t_a := by rw [← h_u1_s]
  have h_b1_u2 : (Q₃ * b + s_c * d) * (w_c * d + wbar_p) + b * u_c =
      (Q₂ * b + w_c * d) * (s_c * d + sbar_p) + q * u_c + p + u_c := by
    calc (Q₃ * b + s_c * d) * (w_c * d + wbar_p) + b * u_c
        = (Q₃ * b + s_c * d) * (P₂ * u_c + Q₂) + b * u_c := by rw [h_u2_w]
      _ = ((Q₃ * b + s_c * d) * P₂ + b) * u_c + (Q₃ * b + s_c * d) * Q₂ := by ring
      _ = ((Q₂ * b + w_c * d) * P₃ + q) * u_c +
            ((Q₂ * b + w_c * d) * Q₃ + d * p_c) := by rw [h_b1_detP, h_b1_detQ]
      _ = ((Q₂ * b + w_c * d) * P₃ + q) * u_c +
            ((Q₂ * b + w_c * d) * Q₃ + (p + u_c)) := by rw [← h_p_uc]
      _ = (Q₂ * b + w_c * d) * (P₃ * u_c + Q₃) + q * u_c + p + u_c := by ring
      _ = (Q₂ * b + w_c * d) * (s_c * d + sbar_p) + q * u_c + p + u_c := by rw [← h_u2_s]
  exact ⟨⟨⟨⟨⟨h_a1_cw, h_a1_cs⟩, ⟨h_a1_uw, h_a1_us⟩⟩, ⟨⟨h_a2_cw, h_a2_cs⟩, ⟨h_a2_sw, h_a2_ss⟩⟩⟩,
     ⟨⟨⟨h_b1_cw, h_b1_cs⟩, ⟨h_b1_uw, h_b1_us⟩⟩, ⟨⟨h_b2_cw, h_b2_cs⟩, ⟨h_b2_sw, h_b2_ss⟩⟩⟩⟩,
    ⟨⟨⟨h_a1_u1_1, h_a1_u1_2, h_a1_u1_lt⟩, ⟨h_a1_u2, h_a1_u2_lt⟩⟩,
     ⟨⟨h_b2_u1, h_b2_u1_lt⟩, ⟨h_b2_u2_1, h_b2_u2_2⟩⟩⟩,
    ⟨⟨h_a2_u1, h_a2_u2⟩, ⟨h_b1_u1, h_b1_u2⟩⟩⟩

/-- **Uncoupled-Parallelogram Vertex Cross-Determinant & Strict Slope Sandwich Theorem**:
    Under the hypotheses of `uncoupled_unimodular_decompositions_and_cross_determinants_of_lt_Q₃`,
    the uncoupled cofactor vectors $A_1, A_2, B_1, B_2$ and the coupled cofactor-sum parallelogram
    vertices $D_1, D_2, V_1, V_2$ satisfy:
    1. **Eight Vertex-Offset Decompositions**:
       $$A_1 = D_1 + (v_c d, z_c d) = V_1 + (w_c d, s_c d), \qquad
         A_2 = D_2 + (w_c d, s_c d) = V_2 + (v_c d, z_c d),$$
       $$B_1 = D_1 + (\bar{w}_a b, \bar{s}_a b) = V_2 + (w_a b, s_a b), \qquad
         B_2 = D_2 + (w_a b, s_a b) = V_1 + (\bar{w}_a b, \bar{s}_a b).$$
    2. **Subtraction-Free Cross-Determinants of $B_1$ with $\{U_1, U_2\}$ (via $b \le p \le q$)**:
       $$b \le p \wedge p \le q,$$
       $$(Q_3 b + s_c d)(w_a b + v_q) = (Q_2 b + w_c d)(s_a b + z_q) + (q - b) + (p + u_c) t_a,$$
       $$(Q_3 b + s_c d)(w_c d + \bar{w}_p) = (Q_2 b + w_c d)(s_c d + \bar{s}_p) + p + (q - b + 1) u_c.$$
    3. **Cross-Determinants and Strict Slope Separation of $A_1$ above $\{V_1, V_2\}$ and $B_2$ below $\{V_1, V_2\}$**:
       $$(s_a b + P_3 d)(w_a b + v_c d) = (w_a b + P_2 d)(s_a b + z_c d) + (p + d) t_a + b q_a r_c,$$
       $$(s_a b + P_3 d)(\bar{w}_a b + w_c d) = (w_a b + P_2 d)(\bar{s}_a b + s_c d) + (p + d) \bar{t}_a + b q_a u_c,$$
       $$(Q_2 b + v_c d)(s_a b + z_c d) = (Q_3 b + z_c d)(w_a b + v_c d) + (q + b) r_c + d k_c t_a,$$
       $$(Q_2 b + v_c d)(\bar{s}_a b + s_c d) = (Q_3 b + z_c d)(\bar{w}_a b + w_c d) + (q + b) u_c + d k_c \bar{t}_a.$$
    4. **Cross-Determinants and Strict Slope Sandwich between $\{D_1, D_2\}$ and $\{A_1, B_1, A_2, B_2\}$**:
       $$(s_a b + s_c d)(w_a b + P_2 d) = (w_a b + w_c d)(s_a b + P_3 d) + q d + (s_a v_c - w_a z_c)(b d),$$
       $$(s_a b + s_c d)(w_a b + P_2 d) + t_a r_c = (w_a b + w_c d)(s_a b + P_3 d) + p t_a + q (d + r_c),$$
       $$(s_a b + s_c d)(Q_2 b + w_c d) = (w_a b + w_c d)(Q_3 b + s_c d) + p b + (\bar{w}_a s_c - \bar{s}_a w_c)(b d)
         = (w_a b + w_c d)(Q_3 b + s_c d) + p (b + \bar{t}_a) + q u_c + \bar{t}_a u_c,$$
       $$(\bar{w}_a b + v_c d)(\bar{s}_a b + P_3 d) = (\bar{s}_a b + z_c d)(\bar{w}_a b + P_2 d) + q d + (\bar{w}_a s_c - \bar{s}_a w_c)(b d)
         = (\bar{s}_a b + z_c d)(\bar{w}_a b + P_2 d) + p \bar{t}_a + q (d + u_c) + \bar{t}_a u_c,$$
       $$(\bar{w}_a b + v_c d)(Q_3 b + z_c d) = (\bar{s}_a b + z_c d)(Q_2 b + v_c d) + p b + (s_a v_c - w_a z_c)(b d),$$
       $$(\bar{w}_a b + v_c d)(Q_3 b + z_c d) + t_a r_c = (\bar{s}_a b + z_c d)(Q_2 b + v_c d) + p (b + t_a) + q r_c.$$ -/
theorem uncoupled_parallelogram_vertex_cross_determinants_and_slope_sandwich_of_lt_Q₃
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
    -- 1. Eight vertex-offset decompositions
    ((((w_a * b + P₂ * d = (w_a * b + w_c * d) + v_c * d ∧
        s_a * b + P₃ * d = (s_a * b + s_c * d) + z_c * d) ∧
       (w_a * b + P₂ * d = (w_a * b + v_c * d) + w_c * d ∧
        s_a * b + P₃ * d = (s_a * b + z_c * d) + s_c * d)) ∧
      ((wbar_a * b + P₂ * d = (wbar_a * b + v_c * d) + w_c * d ∧
        sbar_a * b + P₃ * d = (sbar_a * b + z_c * d) + s_c * d) ∧
       (wbar_a * b + P₂ * d = (wbar_a * b + w_c * d) + v_c * d ∧
        sbar_a * b + P₃ * d = (sbar_a * b + s_c * d) + z_c * d))) ∧
     (((Q₂ * b + w_c * d = (w_a * b + w_c * d) + wbar_a * b ∧
        Q₃ * b + s_c * d = (s_a * b + s_c * d) + sbar_a * b) ∧
       (Q₂ * b + w_c * d = (wbar_a * b + w_c * d) + w_a * b ∧
        Q₃ * b + s_c * d = (sbar_a * b + s_c * d) + s_a * b)) ∧
      ((Q₂ * b + v_c * d = (wbar_a * b + v_c * d) + w_a * b ∧
        Q₃ * b + z_c * d = (sbar_a * b + z_c * d) + s_a * b) ∧
       (Q₂ * b + v_c * d = (w_a * b + v_c * d) + wbar_a * b ∧
        Q₃ * b + z_c * d = (s_a * b + z_c * d) + sbar_a * b)))) ∧
    -- 2. Subtraction-free cross-determinants of B₁ with {U₁, U₂} (via b ≤ p ≤ q)
    ((b ≤ p ∧ p ≤ q ∧ d ≤ q) ∧
     ((Q₃ * b + s_c * d) * (w_a * b + v_q) =
        (Q₂ * b + w_c * d) * (s_a * b + z_q) + (q - b) + (p + u_c) * t_a ∧
      (Q₂ * b + w_c * d) * (s_a * b + z_q) ≤ (Q₃ * b + s_c * d) * (w_a * b + v_q)) ∧
     ((Q₃ * b + s_c * d) * (w_c * d + wbar_p) =
        (Q₂ * b + w_c * d) * (s_c * d + sbar_p) + p + (q - b + 1) * u_c ∧
      (Q₂ * b + w_c * d) * (s_c * d + sbar_p) < (Q₃ * b + s_c * d) * (w_c * d + wbar_p))) ∧
    -- 3. Cross-determinants and slope separation of A₁ above {V₁, V₂} and B₂ below {V₁, V₂}
    ((((s_a * b + P₃ * d) * (w_a * b + v_c * d) =
         (w_a * b + P₂ * d) * (s_a * b + z_c * d) + (p + d) * t_a + b * q_a * r_c ∧
       (w_a * b + P₂ * d) * (s_a * b + z_c * d) < (s_a * b + P₃ * d) * (w_a * b + v_c * d)) ∧
      ((s_a * b + P₃ * d) * (wbar_a * b + w_c * d) =
         (w_a * b + P₂ * d) * (sbar_a * b + s_c * d) + (p + d) * tbar_a + b * q_a * u_c ∧
       (w_a * b + P₂ * d) * (sbar_a * b + s_c * d) < (s_a * b + P₃ * d) * (wbar_a * b + w_c * d))) ∧
     (((Q₂ * b + v_c * d) * (s_a * b + z_c * d) =
         (Q₃ * b + z_c * d) * (w_a * b + v_c * d) + (q + b) * r_c + d * k_c * t_a ∧
       (Q₃ * b + z_c * d) * (w_a * b + v_c * d) < (Q₂ * b + v_c * d) * (s_a * b + z_c * d)) ∧
      ((Q₂ * b + v_c * d) * (sbar_a * b + s_c * d) =
         (Q₃ * b + z_c * d) * (wbar_a * b + w_c * d) + (q + b) * u_c + d * k_c * tbar_a ∧
       (Q₃ * b + z_c * d) * (wbar_a * b + w_c * d) ≤ (Q₂ * b + v_c * d) * (sbar_a * b + s_c * d)))) ∧
    -- 4. Cross-determinants and strict slope sandwich between {D₁, D₂} and {A₁, B₁, A₂, B₂}
    ((((s_a * b + s_c * d) * (w_a * b + P₂ * d) =
         (w_a * b + w_c * d) * (s_a * b + P₃ * d) + q * d + (s_a * v_c - w_a * z_c) * (b * d) ∧
       (s_a * b + s_c * d) * (w_a * b + P₂ * d) + t_a * r_c =
         (w_a * b + w_c * d) * (s_a * b + P₃ * d) + p * t_a + q * (d + r_c) ∧
       (w_a * b + w_c * d) * (s_a * b + P₃ * d) < (s_a * b + s_c * d) * (w_a * b + P₂ * d)) ∧
      ((s_a * b + s_c * d) * (Q₂ * b + w_c * d) =
         (w_a * b + w_c * d) * (Q₃ * b + s_c * d) + p * b + (wbar_a * s_c - sbar_a * w_c) * (b * d) ∧
       (s_a * b + s_c * d) * (Q₂ * b + w_c * d) =
         (w_a * b + w_c * d) * (Q₃ * b + s_c * d) + p * (b + tbar_a) + q * u_c + tbar_a * u_c ∧
       (w_a * b + w_c * d) * (Q₃ * b + s_c * d) < (s_a * b + s_c * d) * (Q₂ * b + w_c * d))) ∧
     (((wbar_a * b + v_c * d) * (sbar_a * b + P₃ * d) =
         (sbar_a * b + z_c * d) * (wbar_a * b + P₂ * d) + q * d + (wbar_a * s_c - sbar_a * w_c) * (b * d) ∧
       (wbar_a * b + v_c * d) * (sbar_a * b + P₃ * d) =
         (sbar_a * b + z_c * d) * (wbar_a * b + P₂ * d) + p * tbar_a + q * (d + u_c) + tbar_a * u_c ∧
       (sbar_a * b + z_c * d) * (wbar_a * b + P₂ * d) < (wbar_a * b + v_c * d) * (sbar_a * b + P₃ * d)) ∧
      ((wbar_a * b + v_c * d) * (Q₃ * b + z_c * d) =
         (sbar_a * b + z_c * d) * (Q₂ * b + v_c * d) + p * b + (s_a * v_c - w_a * z_c) * (b * d) ∧
       (wbar_a * b + v_c * d) * (Q₃ * b + z_c * d) + t_a * r_c =
         (sbar_a * b + z_c * d) * (Q₂ * b + v_c * d) + p * (b + t_a) + q * r_c ∧
       (sbar_a * b + z_c * d) * (Q₂ * b + v_c * d) < (wbar_a * b + v_c * d) * (Q₃ * b + z_c * d)))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by nlinarith [h_det3, Nat.mul_pos hQ₃ hP₂]
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hp_fac; omega)
  have hb_le_p : b ≤ p := by
    rw [hp_fac]
    exact Nat.le_mul_of_pos_left b ha_pos
  obtain ⟨⟨hq_div, hq_P₃⟩, _, _⟩ :=
    floor_eq_div_even_and_odd_of_lt_Q₃ hQ₂ hQ₃ hα_lo hα_hi h_det3 hp_lt
  change q = (P₂ * p) / Q₂ at hq_div
  change q = (P₃ * p) / Q₃ at hq_P₃
  have hp_le_q : p ≤ q := by
    rw [hq_div]
    exact (Nat.le_div_iff_mul_le hQ₂).mpr (mul_comm Q₂ p ▸ Nat.mul_le_mul_right p hQ₂_le_P₂)
  have hb_le_q : b ≤ q := le_trans hb_le_p hp_le_q
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hp_le_q
  have hc_pos : 0 < c := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hq_fac; omega)
  have hd_le_q : d ≤ q := by
    rw [hq_fac]
    exact Nat.le_mul_of_pos_left d hc_pos
  have ha_lt_Q₃ : a < Q₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_right a hb_pos) (hp_fac ▸ hp_lt)
  have ha_ndvd : ¬ (Q₂ ∣ a) := fun hd => hp_ndvd (hp_fac ▸ dvd_mul_of_dvd_left hd b)
  have hq_lt_P₃ : q < P₃ := by
    rw [hq_P₃]
    exact (Nat.div_lt_iff_lt_mul hQ₃).mpr (Nat.mul_lt_mul_of_pos_left hp_lt hP₃)
  have hc_lt_P₃ : c < P₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_right c hd_pos) (hq_fac ▸ hq_lt_P₃)
  have hq_ndvd_P₂ : ¬ (P₂ ∣ q) := by
    obtain ⟨h_dvd_iff, _⟩ :=
      even_convergent_dvd_iff_dvd_floor_of_lt_Q₃ hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt
    exact fun hd => hp_ndvd (h_dvd_iff.mpr hd)
  have hc_ndvd_P₂ : ¬ (P₂ ∣ c) := fun hd => hq_ndvd_P₂ (hq_fac ▸ dvd_mul_of_dvd_left hd d)
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_ge : 1 ≤ tbar_a := h_jd.1.1.2.1
  have h_rc_ge : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_fl := primal_dual_floor_reciprocity_of_lt_Q₃_P₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 ha_pos ha_lt_Q₃ hc_lt_P₃ hc_ndvd_P₂
  have hs_a_Q₂ : s_a * Q₂ = w_a * Q₃ + a := h_fl.1.2.2.1.1
  have h_vcP₃ : v_c * P₃ = z_c * P₂ + c := h_fl.1.2.2.1.2.2.2
  have h_wz_le_sv : w_a * z_c ≤ s_a * v_c := le_of_lt h_fl.2.2.1.2.1.2
  clear h_fl
  have h_cl := primal_dual_ceiling_reciprocity_and_box_conservation_of_lt_Q₃_P₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 ha_lt_Q₃ ha_ndvd hc_lt_P₃ hc_ndvd_P₂
  have h_sw_lt_ws : sbar_a * w_c < wbar_a * s_c := h_cl.2.2.1.2.1.2.2
  clear h_cl
  have h_cd := cross_domain_factor_determinant_and_anti_diagonal_conservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_c1_bd : (s_a * v_c - w_a * z_c) * b * d + t_a * r_c = p * t_a + q * r_c :=
    h_cd.1.1.1.2.2.2
  have h_c2_bd : (wbar_a * s_c - sbar_a * w_c) * b * d = p * tbar_a + q * u_c + tbar_a * u_c :=
    h_cd.1.1.2.2.2.1
  clear h_cd
  have h_br := unimodular_and_cofactor_sum_determinant_bridge_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_v1_w : w_a * b + v_c * d = (w_a * b + v_q) + P₂ * (r_c - 1) := h_br.1.1.1
  have h_v1_s : s_a * b + z_c * d = (s_a * b + z_q) + P₃ * (r_c - 1) := h_br.1.1.2
  have h_v2_w : wbar_a * b + w_c * d = (w_c * d + wbar_p) + Q₂ * (tbar_a - 1) := h_br.1.2.1
  have h_v2_s : sbar_a * b + s_c * d = (s_c * d + sbar_p) + Q₃ * (tbar_a - 1) := h_br.1.2.2
  clear h_br
  have h_unc := uncoupled_cofactor_vectors_and_midpoint_determinant_conservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_a1_detQ : (s_a * b + P₃ * d) * Q₂ = (w_a * b + P₂ * d) * Q₃ + p + d := h_unc.2.1.1.1.1
  have h_a1_detP : (s_a * b + P₃ * d) * P₂ = (w_a * b + P₂ * d) * P₃ + b * q_a := h_unc.2.1.1.1.2
  have h_b2_detQ : (Q₂ * b + v_c * d) * Q₃ = (Q₃ * b + z_c * d) * Q₂ + d * k_c :=
    h_unc.2.1.2.2.1
  have h_b2_detP : (Q₂ * b + v_c * d) * P₃ = (Q₃ * b + z_c * d) * P₂ + q + b :=
    h_unc.2.1.2.2.2
  clear h_unc
  have h_uu := uncoupled_unimodular_decompositions_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_a1_u1 : (s_a * b + P₃ * d) * (w_a * b + v_q) =
      (w_a * b + P₂ * d) * (s_a * b + z_q) + (p + d) * t_a + b * q_a := h_uu.2.1.1.1.1
  have h_a1_u2 : (s_a * b + P₃ * d) * (w_c * d + wbar_p) =
      (w_a * b + P₂ * d) * (s_c * d + sbar_p) + p + d + b * q_a * u_c := h_uu.2.1.1.2.1
  have h_b2_u1 : (Q₂ * b + v_c * d) * (s_a * b + z_q) =
      (Q₃ * b + z_c * d) * (w_a * b + v_q) + q + b + d * k_c * t_a := h_uu.2.1.2.1.1
  have h_b2_u2 : (Q₂ * b + v_c * d) * (s_c * d + sbar_p) =
      (Q₃ * b + z_c * d) * (w_c * d + wbar_p) + d * k_c + (q + b) * u_c := h_uu.2.1.2.2.1
  have h_b1_u1_raw : (Q₃ * b + s_c * d) * (w_a * b + v_q) + b =
      (Q₂ * b + w_c * d) * (s_a * b + z_q) + q + (p + u_c) * t_a := h_uu.2.2.2.1
  have h_b1_u2_raw : (Q₃ * b + s_c * d) * (w_c * d + wbar_p) + b * u_c =
      (Q₂ * b + w_c * d) * (s_c * d + sbar_p) + q * u_c + p + u_c := h_uu.2.2.2.2
  clear h_uu
  have h_wa_wbar : w_a + wbar_a = Q₂ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₂).le
  have h_sa_sbar : s_a + sbar_a = Q₃ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₃).le
  have h_wc_vc : w_c + v_c = P₂ := Nat.sub_add_cancel (Nat.mod_lt _ hP₂).le
  have h_sc_zc : s_c + z_c = P₃ := Nat.sub_add_cancel (Nat.mod_lt _ hP₃).le
  have h_rc1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel h_rc_ge
  have h_tbar1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel h_tbar_ge
  have h_qb_sub : q - b + b = q := Nat.sub_add_cancel hb_le_q
  -- 1. Eight vertex-offset decompositions
  have h_vo1_w : w_a * b + P₂ * d = (w_a * b + w_c * d) + v_c * d := by
    rw [← h_wc_vc]; ring
  have h_vo1_s : s_a * b + P₃ * d = (s_a * b + s_c * d) + z_c * d := by
    rw [← h_sc_zc]; ring
  have h_vo2_w : w_a * b + P₂ * d = (w_a * b + v_c * d) + w_c * d := by
    rw [← h_wc_vc]; ring
  have h_vo2_s : s_a * b + P₃ * d = (s_a * b + z_c * d) + s_c * d := by
    rw [← h_sc_zc]; ring
  have h_vo3_w : wbar_a * b + P₂ * d = (wbar_a * b + v_c * d) + w_c * d := by
    rw [← h_wc_vc]; ring
  have h_vo3_s : sbar_a * b + P₃ * d = (sbar_a * b + z_c * d) + s_c * d := by
    rw [← h_sc_zc]; ring
  have h_vo4_w : wbar_a * b + P₂ * d = (wbar_a * b + w_c * d) + v_c * d := by
    rw [← h_wc_vc]; ring
  have h_vo4_s : sbar_a * b + P₃ * d = (sbar_a * b + s_c * d) + z_c * d := by
    rw [← h_sc_zc]; ring
  have h_vo5_w : Q₂ * b + w_c * d = (w_a * b + w_c * d) + wbar_a * b := by
    rw [← h_wa_wbar]; ring
  have h_vo5_s : Q₃ * b + s_c * d = (s_a * b + s_c * d) + sbar_a * b := by
    rw [← h_sa_sbar]; ring
  have h_vo6_w : Q₂ * b + w_c * d = (wbar_a * b + w_c * d) + w_a * b := by
    rw [← h_wa_wbar]; ring
  have h_vo6_s : Q₃ * b + s_c * d = (sbar_a * b + s_c * d) + s_a * b := by
    rw [← h_sa_sbar]; ring
  have h_vo7_w : Q₂ * b + v_c * d = (wbar_a * b + v_c * d) + w_a * b := by
    rw [← h_wa_wbar]; ring
  have h_vo7_s : Q₃ * b + z_c * d = (sbar_a * b + z_c * d) + s_a * b := by
    rw [← h_sa_sbar]; ring
  have h_vo8_w : Q₂ * b + v_c * d = (w_a * b + v_c * d) + wbar_a * b := by
    rw [← h_wa_wbar]; ring
  have h_vo8_s : Q₃ * b + z_c * d = (s_a * b + z_c * d) + sbar_a * b := by
    rw [← h_sa_sbar]; ring
  -- 2. Subtraction-free cross-determinants of B₁ with {U₁, U₂}
  have h_b1_u1_sf : (Q₃ * b + s_c * d) * (w_a * b + v_q) =
      (Q₂ * b + w_c * d) * (s_a * b + z_q) + (q - b) + (p + u_c) * t_a := by
    linarith only [h_b1_u1_raw, h_qb_sub]
  have h_b1_u1_le : (Q₂ * b + w_c * d) * (s_a * b + z_q) ≤
      (Q₃ * b + s_c * d) * (w_a * b + v_q) := by
    have h1 : 0 ≤ q - b := Nat.zero_le _
    have h2 : 0 ≤ (p + u_c) * t_a := Nat.zero_le _
    linarith only [h_b1_u1_sf, h1, h2]
  have h_b1_u2_sf : (Q₃ * b + s_c * d) * (w_c * d + wbar_p) =
      (Q₂ * b + w_c * d) * (s_c * d + sbar_p) + p + (q - b + 1) * u_c := by
    have h1 : (q - b + 1) * u_c + b * u_c = q * u_c + u_c := by
      calc (q - b + 1) * u_c + b * u_c
          = (q - b + b + 1) * u_c := by ring
        _ = (q + 1) * u_c := by rw [h_qb_sub]
        _ = q * u_c + u_c := by ring
    linarith only [h_b1_u2_raw, h1]
  have h_b1_u2_lt : (Q₂ * b + w_c * d) * (s_c * d + sbar_p) <
      (Q₃ * b + s_c * d) * (w_c * d + wbar_p) := by
    have h1 : 0 ≤ (q - b + 1) * u_c := Nat.zero_le _
    linarith only [h_b1_u2_sf, hp_pos, h1]
  -- 3. Cross-determinants of A₁ and B₂ with {V₁, V₂}
  have h_a1_v1 : (s_a * b + P₃ * d) * (w_a * b + v_c * d) =
      (w_a * b + P₂ * d) * (s_a * b + z_c * d) + (p + d) * t_a + b * q_a * r_c := by
    calc (s_a * b + P₃ * d) * (w_a * b + v_c * d)
        = (s_a * b + P₃ * d) * ((w_a * b + v_q) + P₂ * (r_c - 1)) := by rw [h_v1_w]
      _ = (s_a * b + P₃ * d) * (w_a * b + v_q) + ((s_a * b + P₃ * d) * P₂) * (r_c - 1) := by ring
      _ = ((w_a * b + P₂ * d) * (s_a * b + z_q) + (p + d) * t_a + b * q_a) +
            ((w_a * b + P₂ * d) * P₃ + b * q_a) * (r_c - 1) := by rw [h_a1_u1, h_a1_detP]
      _ = (w_a * b + P₂ * d) * ((s_a * b + z_q) + P₃ * (r_c - 1)) +
            (p + d) * t_a + b * q_a * (r_c - 1 + 1) := by ring
      _ = (w_a * b + P₂ * d) * (s_a * b + z_c * d) + (p + d) * t_a + b * q_a * r_c := by
        rw [← h_v1_s, h_rc1]
  have h_a1_v1_lt : (w_a * b + P₂ * d) * (s_a * b + z_c * d) <
      (s_a * b + P₃ * d) * (w_a * b + v_c * d) := by
    have h_rc_1 : b * q_a + (r_c - 1) * (b * q_a) = b * q_a * r_c := by
      calc b * q_a + (r_c - 1) * (b * q_a)
          = b * q_a * (r_c - 1 + 1) := by ring
        _ = b * q_a * r_c := by rw [h_rc1]
    have h_p_ta : t_a + (p + d - 1) * t_a = (p + d) * t_a := by
      have h_pd_ge1 : 1 ≤ p + d := le_add_of_le_left hp_pos
      calc t_a + (p + d - 1) * t_a
          = (p + d - 1 + 1) * t_a := by ring
        _ = (p + d) * t_a := by rw [Nat.sub_add_cancel h_pd_ge1]
    have h1 : 0 ≤ (r_c - 1) * (b * q_a) := Nat.zero_le _
    have h2 : 0 ≤ (p + d - 1) * t_a := Nat.zero_le _
    linarith only [h_a1_v1, h_bqa_ta, hq_pos, h_rc_1, h_p_ta, h1, h2]
  have h_a1_v2 : (s_a * b + P₃ * d) * (wbar_a * b + w_c * d) =
      (w_a * b + P₂ * d) * (sbar_a * b + s_c * d) + (p + d) * tbar_a + b * q_a * u_c := by
    calc (s_a * b + P₃ * d) * (wbar_a * b + w_c * d)
        = (s_a * b + P₃ * d) * ((w_c * d + wbar_p) + Q₂ * (tbar_a - 1)) := by rw [h_v2_w]
      _ = (s_a * b + P₃ * d) * (w_c * d + wbar_p) + ((s_a * b + P₃ * d) * Q₂) * (tbar_a - 1) := by
        ring
      _ = ((w_a * b + P₂ * d) * (s_c * d + sbar_p) + p + d + b * q_a * u_c) +
            ((w_a * b + P₂ * d) * Q₃ + p + d) * (tbar_a - 1) := by rw [h_a1_u2, h_a1_detQ]
      _ = (w_a * b + P₂ * d) * ((s_c * d + sbar_p) + Q₃ * (tbar_a - 1)) +
            (p + d) * (tbar_a - 1 + 1) + b * q_a * u_c := by ring
      _ = (w_a * b + P₂ * d) * (sbar_a * b + s_c * d) + (p + d) * tbar_a + b * q_a * u_c := by
        rw [← h_v2_s, h_tbar1]
  have h_a1_v2_lt : (w_a * b + P₂ * d) * (sbar_a * b + s_c * d) <
      (s_a * b + P₃ * d) * (wbar_a * b + w_c * d) := by
    have h1 : 0 < p + d := Nat.add_pos_left hp_pos d
    have h2 : 0 < tbar_a := by linarith only [h_tbar_ge]
    have h3 : 0 < (p + d) * tbar_a := Nat.mul_pos h1 h2
    have h4 : 0 ≤ b * q_a * u_c := Nat.zero_le _
    linarith only [h_a1_v2, h3, h4]
  have h_b2_v1 : (Q₂ * b + v_c * d) * (s_a * b + z_c * d) =
      (Q₃ * b + z_c * d) * (w_a * b + v_c * d) + (q + b) * r_c + d * k_c * t_a := by
    calc (Q₂ * b + v_c * d) * (s_a * b + z_c * d)
        = (Q₂ * b + v_c * d) * ((s_a * b + z_q) + P₃ * (r_c - 1)) := by rw [h_v1_s]
      _ = (Q₂ * b + v_c * d) * (s_a * b + z_q) + ((Q₂ * b + v_c * d) * P₃) * (r_c - 1) := by ring
      _ = ((Q₃ * b + z_c * d) * (w_a * b + v_q) + q + b + d * k_c * t_a) +
            ((Q₃ * b + z_c * d) * P₂ + q + b) * (r_c - 1) := by rw [h_b2_u1, h_b2_detP]
      _ = (Q₃ * b + z_c * d) * ((w_a * b + v_q) + P₂ * (r_c - 1)) +
            (q + b) * (r_c - 1 + 1) + d * k_c * t_a := by ring
      _ = (Q₃ * b + z_c * d) * (w_a * b + v_c * d) + (q + b) * r_c + d * k_c * t_a := by
        rw [← h_v1_w, h_rc1]
  have h_b2_v1_lt : (Q₃ * b + z_c * d) * (w_a * b + v_c * d) <
      (Q₂ * b + v_c * d) * (s_a * b + z_c * d) := by
    have h1 : 0 < q + b := Nat.add_pos_left hq_pos b
    have h2 : 0 < r_c := by linarith only [h_rc_ge]
    have h3 : 0 < (q + b) * r_c := Nat.mul_pos h1 h2
    have h4 : 0 ≤ d * k_c * t_a := Nat.zero_le _
    linarith only [h_b2_v1, h3, h4]
  have h_b2_v2 : (Q₂ * b + v_c * d) * (sbar_a * b + s_c * d) =
      (Q₃ * b + z_c * d) * (wbar_a * b + w_c * d) + (q + b) * u_c + d * k_c * tbar_a := by
    calc (Q₂ * b + v_c * d) * (sbar_a * b + s_c * d)
        = (Q₂ * b + v_c * d) * ((s_c * d + sbar_p) + Q₃ * (tbar_a - 1)) := by rw [h_v2_s]
      _ = (Q₂ * b + v_c * d) * (s_c * d + sbar_p) + ((Q₂ * b + v_c * d) * Q₃) * (tbar_a - 1) := by
        ring
      _ = ((Q₃ * b + z_c * d) * (w_c * d + wbar_p) + d * k_c + (q + b) * u_c) +
            ((Q₃ * b + z_c * d) * Q₂ + d * k_c) * (tbar_a - 1) := by rw [h_b2_u2, h_b2_detQ]
      _ = (Q₃ * b + z_c * d) * ((w_c * d + wbar_p) + Q₂ * (tbar_a - 1)) +
            (q + b) * u_c + d * k_c * (tbar_a - 1 + 1) := by ring
      _ = (Q₃ * b + z_c * d) * (wbar_a * b + w_c * d) + (q + b) * u_c + d * k_c * tbar_a := by
        rw [← h_v2_w, h_tbar1]
  have h_b2_v2_le : (Q₃ * b + z_c * d) * (wbar_a * b + w_c * d) ≤
      (Q₂ * b + v_c * d) * (sbar_a * b + s_c * d) := by
    have h1 : 0 ≤ (q + b) * u_c := Nat.zero_le _
    have h2 : 0 ≤ d * k_c * tbar_a := Nat.zero_le _
    linarith only [h_b2_v2, h1, h2]
  -- 4. Cross-determinants and strict slope sandwich between {D₁, D₂} and {A₁, B₁, A₂, B₂}
  have h_sa_wbara : s_a * wbar_a = w_a * sbar_a + a := by
    have h1 : s_a * (w_a + wbar_a) = s_a * Q₂ := by rw [h_wa_wbar]
    have h2 : w_a * (s_a + sbar_a) = w_a * Q₃ := by rw [h_sa_sbar]
    have h3 : s_a * (w_a + wbar_a) = s_a * w_a + s_a * wbar_a := by ring
    have h4 : w_a * (s_a + sbar_a) = s_a * w_a + w_a * sbar_a := by ring
    linarith only [hs_a_Q₂, h1, h2, h3, h4]
  have h_sc_vc : s_c * v_c = w_c * z_c + c := by
    have h1 : v_c * (s_c + z_c) = v_c * P₃ := by rw [h_sc_zc]
    have h2 : z_c * (w_c + v_c) = z_c * P₂ := by rw [h_wc_vc]
    have h3 : v_c * (s_c + z_c) = s_c * v_c + v_c * z_c := by ring
    have h4 : z_c * (w_c + v_c) = w_c * z_c + v_c * z_c := by ring
    linarith only [h_vcP₃, h1, h2, h3, h4]
  have h_pb : a * (b * b) = p * b := by rw [← mul_assoc, ← hp_fac]
  have h_qd : c * (d * d) = q * d := by rw [← mul_assoc, ← hq_fac]
  have h_sv_sub : s_a * v_c - w_a * z_c + w_a * z_c = s_a * v_c := Nat.sub_add_cancel h_wz_le_sv
  have h_ws_sub : wbar_a * s_c - sbar_a * w_c + sbar_a * w_c = wbar_a * s_c :=
    Nat.sub_add_cancel (le_of_lt h_sw_lt_ws)
  have h_d1_a1_1 : (s_a * b + s_c * d) * (w_a * b + P₂ * d) =
      (w_a * b + w_c * d) * (s_a * b + P₃ * d) + q * d + (s_a * v_c - w_a * z_c) * (b * d) := by
    have h1 : (s_a * b + s_c * d) * (w_a * b + P₂ * d) =
        (s_a * b + s_c * d) * (w_a * b + w_c * d) + (s_a * v_c) * (b * d) + (s_c * v_c) * (d * d) := by
      rw [h_vo1_w]; ring
    have h2 : (w_a * b + w_c * d) * (s_a * b + P₃ * d) =
        (s_a * b + s_c * d) * (w_a * b + w_c * d) + (w_a * z_c) * (b * d) + (w_c * z_c) * (d * d) := by
      rw [h_vo1_s]; ring
    have h_dd : (s_c * v_c) * (d * d) = (w_c * z_c) * (d * d) + q * d := by
      calc (s_c * v_c) * (d * d) = (w_c * z_c + c) * (d * d) := by rw [h_sc_vc]
        _ = (w_c * z_c) * (d * d) + c * (d * d) := by ring
        _ = (w_c * z_c) * (d * d) + q * d := by rw [h_qd]
    have h_bd : (s_a * v_c) * (b * d) =
        (w_a * z_c) * (b * d) + (s_a * v_c - w_a * z_c) * (b * d) := by
      calc (s_a * v_c) * (b * d) = (s_a * v_c - w_a * z_c + w_a * z_c) * (b * d) := by rw [h_sv_sub]
        _ = (w_a * z_c) * (b * d) + (s_a * v_c - w_a * z_c) * (b * d) := by ring
    linarith only [h1, h2, h_dd, h_bd]
  have h_d1_a1_2 : (s_a * b + s_c * d) * (w_a * b + P₂ * d) + t_a * r_c =
      (w_a * b + w_c * d) * (s_a * b + P₃ * d) + p * t_a + q * (d + r_c) := by
    have h1 : (s_a * v_c - w_a * z_c) * (b * d) = (s_a * v_c - w_a * z_c) * b * d := by ring
    have h2 : q * (d + r_c) = q * d + q * r_c := by ring
    linarith only [h_d1_a1_1, h_c1_bd, h1, h2]
  have h_d1_a1_lt : (w_a * b + w_c * d) * (s_a * b + P₃ * d) <
      (s_a * b + s_c * d) * (w_a * b + P₂ * d) := by
    have h1 : 0 < q * d := Nat.mul_pos hq_pos hd_pos
    have h2 : 0 ≤ (s_a * v_c - w_a * z_c) * (b * d) := Nat.zero_le _
    linarith only [h_d1_a1_1, h1, h2]
  have h_d1_b1_1 : (s_a * b + s_c * d) * (Q₂ * b + w_c * d) =
      (w_a * b + w_c * d) * (Q₃ * b + s_c * d) + p * b + (wbar_a * s_c - sbar_a * w_c) * (b * d) := by
    have h1 : (s_a * b + s_c * d) * (Q₂ * b + w_c * d) =
        (s_a * b + s_c * d) * (w_a * b + w_c * d) + (s_a * wbar_a) * (b * b) + (wbar_a * s_c) * (b * d) := by
      rw [h_vo5_w]; ring
    have h2 : (w_a * b + w_c * d) * (Q₃ * b + s_c * d) =
        (s_a * b + s_c * d) * (w_a * b + w_c * d) + (w_a * sbar_a) * (b * b) + (sbar_a * w_c) * (b * d) := by
      rw [h_vo5_s]; ring
    have h_bb : (s_a * wbar_a) * (b * b) = (w_a * sbar_a) * (b * b) + p * b := by
      calc (s_a * wbar_a) * (b * b) = (w_a * sbar_a + a) * (b * b) := by rw [h_sa_wbara]
        _ = (w_a * sbar_a) * (b * b) + a * (b * b) := by ring
        _ = (w_a * sbar_a) * (b * b) + p * b := by rw [h_pb]
    have h_bd : (wbar_a * s_c) * (b * d) =
        (sbar_a * w_c) * (b * d) + (wbar_a * s_c - sbar_a * w_c) * (b * d) := by
      calc (wbar_a * s_c) * (b * d) =
          (wbar_a * s_c - sbar_a * w_c + sbar_a * w_c) * (b * d) := by rw [h_ws_sub]
        _ = (sbar_a * w_c) * (b * d) + (wbar_a * s_c - sbar_a * w_c) * (b * d) := by ring
    linarith only [h1, h2, h_bb, h_bd]
  have h_d1_b1_2 : (s_a * b + s_c * d) * (Q₂ * b + w_c * d) =
      (w_a * b + w_c * d) * (Q₃ * b + s_c * d) + p * (b + tbar_a) + q * u_c + tbar_a * u_c := by
    have h1 : (wbar_a * s_c - sbar_a * w_c) * (b * d) = (wbar_a * s_c - sbar_a * w_c) * b * d := by
      ring
    have h2 : p * (b + tbar_a) = p * b + p * tbar_a := by ring
    linarith only [h_d1_b1_1, h_c2_bd, h1, h2]
  have h_d1_b1_lt : (w_a * b + w_c * d) * (Q₃ * b + s_c * d) <
      (s_a * b + s_c * d) * (Q₂ * b + w_c * d) := by
    have h1 : 0 < p * b := Nat.mul_pos hp_pos hb_pos
    have h2 : 0 ≤ (wbar_a * s_c - sbar_a * w_c) * (b * d) := Nat.zero_le _
    linarith only [h_d1_b1_1, h1, h2]
  have h_d2_a2_1 : (wbar_a * b + v_c * d) * (sbar_a * b + P₃ * d) =
      (sbar_a * b + z_c * d) * (wbar_a * b + P₂ * d) + q * d + (wbar_a * s_c - sbar_a * w_c) * (b * d) := by
    have h1 : (wbar_a * b + v_c * d) * (sbar_a * b + P₃ * d) =
        (wbar_a * b + v_c * d) * (sbar_a * b + z_c * d) + (wbar_a * s_c) * (b * d) + (s_c * v_c) * (d * d) := by
      rw [h_vo3_s]; ring
    have h2 : (sbar_a * b + z_c * d) * (wbar_a * b + P₂ * d) =
        (wbar_a * b + v_c * d) * (sbar_a * b + z_c * d) + (sbar_a * w_c) * (b * d) + (w_c * z_c) * (d * d) := by
      rw [h_vo3_w]; ring
    have h_dd : (s_c * v_c) * (d * d) = (w_c * z_c) * (d * d) + q * d := by
      calc (s_c * v_c) * (d * d) = (w_c * z_c + c) * (d * d) := by rw [h_sc_vc]
        _ = (w_c * z_c) * (d * d) + c * (d * d) := by ring
        _ = (w_c * z_c) * (d * d) + q * d := by rw [h_qd]
    have h_bd : (wbar_a * s_c) * (b * d) =
        (sbar_a * w_c) * (b * d) + (wbar_a * s_c - sbar_a * w_c) * (b * d) := by
      calc (wbar_a * s_c) * (b * d) =
          (wbar_a * s_c - sbar_a * w_c + sbar_a * w_c) * (b * d) := by rw [h_ws_sub]
        _ = (sbar_a * w_c) * (b * d) + (wbar_a * s_c - sbar_a * w_c) * (b * d) := by ring
    linarith only [h1, h2, h_dd, h_bd]
  have h_d2_a2_2 : (wbar_a * b + v_c * d) * (sbar_a * b + P₃ * d) =
      (sbar_a * b + z_c * d) * (wbar_a * b + P₂ * d) + p * tbar_a + q * (d + u_c) + tbar_a * u_c := by
    have h1 : (wbar_a * s_c - sbar_a * w_c) * (b * d) = (wbar_a * s_c - sbar_a * w_c) * b * d := by
      ring
    have h2 : q * (d + u_c) = q * d + q * u_c := by ring
    linarith only [h_d2_a2_1, h_c2_bd, h1, h2]
  have h_d2_a2_lt : (sbar_a * b + z_c * d) * (wbar_a * b + P₂ * d) <
      (wbar_a * b + v_c * d) * (sbar_a * b + P₃ * d) := by
    have h1 : 0 < q * d := Nat.mul_pos hq_pos hd_pos
    have h2 : 0 ≤ (wbar_a * s_c - sbar_a * w_c) * (b * d) := Nat.zero_le _
    linarith only [h_d2_a2_1, h1, h2]
  have h_d2_b2_1 : (wbar_a * b + v_c * d) * (Q₃ * b + z_c * d) =
      (sbar_a * b + z_c * d) * (Q₂ * b + v_c * d) + p * b + (s_a * v_c - w_a * z_c) * (b * d) := by
    have h1 : (wbar_a * b + v_c * d) * (Q₃ * b + z_c * d) =
        (wbar_a * b + v_c * d) * (sbar_a * b + z_c * d) + (s_a * wbar_a) * (b * b) + (s_a * v_c) * (b * d) := by
      rw [h_vo7_s]; ring
    have h2 : (sbar_a * b + z_c * d) * (Q₂ * b + v_c * d) =
        (wbar_a * b + v_c * d) * (sbar_a * b + z_c * d) + (w_a * sbar_a) * (b * b) + (w_a * z_c) * (b * d) := by
      rw [h_vo7_w]; ring
    have h_bb : (s_a * wbar_a) * (b * b) = (w_a * sbar_a) * (b * b) + p * b := by
      calc (s_a * wbar_a) * (b * b) = (w_a * sbar_a + a) * (b * b) := by rw [h_sa_wbara]
        _ = (w_a * sbar_a) * (b * b) + a * (b * b) := by ring
        _ = (w_a * sbar_a) * (b * b) + p * b := by rw [h_pb]
    have h_bd : (s_a * v_c) * (b * d) =
        (w_a * z_c) * (b * d) + (s_a * v_c - w_a * z_c) * (b * d) := by
      calc (s_a * v_c) * (b * d) = (s_a * v_c - w_a * z_c + w_a * z_c) * (b * d) := by rw [h_sv_sub]
        _ = (w_a * z_c) * (b * d) + (s_a * v_c - w_a * z_c) * (b * d) := by ring
    linarith only [h1, h2, h_bb, h_bd]
  have h_d2_b2_2 : (wbar_a * b + v_c * d) * (Q₃ * b + z_c * d) + t_a * r_c =
      (sbar_a * b + z_c * d) * (Q₂ * b + v_c * d) + p * (b + t_a) + q * r_c := by
    have h1 : (s_a * v_c - w_a * z_c) * (b * d) = (s_a * v_c - w_a * z_c) * b * d := by ring
    have h2 : p * (b + t_a) = p * b + p * t_a := by ring
    linarith only [h_d2_b2_1, h_c1_bd, h1, h2]
  have h_d2_b2_lt : (sbar_a * b + z_c * d) * (Q₂ * b + v_c * d) <
      (wbar_a * b + v_c * d) * (Q₃ * b + z_c * d) := by
    have h1 : 0 < p * b := Nat.mul_pos hp_pos hb_pos
    have h2 : 0 ≤ (s_a * v_c - w_a * z_c) * (b * d) := Nat.zero_le _
    linarith only [h_d2_b2_1, h1, h2]
  exact ⟨⟨⟨⟨⟨h_vo1_w, h_vo1_s⟩, ⟨h_vo2_w, h_vo2_s⟩⟩, ⟨⟨h_vo3_w, h_vo3_s⟩, ⟨h_vo4_w, h_vo4_s⟩⟩⟩,
     ⟨⟨⟨h_vo5_w, h_vo5_s⟩, ⟨h_vo6_w, h_vo6_s⟩⟩, ⟨⟨h_vo7_w, h_vo7_s⟩, ⟨h_vo8_w, h_vo8_s⟩⟩⟩⟩,
    ⟨⟨hb_le_p, hp_le_q, hd_le_q⟩, ⟨h_b1_u1_sf, h_b1_u1_le⟩, ⟨h_b1_u2_sf, h_b1_u2_lt⟩⟩,
    ⟨⟨⟨h_a1_v1, h_a1_v1_lt⟩, ⟨h_a1_v2, h_a1_v2_lt⟩⟩,
     ⟨⟨h_b2_v1, h_b2_v1_lt⟩, ⟨h_b2_v2, h_b2_v2_le⟩⟩⟩,
    ⟨⟨⟨h_d1_a1_1, h_d1_a1_2, h_d1_a1_lt⟩, ⟨h_d1_b1_1, h_d1_b1_2, h_d1_b1_lt⟩⟩,
     ⟨⟨h_d2_a2_1, h_d2_a2_2, h_d2_a2_lt⟩, ⟨h_d2_b2_1, h_d2_b2_2, h_d2_b2_lt⟩⟩⟩⟩

/-- **Complementary Uncoupled-Parallelogram Cross-Determinants & Collinearity Rigidity Theorem**:
    Under the hypotheses of `uncoupled_parallelogram_vertex_cross_determinants_and_slope_sandwich_of_lt_Q₃`,
    the uncoupled cofactor vectors $A_1, A_2, B_1, B_2$ and the coupled cofactor-sum parallelogram
    vertices $D_1, D_2, V_1, V_2$ satisfy:
    1. **Cross-Determinants of $A_2$ and $B_1$ with $\{V_1, V_2\}$**:
       $$(\bar{w}_a b + P_2 d)(s_a b + z_c d) + d t_a =
         (\bar{s}_a b + P_3 d)(w_a b + v_c d) + p t_a + (q + \bar{t}_a) r_c,$$
       $$(\bar{w}_a b + P_2 d)(\bar{s}_a b + s_c d) + d \bar{t}_a =
         (\bar{s}_a b + P_3 d)(\bar{w}_a b + w_c d) + p \bar{t}_a + (q + \bar{t}_a) u_c,$$
       $$(Q_3 b + s_c d)(w_a b + v_c d) =
         (Q_2 b + w_c d)(s_a b + z_c d) + (q - b) r_c + (p + u_c) t_a,$$
       $$(Q_3 b + s_c d)(\bar{w}_a b + w_c d) =
         (Q_2 b + w_c d)(\bar{s}_a b + s_c d) + (q - b) u_c + (p + u_c) \bar{t}_a.$$
    2. **Opposite-Corner Cross-Determinants $(A_1, D_2), (A_2, D_1), (B_1, D_2), (B_2, D_1)$**:
       $$(s_a b + P_3 d)(\bar{w}_a b + v_c d) =
         (w_a b + P_2 d)(\bar{s}_a b + z_c d) + p b + q d + \big(q_a + 1 + (s_a v_c - w_a z_c)\big)(b d),$$
       $$(s_a b + s_c d)(\bar{w}_a b + P_2 d) =
         (w_a b + w_c d)(\bar{s}_a b + P_3 d) + p b + q d + \big(q_a + (\bar{w}_a s_c - \bar{s}_a w_c)\big)(b d),$$
       $$(Q_3 b + s_c d)(\bar{w}_a b + v_c d) =
         (Q_2 b + w_c d)(\bar{s}_a b + z_c d) + p b + q d + \big(k_c + (\bar{w}_a s_c - \bar{s}_a w_c)\big)(b d),$$
       $$(s_a b + s_c d)(Q_2 b + v_c d) =
         (w_a b + w_c d)(Q_3 b + z_c d) + p b + q d + \big(p_c + (s_a v_c - w_a z_c)\big)(b d).$$
    3. **Exact Collinearity Equivalences for $(B_1, U_1)$, $(B_1, V_1)$, and $(B_2, V_2)$**:
       $$(Q_3 b + s_c d)(w_a b + v_q) = (Q_2 b + w_c d)(s_a b + z_q) \iff b = q,$$
       $$(Q_3 b + s_c d)(w_a b + v_c d) = (Q_2 b + w_c d)(s_a b + z_c d) \iff b = q,$$
       $$(Q_2 b + v_c d)(\bar{s}_a b + s_c d) = (Q_3 b + z_c d)(\bar{w}_a b + w_c d) \iff d = p.$$ -/
theorem complementary_uncoupled_parallelogram_determinants_and_collinearity_of_lt_Q₃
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
    let v_q := (Q₂ * q) % P₂
    let z_c := (Q₃ * c) % P₃
    let z_q := (Q₃ * q) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    let u_c := d * p_c - p
    let r_c := p - d * k_c
    q = c * d →
    -- 1. Cross-determinants of A₂ and B₁ with {V₁, V₂}
    (((wbar_a * b + P₂ * d) * (s_a * b + z_c * d) + d * t_a =
        (sbar_a * b + P₃ * d) * (w_a * b + v_c * d) + p * t_a + (q + tbar_a) * r_c ∧
      (wbar_a * b + P₂ * d) * (sbar_a * b + s_c * d) + d * tbar_a =
        (sbar_a * b + P₃ * d) * (wbar_a * b + w_c * d) + p * tbar_a + (q + tbar_a) * u_c) ∧
     (((Q₃ * b + s_c * d) * (w_a * b + v_c * d) =
         (Q₂ * b + w_c * d) * (s_a * b + z_c * d) + (q - b) * r_c + (p + u_c) * t_a ∧
       (Q₂ * b + w_c * d) * (s_a * b + z_c * d) ≤ (Q₃ * b + s_c * d) * (w_a * b + v_c * d)) ∧
      ((Q₃ * b + s_c * d) * (wbar_a * b + w_c * d) =
         (Q₂ * b + w_c * d) * (sbar_a * b + s_c * d) + (q - b) * u_c + (p + u_c) * tbar_a ∧
       (Q₂ * b + w_c * d) * (sbar_a * b + s_c * d) < (Q₃ * b + s_c * d) * (wbar_a * b + w_c * d)))) ∧
    -- 2. Opposite-corner cross-determinants (A₁, D₂), (A₂, D₁), (B₁, D₂), (B₂, D₁)
    ((((s_a * b + P₃ * d) * (wbar_a * b + v_c * d) =
         (w_a * b + P₂ * d) * (sbar_a * b + z_c * d) +
           p * b + q * d + (q_a + 1 + (s_a * v_c - w_a * z_c)) * (b * d) ∧
       (w_a * b + P₂ * d) * (sbar_a * b + z_c * d) <
         (s_a * b + P₃ * d) * (wbar_a * b + v_c * d)) ∧
      ((s_a * b + s_c * d) * (wbar_a * b + P₂ * d) =
         (w_a * b + w_c * d) * (sbar_a * b + P₃ * d) +
           p * b + q * d + (q_a + (wbar_a * s_c - sbar_a * w_c)) * (b * d) ∧
       (w_a * b + w_c * d) * (sbar_a * b + P₃ * d) <
         (s_a * b + s_c * d) * (wbar_a * b + P₂ * d))) ∧
     (((Q₃ * b + s_c * d) * (wbar_a * b + v_c * d) =
         (Q₂ * b + w_c * d) * (sbar_a * b + z_c * d) +
           p * b + q * d + (k_c + (wbar_a * s_c - sbar_a * w_c)) * (b * d) ∧
       (Q₂ * b + w_c * d) * (sbar_a * b + z_c * d) <
         (Q₃ * b + s_c * d) * (wbar_a * b + v_c * d)) ∧
      ((s_a * b + s_c * d) * (Q₂ * b + v_c * d) =
         (w_a * b + w_c * d) * (Q₃ * b + z_c * d) +
           p * b + q * d + (p_c + (s_a * v_c - w_a * z_c)) * (b * d) ∧
       (w_a * b + w_c * d) * (Q₃ * b + z_c * d) <
         (s_a * b + s_c * d) * (Q₂ * b + v_c * d)))) ∧
    -- 3. Exact collinearity equivalences for (B₁, U₁), (B₁, V₁), and (B₂, V₂)
    (((Q₃ * b + s_c * d) * (w_a * b + v_q) = (Q₂ * b + w_c * d) * (s_a * b + z_q) ↔ b = q) ∧
     ((Q₃ * b + s_c * d) * (w_a * b + v_c * d) = (Q₂ * b + w_c * d) * (s_a * b + z_c * d) ↔ b = q) ∧
     ((Q₂ * b + v_c * d) * (sbar_a * b + s_c * d) = (Q₃ * b + z_c * d) * (wbar_a * b + w_c * d) ↔ d = p)) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  let w_p := (P₂ * p) % Q₂
  let s_p := (P₃ * p) % Q₃
  let wbar_p := Q₂ - w_p
  let sbar_p := Q₃ - s_p
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  have h_dvd_q_iff : b ∣ q ↔ b * q_a = q := h_pr.2.1.1
  clear h_pr
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_ge : 1 ≤ tbar_a := h_jd.1.1.2.1
  have h_tbar_add : q + tbar_a = b * (q_a + 1) := h_jd.1.1.2.2.2
  have h_rc_uc : r_c + u_c = d := h_jd.1.2.1
  have h_rc_ge : 1 ≤ r_c := h_jd.1.2.2.1
  have h_rc_add : d * k_c + r_c = p := h_jd.1.2.2.2.2
  clear h_jd
  have h_br := unimodular_and_cofactor_sum_determinant_bridge_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_v1_w : w_a * b + v_c * d = (w_a * b + v_q) + P₂ * (r_c - 1) := h_br.1.1.1
  have h_v1_s : s_a * b + z_c * d = (s_a * b + z_q) + P₃ * (r_c - 1) := h_br.1.1.2
  have h_v2_w : wbar_a * b + w_c * d = (w_c * d + wbar_p) + Q₂ * (tbar_a - 1) := h_br.1.2.1
  have h_v2_s : sbar_a * b + s_c * d = (s_c * d + sbar_p) + Q₃ * (tbar_a - 1) := h_br.1.2.2
  clear h_br
  have h_diag := diagonal_cofactor_sum_vectors_and_determinant_conservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sum_w : (w_a * b + w_c * d) + (wbar_a * b + v_c * d) = Q₂ * b + P₂ * d := h_diag.1.2.2.2.1
  have h_sum_s : (s_a * b + s_c * d) + (sbar_a * b + z_c * d) = Q₃ * b + P₃ * d := h_diag.1.2.2.2.2
  clear h_diag
  have h_unc := uncoupled_cofactor_vectors_and_midpoint_determinant_conservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_a2_detQ : (wbar_a * b + P₂ * d) * Q₃ + d = (sbar_a * b + P₃ * d) * Q₂ + p :=
    h_unc.2.1.1.2.1
  have h_a2_detP : (wbar_a * b + P₂ * d) * P₃ = (sbar_a * b + P₃ * d) * P₂ + b * (q_a + 1) :=
    h_unc.2.1.1.2.2
  have h_b1_detQ : (Q₃ * b + s_c * d) * Q₂ = (Q₂ * b + w_c * d) * Q₃ + d * p_c :=
    h_unc.2.1.2.1.1
  have h_b1_detP : (Q₃ * b + s_c * d) * P₂ + b = (Q₂ * b + w_c * d) * P₃ + q :=
    h_unc.2.1.2.1.2
  have h_a1_m1 : (s_a * b + P₃ * d) * (Q₂ * b + P₂ * d) =
      (w_a * b + P₂ * d) * (Q₃ * b + P₃ * d) + p * b + (q_a + 1) * (b * d) := h_unc.2.2.2.1.1.1
  have h_a2_m1 : (wbar_a * b + P₂ * d) * (Q₃ * b + P₃ * d) =
      (sbar_a * b + P₃ * d) * (Q₂ * b + P₂ * d) + p * b + q_a * (b * d) := h_unc.2.2.2.1.2.1
  have h_b1_m1 : (Q₃ * b + s_c * d) * (Q₂ * b + P₂ * d) =
      (Q₂ * b + w_c * d) * (Q₃ * b + P₃ * d) + q * d + k_c * (b * d) := h_unc.2.2.2.2.1.1.1
  have h_b2_m1 : (Q₂ * b + v_c * d) * (Q₃ * b + P₃ * d) =
      (Q₃ * b + z_c * d) * (Q₂ * b + P₂ * d) + q * d + p_c * (b * d) := h_unc.2.2.2.2.1.2.1
  clear h_unc
  have h_uu := uncoupled_unimodular_decompositions_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_a2_u1 : (wbar_a * b + P₂ * d) * (s_a * b + z_q) + d * t_a =
      (sbar_a * b + P₃ * d) * (w_a * b + v_q) + p * t_a + q + tbar_a := h_uu.2.2.1.1
  have h_a2_u2 : (wbar_a * b + P₂ * d) * (s_c * d + sbar_p) + d =
      (sbar_a * b + P₃ * d) * (w_c * d + wbar_p) + p + (q + tbar_a) * u_c := h_uu.2.2.1.2
  clear h_uu
  have h_up := uncoupled_parallelogram_vertex_cross_determinants_and_slope_sandwich_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hb_le_p : b ≤ p := h_up.2.1.1.1
  have hp_le_q : p ≤ q := h_up.2.1.1.2.1
  have h_b1_u1_sf : (Q₃ * b + s_c * d) * (w_a * b + v_q) =
      (Q₂ * b + w_c * d) * (s_a * b + z_q) + (q - b) + (p + u_c) * t_a := h_up.2.1.2.1.1
  have h_b1_u2_sf : (Q₃ * b + s_c * d) * (w_c * d + wbar_p) =
      (Q₂ * b + w_c * d) * (s_c * d + sbar_p) + p + (q - b + 1) * u_c := h_up.2.1.2.2.1
  have h_b2_v2 : (Q₂ * b + v_c * d) * (sbar_a * b + s_c * d) =
      (Q₃ * b + z_c * d) * (wbar_a * b + w_c * d) + (q + b) * u_c + d * k_c * tbar_a :=
    h_up.2.2.1.2.2.1
  have h_d1_a1 : (s_a * b + s_c * d) * (w_a * b + P₂ * d) =
      (w_a * b + w_c * d) * (s_a * b + P₃ * d) + q * d + (s_a * v_c - w_a * z_c) * (b * d) :=
    h_up.2.2.2.1.1.1
  have h_d1_b1 : (s_a * b + s_c * d) * (Q₂ * b + w_c * d) =
      (w_a * b + w_c * d) * (Q₃ * b + s_c * d) + p * b + (wbar_a * s_c - sbar_a * w_c) * (b * d) :=
    h_up.2.2.2.1.2.1
  have h_d2_a2 : (wbar_a * b + v_c * d) * (sbar_a * b + P₃ * d) =
      (sbar_a * b + z_c * d) * (wbar_a * b + P₂ * d) + q * d + (wbar_a * s_c - sbar_a * w_c) * (b * d) :=
    h_up.2.2.2.2.1.1
  have h_d2_b2 : (wbar_a * b + v_c * d) * (Q₃ * b + z_c * d) =
      (sbar_a * b + z_c * d) * (Q₂ * b + v_c * d) + p * b + (s_a * v_c - w_a * z_c) * (b * d) :=
    h_up.2.2.2.2.2.1
  clear h_up
  have hb_le_q : b ≤ q := le_trans hb_le_p hp_le_q
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hp_le_q
  have h_rc1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel h_rc_ge
  have h_tbar1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel h_tbar_ge
  have h_qb_sub : q - b + b = q := Nat.sub_add_cancel hb_le_q
  have h_p_uc : p + u_c = d * p_c := by
    have h_pc : p_c = k_c + 1 := rfl
    have h1 : d * p_c = d * k_c + d := by rw [h_pc]; ring
    linarith only [h_rc_add, h_rc_uc, h1]
  -- 1. Cross-determinants of A₂ and B₁ with {V₁, V₂}
  have h_a2_v1 : (wbar_a * b + P₂ * d) * (s_a * b + z_c * d) + d * t_a =
      (sbar_a * b + P₃ * d) * (w_a * b + v_c * d) + p * t_a + (q + tbar_a) * r_c := by
    calc (wbar_a * b + P₂ * d) * (s_a * b + z_c * d) + d * t_a
        = (wbar_a * b + P₂ * d) * ((s_a * b + z_q) + P₃ * (r_c - 1)) + d * t_a := by rw [h_v1_s]
      _ = ((wbar_a * b + P₂ * d) * (s_a * b + z_q) + d * t_a) +
            ((wbar_a * b + P₂ * d) * P₃) * (r_c - 1) := by ring
      _ = ((sbar_a * b + P₃ * d) * (w_a * b + v_q) + p * t_a + q + tbar_a) +
            ((sbar_a * b + P₃ * d) * P₂ + b * (q_a + 1)) * (r_c - 1) := by rw [h_a2_u1, h_a2_detP]
      _ = ((sbar_a * b + P₃ * d) * (w_a * b + v_q) + p * t_a + q + tbar_a) +
            ((sbar_a * b + P₃ * d) * P₂ + (q + tbar_a)) * (r_c - 1) := by rw [← h_tbar_add]
      _ = (sbar_a * b + P₃ * d) * ((w_a * b + v_q) + P₂ * (r_c - 1)) +
            p * t_a + (q + tbar_a) * (r_c - 1 + 1) := by ring
      _ = (sbar_a * b + P₃ * d) * (w_a * b + v_c * d) + p * t_a + (q + tbar_a) * r_c := by
        rw [← h_v1_w, h_rc1]
  have h_a2_v2 : (wbar_a * b + P₂ * d) * (sbar_a * b + s_c * d) + d * tbar_a =
      (sbar_a * b + P₃ * d) * (wbar_a * b + w_c * d) + p * tbar_a + (q + tbar_a) * u_c := by
    have h_d_tbar : d + d * (tbar_a - 1) = d * tbar_a := by
      calc d + d * (tbar_a - 1) = d * (tbar_a - 1 + 1) := by ring
        _ = d * tbar_a := by rw [h_tbar1]
    calc (wbar_a * b + P₂ * d) * (sbar_a * b + s_c * d) + d * tbar_a
        = (wbar_a * b + P₂ * d) * ((s_c * d + sbar_p) + Q₃ * (tbar_a - 1)) +
            (d + d * (tbar_a - 1)) := by rw [h_v2_s, ← h_d_tbar]
      _ = ((wbar_a * b + P₂ * d) * (s_c * d + sbar_p) + d) +
            ((wbar_a * b + P₂ * d) * Q₃ + d) * (tbar_a - 1) := by ring
      _ = ((sbar_a * b + P₃ * d) * (w_c * d + wbar_p) + p + (q + tbar_a) * u_c) +
            ((sbar_a * b + P₃ * d) * Q₂ + p) * (tbar_a - 1) := by rw [h_a2_u2, h_a2_detQ]
      _ = (sbar_a * b + P₃ * d) * ((w_c * d + wbar_p) + Q₂ * (tbar_a - 1)) +
            p * (tbar_a - 1 + 1) + (q + tbar_a) * u_c := by ring
      _ = (sbar_a * b + P₃ * d) * (wbar_a * b + w_c * d) + p * tbar_a + (q + tbar_a) * u_c := by
        rw [← h_v2_w, h_tbar1]
  have h_b1_v1 : (Q₃ * b + s_c * d) * (w_a * b + v_c * d) =
      (Q₂ * b + w_c * d) * (s_a * b + z_c * d) + (q - b) * r_c + (p + u_c) * t_a := by
    have h_detP_sf : (Q₃ * b + s_c * d) * P₂ = (Q₂ * b + w_c * d) * P₃ + (q - b) := by
      linarith only [h_b1_detP, h_qb_sub]
    calc (Q₃ * b + s_c * d) * (w_a * b + v_c * d)
        = (Q₃ * b + s_c * d) * ((w_a * b + v_q) + P₂ * (r_c - 1)) := by rw [h_v1_w]
      _ = (Q₃ * b + s_c * d) * (w_a * b + v_q) + ((Q₃ * b + s_c * d) * P₂) * (r_c - 1) := by ring
      _ = ((Q₂ * b + w_c * d) * (s_a * b + z_q) + (q - b) + (p + u_c) * t_a) +
            ((Q₂ * b + w_c * d) * P₃ + (q - b)) * (r_c - 1) := by rw [h_b1_u1_sf, h_detP_sf]
      _ = (Q₂ * b + w_c * d) * ((s_a * b + z_q) + P₃ * (r_c - 1)) +
            (q - b) * (r_c - 1 + 1) + (p + u_c) * t_a := by ring
      _ = (Q₂ * b + w_c * d) * (s_a * b + z_c * d) + (q - b) * r_c + (p + u_c) * t_a := by
        rw [← h_v1_s, h_rc1]
  have h_b1_v1_le : (Q₂ * b + w_c * d) * (s_a * b + z_c * d) ≤
      (Q₃ * b + s_c * d) * (w_a * b + v_c * d) := by
    have h1 : 0 ≤ (q - b) * r_c := Nat.zero_le _
    have h2 : 0 ≤ (p + u_c) * t_a := Nat.zero_le _
    linarith only [h_b1_v1, h1, h2]
  have h_b1_v2 : (Q₃ * b + s_c * d) * (wbar_a * b + w_c * d) =
      (Q₂ * b + w_c * d) * (sbar_a * b + s_c * d) + (q - b) * u_c + (p + u_c) * tbar_a := by
    have h_detQ_sf : (Q₃ * b + s_c * d) * Q₂ = (Q₂ * b + w_c * d) * Q₃ + (p + u_c) := by
      rw [h_b1_detQ, ← h_p_uc]
    calc (Q₃ * b + s_c * d) * (wbar_a * b + w_c * d)
        = (Q₃ * b + s_c * d) * ((w_c * d + wbar_p) + Q₂ * (tbar_a - 1)) := by rw [h_v2_w]
      _ = (Q₃ * b + s_c * d) * (w_c * d + wbar_p) + ((Q₃ * b + s_c * d) * Q₂) * (tbar_a - 1) := by
        ring
      _ = ((Q₂ * b + w_c * d) * (s_c * d + sbar_p) + p + (q - b + 1) * u_c) +
            ((Q₂ * b + w_c * d) * Q₃ + (p + u_c)) * (tbar_a - 1) := by rw [h_b1_u2_sf, h_detQ_sf]
      _ = (Q₂ * b + w_c * d) * ((s_c * d + sbar_p) + Q₃ * (tbar_a - 1)) +
            (q - b) * u_c + (p + u_c) * (tbar_a - 1 + 1) := by ring
      _ = (Q₂ * b + w_c * d) * (sbar_a * b + s_c * d) + (q - b) * u_c + (p + u_c) * tbar_a := by
        rw [← h_v2_s, h_tbar1]
  have h_b1_v2_lt : (Q₂ * b + w_c * d) * (sbar_a * b + s_c * d) <
      (Q₃ * b + s_c * d) * (wbar_a * b + w_c * d) := by
    have h1 : 0 ≤ (q - b) * u_c := Nat.zero_le _
    have h2 : 0 < p + u_c := by
      have : 0 ≤ u_c := Nat.zero_le _
      linarith only [hp_pos, this]
    have h3 : 0 < tbar_a := by linarith only [h_tbar_ge]
    have h4 : 0 < (p + u_c) * tbar_a := Nat.mul_pos h2 h3
    linarith only [h_b1_v2, h1, h4]
  -- 2. Opposite-corner cross-determinants (A₁, D₂), (A₂, D₁), (B₁, D₂), (B₂, D₁)
  have h_a1_d2 : (s_a * b + P₃ * d) * (wbar_a * b + v_c * d) =
      (w_a * b + P₂ * d) * (sbar_a * b + z_c * d) +
        p * b + q * d + (q_a + 1 + (s_a * v_c - w_a * z_c)) * (b * d) := by
    have h1 : (s_a * b + P₃ * d) * (w_a * b + w_c * d) +
        (s_a * b + P₃ * d) * (wbar_a * b + v_c * d) =
        (s_a * b + P₃ * d) * (Q₂ * b + P₂ * d) := by
      rw [← mul_add, h_sum_w]
    have h2 : (w_a * b + P₂ * d) * (s_a * b + s_c * d) +
        (w_a * b + P₂ * d) * (sbar_a * b + z_c * d) =
        (w_a * b + P₂ * d) * (Q₃ * b + P₃ * d) := by
      rw [← mul_add, h_sum_s]
    have h3 : (w_a * b + P₂ * d) * (s_a * b + s_c * d) =
        (s_a * b + s_c * d) * (w_a * b + P₂ * d) := by ring
    have h4 : (w_a * b + w_c * d) * (s_a * b + P₃ * d) =
        (s_a * b + P₃ * d) * (w_a * b + w_c * d) := by ring
    have h5 : (q_a + 1 + (s_a * v_c - w_a * z_c)) * (b * d) =
        (q_a + 1) * (b * d) + (s_a * v_c - w_a * z_c) * (b * d) := by ring
    linarith only [h1, h2, h3, h4, h5, h_a1_m1, h_d1_a1]
  have h_a1_d2_lt : (w_a * b + P₂ * d) * (sbar_a * b + z_c * d) <
      (s_a * b + P₃ * d) * (wbar_a * b + v_c * d) := by
    have h1 : 0 < p * b := Nat.mul_pos hp_pos hb_pos
    have h2 : 0 ≤ q * d := Nat.zero_le _
    have h3 : 0 ≤ (q_a + 1 + (s_a * v_c - w_a * z_c)) * (b * d) := Nat.zero_le _
    linarith only [h_a1_d2, h1, h2, h3]
  have h_a2_d1 : (s_a * b + s_c * d) * (wbar_a * b + P₂ * d) =
      (w_a * b + w_c * d) * (sbar_a * b + P₃ * d) +
        p * b + q * d + (q_a + (wbar_a * s_c - sbar_a * w_c)) * (b * d) := by
    have h1 : (wbar_a * b + P₂ * d) * (s_a * b + s_c * d) +
        (wbar_a * b + P₂ * d) * (sbar_a * b + z_c * d) =
        (wbar_a * b + P₂ * d) * (Q₃ * b + P₃ * d) := by
      rw [← mul_add, h_sum_s]
    have h2 : (sbar_a * b + P₃ * d) * (w_a * b + w_c * d) +
        (sbar_a * b + P₃ * d) * (wbar_a * b + v_c * d) =
        (sbar_a * b + P₃ * d) * (Q₂ * b + P₂ * d) := by
      rw [← mul_add, h_sum_w]
    have h3 : (wbar_a * b + P₂ * d) * (s_a * b + s_c * d) =
        (s_a * b + s_c * d) * (wbar_a * b + P₂ * d) := by ring
    have h4 : (sbar_a * b + P₃ * d) * (w_a * b + w_c * d) =
        (w_a * b + w_c * d) * (sbar_a * b + P₃ * d) := by ring
    have h5 : (wbar_a * b + v_c * d) * (sbar_a * b + P₃ * d) =
        (sbar_a * b + P₃ * d) * (wbar_a * b + v_c * d) := by ring
    have h6 : (sbar_a * b + z_c * d) * (wbar_a * b + P₂ * d) =
        (wbar_a * b + P₂ * d) * (sbar_a * b + z_c * d) := by ring
    have h7 : (q_a + (wbar_a * s_c - sbar_a * w_c)) * (b * d) =
        q_a * (b * d) + (wbar_a * s_c - sbar_a * w_c) * (b * d) := by ring
    linarith only [h1, h2, h3, h4, h5, h6, h7, h_a2_m1, h_d2_a2]
  have h_a2_d1_lt : (w_a * b + w_c * d) * (sbar_a * b + P₃ * d) <
      (s_a * b + s_c * d) * (wbar_a * b + P₂ * d) := by
    have h1 : 0 < p * b := Nat.mul_pos hp_pos hb_pos
    have h2 : 0 ≤ q * d := Nat.zero_le _
    have h3 : 0 ≤ (q_a + (wbar_a * s_c - sbar_a * w_c)) * (b * d) := Nat.zero_le _
    linarith only [h_a2_d1, h1, h2, h3]
  have h_b1_d2 : (Q₃ * b + s_c * d) * (wbar_a * b + v_c * d) =
      (Q₂ * b + w_c * d) * (sbar_a * b + z_c * d) +
        p * b + q * d + (k_c + (wbar_a * s_c - sbar_a * w_c)) * (b * d) := by
    have h1 : (Q₃ * b + s_c * d) * (w_a * b + w_c * d) +
        (Q₃ * b + s_c * d) * (wbar_a * b + v_c * d) =
        (Q₃ * b + s_c * d) * (Q₂ * b + P₂ * d) := by
      rw [← mul_add, h_sum_w]
    have h2 : (Q₂ * b + w_c * d) * (s_a * b + s_c * d) +
        (Q₂ * b + w_c * d) * (sbar_a * b + z_c * d) =
        (Q₂ * b + w_c * d) * (Q₃ * b + P₃ * d) := by
      rw [← mul_add, h_sum_s]
    have h3 : (Q₂ * b + w_c * d) * (s_a * b + s_c * d) =
        (s_a * b + s_c * d) * (Q₂ * b + w_c * d) := by ring
    have h4 : (w_a * b + w_c * d) * (Q₃ * b + s_c * d) =
        (Q₃ * b + s_c * d) * (w_a * b + w_c * d) := by ring
    have h5 : (k_c + (wbar_a * s_c - sbar_a * w_c)) * (b * d) =
        k_c * (b * d) + (wbar_a * s_c - sbar_a * w_c) * (b * d) := by ring
    linarith only [h1, h2, h3, h4, h5, h_b1_m1, h_d1_b1]
  have h_b1_d2_lt : (Q₂ * b + w_c * d) * (sbar_a * b + z_c * d) <
      (Q₃ * b + s_c * d) * (wbar_a * b + v_c * d) := by
    have h1 : 0 < p * b := Nat.mul_pos hp_pos hb_pos
    have h2 : 0 ≤ q * d := Nat.zero_le _
    have h3 : 0 ≤ (k_c + (wbar_a * s_c - sbar_a * w_c)) * (b * d) := Nat.zero_le _
    linarith only [h_b1_d2, h1, h2, h3]
  have h_b2_d1 : (s_a * b + s_c * d) * (Q₂ * b + v_c * d) =
      (w_a * b + w_c * d) * (Q₃ * b + z_c * d) +
        p * b + q * d + (p_c + (s_a * v_c - w_a * z_c)) * (b * d) := by
    have h1 : (Q₂ * b + v_c * d) * (s_a * b + s_c * d) +
        (Q₂ * b + v_c * d) * (sbar_a * b + z_c * d) =
        (Q₂ * b + v_c * d) * (Q₃ * b + P₃ * d) := by
      rw [← mul_add, h_sum_s]
    have h2 : (Q₃ * b + z_c * d) * (w_a * b + w_c * d) +
        (Q₃ * b + z_c * d) * (wbar_a * b + v_c * d) =
        (Q₃ * b + z_c * d) * (Q₂ * b + P₂ * d) := by
      rw [← mul_add, h_sum_w]
    have h3 : (Q₂ * b + v_c * d) * (s_a * b + s_c * d) =
        (s_a * b + s_c * d) * (Q₂ * b + v_c * d) := by ring
    have h4 : (Q₃ * b + z_c * d) * (w_a * b + w_c * d) =
        (w_a * b + w_c * d) * (Q₃ * b + z_c * d) := by ring
    have h5 : (wbar_a * b + v_c * d) * (Q₃ * b + z_c * d) =
        (Q₃ * b + z_c * d) * (wbar_a * b + v_c * d) := by ring
    have h6 : (sbar_a * b + z_c * d) * (Q₂ * b + v_c * d) =
        (Q₂ * b + v_c * d) * (sbar_a * b + z_c * d) := by ring
    have h7 : (p_c + (s_a * v_c - w_a * z_c)) * (b * d) =
        p_c * (b * d) + (s_a * v_c - w_a * z_c) * (b * d) := by ring
    linarith only [h1, h2, h3, h4, h5, h6, h7, h_b2_m1, h_d2_b2]
  have h_b2_d1_lt : (w_a * b + w_c * d) * (Q₃ * b + z_c * d) <
      (s_a * b + s_c * d) * (Q₂ * b + v_c * d) := by
    have h1 : 0 < p * b := Nat.mul_pos hp_pos hb_pos
    have h2 : 0 ≤ q * d := Nat.zero_le _
    have h3 : 0 ≤ (p_c + (s_a * v_c - w_a * z_c)) * (b * d) := Nat.zero_le _
    linarith only [h_b2_d1, h1, h2, h3]
  -- 3. Exact collinearity equivalences
  have h_bq_ta0 : b = q → q - b = 0 ∧ t_a = 0 := by
    intro hbq
    have h1 : q - b = 0 := by linarith only [hbq, h_qb_sub]
    have h2 : b * q_a = q := h_dvd_q_iff.mp (hbq ▸ dvd_refl b)
    have h3 : t_a = 0 := by linarith only [h_bqa_ta, h2]
    exact ⟨h1, h3⟩
  have h_col_b1_u1 :
      (Q₃ * b + s_c * d) * (w_a * b + v_q) = (Q₂ * b + w_c * d) * (s_a * b + z_q) ↔ b = q := by
    constructor
    · intro h_eq
      have h1 : (q - b) + (p + u_c) * t_a = 0 := by linarith only [h_b1_u1_sf, h_eq]
      have h2 : 0 ≤ (p + u_c) * t_a := Nat.zero_le _
      have h3 : q - b = 0 := by linarith only [h1, h2]
      linarith only [h3, h_qb_sub]
    · intro hbq
      obtain ⟨h1, h2⟩ := h_bq_ta0 hbq
      rw [h_b1_u1_sf, h1, h2]; ring
  have h_col_b1_v1 :
      (Q₃ * b + s_c * d) * (w_a * b + v_c * d) = (Q₂ * b + w_c * d) * (s_a * b + z_c * d) ↔ b = q := by
    constructor
    · intro h_eq
      have h1 : (q - b) * r_c + (p + u_c) * t_a = 0 := by linarith only [h_b1_v1, h_eq]
      have h2 : 0 ≤ (p + u_c) * t_a := Nat.zero_le _
      have h2b : 0 ≤ (q - b) * r_c := Nat.zero_le _
      have h3 : (q - b) * r_c = 0 := by linarith only [h1, h2, h2b]
      have h_rc_ne : r_c ≠ 0 := by linarith only [h_rc_ge]
      have h4 : q - b = 0 := by
        rcases mul_eq_zero.mp h3 with h4 | h4
        · exact h4
        · exact False.elim (h_rc_ne h4)
      linarith only [h4, h_qb_sub]
    · intro hbq
      obtain ⟨h1, h2⟩ := h_bq_ta0 hbq
      rw [h_b1_v1, h1, h2]; ring
  have h_col_b2_v2 :
      (Q₂ * b + v_c * d) * (sbar_a * b + s_c * d) =
        (Q₃ * b + z_c * d) * (wbar_a * b + w_c * d) ↔ d = p := by
    constructor
    · intro h_eq
      have h1 : (q + b) * u_c + d * k_c * tbar_a = 0 := by linarith only [h_b2_v2, h_eq]
      have h2 : 0 ≤ d * k_c * tbar_a := Nat.zero_le _
      have h3 : 0 ≤ (q + b) * u_c := Nat.zero_le _
      have h_uc0 : (q + b) * u_c = 0 := by linarith only [h1, h2, h3]
      have h_dk0 : d * k_c * tbar_a = 0 := by linarith only [h1, h2, h3]
      have h_qb_ne : q + b ≠ 0 := by linarith only [hq_pos, hb_pos]
      have h_uc : u_c = 0 := by
        rcases mul_eq_zero.mp h_uc0 with h4 | h4
        · exact False.elim (h_qb_ne h4)
        · exact h4
      have h_tbar_ne : tbar_a ≠ 0 := by linarith only [h_tbar_ge]
      have h_dk : d * k_c = 0 := by
        rcases mul_eq_zero.mp h_dk0 with h4 | h4
        · exact h4
        · exact False.elim (h_tbar_ne h4)
      linarith only [h_rc_add, h_rc_uc, h_uc, h_dk]
    · intro hdp
      have h_kc0 : k_c = 0 := by
        rcases Nat.eq_zero_or_pos k_c with h0 | hpos
        · exact h0
        · have h_le : d * 1 ≤ d * k_c := Nat.mul_le_mul_left d hpos
          linarith only [h_rc_add, h_rc_ge, hdp, h_le]
      have h_dk : d * k_c = 0 := by rw [h_kc0, mul_zero]
      have h_uc : u_c = 0 := by linarith only [h_rc_add, h_rc_uc, hdp, h_dk]
      rw [h_b2_v2, h_dk, h_uc]; ring
  exact ⟨⟨⟨h_a2_v1, h_a2_v2⟩, ⟨⟨h_b1_v1, h_b1_v1_le⟩, ⟨h_b1_v2, h_b1_v2_lt⟩⟩⟩,
    ⟨⟨⟨h_a1_d2, h_a1_d2_lt⟩, ⟨h_a2_d1, h_a2_d1_lt⟩⟩,
     ⟨⟨h_b1_d2, h_b1_d2_lt⟩, ⟨h_b2_d1, h_b2_d1_lt⟩⟩⟩,
    ⟨h_col_b1_u1, h_col_b1_v1, h_col_b2_v2⟩⟩

/-- **Primal-Dual Quotient-Remainder Shift Identities, Subtraction-Free $A_2$ Cross-Determinants,
    and Unconditional Slope Ordering of $A_2$ and $B_1$**:
    Under the hypotheses of `complementary_uncoupled_parallelogram_determinants_and_collinearity_of_lt_Q₃`,
    1. **Primal-Dual Quotient-Remainder Shift Identities & Factor Bounds**:
       $$1 \le c, \quad d \le q, \quad 1 \le q_a, \quad t_a < b, \quad u_c < d,$$
       $$(q - b) + \bar{t}_a = b q_a, \quad q - b = b(q_a - 1) + t_a, \quad p + u_c = d k_c + d.$$
    2. **Subtraction-Free Cross-Determinants & Exact Collinearity for $(A_2, U_2)$ and $(A_2, V_2)$**:
       $$(\bar{w}_a b + P_2 d)(s_c d + \bar{s}_p) =
         (\bar{s}_a b + P_3 d)(w_c d + \bar{w}_p) + d k_c + (q + \bar{t}_a - 1) u_c,$$
       $$(\bar{s}_a b + P_3 d)(w_c d + \bar{w}_p) \le (\bar{w}_a b + P_2 d)(s_c d + \bar{s}_p),$$
       $$(\bar{w}_a b + P_2 d)(s_c d + \bar{s}_p) = (\bar{s}_a b + P_3 d)(w_c d + \bar{w}_p) \iff d = p,$$
       $$(\bar{w}_a b + P_2 d)(\bar{s}_a b + s_c d) =
         (\bar{s}_a b + P_3 d)(\bar{w}_a b + w_c d) + q u_c + d k_c \bar{t}_a,$$
       $$(\bar{s}_a b + P_3 d)(\bar{w}_a b + w_c d) \le (\bar{w}_a b + P_2 d)(\bar{s}_a b + s_c d),$$
       $$(\bar{w}_a b + P_2 d)(\bar{s}_a b + s_c d) = (\bar{s}_a b + P_3 d)(\bar{w}_a b + w_c d) \iff d = p.$$
    3. **Reduced Cross-Determinants for $(A_2, U_1)$, $(A_2, V_1)$ and Strict Slope Ordering for $(A_2, V_1)$**:
       $$(\bar{w}_a b + P_2 d)(s_a b + z_q) + u_c t_a =
         (\bar{s}_a b + P_3 d)(w_a b + v_q) + d k_c t_a + q + \bar{t}_a,$$
       $$(\bar{w}_a b + P_2 d)(s_a b + z_c d) + u_c t_a =
         (\bar{s}_a b + P_3 d)(w_a b + v_c d) + d k_c t_a + (q + \bar{t}_a) r_c,$$
       $$u_c t_a < d k_c t_a + (q + \bar{t}_a) r_c \quad \text{and} \quad
         (\bar{s}_a b + P_3 d)(w_a b + v_c d) < (\bar{w}_a b + P_2 d)(s_a b + z_c d).$$
    4. **Quotient-Expanded Subtraction-Free Cross-Determinants for $(B_1, U_1)$, $(B_1, V_1)$, $(B_1, V_2)$, and $(A_1, V_2)$**:
       $$(Q_3 b + s_c d)(w_a b + v_q) =
         (Q_2 b + w_c d)(s_a b + z_q) + b(q_a - 1) + (d p_c + 1) t_a,$$
       $$(Q_3 b + s_c d)(w_a b + v_c d) =
         (Q_2 b + w_c d)(s_a b + z_c d) + (p + d) t_a + b(q_a - 1) r_c,$$
       $$(Q_3 b + s_c d)(\bar{w}_a b + w_c d) =
         (Q_2 b + w_c d)(\bar{s}_a b + s_c d) + p \bar{t}_a + b q_a u_c,$$
       $$(s_a b + P_3 d)(\bar{w}_a b + w_c d) =
         (w_a b + P_2 d)(\bar{s}_a b + s_c d) + q u_c + d(p_c + 1)\bar{t}_a.$$ -/
theorem primal_dual_quotient_shifts_and_uncoupled_slope_ordering_of_lt_Q₃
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
    -- 1. Primal-dual quotient-remainder shift identities & factor bounds
    ((1 ≤ c ∧ d ≤ q ∧ 1 ≤ q_a ∧ t_a < b ∧ u_c < d) ∧
     ((q - b) + tbar_a = b * q_a ∧ q - b = b * (q_a - 1) + t_a ∧ p + u_c = d * k_c + d)) ∧
    -- 2. Subtraction-free cross-determinants & exact collinearity for (A₂, U₂) and (A₂, V₂)
    (((wbar_a * b + P₂ * d) * (s_c * d + sbar_p) =
        (sbar_a * b + P₃ * d) * (w_c * d + wbar_p) + d * k_c + (q + tbar_a - 1) * u_c ∧
      (sbar_a * b + P₃ * d) * (w_c * d + wbar_p) ≤ (wbar_a * b + P₂ * d) * (s_c * d + sbar_p) ∧
      ((wbar_a * b + P₂ * d) * (s_c * d + sbar_p) =
        (sbar_a * b + P₃ * d) * (w_c * d + wbar_p) ↔ d = p)) ∧
     ((wbar_a * b + P₂ * d) * (sbar_a * b + s_c * d) =
        (sbar_a * b + P₃ * d) * (wbar_a * b + w_c * d) + q * u_c + d * k_c * tbar_a ∧
      (sbar_a * b + P₃ * d) * (wbar_a * b + w_c * d) ≤ (wbar_a * b + P₂ * d) * (sbar_a * b + s_c * d) ∧
      ((wbar_a * b + P₂ * d) * (sbar_a * b + s_c * d) =
        (sbar_a * b + P₃ * d) * (wbar_a * b + w_c * d) ↔ d = p))) ∧
    -- 3. Reduced cross-determinants for (A₂, U₁), (A₂, V₁) and strict slope ordering for (A₂, V₁)
    ((wbar_a * b + P₂ * d) * (s_a * b + z_q) + u_c * t_a =
        (sbar_a * b + P₃ * d) * (w_a * b + v_q) + d * k_c * t_a + q + tbar_a ∧
     (wbar_a * b + P₂ * d) * (s_a * b + z_c * d) + u_c * t_a =
        (sbar_a * b + P₃ * d) * (w_a * b + v_c * d) + d * k_c * t_a + (q + tbar_a) * r_c ∧
     u_c * t_a < d * k_c * t_a + (q + tbar_a) * r_c ∧
     (sbar_a * b + P₃ * d) * (w_a * b + v_c * d) < (wbar_a * b + P₂ * d) * (s_a * b + z_c * d)) ∧
    -- 4. Quotient-expanded subtraction-free cross-determinants for (B₁, U₁), (B₁, V₁), (B₁, V₂), and (A₁, V₂)
    ((Q₃ * b + s_c * d) * (w_a * b + v_q) =
        (Q₂ * b + w_c * d) * (s_a * b + z_q) + b * (q_a - 1) + (d * p_c + 1) * t_a ∧
     (Q₃ * b + s_c * d) * (w_a * b + v_c * d) =
        (Q₂ * b + w_c * d) * (s_a * b + z_c * d) + (p + d) * t_a + b * (q_a - 1) * r_c ∧
     (Q₃ * b + s_c * d) * (wbar_a * b + w_c * d) =
        (Q₂ * b + w_c * d) * (sbar_a * b + s_c * d) + p * tbar_a + b * q_a * u_c ∧
     (s_a * b + P₃ * d) * (wbar_a * b + w_c * d) =
        (w_a * b + P₂ * d) * (sbar_a * b + s_c * d) + (q - b) * u_c + d * (p_c + 1) * tbar_a) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_jd.1.1.1
  have h_tbar_ge : 1 ≤ tbar_a := h_jd.1.1.2.1
  have h_tbar_add : q + tbar_a = b * (q_a + 1) := h_jd.1.1.2.2.2
  have h_rc_uc : r_c + u_c = d := h_jd.1.2.1
  have h_rc_ge : 1 ≤ r_c := h_jd.1.2.2.1
  have h_rc_add : d * k_c + r_c = p := h_jd.1.2.2.2.2
  clear h_jd
  have h_uud := uncoupled_unimodular_decompositions_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_a2_u1 : (wbar_a * b + P₂ * d) * (s_a * b + z_q) + d * t_a =
      (sbar_a * b + P₃ * d) * (w_a * b + v_q) + p * t_a + q + tbar_a := h_uud.2.2.1.1
  have h_a2_u2 : (wbar_a * b + P₂ * d) * (s_c * d + sbar_p) + d =
      (sbar_a * b + P₃ * d) * (w_c * d + wbar_p) + p + (q + tbar_a) * u_c := h_uud.2.2.1.2
  clear h_uud
  have h_upv := uncoupled_parallelogram_vertex_cross_determinants_and_slope_sandwich_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hb_le_p : b ≤ p := h_upv.2.1.1.1
  have hp_le_q : p ≤ q := h_upv.2.1.1.2.1
  have h_b1_u1_sf : (Q₃ * b + s_c * d) * (w_a * b + v_q) =
      (Q₂ * b + w_c * d) * (s_a * b + z_q) + (q - b) + (p + u_c) * t_a := h_upv.2.1.2.1.1
  have h_a1_v2 : (s_a * b + P₃ * d) * (wbar_a * b + w_c * d) =
      (w_a * b + P₂ * d) * (sbar_a * b + s_c * d) + (p + d) * tbar_a + b * q_a * u_c :=
    h_upv.2.2.1.1.2.1
  clear h_upv
  have h_comp := complementary_uncoupled_parallelogram_determinants_and_collinearity_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_a2_v1 : (wbar_a * b + P₂ * d) * (s_a * b + z_c * d) + d * t_a =
      (sbar_a * b + P₃ * d) * (w_a * b + v_c * d) + p * t_a + (q + tbar_a) * r_c :=
    h_comp.1.1.1
  have h_a2_v2 : (wbar_a * b + P₂ * d) * (sbar_a * b + s_c * d) + d * tbar_a =
      (sbar_a * b + P₃ * d) * (wbar_a * b + w_c * d) + p * tbar_a + (q + tbar_a) * u_c :=
    h_comp.1.1.2
  have h_b1_v1 : (Q₃ * b + s_c * d) * (w_a * b + v_c * d) =
      (Q₂ * b + w_c * d) * (s_a * b + z_c * d) + (q - b) * r_c + (p + u_c) * t_a :=
    h_comp.1.2.1.1
  have h_b1_v2 : (Q₃ * b + s_c * d) * (wbar_a * b + w_c * d) =
      (Q₂ * b + w_c * d) * (sbar_a * b + s_c * d) + (q - b) * u_c + (p + u_c) * tbar_a :=
    h_comp.1.2.2.1
  clear h_comp
  have hb_le_q : b ≤ q := le_trans hb_le_p hp_le_q
  have hq_pos : 0 < q := lt_of_lt_of_le hb_pos hb_le_q
  have h_qb_sub : q - b + b = q := Nat.sub_add_cancel hb_le_q
  -- 1. Primal-dual quotient-remainder shift identities & factor bounds
  have hc_ge : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · have h1 : q = 0 := by rw [hq_fac, h0, zero_mul]
      linarith only [hq_pos, h1]
    · exact hpos
  have hd_le_q : d ≤ q := by
    rw [hq_fac]
    exact Nat.le_mul_of_pos_left d hc_ge
  have hqa_ge : 1 ≤ q_a := by
    rcases Nat.eq_zero_or_pos q_a with h0 | hpos
    · have h1 : b * (q_a + 1) = b := by rw [h0]; ring
      linarith only [h_tbar_add, hb_le_q, h_tbar_ge, h1]
    · exact hpos
  have hta_lt_b : t_a < b := by linarith only [h_ta_tbar, h_tbar_ge]
  have huc_lt_d : u_c < d := by linarith only [h_rc_uc, h_rc_ge]
  have h_qb_tbar : (q - b) + tbar_a = b * q_a := by
    have h1 : b * (q_a + 1) = b * q_a + b := by ring
    linarith only [h_qb_sub, h_tbar_add, h1]
  have h_qa1 : q_a - 1 + 1 = q_a := Nat.sub_add_cancel hqa_ge
  have h_qb_decomp : q - b = b * (q_a - 1) + t_a := by
    have h1 : b * (q_a - 1) + b = b * q_a := by
      calc b * (q_a - 1) + b = b * (q_a - 1 + 1) := by ring
      _ = b * q_a := by rw [h_qa1]
    linarith only [h_qb_sub, h_bqa_ta, h1]
  have h_pc_def : p_c = k_c + 1 := rfl
  have h_p_uc : p + u_c = d * p_c := by
    have h1 : d * p_c = d * k_c + d := by rw [h_pc_def]; ring
    linarith only [h_rc_uc, h_rc_add, h1]
  have h_puc_dk : p + u_c = d * k_c + d := by
    have h1 : d * p_c = d * k_c + d := by rw [h_pc_def]; ring
    linarith only [h_p_uc, h1]
  -- 2. Subtraction-free cross-determinants & exact collinearity for (A₂, U₂) and (A₂, V₂)
  have h_qtbar_ge : 1 ≤ q + tbar_a := by linarith only [h_tbar_ge]
  have h_qtbar1 : q + tbar_a - 1 + 1 = q + tbar_a := Nat.sub_add_cancel h_qtbar_ge
  have h_a2_u2_sf :
      (wbar_a * b + P₂ * d) * (s_c * d + sbar_p) =
        (sbar_a * b + P₃ * d) * (w_c * d + wbar_p) + d * k_c + (q + tbar_a - 1) * u_c := by
    have h1 : p + (q + tbar_a) * u_c = d + d * k_c + (q + tbar_a - 1) * u_c := by
      calc p + (q + tbar_a) * u_c = p + (q + tbar_a - 1 + 1) * u_c := by rw [h_qtbar1]
      _ = (p + u_c) + (q + tbar_a - 1) * u_c := by ring
      _ = d * k_c + d + (q + tbar_a - 1) * u_c := by rw [h_puc_dk]
      _ = d + d * k_c + (q + tbar_a - 1) * u_c := by ring
    linarith only [h_a2_u2, h1]
  have h_a2_u2_le :
      (sbar_a * b + P₃ * d) * (w_c * d + wbar_p) ≤ (wbar_a * b + P₂ * d) * (s_c * d + sbar_p) := by
    have h1 : 0 ≤ d * k_c + (q + tbar_a - 1) * u_c := Nat.zero_le _
    linarith only [h_a2_u2_sf, h1]
  have h_dp_iff : d * k_c = 0 ∧ u_c = 0 ↔ d = p := by
    constructor
    · rintro ⟨h_dk, h_uc⟩
      linarith only [h_rc_add, h_rc_uc, h_dk, h_uc]
    · intro hdp
      have h_kc0 : k_c = 0 := by
        rcases Nat.eq_zero_or_pos k_c with h0 | hpos
        · exact h0
        · have h_le : d * 1 ≤ d * k_c := Nat.mul_le_mul_left d hpos
          linarith only [h_rc_add, h_rc_ge, hdp, h_le]
      have h_dk : d * k_c = 0 := by rw [h_kc0, mul_zero]
      have h_uc : u_c = 0 := by linarith only [h_rc_add, h_rc_uc, hdp, h_dk]
      exact ⟨h_dk, h_uc⟩
  have h_col_a2_u2 :
      (wbar_a * b + P₂ * d) * (s_c * d + sbar_p) =
        (sbar_a * b + P₃ * d) * (w_c * d + wbar_p) ↔ d = p := by
    constructor
    · intro h_eq
      have h1 : d * k_c + (q + tbar_a - 1) * u_c = 0 := by linarith only [h_a2_u2_sf, h_eq]
      have h2 : 0 ≤ d * k_c := Nat.zero_le _
      have h3 : 0 ≤ (q + tbar_a - 1) * u_c := Nat.zero_le _
      have h_dk : d * k_c = 0 := by linarith only [h1, h2, h3]
      have h_quc : (q + tbar_a - 1) * u_c = 0 := by linarith only [h1, h2, h3]
      have h_qtbar1_ne : q + tbar_a - 1 ≠ 0 := by linarith only [hq_pos, h_tbar_ge, h_qtbar1]
      have h_uc : u_c = 0 := by
        rcases mul_eq_zero.mp h_quc with h4 | h4
        · exact False.elim (h_qtbar1_ne h4)
        · exact h4
      exact h_dp_iff.mp ⟨h_dk, h_uc⟩
    · intro hdp
      obtain ⟨h_dk, h_uc⟩ := h_dp_iff.mpr hdp
      rw [h_a2_u2_sf, h_dk, h_uc]; ring
  have h_a2_v2_sf :
      (wbar_a * b + P₂ * d) * (sbar_a * b + s_c * d) =
        (sbar_a * b + P₃ * d) * (wbar_a * b + w_c * d) + q * u_c + d * k_c * tbar_a := by
    have h1 : p * tbar_a + (q + tbar_a) * u_c = d * tbar_a + q * u_c + d * k_c * tbar_a := by
      calc p * tbar_a + (q + tbar_a) * u_c = (p + u_c) * tbar_a + q * u_c := by ring
      _ = (d * k_c + d) * tbar_a + q * u_c := by rw [h_puc_dk]
      _ = d * tbar_a + q * u_c + d * k_c * tbar_a := by ring
    linarith only [h_a2_v2, h1]
  have h_a2_v2_le :
      (sbar_a * b + P₃ * d) * (wbar_a * b + w_c * d) ≤
        (wbar_a * b + P₂ * d) * (sbar_a * b + s_c * d) := by
    have h1 : 0 ≤ q * u_c + d * k_c * tbar_a := Nat.zero_le _
    linarith only [h_a2_v2_sf, h1]
  have h_col_a2_v2 :
      (wbar_a * b + P₂ * d) * (sbar_a * b + s_c * d) =
        (sbar_a * b + P₃ * d) * (wbar_a * b + w_c * d) ↔ d = p := by
    constructor
    · intro h_eq
      have h1 : q * u_c + d * k_c * tbar_a = 0 := by linarith only [h_a2_v2_sf, h_eq]
      have h2 : 0 ≤ q * u_c := Nat.zero_le _
      have h3 : 0 ≤ d * k_c * tbar_a := Nat.zero_le _
      have h_quc : q * u_c = 0 := by linarith only [h1, h2, h3]
      have h_dkt : d * k_c * tbar_a = 0 := by linarith only [h1, h2, h3]
      have hq_ne : q ≠ 0 := by linarith only [hq_pos]
      have h_uc : u_c = 0 := by
        rcases mul_eq_zero.mp h_quc with h4 | h4
        · exact False.elim (hq_ne h4)
        · exact h4
      have h_tbar_ne : tbar_a ≠ 0 := by linarith only [h_tbar_ge]
      have h_dk : d * k_c = 0 := by
        rcases mul_eq_zero.mp h_dkt with h4 | h4
        · exact h4
        · exact False.elim (h_tbar_ne h4)
      exact h_dp_iff.mp ⟨h_dk, h_uc⟩
    · intro hdp
      obtain ⟨h_dk, h_uc⟩ := h_dp_iff.mpr hdp
      rw [h_a2_v2_sf, h_dk, h_uc]; ring
  -- 3. Reduced cross-determinants for (A₂, U₁), (A₂, V₁) and strict slope ordering for (A₂, V₁)
  have h_dta : d * t_a = r_c * t_a + u_c * t_a := by
    calc d * t_a = (r_c + u_c) * t_a := by rw [← h_rc_uc]
    _ = r_c * t_a + u_c * t_a := by ring
  have h_pta : p * t_a = d * k_c * t_a + r_c * t_a := by
    calc p * t_a = (d * k_c + r_c) * t_a := by rw [← h_rc_add]
    _ = d * k_c * t_a + r_c * t_a := by ring
  have h_a2_u1_red :
      (wbar_a * b + P₂ * d) * (s_a * b + z_q) + u_c * t_a =
        (sbar_a * b + P₃ * d) * (w_a * b + v_q) + d * k_c * t_a + q + tbar_a := by
    linarith only [h_a2_u1, h_dta, h_pta]
  have h_a2_v1_red :
      (wbar_a * b + P₂ * d) * (s_a * b + z_c * d) + u_c * t_a =
        (sbar_a * b + P₃ * d) * (w_a * b + v_c * d) + d * k_c * t_a + (q + tbar_a) * r_c := by
    linarith only [h_a2_v1, h_dta, h_pta]
  have h_u_ta_lt : u_c * t_a < d * k_c * t_a + (q + tbar_a) * r_c := by
    rcases Nat.eq_zero_or_pos k_c with h0 | hpos
    · have h_dk0 : d * k_c = 0 := by rw [h0, mul_zero]
      have h_rc_p : r_c = p := by linarith only [h_rc_add, h_dk0]
      have h_uc_le : u_c + 1 ≤ q + tbar_a := by linarith only [huc_lt_d, hd_le_q, h_tbar_ge]
      have h_ta_le : t_a + 1 ≤ r_c := by linarith only [hta_lt_b, hb_le_p, h_rc_p]
      have h_mul : (u_c + 1) * (t_a + 1) ≤ (q + tbar_a) * r_c := Nat.mul_le_mul h_uc_le h_ta_le
      have h_exp : (u_c + 1) * (t_a + 1) = u_c * t_a + u_c + t_a + 1 := by ring
      have h_nonneg1 : 0 ≤ u_c + t_a := Nat.zero_le _
      have h_nonneg2 : 0 ≤ d * k_c * t_a := Nat.zero_le _
      linarith only [h_mul, h_exp, h_nonneg1, h_nonneg2]
    · have h_uc_le_dk : u_c ≤ d * k_c := by
        have h1 : d * 1 ≤ d * k_c := Nat.mul_le_mul_left d hpos
        linarith only [huc_lt_d, h1]
      have h_mul : u_c * t_a ≤ d * k_c * t_a := Nat.mul_le_mul_right t_a h_uc_le_dk
      have h_pos_prod : 1 * 1 ≤ (q + tbar_a) * r_c := Nat.mul_le_mul h_qtbar_ge h_rc_ge
      linarith only [h_mul, h_pos_prod]
  have h_a2_v1_lt :
      (sbar_a * b + P₃ * d) * (w_a * b + v_c * d) <
        (wbar_a * b + P₂ * d) * (s_a * b + z_c * d) := by
    linarith only [h_a2_v1_red, h_u_ta_lt]
  -- 4. Quotient-expanded subtraction-free cross-determinants for (B₁, U₁), (B₁, V₁), (B₁, V₂), and (A₁, V₂)
  have h_b1_u1_exp :
      (Q₃ * b + s_c * d) * (w_a * b + v_q) =
        (Q₂ * b + w_c * d) * (s_a * b + z_q) + b * (q_a - 1) + (d * p_c + 1) * t_a := by
    have h1 : (q - b) + (p + u_c) * t_a = b * (q_a - 1) + (d * p_c + 1) * t_a := by
      calc (q - b) + (p + u_c) * t_a = (b * (q_a - 1) + t_a) + (d * p_c) * t_a := by
            rw [h_qb_decomp, h_p_uc]
      _ = b * (q_a - 1) + (d * p_c + 1) * t_a := by ring
    linarith only [h_b1_u1_sf, h1]
  have h_b1_v1_exp :
      (Q₃ * b + s_c * d) * (w_a * b + v_c * d) =
        (Q₂ * b + w_c * d) * (s_a * b + z_c * d) + (p + d) * t_a + b * (q_a - 1) * r_c := by
    have h1 : (q - b) * r_c + (p + u_c) * t_a = (p + d) * t_a + b * (q_a - 1) * r_c := by
      calc (q - b) * r_c + (p + u_c) * t_a =
            (b * (q_a - 1) + t_a) * r_c + (p + u_c) * t_a := by rw [h_qb_decomp]
      _ = (p + (r_c + u_c)) * t_a + b * (q_a - 1) * r_c := by ring
      _ = (p + d) * t_a + b * (q_a - 1) * r_c := by rw [h_rc_uc]
    linarith only [h_b1_v1, h1]
  have h_b1_v2_exp :
      (Q₃ * b + s_c * d) * (wbar_a * b + w_c * d) =
        (Q₂ * b + w_c * d) * (sbar_a * b + s_c * d) + p * tbar_a + b * q_a * u_c := by
    have h1 : (q - b) * u_c + (p + u_c) * tbar_a = p * tbar_a + b * q_a * u_c := by
      calc (q - b) * u_c + (p + u_c) * tbar_a = p * tbar_a + ((q - b) + tbar_a) * u_c := by ring
      _ = p * tbar_a + b * q_a * u_c := by rw [h_qb_tbar]
    linarith only [h_b1_v2, h1]
  have h_a1_v2_exp :
      (s_a * b + P₃ * d) * (wbar_a * b + w_c * d) =
        (w_a * b + P₂ * d) * (sbar_a * b + s_c * d) + (q - b) * u_c + d * (p_c + 1) * tbar_a := by
    have h1 : (p + d) * tbar_a + b * q_a * u_c = (q - b) * u_c + d * (p_c + 1) * tbar_a := by
      calc (p + d) * tbar_a + b * q_a * u_c =
            (p + d) * tbar_a + ((q - b) + tbar_a) * u_c := by rw [← h_qb_tbar]
      _ = (q - b) * u_c + ((p + u_c) + d) * tbar_a := by ring
      _ = (q - b) * u_c + (d * p_c + d) * tbar_a := by rw [h_p_uc]
      _ = (q - b) * u_c + d * (p_c + 1) * tbar_a := by ring
    linarith only [h_a1_v2, h1]
  exact ⟨⟨⟨hc_ge, hd_le_q, hqa_ge, hta_lt_b, huc_lt_d⟩,
    ⟨h_qb_tbar, h_qb_decomp, h_puc_dk⟩⟩,
    ⟨⟨h_a2_u2_sf, h_a2_u2_le, h_col_a2_u2⟩,
     ⟨h_a2_v2_sf, h_a2_v2_le, h_col_a2_v2⟩⟩,
    ⟨h_a2_u1_red, h_a2_v1_red, h_u_ta_lt, h_a2_v1_lt⟩,
    ⟨h_b1_u1_exp, h_b1_v1_exp, h_b1_v2_exp, h_a1_v2_exp⟩⟩

/-- **Off-Diagonal $\mathrm{SL}_2(\mathbb{Z})$ Remainder Parametrization, GCD Preservation, and
    the Five-Form Off-Diagonal Cross-Determinant $\det(V_2, V_1)$**:
    Under the hypotheses of `primal_dual_quotient_shifts_and_uncoupled_slope_ordering_of_lt_Q₃`,
    1. **Direct $\mathrm{SL}_2(\mathbb{Z})$ Remainder Parametrization of $V_1$ and $V_2$**:
       $$w_a b + v_c d = Q_2 t_a + P_2 r_c, \quad s_a b + z_c d = Q_3 t_a + P_3 r_c,$$
       $$\bar{w}_a b + w_c d = Q_2 \bar{t}_a + P_2 u_c, \quad \bar{s}_a b + s_c d = Q_3 \bar{t}_a + P_3 u_c.$$
    2. **Exact Convergent Determinant Equations of $U_1, U_2, V_1, V_2, M$**:
       $$\begin{aligned}
       (s_a b + z_q) Q_2 &= (w_a b + v_q) Q_3 + 1, & (s_a b + z_q) P_2 + t_a &= (w_a b + v_q) P_3, \\
       (s_c d + \bar{s}_p) Q_2 &= (w_c d + \bar{w}_p) Q_3 + u_c, & (s_c d + \bar{s}_p) P_2 + 1 &= (w_c d + \bar{w}_p) P_3, \\
       (s_a b + z_c d) Q_2 &= (w_a b + v_c d) Q_3 + r_c, & (s_a b + z_c d) P_2 + t_a &= (w_a b + v_c d) P_3, \\
       (\bar{s}_a b + s_c d) Q_2 &= (\bar{w}_a b + w_c d) Q_3 + u_c, & (\bar{s}_a b + s_c d) P_2 + \bar{t}_a &= (\bar{w}_a b + w_c d) P_3, \\
       (Q_3 b + P_3 d) Q_2 &= (Q_2 b + P_2 d) Q_3 + d, & (Q_3 b + P_3 d) P_2 + b &= (Q_2 b + P_2 d) P_3.
       \end{aligned}$$
    3. **Exact $\mathrm{SL}_2(\mathbb{Z})$ GCD Preservation and Unimodular Coprimality**:
       $$\operatorname{Coprime}(w_a b + v_q, s_a b + z_q), \quad
         \operatorname{Coprime}(w_c d + \bar{w}_p, s_c d + \bar{s}_p),$$
       $$\gcd(w_a b + v_c d, s_a b + z_c d) = \gcd(t_a, r_c), \quad
         \gcd(\bar{w}_a b + w_c d, \bar{s}_a b + s_c d) = \gcd(\bar{t}_a, u_c),$$
       $$\gcd(Q_2 b + P_2 d, Q_3 b + P_3 d) = \gcd(b, d).$$
    4. **Five Equivalent Forms of $\det(V_2, V_1)$ and Exact Collinearity Equivalences**:
       $$b r_c + t_a u_c = d t_a + \bar{t}_a r_c, \quad d \bar{t}_a + t_a u_c = b u_c + \bar{t}_a r_c,$$
       $$(s_a b + z_c d)(\bar{w}_a b + w_c d) + t_a u_c = (w_a b + v_c d)(\bar{s}_a b + s_c d) + \bar{t}_a r_c,$$
       $$(s_a b + z_c d)(\bar{w}_a b + w_c d) + d t_a = (w_a b + v_c d)(\bar{s}_a b + s_c d) + b r_c,$$
       $$(s_a b + z_c d)(\bar{w}_a b + w_c d) + b u_c = (w_a b + v_c d)(\bar{s}_a b + s_c d) + d \bar{t}_a,$$
       $$(s_a b + z_c d)(\bar{w}_a b + w_c d) + q d + k_c (b d) = (w_a b + v_c d)(\bar{s}_a b + s_c d) + p b + q_a (b d),$$
       $$(s_a b + z_c d)(\bar{w}_a b + w_c d) = (w_a b + v_c d)(\bar{s}_a b + s_c d) \iff \bar{t}_a r_c = t_a u_c \iff b r_c = d t_a \iff d \bar{t}_a = b u_c.$$ -/
theorem off_diagonal_unimodular_matrix_and_gcd_preservation_of_lt_Q₃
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
    -- 1. Direct SL₂(ℤ) remainder parametrization of V₁ and V₂
    ((w_a * b + v_c * d = Q₂ * t_a + P₂ * r_c ∧ s_a * b + z_c * d = Q₃ * t_a + P₃ * r_c) ∧
     (wbar_a * b + w_c * d = Q₂ * tbar_a + P₂ * u_c ∧ sbar_a * b + s_c * d = Q₃ * tbar_a + P₃ * u_c)) ∧
    -- 2. Exact convergent determinant equations of U₁, U₂, V₁, V₂, M
    (((s_a * b + z_q) * Q₂ = (w_a * b + v_q) * Q₃ + 1 ∧
      (s_a * b + z_q) * P₂ + t_a = (w_a * b + v_q) * P₃) ∧
     ((s_c * d + sbar_p) * Q₂ = (w_c * d + wbar_p) * Q₃ + u_c ∧
      (s_c * d + sbar_p) * P₂ + 1 = (w_c * d + wbar_p) * P₃) ∧
     ((s_a * b + z_c * d) * Q₂ = (w_a * b + v_c * d) * Q₃ + r_c ∧
      (s_a * b + z_c * d) * P₂ + t_a = (w_a * b + v_c * d) * P₃) ∧
     ((sbar_a * b + s_c * d) * Q₂ = (wbar_a * b + w_c * d) * Q₃ + u_c ∧
      (sbar_a * b + s_c * d) * P₂ + tbar_a = (wbar_a * b + w_c * d) * P₃) ∧
     ((Q₃ * b + P₃ * d) * Q₂ = (Q₂ * b + P₂ * d) * Q₃ + d ∧
      (Q₃ * b + P₃ * d) * P₂ + b = (Q₂ * b + P₂ * d) * P₃)) ∧
    -- 3. Exact SL₂(ℤ) GCD preservation and unimodular coprimality
    (Nat.Coprime (w_a * b + v_q) (s_a * b + z_q) ∧
     Nat.Coprime (w_c * d + wbar_p) (s_c * d + sbar_p) ∧
     Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d) = Nat.gcd t_a r_c ∧
     Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d) = Nat.gcd tbar_a u_c ∧
     Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d) = Nat.gcd b d) ∧
    -- 4. Five equivalent forms of det(V₂, V₁) and exact collinearity equivalences
    ((b * r_c + t_a * u_c = d * t_a + tbar_a * r_c ∧
      d * tbar_a + t_a * u_c = b * u_c + tbar_a * r_c) ∧
     ((s_a * b + z_c * d) * (wbar_a * b + w_c * d) + t_a * u_c =
        (w_a * b + v_c * d) * (sbar_a * b + s_c * d) + tbar_a * r_c ∧
      (s_a * b + z_c * d) * (wbar_a * b + w_c * d) + d * t_a =
        (w_a * b + v_c * d) * (sbar_a * b + s_c * d) + b * r_c ∧
      (s_a * b + z_c * d) * (wbar_a * b + w_c * d) + b * u_c =
        (w_a * b + v_c * d) * (sbar_a * b + s_c * d) + d * tbar_a ∧
      (s_a * b + z_c * d) * (wbar_a * b + w_c * d) + q * d + k_c * (b * d) =
        (w_a * b + v_c * d) * (sbar_a * b + s_c * d) + p * b + q_a * (b * d)) ∧
     (((s_a * b + z_c * d) * (wbar_a * b + w_c * d) =
         (w_a * b + v_c * d) * (sbar_a * b + s_c * d) ↔ tbar_a * r_c = t_a * u_c) ∧
      (tbar_a * r_c = t_a * u_c ↔ b * r_c = d * t_a) ∧
      (tbar_a * r_c = t_a * u_c ↔ d * tbar_a = b * u_c))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_jd.1.1.1
  have h_tbar_ge : 1 ≤ tbar_a := h_jd.1.1.2.1
  have h_rc_uc : r_c + u_c = d := h_jd.1.2.1
  have h_rc_ge : 1 ≤ r_c := h_jd.1.2.2.1
  have h_rc_add : d * k_c + r_c = p := h_jd.1.2.2.2.2
  clear h_jd
  have h_uc_r := unimodular_cofactor_remainder_vectors_and_cross_determinant_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_w : w_a * b + v_q = Q₂ * t_a + P₂ := h_uc_r.1.1.1
  have h_u1_s : s_a * b + z_q = Q₃ * t_a + P₃ := h_uc_r.1.1.2
  have h_u2_w : w_c * d + wbar_p = P₂ * u_c + Q₂ := h_uc_r.2.1.1.1
  have h_u2_s : s_c * d + sbar_p = P₃ * u_c + Q₃ := h_uc_r.2.1.1.2
  clear h_uc_r
  have h_br := unimodular_and_cofactor_sum_determinant_bridge_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_v1_u1_w : w_a * b + v_c * d = (w_a * b + v_q) + P₂ * (r_c - 1) := h_br.1.1.1
  have h_v1_u1_s : s_a * b + z_c * d = (s_a * b + z_q) + P₃ * (r_c - 1) := h_br.1.1.2
  have h_v2_u2_w : wbar_a * b + w_c * d = (w_c * d + wbar_p) + Q₂ * (tbar_a - 1) := h_br.1.2.1
  have h_v2_u2_s : sbar_a * b + s_c * d = (s_c * d + sbar_p) + Q₃ * (tbar_a - 1) := h_br.1.2.2
  clear h_br
  have h_rc1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel h_rc_ge
  have h_tbar1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel h_tbar_ge
  -- 1. Direct SL₂(ℤ) remainder parametrization of V₁ and V₂
  have h_v1_w : w_a * b + v_c * d = Q₂ * t_a + P₂ * r_c := by
    calc w_a * b + v_c * d = (Q₂ * t_a + P₂) + P₂ * (r_c - 1) := by rw [h_v1_u1_w, h_u1_w]
    _ = Q₂ * t_a + P₂ * (r_c - 1 + 1) := by ring
    _ = Q₂ * t_a + P₂ * r_c := by rw [h_rc1]
  have h_v1_s : s_a * b + z_c * d = Q₃ * t_a + P₃ * r_c := by
    calc s_a * b + z_c * d = (Q₃ * t_a + P₃) + P₃ * (r_c - 1) := by rw [h_v1_u1_s, h_u1_s]
    _ = Q₃ * t_a + P₃ * (r_c - 1 + 1) := by ring
    _ = Q₃ * t_a + P₃ * r_c := by rw [h_rc1]
  have h_v2_w : wbar_a * b + w_c * d = Q₂ * tbar_a + P₂ * u_c := by
    calc wbar_a * b + w_c * d = (P₂ * u_c + Q₂) + Q₂ * (tbar_a - 1) := by rw [h_v2_u2_w, h_u2_w]
    _ = Q₂ * (tbar_a - 1 + 1) + P₂ * u_c := by ring
    _ = Q₂ * tbar_a + P₂ * u_c := by rw [h_tbar1]
  have h_v2_s : sbar_a * b + s_c * d = Q₃ * tbar_a + P₃ * u_c := by
    calc sbar_a * b + s_c * d = (P₃ * u_c + Q₃) + Q₃ * (tbar_a - 1) := by rw [h_v2_u2_s, h_u2_s]
    _ = Q₃ * (tbar_a - 1 + 1) + P₃ * u_c := by ring
    _ = Q₃ * tbar_a + P₃ * u_c := by rw [h_tbar1]
  -- 2. Exact convergent determinant equations of U₁, U₂, V₁, V₂, M
  -- General SL₂(ℤ) lemma for (x, y) = (Q₂ * u + P₂ * v, Q₃ * u + P₃ * v)
  have h_sl2_Q : ∀ u v : ℕ, (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := by
    intro u v
    calc (Q₃ * u + P₃ * v) * Q₂ = Q₃ * Q₂ * u + (P₃ * Q₂) * v := by ring
    _ = Q₃ * Q₂ * u + (Q₃ * P₂ + 1) * v := by rw [h_det3]
    _ = (Q₂ * u + P₂ * v) * Q₃ + v := by ring
  have h_sl2_P : ∀ u v : ℕ, (Q₃ * u + P₃ * v) * P₂ + u = (Q₂ * u + P₂ * v) * P₃ := by
    intro u v
    calc (Q₃ * u + P₃ * v) * P₂ + u = (Q₃ * P₂ + 1) * u + P₃ * P₂ * v := by ring
    _ = (P₃ * Q₂) * u + P₃ * P₂ * v := by rw [← h_det3]
    _ = (Q₂ * u + P₂ * v) * P₃ := by ring
  have h_u1_detQ : (s_a * b + z_q) * Q₂ = (w_a * b + v_q) * Q₃ + 1 := by
    have h := h_sl2_Q t_a 1
    rw [mul_one, mul_one] at h
    rw [h_u1_w, h_u1_s, h]
  have h_u1_detP : (s_a * b + z_q) * P₂ + t_a = (w_a * b + v_q) * P₃ := by
    have h := h_sl2_P t_a 1
    rw [mul_one, mul_one] at h
    rw [h_u1_w, h_u1_s, h]
  have h_u2_detQ : (s_c * d + sbar_p) * Q₂ = (w_c * d + wbar_p) * Q₃ + u_c := by
    have h := h_sl2_Q 1 u_c
    rw [mul_one, mul_one, add_comm Q₂ (P₂ * u_c), add_comm Q₃ (P₃ * u_c)] at h
    rw [h_u2_w, h_u2_s, h]
  have h_u2_detP : (s_c * d + sbar_p) * P₂ + 1 = (w_c * d + wbar_p) * P₃ := by
    have h := h_sl2_P 1 u_c
    rw [mul_one, mul_one, add_comm Q₂ (P₂ * u_c), add_comm Q₃ (P₃ * u_c)] at h
    rw [h_u2_w, h_u2_s, h]
  have h_v1_detQ : (s_a * b + z_c * d) * Q₂ = (w_a * b + v_c * d) * Q₃ + r_c := by
    rw [h_v1_w, h_v1_s]; exact h_sl2_Q t_a r_c
  have h_v1_detP : (s_a * b + z_c * d) * P₂ + t_a = (w_a * b + v_c * d) * P₃ := by
    rw [h_v1_w, h_v1_s]; exact h_sl2_P t_a r_c
  have h_v2_detQ : (sbar_a * b + s_c * d) * Q₂ = (wbar_a * b + w_c * d) * Q₃ + u_c := by
    rw [h_v2_w, h_v2_s]; exact h_sl2_Q tbar_a u_c
  have h_v2_detP : (sbar_a * b + s_c * d) * P₂ + tbar_a = (wbar_a * b + w_c * d) * P₃ := by
    rw [h_v2_w, h_v2_s]; exact h_sl2_P tbar_a u_c
  have h_m_detQ : (Q₃ * b + P₃ * d) * Q₂ = (Q₂ * b + P₂ * d) * Q₃ + d := h_sl2_Q b d
  have h_m_detP : (Q₃ * b + P₃ * d) * P₂ + b = (Q₂ * b + P₂ * d) * P₃ := h_sl2_P b d
  -- 3. Exact SL₂(ℤ) GCD preservation and unimodular coprimality
  have h_sl2_gcd : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · have hP : (Q₃ * u + P₃ * v) * P₂ + u = (Q₂ * u + P₂ * v) * P₃ := h_sl2_P u v
        have hd1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₃ * u + P₃ * v) * P₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) P₂
        have hd2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₂ * u + P₂ * v) * P₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) P₃
        exact (Nat.dvd_add_right hd1).mp (hP ▸ hd2)
      · have hQ : (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := h_sl2_Q u v
        have hd1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₂ * u + P₂ * v) * Q₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) Q₃
        have hd2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₃ * u + P₃ * v) * Q₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) Q₂
        exact (Nat.dvd_add_right hd1).mp (hQ ▸ hd2)
    · apply Nat.dvd_gcd
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₂)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₂)
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₃)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₃)
  have h_cop_u1 : Nat.Coprime (w_a * b + v_q) (s_a * b + z_q) := by
    rw [Nat.Coprime, h_u1_w, h_u1_s]
    have h := h_sl2_gcd t_a 1
    rw [mul_one, mul_one, Nat.gcd_one_right] at h
    exact h
  have h_cop_u2 : Nat.Coprime (w_c * d + wbar_p) (s_c * d + sbar_p) := by
    rw [Nat.Coprime, h_u2_w, h_u2_s, add_comm (P₂ * u_c) Q₂, add_comm (P₃ * u_c) Q₃]
    have h := h_sl2_gcd 1 u_c
    rw [mul_one, mul_one, Nat.gcd_one_left] at h
    exact h
  have h_gcd_v1 : Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d) = Nat.gcd t_a r_c := by
    rw [h_v1_w, h_v1_s]; exact h_sl2_gcd t_a r_c
  have h_gcd_v2 : Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d) = Nat.gcd tbar_a u_c := by
    rw [h_v2_w, h_v2_s]; exact h_sl2_gcd tbar_a u_c
  have h_gcd_m : Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d) = Nat.gcd b d := h_sl2_gcd b d
  -- 4. Five equivalent forms of det(V₂, V₁) and exact collinearity equivalences
  have h_rem_id1 : b * r_c + t_a * u_c = d * t_a + tbar_a * r_c := by
    calc b * r_c + t_a * u_c = (t_a + tbar_a) * r_c + t_a * u_c := by rw [← h_ta_tbar]
    _ = (r_c + u_c) * t_a + tbar_a * r_c := by ring
    _ = d * t_a + tbar_a * r_c := by rw [h_rc_uc]
  have h_rem_id2 : d * tbar_a + t_a * u_c = b * u_c + tbar_a * r_c := by
    calc d * tbar_a + t_a * u_c = (r_c + u_c) * tbar_a + t_a * u_c := by rw [← h_rc_uc]
    _ = (t_a + tbar_a) * u_c + tbar_a * r_c := by ring
    _ = b * u_c + tbar_a * r_c := by rw [h_ta_tbar]
  have h_det_v1_v2_rem :
      (s_a * b + z_c * d) * (wbar_a * b + w_c * d) + t_a * u_c =
        (w_a * b + v_c * d) * (sbar_a * b + s_c * d) + tbar_a * r_c := by
    rw [h_v1_w, h_v1_s, h_v2_w, h_v2_s]
    calc (Q₃ * t_a + P₃ * r_c) * (Q₂ * tbar_a + P₂ * u_c) + t_a * u_c
      _ = Q₃ * Q₂ * t_a * tbar_a + (Q₃ * P₂ + 1) * (t_a * u_c) +
            (P₃ * Q₂) * (r_c * tbar_a) + P₃ * P₂ * r_c * u_c := by ring
      _ = Q₃ * Q₂ * t_a * tbar_a + (P₃ * Q₂) * (t_a * u_c) +
            (Q₃ * P₂ + 1) * (r_c * tbar_a) + P₃ * P₂ * r_c * u_c := by rw [h_det3]
      _ = (Q₂ * t_a + P₂ * r_c) * (Q₃ * tbar_a + P₃ * u_c) + tbar_a * r_c := by ring
  have h_det_v1_v2_br :
      (s_a * b + z_c * d) * (wbar_a * b + w_c * d) + d * t_a =
        (w_a * b + v_c * d) * (sbar_a * b + s_c * d) + b * r_c := by
    linarith only [h_det_v1_v2_rem, h_rem_id1]
  have h_det_v1_v2_bu :
      (s_a * b + z_c * d) * (wbar_a * b + w_c * d) + b * u_c =
        (w_a * b + v_c * d) * (sbar_a * b + s_c * d) + d * tbar_a := by
    linarith only [h_det_v1_v2_rem, h_rem_id2]
  have h_det_v1_v2_glob :
      (s_a * b + z_c * d) * (wbar_a * b + w_c * d) + q * d + k_c * (b * d) =
        (w_a * b + v_c * d) * (sbar_a * b + s_c * d) + p * b + q_a * (b * d) := by
    have h1 : q * d = q_a * (b * d) + d * t_a := by
      calc q * d = (b * q_a + t_a) * d := by rw [← h_bqa_ta]
      _ = q_a * (b * d) + d * t_a := by ring
    have h2 : p * b = k_c * (b * d) + b * r_c := by
      calc p * b = (d * k_c + r_c) * b := by rw [← h_rc_add]
      _ = k_c * (b * d) + b * r_c := by ring
    linarith only [h_det_v1_v2_br, h1, h2]
  have h_col_v1_v2 :
      (s_a * b + z_c * d) * (wbar_a * b + w_c * d) =
        (w_a * b + v_c * d) * (sbar_a * b + s_c * d) ↔ tbar_a * r_c = t_a * u_c := by
    constructor <;> intro h <;> linarith only [h_det_v1_v2_rem, h]
  have h_col_br : tbar_a * r_c = t_a * u_c ↔ b * r_c = d * t_a := by
    constructor <;> intro h <;> linarith only [h_rem_id1, h]
  have h_col_bu : tbar_a * r_c = t_a * u_c ↔ d * tbar_a = b * u_c := by
    constructor <;> intro h <;> linarith only [h_rem_id2, h]
  exact ⟨⟨⟨h_v1_w, h_v1_s⟩, ⟨h_v2_w, h_v2_s⟩⟩,
    ⟨⟨h_u1_detQ, h_u1_detP⟩, ⟨h_u2_detQ, h_u2_detP⟩,
     ⟨h_v1_detQ, h_v1_detP⟩, ⟨h_v2_detQ, h_v2_detP⟩,
     ⟨h_m_detQ, h_m_detP⟩⟩,
    ⟨h_cop_u1, h_cop_u2, h_gcd_v1, h_gcd_v2, h_gcd_m⟩,
    ⟨⟨h_rem_id1, h_rem_id2⟩,
     ⟨h_det_v1_v2_rem, h_det_v1_v2_br, h_det_v1_v2_bu, h_det_v1_v2_glob⟩,
     ⟨h_col_v1_v2, h_col_br, h_col_bu⟩⟩⟩

/-- **Reduced Mirror Uncoupled Cross-Determinants for $(A_1, B_1)$, $(A_2, B_2)$ and
    Doubly-Uncoupled Sum Vectors $S_A = A_1 + A_2$, $S_B = B_1 + B_2$**:
    Under the hypotheses of `off_diagonal_unimodular_matrix_and_gcd_preservation_of_lt_Q₃`,
    1. **Reduced Mirror Cross-Determinants & Collinearity Criteria for $(A_1, B_1)$ and $(A_2, B_2)$**:
       $$(s_a b + P_3 d)(Q_2 b + w_c d) + b q_a r_c =
         (w_a b + P_2 d)(Q_3 b + s_c d) + (p + d)\bar{t}_a,$$
       $$(s_a b + P_3 d)(Q_2 b + w_c d) + (q - b) r_c =
         (w_a b + P_2 d)(Q_3 b + s_c d) + d p_c \bar{t}_a,$$
       $$(\bar{s}_a b + P_3 d)(Q_2 b + v_c d) + d k_c t_a =
         (\bar{w}_a b + P_2 d)(Q_3 b + z_c d) + (q + b) u_c,$$
       $$(s_a b + P_3 d)(Q_2 b + w_c d) = (w_a b + P_2 d)(Q_3 b + s_c d) \iff
         (q - b) r_c = d p_c \bar{t}_a \iff b q_a r_c = (p + d)\bar{t}_a,$$
       $$(\bar{s}_a b + P_3 d)(Q_2 b + v_c d) = (\bar{w}_a b + P_2 d)(Q_3 b + z_c d) \iff
         d k_c t_a = (q + b) u_c.$$
    2. **Doubly-Uncoupled Sum Vectors $S_A = A_1 + A_2$ and $S_B = B_1 + B_2$**:
       $$(w_a b + P_2 d) + (\bar{w}_a b + P_2 d) = Q_2 b + 2 P_2 d, \quad
         (s_a b + P_3 d) + (\bar{s}_a b + P_3 d) = Q_3 b + 2 P_3 d,$$
       $$(Q_2 b + w_c d) + (Q_2 b + v_c d) = 2 Q_2 b + P_2 d, \quad
         (Q_3 b + s_c d) + (Q_3 b + z_c d) = 2 Q_3 b + P_3 d,$$
       $$(Q_2 b + 2 P_2 d) + (2 Q_2 b + P_2 d) = 3(Q_2 b + P_2 d), \quad
         (Q_3 b + 2 P_3 d) + (2 Q_3 b + P_3 d) = 3(Q_3 b + P_3 d).$$
    3. **Convergent Determinants & $\mathrm{SL}_2(\mathbb{Z})$ GCD Preservation of $S_A$ and $S_B$**:
       $$(Q_3 b + 2 P_3 d) Q_2 = (Q_2 b + 2 P_2 d) Q_3 + 2 d, \quad
         (Q_3 b + 2 P_3 d) P_2 + b = (Q_2 b + 2 P_2 d) P_3,$$
       $$(2 Q_3 b + P_3 d) Q_2 = (2 Q_2 b + P_2 d) Q_3 + d, \quad
         (2 Q_3 b + P_3 d) P_2 + 2 b = (2 Q_2 b + P_2 d) P_3,$$
       $$\gcd(Q_2 b + 2 P_2 d, Q_3 b + 2 P_3 d) = \gcd(b, 2 d), \quad
         \gcd(2 Q_2 b + P_2 d, 2 Q_3 b + P_3 d) = \gcd(2 b, d).$$
    4. **Pairwise Cross-Determinants and Strict Slope Ordering $\text{slope}(S_B) < \text{slope}(M) < \text{slope}(S_A)$**:
       $$(Q_3 b + P_3 d)(2 Q_2 b + P_2 d) = (Q_2 b + P_2 d)(2 Q_3 b + P_3 d) + b d,$$
       $$(Q_3 b + 2 P_3 d)(Q_2 b + P_2 d) = (Q_2 b + 2 P_2 d)(Q_3 b + P_3 d) + b d,$$
       $$(Q_3 b + 2 P_3 d)(2 Q_2 b + P_2 d) = (Q_2 b + 2 P_2 d)(2 Q_3 b + P_3 d) + 3(b d).$$ -/
theorem mirror_uncoupled_cross_determinants_and_doubly_uncoupled_sums_of_lt_Q₃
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
    -- 1. Reduced mirror cross-determinants & collinearity criteria for (A₁, B₁) and (A₂, B₂)
    (((s_a * b + P₃ * d) * (Q₂ * b + w_c * d) + b * q_a * r_c =
        (w_a * b + P₂ * d) * (Q₃ * b + s_c * d) + (p + d) * tbar_a ∧
      (s_a * b + P₃ * d) * (Q₂ * b + w_c * d) + (q - b) * r_c =
        (w_a * b + P₂ * d) * (Q₃ * b + s_c * d) + d * p_c * tbar_a ∧
      (sbar_a * b + P₃ * d) * (Q₂ * b + v_c * d) + d * k_c * t_a =
        (wbar_a * b + P₂ * d) * (Q₃ * b + z_c * d) + (q + b) * u_c) ∧
     (((s_a * b + P₃ * d) * (Q₂ * b + w_c * d) =
         (w_a * b + P₂ * d) * (Q₃ * b + s_c * d) ↔ (q - b) * r_c = d * p_c * tbar_a) ∧
      ((q - b) * r_c = d * p_c * tbar_a ↔ b * q_a * r_c = (p + d) * tbar_a) ∧
      ((sbar_a * b + P₃ * d) * (Q₂ * b + v_c * d) =
         (wbar_a * b + P₂ * d) * (Q₃ * b + z_c * d) ↔ d * k_c * t_a = (q + b) * u_c))) ∧
    -- 2. Doubly-uncoupled sum vectors S_A = A₁ + A₂ and S_B = B₁ + B₂
    (((w_a * b + P₂ * d) + (wbar_a * b + P₂ * d) = Q₂ * b + 2 * P₂ * d ∧
      (s_a * b + P₃ * d) + (sbar_a * b + P₃ * d) = Q₃ * b + 2 * P₃ * d) ∧
     ((Q₂ * b + w_c * d) + (Q₂ * b + v_c * d) = 2 * Q₂ * b + P₂ * d ∧
      (Q₃ * b + s_c * d) + (Q₃ * b + z_c * d) = 2 * Q₃ * b + P₃ * d) ∧
     ((Q₂ * b + 2 * P₂ * d) + (2 * Q₂ * b + P₂ * d) = 3 * (Q₂ * b + P₂ * d) ∧
      (Q₃ * b + 2 * P₃ * d) + (2 * Q₃ * b + P₃ * d) = 3 * (Q₃ * b + P₃ * d))) ∧
    -- 3. Convergent determinants & SL₂(ℤ) GCD preservation of S_A and S_B
    (((Q₃ * b + 2 * P₃ * d) * Q₂ = (Q₂ * b + 2 * P₂ * d) * Q₃ + 2 * d ∧
      (Q₃ * b + 2 * P₃ * d) * P₂ + b = (Q₂ * b + 2 * P₂ * d) * P₃) ∧
     ((2 * Q₃ * b + P₃ * d) * Q₂ = (2 * Q₂ * b + P₂ * d) * Q₃ + d ∧
      (2 * Q₃ * b + P₃ * d) * P₂ + 2 * b = (2 * Q₂ * b + P₂ * d) * P₃) ∧
     (Nat.gcd (Q₂ * b + 2 * P₂ * d) (Q₃ * b + 2 * P₃ * d) = Nat.gcd b (2 * d) ∧
      Nat.gcd (2 * Q₂ * b + P₂ * d) (2 * Q₃ * b + P₃ * d) = Nat.gcd (2 * b) d)) ∧
    -- 4. Pairwise cross-determinants and strict slope ordering slope(S_B) < slope(M) < slope(S_A)
    (((Q₃ * b + P₃ * d) * (2 * Q₂ * b + P₂ * d) =
        (Q₂ * b + P₂ * d) * (2 * Q₃ * b + P₃ * d) + b * d ∧
      (Q₂ * b + P₂ * d) * (2 * Q₃ * b + P₃ * d) <
        (Q₃ * b + P₃ * d) * (2 * Q₂ * b + P₂ * d)) ∧
     ((Q₃ * b + 2 * P₃ * d) * (Q₂ * b + P₂ * d) =
        (Q₂ * b + 2 * P₂ * d) * (Q₃ * b + P₃ * d) + b * d ∧
      (Q₂ * b + 2 * P₂ * d) * (Q₃ * b + P₃ * d) <
        (Q₃ * b + 2 * P₃ * d) * (Q₂ * b + P₂ * d)) ∧
     ((Q₃ * b + 2 * P₃ * d) * (2 * Q₂ * b + P₂ * d) =
        (Q₂ * b + 2 * P₂ * d) * (2 * Q₃ * b + P₃ * d) + 3 * (b * d) ∧
      (Q₂ * b + 2 * P₂ * d) * (2 * Q₃ * b + P₃ * d) <
        (Q₃ * b + 2 * P₃ * d) * (2 * Q₂ * b + P₂ * d))) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by nlinarith [h_det3, Nat.mul_pos hQ₃ hP₂]
  have h_wa_wbar : w_a + wbar_a = Q₂ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₂).le
  have h_sa_sbar : s_a + sbar_a = Q₃ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₃).le
  have h_vc_wc : w_c + v_c = P₂ := Nat.sub_add_cancel (Nat.mod_lt _ hP₂).le
  have h_zc_sc : s_c + z_c = P₃ := Nat.sub_add_cancel (Nat.mod_lt _ hP₃).le
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_rc_uc : r_c + u_c = d := h_jd.1.2.1
  have h_rc_add : d * k_c + r_c = p := h_jd.1.2.2.2.2
  clear h_jd
  have h_mir := uncoupled_cross_domain_determinants_and_mirror_symmetry_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_a1_b1_raw :
      (s_a * b + P₃ * d) * (Q₂ * b + w_c * d) + q * r_c =
        (w_a * b + P₂ * d) * (Q₃ * b + s_c * d) + (p + d) * tbar_a + t_a * r_c :=
    h_mir.2.2.1
  have h_a2_b2_raw :
      (sbar_a * b + P₃ * d) * (Q₂ * b + v_c * d) + p * t_a =
        (wbar_a * b + P₂ * d) * (Q₃ * b + z_c * d) + (q + b) * u_c + t_a * r_c :=
    h_mir.2.2.2
  clear h_mir
  have h_shf := primal_dual_quotient_shifts_and_uncoupled_slope_ordering_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_qb_tbar : (q - b) + tbar_a = b * q_a := h_shf.1.2.1
  have h_puc_dk : p + u_c = d * k_c + d := h_shf.1.2.2.2
  clear h_shf
  have h_pc_def : p_c = k_c + 1 := rfl
  have h_p_uc : p + u_c = d * p_c := by
    have h1 : d * p_c = d * k_c + d := by rw [h_pc_def]; ring
    linarith only [h_puc_dk, h1]
  -- 1. Reduced mirror cross-determinants & collinearity criteria for (A₁, B₁) and (A₂, B₂)
  have h_a1_b1_red1 :
      (s_a * b + P₃ * d) * (Q₂ * b + w_c * d) + b * q_a * r_c =
        (w_a * b + P₂ * d) * (Q₃ * b + s_c * d) + (p + d) * tbar_a := by
    have h1 : q * r_c = b * q_a * r_c + t_a * r_c := by
      calc q * r_c = (b * q_a + t_a) * r_c := by rw [← h_bqa_ta]
      _ = b * q_a * r_c + t_a * r_c := by ring
    linarith only [h_a1_b1_raw, h1]
  have h_bqa_rc_diff :
      b * q_a * r_c + d * p_c * tbar_a = (q - b) * r_c + (p + d) * tbar_a := by
    calc b * q_a * r_c + d * p_c * tbar_a =
          ((q - b) + tbar_a) * r_c + (p + u_c) * tbar_a := by rw [← h_qb_tbar, ← h_p_uc]
    _ = (q - b) * r_c + (p + (r_c + u_c)) * tbar_a := by ring
    _ = (q - b) * r_c + (p + d) * tbar_a := by rw [h_rc_uc]
  have h_a1_b1_red2 :
      (s_a * b + P₃ * d) * (Q₂ * b + w_c * d) + (q - b) * r_c =
        (w_a * b + P₂ * d) * (Q₃ * b + s_c * d) + d * p_c * tbar_a := by
    linarith only [h_a1_b1_red1, h_bqa_rc_diff]
  have h_a2_b2_red :
      (sbar_a * b + P₃ * d) * (Q₂ * b + v_c * d) + d * k_c * t_a =
        (wbar_a * b + P₂ * d) * (Q₃ * b + z_c * d) + (q + b) * u_c := by
    have h1 : p * t_a = d * k_c * t_a + t_a * r_c := by
      calc p * t_a = (d * k_c + r_c) * t_a := by rw [← h_rc_add]
      _ = d * k_c * t_a + t_a * r_c := by ring
    linarith only [h_a2_b2_raw, h1]
  have h_col_a1_b1 :
      (s_a * b + P₃ * d) * (Q₂ * b + w_c * d) =
        (w_a * b + P₂ * d) * (Q₃ * b + s_c * d) ↔ (q - b) * r_c = d * p_c * tbar_a := by
    constructor <;> intro h <;> linarith only [h_a1_b1_red2, h]
  have h_col_a1_b1_eq :
      (q - b) * r_c = d * p_c * tbar_a ↔ b * q_a * r_c = (p + d) * tbar_a := by
    constructor <;> intro h <;> linarith only [h_bqa_rc_diff, h]
  have h_col_a2_b2 :
      (sbar_a * b + P₃ * d) * (Q₂ * b + v_c * d) =
        (wbar_a * b + P₂ * d) * (Q₃ * b + z_c * d) ↔ d * k_c * t_a = (q + b) * u_c := by
    constructor <;> intro h <;> linarith only [h_a2_b2_red, h]
  -- 2. Doubly-uncoupled sum vectors S_A = A₁ + A₂ and S_B = B₁ + B₂
  have h_sa_w : (w_a * b + P₂ * d) + (wbar_a * b + P₂ * d) = Q₂ * b + 2 * P₂ * d := by
    calc (w_a * b + P₂ * d) + (wbar_a * b + P₂ * d) = (w_a + wbar_a) * b + 2 * P₂ * d := by ring
    _ = Q₂ * b + 2 * P₂ * d := by rw [h_wa_wbar]
  have h_sa_s : (s_a * b + P₃ * d) + (sbar_a * b + P₃ * d) = Q₃ * b + 2 * P₃ * d := by
    calc (s_a * b + P₃ * d) + (sbar_a * b + P₃ * d) = (s_a + sbar_a) * b + 2 * P₃ * d := by ring
    _ = Q₃ * b + 2 * P₃ * d := by rw [h_sa_sbar]
  have h_sb_w : (Q₂ * b + w_c * d) + (Q₂ * b + v_c * d) = 2 * Q₂ * b + P₂ * d := by
    calc (Q₂ * b + w_c * d) + (Q₂ * b + v_c * d) = 2 * Q₂ * b + (w_c + v_c) * d := by ring
    _ = 2 * Q₂ * b + P₂ * d := by rw [h_vc_wc]
  have h_sb_s : (Q₃ * b + s_c * d) + (Q₃ * b + z_c * d) = 2 * Q₃ * b + P₃ * d := by
    calc (Q₃ * b + s_c * d) + (Q₃ * b + z_c * d) = 2 * Q₃ * b + (s_c + z_c) * d := by ring
    _ = 2 * Q₃ * b + P₃ * d := by rw [h_zc_sc]
  have h_sab_w : (Q₂ * b + 2 * P₂ * d) + (2 * Q₂ * b + P₂ * d) = 3 * (Q₂ * b + P₂ * d) := by ring
  have h_sab_s : (Q₃ * b + 2 * P₃ * d) + (2 * Q₃ * b + P₃ * d) = 3 * (Q₃ * b + P₃ * d) := by ring
  -- 3. Convergent determinants & SL₂(ℤ) GCD preservation of S_A and S_B
  have h_sl2_Q : ∀ u v : ℕ, (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := by
    intro u v
    calc (Q₃ * u + P₃ * v) * Q₂ = Q₃ * Q₂ * u + (P₃ * Q₂) * v := by ring
    _ = Q₃ * Q₂ * u + (Q₃ * P₂ + 1) * v := by rw [h_det3]
    _ = (Q₂ * u + P₂ * v) * Q₃ + v := by ring
  have h_sl2_P : ∀ u v : ℕ, (Q₃ * u + P₃ * v) * P₂ + u = (Q₂ * u + P₂ * v) * P₃ := by
    intro u v
    calc (Q₃ * u + P₃ * v) * P₂ + u = (Q₃ * P₂ + 1) * u + P₃ * P₂ * v := by ring
    _ = (P₃ * Q₂) * u + P₃ * P₂ * v := by rw [← h_det3]
    _ = (Q₂ * u + P₂ * v) * P₃ := by ring
  have h_sl2_gcd : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · have hP : (Q₃ * u + P₃ * v) * P₂ + u = (Q₂ * u + P₂ * v) * P₃ := h_sl2_P u v
        have hd1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₃ * u + P₃ * v) * P₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) P₂
        have hd2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₂ * u + P₂ * v) * P₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) P₃
        exact (Nat.dvd_add_right hd1).mp (hP ▸ hd2)
      · have hQ : (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := h_sl2_Q u v
        have hd1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₂ * u + P₂ * v) * Q₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) Q₃
        have hd2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₃ * u + P₃ * v) * Q₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) Q₂
        exact (Nat.dvd_add_right hd1).mp (hQ ▸ hd2)
    · apply Nat.dvd_gcd
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₂)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₂)
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₃)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₃)
  have h_sa_rw_w : Q₂ * b + 2 * P₂ * d = Q₂ * b + P₂ * (2 * d) := by ring
  have h_sa_rw_s : Q₃ * b + 2 * P₃ * d = Q₃ * b + P₃ * (2 * d) := by ring
  have h_sb_rw_w : 2 * Q₂ * b + P₂ * d = Q₂ * (2 * b) + P₂ * d := by ring
  have h_sb_rw_s : 2 * Q₃ * b + P₃ * d = Q₃ * (2 * b) + P₃ * d := by ring
  have h_sa_detQ : (Q₃ * b + 2 * P₃ * d) * Q₂ = (Q₂ * b + 2 * P₂ * d) * Q₃ + 2 * d := by
    rw [h_sa_rw_w, h_sa_rw_s]; exact h_sl2_Q b (2 * d)
  have h_sa_detP : (Q₃ * b + 2 * P₃ * d) * P₂ + b = (Q₂ * b + 2 * P₂ * d) * P₃ := by
    rw [h_sa_rw_w, h_sa_rw_s]; exact h_sl2_P b (2 * d)
  have h_sb_detQ : (2 * Q₃ * b + P₃ * d) * Q₂ = (2 * Q₂ * b + P₂ * d) * Q₃ + d := by
    rw [h_sb_rw_w, h_sb_rw_s]; exact h_sl2_Q (2 * b) d
  have h_sb_detP : (2 * Q₃ * b + P₃ * d) * P₂ + 2 * b = (2 * Q₂ * b + P₂ * d) * P₃ := by
    rw [h_sb_rw_w, h_sb_rw_s]; exact h_sl2_P (2 * b) d
  have h_gcd_sa : Nat.gcd (Q₂ * b + 2 * P₂ * d) (Q₃ * b + 2 * P₃ * d) = Nat.gcd b (2 * d) := by
    rw [h_sa_rw_w, h_sa_rw_s]; exact h_sl2_gcd b (2 * d)
  have h_gcd_sb : Nat.gcd (2 * Q₂ * b + P₂ * d) (2 * Q₃ * b + P₃ * d) = Nat.gcd (2 * b) d := by
    rw [h_sb_rw_w, h_sb_rw_s]; exact h_sl2_gcd (2 * b) d
  -- 4. Pairwise cross-determinants and strict slope ordering slope(S_B) < slope(M) < slope(S_A)
  have hbd_pos : 0 < b * d := Nat.mul_pos hb_pos hd_pos
  have h_det_m_sb :
      (Q₃ * b + P₃ * d) * (2 * Q₂ * b + P₂ * d) =
        (Q₂ * b + P₂ * d) * (2 * Q₃ * b + P₃ * d) + b * d := by
    calc (Q₃ * b + P₃ * d) * (2 * Q₂ * b + P₂ * d)
      _ = 2 * Q₃ * Q₂ * b * b + (Q₃ * P₂ + 2 * (P₃ * Q₂)) * (b * d) + P₃ * P₂ * d * d := by ring
      _ = 2 * Q₃ * Q₂ * b * b + (Q₃ * P₂ + 2 * (Q₃ * P₂ + 1)) * (b * d) + P₃ * P₂ * d * d := by
            rw [h_det3]
      _ = 2 * Q₃ * Q₂ * b * b + (2 * Q₃ * P₂ + (Q₃ * P₂ + 1) + 1) * (b * d) + P₃ * P₂ * d * d := by
            ring
      _ = 2 * Q₃ * Q₂ * b * b + (2 * Q₃ * P₂ + P₃ * Q₂ + 1) * (b * d) + P₃ * P₂ * d * d := by
            rw [← h_det3]
      _ = (Q₂ * b + P₂ * d) * (2 * Q₃ * b + P₃ * d) + b * d := by ring
  have h_lt_m_sb :
      (Q₂ * b + P₂ * d) * (2 * Q₃ * b + P₃ * d) <
        (Q₃ * b + P₃ * d) * (2 * Q₂ * b + P₂ * d) := by
    linarith only [h_det_m_sb, hbd_pos]
  have h_det_sa_m :
      (Q₃ * b + 2 * P₃ * d) * (Q₂ * b + P₂ * d) =
        (Q₂ * b + 2 * P₂ * d) * (Q₃ * b + P₃ * d) + b * d := by
    calc (Q₃ * b + 2 * P₃ * d) * (Q₂ * b + P₂ * d)
      _ = Q₃ * Q₂ * b * b + (Q₃ * P₂ + 2 * (P₃ * Q₂)) * (b * d) + 2 * P₃ * P₂ * d * d := by ring
      _ = Q₃ * Q₂ * b * b + (Q₃ * P₂ + 2 * (Q₃ * P₂ + 1)) * (b * d) + 2 * P₃ * P₂ * d * d := by
            rw [h_det3]
      _ = Q₃ * Q₂ * b * b + (2 * Q₃ * P₂ + (Q₃ * P₂ + 1) + 1) * (b * d) + 2 * P₃ * P₂ * d * d := by
            ring
      _ = Q₃ * Q₂ * b * b + (2 * Q₃ * P₂ + P₃ * Q₂ + 1) * (b * d) + 2 * P₃ * P₂ * d * d := by
            rw [← h_det3]
      _ = (Q₂ * b + 2 * P₂ * d) * (Q₃ * b + P₃ * d) + b * d := by ring
  have h_lt_sa_m :
      (Q₂ * b + 2 * P₂ * d) * (Q₃ * b + P₃ * d) <
        (Q₃ * b + 2 * P₃ * d) * (Q₂ * b + P₂ * d) := by
    linarith only [h_det_sa_m, hbd_pos]
  have h_det_sa_sb :
      (Q₃ * b + 2 * P₃ * d) * (2 * Q₂ * b + P₂ * d) =
        (Q₂ * b + 2 * P₂ * d) * (2 * Q₃ * b + P₃ * d) + 3 * (b * d) := by
    calc (Q₃ * b + 2 * P₃ * d) * (2 * Q₂ * b + P₂ * d)
      _ = 2 * Q₃ * Q₂ * b * b + (Q₃ * P₂ + 4 * (P₃ * Q₂)) * (b * d) + 2 * P₃ * P₂ * d * d := by
            ring
      _ = 2 * Q₃ * Q₂ * b * b + (Q₃ * P₂ + 4 * (Q₃ * P₂ + 1)) * (b * d) + 2 * P₃ * P₂ * d * d := by
            rw [h_det3]
      _ = 2 * Q₃ * Q₂ * b * b + (4 * Q₃ * P₂ + (Q₃ * P₂ + 1) + 3) * (b * d) +
            2 * P₃ * P₂ * d * d := by ring
      _ = 2 * Q₃ * Q₂ * b * b + (4 * Q₃ * P₂ + P₃ * Q₂ + 3) * (b * d) + 2 * P₃ * P₂ * d * d := by
            rw [← h_det3]
      _ = (Q₂ * b + 2 * P₂ * d) * (2 * Q₃ * b + P₃ * d) + 3 * (b * d) := by ring
  have h_lt_sa_sb :
      (Q₂ * b + 2 * P₂ * d) * (2 * Q₃ * b + P₃ * d) <
        (Q₃ * b + 2 * P₃ * d) * (2 * Q₂ * b + P₂ * d) := by
    linarith only [h_det_sa_sb, hbd_pos]
  exact ⟨⟨⟨h_a1_b1_red1, h_a1_b1_red2, h_a2_b2_red⟩,
    ⟨h_col_a1_b1, h_col_a1_b1_eq, h_col_a2_b2⟩⟩,
    ⟨⟨h_sa_w, h_sa_s⟩, ⟨h_sb_w, h_sb_s⟩, ⟨h_sab_w, h_sab_s⟩⟩,
    ⟨⟨h_sa_detQ, h_sa_detP⟩, ⟨h_sb_detQ, h_sb_detP⟩, ⟨h_gcd_sa, h_gcd_sb⟩⟩,
    ⟨⟨h_det_m_sb, h_lt_m_sb⟩, ⟨h_det_sa_m, h_lt_sa_m⟩, ⟨h_det_sa_sb, h_lt_sa_sb⟩⟩⟩

/-- **Complement-Switched $\mathrm{SL}_2(\mathbb{Z})$ Remainder Vectors $R_1, R_2$,
    $(w_p, s_p)$-Shift Grid, and the Four-Corner Remainder GCD Lattice**:
    Under the hypotheses of `mirror_uncoupled_cross_determinants_and_doubly_uncoupled_sums_of_lt_Q₃`,
    let $R_1 = (Q_2 t_a + P_2 u_c, Q_3 t_a + P_3 u_c)$ and $R_2 = (Q_2 \bar{t}_a + P_2 r_c, Q_3 \bar{t}_a + P_3 r_c)$:
    1. **Exact $(w_p, s_p)$-Shift Decompositions of $D_1, D_2, A_1, A_2, B_1, B_2$**:
       $$\begin{aligned}
       w_a b + w_c d &= (Q_2 t_a + P_2 u_c) + 2 w_p, & s_a b + s_c d &= (Q_3 t_a + P_3 u_c) + 2 s_p, \\
       (\bar{w}_a b + v_c d) + 2 w_p &= Q_2 \bar{t}_a + P_2 r_c, & (\bar{s}_a b + z_c d) + 2 s_p &= Q_3 \bar{t}_a + P_3 r_c, \\
       w_a b + P_2 d &= (Q_2 t_a + P_2 d) + w_p, & s_a b + P_3 d &= (Q_3 t_a + P_3 d) + s_p, \\
       (\bar{w}_a b + P_2 d) + w_p &= Q_2 \bar{t}_a + P_2 d, & (\bar{s}_a b + P_3 d) + s_p &= Q_3 \bar{t}_a + P_3 d, \\
       Q_2 b + w_c d &= (Q_2 b + P_2 u_c) + w_p, & Q_3 b + s_c d &= (Q_3 b + P_3 u_c) + s_p, \\
       (Q_2 b + v_c d) + w_p &= Q_2 b + P_2 r_c, & (Q_3 b + z_c d) + s_p &= Q_3 b + P_3 r_c.
       \end{aligned}$$
    2. **$(w_p, s_p)$-Elimination Bridges and Sum Conservation of $R_1, R_2$**:
       $$(Q_2 t_a + P_2 u_c) + (Q_2 \bar{t}_a + P_2 r_c) = Q_2 b + P_2 d, \quad
         (Q_3 t_a + P_3 u_c) + (Q_3 \bar{t}_a + P_3 r_c) = Q_3 b + P_3 d,$$
       $$(w_a b + P_2 d) + Q_2 \bar{t}_a = (Q_2 b + w_c d) + P_2 r_c, \quad
         (s_a b + P_3 d) + Q_3 \bar{t}_a = (Q_3 b + s_c d) + P_3 r_c,$$
       $$(\bar{w}_a b + P_2 d) + Q_2 t_a = (Q_2 b + v_c d) + P_2 u_c, \quad
         (\bar{s}_a b + P_3 d) + Q_3 t_a = (Q_3 b + z_c d) + P_3 u_c.$$
    3. **Convergent Determinants & Complete Four-Corner $\mathrm{SL}_2(\mathbb{Z})$ Remainder GCD Lattice**:
       $$(Q_3 t_a + P_3 u_c) Q_2 = (Q_2 t_a + P_2 u_c) Q_3 + u_c, \quad
         (Q_3 t_a + P_3 u_c) P_2 + t_a = (Q_2 t_a + P_2 u_c) P_3,$$
       $$(Q_3 \bar{t}_a + P_3 r_c) Q_2 = (Q_2 \bar{t}_a + P_2 r_c) Q_3 + r_c, \quad
         (Q_3 \bar{t}_a + P_3 r_c) P_2 + \bar{t}_a = (Q_2 \bar{t}_a + P_2 r_c) P_3,$$
       $$\gcd(Q_2 t_a + P_2 u_c, Q_3 t_a + P_3 u_c) = \gcd(t_a, u_c), \quad
         \gcd(Q_2 \bar{t}_a + P_2 r_c, Q_3 \bar{t}_a + P_3 r_c) = \gcd(\bar{t}_a, r_c),$$
       $$\gcd(Q_2 t_a + P_2 d, Q_3 t_a + P_3 d) = \gcd(t_a, d), \quad
         \gcd(Q_2 \bar{t}_a + P_2 d, Q_3 \bar{t}_a + P_3 d) = \gcd(\bar{t}_a, d),$$
       $$\gcd(Q_2 b + P_2 u_c, Q_3 b + P_3 u_c) = \gcd(b, u_c), \quad
         \gcd(Q_2 b + P_2 r_c, Q_3 b + P_3 r_c) = \gcd(b, r_c).$$
    4. **Cross-Determinants of $\{R_1, R_2\}$ with One Another and with $\{V_1, V_2\}$**:
       $$(Q_3 t_a + P_3 u_c)(Q_2 \bar{t}_a + P_2 r_c) + t_a r_c =
         (Q_2 t_a + P_2 u_c)(Q_3 \bar{t}_a + P_3 r_c) + \bar{t}_a u_c,$$
       $$(Q_3 t_a + P_3 u_c)(w_a b + v_c d) + t_a r_c =
         (Q_2 t_a + P_2 u_c)(s_a b + z_c d) + t_a u_c,$$
       $$(Q_3 t_a + P_3 u_c)(\bar{w}_a b + w_c d) + t_a u_c =
         (Q_2 t_a + P_2 u_c)(\bar{s}_a b + s_c d) + \bar{t}_a u_c,$$
       $$(s_a b + z_c d)(Q_2 \bar{t}_a + P_2 r_c) + t_a r_c =
         (w_a b + v_c d)(Q_3 \bar{t}_a + P_3 r_c) + \bar{t}_a r_c,$$
       $$(Q_3 \bar{t}_a + P_3 r_c)(\bar{w}_a b + w_c d) + \bar{t}_a u_c =
         (Q_2 \bar{t}_a + P_2 r_c)(\bar{s}_a b + s_c d) + \bar{t}_a r_c.$$ -/
theorem complement_switched_remainder_vectors_and_four_gcd_lattice_of_lt_Q₃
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
    -- 1. Exact (w_p, s_p)-shift decompositions of D₁, D₂, A₁, A₂, B₁, B₂
    (((w_a * b + w_c * d = (Q₂ * t_a + P₂ * u_c) + 2 * w_p ∧
       s_a * b + s_c * d = (Q₃ * t_a + P₃ * u_c) + 2 * s_p) ∧
      ((wbar_a * b + v_c * d) + 2 * w_p = Q₂ * tbar_a + P₂ * r_c ∧
       (sbar_a * b + z_c * d) + 2 * s_p = Q₃ * tbar_a + P₃ * r_c)) ∧
     ((w_a * b + P₂ * d = (Q₂ * t_a + P₂ * d) + w_p ∧
       s_a * b + P₃ * d = (Q₃ * t_a + P₃ * d) + s_p) ∧
      ((wbar_a * b + P₂ * d) + w_p = Q₂ * tbar_a + P₂ * d ∧
       (sbar_a * b + P₃ * d) + s_p = Q₃ * tbar_a + P₃ * d)) ∧
     ((Q₂ * b + w_c * d = (Q₂ * b + P₂ * u_c) + w_p ∧
       Q₃ * b + s_c * d = (Q₃ * b + P₃ * u_c) + s_p) ∧
      ((Q₂ * b + v_c * d) + w_p = Q₂ * b + P₂ * r_c ∧
       (Q₃ * b + z_c * d) + s_p = Q₃ * b + P₃ * r_c))) ∧
    -- 2. (w_p, s_p)-elimination bridges and sum conservation of R₁, R₂
    (((Q₂ * t_a + P₂ * u_c) + (Q₂ * tbar_a + P₂ * r_c) = Q₂ * b + P₂ * d ∧
      (Q₃ * t_a + P₃ * u_c) + (Q₃ * tbar_a + P₃ * r_c) = Q₃ * b + P₃ * d) ∧
     ((w_a * b + P₂ * d) + Q₂ * tbar_a = (Q₂ * b + w_c * d) + P₂ * r_c ∧
      (s_a * b + P₃ * d) + Q₃ * tbar_a = (Q₃ * b + s_c * d) + P₃ * r_c) ∧
     ((wbar_a * b + P₂ * d) + Q₂ * t_a = (Q₂ * b + v_c * d) + P₂ * u_c ∧
      (sbar_a * b + P₃ * d) + Q₃ * t_a = (Q₃ * b + z_c * d) + P₃ * u_c)) ∧
    -- 3. Convergent determinants & complete four-corner SL₂(ℤ) remainder GCD lattice
    (((Q₃ * t_a + P₃ * u_c) * Q₂ = (Q₂ * t_a + P₂ * u_c) * Q₃ + u_c ∧
      (Q₃ * t_a + P₃ * u_c) * P₂ + t_a = (Q₂ * t_a + P₂ * u_c) * P₃) ∧
     ((Q₃ * tbar_a + P₃ * r_c) * Q₂ = (Q₂ * tbar_a + P₂ * r_c) * Q₃ + r_c ∧
      (Q₃ * tbar_a + P₃ * r_c) * P₂ + tbar_a = (Q₂ * tbar_a + P₂ * r_c) * P₃) ∧
     (Nat.gcd (Q₂ * t_a + P₂ * u_c) (Q₃ * t_a + P₃ * u_c) = Nat.gcd t_a u_c ∧
      Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c) = Nat.gcd tbar_a r_c ∧
      Nat.gcd (Q₂ * t_a + P₂ * d) (Q₃ * t_a + P₃ * d) = Nat.gcd t_a d ∧
      Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d) = Nat.gcd tbar_a d ∧
      Nat.gcd (Q₂ * b + P₂ * u_c) (Q₃ * b + P₃ * u_c) = Nat.gcd b u_c ∧
      Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c) = Nat.gcd b r_c)) ∧
    -- 4. Cross-determinants of {R₁, R₂} with one another and with {V₁, V₂}
    ((Q₃ * t_a + P₃ * u_c) * (Q₂ * tbar_a + P₂ * r_c) + t_a * r_c =
        (Q₂ * t_a + P₂ * u_c) * (Q₃ * tbar_a + P₃ * r_c) + tbar_a * u_c ∧
     (Q₃ * t_a + P₃ * u_c) * (w_a * b + v_c * d) + t_a * r_c =
        (Q₂ * t_a + P₂ * u_c) * (s_a * b + z_c * d) + t_a * u_c ∧
     (Q₃ * t_a + P₃ * u_c) * (wbar_a * b + w_c * d) + t_a * u_c =
        (Q₂ * t_a + P₂ * u_c) * (sbar_a * b + s_c * d) + tbar_a * u_c ∧
     (s_a * b + z_c * d) * (Q₂ * tbar_a + P₂ * r_c) + t_a * r_c =
        (w_a * b + v_c * d) * (Q₃ * tbar_a + P₃ * r_c) + tbar_a * r_c ∧
     (Q₃ * tbar_a + P₃ * r_c) * (wbar_a * b + w_c * d) + tbar_a * u_c =
        (Q₂ * tbar_a + P₂ * r_c) * (sbar_a * b + s_c * d) + tbar_a * r_c) := by
  intro q q_a w_a w_p s_a s_p wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_wab : w_a * b = Q₂ * t_a + w_p := h_pr.1.2.1.1
  have h_sab : s_a * b = Q₃ * t_a + s_p := h_pr.1.2.1.2
  clear h_pr
  have h_du := floor_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hd_pos hq_fac
  have h_wcd : w_c * d = P₂ * u_c + w_p := h_du.2.1.2.1.1
  have h_scd : s_c * d = P₃ * u_c + s_p := h_du.2.1.2.1.2
  clear h_du
  have h_comp := complementary_cofactor_coord_bridge_and_balance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_wbara : wbar_a * b + w_p = Q₂ * tbar_a := h_comp.1.1.1
  have h_sbara : sbar_a * b + s_p = Q₃ * tbar_a := h_comp.1.1.2
  have h_vcd : v_c * d + w_p = P₂ * r_c := h_comp.2.1.1.1
  have h_zcd : z_c * d + s_p = P₃ * r_c := h_comp.2.1.1.2
  clear h_comp
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_jd.1.1.1
  have h_rc_uc : r_c + u_c = d := h_jd.1.2.1
  clear h_jd
  have h_od := off_diagonal_unimodular_matrix_and_gcd_preservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_v1_w : w_a * b + v_c * d = Q₂ * t_a + P₂ * r_c := h_od.1.1.1
  have h_v1_s : s_a * b + z_c * d = Q₃ * t_a + P₃ * r_c := h_od.1.1.2
  have h_v2_w : wbar_a * b + w_c * d = Q₂ * tbar_a + P₂ * u_c := h_od.1.2.1
  have h_v2_s : sbar_a * b + s_c * d = Q₃ * tbar_a + P₃ * u_c := h_od.1.2.2
  clear h_od
  -- 1. Exact (w_p, s_p)-shift decompositions of D₁, D₂, A₁, A₂, B₁, B₂
  have h_d1_w : w_a * b + w_c * d = (Q₂ * t_a + P₂ * u_c) + 2 * w_p := by linarith only [h_wab, h_wcd]
  have h_d1_s : s_a * b + s_c * d = (Q₃ * t_a + P₃ * u_c) + 2 * s_p := by linarith only [h_sab, h_scd]
  have h_d2_w : (wbar_a * b + v_c * d) + 2 * w_p = Q₂ * tbar_a + P₂ * r_c := by
    linarith only [h_wbara, h_vcd]
  have h_d2_s : (sbar_a * b + z_c * d) + 2 * s_p = Q₃ * tbar_a + P₃ * r_c := by
    linarith only [h_sbara, h_zcd]
  have h_a1_w : w_a * b + P₂ * d = (Q₂ * t_a + P₂ * d) + w_p := by linarith only [h_wab]
  have h_a1_s : s_a * b + P₃ * d = (Q₃ * t_a + P₃ * d) + s_p := by linarith only [h_sab]
  have h_a2_w : (wbar_a * b + P₂ * d) + w_p = Q₂ * tbar_a + P₂ * d := by linarith only [h_wbara]
  have h_a2_s : (sbar_a * b + P₃ * d) + s_p = Q₃ * tbar_a + P₃ * d := by linarith only [h_sbara]
  have h_b1_w : Q₂ * b + w_c * d = (Q₂ * b + P₂ * u_c) + w_p := by linarith only [h_wcd]
  have h_b1_s : Q₃ * b + s_c * d = (Q₃ * b + P₃ * u_c) + s_p := by linarith only [h_scd]
  have h_b2_w : (Q₂ * b + v_c * d) + w_p = Q₂ * b + P₂ * r_c := by linarith only [h_vcd]
  have h_b2_s : (Q₃ * b + z_c * d) + s_p = Q₃ * b + P₃ * r_c := by linarith only [h_zcd]
  -- 2. (w_p, s_p)-elimination bridges and sum conservation of R₁, R₂
  have h_r12_w : (Q₂ * t_a + P₂ * u_c) + (Q₂ * tbar_a + P₂ * r_c) = Q₂ * b + P₂ * d := by
    calc (Q₂ * t_a + P₂ * u_c) + (Q₂ * tbar_a + P₂ * r_c)
      _ = Q₂ * (t_a + tbar_a) + P₂ * (r_c + u_c) := by ring
      _ = Q₂ * b + P₂ * d := by rw [h_ta_tbar, h_rc_uc]
  have h_r12_s : (Q₃ * t_a + P₃ * u_c) + (Q₃ * tbar_a + P₃ * r_c) = Q₃ * b + P₃ * d := by
    calc (Q₃ * t_a + P₃ * u_c) + (Q₃ * tbar_a + P₃ * r_c)
      _ = Q₃ * (t_a + tbar_a) + P₃ * (r_c + u_c) := by ring
      _ = Q₃ * b + P₃ * d := by rw [h_ta_tbar, h_rc_uc]
  have h_ab1_w : (w_a * b + P₂ * d) + Q₂ * tbar_a = (Q₂ * b + w_c * d) + P₂ * r_c := by
    have h1 : Q₂ * t_a + Q₂ * tbar_a = Q₂ * b := by
      calc Q₂ * t_a + Q₂ * tbar_a = Q₂ * (t_a + tbar_a) := by ring
      _ = Q₂ * b := by rw [h_ta_tbar]
    have h2 : P₂ * u_c + P₂ * r_c = P₂ * d := by
      calc P₂ * u_c + P₂ * r_c = P₂ * (r_c + u_c) := by ring
      _ = P₂ * d := by rw [h_rc_uc]
    linarith only [h_a1_w, h_b1_w, h1, h2]
  have h_ab1_s : (s_a * b + P₃ * d) + Q₃ * tbar_a = (Q₃ * b + s_c * d) + P₃ * r_c := by
    have h1 : Q₃ * t_a + Q₃ * tbar_a = Q₃ * b := by
      calc Q₃ * t_a + Q₃ * tbar_a = Q₃ * (t_a + tbar_a) := by ring
      _ = Q₃ * b := by rw [h_ta_tbar]
    have h2 : P₃ * u_c + P₃ * r_c = P₃ * d := by
      calc P₃ * u_c + P₃ * r_c = P₃ * (r_c + u_c) := by ring
      _ = P₃ * d := by rw [h_rc_uc]
    linarith only [h_a1_s, h_b1_s, h1, h2]
  have h_ab2_w : (wbar_a * b + P₂ * d) + Q₂ * t_a = (Q₂ * b + v_c * d) + P₂ * u_c := by
    have h1 : Q₂ * t_a + Q₂ * tbar_a = Q₂ * b := by
      calc Q₂ * t_a + Q₂ * tbar_a = Q₂ * (t_a + tbar_a) := by ring
      _ = Q₂ * b := by rw [h_ta_tbar]
    have h2 : P₂ * u_c + P₂ * r_c = P₂ * d := by
      calc P₂ * u_c + P₂ * r_c = P₂ * (r_c + u_c) := by ring
      _ = P₂ * d := by rw [h_rc_uc]
    linarith only [h_a2_w, h_b2_w, h1, h2]
  have h_ab2_s : (sbar_a * b + P₃ * d) + Q₃ * t_a = (Q₃ * b + z_c * d) + P₃ * u_c := by
    have h1 : Q₃ * t_a + Q₃ * tbar_a = Q₃ * b := by
      calc Q₃ * t_a + Q₃ * tbar_a = Q₃ * (t_a + tbar_a) := by ring
      _ = Q₃ * b := by rw [h_ta_tbar]
    have h2 : P₃ * u_c + P₃ * r_c = P₃ * d := by
      calc P₃ * u_c + P₃ * r_c = P₃ * (r_c + u_c) := by ring
      _ = P₃ * d := by rw [h_rc_uc]
    linarith only [h_a2_s, h_b2_s, h1, h2]
  -- 3. Convergent determinants & complete four-corner SL₂(ℤ) remainder GCD lattice
  have h_sl2_Q : ∀ u v : ℕ, (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := by
    intro u v
    calc (Q₃ * u + P₃ * v) * Q₂ = Q₃ * Q₂ * u + (P₃ * Q₂) * v := by ring
    _ = Q₃ * Q₂ * u + (Q₃ * P₂ + 1) * v := by rw [h_det3]
    _ = (Q₂ * u + P₂ * v) * Q₃ + v := by ring
  have h_sl2_P : ∀ u v : ℕ, (Q₃ * u + P₃ * v) * P₂ + u = (Q₂ * u + P₂ * v) * P₃ := by
    intro u v
    calc (Q₃ * u + P₃ * v) * P₂ + u = (Q₃ * P₂ + 1) * u + P₃ * P₂ * v := by ring
    _ = (P₃ * Q₂) * u + P₃ * P₂ * v := by rw [← h_det3]
    _ = (Q₂ * u + P₂ * v) * P₃ := by ring
  have h_sl2_gcd : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · have hP : (Q₃ * u + P₃ * v) * P₂ + u = (Q₂ * u + P₂ * v) * P₃ := h_sl2_P u v
        have hd1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₃ * u + P₃ * v) * P₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) P₂
        have hd2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₂ * u + P₂ * v) * P₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) P₃
        exact (Nat.dvd_add_right hd1).mp (hP ▸ hd2)
      · have hQ : (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := h_sl2_Q u v
        have hd1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₂ * u + P₂ * v) * Q₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) Q₃
        have hd2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₃ * u + P₃ * v) * Q₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) Q₂
        exact (Nat.dvd_add_right hd1).mp (hQ ▸ hd2)
    · apply Nat.dvd_gcd
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₂)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₂)
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₃)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₃)
  have h_sl2_det : ∀ u₁ v₁ u₂ v₂ : ℕ,
      (Q₃ * u₁ + P₃ * v₁) * (Q₂ * u₂ + P₂ * v₂) + u₁ * v₂ =
        (Q₂ * u₁ + P₂ * v₁) * (Q₃ * u₂ + P₃ * v₂) + u₂ * v₁ := by
    intro u₁ v₁ u₂ v₂
    calc (Q₃ * u₁ + P₃ * v₁) * (Q₂ * u₂ + P₂ * v₂) + u₁ * v₂
      _ = Q₃ * Q₂ * u₁ * u₂ + (Q₃ * P₂ + 1) * (u₁ * v₂) +
            (P₃ * Q₂) * (v₁ * u₂) + P₃ * P₂ * v₁ * v₂ := by ring
      _ = Q₃ * Q₂ * u₁ * u₂ + (P₃ * Q₂) * (u₁ * v₂) +
            (Q₃ * P₂ + 1) * (v₁ * u₂) + P₃ * P₂ * v₁ * v₂ := by rw [h_det3]
      _ = (Q₂ * u₁ + P₂ * v₁) * (Q₃ * u₂ + P₃ * v₂) + u₂ * v₁ := by ring
  -- 4. Cross-determinants of {R₁, R₂} with one another and with {V₁, V₂}
  have h_det_r1_r2 :
      (Q₃ * t_a + P₃ * u_c) * (Q₂ * tbar_a + P₂ * r_c) + t_a * r_c =
        (Q₂ * t_a + P₂ * u_c) * (Q₃ * tbar_a + P₃ * r_c) + tbar_a * u_c :=
    h_sl2_det t_a u_c tbar_a r_c
  have h_det_r1_v1 :
      (Q₃ * t_a + P₃ * u_c) * (w_a * b + v_c * d) + t_a * r_c =
        (Q₂ * t_a + P₂ * u_c) * (s_a * b + z_c * d) + t_a * u_c := by
    rw [h_v1_w, h_v1_s]; exact h_sl2_det t_a u_c t_a r_c
  have h_det_r1_v2 :
      (Q₃ * t_a + P₃ * u_c) * (wbar_a * b + w_c * d) + t_a * u_c =
        (Q₂ * t_a + P₂ * u_c) * (sbar_a * b + s_c * d) + tbar_a * u_c := by
    rw [h_v2_w, h_v2_s]; exact h_sl2_det t_a u_c tbar_a u_c
  have h_det_v1_r2 :
      (s_a * b + z_c * d) * (Q₂ * tbar_a + P₂ * r_c) + t_a * r_c =
        (w_a * b + v_c * d) * (Q₃ * tbar_a + P₃ * r_c) + tbar_a * r_c := by
    rw [h_v1_w, h_v1_s]; exact h_sl2_det t_a r_c tbar_a r_c
  have h_det_r2_v2 :
      (Q₃ * tbar_a + P₃ * r_c) * (wbar_a * b + w_c * d) + tbar_a * u_c =
        (Q₂ * tbar_a + P₂ * r_c) * (sbar_a * b + s_c * d) + tbar_a * r_c := by
    rw [h_v2_w, h_v2_s]; exact h_sl2_det tbar_a r_c tbar_a u_c
  exact ⟨⟨⟨⟨h_d1_w, h_d1_s⟩, ⟨h_d2_w, h_d2_s⟩⟩,
    ⟨⟨h_a1_w, h_a1_s⟩, ⟨h_a2_w, h_a2_s⟩⟩,
    ⟨⟨h_b1_w, h_b1_s⟩, ⟨h_b2_w, h_b2_s⟩⟩⟩,
    ⟨⟨h_r12_w, h_r12_s⟩, ⟨h_ab1_w, h_ab1_s⟩, ⟨h_ab2_w, h_ab2_s⟩⟩,
    ⟨⟨h_sl2_Q t_a u_c, h_sl2_P t_a u_c⟩,
     ⟨h_sl2_Q tbar_a r_c, h_sl2_P tbar_a r_c⟩,
     ⟨h_sl2_gcd t_a u_c, h_sl2_gcd tbar_a r_c,
      h_sl2_gcd t_a d, h_sl2_gcd tbar_a d,
      h_sl2_gcd b u_c, h_sl2_gcd b r_c⟩⟩,
    ⟨h_det_r1_r2, h_det_r1_v1, h_det_r1_v2, h_det_v1_r2, h_det_r2_v2⟩⟩

/-- **Universal Global-Remainder Determinant Laws, the Nine-Point $(w_p, s_p)$-Determinant Grid,
    and Exact Collinearity of $D_1$ with $(w_p, s_p)$**:
    Under the hypotheses of `complement_switched_remainder_vectors_and_four_gcd_lattice_of_lt_Q₃`,
    1. **Universal Global-Remainder Determinant Laws for $L(x, y) = (Q_2 x + P_2 y, Q_3 x + P_3 y)$**:
       For all $x, y \in \mathbb{N}$:
       $$\begin{aligned}
       (Q_2 x + P_2 y) s_p &= (Q_3 x + P_3 y) w_p + p x + q y, \\
       (Q_3 x + P_3 y) \bar{w}_p &= (Q_2 x + P_2 y) \bar{s}_p + p x + (q + 1) y, \\
       (Q_3 x + P_3 y) v_q &= (Q_2 x + P_2 y) z_q + (p - 1) x + q y.
       \end{aligned}$$
    2. **Complete Eleven-Vector Grid of $(w_p, s_p)$-Determinants**:
       $$\begin{aligned}
       (w_a b + v_q) s_p &= (s_a b + z_q) w_p + p t_a + q, &
       (w_c d + \bar{w}_p) s_p &= (s_c d + \bar{s}_p) w_p + p + q u_c, \\
       (w_a b + w_c d) s_p &= (s_a b + s_c d) w_p + p t_a + q u_c, &
       (\bar{w}_a b + v_c d) s_p &= (\bar{s}_a b + z_c d) w_p + p \bar{t}_a + q r_c, \\
       (w_a b + v_c d) s_p &= (s_a b + z_c d) w_p + p t_a + q r_c, &
       (\bar{w}_a b + w_c d) s_p &= (\bar{s}_a b + s_c d) w_p + p \bar{t}_a + q u_c, \\
       (w_a b + P_2 d) s_p &= (s_a b + P_3 d) w_p + p t_a + q d, &
       (\bar{w}_a b + P_2 d) s_p &= (\bar{s}_a b + P_3 d) w_p + p \bar{t}_a + q d, \\
       (Q_2 b + w_c d) s_p &= (Q_3 b + s_c d) w_p + p b + q u_c, &
       (Q_2 b + v_c d) s_p &= (Q_3 b + z_c d) w_p + p b + q r_c, \\
       (Q_2 b + P_2 d) s_p &= (Q_3 b + P_3 d) w_p + p b + q d.
       \end{aligned}$$
    3. **Exact Collinearity Criterion for $(D_1, (w_p, s_p))$**:
       $$(w_a b + w_c d) s_p = (s_a b + s_c d) w_p \iff t_a = 0 \wedge u_c = 0 \iff b \mid q \wedge d \mid p.$$
    4. **Master Quotient-Remainder Bilinear Identity and Pure-Remainder Form of $\det(D_2, D_1)$**:
       $$p b + q d + \bar{t}_a u_c = (p_c + q_a)(b d) + t_a r_c,$$
       $$(s_a b + s_c d)(\bar{w}_a b + v_c d) + t_a r_c =
         (w_a b + w_c d)(\bar{s}_a b + z_c d) + 2 p b + 2 q d + \bar{t}_a u_c.$$ -/
theorem universal_global_remainder_determinants_and_nine_point_grid_of_lt_Q₃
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
    -- 1. Universal global-remainder determinant laws for L(x, y) = (Q₂ * x + P₂ * y, Q₃ * x + P₃ * y)
    ((∀ x y : ℕ, (Q₂ * x + P₂ * y) * s_p = (Q₃ * x + P₃ * y) * w_p + p * x + q * y) ∧
     (∀ x y : ℕ, (Q₃ * x + P₃ * y) * wbar_p = (Q₂ * x + P₂ * y) * sbar_p + p * x + (q + 1) * y) ∧
     (∀ x y : ℕ, (Q₃ * x + P₃ * y) * v_q = (Q₂ * x + P₂ * y) * z_q + (p - 1) * x + q * y)) ∧
    -- 2. Complete eleven-vector grid of (w_p, s_p)-determinants
    (((w_a * b + v_q) * s_p = (s_a * b + z_q) * w_p + p * t_a + q ∧
      (w_c * d + wbar_p) * s_p = (s_c * d + sbar_p) * w_p + p + q * u_c) ∧
     ((w_a * b + w_c * d) * s_p = (s_a * b + s_c * d) * w_p + p * t_a + q * u_c ∧
      (wbar_a * b + v_c * d) * s_p = (sbar_a * b + z_c * d) * w_p + p * tbar_a + q * r_c ∧
      (w_a * b + v_c * d) * s_p = (s_a * b + z_c * d) * w_p + p * t_a + q * r_c ∧
      (wbar_a * b + w_c * d) * s_p = (sbar_a * b + s_c * d) * w_p + p * tbar_a + q * u_c) ∧
     ((w_a * b + P₂ * d) * s_p = (s_a * b + P₃ * d) * w_p + p * t_a + q * d ∧
      (wbar_a * b + P₂ * d) * s_p = (sbar_a * b + P₃ * d) * w_p + p * tbar_a + q * d ∧
      (Q₂ * b + w_c * d) * s_p = (Q₃ * b + s_c * d) * w_p + p * b + q * u_c ∧
      (Q₂ * b + v_c * d) * s_p = (Q₃ * b + z_c * d) * w_p + p * b + q * r_c ∧
      (Q₂ * b + P₂ * d) * s_p = (Q₃ * b + P₃ * d) * w_p + p * b + q * d)) ∧
    -- 3. Exact collinearity criterion for (D₁, (w_p, s_p))
    (((w_a * b + w_c * d) * s_p = (s_a * b + s_c * d) * w_p ↔ t_a = 0 ∧ u_c = 0) ∧
     (t_a = 0 ∧ u_c = 0 ↔ b ∣ q ∧ d ∣ p)) ∧
    -- 4. Master quotient-remainder bilinear identity and pure-remainder form of det(D₂, D₁)
    (p * b + q * d + tbar_a * u_c = (p_c + q_a) * (b * d) + t_a * r_c ∧
     (s_a * b + s_c * d) * (wbar_a * b + v_c * d) + t_a * r_c =
       (w_a * b + w_c * d) * (sbar_a * b + z_c * d) + 2 * (p * b) + 2 * (q * d) + tbar_a * u_c) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by nlinarith [h_det3, Nat.mul_pos hQ₃ hP₂]
  obtain ⟨⟨hq_P₂, hq_P₃⟩, _⟩ :=
    floor_eq_div_even_and_odd_of_lt_Q₃ hQ₂ hQ₃ hα_lo hα_hi h_det3 hp_lt
  change q = (P₂ * p) / Q₂ at hq_P₂
  change q = (P₃ * p) / Q₃ at hq_P₃
  have h_P₂p : P₂ * p = Q₂ * q + w_p := by
    have h := (Nat.div_add_mod (P₂ * p) Q₂).symm; rwa [← hq_P₂] at h
  have h_P₃p : P₃ * p = Q₃ * q + s_p := by
    have h := (Nat.div_add_mod (P₃ * p) Q₃).symm; rwa [← hq_P₃] at h
  have h_wp_wbar : w_p + wbar_p = Q₂ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₂).le
  have h_sp_sbar : s_p + sbar_p = Q₃ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₃).le
  have h_sp_Q₂ : s_p * Q₂ = w_p * Q₃ + p := by
    have h1 : Q₃ * (P₂ * p) = Q₃ * (Q₂ * q + w_p) := congr_arg (Q₃ * ·) h_P₂p
    have h2 : Q₂ * (P₃ * p) = Q₂ * (Q₃ * q + s_p) := congr_arg (Q₂ * ·) h_P₃p
    have h3 : Q₃ * (Q₂ * q + w_p) = Q₃ * Q₂ * q + w_p * Q₃ := by ring
    have h4 : Q₂ * (Q₃ * q + s_p) = Q₃ * Q₂ * q + s_p * Q₂ := by ring
    have h5 : Q₂ * (P₃ * p) = (P₃ * Q₂) * p := by ring
    rw [h_det3] at h5
    have h6 : (Q₃ * P₂ + 1) * p = Q₃ * (P₂ * p) + p := by ring
    linarith only [h1, h2, h3, h4, h5, h6]
  have h_sp_P₂ : s_p * P₂ = w_p * P₃ + q := by
    have h1 : P₃ * (P₂ * p) = P₃ * (Q₂ * q + w_p) := congr_arg (P₃ * ·) h_P₂p
    have h2 : P₂ * (P₃ * p) = P₂ * (Q₃ * q + s_p) := congr_arg (P₂ * ·) h_P₃p
    have h3 : P₃ * (Q₂ * q + w_p) = (P₃ * Q₂) * q + w_p * P₃ := by ring
    have h4 : P₂ * (Q₃ * q + s_p) = (Q₃ * P₂) * q + s_p * P₂ := by ring
    rw [h_det3] at h3
    have h5 : (Q₃ * P₂ + 1) * q + w_p * P₃ = (Q₃ * P₂) * q + q + w_p * P₃ := by ring
    have h6 : P₃ * (P₂ * p) = P₂ * (P₃ * p) := by ring
    linarith only [h1, h2, h3, h4, h5, h6]
  have h_wbarp_Q₃ : wbar_p * Q₃ = sbar_p * Q₂ + p := by
    have h1 : (w_p + wbar_p) * Q₃ = Q₂ * Q₃ := congr_arg (· * Q₃) h_wp_wbar
    have h2 : (s_p + sbar_p) * Q₂ = Q₃ * Q₂ := congr_arg (· * Q₂) h_sp_sbar
    have h3 : (w_p + wbar_p) * Q₃ = w_p * Q₃ + wbar_p * Q₃ := by ring
    have h4 : (s_p + sbar_p) * Q₂ = s_p * Q₂ + sbar_p * Q₂ := by ring
    have h5 : Q₂ * Q₃ = Q₃ * Q₂ := mul_comm Q₂ Q₃
    linarith only [h1, h2, h3, h4, h5, h_sp_Q₂]
  have h_wbarp_P₃ : wbar_p * P₃ = sbar_p * P₂ + (q + 1) := by
    have h1 : (w_p + wbar_p) * P₃ = Q₂ * P₃ := congr_arg (· * P₃) h_wp_wbar
    have h2 : (s_p + sbar_p) * P₂ = Q₃ * P₂ := congr_arg (· * P₂) h_sp_sbar
    have h3 : (w_p + wbar_p) * P₃ = w_p * P₃ + wbar_p * P₃ := by ring
    have h4 : (s_p + sbar_p) * P₂ = s_p * P₂ + sbar_p * P₂ := by ring
    have h5 : Q₂ * P₃ = P₃ * Q₂ := mul_comm Q₂ P₃
    linarith only [h1, h2, h3, h4, h5, h_det3, h_sp_P₂]
  have h_uc_r := unimodular_cofactor_remainder_vectors_and_cross_determinant_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_w : w_a * b + v_q = Q₂ * t_a + P₂ := h_uc_r.1.1.1
  have h_u1_s : s_a * b + z_q = Q₃ * t_a + P₃ := h_uc_r.1.1.2
  have h_u2_w : w_c * d + wbar_p = P₂ * u_c + Q₂ := h_uc_r.2.1.1.1
  have h_u2_s : s_c * d + sbar_p = P₃ * u_c + Q₃ := h_uc_r.2.1.1.2
  clear h_uc_r
  have h_pr0 := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_wab0 : w_a * b = Q₂ * t_a + w_p := h_pr0.1.2.1.1
  have h_sab0 : s_a * b = Q₃ * t_a + s_p := h_pr0.1.2.1.2
  clear h_pr0
  have h_wp_vq : w_p + v_q = P₂ := by linarith only [h_u1_w, h_wab0]
  have h_sp_zq : s_p + z_q = P₃ := by linarith only [h_u1_s, h_sab0]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
  have h_vq_Q₃ : v_q * Q₃ = z_q * Q₂ + (p - 1) := by
    have h1 : (w_p + v_q) * Q₃ = P₂ * Q₃ := congr_arg (· * Q₃) h_wp_vq
    have h2 : (s_p + z_q) * Q₂ = P₃ * Q₂ := congr_arg (· * Q₂) h_sp_zq
    have h3 : (w_p + v_q) * Q₃ = w_p * Q₃ + v_q * Q₃ := by ring
    have h4 : (s_p + z_q) * Q₂ = s_p * Q₂ + z_q * Q₂ := by ring
    have h5 : P₂ * Q₃ = Q₃ * P₂ := mul_comm P₂ Q₃
    linarith only [h1, h2, h3, h4, h5, h_det3, h_sp_Q₂, hp1]
  have h_vq_P₃ : v_q * P₃ = z_q * P₂ + q := by
    have h1 : (w_p + v_q) * P₃ = P₂ * P₃ := congr_arg (· * P₃) h_wp_vq
    have h2 : (s_p + z_q) * P₂ = P₃ * P₂ := congr_arg (· * P₂) h_sp_zq
    have h3 : (w_p + v_q) * P₃ = w_p * P₃ + v_q * P₃ := by ring
    have h4 : (s_p + z_q) * P₂ = s_p * P₂ + z_q * P₂ := by ring
    have h5 : P₂ * P₃ = P₃ * P₂ := mul_comm P₂ P₃
    linarith only [h1, h2, h3, h4, h5, h_sp_P₂]
  -- 1. Universal global-remainder determinant laws
  have h_univ_wp : ∀ x y : ℕ, (Q₂ * x + P₂ * y) * s_p = (Q₃ * x + P₃ * y) * w_p + p * x + q * y := by
    intro x y
    calc (Q₂ * x + P₂ * y) * s_p = (s_p * Q₂) * x + (s_p * P₂) * y := by ring
    _ = (w_p * Q₃ + p) * x + (w_p * P₃ + q) * y := by rw [h_sp_Q₂, h_sp_P₂]
    _ = (Q₃ * x + P₃ * y) * w_p + p * x + q * y := by ring
  have h_univ_wbarp : ∀ x y : ℕ,
      (Q₃ * x + P₃ * y) * wbar_p = (Q₂ * x + P₂ * y) * sbar_p + p * x + (q + 1) * y := by
    intro x y
    calc (Q₃ * x + P₃ * y) * wbar_p = (wbar_p * Q₃) * x + (wbar_p * P₃) * y := by ring
    _ = (sbar_p * Q₂ + p) * x + (sbar_p * P₂ + (q + 1)) * y := by rw [h_wbarp_Q₃, h_wbarp_P₃]
    _ = (Q₂ * x + P₂ * y) * sbar_p + p * x + (q + 1) * y := by ring
  have h_univ_vq : ∀ x y : ℕ,
      (Q₃ * x + P₃ * y) * v_q = (Q₂ * x + P₂ * y) * z_q + (p - 1) * x + q * y := by
    intro x y
    calc (Q₃ * x + P₃ * y) * v_q = (v_q * Q₃) * x + (v_q * P₃) * y := by ring
    _ = (z_q * Q₂ + (p - 1)) * x + (z_q * P₂ + q) * y := by rw [h_vq_Q₃, h_vq_P₃]
    _ = (Q₂ * x + P₂ * y) * z_q + (p - 1) * x + q * y := by ring
  -- 2. Complete eleven-vector grid of (w_p, s_p)-determinants
  have h_od := off_diagonal_unimodular_matrix_and_gcd_preservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_v1_w : w_a * b + v_c * d = Q₂ * t_a + P₂ * r_c := h_od.1.1.1
  have h_v1_s : s_a * b + z_c * d = Q₃ * t_a + P₃ * r_c := h_od.1.1.2
  have h_v2_w : wbar_a * b + w_c * d = Q₂ * tbar_a + P₂ * u_c := h_od.1.2.1
  have h_v2_s : sbar_a * b + s_c * d = Q₃ * tbar_a + P₃ * u_c := h_od.1.2.2
  clear h_od
  have h_cs := complement_switched_remainder_vectors_and_four_gcd_lattice_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_d1_w : w_a * b + w_c * d = (Q₂ * t_a + P₂ * u_c) + 2 * w_p := h_cs.1.1.1.1
  have h_d1_s : s_a * b + s_c * d = (Q₃ * t_a + P₃ * u_c) + 2 * s_p := h_cs.1.1.1.2
  have h_d2_w : (wbar_a * b + v_c * d) + 2 * w_p = Q₂ * tbar_a + P₂ * r_c := h_cs.1.1.2.1
  have h_d2_s : (sbar_a * b + z_c * d) + 2 * s_p = Q₃ * tbar_a + P₃ * r_c := h_cs.1.1.2.2
  have h_a1_w : w_a * b + P₂ * d = (Q₂ * t_a + P₂ * d) + w_p := h_cs.1.2.1.1.1
  have h_a1_s : s_a * b + P₃ * d = (Q₃ * t_a + P₃ * d) + s_p := h_cs.1.2.1.1.2
  have h_a2_w : (wbar_a * b + P₂ * d) + w_p = Q₂ * tbar_a + P₂ * d := h_cs.1.2.1.2.1
  have h_a2_s : (sbar_a * b + P₃ * d) + s_p = Q₃ * tbar_a + P₃ * d := h_cs.1.2.1.2.2
  have h_b1_w : Q₂ * b + w_c * d = (Q₂ * b + P₂ * u_c) + w_p := h_cs.1.2.2.1.1
  have h_b1_s : Q₃ * b + s_c * d = (Q₃ * b + P₃ * u_c) + s_p := h_cs.1.2.2.1.2
  have h_b2_w : (Q₂ * b + v_c * d) + w_p = Q₂ * b + P₂ * r_c := h_cs.1.2.2.2.1
  have h_b2_s : (Q₃ * b + z_c * d) + s_p = Q₃ * b + P₃ * r_c := h_cs.1.2.2.2.2
  clear h_cs
  have h_grid_u1 : (w_a * b + v_q) * s_p = (s_a * b + z_q) * w_p + p * t_a + q := by
    have h := h_univ_wp t_a 1
    rw [mul_one, mul_one, mul_one] at h
    rw [h_u1_w, h_u1_s, h]
  have h_grid_u2 : (w_c * d + wbar_p) * s_p = (s_c * d + sbar_p) * w_p + p + q * u_c := by
    have h := h_univ_wp 1 u_c
    rw [mul_one, mul_one, mul_one, add_comm Q₂ (P₂ * u_c), add_comm Q₃ (P₃ * u_c)] at h
    rw [h_u2_w, h_u2_s, h]
  have h_grid_v1 : (w_a * b + v_c * d) * s_p = (s_a * b + z_c * d) * w_p + p * t_a + q * r_c := by
    rw [h_v1_w, h_v1_s]; exact h_univ_wp t_a r_c
  have h_grid_v2 : (wbar_a * b + w_c * d) * s_p = (sbar_a * b + s_c * d) * w_p + p * tbar_a + q * u_c := by
    rw [h_v2_w, h_v2_s]; exact h_univ_wp tbar_a u_c
  have h_grid_m : (Q₂ * b + P₂ * d) * s_p = (Q₃ * b + P₃ * d) * w_p + p * b + q * d :=
    h_univ_wp b d
  have h_grid_d1 : (w_a * b + w_c * d) * s_p = (s_a * b + s_c * d) * w_p + p * t_a + q * u_c := by
    have h := h_univ_wp t_a u_c
    have h1 : (w_a * b + w_c * d) * s_p = (Q₂ * t_a + P₂ * u_c) * s_p + 2 * w_p * s_p := by
      rw [h_d1_w]; ring
    have h2 : (s_a * b + s_c * d) * w_p = (Q₃ * t_a + P₃ * u_c) * w_p + 2 * w_p * s_p := by
      rw [h_d1_s]; ring
    linarith only [h, h1, h2]
  have h_grid_d2 : (wbar_a * b + v_c * d) * s_p = (sbar_a * b + z_c * d) * w_p + p * tbar_a + q * r_c := by
    have h := h_univ_wp tbar_a r_c
    have h1 : (Q₂ * tbar_a + P₂ * r_c) * s_p = (wbar_a * b + v_c * d) * s_p + 2 * w_p * s_p := by
      rw [← h_d2_w]; ring
    have h2 : (Q₃ * tbar_a + P₃ * r_c) * w_p = (sbar_a * b + z_c * d) * w_p + 2 * w_p * s_p := by
      rw [← h_d2_s]; ring
    linarith only [h, h1, h2]
  have h_grid_a1 : (w_a * b + P₂ * d) * s_p = (s_a * b + P₃ * d) * w_p + p * t_a + q * d := by
    have h := h_univ_wp t_a d
    have h1 : (w_a * b + P₂ * d) * s_p = (Q₂ * t_a + P₂ * d) * s_p + w_p * s_p := by
      rw [h_a1_w]; ring
    have h2 : (s_a * b + P₃ * d) * w_p = (Q₃ * t_a + P₃ * d) * w_p + w_p * s_p := by
      rw [h_a1_s]; ring
    linarith only [h, h1, h2]
  have h_grid_a2 : (wbar_a * b + P₂ * d) * s_p = (sbar_a * b + P₃ * d) * w_p + p * tbar_a + q * d := by
    have h := h_univ_wp tbar_a d
    have h1 : (Q₂ * tbar_a + P₂ * d) * s_p = (wbar_a * b + P₂ * d) * s_p + w_p * s_p := by
      rw [← h_a2_w]; ring
    have h2 : (Q₃ * tbar_a + P₃ * d) * w_p = (sbar_a * b + P₃ * d) * w_p + w_p * s_p := by
      rw [← h_a2_s]; ring
    linarith only [h, h1, h2]
  have h_grid_b1 : (Q₂ * b + w_c * d) * s_p = (Q₃ * b + s_c * d) * w_p + p * b + q * u_c := by
    have h := h_univ_wp b u_c
    have h1 : (Q₂ * b + w_c * d) * s_p = (Q₂ * b + P₂ * u_c) * s_p + w_p * s_p := by
      rw [h_b1_w]; ring
    have h2 : (Q₃ * b + s_c * d) * w_p = (Q₃ * b + P₃ * u_c) * w_p + w_p * s_p := by
      rw [h_b1_s]; ring
    linarith only [h, h1, h2]
  have h_grid_b2 : (Q₂ * b + v_c * d) * s_p = (Q₃ * b + z_c * d) * w_p + p * b + q * r_c := by
    have h := h_univ_wp b r_c
    have h1 : (Q₂ * b + P₂ * r_c) * s_p = (Q₂ * b + v_c * d) * s_p + w_p * s_p := by
      rw [← h_b2_w]; ring
    have h2 : (Q₃ * b + P₃ * r_c) * w_p = (Q₃ * b + z_c * d) * w_p + w_p * s_p := by
      rw [← h_b2_s]; ring
    linarith only [h, h1, h2]
  -- 3 & 4. Collinearity criterion and master quotient-remainder bilinear identity
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  have h_dvd_q_iff : b ∣ q ↔ b * q_a = q := h_pr.2.1.1
  clear h_pr
  have h_du := floor_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hd_pos hq_fac
  have h_p_uc : p + u_c = d * p_c := Nat.add_sub_of_le h_du.2.1.1.1
  have h_dvd_p_iff : d ∣ p ↔ d * p_c = p := h_du.2.2.1.1
  clear h_du
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_jd.1.1.1
  have h_rc_uc : r_c + u_c = d := h_jd.1.2.1
  clear h_jd
  have h_upv := uncoupled_parallelogram_vertex_cross_determinants_and_slope_sandwich_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hb_le_p : b ≤ p := h_upv.2.1.1.1
  have hp_le_q : p ≤ q := h_upv.2.1.1.2.1
  clear h_upv
  have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hp_le_q
  have h_col_d1_wp : (w_a * b + w_c * d) * s_p = (s_a * b + s_c * d) * w_p ↔ t_a = 0 ∧ u_c = 0 := by
    constructor
    · intro h_eq
      have h1 : p * t_a + q * u_c = 0 := by linarith only [h_grid_d1, h_eq]
      have h2 : 0 ≤ p * t_a := Nat.zero_le _
      have h3 : 0 ≤ q * u_c := Nat.zero_le _
      have h_pta : p * t_a = 0 := by linarith only [h1, h2, h3]
      have h_quc : q * u_c = 0 := by linarith only [h1, h2, h3]
      have hp_ne : p ≠ 0 := by linarith only [hp_pos]
      have hq_ne : q ≠ 0 := by linarith only [hq_pos]
      have hta0 : t_a = 0 := by
        rcases mul_eq_zero.mp h_pta with h4 | h4
        · exact False.elim (hp_ne h4)
        · exact h4
      have huc0 : u_c = 0 := by
        rcases mul_eq_zero.mp h_quc with h4 | h4
        · exact False.elim (hq_ne h4)
        · exact h4
      exact ⟨hta0, huc0⟩
    · rintro ⟨hta0, huc0⟩
      rw [h_grid_d1, hta0, huc0]; ring
  have h_ta_uc_dvd : t_a = 0 ∧ u_c = 0 ↔ b ∣ q ∧ d ∣ p := by
    rw [h_dvd_q_iff, h_dvd_p_iff]
    constructor
    · rintro ⟨hta0, huc0⟩
      exact ⟨by linarith only [h_bqa_ta, hta0], by linarith only [h_p_uc, huc0]⟩
    · rintro ⟨hbq, hdp⟩
      exact ⟨by linarith only [h_bqa_ta, hbq], by linarith only [h_p_uc, hdp]⟩
  have h_diag := diagonal_cofactor_sum_vectors_and_determinant_conservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_det_d1_d2 :
      (s_a * b + s_c * d) * (wbar_a * b + v_c * d) =
        (w_a * b + w_c * d) * (sbar_a * b + z_c * d) + p * b + q * d + (p_c + q_a) * (b * d) :=
    h_diag.2.2.1.1
  clear h_diag
  have h_bilin_id : p * b + q * d + tbar_a * u_c = (p_c + q_a) * (b * d) + t_a * r_c := by
    have h1 : (p + u_c) * b = p_c * (b * d) := by
      calc (p + u_c) * b = (d * p_c) * b := by rw [h_p_uc]
      _ = p_c * (b * d) := by ring
    have h2 : q * d = q_a * (b * d) + d * t_a := by
      calc q * d = (b * q_a + t_a) * d := by rw [← h_bqa_ta]
      _ = q_a * (b * d) + d * t_a := by ring
    have h3 : (p + u_c) * b + tbar_a * u_c = p * b + b * u_c + tbar_a * u_c := by ring
    have h4 : d * t_a + tbar_a * u_c = b * u_c + t_a * r_c := by
      calc d * t_a + tbar_a * u_c = (r_c + u_c) * t_a + tbar_a * u_c := by rw [← h_rc_uc]
      _ = (t_a + tbar_a) * u_c + t_a * r_c := by ring
      _ = b * u_c + t_a * r_c := by rw [h_ta_tbar]
    have h5 : (p_c + q_a) * (b * d) = p_c * (b * d) + q_a * (b * d) := by ring
    linarith only [h1, h2, h3, h4, h5]
  have h_det_d1_d2_rem :
      (s_a * b + s_c * d) * (wbar_a * b + v_c * d) + t_a * r_c =
        (w_a * b + w_c * d) * (sbar_a * b + z_c * d) + 2 * (p * b) + 2 * (q * d) + tbar_a * u_c := by
    linarith only [h_det_d1_d2, h_bilin_id]
  exact ⟨⟨h_univ_wp, h_univ_wbarp, h_univ_vq⟩,
    ⟨⟨h_grid_u1, h_grid_u2⟩,
     ⟨h_grid_d1, h_grid_d2, h_grid_v1, h_grid_v2⟩,
     ⟨h_grid_a1, h_grid_a2, h_grid_b1, h_grid_b2, h_grid_m⟩⟩,
    ⟨h_col_d1_wp, h_ta_uc_dvd⟩,
    ⟨h_bilin_id, h_det_d1_d2_rem⟩⟩

/-- **Complementary $(\bar{w}_p, \bar{s}_p)$ and Dual $(v_q, z_q)$ Eleven-Vector Determinant Grids
    and Global Remainder Pairwise Determinants**:
    Under the hypotheses of `universal_global_remainder_determinants_and_nine_point_grid_of_lt_Q₃`,
    1. **Pairwise Cross-Determinants of the Three Global Remainder Vectors $(w_p, s_p)$, $(\bar{w}_p, \bar{s}_p)$, $(v_q, z_q)$**:
       $$s_p \bar{w}_p = w_p \bar{s}_p + p, \quad s_p v_q = w_p z_q + q,$$
       $$\bar{w}_p z_q + (p - 1) = \bar{s}_p v_q + q, \quad
         \bar{w}_p z_q = \bar{s}_p v_q + (q + 1 - p).$$
    2. **Complete Eleven-Vector Grid of $(\bar{w}_p, \bar{s}_p)$-Determinants**:
       $$\begin{aligned}
       (s_a b + z_q) \bar{w}_p &= (w_a b + v_q) \bar{s}_p + p t_a + (q + 1), \\
       (s_c d + \bar{s}_p) \bar{w}_p &= (w_c d + \bar{w}_p) \bar{s}_p + p + (q + 1) u_c, \\
       (s_a b + s_c d) \bar{w}_p &= (w_a b + w_c d) \bar{s}_p + p(t_a + 2) + (q + 1) u_c, \\
       (\bar{s}_a b + z_c d) \bar{w}_p &= (\bar{w}_a b + v_c d) \bar{s}_p + p(\bar{t}_a - 1) + (q + 1)(r_c - 1) + (q + 1 - p), \\
       (s_a b + z_c d) \bar{w}_p &= (w_a b + v_c d) \bar{s}_p + p t_a + (q + 1) r_c, \\
       (\bar{s}_a b + s_c d) \bar{w}_p &= (\bar{w}_a b + w_c d) \bar{s}_p + p \bar{t}_a + (q + 1) u_c, \\
       (s_a b + P_3 d) \bar{w}_p &= (w_a b + P_2 d) \bar{s}_p + p(t_a + 1) + (q + 1) d, \\
       (\bar{s}_a b + P_3 d) \bar{w}_p &= (\bar{w}_a b + P_2 d) \bar{s}_p + p(\bar{t}_a - 1) + (q + 1) d, \\
       (Q_3 b + s_c d) \bar{w}_p &= (Q_2 b + w_c d) \bar{s}_p + p(b + 1) + (q + 1) u_c, \\
       (Q_3 b + z_c d) \bar{w}_p &= (Q_2 b + v_c d) \bar{s}_p + p(b - 1) + (q + 1) r_c, \\
       (Q_3 b + P_3 d) \bar{w}_p &= (Q_2 b + P_2 d) \bar{s}_p + p b + (q + 1) d.
       \end{aligned}$$
    3. **Complete Eleven-Vector Grid of $(v_q, z_q)$-Determinants**:
       $$\begin{aligned}
       (s_a b + z_q) v_q &= (w_a b + v_q) z_q + (p - 1) t_a + q, \\
       (s_c d + \bar{s}_p) v_q &= (w_c d + \bar{w}_p) z_q + (p - 1) + q u_c, \\
       (s_a b + s_c d) v_q &= (w_a b + w_c d) z_q + (p - 1) t_a + q(u_c + 2), \\
       (\bar{s}_a b + z_c d) v_q + q &= (\bar{w}_a b + v_c d) z_q + (p - 1) \bar{t}_a + q(r_c - 1), \\
       (s_a b + z_c d) v_q &= (w_a b + v_c d) z_q + (p - 1) t_a + q r_c, \\
       (\bar{s}_a b + s_c d) v_q &= (\bar{w}_a b + w_c d) z_q + (p - 1) \bar{t}_a + q u_c, \\
       (s_a b + P_3 d) v_q &= (w_a b + P_2 d) z_q + (p - 1) t_a + q(d + 1), \\
       (\bar{s}_a b + P_3 d) v_q &= (\bar{w}_a b + P_2 d) z_q + (p - 1) \bar{t}_a + q(d - 1), \\
       (Q_3 b + s_c d) v_q &= (Q_2 b + w_c d) z_q + (p - 1) b + q(u_c + 1), \\
       (Q_3 b + z_c d) v_q &= (Q_2 b + v_c d) z_q + (p - 1) b + q(r_c - 1), \\
       (Q_3 b + P_3 d) v_q &= (Q_2 b + P_2 d) z_q + (p - 1) b + q d.
       \end{aligned}$$ -/
theorem complementary_and_dual_global_remainder_determinant_grids_of_lt_Q₃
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
    -- 1. Pairwise cross-determinants of the three global remainder vectors
    (s_p * wbar_p = w_p * sbar_p + p ∧
     s_p * v_q = w_p * z_q + q ∧
     wbar_p * z_q + (p - 1) = sbar_p * v_q + q ∧
     wbar_p * z_q = sbar_p * v_q + (q + 1 - p)) ∧
    -- 2. Complete eleven-vector grid of (wbar_p, sbar_p)-determinants
    (((s_a * b + z_q) * wbar_p = (w_a * b + v_q) * sbar_p + p * t_a + (q + 1) ∧
      (s_c * d + sbar_p) * wbar_p = (w_c * d + wbar_p) * sbar_p + p + (q + 1) * u_c) ∧
     ((s_a * b + s_c * d) * wbar_p = (w_a * b + w_c * d) * sbar_p + p * (t_a + 2) + (q + 1) * u_c ∧
      (sbar_a * b + z_c * d) * wbar_p =
        (wbar_a * b + v_c * d) * sbar_p + p * (tbar_a - 1) + (q + 1) * (r_c - 1) + (q + 1 - p) ∧
      (s_a * b + z_c * d) * wbar_p = (w_a * b + v_c * d) * sbar_p + p * t_a + (q + 1) * r_c ∧
      (sbar_a * b + s_c * d) * wbar_p = (wbar_a * b + w_c * d) * sbar_p + p * tbar_a + (q + 1) * u_c) ∧
     ((s_a * b + P₃ * d) * wbar_p = (w_a * b + P₂ * d) * sbar_p + p * (t_a + 1) + (q + 1) * d ∧
      (sbar_a * b + P₃ * d) * wbar_p = (wbar_a * b + P₂ * d) * sbar_p + p * (tbar_a - 1) + (q + 1) * d ∧
      (Q₃ * b + s_c * d) * wbar_p = (Q₂ * b + w_c * d) * sbar_p + p * (b + 1) + (q + 1) * u_c ∧
      (Q₃ * b + z_c * d) * wbar_p = (Q₂ * b + v_c * d) * sbar_p + p * (b - 1) + (q + 1) * r_c ∧
      (Q₃ * b + P₃ * d) * wbar_p = (Q₂ * b + P₂ * d) * sbar_p + p * b + (q + 1) * d)) ∧
    -- 3. Complete eleven-vector grid of (v_q, z_q)-determinants
    (((s_a * b + z_q) * v_q = (w_a * b + v_q) * z_q + (p - 1) * t_a + q ∧
      (s_c * d + sbar_p) * v_q = (w_c * d + wbar_p) * z_q + (p - 1) + q * u_c) ∧
     ((s_a * b + s_c * d) * v_q = (w_a * b + w_c * d) * z_q + (p - 1) * t_a + q * (u_c + 2) ∧
      (sbar_a * b + z_c * d) * v_q + q = (wbar_a * b + v_c * d) * z_q + (p - 1) * tbar_a + q * (r_c - 1) ∧
      (s_a * b + z_c * d) * v_q = (w_a * b + v_c * d) * z_q + (p - 1) * t_a + q * r_c ∧
      (sbar_a * b + s_c * d) * v_q = (wbar_a * b + w_c * d) * z_q + (p - 1) * tbar_a + q * u_c) ∧
     ((s_a * b + P₃ * d) * v_q = (w_a * b + P₂ * d) * z_q + (p - 1) * t_a + q * (d + 1) ∧
      (sbar_a * b + P₃ * d) * v_q = (wbar_a * b + P₂ * d) * z_q + (p - 1) * tbar_a + q * (d - 1) ∧
      (Q₃ * b + s_c * d) * v_q = (Q₂ * b + w_c * d) * z_q + (p - 1) * b + q * (u_c + 1) ∧
      (Q₃ * b + z_c * d) * v_q = (Q₂ * b + v_c * d) * z_q + (p - 1) * b + q * (r_c - 1) ∧
      (Q₃ * b + P₃ * d) * v_q = (Q₂ * b + P₂ * d) * z_q + (p - 1) * b + q * d)) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by nlinarith [h_det3, Nat.mul_pos hQ₃ hP₂]
  have h_wp_wbar : w_p + wbar_p = Q₂ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₂).le
  have h_sp_sbar : s_p + sbar_p = Q₃ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₃).le
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_ge : 1 ≤ tbar_a := h_jd.1.1.2.1
  have h_rc_ge : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_upv := uncoupled_parallelogram_vertex_cross_determinants_and_slope_sandwich_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hp_le_q : p ≤ q := h_upv.2.1.1.2.1
  clear h_upv
  have h_uc_r := unimodular_cofactor_remainder_vectors_and_cross_determinant_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_w : w_a * b + v_q = Q₂ * t_a + P₂ := h_uc_r.1.1.1
  have h_u1_s : s_a * b + z_q = Q₃ * t_a + P₃ := h_uc_r.1.1.2
  have h_u2_w : w_c * d + wbar_p = P₂ * u_c + Q₂ := h_uc_r.2.1.1.1
  have h_u2_s : s_c * d + sbar_p = P₃ * u_c + Q₃ := h_uc_r.2.1.1.2
  clear h_uc_r
  have h_pr0 := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_wab0 : w_a * b = Q₂ * t_a + w_p := h_pr0.1.2.1.1
  have h_sab0 : s_a * b = Q₃ * t_a + s_p := h_pr0.1.2.1.2
  clear h_pr0
  have h_wp_vq : w_p + v_q = P₂ := by linarith only [h_u1_w, h_wab0]
  have h_sp_zq : s_p + z_q = P₃ := by linarith only [h_u1_s, h_sab0]
  have h_od := off_diagonal_unimodular_matrix_and_gcd_preservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_v1_w : w_a * b + v_c * d = Q₂ * t_a + P₂ * r_c := h_od.1.1.1
  have h_v1_s : s_a * b + z_c * d = Q₃ * t_a + P₃ * r_c := h_od.1.1.2
  have h_v2_w : wbar_a * b + w_c * d = Q₂ * tbar_a + P₂ * u_c := h_od.1.2.1
  have h_v2_s : sbar_a * b + s_c * d = Q₃ * tbar_a + P₃ * u_c := h_od.1.2.2
  clear h_od
  have h_cs := complement_switched_remainder_vectors_and_four_gcd_lattice_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_d1_w : w_a * b + w_c * d = (Q₂ * t_a + P₂ * u_c) + 2 * w_p := h_cs.1.1.1.1
  have h_d1_s : s_a * b + s_c * d = (Q₃ * t_a + P₃ * u_c) + 2 * s_p := h_cs.1.1.1.2
  have h_d2_w : (wbar_a * b + v_c * d) + 2 * w_p = Q₂ * tbar_a + P₂ * r_c := h_cs.1.1.2.1
  have h_d2_s : (sbar_a * b + z_c * d) + 2 * s_p = Q₃ * tbar_a + P₃ * r_c := h_cs.1.1.2.2
  have h_a1_w : w_a * b + P₂ * d = (Q₂ * t_a + P₂ * d) + w_p := h_cs.1.2.1.1.1
  have h_a1_s : s_a * b + P₃ * d = (Q₃ * t_a + P₃ * d) + s_p := h_cs.1.2.1.1.2
  have h_a2_w : (wbar_a * b + P₂ * d) + w_p = Q₂ * tbar_a + P₂ * d := h_cs.1.2.1.2.1
  have h_a2_s : (sbar_a * b + P₃ * d) + s_p = Q₃ * tbar_a + P₃ * d := h_cs.1.2.1.2.2
  have h_b1_w : Q₂ * b + w_c * d = (Q₂ * b + P₂ * u_c) + w_p := h_cs.1.2.2.1.1
  have h_b1_s : Q₃ * b + s_c * d = (Q₃ * b + P₃ * u_c) + s_p := h_cs.1.2.2.1.2
  have h_b2_w : (Q₂ * b + v_c * d) + w_p = Q₂ * b + P₂ * r_c := h_cs.1.2.2.2.1
  have h_b2_s : (Q₃ * b + z_c * d) + s_p = Q₃ * b + P₃ * r_c := h_cs.1.2.2.2.2
  clear h_cs
  have h_ugr := universal_global_remainder_determinants_and_nine_point_grid_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_univ_wp : ∀ x y : ℕ, (Q₂ * x + P₂ * y) * s_p = (Q₃ * x + P₃ * y) * w_p + p * x + q * y :=
    h_ugr.1.1
  have h_univ_wbarp : ∀ x y : ℕ,
      (Q₃ * x + P₃ * y) * wbar_p = (Q₂ * x + P₂ * y) * sbar_p + p * x + (q + 1) * y :=
    h_ugr.1.2.1
  have h_univ_vq : ∀ x y : ℕ,
      (Q₃ * x + P₃ * y) * v_q = (Q₂ * x + P₂ * y) * z_q + (p - 1) * x + q * y :=
    h_ugr.1.2.2
  clear h_ugr
  -- 1. Pairwise cross-determinants of the three global remainder vectors
  have h_sp_Q₂ : Q₂ * s_p = Q₃ * w_p + p := by
    have h := h_univ_wp 1 0
    rw [mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero] at h
    exact h
  have h_sp_P₂ : P₂ * s_p = P₃ * w_p + q := by
    have h := h_univ_wp 0 1
    linarith only [h]
  have h_sp_wbarp : s_p * wbar_p = w_p * sbar_p + p := by
    have h1 : s_p * (w_p + wbar_p) = Q₂ * s_p := by rw [h_wp_wbar, mul_comm]
    have h2 : w_p * (s_p + sbar_p) = Q₃ * w_p := by rw [h_sp_sbar, mul_comm]
    have h3 : s_p * (w_p + wbar_p) = w_p * s_p + s_p * wbar_p := by ring
    have h4 : w_p * (s_p + sbar_p) = w_p * s_p + w_p * sbar_p := by ring
    linarith only [h_sp_Q₂, h1, h2, h3, h4]
  have h_sp_vq : s_p * v_q = w_p * z_q + q := by
    have h1 : s_p * (w_p + v_q) = P₂ * s_p := by rw [h_wp_vq, mul_comm]
    have h2 : w_p * (s_p + z_q) = P₃ * w_p := by rw [h_sp_zq, mul_comm]
    have h3 : s_p * (w_p + v_q) = w_p * s_p + s_p * v_q := by ring
    have h4 : w_p * (s_p + z_q) = w_p * s_p + w_p * z_q := by ring
    linarith only [h_sp_P₂, h1, h2, h3, h4]
  have h_Q₃_vq : Q₃ * v_q = Q₂ * z_q + (p - 1) := by
    have h := h_univ_vq 1 0
    rw [mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero] at h
    exact h
  have h_wbarp_zq_1 : wbar_p * z_q + (p - 1) = sbar_p * v_q + q := by
    have h1 : (w_p + wbar_p) * z_q = Q₂ * z_q := congr_arg (· * z_q) h_wp_wbar
    have h2 : (s_p + sbar_p) * v_q = Q₃ * v_q := congr_arg (· * v_q) h_sp_sbar
    have h3 : (w_p + wbar_p) * z_q = w_p * z_q + wbar_p * z_q := by ring
    have h4 : (s_p + sbar_p) * v_q = s_p * v_q + sbar_p * v_q := by ring
    linarith only [h1, h2, h3, h4, h_Q₃_vq, h_sp_vq]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
  have hqp1 : q + 1 - p + p = q + 1 := Nat.sub_add_cancel (by linarith only [hp_le_q])
  have h_wbarp_zq_2 : wbar_p * z_q = sbar_p * v_q + (q + 1 - p) := by
    linarith only [h_wbarp_zq_1, hp1, hqp1]
  have h_tbar1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel h_tbar_ge
  have h_rc1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel h_rc_ge
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb_pos
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
  -- 2. Complete eleven-vector grid of (wbar_p, sbar_p)-determinants
  have h_wb_u1 : (s_a * b + z_q) * wbar_p = (w_a * b + v_q) * sbar_p + p * t_a + (q + 1) := by
    have h := h_univ_wbarp t_a 1
    rw [mul_one, mul_one, mul_one] at h
    rw [h_u1_w, h_u1_s, h]
  have h_wb_u2 : (s_c * d + sbar_p) * wbar_p = (w_c * d + wbar_p) * sbar_p + p + (q + 1) * u_c := by
    have h := h_univ_wbarp 1 u_c
    rw [mul_one, mul_one, mul_one, add_comm Q₂ (P₂ * u_c), add_comm Q₃ (P₃ * u_c)] at h
    rw [h_u2_w, h_u2_s, h]
  have h_wb_v1 : (s_a * b + z_c * d) * wbar_p = (w_a * b + v_c * d) * sbar_p + p * t_a + (q + 1) * r_c := by
    rw [h_v1_w, h_v1_s]; exact h_univ_wbarp t_a r_c
  have h_wb_v2 : (sbar_a * b + s_c * d) * wbar_p = (wbar_a * b + w_c * d) * sbar_p + p * tbar_a + (q + 1) * u_c := by
    rw [h_v2_w, h_v2_s]; exact h_univ_wbarp tbar_a u_c
  have h_wb_m : (Q₃ * b + P₃ * d) * wbar_p = (Q₂ * b + P₂ * d) * sbar_p + p * b + (q + 1) * d :=
    h_univ_wbarp b d
  have h_wb_d1 : (s_a * b + s_c * d) * wbar_p =
      (w_a * b + w_c * d) * sbar_p + p * (t_a + 2) + (q + 1) * u_c := by
    have h := h_univ_wbarp t_a u_c
    have h1 : (s_a * b + s_c * d) * wbar_p = (Q₃ * t_a + P₃ * u_c) * wbar_p + 2 * (s_p * wbar_p) := by
      rw [h_d1_s]; ring
    have h2 : (w_a * b + w_c * d) * sbar_p = (Q₂ * t_a + P₂ * u_c) * sbar_p + 2 * (w_p * sbar_p) := by
      rw [h_d1_w]; ring
    have h3 : p * (t_a + 2) = p * t_a + 2 * p := by ring
    linarith only [h, h1, h2, h3, h_sp_wbarp]
  have h_wb_d2 : (sbar_a * b + z_c * d) * wbar_p =
      (wbar_a * b + v_c * d) * sbar_p + p * (tbar_a - 1) + (q + 1) * (r_c - 1) + (q + 1 - p) := by
    have h := h_univ_wbarp tbar_a r_c
    have h1 : (Q₃ * tbar_a + P₃ * r_c) * wbar_p = (sbar_a * b + z_c * d) * wbar_p + 2 * (s_p * wbar_p) := by
      rw [← h_d2_s]; ring
    have h2 : (Q₂ * tbar_a + P₂ * r_c) * sbar_p = (wbar_a * b + v_c * d) * sbar_p + 2 * (w_p * sbar_p) := by
      rw [← h_d2_w]; ring
    have h3 : p * tbar_a = p * (tbar_a - 1) + p := by
      calc p * tbar_a = p * (tbar_a - 1 + 1) := by rw [h_tbar1]
      _ = p * (tbar_a - 1) + p := by ring
    have h4 : (q + 1) * r_c = (q + 1) * (r_c - 1) + (q + 1 - p) + p := by
      calc (q + 1) * r_c = (q + 1) * (r_c - 1 + 1) := by rw [h_rc1]
      _ = (q + 1) * (r_c - 1) + (q + 1) := by ring
      _ = (q + 1) * (r_c - 1) + (q + 1 - p + p) := by rw [hqp1]
      _ = (q + 1) * (r_c - 1) + (q + 1 - p) + p := by ring
    linarith only [h, h1, h2, h3, h4, h_sp_wbarp]
  have h_wb_a1 : (s_a * b + P₃ * d) * wbar_p =
      (w_a * b + P₂ * d) * sbar_p + p * (t_a + 1) + (q + 1) * d := by
    have h := h_univ_wbarp t_a d
    have h1 : (s_a * b + P₃ * d) * wbar_p = (Q₃ * t_a + P₃ * d) * wbar_p + s_p * wbar_p := by
      rw [h_a1_s]; ring
    have h2 : (w_a * b + P₂ * d) * sbar_p = (Q₂ * t_a + P₂ * d) * sbar_p + w_p * sbar_p := by
      rw [h_a1_w]; ring
    have h3 : p * (t_a + 1) = p * t_a + p := by ring
    linarith only [h, h1, h2, h3, h_sp_wbarp]
  have h_wb_a2 : (sbar_a * b + P₃ * d) * wbar_p =
      (wbar_a * b + P₂ * d) * sbar_p + p * (tbar_a - 1) + (q + 1) * d := by
    have h := h_univ_wbarp tbar_a d
    have h1 : (Q₃ * tbar_a + P₃ * d) * wbar_p = (sbar_a * b + P₃ * d) * wbar_p + s_p * wbar_p := by
      rw [← h_a2_s]; ring
    have h2 : (Q₂ * tbar_a + P₂ * d) * sbar_p = (wbar_a * b + P₂ * d) * sbar_p + w_p * sbar_p := by
      rw [← h_a2_w]; ring
    have h3 : p * tbar_a = p * (tbar_a - 1) + p := by
      calc p * tbar_a = p * (tbar_a - 1 + 1) := by rw [h_tbar1]
      _ = p * (tbar_a - 1) + p := by ring
    linarith only [h, h1, h2, h3, h_sp_wbarp]
  have h_wb_b1 : (Q₃ * b + s_c * d) * wbar_p =
      (Q₂ * b + w_c * d) * sbar_p + p * (b + 1) + (q + 1) * u_c := by
    have h := h_univ_wbarp b u_c
    have h1 : (Q₃ * b + s_c * d) * wbar_p = (Q₃ * b + P₃ * u_c) * wbar_p + s_p * wbar_p := by
      rw [h_b1_s]; ring
    have h2 : (Q₂ * b + w_c * d) * sbar_p = (Q₂ * b + P₂ * u_c) * sbar_p + w_p * sbar_p := by
      rw [h_b1_w]; ring
    have h3 : p * (b + 1) = p * b + p := by ring
    linarith only [h, h1, h2, h3, h_sp_wbarp]
  have h_wb_b2 : (Q₃ * b + z_c * d) * wbar_p =
      (Q₂ * b + v_c * d) * sbar_p + p * (b - 1) + (q + 1) * r_c := by
    have h := h_univ_wbarp b r_c
    have h1 : (Q₃ * b + P₃ * r_c) * wbar_p = (Q₃ * b + z_c * d) * wbar_p + s_p * wbar_p := by
      rw [← h_b2_s]; ring
    have h2 : (Q₂ * b + P₂ * r_c) * sbar_p = (Q₂ * b + v_c * d) * sbar_p + w_p * sbar_p := by
      rw [← h_b2_w]; ring
    have h3 : p * b = p * (b - 1) + p := by
      calc p * b = p * (b - 1 + 1) := by rw [hb1]
      _ = p * (b - 1) + p := by ring
    linarith only [h, h1, h2, h3, h_sp_wbarp]
  -- 3. Complete eleven-vector grid of (v_q, z_q)-determinants
  have h_vq_u1 : (s_a * b + z_q) * v_q = (w_a * b + v_q) * z_q + (p - 1) * t_a + q := by
    have h := h_univ_vq t_a 1
    rw [mul_one, mul_one, mul_one] at h
    rw [h_u1_w, h_u1_s, h]
  have h_vq_u2 : (s_c * d + sbar_p) * v_q = (w_c * d + wbar_p) * z_q + (p - 1) + q * u_c := by
    have h := h_univ_vq 1 u_c
    rw [mul_one, mul_one, mul_one, add_comm Q₂ (P₂ * u_c), add_comm Q₃ (P₃ * u_c)] at h
    rw [h_u2_w, h_u2_s, h]
  have h_vq_v1 : (s_a * b + z_c * d) * v_q = (w_a * b + v_c * d) * z_q + (p - 1) * t_a + q * r_c := by
    rw [h_v1_w, h_v1_s]; exact h_univ_vq t_a r_c
  have h_vq_v2 : (sbar_a * b + s_c * d) * v_q = (wbar_a * b + w_c * d) * z_q + (p - 1) * tbar_a + q * u_c := by
    rw [h_v2_w, h_v2_s]; exact h_univ_vq tbar_a u_c
  have h_vq_m : (Q₃ * b + P₃ * d) * v_q = (Q₂ * b + P₂ * d) * z_q + (p - 1) * b + q * d :=
    h_univ_vq b d
  have h_vq_d1 : (s_a * b + s_c * d) * v_q =
      (w_a * b + w_c * d) * z_q + (p - 1) * t_a + q * (u_c + 2) := by
    have h := h_univ_vq t_a u_c
    have h1 : (s_a * b + s_c * d) * v_q = (Q₃ * t_a + P₃ * u_c) * v_q + 2 * (s_p * v_q) := by
      rw [h_d1_s]; ring
    have h2 : (w_a * b + w_c * d) * z_q = (Q₂ * t_a + P₂ * u_c) * z_q + 2 * (w_p * z_q) := by
      rw [h_d1_w]; ring
    have h3 : q * (u_c + 2) = q * u_c + 2 * q := by ring
    linarith only [h, h1, h2, h3, h_sp_vq]
  have h_vq_d2 : (sbar_a * b + z_c * d) * v_q + q =
      (wbar_a * b + v_c * d) * z_q + (p - 1) * tbar_a + q * (r_c - 1) := by
    have h := h_univ_vq tbar_a r_c
    have h1 : (Q₃ * tbar_a + P₃ * r_c) * v_q = (sbar_a * b + z_c * d) * v_q + 2 * (s_p * v_q) := by
      rw [← h_d2_s]; ring
    have h2 : (Q₂ * tbar_a + P₂ * r_c) * z_q = (wbar_a * b + v_c * d) * z_q + 2 * (w_p * z_q) := by
      rw [← h_d2_w]; ring
    have h3 : q * r_c = q * (r_c - 1) + q := by
      calc q * r_c = q * (r_c - 1 + 1) := by rw [h_rc1]
      _ = q * (r_c - 1) + q := by ring
    linarith only [h, h1, h2, h3, h_sp_vq]
  have h_vq_a1 : (s_a * b + P₃ * d) * v_q =
      (w_a * b + P₂ * d) * z_q + (p - 1) * t_a + q * (d + 1) := by
    have h := h_univ_vq t_a d
    have h1 : (s_a * b + P₃ * d) * v_q = (Q₃ * t_a + P₃ * d) * v_q + s_p * v_q := by
      rw [h_a1_s]; ring
    have h2 : (w_a * b + P₂ * d) * z_q = (Q₂ * t_a + P₂ * d) * z_q + w_p * z_q := by
      rw [h_a1_w]; ring
    have h3 : q * (d + 1) = q * d + q := by ring
    linarith only [h, h1, h2, h3, h_sp_vq]
  have h_vq_a2 : (sbar_a * b + P₃ * d) * v_q =
      (wbar_a * b + P₂ * d) * z_q + (p - 1) * tbar_a + q * (d - 1) := by
    have h := h_univ_vq tbar_a d
    have h1 : (Q₃ * tbar_a + P₃ * d) * v_q = (sbar_a * b + P₃ * d) * v_q + s_p * v_q := by
      rw [← h_a2_s]; ring
    have h2 : (Q₂ * tbar_a + P₂ * d) * z_q = (wbar_a * b + P₂ * d) * z_q + w_p * z_q := by
      rw [← h_a2_w]; ring
    have h3 : q * d = q * (d - 1) + q := by
      calc q * d = q * (d - 1 + 1) := by rw [hd1]
      _ = q * (d - 1) + q := by ring
    linarith only [h, h1, h2, h3, h_sp_vq]
  have h_vq_b1 : (Q₃ * b + s_c * d) * v_q =
      (Q₂ * b + w_c * d) * z_q + (p - 1) * b + q * (u_c + 1) := by
    have h := h_univ_vq b u_c
    have h1 : (Q₃ * b + s_c * d) * v_q = (Q₃ * b + P₃ * u_c) * v_q + s_p * v_q := by
      rw [h_b1_s]; ring
    have h2 : (Q₂ * b + w_c * d) * z_q = (Q₂ * b + P₂ * u_c) * z_q + w_p * z_q := by
      rw [h_b1_w]; ring
    have h3 : q * (u_c + 1) = q * u_c + q := by ring
    linarith only [h, h1, h2, h3, h_sp_vq]
  have h_vq_b2 : (Q₃ * b + z_c * d) * v_q =
      (Q₂ * b + v_c * d) * z_q + (p - 1) * b + q * (r_c - 1) := by
    have h := h_univ_vq b r_c
    have h1 : (Q₃ * b + P₃ * r_c) * v_q = (Q₃ * b + z_c * d) * v_q + s_p * v_q := by
      rw [← h_b2_s]; ring
    have h2 : (Q₂ * b + P₂ * r_c) * z_q = (Q₂ * b + v_c * d) * z_q + w_p * z_q := by
      rw [← h_b2_w]; ring
    have h3 : q * r_c = q * (r_c - 1) + q := by
      calc q * r_c = q * (r_c - 1 + 1) := by rw [h_rc1]
      _ = q * (r_c - 1) + q := by ring
    linarith only [h, h1, h2, h3, h_sp_vq]
  exact ⟨⟨h_sp_wbarp, h_sp_vq, h_wbarp_zq_1, h_wbarp_zq_2⟩,
    ⟨⟨h_wb_u1, h_wb_u2⟩,
     ⟨h_wb_d1, h_wb_d2, h_wb_v1, h_wb_v2⟩,
     ⟨h_wb_a1, h_wb_a2, h_wb_b1, h_wb_b2, h_wb_m⟩⟩,
    ⟨⟨h_vq_u1, h_vq_u2⟩,
     ⟨h_vq_d1, h_vq_d2, h_vq_v1, h_vq_v2⟩,
     ⟨h_vq_a1, h_vq_a2, h_vq_b1, h_vq_b2, h_vq_m⟩⟩⟩

/-- **Universal Bilinear $\mathrm{SL}_2(\mathbb{Z})$ Remainder-Shift Determinant Laws and Complement-Switched Grid (Theorem 255)**:
Under the hypotheses of `complementary_and_dual_global_remainder_determinant_grids_of_lt_Q₃`:
1. **Four Universal Bilinear $\mathrm{SL}_2(\mathbb{Z})$ Remainder-Shift Determinant Laws**:
   For any $x_1, y_1, k_1, x_2, y_2, k_2 \in \mathbb{N}$:
   $$\begin{aligned}
   (Q_3 x_1 + P_3 y_1)(Q_2 x_2 + P_2 y_2) + x_1 y_2
     &= (Q_2 x_1 + P_2 y_1)(Q_3 x_2 + P_3 y_2) + y_1 x_2, \\
   ((Q_3 x_1 + P_3 y_1) + k_1 s_p)((Q_2 x_2 + P_2 y_2) + k_2 w_p) + x_1 y_2 + k_2(p x_1 + q y_1)
     &= ((Q_2 x_1 + P_2 y_1) + k_1 w_p)((Q_3 x_2 + P_3 y_2) + k_2 s_p) + y_1 x_2 + k_1(p x_2 + q y_2), \\
   ((Q_3 x_1 + P_3 y_1) + k_1 \bar{s}_p)((Q_2 x_2 + P_2 y_2) + k_2 \bar{w}_p) + x_1 y_2 + k_1(p x_2 + (q + 1) y_2)
     &= ((Q_2 x_1 + P_2 y_1) + k_1 \bar{w}_p)((Q_3 x_2 + P_3 y_2) + k_2 \bar{s}_p) + y_1 x_2 + k_2(p x_1 + (q + 1) y_1), \\
   ((Q_3 x_1 + P_3 y_1) + k_1 z_q)((Q_2 x_2 + P_2 y_2) + k_2 v_q) + x_1 y_2 + k_1((p - 1) x_2 + q y_2)
     &= ((Q_2 x_1 + P_2 y_1) + k_1 v_q)((Q_3 x_2 + P_3 y_2) + k_2 z_q) + y_1 x_2 + k_2((p - 1) x_1 + q y_1).
   \end{aligned}$$
2. **Complement-Switched Midpoint Sum and Shift-Pair Cross-Determinants**:
   $$R_1 + R_2 = L(t_a, u_c) + L(\bar{t}_a, r_c) = L(b, d) = M,$$
    together with the cross-determinants of $(R_1, M)$, $(R_2, M)$, and the six $(w_p, s_p)$-shift pairs
   $(R_1, D_1)$, $(R_2, D_2)$, $(L(t_a, d), A_1)$, $(L(\bar{t}_a, d), A_2)$, $(L(b, u_c), B_1)$, $(L(b, r_c), B_2)$.
3. **Cross-Determinants of $\{R_1, R_2\}$ with the Uncoupled Cofactor Vectors $\{A_1, B_1, A_2, B_2\}$**:
   $$\begin{aligned}
   (Q_2 t_a + P_2 u_c)(s_a b + P_3 d) &= (Q_3 t_a + P_3 u_c)(w_a b + P_2 d) + (p + r_c) t_a + q u_c, \\
   (Q_2 t_a + P_2 u_c)(Q_3 b + s_c d) &= (Q_3 t_a + P_3 u_c)(Q_2 b + w_c d) + p t_a + (q - \bar{t}_a) u_c, \\
   (Q_2 \bar{t}_a + P_2 r_c)(\bar{s}_a b + P_3 d) + p \bar{t}_a + q r_c &= (Q_3 \bar{t}_a + P_3 r_c)(\bar{w}_a b + P_2 d) + \bar{t}_a u_c, \\
   (Q_3 \bar{t}_a + P_3 r_c)(Q_2 b + v_c d) &= (Q_2 \bar{t}_a + P_2 r_c)(Q_3 b + z_c d) + p \bar{t}_a + (q + t_a) r_c.
   \end{aligned}$$ -/
theorem universal_bilinear_remainder_shift_determinants_and_complement_switched_grid_of_lt_Q₃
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
    -- 1. Four universal bilinear SL₂(ℤ) remainder-shift determinant laws
    ((∀ x₁ y₁ x₂ y₂ : ℕ,
        (Q₃ * x₁ + P₃ * y₁) * (Q₂ * x₂ + P₂ * y₂) + x₁ * y₂ =
        (Q₂ * x₁ + P₂ * y₁) * (Q₃ * x₂ + P₃ * y₂) + y₁ * x₂) ∧
     (∀ x₁ y₁ k₁ x₂ y₂ k₂ : ℕ,
        ((Q₃ * x₁ + P₃ * y₁) + k₁ * s_p) * ((Q₂ * x₂ + P₂ * y₂) + k₂ * w_p) +
          x₁ * y₂ + k₂ * (p * x₁ + q * y₁) =
        ((Q₂ * x₁ + P₂ * y₁) + k₁ * w_p) * ((Q₃ * x₂ + P₃ * y₂) + k₂ * s_p) +
          y₁ * x₂ + k₁ * (p * x₂ + q * y₂)) ∧
     (∀ x₁ y₁ k₁ x₂ y₂ k₂ : ℕ,
        ((Q₃ * x₁ + P₃ * y₁) + k₁ * sbar_p) * ((Q₂ * x₂ + P₂ * y₂) + k₂ * wbar_p) +
          x₁ * y₂ + k₁ * (p * x₂ + (q + 1) * y₂) =
        ((Q₂ * x₁ + P₂ * y₁) + k₁ * wbar_p) * ((Q₃ * x₂ + P₃ * y₂) + k₂ * sbar_p) +
          y₁ * x₂ + k₂ * (p * x₁ + (q + 1) * y₁)) ∧
     (∀ x₁ y₁ k₁ x₂ y₂ k₂ : ℕ,
        ((Q₃ * x₁ + P₃ * y₁) + k₁ * z_q) * ((Q₂ * x₂ + P₂ * y₂) + k₂ * v_q) +
          x₁ * y₂ + k₁ * ((p - 1) * x₂ + q * y₂) =
        ((Q₂ * x₁ + P₂ * y₁) + k₁ * v_q) * ((Q₃ * x₂ + P₃ * y₂) + k₂ * z_q) +
          y₁ * x₂ + k₂ * ((p - 1) * x₁ + q * y₁))) ∧
    -- 2. Complement-switched midpoint sum and shift-pair cross-determinants
    (((Q₂ * t_a + P₂ * u_c) + (Q₂ * tbar_a + P₂ * r_c) = Q₂ * b + P₂ * d ∧
      (Q₃ * t_a + P₃ * u_c) + (Q₃ * tbar_a + P₃ * r_c) = Q₃ * b + P₃ * d ∧
      (Q₃ * t_a + P₃ * u_c) * (Q₂ * b + P₂ * d) + t_a * d =
        (Q₂ * t_a + P₂ * u_c) * (Q₃ * b + P₃ * d) + b * u_c ∧
      (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * b + P₂ * d) + tbar_a * d =
        (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * b + P₃ * d) + b * r_c) ∧
     ((Q₂ * t_a + P₂ * u_c) * (s_a * b + s_c * d) =
        (Q₃ * t_a + P₃ * u_c) * (w_a * b + w_c * d) + 2 * (p * t_a + q * u_c) ∧
      (Q₃ * tbar_a + P₃ * r_c) * (wbar_a * b + v_c * d) =
        (Q₂ * tbar_a + P₂ * r_c) * (sbar_a * b + z_c * d) + 2 * (p * tbar_a + q * r_c) ∧
      (Q₂ * t_a + P₂ * d) * (s_a * b + P₃ * d) =
        (Q₃ * t_a + P₃ * d) * (w_a * b + P₂ * d) + p * t_a + q * d ∧
      (Q₃ * tbar_a + P₃ * d) * (wbar_a * b + P₂ * d) =
        (Q₂ * tbar_a + P₂ * d) * (sbar_a * b + P₃ * d) + p * tbar_a + q * d ∧
      (Q₂ * b + P₂ * u_c) * (Q₃ * b + s_c * d) =
        (Q₃ * b + P₃ * u_c) * (Q₂ * b + w_c * d) + p * b + q * u_c ∧
      (Q₃ * b + P₃ * r_c) * (Q₂ * b + v_c * d) =
        (Q₂ * b + P₂ * r_c) * (Q₃ * b + z_c * d) + p * b + q * r_c)) ∧
    -- 3. Cross-determinants of {R₁, R₂} with {A₁, B₁, A₂, B₂}
    ((Q₂ * t_a + P₂ * u_c) * (s_a * b + P₃ * d) =
        (Q₃ * t_a + P₃ * u_c) * (w_a * b + P₂ * d) + (p + r_c) * t_a + q * u_c ∧
     (Q₃ * t_a + P₃ * u_c) * (Q₂ * b + w_c * d) + p * t_a + q * u_c =
        (Q₂ * t_a + P₂ * u_c) * (Q₃ * b + s_c * d) + tbar_a * u_c ∧
     (Q₂ * t_a + P₂ * u_c) * (Q₃ * b + s_c * d) =
        (Q₃ * t_a + P₃ * u_c) * (Q₂ * b + w_c * d) + p * t_a + (q - tbar_a) * u_c ∧
     (Q₂ * tbar_a + P₂ * r_c) * (sbar_a * b + P₃ * d) + p * tbar_a + q * r_c =
        (Q₃ * tbar_a + P₃ * r_c) * (wbar_a * b + P₂ * d) + tbar_a * u_c ∧
     (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * b + v_c * d) =
        (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * b + z_c * d) + p * tbar_a + (q + t_a) * r_c) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_jd.1.1.1
  have h_rc_uc : r_c + u_c = d := h_jd.1.2.1
  clear h_jd
  have h_upv := uncoupled_parallelogram_vertex_cross_determinants_and_slope_sandwich_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hb_le_p : b ≤ p := h_upv.2.1.1.1
  have hp_le_q : p ≤ q := h_upv.2.1.1.2.1
  clear h_upv
  have h_tbar_le_q : tbar_a ≤ q := by linarith only [h_ta_tbar, hb_le_p, hp_le_q]
  have h_qtbar : q - tbar_a + tbar_a = q := Nat.sub_add_cancel h_tbar_le_q
  have h_cs := complement_switched_remainder_vectors_and_four_gcd_lattice_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_d1_w : w_a * b + w_c * d = (Q₂ * t_a + P₂ * u_c) + 2 * w_p := h_cs.1.1.1.1
  have h_d1_s : s_a * b + s_c * d = (Q₃ * t_a + P₃ * u_c) + 2 * s_p := h_cs.1.1.1.2
  have h_d2_w : (wbar_a * b + v_c * d) + 2 * w_p = Q₂ * tbar_a + P₂ * r_c := h_cs.1.1.2.1
  have h_d2_s : (sbar_a * b + z_c * d) + 2 * s_p = Q₃ * tbar_a + P₃ * r_c := h_cs.1.1.2.2
  have h_a1_w : w_a * b + P₂ * d = (Q₂ * t_a + P₂ * d) + w_p := h_cs.1.2.1.1.1
  have h_a1_s : s_a * b + P₃ * d = (Q₃ * t_a + P₃ * d) + s_p := h_cs.1.2.1.1.2
  have h_a2_w : (wbar_a * b + P₂ * d) + w_p = Q₂ * tbar_a + P₂ * d := h_cs.1.2.1.2.1
  have h_a2_s : (sbar_a * b + P₃ * d) + s_p = Q₃ * tbar_a + P₃ * d := h_cs.1.2.1.2.2
  have h_b1_w : Q₂ * b + w_c * d = (Q₂ * b + P₂ * u_c) + w_p := h_cs.1.2.2.1.1
  have h_b1_s : Q₃ * b + s_c * d = (Q₃ * b + P₃ * u_c) + s_p := h_cs.1.2.2.1.2
  have h_b2_w : (Q₂ * b + v_c * d) + w_p = Q₂ * b + P₂ * r_c := h_cs.1.2.2.2.1
  have h_b2_s : (Q₃ * b + z_c * d) + s_p = Q₃ * b + P₃ * r_c := h_cs.1.2.2.2.2
  clear h_cs
  have h_ugr := universal_global_remainder_determinants_and_nine_point_grid_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_univ_wp : ∀ x y : ℕ, (Q₂ * x + P₂ * y) * s_p = (Q₃ * x + P₃ * y) * w_p + p * x + q * y :=
    h_ugr.1.1
  have h_univ_wbarp : ∀ x y : ℕ,
      (Q₃ * x + P₃ * y) * wbar_p = (Q₂ * x + P₂ * y) * sbar_p + p * x + (q + 1) * y :=
    h_ugr.1.2.1
  have h_univ_vq : ∀ x y : ℕ,
      (Q₃ * x + P₃ * y) * v_q = (Q₂ * x + P₂ * y) * z_q + (p - 1) * x + q * y :=
    h_ugr.1.2.2
  clear h_ugr
  -- 1. Four universal bilinear SL₂(ℤ) remainder-shift determinant laws
  have h_bilin_0 : ∀ x₁ y₁ x₂ y₂ : ℕ,
      (Q₃ * x₁ + P₃ * y₁) * (Q₂ * x₂ + P₂ * y₂) + x₁ * y₂ =
      (Q₂ * x₁ + P₂ * y₁) * (Q₃ * x₂ + P₃ * y₂) + y₁ * x₂ := by
    intro x₁ y₁ x₂ y₂
    calc (Q₃ * x₁ + P₃ * y₁) * (Q₂ * x₂ + P₂ * y₂) + x₁ * y₂
        = Q₂ * Q₃ * (x₁ * x₂) + P₂ * P₃ * (y₁ * y₂) +
          (Q₃ * P₂ + 1) * (x₁ * y₂) + (P₃ * Q₂) * (y₁ * x₂) := by ring
      _ = Q₂ * Q₃ * (x₁ * x₂) + P₂ * P₃ * (y₁ * y₂) +
          (P₃ * Q₂) * (x₁ * y₂) + (Q₃ * P₂ + 1) * (y₁ * x₂) := by rw [h_det3]
      _ = (Q₂ * x₁ + P₂ * y₁) * (Q₃ * x₂ + P₃ * y₂) + y₁ * x₂ := by ring
  have h_bilin_wp : ∀ x₁ y₁ k₁ x₂ y₂ k₂ : ℕ,
      ((Q₃ * x₁ + P₃ * y₁) + k₁ * s_p) * ((Q₂ * x₂ + P₂ * y₂) + k₂ * w_p) +
        x₁ * y₂ + k₂ * (p * x₁ + q * y₁) =
      ((Q₂ * x₁ + P₂ * y₁) + k₁ * w_p) * ((Q₃ * x₂ + P₃ * y₂) + k₂ * s_p) +
        y₁ * x₂ + k₁ * (p * x₂ + q * y₂) := by
    intro x₁ y₁ k₁ x₂ y₂ k₂
    have h0 := h_bilin_0 x₁ y₁ x₂ y₂
    have h1 := congr_arg (k₂ * ·) (h_univ_wp x₁ y₁)
    have h2 := congr_arg (k₁ * ·) (h_univ_wp x₂ y₂)
    have h3 : ((Q₃ * x₁ + P₃ * y₁) + k₁ * s_p) * ((Q₂ * x₂ + P₂ * y₂) + k₂ * w_p) +
        x₁ * y₂ + k₂ * (p * x₁ + q * y₁) =
        ((Q₃ * x₁ + P₃ * y₁) * (Q₂ * x₂ + P₂ * y₂) + x₁ * y₂) +
        k₁ * ((Q₂ * x₂ + P₂ * y₂) * s_p) +
        (k₂ * ((Q₃ * x₁ + P₃ * y₁) * w_p + p * x₁ + q * y₁)) +
        k₁ * k₂ * (w_p * s_p) := by ring
    have h4 : ((Q₂ * x₁ + P₂ * y₁) + k₁ * w_p) * ((Q₃ * x₂ + P₃ * y₂) + k₂ * s_p) +
        y₁ * x₂ + k₁ * (p * x₂ + q * y₂) =
        ((Q₂ * x₁ + P₂ * y₁) * (Q₃ * x₂ + P₃ * y₂) + y₁ * x₂) +
        k₂ * ((Q₂ * x₁ + P₂ * y₁) * s_p) +
        (k₁ * ((Q₃ * x₂ + P₃ * y₂) * w_p + p * x₂ + q * y₂)) +
        k₁ * k₂ * (w_p * s_p) := by ring
    linarith only [h0, h1, h2, h3, h4]
  have h_bilin_wbarp : ∀ x₁ y₁ k₁ x₂ y₂ k₂ : ℕ,
      ((Q₃ * x₁ + P₃ * y₁) + k₁ * sbar_p) * ((Q₂ * x₂ + P₂ * y₂) + k₂ * wbar_p) +
        x₁ * y₂ + k₁ * (p * x₂ + (q + 1) * y₂) =
      ((Q₂ * x₁ + P₂ * y₁) + k₁ * wbar_p) * ((Q₃ * x₂ + P₃ * y₂) + k₂ * sbar_p) +
        y₁ * x₂ + k₂ * (p * x₁ + (q + 1) * y₁) := by
    intro x₁ y₁ k₁ x₂ y₂ k₂
    have h0 := h_bilin_0 x₁ y₁ x₂ y₂
    have h1 := congr_arg (k₂ * ·) (h_univ_wbarp x₁ y₁)
    have h2 := congr_arg (k₁ * ·) (h_univ_wbarp x₂ y₂)
    have h3 : ((Q₃ * x₁ + P₃ * y₁) + k₁ * sbar_p) * ((Q₂ * x₂ + P₂ * y₂) + k₂ * wbar_p) +
        x₁ * y₂ + k₁ * (p * x₂ + (q + 1) * y₂) =
        ((Q₃ * x₁ + P₃ * y₁) * (Q₂ * x₂ + P₂ * y₂) + x₁ * y₂) +
        k₂ * ((Q₃ * x₁ + P₃ * y₁) * wbar_p) +
        (k₁ * ((Q₂ * x₂ + P₂ * y₂) * sbar_p + p * x₂ + (q + 1) * y₂)) +
        k₁ * k₂ * (wbar_p * sbar_p) := by ring
    have h4 : ((Q₂ * x₁ + P₂ * y₁) + k₁ * wbar_p) * ((Q₃ * x₂ + P₃ * y₂) + k₂ * sbar_p) +
        y₁ * x₂ + k₂ * (p * x₁ + (q + 1) * y₁) =
        ((Q₂ * x₁ + P₂ * y₁) * (Q₃ * x₂ + P₃ * y₂) + y₁ * x₂) +
        k₁ * ((Q₃ * x₂ + P₃ * y₂) * wbar_p) +
        (k₂ * ((Q₂ * x₁ + P₂ * y₁) * sbar_p + p * x₁ + (q + 1) * y₁)) +
        k₁ * k₂ * (wbar_p * sbar_p) := by ring
    linarith only [h0, h1, h2, h3, h4]
  have h_bilin_vq : ∀ x₁ y₁ k₁ x₂ y₂ k₂ : ℕ,
      ((Q₃ * x₁ + P₃ * y₁) + k₁ * z_q) * ((Q₂ * x₂ + P₂ * y₂) + k₂ * v_q) +
        x₁ * y₂ + k₁ * ((p - 1) * x₂ + q * y₂) =
      ((Q₂ * x₁ + P₂ * y₁) + k₁ * v_q) * ((Q₃ * x₂ + P₃ * y₂) + k₂ * z_q) +
        y₁ * x₂ + k₂ * ((p - 1) * x₁ + q * y₁) := by
    intro x₁ y₁ k₁ x₂ y₂ k₂
    have h0 := h_bilin_0 x₁ y₁ x₂ y₂
    have h1 := congr_arg (k₂ * ·) (h_univ_vq x₁ y₁)
    have h2 := congr_arg (k₁ * ·) (h_univ_vq x₂ y₂)
    have h3 : ((Q₃ * x₁ + P₃ * y₁) + k₁ * z_q) * ((Q₂ * x₂ + P₂ * y₂) + k₂ * v_q) +
        x₁ * y₂ + k₁ * ((p - 1) * x₂ + q * y₂) =
        ((Q₃ * x₁ + P₃ * y₁) * (Q₂ * x₂ + P₂ * y₂) + x₁ * y₂) +
        k₂ * ((Q₃ * x₁ + P₃ * y₁) * v_q) +
        (k₁ * ((Q₂ * x₂ + P₂ * y₂) * z_q + (p - 1) * x₂ + q * y₂)) +
        k₁ * k₂ * (v_q * z_q) := by ring
    have h4 : ((Q₂ * x₁ + P₂ * y₁) + k₁ * v_q) * ((Q₃ * x₂ + P₃ * y₂) + k₂ * z_q) +
        y₁ * x₂ + k₂ * ((p - 1) * x₁ + q * y₁) =
        ((Q₂ * x₁ + P₂ * y₁) * (Q₃ * x₂ + P₃ * y₂) + y₁ * x₂) +
        k₁ * ((Q₃ * x₂ + P₃ * y₂) * v_q) +
        (k₂ * ((Q₂ * x₁ + P₂ * y₁) * z_q + (p - 1) * x₁ + q * y₁)) +
        k₁ * k₂ * (v_q * z_q) := by ring
    linarith only [h0, h1, h2, h3, h4]
  -- 2. Complement-switched midpoint sum and shift-pair cross-determinants
  have h_r1_r2_w : (Q₂ * t_a + P₂ * u_c) + (Q₂ * tbar_a + P₂ * r_c) = Q₂ * b + P₂ * d := by
    calc (Q₂ * t_a + P₂ * u_c) + (Q₂ * tbar_a + P₂ * r_c)
        = Q₂ * (t_a + tbar_a) + P₂ * (r_c + u_c) := by ring
      _ = Q₂ * b + P₂ * d := by rw [h_ta_tbar, h_rc_uc]
  have h_r1_r2_s : (Q₃ * t_a + P₃ * u_c) + (Q₃ * tbar_a + P₃ * r_c) = Q₃ * b + P₃ * d := by
    calc (Q₃ * t_a + P₃ * u_c) + (Q₃ * tbar_a + P₃ * r_c)
        = Q₃ * (t_a + tbar_a) + P₃ * (r_c + u_c) := by ring
      _ = Q₃ * b + P₃ * d := by rw [h_ta_tbar, h_rc_uc]
  have h_det_r1_m : (Q₃ * t_a + P₃ * u_c) * (Q₂ * b + P₂ * d) + t_a * d =
      (Q₂ * t_a + P₂ * u_c) * (Q₃ * b + P₃ * d) + b * u_c := by
    have h := h_bilin_0 t_a u_c b d
    linarith only [h, mul_comm u_c b]
  have h_det_r2_m : (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * b + P₂ * d) + tbar_a * d =
      (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * b + P₃ * d) + b * r_c := by
    have h := h_bilin_0 tbar_a r_c b d
    linarith only [h, mul_comm r_c b]
  have h_sh_r1_d1 : (Q₂ * t_a + P₂ * u_c) * (s_a * b + s_c * d) =
      (Q₃ * t_a + P₃ * u_c) * (w_a * b + w_c * d) + 2 * (p * t_a + q * u_c) := by
    have h := h_univ_wp t_a u_c
    have h1 : (Q₂ * t_a + P₂ * u_c) * (s_a * b + s_c * d) =
        (Q₂ * t_a + P₂ * u_c) * (Q₃ * t_a + P₃ * u_c) + 2 * ((Q₂ * t_a + P₂ * u_c) * s_p) := by
      rw [h_d1_s]; ring
    have h2 : (Q₃ * t_a + P₃ * u_c) * (w_a * b + w_c * d) =
        (Q₂ * t_a + P₂ * u_c) * (Q₃ * t_a + P₃ * u_c) + 2 * ((Q₃ * t_a + P₃ * u_c) * w_p) := by
      rw [h_d1_w]; ring
    linarith only [h, h1, h2]
  have h_sh_r2_d2 : (Q₃ * tbar_a + P₃ * r_c) * (wbar_a * b + v_c * d) =
      (Q₂ * tbar_a + P₂ * r_c) * (sbar_a * b + z_c * d) + 2 * (p * tbar_a + q * r_c) := by
    have h := h_univ_wp tbar_a r_c
    have h1 : (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * tbar_a + P₂ * r_c) =
        (Q₃ * tbar_a + P₃ * r_c) * (wbar_a * b + v_c * d) + 2 * ((Q₃ * tbar_a + P₃ * r_c) * w_p) := by
      rw [← h_d2_w]; ring
    have h2 : (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * tbar_a + P₂ * r_c) =
        (Q₂ * tbar_a + P₂ * r_c) * (sbar_a * b + z_c * d) + 2 * ((Q₂ * tbar_a + P₂ * r_c) * s_p) := by
      rw [← h_d2_s]; ring
    linarith only [h, h1, h2]
  have h_sh_a1 : (Q₂ * t_a + P₂ * d) * (s_a * b + P₃ * d) =
      (Q₃ * t_a + P₃ * d) * (w_a * b + P₂ * d) + p * t_a + q * d := by
    have h := h_univ_wp t_a d
    have h1 : (Q₂ * t_a + P₂ * d) * (s_a * b + P₃ * d) =
        (Q₂ * t_a + P₂ * d) * (Q₃ * t_a + P₃ * d) + (Q₂ * t_a + P₂ * d) * s_p := by
      rw [h_a1_s]; ring
    have h2 : (Q₃ * t_a + P₃ * d) * (w_a * b + P₂ * d) =
        (Q₂ * t_a + P₂ * d) * (Q₃ * t_a + P₃ * d) + (Q₃ * t_a + P₃ * d) * w_p := by
      rw [h_a1_w]; ring
    linarith only [h, h1, h2]
  have h_sh_a2 : (Q₃ * tbar_a + P₃ * d) * (wbar_a * b + P₂ * d) =
      (Q₂ * tbar_a + P₂ * d) * (sbar_a * b + P₃ * d) + p * tbar_a + q * d := by
    have h := h_univ_wp tbar_a d
    have h1 : (Q₃ * tbar_a + P₃ * d) * (Q₂ * tbar_a + P₂ * d) =
        (Q₃ * tbar_a + P₃ * d) * (wbar_a * b + P₂ * d) + (Q₃ * tbar_a + P₃ * d) * w_p := by
      rw [← h_a2_w]; ring
    have h2 : (Q₃ * tbar_a + P₃ * d) * (Q₂ * tbar_a + P₂ * d) =
        (Q₂ * tbar_a + P₂ * d) * (sbar_a * b + P₃ * d) + (Q₂ * tbar_a + P₂ * d) * s_p := by
      rw [← h_a2_s]; ring
    linarith only [h, h1, h2]
  have h_sh_b1 : (Q₂ * b + P₂ * u_c) * (Q₃ * b + s_c * d) =
      (Q₃ * b + P₃ * u_c) * (Q₂ * b + w_c * d) + p * b + q * u_c := by
    have h := h_univ_wp b u_c
    have h1 : (Q₂ * b + P₂ * u_c) * (Q₃ * b + s_c * d) =
        (Q₂ * b + P₂ * u_c) * (Q₃ * b + P₃ * u_c) + (Q₂ * b + P₂ * u_c) * s_p := by
      rw [h_b1_s]; ring
    have h2 : (Q₃ * b + P₃ * u_c) * (Q₂ * b + w_c * d) =
        (Q₂ * b + P₂ * u_c) * (Q₃ * b + P₃ * u_c) + (Q₃ * b + P₃ * u_c) * w_p := by
      rw [h_b1_w]; ring
    linarith only [h, h1, h2]
  have h_sh_b2 : (Q₃ * b + P₃ * r_c) * (Q₂ * b + v_c * d) =
      (Q₂ * b + P₂ * r_c) * (Q₃ * b + z_c * d) + p * b + q * r_c := by
    have h := h_univ_wp b r_c
    have h1 : (Q₃ * b + P₃ * r_c) * (Q₂ * b + P₂ * r_c) =
        (Q₃ * b + P₃ * r_c) * (Q₂ * b + v_c * d) + (Q₃ * b + P₃ * r_c) * w_p := by
      rw [← h_b2_w]; ring
    have h2 : (Q₃ * b + P₃ * r_c) * (Q₂ * b + P₂ * r_c) =
        (Q₂ * b + P₂ * r_c) * (Q₃ * b + z_c * d) + (Q₂ * b + P₂ * r_c) * s_p := by
      rw [← h_b2_s]; ring
    linarith only [h, h1, h2]
  -- 3. Cross-determinants of {R₁, R₂} with {A₁, B₁, A₂, B₂}
  have h_det_r1_a1 : (Q₂ * t_a + P₂ * u_c) * (s_a * b + P₃ * d) =
      (Q₃ * t_a + P₃ * u_c) * (w_a * b + P₂ * d) + (p + r_c) * t_a + q * u_c := by
    have h := h_bilin_wp t_a u_c 0 t_a d 1
    rw [zero_mul, add_zero, zero_mul, add_zero, zero_mul, add_zero,
      one_mul, one_mul, one_mul, ← h_a1_w, ← h_a1_s] at h
    have h1 : t_a * d = u_c * t_a + r_c * t_a := by rw [← h_rc_uc]; ring
    have h2 : (p + r_c) * t_a = p * t_a + r_c * t_a := by ring
    linarith only [h, h1, h2]
  have h_det_r1_b1_1 : (Q₃ * t_a + P₃ * u_c) * (Q₂ * b + w_c * d) + p * t_a + q * u_c =
      (Q₂ * t_a + P₂ * u_c) * (Q₃ * b + s_c * d) + tbar_a * u_c := by
    have h := h_bilin_wp t_a u_c 0 b u_c 1
    rw [zero_mul, add_zero, zero_mul, add_zero, zero_mul, add_zero,
      one_mul, one_mul, one_mul, ← h_b1_w, ← h_b1_s] at h
    have h1 : u_c * b = t_a * u_c + tbar_a * u_c := by rw [← h_ta_tbar]; ring
    linarith only [h, h1]
  have h_det_r1_b1_2 : (Q₂ * t_a + P₂ * u_c) * (Q₃ * b + s_c * d) =
      (Q₃ * t_a + P₃ * u_c) * (Q₂ * b + w_c * d) + p * t_a + (q - tbar_a) * u_c := by
    have h1 : q * u_c = (q - tbar_a) * u_c + tbar_a * u_c := by
      calc q * u_c = (q - tbar_a + tbar_a) * u_c := by rw [h_qtbar]
      _ = (q - tbar_a) * u_c + tbar_a * u_c := by ring
    linarith only [h_det_r1_b1_1, h1]
  have h_det_r2_a2 : (Q₂ * tbar_a + P₂ * r_c) * (sbar_a * b + P₃ * d) + p * tbar_a + q * r_c =
      (Q₃ * tbar_a + P₃ * r_c) * (wbar_a * b + P₂ * d) + tbar_a * u_c := by
    have h0 := h_bilin_0 tbar_a r_c tbar_a d
    have hw := h_univ_wp tbar_a r_c
    have h1 : (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * tbar_a + P₂ * d) =
        (Q₃ * tbar_a + P₃ * r_c) * (wbar_a * b + P₂ * d) + (Q₃ * tbar_a + P₃ * r_c) * w_p := by
      rw [← h_a2_w]; ring
    have h2 : (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * tbar_a + P₃ * d) =
        (Q₂ * tbar_a + P₂ * r_c) * (sbar_a * b + P₃ * d) + (Q₂ * tbar_a + P₂ * r_c) * s_p := by
      rw [← h_a2_s]; ring
    have h3 : tbar_a * d = r_c * tbar_a + tbar_a * u_c := by rw [← h_rc_uc]; ring
    linarith only [h0, hw, h1, h2, h3]
  have h_det_r2_b2 : (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * b + v_c * d) =
      (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * b + z_c * d) + p * tbar_a + (q + t_a) * r_c := by
    have h0 := h_bilin_0 tbar_a r_c b r_c
    have hw := h_univ_wp tbar_a r_c
    have h1 : (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * b + P₂ * r_c) =
        (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * b + v_c * d) + (Q₃ * tbar_a + P₃ * r_c) * w_p := by
      rw [← h_b2_w]; ring
    have h2 : (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * b + P₃ * r_c) =
        (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * b + z_c * d) + (Q₂ * tbar_a + P₂ * r_c) * s_p := by
      rw [← h_b2_s]; ring
    have h3 : r_c * b = tbar_a * r_c + t_a * r_c := by rw [← h_ta_tbar]; ring
    have h4 : (q + t_a) * r_c = q * r_c + t_a * r_c := by ring
    linarith only [h0, hw, h1, h2, h3, h4]
  exact ⟨⟨h_bilin_0, h_bilin_wp, h_bilin_wbarp, h_bilin_vq⟩,
    ⟨⟨h_r1_r2_w, h_r1_r2_s, h_det_r1_m, h_det_r2_m⟩,
     ⟨h_sh_r1_d1, h_sh_r2_d2, h_sh_a1, h_sh_a2, h_sh_b1, h_sh_b2⟩⟩,
    ⟨h_det_r1_a1, h_det_r1_b1_1, h_det_r1_b1_2, h_det_r2_a2, h_det_r2_b2⟩⟩

/-- **Four-Corner Remainder GCD Row-Column Synthesis and Global-Remainder Shift Invariance (Theorem 256)**:
Under the hypotheses of `universal_bilinear_remainder_shift_determinants_and_complement_switched_grid_of_lt_Q₃`:
1. **Universal Global-Remainder GCD Shift Invariance Laws**:
   For any $x, y, k \in \mathbb{N}$:
   $$\begin{aligned}
   \operatorname{gcd}(\operatorname{gcd}((Q_2 x + P_2 y) + k w_p,\; (Q_3 x + P_3 y) + k s_p),\; \operatorname{gcd}(w_p, s_p))
     &= \operatorname{gcd}(\operatorname{gcd}(x, y),\; \operatorname{gcd}(p, q)), \\
   \operatorname{gcd}(\operatorname{gcd}((Q_2 x + P_2 y) + k \bar{w}_p,\; (Q_3 x + P_3 y) + k \bar{s}_p),\; \operatorname{gcd}(\bar{w}_p, \bar{s}_p))
     &= \operatorname{gcd}(\operatorname{gcd}(x, y),\; \operatorname{gcd}(p, q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}((Q_2 x + P_2 y) + k v_q,\; (Q_3 x + P_3 y) + k z_q),\; \operatorname{gcd}(v_q, z_q))
     &= \operatorname{gcd}(\operatorname{gcd}(x, y),\; \operatorname{gcd}(p - 1, q)).
   \end{aligned}$$
2. **Primal-Dual Remainder-Quotient GCD Bridges**:
   $$\begin{aligned}
   \operatorname{gcd}(t_a, \bar{t}_a) &= \operatorname{gcd}(b, t_a) = \operatorname{gcd}(b, \bar{t}_a) = \operatorname{gcd}(b, q), \\
   \operatorname{gcd}(r_c, u_c) &= \operatorname{gcd}(d, r_c) = \operatorname{gcd}(d, u_c) = \operatorname{gcd}(d, p), \\
   \operatorname{gcd}(\operatorname{gcd}(t_a, \bar{t}_a),\; \operatorname{gcd}(r_c, u_c)) &= \operatorname{gcd}(\operatorname{gcd}(b, q),\; \operatorname{gcd}(d, p)) = \operatorname{gcd}(b, d).
   \end{aligned}$$
3. **Row and Column GCDs of the $2 \times 2$ Remainder Lattice $\begin{pmatrix} R_1 & V_1 \\ V_2 & R_2 \end{pmatrix}$**:
   $$\begin{aligned}
   \operatorname{gcd}(\operatorname{gcd}(R_1), \operatorname{gcd}(V_1)) &= \operatorname{gcd}(t_a, \operatorname{gcd}(r_c, u_c)) = \operatorname{gcd}(t_a, \operatorname{gcd}(d, p)), \\
   \operatorname{gcd}(\operatorname{gcd}(R_2), \operatorname{gcd}(V_2)) &= \operatorname{gcd}(\bar{t}_a, \operatorname{gcd}(r_c, u_c)) = \operatorname{gcd}(\bar{t}_a, \operatorname{gcd}(d, p)), \\
   \operatorname{gcd}(\operatorname{gcd}(R_1), \operatorname{gcd}(V_2)) &= \operatorname{gcd}(\operatorname{gcd}(t_a, \bar{t}_a), u_c) = \operatorname{gcd}(\operatorname{gcd}(b, q), u_c), \\
   \operatorname{gcd}(\operatorname{gcd}(V_1), \operatorname{gcd}(R_2)) &= \operatorname{gcd}(\operatorname{gcd}(t_a, \bar{t}_a), r_c) = \operatorname{gcd}(\operatorname{gcd}(b, q), r_c), \\
   \operatorname{gcd}(\operatorname{gcd}(\operatorname{gcd}(R_1), \operatorname{gcd}(V_1)),\; \operatorname{gcd}(\operatorname{gcd}(R_2), \operatorname{gcd}(V_2))) &= \operatorname{gcd}(b, d) = \operatorname{gcd}(M).
   \end{aligned}$$
4. **Complete $3 \times 3$ Grid of Joint GCDs with $(w_p, s_p)$**:
   The joint GCDs of $\{D_1, D_2, V_1, V_2, A_1, A_2, B_1, B_2, M\}$ with $(w_p, s_p)$ reduce to the remainder-quotient GCDs, with the four uncoupled edge vectors $\{A_1, A_2, B_1, B_2\}$ matching the two row GCDs and two column GCDs of $\begin{pmatrix} R_1 & V_1 \\ V_2 & R_2 \end{pmatrix}$ and $M$ matching $\operatorname{gcd}(b, d)$. -/
theorem four_corner_remainder_gcd_row_col_synthesis_and_global_shift_invariance_of_lt_Q₃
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
    -- 1. Universal global-remainder GCD shift invariance laws
    ((∀ x y k : ℕ,
        Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * w_p) ((Q₃ * x + P₃ * y) + k * s_p)) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd x y) (Nat.gcd p q)) ∧
     (∀ x y k : ℕ,
        Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * wbar_p) ((Q₃ * x + P₃ * y) + k * sbar_p)) (Nat.gcd wbar_p sbar_p) =
        Nat.gcd (Nat.gcd x y) (Nat.gcd p (q + 1))) ∧
     (∀ x y k : ℕ,
        Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * v_q) ((Q₃ * x + P₃ * y) + k * z_q)) (Nat.gcd v_q z_q) =
        Nat.gcd (Nat.gcd x y) (Nat.gcd (p - 1) q))) ∧
    -- 2. Primal-dual remainder-quotient GCD bridges
    ((Nat.gcd t_a tbar_a = Nat.gcd b q ∧
      Nat.gcd b t_a = Nat.gcd b q ∧
      Nat.gcd b tbar_a = Nat.gcd b q) ∧
     (Nat.gcd r_c u_c = Nat.gcd d p ∧
      Nat.gcd d r_c = Nat.gcd d p ∧
      Nat.gcd d u_c = Nat.gcd d p) ∧
     (Nat.gcd (Nat.gcd b q) (Nat.gcd d p) = Nat.gcd b d ∧
      Nat.gcd (Nat.gcd t_a tbar_a) (Nat.gcd r_c u_c) = Nat.gcd b d)) ∧
    -- 3. Row and column GCDs of the 2×2 remainder lattice (R₁, V₁; V₂, R₂)
    ((Nat.gcd (Nat.gcd (Q₂ * t_a + P₂ * u_c) (Q₃ * t_a + P₃ * u_c))
        (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d)) = Nat.gcd t_a (Nat.gcd r_c u_c) ∧
      Nat.gcd t_a (Nat.gcd r_c u_c) = Nat.gcd t_a (Nat.gcd d p)) ∧
     (Nat.gcd (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c))
        (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d)) = Nat.gcd tbar_a (Nat.gcd r_c u_c) ∧
      Nat.gcd tbar_a (Nat.gcd r_c u_c) = Nat.gcd tbar_a (Nat.gcd d p)) ∧
     (Nat.gcd (Nat.gcd (Q₂ * t_a + P₂ * u_c) (Q₃ * t_a + P₃ * u_c))
        (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d)) = Nat.gcd (Nat.gcd t_a tbar_a) u_c ∧
      Nat.gcd (Nat.gcd t_a tbar_a) u_c = Nat.gcd (Nat.gcd b q) u_c) ∧
     (Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d))
        (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c)) = Nat.gcd (Nat.gcd t_a tbar_a) r_c ∧
      Nat.gcd (Nat.gcd t_a tbar_a) r_c = Nat.gcd (Nat.gcd b q) r_c) ∧
     Nat.gcd (Nat.gcd (Nat.gcd (Q₂ * t_a + P₂ * u_c) (Q₃ * t_a + P₃ * u_c))
        (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d)))
        (Nat.gcd (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c))
        (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d))) = Nat.gcd b d) ∧
    -- 4. Complete 3×3 grid of joint GCDs with (w_p, s_p)
    ((Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d)) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd t_a u_c) (Nat.gcd p q) ∧
      Nat.gcd (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d)) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd tbar_a r_c) (Nat.gcd p q) ∧
      Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d)) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd p q) ∧
      Nat.gcd (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d)) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd p q)) ∧
     (Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d)) (Nat.gcd w_p s_p) =
        Nat.gcd t_a (Nat.gcd r_c u_c) ∧
      Nat.gcd (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) (Nat.gcd w_p s_p) =
        Nat.gcd tbar_a (Nat.gcd r_c u_c) ∧
      Nat.gcd (Nat.gcd (Q₂ * b + w_c * d) (Q₃ * b + s_c * d)) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd t_a tbar_a) u_c ∧
      Nat.gcd (Nat.gcd (Q₂ * b + v_c * d) (Q₃ * b + z_c * d)) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd t_a tbar_a) r_c ∧
      Nat.gcd (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) (Nat.gcd w_p s_p) =
        Nat.gcd b d)) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq : Nat.gcd p q = Nat.gcd w_p s_p := h_col.1.1.1
  clear h_col
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq1 : Nat.gcd p (q + 1) = Nat.gcd wbar_p sbar_p := h_sh.1.2.2.1.1
  have h_gcd_p1q : Nat.gcd (p - 1) q = Nat.gcd v_q z_q := h_sh.1.2.2.2.2.2.2.1.1
  clear h_sh
  have h_od := off_diagonal_unimodular_matrix_and_gcd_preservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_v1 : Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d) = Nat.gcd t_a r_c :=
    h_od.2.2.1.2.2.1
  have h_gcd_v2 : Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d) = Nat.gcd tbar_a u_c :=
    h_od.2.2.1.2.2.2.1
  clear h_od
  have h_sl2_Q : ∀ u v : ℕ, (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := by
    intro u v
    calc (Q₃ * u + P₃ * v) * Q₂ = Q₂ * Q₃ * u + (P₃ * Q₂) * v := by ring
    _ = Q₂ * Q₃ * u + (Q₃ * P₂ + 1) * v := by rw [h_det3]
    _ = (Q₂ * u + P₂ * v) * Q₃ + v := by ring
  have h_sl2_P : ∀ u v : ℕ, (Q₃ * u + P₃ * v) * P₂ + u = (Q₂ * u + P₂ * v) * P₃ := by
    intro u v
    calc (Q₃ * u + P₃ * v) * P₂ + u = (Q₃ * P₂ + 1) * u + P₂ * P₃ * v := by ring
    _ = (P₃ * Q₂) * u + P₂ * P₃ * v := by rw [← h_det3]
    _ = (Q₂ * u + P₂ * v) * P₃ := by ring
  have h_univ_gcd : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · have hP : (Q₃ * u + P₃ * v) * P₂ + u = (Q₂ * u + P₂ * v) * P₃ := h_sl2_P u v
        have hd1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₃ * u + P₃ * v) * P₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) P₂
        have hd2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₂ * u + P₂ * v) * P₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) P₃
        exact (Nat.dvd_add_right hd1).mp (hP ▸ hd2)
      · have hQ : (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := h_sl2_Q u v
        have hd1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₂ * u + P₂ * v) * Q₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) Q₃
        have hd2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₃ * u + P₃ * v) * Q₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) Q₂
        exact (Nat.dvd_add_right hd1).mp (hQ ▸ hd2)
    · apply Nat.dvd_gcd
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₂)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₂)
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₃)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₃)
  have h_cs := complement_switched_remainder_vectors_and_four_gcd_lattice_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_d1_w : w_a * b + w_c * d = (Q₂ * t_a + P₂ * u_c) + 2 * w_p := h_cs.1.1.1.1
  have h_d1_s : s_a * b + s_c * d = (Q₃ * t_a + P₃ * u_c) + 2 * s_p := h_cs.1.1.1.2
  have h_d2_w : (wbar_a * b + v_c * d) + 2 * w_p = Q₂ * tbar_a + P₂ * r_c := h_cs.1.1.2.1
  have h_d2_s : (sbar_a * b + z_c * d) + 2 * s_p = Q₃ * tbar_a + P₃ * r_c := h_cs.1.1.2.2
  have h_a1_w : w_a * b + P₂ * d = (Q₂ * t_a + P₂ * d) + w_p := h_cs.1.2.1.1.1
  have h_a1_s : s_a * b + P₃ * d = (Q₃ * t_a + P₃ * d) + s_p := h_cs.1.2.1.1.2
  have h_a2_w : (wbar_a * b + P₂ * d) + w_p = Q₂ * tbar_a + P₂ * d := h_cs.1.2.1.2.1
  have h_a2_s : (sbar_a * b + P₃ * d) + s_p = Q₃ * tbar_a + P₃ * d := h_cs.1.2.1.2.2
  have h_b1_w : Q₂ * b + w_c * d = (Q₂ * b + P₂ * u_c) + w_p := h_cs.1.2.2.1.1
  have h_b1_s : Q₃ * b + s_c * d = (Q₃ * b + P₃ * u_c) + s_p := h_cs.1.2.2.1.2
  have h_b2_w : (Q₂ * b + v_c * d) + w_p = Q₂ * b + P₂ * r_c := h_cs.1.2.2.2.1
  have h_b2_s : (Q₃ * b + z_c * d) + s_p = Q₃ * b + P₃ * r_c := h_cs.1.2.2.2.2
  have h_gcd_r1 : Nat.gcd (Q₂ * t_a + P₂ * u_c) (Q₃ * t_a + P₃ * u_c) = Nat.gcd t_a u_c :=
    h_cs.2.2.1.2.2.1
  have h_gcd_r2 : Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c) = Nat.gcd tbar_a r_c :=
    h_cs.2.2.1.2.2.2.1
  clear h_cs
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_jd.1.1.1
  have h_rc_uc : r_c + u_c = d := h_jd.1.2.1
  have h_dkc_rc : d * k_c + r_c = p := h_jd.1.2.2.2.2
  clear h_jd
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  -- Helper: general shift invariance of gcd((A + k*w, B + k*s), (w, s))
  have h_shift_pos : ∀ A B w s k : ℕ,
      Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) =
      Nat.gcd (Nat.gcd A B) (Nat.gcd w s) := by
    intro A B w s k
    apply Nat.dvd_antisymm
    · have hgAw : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ A + k * w :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hgBs : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ B + k * s :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hgw : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ w :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left w s)
      have hgs : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ s :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right w s)
      have hgA : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ A :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_right hgw k)).mp hgAw
      have hgB : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ B :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_right hgs k)).mp hgBs
      exact Nat.dvd_gcd (Nat.dvd_gcd hgA hgB) (Nat.gcd_dvd_right _ _)
    · have hgA : Nat.gcd (Nat.gcd A B) (Nat.gcd w s) ∣ A :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left A B)
      have hgB : Nat.gcd (Nat.gcd A B) (Nat.gcd w s) ∣ B :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right A B)
      have hgw : Nat.gcd (Nat.gcd A B) (Nat.gcd w s) ∣ w :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left w s)
      have hgs : Nat.gcd (Nat.gcd A B) (Nat.gcd w s) ∣ s :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right w s)
      exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_add hgA (dvd_mul_of_dvd_right hgw k))
          (dvd_add hgB (dvd_mul_of_dvd_right hgs k)))
        (Nat.gcd_dvd_right _ _)
  -- 1. Universal global-remainder GCD shift invariance laws
  have h_inv_wp : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * w_p) ((Q₃ * x + P₃ * y) + k * s_p)) (Nat.gcd w_p s_p) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd p q) := by
    intro x y k
    rw [h_shift_pos, h_univ_gcd x y, ← h_gcd_pq]
  have h_inv_wbarp : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * wbar_p) ((Q₃ * x + P₃ * y) + k * sbar_p)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd p (q + 1)) := by
    intro x y k
    rw [h_shift_pos, h_univ_gcd x y, ← h_gcd_pq1]
  have h_inv_vq : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * v_q) ((Q₃ * x + P₃ * y) + k * z_q)) (Nat.gcd v_q z_q) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd (p - 1) q) := by
    intro x y k
    rw [h_shift_pos, h_univ_gcd x y, ← h_gcd_p1q]
  have h_shift_neg_wp : ∀ W S x y k : ℕ,
      W + k * w_p = Q₂ * x + P₂ * y →
      S + k * s_p = Q₃ * x + P₃ * y →
      Nat.gcd (Nat.gcd W S) (Nat.gcd w_p s_p) = Nat.gcd (Nat.gcd x y) (Nat.gcd p q) := by
    intro W S x y k hW hS
    calc Nat.gcd (Nat.gcd W S) (Nat.gcd w_p s_p)
        = Nat.gcd (Nat.gcd (W + k * w_p) (S + k * s_p)) (Nat.gcd w_p s_p) :=
          (h_shift_pos W S w_p s_p k).symm
      _ = Nat.gcd (Nat.gcd (Q₂ * x + P₂ * y) (Q₃ * x + P₃ * y)) (Nat.gcd w_p s_p) := by rw [hW, hS]
      _ = Nat.gcd (Nat.gcd x y) (Nat.gcd p q) := by rw [h_univ_gcd x y, ← h_gcd_pq]
  -- 2. Primal-dual remainder-quotient GCD bridges
  have h_gcd_b_ta : Nat.gcd b t_a = Nat.gcd b q := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left b t_a) ?_
      rw [← h_bqa_ta]
      exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left b t_a) q_a) (Nat.gcd_dvd_right b t_a)
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left b q) ?_
      have h1 : Nat.gcd b q ∣ b * q_a + t_a := h_bqa_ta.symm ▸ Nat.gcd_dvd_right b q
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left b q) q_a)).mp h1
  have h_gcd_ta_tbar : Nat.gcd t_a tbar_a = Nat.gcd b q := by
    rw [← h_gcd_b_ta]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left t_a tbar_a)
      rw [← h_ta_tbar]
      exact dvd_add (Nat.gcd_dvd_left t_a tbar_a) (Nat.gcd_dvd_right t_a tbar_a)
    · refine Nat.dvd_gcd (Nat.gcd_dvd_right b t_a) ?_
      have h1 : Nat.gcd b t_a ∣ t_a + tbar_a := h_ta_tbar.symm ▸ Nat.gcd_dvd_left b t_a
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right b t_a)).mp h1
  have h_gcd_b_tbar : Nat.gcd b tbar_a = Nat.gcd b q := by
    rw [← h_gcd_ta_tbar]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right b tbar_a)
      have h1 : Nat.gcd b tbar_a ∣ t_a + tbar_a := h_ta_tbar.symm ▸ Nat.gcd_dvd_left b tbar_a
      exact (Nat.dvd_add_left (Nat.gcd_dvd_right b tbar_a)).mp h1
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right t_a tbar_a)
      rw [← h_ta_tbar]
      exact dvd_add (Nat.gcd_dvd_left t_a tbar_a) (Nat.gcd_dvd_right t_a tbar_a)
  have h_gcd_d_rc : Nat.gcd d r_c = Nat.gcd d p := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left d r_c) ?_
      rw [← h_dkc_rc]
      exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d r_c) k_c) (Nat.gcd_dvd_right d r_c)
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left d p) ?_
      have h1 : Nat.gcd d p ∣ d * k_c + r_c := h_dkc_rc.symm ▸ Nat.gcd_dvd_right d p
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d p) k_c)).mp h1
  have h_gcd_rc_uc : Nat.gcd r_c u_c = Nat.gcd d p := by
    rw [← h_gcd_d_rc]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left r_c u_c)
      rw [← h_rc_uc]
      exact dvd_add (Nat.gcd_dvd_left r_c u_c) (Nat.gcd_dvd_right r_c u_c)
    · refine Nat.dvd_gcd (Nat.gcd_dvd_right d r_c) ?_
      have h1 : Nat.gcd d r_c ∣ r_c + u_c := h_rc_uc.symm ▸ Nat.gcd_dvd_left d r_c
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right d r_c)).mp h1
  have h_gcd_d_uc : Nat.gcd d u_c = Nat.gcd d p := by
    rw [← h_gcd_rc_uc]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right d u_c)
      have h1 : Nat.gcd d u_c ∣ r_c + u_c := h_rc_uc.symm ▸ Nat.gcd_dvd_left d u_c
      exact (Nat.dvd_add_left (Nat.gcd_dvd_right d u_c)).mp h1
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right r_c u_c)
      rw [← h_rc_uc]
      exact dvd_add (Nat.gcd_dvd_left r_c u_c) (Nat.gcd_dvd_right r_c u_c)
  have h_gcd_bq_dp : Nat.gcd (Nat.gcd b q) (Nat.gcd d p) = Nat.gcd b d := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left b q))
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left d p))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left b d) (dvd_trans (Nat.gcd_dvd_right b d) hd_dvd_q))
        (Nat.dvd_gcd (Nat.gcd_dvd_right b d) (dvd_trans (Nat.gcd_dvd_left b d) hb_dvd_p))
  have h_gcd_tt_ru : Nat.gcd (Nat.gcd t_a tbar_a) (Nat.gcd r_c u_c) = Nat.gcd b d := by
    rw [h_gcd_ta_tbar, h_gcd_rc_uc, h_gcd_bq_dp]
  -- 3. Row and column GCDs of the 2×2 remainder lattice
  have h_gcd_distrib_l : ∀ x y z : ℕ,
      Nat.gcd (Nat.gcd x y) (Nat.gcd x z) = Nat.gcd x (Nat.gcd z y) := by
    intro x y z
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left x y))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right x z))
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right x y)))
    · refine Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left x _)
          (dvd_trans (Nat.gcd_dvd_right x _) (Nat.gcd_dvd_right z y)))
        (Nat.dvd_gcd (Nat.gcd_dvd_left x _)
          (dvd_trans (Nat.gcd_dvd_right x _) (Nat.gcd_dvd_left z y)))
  have h_gcd_distrib_r : ∀ x y z : ℕ,
      Nat.gcd (Nat.gcd x z) (Nat.gcd y z) = Nat.gcd (Nat.gcd x y) z := by
    intro x y z
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left x z))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left y z)))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right x z))
    · refine Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left x y))
          (Nat.gcd_dvd_right _ z))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right x y))
          (Nat.gcd_dvd_right _ z))
  have h_row1_1 : Nat.gcd (Nat.gcd (Q₂ * t_a + P₂ * u_c) (Q₃ * t_a + P₃ * u_c))
      (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d)) = Nat.gcd t_a (Nat.gcd r_c u_c) := by
    rw [h_gcd_r1, h_gcd_v1, h_gcd_distrib_l]
  have h_row1_2 : Nat.gcd t_a (Nat.gcd r_c u_c) = Nat.gcd t_a (Nat.gcd d p) := by
    rw [h_gcd_rc_uc]
  have h_row2_1 : Nat.gcd (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c))
      (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d)) = Nat.gcd tbar_a (Nat.gcd r_c u_c) := by
    rw [h_gcd_r2, h_gcd_v2, ← h_gcd_distrib_l tbar_a u_c r_c, Nat.gcd_comm (Nat.gcd tbar_a u_c)]
  have h_row2_2 : Nat.gcd tbar_a (Nat.gcd r_c u_c) = Nat.gcd tbar_a (Nat.gcd d p) := by
    rw [h_gcd_rc_uc]
  have h_col1_1 : Nat.gcd (Nat.gcd (Q₂ * t_a + P₂ * u_c) (Q₃ * t_a + P₃ * u_c))
      (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d)) = Nat.gcd (Nat.gcd t_a tbar_a) u_c := by
    rw [h_gcd_r1, h_gcd_v2, h_gcd_distrib_r]
  have h_col1_2 : Nat.gcd (Nat.gcd t_a tbar_a) u_c = Nat.gcd (Nat.gcd b q) u_c := by
    rw [h_gcd_ta_tbar]
  have h_col2_1 : Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d))
      (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c)) = Nat.gcd (Nat.gcd t_a tbar_a) r_c := by
    rw [h_gcd_v1, h_gcd_r2, h_gcd_distrib_r]
  have h_col2_2 : Nat.gcd (Nat.gcd t_a tbar_a) r_c = Nat.gcd (Nat.gcd b q) r_c := by
    rw [h_gcd_ta_tbar]
  have h_tot_gcd : Nat.gcd (Nat.gcd (Nat.gcd (Q₂ * t_a + P₂ * u_c) (Q₃ * t_a + P₃ * u_c))
      (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d)))
      (Nat.gcd (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c))
      (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d))) = Nat.gcd b d := by
    rw [h_row1_1, h_row2_1, h_gcd_distrib_r, h_gcd_tt_ru]
  -- 4. Complete 3×3 grid of joint GCDs with (w_p, s_p)
  have h_jg_d1 : Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d)) (Nat.gcd w_p s_p) =
      Nat.gcd (Nat.gcd t_a u_c) (Nat.gcd p q) := by
    rw [h_d1_w, h_d1_s]; exact h_inv_wp t_a u_c 2
  have h_jg_d2 : Nat.gcd (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d)) (Nat.gcd w_p s_p) =
      Nat.gcd (Nat.gcd tbar_a r_c) (Nat.gcd p q) :=
    h_shift_neg_wp _ _ tbar_a r_c 2 h_d2_w h_d2_s
  have h_jg_v1 : Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d)) (Nat.gcd w_p s_p) =
      Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd p q) := by
    rw [h_gcd_v1, ← h_gcd_pq]
  have h_jg_v2 : Nat.gcd (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d)) (Nat.gcd w_p s_p) =
      Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd p q) := by
    rw [h_gcd_v2, ← h_gcd_pq]
  have h_gcd_xd_pq : ∀ x : ℕ, Nat.gcd (Nat.gcd x d) (Nat.gcd p q) = Nat.gcd x (Nat.gcd r_c u_c) := by
    intro x
    rw [h_gcd_rc_uc]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left x d))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right x d))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left p q)))
    · refine Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left x _)
          (dvd_trans (Nat.gcd_dvd_right x _) (Nat.gcd_dvd_left d p)))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right x _) (Nat.gcd_dvd_right d p))
          (dvd_trans (dvd_trans (Nat.gcd_dvd_right x _) (Nat.gcd_dvd_left d p)) hd_dvd_q))
  have h_gcd_by_pq : ∀ y : ℕ, Nat.gcd (Nat.gcd b y) (Nat.gcd p q) = Nat.gcd (Nat.gcd t_a tbar_a) y := by
    intro y
    rw [h_gcd_ta_tbar]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left b y))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right p q)))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right b y))
    · refine Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ y) (Nat.gcd_dvd_left b q))
          (Nat.gcd_dvd_right _ y))
        (Nat.dvd_gcd (dvd_trans (dvd_trans (Nat.gcd_dvd_left _ y) (Nat.gcd_dvd_left b q)) hb_dvd_p)
          (dvd_trans (Nat.gcd_dvd_left _ y) (Nat.gcd_dvd_right b q)))
  have h_jg_a1 : Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d)) (Nat.gcd w_p s_p) =
      Nat.gcd t_a (Nat.gcd r_c u_c) := by
    have h := h_inv_wp t_a d 1
    rw [one_mul, one_mul, ← h_a1_w, ← h_a1_s, h_gcd_xd_pq] at h
    exact h
  have h_jg_a2 : Nat.gcd (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) (Nat.gcd w_p s_p) =
      Nat.gcd tbar_a (Nat.gcd r_c u_c) := by
    have h := h_shift_neg_wp _ _ tbar_a d 1 (by rw [one_mul]; exact h_a2_w) (by rw [one_mul]; exact h_a2_s)
    rw [h_gcd_xd_pq] at h
    exact h
  have h_jg_b1 : Nat.gcd (Nat.gcd (Q₂ * b + w_c * d) (Q₃ * b + s_c * d)) (Nat.gcd w_p s_p) =
      Nat.gcd (Nat.gcd t_a tbar_a) u_c := by
    have h := h_inv_wp b u_c 1
    rw [one_mul, one_mul, ← h_b1_w, ← h_b1_s, h_gcd_by_pq] at h
    exact h
  have h_jg_b2 : Nat.gcd (Nat.gcd (Q₂ * b + v_c * d) (Q₃ * b + z_c * d)) (Nat.gcd w_p s_p) =
      Nat.gcd (Nat.gcd t_a tbar_a) r_c := by
    have h := h_shift_neg_wp _ _ b r_c 1 (by rw [one_mul]; exact h_b2_w) (by rw [one_mul]; exact h_b2_s)
    rw [h_gcd_by_pq] at h
    exact h
  have h_jg_m : Nat.gcd (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) (Nat.gcd w_p s_p) =
      Nat.gcd b d := by
    rw [h_univ_gcd b d, ← h_gcd_pq]
    apply Nat.dvd_antisymm
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.dvd_gcd (dvd_refl _)
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left b d) hb_dvd_p)
          (dvd_trans (Nat.gcd_dvd_right b d) hd_dvd_q))
  exact ⟨⟨h_inv_wp, h_inv_wbarp, h_inv_vq⟩,
    ⟨⟨h_gcd_ta_tbar, h_gcd_b_ta, h_gcd_b_tbar⟩,
     ⟨h_gcd_rc_uc, h_gcd_d_rc, h_gcd_d_uc⟩,
     ⟨h_gcd_bq_dp, h_gcd_tt_ru⟩⟩,
    ⟨⟨h_row1_1, h_row1_2⟩,
     ⟨h_row2_1, h_row2_2⟩,
     ⟨h_col1_1, h_col1_2⟩,
     ⟨h_col2_1, h_col2_2⟩,
     h_tot_gcd⟩,
    ⟨⟨h_jg_d1, h_jg_d2, h_jg_v1, h_jg_v2⟩,
     ⟨h_jg_a1, h_jg_a2, h_jg_b1, h_jg_b2, h_jg_m⟩⟩⟩

/-- **Complementary and Dual Shift Grids, Shifted Remainder-Quotient GCDs, and Uncoupled Coprimality (Theorem 257)**:
Under the hypotheses of `four_corner_remainder_gcd_row_col_synthesis_and_global_shift_invariance_of_lt_Q₃`:
1. **Complementary $(\bar{w}_p, \bar{s}_p)$-Shift Grid, Dual $(v_q, z_q)$-Shift Grid, and Combined Diagonal Shift Grid**:
   $$\begin{aligned}
   D_1 + 2(\bar{w}_p, \bar{s}_p) &= L(t_a + 2, u_c), & D_1 + 2(v_q, z_q) &= L(t_a, u_c + 2), \\
   A_1 + (\bar{w}_p, \bar{s}_p) &= L(t_a + 1, d), & A_1 + (v_q, z_q) &= L(t_a, d + 1), \\
   A_2 &= L(\bar{t}_a - 1, d) + (\bar{w}_p, \bar{s}_p), & A_2 &= L(\bar{t}_a, d - 1) + (v_q, z_q), \\
   B_1 + (\bar{w}_p, \bar{s}_p) &= L(b + 1, u_c), & B_1 + (v_q, z_q) &= L(b, u_c + 1), \\
   B_2 &= L(b - 1, r_c) + (\bar{w}_p, \bar{s}_p), & B_2 &= L(b, r_c - 1) + (v_q, z_q),
   \end{aligned}$$
   and for the combined shift $(\bar{w}_p + v_q,\; \bar{s}_p + z_q)$:
   $$D_1 + (\bar{w}_p + v_q,\; \bar{s}_p + z_q) = L(t_a + 1, u_c + 1), \quad
     D_2 = L(\bar{t}_a - 1, r_c - 1) + (\bar{w}_p + v_q,\; \bar{s}_p + z_q),$$
   with $D_2 = (\bar{w}_p + v_q,\; \bar{s}_p + z_q) \iff \bar{t}_a = 1 \wedge r_c = 1$.
2. **Shifted Remainder-Quotient GCD Bridges and Pairwise Coprime Factorizations of $b$ and $d$**:
   $$\begin{aligned}
   \operatorname{gcd}(t_a + 1, \bar{t}_a - 1) &= \operatorname{gcd}(b, t_a + 1) = \operatorname{gcd}(b, \bar{t}_a - 1) = \operatorname{gcd}(b, q + 1), \\
   \operatorname{gcd}(r_c - 1, u_c + 1) &= \operatorname{gcd}(d, r_c - 1) = \operatorname{gcd}(d, u_c + 1) = \operatorname{gcd}(d, p - 1), \\
   \operatorname{Coprime}(\operatorname{gcd}(t_a, \bar{t}_a), \operatorname{gcd}(t_a + 1, \bar{t}_a - 1)) &\wedge
     \operatorname{gcd}(t_a, \bar{t}_a) \cdot \operatorname{gcd}(t_a + 1, \bar{t}_a - 1) \mid b, \\
   \operatorname{Coprime}(\operatorname{gcd}(r_c, u_c), \operatorname{gcd}(r_c - 1, u_c + 1)) &\wedge
     \operatorname{gcd}(r_c, u_c) \cdot \operatorname{gcd}(r_c - 1, u_c + 1) \mid d.
   \end{aligned}$$
3. **Unconditional Coprimality of $\{A_1, A_2, M\}$ with $(\bar{w}_p, \bar{s}_p)$ and $\{B_1, B_2, M\}$ with $(v_q, z_q)$**:
   $$\begin{aligned}
   \operatorname{Coprime}(\operatorname{gcd}(A_1), \operatorname{gcd}(\bar{w}_p, \bar{s}_p)), \quad
   \operatorname{Coprime}(\operatorname{gcd}(A_2), \operatorname{gcd}(\bar{w}_p, \bar{s}_p)), \quad
   \operatorname{Coprime}(\operatorname{gcd}(M), \operatorname{gcd}(\bar{w}_p, \bar{s}_p)), \\
   \operatorname{Coprime}(\operatorname{gcd}(B_1), \operatorname{gcd}(v_q, z_q)), \quad
   \operatorname{Coprime}(\operatorname{gcd}(B_2), \operatorname{gcd}(v_q, z_q)), \quad
   \operatorname{Coprime}(\operatorname{gcd}(M), \operatorname{gcd}(v_q, z_q)).
   \end{aligned}$$ -/
theorem complementary_and_dual_shift_grids_and_uncoupled_coprimality_of_lt_Q₃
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
    -- 1. Complementary (wbar_p, sbar_p), dual (v_q, z_q), and combined diagonal shift grids
    ((((w_a * b + w_c * d) + 2 * wbar_p = Q₂ * (t_a + 2) + P₂ * u_c ∧
       (s_a * b + s_c * d) + 2 * sbar_p = Q₃ * (t_a + 2) + P₃ * u_c) ∧
      ((w_a * b + P₂ * d) + wbar_p = Q₂ * (t_a + 1) + P₂ * d ∧
       (s_a * b + P₃ * d) + sbar_p = Q₃ * (t_a + 1) + P₃ * d) ∧
      (wbar_a * b + P₂ * d = (Q₂ * (tbar_a - 1) + P₂ * d) + wbar_p ∧
       sbar_a * b + P₃ * d = (Q₃ * (tbar_a - 1) + P₃ * d) + sbar_p) ∧
      ((Q₂ * b + w_c * d) + wbar_p = Q₂ * (b + 1) + P₂ * u_c ∧
       (Q₃ * b + s_c * d) + sbar_p = Q₃ * (b + 1) + P₃ * u_c) ∧
      (Q₂ * b + v_c * d = (Q₂ * (b - 1) + P₂ * r_c) + wbar_p ∧
       Q₃ * b + z_c * d = (Q₃ * (b - 1) + P₃ * r_c) + sbar_p)) ∧
     (((w_a * b + w_c * d) + 2 * v_q = Q₂ * t_a + P₂ * (u_c + 2) ∧
       (s_a * b + s_c * d) + 2 * z_q = Q₃ * t_a + P₃ * (u_c + 2)) ∧
      ((w_a * b + P₂ * d) + v_q = Q₂ * t_a + P₂ * (d + 1) ∧
       (s_a * b + P₃ * d) + z_q = Q₃ * t_a + P₃ * (d + 1)) ∧
      (wbar_a * b + P₂ * d = (Q₂ * tbar_a + P₂ * (d - 1)) + v_q ∧
       sbar_a * b + P₃ * d = (Q₃ * tbar_a + P₃ * (d - 1)) + z_q) ∧
      ((Q₂ * b + w_c * d) + v_q = Q₂ * b + P₂ * (u_c + 1) ∧
       (Q₃ * b + s_c * d) + z_q = Q₃ * b + P₃ * (u_c + 1)) ∧
      (Q₂ * b + v_c * d = (Q₂ * b + P₂ * (r_c - 1)) + v_q ∧
       Q₃ * b + z_c * d = (Q₃ * b + P₃ * (r_c - 1)) + z_q)) ∧
     (((w_a * b + w_c * d) + (wbar_p + v_q) = Q₂ * (t_a + 1) + P₂ * (u_c + 1) ∧
       (s_a * b + s_c * d) + (sbar_p + z_q) = Q₃ * (t_a + 1) + P₃ * (u_c + 1)) ∧
      (wbar_a * b + v_c * d = (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + (wbar_p + v_q) ∧
       sbar_a * b + z_c * d = (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + (sbar_p + z_q)) ∧
      (wbar_a * b + v_c * d = wbar_p + v_q ∧ sbar_a * b + z_c * d = sbar_p + z_q ↔
       tbar_a = 1 ∧ r_c = 1))) ∧
    -- 2. Shifted remainder-quotient GCD bridges and pairwise coprime factorizations of b and d
    ((Nat.gcd (t_a + 1) (tbar_a - 1) = Nat.gcd b (q + 1) ∧
      Nat.gcd b (t_a + 1) = Nat.gcd b (q + 1) ∧
      Nat.gcd b (tbar_a - 1) = Nat.gcd b (q + 1)) ∧
     (Nat.gcd (r_c - 1) (u_c + 1) = Nat.gcd d (p - 1) ∧
      Nat.gcd d (r_c - 1) = Nat.gcd d (p - 1) ∧
      Nat.gcd d (u_c + 1) = Nat.gcd d (p - 1)) ∧
     (Nat.Coprime (Nat.gcd t_a tbar_a) (Nat.gcd (t_a + 1) (tbar_a - 1)) ∧
      Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (tbar_a - 1) ∣ b) ∧
     (Nat.Coprime (Nat.gcd r_c u_c) (Nat.gcd (r_c - 1) (u_c + 1)) ∧
      Nat.gcd r_c u_c * Nat.gcd (r_c - 1) (u_c + 1) ∣ d)) ∧
    -- 3. Unconditional coprimality of {A₁, A₂, M} with (wbar_p, sbar_p) and {B₁, B₂, M} with (v_q, z_q)
    ((Nat.Coprime (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d)) (Nat.gcd wbar_p sbar_p) ∧
      Nat.Coprime (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) (Nat.gcd wbar_p sbar_p) ∧
      Nat.Coprime (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) (Nat.gcd wbar_p sbar_p)) ∧
     (Nat.Coprime (Nat.gcd (Q₂ * b + w_c * d) (Q₃ * b + s_c * d)) (Nat.gcd v_q z_q) ∧
      Nat.Coprime (Nat.gcd (Q₂ * b + v_c * d) (Q₃ * b + z_c * d)) (Nat.gcd v_q z_q) ∧
      Nat.Coprime (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) (Nat.gcd v_q z_q))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by nlinarith [h_det3, Nat.mul_pos hQ₃ hP₂]
  have h_wp_wbar : w_p + wbar_p = Q₂ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₂).le
  have h_sp_sbar : s_p + sbar_p = Q₃ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₃).le
  have h_uc_r := unimodular_cofactor_remainder_vectors_and_cross_determinant_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_w : w_a * b + v_q = Q₂ * t_a + P₂ := h_uc_r.1.1.1
  have h_u1_s : s_a * b + z_q = Q₃ * t_a + P₃ := h_uc_r.1.1.2
  clear h_uc_r
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  have h_wab0 : w_a * b = Q₂ * t_a + w_p := h_pr.1.2.1.1
  have h_sab0 : s_a * b = Q₃ * t_a + s_p := h_pr.1.2.1.2
  clear h_pr
  have h_wp_vq : w_p + v_q = P₂ := by linarith only [h_u1_w, h_wab0]
  have h_sp_zq : s_p + z_q = P₃ := by linarith only [h_u1_s, h_sab0]
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_jd.1.1.1
  have h_tbar_ge : 1 ≤ tbar_a := h_jd.1.1.2.1
  have h_rc_uc : r_c + u_c = d := h_jd.1.2.1
  have h_rc_ge : 1 ≤ r_c := h_jd.1.2.2.1
  have h_dkc_rc : d * k_c + r_c = p := h_jd.1.2.2.2.2
  clear h_jd
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
  have h_tbar1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel h_tbar_ge
  have h_rc1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel h_rc_ge
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb_pos
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have h_cs := complement_switched_remainder_vectors_and_four_gcd_lattice_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_d1_w : w_a * b + w_c * d = (Q₂ * t_a + P₂ * u_c) + 2 * w_p := h_cs.1.1.1.1
  have h_d1_s : s_a * b + s_c * d = (Q₃ * t_a + P₃ * u_c) + 2 * s_p := h_cs.1.1.1.2
  have h_d2_w : (wbar_a * b + v_c * d) + 2 * w_p = Q₂ * tbar_a + P₂ * r_c := h_cs.1.1.2.1
  have h_d2_s : (sbar_a * b + z_c * d) + 2 * s_p = Q₃ * tbar_a + P₃ * r_c := h_cs.1.1.2.2
  have h_a1_w : w_a * b + P₂ * d = (Q₂ * t_a + P₂ * d) + w_p := h_cs.1.2.1.1.1
  have h_a1_s : s_a * b + P₃ * d = (Q₃ * t_a + P₃ * d) + s_p := h_cs.1.2.1.1.2
  have h_a2_w : (wbar_a * b + P₂ * d) + w_p = Q₂ * tbar_a + P₂ * d := h_cs.1.2.1.2.1
  have h_a2_s : (sbar_a * b + P₃ * d) + s_p = Q₃ * tbar_a + P₃ * d := h_cs.1.2.1.2.2
  have h_b1_w : Q₂ * b + w_c * d = (Q₂ * b + P₂ * u_c) + w_p := h_cs.1.2.2.1.1
  have h_b1_s : Q₃ * b + s_c * d = (Q₃ * b + P₃ * u_c) + s_p := h_cs.1.2.2.1.2
  have h_b2_w : (Q₂ * b + v_c * d) + w_p = Q₂ * b + P₂ * r_c := h_cs.1.2.2.2.1
  have h_b2_s : (Q₃ * b + z_c * d) + s_p = Q₃ * b + P₃ * r_c := h_cs.1.2.2.2.2
  clear h_cs
  have h_fc := four_corner_remainder_gcd_row_col_synthesis_and_global_shift_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_inv_wbarp : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * wbar_p) ((Q₃ * x + P₃ * y) + k * sbar_p)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd p (q + 1)) := h_fc.1.2.1
  have h_inv_vq : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * v_q) ((Q₃ * x + P₃ * y) + k * z_q)) (Nat.gcd v_q z_q) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd (p - 1) q) := h_fc.1.2.2
  have h_gcd_ta_tbar : Nat.gcd t_a tbar_a = Nat.gcd b q := h_fc.2.1.1.1
  have h_gcd_rc_uc : Nat.gcd r_c u_c = Nat.gcd d p := h_fc.2.1.2.1.1
  clear h_fc
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq1 : Nat.gcd p (q + 1) = Nat.gcd wbar_p sbar_p := h_sh.1.2.2.1.1
  have h_gcd_p1q : Nat.gcd (p - 1) q = Nat.gcd v_q z_q := h_sh.1.2.2.2.2.2.2.1.1
  clear h_sh
  -- 1. Complementary (wbar_p, sbar_p), dual (v_q, z_q), and combined diagonal shift grids
  have h_Q₂_tbar : Q₂ * tbar_a = Q₂ * (tbar_a - 1) + Q₂ := by
    calc Q₂ * tbar_a = Q₂ * (tbar_a - 1 + 1) := by rw [h_tbar1]
    _ = Q₂ * (tbar_a - 1) + Q₂ := by ring
  have h_Q₃_tbar : Q₃ * tbar_a = Q₃ * (tbar_a - 1) + Q₃ := by
    calc Q₃ * tbar_a = Q₃ * (tbar_a - 1 + 1) := by rw [h_tbar1]
    _ = Q₃ * (tbar_a - 1) + Q₃ := by ring
  have h_P₂_rc : P₂ * r_c = P₂ * (r_c - 1) + P₂ := by
    calc P₂ * r_c = P₂ * (r_c - 1 + 1) := by rw [h_rc1]
    _ = P₂ * (r_c - 1) + P₂ := by ring
  have h_P₃_rc : P₃ * r_c = P₃ * (r_c - 1) + P₃ := by
    calc P₃ * r_c = P₃ * (r_c - 1 + 1) := by rw [h_rc1]
    _ = P₃ * (r_c - 1) + P₃ := by ring
  have h_Q₂_b : Q₂ * b = Q₂ * (b - 1) + Q₂ := by
    calc Q₂ * b = Q₂ * (b - 1 + 1) := by rw [hb1]
    _ = Q₂ * (b - 1) + Q₂ := by ring
  have h_Q₃_b : Q₃ * b = Q₃ * (b - 1) + Q₃ := by
    calc Q₃ * b = Q₃ * (b - 1 + 1) := by rw [hb1]
    _ = Q₃ * (b - 1) + Q₃ := by ring
  have h_P₂_d : P₂ * d = P₂ * (d - 1) + P₂ := by
    calc P₂ * d = P₂ * (d - 1 + 1) := by rw [hd1]
    _ = P₂ * (d - 1) + P₂ := by ring
  have h_P₃_d : P₃ * d = P₃ * (d - 1) + P₃ := by
    calc P₃ * d = P₃ * (d - 1 + 1) := by rw [hd1]
    _ = P₃ * (d - 1) + P₃ := by ring
  have h_wb_d1_w : (w_a * b + w_c * d) + 2 * wbar_p = Q₂ * (t_a + 2) + P₂ * u_c := by
    have h1 : Q₂ * (t_a + 2) = Q₂ * t_a + 2 * Q₂ := by ring
    linarith only [h_d1_w, h_wp_wbar, h1]
  have h_wb_d1_s : (s_a * b + s_c * d) + 2 * sbar_p = Q₃ * (t_a + 2) + P₃ * u_c := by
    have h1 : Q₃ * (t_a + 2) = Q₃ * t_a + 2 * Q₃ := by ring
    linarith only [h_d1_s, h_sp_sbar, h1]
  have h_wb_a1_w : (w_a * b + P₂ * d) + wbar_p = Q₂ * (t_a + 1) + P₂ * d := by
    have h1 : Q₂ * (t_a + 1) = Q₂ * t_a + Q₂ := by ring
    linarith only [h_a1_w, h_wp_wbar, h1]
  have h_wb_a1_s : (s_a * b + P₃ * d) + sbar_p = Q₃ * (t_a + 1) + P₃ * d := by
    have h1 : Q₃ * (t_a + 1) = Q₃ * t_a + Q₃ := by ring
    linarith only [h_a1_s, h_sp_sbar, h1]
  have h_wb_a2_w : wbar_a * b + P₂ * d = (Q₂ * (tbar_a - 1) + P₂ * d) + wbar_p := by
    linarith only [h_a2_w, h_wp_wbar, h_Q₂_tbar]
  have h_wb_a2_s : sbar_a * b + P₃ * d = (Q₃ * (tbar_a - 1) + P₃ * d) + sbar_p := by
    linarith only [h_a2_s, h_sp_sbar, h_Q₃_tbar]
  have h_wb_b1_w : (Q₂ * b + w_c * d) + wbar_p = Q₂ * (b + 1) + P₂ * u_c := by
    have h1 : Q₂ * (b + 1) = Q₂ * b + Q₂ := by ring
    linarith only [h_b1_w, h_wp_wbar, h1]
  have h_wb_b1_s : (Q₃ * b + s_c * d) + sbar_p = Q₃ * (b + 1) + P₃ * u_c := by
    have h1 : Q₃ * (b + 1) = Q₃ * b + Q₃ := by ring
    linarith only [h_b1_s, h_sp_sbar, h1]
  have h_wb_b2_w : Q₂ * b + v_c * d = (Q₂ * (b - 1) + P₂ * r_c) + wbar_p := by
    linarith only [h_b2_w, h_wp_wbar, h_Q₂_b]
  have h_wb_b2_s : Q₃ * b + z_c * d = (Q₃ * (b - 1) + P₃ * r_c) + sbar_p := by
    linarith only [h_b2_s, h_sp_sbar, h_Q₃_b]
  have h_vq_d1_w : (w_a * b + w_c * d) + 2 * v_q = Q₂ * t_a + P₂ * (u_c + 2) := by
    have h1 : P₂ * (u_c + 2) = P₂ * u_c + 2 * P₂ := by ring
    linarith only [h_d1_w, h_wp_vq, h1]
  have h_vq_d1_s : (s_a * b + s_c * d) + 2 * z_q = Q₃ * t_a + P₃ * (u_c + 2) := by
    have h1 : P₃ * (u_c + 2) = P₃ * u_c + 2 * P₃ := by ring
    linarith only [h_d1_s, h_sp_zq, h1]
  have h_vq_a1_w : (w_a * b + P₂ * d) + v_q = Q₂ * t_a + P₂ * (d + 1) := by
    have h1 : P₂ * (d + 1) = P₂ * d + P₂ := by ring
    linarith only [h_a1_w, h_wp_vq, h1]
  have h_vq_a1_s : (s_a * b + P₃ * d) + z_q = Q₃ * t_a + P₃ * (d + 1) := by
    have h1 : P₃ * (d + 1) = P₃ * d + P₃ := by ring
    linarith only [h_a1_s, h_sp_zq, h1]
  have h_vq_a2_w : wbar_a * b + P₂ * d = (Q₂ * tbar_a + P₂ * (d - 1)) + v_q := by
    linarith only [h_a2_w, h_wp_vq, h_P₂_d]
  have h_vq_a2_s : sbar_a * b + P₃ * d = (Q₃ * tbar_a + P₃ * (d - 1)) + z_q := by
    linarith only [h_a2_s, h_sp_zq, h_P₃_d]
  have h_vq_b1_w : (Q₂ * b + w_c * d) + v_q = Q₂ * b + P₂ * (u_c + 1) := by
    have h1 : P₂ * (u_c + 1) = P₂ * u_c + P₂ := by ring
    linarith only [h_b1_w, h_wp_vq, h1]
  have h_vq_b1_s : (Q₃ * b + s_c * d) + z_q = Q₃ * b + P₃ * (u_c + 1) := by
    have h1 : P₃ * (u_c + 1) = P₃ * u_c + P₃ := by ring
    linarith only [h_b1_s, h_sp_zq, h1]
  have h_vq_b2_w : Q₂ * b + v_c * d = (Q₂ * b + P₂ * (r_c - 1)) + v_q := by
    linarith only [h_b2_w, h_wp_vq, h_P₂_rc]
  have h_vq_b2_s : Q₃ * b + z_c * d = (Q₃ * b + P₃ * (r_c - 1)) + z_q := by
    linarith only [h_b2_s, h_sp_zq, h_P₃_rc]
  have h_comb_d1_w : (w_a * b + w_c * d) + (wbar_p + v_q) = Q₂ * (t_a + 1) + P₂ * (u_c + 1) := by
    have h1 : Q₂ * (t_a + 1) = Q₂ * t_a + Q₂ := by ring
    have h2 : P₂ * (u_c + 1) = P₂ * u_c + P₂ := by ring
    linarith only [h_d1_w, h_wp_wbar, h_wp_vq, h1, h2]
  have h_comb_d1_s : (s_a * b + s_c * d) + (sbar_p + z_q) = Q₃ * (t_a + 1) + P₃ * (u_c + 1) := by
    have h1 : Q₃ * (t_a + 1) = Q₃ * t_a + Q₃ := by ring
    have h2 : P₃ * (u_c + 1) = P₃ * u_c + P₃ := by ring
    linarith only [h_d1_s, h_sp_sbar, h_sp_zq, h1, h2]
  have h_comb_d2_w : wbar_a * b + v_c * d = (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + (wbar_p + v_q) := by
    linarith only [h_d2_w, h_wp_wbar, h_wp_vq, h_Q₂_tbar, h_P₂_rc]
  have h_comb_d2_s : sbar_a * b + z_c * d = (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + (sbar_p + z_q) := by
    linarith only [h_d2_s, h_sp_sbar, h_sp_zq, h_Q₃_tbar, h_P₃_rc]
  have h_comb_d2_iff :
      wbar_a * b + v_c * d = wbar_p + v_q ∧ sbar_a * b + z_c * d = sbar_p + z_q ↔
      tbar_a = 1 ∧ r_c = 1 := by
    constructor
    · rintro ⟨hw, hs⟩
      have h1 : Q₂ * (tbar_a - 1) + P₂ * (r_c - 1) = 0 := by linarith only [h_comb_d2_w, hw]
      have h2 : 0 ≤ Q₂ * (tbar_a - 1) := Nat.zero_le _
      have h3 : 0 ≤ P₂ * (r_c - 1) := Nat.zero_le _
      have hQ_zero : Q₂ * (tbar_a - 1) = 0 := by linarith only [h1, h2, h3]
      have hP_zero : P₂ * (r_c - 1) = 0 := by linarith only [h1, h2, h3]
      have hQ₂_ne : Q₂ ≠ 0 := by linarith only [hQ₂]
      have hP₂_ne : P₂ ≠ 0 := by linarith only [hP₂]
      have ht0 : tbar_a - 1 = 0 := by
        rcases mul_eq_zero.mp hQ_zero with h4 | h4
        · exact False.elim (hQ₂_ne h4)
        · exact h4
      have hr0 : r_c - 1 = 0 := by
        rcases mul_eq_zero.mp hP_zero with h4 | h4
        · exact False.elim (hP₂_ne h4)
        · exact h4
      exact ⟨by linarith only [h_tbar1, ht0], by linarith only [h_rc1, hr0]⟩
    · rintro ⟨ht1, hr1⟩
      have ht0 : tbar_a - 1 = 0 := by linarith only [h_tbar1, ht1]
      have hr0 : r_c - 1 = 0 := by linarith only [h_rc1, hr1]
      exact ⟨by rw [h_comb_d2_w, ht0, hr0]; ring, by rw [h_comb_d2_s, ht0, hr0]; ring⟩
  -- 2. Shifted remainder-quotient GCD bridges and pairwise coprime factorizations of b and d
  have h_bqa_ta1 : b * q_a + (t_a + 1) = q + 1 := by linarith only [h_bqa_ta]
  have h_ta1_tbar1 : (t_a + 1) + (tbar_a - 1) = b := by linarith only [h_ta_tbar, h_tbar1]
  have h_dkc_rc1 : d * k_c + (r_c - 1) = p - 1 := by linarith only [h_dkc_rc, h_rc1, hp1]
  have h_rc1_uc1 : (r_c - 1) + (u_c + 1) = d := by linarith only [h_rc_uc, h_rc1]
  have h_gcd_b_ta1 : Nat.gcd b (t_a + 1) = Nat.gcd b (q + 1) := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left b (t_a + 1)) ?_
      rw [← h_bqa_ta1]
      exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left b (t_a + 1)) q_a)
        (Nat.gcd_dvd_right b (t_a + 1))
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left b (q + 1)) ?_
      have h1 : Nat.gcd b (q + 1) ∣ b * q_a + (t_a + 1) :=
        h_bqa_ta1.symm ▸ Nat.gcd_dvd_right b (q + 1)
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left b (q + 1)) q_a)).mp h1
  have h_gcd_ta1_tbar1 : Nat.gcd (t_a + 1) (tbar_a - 1) = Nat.gcd b (q + 1) := by
    rw [← h_gcd_b_ta1]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left (t_a + 1) (tbar_a - 1))
      rw [← h_ta1_tbar1]
      exact dvd_add (Nat.gcd_dvd_left (t_a + 1) (tbar_a - 1))
        (Nat.gcd_dvd_right (t_a + 1) (tbar_a - 1))
    · refine Nat.dvd_gcd (Nat.gcd_dvd_right b (t_a + 1)) ?_
      have h1 : Nat.gcd b (t_a + 1) ∣ (t_a + 1) + (tbar_a - 1) :=
        h_ta1_tbar1.symm ▸ Nat.gcd_dvd_left b (t_a + 1)
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right b (t_a + 1))).mp h1
  have h_gcd_b_tbar1 : Nat.gcd b (tbar_a - 1) = Nat.gcd b (q + 1) := by
    rw [← h_gcd_ta1_tbar1]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right b (tbar_a - 1))
      have h1 : Nat.gcd b (tbar_a - 1) ∣ (t_a + 1) + (tbar_a - 1) :=
        h_ta1_tbar1.symm ▸ Nat.gcd_dvd_left b (tbar_a - 1)
      exact (Nat.dvd_add_left (Nat.gcd_dvd_right b (tbar_a - 1))).mp h1
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (t_a + 1) (tbar_a - 1))
      rw [← h_ta1_tbar1]
      exact dvd_add (Nat.gcd_dvd_left (t_a + 1) (tbar_a - 1))
        (Nat.gcd_dvd_right (t_a + 1) (tbar_a - 1))
  have h_gcd_d_rc1 : Nat.gcd d (r_c - 1) = Nat.gcd d (p - 1) := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left d (r_c - 1)) ?_
      rw [← h_dkc_rc1]
      exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d (r_c - 1)) k_c)
        (Nat.gcd_dvd_right d (r_c - 1))
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left d (p - 1)) ?_
      have h1 : Nat.gcd d (p - 1) ∣ d * k_c + (r_c - 1) :=
        h_dkc_rc1.symm ▸ Nat.gcd_dvd_right d (p - 1)
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left d (p - 1)) k_c)).mp h1
  have h_gcd_rc1_uc1 : Nat.gcd (r_c - 1) (u_c + 1) = Nat.gcd d (p - 1) := by
    rw [← h_gcd_d_rc1]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left (r_c - 1) (u_c + 1))
      rw [← h_rc1_uc1]
      exact dvd_add (Nat.gcd_dvd_left (r_c - 1) (u_c + 1))
        (Nat.gcd_dvd_right (r_c - 1) (u_c + 1))
    · refine Nat.dvd_gcd (Nat.gcd_dvd_right d (r_c - 1)) ?_
      have h1 : Nat.gcd d (r_c - 1) ∣ (r_c - 1) + (u_c + 1) :=
        h_rc1_uc1.symm ▸ Nat.gcd_dvd_left d (r_c - 1)
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right d (r_c - 1))).mp h1
  have h_gcd_d_uc1 : Nat.gcd d (u_c + 1) = Nat.gcd d (p - 1) := by
    rw [← h_gcd_rc1_uc1]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right d (u_c + 1))
      have h1 : Nat.gcd d (u_c + 1) ∣ (r_c - 1) + (u_c + 1) :=
        h_rc1_uc1.symm ▸ Nat.gcd_dvd_left d (u_c + 1)
      exact (Nat.dvd_add_left (Nat.gcd_dvd_right d (u_c + 1))).mp h1
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (r_c - 1) (u_c + 1))
      rw [← h_rc1_uc1]
      exact dvd_add (Nat.gcd_dvd_left (r_c - 1) (u_c + 1))
        (Nat.gcd_dvd_right (r_c - 1) (u_c + 1))
  have h_cop_b_gcd : Nat.Coprime (Nat.gcd t_a tbar_a) (Nat.gcd (t_a + 1) (tbar_a - 1)) := by
    rw [Nat.Coprime, h_gcd_ta_tbar, h_gcd_ta1_tbar1]
    apply Nat.dvd_one.mp
    have hg_q : Nat.gcd (Nat.gcd b q) (Nat.gcd b (q + 1)) ∣ q :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right b q)
    have hg_q1 : Nat.gcd (Nat.gcd b q) (Nat.gcd b (q + 1)) ∣ q + 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right b (q + 1))
    exact (Nat.dvd_add_right hg_q).mp hg_q1
  have h_mul_dvd_b : Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (tbar_a - 1) ∣ b := by
    refine h_cop_b_gcd.mul_dvd_of_dvd_of_dvd ?_ ?_
    · rw [h_gcd_ta_tbar]; exact Nat.gcd_dvd_left b q
    · rw [h_gcd_ta1_tbar1]; exact Nat.gcd_dvd_left b (q + 1)
  have h_cop_d_gcd : Nat.Coprime (Nat.gcd r_c u_c) (Nat.gcd (r_c - 1) (u_c + 1)) := by
    rw [Nat.Coprime, h_gcd_rc_uc, h_gcd_rc1_uc1]
    apply Nat.dvd_one.mp
    have hg_p : Nat.gcd (Nat.gcd d p) (Nat.gcd d (p - 1)) ∣ (p - 1) + 1 :=
      hp1.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right d p)
    have hg_p1 : Nat.gcd (Nat.gcd d p) (Nat.gcd d (p - 1)) ∣ p - 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right d (p - 1))
    exact (Nat.dvd_add_right hg_p1).mp hg_p
  have h_mul_dvd_d : Nat.gcd r_c u_c * Nat.gcd (r_c - 1) (u_c + 1) ∣ d := by
    refine h_cop_d_gcd.mul_dvd_of_dvd_of_dvd ?_ ?_
    · rw [h_gcd_rc_uc]; exact Nat.gcd_dvd_left d p
    · rw [h_gcd_rc1_uc1]; exact Nat.gcd_dvd_left d (p - 1)
  -- 3. Unconditional coprimality of {A₁, A₂, M} with (wbar_p, sbar_p) and {B₁, B₂, M} with (v_q, z_q)
  have h_cop_xd_pq1 : ∀ x : ℕ, Nat.gcd (Nat.gcd x d) (Nat.gcd p (q + 1)) = 1 := by
    intro x
    apply Nat.dvd_one.mp
    have hg_d : Nat.gcd (Nat.gcd x d) (Nat.gcd p (q + 1)) ∣ d :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right x d)
    have hg_q : Nat.gcd (Nat.gcd x d) (Nat.gcd p (q + 1)) ∣ q := dvd_trans hg_d hd_dvd_q
    have hg_q1 : Nat.gcd (Nat.gcd x d) (Nat.gcd p (q + 1)) ∣ q + 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right p (q + 1))
    exact (Nat.dvd_add_right hg_q).mp hg_q1
  have h_cop_by_p1q : ∀ y : ℕ, Nat.gcd (Nat.gcd b y) (Nat.gcd (p - 1) q) = 1 := by
    intro y
    apply Nat.dvd_one.mp
    have hg_b : Nat.gcd (Nat.gcd b y) (Nat.gcd (p - 1) q) ∣ b :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left b y)
    have hg_p : Nat.gcd (Nat.gcd b y) (Nat.gcd (p - 1) q) ∣ (p - 1) + 1 :=
      hp1.symm ▸ dvd_trans hg_b hb_dvd_p
    have hg_p1 : Nat.gcd (Nat.gcd b y) (Nat.gcd (p - 1) q) ∣ p - 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (p - 1) q)
    exact (Nat.dvd_add_right hg_p1).mp hg_p
  have h_cop_a1_wb : Nat.Coprime (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d)) (Nat.gcd wbar_p sbar_p) := by
    rw [Nat.Coprime]
    have h1 := h_inv_wbarp (t_a + 1) d 0
    rw [zero_mul, add_zero, zero_mul, add_zero, ← h_wb_a1_w, ← h_wb_a1_s, h_cop_xd_pq1] at h1
    have h2 : Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d)) (Nat.gcd wbar_p sbar_p) ∣
        Nat.gcd (Nat.gcd ((w_a * b + P₂ * d) + wbar_p) ((s_a * b + P₃ * d) + sbar_p)) (Nat.gcd wbar_p sbar_p) := by
      refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
      · exact dvd_add (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      · exact dvd_add (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    rw [h1] at h2
    exact Nat.dvd_one.mp h2
  have h_cop_a2_wb : Nat.Coprime (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) (Nat.gcd wbar_p sbar_p) := by
    rw [Nat.Coprime]
    have h1 := h_inv_wbarp (tbar_a - 1) d 1
    rw [one_mul, one_mul, ← h_wb_a2_w, ← h_wb_a2_s, h_cop_xd_pq1] at h1
    exact h1
  have h_cop_m_wb : Nat.Coprime (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) (Nat.gcd wbar_p sbar_p) := by
    rw [Nat.Coprime]
    have h1 := h_inv_wbarp b d 0
    rw [zero_mul, add_zero, zero_mul, add_zero, h_cop_xd_pq1] at h1
    exact h1
  have h_cop_b1_vq : Nat.Coprime (Nat.gcd (Q₂ * b + w_c * d) (Q₃ * b + s_c * d)) (Nat.gcd v_q z_q) := by
    rw [Nat.Coprime]
    have h1 := h_inv_vq b (u_c + 1) 0
    rw [zero_mul, add_zero, zero_mul, add_zero, ← h_vq_b1_w, ← h_vq_b1_s, h_cop_by_p1q] at h1
    have h2 : Nat.gcd (Nat.gcd (Q₂ * b + w_c * d) (Q₃ * b + s_c * d)) (Nat.gcd v_q z_q) ∣
        Nat.gcd (Nat.gcd ((Q₂ * b + w_c * d) + v_q) ((Q₃ * b + s_c * d) + z_q)) (Nat.gcd v_q z_q) := by
      refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
      · exact dvd_add (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      · exact dvd_add (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    rw [h1] at h2
    exact Nat.dvd_one.mp h2
  have h_cop_b2_vq : Nat.Coprime (Nat.gcd (Q₂ * b + v_c * d) (Q₃ * b + z_c * d)) (Nat.gcd v_q z_q) := by
    rw [Nat.Coprime]
    have h1 := h_inv_vq b (r_c - 1) 1
    rw [one_mul, one_mul, ← h_vq_b2_w, ← h_vq_b2_s, h_cop_by_p1q] at h1
    exact h1
  have h_cop_m_vq : Nat.Coprime (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) (Nat.gcd v_q z_q) := by
    rw [Nat.Coprime]
    have h1 := h_inv_vq b d 0
    rw [zero_mul, add_zero, zero_mul, add_zero, h_cop_by_p1q] at h1
    exact h1
  exact ⟨⟨⟨⟨h_wb_d1_w, h_wb_d1_s⟩, ⟨h_wb_a1_w, h_wb_a1_s⟩, ⟨h_wb_a2_w, h_wb_a2_s⟩,
          ⟨h_wb_b1_w, h_wb_b1_s⟩, ⟨h_wb_b2_w, h_wb_b2_s⟩⟩,
         ⟨⟨h_vq_d1_w, h_vq_d1_s⟩, ⟨h_vq_a1_w, h_vq_a1_s⟩, ⟨h_vq_a2_w, h_vq_a2_s⟩,
          ⟨h_vq_b1_w, h_vq_b1_s⟩, ⟨h_vq_b2_w, h_vq_b2_s⟩⟩,
         ⟨⟨h_comb_d1_w, h_comb_d1_s⟩, ⟨h_comb_d2_w, h_comb_d2_s⟩, h_comb_d2_iff⟩⟩,
    ⟨⟨h_gcd_ta1_tbar1, h_gcd_b_ta1, h_gcd_b_tbar1⟩,
     ⟨h_gcd_rc1_uc1, h_gcd_d_rc1, h_gcd_d_uc1⟩,
     ⟨h_cop_b_gcd, h_mul_dvd_b⟩,
     ⟨h_cop_d_gcd, h_mul_dvd_d⟩⟩,
    ⟨⟨h_cop_a1_wb, h_cop_a2_wb, h_cop_m_wb⟩,
     ⟨h_cop_b1_vq, h_cop_b2_vq, h_cop_m_vq⟩⟩⟩

/-- **Shifted Four-Corner Remainder Lattice, Universal Total Coprimality, and Single-Domain Joint GCDs (Theorem 258)**:
Under the hypotheses of `complementary_and_dual_shift_grids_and_uncoupled_coprimality_of_lt_Q₃`,
let $R_1' = L(t_a + 1, u_c + 1)$, $R_2' = L(\bar{t}_a - 1, r_c - 1)$,
$V_1' = L(t_a + 1, r_c - 1)$, and $V_2' = L(\bar{t}_a - 1, u_c + 1)$:
1. **Off-Diagonal Shift Bridges and Shifted Midpoint Sum Conservation**:
   $$V_1 + (\bar{w}_p, \bar{s}_p) = V_1' + (v_q, z_q), \quad
     V_2 + (v_q, z_q) = V_2' + (\bar{w}_p, \bar{s}_p),$$
   $$R_1' + R_2' = M = (Q_2 b + P_2 d, Q_3 b + P_3 d), \quad
     V_1' + V_2' = M = (Q_2 b + P_2 d, Q_3 b + P_3 d).$$
2. **Exact $\mathrm{SL}_2(\mathbb{Z})$ GCDs and Row/Column GCDs of $\begin{pmatrix} R_1' & V_1' \\ V_2' & R_2' \end{pmatrix}$**:
   $$\begin{aligned}
   \operatorname{gcd}(R_1') &= \operatorname{gcd}(t_a + 1, u_c + 1), &
   \operatorname{gcd}(R_2') &= \operatorname{gcd}(\bar{t}_a - 1, r_c - 1), \\
   \operatorname{gcd}(V_1') &= \operatorname{gcd}(t_a + 1, r_c - 1), &
   \operatorname{gcd}(V_2') &= \operatorname{gcd}(\bar{t}_a - 1, u_c + 1),
   \end{aligned}$$
   together with the row GCDs $\operatorname{gcd}(t_a + 1, \operatorname{gcd}(d, p - 1))$,
   $\operatorname{gcd}(\bar{t}_a - 1, \operatorname{gcd}(d, p - 1))$ and column GCDs
   $\operatorname{gcd}(\operatorname{gcd}(b, q + 1), u_c + 1)$,
   $\operatorname{gcd}(\operatorname{gcd}(b, q + 1), r_c - 1)$.
3. **Universal Total Coprimality of the Shifted Remainder Lattice**:
   $$\begin{aligned}
   \operatorname{Coprime}(\operatorname{gcd}(t_a + 1, \bar{t}_a - 1), d), \quad
   \operatorname{Coprime}(\operatorname{gcd}(r_c - 1, u_c + 1), b), \\
   \operatorname{Coprime}(\operatorname{gcd}(t_a + 1, \bar{t}_a - 1), \operatorname{gcd}(r_c - 1, u_c + 1)), \quad
   \operatorname{Coprime}(\operatorname{gcd}(b, q + 1), \operatorname{gcd}(d, p - 1)),
   \end{aligned}$$
   and the total four-corner GCD of $\begin{pmatrix} R_1' & V_1' \\ V_2' & R_2' \end{pmatrix}$ is identically $1$:
   $$\operatorname{gcd}(\operatorname{gcd}(\operatorname{gcd}(R_1'), \operatorname{gcd}(V_1')),\; \operatorname{gcd}(\operatorname{gcd}(R_2'), \operatorname{gcd}(V_2'))) = 1.$$
4. **Single-Domain Scaled Cofactor Joint GCDs with $(w_p, s_p)$, $(\bar{w}_p, \bar{s}_p)$, and $(v_q, z_q)$**:
   $$\begin{aligned}
   \operatorname{gcd}(\operatorname{gcd}(w_a b, s_a b), \operatorname{gcd}(w_p, s_p)) &= \operatorname{gcd}(t_a, \operatorname{gcd}(p, q)), \\
   \operatorname{gcd}(\operatorname{gcd}(\bar{w}_a b, \bar{s}_a b), \operatorname{gcd}(w_p, s_p)) &= \operatorname{gcd}(\bar{t}_a, \operatorname{gcd}(p, q)), \\
   \operatorname{gcd}(\operatorname{gcd}(w_c d, s_c d), \operatorname{gcd}(w_p, s_p)) &= \operatorname{gcd}(u_c, \operatorname{gcd}(p, q)), \\
   \operatorname{gcd}(\operatorname{gcd}(v_c d, z_c d), \operatorname{gcd}(w_p, s_p)) &= \operatorname{gcd}(r_c, \operatorname{gcd}(p, q)), \\
   \operatorname{gcd}(\operatorname{gcd}(w_a b, s_a b), \operatorname{gcd}(\bar{w}_p, \bar{s}_p)) &= \operatorname{gcd}(t_a + 1, \operatorname{gcd}(p, q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}(\bar{w}_a b, \bar{s}_a b), \operatorname{gcd}(\bar{w}_p, \bar{s}_p)) &= \operatorname{gcd}(\bar{t}_a - 1, \operatorname{gcd}(p, q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}(w_c d, s_c d), \operatorname{gcd}(v_q, z_q)) &= \operatorname{gcd}(u_c + 1, \operatorname{gcd}(p - 1, q)), \\
   \operatorname{gcd}(\operatorname{gcd}(v_c d, z_c d), \operatorname{gcd}(v_q, z_q)) &= \operatorname{gcd}(r_c - 1, \operatorname{gcd}(p - 1, q)).
   \end{aligned}$$ -/
theorem shifted_four_corner_remainder_lattice_and_universal_coprimality_of_lt_Q₃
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
    -- 1. Off-diagonal shift bridges and shifted midpoint sum conservation
    (((w_a * b + v_c * d) + wbar_p = (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) + v_q ∧
      (s_a * b + z_c * d) + sbar_p = (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + z_q) ∧
     ((wbar_a * b + w_c * d) + v_q = (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) + wbar_p ∧
      (sbar_a * b + s_c * d) + z_q = (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) + sbar_p) ∧
     ((Q₂ * (t_a + 1) + P₂ * (u_c + 1)) + (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) = Q₂ * b + P₂ * d ∧
      (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) + (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) = Q₃ * b + P₃ * d ∧
      (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) + (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) = Q₂ * b + P₂ * d ∧
      (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) = Q₃ * b + P₃ * d)) ∧
    -- 2. Exact SL₂(ℤ) GCDs and row/column GCDs of the shifted 2×2 remainder lattice
    ((Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) = Nat.gcd (t_a + 1) (u_c + 1) ∧
      Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) = Nat.gcd (tbar_a - 1) (r_c - 1) ∧
      Nat.gcd (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) = Nat.gcd (t_a + 1) (r_c - 1) ∧
      Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) = Nat.gcd (tbar_a - 1) (u_c + 1)) ∧
     (Nat.gcd (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1)))
        (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) (Q₃ * (t_a + 1) + P₃ * (r_c - 1))) =
        Nat.gcd (t_a + 1) (Nat.gcd (r_c - 1) (u_c + 1)) ∧
      Nat.gcd (t_a + 1) (Nat.gcd (r_c - 1) (u_c + 1)) = Nat.gcd (t_a + 1) (Nat.gcd d (p - 1))) ∧
     (Nat.gcd (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)))
        (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1))) =
        Nat.gcd (tbar_a - 1) (Nat.gcd (r_c - 1) (u_c + 1)) ∧
      Nat.gcd (tbar_a - 1) (Nat.gcd (r_c - 1) (u_c + 1)) = Nat.gcd (tbar_a - 1) (Nat.gcd d (p - 1))) ∧
     (Nat.gcd (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1)))
        (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1))) =
        Nat.gcd (Nat.gcd (t_a + 1) (tbar_a - 1)) (u_c + 1) ∧
      Nat.gcd (Nat.gcd (t_a + 1) (tbar_a - 1)) (u_c + 1) = Nat.gcd (Nat.gcd b (q + 1)) (u_c + 1)) ∧
     (Nat.gcd (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) (Q₃ * (t_a + 1) + P₃ * (r_c - 1)))
        (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1))) =
        Nat.gcd (Nat.gcd (t_a + 1) (tbar_a - 1)) (r_c - 1) ∧
      Nat.gcd (Nat.gcd (t_a + 1) (tbar_a - 1)) (r_c - 1) = Nat.gcd (Nat.gcd b (q + 1)) (r_c - 1))) ∧
    -- 3. Universal total coprimality of the shifted remainder lattice
    (Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) d ∧
     Nat.Coprime (Nat.gcd (r_c - 1) (u_c + 1)) b ∧
     Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) (Nat.gcd (r_c - 1) (u_c + 1)) ∧
     Nat.Coprime (Nat.gcd b (q + 1)) (Nat.gcd d (p - 1)) ∧
     Nat.gcd (Nat.gcd (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1)))
        (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) (Q₃ * (t_a + 1) + P₃ * (r_c - 1))))
        (Nat.gcd (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)))
        (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)))) = 1) ∧
    -- 4. Single-domain scaled cofactor joint GCDs with (w_p, s_p), (wbar_p, sbar_p), and (v_q, z_q)
    ((Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd w_p s_p) = Nat.gcd t_a (Nat.gcd p q) ∧
      Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd w_p s_p) = Nat.gcd tbar_a (Nat.gcd p q) ∧
      Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd w_p s_p) = Nat.gcd u_c (Nat.gcd p q) ∧
      Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd w_p s_p) = Nat.gcd r_c (Nat.gcd p q)) ∧
     (Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd wbar_p sbar_p) = Nat.gcd (t_a + 1) (Nat.gcd p (q + 1)) ∧
      Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd wbar_p sbar_p) = Nat.gcd (tbar_a - 1) (Nat.gcd p (q + 1)) ∧
      Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd v_q z_q) = Nat.gcd (u_c + 1) (Nat.gcd (p - 1) q) ∧
      Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd v_q z_q) = Nat.gcd (r_c - 1) (Nat.gcd (p - 1) q))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by nlinarith [h_det3, Nat.mul_pos hQ₃ hP₂]
  have h_wp_wbar : w_p + wbar_p = Q₂ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₂).le
  have h_sp_sbar : s_p + sbar_p = Q₃ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₃).le
  have h_uc_r := unimodular_cofactor_remainder_vectors_and_cross_determinant_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_w : w_a * b + v_q = Q₂ * t_a + P₂ := h_uc_r.1.1.1
  have h_u1_s : s_a * b + z_q = Q₃ * t_a + P₃ := h_uc_r.1.1.2
  clear h_uc_r
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_wab : w_a * b = Q₂ * t_a + w_p := h_pr.1.2.1.1
  have h_sab : s_a * b = Q₃ * t_a + s_p := h_pr.1.2.1.2
  clear h_pr
  have h_wp_vq : w_p + v_q = P₂ := by linarith only [h_u1_w, h_wab]
  have h_sp_zq : s_p + z_q = P₃ := by linarith only [h_u1_s, h_sab]
  have h_du := floor_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hd_pos hq_fac
  have h_wcd : w_c * d = P₂ * u_c + w_p := h_du.2.1.2.1.1
  have h_scd : s_c * d = P₃ * u_c + s_p := h_du.2.1.2.1.2
  clear h_du
  have h_comp := complementary_cofactor_coord_bridge_and_balance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_wbara : wbar_a * b + w_p = Q₂ * tbar_a := h_comp.1.1.1
  have h_sbara : sbar_a * b + s_p = Q₃ * tbar_a := h_comp.1.1.2
  have h_vcd : v_c * d + w_p = P₂ * r_c := h_comp.2.1.1.1
  have h_zcd : z_c * d + s_p = P₃ * r_c := h_comp.2.1.1.2
  clear h_comp
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_jd.1.1.1
  have h_tbar_ge : 1 ≤ tbar_a := h_jd.1.1.2.1
  have h_rc_uc : r_c + u_c = d := h_jd.1.2.1
  have h_rc_ge : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
  have h_tbar1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel h_tbar_ge
  have h_rc1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel h_rc_ge
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have h_od := off_diagonal_unimodular_matrix_and_gcd_preservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_v1_w : w_a * b + v_c * d = Q₂ * t_a + P₂ * r_c := h_od.1.1.1
  have h_v1_s : s_a * b + z_c * d = Q₃ * t_a + P₃ * r_c := h_od.1.1.2
  have h_v2_w : wbar_a * b + w_c * d = Q₂ * tbar_a + P₂ * u_c := h_od.1.2.1
  have h_v2_s : sbar_a * b + s_c * d = Q₃ * tbar_a + P₃ * u_c := h_od.1.2.2
  clear h_od
  have h_fc := four_corner_remainder_gcd_row_col_synthesis_and_global_shift_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_inv_wp : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * w_p) ((Q₃ * x + P₃ * y) + k * s_p)) (Nat.gcd w_p s_p) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd p q) := h_fc.1.1
  have h_inv_wbarp : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * wbar_p) ((Q₃ * x + P₃ * y) + k * sbar_p)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd p (q + 1)) := h_fc.1.2.1
  have h_inv_vq : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * v_q) ((Q₃ * x + P₃ * y) + k * z_q)) (Nat.gcd v_q z_q) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd (p - 1) q) := h_fc.1.2.2
  clear h_fc
  have h_cd := complementary_and_dual_shift_grids_and_uncoupled_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_ta1_tbar1 : Nat.gcd (t_a + 1) (tbar_a - 1) = Nat.gcd b (q + 1) := h_cd.2.1.1.1
  have h_gcd_rc1_uc1 : Nat.gcd (r_c - 1) (u_c + 1) = Nat.gcd d (p - 1) := h_cd.2.1.2.1.1
  clear h_cd
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq : Nat.gcd p q = Nat.gcd w_p s_p := h_col.1.1.1
  clear h_col
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq1 : Nat.gcd p (q + 1) = Nat.gcd wbar_p sbar_p := h_sh.1.2.2.1.1
  have h_gcd_p1q : Nat.gcd (p - 1) q = Nat.gcd v_q z_q := h_sh.1.2.2.2.2.2.2.1.1
  clear h_sh
  have h_sl2_Q : ∀ u v : ℕ, (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := by
    intro u v
    calc (Q₃ * u + P₃ * v) * Q₂ = Q₂ * Q₃ * u + (P₃ * Q₂) * v := by ring
    _ = Q₂ * Q₃ * u + (Q₃ * P₂ + 1) * v := by rw [h_det3]
    _ = (Q₂ * u + P₂ * v) * Q₃ + v := by ring
  have h_sl2_P : ∀ u v : ℕ, (Q₃ * u + P₃ * v) * P₂ + u = (Q₂ * u + P₂ * v) * P₃ := by
    intro u v
    calc (Q₃ * u + P₃ * v) * P₂ + u = (Q₃ * P₂ + 1) * u + P₂ * P₃ * v := by ring
    _ = (P₃ * Q₂) * u + P₂ * P₃ * v := by rw [← h_det3]
    _ = (Q₂ * u + P₂ * v) * P₃ := by ring
  have h_univ_gcd : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · have hP : (Q₃ * u + P₃ * v) * P₂ + u = (Q₂ * u + P₂ * v) * P₃ := h_sl2_P u v
        have hd1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₃ * u + P₃ * v) * P₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) P₂
        have hd2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₂ * u + P₂ * v) * P₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) P₃
        exact (Nat.dvd_add_right hd1).mp (hP ▸ hd2)
      · have hQ : (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := h_sl2_Q u v
        have hd1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₂ * u + P₂ * v) * Q₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) Q₃
        have hd2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₃ * u + P₃ * v) * Q₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) Q₂
        exact (Nat.dvd_add_right hd1).mp (hQ ▸ hd2)
    · apply Nat.dvd_gcd
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₂)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₂)
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₃)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₃)
  -- 1. Off-diagonal shift bridges and shifted midpoint sum conservation
  have h_Q₂_tbar : Q₂ * tbar_a = Q₂ * (tbar_a - 1) + Q₂ := by
    calc Q₂ * tbar_a = Q₂ * (tbar_a - 1 + 1) := by rw [h_tbar1]
    _ = Q₂ * (tbar_a - 1) + Q₂ := by ring
  have h_Q₃_tbar : Q₃ * tbar_a = Q₃ * (tbar_a - 1) + Q₃ := by
    calc Q₃ * tbar_a = Q₃ * (tbar_a - 1 + 1) := by rw [h_tbar1]
    _ = Q₃ * (tbar_a - 1) + Q₃ := by ring
  have h_P₂_rc : P₂ * r_c = P₂ * (r_c - 1) + P₂ := by
    calc P₂ * r_c = P₂ * (r_c - 1 + 1) := by rw [h_rc1]
    _ = P₂ * (r_c - 1) + P₂ := by ring
  have h_P₃_rc : P₃ * r_c = P₃ * (r_c - 1) + P₃ := by
    calc P₃ * r_c = P₃ * (r_c - 1 + 1) := by rw [h_rc1]
    _ = P₃ * (r_c - 1) + P₃ := by ring
  have h_v1_sh_w : (w_a * b + v_c * d) + wbar_p = (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) + v_q := by
    have h1 : Q₂ * (t_a + 1) = Q₂ * t_a + Q₂ := by ring
    linarith only [h_v1_w, h_wp_wbar, h_wp_vq, h_P₂_rc, h1]
  have h_v1_sh_s : (s_a * b + z_c * d) + sbar_p = (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + z_q := by
    have h1 : Q₃ * (t_a + 1) = Q₃ * t_a + Q₃ := by ring
    linarith only [h_v1_s, h_sp_sbar, h_sp_zq, h_P₃_rc, h1]
  have h_v2_sh_w : (wbar_a * b + w_c * d) + v_q = (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) + wbar_p := by
    have h1 : P₂ * (u_c + 1) = P₂ * u_c + P₂ := by ring
    linarith only [h_v2_w, h_wp_wbar, h_wp_vq, h_Q₂_tbar, h1]
  have h_v2_sh_s : (sbar_a * b + s_c * d) + z_q = (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) + sbar_p := by
    have h1 : P₃ * (u_c + 1) = P₃ * u_c + P₃ := by ring
    linarith only [h_v2_s, h_sp_sbar, h_sp_zq, h_Q₃_tbar, h1]
  have h_ta1_tbar1 : (t_a + 1) + (tbar_a - 1) = b := by linarith only [h_ta_tbar, h_tbar1]
  have h_rc1_uc1 : (r_c - 1) + (u_c + 1) = d := by linarith only [h_rc_uc, h_rc1]
  have h_r1p_r2p_w : (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) + (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) =
      Q₂ * b + P₂ * d := by
    calc (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) + (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1))
        = Q₂ * ((t_a + 1) + (tbar_a - 1)) + P₂ * ((r_c - 1) + (u_c + 1)) := by ring
      _ = Q₂ * b + P₂ * d := by rw [h_ta1_tbar1, h_rc1_uc1]
  have h_r1p_r2p_s : (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) + (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) =
      Q₃ * b + P₃ * d := by
    calc (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) + (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1))
        = Q₃ * ((t_a + 1) + (tbar_a - 1)) + P₃ * ((r_c - 1) + (u_c + 1)) := by ring
      _ = Q₃ * b + P₃ * d := by rw [h_ta1_tbar1, h_rc1_uc1]
  have h_v1p_v2p_w : (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) + (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) =
      Q₂ * b + P₂ * d := by
    calc (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) + (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1))
        = Q₂ * ((t_a + 1) + (tbar_a - 1)) + P₂ * ((r_c - 1) + (u_c + 1)) := by ring
      _ = Q₂ * b + P₂ * d := by rw [h_ta1_tbar1, h_rc1_uc1]
  have h_v1p_v2p_s : (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) =
      Q₃ * b + P₃ * d := by
    calc (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1))
        = Q₃ * ((t_a + 1) + (tbar_a - 1)) + P₃ * ((r_c - 1) + (u_c + 1)) := by ring
      _ = Q₃ * b + P₃ * d := by rw [h_ta1_tbar1, h_rc1_uc1]
  -- 2. Exact SL₂(ℤ) GCDs and row/column GCDs of the shifted 2×2 remainder lattice
  have h_gcd_r1p : Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) =
      Nat.gcd (t_a + 1) (u_c + 1) := h_univ_gcd (t_a + 1) (u_c + 1)
  have h_gcd_r2p : Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) =
      Nat.gcd (tbar_a - 1) (r_c - 1) := h_univ_gcd (tbar_a - 1) (r_c - 1)
  have h_gcd_v1p : Nat.gcd (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) =
      Nat.gcd (t_a + 1) (r_c - 1) := h_univ_gcd (t_a + 1) (r_c - 1)
  have h_gcd_v2p : Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) =
      Nat.gcd (tbar_a - 1) (u_c + 1) := h_univ_gcd (tbar_a - 1) (u_c + 1)
  have h_gcd_distrib_l : ∀ x y z : ℕ,
      Nat.gcd (Nat.gcd x y) (Nat.gcd x z) = Nat.gcd x (Nat.gcd z y) := by
    intro x y z
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left x y))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right x z))
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right x y)))
    · refine Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left x _)
          (dvd_trans (Nat.gcd_dvd_right x _) (Nat.gcd_dvd_right z y)))
        (Nat.dvd_gcd (Nat.gcd_dvd_left x _)
          (dvd_trans (Nat.gcd_dvd_right x _) (Nat.gcd_dvd_left z y)))
  have h_gcd_distrib_r : ∀ x y z : ℕ,
      Nat.gcd (Nat.gcd x z) (Nat.gcd y z) = Nat.gcd (Nat.gcd x y) z := by
    intro x y z
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left x z))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left y z)))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right x z))
    · refine Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left x y))
          (Nat.gcd_dvd_right _ z))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right x y))
          (Nat.gcd_dvd_right _ z))
  have h_srow1_1 : Nat.gcd (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1)))
      (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) (Q₃ * (t_a + 1) + P₃ * (r_c - 1))) =
      Nat.gcd (t_a + 1) (Nat.gcd (r_c - 1) (u_c + 1)) := by
    rw [h_gcd_r1p, h_gcd_v1p, h_gcd_distrib_l]
  have h_srow1_2 : Nat.gcd (t_a + 1) (Nat.gcd (r_c - 1) (u_c + 1)) =
      Nat.gcd (t_a + 1) (Nat.gcd d (p - 1)) := by
    rw [h_gcd_rc1_uc1]
  have h_srow2_1 : Nat.gcd (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)))
      (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1))) =
      Nat.gcd (tbar_a - 1) (Nat.gcd (r_c - 1) (u_c + 1)) := by
    rw [h_gcd_r2p, h_gcd_v2p, ← h_gcd_distrib_l (tbar_a - 1) (u_c + 1) (r_c - 1),
      Nat.gcd_comm (Nat.gcd (tbar_a - 1) (u_c + 1))]
  have h_srow2_2 : Nat.gcd (tbar_a - 1) (Nat.gcd (r_c - 1) (u_c + 1)) =
      Nat.gcd (tbar_a - 1) (Nat.gcd d (p - 1)) := by
    rw [h_gcd_rc1_uc1]
  have h_scol1_1 : Nat.gcd (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1)))
      (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1))) =
      Nat.gcd (Nat.gcd (t_a + 1) (tbar_a - 1)) (u_c + 1) := by
    rw [h_gcd_r1p, h_gcd_v2p, h_gcd_distrib_r]
  have h_scol1_2 : Nat.gcd (Nat.gcd (t_a + 1) (tbar_a - 1)) (u_c + 1) =
      Nat.gcd (Nat.gcd b (q + 1)) (u_c + 1) := by
    rw [h_gcd_ta1_tbar1]
  have h_scol2_1 : Nat.gcd (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) (Q₃ * (t_a + 1) + P₃ * (r_c - 1)))
      (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1))) =
      Nat.gcd (Nat.gcd (t_a + 1) (tbar_a - 1)) (r_c - 1) := by
    rw [h_gcd_v1p, h_gcd_r2p, h_gcd_distrib_r]
  have h_scol2_2 : Nat.gcd (Nat.gcd (t_a + 1) (tbar_a - 1)) (r_c - 1) =
      Nat.gcd (Nat.gcd b (q + 1)) (r_c - 1) := by
    rw [h_gcd_ta1_tbar1]
  -- 3. Universal total coprimality of the shifted remainder lattice
  have h_cop_ta1_d : Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) d := by
    rw [Nat.Coprime, h_gcd_ta1_tbar1]
    apply Nat.dvd_one.mp
    have hg_q1 : Nat.gcd (Nat.gcd b (q + 1)) d ∣ q + 1 :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right b (q + 1))
    have hg_q : Nat.gcd (Nat.gcd b (q + 1)) d ∣ q :=
      dvd_trans (Nat.gcd_dvd_right _ d) hd_dvd_q
    exact (Nat.dvd_add_right hg_q).mp hg_q1
  have h_cop_rc1_b : Nat.Coprime (Nat.gcd (r_c - 1) (u_c + 1)) b := by
    rw [Nat.Coprime, h_gcd_rc1_uc1]
    apply Nat.dvd_one.mp
    have hg_p1 : Nat.gcd (Nat.gcd d (p - 1)) b ∣ p - 1 :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right d (p - 1))
    have hg_p : Nat.gcd (Nat.gcd d (p - 1)) b ∣ (p - 1) + 1 :=
      hp1.symm ▸ dvd_trans (Nat.gcd_dvd_right _ b) hb_dvd_p
    exact (Nat.dvd_add_right hg_p1).mp hg_p
  have h_cop_bq1_dp1 : Nat.Coprime (Nat.gcd b (q + 1)) (Nat.gcd d (p - 1)) := by
    rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    have hg_d : Nat.gcd (Nat.gcd b (q + 1)) (Nat.gcd d (p - 1)) ∣ d :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left d (p - 1))
    have hg_b : Nat.gcd (Nat.gcd b (q + 1)) (Nat.gcd d (p - 1)) ∣ Nat.gcd (t_a + 1) (tbar_a - 1) := by
      rw [h_gcd_ta1_tbar1]; exact Nat.gcd_dvd_left _ _
    have hg1 : Nat.gcd (Nat.gcd b (q + 1)) (Nat.gcd d (p - 1)) ∣
        Nat.gcd (Nat.gcd (t_a + 1) (tbar_a - 1)) d := Nat.dvd_gcd hg_b hg_d
    rwa [h_cop_ta1_d] at hg1
  have h_cop_sh_tot : Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) (Nat.gcd (r_c - 1) (u_c + 1)) := by
    rw [h_gcd_ta1_tbar1, h_gcd_rc1_uc1]
    exact h_cop_bq1_dp1
  have h_stot_gcd : Nat.gcd (Nat.gcd (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1)))
      (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) (Q₃ * (t_a + 1) + P₃ * (r_c - 1))))
      (Nat.gcd (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)))
      (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)))) = 1 := by
    rw [h_srow1_1, h_srow2_1, h_gcd_distrib_r]
    exact h_cop_sh_tot
  -- 4. Single-domain scaled cofactor joint GCDs with (w_p, s_p), (wbar_p, sbar_p), and (v_q, z_q)
  have h_shift_pos : ∀ A B w s k : ℕ,
      Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) =
      Nat.gcd (Nat.gcd A B) (Nat.gcd w s) := by
    intro A B w s k
    apply Nat.dvd_antisymm
    · have hgAw : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ A + k * w :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hgBs : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ B + k * s :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hgw : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ w :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left w s)
      have hgs : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ s :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right w s)
      have hgA : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ A :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_right hgw k)).mp hgAw
      have hgB : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ B :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_right hgs k)).mp hgBs
      exact Nat.dvd_gcd (Nat.dvd_gcd hgA hgB) (Nat.gcd_dvd_right _ _)
    · have hgA : Nat.gcd (Nat.gcd A B) (Nat.gcd w s) ∣ A :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left A B)
      have hgB : Nat.gcd (Nat.gcd A B) (Nat.gcd w s) ∣ B :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right A B)
      have hgw : Nat.gcd (Nat.gcd A B) (Nat.gcd w s) ∣ w :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left w s)
      have hgs : Nat.gcd (Nat.gcd A B) (Nat.gcd w s) ∣ s :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right w s)
      exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_add hgA (dvd_mul_of_dvd_right hgw k))
          (dvd_add hgB (dvd_mul_of_dvd_right hgs k)))
        (Nat.gcd_dvd_right _ _)
  have h_sd_wa_wp : Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd w_p s_p) =
      Nat.gcd t_a (Nat.gcd p q) := by
    have h := h_inv_wp t_a 0 1
    rw [mul_zero, add_zero, mul_zero, add_zero, one_mul, one_mul,
      ← h_wab, ← h_sab, Nat.gcd_zero_right] at h
    exact h
  have h_sd_wbara_wp : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd w_p s_p) =
      Nat.gcd tbar_a (Nat.gcd p q) := by
    have h1 := (h_shift_pos (wbar_a * b) (sbar_a * b) w_p s_p 1).symm
    rw [one_mul, one_mul, h_wbara, h_sbara] at h1
    have h2 := h_univ_gcd tbar_a 0
    rw [mul_zero, add_zero, mul_zero, add_zero, Nat.gcd_zero_right] at h2
    rw [h1, h2, ← h_gcd_pq]
  have h_sd_wc_wp : Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd w_p s_p) =
      Nat.gcd u_c (Nat.gcd p q) := by
    have h := h_inv_wp 0 u_c 1
    rw [mul_zero, zero_add, mul_zero, zero_add, one_mul, one_mul,
      ← h_wcd, ← h_scd, Nat.gcd_zero_left] at h
    exact h
  have h_sd_vc_wp : Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd w_p s_p) =
      Nat.gcd r_c (Nat.gcd p q) := by
    have h1 := (h_shift_pos (v_c * d) (z_c * d) w_p s_p 1).symm
    rw [one_mul, one_mul, h_vcd, h_zcd] at h1
    have h2 := h_univ_gcd 0 r_c
    rw [mul_zero, zero_add, mul_zero, zero_add, Nat.gcd_zero_left] at h2
    rw [h1, h2, ← h_gcd_pq]
  have h_wab_wb : (w_a * b) + wbar_p = Q₂ * (t_a + 1) := by
    have h1 : Q₂ * (t_a + 1) = Q₂ * t_a + Q₂ := by ring
    linarith only [h_wab, h_wp_wbar, h1]
  have h_sab_wb : (s_a * b) + sbar_p = Q₃ * (t_a + 1) := by
    have h1 : Q₃ * (t_a + 1) = Q₃ * t_a + Q₃ := by ring
    linarith only [h_sab, h_sp_sbar, h1]
  have h_wbara_wb : wbar_a * b = Q₂ * (tbar_a - 1) + wbar_p := by
    linarith only [h_wbara, h_wp_wbar, h_Q₂_tbar]
  have h_sbara_wb : sbar_a * b = Q₃ * (tbar_a - 1) + sbar_p := by
    linarith only [h_sbara, h_sp_sbar, h_Q₃_tbar]
  have h_wcd_vq : (w_c * d) + v_q = P₂ * (u_c + 1) := by
    have h1 : P₂ * (u_c + 1) = P₂ * u_c + P₂ := by ring
    linarith only [h_wcd, h_wp_vq, h1]
  have h_scd_vq : (s_c * d) + z_q = P₃ * (u_c + 1) := by
    have h1 : P₃ * (u_c + 1) = P₃ * u_c + P₃ := by ring
    linarith only [h_scd, h_sp_zq, h1]
  have h_vcd_vq : v_c * d = P₂ * (r_c - 1) + v_q := by
    linarith only [h_vcd, h_wp_vq, h_P₂_rc]
  have h_zcd_vq : z_c * d = P₃ * (r_c - 1) + z_q := by
    linarith only [h_zcd, h_sp_zq, h_P₃_rc]
  have h_sd_wa_wb : Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (t_a + 1) (Nat.gcd p (q + 1)) := by
    have h1 := (h_shift_pos (w_a * b) (s_a * b) wbar_p sbar_p 1).symm
    rw [one_mul, one_mul, h_wab_wb, h_sab_wb] at h1
    have h2 := h_univ_gcd (t_a + 1) 0
    rw [mul_zero, add_zero, mul_zero, add_zero, Nat.gcd_zero_right] at h2
    rw [h1, h2, ← h_gcd_pq1]
  have h_sd_wbara_wb : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (tbar_a - 1) (Nat.gcd p (q + 1)) := by
    have h := h_inv_wbarp (tbar_a - 1) 0 1
    rw [mul_zero, add_zero, mul_zero, add_zero, one_mul, one_mul,
      ← h_wbara_wb, ← h_sbara_wb, Nat.gcd_zero_right] at h
    exact h
  have h_sd_wc_vq : Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd v_q z_q) =
      Nat.gcd (u_c + 1) (Nat.gcd (p - 1) q) := by
    have h1 := (h_shift_pos (w_c * d) (s_c * d) v_q z_q 1).symm
    rw [one_mul, one_mul, h_wcd_vq, h_scd_vq] at h1
    have h2 := h_univ_gcd 0 (u_c + 1)
    rw [mul_zero, zero_add, mul_zero, zero_add, Nat.gcd_zero_left] at h2
    rw [h1, h2, ← h_gcd_p1q]
  have h_sd_vc_vq : Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd v_q z_q) =
      Nat.gcd (r_c - 1) (Nat.gcd (p - 1) q) := by
    have h := h_inv_vq 0 (r_c - 1) 1
    rw [mul_zero, zero_add, mul_zero, zero_add, one_mul, one_mul,
      ← h_vcd_vq, ← h_zcd_vq, Nat.gcd_zero_left] at h
    exact h
  exact ⟨⟨⟨h_v1_sh_w, h_v1_sh_s⟩, ⟨h_v2_sh_w, h_v2_sh_s⟩,
          ⟨h_r1p_r2p_w, h_r1p_r2p_s, h_v1p_v2p_w, h_v1p_v2p_s⟩⟩,
    ⟨⟨h_gcd_r1p, h_gcd_r2p, h_gcd_v1p, h_gcd_v2p⟩,
     ⟨h_srow1_1, h_srow1_2⟩,
     ⟨h_srow2_1, h_srow2_2⟩,
     ⟨h_scol1_1, h_scol1_2⟩,
     ⟨h_scol2_1, h_scol2_2⟩⟩,
    ⟨h_cop_ta1_d, h_cop_rc1_b, h_cop_sh_tot, h_cop_bq1_dp1, h_stot_gcd⟩,
    ⟨⟨h_sd_wa_wp, h_sd_wbara_wp, h_sd_wc_wp, h_sd_vc_wp⟩,
     ⟨h_sd_wa_wb, h_sd_wbara_wb, h_sd_wc_vq, h_sd_vc_vq⟩⟩⟩

/-- **Combined Global Remainder Vector $(\bar{w}_p + v_q,\; \bar{s}_p + z_q)$, Odd GCD Law, and Shifted Lattice Determinants (Theorem 259)**:
Under the hypotheses of `shifted_four_corner_remainder_lattice_and_universal_coprimality_of_lt_Q₃`:
1. **Convergent Determinants, Inverse Equations, and Exact Odd GCD Law for $(\bar{w}_p + v_q,\; \bar{s}_p + z_q)$**:
   $$\begin{aligned}
   (\bar{w}_p + v_q) Q_3 &= (\bar{s}_p + z_q) Q_2 + (2 p - 1), &
   (\bar{w}_p + v_q) P_3 &= (\bar{s}_p + z_q) P_2 + (2 q + 1), \\
   Q_2 (2 q + 1) &= P_2 (2 p - 1) + (\bar{w}_p + v_q), &
   Q_3 (2 q + 1) &= P_3 (2 p - 1) + (\bar{s}_p + z_q),
   \end{aligned}$$
   $$\operatorname{gcd}(\bar{w}_p + v_q,\; \bar{s}_p + z_q) = \operatorname{gcd}(2 p - 1,\; 2 q + 1), \quad
     \neg (2 \mid \operatorname{gcd}(\bar{w}_p + v_q,\; \bar{s}_p + z_q)).$$
2. **Universal Determinant Law for $(\bar{w}_p + v_q,\; \bar{s}_p + z_q)$ and Unit-Remainder Collinearity of $D_2$**:
   For any $x, y \in \mathbb{N}$:
   $$(Q_3 x + P_3 y)(\bar{w}_p + v_q) = (Q_2 x + P_2 y)(\bar{s}_p + z_q) + (2 p - 1) x + (2 q + 1) y,$$
   and in particular:
   $$\begin{aligned}
   s_p (\bar{w}_p + v_q) &= w_p (\bar{s}_p + z_q) + p + q, \\
   (s_a b + s_c d)(\bar{w}_p + v_q) &= (w_a b + w_c d)(\bar{s}_p + z_q) + (2 p - 1)(t_a + 1) + (2 q + 1)(u_c + 1), \\
   (\bar{s}_a b + z_c d)(\bar{w}_p + v_q) &= (\bar{w}_a b + v_c d)(\bar{s}_p + z_q) + (2 p - 1)(\bar{t}_a - 1) + (2 q + 1)(r_c - 1),
   \end{aligned}$$
   with $(\bar{s}_a b + z_c d)(\bar{w}_p + v_q) = (\bar{w}_a b + v_c d)(\bar{s}_p + z_q) \iff \bar{t}_a = 1 \wedge r_c = 1$.
3. **Universal GCD Shift Invariance for $(\bar{w}_p + v_q,\; \bar{s}_p + z_q)$ and Joint GCDs of $D_1, D_2$**:
   For any $x, y, k \in \mathbb{N}$:
   $$\operatorname{gcd}(\operatorname{gcd}((Q_2 x + P_2 y) + k(\bar{w}_p + v_q),\; (Q_3 x + P_3 y) + k(\bar{s}_p + z_q)),\; \operatorname{gcd}(\bar{w}_p + v_q,\; \bar{s}_p + z_q)) = \operatorname{gcd}(\operatorname{gcd}(x, y),\; \operatorname{gcd}(2 p - 1, 2 q + 1)),$$
   giving the joint GCDs of $D_1$ and $D_2$ with $(\bar{w}_p + v_q,\; \bar{s}_p + z_q)$.
4. **Cross-Determinants and Collinearity Equivalences of the Shifted Remainder Lattice $\begin{pmatrix} R_1' & V_1' \\ V_2' & R_2' \end{pmatrix}$**:
   $$\begin{aligned}
   \det(R_2', R_1') + (t_a + 1)(r_c - 1) &= (\bar{t}_a - 1)(u_c + 1), \\
   \det(V_2', V_1') + (t_a + 1)(u_c + 1) &= (\bar{t}_a - 1)(r_c - 1),
   \end{aligned}$$
   together with $(t_a + 1)(r_c - 1) = (\bar{t}_a - 1)(u_c + 1) \iff b(r_c - 1) = d(\bar{t}_a - 1) \iff d(t_a + 1) = b(u_c + 1)$. -/
theorem combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃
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
    -- 1. Convergent determinants, inverse equations, and exact odd GCD law for (wbar_p + v_q, sbar_p + z_q)
    (((wbar_p + v_q) * Q₃ = (sbar_p + z_q) * Q₂ + (2 * p - 1) ∧
      (wbar_p + v_q) * P₃ = (sbar_p + z_q) * P₂ + (2 * q + 1) ∧
      Q₂ * (2 * q + 1) = P₂ * (2 * p - 1) + (wbar_p + v_q) ∧
      Q₃ * (2 * q + 1) = P₃ * (2 * p - 1) + (sbar_p + z_q)) ∧
     (Nat.gcd (wbar_p + v_q) (sbar_p + z_q) = Nat.gcd (2 * p - 1) (2 * q + 1) ∧
      ¬ 2 ∣ Nat.gcd (wbar_p + v_q) (sbar_p + z_q))) ∧
    -- 2. Universal determinant law for (wbar_p + v_q, sbar_p + z_q) and unit-remainder collinearity of D₂
    ((∀ x y : ℕ,
        (Q₃ * x + P₃ * y) * (wbar_p + v_q) =
        (Q₂ * x + P₂ * y) * (sbar_p + z_q) + (2 * p - 1) * x + (2 * q + 1) * y) ∧
     (s_p * (wbar_p + v_q) = w_p * (sbar_p + z_q) + p + q ∧
      (s_a * b + s_c * d) * (wbar_p + v_q) =
        (w_a * b + w_c * d) * (sbar_p + z_q) + (2 * p - 1) * (t_a + 1) + (2 * q + 1) * (u_c + 1) ∧
      (sbar_a * b + z_c * d) * (wbar_p + v_q) =
        (wbar_a * b + v_c * d) * (sbar_p + z_q) + (2 * p - 1) * (tbar_a - 1) + (2 * q + 1) * (r_c - 1) ∧
      ((sbar_a * b + z_c * d) * (wbar_p + v_q) = (wbar_a * b + v_c * d) * (sbar_p + z_q) ↔
       tbar_a = 1 ∧ r_c = 1))) ∧
    -- 3. Universal GCD shift invariance for (wbar_p + v_q, sbar_p + z_q) and joint GCDs of D₁, D₂
    ((∀ x y k : ℕ,
        Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * (wbar_p + v_q)) ((Q₃ * x + P₃ * y) + k * (sbar_p + z_q)))
          (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd x y) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
     Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
       Nat.gcd (Nat.gcd (t_a + 1) (u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
     Nat.gcd (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
       Nat.gcd (Nat.gcd (tbar_a - 1) (r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
    -- 4. Cross-determinants and collinearity equivalences of the shifted remainder lattice
    (((Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + (t_a + 1) * (r_c - 1) =
        (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + (tbar_a - 1) * (u_c + 1) ∧
      (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) * (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) + (t_a + 1) * (u_c + 1) =
        (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) * (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) + (tbar_a - 1) * (r_c - 1)) ∧
     (b * (r_c - 1) + (tbar_a - 1) * (u_c + 1) = d * (tbar_a - 1) + (t_a + 1) * (r_c - 1) ∧
      d * (t_a + 1) + (tbar_a - 1) * (u_c + 1) = b * (u_c + 1) + (t_a + 1) * (r_c - 1)) ∧
     (((Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) =
         (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) ↔
       (t_a + 1) * (r_c - 1) = (tbar_a - 1) * (u_c + 1)) ∧
      ((t_a + 1) * (r_c - 1) = (tbar_a - 1) * (u_c + 1) ↔ b * (r_c - 1) = d * (tbar_a - 1)) ∧
      ((t_a + 1) * (r_c - 1) = (tbar_a - 1) * (u_c + 1) ↔ d * (t_a + 1) = b * (u_c + 1)))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by nlinarith [h_det3, Nat.mul_pos hQ₃ hP₂]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
  have h2p1 : 2 * p - 1 + 1 = 2 * p := Nat.sub_add_cancel (by linarith only [hp_pos])
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_jd.1.1.1
  have h_tbar_ge : 1 ≤ tbar_a := h_jd.1.1.2.1
  have h_rc_uc : r_c + u_c = d := h_jd.1.2.1
  have h_rc_ge : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_tbar1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel h_tbar_ge
  have h_rc1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel h_rc_ge
  have h_ugr := universal_global_remainder_determinants_and_nine_point_grid_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_univ_wbarp : ∀ x y : ℕ,
      (Q₃ * x + P₃ * y) * wbar_p = (Q₂ * x + P₂ * y) * sbar_p + p * x + (q + 1) * y :=
    h_ugr.1.2.1
  have h_univ_vq : ∀ x y : ℕ,
      (Q₃ * x + P₃ * y) * v_q = (Q₂ * x + P₂ * y) * z_q + (p - 1) * x + q * y :=
    h_ugr.1.2.2
  clear h_ugr
  have h_cdg := complementary_and_dual_global_remainder_determinant_grids_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sp_wbarp : s_p * wbar_p = w_p * sbar_p + p := h_cdg.1.1
  have h_sp_vq : s_p * v_q = w_p * z_q + q := h_cdg.1.2.1
  clear h_cdg
  have h_ub := universal_bilinear_remainder_shift_determinants_and_complement_switched_grid_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_bilin_0 : ∀ x₁ y₁ x₂ y₂ : ℕ,
      (Q₃ * x₁ + P₃ * y₁) * (Q₂ * x₂ + P₂ * y₂) + x₁ * y₂ =
      (Q₂ * x₁ + P₂ * y₁) * (Q₃ * x₂ + P₃ * y₂) + y₁ * x₂ := h_ub.1.1
  clear h_ub
  have h_cd := complementary_and_dual_shift_grids_and_uncoupled_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_comb_d1_w : (w_a * b + w_c * d) + (wbar_p + v_q) = Q₂ * (t_a + 1) + P₂ * (u_c + 1) :=
    h_cd.1.2.2.1.1
  have h_comb_d1_s : (s_a * b + s_c * d) + (sbar_p + z_q) = Q₃ * (t_a + 1) + P₃ * (u_c + 1) :=
    h_cd.1.2.2.1.2
  have h_comb_d2_w : wbar_a * b + v_c * d = (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + (wbar_p + v_q) :=
    h_cd.1.2.2.2.1.1
  have h_comb_d2_s : sbar_a * b + z_c * d = (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + (sbar_p + z_q) :=
    h_cd.1.2.2.2.1.2
  clear h_cd
  -- 2 (first): Universal determinant law for (wbar_p + v_q, sbar_p + z_q)
  have h_px : ∀ x : ℕ, p * x + (p - 1) * x = (2 * p - 1) * x := by
    intro x
    have h1 : (2 * p - 1 + 1) * x = 2 * p * x := congr_arg (· * x) h2p1
    have h2 : (p - 1 + 1) * x = p * x := congr_arg (· * x) hp1
    have h3 : (2 * p - 1 + 1) * x = (2 * p - 1) * x + x := by ring
    have h4 : (p - 1 + 1) * x = (p - 1) * x + x := by ring
    have h5 : 2 * p * x = p * x + p * x := by ring
    linarith only [h1, h2, h3, h4, h5]
  have h_univ_comb : ∀ x y : ℕ,
      (Q₃ * x + P₃ * y) * (wbar_p + v_q) =
      (Q₂ * x + P₂ * y) * (sbar_p + z_q) + (2 * p - 1) * x + (2 * q + 1) * y := by
    intro x y
    have h1 := h_univ_wbarp x y
    have h2 := h_univ_vq x y
    have h3 := h_px x
    have h4 : (Q₃ * x + P₃ * y) * (wbar_p + v_q) =
        (Q₃ * x + P₃ * y) * wbar_p + (Q₃ * x + P₃ * y) * v_q := by ring
    have h5 : (Q₂ * x + P₂ * y) * (sbar_p + z_q) =
        (Q₂ * x + P₂ * y) * sbar_p + (Q₂ * x + P₂ * y) * z_q := by ring
    have h6 : (2 * q + 1) * y = (q + 1) * y + q * y := by ring
    linarith only [h1, h2, h3, h4, h5, h6]
  -- 1. Convergent determinants, inverse equations, and exact odd GCD law
  have h_comb_Q₃ : (wbar_p + v_q) * Q₃ = (sbar_p + z_q) * Q₂ + (2 * p - 1) := by
    have h := h_univ_comb 1 0
    rw [mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero,
      mul_comm Q₃, mul_comm Q₂] at h
    exact h
  have h_comb_P₃ : (wbar_p + v_q) * P₃ = (sbar_p + z_q) * P₂ + (2 * q + 1) := by
    have h := h_univ_comb 0 1
    rw [mul_zero, zero_add, mul_one, mul_zero, zero_add, mul_one, mul_zero, add_zero, mul_one,
      mul_comm P₃, mul_comm P₂] at h
    exact h
  have h_inv_comb_Q₂ : Q₂ * (2 * q + 1) = P₂ * (2 * p - 1) + (wbar_p + v_q) := by
    have h1 := congr_arg (P₂ * ·) h_comb_Q₃
    have h2 := congr_arg (Q₂ * ·) h_comb_P₃
    have h3 : P₂ * ((wbar_p + v_q) * Q₃) = (Q₃ * P₂) * (wbar_p + v_q) := by ring
    have h4 : Q₂ * ((wbar_p + v_q) * P₃) = (P₃ * Q₂) * (wbar_p + v_q) := by ring
    rw [h_det3] at h4
    have h5 : (Q₃ * P₂ + 1) * (wbar_p + v_q) =
        (Q₃ * P₂) * (wbar_p + v_q) + (wbar_p + v_q) := by ring
    have h6 : P₂ * ((sbar_p + z_q) * Q₂ + (2 * p - 1)) =
        P₂ * Q₂ * (sbar_p + z_q) + P₂ * (2 * p - 1) := by ring
    have h7 : Q₂ * ((sbar_p + z_q) * P₂ + (2 * q + 1)) =
        P₂ * Q₂ * (sbar_p + z_q) + Q₂ * (2 * q + 1) := by ring
    linarith only [h1, h2, h3, h4, h5, h6, h7]
  have h_inv_comb_Q₃ : Q₃ * (2 * q + 1) = P₃ * (2 * p - 1) + (sbar_p + z_q) := by
    have h1 := congr_arg (P₃ * ·) h_comb_Q₃
    have h2 := congr_arg (Q₃ * ·) h_comb_P₃
    have h3 : P₃ * ((wbar_p + v_q) * Q₃) = Q₃ * ((wbar_p + v_q) * P₃) := by ring
    have h4 : P₃ * ((sbar_p + z_q) * Q₂ + (2 * p - 1)) =
        (P₃ * Q₂) * (sbar_p + z_q) + P₃ * (2 * p - 1) := by ring
    rw [h_det3] at h4
    have h5 : (Q₃ * P₂ + 1) * (sbar_p + z_q) + P₃ * (2 * p - 1) =
        (Q₃ * P₂) * (sbar_p + z_q) + (sbar_p + z_q) + P₃ * (2 * p - 1) := by ring
    have h6 : Q₃ * ((sbar_p + z_q) * P₂ + (2 * q + 1)) =
        (Q₃ * P₂) * (sbar_p + z_q) + Q₃ * (2 * q + 1) := by ring
    linarith only [h1, h2, h3, h4, h5, h6]
  have h_gcd_comb : Nat.gcd (wbar_p + v_q) (sbar_p + z_q) = Nat.gcd (2 * p - 1) (2 * q + 1) := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ ?_
      · have hd1 : Nat.gcd (wbar_p + v_q) (sbar_p + z_q) ∣ (sbar_p + z_q) * Q₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) Q₂
        have hd2 : Nat.gcd (wbar_p + v_q) (sbar_p + z_q) ∣ (wbar_p + v_q) * Q₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) Q₃
        exact (Nat.dvd_add_right hd1).mp (h_comb_Q₃ ▸ hd2)
      · have hd1 : Nat.gcd (wbar_p + v_q) (sbar_p + z_q) ∣ (sbar_p + z_q) * P₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) P₂
        have hd2 : Nat.gcd (wbar_p + v_q) (sbar_p + z_q) ∣ (wbar_p + v_q) * P₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) P₃
        exact (Nat.dvd_add_right hd1).mp (h_comb_P₃ ▸ hd2)
    · refine Nat.dvd_gcd ?_ ?_
      · have hd1 : Nat.gcd (2 * p - 1) (2 * q + 1) ∣ P₂ * (2 * p - 1) :=
          dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) P₂
        have hd2 : Nat.gcd (2 * p - 1) (2 * q + 1) ∣ Q₂ * (2 * q + 1) :=
          dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) Q₂
        exact (Nat.dvd_add_right hd1).mp (h_inv_comb_Q₂ ▸ hd2)
      · have hd1 : Nat.gcd (2 * p - 1) (2 * q + 1) ∣ P₃ * (2 * p - 1) :=
          dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) P₃
        have hd2 : Nat.gcd (2 * p - 1) (2 * q + 1) ∣ Q₃ * (2 * q + 1) :=
          dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) Q₃
        exact (Nat.dvd_add_right hd1).mp (h_inv_comb_Q₃ ▸ hd2)
  have h_not_even_comb : ¬ 2 ∣ Nat.gcd (wbar_p + v_q) (sbar_p + z_q) := by
    rw [h_gcd_comb]
    intro h2
    have h2_2q1 : 2 ∣ 2 * q + 1 := dvd_trans h2 (Nat.gcd_dvd_right _ _)
    have h2_2q : 2 ∣ 2 * q := dvd_mul_right 2 q
    have h2_1 : 2 ∣ 1 := (Nat.dvd_add_right h2_2q).mp h2_2q1
    exact absurd (Nat.le_of_dvd (by decide) h2_1) (by decide)
  -- 2 (remaining): Cross-determinants with (wbar_p + v_q, sbar_p + z_q)
  have h_sp_comb : s_p * (wbar_p + v_q) = w_p * (sbar_p + z_q) + p + q := by
    calc s_p * (wbar_p + v_q) = s_p * wbar_p + s_p * v_q := by ring
    _ = (w_p * sbar_p + p) + (w_p * z_q + q) := by rw [h_sp_wbarp, h_sp_vq]
    _ = w_p * (sbar_p + z_q) + p + q := by ring
  have h_d1_comb : (s_a * b + s_c * d) * (wbar_p + v_q) =
      (w_a * b + w_c * d) * (sbar_p + z_q) + (2 * p - 1) * (t_a + 1) + (2 * q + 1) * (u_c + 1) := by
    have h := h_univ_comb (t_a + 1) (u_c + 1)
    rw [← h_comb_d1_s, ← h_comb_d1_w] at h
    have h1 : ((s_a * b + s_c * d) + (sbar_p + z_q)) * (wbar_p + v_q) =
        (s_a * b + s_c * d) * (wbar_p + v_q) + (wbar_p + v_q) * (sbar_p + z_q) := by ring
    have h2 : ((w_a * b + w_c * d) + (wbar_p + v_q)) * (sbar_p + z_q) +
        (2 * p - 1) * (t_a + 1) + (2 * q + 1) * (u_c + 1) =
        ((w_a * b + w_c * d) * (sbar_p + z_q) + (2 * p - 1) * (t_a + 1) + (2 * q + 1) * (u_c + 1)) +
        (wbar_p + v_q) * (sbar_p + z_q) := by ring
    rw [h1, h2] at h
    exact Nat.add_right_cancel h
  have h_d2_comb : (sbar_a * b + z_c * d) * (wbar_p + v_q) =
      (wbar_a * b + v_c * d) * (sbar_p + z_q) + (2 * p - 1) * (tbar_a - 1) + (2 * q + 1) * (r_c - 1) := by
    have h := h_univ_comb (tbar_a - 1) (r_c - 1)
    calc (sbar_a * b + z_c * d) * (wbar_p + v_q)
        = (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) * (wbar_p + v_q) + (sbar_p + z_q) * (wbar_p + v_q) := by
          rw [h_comb_d2_s]; ring
      _ = ((Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) * (sbar_p + z_q) +
          (2 * p - 1) * (tbar_a - 1) + (2 * q + 1) * (r_c - 1)) + (sbar_p + z_q) * (wbar_p + v_q) := by
          rw [h]
      _ = ((Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + (wbar_p + v_q)) * (sbar_p + z_q) +
          (2 * p - 1) * (tbar_a - 1) + (2 * q + 1) * (r_c - 1) := by ring
      _ = (wbar_a * b + v_c * d) * (sbar_p + z_q) +
          (2 * p - 1) * (tbar_a - 1) + (2 * q + 1) * (r_c - 1) := by rw [← h_comb_d2_w]
  have h_d2_comb_iff :
      (sbar_a * b + z_c * d) * (wbar_p + v_q) = (wbar_a * b + v_c * d) * (sbar_p + z_q) ↔
      tbar_a = 1 ∧ r_c = 1 := by
    constructor
    · intro h_eq
      have h1 : (2 * p - 1) * (tbar_a - 1) + (2 * q + 1) * (r_c - 1) = 0 := by
        linarith only [h_d2_comb, h_eq]
      have h2 : 0 ≤ (2 * p - 1) * (tbar_a - 1) := Nat.zero_le _
      have h3 : 0 ≤ (2 * q + 1) * (r_c - 1) := Nat.zero_le _
      have hp_zero : (2 * p - 1) * (tbar_a - 1) = 0 := by linarith only [h1, h2, h3]
      have hq_zero : (2 * q + 1) * (r_c - 1) = 0 := by linarith only [h1, h2, h3]
      have h2p_ne : 2 * p - 1 ≠ 0 := by linarith only [hp_pos, h2p1]
      have h2q_ne : 2 * q + 1 ≠ 0 := by linarith only [Nat.zero_le q]
      have ht0 : tbar_a - 1 = 0 := by
        rcases mul_eq_zero.mp hp_zero with h4 | h4
        · exact False.elim (h2p_ne h4)
        · exact h4
      have hr0 : r_c - 1 = 0 := by
        rcases mul_eq_zero.mp hq_zero with h4 | h4
        · exact False.elim (h2q_ne h4)
        · exact h4
      exact ⟨by linarith only [h_tbar1, ht0], by linarith only [h_rc1, hr0]⟩
    · rintro ⟨ht1, hr1⟩
      have ht0 : tbar_a - 1 = 0 := by linarith only [h_tbar1, ht1]
      have hr0 : r_c - 1 = 0 := by linarith only [h_rc1, hr1]
      rw [h_d2_comb, ht0, hr0]; ring
  -- 3. Universal GCD shift invariance for (wbar_p + v_q, sbar_p + z_q)
  have h_sl2_Q : ∀ u v : ℕ, (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := by
    intro u v
    calc (Q₃ * u + P₃ * v) * Q₂ = Q₂ * Q₃ * u + (P₃ * Q₂) * v := by ring
    _ = Q₂ * Q₃ * u + (Q₃ * P₂ + 1) * v := by rw [h_det3]
    _ = (Q₂ * u + P₂ * v) * Q₃ + v := by ring
  have h_sl2_P : ∀ u v : ℕ, (Q₃ * u + P₃ * v) * P₂ + u = (Q₂ * u + P₂ * v) * P₃ := by
    intro u v
    calc (Q₃ * u + P₃ * v) * P₂ + u = (Q₃ * P₂ + 1) * u + P₂ * P₃ * v := by ring
    _ = (P₃ * Q₂) * u + P₂ * P₃ * v := by rw [← h_det3]
    _ = (Q₂ * u + P₂ * v) * P₃ := by ring
  have h_univ_gcd : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · have hP : (Q₃ * u + P₃ * v) * P₂ + u = (Q₂ * u + P₂ * v) * P₃ := h_sl2_P u v
        have hd1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₃ * u + P₃ * v) * P₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) P₂
        have hd2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₂ * u + P₂ * v) * P₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) P₃
        exact (Nat.dvd_add_right hd1).mp (hP ▸ hd2)
      · have hQ : (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := h_sl2_Q u v
        have hd1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₂ * u + P₂ * v) * Q₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) Q₃
        have hd2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₃ * u + P₃ * v) * Q₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) Q₂
        exact (Nat.dvd_add_right hd1).mp (hQ ▸ hd2)
    · apply Nat.dvd_gcd
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₂)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₂)
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₃)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₃)
  have h_shift_pos : ∀ A B w s k : ℕ,
      Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) =
      Nat.gcd (Nat.gcd A B) (Nat.gcd w s) := by
    intro A B w s k
    apply Nat.dvd_antisymm
    · have hgAw : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ A + k * w :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hgBs : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ B + k * s :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hgw : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ w :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left w s)
      have hgs : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ s :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right w s)
      have hgA : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ A :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_right hgw k)).mp hgAw
      have hgB : Nat.gcd (Nat.gcd (A + k * w) (B + k * s)) (Nat.gcd w s) ∣ B :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_right hgs k)).mp hgBs
      exact Nat.dvd_gcd (Nat.dvd_gcd hgA hgB) (Nat.gcd_dvd_right _ _)
    · have hgA : Nat.gcd (Nat.gcd A B) (Nat.gcd w s) ∣ A :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left A B)
      have hgB : Nat.gcd (Nat.gcd A B) (Nat.gcd w s) ∣ B :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right A B)
      have hgw : Nat.gcd (Nat.gcd A B) (Nat.gcd w s) ∣ w :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left w s)
      have hgs : Nat.gcd (Nat.gcd A B) (Nat.gcd w s) ∣ s :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right w s)
      exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_add hgA (dvd_mul_of_dvd_right hgw k))
          (dvd_add hgB (dvd_mul_of_dvd_right hgs k)))
        (Nat.gcd_dvd_right _ _)
  have h_inv_comb : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * (wbar_p + v_q)) ((Q₃ * x + P₃ * y) + k * (sbar_p + z_q)))
        (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    intro x y k
    rw [h_shift_pos, h_univ_gcd x y, h_gcd_comb]
  have h_jg_d1_comb :
      Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd (t_a + 1) (u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    calc Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q))
        = Nat.gcd (Nat.gcd ((w_a * b + w_c * d) + 1 * (wbar_p + v_q)) ((s_a * b + s_c * d) + 1 * (sbar_p + z_q)))
            (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) :=
          (h_shift_pos _ _ _ _ 1).symm
      _ = Nat.gcd (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1)))
            (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
          rw [one_mul, one_mul, h_comb_d1_w, h_comb_d1_s]
      _ = Nat.gcd (Nat.gcd (t_a + 1) (u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
          rw [h_univ_gcd (t_a + 1) (u_c + 1), h_gcd_comb]
  have h_jg_d2_comb :
      Nat.gcd (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd (tbar_a - 1) (r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    have h := h_inv_comb (tbar_a - 1) (r_c - 1) 1
    rw [one_mul, one_mul, ← h_comb_d2_w, ← h_comb_d2_s] at h
    exact h
  -- 4. Cross-determinants and collinearity equivalences of the shifted remainder lattice
  have h_det_r1p_r2p :
      (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + (t_a + 1) * (r_c - 1) =
      (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + (tbar_a - 1) * (u_c + 1) := by
    have h := h_bilin_0 (t_a + 1) (u_c + 1) (tbar_a - 1) (r_c - 1)
    rwa [mul_comm (u_c + 1) (tbar_a - 1)] at h
  have h_det_v1p_v2p :
      (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) * (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) + (t_a + 1) * (u_c + 1) =
      (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) * (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) + (tbar_a - 1) * (r_c - 1) := by
    have h := h_bilin_0 (t_a + 1) (r_c - 1) (tbar_a - 1) (u_c + 1)
    rwa [mul_comm (r_c - 1) (tbar_a - 1)] at h
  have h_ta1_tbar1 : (t_a + 1) + (tbar_a - 1) = b := by linarith only [h_ta_tbar, h_tbar1]
  have h_rc1_uc1 : (r_c - 1) + (u_c + 1) = d := by linarith only [h_rc_uc, h_rc1]
  have h_sh_rem_id1 :
      b * (r_c - 1) + (tbar_a - 1) * (u_c + 1) = d * (tbar_a - 1) + (t_a + 1) * (r_c - 1) := by
    calc b * (r_c - 1) + (tbar_a - 1) * (u_c + 1)
        = ((t_a + 1) + (tbar_a - 1)) * (r_c - 1) + (tbar_a - 1) * (u_c + 1) := by rw [← h_ta1_tbar1]
      _ = ((r_c - 1) + (u_c + 1)) * (tbar_a - 1) + (t_a + 1) * (r_c - 1) := by ring
      _ = d * (tbar_a - 1) + (t_a + 1) * (r_c - 1) := by rw [h_rc1_uc1]
  have h_sh_rem_id2 :
      d * (t_a + 1) + (tbar_a - 1) * (u_c + 1) = b * (u_c + 1) + (t_a + 1) * (r_c - 1) := by
    calc d * (t_a + 1) + (tbar_a - 1) * (u_c + 1)
        = ((r_c - 1) + (u_c + 1)) * (t_a + 1) + (tbar_a - 1) * (u_c + 1) := by rw [← h_rc1_uc1]
      _ = ((t_a + 1) + (tbar_a - 1)) * (u_c + 1) + (t_a + 1) * (r_c - 1) := by ring
      _ = b * (u_c + 1) + (t_a + 1) * (r_c - 1) := by rw [h_ta1_tbar1]
  have h_col_r1p_r2p :
      (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) =
        (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) ↔
      (t_a + 1) * (r_c - 1) = (tbar_a - 1) * (u_c + 1) :=
    ⟨fun h => Nat.add_left_cancel (h ▸ h_det_r1p_r2p),
     fun h => Nat.add_right_cancel (h ▸ h_det_r1p_r2p)⟩
  have h_col_sh_id1 :
      (t_a + 1) * (r_c - 1) = (tbar_a - 1) * (u_c + 1) ↔ b * (r_c - 1) = d * (tbar_a - 1) :=
    ⟨fun h => Nat.add_right_cancel (h ▸ h_sh_rem_id1),
     fun h => (Nat.add_left_cancel (h ▸ h_sh_rem_id1)).symm⟩
  have h_col_sh_id2 :
      (t_a + 1) * (r_c - 1) = (tbar_a - 1) * (u_c + 1) ↔ d * (t_a + 1) = b * (u_c + 1) :=
    ⟨fun h => Nat.add_right_cancel (h ▸ h_sh_rem_id2),
     fun h => (Nat.add_left_cancel (h ▸ h_sh_rem_id2)).symm⟩
  exact ⟨⟨⟨h_comb_Q₃, h_comb_P₃, h_inv_comb_Q₂, h_inv_comb_Q₃⟩,
          ⟨h_gcd_comb, h_not_even_comb⟩⟩,
    ⟨h_univ_comb, ⟨h_sp_comb, h_d1_comb, h_d2_comb, h_d2_comb_iff⟩⟩,
    ⟨h_inv_comb, h_jg_d1_comb, h_jg_d2_comb⟩,
    ⟨⟨h_det_r1p_r2p, h_det_v1p_v2p⟩,
     ⟨h_sh_rem_id1, h_sh_rem_id2⟩,
     ⟨h_col_r1p_r2p, h_col_sh_id1, h_col_sh_id2⟩⟩⟩

/-- **Combined Global Remainder Eleven-Vector Determinant Grid and Pairwise Coprime Quartet of Global GCDs (Theorem 260)**:
Under the hypotheses of `combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃`:
1. **Pairwise Coprime Quartet of the Four Global Remainder GCDs**:
   Let $G_1 = \operatorname{gcd}(w_p, s_p) = \operatorname{gcd}(p, q)$,
   $G_2 = \operatorname{gcd}(\bar{w}_p, \bar{s}_p) = \operatorname{gcd}(p, q + 1)$,
   $G_3 = \operatorname{gcd}(v_q, z_q) = \operatorname{gcd}(p - 1, q)$, and
   $G_4 = \operatorname{gcd}(\bar{w}_p + v_q,\; \bar{s}_p + z_q) = \operatorname{gcd}(2 p - 1,\; 2 q + 1)$.
   All $\binom{4}{2} = 6$ pairs among $\{G_1, G_2, G_3, G_4\}$ are unconditionally coprime:
   $$\begin{aligned}
   &\operatorname{Coprime}(G_1, G_2), \quad \operatorname{Coprime}(G_1, G_3), \quad \operatorname{Coprime}(G_1, G_4), \\
   &\operatorname{Coprime}(G_2, G_3), \quad \operatorname{Coprime}(G_2, G_4), \quad \operatorname{Coprime}(G_3, G_4).
   \end{aligned}$$
2. **Pairwise Cross-Determinants of $(\bar{w}_p + v_q,\; \bar{s}_p + z_q)$ with $(\bar{w}_p, \bar{s}_p)$ and $(v_q, z_q)$**:
   $$\begin{aligned}
   \bar{w}_p (\bar{s}_p + z_q) + (p - 1) &= \bar{s}_p (\bar{w}_p + v_q) + q, &
   \bar{w}_p (\bar{s}_p + z_q) &= \bar{s}_p (\bar{w}_p + v_q) + (q + 1 - p), \\
   z_q (\bar{w}_p + v_q) + (p - 1) &= v_q (\bar{s}_p + z_q) + q, &
   z_q (\bar{w}_p + v_q) &= v_q (\bar{s}_p + z_q) + (q + 1 - p).
   \end{aligned}$$
3. **Complete Eleven-Vector Determinant Grid with $(\bar{w}_p + v_q,\; \bar{s}_p + z_q)$**:
   $$\begin{aligned}
   (s_a b + z_q)(\bar{w}_p + v_q) &= (w_a b + v_q)(\bar{s}_p + z_q) + (2 p - 1) t_a + (2 q + 1), \\
   (s_c d + \bar{s}_p)(\bar{w}_p + v_q) &= (w_c d + \bar{w}_p)(\bar{s}_p + z_q) + (2 p - 1) + (2 q + 1) u_c, \\
   (s_a b + z_c d)(\bar{w}_p + v_q) &= (w_a b + v_c d)(\bar{s}_p + z_q) + (2 p - 1) t_a + (2 q + 1) r_c, \\
   (\bar{s}_a b + s_c d)(\bar{w}_p + v_q) &= (\bar{w}_a b + w_c d)(\bar{s}_p + z_q) + (2 p - 1) \bar{t}_a + (2 q + 1) u_c, \\
   (Q_3 b + P_3 d)(\bar{w}_p + v_q) &= (Q_2 b + P_2 d)(\bar{s}_p + z_q) + (2 p - 1) b + (2 q + 1) d, \\
   (s_a b + P_3 d)(\bar{w}_p + v_q) &= (w_a b + P_2 d)(\bar{s}_p + z_q) + (2 p - 1) t_a + (2 q + 1) d + p + q, \\
   (\bar{s}_a b + P_3 d)(\bar{w}_p + v_q) &= (\bar{w}_a b + P_2 d)(\bar{s}_p + z_q) + (2 p - 1)(\bar{t}_a - 1) + (2 q + 1)(d - 1) + p + q, \\
   (Q_3 b + s_c d)(\bar{w}_p + v_q) &= (Q_2 b + w_c d)(\bar{s}_p + z_q) + (2 p - 1) b + (2 q + 1) u_c + p + q, \\
   (Q_3 b + z_c d)(\bar{w}_p + v_q) &= (Q_2 b + v_c d)(\bar{s}_p + z_q) + (2 p - 1)(b - 1) + (2 q + 1)(r_c - 1) + p + q.
   \end{aligned}$$ -/
theorem combined_global_remainder_eleven_vector_grid_and_coprime_quartet_of_lt_Q₃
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
    -- 1. Pairwise coprime quartet of the four global remainder GCDs
    ((Nat.Coprime (Nat.gcd w_p s_p) (Nat.gcd wbar_p sbar_p) ∧
      Nat.Coprime (Nat.gcd w_p s_p) (Nat.gcd v_q z_q) ∧
      Nat.Coprime (Nat.gcd w_p s_p) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q))) ∧
     (Nat.Coprime (Nat.gcd wbar_p sbar_p) (Nat.gcd v_q z_q) ∧
      Nat.Coprime (Nat.gcd wbar_p sbar_p) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
      Nat.Coprime (Nat.gcd v_q z_q) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)))) ∧
    -- 2. Pairwise cross-determinants of (wbar_p + v_q, sbar_p + z_q) with (wbar_p, sbar_p) and (v_q, z_q)
    ((wbar_p * (sbar_p + z_q) + (p - 1) = sbar_p * (wbar_p + v_q) + q ∧
      wbar_p * (sbar_p + z_q) = sbar_p * (wbar_p + v_q) + (q + 1 - p)) ∧
     (z_q * (wbar_p + v_q) + (p - 1) = v_q * (sbar_p + z_q) + q ∧
      z_q * (wbar_p + v_q) = v_q * (sbar_p + z_q) + (q + 1 - p))) ∧
    -- 3. Complete eleven-vector determinant grid with (wbar_p + v_q, sbar_p + z_q)
    (((s_a * b + z_q) * (wbar_p + v_q) =
        (w_a * b + v_q) * (sbar_p + z_q) + (2 * p - 1) * t_a + (2 * q + 1) ∧
      (s_c * d + sbar_p) * (wbar_p + v_q) =
        (w_c * d + wbar_p) * (sbar_p + z_q) + (2 * p - 1) + (2 * q + 1) * u_c) ∧
     ((s_a * b + z_c * d) * (wbar_p + v_q) =
        (w_a * b + v_c * d) * (sbar_p + z_q) + (2 * p - 1) * t_a + (2 * q + 1) * r_c ∧
      (sbar_a * b + s_c * d) * (wbar_p + v_q) =
        (wbar_a * b + w_c * d) * (sbar_p + z_q) + (2 * p - 1) * tbar_a + (2 * q + 1) * u_c ∧
      (Q₃ * b + P₃ * d) * (wbar_p + v_q) =
        (Q₂ * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * b + (2 * q + 1) * d) ∧
     ((s_a * b + P₃ * d) * (wbar_p + v_q) =
        (w_a * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * t_a + (2 * q + 1) * d + p + q ∧
      (sbar_a * b + P₃ * d) * (wbar_p + v_q) =
        (wbar_a * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * (tbar_a - 1) + (2 * q + 1) * (d - 1) + p + q ∧
      (Q₃ * b + s_c * d) * (wbar_p + v_q) =
        (Q₂ * b + w_c * d) * (sbar_p + z_q) + (2 * p - 1) * b + (2 * q + 1) * u_c + p + q ∧
      (Q₃ * b + z_c * d) * (wbar_p + v_q) =
        (Q₂ * b + v_c * d) * (sbar_p + z_q) + (2 * p - 1) * (b - 1) + (2 * q + 1) * (r_c - 1) + p + q)) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
  have h2p1 : 2 * p - 1 + 1 = 2 * p := Nat.sub_add_cancel (by linarith only [hp_pos])
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq : Nat.gcd p q = Nat.gcd w_p s_p := h_col.1.1.1
  clear h_col
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq1 : Nat.gcd p (q + 1) = Nat.gcd wbar_p sbar_p := h_sh.1.2.2.1.1
  have h_gcd_p1q : Nat.gcd (p - 1) q = Nat.gcd v_q z_q := h_sh.1.2.2.2.2.2.2.1.1
  clear h_sh
  have h_cgr := combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_comb : Nat.gcd (wbar_p + v_q) (sbar_p + z_q) = Nat.gcd (2 * p - 1) (2 * q + 1) :=
    h_cgr.1.2.1
  clear h_cgr
  have h_cdg := complementary_and_dual_global_remainder_determinant_grids_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_wbarp_zq_1 : wbar_p * z_q + (p - 1) = sbar_p * v_q + q := h_cdg.1.2.2.1
  have h_wbarp_zq_2 : wbar_p * z_q = sbar_p * v_q + (q + 1 - p) := h_cdg.1.2.2.2
  have h_wb_u1 : (s_a * b + z_q) * wbar_p = (w_a * b + v_q) * sbar_p + p * t_a + (q + 1) :=
    h_cdg.2.1.1.1
  have h_wb_u2 : (s_c * d + sbar_p) * wbar_p = (w_c * d + wbar_p) * sbar_p + p + (q + 1) * u_c :=
    h_cdg.2.1.1.2
  have h_wb_v1 : (s_a * b + z_c * d) * wbar_p = (w_a * b + v_c * d) * sbar_p + p * t_a + (q + 1) * r_c :=
    h_cdg.2.1.2.1.2.2.1
  have h_wb_v2 : (sbar_a * b + s_c * d) * wbar_p = (wbar_a * b + w_c * d) * sbar_p + p * tbar_a + (q + 1) * u_c :=
    h_cdg.2.1.2.1.2.2.2
  have h_wb_a1 : (s_a * b + P₃ * d) * wbar_p = (w_a * b + P₂ * d) * sbar_p + p * (t_a + 1) + (q + 1) * d :=
    h_cdg.2.1.2.2.1
  have h_wb_a2 : (sbar_a * b + P₃ * d) * wbar_p = (wbar_a * b + P₂ * d) * sbar_p + p * (tbar_a - 1) + (q + 1) * d :=
    h_cdg.2.1.2.2.2.1
  have h_wb_b1 : (Q₃ * b + s_c * d) * wbar_p = (Q₂ * b + w_c * d) * sbar_p + p * (b + 1) + (q + 1) * u_c :=
    h_cdg.2.1.2.2.2.2.1
  have h_wb_b2 : (Q₃ * b + z_c * d) * wbar_p = (Q₂ * b + v_c * d) * sbar_p + p * (b - 1) + (q + 1) * r_c :=
    h_cdg.2.1.2.2.2.2.2.1
  have h_wb_m : (Q₃ * b + P₃ * d) * wbar_p = (Q₂ * b + P₂ * d) * sbar_p + p * b + (q + 1) * d :=
    h_cdg.2.1.2.2.2.2.2.2
  have h_vq_u1 : (s_a * b + z_q) * v_q = (w_a * b + v_q) * z_q + (p - 1) * t_a + q :=
    h_cdg.2.2.1.1
  have h_vq_u2 : (s_c * d + sbar_p) * v_q = (w_c * d + wbar_p) * z_q + (p - 1) + q * u_c :=
    h_cdg.2.2.1.2
  have h_vq_v1 : (s_a * b + z_c * d) * v_q = (w_a * b + v_c * d) * z_q + (p - 1) * t_a + q * r_c :=
    h_cdg.2.2.2.1.2.2.1
  have h_vq_v2 : (sbar_a * b + s_c * d) * v_q = (wbar_a * b + w_c * d) * z_q + (p - 1) * tbar_a + q * u_c :=
    h_cdg.2.2.2.1.2.2.2
  have h_vq_a1 : (s_a * b + P₃ * d) * v_q = (w_a * b + P₂ * d) * z_q + (p - 1) * t_a + q * (d + 1) :=
    h_cdg.2.2.2.2.1
  have h_vq_a2 : (sbar_a * b + P₃ * d) * v_q = (wbar_a * b + P₂ * d) * z_q + (p - 1) * tbar_a + q * (d - 1) :=
    h_cdg.2.2.2.2.2.1
  have h_vq_b1 : (Q₃ * b + s_c * d) * v_q = (Q₂ * b + w_c * d) * z_q + (p - 1) * b + q * (u_c + 1) :=
    h_cdg.2.2.2.2.2.2.1
  have h_vq_b2 : (Q₃ * b + z_c * d) * v_q = (Q₂ * b + v_c * d) * z_q + (p - 1) * b + q * (r_c - 1) :=
    h_cdg.2.2.2.2.2.2.2.1
  have h_vq_m : (Q₃ * b + P₃ * d) * v_q = (Q₂ * b + P₂ * d) * z_q + (p - 1) * b + q * d :=
    h_cdg.2.2.2.2.2.2.2.2
  clear h_cdg
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_ge : 1 ≤ tbar_a := h_jd.1.1.2.1
  have h_rc_ge : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_tbar1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel h_tbar_ge
  have h_rc1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel h_rc_ge
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb_pos
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
  -- 1. Pairwise coprime quartet of the four global remainder GCDs
  have h_cop_12 : Nat.Coprime (Nat.gcd w_p s_p) (Nat.gcd wbar_p sbar_p) := by
    rw [Nat.Coprime, ← h_gcd_pq, ← h_gcd_pq1]
    apply Nat.dvd_one.mp
    have hg_q : Nat.gcd (Nat.gcd p q) (Nat.gcd p (q + 1)) ∣ q :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right p q)
    have hg_q1 : Nat.gcd (Nat.gcd p q) (Nat.gcd p (q + 1)) ∣ q + 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right p (q + 1))
    exact (Nat.dvd_add_right hg_q).mp hg_q1
  have h_cop_13 : Nat.Coprime (Nat.gcd w_p s_p) (Nat.gcd v_q z_q) := by
    rw [Nat.Coprime, ← h_gcd_pq, ← h_gcd_p1q]
    apply Nat.dvd_one.mp
    have hg_p : Nat.gcd (Nat.gcd p q) (Nat.gcd (p - 1) q) ∣ (p - 1) + 1 :=
      hp1.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left p q)
    have hg_p1 : Nat.gcd (Nat.gcd p q) (Nat.gcd (p - 1) q) ∣ p - 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (p - 1) q)
    exact (Nat.dvd_add_right hg_p1).mp hg_p
  have h_cop_14 : Nat.Coprime (Nat.gcd w_p s_p) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    rw [Nat.Coprime, ← h_gcd_pq, h_gcd_comb]
    apply Nat.dvd_one.mp
    have hg_q : Nat.gcd (Nat.gcd p q) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ 2 * q :=
      dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right p q)) 2
    have hg_2q1 : Nat.gcd (Nat.gcd p q) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ 2 * q + 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    exact (Nat.dvd_add_right hg_q).mp hg_2q1
  have h_cop_23 : Nat.Coprime (Nat.gcd wbar_p sbar_p) (Nat.gcd v_q z_q) := by
    rw [Nat.Coprime, ← h_gcd_pq1, ← h_gcd_p1q]
    apply Nat.dvd_one.mp
    have hg_p : Nat.gcd (Nat.gcd p (q + 1)) (Nat.gcd (p - 1) q) ∣ (p - 1) + 1 :=
      hp1.symm ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left p (q + 1))
    have hg_p1 : Nat.gcd (Nat.gcd p (q + 1)) (Nat.gcd (p - 1) q) ∣ p - 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left (p - 1) q)
    exact (Nat.dvd_add_right hg_p1).mp hg_p
  have h_cop_24 : Nat.Coprime (Nat.gcd wbar_p sbar_p) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    rw [Nat.Coprime, ← h_gcd_pq1, h_gcd_comb]
    apply Nat.dvd_one.mp
    have hg_2p : Nat.gcd (Nat.gcd p (q + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ (2 * p - 1) + 1 :=
      h2p1.symm ▸ dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left p (q + 1))) 2
    have hg_2p1 : Nat.gcd (Nat.gcd p (q + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ 2 * p - 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    exact (Nat.dvd_add_right hg_2p1).mp hg_2p
  have h_cop_34 : Nat.Coprime (Nat.gcd v_q z_q) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    rw [Nat.Coprime, ← h_gcd_p1q, h_gcd_comb]
    apply Nat.dvd_one.mp
    have hg_2q : Nat.gcd (Nat.gcd (p - 1) q) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ 2 * q :=
      dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right (p - 1) q)) 2
    have hg_2q1 : Nat.gcd (Nat.gcd (p - 1) q) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ 2 * q + 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    exact (Nat.dvd_add_right hg_2q).mp hg_2q1
  -- 2. Pairwise cross-determinants of (wbar_p + v_q, sbar_p + z_q) with (wbar_p, sbar_p) and (v_q, z_q)
  have h_wb_comb_1 : wbar_p * (sbar_p + z_q) + (p - 1) = sbar_p * (wbar_p + v_q) + q := by
    calc wbar_p * (sbar_p + z_q) + (p - 1)
        = wbar_p * sbar_p + (wbar_p * z_q + (p - 1)) := by ring
      _ = wbar_p * sbar_p + (sbar_p * v_q + q) := by rw [h_wbarp_zq_1]
      _ = sbar_p * (wbar_p + v_q) + q := by ring
  have h_wb_comb_2 : wbar_p * (sbar_p + z_q) = sbar_p * (wbar_p + v_q) + (q + 1 - p) := by
    calc wbar_p * (sbar_p + z_q)
        = wbar_p * sbar_p + wbar_p * z_q := by ring
      _ = wbar_p * sbar_p + (sbar_p * v_q + (q + 1 - p)) := by rw [h_wbarp_zq_2]
      _ = sbar_p * (wbar_p + v_q) + (q + 1 - p) := by ring
  have h_vq_comb_1 : z_q * (wbar_p + v_q) + (p - 1) = v_q * (sbar_p + z_q) + q := by
    calc z_q * (wbar_p + v_q) + (p - 1)
        = v_q * z_q + (wbar_p * z_q + (p - 1)) := by ring
      _ = v_q * z_q + (sbar_p * v_q + q) := by rw [h_wbarp_zq_1]
      _ = v_q * (sbar_p + z_q) + q := by ring
  have h_vq_comb_2 : z_q * (wbar_p + v_q) = v_q * (sbar_p + z_q) + (q + 1 - p) := by
    calc z_q * (wbar_p + v_q)
        = v_q * z_q + wbar_p * z_q := by ring
      _ = v_q * z_q + (sbar_p * v_q + (q + 1 - p)) := by rw [h_wbarp_zq_2]
      _ = v_q * (sbar_p + z_q) + (q + 1 - p) := by ring
  -- 3. Complete eleven-vector determinant grid with (wbar_p + v_q, sbar_p + z_q)
  have h_px : ∀ x : ℕ, p * x + (p - 1) * x = (2 * p - 1) * x := by
    intro x
    have h1 : (2 * p - 1 + 1) * x = 2 * p * x := congr_arg (· * x) h2p1
    have h2 : (p - 1 + 1) * x = p * x := congr_arg (· * x) hp1
    have h3 : (2 * p - 1 + 1) * x = (2 * p - 1) * x + x := by ring
    have h4 : (p - 1 + 1) * x = (p - 1) * x + x := by ring
    have h5 : 2 * p * x = p * x + p * x := by ring
    linarith only [h1, h2, h3, h4, h5]
  have h_c_u1 : (s_a * b + z_q) * (wbar_p + v_q) =
      (w_a * b + v_q) * (sbar_p + z_q) + (2 * p - 1) * t_a + (2 * q + 1) := by
    calc (s_a * b + z_q) * (wbar_p + v_q)
        = (s_a * b + z_q) * wbar_p + (s_a * b + z_q) * v_q := by ring
      _ = ((w_a * b + v_q) * sbar_p + p * t_a + (q + 1)) +
          ((w_a * b + v_q) * z_q + (p - 1) * t_a + q) := by rw [h_wb_u1, h_vq_u1]
      _ = (w_a * b + v_q) * (sbar_p + z_q) + (p * t_a + (p - 1) * t_a) + (2 * q + 1) := by ring
      _ = (w_a * b + v_q) * (sbar_p + z_q) + (2 * p - 1) * t_a + (2 * q + 1) := by rw [h_px]
  have h_c_u2 : (s_c * d + sbar_p) * (wbar_p + v_q) =
      (w_c * d + wbar_p) * (sbar_p + z_q) + (2 * p - 1) + (2 * q + 1) * u_c := by
    have h_p1 : p + (p - 1) = 2 * p - 1 := by
      have h := h_px 1; rw [mul_one, mul_one, mul_one] at h; exact h
    calc (s_c * d + sbar_p) * (wbar_p + v_q)
        = (s_c * d + sbar_p) * wbar_p + (s_c * d + sbar_p) * v_q := by ring
      _ = ((w_c * d + wbar_p) * sbar_p + p + (q + 1) * u_c) +
          ((w_c * d + wbar_p) * z_q + (p - 1) + q * u_c) := by rw [h_wb_u2, h_vq_u2]
      _ = (w_c * d + wbar_p) * (sbar_p + z_q) + (p + (p - 1)) + (2 * q + 1) * u_c := by ring
      _ = (w_c * d + wbar_p) * (sbar_p + z_q) + (2 * p - 1) + (2 * q + 1) * u_c := by rw [h_p1]
  have h_c_v1 : (s_a * b + z_c * d) * (wbar_p + v_q) =
      (w_a * b + v_c * d) * (sbar_p + z_q) + (2 * p - 1) * t_a + (2 * q + 1) * r_c := by
    calc (s_a * b + z_c * d) * (wbar_p + v_q)
        = (s_a * b + z_c * d) * wbar_p + (s_a * b + z_c * d) * v_q := by ring
      _ = ((w_a * b + v_c * d) * sbar_p + p * t_a + (q + 1) * r_c) +
          ((w_a * b + v_c * d) * z_q + (p - 1) * t_a + q * r_c) := by rw [h_wb_v1, h_vq_v1]
      _ = (w_a * b + v_c * d) * (sbar_p + z_q) + (p * t_a + (p - 1) * t_a) + (2 * q + 1) * r_c := by ring
      _ = (w_a * b + v_c * d) * (sbar_p + z_q) + (2 * p - 1) * t_a + (2 * q + 1) * r_c := by rw [h_px]
  have h_c_v2 : (sbar_a * b + s_c * d) * (wbar_p + v_q) =
      (wbar_a * b + w_c * d) * (sbar_p + z_q) + (2 * p - 1) * tbar_a + (2 * q + 1) * u_c := by
    calc (sbar_a * b + s_c * d) * (wbar_p + v_q)
        = (sbar_a * b + s_c * d) * wbar_p + (sbar_a * b + s_c * d) * v_q := by ring
      _ = ((wbar_a * b + w_c * d) * sbar_p + p * tbar_a + (q + 1) * u_c) +
          ((wbar_a * b + w_c * d) * z_q + (p - 1) * tbar_a + q * u_c) := by rw [h_wb_v2, h_vq_v2]
      _ = (wbar_a * b + w_c * d) * (sbar_p + z_q) + (p * tbar_a + (p - 1) * tbar_a) + (2 * q + 1) * u_c := by ring
      _ = (wbar_a * b + w_c * d) * (sbar_p + z_q) + (2 * p - 1) * tbar_a + (2 * q + 1) * u_c := by rw [h_px]
  have h_c_m : (Q₃ * b + P₃ * d) * (wbar_p + v_q) =
      (Q₂ * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * b + (2 * q + 1) * d := by
    calc (Q₃ * b + P₃ * d) * (wbar_p + v_q)
        = (Q₃ * b + P₃ * d) * wbar_p + (Q₃ * b + P₃ * d) * v_q := by ring
      _ = ((Q₂ * b + P₂ * d) * sbar_p + p * b + (q + 1) * d) +
          ((Q₂ * b + P₂ * d) * z_q + (p - 1) * b + q * d) := by rw [h_wb_m, h_vq_m]
      _ = (Q₂ * b + P₂ * d) * (sbar_p + z_q) + (p * b + (p - 1) * b) + (2 * q + 1) * d := by ring
      _ = (Q₂ * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * b + (2 * q + 1) * d := by rw [h_px]
  have h_c_a1 : (s_a * b + P₃ * d) * (wbar_p + v_q) =
      (w_a * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * t_a + (2 * q + 1) * d + p + q := by
    calc (s_a * b + P₃ * d) * (wbar_p + v_q)
        = (s_a * b + P₃ * d) * wbar_p + (s_a * b + P₃ * d) * v_q := by ring
      _ = ((w_a * b + P₂ * d) * sbar_p + p * (t_a + 1) + (q + 1) * d) +
          ((w_a * b + P₂ * d) * z_q + (p - 1) * t_a + q * (d + 1)) := by rw [h_wb_a1, h_vq_a1]
      _ = (w_a * b + P₂ * d) * (sbar_p + z_q) + (p * t_a + (p - 1) * t_a) + (2 * q + 1) * d + p + q := by ring
      _ = (w_a * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * t_a + (2 * q + 1) * d + p + q := by rw [h_px]
  have h_c_a2 : (sbar_a * b + P₃ * d) * (wbar_p + v_q) =
      (wbar_a * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * (tbar_a - 1) + (2 * q + 1) * (d - 1) + p + q := by
    have h_p1 : p + (p - 1) = 2 * p - 1 := by
      have h := h_px 1; rw [mul_one, mul_one, mul_one] at h; exact h
    calc (sbar_a * b + P₃ * d) * (wbar_p + v_q)
        = (sbar_a * b + P₃ * d) * wbar_p + (sbar_a * b + P₃ * d) * v_q := by ring
      _ = ((wbar_a * b + P₂ * d) * sbar_p + p * (tbar_a - 1) + (q + 1) * (d - 1 + 1)) +
          ((wbar_a * b + P₂ * d) * z_q + (p - 1) * (tbar_a - 1 + 1) + q * (d - 1)) := by
          rw [h_wb_a2, h_vq_a2, h_tbar1, hd1]
      _ = (wbar_a * b + P₂ * d) * (sbar_p + z_q) +
          (p * (tbar_a - 1) + (p - 1) * (tbar_a - 1)) +
          (2 * q + 1) * (d - 1) + (p - 1 + 1) + q := by ring
      _ = (wbar_a * b + P₂ * d) * (sbar_p + z_q) +
          (2 * p - 1) * (tbar_a - 1) + (2 * q + 1) * (d - 1) + p + q := by rw [h_px, hp1]
  have h_c_b1 : (Q₃ * b + s_c * d) * (wbar_p + v_q) =
      (Q₂ * b + w_c * d) * (sbar_p + z_q) + (2 * p - 1) * b + (2 * q + 1) * u_c + p + q := by
    calc (Q₃ * b + s_c * d) * (wbar_p + v_q)
        = (Q₃ * b + s_c * d) * wbar_p + (Q₃ * b + s_c * d) * v_q := by ring
      _ = ((Q₂ * b + w_c * d) * sbar_p + p * (b + 1) + (q + 1) * u_c) +
          ((Q₂ * b + w_c * d) * z_q + (p - 1) * b + q * (u_c + 1)) := by rw [h_wb_b1, h_vq_b1]
      _ = (Q₂ * b + w_c * d) * (sbar_p + z_q) + (p * b + (p - 1) * b) + (2 * q + 1) * u_c + p + q := by ring
      _ = (Q₂ * b + w_c * d) * (sbar_p + z_q) + (2 * p - 1) * b + (2 * q + 1) * u_c + p + q := by rw [h_px]
  have h_c_b2 : (Q₃ * b + z_c * d) * (wbar_p + v_q) =
      (Q₂ * b + v_c * d) * (sbar_p + z_q) + (2 * p - 1) * (b - 1) + (2 * q + 1) * (r_c - 1) + p + q := by
    calc (Q₃ * b + z_c * d) * (wbar_p + v_q)
        = (Q₃ * b + z_c * d) * wbar_p + (Q₃ * b + z_c * d) * v_q := by ring
      _ = ((Q₂ * b + v_c * d) * sbar_p + p * (b - 1) + (q + 1) * (r_c - 1 + 1)) +
          ((Q₂ * b + v_c * d) * z_q + (p - 1) * (b - 1 + 1) + q * (r_c - 1)) := by
          rw [h_wb_b2, h_vq_b2, hb1, h_rc1]
      _ = (Q₂ * b + v_c * d) * (sbar_p + z_q) +
          (p * (b - 1) + (p - 1) * (b - 1)) +
          (2 * q + 1) * (r_c - 1) + (p - 1 + 1) + q := by ring
      _ = (Q₂ * b + v_c * d) * (sbar_p + z_q) +
          (2 * p - 1) * (b - 1) + (2 * q + 1) * (r_c - 1) + p + q := by rw [h_px, hp1]
  exact ⟨⟨⟨h_cop_12, h_cop_13, h_cop_14⟩, ⟨h_cop_23, h_cop_24, h_cop_34⟩⟩,
    ⟨⟨h_wb_comb_1, h_wb_comb_2⟩, ⟨h_vq_comb_1, h_vq_comb_2⟩⟩,
    ⟨⟨h_c_u1, h_c_u2⟩,
     ⟨h_c_v1, h_c_v2, h_c_m⟩,
     ⟨h_c_a1, h_c_a2, h_c_b1, h_c_b2⟩⟩⟩

/-- **Universal Bilinear Combined-Shift Determinant Law and Complete Joint GCD Grids (Theorem 261)**:
Under the hypotheses of `combined_global_remainder_eleven_vector_grid_and_coprime_quartet_of_lt_Q₃`:
1. **Universal Bilinear $\mathrm{SL}_2(\mathbb{Z})$ Remainder-Shift Determinant Law for $(\bar{w}_p + v_q,\; \bar{s}_p + z_q)$ and Doubled Cofactor Shift Grid**:
   For any $x_1, y_1, k_1, x_2, y_2, k_2 \in \mathbb{N}$:
   $$(Q_3 x_1 + P_3 y_1 + k_1 (\bar{s}_p + z_q))(Q_2 x_2 + P_2 y_2 + k_2 (\bar{w}_p + v_q)) + x_1 y_2 + k_1 ((2 p - 1) x_2 + (2 q + 1) y_2) = (Q_2 x_1 + P_2 y_1 + k_1 (\bar{w}_p + v_q))(Q_3 x_2 + P_3 y_2 + k_2 (\bar{s}_p + z_q)) + y_1 x_2 + k_2 ((2 p - 1) x_1 + (2 q + 1) y_1),$$
   together with the doubled uncoupled cofactor shift identities:
   $$\begin{aligned}
   2(w_a b + P_2 d) + (\bar{w}_p + v_q) &= Q_2(2 t_a + 1) + P_2(2 d + 1), &
   2(s_a b + P_3 d) + (\bar{s}_p + z_q) &= Q_3(2 t_a + 1) + P_3(2 d + 1), \\
   2(\bar{w}_a b + P_2 d) &= Q_2(2 \bar{t}_a - 1) + P_2(2 d - 1) + (\bar{w}_p + v_q), &
   2(\bar{s}_a b + P_3 d) &= Q_3(2 \bar{t}_a - 1) + P_3(2 d - 1) + (\bar{s}_p + z_q), \\
   2(Q_2 b + w_c d) + (\bar{w}_p + v_q) &= Q_2(2 b + 1) + P_2(2 u_c + 1), &
   2(Q_3 b + s_c d) + (\bar{s}_p + z_q) &= Q_3(2 b + 1) + P_3(2 u_c + 1), \\
   2(Q_2 b + v_c d) &= Q_2(2 b - 1) + P_2(2 r_c - 1) + (\bar{w}_p + v_q), &
   2(Q_3 b + z_c d) &= Q_3(2 b - 1) + P_3(2 r_c - 1) + (\bar{s}_p + z_q).
   \end{aligned}$$
2. **Complete Joint GCD Grid with Complementary Global Remainder $(\bar{w}_p,\; \bar{s}_p)$**:
   $$\begin{aligned}
   \operatorname{gcd}(\operatorname{gcd}(w_a b + w_c d,\; s_a b + s_c d),\; \operatorname{gcd}(\bar{w}_p, \bar{s}_p)) &= \operatorname{gcd}(\operatorname{gcd}(t_a + 2, u_c),\; \operatorname{gcd}(p, q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}(w_a b + v_c d,\; s_a b + z_c d),\; \operatorname{gcd}(\bar{w}_p, \bar{s}_p)) &= \operatorname{gcd}(\operatorname{gcd}(t_a, r_c),\; \operatorname{gcd}(p, q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}(\bar{w}_a b + w_c d,\; \bar{s}_a b + s_c d),\; \operatorname{gcd}(\bar{w}_p, \bar{s}_p)) &= \operatorname{gcd}(\operatorname{gcd}(\bar{t}_a, u_c),\; \operatorname{gcd}(p, q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}(Q_2 b + w_c d,\; Q_3 b + s_c d),\; \operatorname{gcd}(\bar{w}_p, \bar{s}_p)) &= \operatorname{gcd}(\operatorname{gcd}(b + 1, u_c),\; \operatorname{gcd}(p, q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}(Q_2 b + v_c d,\; Q_3 b + z_c d),\; \operatorname{gcd}(\bar{w}_p, \bar{s}_p)) &= \operatorname{gcd}(\operatorname{gcd}(b - 1, r_c),\; \operatorname{gcd}(p, q + 1)).
   \end{aligned}$$
3. **Complete Joint GCD Grid with Dual Global Remainder $(v_q,\; z_q)$**:
   $$\begin{aligned}
   \operatorname{gcd}(\operatorname{gcd}(w_a b + w_c d,\; s_a b + s_c d),\; \operatorname{gcd}(v_q, z_q)) &= \operatorname{gcd}(\operatorname{gcd}(t_a, u_c + 2),\; \operatorname{gcd}(p - 1, q)), \\
   \operatorname{gcd}(\operatorname{gcd}(w_a b + v_c d,\; s_a b + z_c d),\; \operatorname{gcd}(v_q, z_q)) &= \operatorname{gcd}(\operatorname{gcd}(t_a, r_c),\; \operatorname{gcd}(p - 1, q)), \\
   \operatorname{gcd}(\operatorname{gcd}(\bar{w}_a b + w_c d,\; \bar{s}_a b + s_c d),\; \operatorname{gcd}(v_q, z_q)) &= \operatorname{gcd}(\operatorname{gcd}(\bar{t}_a, u_c),\; \operatorname{gcd}(p - 1, q)), \\
   \operatorname{gcd}(\operatorname{gcd}(w_a b + P_2 d,\; s_a b + P_3 d),\; \operatorname{gcd}(v_q, z_q)) &= \operatorname{gcd}(\operatorname{gcd}(t_a, d + 1),\; \operatorname{gcd}(p - 1, q)), \\
   \operatorname{gcd}(\operatorname{gcd}(\bar{w}_a b + P_2 d,\; \bar{s}_a b + P_3 d),\; \operatorname{gcd}(v_q, z_q)) &= \operatorname{gcd}(\operatorname{gcd}(\bar{t}_a, d - 1),\; \operatorname{gcd}(p - 1, q)).
   \end{aligned}$$
4. **Complete Joint GCD Grid and Midpoint Coprimality with Combined Global Remainder $(\bar{w}_p + v_q,\; \bar{s}_p + z_q)$**:
   $$\begin{aligned}
   \operatorname{gcd}(\operatorname{gcd}(w_a b + v_c d,\; s_a b + z_c d),\; \operatorname{gcd}(\bar{w}_p + v_q, \bar{s}_p + z_q)) &= \operatorname{gcd}(\operatorname{gcd}(t_a, r_c),\; \operatorname{gcd}(2 p - 1, 2 q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}(\bar{w}_a b + w_c d,\; \bar{s}_a b + s_c d),\; \operatorname{gcd}(\bar{w}_p + v_q, \bar{s}_p + z_q)) &= \operatorname{gcd}(\operatorname{gcd}(\bar{t}_a, u_c),\; \operatorname{gcd}(2 p - 1, 2 q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}(w_a b + P_2 d,\; s_a b + P_3 d),\; \operatorname{gcd}(\bar{w}_p + v_q, \bar{s}_p + z_q)) &= \operatorname{gcd}(\operatorname{gcd}(2 t_a + 1, 2 d + 1),\; \operatorname{gcd}(2 p - 1, 2 q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}(\bar{w}_a b + P_2 d,\; \bar{s}_a b + P_3 d),\; \operatorname{gcd}(\bar{w}_p + v_q, \bar{s}_p + z_q)) &= \operatorname{gcd}(\operatorname{gcd}(2 \bar{t}_a - 1, 2 d - 1),\; \operatorname{gcd}(2 p - 1, 2 q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}(Q_2 b + w_c d,\; Q_3 b + s_c d),\; \operatorname{gcd}(\bar{w}_p + v_q, \bar{s}_p + z_q)) &= \operatorname{gcd}(\operatorname{gcd}(2 b + 1, 2 u_c + 1),\; \operatorname{gcd}(2 p - 1, 2 q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}(Q_2 b + v_c d,\; Q_3 b + z_c d),\; \operatorname{gcd}(\bar{w}_p + v_q, \bar{s}_p + z_q)) &= \operatorname{gcd}(\operatorname{gcd}(2 b - 1, 2 r_c - 1),\; \operatorname{gcd}(2 p - 1, 2 q + 1)),
   \end{aligned}$$
   and $\operatorname{Coprime}(\operatorname{gcd}(Q_2 b + P_2 d,\; Q_3 b + P_3 d),\; \operatorname{gcd}(\bar{w}_p + v_q,\; \bar{s}_p + z_q))$. -/
theorem universal_bilinear_combined_shift_and_joint_gcd_grids_of_lt_Q₃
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
    -- 1. Universal bilinear combined-shift determinant law and doubled cofactor shift grid
    ((∀ x₁ y₁ k₁ x₂ y₂ k₂ : ℕ,
        ((Q₃ * x₁ + P₃ * y₁) + k₁ * (sbar_p + z_q)) * ((Q₂ * x₂ + P₂ * y₂) + k₂ * (wbar_p + v_q)) +
          x₁ * y₂ + k₁ * ((2 * p - 1) * x₂ + (2 * q + 1) * y₂) =
        ((Q₂ * x₁ + P₂ * y₁) + k₁ * (wbar_p + v_q)) * ((Q₃ * x₂ + P₃ * y₂) + k₂ * (sbar_p + z_q)) +
          y₁ * x₂ + k₂ * ((2 * p - 1) * x₁ + (2 * q + 1) * y₁)) ∧
     ((2 * (w_a * b + P₂ * d) + (wbar_p + v_q) = Q₂ * (2 * t_a + 1) + P₂ * (2 * d + 1) ∧
       2 * (s_a * b + P₃ * d) + (sbar_p + z_q) = Q₃ * (2 * t_a + 1) + P₃ * (2 * d + 1)) ∧
      (2 * (wbar_a * b + P₂ * d) = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * d - 1)) + (wbar_p + v_q) ∧
       2 * (sbar_a * b + P₃ * d) = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * d - 1)) + (sbar_p + z_q)) ∧
      (2 * (Q₂ * b + w_c * d) + (wbar_p + v_q) = Q₂ * (2 * b + 1) + P₂ * (2 * u_c + 1) ∧
       2 * (Q₃ * b + s_c * d) + (sbar_p + z_q) = Q₃ * (2 * b + 1) + P₃ * (2 * u_c + 1)) ∧
      (2 * (Q₂ * b + v_c * d) = (Q₂ * (2 * b - 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) ∧
       2 * (Q₃ * b + z_c * d) = (Q₃ * (2 * b - 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q)))) ∧
    -- 2. Complete joint GCD grid with complementary global remainder (wbar_p, sbar_p)
    (Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d)) (Nat.gcd wbar_p sbar_p) =
       Nat.gcd (Nat.gcd (t_a + 2) u_c) (Nat.gcd p (q + 1)) ∧
     Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d)) (Nat.gcd wbar_p sbar_p) =
       Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd p (q + 1)) ∧
     Nat.gcd (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d)) (Nat.gcd wbar_p sbar_p) =
       Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd p (q + 1)) ∧
     Nat.gcd (Nat.gcd (Q₂ * b + w_c * d) (Q₃ * b + s_c * d)) (Nat.gcd wbar_p sbar_p) =
       Nat.gcd (Nat.gcd (b + 1) u_c) (Nat.gcd p (q + 1)) ∧
     Nat.gcd (Nat.gcd (Q₂ * b + v_c * d) (Q₃ * b + z_c * d)) (Nat.gcd wbar_p sbar_p) =
       Nat.gcd (Nat.gcd (b - 1) r_c) (Nat.gcd p (q + 1))) ∧
    -- 3. Complete joint GCD grid with dual global remainder (v_q, z_q)
    (Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d)) (Nat.gcd v_q z_q) =
       Nat.gcd (Nat.gcd t_a (u_c + 2)) (Nat.gcd (p - 1) q) ∧
     Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d)) (Nat.gcd v_q z_q) =
       Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd (p - 1) q) ∧
     Nat.gcd (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d)) (Nat.gcd v_q z_q) =
       Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd (p - 1) q) ∧
     Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d)) (Nat.gcd v_q z_q) =
       Nat.gcd (Nat.gcd t_a (d + 1)) (Nat.gcd (p - 1) q) ∧
     Nat.gcd (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) (Nat.gcd v_q z_q) =
       Nat.gcd (Nat.gcd tbar_a (d - 1)) (Nat.gcd (p - 1) q)) ∧
    -- 4. Complete joint GCD grid and midpoint coprimality with combined global remainder (wbar_p + v_q, sbar_p + z_q)
    ((Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
      Nat.gcd (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
      Nat.Coprime (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q))) ∧
     (Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * d + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
      Nat.gcd (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * d - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
      Nat.gcd (Nat.gcd (Q₂ * b + w_c * d) (Q₃ * b + s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (2 * b + 1) (2 * u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
      Nat.gcd (Nat.gcd (Q₂ * b + v_c * d) (Q₃ * b + z_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (2 * b - 1) (2 * r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have h_bil := universal_bilinear_remainder_shift_determinants_and_complement_switched_grid_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_bil0 : ∀ x₁ y₁ x₂ y₂ : ℕ,
      (Q₃ * x₁ + P₃ * y₁) * (Q₂ * x₂ + P₂ * y₂) + x₁ * y₂ =
      (Q₂ * x₁ + P₂ * y₁) * (Q₃ * x₂ + P₃ * y₂) + y₁ * x₂ := h_bil.1.1
  clear h_bil
  have h_cgr := combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_comb : Nat.gcd (wbar_p + v_q) (sbar_p + z_q) = Nat.gcd (2 * p - 1) (2 * q + 1) :=
    h_cgr.1.2.1
  have h_odd_comb : ¬ 2 ∣ Nat.gcd (wbar_p + v_q) (sbar_p + z_q) := h_cgr.1.2.2
  have h_univ_comb : ∀ x y : ℕ,
      (Q₃ * x + P₃ * y) * (wbar_p + v_q) =
      (Q₂ * x + P₂ * y) * (sbar_p + z_q) + (2 * p - 1) * x + (2 * q + 1) * y := h_cgr.2.1.1
  have h_inv_comb : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * (wbar_p + v_q)) ((Q₃ * x + P₃ * y) + k * (sbar_p + z_q)))
        (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd (2 * p - 1) (2 * q + 1)) := h_cgr.2.2.1.1
  clear h_cgr
  have h_fc := four_corner_remainder_gcd_row_col_synthesis_and_global_shift_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_inv_wbarp : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * wbar_p) ((Q₃ * x + P₃ * y) + k * sbar_p)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd p (q + 1)) := h_fc.1.2.1
  have h_inv_vq : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * v_q) ((Q₃ * x + P₃ * y) + k * z_q)) (Nat.gcd v_q z_q) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd (p - 1) q) := h_fc.1.2.2
  clear h_fc
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq1 : Nat.gcd p (q + 1) = Nat.gcd wbar_p sbar_p := h_sh.1.2.2.1.1
  have h_gcd_p1q : Nat.gcd (p - 1) q = Nat.gcd v_q z_q := h_sh.1.2.2.2.2.2.2.1.1
  clear h_sh
  have h_od := off_diagonal_unimodular_matrix_and_gcd_preservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_v1 : Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d) = Nat.gcd t_a r_c :=
    h_od.2.2.1.2.2.1
  have h_gcd_v2 : Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d) = Nat.gcd tbar_a u_c :=
    h_od.2.2.1.2.2.2.1
  have h_gcd_m : Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d) = Nat.gcd b d :=
    h_od.2.2.1.2.2.2.2
  clear h_od
  have h_cds := complementary_and_dual_shift_grids_and_uncoupled_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_wb_d1_w : (w_a * b + w_c * d) + 2 * wbar_p = Q₂ * (t_a + 2) + P₂ * u_c := h_cds.1.1.1.1
  have h_wb_d1_s : (s_a * b + s_c * d) + 2 * sbar_p = Q₃ * (t_a + 2) + P₃ * u_c := h_cds.1.1.1.2
  have h_wb_a1_w : (w_a * b + P₂ * d) + wbar_p = Q₂ * (t_a + 1) + P₂ * d := h_cds.1.1.2.1.1
  have h_wb_a1_s : (s_a * b + P₃ * d) + sbar_p = Q₃ * (t_a + 1) + P₃ * d := h_cds.1.1.2.1.2
  have h_wb_a2_w : wbar_a * b + P₂ * d = (Q₂ * (tbar_a - 1) + P₂ * d) + wbar_p := h_cds.1.1.2.2.1.1
  have h_wb_a2_s : sbar_a * b + P₃ * d = (Q₃ * (tbar_a - 1) + P₃ * d) + sbar_p := h_cds.1.1.2.2.1.2
  have h_wb_b1_w : (Q₂ * b + w_c * d) + wbar_p = Q₂ * (b + 1) + P₂ * u_c := h_cds.1.1.2.2.2.1.1
  have h_wb_b1_s : (Q₃ * b + s_c * d) + sbar_p = Q₃ * (b + 1) + P₃ * u_c := h_cds.1.1.2.2.2.1.2
  have h_wb_b2_w : Q₂ * b + v_c * d = (Q₂ * (b - 1) + P₂ * r_c) + wbar_p := h_cds.1.1.2.2.2.2.1
  have h_wb_b2_s : Q₃ * b + z_c * d = (Q₃ * (b - 1) + P₃ * r_c) + sbar_p := h_cds.1.1.2.2.2.2.2
  have h_vq_d1_w : (w_a * b + w_c * d) + 2 * v_q = Q₂ * t_a + P₂ * (u_c + 2) := h_cds.1.2.1.1.1
  have h_vq_d1_s : (s_a * b + s_c * d) + 2 * z_q = Q₃ * t_a + P₃ * (u_c + 2) := h_cds.1.2.1.1.2
  have h_vq_a1_w : (w_a * b + P₂ * d) + v_q = Q₂ * t_a + P₂ * (d + 1) := h_cds.1.2.1.2.1.1
  have h_vq_a1_s : (s_a * b + P₃ * d) + z_q = Q₃ * t_a + P₃ * (d + 1) := h_cds.1.2.1.2.1.2
  have h_vq_a2_w : wbar_a * b + P₂ * d = (Q₂ * tbar_a + P₂ * (d - 1)) + v_q := h_cds.1.2.1.2.2.1.1
  have h_vq_a2_s : sbar_a * b + P₃ * d = (Q₃ * tbar_a + P₃ * (d - 1)) + z_q := h_cds.1.2.1.2.2.1.2
  have h_vq_b1_w : (Q₂ * b + w_c * d) + v_q = Q₂ * b + P₂ * (u_c + 1) := h_cds.1.2.1.2.2.2.1.1
  have h_vq_b1_s : (Q₃ * b + s_c * d) + z_q = Q₃ * b + P₃ * (u_c + 1) := h_cds.1.2.1.2.2.2.1.2
  have h_vq_b2_w : Q₂ * b + v_c * d = (Q₂ * b + P₂ * (r_c - 1)) + v_q := h_cds.1.2.1.2.2.2.2.1
  have h_vq_b2_s : Q₃ * b + z_c * d = (Q₃ * b + P₃ * (r_c - 1)) + z_q := h_cds.1.2.1.2.2.2.2.2
  clear h_cds
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_ge : 1 ≤ tbar_a := h_jd.1.1.2.1
  have h_rc_ge : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_2tbar1 : 2 * tbar_a - 1 = (tbar_a - 1) + tbar_a := by omega
  have h_2rc1 : 2 * r_c - 1 = r_c + (r_c - 1) := by omega
  have h_2b1 : 2 * b - 1 = (b - 1) + b := by omega
  have h_2d1 : 2 * d - 1 = d + (d - 1) := by omega
  -- 1. Universal bilinear combined-shift determinant law and doubled cofactor shift grid
  have h_bil_comb : ∀ x₁ y₁ k₁ x₂ y₂ k₂ : ℕ,
      ((Q₃ * x₁ + P₃ * y₁) + k₁ * (sbar_p + z_q)) * ((Q₂ * x₂ + P₂ * y₂) + k₂ * (wbar_p + v_q)) +
        x₁ * y₂ + k₁ * ((2 * p - 1) * x₂ + (2 * q + 1) * y₂) =
      ((Q₂ * x₁ + P₂ * y₁) + k₁ * (wbar_p + v_q)) * ((Q₃ * x₂ + P₃ * y₂) + k₂ * (sbar_p + z_q)) +
        y₁ * x₂ + k₂ * ((2 * p - 1) * x₁ + (2 * q + 1) * y₁) := by
    intro x₁ y₁ k₁ x₂ y₂ k₂
    have h0 := h_bil0 x₁ y₁ x₂ y₂
    have h1 := h_univ_comb x₁ y₁
    have h2 := h_univ_comb x₂ y₂
    calc ((Q₃ * x₁ + P₃ * y₁) + k₁ * (sbar_p + z_q)) * ((Q₂ * x₂ + P₂ * y₂) + k₂ * (wbar_p + v_q)) +
          x₁ * y₂ + k₁ * ((2 * p - 1) * x₂ + (2 * q + 1) * y₂)
        = ((Q₃ * x₁ + P₃ * y₁) * (Q₂ * x₂ + P₂ * y₂) + x₁ * y₂) +
          k₂ * ((Q₃ * x₁ + P₃ * y₁) * (wbar_p + v_q)) +
          k₁ * ((Q₂ * x₂ + P₂ * y₂) * (sbar_p + z_q) + (2 * p - 1) * x₂ + (2 * q + 1) * y₂) +
          k₁ * k₂ * (sbar_p + z_q) * (wbar_p + v_q) := by ring
      _ = ((Q₂ * x₁ + P₂ * y₁) * (Q₃ * x₂ + P₃ * y₂) + y₁ * x₂) +
          k₂ * ((Q₂ * x₁ + P₂ * y₁) * (sbar_p + z_q) + (2 * p - 1) * x₁ + (2 * q + 1) * y₁) +
          k₁ * ((Q₃ * x₂ + P₃ * y₂) * (wbar_p + v_q)) +
          k₁ * k₂ * (sbar_p + z_q) * (wbar_p + v_q) := by rw [h0, h1, ← h2]
      _ = ((Q₂ * x₁ + P₂ * y₁) + k₁ * (wbar_p + v_q)) * ((Q₃ * x₂ + P₃ * y₂) + k₂ * (sbar_p + z_q)) +
          y₁ * x₂ + k₂ * ((2 * p - 1) * x₁ + (2 * q + 1) * y₁) := by ring
  have h_2a1_w : 2 * (w_a * b + P₂ * d) + (wbar_p + v_q) = Q₂ * (2 * t_a + 1) + P₂ * (2 * d + 1) := by
    calc 2 * (w_a * b + P₂ * d) + (wbar_p + v_q)
        = ((w_a * b + P₂ * d) + wbar_p) + ((w_a * b + P₂ * d) + v_q) := by ring
      _ = (Q₂ * (t_a + 1) + P₂ * d) + (Q₂ * t_a + P₂ * (d + 1)) := by rw [h_wb_a1_w, h_vq_a1_w]
      _ = Q₂ * (2 * t_a + 1) + P₂ * (2 * d + 1) := by ring
  have h_2a1_s : 2 * (s_a * b + P₃ * d) + (sbar_p + z_q) = Q₃ * (2 * t_a + 1) + P₃ * (2 * d + 1) := by
    calc 2 * (s_a * b + P₃ * d) + (sbar_p + z_q)
        = ((s_a * b + P₃ * d) + sbar_p) + ((s_a * b + P₃ * d) + z_q) := by ring
      _ = (Q₃ * (t_a + 1) + P₃ * d) + (Q₃ * t_a + P₃ * (d + 1)) := by rw [h_wb_a1_s, h_vq_a1_s]
      _ = Q₃ * (2 * t_a + 1) + P₃ * (2 * d + 1) := by ring
  have h_2a2_w : 2 * (wbar_a * b + P₂ * d) = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * d - 1)) + (wbar_p + v_q) := by
    calc 2 * (wbar_a * b + P₂ * d)
        = (wbar_a * b + P₂ * d) + (wbar_a * b + P₂ * d) := by ring
      _ = ((Q₂ * (tbar_a - 1) + P₂ * d) + wbar_p) + ((Q₂ * tbar_a + P₂ * (d - 1)) + v_q) :=
          congrArg₂ (· + ·) h_wb_a2_w h_vq_a2_w
      _ = (Q₂ * ((tbar_a - 1) + tbar_a) + P₂ * (d + (d - 1))) + (wbar_p + v_q) := by ring
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * d - 1)) + (wbar_p + v_q) := by rw [← h_2tbar1, ← h_2d1]
  have h_2a2_s : 2 * (sbar_a * b + P₃ * d) = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * d - 1)) + (sbar_p + z_q) := by
    calc 2 * (sbar_a * b + P₃ * d)
        = (sbar_a * b + P₃ * d) + (sbar_a * b + P₃ * d) := by ring
      _ = ((Q₃ * (tbar_a - 1) + P₃ * d) + sbar_p) + ((Q₃ * tbar_a + P₃ * (d - 1)) + z_q) :=
          congrArg₂ (· + ·) h_wb_a2_s h_vq_a2_s
      _ = (Q₃ * ((tbar_a - 1) + tbar_a) + P₃ * (d + (d - 1))) + (sbar_p + z_q) := by ring
      _ = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * d - 1)) + (sbar_p + z_q) := by rw [← h_2tbar1, ← h_2d1]
  have h_2b1_w : 2 * (Q₂ * b + w_c * d) + (wbar_p + v_q) = Q₂ * (2 * b + 1) + P₂ * (2 * u_c + 1) := by
    calc 2 * (Q₂ * b + w_c * d) + (wbar_p + v_q)
        = ((Q₂ * b + w_c * d) + wbar_p) + ((Q₂ * b + w_c * d) + v_q) := by ring
      _ = (Q₂ * (b + 1) + P₂ * u_c) + (Q₂ * b + P₂ * (u_c + 1)) := by rw [h_wb_b1_w, h_vq_b1_w]
      _ = Q₂ * (2 * b + 1) + P₂ * (2 * u_c + 1) := by ring
  have h_2b1_s : 2 * (Q₃ * b + s_c * d) + (sbar_p + z_q) = Q₃ * (2 * b + 1) + P₃ * (2 * u_c + 1) := by
    calc 2 * (Q₃ * b + s_c * d) + (sbar_p + z_q)
        = ((Q₃ * b + s_c * d) + sbar_p) + ((Q₃ * b + s_c * d) + z_q) := by ring
      _ = (Q₃ * (b + 1) + P₃ * u_c) + (Q₃ * b + P₃ * (u_c + 1)) := by rw [h_wb_b1_s, h_vq_b1_s]
      _ = Q₃ * (2 * b + 1) + P₃ * (2 * u_c + 1) := by ring
  have h_2b2_w : 2 * (Q₂ * b + v_c * d) = (Q₂ * (2 * b - 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) := by
    calc 2 * (Q₂ * b + v_c * d)
        = (Q₂ * b + v_c * d) + (Q₂ * b + v_c * d) := by ring
      _ = ((Q₂ * (b - 1) + P₂ * r_c) + wbar_p) + ((Q₂ * b + P₂ * (r_c - 1)) + v_q) :=
          congrArg₂ (· + ·) h_wb_b2_w h_vq_b2_w
      _ = (Q₂ * ((b - 1) + b) + P₂ * (r_c + (r_c - 1))) + (wbar_p + v_q) := by ring
      _ = (Q₂ * (2 * b - 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) := by rw [← h_2b1, ← h_2rc1]
  have h_2b2_s : 2 * (Q₃ * b + z_c * d) = (Q₃ * (2 * b - 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q) := by
    calc 2 * (Q₃ * b + z_c * d)
        = (Q₃ * b + z_c * d) + (Q₃ * b + z_c * d) := by ring
      _ = ((Q₃ * (b - 1) + P₃ * r_c) + sbar_p) + ((Q₃ * b + P₃ * (r_c - 1)) + z_q) :=
          congrArg₂ (· + ·) h_wb_b2_s h_vq_b2_s
      _ = (Q₃ * ((b - 1) + b) + P₃ * (r_c + (r_c - 1))) + (sbar_p + z_q) := by ring
      _ = (Q₃ * (2 * b - 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q) := by rw [← h_2b1, ← h_2rc1]
  -- Helper: positive shift invariance for any (w, s)
  have h_shift_pos : ∀ u v w s k : ℕ,
      Nat.gcd (Nat.gcd (u + k * w) (v + k * s)) (Nat.gcd w s) =
      Nat.gcd (Nat.gcd u v) (Nat.gcd w s) := by
    intro u v w s k
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
      · have h1 : Nat.gcd (Nat.gcd (u + k * w) (v + k * s)) (Nat.gcd w s) ∣ u + k * w :=
          dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        have h2 : Nat.gcd (Nat.gcd (u + k * w) (v + k * s)) (Nat.gcd w s) ∣ k * w :=
          dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) k
        exact (Nat.dvd_add_iff_left h2).mpr h1
      · have h1 : Nat.gcd (Nat.gcd (u + k * w) (v + k * s)) (Nat.gcd w s) ∣ v + k * s :=
          dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have h2 : Nat.gcd (Nat.gcd (u + k * w) (v + k * s)) (Nat.gcd w s) ∣ k * s :=
          dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) k
        exact (Nat.dvd_add_iff_left h2).mpr h1
    · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
      · exact dvd_add (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
          (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) k)
      · exact dvd_add (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
          (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) k)
  -- 2. Complete joint GCD grid with complementary global remainder (wbar_p, sbar_p)
  have h_jg_wb_d1 : Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (Nat.gcd (t_a + 2) u_c) (Nat.gcd p (q + 1)) := by
    have h1 := (h_shift_pos (w_a * b + w_c * d) (s_a * b + s_c * d) wbar_p sbar_p 2).symm
    rw [h_wb_d1_w, h_wb_d1_s] at h1
    have h2 := h_inv_wbarp (t_a + 2) u_c 0
    rw [zero_mul, add_zero, zero_mul, add_zero] at h2
    exact h1.trans h2
  have h_jg_wb_v1 : Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd p (q + 1)) := by
    rw [h_gcd_v1, ← h_gcd_pq1]
  have h_jg_wb_v2 : Nat.gcd (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd p (q + 1)) := by
    rw [h_gcd_v2, ← h_gcd_pq1]
  have h_jg_wb_b1 : Nat.gcd (Nat.gcd (Q₂ * b + w_c * d) (Q₃ * b + s_c * d)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (Nat.gcd (b + 1) u_c) (Nat.gcd p (q + 1)) := by
    have h1 := (h_shift_pos (Q₂ * b + w_c * d) (Q₃ * b + s_c * d) wbar_p sbar_p 1).symm
    rw [one_mul, one_mul, h_wb_b1_w, h_wb_b1_s] at h1
    have h2 := h_inv_wbarp (b + 1) u_c 0
    rw [zero_mul, add_zero, zero_mul, add_zero] at h2
    exact h1.trans h2
  have h_jg_wb_b2 : Nat.gcd (Nat.gcd (Q₂ * b + v_c * d) (Q₃ * b + z_c * d)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (Nat.gcd (b - 1) r_c) (Nat.gcd p (q + 1)) := by
    have h := h_inv_wbarp (b - 1) r_c 1
    rw [one_mul, one_mul, ← h_wb_b2_w, ← h_wb_b2_s] at h
    exact h
  -- 3. Complete joint GCD grid with dual global remainder (v_q, z_q)
  have h_jg_vq_d1 : Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d)) (Nat.gcd v_q z_q) =
      Nat.gcd (Nat.gcd t_a (u_c + 2)) (Nat.gcd (p - 1) q) := by
    have h1 := (h_shift_pos (w_a * b + w_c * d) (s_a * b + s_c * d) v_q z_q 2).symm
    rw [h_vq_d1_w, h_vq_d1_s] at h1
    have h2 := h_inv_vq t_a (u_c + 2) 0
    rw [zero_mul, add_zero, zero_mul, add_zero] at h2
    exact h1.trans h2
  have h_jg_vq_v1 : Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d)) (Nat.gcd v_q z_q) =
      Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd (p - 1) q) := by
    rw [h_gcd_v1, ← h_gcd_p1q]
  have h_jg_vq_v2 : Nat.gcd (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d)) (Nat.gcd v_q z_q) =
      Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd (p - 1) q) := by
    rw [h_gcd_v2, ← h_gcd_p1q]
  have h_jg_vq_a1 : Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d)) (Nat.gcd v_q z_q) =
      Nat.gcd (Nat.gcd t_a (d + 1)) (Nat.gcd (p - 1) q) := by
    have h1 := (h_shift_pos (w_a * b + P₂ * d) (s_a * b + P₃ * d) v_q z_q 1).symm
    rw [one_mul, one_mul, h_vq_a1_w, h_vq_a1_s] at h1
    have h2 := h_inv_vq t_a (d + 1) 0
    rw [zero_mul, add_zero, zero_mul, add_zero] at h2
    exact h1.trans h2
  have h_jg_vq_a2 : Nat.gcd (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) (Nat.gcd v_q z_q) =
      Nat.gcd (Nat.gcd tbar_a (d - 1)) (Nat.gcd (p - 1) q) := by
    have h := h_inv_vq tbar_a (d - 1) 1
    rw [one_mul, one_mul, ← h_vq_a2_w, ← h_vq_a2_s] at h
    exact h
  -- 4. Complete joint GCD grid and midpoint coprimality with combined global remainder (wbar_p + v_q, sbar_p + z_q)
  have h_jg_c_v1 : Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [h_gcd_v1, h_gcd_comb]
  have h_jg_c_v2 : Nat.gcd (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [h_gcd_v2, h_gcd_comb]
  have h_el := combined_global_remainder_eleven_vector_grid_and_coprime_quartet_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cop_14 : Nat.Coprime (Nat.gcd w_p s_p) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) :=
    h_el.1.1.2.2
  clear h_el
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq : Nat.gcd p q = Nat.gcd w_p s_p := h_col.1.1.1
  clear h_col
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have h_bd_dvd_pq : Nat.gcd b d ∣ Nat.gcd w_p s_p := by
    rw [← h_gcd_pq]
    exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left b d) hb_dvd_p)
      (dvd_trans (Nat.gcd_dvd_right b d) hd_dvd_q)
  have h_cop_m_comb : Nat.Coprime (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    rw [h_gcd_m]
    exact h_cop_14.coprime_dvd_left h_bd_dvd_pq
  have h_cop_2_comb : Nat.Coprime 2 (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h_odd_comb
  have h_gcd_two_mul : ∀ u v : ℕ,
      Nat.gcd (Nat.gcd (2 * u) (2 * v)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd u v) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    intro u v
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have h_dvd_2 : Nat.gcd (Nat.gcd (2 * u) (2 * v)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
          2 * Nat.gcd u v := by
        rw [← Nat.gcd_mul_left]
        exact Nat.gcd_dvd_left _ _
      have h_cop_g : Nat.Coprime (Nat.gcd (Nat.gcd (2 * u) (2 * v)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q))) 2 :=
        h_cop_2_comb.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      exact h_cop_g.dvd_of_dvd_mul_left h_dvd_2
    · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
      · exact dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) 2
      · exact dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) 2
  have h_jg_c_a1 : Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * d + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [← h_gcd_two_mul (w_a * b + P₂ * d) (s_a * b + P₃ * d)]
    have h1 := (h_shift_pos (2 * (w_a * b + P₂ * d)) (2 * (s_a * b + P₃ * d)) (wbar_p + v_q) (sbar_p + z_q) 1).symm
    rw [one_mul, one_mul, h_2a1_w, h_2a1_s] at h1
    have h2 := h_inv_comb (2 * t_a + 1) (2 * d + 1) 0
    rw [zero_mul, add_zero, zero_mul, add_zero] at h2
    exact h1.trans h2
  have h_jg_c_a2 : Nat.gcd (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * d - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [← h_gcd_two_mul (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)]
    have h := h_inv_comb (2 * tbar_a - 1) (2 * d - 1) 1
    rw [one_mul, one_mul, ← h_2a2_w, ← h_2a2_s] at h
    exact h
  have h_jg_c_b1 : Nat.gcd (Nat.gcd (Q₂ * b + w_c * d) (Q₃ * b + s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd (2 * b + 1) (2 * u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [← h_gcd_two_mul (Q₂ * b + w_c * d) (Q₃ * b + s_c * d)]
    have h1 := (h_shift_pos (2 * (Q₂ * b + w_c * d)) (2 * (Q₃ * b + s_c * d)) (wbar_p + v_q) (sbar_p + z_q) 1).symm
    rw [one_mul, one_mul, h_2b1_w, h_2b1_s] at h1
    have h2 := h_inv_comb (2 * b + 1) (2 * u_c + 1) 0
    rw [zero_mul, add_zero, zero_mul, add_zero] at h2
    exact h1.trans h2
  have h_jg_c_b2 : Nat.gcd (Nat.gcd (Q₂ * b + v_c * d) (Q₃ * b + z_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd (2 * b - 1) (2 * r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [← h_gcd_two_mul (Q₂ * b + v_c * d) (Q₃ * b + z_c * d)]
    have h := h_inv_comb (2 * b - 1) (2 * r_c - 1) 1
    rw [one_mul, one_mul, ← h_2b2_w, ← h_2b2_s] at h
    exact h
  exact ⟨⟨h_bil_comb,
          ⟨h_2a1_w, h_2a1_s⟩,
          ⟨h_2a2_w, h_2a2_s⟩,
          ⟨h_2b1_w, h_2b1_s⟩,
          ⟨h_2b2_w, h_2b2_s⟩⟩,
    ⟨h_jg_wb_d1, h_jg_wb_v1, h_jg_wb_v2, h_jg_wb_b1, h_jg_wb_b2⟩,
    ⟨h_jg_vq_d1, h_jg_vq_v1, h_jg_vq_v2, h_jg_vq_a1, h_jg_vq_a2⟩,
    ⟨⟨h_jg_c_v1, h_jg_c_v2, h_cop_m_comb⟩,
     ⟨h_jg_c_a1, h_jg_c_a2, h_jg_c_b1, h_jg_c_b2⟩⟩⟩

/-- **Doubled-and-Shifted $2 \times 2$ Remainder Lattice and Triple Pairwise-Coprime Factorizations of $b$ and $d$ (Theorem 262)**:
Under the hypotheses of `universal_bilinear_combined_shift_and_joint_gcd_grids_of_lt_Q₃`:
1. **Doubled Remainder-Quotient GCD Bridges for $(2 t_a + 1,\; 2 \bar{t}_a - 1)$ and $(2 r_c - 1,\; 2 u_c + 1)$**:
   $$\begin{aligned}
   (2 t_a + 1) + (2 \bar{t}_a - 1) &= 2 b, &
   2 b q_a + (2 t_a + 1) &= 2 q + 1, \\
   (2 r_c - 1) + (2 u_c + 1) &= 2 d, &
   2 d k_c + (2 r_c - 1) &= 2 p - 1, \\
   \operatorname{gcd}(2 t_a + 1,\; 2 \bar{t}_a - 1) &= \operatorname{gcd}(b,\; 2 q + 1), &
   \operatorname{gcd}(b,\; 2 t_a + 1) &= \operatorname{gcd}(b,\; 2 q + 1), &
   \operatorname{gcd}(b,\; 2 \bar{t}_a - 1) &= \operatorname{gcd}(b,\; 2 q + 1), \\
   \operatorname{gcd}(2 r_c - 1,\; 2 u_c + 1) &= \operatorname{gcd}(d,\; 2 p - 1), &
   \operatorname{gcd}(d,\; 2 r_c - 1) &= \operatorname{gcd}(d,\; 2 p - 1), &
   \operatorname{gcd}(d,\; 2 u_c + 1) &= \operatorname{gcd}(d,\; 2 p - 1).
   \end{aligned}$$
2. **Triple Pairwise-Coprime Remainder-GCD Factorizations of $b$ and $d$**:
   - The three primal remainder GCDs $g_{b,1} = \operatorname{gcd}(t_a, \bar{t}_a) = \operatorname{gcd}(b, q)$, $g_{b,2} = \operatorname{gcd}(t_a + 1, \bar{t}_a - 1) = \operatorname{gcd}(b, q + 1)$, and $g_{b,3} = \operatorname{gcd}(2 t_a + 1, 2 \bar{t}_a - 1) = \operatorname{gcd}(b, 2 q + 1)$ are pairwise coprime and satisfy $g_{b,1} g_{b,2} g_{b,3} \mid b$.
   - The three dual remainder GCDs $g_{d,1} = \operatorname{gcd}(r_c, u_c) = \operatorname{gcd}(d, p)$, $g_{d,2} = \operatorname{gcd}(r_c - 1, u_c + 1) = \operatorname{gcd}(d, p - 1)$, and $g_{d,3} = \operatorname{gcd}(2 r_c - 1, 2 u_c + 1) = \operatorname{gcd}(d, 2 p - 1)$ are pairwise coprime and satisfy $g_{d,1} g_{d,2} g_{d,3} \mid d$.
3. **Doubled-and-Shifted $2 \times 2$ Remainder Lattice $\begin{pmatrix} R_1'' & V_1'' \\ V_2'' & R_2'' \end{pmatrix} = \begin{pmatrix} L(2 t_a + 1, 2 u_c + 1) & L(2 t_a + 1, 2 r_c - 1) \\ L(2 \bar{t}_a - 1, 2 u_c + 1) & L(2 \bar{t}_a - 1, 2 r_c - 1) \end{pmatrix}$**:
   Row GCDs, column GCDs, universal cross-coprimality $\operatorname{Coprime}(\operatorname{gcd}(2 t_a + 1, 2 \bar{t}_a - 1),\; \operatorname{gcd}(2 r_c - 1, 2 u_c + 1))$ ($\operatorname{Coprime}(\operatorname{gcd}(b, 2 q + 1),\; \operatorname{gcd}(d, 2 p - 1))$), and total 4-corner GCD equal to $1$.
4. **Single-Domain Scaled Cofactor Shifts and Unconditional Coprimality with $(\bar{w}_p + v_q,\; \bar{s}_p + z_q)$**:
   $$\begin{aligned}
   2(w_a b) + (\bar{w}_p + v_q) &= Q_2(2 t_a + 1) + P_2, &
   2(s_a b) + (\bar{s}_p + z_q) &= Q_3(2 t_a + 1) + P_3, \\
   2(\bar{w}_a b) + P_2 &= Q_2(2 \bar{t}_a - 1) + (\bar{w}_p + v_q), &
   2(\bar{s}_a b) + P_3 &= Q_3(2 \bar{t}_a - 1) + (\bar{s}_p + z_q), \\
   2(w_c d) + (\bar{w}_p + v_q) &= Q_2 + P_2(2 u_c + 1), &
   2(s_c d) + (\bar{s}_p + z_q) &= Q_3 + P_3(2 u_c + 1), \\
   2(v_c d) + Q_2 &= P_2(2 r_c - 1) + (\bar{w}_p + v_q), &
   2(z_c d) + Q_3 &= P_3(2 r_c - 1) + (\bar{s}_p + z_q),
   \end{aligned}$$
   giving unconditional coprimality of all four single-domain scaled cofactor vectors $(w_a b, s_a b)$, $(\bar{w}_a b, \bar{s}_a b)$, $(w_c d, s_c d)$, $(v_c d, z_c d)$ with $(\bar{w}_p + v_q,\; \bar{s}_p + z_q)$. -/
theorem doubly_shifted_remainder_lattice_and_triple_coprime_factorization_of_lt_Q₃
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
    -- 1. Doubled remainder-quotient GCD bridges for (2*t_a + 1, 2*tbar_a - 1) and (2*r_c - 1, 2*u_c + 1)
    (((2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b ∧
      2 * b * q_a + (2 * t_a + 1) = 2 * q + 1 ∧
      (2 * r_c - 1) + (2 * u_c + 1) = 2 * d ∧
      2 * d * k_c + (2 * r_c - 1) = 2 * p - 1) ∧
     (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) = Nat.gcd b (2 * q + 1) ∧
      Nat.gcd b (2 * t_a + 1) = Nat.gcd b (2 * q + 1) ∧
      Nat.gcd b (2 * tbar_a - 1) = Nat.gcd b (2 * q + 1)) ∧
     (Nat.gcd (2 * r_c - 1) (2 * u_c + 1) = Nat.gcd d (2 * p - 1) ∧
      Nat.gcd d (2 * r_c - 1) = Nat.gcd d (2 * p - 1) ∧
      Nat.gcd d (2 * u_c + 1) = Nat.gcd d (2 * p - 1))) ∧
    -- 2. Triple pairwise-coprime remainder-GCD factorizations of b and d
    (((Nat.Coprime (Nat.gcd t_a tbar_a) (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) ∧
       Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1))) ∧
      Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (tbar_a - 1) * Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) ∣ b) ∧
     ((Nat.Coprime (Nat.gcd r_c u_c) (Nat.gcd (2 * r_c - 1) (2 * u_c + 1)) ∧
       Nat.Coprime (Nat.gcd (r_c - 1) (u_c + 1)) (Nat.gcd (2 * r_c - 1) (2 * u_c + 1))) ∧
      Nat.gcd r_c u_c * Nat.gcd (r_c - 1) (u_c + 1) * Nat.gcd (2 * r_c - 1) (2 * u_c + 1) ∣ d)) ∧
    -- 3. Doubled-and-shifted 2×2 remainder lattice row/col GCDs and universal total coprimality
    (((Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) =
         Nat.gcd (2 * t_a + 1) (2 * u_c + 1) ∧
       Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) =
         Nat.gcd (2 * tbar_a - 1) (2 * r_c - 1) ∧
       Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) =
         Nat.gcd (2 * t_a + 1) (2 * r_c - 1) ∧
       Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) =
         Nat.gcd (2 * tbar_a - 1) (2 * u_c + 1)) ∧
      (Nat.gcd (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)))
         (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1))) =
         Nat.gcd (2 * t_a + 1) (Nat.gcd d (2 * p - 1)) ∧
       Nat.gcd (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)))
         (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1))) =
         Nat.gcd (2 * tbar_a - 1) (Nat.gcd d (2 * p - 1)) ∧
       Nat.gcd (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)))
         (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1))) =
         Nat.gcd (Nat.gcd b (2 * q + 1)) (2 * u_c + 1) ∧
       Nat.gcd (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)))
         (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1))) =
         Nat.gcd (Nat.gcd b (2 * q + 1)) (2 * r_c - 1))) ∧
     (Nat.Coprime (Nat.gcd b (2 * q + 1)) (Nat.gcd d (2 * p - 1)) ∧
      Nat.Coprime (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) (Nat.gcd (2 * r_c - 1) (2 * u_c + 1)) ∧
      Nat.gcd (Nat.gcd (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)))
        (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1))))
        (Nat.gcd (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)))
        (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)))) = 1)) ∧
    -- 4. Single-domain scaled cofactor shifts and unconditional coprimality with (wbar_p + v_q, sbar_p + z_q)
    (((2 * (w_a * b) + (wbar_p + v_q) = Q₂ * (2 * t_a + 1) + P₂ ∧
       2 * (s_a * b) + (sbar_p + z_q) = Q₃ * (2 * t_a + 1) + P₃) ∧
      (2 * (wbar_a * b) + P₂ = Q₂ * (2 * tbar_a - 1) + (wbar_p + v_q) ∧
       2 * (sbar_a * b) + P₃ = Q₃ * (2 * tbar_a - 1) + (sbar_p + z_q)) ∧
      (2 * (w_c * d) + (wbar_p + v_q) = Q₂ + P₂ * (2 * u_c + 1) ∧
       2 * (s_c * d) + (sbar_p + z_q) = Q₃ + P₃ * (2 * u_c + 1)) ∧
      (2 * (v_c * d) + Q₂ = P₂ * (2 * r_c - 1) + (wbar_p + v_q) ∧
       2 * (z_c * d) + Q₃ = P₃ * (2 * r_c - 1) + (sbar_p + z_q))) ∧
     (Nat.Coprime (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
      Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
      Nat.Coprime (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
      Nat.Coprime (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by nlinarith [h_det3, Nat.mul_pos hQ₃ hP₂]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
  have h2p_pos : 1 ≤ 2 * p := le_trans hp_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h2p1 : 2 * p - 1 + 1 = 2 * p := Nat.sub_add_cancel h2p_pos
  have h_wp_wbar : w_p + wbar_p = Q₂ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₂).le
  have h_sp_sbar : s_p + sbar_p = Q₃ := Nat.add_sub_of_le (Nat.mod_lt _ hQ₃).le
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_bqa_ta : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  have h_wab0 : w_a * b = Q₂ * t_a + w_p := h_pr.1.2.1.1
  have h_sab0 : s_a * b = Q₃ * t_a + s_p := h_pr.1.2.1.2
  clear h_pr
  have h_uc_r := unimodular_cofactor_remainder_vectors_and_cross_determinant_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_w : w_a * b + v_q = Q₂ * t_a + P₂ := h_uc_r.1.1.1
  have h_u1_s : s_a * b + z_q = Q₃ * t_a + P₃ := h_uc_r.1.1.2
  have h_u2_w : w_c * d + wbar_p = Q₂ + P₂ * u_c := h_uc_r.2.1.1.1.trans (add_comm _ _)
  have h_u2_s : s_c * d + sbar_p = Q₃ + P₃ * u_c := h_uc_r.2.1.1.2.trans (add_comm _ _)
  clear h_uc_r
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_jd.1.1.1
  have h_tbar_ge : 1 ≤ tbar_a := h_jd.1.1.2.1
  have h_rc_uc : r_c + u_c = d := h_jd.1.2.1
  have h_rc_ge : 1 ≤ r_c := h_jd.1.2.2.1
  have h_dkc_rc : d * k_c + r_c = p := h_jd.1.2.2.2.2
  clear h_jd
  have h_2tbar_pos : 1 ≤ 2 * tbar_a := le_trans h_tbar_ge (Nat.le_mul_of_pos_left _ (by decide))
  have h_2tbar1_p1 : 2 * tbar_a - 1 + 1 = 2 * tbar_a := Nat.sub_add_cancel h_2tbar_pos
  have h_2rc_pos : 1 ≤ 2 * r_c := le_trans h_rc_ge (Nat.le_mul_of_pos_left _ (by decide))
  have h_2rc1_p1 : 2 * r_c - 1 + 1 = 2 * r_c := Nat.sub_add_cancel h_2rc_pos
  have h_fc := four_corner_remainder_gcd_row_col_synthesis_and_global_shift_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_ta_tbar : Nat.gcd t_a tbar_a = Nat.gcd b q := h_fc.2.1.1.1
  have h_gcd_rc_uc : Nat.gcd r_c u_c = Nat.gcd d p := h_fc.2.1.2.1.1
  clear h_fc
  have h_cds := complementary_and_dual_shift_grids_and_uncoupled_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_ta1_tbar1 : Nat.gcd (t_a + 1) (tbar_a - 1) = Nat.gcd b (q + 1) := h_cds.2.1.1.1
  have h_gcd_rc1_uc1 : Nat.gcd (r_c - 1) (u_c + 1) = Nat.gcd d (p - 1) := h_cds.2.1.2.1.1
  have h_dvd_b_12 : Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (tbar_a - 1) ∣ b := h_cds.2.1.2.2.1.2
  have h_dvd_d_12 : Nat.gcd r_c u_c * Nat.gcd (r_c - 1) (u_c + 1) ∣ d := h_cds.2.1.2.2.2.2
  clear h_cds
  have h_cgr := combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_comb : Nat.gcd (wbar_p + v_q) (sbar_p + z_q) = Nat.gcd (2 * p - 1) (2 * q + 1) :=
    h_cgr.1.2.1
  have h_odd_comb : ¬ 2 ∣ Nat.gcd (wbar_p + v_q) (sbar_p + z_q) := h_cgr.1.2.2
  have h_inv_comb : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * (wbar_p + v_q)) ((Q₃ * x + P₃ * y) + k * (sbar_p + z_q)))
        (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd (2 * p - 1) (2 * q + 1)) := h_cgr.2.2.1.1
  clear h_cgr
  have h_sl2_Q : ∀ u v : ℕ, (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := by
    intro u v
    calc (Q₃ * u + P₃ * v) * Q₂ = Q₂ * Q₃ * u + (P₃ * Q₂) * v := by ring
    _ = Q₂ * Q₃ * u + (Q₃ * P₂ + 1) * v := by rw [h_det3]
    _ = (Q₂ * u + P₂ * v) * Q₃ + v := by ring
  have h_sl2_P : ∀ u v : ℕ, (Q₃ * u + P₃ * v) * P₂ + u = (Q₂ * u + P₂ * v) * P₃ := by
    intro u v
    calc (Q₃ * u + P₃ * v) * P₂ + u = (Q₃ * P₂ + 1) * u + P₂ * P₃ * v := by ring
    _ = (P₃ * Q₂) * u + P₂ * P₃ * v := by rw [← h_det3]
    _ = (Q₂ * u + P₂ * v) * P₃ := by ring
  have h_univ_gcd : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ ?_
      · have hd1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₃ * u + P₃ * v) * P₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) P₂
        have hd2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₂ * u + P₂ * v) * P₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) P₃
        exact (Nat.dvd_add_right hd1).mp ((h_sl2_P u v).symm ▸ hd2)
      · have hd1 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₂ * u + P₂ * v) * Q₃ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) Q₃
        have hd2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ (Q₃ * u + P₃ * v) * Q₂ :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) Q₂
        exact (Nat.dvd_add_right hd1).mp (h_sl2_Q u v ▸ hd2)
    · refine Nat.dvd_gcd ?_ ?_
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₂)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₂)
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₃)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₃)
  have h_cop_2_odd : ∀ n : ℕ, Nat.Coprime 2 (2 * n + 1) := by
    intro n
    refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h2 => ?_)
    have h2_1 : 2 ∣ 1 := (Nat.dvd_add_right (dvd_mul_right 2 n)).mp h2
    exact absurd (Nat.le_of_dvd (by decide) h2_1) (by decide)
  -- 1. Doubled remainder-quotient GCD bridges
  have h_2ta_2tbar : (2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b := by
    calc (2 * t_a + 1) + (2 * tbar_a - 1)
        = 2 * t_a + (2 * tbar_a - 1 + 1) := by ring
      _ = 2 * t_a + 2 * tbar_a := by rw [h_2tbar1_p1]
      _ = 2 * (t_a + tbar_a) := by ring
      _ = 2 * b := by rw [h_ta_tbar]
  have h_2bqa_2ta : 2 * b * q_a + (2 * t_a + 1) = 2 * q + 1 := by
    calc 2 * b * q_a + (2 * t_a + 1)
        = 2 * (b * q_a + t_a) + 1 := by ring
      _ = 2 * q + 1 := by rw [h_bqa_ta]
  have h_2rc_2uc : (2 * r_c - 1) + (2 * u_c + 1) = 2 * d := by
    calc (2 * r_c - 1) + (2 * u_c + 1)
        = (2 * r_c - 1 + 1) + 2 * u_c := by ring
      _ = 2 * r_c + 2 * u_c := by rw [h_2rc1_p1]
      _ = 2 * (r_c + u_c) := by ring
      _ = 2 * d := by rw [h_rc_uc]
  have h_2dkc_2rc : 2 * d * k_c + (2 * r_c - 1) = 2 * p - 1 := by
    apply Nat.add_right_cancel (m := 1)
    calc 2 * d * k_c + (2 * r_c - 1) + 1
        = 2 * d * k_c + (2 * r_c - 1 + 1) := by ring
      _ = 2 * d * k_c + 2 * r_c := by rw [h_2rc1_p1]
      _ = 2 * (d * k_c + r_c) := by ring
      _ = 2 * p := by rw [h_dkc_rc]
      _ = (2 * p - 1) + 1 := h2p1.symm
  have h_gcd_b_2ta1 : Nat.gcd b (2 * t_a + 1) = Nat.gcd b (2 * q + 1) := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      rw [← h_2bqa_2ta]
      have hd1 : Nat.gcd b (2 * t_a + 1) ∣ 2 * b * q_a := by
        rw [show 2 * b * q_a = b * (2 * q_a) by ring]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) (2 * q_a)
      exact dvd_add hd1 (Nat.gcd_dvd_right _ _)
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      have hd1 : Nat.gcd b (2 * q + 1) ∣ 2 * b * q_a := by
        rw [show 2 * b * q_a = b * (2 * q_a) by ring]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) (2 * q_a)
      have hd2 : Nat.gcd b (2 * q + 1) ∣ 2 * b * q_a + (2 * t_a + 1) :=
        h_2bqa_2ta.symm ▸ Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_right hd1).mp hd2
  have h_gcd_2ta1_2tbar1 : Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) = Nat.gcd b (2 * q + 1) := by
    rw [← h_gcd_b_2ta1]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left _ _)
      have hd_2b : Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) ∣ 2 * b := by
        rw [← h_2ta_2tbar]
        exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have h_cop : Nat.Coprime (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) 2 :=
        (h_cop_2_odd t_a).symm.coprime_dvd_left (Nat.gcd_dvd_left _ _)
      exact h_cop.dvd_of_dvd_mul_left hd_2b
    · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_
      have hd1 : Nat.gcd b (2 * t_a + 1) ∣ 2 * t_a + 1 := Nat.gcd_dvd_right _ _
      have hd2 : Nat.gcd b (2 * t_a + 1) ∣ (2 * t_a + 1) + (2 * tbar_a - 1) := by
        rw [h_2ta_2tbar]
        exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
      exact (Nat.dvd_add_right hd1).mp hd2
  have h_gcd_b_2tbar1 : Nat.gcd b (2 * tbar_a - 1) = Nat.gcd b (2 * q + 1) := by
    rw [← h_gcd_2ta1_2tbar1]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hd1 : Nat.gcd b (2 * tbar_a - 1) ∣ 2 * tbar_a - 1 := Nat.gcd_dvd_right _ _
      have hd2 : Nat.gcd b (2 * tbar_a - 1) ∣ (2 * t_a + 1) + (2 * tbar_a - 1) := by
        rw [h_2ta_2tbar]
        exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
      exact (Nat.dvd_add_left hd1).mp hd2
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      rw [h_gcd_2ta1_2tbar1]
      exact Nat.gcd_dvd_left _ _
  have h_gcd_d_2rc1 : Nat.gcd d (2 * r_c - 1) = Nat.gcd d (2 * p - 1) := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      rw [← h_2dkc_2rc]
      have hd1 : Nat.gcd d (2 * r_c - 1) ∣ 2 * d * k_c := by
        rw [show 2 * d * k_c = d * (2 * k_c) by ring]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) (2 * k_c)
      exact dvd_add hd1 (Nat.gcd_dvd_right _ _)
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      have hd1 : Nat.gcd d (2 * p - 1) ∣ 2 * d * k_c := by
        rw [show 2 * d * k_c = d * (2 * k_c) by ring]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) (2 * k_c)
      have hd2 : Nat.gcd d (2 * p - 1) ∣ 2 * d * k_c + (2 * r_c - 1) :=
        h_2dkc_2rc.symm ▸ Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_right hd1).mp hd2
  have h_gcd_2rc1_2uc1 : Nat.gcd (2 * r_c - 1) (2 * u_c + 1) = Nat.gcd d (2 * p - 1) := by
    rw [← h_gcd_d_2rc1]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left _ _)
      have hd_2d : Nat.gcd (2 * r_c - 1) (2 * u_c + 1) ∣ 2 * d := by
        rw [← h_2rc_2uc]
        exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have h_cop : Nat.Coprime (Nat.gcd (2 * r_c - 1) (2 * u_c + 1)) 2 :=
        (h_cop_2_odd u_c).symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      exact h_cop.dvd_of_dvd_mul_left hd_2d
    · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_
      have hd1 : Nat.gcd d (2 * r_c - 1) ∣ 2 * r_c - 1 := Nat.gcd_dvd_right _ _
      have hd2 : Nat.gcd d (2 * r_c - 1) ∣ (2 * r_c - 1) + (2 * u_c + 1) := by
        rw [h_2rc_2uc]
        exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
      exact (Nat.dvd_add_right hd1).mp hd2
  have h_gcd_d_2uc1 : Nat.gcd d (2 * u_c + 1) = Nat.gcd d (2 * p - 1) := by
    rw [← h_gcd_2rc1_2uc1]
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hd1 : Nat.gcd d (2 * u_c + 1) ∣ 2 * u_c + 1 := Nat.gcd_dvd_right _ _
      have hd2 : Nat.gcd d (2 * u_c + 1) ∣ (2 * r_c - 1) + (2 * u_c + 1) := by
        rw [h_2rc_2uc]
        exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
      exact (Nat.dvd_add_left hd1).mp hd2
    · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      rw [h_gcd_2rc1_2uc1]
      exact Nat.gcd_dvd_left _ _
  -- 2. Triple pairwise-coprime remainder-GCD factorizations of b and d
  have h_cop_q_2q1 : Nat.Coprime q (2 * q + 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hd1 : Nat.gcd q (2 * q + 1) ∣ 2 * q :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
    have hd2 : Nat.gcd q (2 * q + 1) ∣ 2 * q + 1 := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right hd1).mp hd2
  have h_cop_q1_2q1 : Nat.Coprime (q + 1) (2 * q + 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hd1 : Nat.gcd (q + 1) (2 * q + 1) ∣ 2 * q + 1 := Nat.gcd_dvd_right _ _
    have hd2 : Nat.gcd (q + 1) (2 * q + 1) ∣ (2 * q + 1) + 1 := by
      rw [show (2 * q + 1) + 1 = 2 * (q + 1) by ring]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
    exact (Nat.dvd_add_right hd1).mp hd2
  have h_cop_p_2p1 : Nat.Coprime p (2 * p - 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hd1 : Nat.gcd p (2 * p - 1) ∣ 2 * p - 1 := Nat.gcd_dvd_right _ _
    have hd2 : Nat.gcd p (2 * p - 1) ∣ (2 * p - 1) + 1 := by
      rw [h2p1]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
    exact (Nat.dvd_add_right hd1).mp hd2
  have h_cop_p1_2p1 : Nat.Coprime (p - 1) (2 * p - 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h_eq : 2 * (p - 1) + 1 = 2 * p - 1 := by
      apply Nat.add_right_cancel (m := 1)
      calc (2 * (p - 1) + 1) + 1 = 2 * (p - 1 + 1) := by ring
        _ = 2 * p := by rw [hp1]
        _ = (2 * p - 1) + 1 := h2p1.symm
    have hd1 : Nat.gcd (p - 1) (2 * p - 1) ∣ 2 * (p - 1) :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
    have hd2 : Nat.gcd (p - 1) (2 * p - 1) ∣ 2 * (p - 1) + 1 :=
      h_eq.symm ▸ Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right hd1).mp hd2
  have h_cop_b13 : Nat.Coprime (Nat.gcd t_a tbar_a) (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) := by
    rw [h_gcd_ta_tbar, h_gcd_2ta1_2tbar1]
    exact (h_cop_q_2q1.coprime_dvd_left (Nat.gcd_dvd_right b q)).coprime_dvd_right
      (Nat.gcd_dvd_right b (2 * q + 1))
  have h_cop_b23 : Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) := by
    rw [h_gcd_ta1_tbar1, h_gcd_2ta1_2tbar1]
    exact (h_cop_q1_2q1.coprime_dvd_left (Nat.gcd_dvd_right b (q + 1))).coprime_dvd_right
      (Nat.gcd_dvd_right b (2 * q + 1))
  have h_dvd_b_123 :
      Nat.gcd t_a tbar_a * Nat.gcd (t_a + 1) (tbar_a - 1) * Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) ∣ b := by
    have h_dvd3 : Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) ∣ b := by
      rw [h_gcd_2ta1_2tbar1]; exact Nat.gcd_dvd_left _ _
    exact (Nat.Coprime.mul_left h_cop_b13 h_cop_b23).mul_dvd_of_dvd_of_dvd h_dvd_b_12 h_dvd3
  have h_cop_d13 : Nat.Coprime (Nat.gcd r_c u_c) (Nat.gcd (2 * r_c - 1) (2 * u_c + 1)) := by
    rw [h_gcd_rc_uc, h_gcd_2rc1_2uc1]
    exact (h_cop_p_2p1.coprime_dvd_left (Nat.gcd_dvd_right d p)).coprime_dvd_right
      (Nat.gcd_dvd_right d (2 * p - 1))
  have h_cop_d23 : Nat.Coprime (Nat.gcd (r_c - 1) (u_c + 1)) (Nat.gcd (2 * r_c - 1) (2 * u_c + 1)) := by
    rw [h_gcd_rc1_uc1, h_gcd_2rc1_2uc1]
    exact (h_cop_p1_2p1.coprime_dvd_left (Nat.gcd_dvd_right d (p - 1))).coprime_dvd_right
      (Nat.gcd_dvd_right d (2 * p - 1))
  have h_dvd_d_123 :
      Nat.gcd r_c u_c * Nat.gcd (r_c - 1) (u_c + 1) * Nat.gcd (2 * r_c - 1) (2 * u_c + 1) ∣ d := by
    have h_dvd3 : Nat.gcd (2 * r_c - 1) (2 * u_c + 1) ∣ d := by
      rw [h_gcd_2rc1_2uc1]; exact Nat.gcd_dvd_left _ _
    exact (Nat.Coprime.mul_left h_cop_d13 h_cop_d23).mul_dvd_of_dvd_of_dvd h_dvd_d_12 h_dvd3
  -- 3. Doubled-and-shifted 2×2 remainder lattice row/col GCDs and universal total coprimality
  have h_gcd_r1pp : Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) =
      Nat.gcd (2 * t_a + 1) (2 * u_c + 1) := h_univ_gcd (2 * t_a + 1) (2 * u_c + 1)
  have h_gcd_r2pp : Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) =
      Nat.gcd (2 * tbar_a - 1) (2 * r_c - 1) := h_univ_gcd (2 * tbar_a - 1) (2 * r_c - 1)
  have h_gcd_v1pp : Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) =
      Nat.gcd (2 * t_a + 1) (2 * r_c - 1) := h_univ_gcd (2 * t_a + 1) (2 * r_c - 1)
  have h_gcd_v2pp : Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) =
      Nat.gcd (2 * tbar_a - 1) (2 * u_c + 1) := h_univ_gcd (2 * tbar_a - 1) (2 * u_c + 1)
  have h_drow1 : Nat.gcd (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)))
      (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1))) =
      Nat.gcd (2 * t_a + 1) (Nat.gcd d (2 * p - 1)) := by
    rw [h_gcd_r1pp, h_gcd_v1pp, ← h_gcd_2rc1_2uc1]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
  have h_drow2 : Nat.gcd (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)))
      (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1))) =
      Nat.gcd (2 * tbar_a - 1) (Nat.gcd d (2 * p - 1)) := by
    rw [h_gcd_r2pp, h_gcd_v2pp, ← h_gcd_2rc1_2uc1]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
  have h_dcol1 : Nat.gcd (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)))
      (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1))) =
      Nat.gcd (Nat.gcd b (2 * q + 1)) (2 * u_c + 1) := by
    rw [h_gcd_r1pp, h_gcd_v2pp, ← h_gcd_2ta1_2tbar1]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))
  have h_dcol2 : Nat.gcd (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)))
      (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1))) =
      Nat.gcd (Nat.gcd b (2 * q + 1)) (2 * r_c - 1) := by
    rw [h_gcd_v1pp, h_gcd_r2pp, ← h_gcd_2ta1_2tbar1]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have h_cop_b2q1_d2p1 : Nat.Coprime (Nat.gcd b (2 * q + 1)) (Nat.gcd d (2 * p - 1)) := by
    have h_cop_b_2p1 : Nat.Coprime b (2 * p - 1) := h_cop_p_2p1.coprime_dvd_left hb_dvd_p
    exact (h_cop_b_2p1.coprime_dvd_left (Nat.gcd_dvd_left b (2 * q + 1))).coprime_dvd_right
      (Nat.gcd_dvd_right d (2 * p - 1))
  have h_cop_d_tot : Nat.Coprime (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) (Nat.gcd (2 * r_c - 1) (2 * u_c + 1)) := by
    rw [h_gcd_2ta1_2tbar1, h_gcd_2rc1_2uc1]
    exact h_cop_b2q1_d2p1
  have h_dtot_gcd :
      Nat.gcd (Nat.gcd (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)))
        (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1))))
        (Nat.gcd (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)))
        (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)))) = 1 := by
    rw [h_drow1, h_drow2]
    have h_eq : Nat.gcd (Nat.gcd (2 * t_a + 1) (Nat.gcd d (2 * p - 1)))
        (Nat.gcd (2 * tbar_a - 1) (Nat.gcd d (2 * p - 1))) =
        Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) (Nat.gcd d (2 * p - 1)) := by
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
      · exact Nat.dvd_gcd
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))
    rw [h_eq, h_gcd_2ta1_2tbar1]
    exact h_cop_b2q1_d2p1
  -- 4. Single-domain scaled cofactor shifts and unconditional coprimality with (wbar_p + v_q, sbar_p + z_q)
  have h_wab_wb : (w_a * b) + wbar_p = Q₂ * (t_a + 1) := by
    calc (w_a * b) + wbar_p = (Q₂ * t_a + w_p) + wbar_p := by rw [h_wab0]
    _ = Q₂ * t_a + (w_p + wbar_p) := by ring
    _ = Q₂ * t_a + Q₂ := by rw [h_wp_wbar]
    _ = Q₂ * (t_a + 1) := by ring
  have h_sab_wb : (s_a * b) + sbar_p = Q₃ * (t_a + 1) := by
    calc (s_a * b) + sbar_p = (Q₃ * t_a + s_p) + sbar_p := by rw [h_sab0]
    _ = Q₃ * t_a + (s_p + sbar_p) := by ring
    _ = Q₃ * t_a + Q₃ := by rw [h_sp_sbar]
    _ = Q₃ * (t_a + 1) := by ring
  have h_2wab_c : 2 * (w_a * b) + (wbar_p + v_q) = Q₂ * (2 * t_a + 1) + P₂ := by
    calc 2 * (w_a * b) + (wbar_p + v_q)
        = ((w_a * b) + wbar_p) + (w_a * b + v_q) := by ring
      _ = Q₂ * (t_a + 1) + (Q₂ * t_a + P₂) := by rw [h_wab_wb, h_u1_w]
      _ = Q₂ * (2 * t_a + 1) + P₂ := by ring
  have h_2sab_c : 2 * (s_a * b) + (sbar_p + z_q) = Q₃ * (2 * t_a + 1) + P₃ := by
    calc 2 * (s_a * b) + (sbar_p + z_q)
        = ((s_a * b) + sbar_p) + (s_a * b + z_q) := by ring
      _ = Q₃ * (t_a + 1) + (Q₃ * t_a + P₃) := by rw [h_sab_wb, h_u1_s]
      _ = Q₃ * (2 * t_a + 1) + P₃ := by ring
  have h_wp_vq : w_p + v_q = P₂ := by
    apply Nat.add_left_cancel (n := Q₂ * t_a)
    calc Q₂ * t_a + (w_p + v_q) = (Q₂ * t_a + w_p) + v_q := by ring
      _ = w_a * b + v_q := by rw [← h_wab0]
      _ = Q₂ * t_a + P₂ := h_u1_w
  have h_sp_zq : s_p + z_q = P₃ := by
    apply Nat.add_left_cancel (n := Q₃ * t_a)
    calc Q₃ * t_a + (s_p + z_q) = (Q₃ * t_a + s_p) + z_q := by ring
      _ = s_a * b + z_q := by rw [← h_sab0]
      _ = Q₃ * t_a + P₃ := h_u1_s
  have h_wcd_vq : (w_c * d) + v_q = P₂ * (u_c + 1) := by
    apply Nat.add_right_cancel (m := wbar_p)
    calc ((w_c * d) + v_q) + wbar_p = (w_c * d + wbar_p) + v_q := by ring
      _ = (Q₂ + P₂ * u_c) + v_q := by rw [h_u2_w]
      _ = (w_p + wbar_p + P₂ * u_c) + v_q := by rw [← h_wp_wbar]
      _ = P₂ * u_c + (w_p + v_q) + wbar_p := by ring
      _ = P₂ * (u_c + 1) + wbar_p := by rw [h_wp_vq]; ring
  have h_scd_vq : (s_c * d) + z_q = P₃ * (u_c + 1) := by
    apply Nat.add_right_cancel (m := sbar_p)
    calc ((s_c * d) + z_q) + sbar_p = (s_c * d + sbar_p) + z_q := by ring
      _ = (Q₃ + P₃ * u_c) + z_q := by rw [h_u2_s]
      _ = (s_p + sbar_p + P₃ * u_c) + z_q := by rw [← h_sp_sbar]
      _ = P₃ * u_c + (s_p + z_q) + sbar_p := by ring
      _ = P₃ * (u_c + 1) + sbar_p := by rw [h_sp_zq]; ring
  have h_2wcd_c : 2 * (w_c * d) + (wbar_p + v_q) = Q₂ + P₂ * (2 * u_c + 1) := by
    calc 2 * (w_c * d) + (wbar_p + v_q)
        = (w_c * d + wbar_p) + ((w_c * d) + v_q) := by ring
      _ = (Q₂ + P₂ * u_c) + P₂ * (u_c + 1) := by rw [h_u2_w, h_wcd_vq]
      _ = Q₂ + P₂ * (2 * u_c + 1) := by ring
  have h_2scd_c : 2 * (s_c * d) + (sbar_p + z_q) = Q₃ + P₃ * (2 * u_c + 1) := by
    calc 2 * (s_c * d) + (sbar_p + z_q)
        = (s_c * d + sbar_p) + ((s_c * d) + z_q) := by ring
      _ = (Q₃ + P₃ * u_c) + P₃ * (u_c + 1) := by rw [h_u2_s, h_scd_vq]
      _ = Q₃ + P₃ * (2 * u_c + 1) := by ring
  have h_ubc := universal_bilinear_combined_shift_and_joint_gcd_grids_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_2a2_w : 2 * (wbar_a * b + P₂ * d) = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * d - 1)) + (wbar_p + v_q) :=
    h_ubc.1.2.2.1.1
  have h_2a2_s : 2 * (sbar_a * b + P₃ * d) = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * d - 1)) + (sbar_p + z_q) :=
    h_ubc.1.2.2.1.2
  have h_2b2_w : 2 * (Q₂ * b + v_c * d) = (Q₂ * (2 * b - 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) :=
    h_ubc.1.2.2.2.2.1
  have h_2b2_s : 2 * (Q₃ * b + z_c * d) = (Q₃ * (2 * b - 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q) :=
    h_ubc.1.2.2.2.2.2
  clear h_ubc
  have h2b_pos : 1 ≤ 2 * b := le_trans hb_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h2b1_p1 : 2 * b - 1 + 1 = 2 * b := Nat.sub_add_cancel h2b_pos
  have h2d_pos : 1 ≤ 2 * d := le_trans hd_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h2d1_p1 : 2 * d - 1 + 1 = 2 * d := Nat.sub_add_cancel h2d_pos
  have h_2wbara_c : 2 * (wbar_a * b) + P₂ = Q₂ * (2 * tbar_a - 1) + (wbar_p + v_q) := by
    apply Nat.add_right_cancel (m := P₂ * (2 * d - 1))
    calc (2 * (wbar_a * b) + P₂) + P₂ * (2 * d - 1)
        = 2 * (wbar_a * b) + P₂ * (2 * d - 1 + 1) := by ring
      _ = 2 * (wbar_a * b + P₂ * d) := by rw [h2d1_p1]; ring
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * d - 1)) + (wbar_p + v_q) := h_2a2_w
      _ = (Q₂ * (2 * tbar_a - 1) + (wbar_p + v_q)) + P₂ * (2 * d - 1) := by ring
  have h_2sbara_c : 2 * (sbar_a * b) + P₃ = Q₃ * (2 * tbar_a - 1) + (sbar_p + z_q) := by
    apply Nat.add_right_cancel (m := P₃ * (2 * d - 1))
    calc (2 * (sbar_a * b) + P₃) + P₃ * (2 * d - 1)
        = 2 * (sbar_a * b) + P₃ * (2 * d - 1 + 1) := by ring
      _ = 2 * (sbar_a * b + P₃ * d) := by rw [h2d1_p1]; ring
      _ = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * d - 1)) + (sbar_p + z_q) := h_2a2_s
      _ = (Q₃ * (2 * tbar_a - 1) + (sbar_p + z_q)) + P₃ * (2 * d - 1) := by ring
  have h_2vcd_c : 2 * (v_c * d) + Q₂ = P₂ * (2 * r_c - 1) + (wbar_p + v_q) := by
    apply Nat.add_right_cancel (m := Q₂ * (2 * b - 1))
    calc (2 * (v_c * d) + Q₂) + Q₂ * (2 * b - 1)
        = 2 * (v_c * d) + Q₂ * (2 * b - 1 + 1) := by ring
      _ = 2 * (Q₂ * b + v_c * d) := by rw [h2b1_p1]; ring
      _ = (Q₂ * (2 * b - 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) := h_2b2_w
      _ = (P₂ * (2 * r_c - 1) + (wbar_p + v_q)) + Q₂ * (2 * b - 1) := by ring
  have h_2zcd_c : 2 * (z_c * d) + Q₃ = P₃ * (2 * r_c - 1) + (sbar_p + z_q) := by
    apply Nat.add_right_cancel (m := Q₃ * (2 * b - 1))
    calc (2 * (z_c * d) + Q₃) + Q₃ * (2 * b - 1)
        = 2 * (z_c * d) + Q₃ * (2 * b - 1 + 1) := by ring
      _ = 2 * (Q₃ * b + z_c * d) := by rw [h2b1_p1]; ring
      _ = (Q₃ * (2 * b - 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q) := h_2b2_s
      _ = (P₃ * (2 * r_c - 1) + (sbar_p + z_q)) + Q₃ * (2 * b - 1) := by ring
  have h_cop_wab_c : Nat.Coprime (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hd_w : Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        Q₂ * (2 * t_a + 1) + P₂ * 1 := by
      rw [mul_one, ← h_2wab_c]
      exact dvd_add
        (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) 2)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hd_s : Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        Q₃ * (2 * t_a + 1) + P₃ * 1 := by
      rw [mul_one, ← h_2sab_c]
      exact dvd_add
        (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) 2)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have h_gcd1 := h_univ_gcd (2 * t_a + 1) 1
    rw [Nat.gcd_one_right] at h_gcd1
    exact h_gcd1 ▸ Nat.dvd_gcd hd_w hd_s
  have h_cop_wbara_c : Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h_det_id : (2 * (sbar_a * b) * Q₂ + (wbar_p + v_q) * Q₃) + 1 =
        2 * (wbar_a * b) * Q₃ + (sbar_p + z_q) * Q₂ := by
      apply Nat.add_left_cancel (n := Q₂ * Q₃ * (2 * tbar_a - 1) + Q₃ * P₂)
      calc (Q₂ * Q₃ * (2 * tbar_a - 1) + Q₃ * P₂) + ((2 * (sbar_a * b) * Q₂ + (wbar_p + v_q) * Q₃) + 1)
          = Q₂ * Q₃ * (2 * tbar_a - 1) + (Q₃ * P₂ + 1) + 2 * (sbar_a * b) * Q₂ + (wbar_p + v_q) * Q₃ := by ring
        _ = Q₂ * Q₃ * (2 * tbar_a - 1) + (P₃ * Q₂) + 2 * (sbar_a * b) * Q₂ + (wbar_p + v_q) * Q₃ := by rw [← h_det3]
        _ = (Q₂ * (2 * tbar_a - 1) + (wbar_p + v_q)) * Q₃ + (2 * (sbar_a * b) + P₃) * Q₂ := by ring
        _ = (2 * (wbar_a * b) + P₂) * Q₃ + (Q₃ * (2 * tbar_a - 1) + (sbar_p + z_q)) * Q₂ := by
            rw [← h_2wbara_c, h_2sbara_c]
        _ = (Q₂ * Q₃ * (2 * tbar_a - 1) + Q₃ * P₂) + (2 * (wbar_a * b) * Q₃ + (sbar_p + z_q) * Q₂) := by ring
    have hd_lhs : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        2 * (sbar_a * b) * Q₂ + (wbar_p + v_q) * Q₃ := by
      refine dvd_add ?_ ?_
      · rw [show 2 * (sbar_a * b) * Q₂ = (sbar_a * b) * (2 * Q₂) by ring]
        exact dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (2 * Q₂)
      · exact dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) Q₃
    have hd_rhs : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        2 * (wbar_a * b) * Q₃ + (sbar_p + z_q) * Q₂ := by
      refine dvd_add ?_ ?_
      · rw [show 2 * (wbar_a * b) * Q₃ = (wbar_a * b) * (2 * Q₃) by ring]
        exact dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (2 * Q₃)
      · exact dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) Q₂
    exact (Nat.dvd_add_right hd_lhs).mp (h_det_id.symm ▸ hd_rhs)
  have h_cop_wcd_c : Nat.Coprime (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hd_w : Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        Q₂ * 1 + P₂ * (2 * u_c + 1) := by
      rw [mul_one, ← h_2wcd_c]
      exact dvd_add
        (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) 2)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hd_s : Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        Q₃ * 1 + P₃ * (2 * u_c + 1) := by
      rw [mul_one, ← h_2scd_c]
      exact dvd_add
        (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) 2)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have h_gcd1 := h_univ_gcd 1 (2 * u_c + 1)
    rw [Nat.gcd_one_left] at h_gcd1
    exact h_gcd1 ▸ Nat.dvd_gcd hd_w hd_s
  have h_cop_vcd_c : Nat.Coprime (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h_det_id : (2 * (v_c * d) * P₃ + (sbar_p + z_q) * P₂) + 1 =
        2 * (z_c * d) * P₂ + (wbar_p + v_q) * P₃ := by
      apply Nat.add_left_cancel (n := P₂ * P₃ * (2 * r_c - 1) + Q₃ * P₂)
      calc (P₂ * P₃ * (2 * r_c - 1) + Q₃ * P₂) + ((2 * (v_c * d) * P₃ + (sbar_p + z_q) * P₂) + 1)
          = P₂ * P₃ * (2 * r_c - 1) + (Q₃ * P₂ + 1) + 2 * (v_c * d) * P₃ + (sbar_p + z_q) * P₂ := by ring
        _ = P₂ * P₃ * (2 * r_c - 1) + (P₃ * Q₂) + 2 * (v_c * d) * P₃ + (sbar_p + z_q) * P₂ := by rw [← h_det3]
        _ = (2 * (v_c * d) + Q₂) * P₃ + (P₃ * (2 * r_c - 1) + (sbar_p + z_q)) * P₂ := by ring
        _ = (P₂ * (2 * r_c - 1) + (wbar_p + v_q)) * P₃ + (2 * (z_c * d) + Q₃) * P₂ := by
            rw [h_2vcd_c, ← h_2zcd_c]
        _ = (P₂ * P₃ * (2 * r_c - 1) + Q₃ * P₂) + (2 * (z_c * d) * P₂ + (wbar_p + v_q) * P₃) := by ring
    have hd_lhs : Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        2 * (v_c * d) * P₃ + (sbar_p + z_q) * P₂ := by
      refine dvd_add ?_ ?_
      · rw [show 2 * (v_c * d) * P₃ = (v_c * d) * (2 * P₃) by ring]
        exact dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (2 * P₃)
      · exact dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) P₂
    have hd_rhs : Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        2 * (z_c * d) * P₂ + (wbar_p + v_q) * P₃ := by
      refine dvd_add ?_ ?_
      · rw [show 2 * (z_c * d) * P₂ = (z_c * d) * (2 * P₂) by ring]
        exact dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (2 * P₂)
      · exact dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) P₃
    exact (Nat.dvd_add_right hd_lhs).mp (h_det_id.symm ▸ hd_rhs)
  exact ⟨⟨⟨h_2ta_2tbar, h_2bqa_2ta, h_2rc_2uc, h_2dkc_2rc⟩,
          ⟨h_gcd_2ta1_2tbar1, h_gcd_b_2ta1, h_gcd_b_2tbar1⟩,
          ⟨h_gcd_2rc1_2uc1, h_gcd_d_2rc1, h_gcd_d_2uc1⟩⟩,
    ⟨⟨⟨h_cop_b13, h_cop_b23⟩, h_dvd_b_123⟩,
     ⟨⟨h_cop_d13, h_cop_d23⟩, h_dvd_d_123⟩⟩,
    ⟨⟨⟨h_gcd_r1pp, h_gcd_r2pp, h_gcd_v1pp, h_gcd_v2pp⟩,
      ⟨h_drow1, h_drow2, h_dcol1, h_dcol2⟩⟩,
     ⟨h_cop_b2q1_d2p1, h_cop_d_tot, h_dtot_gcd⟩⟩,
    ⟨⟨⟨h_2wab_c, h_2sab_c⟩,
      ⟨h_2wbara_c, h_2sbara_c⟩,
      ⟨h_2wcd_c, h_2scd_c⟩,
      ⟨h_2vcd_c, h_2zcd_c⟩⟩,
     ⟨h_cop_wab_c, h_cop_wbara_c, h_cop_wcd_c, h_cop_vcd_c⟩⟩⟩

/-- **Doubled-and-Shifted Lattice Decompositions, Cross-Determinants, and Doubly-Uncoupled Sum Coprimality (Theorem 263)**:
Under the hypotheses of `doubly_shifted_remainder_lattice_and_triple_coprime_factorization_of_lt_Q₃`:
1. **Decompositions, Off-Diagonal Shift Bridges, and Midpoint Sum Conservation of $\begin{pmatrix} R_1'' & V_1'' \\ V_2'' & R_2'' \end{pmatrix}$**:
   $$\begin{aligned}
   R_1 + R_1' &= R_1'', & R_2 + R_2' &= R_2'', \\
   V_1'' + (P_2, P_3) &= 2 V_1 + (Q_2, Q_3), & V_2'' + (Q_2, Q_3) &= 2 V_2 + (P_2, P_3), \\
   R_1'' + R_2'' &= 2 M, & V_1'' + V_2'' &= 2 M.
   \end{aligned}$$
2. **Diagonal Shift Bridges for $2 D_1$ and $2 D_2$ via $R_1''$ and $R_2''$**:
   $$\begin{aligned}
   2(w_a b + w_c d) + (\bar{w}_p + v_q) &= (Q_2(2 t_a + 1) + P_2(2 u_c + 1)) + 2 w_p, \\
   2(s_a b + s_c d) + (\bar{s}_p + z_q) &= (Q_3(2 t_a + 1) + P_3(2 u_c + 1)) + 2 s_p, \\
   2(\bar{w}_a b + v_c d) + 2 w_p &= (Q_2(2 \bar{t}_a - 1) + P_2(2 r_c - 1)) + (\bar{w}_p + v_q), \\
   2(\bar{s}_a b + z_c d) + 2 s_p &= (Q_3(2 \bar{t}_a - 1) + P_3(2 r_c - 1)) + (\bar{s}_p + z_q).
   \end{aligned}$$
3. **Cross-Determinants and Collinearity Equivalences of the Doubled-and-Shifted Lattice $\begin{pmatrix} R_1'' & V_1'' \\ V_2'' & R_2'' \end{pmatrix}$**:
   $$\begin{aligned}
   \det(R_2'', R_1'') + (2 t_a + 1)(2 r_c - 1) &= (2 \bar{t}_a - 1)(2 u_c + 1), \\
   \det(V_2'', V_1'') + (2 t_a + 1)(2 u_c + 1) &= (2 \bar{t}_a - 1)(2 r_c - 1),
   \end{aligned}$$
   together with $(2 t_a + 1)(2 r_c - 1) = (2 \bar{t}_a - 1)(2 u_c + 1) \iff b(2 r_c - 1) = d(2 \bar{t}_a - 1) \iff d(2 t_a + 1) = b(2 u_c + 1)$.
4. **Universal Coprimality and Joint GCDs of the Doubly-Uncoupled Sum Vectors $S_A = A_1 + A_2 = L(b, 2 d)$ and $S_B = B_1 + B_2 = L(2 b, d)$**:
   $$\begin{aligned}
   \operatorname{gcd}(\operatorname{gcd}(S_A),\; \operatorname{gcd}(w_p, s_p)) &= \operatorname{gcd}(b,\; \operatorname{gcd}(2 d, q)), &
   \operatorname{gcd}(\operatorname{gcd}(S_B),\; \operatorname{gcd}(w_p, s_p)) &= \operatorname{gcd}(\operatorname{gcd}(2 b, p),\; d), \\
   \operatorname{Coprime}(\operatorname{gcd}(S_B),\; \operatorname{gcd}(\bar{w}_p, \bar{s}_p)), & &
   \operatorname{Coprime}(\operatorname{gcd}(S_A),\; \operatorname{gcd}(v_q, z_q)), \\
   \operatorname{Coprime}(\operatorname{gcd}(S_A),\; \operatorname{gcd}(\bar{w}_p + v_q, \bar{s}_p + z_q)), & &
   \operatorname{Coprime}(\operatorname{gcd}(S_B),\; \operatorname{gcd}(\bar{w}_p + v_q, \bar{s}_p + z_q)).
   \end{aligned}$$ -/
theorem doubly_shifted_lattice_determinants_and_doubly_uncoupled_coprimality_of_lt_Q₃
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
    -- 1. Decompositions, off-diagonal shift bridges, and midpoint sum conservation of (R₁'', V₁''; V₂'', R₂'')
    ((((Q₂ * t_a + P₂ * u_c) + (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) = Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1) ∧
       (Q₃ * t_a + P₃ * u_c) + (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) = Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) ∧
      ((Q₂ * tbar_a + P₂ * r_c) + (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) = Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1) ∧
       (Q₃ * tbar_a + P₃ * r_c) + (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) = Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1))) ∧
     (((Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + P₂ = 2 * (w_a * b + v_c * d) + Q₂ ∧
       (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + P₃ = 2 * (s_a * b + z_c * d) + Q₃) ∧
      ((Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + Q₂ = 2 * (wbar_a * b + w_c * d) + P₂ ∧
       (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + Q₃ = 2 * (sbar_a * b + s_c * d) + P₃)) ∧
     ((Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) =
        2 * (Q₂ * b + P₂ * d) ∧
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) =
        2 * (Q₃ * b + P₃ * d) ∧
      (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) =
        2 * (Q₂ * b + P₂ * d) ∧
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) =
        2 * (Q₃ * b + P₃ * d))) ∧
    -- 2. Diagonal shift bridges for 2*D₁ and 2*D₂ via R₁'' and R₂''
    ((2 * (w_a * b + w_c * d) + (wbar_p + v_q) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + 2 * w_p ∧
      2 * (s_a * b + s_c * d) + (sbar_p + z_q) = (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + 2 * s_p) ∧
     (2 * (wbar_a * b + v_c * d) + 2 * w_p = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) ∧
      2 * (sbar_a * b + z_c * d) + 2 * s_p = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q))) ∧
    -- 3. Cross-determinants and collinearity equivalences of the doubled-and-shifted lattice
    (((Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) +
        (2 * t_a + 1) * (2 * r_c - 1) =
        (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) +
        (2 * tbar_a - 1) * (2 * u_c + 1) ∧
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) +
        (2 * t_a + 1) * (2 * u_c + 1) =
        (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) +
        (2 * tbar_a - 1) * (2 * r_c - 1)) ∧
     (2 * b * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * u_c + 1) =
        2 * d * (2 * tbar_a - 1) + (2 * t_a + 1) * (2 * r_c - 1) ∧
      2 * d * (2 * t_a + 1) + (2 * tbar_a - 1) * (2 * u_c + 1) =
        2 * b * (2 * u_c + 1) + (2 * t_a + 1) * (2 * r_c - 1)) ∧
     (((Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) =
         (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) ↔
       (2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1)) ∧
      ((2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔
       b * (2 * r_c - 1) = d * (2 * tbar_a - 1)) ∧
      ((2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔
       d * (2 * t_a + 1) = b * (2 * u_c + 1)))) ∧
    -- 4. Universal coprimality and joint GCDs of the doubly-uncoupled sum vectors S_A and S_B
    ((Nat.gcd (Nat.gcd (Q₂ * b + 2 * P₂ * d) (Q₃ * b + 2 * P₃ * d)) (Nat.gcd w_p s_p) =
        Nat.gcd b (Nat.gcd (2 * d) q) ∧
      Nat.gcd (Nat.gcd (2 * Q₂ * b + P₂ * d) (2 * Q₃ * b + P₃ * d)) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd (2 * b) p) d) ∧
     (Nat.Coprime (Nat.gcd (2 * Q₂ * b + P₂ * d) (2 * Q₃ * b + P₃ * d)) (Nat.gcd wbar_p sbar_p) ∧
      Nat.Coprime (Nat.gcd (Q₂ * b + 2 * P₂ * d) (Q₃ * b + 2 * P₃ * d)) (Nat.gcd v_q z_q)) ∧
     (Nat.Coprime (Nat.gcd (Q₂ * b + 2 * P₂ * d) (Q₃ * b + 2 * P₃ * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
      Nat.Coprime (Nat.gcd (2 * Q₂ * b + P₂ * d) (2 * Q₃ * b + P₃ * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
  have h2p_pos : 1 ≤ 2 * p := le_trans hp_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h2p1 : 2 * p - 1 + 1 = 2 * p := Nat.sub_add_cancel h2p_pos
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_jd.1.1.1
  have h_tbar_ge : 1 ≤ tbar_a := h_jd.1.1.2.1
  have h_rc_uc : r_c + u_c = d := h_jd.1.2.1
  have h_rc_ge : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_tbar1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel h_tbar_ge
  have h_rc1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel h_rc_ge
  have h_2tbar_pos : 1 ≤ 2 * tbar_a := le_trans h_tbar_ge (Nat.le_mul_of_pos_left _ (by decide))
  have h_2tbar1_p1 : 2 * tbar_a - 1 + 1 = 2 * tbar_a := Nat.sub_add_cancel h_2tbar_pos
  have h_2rc_pos : 1 ≤ 2 * r_c := le_trans h_rc_ge (Nat.le_mul_of_pos_left _ (by decide))
  have h_2rc1_p1 : 2 * r_c - 1 + 1 = 2 * r_c := Nat.sub_add_cancel h_2rc_pos
  have h_ds := doubly_shifted_remainder_lattice_and_triple_coprime_factorization_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_2ta_2tbar : (2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b := h_ds.1.1.1
  have h_2rc_2uc : (2 * r_c - 1) + (2 * u_c + 1) = 2 * d := h_ds.1.1.2.2.1
  clear h_ds
  have h_od := off_diagonal_unimodular_matrix_and_gcd_preservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_v1_w : w_a * b + v_c * d = Q₂ * t_a + P₂ * r_c := h_od.1.1.1
  have h_v1_s : s_a * b + z_c * d = Q₃ * t_a + P₃ * r_c := h_od.1.1.2
  have h_v2_w : wbar_a * b + w_c * d = Q₂ * tbar_a + P₂ * u_c := h_od.1.2.1
  have h_v2_s : sbar_a * b + s_c * d = Q₃ * tbar_a + P₃ * u_c := h_od.1.2.2
  clear h_od
  have h_cs := complement_switched_remainder_vectors_and_four_gcd_lattice_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_d1_w : w_a * b + w_c * d = (Q₂ * t_a + P₂ * u_c) + 2 * w_p := h_cs.1.1.1.1
  have h_d1_s : s_a * b + s_c * d = (Q₃ * t_a + P₃ * u_c) + 2 * s_p := h_cs.1.1.1.2
  have h_d2_w : (wbar_a * b + v_c * d) + 2 * w_p = Q₂ * tbar_a + P₂ * r_c := h_cs.1.1.2.1
  have h_d2_s : (sbar_a * b + z_c * d) + 2 * s_p = Q₃ * tbar_a + P₃ * r_c := h_cs.1.1.2.2
  clear h_cs
  have h_cds := complementary_and_dual_shift_grids_and_uncoupled_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_comb_d1_w : (w_a * b + w_c * d) + (wbar_p + v_q) = Q₂ * (t_a + 1) + P₂ * (u_c + 1) :=
    h_cds.1.2.2.1.1
  have h_comb_d1_s : (s_a * b + s_c * d) + (sbar_p + z_q) = Q₃ * (t_a + 1) + P₃ * (u_c + 1) :=
    h_cds.1.2.2.1.2
  have h_comb_d2_w : wbar_a * b + v_c * d = (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + (wbar_p + v_q) :=
    h_cds.1.2.2.2.1.1
  have h_comb_d2_s : sbar_a * b + z_c * d = (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + (sbar_p + z_q) :=
    h_cds.1.2.2.2.1.2
  clear h_cds
  have h_bil := universal_bilinear_remainder_shift_determinants_and_complement_switched_grid_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_bil0 : ∀ x₁ y₁ x₂ y₂ : ℕ,
      (Q₃ * x₁ + P₃ * y₁) * (Q₂ * x₂ + P₂ * y₂) + x₁ * y₂ =
      (Q₂ * x₁ + P₂ * y₁) * (Q₃ * x₂ + P₃ * y₂) + y₁ * x₂ := h_bil.1.1
  clear h_bil
  -- 1. Decompositions, off-diagonal shift bridges, and midpoint sum conservation
  have h_r1_r1p_w : (Q₂ * t_a + P₂ * u_c) + (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) =
      Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1) := by ring
  have h_r1_r1p_s : (Q₃ * t_a + P₃ * u_c) + (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) =
      Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1) := by ring
  have h_2tbar1_eq : tbar_a + (tbar_a - 1) = 2 * tbar_a - 1 := by
    apply Nat.add_right_cancel (m := 1)
    calc (tbar_a + (tbar_a - 1)) + 1 = tbar_a + (tbar_a - 1 + 1) := by ring
      _ = 2 * tbar_a := by rw [h_tbar1]; ring
      _ = (2 * tbar_a - 1) + 1 := h_2tbar1_p1.symm
  have h_2rc1_eq : r_c + (r_c - 1) = 2 * r_c - 1 := by
    apply Nat.add_right_cancel (m := 1)
    calc (r_c + (r_c - 1)) + 1 = r_c + (r_c - 1 + 1) := by ring
      _ = 2 * r_c := by rw [h_rc1]; ring
      _ = (2 * r_c - 1) + 1 := h_2rc1_p1.symm
  have h_r2_r2p_w : (Q₂ * tbar_a + P₂ * r_c) + (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) =
      Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1) := by
    calc (Q₂ * tbar_a + P₂ * r_c) + (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1))
        = Q₂ * (tbar_a + (tbar_a - 1)) + P₂ * (r_c + (r_c - 1)) := by ring
      _ = Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1) := by rw [h_2tbar1_eq, h_2rc1_eq]
  have h_r2_r2p_s : (Q₃ * tbar_a + P₃ * r_c) + (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) =
      Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1) := by
    calc (Q₃ * tbar_a + P₃ * r_c) + (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1))
        = Q₃ * (tbar_a + (tbar_a - 1)) + P₃ * (r_c + (r_c - 1)) := by ring
      _ = Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1) := by rw [h_2tbar1_eq, h_2rc1_eq]
  have h_v1pp_sh_w : (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + P₂ = 2 * (w_a * b + v_c * d) + Q₂ := by
    calc (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + P₂
        = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1 + 1) := by ring
      _ = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c) := by rw [h_2rc1_p1]
      _ = 2 * (Q₂ * t_a + P₂ * r_c) + Q₂ := by ring
      _ = 2 * (w_a * b + v_c * d) + Q₂ := by rw [← h_v1_w]
  have h_v1pp_sh_s : (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + P₃ = 2 * (s_a * b + z_c * d) + Q₃ := by
    calc (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + P₃
        = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1 + 1) := by ring
      _ = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c) := by rw [h_2rc1_p1]
      _ = 2 * (Q₃ * t_a + P₃ * r_c) + Q₃ := by ring
      _ = 2 * (s_a * b + z_c * d) + Q₃ := by rw [← h_v1_s]
  have h_v2pp_sh_w : (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + Q₂ = 2 * (wbar_a * b + w_c * d) + P₂ := by
    calc (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + Q₂
        = Q₂ * (2 * tbar_a - 1 + 1) + P₂ * (2 * u_c + 1) := by ring
      _ = Q₂ * (2 * tbar_a) + P₂ * (2 * u_c + 1) := by rw [h_2tbar1_p1]
      _ = 2 * (Q₂ * tbar_a + P₂ * u_c) + P₂ := by ring
      _ = 2 * (wbar_a * b + w_c * d) + P₂ := by rw [← h_v2_w]
  have h_v2pp_sh_s : (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + Q₃ = 2 * (sbar_a * b + s_c * d) + P₃ := by
    calc (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + Q₃
        = Q₃ * (2 * tbar_a - 1 + 1) + P₃ * (2 * u_c + 1) := by ring
      _ = Q₃ * (2 * tbar_a) + P₃ * (2 * u_c + 1) := by rw [h_2tbar1_p1]
      _ = 2 * (Q₃ * tbar_a + P₃ * u_c) + P₃ := by ring
      _ = 2 * (sbar_a * b + s_c * d) + P₃ := by rw [← h_v2_s]
  have h_r1pp_r2pp_w : (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) =
      2 * (Q₂ * b + P₂ * d) := by
    calc (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1))
        = Q₂ * ((2 * t_a + 1) + (2 * tbar_a - 1)) + P₂ * ((2 * r_c - 1) + (2 * u_c + 1)) := by ring
      _ = Q₂ * (2 * b) + P₂ * (2 * d) := by rw [h_2ta_2tbar, h_2rc_2uc]
      _ = 2 * (Q₂ * b + P₂ * d) := by ring
  have h_r1pp_r2pp_s : (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) =
      2 * (Q₃ * b + P₃ * d) := by
    calc (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1))
        = Q₃ * ((2 * t_a + 1) + (2 * tbar_a - 1)) + P₃ * ((2 * r_c - 1) + (2 * u_c + 1)) := by ring
      _ = Q₃ * (2 * b) + P₃ * (2 * d) := by rw [h_2ta_2tbar, h_2rc_2uc]
      _ = 2 * (Q₃ * b + P₃ * d) := by ring
  have h_v1pp_v2pp_w : (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) =
      2 * (Q₂ * b + P₂ * d) := by
    calc (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1))
        = Q₂ * ((2 * t_a + 1) + (2 * tbar_a - 1)) + P₂ * ((2 * r_c - 1) + (2 * u_c + 1)) := by ring
      _ = Q₂ * (2 * b) + P₂ * (2 * d) := by rw [h_2ta_2tbar, h_2rc_2uc]
      _ = 2 * (Q₂ * b + P₂ * d) := by ring
  have h_v1pp_v2pp_s : (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) =
      2 * (Q₃ * b + P₃ * d) := by
    calc (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1))
        = Q₃ * ((2 * t_a + 1) + (2 * tbar_a - 1)) + P₃ * ((2 * r_c - 1) + (2 * u_c + 1)) := by ring
      _ = Q₃ * (2 * b) + P₃ * (2 * d) := by rw [h_2ta_2tbar, h_2rc_2uc]
      _ = 2 * (Q₃ * b + P₃ * d) := by ring
  -- 2. Diagonal shift bridges for 2*D₁ and 2*D₂ via R₁'' and R₂''
  have h_2d1_r1pp_w : 2 * (w_a * b + w_c * d) + (wbar_p + v_q) =
      (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + 2 * w_p := by
    calc 2 * (w_a * b + w_c * d) + (wbar_p + v_q)
        = (w_a * b + w_c * d) + ((w_a * b + w_c * d) + (wbar_p + v_q)) := by ring
      _ = ((Q₂ * t_a + P₂ * u_c) + 2 * w_p) + (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) :=
          congrArg₂ (· + ·) h_d1_w h_comb_d1_w
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + 2 * w_p := by ring
  have h_2d1_r1pp_s : 2 * (s_a * b + s_c * d) + (sbar_p + z_q) =
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + 2 * s_p := by
    calc 2 * (s_a * b + s_c * d) + (sbar_p + z_q)
        = (s_a * b + s_c * d) + ((s_a * b + s_c * d) + (sbar_p + z_q)) := by ring
      _ = ((Q₃ * t_a + P₃ * u_c) + 2 * s_p) + (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) :=
          congrArg₂ (· + ·) h_d1_s h_comb_d1_s
      _ = (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + 2 * s_p := by ring
  have h_2d2_r2pp_w : 2 * (wbar_a * b + v_c * d) + 2 * w_p =
      (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) := by
    calc 2 * (wbar_a * b + v_c * d) + 2 * w_p
        = ((wbar_a * b + v_c * d) + 2 * w_p) + (wbar_a * b + v_c * d) := by ring
      _ = (Q₂ * tbar_a + P₂ * r_c) + ((Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + (wbar_p + v_q)) := by
          rw [h_d2_w, h_comb_d2_w]
      _ = ((Q₂ * tbar_a + P₂ * r_c) + (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1))) + (wbar_p + v_q) := by ring
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) := by rw [h_r2_r2p_w]
  have h_2d2_r2pp_s : 2 * (sbar_a * b + z_c * d) + 2 * s_p =
      (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q) := by
    calc 2 * (sbar_a * b + z_c * d) + 2 * s_p
        = ((sbar_a * b + z_c * d) + 2 * s_p) + (sbar_a * b + z_c * d) := by ring
      _ = (Q₃ * tbar_a + P₃ * r_c) + ((Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + (sbar_p + z_q)) := by
          rw [h_d2_s, h_comb_d2_s]
      _ = ((Q₃ * tbar_a + P₃ * r_c) + (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1))) + (sbar_p + z_q) := by ring
      _ = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q) := by rw [h_r2_r2p_s]
  -- 3. Cross-determinants and collinearity equivalences of the doubled-and-shifted lattice
  have h_det_r1pp_r2pp :
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) +
        (2 * t_a + 1) * (2 * r_c - 1) =
      (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) +
        (2 * tbar_a - 1) * (2 * u_c + 1) := by
    have h := h_bil0 (2 * t_a + 1) (2 * u_c + 1) (2 * tbar_a - 1) (2 * r_c - 1)
    simpa [mul_comm (2 * u_c + 1) (2 * tbar_a - 1)] using h
  have h_det_v1pp_v2pp :
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) +
        (2 * t_a + 1) * (2 * u_c + 1) =
      (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) +
        (2 * tbar_a - 1) * (2 * r_c - 1) := by
    have h := h_bil0 (2 * t_a + 1) (2 * r_c - 1) (2 * tbar_a - 1) (2 * u_c + 1)
    simpa [mul_comm (2 * r_c - 1) (2 * tbar_a - 1)] using h
  have h_dcol_sh_id1 : 2 * b * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * u_c + 1) =
      2 * d * (2 * tbar_a - 1) + (2 * t_a + 1) * (2 * r_c - 1) := by
    calc 2 * b * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * u_c + 1)
        = ((2 * t_a + 1) + (2 * tbar_a - 1)) * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * u_c + 1) := by
            rw [← h_2ta_2tbar]
      _ = ((2 * r_c - 1) + (2 * u_c + 1)) * (2 * tbar_a - 1) + (2 * t_a + 1) * (2 * r_c - 1) := by ring
      _ = 2 * d * (2 * tbar_a - 1) + (2 * t_a + 1) * (2 * r_c - 1) := by rw [h_2rc_2uc]
  have h_dcol_sh_id2 : 2 * d * (2 * t_a + 1) + (2 * tbar_a - 1) * (2 * u_c + 1) =
      2 * b * (2 * u_c + 1) + (2 * t_a + 1) * (2 * r_c - 1) := by
    calc 2 * d * (2 * t_a + 1) + (2 * tbar_a - 1) * (2 * u_c + 1)
        = ((2 * r_c - 1) + (2 * u_c + 1)) * (2 * t_a + 1) + (2 * tbar_a - 1) * (2 * u_c + 1) := by
            rw [← h_2rc_2uc]
      _ = ((2 * t_a + 1) + (2 * tbar_a - 1)) * (2 * u_c + 1) + (2 * t_a + 1) * (2 * r_c - 1) := by ring
      _ = 2 * b * (2 * u_c + 1) + (2 * t_a + 1) * (2 * r_c - 1) := by rw [h_2ta_2tbar]
  have h_col_r1pp_r2pp :
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) =
        (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) ↔
      (2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) := by
    constructor
    · intro h
      have h1 := h_det_r1pp_r2pp
      rw [h] at h1
      exact Nat.add_left_cancel h1
    · intro h
      have h1 := h_det_r1pp_r2pp
      rw [h] at h1
      exact Nat.add_right_cancel h1
  have h_dcol_sh_iff1 :
      (2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔
      b * (2 * r_c - 1) = d * (2 * tbar_a - 1) := by
    constructor
    · intro h
      have h1 := h_dcol_sh_id1
      rw [← h] at h1
      have h2 := Nat.add_right_cancel h1
      rw [mul_assoc, mul_assoc] at h2
      exact Nat.mul_left_cancel (by decide : 0 < 2) h2
    · intro h
      have h1 := h_dcol_sh_id1
      have h2 : 2 * b * (2 * r_c - 1) = 2 * d * (2 * tbar_a - 1) := by
        calc 2 * b * (2 * r_c - 1) = 2 * (b * (2 * r_c - 1)) := by ring
          _ = 2 * (d * (2 * tbar_a - 1)) := by rw [h]
          _ = 2 * d * (2 * tbar_a - 1) := by ring
      rw [h2] at h1
      exact (Nat.add_left_cancel h1).symm
  have h_dcol_sh_iff2 :
      (2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔
      d * (2 * t_a + 1) = b * (2 * u_c + 1) := by
    constructor
    · intro h
      have h1 := h_dcol_sh_id2
      rw [← h] at h1
      have h2 := Nat.add_right_cancel h1
      rw [mul_assoc, mul_assoc] at h2
      exact Nat.mul_left_cancel (by decide : 0 < 2) h2
    · intro h
      have h1 := h_dcol_sh_id2
      have h2 : 2 * d * (2 * t_a + 1) = 2 * b * (2 * u_c + 1) := by
        calc 2 * d * (2 * t_a + 1) = 2 * (d * (2 * t_a + 1)) := by ring
          _ = 2 * (b * (2 * u_c + 1)) := by rw [h]
          _ = 2 * b * (2 * u_c + 1) := by ring
      rw [h2] at h1
      exact (Nat.add_left_cancel h1).symm
  -- 4. Universal coprimality and joint GCDs of the doubly-uncoupled sum vectors S_A and S_B
  have h_mu := mirror_uncoupled_cross_determinants_and_doubly_uncoupled_sums_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_sa : Nat.gcd (Q₂ * b + 2 * P₂ * d) (Q₃ * b + 2 * P₃ * d) = Nat.gcd b (2 * d) :=
    h_mu.2.2.1.2.2.1
  have h_gcd_sb : Nat.gcd (2 * Q₂ * b + P₂ * d) (2 * Q₃ * b + P₃ * d) = Nat.gcd (2 * b) d :=
    h_mu.2.2.1.2.2.2
  clear h_mu
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq : Nat.gcd p q = Nat.gcd w_p s_p := h_col.1.1.1
  clear h_col
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq1 : Nat.gcd p (q + 1) = Nat.gcd wbar_p sbar_p := h_sh.1.2.2.1.1
  have h_gcd_p1q : Nat.gcd (p - 1) q = Nat.gcd v_q z_q := h_sh.1.2.2.2.2.2.2.1.1
  clear h_sh
  have h_cgr := combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_comb : Nat.gcd (wbar_p + v_q) (sbar_p + z_q) = Nat.gcd (2 * p - 1) (2 * q + 1) :=
    h_cgr.1.2.1
  clear h_cgr
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have h_jg_sa_wp : Nat.gcd (Nat.gcd (Q₂ * b + 2 * P₂ * d) (Q₃ * b + 2 * P₃ * d)) (Nat.gcd w_p s_p) =
      Nat.gcd b (Nat.gcd (2 * d) q) := by
    rw [h_gcd_sa, ← h_gcd_pq]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hb_dvd_p)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
  have h_jg_sb_wp : Nat.gcd (Nat.gcd (2 * Q₂ * b + P₂ * d) (2 * Q₃ * b + P₃ * d)) (Nat.gcd w_p s_p) =
      Nat.gcd (Nat.gcd (2 * b) p) d := by
    rw [h_gcd_sb, ← h_gcd_pq]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
          (dvd_trans (Nat.gcd_dvd_right _ _) hd_dvd_q))
  have h_cop_q_q1 : Nat.Coprime q (q + 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    exact (Nat.dvd_add_right (Nat.gcd_dvd_left q (q + 1))).mp (Nat.gcd_dvd_right q (q + 1))
  have h_cop_p1_p : Nat.Coprime (p - 1) p := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    exact (Nat.dvd_add_right (Nat.gcd_dvd_left (p - 1) p)).mp (hp1.symm ▸ Nat.gcd_dvd_right (p - 1) p)
  have h_cop_q_2q1 : Nat.Coprime q (2 * q + 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hd1 : Nat.gcd q (2 * q + 1) ∣ 2 * q :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
    exact (Nat.dvd_add_right hd1).mp (Nat.gcd_dvd_right _ _)
  have h_cop_p_2p1 : Nat.Coprime p (2 * p - 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hd1 : Nat.gcd p (2 * p - 1) ∣ 2 * p - 1 := Nat.gcd_dvd_right _ _
    have hd2 : Nat.gcd p (2 * p - 1) ∣ (2 * p - 1) + 1 := by
      rw [h2p1]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
    exact (Nat.dvd_add_right hd1).mp hd2
  have h_cop_sb_wb : Nat.Coprime (Nat.gcd (2 * Q₂ * b + P₂ * d) (2 * Q₃ * b + P₃ * d)) (Nat.gcd wbar_p sbar_p) := by
    rw [h_gcd_sb, ← h_gcd_pq1]
    have h_cop_d_q1 : Nat.Coprime d (q + 1) := h_cop_q_q1.coprime_dvd_left hd_dvd_q
    exact (h_cop_d_q1.coprime_dvd_left (Nat.gcd_dvd_right (2 * b) d)).coprime_dvd_right
      (Nat.gcd_dvd_right p (q + 1))
  have h_cop_sa_vq : Nat.Coprime (Nat.gcd (Q₂ * b + 2 * P₂ * d) (Q₃ * b + 2 * P₃ * d)) (Nat.gcd v_q z_q) := by
    rw [h_gcd_sa, ← h_gcd_p1q]
    have h_cop_b_p1 : Nat.Coprime b (p - 1) := h_cop_p1_p.symm.coprime_dvd_left hb_dvd_p
    exact (h_cop_b_p1.coprime_dvd_left (Nat.gcd_dvd_left b (2 * d))).coprime_dvd_right
      (Nat.gcd_dvd_left (p - 1) q)
  have h_cop_sa_comb : Nat.Coprime (Nat.gcd (Q₂ * b + 2 * P₂ * d) (Q₃ * b + 2 * P₃ * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    rw [h_gcd_sa, h_gcd_comb]
    have h_cop_b_2p1 : Nat.Coprime b (2 * p - 1) := h_cop_p_2p1.coprime_dvd_left hb_dvd_p
    exact (h_cop_b_2p1.coprime_dvd_left (Nat.gcd_dvd_left b (2 * d))).coprime_dvd_right
      (Nat.gcd_dvd_left (2 * p - 1) (2 * q + 1))
  have h_cop_sb_comb : Nat.Coprime (Nat.gcd (2 * Q₂ * b + P₂ * d) (2 * Q₃ * b + P₃ * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    rw [h_gcd_sb, h_gcd_comb]
    have h_cop_d_2q1 : Nat.Coprime d (2 * q + 1) := h_cop_q_2q1.coprime_dvd_left hd_dvd_q
    exact (h_cop_d_2q1.coprime_dvd_left (Nat.gcd_dvd_right (2 * b) d)).coprime_dvd_right
      (Nat.gcd_dvd_right (2 * p - 1) (2 * q + 1))
  exact ⟨⟨⟨⟨h_r1_r1p_w, h_r1_r1p_s⟩, ⟨h_r2_r2p_w, h_r2_r2p_s⟩⟩,
          ⟨⟨h_v1pp_sh_w, h_v1pp_sh_s⟩, ⟨h_v2pp_sh_w, h_v2pp_sh_s⟩⟩,
          ⟨h_r1pp_r2pp_w, h_r1pp_r2pp_s, h_v1pp_v2pp_w, h_v1pp_v2pp_s⟩⟩,
    ⟨⟨h_2d1_r1pp_w, h_2d1_r1pp_s⟩, ⟨h_2d2_r2pp_w, h_2d2_r2pp_s⟩⟩,
    ⟨⟨h_det_r1pp_r2pp, h_det_v1pp_v2pp⟩,
     ⟨h_dcol_sh_id1, h_dcol_sh_id2⟩,
     ⟨h_col_r1pp_r2pp, h_dcol_sh_iff1, h_dcol_sh_iff2⟩⟩,
    ⟨⟨h_jg_sa_wp, h_jg_sb_wp⟩,
     ⟨h_cop_sb_wb, h_cop_sa_vq⟩,
     ⟨h_cop_sa_comb, h_cop_sb_comb⟩⟩⟩

/-- **Edge-Sum Uncoupled Remainder-Shift Grids, Joint GCDs, and Global Remainder Determinants (Theorem 264)**:
Under the hypotheses of `doubly_shifted_lattice_determinants_and_doubly_uncoupled_coprimality_of_lt_Q₃`:
1. **Exact $(w_p, s_p)$-Shifts and $(\bar{w}_p + v_q, \bar{s}_p + z_q)$-Shifts of the Edge-Sum Vectors $E_1, E_2, F_1, F_2$**:
   $$\begin{aligned}
   2 w_a b + P_2 d &= Q_2(2 t_a) + P_2 d + 2 w_p, &
   2 s_a b + P_3 d &= Q_3(2 t_a) + P_3 d + 2 s_p, \\
   (2 \bar{w}_a b + P_2 d) + 2 w_p &= Q_2(2 \bar{t}_a) + P_2 d, &
   (2 \bar{s}_a b + P_3 d) + 2 s_p &= Q_3(2 \bar{t}_a) + P_3 d, \\
   Q_2 b + 2 w_c d &= Q_2 b + P_2(2 u_c) + 2 w_p, &
   Q_3 b + 2 s_c d &= Q_3 b + P_3(2 u_c) + 2 s_p, \\
   (Q_2 b + 2 v_c d) + 2 w_p &= Q_2 b + P_2(2 r_c), &
   (Q_3 b + 2 z_c d) + 2 s_p &= Q_3 b + P_3(2 r_c),
   \end{aligned}$$
   and without doubling:
   $$\begin{aligned}
   (2 w_a b + P_2 d) + (\bar{w}_p + v_q) &= Q_2(2 t_a + 1) + P_2(d + 1), &
   (2 s_a b + P_3 d) + (\bar{s}_p + z_q) &= Q_3(2 t_a + 1) + P_3(d + 1), \\
   2 \bar{w}_a b + P_2 d &= Q_2(2 \bar{t}_a - 1) + P_2(d - 1) + (\bar{w}_p + v_q), &
   2 \bar{s}_a b + P_3 d &= Q_3(2 \bar{t}_a - 1) + P_3(d - 1) + (\bar{s}_p + z_q), \\
   (Q_2 b + 2 w_c d) + (\bar{w}_p + v_q) &= Q_2(b + 1) + P_2(2 u_c + 1), &
   (Q_3 b + 2 s_c d) + (\bar{s}_p + z_q) &= Q_3(b + 1) + P_3(2 u_c + 1), \\
   Q_2 b + 2 v_c d &= Q_2(b - 1) + P_2(2 r_c - 1) + (\bar{w}_p + v_q), &
   Q_3 b + 2 z_c d &= Q_3(b - 1) + P_3(2 r_c - 1) + (\bar{s}_p + z_q).
   \end{aligned}$$
2. **Joint GCDs and Unconditional Coprimalities of $E_1, E_2, F_1, F_2$ with $(w_p, s_p), (\bar{w}_p, \bar{s}_p), (v_q, z_q), (\bar{w}_p + v_q, \bar{s}_p + z_q)$**:
   $$\begin{aligned}
   \operatorname{gcd}(\operatorname{gcd}(E_1),\; \operatorname{gcd}(w_p, s_p)) &= \operatorname{gcd}(2 t_a,\; \operatorname{gcd}(d, p)), &
   \operatorname{gcd}(\operatorname{gcd}(E_2),\; \operatorname{gcd}(w_p, s_p)) &= \operatorname{gcd}(2 \bar{t}_a,\; \operatorname{gcd}(d, p)), \\
   \operatorname{gcd}(\operatorname{gcd}(F_1),\; \operatorname{gcd}(w_p, s_p)) &= \operatorname{gcd}(\operatorname{gcd}(b, q),\; 2 u_c), &
   \operatorname{gcd}(\operatorname{gcd}(F_2),\; \operatorname{gcd}(w_p, s_p)) &= \operatorname{gcd}(\operatorname{gcd}(b, q),\; 2 r_c), \\
   \operatorname{Coprime}(\operatorname{gcd}(E_1),\; \operatorname{gcd}(\bar{w}_p, \bar{s}_p)), & &
   \operatorname{Coprime}(\operatorname{gcd}(E_2),\; \operatorname{gcd}(\bar{w}_p, \bar{s}_p)), \\
   \operatorname{Coprime}(\operatorname{gcd}(F_1),\; \operatorname{gcd}(v_q, z_q)), & &
   \operatorname{Coprime}(\operatorname{gcd}(F_2),\; \operatorname{gcd}(v_q, z_q)), \\
   \operatorname{gcd}(\operatorname{gcd}(E_1),\; \operatorname{gcd}(\bar{w}_p + v_q, \bar{s}_p + z_q)) &= \operatorname{gcd}(\operatorname{gcd}(2 t_a + 1, d + 1),\; \operatorname{gcd}(2 p - 1, 2 q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}(E_2),\; \operatorname{gcd}(\bar{w}_p + v_q, \bar{s}_p + z_q)) &= \operatorname{gcd}(\operatorname{gcd}(2 \bar{t}_a - 1, d - 1),\; \operatorname{gcd}(2 p - 1, 2 q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}(F_1),\; \operatorname{gcd}(\bar{w}_p + v_q, \bar{s}_p + z_q)) &= \operatorname{gcd}(\operatorname{gcd}(b + 1, 2 u_c + 1),\; \operatorname{gcd}(2 p - 1, 2 q + 1)), \\
   \operatorname{gcd}(\operatorname{gcd}(F_2),\; \operatorname{gcd}(\bar{w}_p + v_q, \bar{s}_p + z_q)) &= \operatorname{gcd}(\operatorname{gcd}(b - 1, 2 r_c - 1),\; \operatorname{gcd}(2 p - 1, 2 q + 1)).
   \end{aligned}$$
3. **Exact Cross-Determinants of $E_1, E_2, F_1, F_2$ with $(w_p, s_p)$**:
   $$\begin{aligned}
   (2 s_a b + P_3 d) w_p &= (2 w_a b + P_2 d) s_p + 2 p t_a + q d, &
   (2 \bar{s}_a b + P_3 d) w_p &= (2 \bar{w}_a b + P_2 d) s_p + 2 p \bar{t}_a + q d, \\
   (Q_3 b + 2 s_c d) w_p &= (Q_2 b + 2 w_c d) s_p + p b + 2 q u_c, &
   (Q_3 b + 2 z_c d) w_p &= (Q_2 b + 2 v_c d) s_p + p b + 2 q r_c.
   \end{aligned}$$
4. **Exact Cross-Determinants of $E_1, E_2, F_1, F_2$ with $(\bar{w}_p + v_q,\; \bar{s}_p + z_q)$**:
   $$\begin{aligned}
   (2 s_a b + P_3 d)(\bar{w}_p + v_q) &= (2 w_a b + P_2 d)(\bar{s}_p + z_q) + (2 p - 1)(2 t_a + 1) + (2 q + 1)(d + 1), \\
   (2 \bar{s}_a b + P_3 d)(\bar{w}_p + v_q) &= (2 \bar{w}_a b + P_2 d)(\bar{s}_p + z_q) + (2 p - 1)(2 \bar{t}_a - 1) + (2 q + 1)(d - 1), \\
   (Q_3 b + 2 s_c d)(\bar{w}_p + v_q) &= (Q_2 b + 2 w_c d)(\bar{s}_p + z_q) + (2 p - 1)(b + 1) + (2 q + 1)(2 u_c + 1), \\
   (Q_3 b + 2 z_c d)(\bar{w}_p + v_q) &= (Q_2 b + 2 v_c d)(\bar{s}_p + z_q) + (2 p - 1)(b - 1) + (2 q + 1)(2 r_c - 1).
   \end{aligned}$$ -/
theorem edge_sum_uncoupled_remainder_shifts_and_global_determinants_of_lt_Q₃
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
    -- 1. Exact (w_p, s_p)-shifts and (wbar_p + v_q, sbar_p + z_q)-shifts of E₁, E₂, F₁, F₂
    ((((2 * w_a * b + P₂ * d = (Q₂ * (2 * t_a) + P₂ * d) + 2 * w_p ∧
        2 * s_a * b + P₃ * d = (Q₃ * (2 * t_a) + P₃ * d) + 2 * s_p) ∧
       ((2 * wbar_a * b + P₂ * d) + 2 * w_p = Q₂ * (2 * tbar_a) + P₂ * d ∧
        (2 * sbar_a * b + P₃ * d) + 2 * s_p = Q₃ * (2 * tbar_a) + P₃ * d) ∧
       (Q₂ * b + 2 * w_c * d = (Q₂ * b + P₂ * (2 * u_c)) + 2 * w_p ∧
        Q₃ * b + 2 * s_c * d = (Q₃ * b + P₃ * (2 * u_c)) + 2 * s_p) ∧
       ((Q₂ * b + 2 * v_c * d) + 2 * w_p = Q₂ * b + P₂ * (2 * r_c) ∧
        (Q₃ * b + 2 * z_c * d) + 2 * s_p = Q₃ * b + P₃ * (2 * r_c))) ∧
      (((2 * w_a * b + P₂ * d) + (wbar_p + v_q) = Q₂ * (2 * t_a + 1) + P₂ * (d + 1) ∧
        (2 * s_a * b + P₃ * d) + (sbar_p + z_q) = Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) ∧
       (2 * wbar_a * b + P₂ * d = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + (wbar_p + v_q) ∧
        2 * sbar_a * b + P₃ * d = (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) + (sbar_p + z_q)) ∧
       ((Q₂ * b + 2 * w_c * d) + (wbar_p + v_q) = Q₂ * (b + 1) + P₂ * (2 * u_c + 1) ∧
        (Q₃ * b + 2 * s_c * d) + (sbar_p + z_q) = Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) ∧
       (Q₂ * b + 2 * v_c * d = (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) ∧
        Q₃ * b + 2 * z_c * d = (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q))))) ∧
    -- 2. Joint GCDs and unconditional coprimalities of E₁, E₂, F₁, F₂
    (((Nat.gcd (Nat.gcd (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d)) (Nat.gcd w_p s_p) =
         Nat.gcd (2 * t_a) (Nat.gcd d p) ∧
       Nat.gcd (Nat.gcd (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d)) (Nat.gcd w_p s_p) =
         Nat.gcd (2 * tbar_a) (Nat.gcd d p) ∧
       Nat.gcd (Nat.gcd (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d)) (Nat.gcd w_p s_p) =
         Nat.gcd (Nat.gcd b q) (2 * u_c) ∧
       Nat.gcd (Nat.gcd (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d)) (Nat.gcd w_p s_p) =
         Nat.gcd (Nat.gcd b q) (2 * r_c)) ∧
      (Nat.Coprime (Nat.gcd (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d)) (Nat.gcd wbar_p sbar_p) ∧
       Nat.Coprime (Nat.gcd (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d)) (Nat.gcd wbar_p sbar_p) ∧
       Nat.Coprime (Nat.gcd (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d)) (Nat.gcd v_q z_q) ∧
       Nat.Coprime (Nat.gcd (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d)) (Nat.gcd v_q z_q))) ∧
     (Nat.gcd (Nat.gcd (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (2 * t_a + 1) (d + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
      Nat.gcd (Nat.gcd (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (2 * tbar_a - 1) (d - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
      Nat.gcd (Nat.gcd (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (b + 1) (2 * u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
      Nat.gcd (Nat.gcd (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (b - 1) (2 * r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)))) ∧
    -- 3. Exact cross-determinants of E₁, E₂, F₁, F₂ with (w_p, s_p)
    ((2 * w_a * b + P₂ * d) * s_p = (2 * s_a * b + P₃ * d) * w_p + 2 * p * t_a + q * d ∧
     (2 * wbar_a * b + P₂ * d) * s_p = (2 * sbar_a * b + P₃ * d) * w_p + 2 * p * tbar_a + q * d ∧
     (Q₂ * b + 2 * w_c * d) * s_p = (Q₃ * b + 2 * s_c * d) * w_p + p * b + 2 * q * u_c ∧
     (Q₂ * b + 2 * v_c * d) * s_p = (Q₃ * b + 2 * z_c * d) * w_p + p * b + 2 * q * r_c) ∧
    -- 4. Exact cross-determinants of E₁, E₂, F₁, F₂ with (wbar_p + v_q, sbar_p + z_q)
    ((2 * s_a * b + P₃ * d) * (wbar_p + v_q) =
       (2 * w_a * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * (2 * t_a + 1) + (2 * q + 1) * (d + 1) ∧
     (2 * sbar_a * b + P₃ * d) * (wbar_p + v_q) =
       (2 * wbar_a * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * (2 * tbar_a - 1) + (2 * q + 1) * (d - 1) ∧
     (Q₃ * b + 2 * s_c * d) * (wbar_p + v_q) =
       (Q₂ * b + 2 * w_c * d) * (sbar_p + z_q) + (2 * p - 1) * (b + 1) + (2 * q + 1) * (2 * u_c + 1) ∧
     (Q₃ * b + 2 * z_c * d) * (wbar_p + v_q) =
       (Q₂ * b + 2 * v_c * d) * (sbar_p + z_q) + (2 * p - 1) * (b - 1) + (2 * q + 1) * (2 * r_c - 1)) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb_pos
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_wab : w_a * b = Q₂ * t_a + w_p := h_pr.1.2.1.1
  have h_sab : s_a * b = Q₃ * t_a + s_p := h_pr.1.2.1.2
  clear h_pr
  have h_du := floor_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hd_pos hq_fac
  have h_wcd : w_c * d = P₂ * u_c + w_p := h_du.2.1.2.1.1
  have h_scd : s_c * d = P₃ * u_c + s_p := h_du.2.1.2.1.2
  clear h_du
  have h_comp := complementary_cofactor_coord_bridge_and_balance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_wbara : wbar_a * b + w_p = Q₂ * tbar_a := h_comp.1.1.1
  have h_sbara : sbar_a * b + s_p = Q₃ * tbar_a := h_comp.1.1.2
  have h_vcd : v_c * d + w_p = P₂ * r_c := h_comp.2.1.1.1
  have h_zcd : z_c * d + s_p = P₃ * r_c := h_comp.2.1.1.2
  clear h_comp
  have h_ds := doubly_shifted_remainder_lattice_and_triple_coprime_factorization_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_2wab_c : 2 * (w_a * b) + (wbar_p + v_q) = Q₂ * (2 * t_a + 1) + P₂ := h_ds.2.2.2.1.1.1
  have h_2sab_c : 2 * (s_a * b) + (sbar_p + z_q) = Q₃ * (2 * t_a + 1) + P₃ := h_ds.2.2.2.1.1.2
  have h_2wbara_c : 2 * (wbar_a * b) + P₂ = Q₂ * (2 * tbar_a - 1) + (wbar_p + v_q) := h_ds.2.2.2.1.2.1.1
  have h_2sbara_c : 2 * (sbar_a * b) + P₃ = Q₃ * (2 * tbar_a - 1) + (sbar_p + z_q) := h_ds.2.2.2.1.2.1.2
  have h_2wcd_c : 2 * (w_c * d) + (wbar_p + v_q) = Q₂ + P₂ * (2 * u_c + 1) := h_ds.2.2.2.1.2.2.1.1
  have h_2scd_c : 2 * (s_c * d) + (sbar_p + z_q) = Q₃ + P₃ * (2 * u_c + 1) := h_ds.2.2.2.1.2.2.1.2
  have h_2vcd_c : 2 * (v_c * d) + Q₂ = P₂ * (2 * r_c - 1) + (wbar_p + v_q) := h_ds.2.2.2.1.2.2.2.1
  have h_2zcd_c : 2 * (z_c * d) + Q₃ = P₃ * (2 * r_c - 1) + (sbar_p + z_q) := h_ds.2.2.2.1.2.2.2.2
  clear h_ds
  have h_fc := four_corner_remainder_gcd_row_col_synthesis_and_global_shift_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_inv_wp : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * w_p) ((Q₃ * x + P₃ * y) + k * s_p)) (Nat.gcd w_p s_p) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd p q) := h_fc.1.1
  clear h_fc
  have h_cgr := combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_univ_comb : ∀ x y : ℕ,
      (Q₃ * x + P₃ * y) * (wbar_p + v_q) =
      (Q₂ * x + P₂ * y) * (sbar_p + z_q) + (2 * p - 1) * x + (2 * q + 1) * y := h_cgr.2.1.1
  have h_inv_comb : ∀ x y k : ℕ,
      Nat.gcd (Nat.gcd ((Q₂ * x + P₂ * y) + k * (wbar_p + v_q)) ((Q₃ * x + P₃ * y) + k * (sbar_p + z_q)))
        (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd x y) (Nat.gcd (2 * p - 1) (2 * q + 1)) := h_cgr.2.2.1.1
  clear h_cgr
  have h_ugr := universal_global_remainder_determinants_and_nine_point_grid_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_univ_wp : ∀ x y : ℕ,
      (Q₂ * x + P₂ * y) * s_p = (Q₃ * x + P₃ * y) * w_p + p * x + q * y := h_ugr.1.1
  clear h_ugr
  have h_p : p + w_p * Q₃ = s_p * Q₂ := by
    have h := h_univ_wp 1 0
    calc p + w_p * Q₃ = (Q₃ * 1 + P₃ * 0) * w_p + p * 1 + q * 0 := by ring
      _ = (Q₂ * 1 + P₂ * 0) * s_p := h.symm
      _ = s_p * Q₂ := by ring
  have h_q : P₃ * w_p + q = P₂ * s_p := by
    have h := h_univ_wp 0 1
    calc P₃ * w_p + q = (Q₃ * 0 + P₃ * 1) * w_p + p * 0 + q * 1 := by ring
      _ = (Q₂ * 0 + P₂ * 1) * s_p := h.symm
      _ = P₂ * s_p := by ring
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq : Nat.gcd p q = Nat.gcd w_p s_p := h_col.1.1.1
  clear h_col
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq1 : Nat.gcd p (q + 1) = Nat.gcd wbar_p sbar_p := h_sh.1.2.2.1.1
  have h_gcd_p1q : Nat.gcd (p - 1) q = Nat.gcd v_q z_q := h_sh.1.2.2.2.2.2.2.1.1
  clear h_sh
  -- 1. Exact (w_p, s_p)-shifts and (wbar_p + v_q, sbar_p + z_q)-shifts of E₁, E₂, F₁, F₂
  have h_e1_wp_w : 2 * w_a * b + P₂ * d = (Q₂ * (2 * t_a) + P₂ * d) + 2 * w_p := by
    calc 2 * w_a * b + P₂ * d = 2 * (w_a * b) + P₂ * d := by ring
      _ = 2 * (Q₂ * t_a + w_p) + P₂ * d := by rw [h_wab]
      _ = (Q₂ * (2 * t_a) + P₂ * d) + 2 * w_p := by ring
  have h_e1_wp_s : 2 * s_a * b + P₃ * d = (Q₃ * (2 * t_a) + P₃ * d) + 2 * s_p := by
    calc 2 * s_a * b + P₃ * d = 2 * (s_a * b) + P₃ * d := by ring
      _ = 2 * (Q₃ * t_a + s_p) + P₃ * d := by rw [h_sab]
      _ = (Q₃ * (2 * t_a) + P₃ * d) + 2 * s_p := by ring
  have h_e2_wp_w : (2 * wbar_a * b + P₂ * d) + 2 * w_p = Q₂ * (2 * tbar_a) + P₂ * d := by
    calc (2 * wbar_a * b + P₂ * d) + 2 * w_p
        = 2 * (wbar_a * b + w_p) + P₂ * d := by ring
      _ = 2 * (Q₂ * tbar_a) + P₂ * d := by rw [h_wbara]
      _ = Q₂ * (2 * tbar_a) + P₂ * d := by ring
  have h_e2_wp_s : (2 * sbar_a * b + P₃ * d) + 2 * s_p = Q₃ * (2 * tbar_a) + P₃ * d := by
    calc (2 * sbar_a * b + P₃ * d) + 2 * s_p
        = 2 * (sbar_a * b + s_p) + P₃ * d := by ring
      _ = 2 * (Q₃ * tbar_a) + P₃ * d := by rw [h_sbara]
      _ = Q₃ * (2 * tbar_a) + P₃ * d := by ring
  have h_f1_wp_w : Q₂ * b + 2 * w_c * d = (Q₂ * b + P₂ * (2 * u_c)) + 2 * w_p := by
    calc Q₂ * b + 2 * w_c * d = Q₂ * b + 2 * (w_c * d) := by ring
      _ = Q₂ * b + 2 * (P₂ * u_c + w_p) := by rw [h_wcd]
      _ = (Q₂ * b + P₂ * (2 * u_c)) + 2 * w_p := by ring
  have h_f1_wp_s : Q₃ * b + 2 * s_c * d = (Q₃ * b + P₃ * (2 * u_c)) + 2 * s_p := by
    calc Q₃ * b + 2 * s_c * d = Q₃ * b + 2 * (s_c * d) := by ring
      _ = Q₃ * b + 2 * (P₃ * u_c + s_p) := by rw [h_scd]
      _ = (Q₃ * b + P₃ * (2 * u_c)) + 2 * s_p := by ring
  have h_f2_wp_w : (Q₂ * b + 2 * v_c * d) + 2 * w_p = Q₂ * b + P₂ * (2 * r_c) := by
    calc (Q₂ * b + 2 * v_c * d) + 2 * w_p
        = Q₂ * b + 2 * (v_c * d + w_p) := by ring
      _ = Q₂ * b + 2 * (P₂ * r_c) := by rw [h_vcd]
      _ = Q₂ * b + P₂ * (2 * r_c) := by ring
  have h_f2_wp_s : (Q₃ * b + 2 * z_c * d) + 2 * s_p = Q₃ * b + P₃ * (2 * r_c) := by
    calc (Q₃ * b + 2 * z_c * d) + 2 * s_p
        = Q₃ * b + 2 * (z_c * d + s_p) := by ring
      _ = Q₃ * b + 2 * (P₃ * r_c) := by rw [h_zcd]
      _ = Q₃ * b + P₃ * (2 * r_c) := by ring
  have h_e1_c_w : (2 * w_a * b + P₂ * d) + (wbar_p + v_q) = Q₂ * (2 * t_a + 1) + P₂ * (d + 1) := by
    calc (2 * w_a * b + P₂ * d) + (wbar_p + v_q)
        = (2 * (w_a * b) + (wbar_p + v_q)) + P₂ * d := by ring
      _ = (Q₂ * (2 * t_a + 1) + P₂) + P₂ * d := by rw [h_2wab_c]
      _ = Q₂ * (2 * t_a + 1) + P₂ * (d + 1) := by ring
  have h_e1_c_s : (2 * s_a * b + P₃ * d) + (sbar_p + z_q) = Q₃ * (2 * t_a + 1) + P₃ * (d + 1) := by
    calc (2 * s_a * b + P₃ * d) + (sbar_p + z_q)
        = (2 * (s_a * b) + (sbar_p + z_q)) + P₃ * d := by ring
      _ = (Q₃ * (2 * t_a + 1) + P₃) + P₃ * d := by rw [h_2sab_c]
      _ = Q₃ * (2 * t_a + 1) + P₃ * (d + 1) := by ring
  have h_e2_c_w : 2 * wbar_a * b + P₂ * d = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + (wbar_p + v_q) := by
    calc 2 * wbar_a * b + P₂ * d
        = 2 * (wbar_a * b) + P₂ * (d - 1 + 1) := by rw [hd1]; ring
      _ = (2 * (wbar_a * b) + P₂) + P₂ * (d - 1) := by ring
      _ = (Q₂ * (2 * tbar_a - 1) + (wbar_p + v_q)) + P₂ * (d - 1) := by rw [h_2wbara_c]
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + (wbar_p + v_q) := by ring
  have h_e2_c_s : 2 * sbar_a * b + P₃ * d = (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) + (sbar_p + z_q) := by
    calc 2 * sbar_a * b + P₃ * d
        = 2 * (sbar_a * b) + P₃ * (d - 1 + 1) := by rw [hd1]; ring
      _ = (2 * (sbar_a * b) + P₃) + P₃ * (d - 1) := by ring
      _ = (Q₃ * (2 * tbar_a - 1) + (sbar_p + z_q)) + P₃ * (d - 1) := by rw [h_2sbara_c]
      _ = (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) + (sbar_p + z_q) := by ring
  have h_f1_c_w : (Q₂ * b + 2 * w_c * d) + (wbar_p + v_q) = Q₂ * (b + 1) + P₂ * (2 * u_c + 1) := by
    calc (Q₂ * b + 2 * w_c * d) + (wbar_p + v_q)
        = Q₂ * b + (2 * (w_c * d) + (wbar_p + v_q)) := by ring
      _ = Q₂ * b + (Q₂ + P₂ * (2 * u_c + 1)) := by rw [h_2wcd_c]
      _ = Q₂ * (b + 1) + P₂ * (2 * u_c + 1) := by ring
  have h_f1_c_s : (Q₃ * b + 2 * s_c * d) + (sbar_p + z_q) = Q₃ * (b + 1) + P₃ * (2 * u_c + 1) := by
    calc (Q₃ * b + 2 * s_c * d) + (sbar_p + z_q)
        = Q₃ * b + (2 * (s_c * d) + (sbar_p + z_q)) := by ring
      _ = Q₃ * b + (Q₃ + P₃ * (2 * u_c + 1)) := by rw [h_2scd_c]
      _ = Q₃ * (b + 1) + P₃ * (2 * u_c + 1) := by ring
  have h_f2_c_w : Q₂ * b + 2 * v_c * d = (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) := by
    calc Q₂ * b + 2 * v_c * d
        = Q₂ * (b - 1 + 1) + 2 * (v_c * d) := by rw [hb1]; ring
      _ = Q₂ * (b - 1) + (2 * (v_c * d) + Q₂) := by ring
      _ = Q₂ * (b - 1) + (P₂ * (2 * r_c - 1) + (wbar_p + v_q)) := by rw [h_2vcd_c]
      _ = (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) := by ring
  have h_f2_c_s : Q₃ * b + 2 * z_c * d = (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q) := by
    calc Q₃ * b + 2 * z_c * d
        = Q₃ * (b - 1 + 1) + 2 * (z_c * d) := by rw [hb1]; ring
      _ = Q₃ * (b - 1) + (2 * (z_c * d) + Q₃) := by ring
      _ = Q₃ * (b - 1) + (P₃ * (2 * r_c - 1) + (sbar_p + z_q)) := by rw [h_2zcd_c]
      _ = (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q) := by ring
  -- Helper: positive shift invariance
  have h_shift_pos : ∀ u v w s k : ℕ,
      Nat.gcd (Nat.gcd (u + k * w) (v + k * s)) (Nat.gcd w s) =
      Nat.gcd (Nat.gcd u v) (Nat.gcd w s) := by
    intro u v w s k
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
      · have h1 : Nat.gcd (Nat.gcd (u + k * w) (v + k * s)) (Nat.gcd w s) ∣ u + k * w :=
          dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        have h2 : Nat.gcd (Nat.gcd (u + k * w) (v + k * s)) (Nat.gcd w s) ∣ k * w :=
          dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) k
        exact (Nat.dvd_add_iff_left h2).mpr h1
      · have h1 : Nat.gcd (Nat.gcd (u + k * w) (v + k * s)) (Nat.gcd w s) ∣ v + k * s :=
          dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have h2 : Nat.gcd (Nat.gcd (u + k * w) (v + k * s)) (Nat.gcd w s) ∣ k * s :=
          dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) k
        exact (Nat.dvd_add_iff_left h2).mpr h1
    · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_right _ _)
      · exact dvd_add (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
          (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) k)
      · exact dvd_add (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
          (dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) k)
  -- 2. Joint GCDs and unconditional coprimalities of E₁, E₂, F₁, F₂
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have h_jg_e1_wp : Nat.gcd (Nat.gcd (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d)) (Nat.gcd w_p s_p) =
      Nat.gcd (2 * t_a) (Nat.gcd d p) := by
    have h := h_inv_wp (2 * t_a) d 2
    rw [← h_e1_wp_w, ← h_e1_wp_s] at h
    rw [h]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
          (dvd_trans (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) hd_dvd_q))
  have h_jg_e2_wp : Nat.gcd (Nat.gcd (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d)) (Nat.gcd w_p s_p) =
      Nat.gcd (2 * tbar_a) (Nat.gcd d p) := by
    have h1 := (h_shift_pos (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d) w_p s_p 2).symm
    rw [h_e2_wp_w, h_e2_wp_s] at h1
    have h2 := h_inv_wp (2 * tbar_a) d 0
    rw [zero_mul, add_zero, zero_mul, add_zero] at h2
    rw [h1, h2]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
          (dvd_trans (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) hd_dvd_q))
  have h_jg_f1_wp : Nat.gcd (Nat.gcd (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d)) (Nat.gcd w_p s_p) =
      Nat.gcd (Nat.gcd b q) (2 * u_c) := by
    have h := h_inv_wp b (2 * u_c) 2
    rw [← h_f1_wp_w, ← h_f1_wp_s] at h
    rw [h]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd (dvd_trans (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) hb_dvd_p)
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
  have h_jg_f2_wp : Nat.gcd (Nat.gcd (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d)) (Nat.gcd w_p s_p) =
      Nat.gcd (Nat.gcd b q) (2 * r_c) := by
    have h1 := (h_shift_pos (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d) w_p s_p 2).symm
    rw [h_f2_wp_w, h_f2_wp_s] at h1
    have h2 := h_inv_wp b (2 * r_c) 0
    rw [zero_mul, add_zero, zero_mul, add_zero] at h2
    rw [h1, h2]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd (dvd_trans (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) hb_dvd_p)
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
  have h_cop_e1_wb : Nat.Coprime (Nat.gcd (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d)) (Nat.gcd wbar_p sbar_p) := by
    rw [← h_gcd_pq1, Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h_det_id : (2 * s_a * b + P₃ * d) * Q₂ = ((2 * w_a * b + P₂ * d) * Q₃ + 2 * p) + d := by
      calc (2 * s_a * b + P₃ * d) * Q₂
          = ((Q₃ * (2 * t_a) + P₃ * d) + 2 * s_p) * Q₂ := by rw [h_e1_wp_s]
        _ = Q₃ * Q₂ * (2 * t_a) + (P₃ * Q₂) * d + 2 * (s_p * Q₂) := by ring
        _ = Q₃ * Q₂ * (2 * t_a) + (Q₃ * P₂ + 1) * d + 2 * (p + w_p * Q₃) := by rw [h_det3, ← h_p]
        _ = ((Q₂ * (2 * t_a) + P₂ * d) + 2 * w_p) * Q₃ + 2 * p + d := by ring
        _ = (2 * w_a * b + P₂ * d) * Q₃ + 2 * p + d := by rw [← h_e1_wp_w]
        _ = ((2 * w_a * b + P₂ * d) * Q₃ + 2 * p) + d := by ring
    have hg_w : Nat.gcd (Nat.gcd (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ 2 * w_a * b + P₂ * d :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hg_s : Nat.gcd (Nat.gcd (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ 2 * s_a * b + P₃ * d :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hg_p : Nat.gcd (Nat.gcd (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ p :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hg_q1 : Nat.gcd (Nat.gcd (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ q + 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hg_lhs : Nat.gcd (Nat.gcd (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ (2 * s_a * b + P₃ * d) * Q₂ :=
      dvd_mul_of_dvd_left hg_s Q₂
    have hg_part : Nat.gcd (Nat.gcd (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ (2 * w_a * b + P₂ * d) * Q₃ + 2 * p :=
      dvd_add (dvd_mul_of_dvd_left hg_w Q₃) (dvd_mul_of_dvd_right hg_p 2)
    rw [h_det_id] at hg_lhs
    have hg_d : Nat.gcd (Nat.gcd (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ d :=
      (Nat.dvd_add_iff_right hg_part).mpr hg_lhs
    have hg_q : Nat.gcd (Nat.gcd (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ q :=
      dvd_trans hg_d hd_dvd_q
    exact (Nat.dvd_add_iff_right hg_q).mpr hg_q1
  have h_cop_e2_wb : Nat.Coprime (Nat.gcd (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d)) (Nat.gcd wbar_p sbar_p) := by
    rw [← h_gcd_pq1, Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h_det_id : (2 * sbar_a * b + P₃ * d) * Q₂ + 2 * p = (2 * wbar_a * b + P₂ * d) * Q₃ + d := by
      have h_step : ((2 * sbar_a * b + P₃ * d) * Q₂ + 2 * p) + 2 * (w_p * Q₃) =
          ((2 * wbar_a * b + P₂ * d) * Q₃ + d) + 2 * (w_p * Q₃) := by
        calc ((2 * sbar_a * b + P₃ * d) * Q₂ + 2 * p) + 2 * (w_p * Q₃)
            = (2 * sbar_a * b + P₃ * d) * Q₂ + 2 * (p + w_p * Q₃) := by ring
          _ = (2 * sbar_a * b + P₃ * d) * Q₂ + 2 * (s_p * Q₂) := by rw [h_p]
          _ = ((2 * sbar_a * b + P₃ * d) + 2 * s_p) * Q₂ := by ring
          _ = (Q₃ * (2 * tbar_a) + P₃ * d) * Q₂ := by rw [h_e2_wp_s]
          _ = Q₃ * Q₂ * (2 * tbar_a) + (P₃ * Q₂) * d := by ring
          _ = Q₃ * Q₂ * (2 * tbar_a) + (Q₃ * P₂ + 1) * d := by rw [h_det3]
          _ = (Q₂ * (2 * tbar_a) + P₂ * d) * Q₃ + d := by ring
          _ = ((2 * wbar_a * b + P₂ * d) + 2 * w_p) * Q₃ + d := by rw [← h_e2_wp_w]
          _ = ((2 * wbar_a * b + P₂ * d) * Q₃ + d) + 2 * (w_p * Q₃) := by ring
      exact Nat.add_right_cancel h_step
    have hg_w : Nat.gcd (Nat.gcd (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ 2 * wbar_a * b + P₂ * d :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hg_s : Nat.gcd (Nat.gcd (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ 2 * sbar_a * b + P₃ * d :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hg_p : Nat.gcd (Nat.gcd (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ p :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hg_q1 : Nat.gcd (Nat.gcd (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ q + 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hg_lhs : Nat.gcd (Nat.gcd (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ (2 * sbar_a * b + P₃ * d) * Q₂ + 2 * p :=
      dvd_add (dvd_mul_of_dvd_left hg_s Q₂) (dvd_mul_of_dvd_right hg_p 2)
    have hg_part : Nat.gcd (Nat.gcd (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ (2 * wbar_a * b + P₂ * d) * Q₃ :=
      dvd_mul_of_dvd_left hg_w Q₃
    rw [h_det_id] at hg_lhs
    have hg_d : Nat.gcd (Nat.gcd (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ d :=
      (Nat.dvd_add_iff_right hg_part).mpr hg_lhs
    have hg_q : Nat.gcd (Nat.gcd (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d)) (Nat.gcd p (q + 1)) ∣ q :=
      dvd_trans hg_d hd_dvd_q
    exact (Nat.dvd_add_iff_right hg_q).mpr hg_q1
  have h_cop_f1_vq : Nat.Coprime (Nat.gcd (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d)) (Nat.gcd v_q z_q) := by
    rw [← h_gcd_p1q, Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h_det_id : (Q₂ * b + 2 * w_c * d) * P₃ + 2 * q = (Q₃ * b + 2 * s_c * d) * P₂ + b := by
      calc (Q₂ * b + 2 * w_c * d) * P₃ + 2 * q
          = ((Q₂ * b + P₂ * (2 * u_c)) + 2 * w_p) * P₃ + 2 * q := by rw [h_f1_wp_w]
        _ = (P₃ * Q₂) * b + P₂ * P₃ * (2 * u_c) + 2 * (P₃ * w_p + q) := by ring
        _ = (Q₃ * P₂ + 1) * b + P₂ * P₃ * (2 * u_c) + 2 * (P₂ * s_p) := by rw [h_det3, h_q]
        _ = ((Q₃ * b + P₃ * (2 * u_c)) + 2 * s_p) * P₂ + b := by ring
        _ = (Q₃ * b + 2 * s_c * d) * P₂ + b := by rw [← h_f1_wp_s]
    have hg_w : Nat.gcd (Nat.gcd (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d)) (Nat.gcd (p - 1) q) ∣ Q₂ * b + 2 * w_c * d :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hg_s : Nat.gcd (Nat.gcd (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d)) (Nat.gcd (p - 1) q) ∣ Q₃ * b + 2 * s_c * d :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hg_p1 : Nat.gcd (Nat.gcd (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d)) (Nat.gcd (p - 1) q) ∣ p - 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hg_q : Nat.gcd (Nat.gcd (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d)) (Nat.gcd (p - 1) q) ∣ q :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hg_lhs : Nat.gcd (Nat.gcd (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d)) (Nat.gcd (p - 1) q) ∣ (Q₂ * b + 2 * w_c * d) * P₃ + 2 * q :=
      dvd_add (dvd_mul_of_dvd_left hg_w P₃) (dvd_mul_of_dvd_right hg_q 2)
    have hg_part : Nat.gcd (Nat.gcd (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d)) (Nat.gcd (p - 1) q) ∣ (Q₃ * b + 2 * s_c * d) * P₂ :=
      dvd_mul_of_dvd_left hg_s P₂
    rw [h_det_id] at hg_lhs
    have hg_b : Nat.gcd (Nat.gcd (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d)) (Nat.gcd (p - 1) q) ∣ b :=
      (Nat.dvd_add_iff_right hg_part).mpr hg_lhs
    have hg_p : Nat.gcd (Nat.gcd (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d)) (Nat.gcd (p - 1) q) ∣ p - 1 + 1 := by
      rw [hp1]
      exact dvd_trans hg_b hb_dvd_p
    exact (Nat.dvd_add_iff_right hg_p1).mpr hg_p
  have h_cop_f2_vq : Nat.Coprime (Nat.gcd (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d)) (Nat.gcd v_q z_q) := by
    rw [← h_gcd_p1q, Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h_det_id : (Q₂ * b + 2 * v_c * d) * P₃ = ((Q₃ * b + 2 * z_c * d) * P₂ + 2 * q) + b := by
      have h_step : (Q₂ * b + 2 * v_c * d) * P₃ + 2 * (P₂ * s_p) =
          (((Q₃ * b + 2 * z_c * d) * P₂ + 2 * q) + b) + 2 * (P₂ * s_p) := by
        calc (Q₂ * b + 2 * v_c * d) * P₃ + 2 * (P₂ * s_p)
            = (Q₂ * b + 2 * v_c * d) * P₃ + 2 * (P₃ * w_p + q) := by rw [← h_q]
          _ = ((Q₂ * b + 2 * v_c * d) + 2 * w_p) * P₃ + 2 * q := by ring
          _ = (Q₂ * b + P₂ * (2 * r_c)) * P₃ + 2 * q := by rw [h_f2_wp_w]
          _ = (P₃ * Q₂) * b + P₂ * P₃ * (2 * r_c) + 2 * q := by ring
          _ = (Q₃ * P₂ + 1) * b + P₂ * P₃ * (2 * r_c) + 2 * q := by rw [h_det3]
          _ = (Q₃ * b + P₃ * (2 * r_c)) * P₂ + 2 * q + b := by ring
          _ = ((Q₃ * b + 2 * z_c * d) + 2 * s_p) * P₂ + 2 * q + b := by rw [← h_f2_wp_s]
          _ = (((Q₃ * b + 2 * z_c * d) * P₂ + 2 * q) + b) + 2 * (P₂ * s_p) := by ring
      exact Nat.add_right_cancel h_step
    have hg_w : Nat.gcd (Nat.gcd (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d)) (Nat.gcd (p - 1) q) ∣ Q₂ * b + 2 * v_c * d :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hg_s : Nat.gcd (Nat.gcd (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d)) (Nat.gcd (p - 1) q) ∣ Q₃ * b + 2 * z_c * d :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hg_p1 : Nat.gcd (Nat.gcd (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d)) (Nat.gcd (p - 1) q) ∣ p - 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hg_q : Nat.gcd (Nat.gcd (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d)) (Nat.gcd (p - 1) q) ∣ q :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hg_lhs : Nat.gcd (Nat.gcd (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d)) (Nat.gcd (p - 1) q) ∣ (Q₂ * b + 2 * v_c * d) * P₃ :=
      dvd_mul_of_dvd_left hg_w P₃
    have hg_part : Nat.gcd (Nat.gcd (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d)) (Nat.gcd (p - 1) q) ∣ (Q₃ * b + 2 * z_c * d) * P₂ + 2 * q :=
      dvd_add (dvd_mul_of_dvd_left hg_s P₂) (dvd_mul_of_dvd_right hg_q 2)
    rw [h_det_id] at hg_lhs
    have hg_b : Nat.gcd (Nat.gcd (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d)) (Nat.gcd (p - 1) q) ∣ b :=
      (Nat.dvd_add_iff_right hg_part).mpr hg_lhs
    have hg_p : Nat.gcd (Nat.gcd (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d)) (Nat.gcd (p - 1) q) ∣ p - 1 + 1 := by
      rw [hp1]
      exact dvd_trans hg_b hb_dvd_p
    exact (Nat.dvd_add_iff_right hg_p1).mpr hg_p
  have h_jg_e1_c : Nat.gcd (Nat.gcd (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd (2 * t_a + 1) (d + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    have h1 := (h_shift_pos (2 * w_a * b + P₂ * d) (2 * s_a * b + P₃ * d) (wbar_p + v_q) (sbar_p + z_q) 1).symm
    rw [one_mul, one_mul, h_e1_c_w, h_e1_c_s] at h1
    have h2 := h_inv_comb (2 * t_a + 1) (d + 1) 0
    rw [zero_mul, add_zero, zero_mul, add_zero] at h2
    exact h1.trans h2
  have h_jg_e2_c : Nat.gcd (Nat.gcd (2 * wbar_a * b + P₂ * d) (2 * sbar_a * b + P₃ * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd (2 * tbar_a - 1) (d - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    have h := h_inv_comb (2 * tbar_a - 1) (d - 1) 1
    rw [one_mul, one_mul, ← h_e2_c_w, ← h_e2_c_s] at h
    exact h
  have h_jg_f1_c : Nat.gcd (Nat.gcd (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd (b + 1) (2 * u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    have h1 := (h_shift_pos (Q₂ * b + 2 * w_c * d) (Q₃ * b + 2 * s_c * d) (wbar_p + v_q) (sbar_p + z_q) 1).symm
    rw [one_mul, one_mul, h_f1_c_w, h_f1_c_s] at h1
    have h2 := h_inv_comb (b + 1) (2 * u_c + 1) 0
    rw [zero_mul, add_zero, zero_mul, add_zero] at h2
    exact h1.trans h2
  have h_jg_f2_c : Nat.gcd (Nat.gcd (Q₂ * b + 2 * v_c * d) (Q₃ * b + 2 * z_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
      Nat.gcd (Nat.gcd (b - 1) (2 * r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    have h := h_inv_comb (b - 1) (2 * r_c - 1) 1
    rw [one_mul, one_mul, ← h_f2_c_w, ← h_f2_c_s] at h
    exact h
  -- 3. Exact cross-determinants of E₁, E₂, F₁, F₂ with (w_p, s_p)
  have h_det_e1_wp : (2 * w_a * b + P₂ * d) * s_p = (2 * s_a * b + P₃ * d) * w_p + 2 * p * t_a + q * d := by
    have h := h_univ_wp (2 * t_a) d
    calc (2 * w_a * b + P₂ * d) * s_p
        = ((Q₂ * (2 * t_a) + P₂ * d) + 2 * w_p) * s_p := by rw [h_e1_wp_w]
      _ = (Q₂ * (2 * t_a) + P₂ * d) * s_p + 2 * w_p * s_p := by ring
      _ = ((Q₃ * (2 * t_a) + P₃ * d) * w_p + p * (2 * t_a) + q * d) + 2 * w_p * s_p := by rw [h]
      _ = ((Q₃ * (2 * t_a) + P₃ * d) + 2 * s_p) * w_p + 2 * p * t_a + q * d := by ring
      _ = (2 * s_a * b + P₃ * d) * w_p + 2 * p * t_a + q * d := by rw [← h_e1_wp_s]
  have h_det_e2_wp : (2 * wbar_a * b + P₂ * d) * s_p = (2 * sbar_a * b + P₃ * d) * w_p + 2 * p * tbar_a + q * d := by
    have h := h_univ_wp (2 * tbar_a) d
    have h_step : (2 * wbar_a * b + P₂ * d) * s_p + 2 * w_p * s_p =
        ((2 * sbar_a * b + P₃ * d) * w_p + 2 * p * tbar_a + q * d) + 2 * w_p * s_p := by
      calc (2 * wbar_a * b + P₂ * d) * s_p + 2 * w_p * s_p
          = ((2 * wbar_a * b + P₂ * d) + 2 * w_p) * s_p := by ring
        _ = (Q₂ * (2 * tbar_a) + P₂ * d) * s_p := by rw [h_e2_wp_w]
        _ = (Q₃ * (2 * tbar_a) + P₃ * d) * w_p + p * (2 * tbar_a) + q * d := h
        _ = ((2 * sbar_a * b + P₃ * d) + 2 * s_p) * w_p + p * (2 * tbar_a) + q * d := by rw [← h_e2_wp_s]
        _ = ((2 * sbar_a * b + P₃ * d) * w_p + 2 * p * tbar_a + q * d) + 2 * w_p * s_p := by ring
    exact Nat.add_right_cancel h_step
  have h_det_f1_wp : (Q₂ * b + 2 * w_c * d) * s_p = (Q₃ * b + 2 * s_c * d) * w_p + p * b + 2 * q * u_c := by
    have h := h_univ_wp b (2 * u_c)
    calc (Q₂ * b + 2 * w_c * d) * s_p
        = ((Q₂ * b + P₂ * (2 * u_c)) + 2 * w_p) * s_p := by rw [h_f1_wp_w]
      _ = (Q₂ * b + P₂ * (2 * u_c)) * s_p + 2 * w_p * s_p := by ring
      _ = ((Q₃ * b + P₃ * (2 * u_c)) * w_p + p * b + q * (2 * u_c)) + 2 * w_p * s_p := by rw [h]
      _ = ((Q₃ * b + P₃ * (2 * u_c)) + 2 * s_p) * w_p + p * b + 2 * q * u_c := by ring
      _ = (Q₃ * b + 2 * s_c * d) * w_p + p * b + 2 * q * u_c := by rw [← h_f1_wp_s]
  have h_det_f2_wp : (Q₂ * b + 2 * v_c * d) * s_p = (Q₃ * b + 2 * z_c * d) * w_p + p * b + 2 * q * r_c := by
    have h := h_univ_wp b (2 * r_c)
    have h_step : (Q₂ * b + 2 * v_c * d) * s_p + 2 * w_p * s_p =
        ((Q₃ * b + 2 * z_c * d) * w_p + p * b + 2 * q * r_c) + 2 * w_p * s_p := by
      calc (Q₂ * b + 2 * v_c * d) * s_p + 2 * w_p * s_p
          = ((Q₂ * b + 2 * v_c * d) + 2 * w_p) * s_p := by ring
        _ = (Q₂ * b + P₂ * (2 * r_c)) * s_p := by rw [h_f2_wp_w]
        _ = (Q₃ * b + P₃ * (2 * r_c)) * w_p + p * b + q * (2 * r_c) := h
        _ = ((Q₃ * b + 2 * z_c * d) + 2 * s_p) * w_p + p * b + q * (2 * r_c) := by rw [← h_f2_wp_s]
        _ = ((Q₃ * b + 2 * z_c * d) * w_p + p * b + 2 * q * r_c) + 2 * w_p * s_p := by ring
    exact Nat.add_right_cancel h_step
  -- 4. Exact cross-determinants of E₁, E₂, F₁, F₂ with (wbar_p + v_q, sbar_p + z_q)
  have h_det_e1_c : (2 * s_a * b + P₃ * d) * (wbar_p + v_q) =
      (2 * w_a * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * (2 * t_a + 1) + (2 * q + 1) * (d + 1) := by
    have h := h_univ_comb (2 * t_a + 1) (d + 1)
    have h_step : (2 * s_a * b + P₃ * d) * (wbar_p + v_q) + (sbar_p + z_q) * (wbar_p + v_q) =
        ((2 * w_a * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * (2 * t_a + 1) + (2 * q + 1) * (d + 1)) +
          (sbar_p + z_q) * (wbar_p + v_q) := by
      calc (2 * s_a * b + P₃ * d) * (wbar_p + v_q) + (sbar_p + z_q) * (wbar_p + v_q)
          = ((2 * s_a * b + P₃ * d) + (sbar_p + z_q)) * (wbar_p + v_q) := by ring
        _ = (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (wbar_p + v_q) := by rw [h_e1_c_s]
        _ = (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (sbar_p + z_q) + (2 * p - 1) * (2 * t_a + 1) + (2 * q + 1) * (d + 1) := h
        _ = ((2 * w_a * b + P₂ * d) + (wbar_p + v_q)) * (sbar_p + z_q) + (2 * p - 1) * (2 * t_a + 1) + (2 * q + 1) * (d + 1) := by rw [← h_e1_c_w]
        _ = ((2 * w_a * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * (2 * t_a + 1) + (2 * q + 1) * (d + 1)) +
              (sbar_p + z_q) * (wbar_p + v_q) := by ring
    exact Nat.add_right_cancel h_step
  have h_det_e2_c : (2 * sbar_a * b + P₃ * d) * (wbar_p + v_q) =
      (2 * wbar_a * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * (2 * tbar_a - 1) + (2 * q + 1) * (d - 1) := by
    have h := h_univ_comb (2 * tbar_a - 1) (d - 1)
    calc (2 * sbar_a * b + P₃ * d) * (wbar_p + v_q)
        = ((Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) + (sbar_p + z_q)) * (wbar_p + v_q) := by rw [h_e2_c_s]
      _ = (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (wbar_p + v_q) + (sbar_p + z_q) * (wbar_p + v_q) := by ring
      _ = ((Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (sbar_p + z_q) + (2 * p - 1) * (2 * tbar_a - 1) + (2 * q + 1) * (d - 1)) +
            (sbar_p + z_q) * (wbar_p + v_q) := by rw [h]
      _ = ((Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + (wbar_p + v_q)) * (sbar_p + z_q) + (2 * p - 1) * (2 * tbar_a - 1) + (2 * q + 1) * (d - 1) := by ring
      _ = (2 * wbar_a * b + P₂ * d) * (sbar_p + z_q) + (2 * p - 1) * (2 * tbar_a - 1) + (2 * q + 1) * (d - 1) := by rw [← h_e2_c_w]
  have h_det_f1_c : (Q₃ * b + 2 * s_c * d) * (wbar_p + v_q) =
      (Q₂ * b + 2 * w_c * d) * (sbar_p + z_q) + (2 * p - 1) * (b + 1) + (2 * q + 1) * (2 * u_c + 1) := by
    have h := h_univ_comb (b + 1) (2 * u_c + 1)
    have h_step : (Q₃ * b + 2 * s_c * d) * (wbar_p + v_q) + (sbar_p + z_q) * (wbar_p + v_q) =
        ((Q₂ * b + 2 * w_c * d) * (sbar_p + z_q) + (2 * p - 1) * (b + 1) + (2 * q + 1) * (2 * u_c + 1)) +
          (sbar_p + z_q) * (wbar_p + v_q) := by
      calc (Q₃ * b + 2 * s_c * d) * (wbar_p + v_q) + (sbar_p + z_q) * (wbar_p + v_q)
          = ((Q₃ * b + 2 * s_c * d) + (sbar_p + z_q)) * (wbar_p + v_q) := by ring
        _ = (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) * (wbar_p + v_q) := by rw [h_f1_c_s]
        _ = (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) * (sbar_p + z_q) + (2 * p - 1) * (b + 1) + (2 * q + 1) * (2 * u_c + 1) := h
        _ = ((Q₂ * b + 2 * w_c * d) + (wbar_p + v_q)) * (sbar_p + z_q) + (2 * p - 1) * (b + 1) + (2 * q + 1) * (2 * u_c + 1) := by rw [← h_f1_c_w]
        _ = ((Q₂ * b + 2 * w_c * d) * (sbar_p + z_q) + (2 * p - 1) * (b + 1) + (2 * q + 1) * (2 * u_c + 1)) +
              (sbar_p + z_q) * (wbar_p + v_q) := by ring
    exact Nat.add_right_cancel h_step
  have h_det_f2_c : (Q₃ * b + 2 * z_c * d) * (wbar_p + v_q) =
      (Q₂ * b + 2 * v_c * d) * (sbar_p + z_q) + (2 * p - 1) * (b - 1) + (2 * q + 1) * (2 * r_c - 1) := by
    have h := h_univ_comb (b - 1) (2 * r_c - 1)
    calc (Q₃ * b + 2 * z_c * d) * (wbar_p + v_q)
        = ((Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q)) * (wbar_p + v_q) := by rw [h_f2_c_s]
      _ = (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) * (wbar_p + v_q) + (sbar_p + z_q) * (wbar_p + v_q) := by ring
      _ = ((Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) * (sbar_p + z_q) + (2 * p - 1) * (b - 1) + (2 * q + 1) * (2 * r_c - 1)) +
            (sbar_p + z_q) * (wbar_p + v_q) := by rw [h]
      _ = ((Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q)) * (sbar_p + z_q) + (2 * p - 1) * (b - 1) + (2 * q + 1) * (2 * r_c - 1) := by ring
      _ = (Q₂ * b + 2 * v_c * d) * (sbar_p + z_q) + (2 * p - 1) * (b - 1) + (2 * q + 1) * (2 * r_c - 1) := by rw [← h_f2_c_w]
  exact ⟨⟨⟨⟨h_e1_wp_w, h_e1_wp_s⟩, ⟨h_e2_wp_w, h_e2_wp_s⟩,
           ⟨h_f1_wp_w, h_f1_wp_s⟩, ⟨h_f2_wp_w, h_f2_wp_s⟩⟩,
          ⟨⟨h_e1_c_w, h_e1_c_s⟩, ⟨h_e2_c_w, h_e2_c_s⟩,
           ⟨h_f1_c_w, h_f1_c_s⟩, ⟨h_f2_c_w, h_f2_c_s⟩⟩⟩,
         ⟨⟨⟨h_jg_e1_wp, h_jg_e2_wp, h_jg_f1_wp, h_jg_f2_wp⟩,
           ⟨h_cop_e1_wb, h_cop_e2_wb, h_cop_f1_vq, h_cop_f2_vq⟩⟩,
          ⟨h_jg_e1_c, h_jg_e2_c, h_jg_f1_c, h_jg_f2_c⟩⟩,
         ⟨h_det_e1_wp, h_det_e2_wp, h_det_f1_wp, h_det_f2_wp⟩,
         ⟨h_det_e1_c, h_det_e2_c, h_det_f1_c, h_det_f2_c⟩⟩
