import Submission.DoubledRemainderLattice

set_option linter.style.moduleDocstring false

open scoped Real

namespace Erdos972

/-- **Three-Layer Cross-Branch GCDs and Product Divisibility Synthesis (Theorem 286)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`,
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Cross-Branch Inter-Layer Linear Combinations**:
   - `U₁⁰ + U₂° = U₂⁰ + U₁° = (b + 1) * (Q₂, Q₃)` and `W₁⁰ + W₂° = W₂⁰ + W₁° = (d + 1) * (P₂, P₃)`,
   - `2 * U₁⁰ + U₂ = 2 * U₂⁰ + U₁ = (2 * b + 1) * (Q₂, Q₃)` and `2 * W₁⁰ + W₂ = 2 * W₂⁰ + W₁ = (2 * d + 1) * (P₂, P₃)`,
   - `2 * U₁° + U₂ = 2 * U₂° + U₁ = (2 * b + 3) * (Q₂, Q₃)` and `2 * W₁° + W₂ = 2 * W₂° + W₁ = (2 * d + 3) * (P₂, P₃)`.
2. **Exact Cross-Branch Inter-Layer Joint GCD Laws (Layer 0 with Layer 1 and Layer 2)**:
   - `gcd(gcd(U₁⁰), gcd(U₂°)) = gcd(a, gcd(q_a, b + 1)) = gcd(p, gcd(q_a, b + 1))`,
   - `gcd(gcd(U₂⁰), gcd(U₁°)) = gcd(a, gcd(q_a + 1, b + 1)) = gcd(p, gcd(q_a + 1, b + 1))`,
   - `gcd(gcd(W₁⁰), gcd(W₂°)) = gcd(c, gcd(p_c, d + 1)) = gcd(q, gcd(p_c, d + 1))`,
   - `gcd(gcd(W₂⁰), gcd(W₁°)) = gcd(c, gcd(k_c, d + 1)) = gcd(q, gcd(k_c, d + 1))`,
   - `gcd(gcd(U₁⁰), gcd(U₂)) = gcd(a, gcd(q_a, 2 * b + 1)) = gcd(p, gcd(q_a, 2 * b + 1))`,
   - `gcd(gcd(U₂⁰), gcd(U₁)) = gcd(a, gcd(q_a + 1, 2 * b + 1)) = gcd(p, gcd(q_a + 1, 2 * b + 1))`,
   - `gcd(gcd(W₁⁰), gcd(W₂)) = gcd(c, gcd(p_c, 2 * d + 1)) = gcd(q, gcd(p_c, 2 * d + 1))`,
   - `gcd(gcd(W₂⁰), gcd(W₁)) = gcd(c, gcd(k_c, 2 * d + 1)) = gcd(q, gcd(k_c, 2 * d + 1))`.
3. **Exact Cross-Branch Inter-Layer Joint GCD Laws (Layer 1 with Layer 2)**:
   - `gcd(gcd(U₁°), gcd(U₂)) = gcd(gcd(U₁°), 2 * b + 3) = gcd(gcd(U₂), 2 * b + 3)`,
   - `gcd(gcd(U₂°), gcd(U₁)) = gcd(gcd(U₂°), 2 * b + 3) = gcd(gcd(U₁), 2 * b + 3)`,
   - `gcd(gcd(W₁°), gcd(W₂)) = gcd(gcd(W₁°), 2 * d + 3) = gcd(gcd(W₂), 2 * d + 3)`,
   - `gcd(gcd(W₂°), gcd(W₁)) = gcd(gcd(W₂°), 2 * d + 3) = gcd(gcd(W₁), 2 * d + 3)`.
4. **Universal Three-Layer Product Divisibility Laws**:
   - `gcd(a, q_a) * gcd(U₁°) * gcd(U₁) ∣ a` and `gcd(U₁⁰) * gcd(U₁°) * gcd(U₁) ∣ p`,
   - `gcd(a, q_a + 1) * gcd(U₂°) * gcd(U₂) ∣ a` and `gcd(U₂⁰) * gcd(U₂°) * gcd(U₂) ∣ p`,
   - `gcd(c, p_c) * gcd(W₁°) * gcd(W₁) ∣ c` and `gcd(W₁⁰) * gcd(W₁°) * gcd(W₁) ∣ q`,
   - `gcd(c, k_c) * gcd(W₂°) * gcd(W₂) ∣ c` and `gcd(W₂⁰) * gcd(W₂°) * gcd(W₂) ∣ q`,
   - `gcd(a, q_a) * gcd(a, q_a + 1) ∣ a` and `b * gcd(a, q_a) * gcd(a, q_a + 1) ∣ p`,
   - `gcd(c, k_c) * gcd(c, p_c) ∣ c` and `d * gcd(c, k_c) * gcd(c, p_c) ∣ q`. -/
theorem three_layer_cross_branch_gcds_and_product_divisibility_of_lt_Q₃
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
    -- 1. Cross-branch inter-layer linear combinations
    (((((w_a * b + (wbar_a * b + Q₂) = (b + 1) * Q₂ ∧
         s_a * b + (sbar_a * b + Q₃) = (b + 1) * Q₃) ∧
        (wbar_a * b + (w_a * b + Q₂) = (b + 1) * Q₂ ∧
         sbar_a * b + (s_a * b + Q₃) = (b + 1) * Q₃)) ∧
       ((w_c * d + (v_c * d + P₂) = (d + 1) * P₂ ∧
         s_c * d + (z_c * d + P₃) = (d + 1) * P₃) ∧
        (v_c * d + (w_c * d + P₂) = (d + 1) * P₂ ∧
         z_c * d + (s_c * d + P₃) = (d + 1) * P₃))) ∧
      (((2 * (w_a * b) + (2 * wbar_a * b + Q₂) = (2 * b + 1) * Q₂ ∧
         2 * (s_a * b) + (2 * sbar_a * b + Q₃) = (2 * b + 1) * Q₃) ∧
        (2 * (wbar_a * b) + (2 * w_a * b + Q₂) = (2 * b + 1) * Q₂ ∧
         2 * (sbar_a * b) + (2 * s_a * b + Q₃) = (2 * b + 1) * Q₃)) ∧
       ((2 * (w_c * d) + (2 * v_c * d + P₂) = (2 * d + 1) * P₂ ∧
         2 * (s_c * d) + (2 * z_c * d + P₃) = (2 * d + 1) * P₃) ∧
        (2 * (v_c * d) + (2 * w_c * d + P₂) = (2 * d + 1) * P₂ ∧
         2 * (z_c * d) + (2 * s_c * d + P₃) = (2 * d + 1) * P₃)))) ∧
     (((2 * (w_a * b + Q₂) + (2 * wbar_a * b + Q₂) = (2 * b + 3) * Q₂ ∧
        2 * (s_a * b + Q₃) + (2 * sbar_a * b + Q₃) = (2 * b + 3) * Q₃) ∧
       (2 * (wbar_a * b + Q₂) + (2 * w_a * b + Q₂) = (2 * b + 3) * Q₂ ∧
        2 * (sbar_a * b + Q₃) + (2 * s_a * b + Q₃) = (2 * b + 3) * Q₃)) ∧
      ((2 * (w_c * d + P₂) + (2 * v_c * d + P₂) = (2 * d + 3) * P₂ ∧
        2 * (s_c * d + P₃) + (2 * z_c * d + P₃) = (2 * d + 3) * P₃) ∧
       (2 * (v_c * d + P₂) + (2 * w_c * d + P₂) = (2 * d + 3) * P₂ ∧
        2 * (z_c * d + P₃) + (2 * s_c * d + P₃) = (2 * d + 3) * P₃)))) ∧
    -- 2. Exact cross-branch inter-layer joint GCD laws (Layer 0 with Layer 1 and Layer 2)
    (((((Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) =
           Nat.gcd a (Nat.gcd q_a (b + 1)) ∧
         Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) =
           Nat.gcd p (Nat.gcd q_a (b + 1))) ∧
        (Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) =
           Nat.gcd a (Nat.gcd (q_a + 1) (b + 1)) ∧
         Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) =
           Nat.gcd p (Nat.gcd (q_a + 1) (b + 1)))) ∧
       ((Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) =
           Nat.gcd c (Nat.gcd p_c (d + 1)) ∧
         Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) =
           Nat.gcd q (Nat.gcd p_c (d + 1))) ∧
        (Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) =
           Nat.gcd c (Nat.gcd k_c (d + 1)) ∧
         Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) =
           Nat.gcd q (Nat.gcd k_c (d + 1))))) ∧
      (((Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
           (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) =
           Nat.gcd a (Nat.gcd q_a (2 * b + 1)) ∧
         Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
           (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) =
           Nat.gcd p (Nat.gcd q_a (2 * b + 1))) ∧
        (Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
           (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) =
           Nat.gcd a (Nat.gcd (q_a + 1) (2 * b + 1)) ∧
         Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
           (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) =
           Nat.gcd p (Nat.gcd (q_a + 1) (2 * b + 1)))) ∧
       ((Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
           (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
           Nat.gcd c (Nat.gcd p_c (2 * d + 1)) ∧
         Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
           (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
           Nat.gcd q (Nat.gcd p_c (2 * d + 1))) ∧
        (Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
           (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) =
           Nat.gcd c (Nat.gcd k_c (2 * d + 1)) ∧
         Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
           (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) =
           Nat.gcd q (Nat.gcd k_c (2 * d + 1))))))) ∧
    -- 3. Exact cross-branch inter-layer joint GCD laws (Layer 1 with Layer 2)
    (((Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
         (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) =
         Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (2 * b + 3) ∧
       Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
         (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) =
         Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * b + 3)) ∧
      (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
         (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) =
         Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (2 * b + 3) ∧
       Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
         (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) =
         Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * b + 3))) ∧
     ((Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
         (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
         Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (2 * d + 3) ∧
       Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
         (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
         Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * d + 3)) ∧
      (Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
         (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) =
         Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) (2 * d + 3) ∧
       Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
         (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) =
         Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * d + 3)))) ∧
    -- 4. Universal three-layer product divisibility laws
    ((((Nat.gcd a q_a * Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) *
          Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) ∣ a ∧
        Nat.gcd (w_a * b) (s_a * b) * Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) *
          Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) ∣ p) ∧
       (Nat.gcd a (q_a + 1) * Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) *
          Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) ∣ a ∧
        Nat.gcd (wbar_a * b) (sbar_a * b) * Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) *
          Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) ∣ p)) ∧
      ((Nat.gcd c p_c * Nat.gcd (w_c * d + P₂) (s_c * d + P₃) *
          Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) ∣ c ∧
        Nat.gcd (w_c * d) (s_c * d) * Nat.gcd (w_c * d + P₂) (s_c * d + P₃) *
          Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) ∣ q) ∧
       (Nat.gcd c k_c * Nat.gcd (v_c * d + P₂) (z_c * d + P₃) *
          Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ c ∧
        Nat.gcd (v_c * d) (z_c * d) * Nat.gcd (v_c * d + P₂) (z_c * d + P₃) *
          Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ q))) ∧
     ((Nat.gcd a q_a * Nat.gcd a (q_a + 1) ∣ a ∧
       b * Nat.gcd a q_a * Nat.gcd a (q_a + 1) ∣ p) ∧
      (Nat.gcd c k_c * Nat.gcd c p_c ∣ c ∧
       d * Nat.gcd c k_c * Nat.gcd c p_c ∣ q))) := by
  intro q q_a w_a s_a wbar_a sbar_a k_c p_c v_c z_c w_c s_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by
    by_contra h_le
    have h0 : P₃ = 0 := Nat.le_zero.mp (Nat.not_lt.mp h_le)
    have h_det0 : 0 = Q₃ * P₂ + 1 := by
      calc 0 = 0 * Q₂ := by ring
        _ = P₃ * Q₂ := by rw [h0]
        _ = Q₃ * P₂ + 1 := h_det3
    exact Nat.succ_ne_zero (Q₃ * P₂) h_det0.symm
  have h_wbar_a : w_a + wbar_a = Q₂ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₂))
  have h_sbar_a : s_a + sbar_a = Q₃ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₃))
  have h_wc_vc : w_c + v_c = P₂ := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hP₂))
  have h_sc_zc : s_c + z_c = P₃ := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hP₃))
  have h_opp_u_w : w_a * b + wbar_a * b = b * Q₂ := by
    calc w_a * b + wbar_a * b = b * (w_a + wbar_a) := by ring
      _ = b * Q₂ := by rw [h_wbar_a]
  have h_opp_u_s : s_a * b + sbar_a * b = b * Q₃ := by
    calc s_a * b + sbar_a * b = b * (s_a + sbar_a) := by ring
      _ = b * Q₃ := by rw [h_sbar_a]
  have h_opp_w_w : w_c * d + v_c * d = d * P₂ := by
    calc w_c * d + v_c * d = d * (w_c + v_c) := by ring
      _ = d * P₂ := by rw [h_wc_vc]
  have h_opp_w_s : s_c * d + z_c * d = d * P₃ := by
    calc s_c * d + z_c * d = d * (s_c + z_c) := by ring
      _ = d * P₃ := by rw [h_sc_zc]
  -- 1. Cross-branch inter-layer linear combinations
  have h_l01_u12_w : w_a * b + (wbar_a * b + Q₂) = (b + 1) * Q₂ := by
    calc w_a * b + (wbar_a * b + Q₂) = (w_a * b + wbar_a * b) + Q₂ := by ring
      _ = b * Q₂ + Q₂ := by rw [h_opp_u_w]
      _ = (b + 1) * Q₂ := by ring
  have h_l01_u12_s : s_a * b + (sbar_a * b + Q₃) = (b + 1) * Q₃ := by
    calc s_a * b + (sbar_a * b + Q₃) = (s_a * b + sbar_a * b) + Q₃ := by ring
      _ = b * Q₃ + Q₃ := by rw [h_opp_u_s]
      _ = (b + 1) * Q₃ := by ring
  have h_l01_u21_w : wbar_a * b + (w_a * b + Q₂) = (b + 1) * Q₂ := by
    calc wbar_a * b + (w_a * b + Q₂) = w_a * b + (wbar_a * b + Q₂) := by ring
      _ = (b + 1) * Q₂ := h_l01_u12_w
  have h_l01_u21_s : sbar_a * b + (s_a * b + Q₃) = (b + 1) * Q₃ := by
    calc sbar_a * b + (s_a * b + Q₃) = s_a * b + (sbar_a * b + Q₃) := by ring
      _ = (b + 1) * Q₃ := h_l01_u12_s
  have h_l01_w12_w : w_c * d + (v_c * d + P₂) = (d + 1) * P₂ := by
    calc w_c * d + (v_c * d + P₂) = (w_c * d + v_c * d) + P₂ := by ring
      _ = d * P₂ + P₂ := by rw [h_opp_w_w]
      _ = (d + 1) * P₂ := by ring
  have h_l01_w12_s : s_c * d + (z_c * d + P₃) = (d + 1) * P₃ := by
    calc s_c * d + (z_c * d + P₃) = (s_c * d + z_c * d) + P₃ := by ring
      _ = d * P₃ + P₃ := by rw [h_opp_w_s]
      _ = (d + 1) * P₃ := by ring
  have h_l01_w21_w : v_c * d + (w_c * d + P₂) = (d + 1) * P₂ := by
    calc v_c * d + (w_c * d + P₂) = w_c * d + (v_c * d + P₂) := by ring
      _ = (d + 1) * P₂ := h_l01_w12_w
  have h_l01_w21_s : z_c * d + (s_c * d + P₃) = (d + 1) * P₃ := by
    calc z_c * d + (s_c * d + P₃) = s_c * d + (z_c * d + P₃) := by ring
      _ = (d + 1) * P₃ := h_l01_w12_s
  have h_l02_u12_w : 2 * (w_a * b) + (2 * wbar_a * b + Q₂) = (2 * b + 1) * Q₂ := by
    calc 2 * (w_a * b) + (2 * wbar_a * b + Q₂) = 2 * (w_a * b + wbar_a * b) + Q₂ := by ring
      _ = 2 * (b * Q₂) + Q₂ := by rw [h_opp_u_w]
      _ = (2 * b + 1) * Q₂ := by ring
  have h_l02_u12_s : 2 * (s_a * b) + (2 * sbar_a * b + Q₃) = (2 * b + 1) * Q₃ := by
    calc 2 * (s_a * b) + (2 * sbar_a * b + Q₃) = 2 * (s_a * b + sbar_a * b) + Q₃ := by ring
      _ = 2 * (b * Q₃) + Q₃ := by rw [h_opp_u_s]
      _ = (2 * b + 1) * Q₃ := by ring
  have h_l02_u21_w : 2 * (wbar_a * b) + (2 * w_a * b + Q₂) = (2 * b + 1) * Q₂ := by
    calc 2 * (wbar_a * b) + (2 * w_a * b + Q₂) = 2 * (w_a * b) + (2 * wbar_a * b + Q₂) := by ring
      _ = (2 * b + 1) * Q₂ := h_l02_u12_w
  have h_l02_u21_s : 2 * (sbar_a * b) + (2 * s_a * b + Q₃) = (2 * b + 1) * Q₃ := by
    calc 2 * (sbar_a * b) + (2 * s_a * b + Q₃) = 2 * (s_a * b) + (2 * sbar_a * b + Q₃) := by ring
      _ = (2 * b + 1) * Q₃ := h_l02_u12_s
  have h_l02_w12_w : 2 * (w_c * d) + (2 * v_c * d + P₂) = (2 * d + 1) * P₂ := by
    calc 2 * (w_c * d) + (2 * v_c * d + P₂) = 2 * (w_c * d + v_c * d) + P₂ := by ring
      _ = 2 * (d * P₂) + P₂ := by rw [h_opp_w_w]
      _ = (2 * d + 1) * P₂ := by ring
  have h_l02_w12_s : 2 * (s_c * d) + (2 * z_c * d + P₃) = (2 * d + 1) * P₃ := by
    calc 2 * (s_c * d) + (2 * z_c * d + P₃) = 2 * (s_c * d + z_c * d) + P₃ := by ring
      _ = 2 * (d * P₃) + P₃ := by rw [h_opp_w_s]
      _ = (2 * d + 1) * P₃ := by ring
  have h_l02_w21_w : 2 * (v_c * d) + (2 * w_c * d + P₂) = (2 * d + 1) * P₂ := by
    calc 2 * (v_c * d) + (2 * w_c * d + P₂) = 2 * (w_c * d) + (2 * v_c * d + P₂) := by ring
      _ = (2 * d + 1) * P₂ := h_l02_w12_w
  have h_l02_w21_s : 2 * (z_c * d) + (2 * s_c * d + P₃) = (2 * d + 1) * P₃ := by
    calc 2 * (z_c * d) + (2 * s_c * d + P₃) = 2 * (s_c * d) + (2 * z_c * d + P₃) := by ring
      _ = (2 * d + 1) * P₃ := h_l02_w12_s
  have h_l12_u12_w : 2 * (w_a * b + Q₂) + (2 * wbar_a * b + Q₂) = (2 * b + 3) * Q₂ := by
    calc 2 * (w_a * b + Q₂) + (2 * wbar_a * b + Q₂)
        = (2 * (w_a * b) + (2 * wbar_a * b + Q₂)) + 2 * Q₂ := by ring
      _ = (2 * b + 1) * Q₂ + 2 * Q₂ := by rw [h_l02_u12_w]
      _ = (2 * b + 3) * Q₂ := by ring
  have h_l12_u12_s : 2 * (s_a * b + Q₃) + (2 * sbar_a * b + Q₃) = (2 * b + 3) * Q₃ := by
    calc 2 * (s_a * b + Q₃) + (2 * sbar_a * b + Q₃)
        = (2 * (s_a * b) + (2 * sbar_a * b + Q₃)) + 2 * Q₃ := by ring
      _ = (2 * b + 1) * Q₃ + 2 * Q₃ := by rw [h_l02_u12_s]
      _ = (2 * b + 3) * Q₃ := by ring
  have h_l12_u21_w : 2 * (wbar_a * b + Q₂) + (2 * w_a * b + Q₂) = (2 * b + 3) * Q₂ := by
    calc 2 * (wbar_a * b + Q₂) + (2 * w_a * b + Q₂)
        = 2 * (w_a * b + Q₂) + (2 * wbar_a * b + Q₂) := by ring
      _ = (2 * b + 3) * Q₂ := h_l12_u12_w
  have h_l12_u21_s : 2 * (sbar_a * b + Q₃) + (2 * s_a * b + Q₃) = (2 * b + 3) * Q₃ := by
    calc 2 * (sbar_a * b + Q₃) + (2 * s_a * b + Q₃)
        = 2 * (s_a * b + Q₃) + (2 * sbar_a * b + Q₃) := by ring
      _ = (2 * b + 3) * Q₃ := h_l12_u12_s
  have h_l12_w12_w : 2 * (w_c * d + P₂) + (2 * v_c * d + P₂) = (2 * d + 3) * P₂ := by
    calc 2 * (w_c * d + P₂) + (2 * v_c * d + P₂)
        = (2 * (w_c * d) + (2 * v_c * d + P₂)) + 2 * P₂ := by ring
      _ = (2 * d + 1) * P₂ + 2 * P₂ := by rw [h_l02_w12_w]
      _ = (2 * d + 3) * P₂ := by ring
  have h_l12_w12_s : 2 * (s_c * d + P₃) + (2 * z_c * d + P₃) = (2 * d + 3) * P₃ := by
    calc 2 * (s_c * d + P₃) + (2 * z_c * d + P₃)
        = (2 * (s_c * d) + (2 * z_c * d + P₃)) + 2 * P₃ := by ring
      _ = (2 * d + 1) * P₃ + 2 * P₃ := by rw [h_l02_w12_s]
      _ = (2 * d + 3) * P₃ := by ring
  have h_l12_w21_w : 2 * (v_c * d + P₂) + (2 * w_c * d + P₂) = (2 * d + 3) * P₂ := by
    calc 2 * (v_c * d + P₂) + (2 * w_c * d + P₂)
        = 2 * (w_c * d + P₂) + (2 * v_c * d + P₂) := by ring
      _ = (2 * d + 3) * P₂ := h_l12_w12_w
  have h_l12_w21_s : 2 * (z_c * d + P₃) + (2 * s_c * d + P₃) = (2 * d + 3) * P₃ := by
    calc 2 * (z_c * d + P₃) + (2 * s_c * d + P₃)
        = 2 * (s_c * d + P₃) + (2 * z_c * d + P₃) := by ring
      _ = (2 * d + 3) * P₃ := h_l12_w12_s
  -- Helper lemmas for sum-to-convergent GCDs
  have h_gcd_sum_Q : ∀ X Y R S K : ℕ,
      X + R = K * Q₂ → Y + S = K * Q₃ →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd (Nat.gcd X Y) K ∧
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd (Nat.gcd R S) K := by
    intro X Y R S K hX hY
    have h_detK : K * P₃ * Q₂ = K * P₂ * Q₃ + K := by
      calc K * P₃ * Q₂ = K * (P₃ * Q₂) := by ring
        _ = K * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = K * P₂ * Q₃ + K := by ring
    have h_dvd_K : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K := by
      have hX_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hR_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ R :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hS_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ S :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hKQ₂ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * Q₂ := hX ▸ dvd_add hX_dvd hR_dvd
      have hKQ₃ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * Q₃ := hY ▸ dvd_add hY_dvd hS_dvd
      have h1 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₃ * Q₂ := by
        have h_eq : K * P₃ * Q₂ = (K * Q₂) * P₃ := by ring
        rw [h_eq]; exact dvd_mul_of_dvd_left hKQ₂ P₃
      have h2 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₂ * Q₃ := by
        have h_eq : K * P₂ * Q₃ = (K * Q₃) * P₂ := by ring
        rw [h_eq]; exact dvd_mul_of_dvd_left hKQ₃ P₂
      exact (Nat.dvd_add_right h2).mp (h_detK ▸ h1)
    refine ⟨Nat.dvd_antisymm ?_ ?_, Nat.dvd_antisymm ?_ ?_⟩
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h_dvd_K
    · have hX_dvd : Nat.gcd (Nat.gcd X Y) K ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) K ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hK_dvd : Nat.gcd (Nat.gcd X Y) K ∣ K := Nat.gcd_dvd_right _ _
      have hR : Nat.gcd (Nat.gcd X Y) K ∣ R :=
        (Nat.dvd_add_right hX_dvd).mp (hX.symm ▸ dvd_mul_of_dvd_left hK_dvd Q₂)
      have hS : Nat.gcd (Nat.gcd X Y) K ∣ S :=
        (Nat.dvd_add_right hY_dvd).mp (hY.symm ▸ dvd_mul_of_dvd_left hK_dvd Q₃)
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd hR hS)
    · exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) h_dvd_K
    · have hR_dvd : Nat.gcd (Nat.gcd R S) K ∣ R :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hS_dvd : Nat.gcd (Nat.gcd R S) K ∣ S :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hK_dvd : Nat.gcd (Nat.gcd R S) K ∣ K := Nat.gcd_dvd_right _ _
      have hX_dvd : Nat.gcd (Nat.gcd R S) K ∣ X :=
        (Nat.dvd_add_left hR_dvd).mp (hX.symm ▸ dvd_mul_of_dvd_left hK_dvd Q₂)
      have hY_dvd : Nat.gcd (Nat.gcd R S) K ∣ Y :=
        (Nat.dvd_add_left hS_dvd).mp (hY.symm ▸ dvd_mul_of_dvd_left hK_dvd Q₃)
      exact Nat.dvd_gcd (Nat.dvd_gcd hX_dvd hY_dvd) (Nat.gcd_dvd_left _ _)
  have h_gcd_sum_P : ∀ X Y R S K : ℕ,
      X + R = K * P₂ → Y + S = K * P₃ →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd (Nat.gcd X Y) K ∧
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd (Nat.gcd R S) K := by
    intro X Y R S K hX hY
    have h_detK : K * P₃ * Q₂ = K * P₂ * Q₃ + K := by
      calc K * P₃ * Q₂ = K * (P₃ * Q₂) := by ring
        _ = K * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = K * P₂ * Q₃ + K := by ring
    have h_dvd_K : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K := by
      have hX_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hR_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ R :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hS_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ S :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hKP₂ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₂ := hX ▸ dvd_add hX_dvd hR_dvd
      have hKP₃ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₃ := hY ▸ dvd_add hY_dvd hS_dvd
      have h1 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₃ * Q₂ := by
        have h_eq : K * P₃ * Q₂ = (K * P₃) * Q₂ := by ring
        rw [h_eq]; exact dvd_mul_of_dvd_left hKP₃ Q₂
      have h2 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₂ * Q₃ := by
        have h_eq : K * P₂ * Q₃ = (K * P₂) * Q₃ := by ring
        rw [h_eq]; exact dvd_mul_of_dvd_left hKP₂ Q₃
      exact (Nat.dvd_add_right h2).mp (h_detK ▸ h1)
    refine ⟨Nat.dvd_antisymm ?_ ?_, Nat.dvd_antisymm ?_ ?_⟩
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h_dvd_K
    · have hX_dvd : Nat.gcd (Nat.gcd X Y) K ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) K ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hK_dvd : Nat.gcd (Nat.gcd X Y) K ∣ K := Nat.gcd_dvd_right _ _
      have hR : Nat.gcd (Nat.gcd X Y) K ∣ R :=
        (Nat.dvd_add_right hX_dvd).mp (hX.symm ▸ dvd_mul_of_dvd_left hK_dvd P₂)
      have hS : Nat.gcd (Nat.gcd X Y) K ∣ S :=
        (Nat.dvd_add_right hY_dvd).mp (hY.symm ▸ dvd_mul_of_dvd_left hK_dvd P₃)
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd hR hS)
    · exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) h_dvd_K
    · have hR_dvd : Nat.gcd (Nat.gcd R S) K ∣ R :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hS_dvd : Nat.gcd (Nat.gcd R S) K ∣ S :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hK_dvd : Nat.gcd (Nat.gcd R S) K ∣ K := Nat.gcd_dvd_right _ _
      have hX_dvd : Nat.gcd (Nat.gcd R S) K ∣ X :=
        (Nat.dvd_add_left hR_dvd).mp (hX.symm ▸ dvd_mul_of_dvd_left hK_dvd P₂)
      have hY_dvd : Nat.gcd (Nat.gcd R S) K ∣ Y :=
        (Nat.dvd_add_left hS_dvd).mp (hY.symm ▸ dvd_mul_of_dvd_left hK_dvd P₃)
      exact Nat.dvd_gcd (Nat.dvd_gcd hX_dvd hY_dvd) (Nat.gcd_dvd_left _ _)
  -- Extract GCD and coprimality facts from Theorems 272, 277, 280, 283
  have h_272 := doubled_cofactor_convergent_shift_vectors_and_unconditional_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_odd_u1 : Nat.Coprime 2 (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) := h_272.2.2.1.2.1
  have h_odd_u2 : Nat.Coprime 2 (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) := h_272.2.2.2.1.2.1
  have h_odd_w1 : Nat.Coprime 2 (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) := h_272.2.2.2.2.1.2.1
  have h_odd_w2 : Nat.Coprime 2 (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) := h_272.2.2.2.2.2.2.1
  clear h_272
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_eq_a : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) = Nat.gcd a (2 * b * q_a - 1) :=
    h_277.2.1.1.1.2
  have h_u2_eq_a : Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) =
      Nat.gcd a (2 * b * (q_a + 1) + 1) := h_277.2.1.1.2.2
  have h_w1_eq_c : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) = Nat.gcd c (2 * d * p_c + 1) :=
    h_277.2.1.2.1.2
  have h_w2_dvd_c : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ c := h_277.2.1.2.2.1
  clear h_277
  have h_280 := single_shifted_cofactor_vectors_unimodular_inversion_and_inter_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1o_eq_a : Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) = Nat.gcd a (b * q_a - 1) :=
    h_280.2.1.1.1.2
  have h_u2o_eq_a : Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) = Nat.gcd a (b * (q_a + 1) + 1) :=
    h_280.2.1.1.2.2
  have h_w1o_eq_c : Nat.gcd (w_c * d + P₂) (s_c * d + P₃) = Nat.gcd c (d * p_c + 1) :=
    h_280.2.1.2.1.2
  have h_w2o_dvd_c : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ c := h_280.2.1.2.2.1
  clear h_280
  have h_283 := unshifted_cofactor_vectors_unimodular_inversion_and_three_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1z_eq_a : Nat.gcd (w_a * b) (s_a * b) = b * Nat.gcd a q_a := h_283.2.1.1.1.1.2
  have h_u2z_eq_a : Nat.gcd (wbar_a * b) (sbar_a * b) = b * Nat.gcd a (q_a + 1) := h_283.2.1.1.1.2.2
  have h_w1z_eq_c : Nat.gcd (w_c * d) (s_c * d) = d * Nat.gcd c p_c := h_283.2.1.1.2.1.2
  have h_w2z_eq_c : Nat.gcd (v_c * d) (z_c * d) = d * Nat.gcd c k_c := h_283.2.1.1.2.2.2
  have h_cop_u1_01 : Nat.Coprime (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) :=
    h_283.2.2.1.2.1.1.1
  have h_cop_u1_02 : Nat.Coprime (Nat.gcd (w_a * b) (s_a * b))
      (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) := h_283.2.2.1.2.1.1.2.1
  have h_cop_u1_12 : Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
      (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) := h_283.2.2.1.2.1.1.2.2
  have h_cop_u2_01 : Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b))
      (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) := h_283.2.2.1.2.1.2.1
  have h_cop_u2_02 : Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b))
      (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) := h_283.2.2.1.2.1.2.2.1
  have h_cop_u2_12 : Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
      (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) := h_283.2.2.1.2.1.2.2.2
  have h_cop_w1_01 : Nat.Coprime (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) :=
    h_283.2.2.1.2.2.1.1
  have h_cop_w1_02 : Nat.Coprime (Nat.gcd (w_c * d) (s_c * d))
      (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) := h_283.2.2.1.2.2.1.2.1
  have h_cop_w1_12 : Nat.Coprime (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
      (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) := h_283.2.2.1.2.2.1.2.2
  have h_cop_w2_01 : Nat.Coprime (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) :=
    h_283.2.2.1.2.2.2.1
  have h_cop_w2_02 : Nat.Coprime (Nat.gcd (v_c * d) (z_c * d))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) := h_283.2.2.1.2.2.2.2.1
  have h_cop_w2_12 : Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) := h_283.2.2.1.2.2.2.2.2
  clear h_283
  -- Coprimality of b with b+1, 2b+1 and d with d+1, 2d+1, and 2 with 2b+1, 2d+1, 2b+3, 2d+3
  have h_cop_mul_add_one : ∀ m k : ℕ, Nat.Coprime m (k * m + 1) := by
    intro m k
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hm : Nat.gcd m (k * m + 1) ∣ k * m :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left m (k * m + 1)) k
    exact (Nat.dvd_add_right hm).mp (Nat.gcd_dvd_right m (k * m + 1))
  have h_cop_b_b1 : Nat.Coprime b (b + 1) := by
    rw [show b + 1 = 1 * b + 1 by ring]; exact h_cop_mul_add_one b 1
  have h_cop_d_d1 : Nat.Coprime d (d + 1) := by
    rw [show d + 1 = 1 * d + 1 by ring]; exact h_cop_mul_add_one d 1
  have h_cop_b_2b1 : Nat.Coprime b (2 * b + 1) := h_cop_mul_add_one b 2
  have h_cop_d_2d1 : Nat.Coprime d (2 * d + 1) := h_cop_mul_add_one d 2
  have h_odd_K : ∀ m : ℕ, Nat.Coprime 2 (2 * m + 1) := by
    intro m
    rw [show 2 * m + 1 = m * 2 + 1 by ring]; exact h_cop_mul_add_one 2 m
  have h_cop_2_2b1 : Nat.Coprime 2 (2 * b + 1) := h_odd_K b
  have h_cop_2_2d1 : Nat.Coprime 2 (2 * d + 1) := h_odd_K d
  have h_cop_2_2b3 : Nat.Coprime 2 (2 * b + 3) := by
    rw [show 2 * b + 3 = 2 * (b + 1) + 1 by ring]; exact h_odd_K (b + 1)
  have h_cop_2_2d3 : Nat.Coprime 2 (2 * d + 3) := by
    rw [show 2 * d + 3 = 2 * (d + 1) + 1 by ring]; exact h_odd_K (d + 1)
  have h_cancel_mul : ∀ m n k : ℕ, Nat.Coprime m k → Nat.gcd (m * n) k = Nat.gcd n k := by
    intro m n k h_cop
    exact h_cop.gcd_mul_left_cancel n
  have h_a_to_p : ∀ Q K : ℕ, Nat.Coprime b K →
      Nat.gcd a (Nat.gcd Q K) = Nat.gcd p (Nat.gcd Q K) := by
    intro Q K h_cop
    have h_cop_b_QK : Nat.Coprime b (Nat.gcd Q K) :=
      h_cop.coprime_dvd_right (Nat.gcd_dvd_right Q K)
    rw [hp_fac, mul_comm a b, h_cancel_mul b a (Nat.gcd Q K) h_cop_b_QK]
  have h_c_to_q : ∀ P K : ℕ, Nat.Coprime d K →
      Nat.gcd c (Nat.gcd P K) = Nat.gcd q (Nat.gcd P K) := by
    intro P K h_cop
    have h_cop_d_PK : Nat.Coprime d (Nat.gcd P K) :=
      h_cop.coprime_dvd_right (Nat.gcd_dvd_right P K)
    rw [hq_fac, mul_comm c d, h_cancel_mul d c (Nat.gcd P K) h_cop_d_PK]
  -- 2a. Layer 0 with Layer 1
  have h_g_u10_u21_a : Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
      (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) = Nat.gcd a (Nat.gcd q_a (b + 1)) := by
    rw [(h_gcd_sum_Q _ _ _ _ _ h_l01_u12_w h_l01_u12_s).1, h_u1z_eq_a,
        h_cancel_mul b _ (b + 1) h_cop_b_b1, Nat.gcd_assoc]
  have h_g_u10_u21_p : Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
      (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) = Nat.gcd p (Nat.gcd q_a (b + 1)) :=
    h_g_u10_u21_a.trans (h_a_to_p q_a (b + 1) h_cop_b_b1)
  have h_g_u20_u11_a : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
      (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) = Nat.gcd a (Nat.gcd (q_a + 1) (b + 1)) := by
    rw [(h_gcd_sum_Q _ _ _ _ _ h_l01_u21_w h_l01_u21_s).1, h_u2z_eq_a,
        h_cancel_mul b _ (b + 1) h_cop_b_b1, Nat.gcd_assoc]
  have h_g_u20_u11_p : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
      (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) = Nat.gcd p (Nat.gcd (q_a + 1) (b + 1)) :=
    h_g_u20_u11_a.trans (h_a_to_p (q_a + 1) (b + 1) h_cop_b_b1)
  have h_g_w10_w21_c : Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
      (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) = Nat.gcd c (Nat.gcd p_c (d + 1)) := by
    rw [(h_gcd_sum_P _ _ _ _ _ h_l01_w12_w h_l01_w12_s).1, h_w1z_eq_c,
        h_cancel_mul d _ (d + 1) h_cop_d_d1, Nat.gcd_assoc]
  have h_g_w10_w21_q : Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
      (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) = Nat.gcd q (Nat.gcd p_c (d + 1)) :=
    h_g_w10_w21_c.trans (h_c_to_q p_c (d + 1) h_cop_d_d1)
  have h_g_w20_w11_c : Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
      (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) = Nat.gcd c (Nat.gcd k_c (d + 1)) := by
    rw [(h_gcd_sum_P _ _ _ _ _ h_l01_w21_w h_l01_w21_s).1, h_w2z_eq_c,
        h_cancel_mul d _ (d + 1) h_cop_d_d1, Nat.gcd_assoc]
  have h_g_w20_w11_q : Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
      (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) = Nat.gcd q (Nat.gcd k_c (d + 1)) :=
    h_g_w20_w11_c.trans (h_c_to_q k_c (d + 1) h_cop_d_d1)
  -- Helper for 2*X + R = K*Q₂ and 2*Y + S = K*Q₃ when R,S and K are odd
  have h_gcd_2sum_Q : ∀ X Y R S K : ℕ,
      2 * X + R = K * Q₂ → 2 * Y + S = K * Q₃ →
      Nat.Coprime 2 (Nat.gcd R S) → Nat.Coprime 2 K →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd (Nat.gcd X Y) K ∧
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd (Nat.gcd R S) K := by
    intro X Y R S K hX hY h_odd_RS h_odd_K'
    have h_sum := h_gcd_sum_Q (2 * X) (2 * Y) R S K hX hY
    rw [Nat.gcd_mul_left 2 X Y] at h_sum
    have h1 : Nat.gcd (2 * Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) :=
      h_cancel_mul 2 (Nat.gcd X Y) (Nat.gcd R S) h_odd_RS
    have h2 : Nat.gcd (2 * Nat.gcd X Y) K = Nat.gcd (Nat.gcd X Y) K :=
      h_cancel_mul 2 (Nat.gcd X Y) K h_odd_K'
    exact ⟨h1.symm.trans (h_sum.1.trans h2), h1.symm.trans h_sum.2⟩
  have h_gcd_2sum_P : ∀ X Y R S K : ℕ,
      2 * X + R = K * P₂ → 2 * Y + S = K * P₃ →
      Nat.Coprime 2 (Nat.gcd R S) → Nat.Coprime 2 K →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd (Nat.gcd X Y) K ∧
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd (Nat.gcd R S) K := by
    intro X Y R S K hX hY h_odd_RS h_odd_K'
    have h_sum := h_gcd_sum_P (2 * X) (2 * Y) R S K hX hY
    rw [Nat.gcd_mul_left 2 X Y] at h_sum
    have h1 : Nat.gcd (2 * Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) :=
      h_cancel_mul 2 (Nat.gcd X Y) (Nat.gcd R S) h_odd_RS
    have h2 : Nat.gcd (2 * Nat.gcd X Y) K = Nat.gcd (Nat.gcd X Y) K :=
      h_cancel_mul 2 (Nat.gcd X Y) K h_odd_K'
    exact ⟨h1.symm.trans (h_sum.1.trans h2), h1.symm.trans h_sum.2⟩
  -- 2b. Layer 0 with Layer 2
  have h_g_u10_u22_a : Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
      (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) =
      Nat.gcd a (Nat.gcd q_a (2 * b + 1)) := by
    rw [(h_gcd_2sum_Q _ _ _ _ _ h_l02_u12_w h_l02_u12_s h_odd_u2 h_cop_2_2b1).1,
        h_u1z_eq_a, h_cancel_mul b _ (2 * b + 1) h_cop_b_2b1, Nat.gcd_assoc]
  have h_g_u10_u22_p : Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
      (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) =
      Nat.gcd p (Nat.gcd q_a (2 * b + 1)) :=
    h_g_u10_u22_a.trans (h_a_to_p q_a (2 * b + 1) h_cop_b_2b1)
  have h_g_u20_u12_a : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
      (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) =
      Nat.gcd a (Nat.gcd (q_a + 1) (2 * b + 1)) := by
    rw [(h_gcd_2sum_Q _ _ _ _ _ h_l02_u21_w h_l02_u21_s h_odd_u1 h_cop_2_2b1).1,
        h_u2z_eq_a, h_cancel_mul b _ (2 * b + 1) h_cop_b_2b1, Nat.gcd_assoc]
  have h_g_u20_u12_p : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
      (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) =
      Nat.gcd p (Nat.gcd (q_a + 1) (2 * b + 1)) :=
    h_g_u20_u12_a.trans (h_a_to_p (q_a + 1) (2 * b + 1) h_cop_b_2b1)
  have h_g_w10_w22_c : Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
      Nat.gcd c (Nat.gcd p_c (2 * d + 1)) := by
    rw [(h_gcd_2sum_P _ _ _ _ _ h_l02_w12_w h_l02_w12_s h_odd_w2 h_cop_2_2d1).1,
        h_w1z_eq_c, h_cancel_mul d _ (2 * d + 1) h_cop_d_2d1, Nat.gcd_assoc]
  have h_g_w10_w22_q : Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
      Nat.gcd q (Nat.gcd p_c (2 * d + 1)) :=
    h_g_w10_w22_c.trans (h_c_to_q p_c (2 * d + 1) h_cop_d_2d1)
  have h_g_w20_w12_c : Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
      (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) =
      Nat.gcd c (Nat.gcd k_c (2 * d + 1)) := by
    rw [(h_gcd_2sum_P _ _ _ _ _ h_l02_w21_w h_l02_w21_s h_odd_w1 h_cop_2_2d1).1,
        h_w2z_eq_c, h_cancel_mul d _ (2 * d + 1) h_cop_d_2d1, Nat.gcd_assoc]
  have h_g_w20_w12_q : Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
      (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) =
      Nat.gcd q (Nat.gcd k_c (2 * d + 1)) :=
    h_g_w20_w12_c.trans (h_c_to_q k_c (2 * d + 1) h_cop_d_2d1)
  -- 3. Layer 1 with Layer 2
  have h_g_u11_u22 := h_gcd_2sum_Q _ _ _ _ _ h_l12_u12_w h_l12_u12_s h_odd_u2 h_cop_2_2b3
  have h_g_u21_u12 := h_gcd_2sum_Q _ _ _ _ _ h_l12_u21_w h_l12_u21_s h_odd_u1 h_cop_2_2b3
  have h_g_w11_w22 := h_gcd_2sum_P _ _ _ _ _ h_l12_w12_w h_l12_w12_s h_odd_w2 h_cop_2_2d3
  have h_g_w21_w12 := h_gcd_2sum_P _ _ _ _ _ h_l12_w21_w h_l12_w21_s h_odd_w1 h_cop_2_2d3
  -- 4. Universal three-layer product divisibility laws
  have h_prod3_dvd : ∀ X Y Z M N : ℕ,
      X ∣ M → Y ∣ M → Z ∣ M →
      Nat.Coprime (N * X) Y → Nat.Coprime (N * X) Z → Nat.Coprime Y Z →
      X * Y * Z ∣ M ∧ (N * X) * Y * Z ∣ M * N := by
    intro X Y Z M N hXM hYM hZM hNXY hNXZ hYZ
    have hXY_cop : Nat.Coprime X Y :=
      hNXY.coprime_dvd_left (dvd_mul_left X N)
    have hXZ_cop : Nat.Coprime X Z :=
      hNXZ.coprime_dvd_left (dvd_mul_left X N)
    have hXY_dvd : X * Y ∣ M := hXY_cop.mul_dvd_of_dvd_of_dvd hXM hYM
    have hXYZ_cop : Nat.Coprime (X * Y) Z := hXZ_cop.mul_left hYZ
    have hXYZ_dvd : X * Y * Z ∣ M := hXYZ_cop.mul_dvd_of_dvd_of_dvd hXY_dvd hZM
    refine ⟨hXYZ_dvd, ?_⟩
    have h_eq : (N * X) * Y * Z = (X * Y * Z) * N := by ring
    rw [h_eq]
    exact Nat.mul_dvd_mul_right hXYZ_dvd N
  have h_u1_prod := h_prod3_dvd
    (Nat.gcd a q_a)
    (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
    (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
    a b
    (Nat.gcd_dvd_left a q_a)
    (h_u1o_eq_a ▸ Nat.gcd_dvd_left a (b * q_a - 1))
    (h_u1_eq_a ▸ Nat.gcd_dvd_left a (2 * b * q_a - 1))
    (h_u1z_eq_a ▸ h_cop_u1_01)
    (h_u1z_eq_a ▸ h_cop_u1_02)
    h_cop_u1_12
  rw [← h_u1z_eq_a, ← hp_fac] at h_u1_prod
  have h_u2_prod := h_prod3_dvd
    (Nat.gcd a (q_a + 1))
    (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
    (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
    a b
    (Nat.gcd_dvd_left a (q_a + 1))
    (h_u2o_eq_a ▸ Nat.gcd_dvd_left a (b * (q_a + 1) + 1))
    (h_u2_eq_a ▸ Nat.gcd_dvd_left a (2 * b * (q_a + 1) + 1))
    (h_u2z_eq_a ▸ h_cop_u2_01)
    (h_u2z_eq_a ▸ h_cop_u2_02)
    h_cop_u2_12
  rw [← h_u2z_eq_a, ← hp_fac] at h_u2_prod
  have h_w1_prod := h_prod3_dvd
    (Nat.gcd c p_c)
    (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
    (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
    c d
    (Nat.gcd_dvd_left c p_c)
    (h_w1o_eq_c ▸ Nat.gcd_dvd_left c (d * p_c + 1))
    (h_w1_eq_c ▸ Nat.gcd_dvd_left c (2 * d * p_c + 1))
    (h_w1z_eq_c ▸ h_cop_w1_01)
    (h_w1z_eq_c ▸ h_cop_w1_02)
    h_cop_w1_12
  rw [← h_w1z_eq_c, ← hq_fac] at h_w1_prod
  have h_w2_prod := h_prod3_dvd
    (Nat.gcd c k_c)
    (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
    (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
    c d
    (Nat.gcd_dvd_left c k_c)
    h_w2o_dvd_c
    h_w2_dvd_c
    (h_w2z_eq_c ▸ h_cop_w2_01)
    (h_w2z_eq_c ▸ h_cop_w2_02)
    h_cop_w2_12
  rw [← h_w2z_eq_c, ← hq_fac] at h_w2_prod
  have h_cop_qa : Nat.Coprime (Nat.gcd a q_a) (Nat.gcd a (q_a + 1)) := by
    have h_cop : Nat.Coprime q_a (q_a + 1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right q_a)
    exact (h_cop.coprime_dvd_left (Nat.gcd_dvd_right a q_a)).coprime_dvd_right
      (Nat.gcd_dvd_right a (q_a + 1))
  have h_a_qa_dvd : Nat.gcd a q_a * Nat.gcd a (q_a + 1) ∣ a :=
    h_cop_qa.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left a q_a) (Nat.gcd_dvd_left a (q_a + 1))
  have h_p_qa_dvd : b * Nat.gcd a q_a * Nat.gcd a (q_a + 1) ∣ p := by
    rw [hp_fac, show b * Nat.gcd a q_a * Nat.gcd a (q_a + 1) =
        (Nat.gcd a q_a * Nat.gcd a (q_a + 1)) * b by ring]
    exact Nat.mul_dvd_mul_right h_a_qa_dvd b
  have h_cop_kc : Nat.Coprime (Nat.gcd c k_c) (Nat.gcd c p_c) := by
    have h_cop : Nat.Coprime k_c p_c :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k_c)
    exact (h_cop.coprime_dvd_left (Nat.gcd_dvd_right c k_c)).coprime_dvd_right
      (Nat.gcd_dvd_right c p_c)
  have h_c_kc_dvd : Nat.gcd c k_c * Nat.gcd c p_c ∣ c :=
    h_cop_kc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left c k_c) (Nat.gcd_dvd_left c p_c)
  have h_q_kc_dvd : d * Nat.gcd c k_c * Nat.gcd c p_c ∣ q := by
    rw [hq_fac, show d * Nat.gcd c k_c * Nat.gcd c p_c =
        (Nat.gcd c k_c * Nat.gcd c p_c) * d by ring]
    exact Nat.mul_dvd_mul_right h_c_kc_dvd d
  exact ⟨⟨⟨⟨⟨⟨h_l01_u12_w, h_l01_u12_s⟩, ⟨h_l01_u21_w, h_l01_u21_s⟩⟩,
            ⟨⟨h_l01_w12_w, h_l01_w12_s⟩, ⟨h_l01_w21_w, h_l01_w21_s⟩⟩⟩,
           ⟨⟨⟨h_l02_u12_w, h_l02_u12_s⟩, ⟨h_l02_u21_w, h_l02_u21_s⟩⟩,
            ⟨⟨h_l02_w12_w, h_l02_w12_s⟩, ⟨h_l02_w21_w, h_l02_w21_s⟩⟩⟩⟩,
          ⟨⟨⟨h_l12_u12_w, h_l12_u12_s⟩, ⟨h_l12_u21_w, h_l12_u21_s⟩⟩,
           ⟨⟨h_l12_w12_w, h_l12_w12_s⟩, ⟨h_l12_w21_w, h_l12_w21_s⟩⟩⟩⟩,
        ⟨⟨⟨⟨h_g_u10_u21_a, h_g_u10_u21_p⟩, ⟨h_g_u20_u11_a, h_g_u20_u11_p⟩⟩,
          ⟨⟨h_g_w10_w21_c, h_g_w10_w21_q⟩, ⟨h_g_w20_w11_c, h_g_w20_w11_q⟩⟩⟩,
         ⟨⟨⟨h_g_u10_u22_a, h_g_u10_u22_p⟩, ⟨h_g_u20_u12_a, h_g_u20_u12_p⟩⟩,
          ⟨⟨h_g_w10_w22_c, h_g_w10_w22_q⟩, ⟨h_g_w20_w12_c, h_g_w20_w12_q⟩⟩⟩⟩,
        ⟨⟨h_g_u11_u22, h_g_u21_u12⟩, ⟨h_g_w11_w22, h_g_w21_w12⟩⟩,
        ⟨⟨⟨h_u1_prod, h_u2_prod⟩, ⟨h_w1_prod, h_w2_prod⟩⟩,
         ⟨⟨h_a_qa_dvd, h_p_qa_dvd⟩, ⟨h_c_kc_dvd, h_q_kc_dvd⟩⟩⟩⟩

/-- **Three-Layer Inter-Layer Cross-Domain Lattice Decompositions and Joint GCDs (Theorem 287)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`,
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Exact Inter-Layer Cross-Domain Lattice Decompositions**:
   - `U₁⁰ + W₂° = L(t_a, r_c + 1)`, `U₂⁰ + W₁° = L(tbar_a, u_c + 1)`,
     `U₁° + W₂⁰ = L(t_a + 1, r_c)`, `U₂° + W₁⁰ = L(tbar_a + 1, u_c)`,
   - `2 * U₁⁰ + W₂ = L(2 * t_a, 2 * r_c + 1)`, `2 * U₂⁰ + W₁ = L(2 * tbar_a, 2 * u_c + 1)`,
     `U₁ + 2 * W₂⁰ = L(2 * t_a + 1, 2 * r_c)`, `U₂ + 2 * W₁⁰ = L(2 * tbar_a + 1, 2 * u_c)`,
   - `2 * U₁° + W₂ = L(2 * t_a + 2, 2 * r_c + 1)`, `2 * U₂° + W₁ = L(2 * tbar_a + 2, 2 * u_c + 1)`,
     `U₁ + 2 * W₂° = L(2 * t_a + 1, 2 * r_c + 2)`, `U₂ + 2 * W₁° = L(2 * tbar_a + 1, 2 * u_c + 2)`.
2. **Exact Inter-Layer Cross-Domain Joint GCD Laws (Layer 0 with Layer 1)**:
   - `gcd(gcd(U₁⁰), gcd(W₁°)) = gcd(gcd(t_a, u_c + 1), gcd(p, q))` and
     `gcd(gcd(U₁⁰), gcd(W₂°)) = gcd(gcd(t_a, r_c + 1), gcd(p, q))`,
   - `gcd(gcd(U₂⁰), gcd(W₁°)) = gcd(gcd(tbar_a, u_c + 1), gcd(p, q))` and
     `gcd(gcd(U₂⁰), gcd(W₂°)) = gcd(gcd(tbar_a, r_c + 1), gcd(p, q))`,
   - `gcd(gcd(U₁°), gcd(W₁⁰)) = gcd(gcd(t_a + 1, u_c), gcd(p, q))` and
     `gcd(gcd(U₁°), gcd(W₂⁰)) = gcd(gcd(t_a + 1, r_c), gcd(p, q))`,
   - `gcd(gcd(U₂°), gcd(W₁⁰)) = gcd(gcd(tbar_a + 1, u_c), gcd(p, q))` and
     `gcd(gcd(U₂°), gcd(W₂⁰)) = gcd(gcd(tbar_a + 1, r_c), gcd(p, q))`.
3. **Exact Inter-Layer Cross-Domain Joint GCD Laws (Layer 0 with Layer 2)**:
   - `gcd(gcd(U₁⁰), gcd(W₁)) = gcd(gcd(t_a, 2 * u_c + 1), gcd(p, q))` and
     `gcd(gcd(U₁⁰), gcd(W₂)) = gcd(gcd(t_a, 2 * r_c + 1), gcd(p, q))`,
   - `gcd(gcd(U₂⁰), gcd(W₁)) = gcd(gcd(tbar_a, 2 * u_c + 1), gcd(p, q))` and
     `gcd(gcd(U₂⁰), gcd(W₂)) = gcd(gcd(tbar_a, 2 * r_c + 1), gcd(p, q))`,
   - `gcd(gcd(U₁), gcd(W₁⁰)) = gcd(gcd(2 * t_a + 1, u_c), gcd(p, q))` and
     `gcd(gcd(U₁), gcd(W₂⁰)) = gcd(gcd(2 * t_a + 1, r_c), gcd(p, q))`,
   - `gcd(gcd(U₂), gcd(W₁⁰)) = gcd(gcd(2 * tbar_a + 1, u_c), gcd(p, q))` and
     `gcd(gcd(U₂), gcd(W₂⁰)) = gcd(gcd(2 * tbar_a + 1, r_c), gcd(p, q))`.
4. **Exact Inter-Layer Cross-Domain Joint GCD Laws (Layer 1 with Layer 2)**:
   - `gcd(gcd(U₁°), gcd(W₁)) = gcd(gcd(t_a + 1, 2 * u_c + 1), gcd(p, q))` and
     `gcd(gcd(U₁°), gcd(W₂)) = gcd(gcd(t_a + 1, 2 * r_c + 1), gcd(p, q))`,
   - `gcd(gcd(U₂°), gcd(W₁)) = gcd(gcd(tbar_a + 1, 2 * u_c + 1), gcd(p, q))` and
     `gcd(gcd(U₂°), gcd(W₂)) = gcd(gcd(tbar_a + 1, 2 * r_c + 1), gcd(p, q))`,
   - `gcd(gcd(U₁), gcd(W₁°)) = gcd(gcd(2 * t_a + 1, u_c + 1), gcd(p, q))` and
     `gcd(gcd(U₁), gcd(W₂°)) = gcd(gcd(2 * t_a + 1, r_c + 1), gcd(p, q))`,
   - `gcd(gcd(U₂), gcd(W₁°)) = gcd(gcd(2 * tbar_a + 1, u_c + 1), gcd(p, q))` and
     `gcd(gcd(U₂), gcd(W₂°)) = gcd(gcd(2 * tbar_a + 1, r_c + 1), gcd(p, q))`. -/
theorem three_layer_inter_layer_cross_domain_lattice_and_joint_gcds_of_lt_Q₃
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
    -- 1. Exact inter-layer cross-domain lattice decompositions
    (((((w_a * b + (v_c * d + P₂) = Q₂ * t_a + P₂ * (r_c + 1) ∧
         s_a * b + (z_c * d + P₃) = Q₃ * t_a + P₃ * (r_c + 1)) ∧
        (wbar_a * b + (w_c * d + P₂) = Q₂ * tbar_a + P₂ * (u_c + 1) ∧
         sbar_a * b + (s_c * d + P₃) = Q₃ * tbar_a + P₃ * (u_c + 1))) ∧
       (((w_a * b + Q₂) + v_c * d = Q₂ * (t_a + 1) + P₂ * r_c ∧
         (s_a * b + Q₃) + z_c * d = Q₃ * (t_a + 1) + P₃ * r_c) ∧
        ((wbar_a * b + Q₂) + w_c * d = Q₂ * (tbar_a + 1) + P₂ * u_c ∧
         (sbar_a * b + Q₃) + s_c * d = Q₃ * (tbar_a + 1) + P₃ * u_c))) ∧
      (((2 * (w_a * b) + (2 * v_c * d + P₂) = Q₂ * (2 * t_a) + P₂ * (2 * r_c + 1) ∧
         2 * (s_a * b) + (2 * z_c * d + P₃) = Q₃ * (2 * t_a) + P₃ * (2 * r_c + 1)) ∧
        (2 * (wbar_a * b) + (2 * w_c * d + P₂) = Q₂ * (2 * tbar_a) + P₂ * (2 * u_c + 1) ∧
         2 * (sbar_a * b) + (2 * s_c * d + P₃) = Q₃ * (2 * tbar_a) + P₃ * (2 * u_c + 1))) ∧
       (((2 * w_a * b + Q₂) + 2 * (v_c * d) = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c) ∧
         (2 * s_a * b + Q₃) + 2 * (z_c * d) = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c)) ∧
        ((2 * wbar_a * b + Q₂) + 2 * (w_c * d) = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * u_c) ∧
         (2 * sbar_a * b + Q₃) + 2 * (s_c * d) = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * u_c))))) ∧
     (((2 * (w_a * b + Q₂) + (2 * v_c * d + P₂) = Q₂ * (2 * t_a + 2) + P₂ * (2 * r_c + 1) ∧
        2 * (s_a * b + Q₃) + (2 * z_c * d + P₃) = Q₃ * (2 * t_a + 2) + P₃ * (2 * r_c + 1)) ∧
       (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂) = Q₂ * (2 * tbar_a + 2) + P₂ * (2 * u_c + 1) ∧
        2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃) = Q₃ * (2 * tbar_a + 2) + P₃ * (2 * u_c + 1))) ∧
      (((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂) = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c + 2) ∧
        (2 * s_a * b + Q₃) + 2 * (z_c * d + P₃) = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c + 2)) ∧
       ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂) = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * u_c + 2) ∧
        (2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃) = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * u_c + 2))))) ∧
    -- 2. Exact inter-layer cross-domain joint GCD laws (Layer 0 with Layer 1)
    (((Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) =
         Nat.gcd (Nat.gcd t_a (u_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) =
         Nat.gcd (Nat.gcd t_a (r_c + 1)) (Nat.gcd p q)) ∧
      (Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) =
         Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) =
         Nat.gcd (Nat.gcd tbar_a (r_c + 1)) (Nat.gcd p q))) ∧
     ((Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (w_c * d) (s_c * d)) =
         Nat.gcd (Nat.gcd (t_a + 1) u_c) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (v_c * d) (z_c * d)) =
         Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd p q)) ∧
      (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (w_c * d) (s_c * d)) =
         Nat.gcd (Nat.gcd (tbar_a + 1) u_c) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (v_c * d) (z_c * d)) =
         Nat.gcd (Nat.gcd (tbar_a + 1) r_c) (Nat.gcd p q)))) ∧
    -- 3. Exact inter-layer cross-domain joint GCD laws (Layer 0 with Layer 2)
    (((Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) =
         Nat.gcd (Nat.gcd t_a (2 * u_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
         Nat.gcd (Nat.gcd t_a (2 * r_c + 1)) (Nat.gcd p q)) ∧
      (Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) =
         Nat.gcd (Nat.gcd tbar_a (2 * u_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
         Nat.gcd (Nat.gcd tbar_a (2 * r_c + 1)) (Nat.gcd p q))) ∧
     ((Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (w_c * d) (s_c * d)) =
         Nat.gcd (Nat.gcd (2 * t_a + 1) u_c) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (v_c * d) (z_c * d)) =
         Nat.gcd (Nat.gcd (2 * t_a + 1) r_c) (Nat.gcd p q)) ∧
      (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (w_c * d) (s_c * d)) =
         Nat.gcd (Nat.gcd (2 * tbar_a + 1) u_c) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (v_c * d) (z_c * d)) =
         Nat.gcd (Nat.gcd (2 * tbar_a + 1) r_c) (Nat.gcd p q)))) ∧
    -- 4. Exact inter-layer cross-domain joint GCD laws (Layer 1 with Layer 2)
    (((Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
         (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) =
         Nat.gcd (Nat.gcd (t_a + 1) (2 * u_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
         (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
         Nat.gcd (Nat.gcd (t_a + 1) (2 * r_c + 1)) (Nat.gcd p q)) ∧
      (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
         (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) =
         Nat.gcd (Nat.gcd (tbar_a + 1) (2 * u_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
         (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
         Nat.gcd (Nat.gcd (tbar_a + 1) (2 * r_c + 1)) (Nat.gcd p q))) ∧
     ((Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
         (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) =
         Nat.gcd (Nat.gcd (2 * t_a + 1) (u_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
         (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) =
         Nat.gcd (Nat.gcd (2 * t_a + 1) (r_c + 1)) (Nat.gcd p q)) ∧
      (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
         (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) =
         Nat.gcd (Nat.gcd (2 * tbar_a + 1) (u_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
         (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) =
         Nat.gcd (Nat.gcd (2 * tbar_a + 1) (r_c + 1)) (Nat.gcd p q)))) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  let w_p := (P₂ * p) % Q₂
  let s_p := (P₃ * p) % Q₃
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_wp : Nat.gcd w_p s_p = Nat.gcd p q := h_col.1.1.1.symm
  clear h_col
  have h_273 := doubled_cofactor_shift_global_remainder_gcds_and_opposite_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_wp : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd p q) =
      Nat.gcd (2 * t_a + 1) (Nat.gcd p q) := h_gcd_wp ▸ h_273.2.1.1.1.1
  have h_u2_wp : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd p q) =
      Nat.gcd (2 * tbar_a + 1) (Nat.gcd p q) := h_gcd_wp ▸ h_273.2.1.1.1.2.2.1
  have h_w1_wp : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd p q) =
      Nat.gcd (2 * u_c + 1) (Nat.gcd p q) := h_gcd_wp ▸ h_273.2.1.1.2.1
  have h_w2_wp : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd p q) =
      Nat.gcd (2 * r_c + 1) (Nat.gcd p q) := h_gcd_wp ▸ h_273.2.1.1.2.2.2.1
  clear h_273
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_dvd_p : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) ∣ p :=
    h_277.2.1.1.1.1.symm ▸ Nat.gcd_dvd_left p (2 * b * q_a - 1)
  have h_u2_dvd_p : Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) ∣ p :=
    h_277.2.1.1.2.1.symm ▸ Nat.gcd_dvd_left p (2 * b * (q_a + 1) + 1)
  have h_w1_dvd_q : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) ∣ q :=
    h_277.2.1.2.1.1.symm ▸ Nat.gcd_dvd_left q (2 * d * p_c + 1)
  have h_w2_dvd_q : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ q := by
    rw [hq_fac]; exact dvd_mul_of_dvd_left h_277.2.1.2.2.1 d
  clear h_277
  have h_280 := single_shifted_cofactor_vectors_unimodular_inversion_and_inter_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1o_dvd_p : Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) ∣ p :=
    h_280.2.1.1.1.1.symm ▸ Nat.gcd_dvd_left p (b * q_a - 1)
  have h_u2o_dvd_p : Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) ∣ p :=
    h_280.2.1.1.2.1.symm ▸ Nat.gcd_dvd_left p (b * (q_a + 1) + 1)
  have h_w1o_dvd_q : Nat.gcd (w_c * d + P₂) (s_c * d + P₃) ∣ q :=
    h_280.2.1.2.1.1.symm ▸ Nat.gcd_dvd_left q (d * p_c + 1)
  have h_w2o_dvd_q : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ q := by
    rw [hq_fac]; exact dvd_mul_of_dvd_left h_280.2.1.2.2.1 d
  clear h_280
  have h_281 := single_shifted_cofactor_vectors_global_remainder_gcds_and_corner_edge_relations_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1o_wp : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd p q) =
      Nat.gcd (t_a + 1) (Nat.gcd p q) := h_gcd_wp ▸ h_281.2.1.1.1.1
  have h_u2o_wp : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd p q) =
      Nat.gcd (tbar_a + 1) (Nat.gcd p q) := h_gcd_wp ▸ h_281.2.1.1.2.1
  have h_w1o_wp : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (Nat.gcd p q) =
      Nat.gcd (u_c + 1) (Nat.gcd p q) := h_gcd_wp ▸ h_281.2.1.2.1.1
  have h_w2o_wp : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) (Nat.gcd p q) =
      Nat.gcd (r_c + 1) (Nat.gcd p q) := h_gcd_wp ▸ h_281.2.1.2.2.1
  clear h_281
  have h_283 := unshifted_cofactor_vectors_unimodular_inversion_and_three_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1z_dvd_p : Nat.gcd (w_a * b) (s_a * b) ∣ p :=
    h_283.2.1.1.1.1.1.symm ▸ Nat.gcd_dvd_left p (b * q_a)
  have h_u2z_dvd_p : Nat.gcd (wbar_a * b) (sbar_a * b) ∣ p :=
    h_283.2.1.1.1.2.1.symm ▸ Nat.gcd_dvd_left p (b * (q_a + 1))
  have h_w1z_dvd_q : Nat.gcd (w_c * d) (s_c * d) ∣ q :=
    h_283.2.1.1.2.1.1.symm ▸ Nat.gcd_dvd_left q (d * p_c)
  have h_w2z_dvd_q : Nat.gcd (v_c * d) (z_c * d) ∣ q :=
    h_283.2.1.1.2.2.1.symm ▸ Nat.gcd_dvd_left q (d * k_c)
  clear h_283
  have h_284 := unshifted_cofactor_vectors_global_remainder_and_corner_edge_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1z_w2z_w : w_a * b + v_c * d = Q₂ * t_a + P₂ * r_c := h_284.2.2.1.1.1.1.1
  have h_u1z_w2z_s : s_a * b + z_c * d = Q₃ * t_a + P₃ * r_c := h_284.2.2.1.1.1.1.2
  have h_u2z_w1z_w : wbar_a * b + w_c * d = Q₂ * tbar_a + P₂ * u_c := h_284.2.2.1.1.1.2.1
  have h_u2z_w1z_s : sbar_a * b + s_c * d = Q₃ * tbar_a + P₃ * u_c := h_284.2.2.1.1.1.2.2
  have h_u1z_wp : Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd p q) =
      Nat.gcd t_a (Nat.gcd p q) := h_gcd_wp ▸ h_284.2.1.1.1.1.1
  have h_u2z_wp : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd p q) =
      Nat.gcd tbar_a (Nat.gcd p q) := h_gcd_wp ▸ h_284.2.1.1.2.1.1
  have h_w1z_wp : Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd p q) =
      Nat.gcd u_c (Nat.gcd p q) := h_gcd_wp ▸ h_284.2.1.2.1.1.1
  have h_w2z_wp : Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd p q) =
      Nat.gcd r_c (Nat.gcd p q) := h_gcd_wp ▸ h_284.2.1.2.2.1.1
  clear h_284
  -- 1. Exact inter-layer cross-domain lattice decompositions
  have h_lat_01_u1_w2_w : w_a * b + (v_c * d + P₂) = Q₂ * t_a + P₂ * (r_c + 1) := by
    calc w_a * b + (v_c * d + P₂) = (w_a * b + v_c * d) + P₂ := by ring
      _ = (Q₂ * t_a + P₂ * r_c) + P₂ := by rw [h_u1z_w2z_w]
      _ = Q₂ * t_a + P₂ * (r_c + 1) := by ring
  have h_lat_01_u1_w2_s : s_a * b + (z_c * d + P₃) = Q₃ * t_a + P₃ * (r_c + 1) := by
    calc s_a * b + (z_c * d + P₃) = (s_a * b + z_c * d) + P₃ := by ring
      _ = (Q₃ * t_a + P₃ * r_c) + P₃ := by rw [h_u1z_w2z_s]
      _ = Q₃ * t_a + P₃ * (r_c + 1) := by ring
  have h_lat_01_u2_w1_w : wbar_a * b + (w_c * d + P₂) = Q₂ * tbar_a + P₂ * (u_c + 1) := by
    calc wbar_a * b + (w_c * d + P₂) = (wbar_a * b + w_c * d) + P₂ := by ring
      _ = (Q₂ * tbar_a + P₂ * u_c) + P₂ := by rw [h_u2z_w1z_w]
      _ = Q₂ * tbar_a + P₂ * (u_c + 1) := by ring
  have h_lat_01_u2_w1_s : sbar_a * b + (s_c * d + P₃) = Q₃ * tbar_a + P₃ * (u_c + 1) := by
    calc sbar_a * b + (s_c * d + P₃) = (sbar_a * b + s_c * d) + P₃ := by ring
      _ = (Q₃ * tbar_a + P₃ * u_c) + P₃ := by rw [h_u2z_w1z_s]
      _ = Q₃ * tbar_a + P₃ * (u_c + 1) := by ring
  have h_lat_10_u1_w2_w : (w_a * b + Q₂) + v_c * d = Q₂ * (t_a + 1) + P₂ * r_c := by
    calc (w_a * b + Q₂) + v_c * d = (w_a * b + v_c * d) + Q₂ := by ring
      _ = (Q₂ * t_a + P₂ * r_c) + Q₂ := by rw [h_u1z_w2z_w]
      _ = Q₂ * (t_a + 1) + P₂ * r_c := by ring
  have h_lat_10_u1_w2_s : (s_a * b + Q₃) + z_c * d = Q₃ * (t_a + 1) + P₃ * r_c := by
    calc (s_a * b + Q₃) + z_c * d = (s_a * b + z_c * d) + Q₃ := by ring
      _ = (Q₃ * t_a + P₃ * r_c) + Q₃ := by rw [h_u1z_w2z_s]
      _ = Q₃ * (t_a + 1) + P₃ * r_c := by ring
  have h_lat_10_u2_w1_w : (wbar_a * b + Q₂) + w_c * d = Q₂ * (tbar_a + 1) + P₂ * u_c := by
    calc (wbar_a * b + Q₂) + w_c * d = (wbar_a * b + w_c * d) + Q₂ := by ring
      _ = (Q₂ * tbar_a + P₂ * u_c) + Q₂ := by rw [h_u2z_w1z_w]
      _ = Q₂ * (tbar_a + 1) + P₂ * u_c := by ring
  have h_lat_10_u2_w1_s : (sbar_a * b + Q₃) + s_c * d = Q₃ * (tbar_a + 1) + P₃ * u_c := by
    calc (sbar_a * b + Q₃) + s_c * d = (sbar_a * b + s_c * d) + Q₃ := by ring
      _ = (Q₃ * tbar_a + P₃ * u_c) + Q₃ := by rw [h_u2z_w1z_s]
      _ = Q₃ * (tbar_a + 1) + P₃ * u_c := by ring
  have h_lat_02_u1_w2_w : 2 * (w_a * b) + (2 * v_c * d + P₂) = Q₂ * (2 * t_a) + P₂ * (2 * r_c + 1) := by
    calc 2 * (w_a * b) + (2 * v_c * d + P₂) = 2 * (w_a * b + v_c * d) + P₂ := by ring
      _ = 2 * (Q₂ * t_a + P₂ * r_c) + P₂ := by rw [h_u1z_w2z_w]
      _ = Q₂ * (2 * t_a) + P₂ * (2 * r_c + 1) := by ring
  have h_lat_02_u1_w2_s : 2 * (s_a * b) + (2 * z_c * d + P₃) = Q₃ * (2 * t_a) + P₃ * (2 * r_c + 1) := by
    calc 2 * (s_a * b) + (2 * z_c * d + P₃) = 2 * (s_a * b + z_c * d) + P₃ := by ring
      _ = 2 * (Q₃ * t_a + P₃ * r_c) + P₃ := by rw [h_u1z_w2z_s]
      _ = Q₃ * (2 * t_a) + P₃ * (2 * r_c + 1) := by ring
  have h_lat_02_u2_w1_w : 2 * (wbar_a * b) + (2 * w_c * d + P₂) = Q₂ * (2 * tbar_a) + P₂ * (2 * u_c + 1) := by
    calc 2 * (wbar_a * b) + (2 * w_c * d + P₂) = 2 * (wbar_a * b + w_c * d) + P₂ := by ring
      _ = 2 * (Q₂ * tbar_a + P₂ * u_c) + P₂ := by rw [h_u2z_w1z_w]
      _ = Q₂ * (2 * tbar_a) + P₂ * (2 * u_c + 1) := by ring
  have h_lat_02_u2_w1_s : 2 * (sbar_a * b) + (2 * s_c * d + P₃) = Q₃ * (2 * tbar_a) + P₃ * (2 * u_c + 1) := by
    calc 2 * (sbar_a * b) + (2 * s_c * d + P₃) = 2 * (sbar_a * b + s_c * d) + P₃ := by ring
      _ = 2 * (Q₃ * tbar_a + P₃ * u_c) + P₃ := by rw [h_u2z_w1z_s]
      _ = Q₃ * (2 * tbar_a) + P₃ * (2 * u_c + 1) := by ring
  have h_lat_20_u1_w2_w : (2 * w_a * b + Q₂) + 2 * (v_c * d) = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c) := by
    calc (2 * w_a * b + Q₂) + 2 * (v_c * d) = 2 * (w_a * b + v_c * d) + Q₂ := by ring
      _ = 2 * (Q₂ * t_a + P₂ * r_c) + Q₂ := by rw [h_u1z_w2z_w]
      _ = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c) := by ring
  have h_lat_20_u1_w2_s : (2 * s_a * b + Q₃) + 2 * (z_c * d) = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c) := by
    calc (2 * s_a * b + Q₃) + 2 * (z_c * d) = 2 * (s_a * b + z_c * d) + Q₃ := by ring
      _ = 2 * (Q₃ * t_a + P₃ * r_c) + Q₃ := by rw [h_u1z_w2z_s]
      _ = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c) := by ring
  have h_lat_20_u2_w1_w : (2 * wbar_a * b + Q₂) + 2 * (w_c * d) = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * u_c) := by
    calc (2 * wbar_a * b + Q₂) + 2 * (w_c * d) = 2 * (wbar_a * b + w_c * d) + Q₂ := by ring
      _ = 2 * (Q₂ * tbar_a + P₂ * u_c) + Q₂ := by rw [h_u2z_w1z_w]
      _ = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * u_c) := by ring
  have h_lat_20_u2_w1_s : (2 * sbar_a * b + Q₃) + 2 * (s_c * d) = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * u_c) := by
    calc (2 * sbar_a * b + Q₃) + 2 * (s_c * d) = 2 * (sbar_a * b + s_c * d) + Q₃ := by ring
      _ = 2 * (Q₃ * tbar_a + P₃ * u_c) + Q₃ := by rw [h_u2z_w1z_s]
      _ = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * u_c) := by ring
  have h_lat_12_u1_w2_w : 2 * (w_a * b + Q₂) + (2 * v_c * d + P₂) =
      Q₂ * (2 * t_a + 2) + P₂ * (2 * r_c + 1) := by
    calc 2 * (w_a * b + Q₂) + (2 * v_c * d + P₂) = 2 * (w_a * b + v_c * d) + 2 * Q₂ + P₂ := by ring
      _ = 2 * (Q₂ * t_a + P₂ * r_c) + 2 * Q₂ + P₂ := by rw [h_u1z_w2z_w]
      _ = Q₂ * (2 * t_a + 2) + P₂ * (2 * r_c + 1) := by ring
  have h_lat_12_u1_w2_s : 2 * (s_a * b + Q₃) + (2 * z_c * d + P₃) =
      Q₃ * (2 * t_a + 2) + P₃ * (2 * r_c + 1) := by
    calc 2 * (s_a * b + Q₃) + (2 * z_c * d + P₃) = 2 * (s_a * b + z_c * d) + 2 * Q₃ + P₃ := by ring
      _ = 2 * (Q₃ * t_a + P₃ * r_c) + 2 * Q₃ + P₃ := by rw [h_u1z_w2z_s]
      _ = Q₃ * (2 * t_a + 2) + P₃ * (2 * r_c + 1) := by ring
  have h_lat_12_u2_w1_w : 2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂) =
      Q₂ * (2 * tbar_a + 2) + P₂ * (2 * u_c + 1) := by
    calc 2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂) = 2 * (wbar_a * b + w_c * d) + 2 * Q₂ + P₂ := by ring
      _ = 2 * (Q₂ * tbar_a + P₂ * u_c) + 2 * Q₂ + P₂ := by rw [h_u2z_w1z_w]
      _ = Q₂ * (2 * tbar_a + 2) + P₂ * (2 * u_c + 1) := by ring
  have h_lat_12_u2_w1_s : 2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃) =
      Q₃ * (2 * tbar_a + 2) + P₃ * (2 * u_c + 1) := by
    calc 2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃) = 2 * (sbar_a * b + s_c * d) + 2 * Q₃ + P₃ := by ring
      _ = 2 * (Q₃ * tbar_a + P₃ * u_c) + 2 * Q₃ + P₃ := by rw [h_u2z_w1z_s]
      _ = Q₃ * (2 * tbar_a + 2) + P₃ * (2 * u_c + 1) := by ring
  have h_lat_21_u1_w2_w : (2 * w_a * b + Q₂) + 2 * (v_c * d + P₂) =
      Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c + 2) := by
    calc (2 * w_a * b + Q₂) + 2 * (v_c * d + P₂) = 2 * (w_a * b + v_c * d) + Q₂ + 2 * P₂ := by ring
      _ = 2 * (Q₂ * t_a + P₂ * r_c) + Q₂ + 2 * P₂ := by rw [h_u1z_w2z_w]
      _ = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c + 2) := by ring
  have h_lat_21_u1_w2_s : (2 * s_a * b + Q₃) + 2 * (z_c * d + P₃) =
      Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c + 2) := by
    calc (2 * s_a * b + Q₃) + 2 * (z_c * d + P₃) = 2 * (s_a * b + z_c * d) + Q₃ + 2 * P₃ := by ring
      _ = 2 * (Q₃ * t_a + P₃ * r_c) + Q₃ + 2 * P₃ := by rw [h_u1z_w2z_s]
      _ = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c + 2) := by ring
  have h_lat_21_u2_w1_w : (2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂) =
      Q₂ * (2 * tbar_a + 1) + P₂ * (2 * u_c + 2) := by
    calc (2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂) = 2 * (wbar_a * b + w_c * d) + Q₂ + 2 * P₂ := by ring
      _ = 2 * (Q₂ * tbar_a + P₂ * u_c) + Q₂ + 2 * P₂ := by rw [h_u2z_w1z_w]
      _ = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * u_c + 2) := by ring
  have h_lat_21_u2_w1_s : (2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃) =
      Q₃ * (2 * tbar_a + 1) + P₃ * (2 * u_c + 2) := by
    calc (2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃) = 2 * (sbar_a * b + s_c * d) + Q₃ + 2 * P₃ := by ring
      _ = 2 * (Q₃ * tbar_a + P₃ * u_c) + Q₃ + 2 * P₃ := by rw [h_u2z_w1z_s]
      _ = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * u_c + 2) := by ring
  -- Universal cross-domain GCD combiner
  have h_cross_gcd : ∀ U W T R : ℕ,
      U ∣ p → W ∣ q →
      Nat.gcd U (Nat.gcd p q) = Nat.gcd T (Nat.gcd p q) →
      Nat.gcd W (Nat.gcd p q) = Nat.gcd R (Nat.gcd p q) →
      Nat.gcd U W = Nat.gcd (Nat.gcd T R) (Nat.gcd p q) := by
    intro U W T R hUp hWq hUT hWR
    apply Nat.dvd_antisymm
    · have hU : Nat.gcd U W ∣ U := Nat.gcd_dvd_left U W
      have hW : Nat.gcd U W ∣ W := Nat.gcd_dvd_right U W
      have hp_dvd : Nat.gcd U W ∣ p := dvd_trans hU hUp
      have hq_dvd : Nat.gcd U W ∣ q := dvd_trans hW hWq
      have hpq_dvd : Nat.gcd U W ∣ Nat.gcd p q := Nat.dvd_gcd hp_dvd hq_dvd
      have hT : Nat.gcd U W ∣ T :=
        dvd_trans (hUT ▸ Nat.dvd_gcd hU hpq_dvd) (Nat.gcd_dvd_left T (Nat.gcd p q))
      have hR : Nat.gcd U W ∣ R :=
        dvd_trans (hWR ▸ Nat.dvd_gcd hW hpq_dvd) (Nat.gcd_dvd_left R (Nat.gcd p q))
      exact Nat.dvd_gcd (Nat.dvd_gcd hT hR) hpq_dvd
    · have hT : Nat.gcd (Nat.gcd T R) (Nat.gcd p q) ∣ T :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left T R)
      have hR : Nat.gcd (Nat.gcd T R) (Nat.gcd p q) ∣ R :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right T R)
      have hpq : Nat.gcd (Nat.gcd T R) (Nat.gcd p q) ∣ Nat.gcd p q :=
        Nat.gcd_dvd_right _ _
      have hU : Nat.gcd (Nat.gcd T R) (Nat.gcd p q) ∣ U :=
        dvd_trans (hUT.symm ▸ Nat.dvd_gcd hT hpq) (Nat.gcd_dvd_left U (Nat.gcd p q))
      have hW : Nat.gcd (Nat.gcd T R) (Nat.gcd p q) ∣ W :=
        dvd_trans (hWR.symm ▸ Nat.dvd_gcd hR hpq) (Nat.gcd_dvd_left W (Nat.gcd p q))
      exact Nat.dvd_gcd hU hW
  exact ⟨⟨⟨⟨⟨⟨h_lat_01_u1_w2_w, h_lat_01_u1_w2_s⟩, ⟨h_lat_01_u2_w1_w, h_lat_01_u2_w1_s⟩⟩,
            ⟨⟨h_lat_10_u1_w2_w, h_lat_10_u1_w2_s⟩, ⟨h_lat_10_u2_w1_w, h_lat_10_u2_w1_s⟩⟩⟩,
           ⟨⟨⟨h_lat_02_u1_w2_w, h_lat_02_u1_w2_s⟩, ⟨h_lat_02_u2_w1_w, h_lat_02_u2_w1_s⟩⟩,
            ⟨⟨h_lat_20_u1_w2_w, h_lat_20_u1_w2_s⟩, ⟨h_lat_20_u2_w1_w, h_lat_20_u2_w1_s⟩⟩⟩⟩,
          ⟨⟨⟨h_lat_12_u1_w2_w, h_lat_12_u1_w2_s⟩, ⟨h_lat_12_u2_w1_w, h_lat_12_u2_w1_s⟩⟩,
           ⟨⟨h_lat_21_u1_w2_w, h_lat_21_u1_w2_s⟩, ⟨h_lat_21_u2_w1_w, h_lat_21_u2_w1_s⟩⟩⟩⟩,
        ⟨⟨⟨h_cross_gcd _ _ _ _ h_u1z_dvd_p h_w1o_dvd_q h_u1z_wp h_w1o_wp,
           h_cross_gcd _ _ _ _ h_u1z_dvd_p h_w2o_dvd_q h_u1z_wp h_w2o_wp⟩,
          ⟨h_cross_gcd _ _ _ _ h_u2z_dvd_p h_w1o_dvd_q h_u2z_wp h_w1o_wp,
           h_cross_gcd _ _ _ _ h_u2z_dvd_p h_w2o_dvd_q h_u2z_wp h_w2o_wp⟩⟩,
         ⟨⟨h_cross_gcd _ _ _ _ h_u1o_dvd_p h_w1z_dvd_q h_u1o_wp h_w1z_wp,
           h_cross_gcd _ _ _ _ h_u1o_dvd_p h_w2z_dvd_q h_u1o_wp h_w2z_wp⟩,
          ⟨h_cross_gcd _ _ _ _ h_u2o_dvd_p h_w1z_dvd_q h_u2o_wp h_w1z_wp,
           h_cross_gcd _ _ _ _ h_u2o_dvd_p h_w2z_dvd_q h_u2o_wp h_w2z_wp⟩⟩⟩,
        ⟨⟨⟨h_cross_gcd _ _ _ _ h_u1z_dvd_p h_w1_dvd_q h_u1z_wp h_w1_wp,
           h_cross_gcd _ _ _ _ h_u1z_dvd_p h_w2_dvd_q h_u1z_wp h_w2_wp⟩,
          ⟨h_cross_gcd _ _ _ _ h_u2z_dvd_p h_w1_dvd_q h_u2z_wp h_w1_wp,
           h_cross_gcd _ _ _ _ h_u2z_dvd_p h_w2_dvd_q h_u2z_wp h_w2_wp⟩⟩,
         ⟨⟨h_cross_gcd _ _ _ _ h_u1_dvd_p h_w1z_dvd_q h_u1_wp h_w1z_wp,
           h_cross_gcd _ _ _ _ h_u1_dvd_p h_w2z_dvd_q h_u1_wp h_w2z_wp⟩,
          ⟨h_cross_gcd _ _ _ _ h_u2_dvd_p h_w1z_dvd_q h_u2_wp h_w1z_wp,
           h_cross_gcd _ _ _ _ h_u2_dvd_p h_w2z_dvd_q h_u2_wp h_w2z_wp⟩⟩⟩,
        ⟨⟨⟨h_cross_gcd _ _ _ _ h_u1o_dvd_p h_w1_dvd_q h_u1o_wp h_w1_wp,
           h_cross_gcd _ _ _ _ h_u1o_dvd_p h_w2_dvd_q h_u1o_wp h_w2_wp⟩,
          ⟨h_cross_gcd _ _ _ _ h_u2o_dvd_p h_w1_dvd_q h_u2o_wp h_w1_wp,
           h_cross_gcd _ _ _ _ h_u2o_dvd_p h_w2_dvd_q h_u2o_wp h_w2_wp⟩⟩,
         ⟨⟨h_cross_gcd _ _ _ _ h_u1_dvd_p h_w1o_dvd_q h_u1_wp h_w1o_wp,
           h_cross_gcd _ _ _ _ h_u1_dvd_p h_w2o_dvd_q h_u1_wp h_w2o_wp⟩,
          ⟨h_cross_gcd _ _ _ _ h_u2_dvd_p h_w1o_dvd_q h_u2_wp h_w1o_wp,
           h_cross_gcd _ _ _ _ h_u2_dvd_p h_w2o_dvd_q h_u2_wp h_w2o_wp⟩⟩⟩⟩

/-- **Three-Layer Inter-Layer Lattice Coordinate GCDs and Cross-Determinants (Theorem 288)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`,
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Exact Coordinate GCDs of the 12 Inter-Layer Off-Diagonal Cross-Domain Sums**:
   - `gcd(U₁⁰ + W₂°) = gcd(t_a, r_c + 1)`, `gcd(U₂⁰ + W₁°) = gcd(tbar_a, u_c + 1)`,
     `gcd(U₁° + W₂⁰) = gcd(t_a + 1, r_c)`, `gcd(U₂° + W₁⁰) = gcd(tbar_a + 1, u_c)`,
   - `gcd(2 * U₁⁰ + W₂) = gcd(t_a, 2 * r_c + 1)`, `gcd(2 * U₂⁰ + W₁) = gcd(tbar_a, 2 * u_c + 1)`,
     `gcd(U₁ + 2 * W₂⁰) = gcd(2 * t_a + 1, r_c)`, `gcd(U₂ + 2 * W₁⁰) = gcd(2 * tbar_a + 1, u_c)`,
   - `gcd(2 * U₁° + W₂) = gcd(t_a + 1, 2 * r_c + 1)`, `gcd(2 * U₂° + W₁) = gcd(tbar_a + 1, 2 * u_c + 1)`,
     `gcd(U₁ + 2 * W₂°) = gcd(2 * t_a + 1, r_c + 1)`, `gcd(U₂ + 2 * W₁°) = gcd(2 * tbar_a + 1, u_c + 1)`.
2. **Inter-Layer Cross-Domain Cross-Determinants (Layer 0 with Layer 1)**:
   - `(w_a * b) * (s_c * d + P₃) + (b * q_a) * (d * p_c + 1) = (s_a * b) * (w_c * d + P₂) + p * q` and
     `(w_a * b) * (s_c * d + P₃) + b * q_a * (u_c + 1) = (s_a * b) * (w_c * d + P₂) + p * t_a`,
   - `(wbar_a * b) * (s_c * d + P₃) + p * q = (sbar_a * b) * (w_c * d + P₂) + (b * (q_a + 1)) * (d * p_c + 1)` and
     `(wbar_a * b) * (s_c * d + P₃) = (sbar_a * b) * (w_c * d + P₂) + p * tbar_a + b * (q_a + 1) * (u_c + 1)`,
   - `(s_a * b) * (v_c * d + P₂) = (w_a * b) * (z_c * d + P₃) + p * t_a + b * q_a * (r_c + 1)` and
     `(wbar_a * b) * (z_c * d + P₃) + p * tbar_a = (sbar_a * b) * (v_c * d + P₂) + b * (q_a + 1) * (r_c + 1)`,
   - `(w_a * b + Q₂) * (s_c * d) + b * q_a * u_c = (s_a * b + Q₃) * (w_c * d) + p * (t_a + 1) + u_c`,
     `(wbar_a * b + Q₂) * (s_c * d) = (sbar_a * b + Q₃) * (w_c * d) + p * (tbar_a + 1) + (b * (q_a + 1) + 1) * u_c`,
     `(s_a * b + Q₃) * (v_c * d) + r_c = (w_a * b + Q₂) * (z_c * d) + p * (t_a + 1) + b * q_a * r_c`,
     `(wbar_a * b + Q₂) * (z_c * d) + p * (tbar_a + 1) = (sbar_a * b + Q₃) * (v_c * d) + (b * (q_a + 1) + 1) * r_c`.
3. **Inter-Layer Cross-Domain Cross-Determinants (Layer 0 with Layer 2)**:
   - `(w_a * b) * (2 * s_c * d + P₃) + b * q_a * (2 * u_c + 1) = (s_a * b) * (2 * w_c * d + P₂) + 2 * p * t_a`,
   - `(wbar_a * b) * (2 * s_c * d + P₃) = (sbar_a * b) * (2 * w_c * d + P₂) + 2 * p * tbar_a + b * (q_a + 1) * (2 * u_c + 1)`,
   - `(s_a * b) * (2 * v_c * d + P₂) = (w_a * b) * (2 * z_c * d + P₃) + 2 * p * t_a + b * q_a * (2 * r_c + 1)`,
   - `(wbar_a * b) * (2 * z_c * d + P₃) + 2 * p * tbar_a = (sbar_a * b) * (2 * v_c * d + P₂) + b * (q_a + 1) * (2 * r_c + 1)`,
   - `(2 * w_a * b + Q₂) * (s_c * d) + 2 * b * q_a * u_c = (2 * s_a * b + Q₃) * (w_c * d) + p * (2 * t_a + 1) + u_c`,
   - `(2 * wbar_a * b + Q₂) * (s_c * d) = (2 * sbar_a * b + Q₃) * (w_c * d) + p * (2 * tbar_a + 1) + (2 * b * (q_a + 1) + 1) * u_c`,
   - `(2 * s_a * b + Q₃) * (v_c * d) + r_c = (2 * w_a * b + Q₂) * (z_c * d) + p * (2 * t_a + 1) + 2 * b * q_a * r_c`,
   - `(2 * wbar_a * b + Q₂) * (z_c * d) + p * (2 * tbar_a + 1) = (2 * sbar_a * b + Q₃) * (v_c * d) + (2 * b * (q_a + 1) + 1) * r_c`.
4. **Universal 24-Pair Inter-Layer Cross-Domain Coprimality under `Nat.Coprime p q`**:
   - If `Nat.Coprime p q`, then all 24 inter-layer pairs `(U, W)` between `{U₁⁰, U₂⁰, U₁°, U₂°, U₁, U₂}` and `{W₁⁰, W₂⁰, W₁°, W₂°, W₁, W₂}` satisfy `Nat.Coprime (gcd(U)) (gcd(W))`. -/
theorem three_layer_inter_layer_lattice_coord_gcds_and_cross_determinants_of_lt_Q₃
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
    -- 1. Exact coordinate GCDs of the 12 inter-layer off-diagonal cross-domain sums
    ((((Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)) = Nat.gcd t_a (r_c + 1) ∧
        Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃)) =
          Nat.gcd tbar_a (u_c + 1)) ∧
       (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d) = Nat.gcd (t_a + 1) r_c ∧
        Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d) =
          Nat.gcd (tbar_a + 1) u_c)) ∧
      ((Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)) =
          Nat.gcd t_a (2 * r_c + 1) ∧
        Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃)) =
          Nat.gcd tbar_a (2 * u_c + 1)) ∧
       (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)) =
          Nat.gcd (2 * t_a + 1) r_c ∧
        Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) =
          Nat.gcd (2 * tbar_a + 1) u_c))) ∧
     ((Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂))
         (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) = Nat.gcd (t_a + 1) (2 * r_c + 1) ∧
       Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂))
         (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) = Nat.gcd (tbar_a + 1) (2 * u_c + 1)) ∧
      (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂))
         ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) = Nat.gcd (2 * t_a + 1) (r_c + 1) ∧
       Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂))
         ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) = Nat.gcd (2 * tbar_a + 1) (u_c + 1)))) ∧
    -- 2. Inter-layer cross-domain cross-determinants (Layer 0 with Layer 1)
    (((((w_a * b) * (s_c * d + P₃) + (b * q_a) * (d * p_c + 1) =
          (s_a * b) * (w_c * d + P₂) + p * q ∧
        (w_a * b) * (s_c * d + P₃) + b * q_a * (u_c + 1) =
          (s_a * b) * (w_c * d + P₂) + p * t_a) ∧
       ((wbar_a * b) * (s_c * d + P₃) + p * q =
          (sbar_a * b) * (w_c * d + P₂) + (b * (q_a + 1)) * (d * p_c + 1) ∧
        (wbar_a * b) * (s_c * d + P₃) =
          (sbar_a * b) * (w_c * d + P₂) + p * tbar_a + b * (q_a + 1) * (u_c + 1))) ∧
      ((s_a * b) * (v_c * d + P₂) =
         (w_a * b) * (z_c * d + P₃) + p * t_a + b * q_a * (r_c + 1) ∧
       (wbar_a * b) * (z_c * d + P₃) + p * tbar_a =
         (sbar_a * b) * (v_c * d + P₂) + b * (q_a + 1) * (r_c + 1))) ∧
     (((w_a * b + Q₂) * (s_c * d) + b * q_a * u_c =
         (s_a * b + Q₃) * (w_c * d) + p * (t_a + 1) + u_c ∧
       (wbar_a * b + Q₂) * (s_c * d) =
         (sbar_a * b + Q₃) * (w_c * d) + p * (tbar_a + 1) + (b * (q_a + 1) + 1) * u_c) ∧
      ((s_a * b + Q₃) * (v_c * d) + r_c =
         (w_a * b + Q₂) * (z_c * d) + p * (t_a + 1) + b * q_a * r_c ∧
       (wbar_a * b + Q₂) * (z_c * d) + p * (tbar_a + 1) =
         (sbar_a * b + Q₃) * (v_c * d) + (b * (q_a + 1) + 1) * r_c))) ∧
    -- 3. Inter-layer cross-domain cross-determinants (Layer 0 with Layer 2)
    ((((w_a * b) * (2 * s_c * d + P₃) + b * q_a * (2 * u_c + 1) =
         (s_a * b) * (2 * w_c * d + P₂) + 2 * p * t_a ∧
       (wbar_a * b) * (2 * s_c * d + P₃) =
         (sbar_a * b) * (2 * w_c * d + P₂) + 2 * p * tbar_a + b * (q_a + 1) * (2 * u_c + 1)) ∧
      ((s_a * b) * (2 * v_c * d + P₂) =
         (w_a * b) * (2 * z_c * d + P₃) + 2 * p * t_a + b * q_a * (2 * r_c + 1) ∧
       (wbar_a * b) * (2 * z_c * d + P₃) + 2 * p * tbar_a =
         (sbar_a * b) * (2 * v_c * d + P₂) + b * (q_a + 1) * (2 * r_c + 1))) ∧
     (((2 * w_a * b + Q₂) * (s_c * d) + 2 * b * q_a * u_c =
         (2 * s_a * b + Q₃) * (w_c * d) + p * (2 * t_a + 1) + u_c ∧
       (2 * wbar_a * b + Q₂) * (s_c * d) =
         (2 * sbar_a * b + Q₃) * (w_c * d) + p * (2 * tbar_a + 1) +
           (2 * b * (q_a + 1) + 1) * u_c) ∧
      ((2 * s_a * b + Q₃) * (v_c * d) + r_c =
         (2 * w_a * b + Q₂) * (z_c * d) + p * (2 * t_a + 1) + 2 * b * q_a * r_c ∧
       (2 * wbar_a * b + Q₂) * (z_c * d) + p * (2 * tbar_a + 1) =
         (2 * sbar_a * b + Q₃) * (v_c * d) + (2 * b * (q_a + 1) + 1) * r_c))) ∧
    -- 4. Universal 24-pair inter-layer cross-domain coprimality under Coprime p q
    (Nat.Coprime p q →
     (((Nat.Coprime (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) ∧
        Nat.Coprime (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∧
        Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) ∧
        Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))) ∧
       (Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (w_c * d) (s_c * d)) ∧
        Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (v_c * d) (z_c * d)) ∧
        Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (w_c * d) (s_c * d)) ∧
        Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (v_c * d) (z_c * d)))) ∧
      ((Nat.Coprime (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) ∧
        Nat.Coprime (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∧
        Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b))
          (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) ∧
        Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b))
          (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))) ∧
       (Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (w_c * d) (s_c * d)) ∧
        Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (v_c * d) (z_c * d)) ∧
        Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
          (Nat.gcd (w_c * d) (s_c * d)) ∧
        Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
          (Nat.gcd (v_c * d) (z_c * d))))) ∧
     ((Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
         (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) ∧
       Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
         (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∧
       Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
         (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) ∧
       Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
         (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))) ∧
      (Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
         (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) ∧
       Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
         (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∧
       Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
         (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) ∧
       Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
         (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))))) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have h_du := floor_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hd_pos hq_fac
  have h_uc_add : p + u_c = d * p_c := Nat.add_sub_of_le h_du.2.1.1.1
  clear h_du
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_rc_add : d * k_c + r_c = p := h_jd.1.2.2.2.2
  clear h_jd
  have h_285 := unshifted_cofactor_vectors_cross_determinants_and_midpoint_relations_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_detP : (s_a * b) * P₂ = (w_a * b) * P₃ + b * q_a := h_285.1.1.1.2.1
  have h_u2_detP : (wbar_a * b) * P₃ = (sbar_a * b) * P₂ + b * (q_a + 1) := h_285.1.1.2.2.1
  have h_w1_detQ : (s_c * d) * Q₂ = (w_c * d) * Q₃ + d * p_c := h_285.1.2.1.1
  have h_w2_detQ : (v_c * d) * Q₃ = (z_c * d) * Q₂ + d * k_c := h_285.1.2.2.1
  have h_cd_u1_w1_qp : (w_a * b) * (s_c * d) + (b * q_a) * (d * p_c) =
      (s_a * b) * (w_c * d) + p * q := h_285.2.2.1.1.1.1
  have h_cd_u1_w1_rem : (w_a * b) * (s_c * d) + b * q_a * u_c =
      (s_a * b) * (w_c * d) + p * t_a := h_285.2.2.1.1.1.2
  have h_cd_u2_w1_qp : (wbar_a * b) * (s_c * d) + p * q =
      (sbar_a * b) * (w_c * d) + (b * (q_a + 1)) * (d * p_c) := h_285.2.2.1.1.2.1
  have h_cd_u2_w1_rem : (wbar_a * b) * (s_c * d) =
      (sbar_a * b) * (w_c * d) + p * tbar_a + b * (q_a + 1) * u_c := h_285.2.2.1.1.2.2
  have h_cd_u1_w2_rem : (s_a * b) * (v_c * d) =
      (w_a * b) * (z_c * d) + p * t_a + b * q_a * r_c := h_285.2.2.1.2.1.2
  have h_cd_u2_w2_rem : (wbar_a * b) * (z_c * d) + p * tbar_a =
      (sbar_a * b) * (v_c * d) + b * (q_a + 1) * r_c := h_285.2.2.1.2.2.2
  clear h_285
  have h_287 := three_layer_inter_layer_cross_domain_lattice_and_joint_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_lat_01_u1_w2 := h_287.1.1.1.1.1
  have h_lat_01_u2_w1 := h_287.1.1.1.1.2
  have h_lat_10_u1_w2 := h_287.1.1.1.2.1
  have h_lat_10_u2_w1 := h_287.1.1.1.2.2
  have h_lat_02_u1_w2 := h_287.1.1.2.1.1
  have h_lat_02_u2_w1 := h_287.1.1.2.1.2
  have h_lat_20_u1_w2 := h_287.1.1.2.2.1
  have h_lat_20_u2_w1 := h_287.1.1.2.2.2
  have h_lat_12_u1_w2 := h_287.1.2.1.1
  have h_lat_12_u2_w1 := h_287.1.2.1.2
  have h_lat_21_u1_w2 := h_287.1.2.2.1
  have h_lat_21_u2_w1 := h_287.1.2.2.2
  -- Extract the 24 joint GCDs from h_287
  have h_g01_11 := h_287.2.1.1.1.1
  have h_g01_12 := h_287.2.1.1.1.2
  have h_g01_21 := h_287.2.1.1.2.1
  have h_g01_22 := h_287.2.1.1.2.2
  have h_g10_11 := h_287.2.1.2.1.1
  have h_g10_12 := h_287.2.1.2.1.2
  have h_g10_21 := h_287.2.1.2.2.1
  have h_g10_22 := h_287.2.1.2.2.2
  have h_g02_11 := h_287.2.2.1.1.1.1
  have h_g02_12 := h_287.2.2.1.1.1.2
  have h_g02_21 := h_287.2.2.1.1.2.1
  have h_g02_22 := h_287.2.2.1.1.2.2
  have h_g20_11 := h_287.2.2.1.2.1.1
  have h_g20_12 := h_287.2.2.1.2.1.2
  have h_g20_21 := h_287.2.2.1.2.2.1
  have h_g20_22 := h_287.2.2.1.2.2.2
  have h_g12_11 := h_287.2.2.2.1.1.1
  have h_g12_12 := h_287.2.2.2.1.1.2
  have h_g12_21 := h_287.2.2.2.1.2.1
  have h_g12_22 := h_287.2.2.2.1.2.2
  have h_g21_11 := h_287.2.2.2.2.1.1
  have h_g21_12 := h_287.2.2.2.2.1.2
  have h_g21_21 := h_287.2.2.2.2.2.1
  have h_g21_22 := h_287.2.2.2.2.2.2
  clear h_287
  -- 1. Exact coordinate GCDs of the 12 inter-layer off-diagonal cross-domain sums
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
  have h_odd_K : ∀ m : ℕ, Nat.Coprime 2 (2 * m + 1) := by
    intro m
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hm : Nat.gcd 2 (2 * m + 1) ∣ 2 * m :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left 2 (2 * m + 1)) m
    exact (Nat.dvd_add_right hm).mp (Nat.gcd_dvd_right 2 (2 * m + 1))
  have h_gcd_2u_odd : ∀ u m : ℕ, Nat.gcd (2 * u) (2 * m + 1) = Nat.gcd u (2 * m + 1) := by
    intro u m
    exact (h_odd_K m).gcd_mul_left_cancel u
  have h_gcd_odd_2v : ∀ m v : ℕ, Nat.gcd (2 * m + 1) (2 * v) = Nat.gcd (2 * m + 1) v := by
    intro m v
    rw [Nat.gcd_comm, h_gcd_2u_odd v m, Nat.gcd_comm]
  have h_cg_01_1 : Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)) =
      Nat.gcd t_a (r_c + 1) := by
    rw [h_lat_01_u1_w2.1, h_lat_01_u1_w2.2, h_gcd_sl2]
  have h_cg_01_2 : Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃)) =
      Nat.gcd tbar_a (u_c + 1) := by
    rw [h_lat_01_u2_w1.1, h_lat_01_u2_w1.2, h_gcd_sl2]
  have h_cg_10_1 : Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d) =
      Nat.gcd (t_a + 1) r_c := by
    rw [h_lat_10_u1_w2.1, h_lat_10_u1_w2.2, h_gcd_sl2]
  have h_cg_10_2 : Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d) =
      Nat.gcd (tbar_a + 1) u_c := by
    rw [h_lat_10_u2_w1.1, h_lat_10_u2_w1.2, h_gcd_sl2]
  have h_cg_02_1 : Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂))
      (2 * (s_a * b) + (2 * z_c * d + P₃)) = Nat.gcd t_a (2 * r_c + 1) := by
    rw [h_lat_02_u1_w2.1, h_lat_02_u1_w2.2, h_gcd_sl2, h_gcd_2u_odd]
  have h_cg_02_2 : Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂))
      (2 * (sbar_a * b) + (2 * s_c * d + P₃)) = Nat.gcd tbar_a (2 * u_c + 1) := by
    rw [h_lat_02_u2_w1.1, h_lat_02_u2_w1.2, h_gcd_sl2, h_gcd_2u_odd]
  have h_cg_20_1 : Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d))
      ((2 * s_a * b + Q₃) + 2 * (z_c * d)) = Nat.gcd (2 * t_a + 1) r_c := by
    rw [h_lat_20_u1_w2.1, h_lat_20_u1_w2.2, h_gcd_sl2, h_gcd_odd_2v]
  have h_cg_20_2 : Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d))
      ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) = Nat.gcd (2 * tbar_a + 1) u_c := by
    rw [h_lat_20_u2_w1.1, h_lat_20_u2_w1.2, h_gcd_sl2, h_gcd_odd_2v]
  have h_cg_12_1 : Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂))
      (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) = Nat.gcd (t_a + 1) (2 * r_c + 1) := by
    rw [h_lat_12_u1_w2.1, h_lat_12_u1_w2.2, h_gcd_sl2,
        show 2 * t_a + 2 = 2 * (t_a + 1) by ring, h_gcd_2u_odd]
  have h_cg_12_2 : Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂))
      (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) = Nat.gcd (tbar_a + 1) (2 * u_c + 1) := by
    rw [h_lat_12_u2_w1.1, h_lat_12_u2_w1.2, h_gcd_sl2,
        show 2 * tbar_a + 2 = 2 * (tbar_a + 1) by ring, h_gcd_2u_odd]
  have h_cg_21_1 : Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂))
      ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) = Nat.gcd (2 * t_a + 1) (r_c + 1) := by
    rw [h_lat_21_u1_w2.1, h_lat_21_u1_w2.2, h_gcd_sl2,
        show 2 * r_c + 2 = 2 * (r_c + 1) by ring, h_gcd_odd_2v]
  have h_cg_21_2 : Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂))
      ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) = Nat.gcd (2 * tbar_a + 1) (u_c + 1) := by
    rw [h_lat_21_u2_w1.1, h_lat_21_u2_w1.2, h_gcd_sl2,
        show 2 * u_c + 2 = 2 * (u_c + 1) by ring, h_gcd_odd_2v]
  -- 2. Inter-layer cross-domain cross-determinants (Layer 0 with Layer 1)
  have h_cd_01_u1_w1_qp : (w_a * b) * (s_c * d + P₃) + (b * q_a) * (d * p_c + 1) =
      (s_a * b) * (w_c * d + P₂) + p * q := by
    calc (w_a * b) * (s_c * d + P₃) + (b * q_a) * (d * p_c + 1)
        = ((w_a * b) * (s_c * d) + (b * q_a) * (d * p_c)) + ((w_a * b) * P₃ + b * q_a) := by ring
      _ = ((s_a * b) * (w_c * d) + p * q) + (s_a * b) * P₂ := by rw [h_cd_u1_w1_qp, ← h_u1_detP]
      _ = (s_a * b) * (w_c * d + P₂) + p * q := by ring
  have h_cd_01_u1_w1_rem : (w_a * b) * (s_c * d + P₃) + b * q_a * (u_c + 1) =
      (s_a * b) * (w_c * d + P₂) + p * t_a := by
    calc (w_a * b) * (s_c * d + P₃) + b * q_a * (u_c + 1)
        = ((w_a * b) * (s_c * d) + b * q_a * u_c) + ((w_a * b) * P₃ + b * q_a) := by ring
      _ = ((s_a * b) * (w_c * d) + p * t_a) + (s_a * b) * P₂ := by rw [h_cd_u1_w1_rem, ← h_u1_detP]
      _ = (s_a * b) * (w_c * d + P₂) + p * t_a := by ring
  have h_cd_01_u2_w1_qp : (wbar_a * b) * (s_c * d + P₃) + p * q =
      (sbar_a * b) * (w_c * d + P₂) + (b * (q_a + 1)) * (d * p_c + 1) := by
    calc (wbar_a * b) * (s_c * d + P₃) + p * q
        = ((wbar_a * b) * (s_c * d) + p * q) + (wbar_a * b) * P₃ := by ring
      _ = ((sbar_a * b) * (w_c * d) + (b * (q_a + 1)) * (d * p_c)) +
          ((sbar_a * b) * P₂ + b * (q_a + 1)) := by rw [h_cd_u2_w1_qp, h_u2_detP]
      _ = (sbar_a * b) * (w_c * d + P₂) + (b * (q_a + 1)) * (d * p_c + 1) := by ring
  have h_cd_01_u2_w1_rem : (wbar_a * b) * (s_c * d + P₃) =
      (sbar_a * b) * (w_c * d + P₂) + p * tbar_a + b * (q_a + 1) * (u_c + 1) := by
    calc (wbar_a * b) * (s_c * d + P₃)
        = (wbar_a * b) * (s_c * d) + (wbar_a * b) * P₃ := by ring
      _ = ((sbar_a * b) * (w_c * d) + p * tbar_a + b * (q_a + 1) * u_c) +
          ((sbar_a * b) * P₂ + b * (q_a + 1)) := by rw [h_cd_u2_w1_rem, h_u2_detP]
      _ = (sbar_a * b) * (w_c * d + P₂) + p * tbar_a + b * (q_a + 1) * (u_c + 1) := by ring
  have h_cd_01_u1_w2_rem : (s_a * b) * (v_c * d + P₂) =
      (w_a * b) * (z_c * d + P₃) + p * t_a + b * q_a * (r_c + 1) := by
    calc (s_a * b) * (v_c * d + P₂)
        = (s_a * b) * (v_c * d) + (s_a * b) * P₂ := by ring
      _ = ((w_a * b) * (z_c * d) + p * t_a + b * q_a * r_c) +
          ((w_a * b) * P₃ + b * q_a) := by rw [h_cd_u1_w2_rem, h_u1_detP]
      _ = (w_a * b) * (z_c * d + P₃) + p * t_a + b * q_a * (r_c + 1) := by ring
  have h_cd_01_u2_w2_rem : (wbar_a * b) * (z_c * d + P₃) + p * tbar_a =
      (sbar_a * b) * (v_c * d + P₂) + b * (q_a + 1) * (r_c + 1) := by
    calc (wbar_a * b) * (z_c * d + P₃) + p * tbar_a
        = ((wbar_a * b) * (z_c * d) + p * tbar_a) + (wbar_a * b) * P₃ := by ring
      _ = ((sbar_a * b) * (v_c * d) + b * (q_a + 1) * r_c) +
          ((sbar_a * b) * P₂ + b * (q_a + 1)) := by rw [h_cd_u2_w2_rem, h_u2_detP]
      _ = (sbar_a * b) * (v_c * d + P₂) + b * (q_a + 1) * (r_c + 1) := by ring
  have h_cd_10_u1_w1_rem : (w_a * b + Q₂) * (s_c * d) + b * q_a * u_c =
      (s_a * b + Q₃) * (w_c * d) + p * (t_a + 1) + u_c := by
    calc (w_a * b + Q₂) * (s_c * d) + b * q_a * u_c
        = ((w_a * b) * (s_c * d) + b * q_a * u_c) + (s_c * d) * Q₂ := by ring
      _ = ((s_a * b) * (w_c * d) + p * t_a) + ((w_c * d) * Q₃ + d * p_c) := by
          rw [h_cd_u1_w1_rem, h_w1_detQ]
      _ = ((s_a * b) * (w_c * d) + p * t_a) + ((w_c * d) * Q₃ + (p + u_c)) := by
          rw [← h_uc_add]
      _ = (s_a * b + Q₃) * (w_c * d) + p * (t_a + 1) + u_c := by ring
  have h_cd_10_u2_w1_rem : (wbar_a * b + Q₂) * (s_c * d) =
      (sbar_a * b + Q₃) * (w_c * d) + p * (tbar_a + 1) + (b * (q_a + 1) + 1) * u_c := by
    calc (wbar_a * b + Q₂) * (s_c * d)
        = (wbar_a * b) * (s_c * d) + (s_c * d) * Q₂ := by ring
      _ = ((sbar_a * b) * (w_c * d) + p * tbar_a + b * (q_a + 1) * u_c) +
          ((w_c * d) * Q₃ + d * p_c) := by rw [h_cd_u2_w1_rem, h_w1_detQ]
      _ = ((sbar_a * b) * (w_c * d) + p * tbar_a + b * (q_a + 1) * u_c) +
          ((w_c * d) * Q₃ + (p + u_c)) := by rw [← h_uc_add]
      _ = (sbar_a * b + Q₃) * (w_c * d) + p * (tbar_a + 1) + (b * (q_a + 1) + 1) * u_c := by ring
  have h_cd_10_u1_w2_rem : (s_a * b + Q₃) * (v_c * d) + r_c =
      (w_a * b + Q₂) * (z_c * d) + p * (t_a + 1) + b * q_a * r_c := by
    calc (s_a * b + Q₃) * (v_c * d) + r_c
        = (s_a * b) * (v_c * d) + (v_c * d) * Q₃ + r_c := by ring
      _ = ((w_a * b) * (z_c * d) + p * t_a + b * q_a * r_c) +
          ((z_c * d) * Q₂ + d * k_c) + r_c := by rw [h_cd_u1_w2_rem, h_w2_detQ]
      _ = (w_a * b + Q₂) * (z_c * d) + p * t_a + (d * k_c + r_c) + b * q_a * r_c := by ring
      _ = (w_a * b + Q₂) * (z_c * d) + p * t_a + p + b * q_a * r_c := by rw [h_rc_add]
      _ = (w_a * b + Q₂) * (z_c * d) + p * (t_a + 1) + b * q_a * r_c := by ring
  have h_cd_10_u2_w2_rem : (wbar_a * b + Q₂) * (z_c * d) + p * (tbar_a + 1) =
      (sbar_a * b + Q₃) * (v_c * d) + (b * (q_a + 1) + 1) * r_c := by
    calc (wbar_a * b + Q₂) * (z_c * d) + p * (tbar_a + 1)
        = ((wbar_a * b) * (z_c * d) + p * tbar_a) + (z_c * d) * Q₂ + p := by ring
      _ = ((sbar_a * b) * (v_c * d) + b * (q_a + 1) * r_c) + (z_c * d) * Q₂ +
          (d * k_c + r_c) := by rw [h_cd_u2_w2_rem, ← h_rc_add]
      _ = (sbar_a * b) * (v_c * d) + ((z_c * d) * Q₂ + d * k_c) +
          (b * (q_a + 1) + 1) * r_c := by ring
      _ = (sbar_a * b) * (v_c * d) + (v_c * d) * Q₃ +
          (b * (q_a + 1) + 1) * r_c := by rw [← h_w2_detQ]
      _ = (sbar_a * b + Q₃) * (v_c * d) + (b * (q_a + 1) + 1) * r_c := by ring
  -- 3. Inter-layer cross-domain cross-determinants (Layer 0 with Layer 2)
  have h_cd_02_u1_w1_rem : (w_a * b) * (2 * s_c * d + P₃) + b * q_a * (2 * u_c + 1) =
      (s_a * b) * (2 * w_c * d + P₂) + 2 * p * t_a := by
    calc (w_a * b) * (2 * s_c * d + P₃) + b * q_a * (2 * u_c + 1)
        = 2 * ((w_a * b) * (s_c * d) + b * q_a * u_c) + ((w_a * b) * P₃ + b * q_a) := by ring
      _ = 2 * ((s_a * b) * (w_c * d) + p * t_a) + (s_a * b) * P₂ := by
          rw [h_cd_u1_w1_rem, ← h_u1_detP]
      _ = (s_a * b) * (2 * w_c * d + P₂) + 2 * p * t_a := by ring
  have h_cd_02_u2_w1_rem : (wbar_a * b) * (2 * s_c * d + P₃) =
      (sbar_a * b) * (2 * w_c * d + P₂) + 2 * p * tbar_a + b * (q_a + 1) * (2 * u_c + 1) := by
    calc (wbar_a * b) * (2 * s_c * d + P₃)
        = 2 * ((wbar_a * b) * (s_c * d)) + (wbar_a * b) * P₃ := by ring
      _ = 2 * ((sbar_a * b) * (w_c * d) + p * tbar_a + b * (q_a + 1) * u_c) +
          ((sbar_a * b) * P₂ + b * (q_a + 1)) := by rw [h_cd_u2_w1_rem, h_u2_detP]
      _ = (sbar_a * b) * (2 * w_c * d + P₂) + 2 * p * tbar_a +
          b * (q_a + 1) * (2 * u_c + 1) := by ring
  have h_cd_02_u1_w2_rem : (s_a * b) * (2 * v_c * d + P₂) =
      (w_a * b) * (2 * z_c * d + P₃) + 2 * p * t_a + b * q_a * (2 * r_c + 1) := by
    calc (s_a * b) * (2 * v_c * d + P₂)
        = 2 * ((s_a * b) * (v_c * d)) + (s_a * b) * P₂ := by ring
      _ = 2 * ((w_a * b) * (z_c * d) + p * t_a + b * q_a * r_c) +
          ((w_a * b) * P₃ + b * q_a) := by rw [h_cd_u1_w2_rem, h_u1_detP]
      _ = (w_a * b) * (2 * z_c * d + P₃) + 2 * p * t_a + b * q_a * (2 * r_c + 1) := by ring
  have h_cd_02_u2_w2_rem : (wbar_a * b) * (2 * z_c * d + P₃) + 2 * p * tbar_a =
      (sbar_a * b) * (2 * v_c * d + P₂) + b * (q_a + 1) * (2 * r_c + 1) := by
    calc (wbar_a * b) * (2 * z_c * d + P₃) + 2 * p * tbar_a
        = 2 * ((wbar_a * b) * (z_c * d) + p * tbar_a) + (wbar_a * b) * P₃ := by ring
      _ = 2 * ((sbar_a * b) * (v_c * d) + b * (q_a + 1) * r_c) +
          ((sbar_a * b) * P₂ + b * (q_a + 1)) := by rw [h_cd_u2_w2_rem, h_u2_detP]
      _ = (sbar_a * b) * (2 * v_c * d + P₂) + b * (q_a + 1) * (2 * r_c + 1) := by ring
  have h_cd_20_u1_w1_rem : (2 * w_a * b + Q₂) * (s_c * d) + 2 * b * q_a * u_c =
      (2 * s_a * b + Q₃) * (w_c * d) + p * (2 * t_a + 1) + u_c := by
    calc (2 * w_a * b + Q₂) * (s_c * d) + 2 * b * q_a * u_c
        = 2 * ((w_a * b) * (s_c * d) + b * q_a * u_c) + (s_c * d) * Q₂ := by ring
      _ = 2 * ((s_a * b) * (w_c * d) + p * t_a) + ((w_c * d) * Q₃ + d * p_c) := by
          rw [h_cd_u1_w1_rem, h_w1_detQ]
      _ = 2 * ((s_a * b) * (w_c * d) + p * t_a) + ((w_c * d) * Q₃ + (p + u_c)) := by
          rw [← h_uc_add]
      _ = (2 * s_a * b + Q₃) * (w_c * d) + p * (2 * t_a + 1) + u_c := by ring
  have h_cd_20_u2_w1_rem : (2 * wbar_a * b + Q₂) * (s_c * d) =
      (2 * sbar_a * b + Q₃) * (w_c * d) + p * (2 * tbar_a + 1) +
        (2 * b * (q_a + 1) + 1) * u_c := by
    calc (2 * wbar_a * b + Q₂) * (s_c * d)
        = 2 * ((wbar_a * b) * (s_c * d)) + (s_c * d) * Q₂ := by ring
      _ = 2 * ((sbar_a * b) * (w_c * d) + p * tbar_a + b * (q_a + 1) * u_c) +
          ((w_c * d) * Q₃ + d * p_c) := by rw [h_cd_u2_w1_rem, h_w1_detQ]
      _ = 2 * ((sbar_a * b) * (w_c * d) + p * tbar_a + b * (q_a + 1) * u_c) +
          ((w_c * d) * Q₃ + (p + u_c)) := by rw [← h_uc_add]
      _ = (2 * sbar_a * b + Q₃) * (w_c * d) + p * (2 * tbar_a + 1) +
          (2 * b * (q_a + 1) + 1) * u_c := by ring
  have h_cd_20_u1_w2_rem : (2 * s_a * b + Q₃) * (v_c * d) + r_c =
      (2 * w_a * b + Q₂) * (z_c * d) + p * (2 * t_a + 1) + 2 * b * q_a * r_c := by
    calc (2 * s_a * b + Q₃) * (v_c * d) + r_c
        = 2 * ((s_a * b) * (v_c * d)) + (v_c * d) * Q₃ + r_c := by ring
      _ = 2 * ((w_a * b) * (z_c * d) + p * t_a + b * q_a * r_c) +
          ((z_c * d) * Q₂ + d * k_c) + r_c := by rw [h_cd_u1_w2_rem, h_w2_detQ]
      _ = (2 * w_a * b + Q₂) * (z_c * d) + 2 * p * t_a + (d * k_c + r_c) +
          2 * b * q_a * r_c := by ring
      _ = (2 * w_a * b + Q₂) * (z_c * d) + 2 * p * t_a + p + 2 * b * q_a * r_c := by
          rw [h_rc_add]
      _ = (2 * w_a * b + Q₂) * (z_c * d) + p * (2 * t_a + 1) + 2 * b * q_a * r_c := by ring
  have h_cd_20_u2_w2_rem : (2 * wbar_a * b + Q₂) * (z_c * d) + p * (2 * tbar_a + 1) =
      (2 * sbar_a * b + Q₃) * (v_c * d) + (2 * b * (q_a + 1) + 1) * r_c := by
    calc (2 * wbar_a * b + Q₂) * (z_c * d) + p * (2 * tbar_a + 1)
        = 2 * ((wbar_a * b) * (z_c * d) + p * tbar_a) + (z_c * d) * Q₂ + p := by ring
      _ = 2 * ((sbar_a * b) * (v_c * d) + b * (q_a + 1) * r_c) + (z_c * d) * Q₂ +
          (d * k_c + r_c) := by rw [h_cd_u2_w2_rem, ← h_rc_add]
      _ = 2 * (sbar_a * b) * (v_c * d) + ((z_c * d) * Q₂ + d * k_c) +
          (2 * b * (q_a + 1) + 1) * r_c := by ring
      _ = 2 * (sbar_a * b) * (v_c * d) + (v_c * d) * Q₃ +
          (2 * b * (q_a + 1) + 1) * r_c := by rw [← h_w2_detQ]
      _ = (2 * sbar_a * b + Q₃) * (v_c * d) + (2 * b * (q_a + 1) + 1) * r_c := by ring
  -- 4. Universal 24-pair inter-layer cross-domain coprimality under Coprime p q
  have h_cop_from_gcd : ∀ U W K : ℕ,
      Nat.gcd U W = Nat.gcd K (Nat.gcd p q) → Nat.Coprime p q → Nat.Coprime U W := by
    intro U W K h_eq h_cop
    rw [Nat.Coprime, h_eq, h_cop.gcd_eq_one, Nat.gcd_one_right]
  exact ⟨⟨⟨⟨⟨h_cg_01_1, h_cg_01_2⟩, ⟨h_cg_10_1, h_cg_10_2⟩⟩,
           ⟨⟨h_cg_02_1, h_cg_02_2⟩, ⟨h_cg_20_1, h_cg_20_2⟩⟩⟩,
          ⟨⟨h_cg_12_1, h_cg_12_2⟩, ⟨h_cg_21_1, h_cg_21_2⟩⟩⟩,
        ⟨⟨⟨⟨h_cd_01_u1_w1_qp, h_cd_01_u1_w1_rem⟩, ⟨h_cd_01_u2_w1_qp, h_cd_01_u2_w1_rem⟩⟩,
          ⟨h_cd_01_u1_w2_rem, h_cd_01_u2_w2_rem⟩⟩,
         ⟨⟨h_cd_10_u1_w1_rem, h_cd_10_u2_w1_rem⟩, ⟨h_cd_10_u1_w2_rem, h_cd_10_u2_w2_rem⟩⟩⟩,
        ⟨⟨⟨h_cd_02_u1_w1_rem, h_cd_02_u2_w1_rem⟩, ⟨h_cd_02_u1_w2_rem, h_cd_02_u2_w2_rem⟩⟩,
         ⟨⟨h_cd_20_u1_w1_rem, h_cd_20_u2_w1_rem⟩, ⟨h_cd_20_u1_w2_rem, h_cd_20_u2_w2_rem⟩⟩⟩,
        fun h_cop =>
          ⟨⟨⟨⟨h_cop_from_gcd _ _ _ h_g01_11 h_cop,
              h_cop_from_gcd _ _ _ h_g01_12 h_cop,
              h_cop_from_gcd _ _ _ h_g01_21 h_cop,
              h_cop_from_gcd _ _ _ h_g01_22 h_cop⟩,
             ⟨h_cop_from_gcd _ _ _ h_g10_11 h_cop,
              h_cop_from_gcd _ _ _ h_g10_12 h_cop,
              h_cop_from_gcd _ _ _ h_g10_21 h_cop,
              h_cop_from_gcd _ _ _ h_g10_22 h_cop⟩⟩,
            ⟨⟨h_cop_from_gcd _ _ _ h_g02_11 h_cop,
              h_cop_from_gcd _ _ _ h_g02_12 h_cop,
              h_cop_from_gcd _ _ _ h_g02_21 h_cop,
              h_cop_from_gcd _ _ _ h_g02_22 h_cop⟩,
             ⟨h_cop_from_gcd _ _ _ h_g20_11 h_cop,
              h_cop_from_gcd _ _ _ h_g20_12 h_cop,
              h_cop_from_gcd _ _ _ h_g20_21 h_cop,
              h_cop_from_gcd _ _ _ h_g20_22 h_cop⟩⟩⟩,
           ⟨⟨h_cop_from_gcd _ _ _ h_g12_11 h_cop,
             h_cop_from_gcd _ _ _ h_g12_12 h_cop,
             h_cop_from_gcd _ _ _ h_g12_21 h_cop,
             h_cop_from_gcd _ _ _ h_g12_22 h_cop⟩,
            ⟨h_cop_from_gcd _ _ _ h_g21_11 h_cop,
             h_cop_from_gcd _ _ _ h_g21_12 h_cop,
             h_cop_from_gcd _ _ _ h_g21_21 h_cop,
             h_cop_from_gcd _ _ _ h_g21_22 h_cop⟩⟩⟩⟩

/-- **Three-Layer Layer-1/Layer-2 Cross-Determinants and Weighted-Sum Joint GCDs (Theorem 289)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`,
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Exact Layer-1/Layer-2 Cross-Domain Cross-Determinants (`U₁°, U₂°` with `W₁, W₂`)**:
   - `(w_a * b + Q₂) * (2 * s_c * d + P₃) + (b * q_a - 1) * (2 * d * p_c + 1) = (s_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * q` and
     `(w_a * b + Q₂) * (2 * s_c * d + P₃) + (b * q_a - 1) * (2 * u_c + 1) = (s_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * (t_a + 1)`,
   - `(wbar_a * b + Q₂) * (2 * s_c * d + P₃) + 2 * p * q = (sbar_a * b + Q₃) * (2 * w_c * d + P₂) + (b * (q_a + 1) + 1) * (2 * d * p_c + 1)` and
     `(wbar_a * b + Q₂) * (2 * s_c * d + P₃) = (sbar_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * (tbar_a + 1) + (b * (q_a + 1) + 1) * (2 * u_c + 1)`,
   - `(s_a * b + Q₃) * (2 * v_c * d + P₂) = (w_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (t_a + 1) + (b * q_a - 1) * (2 * r_c + 1)`,
   - `(wbar_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (tbar_a + 1) = (sbar_a * b + Q₃) * (2 * v_c * d + P₂) + (b * (q_a + 1) + 1) * (2 * r_c + 1)`.
2. **Exact Layer-2/Layer-1 Cross-Domain Cross-Determinants (`U₁, U₂` with `W₁°, W₂°`)**:
   - `(2 * w_a * b + Q₂) * (s_c * d + P₃) + (2 * b * q_a - 1) * (d * p_c + 1) = (2 * s_a * b + Q₃) * (w_c * d + P₂) + 2 * p * q` and
     `(2 * w_a * b + Q₂) * (s_c * d + P₃) + (2 * b * q_a - 1) * (u_c + 1) = (2 * s_a * b + Q₃) * (w_c * d + P₂) + p * (2 * t_a + 1)`,
   - `(2 * wbar_a * b + Q₂) * (s_c * d + P₃) + 2 * p * q = (2 * sbar_a * b + Q₃) * (w_c * d + P₂) + (2 * b * (q_a + 1) + 1) * (d * p_c + 1)` and
     `(2 * wbar_a * b + Q₂) * (s_c * d + P₃) = (2 * sbar_a * b + Q₃) * (w_c * d + P₂) + p * (2 * tbar_a + 1) + (2 * b * (q_a + 1) + 1) * (u_c + 1)`,
   - `(2 * s_a * b + Q₃) * (v_c * d + P₂) = (2 * w_a * b + Q₂) * (z_c * d + P₃) + p * (2 * t_a + 1) + (2 * b * q_a - 1) * (r_c + 1)`,
   - `(2 * wbar_a * b + Q₂) * (z_c * d + P₃) + p * (2 * tbar_a + 1) = (2 * sbar_a * b + Q₃) * (v_c * d + P₂) + (2 * b * (q_a + 1) + 1) * (r_c + 1)`.
3. **Exact Joint GCDs of Summands with the 12 Inter-Layer Off-Diagonal Lattice Sums**:
   - Layer 0/1 sums: `gcd(gcd(U₁⁰), gcd(U₁⁰ + W₂°)) = gcd(gcd(W₂°), gcd(U₁⁰ + W₂°)) = gcd(gcd(t_a, r_c + 1), gcd(p, q))`, etc.,
   - Layer 0/2 sums: `gcd(gcd(U₁⁰), gcd(2 * U₁⁰ + W₂)) = gcd(gcd(W₂), gcd(2 * U₁⁰ + W₂)) = gcd(gcd(t_a, 2 * r_c + 1), gcd(p, q))`, etc.,
   - Layer 1/2 sums: `gcd(gcd(U₁°), gcd(2 * U₁° + W₂)) = gcd(gcd(W₂), gcd(2 * U₁° + W₂)) = gcd(gcd(t_a + 1, 2 * r_c + 1), gcd(p, q))`, etc. -/
theorem three_layer_layer12_cross_determinants_and_sum_gcds_of_lt_Q₃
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
    -- 1. Exact Layer-1/Layer-2 cross-domain cross-determinants (U₁°, U₂° with W₁, W₂)
    ((((w_a * b + Q₂) * (2 * s_c * d + P₃) + (b * q_a - 1) * (2 * d * p_c + 1) =
         (s_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * q ∧
       (w_a * b + Q₂) * (2 * s_c * d + P₃) + (b * q_a - 1) * (2 * u_c + 1) =
         (s_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * (t_a + 1)) ∧
      ((wbar_a * b + Q₂) * (2 * s_c * d + P₃) + 2 * p * q =
         (sbar_a * b + Q₃) * (2 * w_c * d + P₂) + (b * (q_a + 1) + 1) * (2 * d * p_c + 1) ∧
       (wbar_a * b + Q₂) * (2 * s_c * d + P₃) =
         (sbar_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * (tbar_a + 1) +
           (b * (q_a + 1) + 1) * (2 * u_c + 1))) ∧
     ((s_a * b + Q₃) * (2 * v_c * d + P₂) =
        (w_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (t_a + 1) + (b * q_a - 1) * (2 * r_c + 1) ∧
      (wbar_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (tbar_a + 1) =
        (sbar_a * b + Q₃) * (2 * v_c * d + P₂) + (b * (q_a + 1) + 1) * (2 * r_c + 1))) ∧
    -- 2. Exact Layer-2/Layer-1 cross-domain cross-determinants (U₁, U₂ with W₁°, W₂°)
    ((((2 * w_a * b + Q₂) * (s_c * d + P₃) + (2 * b * q_a - 1) * (d * p_c + 1) =
         (2 * s_a * b + Q₃) * (w_c * d + P₂) + 2 * p * q ∧
       (2 * w_a * b + Q₂) * (s_c * d + P₃) + (2 * b * q_a - 1) * (u_c + 1) =
         (2 * s_a * b + Q₃) * (w_c * d + P₂) + p * (2 * t_a + 1)) ∧
      ((2 * wbar_a * b + Q₂) * (s_c * d + P₃) + 2 * p * q =
         (2 * sbar_a * b + Q₃) * (w_c * d + P₂) + (2 * b * (q_a + 1) + 1) * (d * p_c + 1) ∧
       (2 * wbar_a * b + Q₂) * (s_c * d + P₃) =
         (2 * sbar_a * b + Q₃) * (w_c * d + P₂) + p * (2 * tbar_a + 1) +
           (2 * b * (q_a + 1) + 1) * (u_c + 1))) ∧
     ((2 * s_a * b + Q₃) * (v_c * d + P₂) =
        (2 * w_a * b + Q₂) * (z_c * d + P₃) + p * (2 * t_a + 1) + (2 * b * q_a - 1) * (r_c + 1) ∧
      (2 * wbar_a * b + Q₂) * (z_c * d + P₃) + p * (2 * tbar_a + 1) =
        (2 * sbar_a * b + Q₃) * (v_c * d + P₂) + (2 * b * (q_a + 1) + 1) * (r_c + 1))) ∧
    -- 3. Exact joint GCDs of summands with the 12 inter-layer off-diagonal lattice sums
    (((((Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
           (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd t_a (r_c + 1)) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
           (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd t_a (r_c + 1)) (Nat.gcd p q)) ∧
        (Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
           (Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃))) =
           Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
           (Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃))) =
           Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd p q))) ∧
       ((Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
           (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d)) =
           Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
           (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d)) =
           Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd p q)) ∧
        (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
           (Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d)) =
           Nat.gcd (Nat.gcd (tbar_a + 1) u_c) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
           (Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d)) =
           Nat.gcd (Nat.gcd (tbar_a + 1) u_c) (Nat.gcd p q)))) ∧
      (((Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
           (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd t_a (2 * r_c + 1)) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
           (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd t_a (2 * r_c + 1)) (Nat.gcd p q)) ∧
        (Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
           (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃))) =
           Nat.gcd (Nat.gcd tbar_a (2 * u_c + 1)) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
           (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃))) =
           Nat.gcd (Nat.gcd tbar_a (2 * u_c + 1)) (Nat.gcd p q))) ∧
       ((Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
           (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d))) =
           Nat.gcd (Nat.gcd (2 * t_a + 1) r_c) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
           (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d))) =
           Nat.gcd (Nat.gcd (2 * t_a + 1) r_c) (Nat.gcd p q)) ∧
        (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d))) =
           Nat.gcd (Nat.gcd (2 * tbar_a + 1) u_c) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d))) =
           Nat.gcd (Nat.gcd (2 * tbar_a + 1) u_c) (Nat.gcd p q))))) ∧
     (((Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
          (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂))
            (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (t_a + 1) (2 * r_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
          (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂))
            (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (t_a + 1) (2 * r_c + 1)) (Nat.gcd p q)) ∧
       (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
          (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂))
            (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃))) =
          Nat.gcd (Nat.gcd (tbar_a + 1) (2 * u_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
          (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂))
            (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃))) =
          Nat.gcd (Nat.gcd (tbar_a + 1) (2 * u_c + 1)) (Nat.gcd p q))) ∧
      ((Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
          (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂))
            ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * t_a + 1) (r_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
          (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂))
            ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * t_a + 1) (r_c + 1)) (Nat.gcd p q)) ∧
       (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
          (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂))
            ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * tbar_a + 1) (u_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂))
            ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * tbar_a + 1) (u_c + 1)) (Nat.gcd p q))))) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_ta_add : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_du := floor_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hd_pos hq_fac
  have h_uc_add : p + u_c = d * p_c := Nat.add_sub_of_le h_du.2.1.1.1
  clear h_du
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_add : q + tbar_a = b * (q_a + 1) := h_jd.1.1.2.2.2
  have h_rc_add : d * k_c + r_c = p := h_jd.1.2.2.2.2
  clear h_jd
  have h_272 := doubled_cofactor_convergent_shift_vectors_and_unconditional_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_P : (2 * s_a * b + Q₃) * P₂ + 1 = (2 * w_a * b + Q₂) * P₃ + 2 * b * q_a := h_272.2.1.2.1
  have h_u2_P : (2 * wbar_a * b + Q₂) * P₃ =
      (2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1 := h_272.2.1.2.2.1
  have h_w1_Q : (2 * s_c * d + P₃) * Q₂ = (2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1 := h_272.2.1.2.2.2.1
  have h_w2_Q : (2 * v_c * d + P₂) * Q₃ + 1 = (2 * z_c * d + P₃) * Q₂ + 2 * d * k_c := h_272.2.1.2.2.2.2
  clear h_272
  have h_276 := doubled_cofactor_shift_cross_domain_joint_gcds_and_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_t : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * t_a + 1) =
      Nat.gcd (2 * t_a + 1) (Nat.gcd p q) := h_276.2.1.1.1.1
  have h_u2_t : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * tbar_a + 1) =
      Nat.gcd (2 * tbar_a + 1) (Nat.gcd p q) := h_276.2.1.1.1.2
  have h_w1_u : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * u_c + 1) =
      Nat.gcd (2 * u_c + 1) (Nat.gcd p q) := h_276.2.1.1.2.1
  have h_w2_r : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * r_c + 1) =
      Nat.gcd (2 * r_c + 1) (Nat.gcd p q) := h_276.2.1.1.2.2
  clear h_276
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have hbqa_pos : 1 ≤ b * q_a := by
    calc 1 = 1 * 1 := by ring
      _ ≤ b * q_a := Nat.mul_le_mul hb_pos hqa_pos
  have h2bqa_pos : 1 ≤ 2 * b * q_a := by
    calc 1 ≤ b * q_a := hbqa_pos
      _ ≤ 2 * (b * q_a) := Nat.le_mul_of_pos_left _ (by decide)
      _ = 2 * b * q_a := by ring
  have h_bqa1 : (b * q_a - 1) + 1 = b * q_a := Nat.sub_add_cancel hbqa_pos
  have h_2bqa1 : (2 * b * q_a - 1) + 1 = 2 * b * q_a := Nat.sub_add_cancel h2bqa_pos
  have h_u1_P' : (2 * s_a * b + Q₃) * P₂ = (2 * w_a * b + Q₂) * P₃ + (2 * b * q_a - 1) := by
    apply Nat.add_right_cancel (m := 1)
    calc (2 * s_a * b + Q₃) * P₂ + 1
        = (2 * w_a * b + Q₂) * P₃ + ((2 * b * q_a - 1) + 1) := by rw [h_2bqa1, h_u1_P]
      _ = ((2 * w_a * b + Q₂) * P₃ + (2 * b * q_a - 1)) + 1 := by ring
  have h_282 := single_shifted_cofactor_vectors_cross_determinants_and_corner_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1o_t : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (t_a + 1) =
      Nat.gcd (t_a + 1) (Nat.gcd p q) := h_282.2.2.1.1.1.1
  have h_u2o_t : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (tbar_a + 1) =
      Nat.gcd (tbar_a + 1) (Nat.gcd p q) := h_282.2.2.1.1.2.1
  have h_w1o_u : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (u_c + 1) =
      Nat.gcd (u_c + 1) (Nat.gcd p q) := h_282.2.2.1.2.1.1
  have h_w2o_r : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) (r_c + 1) =
      Nat.gcd (r_c + 1) (Nat.gcd p q) := h_282.2.2.1.2.2.1
  clear h_282
  have h_284 := unshifted_cofactor_vectors_global_remainder_and_corner_edge_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1z_t : Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) t_a =
      Nat.gcd t_a (Nat.gcd p q) := h_284.2.1.1.1.1.2
  have h_u2z_t : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) tbar_a =
      Nat.gcd tbar_a (Nat.gcd p q) := h_284.2.1.1.2.1.2
  have h_w1z_u : Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) u_c =
      Nat.gcd u_c (Nat.gcd p q) := h_284.2.1.2.1.1.2
  have h_w2z_r : Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) r_c =
      Nat.gcd r_c (Nat.gcd p q) := h_284.2.1.2.2.1.2
  clear h_284
  have h_288 := three_layer_inter_layer_lattice_coord_gcds_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cg_01_1 := h_288.1.1.1.1.1
  have h_cg_01_2 := h_288.1.1.1.1.2
  have h_cg_10_1 := h_288.1.1.1.2.1
  have h_cg_10_2 := h_288.1.1.1.2.2
  have h_cg_02_1 := h_288.1.1.2.1.1
  have h_cg_02_2 := h_288.1.1.2.1.2
  have h_cg_20_1 := h_288.1.1.2.2.1
  have h_cg_20_2 := h_288.1.1.2.2.2
  have h_cg_12_1 := h_288.1.2.1.1
  have h_cg_12_2 := h_288.1.2.1.2
  have h_cg_21_1 := h_288.1.2.2.1
  have h_cg_21_2 := h_288.1.2.2.2
  have h_cd_02_u1_w1_rem :
      (w_a * b) * (2 * s_c * d + P₃) + b * q_a * (2 * u_c + 1) =
        (s_a * b) * (2 * w_c * d + P₂) + 2 * p * t_a := h_288.2.2.1.1.1.1
  have h_cd_02_u2_w1_rem :
      (wbar_a * b) * (2 * s_c * d + P₃) =
        (sbar_a * b) * (2 * w_c * d + P₂) + 2 * p * tbar_a + b * (q_a + 1) * (2 * u_c + 1) :=
    h_288.2.2.1.1.1.2
  have h_cd_02_u1_w2_rem :
      (s_a * b) * (2 * v_c * d + P₂) =
        (w_a * b) * (2 * z_c * d + P₃) + 2 * p * t_a + b * q_a * (2 * r_c + 1) :=
    h_288.2.2.1.1.2.1
  have h_cd_02_u2_w2_rem :
      (wbar_a * b) * (2 * z_c * d + P₃) + 2 * p * tbar_a =
        (sbar_a * b) * (2 * v_c * d + P₂) + b * (q_a + 1) * (2 * r_c + 1) :=
    h_288.2.2.1.1.2.2
  have h_cd_20_u1_w1_rem :
      (2 * w_a * b + Q₂) * (s_c * d) + 2 * b * q_a * u_c =
        (2 * s_a * b + Q₃) * (w_c * d) + p * (2 * t_a + 1) + u_c :=
    h_288.2.2.1.2.1.1
  have h_cd_20_u2_w1_rem :
      (2 * wbar_a * b + Q₂) * (s_c * d) =
        (2 * sbar_a * b + Q₃) * (w_c * d) + p * (2 * tbar_a + 1) +
          (2 * b * (q_a + 1) + 1) * u_c :=
    h_288.2.2.1.2.1.2
  have h_cd_20_u1_w2_rem :
      (2 * s_a * b + Q₃) * (v_c * d) + r_c =
        (2 * w_a * b + Q₂) * (z_c * d) + p * (2 * t_a + 1) + 2 * b * q_a * r_c :=
    h_288.2.2.1.2.2.1
  have h_cd_20_u2_w2_rem :
      (2 * wbar_a * b + Q₂) * (z_c * d) + p * (2 * tbar_a + 1) =
        (2 * sbar_a * b + Q₃) * (v_c * d) + (2 * b * (q_a + 1) + 1) * r_c :=
    h_288.2.2.1.2.2.2
  clear h_288
  have h_2uc_add : 2 * (p + u_c) = 2 * d * p_c := by rw [h_uc_add]; ring
  -- 1. Exact Layer-1/Layer-2 cross-domain cross-determinants (U₁°, U₂° with W₁, W₂)
  have h_cd_12_u1_w1_rem :
      (w_a * b + Q₂) * (2 * s_c * d + P₃) + (b * q_a - 1) * (2 * u_c + 1) =
        (s_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * (t_a + 1) := by
    apply Nat.add_right_cancel (m := 2 * u_c + 1)
    calc ((w_a * b + Q₂) * (2 * s_c * d + P₃) + (b * q_a - 1) * (2 * u_c + 1)) + (2 * u_c + 1)
        = (w_a * b) * (2 * s_c * d + P₃) + ((b * q_a - 1) + 1) * (2 * u_c + 1) +
            (2 * s_c * d + P₃) * Q₂ := by ring
      _ = ((w_a * b) * (2 * s_c * d + P₃) + b * q_a * (2 * u_c + 1)) +
            ((2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1) := by rw [h_bqa1, h_w1_Q]
      _ = ((s_a * b) * (2 * w_c * d + P₂) + 2 * p * t_a) +
            ((2 * w_c * d + P₂) * Q₃ + 2 * (p + u_c) + 1) := by
            rw [h_cd_02_u1_w1_rem, ← h_2uc_add]
      _ = ((s_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * (t_a + 1)) + (2 * u_c + 1) := by ring
  have h_cd_12_u1_w1_qp :
      (w_a * b + Q₂) * (2 * s_c * d + P₃) + (b * q_a - 1) * (2 * d * p_c + 1) =
        (s_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * q := by
    apply Nat.add_right_cancel (m := 2 * p * (t_a + 1))
    calc ((w_a * b + Q₂) * (2 * s_c * d + P₃) + (b * q_a - 1) * (2 * d * p_c + 1)) +
          2 * p * (t_a + 1)
        = (w_a * b + Q₂) * (2 * s_c * d + P₃) +
          (b * q_a - 1) * (2 * (p + u_c) + 1) + 2 * p * (t_a + 1) := by rw [h_2uc_add]
      _ = ((w_a * b + Q₂) * (2 * s_c * d + P₃) + (b * q_a - 1) * (2 * u_c + 1)) +
          2 * p * (b * q_a - 1) + 2 * p * (t_a + 1) := by ring
      _ = ((s_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * (t_a + 1)) +
          2 * p * (b * q_a - 1) + 2 * p * (t_a + 1) := by rw [h_cd_12_u1_w1_rem]
      _ = (s_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * (((b * q_a - 1) + 1) + t_a) +
          2 * p * (t_a + 1) := by ring
      _ = ((s_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * q) + 2 * p * (t_a + 1) := by
          rw [h_bqa1, h_ta_add]
  have h_cd_12_u2_w1_rem :
      (wbar_a * b + Q₂) * (2 * s_c * d + P₃) =
        (sbar_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * (tbar_a + 1) +
          (b * (q_a + 1) + 1) * (2 * u_c + 1) := by
    calc (wbar_a * b + Q₂) * (2 * s_c * d + P₃)
        = (wbar_a * b) * (2 * s_c * d + P₃) + (2 * s_c * d + P₃) * Q₂ := by ring
      _ = ((sbar_a * b) * (2 * w_c * d + P₂) + 2 * p * tbar_a + b * (q_a + 1) * (2 * u_c + 1)) +
          ((2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1) := by rw [h_cd_02_u2_w1_rem, h_w1_Q]
      _ = (sbar_a * b) * (2 * w_c * d + P₂) + 2 * p * tbar_a + b * (q_a + 1) * (2 * u_c + 1) +
          ((2 * w_c * d + P₂) * Q₃ + 2 * (p + u_c) + 1) := by rw [← h_2uc_add]
      _ = (sbar_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * (tbar_a + 1) +
          (b * (q_a + 1) + 1) * (2 * u_c + 1) := by ring
  have h_cd_12_u2_w1_qp :
      (wbar_a * b + Q₂) * (2 * s_c * d + P₃) + 2 * p * q =
        (sbar_a * b + Q₃) * (2 * w_c * d + P₂) + (b * (q_a + 1) + 1) * (2 * d * p_c + 1) := by
    calc (wbar_a * b + Q₂) * (2 * s_c * d + P₃) + 2 * p * q
        = (sbar_a * b + Q₃) * (2 * w_c * d + P₂) + 2 * p * ((q + tbar_a) + 1) +
          (b * (q_a + 1) + 1) * (2 * u_c + 1) := by rw [h_cd_12_u2_w1_rem]; ring
      _ = (sbar_a * b + Q₃) * (2 * w_c * d + P₂) +
          (b * (q_a + 1) + 1) * (2 * (p + u_c) + 1) := by rw [h_tbar_add]; ring
      _ = (sbar_a * b + Q₃) * (2 * w_c * d + P₂) +
          (b * (q_a + 1) + 1) * (2 * d * p_c + 1) := by rw [h_2uc_add]
  have h_cd_12_u1_w2_rem :
      (s_a * b + Q₃) * (2 * v_c * d + P₂) =
        (w_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (t_a + 1) +
          (b * q_a - 1) * (2 * r_c + 1) := by
    apply Nat.add_right_cancel (m := 2 * r_c + 1)
    calc (s_a * b + Q₃) * (2 * v_c * d + P₂) + (2 * r_c + 1)
        = (s_a * b) * (2 * v_c * d + P₂) + ((2 * v_c * d + P₂) * Q₃ + 1) + 2 * r_c := by ring
      _ = ((w_a * b) * (2 * z_c * d + P₃) + 2 * p * t_a + b * q_a * (2 * r_c + 1)) +
          ((2 * z_c * d + P₃) * Q₂ + 2 * d * k_c) + 2 * r_c := by
          rw [h_cd_02_u1_w2_rem, h_w2_Q]
      _ = (w_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * t_a + 2 * (d * k_c + r_c) +
          ((b * q_a - 1) + 1) * (2 * r_c + 1) := by rw [h_bqa1]; ring
      _ = (w_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * t_a + 2 * p +
          ((b * q_a - 1) + 1) * (2 * r_c + 1) := by rw [h_rc_add]
      _ = ((w_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (t_a + 1) +
          (b * q_a - 1) * (2 * r_c + 1)) + (2 * r_c + 1) := by ring
  have h_cd_12_u2_w2_rem :
      (wbar_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (tbar_a + 1) =
        (sbar_a * b + Q₃) * (2 * v_c * d + P₂) + (b * (q_a + 1) + 1) * (2 * r_c + 1) := by
    calc (wbar_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (tbar_a + 1)
        = ((wbar_a * b) * (2 * z_c * d + P₃) + 2 * p * tbar_a) +
          (2 * z_c * d + P₃) * Q₂ + 2 * p := by ring
      _ = ((sbar_a * b) * (2 * v_c * d + P₂) + b * (q_a + 1) * (2 * r_c + 1)) +
          (2 * z_c * d + P₃) * Q₂ + 2 * (d * k_c + r_c) := by
          rw [h_cd_02_u2_w2_rem, ← h_rc_add]
      _ = (sbar_a * b) * (2 * v_c * d + P₂) + ((2 * z_c * d + P₃) * Q₂ + 2 * d * k_c) +
          b * (q_a + 1) * (2 * r_c + 1) + 2 * r_c := by ring
      _ = (sbar_a * b) * (2 * v_c * d + P₂) + ((2 * v_c * d + P₂) * Q₃ + 1) +
          b * (q_a + 1) * (2 * r_c + 1) + 2 * r_c := by rw [← h_w2_Q]
      _ = (sbar_a * b + Q₃) * (2 * v_c * d + P₂) + (b * (q_a + 1) + 1) * (2 * r_c + 1) := by ring
  -- 2. Exact Layer-2/Layer-1 cross-domain cross-determinants (U₁, U₂ with W₁°, W₂°)
  have h_cd_21_u1_w1_rem :
      (2 * w_a * b + Q₂) * (s_c * d + P₃) + (2 * b * q_a - 1) * (u_c + 1) =
        (2 * s_a * b + Q₃) * (w_c * d + P₂) + p * (2 * t_a + 1) := by
    apply Nat.add_right_cancel (m := u_c)
    calc ((2 * w_a * b + Q₂) * (s_c * d + P₃) + (2 * b * q_a - 1) * (u_c + 1)) + u_c
        = (2 * w_a * b + Q₂) * (s_c * d) + ((2 * b * q_a - 1) + 1) * u_c +
          ((2 * w_a * b + Q₂) * P₃ + (2 * b * q_a - 1)) := by ring
      _ = ((2 * w_a * b + Q₂) * (s_c * d) + 2 * b * q_a * u_c) +
          (2 * s_a * b + Q₃) * P₂ := by rw [h_2bqa1, ← h_u1_P']
      _ = ((2 * s_a * b + Q₃) * (w_c * d) + p * (2 * t_a + 1) + u_c) +
          (2 * s_a * b + Q₃) * P₂ := by rw [h_cd_20_u1_w1_rem]
      _ = ((2 * s_a * b + Q₃) * (w_c * d + P₂) + p * (2 * t_a + 1)) + u_c := by ring
  have h_cd_21_u1_w1_qp :
      (2 * w_a * b + Q₂) * (s_c * d + P₃) + (2 * b * q_a - 1) * (d * p_c + 1) =
        (2 * s_a * b + Q₃) * (w_c * d + P₂) + 2 * p * q := by
    apply Nat.add_right_cancel (m := p * (2 * t_a + 1))
    calc ((2 * w_a * b + Q₂) * (s_c * d + P₃) + (2 * b * q_a - 1) * (d * p_c + 1)) +
          p * (2 * t_a + 1)
        = (2 * w_a * b + Q₂) * (s_c * d + P₃) +
          (2 * b * q_a - 1) * ((p + u_c) + 1) + p * (2 * t_a + 1) := by rw [h_uc_add]
      _ = ((2 * w_a * b + Q₂) * (s_c * d + P₃) + (2 * b * q_a - 1) * (u_c + 1)) +
          p * (2 * b * q_a - 1) + p * (2 * t_a + 1) := by ring
      _ = ((2 * s_a * b + Q₃) * (w_c * d + P₂) + p * (2 * t_a + 1)) +
          p * (2 * b * q_a - 1) + p * (2 * t_a + 1) := by rw [h_cd_21_u1_w1_rem]
      _ = (2 * s_a * b + Q₃) * (w_c * d + P₂) + p * (((2 * b * q_a - 1) + 1) + 2 * t_a) +
          p * (2 * t_a + 1) := by ring
      _ = (2 * s_a * b + Q₃) * (w_c * d + P₂) + 2 * p * (b * q_a + t_a) +
          p * (2 * t_a + 1) := by rw [h_2bqa1]; ring
      _ = ((2 * s_a * b + Q₃) * (w_c * d + P₂) + 2 * p * q) + p * (2 * t_a + 1) := by
          rw [h_ta_add]
  have h_cd_21_u2_w1_rem :
      (2 * wbar_a * b + Q₂) * (s_c * d + P₃) =
        (2 * sbar_a * b + Q₃) * (w_c * d + P₂) + p * (2 * tbar_a + 1) +
          (2 * b * (q_a + 1) + 1) * (u_c + 1) := by
    calc (2 * wbar_a * b + Q₂) * (s_c * d + P₃)
        = (2 * wbar_a * b + Q₂) * (s_c * d) + (2 * wbar_a * b + Q₂) * P₃ := by ring
      _ = ((2 * sbar_a * b + Q₃) * (w_c * d) + p * (2 * tbar_a + 1) +
            (2 * b * (q_a + 1) + 1) * u_c) +
          ((2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1) := by
          rw [h_cd_20_u2_w1_rem, h_u2_P]
      _ = (2 * sbar_a * b + Q₃) * (w_c * d + P₂) + p * (2 * tbar_a + 1) +
          (2 * b * (q_a + 1) + 1) * (u_c + 1) := by ring
  have h_cd_21_u2_w1_qp :
      (2 * wbar_a * b + Q₂) * (s_c * d + P₃) + 2 * p * q =
        (2 * sbar_a * b + Q₃) * (w_c * d + P₂) + (2 * b * (q_a + 1) + 1) * (d * p_c + 1) := by
    calc (2 * wbar_a * b + Q₂) * (s_c * d + P₃) + 2 * p * q
        = (2 * sbar_a * b + Q₃) * (w_c * d + P₂) + p * (2 * (q + tbar_a) + 1) +
          (2 * b * (q_a + 1) + 1) * (u_c + 1) := by rw [h_cd_21_u2_w1_rem]; ring
      _ = (2 * sbar_a * b + Q₃) * (w_c * d + P₂) +
          (2 * b * (q_a + 1) + 1) * ((p + u_c) + 1) := by rw [h_tbar_add]; ring
      _ = (2 * sbar_a * b + Q₃) * (w_c * d + P₂) +
          (2 * b * (q_a + 1) + 1) * (d * p_c + 1) := by rw [h_uc_add]
  have h_cd_21_u1_w2_rem :
      (2 * s_a * b + Q₃) * (v_c * d + P₂) =
        (2 * w_a * b + Q₂) * (z_c * d + P₃) + p * (2 * t_a + 1) +
          (2 * b * q_a - 1) * (r_c + 1) := by
    apply Nat.add_right_cancel (m := r_c)
    calc (2 * s_a * b + Q₃) * (v_c * d + P₂) + r_c
        = ((2 * s_a * b + Q₃) * (v_c * d) + r_c) + (2 * s_a * b + Q₃) * P₂ := by ring
      _ = ((2 * w_a * b + Q₂) * (z_c * d) + p * (2 * t_a + 1) + 2 * b * q_a * r_c) +
          ((2 * w_a * b + Q₂) * P₃ + (2 * b * q_a - 1)) := by rw [h_cd_20_u1_w2_rem, h_u1_P']
      _ = (2 * w_a * b + Q₂) * (z_c * d + P₃) + p * (2 * t_a + 1) +
          ((2 * b * q_a - 1) + 1) * r_c + (2 * b * q_a - 1) := by rw [h_2bqa1]; ring
      _ = ((2 * w_a * b + Q₂) * (z_c * d + P₃) + p * (2 * t_a + 1) +
          (2 * b * q_a - 1) * (r_c + 1)) + r_c := by ring
  have h_cd_21_u2_w2_rem :
      (2 * wbar_a * b + Q₂) * (z_c * d + P₃) + p * (2 * tbar_a + 1) =
        (2 * sbar_a * b + Q₃) * (v_c * d + P₂) + (2 * b * (q_a + 1) + 1) * (r_c + 1) := by
    calc (2 * wbar_a * b + Q₂) * (z_c * d + P₃) + p * (2 * tbar_a + 1)
        = ((2 * wbar_a * b + Q₂) * (z_c * d) + p * (2 * tbar_a + 1)) +
          (2 * wbar_a * b + Q₂) * P₃ := by ring
      _ = ((2 * sbar_a * b + Q₃) * (v_c * d) + (2 * b * (q_a + 1) + 1) * r_c) +
          ((2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1) := by
          rw [h_cd_20_u2_w2_rem, h_u2_P]
      _ = (2 * sbar_a * b + Q₃) * (v_c * d + P₂) + (2 * b * (q_a + 1) + 1) * (r_c + 1) := by ring
  -- 3. Exact joint GCDs of summands with the 12 inter-layer off-diagonal lattice sums
  have h_sum_gcd_u : ∀ U S T R : ℕ,
      S = Nat.gcd T R →
      Nat.gcd U T = Nat.gcd T (Nat.gcd p q) →
      Nat.gcd U S = Nat.gcd (Nat.gcd T R) (Nat.gcd p q) := by
    intro U S T R hS hUT
    rw [hS, ← Nat.gcd_assoc, hUT, Nat.gcd_assoc, Nat.gcd_comm (Nat.gcd p q) R, ← Nat.gcd_assoc]
  have h_sum_gcd_w : ∀ W S T R : ℕ,
      S = Nat.gcd T R →
      Nat.gcd W R = Nat.gcd R (Nat.gcd p q) →
      Nat.gcd W S = Nat.gcd (Nat.gcd T R) (Nat.gcd p q) := by
    intro W S T R hS hWR
    rw [hS, Nat.gcd_comm T R, ← Nat.gcd_assoc, hWR, Nat.gcd_assoc,
        Nat.gcd_comm (Nat.gcd p q) T, ← Nat.gcd_assoc, Nat.gcd_comm R T]
  exact ⟨⟨⟨⟨h_cd_12_u1_w1_qp, h_cd_12_u1_w1_rem⟩, ⟨h_cd_12_u2_w1_qp, h_cd_12_u2_w1_rem⟩⟩,
          ⟨h_cd_12_u1_w2_rem, h_cd_12_u2_w2_rem⟩⟩,
        ⟨⟨⟨h_cd_21_u1_w1_qp, h_cd_21_u1_w1_rem⟩, ⟨h_cd_21_u2_w1_qp, h_cd_21_u2_w1_rem⟩⟩,
         ⟨h_cd_21_u1_w2_rem, h_cd_21_u2_w2_rem⟩⟩,
        ⟨⟨⟨⟨⟨h_sum_gcd_u _ _ _ _ h_cg_01_1 h_u1z_t, h_sum_gcd_w _ _ _ _ h_cg_01_1 h_w2o_r⟩,
            ⟨h_sum_gcd_u _ _ _ _ h_cg_01_2 h_u2z_t, h_sum_gcd_w _ _ _ _ h_cg_01_2 h_w1o_u⟩⟩,
           ⟨⟨h_sum_gcd_u _ _ _ _ h_cg_10_1 h_u1o_t, h_sum_gcd_w _ _ _ _ h_cg_10_1 h_w2z_r⟩,
            ⟨h_sum_gcd_u _ _ _ _ h_cg_10_2 h_u2o_t, h_sum_gcd_w _ _ _ _ h_cg_10_2 h_w1z_u⟩⟩⟩,
          ⟨⟨⟨h_sum_gcd_u _ _ _ _ h_cg_02_1 h_u1z_t, h_sum_gcd_w _ _ _ _ h_cg_02_1 h_w2_r⟩,
            ⟨h_sum_gcd_u _ _ _ _ h_cg_02_2 h_u2z_t, h_sum_gcd_w _ _ _ _ h_cg_02_2 h_w1_u⟩⟩,
           ⟨⟨h_sum_gcd_u _ _ _ _ h_cg_20_1 h_u1_t, h_sum_gcd_w _ _ _ _ h_cg_20_1 h_w2z_r⟩,
            ⟨h_sum_gcd_u _ _ _ _ h_cg_20_2 h_u2_t, h_sum_gcd_w _ _ _ _ h_cg_20_2 h_w1z_u⟩⟩⟩⟩,
         ⟨⟨⟨h_sum_gcd_u _ _ _ _ h_cg_12_1 h_u1o_t, h_sum_gcd_w _ _ _ _ h_cg_12_1 h_w2_r⟩,
           ⟨h_sum_gcd_u _ _ _ _ h_cg_12_2 h_u2o_t, h_sum_gcd_w _ _ _ _ h_cg_12_2 h_w1_u⟩⟩,
          ⟨⟨h_sum_gcd_u _ _ _ _ h_cg_21_1 h_u1_t, h_sum_gcd_w _ _ _ _ h_cg_21_1 h_w2o_r⟩,
           ⟨h_sum_gcd_u _ _ _ _ h_cg_21_2 h_u2_t, h_sum_gcd_w _ _ _ _ h_cg_21_2 h_w1o_u⟩⟩⟩⟩⟩

/-- **Three-Layer Inter-Layer Diagonal Sums, Shifted-Corner GCDs, and Universal Edge-Sum Laws (Theorem 290)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
- **Layer 0 (unshifted)**: `U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
  `W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
- **Layer 1 (single-shifted)**: `U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
  `W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`,
- **Layer 2 (doubled-shifted)**: `U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
  `W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Exact Inter-Layer Diagonal Cross-Domain Lattice Sums (12 Vector Identities)**:
   - **Layer 0 + Layer 1**:
     - `U₁⁰ + W₁° = L(t_a, u_c + 1) + 2 * (w_p, s_p)` and `U₁° + W₁⁰ = L(t_a + 1, u_c) + 2 * (w_p, s_p)`,
     - `(U₂⁰ + W₂°) + 2 * (w_p, s_p) = L(tbar_a, r_c + 1)` and `(U₂° + W₂⁰) + 2 * (w_p, s_p) = L(tbar_a + 1, r_c)`,
   - **Layer 0 + Layer 2**:
     - `2 * U₁⁰ + W₁ = L(2 * t_a, 2 * u_c + 1) + 4 * (w_p, s_p)` and `U₁ + 2 * W₁⁰ = L(2 * t_a + 1, 2 * u_c) + 4 * (w_p, s_p)`,
     - `(2 * U₂⁰ + W₂) + 4 * (w_p, s_p) = L(2 * tbar_a, 2 * r_c + 1)` and `(U₂ + 2 * W₂⁰) + 4 * (w_p, s_p) = L(2 * tbar_a + 1, 2 * r_c)`,
   - **Layer 1 + Layer 2**:
     - `2 * U₁° + W₁ = L(2 * t_a + 2, 2 * u_c + 1) + 4 * (w_p, s_p)` and `U₁ + 2 * W₁° = L(2 * t_a + 1, 2 * u_c + 2) + 4 * (w_p, s_p)`,
     - `(2 * U₂° + W₂) + 4 * (w_p, s_p) = L(2 * tbar_a + 2, 2 * r_c + 1)` and `(U₂ + 2 * W₂°) + 4 * (w_p, s_p) = L(2 * tbar_a + 1, 2 * r_c + 2)`.
2. **Exact Inter-Layer Joint GCDs and Universal Coprimalities of Layer 0 (`U₁⁰, U₂⁰, W₁⁰, W₂⁰`) with the Shifted Corners `R₁', R₂', V₁', V₂'`**:
   - `gcd(gcd(U₁⁰), gcd(R₁')) = gcd(gcd(t_a + 1, u_c + 1), gcd(p, q + 1))`, `gcd(gcd(W₁⁰), gcd(R₁')) = gcd(gcd(t_a + 1, u_c + 1), gcd(p - 1, q))`, and `Coprime (gcd(gcd(U₁⁰), gcd(R₁'))) (gcd(gcd(W₁⁰), gcd(R₁')))`,
   - `gcd(gcd(U₂⁰), gcd(R₂')) = gcd(gcd(tbar_a - 1, r_c - 1), gcd(p, q + 1))`, `gcd(gcd(W₂⁰), gcd(R₂')) = gcd(gcd(tbar_a - 1, r_c - 1), gcd(p - 1, q))`, and `Coprime (gcd(gcd(U₂⁰), gcd(R₂'))) (gcd(gcd(W₂⁰), gcd(R₂')))`,
   - `gcd(gcd(U₁⁰), gcd(V₁')) = gcd(gcd(t_a + 1, r_c - 1), gcd(p, q + 1))`, `gcd(gcd(W₂⁰), gcd(V₁')) = gcd(gcd(t_a + 1, r_c - 1), gcd(p - 1, q))`, and `Coprime (gcd(gcd(U₁⁰), gcd(V₁'))) (gcd(gcd(W₂⁰), gcd(V₁')))`,
   - `gcd(gcd(U₂⁰), gcd(V₂')) = gcd(gcd(tbar_a - 1, u_c + 1), gcd(p, q + 1))`, `gcd(gcd(W₁⁰), gcd(V₂')) = gcd(gcd(tbar_a - 1, u_c + 1), gcd(p - 1, q))`, and `Coprime (gcd(gcd(U₂⁰), gcd(V₂'))) (gcd(gcd(W₁⁰), gcd(V₂')))`.
3. **Universal Cross-Domain Edge-Sum Absorption, Universal Cross-Domain Edge-Sum Coprimality, and All 12 Same-Domain Shifted Edge-Sum Coprimalities**:
   - **Universal Cross-Domain Edge-Sum Absorption by Layer 0**:
     - For all `R : ℕ`: `gcd(gcd(U₁⁰), gcd(L(b, R))) = gcd(b, R)` and `gcd(gcd(U₂⁰), gcd(L(b, R))) = gcd(b, R)`,
     - For all `T : ℕ`: `gcd(gcd(W₁⁰), gcd(L(T, d))) = gcd(T, d)` and `gcd(gcd(W₂⁰), gcd(L(T, d))) = gcd(T, d)`,
   - **Universal Cross-Domain Edge-Sum Coprimality of Layer 1 and Layer 2**:
     - For all `R : ℕ`: `U₁°, U₂°, U₁, U₂` are each coprime to `L(b, R) = (Q₂ * b + P₂ * R, Q₃ * b + P₃ * R)`,
     - For all `T : ℕ`: `W₁°, W₂°, W₁, W₂` are each coprime to `L(T, d) = (Q₂ * T + P₂ * d, Q₃ * T + P₃ * d)`,
   - **All 12 Unconditional Same-Domain Shifted Edge-Sum Coprimalities Across Layers 0, 1, and 2**:
     - Layer 0: `Coprime (gcd(U₁⁰)) (gcd(L(t_a + 1, d)))`, `Coprime (gcd(U₂⁰)) (gcd(L(tbar_a - 1, d)))`, `Coprime (gcd(W₁⁰)) (gcd(L(b, u_c + 1)))`, `Coprime (gcd(W₂⁰)) (gcd(L(b, r_c - 1)))`,
     - Layer 1: `Coprime (gcd(U₁°)) (gcd(L(t_a + 2, d)))`, `Coprime (gcd(U₂°)) (gcd(L(tbar_a, d)))`, `Coprime (gcd(W₁°)) (gcd(L(b, u_c + 2)))`, `Coprime (gcd(W₂°)) (gcd(L(b, r_c)))`,
     - Layer 2: `Coprime (gcd(U₁)) (gcd(L(2 * t_a + 3, d)))`, `Coprime (gcd(U₂)) (gcd(L(2 * tbar_a - 1, d)))`, `Coprime (gcd(W₁)) (gcd(L(b, 2 * u_c + 3)))`, `Coprime (gcd(W₂)) (gcd(L(b, 2 * r_c - 1)))`. -/
theorem three_layer_inter_layer_diagonal_sums_and_edge_sum_laws_of_lt_Q₃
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
    -- 1. Exact inter-layer diagonal cross-domain lattice sums (12 vector identities)
    (((((w_a * b + (w_c * d + P₂) = (Q₂ * t_a + P₂ * (u_c + 1)) + 2 * w_p ∧
         s_a * b + (s_c * d + P₃) = (Q₃ * t_a + P₃ * (u_c + 1)) + 2 * s_p) ∧
        ((w_a * b + Q₂) + w_c * d = (Q₂ * (t_a + 1) + P₂ * u_c) + 2 * w_p ∧
         (s_a * b + Q₃) + s_c * d = (Q₃ * (t_a + 1) + P₃ * u_c) + 2 * s_p)) ∧
       (((wbar_a * b + (v_c * d + P₂)) + 2 * w_p = Q₂ * tbar_a + P₂ * (r_c + 1) ∧
         (sbar_a * b + (z_c * d + P₃)) + 2 * s_p = Q₃ * tbar_a + P₃ * (r_c + 1)) ∧
        (((wbar_a * b + Q₂) + v_c * d) + 2 * w_p = Q₂ * (tbar_a + 1) + P₂ * r_c ∧
         ((sbar_a * b + Q₃) + z_c * d) + 2 * s_p = Q₃ * (tbar_a + 1) + P₃ * r_c))) ∧
      (((2 * (w_a * b) + (2 * w_c * d + P₂) = (Q₂ * (2 * t_a) + P₂ * (2 * u_c + 1)) + 4 * w_p ∧
         2 * (s_a * b) + (2 * s_c * d + P₃) = (Q₃ * (2 * t_a) + P₃ * (2 * u_c + 1)) + 4 * s_p) ∧
        ((2 * w_a * b + Q₂) + 2 * (w_c * d) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c)) + 4 * w_p ∧
         (2 * s_a * b + Q₃) + 2 * (s_c * d) = (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c)) + 4 * s_p)) ∧
       (((2 * (wbar_a * b) + (2 * v_c * d + P₂)) + 4 * w_p = Q₂ * (2 * tbar_a) + P₂ * (2 * r_c + 1) ∧
         (2 * (sbar_a * b) + (2 * z_c * d + P₃)) + 4 * s_p = Q₃ * (2 * tbar_a) + P₃ * (2 * r_c + 1)) ∧
        (((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) + 4 * w_p = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * r_c) ∧
         ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) + 4 * s_p = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * r_c))))) ∧
     (((2 * (w_a * b + Q₂) + (2 * w_c * d + P₂) = (Q₂ * (2 * t_a + 2) + P₂ * (2 * u_c + 1)) + 4 * w_p ∧
        2 * (s_a * b + Q₃) + (2 * s_c * d + P₃) = (Q₃ * (2 * t_a + 2) + P₃ * (2 * u_c + 1)) + 4 * s_p) ∧
       ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 2)) + 4 * w_p ∧
        (2 * s_a * b + Q₃) + 2 * (s_c * d + P₃) = (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 2)) + 4 * s_p)) ∧
      (((2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) + 4 * w_p =
          Q₂ * (2 * tbar_a + 2) + P₂ * (2 * r_c + 1) ∧
        (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) + 4 * s_p =
          Q₃ * (2 * tbar_a + 2) + P₃ * (2 * r_c + 1)) ∧
       (((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) + 4 * w_p =
          Q₂ * (2 * tbar_a + 1) + P₂ * (2 * r_c + 2) ∧
        ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) + 4 * s_p =
          Q₃ * (2 * tbar_a + 1) + P₃ * (2 * r_c + 2))))) ∧
    -- 2. Exact inter-layer joint GCDs and universal coprimalities of Layer 0 with R₁', R₂', V₁', V₂'
    (((Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
         (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1))) =
         Nat.gcd (Nat.gcd (t_a + 1) (u_c + 1)) (Nat.gcd p (q + 1)) ∧
       Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
         (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1))) =
         Nat.gcd (Nat.gcd (t_a + 1) (u_c + 1)) (Nat.gcd (p - 1) q) ∧
       Nat.Coprime
         (Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
           (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1))))
         (Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
           (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1))))) ∧
      (Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
         (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1))) =
         Nat.gcd (Nat.gcd (tbar_a - 1) (r_c - 1)) (Nat.gcd p (q + 1)) ∧
       Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
         (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1))) =
         Nat.gcd (Nat.gcd (tbar_a - 1) (r_c - 1)) (Nat.gcd (p - 1) q) ∧
       Nat.Coprime
         (Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
           (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1))))
         (Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
           (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)))))) ∧
     ((Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
         (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) (Q₃ * (t_a + 1) + P₃ * (r_c - 1))) =
         Nat.gcd (Nat.gcd (t_a + 1) (r_c - 1)) (Nat.gcd p (q + 1)) ∧
       Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
         (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) (Q₃ * (t_a + 1) + P₃ * (r_c - 1))) =
         Nat.gcd (Nat.gcd (t_a + 1) (r_c - 1)) (Nat.gcd (p - 1) q) ∧
       Nat.Coprime
         (Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
           (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) (Q₃ * (t_a + 1) + P₃ * (r_c - 1))))
         (Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
           (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) (Q₃ * (t_a + 1) + P₃ * (r_c - 1))))) ∧
      (Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
         (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1))) =
         Nat.gcd (Nat.gcd (tbar_a - 1) (u_c + 1)) (Nat.gcd p (q + 1)) ∧
       Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
         (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1))) =
         Nat.gcd (Nat.gcd (tbar_a - 1) (u_c + 1)) (Nat.gcd (p - 1) q) ∧
       Nat.Coprime
         (Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
           (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1))))
         (Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
           (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1))))))) ∧
    -- 3. Universal cross-domain edge-sum absorption & coprimality and all 12 same-domain shifted edge-sum coprimalities
    ((((∀ R : ℕ,
          Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
            (Nat.gcd (Q₂ * b + P₂ * R) (Q₃ * b + P₃ * R)) = Nat.gcd b R ∧
          Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
            (Nat.gcd (Q₂ * b + P₂ * R) (Q₃ * b + P₃ * R)) = Nat.gcd b R) ∧
        (∀ T : ℕ,
          Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
            (Nat.gcd (Q₂ * T + P₂ * d) (Q₃ * T + P₃ * d)) = Nat.gcd T d ∧
          Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
            (Nat.gcd (Q₂ * T + P₂ * d) (Q₃ * T + P₃ * d)) = Nat.gcd T d)) ∧
       ((∀ R : ℕ,
          Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
            (Nat.gcd (Q₂ * b + P₂ * R) (Q₃ * b + P₃ * R)) ∧
          Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
            (Nat.gcd (Q₂ * b + P₂ * R) (Q₃ * b + P₃ * R)) ∧
          Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
            (Nat.gcd (Q₂ * b + P₂ * R) (Q₃ * b + P₃ * R)) ∧
          Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
            (Nat.gcd (Q₂ * b + P₂ * R) (Q₃ * b + P₃ * R))) ∧
        (∀ T : ℕ,
          Nat.Coprime (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
            (Nat.gcd (Q₂ * T + P₂ * d) (Q₃ * T + P₃ * d)) ∧
          Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
            (Nat.gcd (Q₂ * T + P₂ * d) (Q₃ * T + P₃ * d)) ∧
          Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
            (Nat.gcd (Q₂ * T + P₂ * d) (Q₃ * T + P₃ * d)) ∧
          Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
            (Nat.gcd (Q₂ * T + P₂ * d) (Q₃ * T + P₃ * d))))) ∧
      ((((Nat.Coprime (Nat.gcd (w_a * b) (s_a * b))
            (Nat.gcd (Q₂ * (t_a + 1) + P₂ * d) (Q₃ * (t_a + 1) + P₃ * d)) ∧
          Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b))
            (Nat.gcd (Q₂ * (tbar_a - 1) + P₂ * d) (Q₃ * (tbar_a - 1) + P₃ * d))) ∧
         (Nat.Coprime (Nat.gcd (w_c * d) (s_c * d))
            (Nat.gcd (Q₂ * b + P₂ * (u_c + 1)) (Q₃ * b + P₃ * (u_c + 1))) ∧
          Nat.Coprime (Nat.gcd (v_c * d) (z_c * d))
            (Nat.gcd (Q₂ * b + P₂ * (r_c - 1)) (Q₃ * b + P₃ * (r_c - 1))))) ∧
        ((Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
            (Nat.gcd (Q₂ * (t_a + 2) + P₂ * d) (Q₃ * (t_a + 2) + P₃ * d)) ∧
          Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
            (Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d))) ∧
         (Nat.Coprime (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
            (Nat.gcd (Q₂ * b + P₂ * (u_c + 2)) (Q₃ * b + P₃ * (u_c + 2))) ∧
          Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
            (Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c))))) ∧
       ((Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
           (Nat.gcd (Q₂ * (2 * t_a + 3) + P₂ * d) (Q₃ * (2 * t_a + 3) + P₃ * d)) ∧
         Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
           (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * d) (Q₃ * (2 * tbar_a - 1) + P₃ * d))) ∧
        (Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
           (Nat.gcd (Q₂ * b + P₂ * (2 * u_c + 3)) (Q₃ * b + P₃ * (2 * u_c + 3))) ∧
         Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
           (Nat.gcd (Q₂ * b + P₂ * (2 * r_c - 1)) (Q₃ * b + P₃ * (2 * r_c - 1))))))) := by
  intro q q_a w_a w_p s_a s_p wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have h_276 := doubled_cofactor_shift_cross_domain_joint_gcds_and_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sg_u1_ta3 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * t_a + 3) =
      Nat.gcd (2 * t_a + 3) (Nat.gcd p (q + 1)) := h_276.2.1.2.1.1
  have h_sg_u2_tbar_m1 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * tbar_a - 1) =
      Nat.gcd (2 * tbar_a - 1) (Nat.gcd p (q + 1)) := h_276.2.1.2.1.2
  have h_sg_w1_uc3 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * u_c + 3) =
      Nat.gcd (2 * u_c + 3) (Nat.gcd (p - 1) q) := h_276.2.1.2.2.1
  have h_sg_w2_rc_m1 : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * r_c - 1) =
      Nat.gcd (2 * r_c - 1) (Nat.gcd (p - 1) q) := h_276.2.1.2.2.2
  clear h_276
  have h_282 := single_shifted_cofactor_vectors_cross_determinants_and_corner_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sg_u1o_ta2 : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (t_a + 2) =
      Nat.gcd (t_a + 2) (Nat.gcd p (q + 1)) := h_282.2.2.1.1.1.2
  have h_sg_u2o_tbar : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) tbar_a =
      Nat.gcd tbar_a (Nat.gcd p (q + 1)) := h_282.2.2.1.1.2.2
  have h_sg_w1o_uc2 : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (u_c + 2) =
      Nat.gcd (u_c + 2) (Nat.gcd (p - 1) q) := h_282.2.2.1.2.1.2
  have h_sg_w2o_rc : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) r_c =
      Nat.gcd r_c (Nat.gcd (p - 1) q) := h_282.2.2.1.2.2.2
  clear h_282
  have h_284 := unshifted_cofactor_vectors_global_remainder_and_corner_edge_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1z_w1z_w : w_a * b + w_c * d = (Q₂ * t_a + P₂ * u_c) + 2 * w_p := h_284.2.2.1.1.2.1.1
  have h_u1z_w1z_s : s_a * b + s_c * d = (Q₃ * t_a + P₃ * u_c) + 2 * s_p := h_284.2.2.1.1.2.1.2
  have h_u2z_w2z_w : (wbar_a * b + v_c * d) + 2 * w_p = Q₂ * tbar_a + P₂ * r_c :=
    h_284.2.2.1.1.2.2.1
  have h_u2z_w2z_s : (sbar_a * b + z_c * d) + 2 * s_p = Q₃ * tbar_a + P₃ * r_c :=
    h_284.2.2.1.1.2.2.2
  have h_sg_u1z_ta1 : Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (t_a + 1) =
      Nat.gcd (t_a + 1) (Nat.gcd p (q + 1)) := h_284.2.1.1.1.2.2
  have h_sg_u2z_tbar_m1 : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (tbar_a - 1) =
      Nat.gcd (tbar_a - 1) (Nat.gcd p (q + 1)) := h_284.2.1.1.2.2.2
  have h_sg_w1z_uc1 : Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (u_c + 1) =
      Nat.gcd (u_c + 1) (Nat.gcd (p - 1) q) := h_284.2.1.2.1.2.2
  have h_sg_w2z_rc_m1 : Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (r_c - 1) =
      Nat.gcd (r_c - 1) (Nat.gcd (p - 1) q) := h_284.2.1.2.2.2.2
  clear h_284
  -- 1. Exact inter-layer diagonal cross-domain lattice sums (12 vector identities)
  have h_diag_01_u1_w1_w : w_a * b + (w_c * d + P₂) = (Q₂ * t_a + P₂ * (u_c + 1)) + 2 * w_p := by
    calc w_a * b + (w_c * d + P₂) = (w_a * b + w_c * d) + P₂ := by ring
      _ = ((Q₂ * t_a + P₂ * u_c) + 2 * w_p) + P₂ := by rw [h_u1z_w1z_w]
      _ = (Q₂ * t_a + P₂ * (u_c + 1)) + 2 * w_p := by ring
  have h_diag_01_u1_w1_s : s_a * b + (s_c * d + P₃) = (Q₃ * t_a + P₃ * (u_c + 1)) + 2 * s_p := by
    calc s_a * b + (s_c * d + P₃) = (s_a * b + s_c * d) + P₃ := by ring
      _ = ((Q₃ * t_a + P₃ * u_c) + 2 * s_p) + P₃ := by rw [h_u1z_w1z_s]
      _ = (Q₃ * t_a + P₃ * (u_c + 1)) + 2 * s_p := by ring
  have h_diag_10_u1_w1_w : (w_a * b + Q₂) + w_c * d = (Q₂ * (t_a + 1) + P₂ * u_c) + 2 * w_p := by
    calc (w_a * b + Q₂) + w_c * d = (w_a * b + w_c * d) + Q₂ := by ring
      _ = ((Q₂ * t_a + P₂ * u_c) + 2 * w_p) + Q₂ := by rw [h_u1z_w1z_w]
      _ = (Q₂ * (t_a + 1) + P₂ * u_c) + 2 * w_p := by ring
  have h_diag_10_u1_w1_s : (s_a * b + Q₃) + s_c * d = (Q₃ * (t_a + 1) + P₃ * u_c) + 2 * s_p := by
    calc (s_a * b + Q₃) + s_c * d = (s_a * b + s_c * d) + Q₃ := by ring
      _ = ((Q₃ * t_a + P₃ * u_c) + 2 * s_p) + Q₃ := by rw [h_u1z_w1z_s]
      _ = (Q₃ * (t_a + 1) + P₃ * u_c) + 2 * s_p := by ring
  have h_diag_01_u2_w2_w : (wbar_a * b + (v_c * d + P₂)) + 2 * w_p = Q₂ * tbar_a + P₂ * (r_c + 1) := by
    calc (wbar_a * b + (v_c * d + P₂)) + 2 * w_p
        = ((wbar_a * b + v_c * d) + 2 * w_p) + P₂ := by ring
      _ = (Q₂ * tbar_a + P₂ * r_c) + P₂ := by rw [h_u2z_w2z_w]
      _ = Q₂ * tbar_a + P₂ * (r_c + 1) := by ring
  have h_diag_01_u2_w2_s : (sbar_a * b + (z_c * d + P₃)) + 2 * s_p = Q₃ * tbar_a + P₃ * (r_c + 1) := by
    calc (sbar_a * b + (z_c * d + P₃)) + 2 * s_p
        = ((sbar_a * b + z_c * d) + 2 * s_p) + P₃ := by ring
      _ = (Q₃ * tbar_a + P₃ * r_c) + P₃ := by rw [h_u2z_w2z_s]
      _ = Q₃ * tbar_a + P₃ * (r_c + 1) := by ring
  have h_diag_10_u2_w2_w : ((wbar_a * b + Q₂) + v_c * d) + 2 * w_p = Q₂ * (tbar_a + 1) + P₂ * r_c := by
    calc ((wbar_a * b + Q₂) + v_c * d) + 2 * w_p
        = ((wbar_a * b + v_c * d) + 2 * w_p) + Q₂ := by ring
      _ = (Q₂ * tbar_a + P₂ * r_c) + Q₂ := by rw [h_u2z_w2z_w]
      _ = Q₂ * (tbar_a + 1) + P₂ * r_c := by ring
  have h_diag_10_u2_w2_s : ((sbar_a * b + Q₃) + z_c * d) + 2 * s_p = Q₃ * (tbar_a + 1) + P₃ * r_c := by
    calc ((sbar_a * b + Q₃) + z_c * d) + 2 * s_p
        = ((sbar_a * b + z_c * d) + 2 * s_p) + Q₃ := by ring
      _ = (Q₃ * tbar_a + P₃ * r_c) + Q₃ := by rw [h_u2z_w2z_s]
      _ = Q₃ * (tbar_a + 1) + P₃ * r_c := by ring
  have h_diag_02_u1_w1_w :
      2 * (w_a * b) + (2 * w_c * d + P₂) = (Q₂ * (2 * t_a) + P₂ * (2 * u_c + 1)) + 4 * w_p := by
    calc 2 * (w_a * b) + (2 * w_c * d + P₂) = 2 * (w_a * b + w_c * d) + P₂ := by ring
      _ = 2 * ((Q₂ * t_a + P₂ * u_c) + 2 * w_p) + P₂ := by rw [h_u1z_w1z_w]
      _ = (Q₂ * (2 * t_a) + P₂ * (2 * u_c + 1)) + 4 * w_p := by ring
  have h_diag_02_u1_w1_s :
      2 * (s_a * b) + (2 * s_c * d + P₃) = (Q₃ * (2 * t_a) + P₃ * (2 * u_c + 1)) + 4 * s_p := by
    calc 2 * (s_a * b) + (2 * s_c * d + P₃) = 2 * (s_a * b + s_c * d) + P₃ := by ring
      _ = 2 * ((Q₃ * t_a + P₃ * u_c) + 2 * s_p) + P₃ := by rw [h_u1z_w1z_s]
      _ = (Q₃ * (2 * t_a) + P₃ * (2 * u_c + 1)) + 4 * s_p := by ring
  have h_diag_20_u1_w1_w :
      (2 * w_a * b + Q₂) + 2 * (w_c * d) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c)) + 4 * w_p := by
    calc (2 * w_a * b + Q₂) + 2 * (w_c * d) = 2 * (w_a * b + w_c * d) + Q₂ := by ring
      _ = 2 * ((Q₂ * t_a + P₂ * u_c) + 2 * w_p) + Q₂ := by rw [h_u1z_w1z_w]
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c)) + 4 * w_p := by ring
  have h_diag_20_u1_w1_s :
      (2 * s_a * b + Q₃) + 2 * (s_c * d) = (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c)) + 4 * s_p := by
    calc (2 * s_a * b + Q₃) + 2 * (s_c * d) = 2 * (s_a * b + s_c * d) + Q₃ := by ring
      _ = 2 * ((Q₃ * t_a + P₃ * u_c) + 2 * s_p) + Q₃ := by rw [h_u1z_w1z_s]
      _ = (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c)) + 4 * s_p := by ring
  have h_diag_02_u2_w2_w :
      (2 * (wbar_a * b) + (2 * v_c * d + P₂)) + 4 * w_p = Q₂ * (2 * tbar_a) + P₂ * (2 * r_c + 1) := by
    calc (2 * (wbar_a * b) + (2 * v_c * d + P₂)) + 4 * w_p
        = 2 * ((wbar_a * b + v_c * d) + 2 * w_p) + P₂ := by ring
      _ = 2 * (Q₂ * tbar_a + P₂ * r_c) + P₂ := by rw [h_u2z_w2z_w]
      _ = Q₂ * (2 * tbar_a) + P₂ * (2 * r_c + 1) := by ring
  have h_diag_02_u2_w2_s :
      (2 * (sbar_a * b) + (2 * z_c * d + P₃)) + 4 * s_p = Q₃ * (2 * tbar_a) + P₃ * (2 * r_c + 1) := by
    calc (2 * (sbar_a * b) + (2 * z_c * d + P₃)) + 4 * s_p
        = 2 * ((sbar_a * b + z_c * d) + 2 * s_p) + P₃ := by ring
      _ = 2 * (Q₃ * tbar_a + P₃ * r_c) + P₃ := by rw [h_u2z_w2z_s]
      _ = Q₃ * (2 * tbar_a) + P₃ * (2 * r_c + 1) := by ring
  have h_diag_20_u2_w2_w :
      ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) + 4 * w_p = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * r_c) := by
    calc ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) + 4 * w_p
        = 2 * ((wbar_a * b + v_c * d) + 2 * w_p) + Q₂ := by ring
      _ = 2 * (Q₂ * tbar_a + P₂ * r_c) + Q₂ := by rw [h_u2z_w2z_w]
      _ = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * r_c) := by ring
  have h_diag_20_u2_w2_s :
      ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) + 4 * s_p = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * r_c) := by
    calc ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) + 4 * s_p
        = 2 * ((sbar_a * b + z_c * d) + 2 * s_p) + Q₃ := by ring
      _ = 2 * (Q₃ * tbar_a + P₃ * r_c) + Q₃ := by rw [h_u2z_w2z_s]
      _ = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * r_c) := by ring
  have h_diag_12_u1_w1_w :
      2 * (w_a * b + Q₂) + (2 * w_c * d + P₂) = (Q₂ * (2 * t_a + 2) + P₂ * (2 * u_c + 1)) + 4 * w_p := by
    calc 2 * (w_a * b + Q₂) + (2 * w_c * d + P₂) = 2 * (w_a * b + w_c * d) + 2 * Q₂ + P₂ := by ring
      _ = 2 * ((Q₂ * t_a + P₂ * u_c) + 2 * w_p) + 2 * Q₂ + P₂ := by rw [h_u1z_w1z_w]
      _ = (Q₂ * (2 * t_a + 2) + P₂ * (2 * u_c + 1)) + 4 * w_p := by ring
  have h_diag_12_u1_w1_s :
      2 * (s_a * b + Q₃) + (2 * s_c * d + P₃) = (Q₃ * (2 * t_a + 2) + P₃ * (2 * u_c + 1)) + 4 * s_p := by
    calc 2 * (s_a * b + Q₃) + (2 * s_c * d + P₃) = 2 * (s_a * b + s_c * d) + 2 * Q₃ + P₃ := by ring
      _ = 2 * ((Q₃ * t_a + P₃ * u_c) + 2 * s_p) + 2 * Q₃ + P₃ := by rw [h_u1z_w1z_s]
      _ = (Q₃ * (2 * t_a + 2) + P₃ * (2 * u_c + 1)) + 4 * s_p := by ring
  have h_diag_21_u1_w1_w :
      (2 * w_a * b + Q₂) + 2 * (w_c * d + P₂) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 2)) + 4 * w_p := by
    calc (2 * w_a * b + Q₂) + 2 * (w_c * d + P₂) = 2 * (w_a * b + w_c * d) + Q₂ + 2 * P₂ := by ring
      _ = 2 * ((Q₂ * t_a + P₂ * u_c) + 2 * w_p) + Q₂ + 2 * P₂ := by rw [h_u1z_w1z_w]
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 2)) + 4 * w_p := by ring
  have h_diag_21_u1_w1_s :
      (2 * s_a * b + Q₃) + 2 * (s_c * d + P₃) = (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 2)) + 4 * s_p := by
    calc (2 * s_a * b + Q₃) + 2 * (s_c * d + P₃) = 2 * (s_a * b + s_c * d) + Q₃ + 2 * P₃ := by ring
      _ = 2 * ((Q₃ * t_a + P₃ * u_c) + 2 * s_p) + Q₃ + 2 * P₃ := by rw [h_u1z_w1z_s]
      _ = (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 2)) + 4 * s_p := by ring
  have h_diag_12_u2_w2_w :
      (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) + 4 * w_p =
        Q₂ * (2 * tbar_a + 2) + P₂ * (2 * r_c + 1) := by
    calc (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) + 4 * w_p
        = 2 * ((wbar_a * b + v_c * d) + 2 * w_p) + 2 * Q₂ + P₂ := by ring
      _ = 2 * (Q₂ * tbar_a + P₂ * r_c) + 2 * Q₂ + P₂ := by rw [h_u2z_w2z_w]
      _ = Q₂ * (2 * tbar_a + 2) + P₂ * (2 * r_c + 1) := by ring
  have h_diag_12_u2_w2_s :
      (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) + 4 * s_p =
        Q₃ * (2 * tbar_a + 2) + P₃ * (2 * r_c + 1) := by
    calc (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) + 4 * s_p
        = 2 * ((sbar_a * b + z_c * d) + 2 * s_p) + 2 * Q₃ + P₃ := by ring
      _ = 2 * (Q₃ * tbar_a + P₃ * r_c) + 2 * Q₃ + P₃ := by rw [h_u2z_w2z_s]
      _ = Q₃ * (2 * tbar_a + 2) + P₃ * (2 * r_c + 1) := by ring
  have h_diag_21_u2_w2_w :
      ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) + 4 * w_p =
        Q₂ * (2 * tbar_a + 1) + P₂ * (2 * r_c + 2) := by
    calc ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) + 4 * w_p
        = 2 * ((wbar_a * b + v_c * d) + 2 * w_p) + Q₂ + 2 * P₂ := by ring
      _ = 2 * (Q₂ * tbar_a + P₂ * r_c) + Q₂ + 2 * P₂ := by rw [h_u2z_w2z_w]
      _ = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * r_c + 2) := by ring
  have h_diag_21_u2_w2_s :
      ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) + 4 * s_p =
        Q₃ * (2 * tbar_a + 1) + P₃ * (2 * r_c + 2) := by
    calc ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) + 4 * s_p
        = 2 * ((sbar_a * b + z_c * d) + 2 * s_p) + Q₃ + 2 * P₃ := by ring
      _ = 2 * (Q₃ * tbar_a + P₃ * r_c) + Q₃ + 2 * P₃ := by rw [h_u2z_w2z_s]
      _ = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * r_c + 2) := by ring
  -- 2. Exact inter-layer joint GCDs and universal coprimalities of Layer 0 with R₁', R₂', V₁', V₂'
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
  have h_corner_u_q1 : ∀ U T R : ℕ,
      Nat.gcd U T = Nat.gcd T (Nat.gcd p (q + 1)) →
      Nat.gcd U (Nat.gcd (Q₂ * T + P₂ * R) (Q₃ * T + P₃ * R)) =
        Nat.gcd (Nat.gcd T R) (Nat.gcd p (q + 1)) := by
    intro U T R hUT
    rw [h_gcd_sl2, ← Nat.gcd_assoc, hUT, Nat.gcd_assoc, Nat.gcd_comm (Nat.gcd p (q + 1)) R,
        ← Nat.gcd_assoc]
  have h_corner_w_p1 : ∀ W T R : ℕ,
      Nat.gcd W R = Nat.gcd R (Nat.gcd (p - 1) q) →
      Nat.gcd W (Nat.gcd (Q₂ * T + P₂ * R) (Q₃ * T + P₃ * R)) =
        Nat.gcd (Nat.gcd T R) (Nat.gcd (p - 1) q) := by
    intro W T R hWR
    rw [h_gcd_sl2, Nat.gcd_comm T R, ← Nat.gcd_assoc, hWR, Nat.gcd_assoc,
        Nat.gcd_comm (Nat.gcd (p - 1) q) T, ← Nat.gcd_assoc, Nat.gcd_comm R T]
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have h_cop_pq1_p1q : Nat.Coprime (Nat.gcd p (q + 1)) (Nat.gcd (p - 1) q) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hp : Nat.gcd (Nat.gcd p (q + 1)) (Nat.gcd (p - 1) q) ∣ p :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hp1 : Nat.gcd (Nat.gcd p (q + 1)) (Nat.gcd (p - 1) q) ∣ p - 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have h_p1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
    exact (Nat.dvd_add_right hp1).mp (h_p1.symm ▸ hp)
  have h_corner_cop : ∀ U W T R : ℕ,
      Nat.gcd U (Nat.gcd (Q₂ * T + P₂ * R) (Q₃ * T + P₃ * R)) =
        Nat.gcd (Nat.gcd T R) (Nat.gcd p (q + 1)) →
      Nat.gcd W (Nat.gcd (Q₂ * T + P₂ * R) (Q₃ * T + P₃ * R)) =
        Nat.gcd (Nat.gcd T R) (Nat.gcd (p - 1) q) →
      Nat.Coprime
        (Nat.gcd U (Nat.gcd (Q₂ * T + P₂ * R) (Q₃ * T + P₃ * R)))
        (Nat.gcd W (Nat.gcd (Q₂ * T + P₂ * R) (Q₃ * T + P₃ * R))) := by
    intro U W T R hU hW
    rw [hU, hW]
    exact (h_cop_pq1_p1q.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right
      (Nat.gcd_dvd_right _ _)
  have h_c_u1z_r1p := h_corner_u_q1 _ (t_a + 1) (u_c + 1) h_sg_u1z_ta1
  have h_c_w1z_r1p := h_corner_w_p1 _ (t_a + 1) (u_c + 1) h_sg_w1z_uc1
  have h_cop_r1p := h_corner_cop _ _ (t_a + 1) (u_c + 1) h_c_u1z_r1p h_c_w1z_r1p
  have h_c_u2z_r2p := h_corner_u_q1 _ (tbar_a - 1) (r_c - 1) h_sg_u2z_tbar_m1
  have h_c_w2z_r2p := h_corner_w_p1 _ (tbar_a - 1) (r_c - 1) h_sg_w2z_rc_m1
  have h_cop_r2p := h_corner_cop _ _ (tbar_a - 1) (r_c - 1) h_c_u2z_r2p h_c_w2z_r2p
  have h_c_u1z_v1p := h_corner_u_q1 _ (t_a + 1) (r_c - 1) h_sg_u1z_ta1
  have h_c_w2z_v1p := h_corner_w_p1 _ (t_a + 1) (r_c - 1) h_sg_w2z_rc_m1
  have h_cop_v1p := h_corner_cop _ _ (t_a + 1) (r_c - 1) h_c_u1z_v1p h_c_w2z_v1p
  have h_c_u2z_v2p := h_corner_u_q1 _ (tbar_a - 1) (u_c + 1) h_sg_u2z_tbar_m1
  have h_c_w1z_v2p := h_corner_w_p1 _ (tbar_a - 1) (u_c + 1) h_sg_w1z_uc1
  have h_cop_v2p := h_corner_cop _ _ (tbar_a - 1) (u_c + 1) h_c_u2z_v2p h_c_w1z_v2p
  -- 3. Universal cross-domain edge-sum absorption & coprimality and 12 same-domain shifted edge-sum coprimalities
  have h_abs_u : ∀ X Y R : ℕ,
      Nat.gcd (Nat.gcd (X * b) (Y * b)) (Nat.gcd (Q₂ * b + P₂ * R) (Q₃ * b + P₃ * R)) =
        Nat.gcd b R := by
    intro X Y R
    rw [h_gcd_sl2]
    exact Nat.gcd_eq_right
      (dvd_trans (Nat.gcd_dvd_left b R) (Nat.dvd_gcd (dvd_mul_left b X) (dvd_mul_left b Y)))
  have h_abs_w : ∀ X Y T : ℕ,
      Nat.gcd (Nat.gcd (X * d) (Y * d)) (Nat.gcd (Q₂ * T + P₂ * d) (Q₃ * T + P₃ * d)) =
        Nat.gcd T d := by
    intro X Y T
    rw [h_gcd_sl2]
    exact Nat.gcd_eq_right
      (dvd_trans (Nat.gcd_dvd_right T d) (Nat.dvd_gcd (dvd_mul_left d X) (dvd_mul_left d Y)))
  have h_cop_u_b : ∀ X Y : ℕ,
      Nat.Coprime (Nat.gcd (X * b + Q₂) (Y * b + Q₃)) b := by
    intro X Y
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hX : Nat.gcd (Nat.gcd (X * b + Q₂) (Y * b + Q₃)) b ∣ X * b + Q₂ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hY : Nat.gcd (Nat.gcd (X * b + Q₂) (Y * b + Q₃)) b ∣ Y * b + Q₃ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hb : Nat.gcd (Nat.gcd (X * b + Q₂) (Y * b + Q₃)) b ∣ b := Nat.gcd_dvd_right _ _
    have hQ₂ : Nat.gcd (Nat.gcd (X * b + Q₂) (Y * b + Q₃)) b ∣ Q₂ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hb X)).mp hX
    have hQ₃ : Nat.gcd (Nat.gcd (X * b + Q₂) (Y * b + Q₃)) b ∣ Q₃ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hb Y)).mp hY
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hQ₃ P₂)).mp
      (h_det3 ▸ dvd_mul_of_dvd_right hQ₂ P₃)
  have h_cop_w_d : ∀ X Y : ℕ,
      Nat.Coprime (Nat.gcd (X * d + P₂) (Y * d + P₃)) d := by
    intro X Y
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hX : Nat.gcd (Nat.gcd (X * d + P₂) (Y * d + P₃)) d ∣ X * d + P₂ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hY : Nat.gcd (Nat.gcd (X * d + P₂) (Y * d + P₃)) d ∣ Y * d + P₃ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hd : Nat.gcd (Nat.gcd (X * d + P₂) (Y * d + P₃)) d ∣ d := Nat.gcd_dvd_right _ _
    have hP₂ : Nat.gcd (Nat.gcd (X * d + P₂) (Y * d + P₃)) d ∣ P₂ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hd X)).mp hX
    have hP₃ : Nat.gcd (Nat.gcd (X * d + P₂) (Y * d + P₃)) d ∣ P₃ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hd Y)).mp hY
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hP₂ Q₃)).mp
      (h_det3 ▸ dvd_mul_of_dvd_left hP₃ Q₂)
  have h_cop_u_F : ∀ X Y R : ℕ,
      Nat.Coprime (Nat.gcd (X * b + Q₂) (Y * b + Q₃))
        (Nat.gcd (Q₂ * b + P₂ * R) (Q₃ * b + P₃ * R)) := by
    intro X Y R
    rw [h_gcd_sl2]
    exact (h_cop_u_b X Y).coprime_dvd_right (Nat.gcd_dvd_left b R)
  have h_cop_w_E : ∀ X Y T : ℕ,
      Nat.Coprime (Nat.gcd (X * d + P₂) (Y * d + P₃))
        (Nat.gcd (Q₂ * T + P₂ * d) (Q₃ * T + P₃ * d)) := by
    intro X Y T
    rw [h_gcd_sl2]
    exact (h_cop_w_d X Y).coprime_dvd_right (Nat.gcd_dvd_right T d)
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac]; ring⟩
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac]; ring⟩
  have h_cop_pq1_d : Nat.Coprime (Nat.gcd p (q + 1)) d := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hq1 : Nat.gcd (Nat.gcd p (q + 1)) d ∣ q + 1 :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right p (q + 1))
    have hd : Nat.gcd (Nat.gcd p (q + 1)) d ∣ d := Nat.gcd_dvd_right _ _
    have hq : Nat.gcd (Nat.gcd p (q + 1)) d ∣ q := dvd_trans hd hd_dvd_q
    exact (Nat.dvd_add_right hq).mp hq1
  have h_cop_p1q_b : Nat.Coprime (Nat.gcd (p - 1) q) b := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hp1 : Nat.gcd (Nat.gcd (p - 1) q) b ∣ p - 1 :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left (p - 1) q)
    have hb : Nat.gcd (Nat.gcd (p - 1) q) b ∣ b := Nat.gcd_dvd_right _ _
    have hp : Nat.gcd (Nat.gcd (p - 1) q) b ∣ p := dvd_trans hb hb_dvd_p
    have h_p1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
    exact (Nat.dvd_add_right hp1).mp (h_p1.symm ▸ hp)
  have h_cop_same_u : ∀ U T : ℕ,
      Nat.gcd U T = Nat.gcd T (Nat.gcd p (q + 1)) →
      Nat.Coprime U (Nat.gcd (Q₂ * T + P₂ * d) (Q₃ * T + P₃ * d)) := by
    intro U T hUT
    rw [Nat.Coprime, h_gcd_sl2, ← Nat.gcd_assoc, hUT, Nat.gcd_assoc,
        h_cop_pq1_d.gcd_eq_one, Nat.gcd_one_right]
  have h_cop_same_w : ∀ W R : ℕ,
      Nat.gcd W R = Nat.gcd R (Nat.gcd (p - 1) q) →
      Nat.Coprime W (Nat.gcd (Q₂ * b + P₂ * R) (Q₃ * b + P₃ * R)) := by
    intro W R hWR
    rw [Nat.Coprime, h_gcd_sl2, Nat.gcd_comm b R, ← Nat.gcd_assoc, hWR, Nat.gcd_assoc,
        h_cop_p1q_b.gcd_eq_one, Nat.gcd_one_right]
  exact ⟨⟨⟨⟨⟨⟨h_diag_01_u1_w1_w, h_diag_01_u1_w1_s⟩, ⟨h_diag_10_u1_w1_w, h_diag_10_u1_w1_s⟩⟩,
            ⟨⟨h_diag_01_u2_w2_w, h_diag_01_u2_w2_s⟩, ⟨h_diag_10_u2_w2_w, h_diag_10_u2_w2_s⟩⟩⟩,
           ⟨⟨⟨h_diag_02_u1_w1_w, h_diag_02_u1_w1_s⟩, ⟨h_diag_20_u1_w1_w, h_diag_20_u1_w1_s⟩⟩,
            ⟨⟨h_diag_02_u2_w2_w, h_diag_02_u2_w2_s⟩, ⟨h_diag_20_u2_w2_w, h_diag_20_u2_w2_s⟩⟩⟩⟩,
          ⟨⟨⟨h_diag_12_u1_w1_w, h_diag_12_u1_w1_s⟩, ⟨h_diag_21_u1_w1_w, h_diag_21_u1_w1_s⟩⟩,
           ⟨⟨h_diag_12_u2_w2_w, h_diag_12_u2_w2_s⟩, ⟨h_diag_21_u2_w2_w, h_diag_21_u2_w2_s⟩⟩⟩⟩,
         ⟨⟨⟨h_c_u1z_r1p, h_c_w1z_r1p, h_cop_r1p⟩, ⟨h_c_u2z_r2p, h_c_w2z_r2p, h_cop_r2p⟩⟩,
          ⟨⟨h_c_u1z_v1p, h_c_w2z_v1p, h_cop_v1p⟩, ⟨h_c_u2z_v2p, h_c_w1z_v2p, h_cop_v2p⟩⟩⟩,
         ⟨⟨⟨fun R => ⟨h_abs_u w_a s_a R, h_abs_u wbar_a sbar_a R⟩,
            fun T => ⟨h_abs_w w_c s_c T, h_abs_w v_c z_c T⟩⟩,
           ⟨fun R => ⟨h_cop_u_F w_a s_a R, h_cop_u_F wbar_a sbar_a R,
              h_cop_u_F (2 * w_a) (2 * s_a) R, h_cop_u_F (2 * wbar_a) (2 * sbar_a) R⟩,
            fun T => ⟨h_cop_w_E w_c s_c T, h_cop_w_E v_c z_c T,
              h_cop_w_E (2 * w_c) (2 * s_c) T, h_cop_w_E (2 * v_c) (2 * z_c) T⟩⟩⟩,
          ⟨⟨⟨⟨h_cop_same_u _ _ h_sg_u1z_ta1, h_cop_same_u _ _ h_sg_u2z_tbar_m1⟩,
             ⟨h_cop_same_w _ _ h_sg_w1z_uc1, h_cop_same_w _ _ h_sg_w2z_rc_m1⟩⟩,
            ⟨⟨h_cop_same_u _ _ h_sg_u1o_ta2, h_cop_same_u _ _ h_sg_u2o_tbar⟩,
             ⟨h_cop_same_w _ _ h_sg_w1o_uc2, h_cop_same_w _ _ h_sg_w2o_rc⟩⟩⟩,
           ⟨⟨h_cop_same_u _ _ h_sg_u1_ta3, h_cop_same_u _ _ h_sg_u2_tbar_m1⟩,
            ⟨h_cop_same_w _ _ h_sg_w1_uc3, h_cop_same_w _ _ h_sg_w2_rc_m1⟩⟩⟩⟩⟩

/-- **Three-Layer Inter-Layer Corner GCDs, Same-Domain Edge-Sum GCDs, and Three-Layer Edge-Sum Additivity (Theorem 291)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
- **Layer 0 (unshifted)**: `U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
  `W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
- **Layer 1 (single-shifted)**: `U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
  `W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`,
- **Layer 2 (doubled-shifted)**: `U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
  `W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Shifted Diagonal Lattice Joint GCDs and Universal Off-Diagonal Corner Coprimalities**:
   - **Shifted Diagonal Lattice Joint GCDs**:
     - `gcd(gcd(U₁°), gcd(L(t_a + 2, u_c + 2))) = gcd(gcd(t_a + 2, u_c + 2), gcd(p, q + 1))`, `gcd(gcd(W₁°), gcd(L(t_a + 2, u_c + 2))) = gcd(gcd(t_a + 2, u_c + 2), gcd(p - 1, q))`, and `Coprime (gcd(gcd(U₁°), gcd(L(t_a + 2, u_c + 2)))) (gcd(gcd(W₁°), gcd(L(t_a + 2, u_c + 2))))`,
     - `gcd(gcd(U₂°), gcd(L(tbar_a + 1, r_c + 1))) = gcd(gcd(tbar_a + 1, r_c + 1), gcd(p, q))` and `gcd(gcd(W₂°), gcd(L(tbar_a + 1, r_c + 1))) = gcd(gcd(tbar_a + 1, r_c + 1), gcd(p, q))`,
     - `gcd(gcd(U₁), gcd(L(2 * t_a + 3, 2 * u_c + 3))) = gcd(gcd(2 * t_a + 3, 2 * u_c + 3), gcd(p, q + 1))`, `gcd(gcd(W₁), gcd(L(2 * t_a + 3, 2 * u_c + 3))) = gcd(gcd(2 * t_a + 3, 2 * u_c + 3), gcd(p - 1, q))`, and `Coprime (gcd(gcd(U₁), gcd(L(2 * t_a + 3, 2 * u_c + 3)))) (gcd(gcd(W₁), gcd(L(2 * t_a + 3, 2 * u_c + 3))))`,
     - `gcd(gcd(U₂), gcd(L(2 * tbar_a + 1, 2 * r_c + 1))) = gcd(gcd(2 * tbar_a + 1, 2 * r_c + 1), gcd(p, q))` and `gcd(gcd(W₂), gcd(L(2 * tbar_a + 1, 2 * r_c + 1))) = gcd(gcd(2 * tbar_a + 1, 2 * r_c + 1), gcd(p, q))`,
   - **Universal Off-Diagonal Corner Coprimalities Across Layers 0, 1, and 2**:
     - `gcd(gcd(W₂°), gcd(V₁)) = gcd(gcd(t_a, r_c), gcd(p - 1, q))` and `Coprime (gcd(gcd(U₁⁰), gcd(V₁))) (gcd(gcd(W₂°), gcd(V₁)))`,
     - `gcd(gcd(U₂°), gcd(V₂)) = gcd(gcd(tbar_a, u_c), gcd(p, q + 1))` and `Coprime (gcd(gcd(U₂°), gcd(V₂))) (gcd(gcd(W₁⁰), gcd(V₂)))`,
     - `Coprime (gcd(gcd(U₁°), gcd(L(t_a + 1, r_c)))) (gcd(gcd(W₂°), gcd(L(t_a + 1, r_c))))` and `Coprime (gcd(gcd(U₂°), gcd(L(tbar_a, u_c + 1)))) (gcd(gcd(W₁°), gcd(L(tbar_a, u_c + 1))))`,
     - `Coprime (gcd(gcd(U₁), gcd(V₁''))) (gcd(gcd(W₂), gcd(V₁'')))` and `Coprime (gcd(gcd(U₂), gcd(V₂''))) (gcd(gcd(W₁), gcd(V₂'')))`.
2. **All 12 Exact Same-Domain Edge-Sum Joint GCD Laws Across Layers 0, 1, and 2**:
   - **Layer 0**:
     - `gcd(gcd(U₁⁰), gcd(L(t_a, d))) = gcd(t_a, gcd(p, d))` and `gcd(gcd(U₂⁰), gcd(L(tbar_a, d))) = gcd(tbar_a, gcd(p, d))`,
     - `gcd(gcd(W₁⁰), gcd(L(b, u_c))) = gcd(u_c, gcd(b, q))` and `gcd(gcd(W₂⁰), gcd(L(b, r_c))) = gcd(r_c, gcd(b, q))`,
   - **Layer 1**:
     - `gcd(gcd(U₁°), gcd(L(t_a + 1, d))) = gcd(t_a + 1, gcd(p, d))` and `gcd(gcd(U₂°), gcd(L(tbar_a + 1, d))) = gcd(tbar_a + 1, gcd(p, d))`,
     - `gcd(gcd(W₁°), gcd(L(b, u_c + 1))) = gcd(u_c + 1, gcd(b, q))` and `gcd(gcd(W₂°), gcd(L(b, r_c + 1))) = gcd(r_c + 1, gcd(b, q))`,
   - **Layer 2**:
     - `gcd(gcd(U₁), gcd(L(2 * t_a + 1, d))) = gcd(2 * t_a + 1, gcd(p, d))` and `gcd(gcd(U₂), gcd(L(2 * tbar_a + 1, d))) = gcd(2 * tbar_a + 1, gcd(p, d))`,
     - `gcd(gcd(W₁), gcd(L(b, 2 * u_c + 1))) = gcd(2 * u_c + 1, gcd(b, q))` and `gcd(gcd(W₂), gcd(L(b, 2 * r_c + 1))) = gcd(2 * r_c + 1, gcd(b, q))`.
3. **Three-Layer Edge-Sum Additive Decomposition Identities**:
   - `L(t_a, d) + L(t_a + 1, d) = L(2 * t_a + 1, d) + (P₂ * d, P₃ * d)`,
   - `L(tbar_a, d) + L(tbar_a - 1, d) = L(2 * tbar_a - 1, d) + (P₂ * d, P₃ * d)`,
   - `L(b, u_c) + L(b, u_c + 1) = L(b, 2 * u_c + 1) + (Q₂ * b, Q₃ * b)`,
   - `L(b, r_c) + L(b, r_c - 1) = L(b, 2 * r_c - 1) + (Q₂ * b, Q₃ * b)`. -/
theorem three_layer_inter_layer_corner_gcds_and_same_domain_edge_gcds_of_lt_Q₃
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
    -- 1. Shifted diagonal lattice joint GCDs and universal off-diagonal corner coprimalities
    ((((Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
          (Nat.gcd (Q₂ * (t_a + 2) + P₂ * (u_c + 2)) (Q₃ * (t_a + 2) + P₃ * (u_c + 2))) =
          Nat.gcd (Nat.gcd (t_a + 2) (u_c + 2)) (Nat.gcd p (q + 1)) ∧
        Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (Q₂ * (t_a + 2) + P₂ * (u_c + 2)) (Q₃ * (t_a + 2) + P₃ * (u_c + 2))) =
          Nat.gcd (Nat.gcd (t_a + 2) (u_c + 2)) (Nat.gcd (p - 1) q) ∧
        Nat.Coprime
          (Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
            (Nat.gcd (Q₂ * (t_a + 2) + P₂ * (u_c + 2)) (Q₃ * (t_a + 2) + P₃ * (u_c + 2))))
          (Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
            (Nat.gcd (Q₂ * (t_a + 2) + P₂ * (u_c + 2)) (Q₃ * (t_a + 2) + P₃ * (u_c + 2))))) ∧
       (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
          (Nat.gcd (Q₂ * (tbar_a + 1) + P₂ * (r_c + 1)) (Q₃ * (tbar_a + 1) + P₃ * (r_c + 1))) =
          Nat.gcd (Nat.gcd (tbar_a + 1) (r_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
          (Nat.gcd (Q₂ * (tbar_a + 1) + P₂ * (r_c + 1)) (Q₃ * (tbar_a + 1) + P₃ * (r_c + 1))) =
          Nat.gcd (Nat.gcd (tbar_a + 1) (r_c + 1)) (Nat.gcd p q))) ∧
      ((Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
          (Nat.gcd (Q₂ * (2 * t_a + 3) + P₂ * (2 * u_c + 3)) (Q₃ * (2 * t_a + 3) + P₃ * (2 * u_c + 3))) =
          Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * u_c + 3)) (Nat.gcd p (q + 1)) ∧
        Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
          (Nat.gcd (Q₂ * (2 * t_a + 3) + P₂ * (2 * u_c + 3)) (Q₃ * (2 * t_a + 3) + P₃ * (2 * u_c + 3))) =
          Nat.gcd (Nat.gcd (2 * t_a + 3) (2 * u_c + 3)) (Nat.gcd (p - 1) q) ∧
        Nat.Coprime
          (Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
            (Nat.gcd (Q₂ * (2 * t_a + 3) + P₂ * (2 * u_c + 3)) (Q₃ * (2 * t_a + 3) + P₃ * (2 * u_c + 3))))
          (Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
            (Nat.gcd (Q₂ * (2 * t_a + 3) + P₂ * (2 * u_c + 3)) (Q₃ * (2 * t_a + 3) + P₃ * (2 * u_c + 3))))) ∧
       (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
          (Nat.gcd (Q₂ * (2 * tbar_a + 1) + P₂ * (2 * r_c + 1)) (Q₃ * (2 * tbar_a + 1) + P₃ * (2 * r_c + 1))) =
          Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * r_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
          (Nat.gcd (Q₂ * (2 * tbar_a + 1) + P₂ * (2 * r_c + 1)) (Q₃ * (2 * tbar_a + 1) + P₃ * (2 * r_c + 1))) =
          Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * r_c + 1)) (Nat.gcd p q)))) ∧
     (((Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
          (Nat.gcd (Q₂ * t_a + P₂ * r_c) (Q₃ * t_a + P₃ * r_c)) =
          Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd (p - 1) q) ∧
        Nat.Coprime
          (Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
            (Nat.gcd (Q₂ * t_a + P₂ * r_c) (Q₃ * t_a + P₃ * r_c)))
          (Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
            (Nat.gcd (Q₂ * t_a + P₂ * r_c) (Q₃ * t_a + P₃ * r_c)))) ∧
       (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
          (Nat.gcd (Q₂ * tbar_a + P₂ * u_c) (Q₃ * tbar_a + P₃ * u_c)) =
          Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd p (q + 1)) ∧
        Nat.Coprime
          (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
            (Nat.gcd (Q₂ * tbar_a + P₂ * u_c) (Q₃ * tbar_a + P₃ * u_c)))
          (Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
            (Nat.gcd (Q₂ * tbar_a + P₂ * u_c) (Q₃ * tbar_a + P₃ * u_c))))) ∧
      ((Nat.Coprime
          (Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
            (Nat.gcd (Q₂ * (t_a + 1) + P₂ * r_c) (Q₃ * (t_a + 1) + P₃ * r_c)))
          (Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
            (Nat.gcd (Q₂ * (t_a + 1) + P₂ * r_c) (Q₃ * (t_a + 1) + P₃ * r_c))) ∧
        Nat.Coprime
          (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
            (Nat.gcd (Q₂ * tbar_a + P₂ * (u_c + 1)) (Q₃ * tbar_a + P₃ * (u_c + 1))))
          (Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
            (Nat.gcd (Q₂ * tbar_a + P₂ * (u_c + 1)) (Q₃ * tbar_a + P₃ * (u_c + 1))))) ∧
       (Nat.Coprime
          (Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
            (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1))))
          (Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
            (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)))) ∧
        Nat.Coprime
          (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
            (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1))))
          (Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
            (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)))))))) ∧
    -- 2. All 12 exact same-domain edge-sum joint GCD laws across Layers 0, 1, and 2
    ((((Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
          (Nat.gcd (Q₂ * t_a + P₂ * d) (Q₃ * t_a + P₃ * d)) = Nat.gcd t_a (Nat.gcd p d) ∧
        Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
          (Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d)) = Nat.gcd tbar_a (Nat.gcd p d)) ∧
       (Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
          (Nat.gcd (Q₂ * b + P₂ * u_c) (Q₃ * b + P₃ * u_c)) = Nat.gcd u_c (Nat.gcd b q) ∧
        Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
          (Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c)) = Nat.gcd r_c (Nat.gcd b q))) ∧
      ((Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
          (Nat.gcd (Q₂ * (t_a + 1) + P₂ * d) (Q₃ * (t_a + 1) + P₃ * d)) = Nat.gcd (t_a + 1) (Nat.gcd p d) ∧
        Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
          (Nat.gcd (Q₂ * (tbar_a + 1) + P₂ * d) (Q₃ * (tbar_a + 1) + P₃ * d)) = Nat.gcd (tbar_a + 1) (Nat.gcd p d)) ∧
       (Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * (u_c + 1)) (Q₃ * b + P₃ * (u_c + 1))) = Nat.gcd (u_c + 1) (Nat.gcd b q) ∧
        Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * (r_c + 1)) (Q₃ * b + P₃ * (r_c + 1))) = Nat.gcd (r_c + 1) (Nat.gcd b q)))) ∧
     ((Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
         (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * d) (Q₃ * (2 * t_a + 1) + P₃ * d)) =
         Nat.gcd (2 * t_a + 1) (Nat.gcd p d) ∧
       Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
         (Nat.gcd (Q₂ * (2 * tbar_a + 1) + P₂ * d) (Q₃ * (2 * tbar_a + 1) + P₃ * d)) =
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd p d)) ∧
      (Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
         (Nat.gcd (Q₂ * b + P₂ * (2 * u_c + 1)) (Q₃ * b + P₃ * (2 * u_c + 1))) =
         Nat.gcd (2 * u_c + 1) (Nat.gcd b q) ∧
       Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
         (Nat.gcd (Q₂ * b + P₂ * (2 * r_c + 1)) (Q₃ * b + P₃ * (2 * r_c + 1))) =
         Nat.gcd (2 * r_c + 1) (Nat.gcd b q)))) ∧
    -- 3. Three-layer edge-sum additive decomposition identities
    (((Q₂ * t_a + P₂ * d) + (Q₂ * (t_a + 1) + P₂ * d) = (Q₂ * (2 * t_a + 1) + P₂ * d) + P₂ * d ∧
      (Q₃ * t_a + P₃ * d) + (Q₃ * (t_a + 1) + P₃ * d) = (Q₃ * (2 * t_a + 1) + P₃ * d) + P₃ * d) ∧
     ((Q₂ * tbar_a + P₂ * d) + (Q₂ * (tbar_a - 1) + P₂ * d) = (Q₂ * (2 * tbar_a - 1) + P₂ * d) + P₂ * d ∧
      (Q₃ * tbar_a + P₃ * d) + (Q₃ * (tbar_a - 1) + P₃ * d) = (Q₃ * (2 * tbar_a - 1) + P₃ * d) + P₃ * d)) ∧
    (((Q₂ * b + P₂ * u_c) + (Q₂ * b + P₂ * (u_c + 1)) = (Q₂ * b + P₂ * (2 * u_c + 1)) + Q₂ * b ∧
      (Q₃ * b + P₃ * u_c) + (Q₃ * b + P₃ * (u_c + 1)) = (Q₃ * b + P₃ * (2 * u_c + 1)) + Q₃ * b) ∧
     ((Q₂ * b + P₂ * r_c) + (Q₂ * b + P₂ * (r_c - 1)) = (Q₂ * b + P₂ * (2 * r_c - 1)) + Q₂ * b ∧
      (Q₃ * b + P₃ * r_c) + (Q₃ * b + P₃ * (r_c - 1)) = (Q₃ * b + P₃ * (2 * r_c - 1)) + Q₃ * b)) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have h_266 := doubled_remainder_four_quadrant_identities_and_perimeter_law_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_row_ta : 2 * t_a + 1 = t_a + (t_a + 1) := h_266.1.1.1
  have h_row_tbar : 2 * tbar_a - 1 = tbar_a + (tbar_a - 1) := h_266.1.1.2.1
  have h_col_uc : 2 * u_c + 1 = u_c + (u_c + 1) := h_266.1.1.2.2.1
  have h_col_rc : 2 * r_c - 1 = r_c + (r_c - 1) := h_266.1.1.2.2.2
  clear h_266
  have h_276 := doubled_cofactor_shift_cross_domain_joint_gcds_and_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sg_u1_ta1 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * t_a + 1) =
      Nat.gcd (2 * t_a + 1) (Nat.gcd p q) := h_276.2.1.1.1.1
  have h_sg_u2_tbar1 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * tbar_a + 1) =
      Nat.gcd (2 * tbar_a + 1) (Nat.gcd p q) := h_276.2.1.1.1.2
  have h_sg_w1_uc1 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * u_c + 1) =
      Nat.gcd (2 * u_c + 1) (Nat.gcd p q) := h_276.2.1.1.2.1
  have h_sg_w2_rc1 : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * r_c + 1) =
      Nat.gcd (2 * r_c + 1) (Nat.gcd p q) := h_276.2.1.1.2.2
  have h_sg_u1_ta3 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * t_a + 3) =
      Nat.gcd (2 * t_a + 3) (Nat.gcd p (q + 1)) := h_276.2.1.2.1.1
  have h_sg_u2_tbar_m1 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * tbar_a - 1) =
      Nat.gcd (2 * tbar_a - 1) (Nat.gcd p (q + 1)) := h_276.2.1.2.1.2
  have h_sg_w1_uc3 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * u_c + 3) =
      Nat.gcd (2 * u_c + 3) (Nat.gcd (p - 1) q) := h_276.2.1.2.2.1
  have h_sg_w2_rc_m1 : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * r_c - 1) =
      Nat.gcd (2 * r_c - 1) (Nat.gcd (p - 1) q) := h_276.2.1.2.2.2
  clear h_276
  have h_282 := single_shifted_cofactor_vectors_cross_determinants_and_corner_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sg_u1o_ta1 : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (t_a + 1) =
      Nat.gcd (t_a + 1) (Nat.gcd p q) := h_282.2.2.1.1.1.1
  have h_sg_u1o_ta2 : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (t_a + 2) =
      Nat.gcd (t_a + 2) (Nat.gcd p (q + 1)) := h_282.2.2.1.1.1.2
  have h_sg_u2o_tbar1 : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (tbar_a + 1) =
      Nat.gcd (tbar_a + 1) (Nat.gcd p q) := h_282.2.2.1.1.2.1
  have h_sg_u2o_tbar : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) tbar_a =
      Nat.gcd tbar_a (Nat.gcd p (q + 1)) := h_282.2.2.1.1.2.2
  have h_sg_w1o_uc1 : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (u_c + 1) =
      Nat.gcd (u_c + 1) (Nat.gcd p q) := h_282.2.2.1.2.1.1
  have h_sg_w1o_uc2 : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (u_c + 2) =
      Nat.gcd (u_c + 2) (Nat.gcd (p - 1) q) := h_282.2.2.1.2.1.2
  have h_sg_w2o_rc1 : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) (r_c + 1) =
      Nat.gcd (r_c + 1) (Nat.gcd p q) := h_282.2.2.1.2.2.1
  have h_sg_w2o_rc : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) r_c =
      Nat.gcd r_c (Nat.gcd (p - 1) q) := h_282.2.2.1.2.2.2
  clear h_282
  have h_284 := unshifted_cofactor_vectors_global_remainder_and_corner_edge_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sg_u1z_ta : Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) t_a =
      Nat.gcd t_a (Nat.gcd p q) := h_284.2.1.1.1.1.2
  have h_sg_u2z_tbar : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) tbar_a =
      Nat.gcd tbar_a (Nat.gcd p q) := h_284.2.1.1.2.1.2
  have h_sg_w1z_uc : Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) u_c =
      Nat.gcd u_c (Nat.gcd p q) := h_284.2.1.2.1.1.2
  have h_sg_w2z_rc : Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) r_c =
      Nat.gcd r_c (Nat.gcd p q) := h_284.2.1.2.2.1.2
  clear h_284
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
  have h_corner_u : ∀ U T R K : ℕ,
      Nat.gcd U T = Nat.gcd T K →
      Nat.gcd U (Nat.gcd (Q₂ * T + P₂ * R) (Q₃ * T + P₃ * R)) =
        Nat.gcd (Nat.gcd T R) K := by
    intro U T R K hUT
    rw [h_gcd_sl2, ← Nat.gcd_assoc, hUT, Nat.gcd_assoc, Nat.gcd_comm K R, ← Nat.gcd_assoc]
  have h_corner_w : ∀ W T R K : ℕ,
      Nat.gcd W R = Nat.gcd R K →
      Nat.gcd W (Nat.gcd (Q₂ * T + P₂ * R) (Q₃ * T + P₃ * R)) =
        Nat.gcd (Nat.gcd T R) K := by
    intro W T R K hWR
    rw [h_gcd_sl2, Nat.gcd_comm T R, ← Nat.gcd_assoc, hWR, Nat.gcd_assoc,
        Nat.gcd_comm K T, ← Nat.gcd_assoc, Nat.gcd_comm R T]
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have h_cop_pq1_p1q : Nat.Coprime (Nat.gcd p (q + 1)) (Nat.gcd (p - 1) q) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hp : Nat.gcd (Nat.gcd p (q + 1)) (Nat.gcd (p - 1) q) ∣ p :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hp1 : Nat.gcd (Nat.gcd p (q + 1)) (Nat.gcd (p - 1) q) ∣ p - 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have h_p1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
    exact (Nat.dvd_add_right hp1).mp (h_p1.symm ▸ hp)
  have h_cop_pq_p1q : Nat.Coprime (Nat.gcd p q) (Nat.gcd (p - 1) q) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hp : Nat.gcd (Nat.gcd p q) (Nat.gcd (p - 1) q) ∣ p :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hp1 : Nat.gcd (Nat.gcd p q) (Nat.gcd (p - 1) q) ∣ p - 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have h_p1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
    exact (Nat.dvd_add_right hp1).mp (h_p1.symm ▸ hp)
  have h_cop_pq1_pq : Nat.Coprime (Nat.gcd p (q + 1)) (Nat.gcd p q) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hq1 : Nat.gcd (Nat.gcd p (q + 1)) (Nat.gcd p q) ∣ q + 1 :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hq : Nat.gcd (Nat.gcd p (q + 1)) (Nat.gcd p q) ∣ q :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    exact (Nat.dvd_add_right hq).mp hq1
  have h_corner_cop_gen : ∀ U W T R K₁ K₂ : ℕ,
      Nat.Coprime K₁ K₂ →
      Nat.gcd U (Nat.gcd (Q₂ * T + P₂ * R) (Q₃ * T + P₃ * R)) = Nat.gcd (Nat.gcd T R) K₁ →
      Nat.gcd W (Nat.gcd (Q₂ * T + P₂ * R) (Q₃ * T + P₃ * R)) = Nat.gcd (Nat.gcd T R) K₂ →
      Nat.Coprime
        (Nat.gcd U (Nat.gcd (Q₂ * T + P₂ * R) (Q₃ * T + P₃ * R)))
        (Nat.gcd W (Nat.gcd (Q₂ * T + P₂ * R) (Q₃ * T + P₃ * R))) := by
    intro U W T R K₁ K₂ hcop hU hW
    rw [hU, hW]
    exact (hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
  -- 1. Shifted diagonal lattice joint GCDs and universal off-diagonal corner coprimalities
  have h_c_u1o_22 := h_corner_u _ (t_a + 2) (u_c + 2) _ h_sg_u1o_ta2
  have h_c_w1o_22 := h_corner_w _ (t_a + 2) (u_c + 2) _ h_sg_w1o_uc2
  have h_cop_22 := h_corner_cop_gen _ _ (t_a + 2) (u_c + 2) _ _ h_cop_pq1_p1q h_c_u1o_22 h_c_w1o_22
  have h_c_u2o_11 := h_corner_u _ (tbar_a + 1) (r_c + 1) _ h_sg_u2o_tbar1
  have h_c_w2o_11 := h_corner_w _ (tbar_a + 1) (r_c + 1) _ h_sg_w2o_rc1
  have h_c_u1_33 := h_corner_u _ (2 * t_a + 3) (2 * u_c + 3) _ h_sg_u1_ta3
  have h_c_w1_33 := h_corner_w _ (2 * t_a + 3) (2 * u_c + 3) _ h_sg_w1_uc3
  have h_cop_33 := h_corner_cop_gen _ _ (2 * t_a + 3) (2 * u_c + 3) _ _ h_cop_pq1_p1q h_c_u1_33 h_c_w1_33
  have h_c_u2_11 := h_corner_u _ (2 * tbar_a + 1) (2 * r_c + 1) _ h_sg_u2_tbar1
  have h_c_w2_11 := h_corner_w _ (2 * tbar_a + 1) (2 * r_c + 1) _ h_sg_w2_rc1
  have h_c_u1z_v1 := h_corner_u _ t_a r_c _ h_sg_u1z_ta
  have h_c_w2o_v1 := h_corner_w _ t_a r_c _ h_sg_w2o_rc
  have h_cop_v1 := h_corner_cop_gen _ _ t_a r_c _ _ h_cop_pq_p1q h_c_u1z_v1 h_c_w2o_v1
  have h_c_u2o_v2 := h_corner_u _ tbar_a u_c _ h_sg_u2o_tbar
  have h_c_w1z_v2 := h_corner_w _ tbar_a u_c _ h_sg_w1z_uc
  have h_cop_v2 := h_corner_cop_gen _ _ tbar_a u_c _ _ h_cop_pq1_pq h_c_u2o_v2 h_c_w1z_v2
  have h_c_u1o_v1o := h_corner_u _ (t_a + 1) r_c _ h_sg_u1o_ta1
  have h_c_w2o_v1o := h_corner_w _ (t_a + 1) r_c _ h_sg_w2o_rc
  have h_cop_v1o := h_corner_cop_gen _ _ (t_a + 1) r_c _ _ h_cop_pq_p1q h_c_u1o_v1o h_c_w2o_v1o
  have h_c_u2o_v2o := h_corner_u _ tbar_a (u_c + 1) _ h_sg_u2o_tbar
  have h_c_w1o_v2o := h_corner_w _ tbar_a (u_c + 1) _ h_sg_w1o_uc1
  have h_cop_v2o := h_corner_cop_gen _ _ tbar_a (u_c + 1) _ _ h_cop_pq1_pq h_c_u2o_v2o h_c_w1o_v2o
  have h_c_u1_v1pp := h_corner_u _ (2 * t_a + 1) (2 * r_c - 1) _ h_sg_u1_ta1
  have h_c_w2_v1pp := h_corner_w _ (2 * t_a + 1) (2 * r_c - 1) _ h_sg_w2_rc_m1
  have h_cop_v1pp := h_corner_cop_gen _ _ (2 * t_a + 1) (2 * r_c - 1) _ _ h_cop_pq_p1q h_c_u1_v1pp h_c_w2_v1pp
  have h_c_u2_v2pp := h_corner_u _ (2 * tbar_a - 1) (2 * u_c + 1) _ h_sg_u2_tbar_m1
  have h_c_w1_v2pp := h_corner_w _ (2 * tbar_a - 1) (2 * u_c + 1) _ h_sg_w1_uc1
  have h_cop_v2pp := h_corner_cop_gen _ _ (2 * tbar_a - 1) (2 * u_c + 1) _ _ h_cop_pq1_pq h_c_u2_v2pp h_c_w1_v2pp
  -- 2. All 12 exact same-domain edge-sum joint GCD laws across Layers 0, 1, and 2
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac]; ring⟩
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac]; ring⟩
  have h_gcd_pq_d : Nat.gcd (Nat.gcd p q) d = Nat.gcd p d := by
    rw [Nat.gcd_assoc, Nat.gcd_eq_right hd_dvd_q]
  have h_gcd_b_pq : Nat.gcd b (Nat.gcd p q) = Nat.gcd b q := by
    rw [← Nat.gcd_assoc, Nat.gcd_eq_left hb_dvd_p]
  have h_same_u : ∀ U T : ℕ,
      Nat.gcd U T = Nat.gcd T (Nat.gcd p q) →
      Nat.gcd U (Nat.gcd (Q₂ * T + P₂ * d) (Q₃ * T + P₃ * d)) = Nat.gcd T (Nat.gcd p d) := by
    intro U T hUT
    rw [h_gcd_sl2, ← Nat.gcd_assoc, hUT, Nat.gcd_assoc, h_gcd_pq_d]
  have h_same_w : ∀ W R : ℕ,
      Nat.gcd W R = Nat.gcd R (Nat.gcd p q) →
      Nat.gcd W (Nat.gcd (Q₂ * b + P₂ * R) (Q₃ * b + P₃ * R)) = Nat.gcd R (Nat.gcd b q) := by
    intro W R hWR
    rw [h_gcd_sl2, Nat.gcd_comm b R, ← Nat.gcd_assoc, hWR, Nat.gcd_assoc,
        Nat.gcd_comm (Nat.gcd p q) b, h_gcd_b_pq]
  -- 3. Three-layer edge-sum additive decomposition identities
  have h_add_e1_w : (Q₂ * t_a + P₂ * d) + (Q₂ * (t_a + 1) + P₂ * d) =
      (Q₂ * (2 * t_a + 1) + P₂ * d) + P₂ * d := by
    calc (Q₂ * t_a + P₂ * d) + (Q₂ * (t_a + 1) + P₂ * d)
        = Q₂ * (t_a + (t_a + 1)) + P₂ * d + P₂ * d := by ring
      _ = (Q₂ * (2 * t_a + 1) + P₂ * d) + P₂ * d := by rw [← h_row_ta]
  have h_add_e1_s : (Q₃ * t_a + P₃ * d) + (Q₃ * (t_a + 1) + P₃ * d) =
      (Q₃ * (2 * t_a + 1) + P₃ * d) + P₃ * d := by
    calc (Q₃ * t_a + P₃ * d) + (Q₃ * (t_a + 1) + P₃ * d)
        = Q₃ * (t_a + (t_a + 1)) + P₃ * d + P₃ * d := by ring
      _ = (Q₃ * (2 * t_a + 1) + P₃ * d) + P₃ * d := by rw [← h_row_ta]
  have h_add_e2_w : (Q₂ * tbar_a + P₂ * d) + (Q₂ * (tbar_a - 1) + P₂ * d) =
      (Q₂ * (2 * tbar_a - 1) + P₂ * d) + P₂ * d := by
    calc (Q₂ * tbar_a + P₂ * d) + (Q₂ * (tbar_a - 1) + P₂ * d)
        = Q₂ * (tbar_a + (tbar_a - 1)) + P₂ * d + P₂ * d := by ring
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * d) + P₂ * d := by rw [← h_row_tbar]
  have h_add_e2_s : (Q₃ * tbar_a + P₃ * d) + (Q₃ * (tbar_a - 1) + P₃ * d) =
      (Q₃ * (2 * tbar_a - 1) + P₃ * d) + P₃ * d := by
    calc (Q₃ * tbar_a + P₃ * d) + (Q₃ * (tbar_a - 1) + P₃ * d)
        = Q₃ * (tbar_a + (tbar_a - 1)) + P₃ * d + P₃ * d := by ring
      _ = (Q₃ * (2 * tbar_a - 1) + P₃ * d) + P₃ * d := by rw [← h_row_tbar]
  have h_add_f1_w : (Q₂ * b + P₂ * u_c) + (Q₂ * b + P₂ * (u_c + 1)) =
      (Q₂ * b + P₂ * (2 * u_c + 1)) + Q₂ * b := by
    calc (Q₂ * b + P₂ * u_c) + (Q₂ * b + P₂ * (u_c + 1))
        = (Q₂ * b + P₂ * (u_c + (u_c + 1))) + Q₂ * b := by ring
      _ = (Q₂ * b + P₂ * (2 * u_c + 1)) + Q₂ * b := by rw [← h_col_uc]
  have h_add_f1_s : (Q₃ * b + P₃ * u_c) + (Q₃ * b + P₃ * (u_c + 1)) =
      (Q₃ * b + P₃ * (2 * u_c + 1)) + Q₃ * b := by
    calc (Q₃ * b + P₃ * u_c) + (Q₃ * b + P₃ * (u_c + 1))
        = (Q₃ * b + P₃ * (u_c + (u_c + 1))) + Q₃ * b := by ring
      _ = (Q₃ * b + P₃ * (2 * u_c + 1)) + Q₃ * b := by rw [← h_col_uc]
  have h_add_f2_w : (Q₂ * b + P₂ * r_c) + (Q₂ * b + P₂ * (r_c - 1)) =
      (Q₂ * b + P₂ * (2 * r_c - 1)) + Q₂ * b := by
    calc (Q₂ * b + P₂ * r_c) + (Q₂ * b + P₂ * (r_c - 1))
        = (Q₂ * b + P₂ * (r_c + (r_c - 1))) + Q₂ * b := by ring
      _ = (Q₂ * b + P₂ * (2 * r_c - 1)) + Q₂ * b := by rw [← h_col_rc]
  have h_add_f2_s : (Q₃ * b + P₃ * r_c) + (Q₃ * b + P₃ * (r_c - 1)) =
      (Q₃ * b + P₃ * (2 * r_c - 1)) + Q₃ * b := by
    calc (Q₃ * b + P₃ * r_c) + (Q₃ * b + P₃ * (r_c - 1))
        = (Q₃ * b + P₃ * (r_c + (r_c - 1))) + Q₃ * b := by ring
      _ = (Q₃ * b + P₃ * (2 * r_c - 1)) + Q₃ * b := by rw [← h_col_rc]
  exact ⟨⟨⟨⟨⟨h_c_u1o_22, h_c_w1o_22, h_cop_22⟩, ⟨h_c_u2o_11, h_c_w2o_11⟩⟩,
           ⟨⟨h_c_u1_33, h_c_w1_33, h_cop_33⟩, ⟨h_c_u2_11, h_c_w2_11⟩⟩⟩,
          ⟨⟨⟨h_c_w2o_v1, h_cop_v1⟩, ⟨h_c_u2o_v2, h_cop_v2⟩⟩,
           ⟨⟨h_cop_v1o, h_cop_v2o⟩, ⟨h_cop_v1pp, h_cop_v2pp⟩⟩⟩⟩,
         ⟨⟨⟨⟨h_same_u _ _ h_sg_u1z_ta, h_same_u _ _ h_sg_u2z_tbar⟩,
            ⟨h_same_w _ _ h_sg_w1z_uc, h_same_w _ _ h_sg_w2z_rc⟩⟩,
           ⟨⟨h_same_u _ _ h_sg_u1o_ta1, h_same_u _ _ h_sg_u2o_tbar1⟩,
            ⟨h_same_w _ _ h_sg_w1o_uc1, h_same_w _ _ h_sg_w2o_rc1⟩⟩⟩,
          ⟨⟨h_same_u _ _ h_sg_u1_ta1, h_same_u _ _ h_sg_u2_tbar1⟩,
           ⟨h_same_w _ _ h_sg_w1_uc1, h_same_w _ _ h_sg_w2_rc1⟩⟩⟩,
         ⟨⟨⟨h_add_e1_w, h_add_e1_s⟩, ⟨h_add_e2_w, h_add_e2_s⟩⟩,
          ⟨⟨h_add_f1_w, h_add_f1_s⟩, ⟨h_add_f2_w, h_add_f2_s⟩⟩⟩⟩

/-- **Three-Layer Global Remainder Coprimalities and Cross-Determinants Theorem (Theorem 292)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
Layer 0 be `U₁⁰, U₂⁰, W₁⁰, W₂⁰` and Layer 1 be `U₁°, U₂°, W₁°, W₂°`:
1. **Complete `4 × 4` Table of Unconditional Coprimalities of Layer 0 and Layer 1 with `(w_p, s_p), (wbar_p, sbar_p), (v_q, z_q), (wbar_p + v_q, sbar_p + z_q)`**:
   - `U₁⁰, U₂⁰, U₁°, U₂°` are unconditionally coprime to `(v_q, z_q)` and `(wbar_p + v_q, sbar_p + z_q)`,
   - `W₁⁰, W₂⁰, W₁°, W₂°` are unconditionally coprime to `(wbar_p, sbar_p)` and `(wbar_p + v_q, sbar_p + z_q)`.
2. **All 12 Exact Cross-Determinants of Layer 0 (`U₁⁰, U₂⁰, W₁⁰, W₂⁰`) with `(w_p, s_p), (wbar_p, sbar_p), (v_q, z_q), (wbar_p + v_q, sbar_p + z_q)`**:
   - `(w_a * b) * s_p = (s_a * b) * w_p + t_a * p` and `(wbar_a * b) * s_p = (sbar_a * b) * w_p + tbar_a * p`,
   - `(w_c * d) * s_p = (s_c * d) * w_p + u_c * q` and `(v_c * d) * s_p = (z_c * d) * w_p + r_c * q`,
   - `(s_a * b) * wbar_p = (w_a * b) * sbar_p + (t_a + 1) * p` and `(sbar_a * b) * wbar_p = (wbar_a * b) * sbar_p + (tbar_a - 1) * p`,
   - `(s_c * d) * v_q = (w_c * d) * z_q + (u_c + 1) * q` and `(z_c * d) * v_q = (v_c * d) * z_q + (r_c - 1) * q`,
   - `(wbar_p + v_q) * (s_a * b) = (sbar_p + z_q) * (w_a * b) + t_a * (2 * p - 1) + p + q` and `(wbar_p + v_q) * (sbar_a * b) + p + q = (sbar_p + z_q) * (wbar_a * b) + tbar_a * (2 * p - 1)`,
   - `(wbar_p + v_q) * (s_c * d) = (sbar_p + z_q) * (w_c * d) + u_c * (2 * q + 1) + p + q` and `(wbar_p + v_q) * (z_c * d) + p + q = (sbar_p + z_q) * (v_c * d) + r_c * (2 * q + 1)`.
3. **All 12 Exact Cross-Determinants of Layer 1 (`U₁°, U₂°, W₁°, W₂°`) with `(w_p, s_p), (wbar_p, sbar_p), (v_q, z_q), (wbar_p + v_q, sbar_p + z_q)`**:
   - `(w_a * b + Q₂) * s_p = (s_a * b + Q₃) * w_p + (t_a + 1) * p` and `(wbar_a * b + Q₂) * s_p = (sbar_a * b + Q₃) * w_p + (tbar_a + 1) * p`,
   - `(w_c * d + P₂) * s_p = (s_c * d + P₃) * w_p + (u_c + 1) * q` and `(v_c * d + P₂) * s_p = (z_c * d + P₃) * w_p + (r_c + 1) * q`,
   - `(s_a * b + Q₃) * wbar_p = (w_a * b + Q₂) * sbar_p + (t_a + 2) * p` and `(sbar_a * b + Q₃) * wbar_p = (wbar_a * b + Q₂) * sbar_p + tbar_a * p`,
   - `(s_c * d + P₃) * v_q = (w_c * d + P₂) * z_q + (u_c + 2) * q` and `(z_c * d + P₃) * v_q = (v_c * d + P₂) * z_q + r_c * q`,
   - `(wbar_p + v_q) * (s_a * b + Q₃) = (sbar_p + z_q) * (w_a * b + Q₂) + (t_a + 1) * (2 * p - 1) + p + q` and `(wbar_p + v_q) * (sbar_a * b + Q₃) + p + q = (sbar_p + z_q) * (wbar_a * b + Q₂) + (tbar_a + 1) * (2 * p - 1)`,
   - `(wbar_p + v_q) * (s_c * d + P₃) = (sbar_p + z_q) * (w_c * d + P₂) + (u_c + 1) * (2 * q + 1) + p + q` and `(wbar_p + v_q) * (z_c * d + P₃) + p + q = (sbar_p + z_q) * (v_c * d + P₂) + (r_c + 1) * (2 * q + 1)`. -/
theorem three_layer_global_remainder_gcds_and_cross_determinants_of_lt_Q₃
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
    -- 1. Complete 4×4 table of unconditional coprimalities of Layer 0 and Layer 1 with global remainder vectors
    (((Nat.Coprime (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd v_q z_q) ∧
       Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd v_q z_q) ∧
       Nat.Coprime (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd wbar_p sbar_p) ∧
       Nat.Coprime (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd wbar_p sbar_p)) ∧
      (Nat.Coprime (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
       Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
       Nat.Coprime (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
       Nat.Coprime (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)))) ∧
     ((Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd v_q z_q) ∧
       Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd v_q z_q) ∧
       Nat.Coprime (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (Nat.gcd wbar_p sbar_p) ∧
       Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) (Nat.gcd wbar_p sbar_p)) ∧
      (Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
       Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
       Nat.Coprime (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
       Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q))))) ∧
    -- 2. All 12 exact cross-determinants of Layer 0 (U₁⁰, U₂⁰, W₁⁰, W₂⁰) with global remainder vectors
    (((((w_a * b) * s_p = (s_a * b) * w_p + t_a * p ∧
        (wbar_a * b) * s_p = (sbar_a * b) * w_p + tbar_a * p) ∧
       ((w_c * d) * s_p = (s_c * d) * w_p + u_c * q ∧
        (v_c * d) * s_p = (z_c * d) * w_p + r_c * q)) ∧
      (((s_a * b) * wbar_p = (w_a * b) * sbar_p + (t_a + 1) * p ∧
        (sbar_a * b) * wbar_p = (wbar_a * b) * sbar_p + (tbar_a - 1) * p) ∧
       ((s_c * d) * v_q = (w_c * d) * z_q + (u_c + 1) * q ∧
        (z_c * d) * v_q = (v_c * d) * z_q + (r_c - 1) * q))) ∧
     (((wbar_p + v_q) * (s_a * b) =
         (sbar_p + z_q) * (w_a * b) + t_a * (2 * p - 1) + p + q ∧
       (wbar_p + v_q) * (sbar_a * b) + p + q =
         (sbar_p + z_q) * (wbar_a * b) + tbar_a * (2 * p - 1)) ∧
      ((wbar_p + v_q) * (s_c * d) =
         (sbar_p + z_q) * (w_c * d) + u_c * (2 * q + 1) + p + q ∧
       (wbar_p + v_q) * (z_c * d) + p + q =
         (sbar_p + z_q) * (v_c * d) + r_c * (2 * q + 1)))) ∧
    -- 3. All 12 exact cross-determinants of Layer 1 (U₁°, U₂°, W₁°, W₂°) with global remainder vectors
    (((((w_a * b + Q₂) * s_p = (s_a * b + Q₃) * w_p + (t_a + 1) * p ∧
        (wbar_a * b + Q₂) * s_p = (sbar_a * b + Q₃) * w_p + (tbar_a + 1) * p) ∧
       ((w_c * d + P₂) * s_p = (s_c * d + P₃) * w_p + (u_c + 1) * q ∧
        (v_c * d + P₂) * s_p = (z_c * d + P₃) * w_p + (r_c + 1) * q)) ∧
      (((s_a * b + Q₃) * wbar_p = (w_a * b + Q₂) * sbar_p + (t_a + 2) * p ∧
        (sbar_a * b + Q₃) * wbar_p = (wbar_a * b + Q₂) * sbar_p + tbar_a * p) ∧
       ((s_c * d + P₃) * v_q = (w_c * d + P₂) * z_q + (u_c + 2) * q ∧
        (z_c * d + P₃) * v_q = (v_c * d + P₂) * z_q + r_c * q))) ∧
     (((wbar_p + v_q) * (s_a * b + Q₃) =
         (sbar_p + z_q) * (w_a * b + Q₂) + (t_a + 1) * (2 * p - 1) + p + q ∧
       (wbar_p + v_q) * (sbar_a * b + Q₃) + p + q =
         (sbar_p + z_q) * (wbar_a * b + Q₂) + (tbar_a + 1) * (2 * p - 1)) ∧
      ((wbar_p + v_q) * (s_c * d + P₃) =
         (sbar_p + z_q) * (w_c * d + P₂) + (u_c + 1) * (2 * q + 1) + p + q ∧
       (wbar_p + v_q) * (z_c * d + P₃) + p + q =
         (sbar_p + z_q) * (v_c * d + P₂) + (r_c + 1) * (2 * q + 1)))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have h_283 := unshifted_cofactor_vectors_unimodular_inversion_and_three_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1z_dvd : Nat.gcd (w_a * b) (s_a * b) ∣ p :=
    h_283.2.1.1.1.1.1.symm ▸ Nat.gcd_dvd_left p (b * q_a)
  have h_u2z_dvd : Nat.gcd (wbar_a * b) (sbar_a * b) ∣ p :=
    h_283.2.1.1.1.2.1.symm ▸ Nat.gcd_dvd_left p (b * (q_a + 1))
  have h_w1z_dvd : Nat.gcd (w_c * d) (s_c * d) ∣ q :=
    h_283.2.1.1.2.1.1.symm ▸ Nat.gcd_dvd_left q (d * p_c)
  have h_w2z_dvd : Nat.gcd (v_c * d) (z_c * d) ∣ q :=
    h_283.2.1.1.2.2.1.symm ▸ Nat.gcd_dvd_left q (d * k_c)
  clear h_283
  have h_280 := single_shifted_cofactor_vectors_unimodular_inversion_and_inter_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1o_dvd : Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) ∣ p :=
    h_280.2.1.1.1.1.symm ▸ Nat.gcd_dvd_left p (b * q_a - 1)
  have h_u2o_dvd : Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) ∣ p :=
    h_280.2.1.1.2.1.symm ▸ Nat.gcd_dvd_left p (b * (q_a + 1) + 1)
  have h_w1o_dvd : Nat.gcd (w_c * d + P₂) (s_c * d + P₃) ∣ q :=
    h_280.2.1.2.1.1.symm ▸ Nat.gcd_dvd_left q (d * p_c + 1)
  have h_w2o_dvd : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ q := by
    rw [hq_fac]; exact dvd_mul_of_dvd_left h_280.2.1.2.2.1 d
  clear h_280
  have h_284 := unshifted_cofactor_vectors_global_remainder_and_corner_edge_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_wab : w_a * b = Q₂ * t_a + w_p := h_284.1.1.1.1.1
  have h_sab : s_a * b = Q₃ * t_a + s_p := h_284.1.1.1.1.2
  have h_wab_wbp : w_a * b + wbar_p = (t_a + 1) * Q₂ := h_284.1.1.1.2.1
  have h_sab_sbp : s_a * b + sbar_p = (t_a + 1) * Q₃ := h_284.1.1.1.2.2
  have h_wbara : wbar_a * b = Q₂ * (tbar_a - 1) + wbar_p := h_284.1.1.2.1.1
  have h_sbara : sbar_a * b = Q₃ * (tbar_a - 1) + sbar_p := h_284.1.1.2.1.2
  have h_wbara_wp : wbar_a * b + w_p = tbar_a * Q₂ := h_284.1.1.2.2.1
  have h_sbara_sp : sbar_a * b + s_p = tbar_a * Q₃ := h_284.1.1.2.2.2
  have h_wcd : w_c * d = P₂ * u_c + w_p := h_284.1.2.1.1.1
  have h_scd : s_c * d = P₃ * u_c + s_p := h_284.1.2.1.1.2
  have h_wcd_vq : w_c * d + v_q = (u_c + 1) * P₂ := h_284.1.2.1.2.1
  have h_scd_zq : s_c * d + z_q = (u_c + 1) * P₃ := h_284.1.2.1.2.2
  have h_vcd : v_c * d = P₂ * (r_c - 1) + v_q := h_284.1.2.2.1.1
  have h_zcd : z_c * d = P₃ * (r_c - 1) + z_q := h_284.1.2.2.1.2
  have h_vcd_wp : v_c * d + w_p = r_c * P₂ := h_284.1.2.2.2.1
  have h_zcd_sp : z_c * d + s_p = r_c * P₃ := h_284.1.2.2.2.2
  clear h_284
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq1 : Nat.gcd p (q + 1) = Nat.gcd wbar_p sbar_p := h_sh.1.2.2.1.1
  have h_gcd_p1q : Nat.gcd (p - 1) q = Nat.gcd v_q z_q := h_sh.1.2.2.2.2.2.2.1.1
  clear h_sh
  have h_cgr := combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cgr_Q : (wbar_p + v_q) * Q₃ = (sbar_p + z_q) * Q₂ + (2 * p - 1) := h_cgr.1.1.1
  have h_cgr_P : (wbar_p + v_q) * P₃ = (sbar_p + z_q) * P₂ + (2 * q + 1) := h_cgr.1.1.2.1
  have h_gcd_comb : Nat.gcd (wbar_p + v_q) (sbar_p + z_q) = Nat.gcd (2 * p - 1) (2 * q + 1) :=
    h_cgr.1.2.1
  have h_shift_det : s_p * (wbar_p + v_q) = w_p * (sbar_p + z_q) + p + q := h_cgr.2.1.2.1
  clear h_cgr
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
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have htbar1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel htbar_pos
  have hr1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel hr_pos
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
  have h2p_pos : 1 ≤ 2 * p := le_trans hp_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h2p1 : 2 * p - 1 + 1 = 2 * p := Nat.sub_add_cancel h2p_pos
  -- 1. All 16 unconditional coprimalities of Layer 0 and Layer 1 with global remainder vectors
  have h_cop_p_vq : ∀ G : ℕ, G ∣ p → Nat.Coprime G (Nat.gcd v_q z_q) := by
    intro G hG
    rw [← h_gcd_p1q, Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hp : Nat.gcd G (Nat.gcd (p - 1) q) ∣ p := dvd_trans (Nat.gcd_dvd_left _ _) hG
    have hp1_dvd : Nat.gcd G (Nat.gcd (p - 1) q) ∣ p - 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    exact (Nat.dvd_add_right hp1_dvd).mp (hp1.symm ▸ hp)
  have h_cop_q_wbp : ∀ G : ℕ, G ∣ q → Nat.Coprime G (Nat.gcd wbar_p sbar_p) := by
    intro G hG
    rw [← h_gcd_pq1, Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hq : Nat.gcd G (Nat.gcd p (q + 1)) ∣ q := dvd_trans (Nat.gcd_dvd_left _ _) hG
    have hq1_dvd : Nat.gcd G (Nat.gcd p (q + 1)) ∣ q + 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    exact (Nat.dvd_add_right hq).mp hq1_dvd
  have h_cop_p_cgr : ∀ G : ℕ, G ∣ p → Nat.Coprime G (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    intro G hG
    rw [h_gcd_comb, Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have h2p : Nat.gcd G (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ 2 * p :=
      dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) hG) 2
    have h2p1_dvd : Nat.gcd G (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ 2 * p - 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    exact (Nat.dvd_add_right h2p1_dvd).mp (h2p1.symm ▸ h2p)
  have h_cop_q_cgr : ∀ G : ℕ, G ∣ q → Nat.Coprime G (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    intro G hG
    rw [h_gcd_comb, Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have h2q : Nat.gcd G (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ 2 * q :=
      dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left _ _) hG) 2
    have h2q1_dvd : Nat.gcd G (Nat.gcd (2 * p - 1) (2 * q + 1)) ∣ 2 * q + 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    exact (Nat.dvd_add_right h2q).mp h2q1_dvd
  -- 2. All 12 exact cross-determinants of Layer 0 (U₁⁰, U₂⁰, W₁⁰, W₂⁰) with global remainder vectors
  have h_wp_Q : Q₂ * s_p = Q₃ * w_p + p := by
    have h0 := h_univ_wp 1 0
    rwa [mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero] at h0
  have h_wp_P : P₂ * s_p = P₃ * w_p + q := by
    have h0 := h_univ_wp 0 1
    rwa [mul_zero, mul_one, zero_add, mul_zero, mul_one, zero_add, mul_zero, mul_one, add_zero] at h0
  have h_wbp_Q : Q₃ * wbar_p = Q₂ * sbar_p + p := by
    have h0 := h_univ_wbarp 1 0
    rwa [mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero] at h0
  have h_vq_P : P₃ * v_q = P₂ * z_q + q := by
    have h0 := h_univ_vq 0 1
    rwa [mul_zero, mul_one, zero_add, mul_zero, mul_one, zero_add, mul_zero, mul_one, add_zero] at h0
  have h_det_u1z_wp : (w_a * b) * s_p = (s_a * b) * w_p + t_a * p := by
    calc (w_a * b) * s_p
        = (Q₂ * s_p) * t_a + w_p * s_p := by rw [h_wab]; ring
      _ = (Q₃ * w_p + p) * t_a + w_p * s_p := by rw [h_wp_Q]
      _ = (Q₃ * t_a + s_p) * w_p + t_a * p := by ring
      _ = (s_a * b) * w_p + t_a * p := by rw [← h_sab]
  have h_det_u2z_wp : (wbar_a * b) * s_p = (sbar_a * b) * w_p + tbar_a * p := by
    apply Nat.add_right_cancel (m := w_p * s_p)
    calc (wbar_a * b) * s_p + w_p * s_p
        = (wbar_a * b + w_p) * s_p := by ring
      _ = (Q₂ * s_p) * tbar_a := by rw [h_wbara_wp]; ring
      _ = (Q₃ * w_p + p) * tbar_a := by rw [h_wp_Q]
      _ = (tbar_a * Q₃) * w_p + tbar_a * p := by ring
      _ = (sbar_a * b + s_p) * w_p + tbar_a * p := by rw [← h_sbara_sp]
      _ = ((sbar_a * b) * w_p + tbar_a * p) + w_p * s_p := by ring
  have h_det_w1z_wp : (w_c * d) * s_p = (s_c * d) * w_p + u_c * q := by
    calc (w_c * d) * s_p
        = (P₂ * s_p) * u_c + w_p * s_p := by rw [h_wcd]; ring
      _ = (P₃ * w_p + q) * u_c + w_p * s_p := by rw [h_wp_P]
      _ = (P₃ * u_c + s_p) * w_p + u_c * q := by ring
      _ = (s_c * d) * w_p + u_c * q := by rw [← h_scd]
  have h_det_w2z_wp : (v_c * d) * s_p = (z_c * d) * w_p + r_c * q := by
    apply Nat.add_right_cancel (m := w_p * s_p)
    calc (v_c * d) * s_p + w_p * s_p
        = (v_c * d + w_p) * s_p := by ring
      _ = (P₂ * s_p) * r_c := by rw [h_vcd_wp]; ring
      _ = (P₃ * w_p + q) * r_c := by rw [h_wp_P]
      _ = (r_c * P₃) * w_p + r_c * q := by ring
      _ = (z_c * d + s_p) * w_p + r_c * q := by rw [← h_zcd_sp]
      _ = ((z_c * d) * w_p + r_c * q) + w_p * s_p := by ring
  have h_det_u1z_wbp : (s_a * b) * wbar_p = (w_a * b) * sbar_p + (t_a + 1) * p := by
    apply Nat.add_right_cancel (m := wbar_p * sbar_p)
    calc (s_a * b) * wbar_p + wbar_p * sbar_p
        = (s_a * b + sbar_p) * wbar_p := by ring
      _ = (Q₃ * wbar_p) * (t_a + 1) := by rw [h_sab_sbp]; ring
      _ = (Q₂ * sbar_p + p) * (t_a + 1) := by rw [h_wbp_Q]
      _ = ((t_a + 1) * Q₂) * sbar_p + (t_a + 1) * p := by ring
      _ = (w_a * b + wbar_p) * sbar_p + (t_a + 1) * p := by rw [← h_wab_wbp]
      _ = ((w_a * b) * sbar_p + (t_a + 1) * p) + wbar_p * sbar_p := by ring
  have h_det_u2z_wbp : (sbar_a * b) * wbar_p = (wbar_a * b) * sbar_p + (tbar_a - 1) * p := by
    calc (sbar_a * b) * wbar_p
        = (Q₃ * wbar_p) * (tbar_a - 1) + wbar_p * sbar_p := by rw [h_sbara]; ring
      _ = (Q₂ * sbar_p + p) * (tbar_a - 1) + wbar_p * sbar_p := by rw [h_wbp_Q]
      _ = (Q₂ * (tbar_a - 1) + wbar_p) * sbar_p + (tbar_a - 1) * p := by ring
      _ = (wbar_a * b) * sbar_p + (tbar_a - 1) * p := by rw [← h_wbara]
  have h_det_w1z_vq : (s_c * d) * v_q = (w_c * d) * z_q + (u_c + 1) * q := by
    apply Nat.add_right_cancel (m := v_q * z_q)
    calc (s_c * d) * v_q + v_q * z_q
        = (s_c * d + z_q) * v_q := by ring
      _ = (P₃ * v_q) * (u_c + 1) := by rw [h_scd_zq]; ring
      _ = (P₂ * z_q + q) * (u_c + 1) := by rw [h_vq_P]
      _ = ((u_c + 1) * P₂) * z_q + (u_c + 1) * q := by ring
      _ = (w_c * d + v_q) * z_q + (u_c + 1) * q := by rw [← h_wcd_vq]
      _ = ((w_c * d) * z_q + (u_c + 1) * q) + v_q * z_q := by ring
  have h_det_w2z_vq : (z_c * d) * v_q = (v_c * d) * z_q + (r_c - 1) * q := by
    calc (z_c * d) * v_q
        = (P₃ * v_q) * (r_c - 1) + v_q * z_q := by rw [h_zcd]; ring
      _ = (P₂ * z_q + q) * (r_c - 1) + v_q * z_q := by rw [h_vq_P]
      _ = (P₂ * (r_c - 1) + v_q) * z_q + (r_c - 1) * q := by ring
      _ = (v_c * d) * z_q + (r_c - 1) * q := by rw [← h_vcd]
  have h_det_u1z_cgr : (wbar_p + v_q) * (s_a * b) =
      (sbar_p + z_q) * (w_a * b) + t_a * (2 * p - 1) + p + q := by
    calc (wbar_p + v_q) * (s_a * b)
        = ((wbar_p + v_q) * Q₃) * t_a + s_p * (wbar_p + v_q) := by rw [h_sab]; ring
      _ = ((sbar_p + z_q) * Q₂ + (2 * p - 1)) * t_a +
          (w_p * (sbar_p + z_q) + p + q) := by rw [h_cgr_Q, h_shift_det]
      _ = (sbar_p + z_q) * (Q₂ * t_a + w_p) + t_a * (2 * p - 1) + p + q := by ring
      _ = (sbar_p + z_q) * (w_a * b) + t_a * (2 * p - 1) + p + q := by rw [← h_wab]
  have h_det_u2z_cgr : (wbar_p + v_q) * (sbar_a * b) + p + q =
      (sbar_p + z_q) * (wbar_a * b) + tbar_a * (2 * p - 1) := by
    apply Nat.add_right_cancel (m := w_p * (sbar_p + z_q))
    calc ((wbar_p + v_q) * (sbar_a * b) + p + q) + w_p * (sbar_p + z_q)
        = (wbar_p + v_q) * (sbar_a * b) + (w_p * (sbar_p + z_q) + p + q) := by ring
      _ = (wbar_p + v_q) * (sbar_a * b) + s_p * (wbar_p + v_q) := by rw [← h_shift_det]
      _ = (wbar_p + v_q) * (sbar_a * b + s_p) := by ring
      _ = ((wbar_p + v_q) * Q₃) * tbar_a := by rw [h_sbara_sp]; ring
      _ = ((sbar_p + z_q) * Q₂ + (2 * p - 1)) * tbar_a := by rw [h_cgr_Q]
      _ = (sbar_p + z_q) * (tbar_a * Q₂) + tbar_a * (2 * p - 1) := by ring
      _ = (sbar_p + z_q) * (wbar_a * b + w_p) + tbar_a * (2 * p - 1) := by rw [← h_wbara_wp]
      _ = ((sbar_p + z_q) * (wbar_a * b) + tbar_a * (2 * p - 1)) + w_p * (sbar_p + z_q) := by ring
  have h_det_w1z_cgr : (wbar_p + v_q) * (s_c * d) =
      (sbar_p + z_q) * (w_c * d) + u_c * (2 * q + 1) + p + q := by
    calc (wbar_p + v_q) * (s_c * d)
        = ((wbar_p + v_q) * P₃) * u_c + s_p * (wbar_p + v_q) := by rw [h_scd]; ring
      _ = ((sbar_p + z_q) * P₂ + (2 * q + 1)) * u_c +
          (w_p * (sbar_p + z_q) + p + q) := by rw [h_cgr_P, h_shift_det]
      _ = (sbar_p + z_q) * (P₂ * u_c + w_p) + u_c * (2 * q + 1) + p + q := by ring
      _ = (sbar_p + z_q) * (w_c * d) + u_c * (2 * q + 1) + p + q := by rw [← h_wcd]
  have h_det_w2z_cgr : (wbar_p + v_q) * (z_c * d) + p + q =
      (sbar_p + z_q) * (v_c * d) + r_c * (2 * q + 1) := by
    apply Nat.add_right_cancel (m := w_p * (sbar_p + z_q))
    calc ((wbar_p + v_q) * (z_c * d) + p + q) + w_p * (sbar_p + z_q)
        = (wbar_p + v_q) * (z_c * d) + (w_p * (sbar_p + z_q) + p + q) := by ring
      _ = (wbar_p + v_q) * (z_c * d) + s_p * (wbar_p + v_q) := by rw [← h_shift_det]
      _ = (wbar_p + v_q) * (z_c * d + s_p) := by ring
      _ = ((wbar_p + v_q) * P₃) * r_c := by rw [h_zcd_sp]; ring
      _ = ((sbar_p + z_q) * P₂ + (2 * q + 1)) * r_c := by rw [h_cgr_P]
      _ = (sbar_p + z_q) * (r_c * P₂) + r_c * (2 * q + 1) := by ring
      _ = (sbar_p + z_q) * (v_c * d + w_p) + r_c * (2 * q + 1) := by rw [← h_vcd_wp]
      _ = ((sbar_p + z_q) * (v_c * d) + r_c * (2 * q + 1)) + w_p * (sbar_p + z_q) := by ring
  -- 3. All 12 exact cross-determinants of Layer 1 (U₁°, U₂°, W₁°, W₂°) with global remainder vectors
  have h_det_u1o_wp : (w_a * b + Q₂) * s_p = (s_a * b + Q₃) * w_p + (t_a + 1) * p := by
    calc (w_a * b + Q₂) * s_p
        = (w_a * b) * s_p + Q₂ * s_p := by ring
      _ = ((s_a * b) * w_p + t_a * p) + (Q₃ * w_p + p) := by rw [h_det_u1z_wp, h_wp_Q]
      _ = (s_a * b + Q₃) * w_p + (t_a + 1) * p := by ring
  have h_det_u2o_wp : (wbar_a * b + Q₂) * s_p = (sbar_a * b + Q₃) * w_p + (tbar_a + 1) * p := by
    calc (wbar_a * b + Q₂) * s_p
        = (wbar_a * b) * s_p + Q₂ * s_p := by ring
      _ = ((sbar_a * b) * w_p + tbar_a * p) + (Q₃ * w_p + p) := by rw [h_det_u2z_wp, h_wp_Q]
      _ = (sbar_a * b + Q₃) * w_p + (tbar_a + 1) * p := by ring
  have h_det_w1o_wp : (w_c * d + P₂) * s_p = (s_c * d + P₃) * w_p + (u_c + 1) * q := by
    calc (w_c * d + P₂) * s_p
        = (w_c * d) * s_p + P₂ * s_p := by ring
      _ = ((s_c * d) * w_p + u_c * q) + (P₃ * w_p + q) := by rw [h_det_w1z_wp, h_wp_P]
      _ = (s_c * d + P₃) * w_p + (u_c + 1) * q := by ring
  have h_det_w2o_wp : (v_c * d + P₂) * s_p = (z_c * d + P₃) * w_p + (r_c + 1) * q := by
    calc (v_c * d + P₂) * s_p
        = (v_c * d) * s_p + P₂ * s_p := by ring
      _ = ((z_c * d) * w_p + r_c * q) + (P₃ * w_p + q) := by rw [h_det_w2z_wp, h_wp_P]
      _ = (z_c * d + P₃) * w_p + (r_c + 1) * q := by ring
  have h_det_u1o_wbp : (s_a * b + Q₃) * wbar_p = (w_a * b + Q₂) * sbar_p + (t_a + 2) * p := by
    calc (s_a * b + Q₃) * wbar_p
        = (s_a * b) * wbar_p + Q₃ * wbar_p := by ring
      _ = ((w_a * b) * sbar_p + (t_a + 1) * p) + (Q₂ * sbar_p + p) := by rw [h_det_u1z_wbp, h_wbp_Q]
      _ = (w_a * b + Q₂) * sbar_p + (t_a + 2) * p := by ring
  have h_det_u2o_wbp : (sbar_a * b + Q₃) * wbar_p = (wbar_a * b + Q₂) * sbar_p + tbar_a * p := by
    calc (sbar_a * b + Q₃) * wbar_p
        = (sbar_a * b) * wbar_p + Q₃ * wbar_p := by ring
      _ = ((wbar_a * b) * sbar_p + (tbar_a - 1) * p) + (Q₂ * sbar_p + p) := by
          rw [h_det_u2z_wbp, h_wbp_Q]
      _ = (wbar_a * b + Q₂) * sbar_p + (tbar_a - 1 + 1) * p := by ring
      _ = (wbar_a * b + Q₂) * sbar_p + tbar_a * p := by rw [htbar1]
  have h_det_w1o_vq : (s_c * d + P₃) * v_q = (w_c * d + P₂) * z_q + (u_c + 2) * q := by
    calc (s_c * d + P₃) * v_q
        = (s_c * d) * v_q + P₃ * v_q := by ring
      _ = ((w_c * d) * z_q + (u_c + 1) * q) + (P₂ * z_q + q) := by rw [h_det_w1z_vq, h_vq_P]
      _ = (w_c * d + P₂) * z_q + (u_c + 2) * q := by ring
  have h_det_w2o_vq : (z_c * d + P₃) * v_q = (v_c * d + P₂) * z_q + r_c * q := by
    calc (z_c * d + P₃) * v_q
        = (z_c * d) * v_q + P₃ * v_q := by ring
      _ = ((v_c * d) * z_q + (r_c - 1) * q) + (P₂ * z_q + q) := by rw [h_det_w2z_vq, h_vq_P]
      _ = (v_c * d + P₂) * z_q + (r_c - 1 + 1) * q := by ring
      _ = (v_c * d + P₂) * z_q + r_c * q := by rw [hr1]
  have h_det_u1o_cgr : (wbar_p + v_q) * (s_a * b + Q₃) =
      (sbar_p + z_q) * (w_a * b + Q₂) + (t_a + 1) * (2 * p - 1) + p + q := by
    calc (wbar_p + v_q) * (s_a * b + Q₃)
        = (wbar_p + v_q) * (s_a * b) + (wbar_p + v_q) * Q₃ := by ring
      _ = ((sbar_p + z_q) * (w_a * b) + t_a * (2 * p - 1) + p + q) +
          ((sbar_p + z_q) * Q₂ + (2 * p - 1)) := by rw [h_det_u1z_cgr, h_cgr_Q]
      _ = (sbar_p + z_q) * (w_a * b + Q₂) + (t_a + 1) * (2 * p - 1) + p + q := by ring
  have h_det_u2o_cgr : (wbar_p + v_q) * (sbar_a * b + Q₃) + p + q =
      (sbar_p + z_q) * (wbar_a * b + Q₂) + (tbar_a + 1) * (2 * p - 1) := by
    calc (wbar_p + v_q) * (sbar_a * b + Q₃) + p + q
        = ((wbar_p + v_q) * (sbar_a * b) + p + q) + (wbar_p + v_q) * Q₃ := by ring
      _ = ((sbar_p + z_q) * (wbar_a * b) + tbar_a * (2 * p - 1)) +
          ((sbar_p + z_q) * Q₂ + (2 * p - 1)) := by rw [h_det_u2z_cgr, h_cgr_Q]
      _ = (sbar_p + z_q) * (wbar_a * b + Q₂) + (tbar_a + 1) * (2 * p - 1) := by ring
  have h_det_w1o_cgr : (wbar_p + v_q) * (s_c * d + P₃) =
      (sbar_p + z_q) * (w_c * d + P₂) + (u_c + 1) * (2 * q + 1) + p + q := by
    calc (wbar_p + v_q) * (s_c * d + P₃)
        = (wbar_p + v_q) * (s_c * d) + (wbar_p + v_q) * P₃ := by ring
      _ = ((sbar_p + z_q) * (w_c * d) + u_c * (2 * q + 1) + p + q) +
          ((sbar_p + z_q) * P₂ + (2 * q + 1)) := by rw [h_det_w1z_cgr, h_cgr_P]
      _ = (sbar_p + z_q) * (w_c * d + P₂) + (u_c + 1) * (2 * q + 1) + p + q := by ring
  have h_det_w2o_cgr : (wbar_p + v_q) * (z_c * d + P₃) + p + q =
      (sbar_p + z_q) * (v_c * d + P₂) + (r_c + 1) * (2 * q + 1) := by
    calc (wbar_p + v_q) * (z_c * d + P₃) + p + q
        = ((wbar_p + v_q) * (z_c * d) + p + q) + (wbar_p + v_q) * P₃ := by ring
      _ = ((sbar_p + z_q) * (v_c * d) + r_c * (2 * q + 1)) +
          ((sbar_p + z_q) * P₂ + (2 * q + 1)) := by rw [h_det_w2z_cgr, h_cgr_P]
      _ = (sbar_p + z_q) * (v_c * d + P₂) + (r_c + 1) * (2 * q + 1) := by ring
  exact ⟨⟨⟨⟨h_cop_p_vq _ h_u1z_dvd, h_cop_p_vq _ h_u2z_dvd,
            h_cop_q_wbp _ h_w1z_dvd, h_cop_q_wbp _ h_w2z_dvd⟩,
           ⟨h_cop_p_cgr _ h_u1z_dvd, h_cop_p_cgr _ h_u2z_dvd,
            h_cop_q_cgr _ h_w1z_dvd, h_cop_q_cgr _ h_w2z_dvd⟩⟩,
          ⟨⟨h_cop_p_vq _ h_u1o_dvd, h_cop_p_vq _ h_u2o_dvd,
            h_cop_q_wbp _ h_w1o_dvd, h_cop_q_wbp _ h_w2o_dvd⟩,
           ⟨h_cop_p_cgr _ h_u1o_dvd, h_cop_p_cgr _ h_u2o_dvd,
            h_cop_q_cgr _ h_w1o_dvd, h_cop_q_cgr _ h_w2o_dvd⟩⟩⟩,
         ⟨⟨⟨⟨h_det_u1z_wp, h_det_u2z_wp⟩, ⟨h_det_w1z_wp, h_det_w2z_wp⟩⟩,
           ⟨⟨h_det_u1z_wbp, h_det_u2z_wbp⟩, ⟨h_det_w1z_vq, h_det_w2z_vq⟩⟩⟩,
          ⟨⟨h_det_u1z_cgr, h_det_u2z_cgr⟩, ⟨h_det_w1z_cgr, h_det_w2z_cgr⟩⟩⟩,
         ⟨⟨⟨⟨h_det_u1o_wp, h_det_u2o_wp⟩, ⟨h_det_w1o_wp, h_det_w2o_wp⟩⟩,
           ⟨⟨h_det_u1o_wbp, h_det_u2o_wbp⟩, ⟨h_det_w1o_vq, h_det_w2o_vq⟩⟩⟩,
          ⟨⟨h_det_u1o_cgr, h_det_u2o_cgr⟩, ⟨h_det_w1o_cgr, h_det_w2o_cgr⟩⟩⟩⟩

/-- **Three-Layer Universal Lattice and Midpoint Cross-Determinants Theorem (Theorem 293)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`L(u, v) = (Q₂ * u + P₂ * v, Q₃ * u + P₃ * v)` and `M = L(b, d)`:
1. **Universal Lattice Cross-Determinants of Layer 1 (`U₁°, U₂°, W₁°, W₂°`) and Layer 2 (`U₁, U₂, W₁, W₂`) with Any `L(u, v)`**:
   - `∀ u v : ℕ, (s_a * b + Q₃) * (Q₂ * u + P₂ * v) + v = (w_a * b + Q₂) * (Q₃ * u + P₃ * v) + p * u + b * q_a * v`,
   - `∀ u v : ℕ, (wbar_a * b + Q₂) * (Q₃ * u + P₃ * v) = (sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + p * u + b * (q_a + 1) * v + v`,
   - `∀ u v : ℕ, (s_c * d + P₃) * (Q₂ * u + P₂ * v) = (w_c * d + P₂) * (Q₃ * u + P₃ * v) + d * p_c * u + q * v + u`,
   - `∀ u v : ℕ, (v_c * d + P₂) * (Q₃ * u + P₃ * v) + u = (z_c * d + P₃) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v`,
   - `∀ u v : ℕ, (2 * s_a * b + Q₃) * (Q₂ * u + P₂ * v) + v = (2 * w_a * b + Q₂) * (Q₃ * u + P₃ * v) + 2 * p * u + 2 * b * q_a * v`,
   - `∀ u v : ℕ, (2 * wbar_a * b + Q₂) * (Q₃ * u + P₃ * v) = (2 * sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + 2 * p * u + 2 * b * (q_a + 1) * v + v`,
   - `∀ u v : ℕ, (2 * s_c * d + P₃) * (Q₂ * u + P₂ * v) = (2 * w_c * d + P₂) * (Q₃ * u + P₃ * v) + 2 * d * p_c * u + 2 * q * v + u`,
   - `∀ u v : ℕ, (2 * v_c * d + P₂) * (Q₃ * u + P₃ * v) + u = (2 * z_c * d + P₃) * (Q₂ * u + P₂ * v) + 2 * d * k_c * u + 2 * q * v`.
2. **All 8 Quotient-Product and Remainder Midpoint Cross-Determinants of Layer 0 (`U₁⁰, U₂⁰, W₁⁰, W₂⁰`) with `M = L(b, d)`**:
   - `(s_a * b) * (Q₂ * b + P₂ * d) = (w_a * b) * (Q₃ * b + P₃ * d) + b * p + b * d * q_a` and `(s_a * b) * (Q₂ * b + P₂ * d) + d * t_a = (w_a * b) * (Q₃ * b + P₃ * d) + (b * p + d * q)`,
   - `(wbar_a * b) * (Q₃ * b + P₃ * d) = (sbar_a * b) * (Q₂ * b + P₂ * d) + b * p + b * d * (q_a + 1)` and `(wbar_a * b) * (Q₃ * b + P₃ * d) = (sbar_a * b) * (Q₂ * b + P₂ * d) + (b * p + d * q) + d * tbar_a`,
   - `(s_c * d) * (Q₂ * b + P₂ * d) = (w_c * d) * (Q₃ * b + P₃ * d) + d * q + b * d * p_c` and `(s_c * d) * (Q₂ * b + P₂ * d) = (w_c * d) * (Q₃ * b + P₃ * d) + (b * p + d * q) + b * u_c`,
   - `(v_c * d) * (Q₃ * b + P₃ * d) = (z_c * d) * (Q₂ * b + P₂ * d) + d * q + b * d * k_c` and `(v_c * d) * (Q₃ * b + P₃ * d) + b * r_c = (z_c * d) * (Q₂ * b + P₂ * d) + (b * p + d * q)`.
3. **All 8 Quotient-Product and Remainder Midpoint Cross-Determinants of Layer 1 (`U₁°, U₂°, W₁°, W₂°`) with `M = L(b, d)`**:
   - `(s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d = (w_a * b + Q₂) * (Q₃ * b + P₃ * d) + b * p + b * d * q_a` and `(s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d * (t_a + 1) = (w_a * b + Q₂) * (Q₃ * b + P₃ * d) + (b * p + d * q)`,
   - `(wbar_a * b + Q₂) * (Q₃ * b + P₃ * d) = (sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + b * p + b * d * (q_a + 1) + d` and `(wbar_a * b + Q₂) * (Q₃ * b + P₃ * d) = (sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + (b * p + d * q) + d * (tbar_a + 1)`,
   - `(s_c * d + P₃) * (Q₂ * b + P₂ * d) = (w_c * d + P₂) * (Q₃ * b + P₃ * d) + d * q + b * d * p_c + b` and `(s_c * d + P₃) * (Q₂ * b + P₂ * d) = (w_c * d + P₂) * (Q₃ * b + P₃ * d) + (b * p + d * q) + b * (u_c + 1)`,
   - `(v_c * d + P₂) * (Q₃ * b + P₃ * d) + b = (z_c * d + P₃) * (Q₂ * b + P₂ * d) + d * q + b * d * k_c` and `(v_c * d + P₂) * (Q₃ * b + P₃ * d) + b * (r_c + 1) = (z_c * d + P₃) * (Q₂ * b + P₂ * d) + (b * p + d * q)`. -/
theorem three_layer_universal_lattice_and_midpoint_cross_determinants_of_lt_Q₃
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
    -- 1. Universal lattice cross-determinants of Layer 1 and Layer 2 with any L(u, v)
    ((((∀ u v : ℕ,
          (s_a * b + Q₃) * (Q₂ * u + P₂ * v) + v =
            (w_a * b + Q₂) * (Q₃ * u + P₃ * v) + p * u + b * q_a * v) ∧
        (∀ u v : ℕ,
          (wbar_a * b + Q₂) * (Q₃ * u + P₃ * v) =
            (sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + p * u + b * (q_a + 1) * v + v)) ∧
       ((∀ u v : ℕ,
          (s_c * d + P₃) * (Q₂ * u + P₂ * v) =
            (w_c * d + P₂) * (Q₃ * u + P₃ * v) + d * p_c * u + q * v + u) ∧
        (∀ u v : ℕ,
          (v_c * d + P₂) * (Q₃ * u + P₃ * v) + u =
            (z_c * d + P₃) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v))) ∧
      (((∀ u v : ℕ,
          (2 * s_a * b + Q₃) * (Q₂ * u + P₂ * v) + v =
            (2 * w_a * b + Q₂) * (Q₃ * u + P₃ * v) + 2 * p * u + 2 * b * q_a * v) ∧
        (∀ u v : ℕ,
          (2 * wbar_a * b + Q₂) * (Q₃ * u + P₃ * v) =
            (2 * sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + 2 * p * u + 2 * b * (q_a + 1) * v + v)) ∧
       ((∀ u v : ℕ,
          (2 * s_c * d + P₃) * (Q₂ * u + P₂ * v) =
            (2 * w_c * d + P₂) * (Q₃ * u + P₃ * v) + 2 * d * p_c * u + 2 * q * v + u) ∧
        (∀ u v : ℕ,
          (2 * v_c * d + P₂) * (Q₃ * u + P₃ * v) + u =
            (2 * z_c * d + P₃) * (Q₂ * u + P₂ * v) + 2 * d * k_c * u + 2 * q * v)))) ∧
    -- 2. All 8 quotient-product and remainder midpoint cross-determinants of Layer 0 with M = L(b, d)
    (((((s_a * b) * (Q₂ * b + P₂ * d) = (w_a * b) * (Q₃ * b + P₃ * d) + b * p + b * d * q_a ∧
        (s_a * b) * (Q₂ * b + P₂ * d) + d * t_a = (w_a * b) * (Q₃ * b + P₃ * d) + (b * p + d * q)) ∧
       ((wbar_a * b) * (Q₃ * b + P₃ * d) =
          (sbar_a * b) * (Q₂ * b + P₂ * d) + b * p + b * d * (q_a + 1) ∧
        (wbar_a * b) * (Q₃ * b + P₃ * d) =
          (sbar_a * b) * (Q₂ * b + P₂ * d) + (b * p + d * q) + d * tbar_a)) ∧
      (((s_c * d) * (Q₂ * b + P₂ * d) = (w_c * d) * (Q₃ * b + P₃ * d) + d * q + b * d * p_c ∧
        (s_c * d) * (Q₂ * b + P₂ * d) =
          (w_c * d) * (Q₃ * b + P₃ * d) + (b * p + d * q) + b * u_c) ∧
       ((v_c * d) * (Q₃ * b + P₃ * d) = (z_c * d) * (Q₂ * b + P₂ * d) + d * q + b * d * k_c ∧
        (v_c * d) * (Q₃ * b + P₃ * d) + b * r_c =
          (z_c * d) * (Q₂ * b + P₂ * d) + (b * p + d * q))))) ∧
    -- 3. All 8 quotient-product and remainder midpoint cross-determinants of Layer 1 with M = L(b, d)
    (((((s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d =
          (w_a * b + Q₂) * (Q₃ * b + P₃ * d) + b * p + b * d * q_a ∧
        (s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d * (t_a + 1) =
          (w_a * b + Q₂) * (Q₃ * b + P₃ * d) + (b * p + d * q)) ∧
       ((wbar_a * b + Q₂) * (Q₃ * b + P₃ * d) =
          (sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + b * p + b * d * (q_a + 1) + d ∧
        (wbar_a * b + Q₂) * (Q₃ * b + P₃ * d) =
          (sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + (b * p + d * q) + d * (tbar_a + 1))) ∧
      (((s_c * d + P₃) * (Q₂ * b + P₂ * d) =
          (w_c * d + P₂) * (Q₃ * b + P₃ * d) + d * q + b * d * p_c + b ∧
        (s_c * d + P₃) * (Q₂ * b + P₂ * d) =
          (w_c * d + P₂) * (Q₃ * b + P₃ * d) + (b * p + d * q) + b * (u_c + 1)) ∧
       ((v_c * d + P₂) * (Q₃ * b + P₃ * d) + b =
          (z_c * d + P₃) * (Q₂ * b + P₂ * d) + d * q + b * d * k_c ∧
        (v_c * d + P₂) * (Q₃ * b + P₃ * d) + b * (r_c + 1) =
          (z_c * d + P₃) * (Q₂ * b + P₂ * d) + (b * p + d * q))))) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have h_285 := unshifted_cofactor_vectors_cross_determinants_and_midpoint_relations_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1z_lat : ∀ u v : ℕ,
      (s_a * b) * (Q₂ * u + P₂ * v) = (w_a * b) * (Q₃ * u + P₃ * v) + p * u + b * q_a * v :=
    h_285.1.1.1.2.2
  have h_u2z_lat : ∀ u v : ℕ,
      (wbar_a * b) * (Q₃ * u + P₃ * v) =
        (sbar_a * b) * (Q₂ * u + P₂ * v) + p * u + b * (q_a + 1) * v :=
    h_285.1.1.2.2.2
  have h_w1z_lat : ∀ u v : ℕ,
      (s_c * d) * (Q₂ * u + P₂ * v) = (w_c * d) * (Q₃ * u + P₃ * v) + d * p_c * u + q * v :=
    h_285.1.2.1.2.2
  have h_w2z_lat : ∀ u v : ℕ,
      (v_c * d) * (Q₃ * u + P₃ * v) = (z_c * d) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v :=
    h_285.1.2.2.2.2
  clear h_285
  have h_pr := primal_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac
  have h_ta_add : b * q_a + t_a = q := Nat.add_sub_of_le h_pr.1.1.1
  clear h_pr
  have h_du := floor_divisor_cofactor_coord_bridge_and_dvd_criteria_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hd_pos hq_fac
  have h_uc_add : p + u_c = d * p_c := Nat.add_sub_of_le h_du.2.1.1.1
  clear h_du
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_add : q + tbar_a = b * (q_a + 1) := h_jd.1.1.2.2.2
  have h_rc_add : d * k_c + r_c = p := h_jd.1.2.2.2.2
  clear h_jd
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
  -- 1. Universal lattice cross-determinants of Layer 1 and Layer 2 with any L(u, v)
  have h_u1o_lat : ∀ u v : ℕ,
      (s_a * b + Q₃) * (Q₂ * u + P₂ * v) + v =
        (w_a * b + Q₂) * (Q₃ * u + P₃ * v) + p * u + b * q_a * v := by
    intro u v
    calc (s_a * b + Q₃) * (Q₂ * u + P₂ * v) + v
        = (s_a * b) * (Q₂ * u + P₂ * v) + ((Q₂ * u + P₂ * v) * Q₃ + v) := by ring
      _ = ((w_a * b) * (Q₃ * u + P₃ * v) + p * u + b * q_a * v) +
          (Q₃ * u + P₃ * v) * Q₂ := by rw [h_u1z_lat u v, ← h_sl2_Q u v]
      _ = (w_a * b + Q₂) * (Q₃ * u + P₃ * v) + p * u + b * q_a * v := by ring
  have h_u2o_lat : ∀ u v : ℕ,
      (wbar_a * b + Q₂) * (Q₃ * u + P₃ * v) =
        (sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + p * u + b * (q_a + 1) * v + v := by
    intro u v
    calc (wbar_a * b + Q₂) * (Q₃ * u + P₃ * v)
        = (wbar_a * b) * (Q₃ * u + P₃ * v) + (Q₃ * u + P₃ * v) * Q₂ := by ring
      _ = ((sbar_a * b) * (Q₂ * u + P₂ * v) + p * u + b * (q_a + 1) * v) +
          ((Q₂ * u + P₂ * v) * Q₃ + v) := by rw [h_u2z_lat u v, h_sl2_Q u v]
      _ = (sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + p * u + b * (q_a + 1) * v + v := by ring
  have h_w1o_lat : ∀ u v : ℕ,
      (s_c * d + P₃) * (Q₂ * u + P₂ * v) =
        (w_c * d + P₂) * (Q₃ * u + P₃ * v) + d * p_c * u + q * v + u := by
    intro u v
    calc (s_c * d + P₃) * (Q₂ * u + P₂ * v)
        = (s_c * d) * (Q₂ * u + P₂ * v) + (Q₂ * u + P₂ * v) * P₃ := by ring
      _ = ((w_c * d) * (Q₃ * u + P₃ * v) + d * p_c * u + q * v) +
          ((Q₃ * u + P₃ * v) * P₂ + u) := by rw [h_w1z_lat u v, ← h_sl2_P u v]
      _ = (w_c * d + P₂) * (Q₃ * u + P₃ * v) + d * p_c * u + q * v + u := by ring
  have h_w2o_lat : ∀ u v : ℕ,
      (v_c * d + P₂) * (Q₃ * u + P₃ * v) + u =
        (z_c * d + P₃) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v := by
    intro u v
    calc (v_c * d + P₂) * (Q₃ * u + P₃ * v) + u
        = (v_c * d) * (Q₃ * u + P₃ * v) + ((Q₃ * u + P₃ * v) * P₂ + u) := by ring
      _ = ((z_c * d) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v) +
          (Q₂ * u + P₂ * v) * P₃ := by rw [h_w2z_lat u v, h_sl2_P u v]
      _ = (z_c * d + P₃) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v := by ring
  have h_u1_lat : ∀ u v : ℕ,
      (2 * s_a * b + Q₃) * (Q₂ * u + P₂ * v) + v =
        (2 * w_a * b + Q₂) * (Q₃ * u + P₃ * v) + 2 * p * u + 2 * b * q_a * v := by
    intro u v
    calc (2 * s_a * b + Q₃) * (Q₂ * u + P₂ * v) + v
        = (s_a * b) * (Q₂ * u + P₂ * v) + ((s_a * b + Q₃) * (Q₂ * u + P₂ * v) + v) := by ring
      _ = ((w_a * b) * (Q₃ * u + P₃ * v) + p * u + b * q_a * v) +
          ((w_a * b + Q₂) * (Q₃ * u + P₃ * v) + p * u + b * q_a * v) := by
          rw [h_u1z_lat u v, h_u1o_lat u v]
      _ = (2 * w_a * b + Q₂) * (Q₃ * u + P₃ * v) + 2 * p * u + 2 * b * q_a * v := by ring
  have h_u2_lat : ∀ u v : ℕ,
      (2 * wbar_a * b + Q₂) * (Q₃ * u + P₃ * v) =
        (2 * sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + 2 * p * u + 2 * b * (q_a + 1) * v + v := by
    intro u v
    calc (2 * wbar_a * b + Q₂) * (Q₃ * u + P₃ * v)
        = (wbar_a * b) * (Q₃ * u + P₃ * v) + (wbar_a * b + Q₂) * (Q₃ * u + P₃ * v) := by ring
      _ = ((sbar_a * b) * (Q₂ * u + P₂ * v) + p * u + b * (q_a + 1) * v) +
          ((sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + p * u + b * (q_a + 1) * v + v) := by
          rw [h_u2z_lat u v, h_u2o_lat u v]
      _ = (2 * sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + 2 * p * u + 2 * b * (q_a + 1) * v + v := by ring
  have h_w1_lat : ∀ u v : ℕ,
      (2 * s_c * d + P₃) * (Q₂ * u + P₂ * v) =
        (2 * w_c * d + P₂) * (Q₃ * u + P₃ * v) + 2 * d * p_c * u + 2 * q * v + u := by
    intro u v
    calc (2 * s_c * d + P₃) * (Q₂ * u + P₂ * v)
        = (s_c * d) * (Q₂ * u + P₂ * v) + (s_c * d + P₃) * (Q₂ * u + P₂ * v) := by ring
      _ = ((w_c * d) * (Q₃ * u + P₃ * v) + d * p_c * u + q * v) +
          ((w_c * d + P₂) * (Q₃ * u + P₃ * v) + d * p_c * u + q * v + u) := by
          rw [h_w1z_lat u v, h_w1o_lat u v]
      _ = (2 * w_c * d + P₂) * (Q₃ * u + P₃ * v) + 2 * d * p_c * u + 2 * q * v + u := by ring
  have h_w2_lat : ∀ u v : ℕ,
      (2 * v_c * d + P₂) * (Q₃ * u + P₃ * v) + u =
        (2 * z_c * d + P₃) * (Q₂ * u + P₂ * v) + 2 * d * k_c * u + 2 * q * v := by
    intro u v
    calc (2 * v_c * d + P₂) * (Q₃ * u + P₃ * v) + u
        = (v_c * d) * (Q₃ * u + P₃ * v) + ((v_c * d + P₂) * (Q₃ * u + P₃ * v) + u) := by ring
      _ = ((z_c * d) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v) +
          ((z_c * d + P₃) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v) := by
          rw [h_w2z_lat u v, h_w2o_lat u v]
      _ = (2 * z_c * d + P₃) * (Q₂ * u + P₂ * v) + 2 * d * k_c * u + 2 * q * v := by ring
  -- 2. All 8 quotient-product and remainder midpoint cross-determinants of Layer 0 with M = L(b, d)
  have h_u1z_M_qp : (s_a * b) * (Q₂ * b + P₂ * d) =
      (w_a * b) * (Q₃ * b + P₃ * d) + b * p + b * d * q_a := by
    calc (s_a * b) * (Q₂ * b + P₂ * d)
        = (w_a * b) * (Q₃ * b + P₃ * d) + p * b + b * q_a * d := h_u1z_lat b d
      _ = (w_a * b) * (Q₃ * b + P₃ * d) + b * p + b * d * q_a := by ring
  have h_u1z_M_rem : (s_a * b) * (Q₂ * b + P₂ * d) + d * t_a =
      (w_a * b) * (Q₃ * b + P₃ * d) + (b * p + d * q) := by
    calc (s_a * b) * (Q₂ * b + P₂ * d) + d * t_a
        = (w_a * b) * (Q₃ * b + P₃ * d) + (b * p + d * (b * q_a + t_a)) := by
          rw [h_u1z_M_qp]; ring
      _ = (w_a * b) * (Q₃ * b + P₃ * d) + (b * p + d * q) := by rw [h_ta_add]
  have h_u2z_M_qp : (wbar_a * b) * (Q₃ * b + P₃ * d) =
      (sbar_a * b) * (Q₂ * b + P₂ * d) + b * p + b * d * (q_a + 1) := by
    calc (wbar_a * b) * (Q₃ * b + P₃ * d)
        = (sbar_a * b) * (Q₂ * b + P₂ * d) + p * b + b * (q_a + 1) * d := h_u2z_lat b d
      _ = (sbar_a * b) * (Q₂ * b + P₂ * d) + b * p + b * d * (q_a + 1) := by ring
  have h_u2z_M_rem : (wbar_a * b) * (Q₃ * b + P₃ * d) =
      (sbar_a * b) * (Q₂ * b + P₂ * d) + (b * p + d * q) + d * tbar_a := by
    calc (wbar_a * b) * (Q₃ * b + P₃ * d)
        = (sbar_a * b) * (Q₂ * b + P₂ * d) + b * p + d * (b * (q_a + 1)) := by
          rw [h_u2z_M_qp]; ring
      _ = (sbar_a * b) * (Q₂ * b + P₂ * d) + b * p + d * (q + tbar_a) := by rw [← h_tbar_add]
      _ = (sbar_a * b) * (Q₂ * b + P₂ * d) + (b * p + d * q) + d * tbar_a := by ring
  have h_w1z_M_qp : (s_c * d) * (Q₂ * b + P₂ * d) =
      (w_c * d) * (Q₃ * b + P₃ * d) + d * q + b * d * p_c := by
    calc (s_c * d) * (Q₂ * b + P₂ * d)
        = (w_c * d) * (Q₃ * b + P₃ * d) + d * p_c * b + q * d := h_w1z_lat b d
      _ = (w_c * d) * (Q₃ * b + P₃ * d) + d * q + b * d * p_c := by ring
  have h_w1z_M_rem : (s_c * d) * (Q₂ * b + P₂ * d) =
      (w_c * d) * (Q₃ * b + P₃ * d) + (b * p + d * q) + b * u_c := by
    calc (s_c * d) * (Q₂ * b + P₂ * d)
        = (w_c * d) * (Q₃ * b + P₃ * d) + d * q + b * (d * p_c) := by rw [h_w1z_M_qp]; ring
      _ = (w_c * d) * (Q₃ * b + P₃ * d) + d * q + b * (p + u_c) := by rw [← h_uc_add]
      _ = (w_c * d) * (Q₃ * b + P₃ * d) + (b * p + d * q) + b * u_c := by ring
  have h_w2z_M_qp : (v_c * d) * (Q₃ * b + P₃ * d) =
      (z_c * d) * (Q₂ * b + P₂ * d) + d * q + b * d * k_c := by
    calc (v_c * d) * (Q₃ * b + P₃ * d)
        = (z_c * d) * (Q₂ * b + P₂ * d) + d * k_c * b + q * d := h_w2z_lat b d
      _ = (z_c * d) * (Q₂ * b + P₂ * d) + d * q + b * d * k_c := by ring
  have h_w2z_M_rem : (v_c * d) * (Q₃ * b + P₃ * d) + b * r_c =
      (z_c * d) * (Q₂ * b + P₂ * d) + (b * p + d * q) := by
    calc (v_c * d) * (Q₃ * b + P₃ * d) + b * r_c
        = (z_c * d) * (Q₂ * b + P₂ * d) + (b * (d * k_c + r_c) + d * q) := by
          rw [h_w2z_M_qp]; ring
      _ = (z_c * d) * (Q₂ * b + P₂ * d) + (b * p + d * q) := by rw [h_rc_add]
  -- 3. All 8 quotient-product and remainder midpoint cross-determinants of Layer 1 with M = L(b, d)
  have h_u1o_M_qp : (s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d =
      (w_a * b + Q₂) * (Q₃ * b + P₃ * d) + b * p + b * d * q_a := by
    calc (s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d
        = (w_a * b + Q₂) * (Q₃ * b + P₃ * d) + p * b + b * q_a * d := h_u1o_lat b d
      _ = (w_a * b + Q₂) * (Q₃ * b + P₃ * d) + b * p + b * d * q_a := by ring
  have h_u1o_M_rem : (s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d * (t_a + 1) =
      (w_a * b + Q₂) * (Q₃ * b + P₃ * d) + (b * p + d * q) := by
    calc (s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d * (t_a + 1)
        = ((s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d) + d * t_a := by ring
      _ = ((w_a * b + Q₂) * (Q₃ * b + P₃ * d) + b * p + b * d * q_a) + d * t_a := by
          rw [h_u1o_M_qp]
      _ = (w_a * b + Q₂) * (Q₃ * b + P₃ * d) + (b * p + d * (b * q_a + t_a)) := by ring
      _ = (w_a * b + Q₂) * (Q₃ * b + P₃ * d) + (b * p + d * q) := by rw [h_ta_add]
  have h_u2o_M_qp : (wbar_a * b + Q₂) * (Q₃ * b + P₃ * d) =
      (sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + b * p + b * d * (q_a + 1) + d := by
    calc (wbar_a * b + Q₂) * (Q₃ * b + P₃ * d)
        = (sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + p * b + b * (q_a + 1) * d + d := h_u2o_lat b d
      _ = (sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + b * p + b * d * (q_a + 1) + d := by ring
  have h_u2o_M_rem : (wbar_a * b + Q₂) * (Q₃ * b + P₃ * d) =
      (sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + (b * p + d * q) + d * (tbar_a + 1) := by
    calc (wbar_a * b + Q₂) * (Q₃ * b + P₃ * d)
        = (sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + b * p + d * (b * (q_a + 1)) + d := by
          rw [h_u2o_M_qp]; ring
      _ = (sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + b * p + d * (q + tbar_a) + d := by
          rw [← h_tbar_add]
      _ = (sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + (b * p + d * q) + d * (tbar_a + 1) := by ring
  have h_w1o_M_qp : (s_c * d + P₃) * (Q₂ * b + P₂ * d) =
      (w_c * d + P₂) * (Q₃ * b + P₃ * d) + d * q + b * d * p_c + b := by
    calc (s_c * d + P₃) * (Q₂ * b + P₂ * d)
        = (w_c * d + P₂) * (Q₃ * b + P₃ * d) + d * p_c * b + q * d + b := h_w1o_lat b d
      _ = (w_c * d + P₂) * (Q₃ * b + P₃ * d) + d * q + b * d * p_c + b := by ring
  have h_w1o_M_rem : (s_c * d + P₃) * (Q₂ * b + P₂ * d) =
      (w_c * d + P₂) * (Q₃ * b + P₃ * d) + (b * p + d * q) + b * (u_c + 1) := by
    calc (s_c * d + P₃) * (Q₂ * b + P₂ * d)
        = (w_c * d + P₂) * (Q₃ * b + P₃ * d) + d * q + b * (d * p_c) + b := by
          rw [h_w1o_M_qp]; ring
      _ = (w_c * d + P₂) * (Q₃ * b + P₃ * d) + d * q + b * (p + u_c) + b := by rw [← h_uc_add]
      _ = (w_c * d + P₂) * (Q₃ * b + P₃ * d) + (b * p + d * q) + b * (u_c + 1) := by ring
  have h_w2o_M_qp : (v_c * d + P₂) * (Q₃ * b + P₃ * d) + b =
      (z_c * d + P₃) * (Q₂ * b + P₂ * d) + d * q + b * d * k_c := by
    calc (v_c * d + P₂) * (Q₃ * b + P₃ * d) + b
        = (z_c * d + P₃) * (Q₂ * b + P₂ * d) + d * k_c * b + q * d := h_w2o_lat b d
      _ = (z_c * d + P₃) * (Q₂ * b + P₂ * d) + d * q + b * d * k_c := by ring
  have h_w2o_M_rem : (v_c * d + P₂) * (Q₃ * b + P₃ * d) + b * (r_c + 1) =
      (z_c * d + P₃) * (Q₂ * b + P₂ * d) + (b * p + d * q) := by
    calc (v_c * d + P₂) * (Q₃ * b + P₃ * d) + b * (r_c + 1)
        = ((v_c * d + P₂) * (Q₃ * b + P₃ * d) + b) + b * r_c := by ring
      _ = ((z_c * d + P₃) * (Q₂ * b + P₂ * d) + d * q + b * d * k_c) + b * r_c := by
          rw [h_w2o_M_qp]
      _ = (z_c * d + P₃) * (Q₂ * b + P₂ * d) + (b * (d * k_c + r_c) + d * q) := by ring
      _ = (z_c * d + P₃) * (Q₂ * b + P₂ * d) + (b * p + d * q) := by rw [h_rc_add]
  exact ⟨⟨⟨⟨h_u1o_lat, h_u2o_lat⟩, ⟨h_w1o_lat, h_w2o_lat⟩⟩,
          ⟨⟨h_u1_lat, h_u2_lat⟩, ⟨h_w1_lat, h_w2_lat⟩⟩⟩,
         ⟨⟨⟨h_u1z_M_qp, h_u1z_M_rem⟩, ⟨h_u2z_M_qp, h_u2z_M_rem⟩⟩,
          ⟨⟨h_w1z_M_qp, h_w1z_M_rem⟩, ⟨h_w2z_M_qp, h_w2z_M_rem⟩⟩⟩,
         ⟨⟨⟨h_u1o_M_qp, h_u1o_M_rem⟩, ⟨h_u2o_M_qp, h_u2o_M_rem⟩⟩,
          ⟨⟨h_w1o_M_qp, h_w1o_M_rem⟩, ⟨h_w2o_M_qp, h_w2o_M_rem⟩⟩⟩⟩

/-- **Three-Layer Edge-Sum Cross-Determinants and Midpoint GCD Absorption/Coprimality Theorem (Theorem 294)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`L(u, v) = (Q₂ * u + P₂ * v, Q₃ * u + P₃ * v)` and `M = L(b, d)`:
1. **All 12 Exact Midpoint Joint GCD Absorption and Coprimality Laws across Layers 0, 1, and 2**:
   - Layer 0 (`U₁⁰, U₂⁰, W₁⁰, W₂⁰`) absorbs `gcd(M) = gcd(b, d)`:
     `gcd(gcd(Uᵢ⁰), gcd(M)) = gcd(b, d)` and `gcd(gcd(Wⱼ⁰), gcd(M)) = gcd(b, d)` for `i, j ∈ {1, 2}`,
   - Layer 1 (`U₁°, U₂°, W₁°, W₂°`) and Layer 2 (`U₁, U₂, W₁, W₂`) are unconditionally coprime to `M`:
     `Coprime(gcd(Uᵢ°), gcd(M))`, `Coprime(gcd(Wⱼ°), gcd(M))`, `Coprime(gcd(Uᵢ), gcd(M))`, `Coprime(gcd(Wⱼ), gcd(M))`.
2. **All 12 Universal Same-Domain Edge-Sum Cross-Determinants with `L(T, d)` and `L(b, R)` across Layers 0, 1, and 2**:
   - For any `T : ℕ`: exact cross-determinants of `U₁⁰, U₂⁰, U₁°, U₂°, U₁, U₂` with `L(T, d)`,
   - For any `R : ℕ`: exact cross-determinants of `W₁⁰, W₂⁰, W₁°, W₂°, W₁, W₂` with `L(b, R)`.
3. **All 12 Universal Cross-Domain Edge-Sum Cross-Determinants with `L(b, R)` and `L(T, d)` across Layers 0, 1, and 2**:
   - For any `R : ℕ`: exact cross-determinants of `U₁⁰, U₂⁰, U₁°, U₂°, U₁, U₂` with `L(b, R)`,
   - For any `T : ℕ`: exact cross-determinants of `W₁⁰, W₂⁰, W₁°, W₂°, W₁, W₂` with `L(T, d)`. -/
theorem three_layer_edge_sum_cross_determinants_and_midpoint_gcds_of_lt_Q₃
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
    -- 1. All 12 exact midpoint joint GCD absorption and coprimality laws across Layers 0, 1, and 2
    ((((Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) =
          Nat.gcd b d ∧
        Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) =
          Nat.gcd b d) ∧
       (Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) =
          Nat.gcd b d ∧
        Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) =
          Nat.gcd b d)) ∧
      ((Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) ∧
        Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d))) ∧
       (Nat.Coprime (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) ∧
        Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d))))) ∧
     ((Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
         (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) ∧
       Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
         (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d))) ∧
      (Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
         (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) ∧
       Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
         (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d))))) ∧
    -- 2. All 12 universal same-domain edge-sum cross-determinants with L(T, d) and L(b, R)
    (((((∀ T : ℕ,
          (s_a * b) * (Q₂ * T + P₂ * d) =
            (w_a * b) * (Q₃ * T + P₃ * d) + p * T + b * d * q_a) ∧
        (∀ T : ℕ,
          (wbar_a * b) * (Q₃ * T + P₃ * d) =
            (sbar_a * b) * (Q₂ * T + P₂ * d) + p * T + b * d * (q_a + 1))) ∧
       ((∀ R : ℕ,
          (s_c * d) * (Q₂ * b + P₂ * R) =
            (w_c * d) * (Q₃ * b + P₃ * R) + b * d * p_c + q * R) ∧
        (∀ R : ℕ,
          (v_c * d) * (Q₃ * b + P₃ * R) =
            (z_c * d) * (Q₂ * b + P₂ * R) + b * d * k_c + q * R))) ∧
      (((∀ T : ℕ,
          (s_a * b + Q₃) * (Q₂ * T + P₂ * d) + d =
            (w_a * b + Q₂) * (Q₃ * T + P₃ * d) + p * T + b * d * q_a) ∧
        (∀ T : ℕ,
          (wbar_a * b + Q₂) * (Q₃ * T + P₃ * d) =
            (sbar_a * b + Q₃) * (Q₂ * T + P₂ * d) + p * T + b * d * (q_a + 1) + d)) ∧
       ((∀ R : ℕ,
          (s_c * d + P₃) * (Q₂ * b + P₂ * R) =
            (w_c * d + P₂) * (Q₃ * b + P₃ * R) + b * d * p_c + q * R + b) ∧
        (∀ R : ℕ,
          (v_c * d + P₂) * (Q₃ * b + P₃ * R) + b =
            (z_c * d + P₃) * (Q₂ * b + P₂ * R) + b * d * k_c + q * R)))) ∧
     (((∀ T : ℕ,
         (2 * s_a * b + Q₃) * (Q₂ * T + P₂ * d) + d =
           (2 * w_a * b + Q₂) * (Q₃ * T + P₃ * d) + 2 * p * T + 2 * b * d * q_a) ∧
       (∀ T : ℕ,
         (2 * wbar_a * b + Q₂) * (Q₃ * T + P₃ * d) =
           (2 * sbar_a * b + Q₃) * (Q₂ * T + P₂ * d) + 2 * p * T + 2 * b * d * (q_a + 1) + d)) ∧
      ((∀ R : ℕ,
         (2 * s_c * d + P₃) * (Q₂ * b + P₂ * R) =
           (2 * w_c * d + P₂) * (Q₃ * b + P₃ * R) + 2 * b * d * p_c + 2 * q * R + b) ∧
       (∀ R : ℕ,
         (2 * v_c * d + P₂) * (Q₃ * b + P₃ * R) + b =
           (2 * z_c * d + P₃) * (Q₂ * b + P₂ * R) + 2 * b * d * k_c + 2 * q * R)))) ∧
    -- 3. All 12 universal cross-domain edge-sum cross-determinants with L(b, R) and L(T, d)
    (((((∀ R : ℕ,
          (s_a * b) * (Q₂ * b + P₂ * R) =
            (w_a * b) * (Q₃ * b + P₃ * R) + b * p + b * q_a * R) ∧
        (∀ R : ℕ,
          (wbar_a * b) * (Q₃ * b + P₃ * R) =
            (sbar_a * b) * (Q₂ * b + P₂ * R) + b * p + b * (q_a + 1) * R)) ∧
       ((∀ T : ℕ,
          (s_c * d) * (Q₂ * T + P₂ * d) =
            (w_c * d) * (Q₃ * T + P₃ * d) + d * p_c * T + d * q) ∧
        (∀ T : ℕ,
          (v_c * d) * (Q₃ * T + P₃ * d) =
            (z_c * d) * (Q₂ * T + P₂ * d) + d * k_c * T + d * q))) ∧
      (((∀ R : ℕ,
          (s_a * b + Q₃) * (Q₂ * b + P₂ * R) + R =
            (w_a * b + Q₂) * (Q₃ * b + P₃ * R) + b * p + b * q_a * R) ∧
        (∀ R : ℕ,
          (wbar_a * b + Q₂) * (Q₃ * b + P₃ * R) =
            (sbar_a * b + Q₃) * (Q₂ * b + P₂ * R) + b * p + b * (q_a + 1) * R + R)) ∧
       ((∀ T : ℕ,
          (s_c * d + P₃) * (Q₂ * T + P₂ * d) =
            (w_c * d + P₂) * (Q₃ * T + P₃ * d) + d * p_c * T + d * q + T) ∧
        (∀ T : ℕ,
          (v_c * d + P₂) * (Q₃ * T + P₃ * d) + T =
            (z_c * d + P₃) * (Q₂ * T + P₂ * d) + d * k_c * T + d * q)))) ∧
     (((∀ R : ℕ,
         (2 * s_a * b + Q₃) * (Q₂ * b + P₂ * R) + R =
           (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * R) + 2 * b * p + 2 * b * q_a * R) ∧
       (∀ R : ℕ,
         (2 * wbar_a * b + Q₂) * (Q₃ * b + P₃ * R) =
           (2 * sbar_a * b + Q₃) * (Q₂ * b + P₂ * R) + 2 * b * p + 2 * b * (q_a + 1) * R + R)) ∧
      ((∀ T : ℕ,
         (2 * s_c * d + P₃) * (Q₂ * T + P₂ * d) =
           (2 * w_c * d + P₂) * (Q₃ * T + P₃ * d) + 2 * d * p_c * T + 2 * d * q + T) ∧
       (∀ T : ℕ,
         (2 * v_c * d + P₂) * (Q₃ * T + P₃ * d) + T =
           (2 * z_c * d + P₃) * (Q₂ * T + P₂ * d) + 2 * d * k_c * T + 2 * d * q)))) := by
  intro q q_a w_a s_a wbar_a sbar_a k_c p_c v_c z_c w_c s_c hq_fac
  have h_cop_u_b : ∀ X Y : ℕ,
      Nat.Coprime (Nat.gcd (X * b + Q₂) (Y * b + Q₃)) b := by
    intro X Y
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hX : Nat.gcd (Nat.gcd (X * b + Q₂) (Y * b + Q₃)) b ∣ X * b + Q₂ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hY : Nat.gcd (Nat.gcd (X * b + Q₂) (Y * b + Q₃)) b ∣ Y * b + Q₃ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hb : Nat.gcd (Nat.gcd (X * b + Q₂) (Y * b + Q₃)) b ∣ b := Nat.gcd_dvd_right _ _
    have hQ₂_dvd : Nat.gcd (Nat.gcd (X * b + Q₂) (Y * b + Q₃)) b ∣ Q₂ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hb X)).mp hX
    have hQ₃_dvd : Nat.gcd (Nat.gcd (X * b + Q₂) (Y * b + Q₃)) b ∣ Q₃ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hb Y)).mp hY
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hQ₃_dvd P₂)).mp
      (h_det3 ▸ dvd_mul_of_dvd_right hQ₂_dvd P₃)
  have h_cop_w_d : ∀ X Y : ℕ,
      Nat.Coprime (Nat.gcd (X * d + P₂) (Y * d + P₃)) d := by
    intro X Y
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hX : Nat.gcd (Nat.gcd (X * d + P₂) (Y * d + P₃)) d ∣ X * d + P₂ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hY : Nat.gcd (Nat.gcd (X * d + P₂) (Y * d + P₃)) d ∣ Y * d + P₃ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hd : Nat.gcd (Nat.gcd (X * d + P₂) (Y * d + P₃)) d ∣ d := Nat.gcd_dvd_right _ _
    have hP₂_dvd : Nat.gcd (Nat.gcd (X * d + P₂) (Y * d + P₃)) d ∣ P₂ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hd X)).mp hX
    have hP₃_dvd : Nat.gcd (Nat.gcd (X * d + P₂) (Y * d + P₃)) d ∣ P₃ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hd Y)).mp hY
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hP₂_dvd Q₃)).mp
      (h_det3 ▸ dvd_mul_of_dvd_left hP₃_dvd Q₂)
  have h_cop_u1_b := h_cop_u_b (2 * w_a) (2 * s_a)
  have h_cop_u2_b := h_cop_u_b (2 * wbar_a) (2 * sbar_a)
  have h_cop_w1_d := h_cop_w_d (2 * w_c) (2 * s_c)
  have h_cop_w2_d := h_cop_w_d (2 * v_c) (2 * z_c)
  have h_cop_u1o_b := h_cop_u_b w_a s_a
  have h_cop_u2o_b := h_cop_u_b wbar_a sbar_a
  have h_cop_w1o_d := h_cop_w_d w_c s_c
  have h_cop_w2o_d := h_cop_w_d v_c z_c
  have h_285 := unshifted_cofactor_vectors_cross_determinants_and_midpoint_relations_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1z_lat : ∀ u v : ℕ,
      (s_a * b) * (Q₂ * u + P₂ * v) = (w_a * b) * (Q₃ * u + P₃ * v) + p * u + b * q_a * v :=
    h_285.1.1.1.2.2
  have h_u2z_lat : ∀ u v : ℕ,
      (wbar_a * b) * (Q₃ * u + P₃ * v) =
        (sbar_a * b) * (Q₂ * u + P₂ * v) + p * u + b * (q_a + 1) * v :=
    h_285.1.1.2.2.2
  have h_w1z_lat : ∀ u v : ℕ,
      (s_c * d) * (Q₂ * u + P₂ * v) = (w_c * d) * (Q₃ * u + P₃ * v) + d * p_c * u + q * v :=
    h_285.1.2.1.2.2
  have h_w2z_lat : ∀ u v : ℕ,
      (v_c * d) * (Q₃ * u + P₃ * v) = (z_c * d) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v :=
    h_285.1.2.2.2.2
  clear h_285
  have h_293 := three_layer_universal_lattice_and_midpoint_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1o_lat : ∀ u v : ℕ,
      (s_a * b + Q₃) * (Q₂ * u + P₂ * v) + v =
        (w_a * b + Q₂) * (Q₃ * u + P₃ * v) + p * u + b * q_a * v := h_293.1.1.1.1
  have h_u2o_lat : ∀ u v : ℕ,
      (wbar_a * b + Q₂) * (Q₃ * u + P₃ * v) =
        (sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + p * u + b * (q_a + 1) * v + v := h_293.1.1.1.2
  have h_w1o_lat : ∀ u v : ℕ,
      (s_c * d + P₃) * (Q₂ * u + P₂ * v) =
        (w_c * d + P₂) * (Q₃ * u + P₃ * v) + d * p_c * u + q * v + u := h_293.1.1.2.1
  have h_w2o_lat : ∀ u v : ℕ,
      (v_c * d + P₂) * (Q₃ * u + P₃ * v) + u =
        (z_c * d + P₃) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v := h_293.1.1.2.2
  have h_u1_lat : ∀ u v : ℕ,
      (2 * s_a * b + Q₃) * (Q₂ * u + P₂ * v) + v =
        (2 * w_a * b + Q₂) * (Q₃ * u + P₃ * v) + 2 * p * u + 2 * b * q_a * v := h_293.1.2.1.1
  have h_u2_lat : ∀ u v : ℕ,
      (2 * wbar_a * b + Q₂) * (Q₃ * u + P₃ * v) =
        (2 * sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + 2 * p * u + 2 * b * (q_a + 1) * v + v :=
    h_293.1.2.1.2
  have h_w1_lat : ∀ u v : ℕ,
      (2 * s_c * d + P₃) * (Q₂ * u + P₂ * v) =
        (2 * w_c * d + P₂) * (Q₃ * u + P₃ * v) + 2 * d * p_c * u + 2 * q * v + u :=
    h_293.1.2.2.1
  have h_w2_lat : ∀ u v : ℕ,
      (2 * v_c * d + P₂) * (Q₃ * u + P₃ * v) + u =
        (2 * z_c * d + P₃) * (Q₂ * u + P₂ * v) + 2 * d * k_c * u + 2 * q * v :=
    h_293.1.2.2.2
  clear h_293
  have h_gcd_M : Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d) = Nat.gcd b d := by
    have hu_id : (Q₂ * b + P₂ * d) * P₃ = (Q₃ * b + P₃ * d) * P₂ + b := by
      calc (Q₂ * b + P₂ * d) * P₃
          = (P₃ * Q₂) * b + P₂ * P₃ * d := by ring
        _ = (Q₃ * P₂ + 1) * b + P₂ * P₃ * d := by rw [h_det3]
        _ = (Q₃ * b + P₃ * d) * P₂ + b := by ring
    have hv_id : (Q₃ * b + P₃ * d) * Q₂ = (Q₂ * b + P₂ * d) * Q₃ + d := by
      calc (Q₃ * b + P₃ * d) * Q₂
          = Q₂ * Q₃ * b + (P₃ * Q₂) * d := by ring
        _ = Q₂ * Q₃ * b + (Q₃ * P₂ + 1) * d := by rw [h_det3]
        _ = (Q₂ * b + P₂ * d) * Q₃ + d := by ring
    apply Nat.dvd_antisymm
    · have hX : Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d) ∣ Q₂ * b + P₂ * d :=
        Nat.gcd_dvd_left _ _
      have hY : Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d) ∣ Q₃ * b + P₃ * d :=
        Nat.gcd_dvd_right _ _
      have hb : Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d) ∣ b :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hY P₂)).mp
          (hu_id ▸ dvd_mul_of_dvd_left hX P₃)
      have hd : Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d) ∣ d :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hX Q₃)).mp
          (hv_id ▸ dvd_mul_of_dvd_left hY Q₂)
      exact Nat.dvd_gcd hb hd
    · exact Nat.dvd_gcd
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left b d) Q₂)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right b d) P₂))
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left b d) Q₃)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right b d) P₃))
  -- 1. Midpoint joint GCD absorption and coprimality laws
  have h_abs_b : ∀ x y : ℕ,
      Nat.gcd (Nat.gcd (x * b) (y * b)) (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) =
        Nat.gcd b d := by
    intro x y
    rw [h_gcd_M]
    have hb_dvd : b ∣ Nat.gcd (x * b) (y * b) :=
      Nat.dvd_gcd (dvd_mul_left b x) (dvd_mul_left b y)
    exact Nat.gcd_eq_right (dvd_trans (Nat.gcd_dvd_left b d) hb_dvd)
  have h_abs_d : ∀ x y : ℕ,
      Nat.gcd (Nat.gcd (x * d) (y * d)) (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) =
        Nat.gcd b d := by
    intro x y
    rw [h_gcd_M]
    have hd_dvd : d ∣ Nat.gcd (x * d) (y * d) :=
      Nat.dvd_gcd (dvd_mul_left d x) (dvd_mul_left d y)
    exact Nat.gcd_eq_right (dvd_trans (Nat.gcd_dvd_right b d) hd_dvd)
  have h_cop_M_b : ∀ U : ℕ, Nat.Coprime U b →
      Nat.Coprime U (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) := by
    intro U hU
    rw [h_gcd_M]
    exact hU.coprime_dvd_right (Nat.gcd_dvd_left b d)
  have h_cop_M_d : ∀ W : ℕ, Nat.Coprime W d →
      Nat.Coprime W (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) := by
    intro W hW
    rw [h_gcd_M]
    exact hW.coprime_dvd_right (Nat.gcd_dvd_right b d)
  exact ⟨⟨⟨⟨⟨h_abs_b w_a s_a, h_abs_b wbar_a sbar_a⟩,
            ⟨h_abs_d w_c s_c, h_abs_d v_c z_c⟩⟩,
           ⟨⟨h_cop_M_b _ h_cop_u1o_b, h_cop_M_b _ h_cop_u2o_b⟩,
            ⟨h_cop_M_d _ h_cop_w1o_d, h_cop_M_d _ h_cop_w2o_d⟩⟩⟩,
          ⟨⟨h_cop_M_b _ h_cop_u1_b, h_cop_M_b _ h_cop_u2_b⟩,
           ⟨h_cop_M_d _ h_cop_w1_d, h_cop_M_d _ h_cop_w2_d⟩⟩⟩,
         ⟨⟨⟨⟨fun T => by rw [h_u1z_lat T d]; ring,
             fun T => by rw [h_u2z_lat T d]; ring⟩,
            ⟨fun R => by rw [h_w1z_lat b R]; ring,
             fun R => by rw [h_w2z_lat b R]; ring⟩⟩,
           ⟨⟨fun T => by rw [h_u1o_lat T d]; ring,
             fun T => by rw [h_u2o_lat T d]; ring⟩,
            ⟨fun R => by rw [h_w1o_lat b R]; ring,
             fun R => by rw [h_w2o_lat b R]; ring⟩⟩⟩,
          ⟨⟨fun T => by rw [h_u1_lat T d]; ring,
            fun T => by rw [h_u2_lat T d]; ring⟩,
           ⟨fun R => by rw [h_w1_lat b R]; ring,
            fun R => by rw [h_w2_lat b R]; ring⟩⟩⟩,
         ⟨⟨⟨⟨fun R => by rw [h_u1z_lat b R]; ring,
             fun R => by rw [h_u2z_lat b R]; ring⟩,
            ⟨fun T => by rw [h_w1z_lat T d]; ring,
             fun T => by rw [h_w2z_lat T d]; ring⟩⟩,
           ⟨⟨fun R => by rw [h_u1o_lat b R]; ring,
             fun R => by rw [h_u2o_lat b R]; ring⟩,
            ⟨fun T => by rw [h_w1o_lat T d]; ring,
             fun T => by rw [h_w2o_lat T d]; ring⟩⟩⟩,
          ⟨⟨fun R => by rw [h_u1_lat b R]; ring,
            fun R => by rw [h_u2_lat b R]; ring⟩,
           ⟨fun T => by rw [h_w1_lat T d]; ring,
            fun T => by rw [h_w2_lat T d]; ring⟩⟩⟩⟩

/-- **Three-Layer Inter-Layer Same-Branch and Cross-Branch Cross-Determinants Theorem (Theorem 295)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
Layer 0 be `U₁⁰, U₂⁰, W₁⁰, W₂⁰`, Layer 1 be `U₁°, U₂°, W₁°, W₂°`, and Layer 2 be `U₁, U₂, W₁, W₂`:
1. **All 12 Exact Same-Branch Inter-Layer Cross-Determinants across Layers 0, 1, and 2**:
   - Layer 0 with Layer 1:
     - `(s_a * b) * (w_a * b + Q₂) = (w_a * b) * (s_a * b + Q₃) + p` and `(wbar_a * b) * (sbar_a * b + Q₃) = (sbar_a * b) * (wbar_a * b + Q₂) + p`,
     - `(s_c * d) * (w_c * d + P₂) = (w_c * d) * (s_c * d + P₃) + q` and `(v_c * d) * (z_c * d + P₃) = (z_c * d) * (v_c * d + P₂) + q`,
   - Layer 0 with Layer 2:
     - `(s_a * b) * (2 * w_a * b + Q₂) = (w_a * b) * (2 * s_a * b + Q₃) + p` and `(wbar_a * b) * (2 * sbar_a * b + Q₃) = (sbar_a * b) * (2 * wbar_a * b + Q₂) + p`,
     - `(s_c * d) * (2 * w_c * d + P₂) = (w_c * d) * (2 * s_c * d + P₃) + q` and `(v_c * d) * (2 * z_c * d + P₃) = (z_c * d) * (2 * v_c * d + P₂) + q`,
   - Layer 1 with Layer 2:
     - `(2 * s_a * b + Q₃) * (w_a * b + Q₂) = (2 * w_a * b + Q₂) * (s_a * b + Q₃) + p` and `(2 * wbar_a * b + Q₂) * (sbar_a * b + Q₃) = (2 * sbar_a * b + Q₃) * (wbar_a * b + Q₂) + p`,
     - `(2 * s_c * d + P₃) * (w_c * d + P₂) = (2 * w_c * d + P₂) * (s_c * d + P₃) + q` and `(2 * v_c * d + P₂) * (z_c * d + P₃) = (2 * z_c * d + P₃) * (v_c * d + P₂) + q`.
2. **All 12 Exact Cross-Branch Inter-Layer Cross-Determinants across Layers 0, 1, and 2**:
   - Layer 0 with Layer 1 (`(b + 1) * p` and `(d + 1) * q`):
     - `(s_a * b) * (wbar_a * b + Q₂) = (w_a * b) * (sbar_a * b + Q₃) + (b + 1) * p` and `(wbar_a * b) * (s_a * b + Q₃) = (sbar_a * b) * (w_a * b + Q₂) + (b + 1) * p`,
     - `(s_c * d) * (v_c * d + P₂) = (w_c * d) * (z_c * d + P₃) + (d + 1) * q` and `(v_c * d) * (s_c * d + P₃) = (z_c * d) * (w_c * d + P₂) + (d + 1) * q`,
   - Layer 0 with Layer 2 (`(2 * b + 1) * p` and `(2 * d + 1) * q`):
     - `(s_a * b) * (2 * wbar_a * b + Q₂) = (w_a * b) * (2 * sbar_a * b + Q₃) + (2 * b + 1) * p` and `(wbar_a * b) * (2 * s_a * b + Q₃) = (sbar_a * b) * (2 * w_a * b + Q₂) + (2 * b + 1) * p`,
     - `(s_c * d) * (2 * v_c * d + P₂) = (w_c * d) * (2 * z_c * d + P₃) + (2 * d + 1) * q` and `(v_c * d) * (2 * s_c * d + P₃) = (z_c * d) * (2 * w_c * d + P₂) + (2 * d + 1) * q`,
   - Layer 1 with Layer 2 (`(2 * b + 3) * p` and `(2 * d + 3) * q`):
     - `(s_a * b + Q₃) * (2 * wbar_a * b + Q₂) = (w_a * b + Q₂) * (2 * sbar_a * b + Q₃) + (2 * b + 3) * p` and `(wbar_a * b + Q₂) * (2 * s_a * b + Q₃) = (sbar_a * b + Q₃) * (2 * w_a * b + Q₂) + (2 * b + 3) * p`,
     - `(s_c * d + P₃) * (2 * v_c * d + P₂) = (w_c * d + P₂) * (2 * z_c * d + P₃) + (2 * d + 3) * q` and `(v_c * d + P₂) * (2 * s_c * d + P₃) = (z_c * d + P₃) * (2 * w_c * d + P₂) + (2 * d + 3) * q`. -/
theorem three_layer_inter_layer_same_and_cross_branch_determinants_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let w_a := (P₂ * a) % Q₂
    let s_a := (P₃ * a) % Q₃
    let wbar_a := Q₂ - w_a
    let sbar_a := Q₃ - s_a
    let v_c := (Q₂ * c) % P₂
    let z_c := (Q₃ * c) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    q = c * d →
    -- 1. All 12 exact same-branch inter-layer cross-determinants across Layers 0, 1, and 2
    (((((s_a * b) * (w_a * b + Q₂) = (w_a * b) * (s_a * b + Q₃) + p ∧
        (wbar_a * b) * (sbar_a * b + Q₃) = (sbar_a * b) * (wbar_a * b + Q₂) + p) ∧
       ((s_c * d) * (w_c * d + P₂) = (w_c * d) * (s_c * d + P₃) + q ∧
        (v_c * d) * (z_c * d + P₃) = (z_c * d) * (v_c * d + P₂) + q)) ∧
      (((s_a * b) * (2 * w_a * b + Q₂) = (w_a * b) * (2 * s_a * b + Q₃) + p ∧
        (wbar_a * b) * (2 * sbar_a * b + Q₃) = (sbar_a * b) * (2 * wbar_a * b + Q₂) + p) ∧
       ((s_c * d) * (2 * w_c * d + P₂) = (w_c * d) * (2 * s_c * d + P₃) + q ∧
        (v_c * d) * (2 * z_c * d + P₃) = (z_c * d) * (2 * v_c * d + P₂) + q))) ∧
     (((2 * s_a * b + Q₃) * (w_a * b + Q₂) = (2 * w_a * b + Q₂) * (s_a * b + Q₃) + p ∧
       (2 * wbar_a * b + Q₂) * (sbar_a * b + Q₃) = (2 * sbar_a * b + Q₃) * (wbar_a * b + Q₂) + p) ∧
      ((2 * s_c * d + P₃) * (w_c * d + P₂) = (2 * w_c * d + P₂) * (s_c * d + P₃) + q ∧
       (2 * v_c * d + P₂) * (z_c * d + P₃) = (2 * z_c * d + P₃) * (v_c * d + P₂) + q))) ∧
    -- 2. All 12 exact cross-branch inter-layer cross-determinants across Layers 0, 1, and 2
    (((((s_a * b) * (wbar_a * b + Q₂) = (w_a * b) * (sbar_a * b + Q₃) + (b + 1) * p ∧
        (wbar_a * b) * (s_a * b + Q₃) = (sbar_a * b) * (w_a * b + Q₂) + (b + 1) * p) ∧
       ((s_c * d) * (v_c * d + P₂) = (w_c * d) * (z_c * d + P₃) + (d + 1) * q ∧
        (v_c * d) * (s_c * d + P₃) = (z_c * d) * (w_c * d + P₂) + (d + 1) * q)) ∧
      (((s_a * b) * (2 * wbar_a * b + Q₂) = (w_a * b) * (2 * sbar_a * b + Q₃) + (2 * b + 1) * p ∧
        (wbar_a * b) * (2 * s_a * b + Q₃) = (sbar_a * b) * (2 * w_a * b + Q₂) + (2 * b + 1) * p) ∧
       ((s_c * d) * (2 * v_c * d + P₂) = (w_c * d) * (2 * z_c * d + P₃) + (2 * d + 1) * q ∧
        (v_c * d) * (2 * s_c * d + P₃) = (z_c * d) * (2 * w_c * d + P₂) + (2 * d + 1) * q))) ∧
     (((s_a * b + Q₃) * (2 * wbar_a * b + Q₂) =
         (w_a * b + Q₂) * (2 * sbar_a * b + Q₃) + (2 * b + 3) * p ∧
       (wbar_a * b + Q₂) * (2 * s_a * b + Q₃) =
         (sbar_a * b + Q₃) * (2 * w_a * b + Q₂) + (2 * b + 3) * p) ∧
      ((s_c * d + P₃) * (2 * v_c * d + P₂) =
         (w_c * d + P₂) * (2 * z_c * d + P₃) + (2 * d + 3) * q ∧
       (v_c * d + P₂) * (2 * s_c * d + P₃) =
         (z_c * d + P₃) * (2 * w_c * d + P₂) + (2 * d + 3) * q))) := by
  intro q w_a s_a wbar_a sbar_a v_c z_c w_c s_c hq_fac
  have h_285 := unshifted_cofactor_vectors_cross_determinants_and_midpoint_relations_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_detQ : (s_a * b) * Q₂ = (w_a * b) * Q₃ + p := h_285.1.1.1.1
  have h_u2_detQ : (wbar_a * b) * Q₃ = (sbar_a * b) * Q₂ + p := h_285.1.1.2.1
  have h_w1_detP : (s_c * d) * P₂ = (w_c * d) * P₃ + q := h_285.1.2.1.2.1
  have h_w2_detP : (v_c * d) * P₃ = (z_c * d) * P₂ + q := h_285.1.2.2.2.1
  have h_opp_det_u : (s_a * b) * (wbar_a * b) = (w_a * b) * (sbar_a * b) + b * p :=
    h_285.2.1.2.2.1
  have h_opp_det_w : (s_c * d) * (v_c * d) = (w_c * d) * (z_c * d) + d * q :=
    h_285.2.1.2.2.2
  clear h_285
  -- 1. All 12 exact same-branch inter-layer cross-determinants
  have h_sb_01_u1 : (s_a * b) * (w_a * b + Q₂) = (w_a * b) * (s_a * b + Q₃) + p := by
    calc (s_a * b) * (w_a * b + Q₂)
        = (s_a * b) * (w_a * b) + (s_a * b) * Q₂ := by ring
      _ = (s_a * b) * (w_a * b) + ((w_a * b) * Q₃ + p) := by rw [h_u1_detQ]
      _ = (w_a * b) * (s_a * b + Q₃) + p := by ring
  have h_sb_01_u2 : (wbar_a * b) * (sbar_a * b + Q₃) = (sbar_a * b) * (wbar_a * b + Q₂) + p := by
    calc (wbar_a * b) * (sbar_a * b + Q₃)
        = (wbar_a * b) * (sbar_a * b) + (wbar_a * b) * Q₃ := by ring
      _ = (wbar_a * b) * (sbar_a * b) + ((sbar_a * b) * Q₂ + p) := by rw [h_u2_detQ]
      _ = (sbar_a * b) * (wbar_a * b + Q₂) + p := by ring
  have h_sb_01_w1 : (s_c * d) * (w_c * d + P₂) = (w_c * d) * (s_c * d + P₃) + q := by
    calc (s_c * d) * (w_c * d + P₂)
        = (s_c * d) * (w_c * d) + (s_c * d) * P₂ := by ring
      _ = (s_c * d) * (w_c * d) + ((w_c * d) * P₃ + q) := by rw [h_w1_detP]
      _ = (w_c * d) * (s_c * d + P₃) + q := by ring
  have h_sb_01_w2 : (v_c * d) * (z_c * d + P₃) = (z_c * d) * (v_c * d + P₂) + q := by
    calc (v_c * d) * (z_c * d + P₃)
        = (v_c * d) * (z_c * d) + (v_c * d) * P₃ := by ring
      _ = (v_c * d) * (z_c * d) + ((z_c * d) * P₂ + q) := by rw [h_w2_detP]
      _ = (z_c * d) * (v_c * d + P₂) + q := by ring
  have h_sb_02_u1 : (s_a * b) * (2 * w_a * b + Q₂) = (w_a * b) * (2 * s_a * b + Q₃) + p := by
    calc (s_a * b) * (2 * w_a * b + Q₂)
        = 2 * (s_a * b) * (w_a * b) + (s_a * b) * Q₂ := by ring
      _ = 2 * (s_a * b) * (w_a * b) + ((w_a * b) * Q₃ + p) := by rw [h_u1_detQ]
      _ = (w_a * b) * (2 * s_a * b + Q₃) + p := by ring
  have h_sb_02_u2 : (wbar_a * b) * (2 * sbar_a * b + Q₃) =
      (sbar_a * b) * (2 * wbar_a * b + Q₂) + p := by
    calc (wbar_a * b) * (2 * sbar_a * b + Q₃)
        = 2 * (wbar_a * b) * (sbar_a * b) + (wbar_a * b) * Q₃ := by ring
      _ = 2 * (wbar_a * b) * (sbar_a * b) + ((sbar_a * b) * Q₂ + p) := by rw [h_u2_detQ]
      _ = (sbar_a * b) * (2 * wbar_a * b + Q₂) + p := by ring
  have h_sb_02_w1 : (s_c * d) * (2 * w_c * d + P₂) = (w_c * d) * (2 * s_c * d + P₃) + q := by
    calc (s_c * d) * (2 * w_c * d + P₂)
        = 2 * (s_c * d) * (w_c * d) + (s_c * d) * P₂ := by ring
      _ = 2 * (s_c * d) * (w_c * d) + ((w_c * d) * P₃ + q) := by rw [h_w1_detP]
      _ = (w_c * d) * (2 * s_c * d + P₃) + q := by ring
  have h_sb_02_w2 : (v_c * d) * (2 * z_c * d + P₃) = (z_c * d) * (2 * v_c * d + P₂) + q := by
    calc (v_c * d) * (2 * z_c * d + P₃)
        = 2 * (v_c * d) * (z_c * d) + (v_c * d) * P₃ := by ring
      _ = 2 * (v_c * d) * (z_c * d) + ((z_c * d) * P₂ + q) := by rw [h_w2_detP]
      _ = (z_c * d) * (2 * v_c * d + P₂) + q := by ring
  have h_sb_12_u1 : (2 * s_a * b + Q₃) * (w_a * b + Q₂) =
      (2 * w_a * b + Q₂) * (s_a * b + Q₃) + p := by
    calc (2 * s_a * b + Q₃) * (w_a * b + Q₂)
        = (s_a * b) * (w_a * b + Q₂) + (s_a * b + Q₃) * (w_a * b + Q₂) := by ring
      _ = ((w_a * b) * (s_a * b + Q₃) + p) + (s_a * b + Q₃) * (w_a * b + Q₂) := by rw [h_sb_01_u1]
      _ = (2 * w_a * b + Q₂) * (s_a * b + Q₃) + p := by ring
  have h_sb_12_u2 : (2 * wbar_a * b + Q₂) * (sbar_a * b + Q₃) =
      (2 * sbar_a * b + Q₃) * (wbar_a * b + Q₂) + p := by
    calc (2 * wbar_a * b + Q₂) * (sbar_a * b + Q₃)
        = (wbar_a * b) * (sbar_a * b + Q₃) + (wbar_a * b + Q₂) * (sbar_a * b + Q₃) := by ring
      _ = ((sbar_a * b) * (wbar_a * b + Q₂) + p) + (wbar_a * b + Q₂) * (sbar_a * b + Q₃) := by
          rw [h_sb_01_u2]
      _ = (2 * sbar_a * b + Q₃) * (wbar_a * b + Q₂) + p := by ring
  have h_sb_12_w1 : (2 * s_c * d + P₃) * (w_c * d + P₂) =
      (2 * w_c * d + P₂) * (s_c * d + P₃) + q := by
    calc (2 * s_c * d + P₃) * (w_c * d + P₂)
        = (s_c * d) * (w_c * d + P₂) + (s_c * d + P₃) * (w_c * d + P₂) := by ring
      _ = ((w_c * d) * (s_c * d + P₃) + q) + (s_c * d + P₃) * (w_c * d + P₂) := by rw [h_sb_01_w1]
      _ = (2 * w_c * d + P₂) * (s_c * d + P₃) + q := by ring
  have h_sb_12_w2 : (2 * v_c * d + P₂) * (z_c * d + P₃) =
      (2 * z_c * d + P₃) * (v_c * d + P₂) + q := by
    calc (2 * v_c * d + P₂) * (z_c * d + P₃)
        = (v_c * d) * (z_c * d + P₃) + (v_c * d + P₂) * (z_c * d + P₃) := by ring
      _ = ((z_c * d) * (v_c * d + P₂) + q) + (v_c * d + P₂) * (z_c * d + P₃) := by rw [h_sb_01_w2]
      _ = (2 * z_c * d + P₃) * (v_c * d + P₂) + q := by ring
  -- 2. All 12 exact cross-branch inter-layer cross-determinants
  have h_cb_01_u12 : (s_a * b) * (wbar_a * b + Q₂) =
      (w_a * b) * (sbar_a * b + Q₃) + (b + 1) * p := by
    calc (s_a * b) * (wbar_a * b + Q₂)
        = (s_a * b) * (wbar_a * b) + (s_a * b) * Q₂ := by ring
      _ = ((w_a * b) * (sbar_a * b) + b * p) + ((w_a * b) * Q₃ + p) := by
          rw [h_opp_det_u, h_u1_detQ]
      _ = (w_a * b) * (sbar_a * b + Q₃) + (b + 1) * p := by ring
  have h_cb_01_u21 : (wbar_a * b) * (s_a * b + Q₃) =
      (sbar_a * b) * (w_a * b + Q₂) + (b + 1) * p := by
    calc (wbar_a * b) * (s_a * b + Q₃)
        = (s_a * b) * (wbar_a * b) + (wbar_a * b) * Q₃ := by ring
      _ = ((w_a * b) * (sbar_a * b) + b * p) + ((sbar_a * b) * Q₂ + p) := by
          rw [h_opp_det_u, h_u2_detQ]
      _ = (sbar_a * b) * (w_a * b + Q₂) + (b + 1) * p := by ring
  have h_cb_01_w12 : (s_c * d) * (v_c * d + P₂) =
      (w_c * d) * (z_c * d + P₃) + (d + 1) * q := by
    calc (s_c * d) * (v_c * d + P₂)
        = (s_c * d) * (v_c * d) + (s_c * d) * P₂ := by ring
      _ = ((w_c * d) * (z_c * d) + d * q) + ((w_c * d) * P₃ + q) := by
          rw [h_opp_det_w, h_w1_detP]
      _ = (w_c * d) * (z_c * d + P₃) + (d + 1) * q := by ring
  have h_cb_01_w21 : (v_c * d) * (s_c * d + P₃) =
      (z_c * d) * (w_c * d + P₂) + (d + 1) * q := by
    calc (v_c * d) * (s_c * d + P₃)
        = (s_c * d) * (v_c * d) + (v_c * d) * P₃ := by ring
      _ = ((w_c * d) * (z_c * d) + d * q) + ((z_c * d) * P₂ + q) := by
          rw [h_opp_det_w, h_w2_detP]
      _ = (z_c * d) * (w_c * d + P₂) + (d + 1) * q := by ring
  have h_cb_02_u12 : (s_a * b) * (2 * wbar_a * b + Q₂) =
      (w_a * b) * (2 * sbar_a * b + Q₃) + (2 * b + 1) * p := by
    calc (s_a * b) * (2 * wbar_a * b + Q₂)
        = 2 * ((s_a * b) * (wbar_a * b)) + (s_a * b) * Q₂ := by ring
      _ = 2 * ((w_a * b) * (sbar_a * b) + b * p) + ((w_a * b) * Q₃ + p) := by
          rw [h_opp_det_u, h_u1_detQ]
      _ = (w_a * b) * (2 * sbar_a * b + Q₃) + (2 * b + 1) * p := by ring
  have h_cb_02_u21 : (wbar_a * b) * (2 * s_a * b + Q₃) =
      (sbar_a * b) * (2 * w_a * b + Q₂) + (2 * b + 1) * p := by
    calc (wbar_a * b) * (2 * s_a * b + Q₃)
        = 2 * ((s_a * b) * (wbar_a * b)) + (wbar_a * b) * Q₃ := by ring
      _ = 2 * ((w_a * b) * (sbar_a * b) + b * p) + ((sbar_a * b) * Q₂ + p) := by
          rw [h_opp_det_u, h_u2_detQ]
      _ = (sbar_a * b) * (2 * w_a * b + Q₂) + (2 * b + 1) * p := by ring
  have h_cb_02_w12 : (s_c * d) * (2 * v_c * d + P₂) =
      (w_c * d) * (2 * z_c * d + P₃) + (2 * d + 1) * q := by
    calc (s_c * d) * (2 * v_c * d + P₂)
        = 2 * ((s_c * d) * (v_c * d)) + (s_c * d) * P₂ := by ring
      _ = 2 * ((w_c * d) * (z_c * d) + d * q) + ((w_c * d) * P₃ + q) := by
          rw [h_opp_det_w, h_w1_detP]
      _ = (w_c * d) * (2 * z_c * d + P₃) + (2 * d + 1) * q := by ring
  have h_cb_02_w21 : (v_c * d) * (2 * s_c * d + P₃) =
      (z_c * d) * (2 * w_c * d + P₂) + (2 * d + 1) * q := by
    calc (v_c * d) * (2 * s_c * d + P₃)
        = 2 * ((s_c * d) * (v_c * d)) + (v_c * d) * P₃ := by ring
      _ = 2 * ((w_c * d) * (z_c * d) + d * q) + ((z_c * d) * P₂ + q) := by
          rw [h_opp_det_w, h_w2_detP]
      _ = (z_c * d) * (2 * w_c * d + P₂) + (2 * d + 1) * q := by ring
  have h_cb_12_u12 : (s_a * b + Q₃) * (2 * wbar_a * b + Q₂) =
      (w_a * b + Q₂) * (2 * sbar_a * b + Q₃) + (2 * b + 3) * p := by
    calc (s_a * b + Q₃) * (2 * wbar_a * b + Q₂)
        = (s_a * b) * (2 * wbar_a * b + Q₂) + 2 * ((wbar_a * b) * Q₃) + Q₂ * Q₃ := by ring
      _ = ((w_a * b) * (2 * sbar_a * b + Q₃) + (2 * b + 1) * p) +
          2 * ((sbar_a * b) * Q₂ + p) + Q₂ * Q₃ := by rw [h_cb_02_u12, h_u2_detQ]
      _ = (w_a * b + Q₂) * (2 * sbar_a * b + Q₃) + (2 * b + 3) * p := by ring
  have h_cb_12_u21 : (wbar_a * b + Q₂) * (2 * s_a * b + Q₃) =
      (sbar_a * b + Q₃) * (2 * w_a * b + Q₂) + (2 * b + 3) * p := by
    calc (wbar_a * b + Q₂) * (2 * s_a * b + Q₃)
        = (wbar_a * b) * (2 * s_a * b + Q₃) + 2 * ((s_a * b) * Q₂) + Q₂ * Q₃ := by ring
      _ = ((sbar_a * b) * (2 * w_a * b + Q₂) + (2 * b + 1) * p) +
          2 * ((w_a * b) * Q₃ + p) + Q₂ * Q₃ := by rw [h_cb_02_u21, h_u1_detQ]
      _ = (sbar_a * b + Q₃) * (2 * w_a * b + Q₂) + (2 * b + 3) * p := by ring
  have h_cb_12_w12 : (s_c * d + P₃) * (2 * v_c * d + P₂) =
      (w_c * d + P₂) * (2 * z_c * d + P₃) + (2 * d + 3) * q := by
    calc (s_c * d + P₃) * (2 * v_c * d + P₂)
        = (s_c * d) * (2 * v_c * d + P₂) + 2 * ((v_c * d) * P₃) + P₂ * P₃ := by ring
      _ = ((w_c * d) * (2 * z_c * d + P₃) + (2 * d + 1) * q) +
          2 * ((z_c * d) * P₂ + q) + P₂ * P₃ := by rw [h_cb_02_w12, h_w2_detP]
      _ = (w_c * d + P₂) * (2 * z_c * d + P₃) + (2 * d + 3) * q := by ring
  have h_cb_12_w21 : (v_c * d + P₂) * (2 * s_c * d + P₃) =
      (z_c * d + P₃) * (2 * w_c * d + P₂) + (2 * d + 3) * q := by
    calc (v_c * d + P₂) * (2 * s_c * d + P₃)
        = (v_c * d) * (2 * s_c * d + P₃) + 2 * ((s_c * d) * P₂) + P₂ * P₃ := by ring
      _ = ((z_c * d) * (2 * w_c * d + P₂) + (2 * d + 1) * q) +
          2 * ((w_c * d) * P₃ + q) + P₂ * P₃ := by rw [h_cb_02_w21, h_w1_detP]
      _ = (z_c * d + P₃) * (2 * w_c * d + P₂) + (2 * d + 3) * q := by ring
  exact ⟨⟨⟨⟨⟨h_sb_01_u1, h_sb_01_u2⟩, ⟨h_sb_01_w1, h_sb_01_w2⟩⟩,
           ⟨⟨h_sb_02_u1, h_sb_02_u2⟩, ⟨h_sb_02_w1, h_sb_02_w2⟩⟩⟩,
          ⟨⟨h_sb_12_u1, h_sb_12_u2⟩, ⟨h_sb_12_w1, h_sb_12_w2⟩⟩⟩,
         ⟨⟨⟨⟨h_cb_01_u12, h_cb_01_u21⟩, ⟨h_cb_01_w12, h_cb_01_w21⟩⟩,
           ⟨⟨h_cb_02_u12, h_cb_02_u21⟩, ⟨h_cb_02_w12, h_cb_02_w21⟩⟩⟩,
          ⟨⟨h_cb_12_u12, h_cb_12_u21⟩, ⟨h_cb_12_w12, h_cb_12_w21⟩⟩⟩⟩

/-- **Three-Layer Inter-Layer Diagonal Shifted Decompositions, Joint GCDs, and Cross-Determinants Theorem (Theorem 296)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
Layer 0 be `U₁⁰, U₂⁰, W₁⁰, W₂⁰`, Layer 1 be `U₁°, U₂°, W₁°, W₂°`, and Layer 2 be `U₁, U₂, W₁, W₂`:
1. **All 12 Exact Shifted Inter-Layer Diagonal Lattice Decompositions via `(wbar_p + v_q, sbar_p + z_q)`**:
   - Layer 0 with Layer 1:
     - `(U₁⁰ + W₁°) + (wbar_p + v_q, sbar_p + z_q) = L(t_a + 1, u_c + 2)` and `(U₁° + W₁⁰) + (wbar_p + v_q, sbar_p + z_q) = L(t_a + 2, u_c + 1)`,
     - `U₂⁰ + W₂° = L(tbar_a - 1, r_c) + (wbar_p + v_q, sbar_p + z_q)` and `U₂° + W₂⁰ = L(tbar_a, r_c - 1) + (wbar_p + v_q, sbar_p + z_q)`,
   - Layer 0 with Layer 2:
     - `(2*U₁⁰ + W₁) + 2*(wbar_p + v_q, sbar_p + z_q) = L(2*(t_a + 1), 2*u_c + 3)` and `(U₁ + 2*W₁⁰) + 2*(wbar_p + v_q, sbar_p + z_q) = L(2*t_a + 3, 2*(u_c + 1))`,
     - `2*U₂⁰ + W₂ = L(2*(tbar_a - 1), 2*r_c - 1) + 2*(wbar_p + v_q, sbar_p + z_q)` and `U₂ + 2*W₂⁰ = L(2*tbar_a - 1, 2*(r_c - 1)) + 2*(wbar_p + v_q, sbar_p + z_q)`,
   - Layer 1 with Layer 2:
     - `(2*U₁° + W₁) + 2*(wbar_p + v_q, sbar_p + z_q) = L(2*(t_a + 2), 2*u_c + 3)` and `(U₁ + 2*W₁°) + 2*(wbar_p + v_q, sbar_p + z_q) = L(2*t_a + 3, 2*(u_c + 2))`,
     - `2*U₂° + W₂ = L(2*tbar_a, 2*r_c - 1) + 2*(wbar_p + v_q, sbar_p + z_q)` and `U₂ + 2*W₂° = L(2*tbar_a - 1, 2*r_c) + 2*(wbar_p + v_q, sbar_p + z_q)`.
2. **All 12 Exact Joint GCDs of the Inter-Layer Diagonal Sums with `(wbar_p + v_q, sbar_p + z_q)` (with Automatic Cancellation of `2`)**:
   - Exact joint GCDs of all 12 inter-layer diagonal sums with `gcd(wbar_p + v_q, sbar_p + z_q) = gcd(2*p - 1, 2*q + 1)`.
3. **All 12 Exact Cross-Determinants of the Inter-Layer Diagonal Sums with `(w_p, s_p)`**:
   - Exact cross-determinants of all 12 inter-layer diagonal sums across Layers 0, 1, and 2 with `(w_p, s_p)`. -/
theorem three_layer_inter_layer_diagonal_cross_determinants_and_shifted_gcds_of_lt_Q₃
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
    -- 1. All 12 exact shifted inter-layer diagonal lattice decompositions via (wbar_p + v_q, sbar_p + z_q)
    ((((((w_a * b + (w_c * d + P₂)) + (wbar_p + v_q) = Q₂ * (t_a + 1) + P₂ * (u_c + 2) ∧
          (s_a * b + (s_c * d + P₃)) + (sbar_p + z_q) = Q₃ * (t_a + 1) + P₃ * (u_c + 2)) ∧
         (((w_a * b + Q₂) + w_c * d) + (wbar_p + v_q) = Q₂ * (t_a + 2) + P₂ * (u_c + 1) ∧
          ((s_a * b + Q₃) + s_c * d) + (sbar_p + z_q) = Q₃ * (t_a + 2) + P₃ * (u_c + 1))) ∧
        ((wbar_a * b + (v_c * d + P₂) = (Q₂ * (tbar_a - 1) + P₂ * r_c) + (wbar_p + v_q) ∧
          sbar_a * b + (z_c * d + P₃) = (Q₃ * (tbar_a - 1) + P₃ * r_c) + (sbar_p + z_q)) ∧
         ((wbar_a * b + Q₂) + v_c * d = (Q₂ * tbar_a + P₂ * (r_c - 1)) + (wbar_p + v_q) ∧
          (sbar_a * b + Q₃) + z_c * d = (Q₃ * tbar_a + P₃ * (r_c - 1)) + (sbar_p + z_q)))) ∧
       ((((2 * (w_a * b) + (2 * w_c * d + P₂)) + 2 * (wbar_p + v_q) =
            Q₂ * (2 * (t_a + 1)) + P₂ * (2 * u_c + 3) ∧
          (2 * (s_a * b) + (2 * s_c * d + P₃)) + 2 * (sbar_p + z_q) =
            Q₃ * (2 * (t_a + 1)) + P₃ * (2 * u_c + 3)) ∧
         (((2 * w_a * b + Q₂) + 2 * (w_c * d)) + 2 * (wbar_p + v_q) =
            Q₂ * (2 * t_a + 3) + P₂ * (2 * (u_c + 1)) ∧
          ((2 * s_a * b + Q₃) + 2 * (s_c * d)) + 2 * (sbar_p + z_q) =
            Q₃ * (2 * t_a + 3) + P₃ * (2 * (u_c + 1)))) ∧
        ((2 * (wbar_a * b) + (2 * v_c * d + P₂) =
            (Q₂ * (2 * (tbar_a - 1)) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) ∧
          2 * (sbar_a * b) + (2 * z_c * d + P₃) =
            (Q₃ * (2 * (tbar_a - 1)) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q)) ∧
         ((2 * wbar_a * b + Q₂) + 2 * (v_c * d) =
            (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * (r_c - 1))) + 2 * (wbar_p + v_q) ∧
          (2 * sbar_a * b + Q₃) + 2 * (z_c * d) =
            (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * (r_c - 1))) + 2 * (sbar_p + z_q))))) ∧
      ((((2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) + 2 * (wbar_p + v_q) =
           Q₂ * (2 * (t_a + 2)) + P₂ * (2 * u_c + 3) ∧
         (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) + 2 * (sbar_p + z_q) =
           Q₃ * (2 * (t_a + 2)) + P₃ * (2 * u_c + 3)) ∧
        (((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) + 2 * (wbar_p + v_q) =
           Q₂ * (2 * t_a + 3) + P₂ * (2 * (u_c + 2)) ∧
         ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) + 2 * (sbar_p + z_q) =
           Q₃ * (2 * t_a + 3) + P₃ * (2 * (u_c + 2)))) ∧
       ((2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂) =
           (Q₂ * (2 * tbar_a) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) ∧
         2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃) =
           (Q₃ * (2 * tbar_a) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q)) ∧
        ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂) =
           (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c)) + 2 * (wbar_p + v_q) ∧
         (2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃) =
           (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c)) + 2 * (sbar_p + z_q))))) ∧
    -- 2. All 12 exact joint GCDs of the inter-layer diagonal sums with (wbar_p + v_q, sbar_p + z_q)
    ((((Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃)))
           (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
           Nat.gcd (Nat.gcd (t_a + 1) (u_c + 2)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
         Nat.gcd (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d))
           (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
           Nat.gcd (Nat.gcd (t_a + 2) (u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
        (Nat.gcd (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃)))
           (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
           Nat.gcd (Nat.gcd (tbar_a - 1) r_c) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
         Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d))
           (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
           Nat.gcd (Nat.gcd tbar_a (r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)))) ∧
       ((Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
           (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
           Nat.gcd (Nat.gcd (t_a + 1) (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
         Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
           (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
           Nat.gcd (Nat.gcd (2 * t_a + 3) (u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
        (Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃)))
           (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
           Nat.gcd (Nat.gcd (tbar_a - 1) (2 * r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
         Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)))
           (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
           Nat.gcd (Nat.gcd (2 * tbar_a - 1) (r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1))))) ∧
      (((Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)))
           (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
           Nat.gcd (Nat.gcd (t_a + 2) (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
         Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)))
           (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
           Nat.gcd (Nat.gcd (2 * t_a + 3) (u_c + 2)) (Nat.gcd (2 * p - 1) (2 * q + 1))) ∧
        (Nat.gcd (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)))
           (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
           Nat.gcd (Nat.gcd tbar_a (2 * r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) ∧
         Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)))
           (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
           Nat.gcd (Nat.gcd (2 * tbar_a - 1) r_c) (Nat.gcd (2 * p - 1) (2 * q + 1)))))) ∧
    -- 3. All 12 exact cross-determinants of the inter-layer diagonal sums with (w_p, s_p)
    (((((w_a * b + (w_c * d + P₂)) * s_p =
          (s_a * b + (s_c * d + P₃)) * w_p + p * t_a + q * (u_c + 1) ∧
        ((w_a * b + Q₂) + w_c * d) * s_p =
          ((s_a * b + Q₃) + s_c * d) * w_p + p * (t_a + 1) + q * u_c) ∧
       ((wbar_a * b + (v_c * d + P₂)) * s_p =
          (sbar_a * b + (z_c * d + P₃)) * w_p + p * tbar_a + q * (r_c + 1) ∧
        ((wbar_a * b + Q₂) + v_c * d) * s_p =
          ((sbar_a * b + Q₃) + z_c * d) * w_p + p * (tbar_a + 1) + q * r_c)) ∧
      (((2 * (w_a * b) + (2 * w_c * d + P₂)) * s_p =
          (2 * (s_a * b) + (2 * s_c * d + P₃)) * w_p + p * (2 * t_a) + q * (2 * u_c + 1) ∧
        ((2 * w_a * b + Q₂) + 2 * (w_c * d)) * s_p =
          ((2 * s_a * b + Q₃) + 2 * (s_c * d)) * w_p + p * (2 * t_a + 1) + q * (2 * u_c)) ∧
       ((2 * (wbar_a * b) + (2 * v_c * d + P₂)) * s_p =
          (2 * (sbar_a * b) + (2 * z_c * d + P₃)) * w_p + p * (2 * tbar_a) + q * (2 * r_c + 1) ∧
        ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) * s_p =
          ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) * w_p + p * (2 * tbar_a + 1) + q * (2 * r_c)))) ∧
     (((2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) * s_p =
         (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) * w_p + p * (2 * t_a + 2) + q * (2 * u_c + 1) ∧
       ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) * s_p =
         ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) * w_p + p * (2 * t_a + 1) + q * (2 * u_c + 2)) ∧
      ((2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) * s_p =
         (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) * w_p + p * (2 * tbar_a + 2) + q * (2 * r_c + 1) ∧
       ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) * s_p =
         ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) * w_p + p * (2 * tbar_a + 1) + q * (2 * r_c + 2)))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have h_271 := doubled_remainder_cofactor_coord_bridge_and_two_of_three_law_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_2wbara_Q : 2 * wbar_a * b + Q₂ = Q₂ * (2 * tbar_a - 1) + 2 * wbar_p := h_271.1.1.2.1.1
  have h_2sbara_Q : 2 * sbar_a * b + Q₃ = Q₃ * (2 * tbar_a - 1) + 2 * sbar_p := h_271.1.1.2.1.2
  have h_2vcd_P : 2 * v_c * d + P₂ = P₂ * (2 * r_c - 1) + 2 * v_q := h_271.1.1.2.2.2.1
  have h_2zcd_P : 2 * z_c * d + P₃ = P₃ * (2 * r_c - 1) + 2 * z_q := h_271.1.1.2.2.2.2
  clear h_271
  have h_273 := doubled_cofactor_shift_global_remainder_gcds_and_opposite_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_wbp : (2 * w_a * b + Q₂) + 2 * wbar_p = Q₂ * (2 * t_a + 3) := h_273.1.1.1.1
  have h_u1_sbp : (2 * s_a * b + Q₃) + 2 * sbar_p = Q₃ * (2 * t_a + 3) := h_273.1.1.1.2
  have h_w1_vq : (2 * w_c * d + P₂) + 2 * v_q = P₂ * (2 * u_c + 3) := h_273.1.1.2.2.1.1
  have h_w1_zq : (2 * s_c * d + P₃) + 2 * z_q = P₃ * (2 * u_c + 3) := h_273.1.1.2.2.1.2
  clear h_273
  have h_274 := doubled_cofactor_shift_remainder_and_midpoint_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_det_u1_wp : (2 * w_a * b + Q₂) * s_p = (2 * s_a * b + Q₃) * w_p + (2 * t_a + 1) * p :=
    h_274.1.1.1.1
  have h_det_u2_wp : (2 * wbar_a * b + Q₂) * s_p =
      (2 * sbar_a * b + Q₃) * w_p + (2 * tbar_a + 1) * p := h_274.1.1.1.2
  have h_det_w1_wp : (2 * w_c * d + P₂) * s_p = (2 * s_c * d + P₃) * w_p + (2 * u_c + 1) * q :=
    h_274.1.1.2.1
  have h_det_w2_wp : (2 * v_c * d + P₂) * s_p = (2 * z_c * d + P₃) * w_p + (2 * r_c + 1) * q :=
    h_274.1.1.2.2
  clear h_274
  have h_281 := single_shifted_cofactor_vectors_global_remainder_gcds_and_corner_edge_relations_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1o_wbar_w : (w_a * b + Q₂) + wbar_p = (t_a + 2) * Q₂ := h_281.1.1.1.2.1
  have h_u1o_wbar_s : (s_a * b + Q₃) + sbar_p = (t_a + 2) * Q₃ := h_281.1.1.1.2.2
  have h_u2o_w : wbar_a * b + Q₂ = Q₂ * tbar_a + wbar_p := h_281.1.1.2.1.1
  have h_u2o_s : sbar_a * b + Q₃ = Q₃ * tbar_a + sbar_p := h_281.1.1.2.1.2
  have h_w1o_vq_w : (w_c * d + P₂) + v_q = (u_c + 2) * P₂ := h_281.1.2.1.2.1
  have h_w1o_vq_s : (s_c * d + P₃) + z_q = (u_c + 2) * P₃ := h_281.1.2.1.2.2
  have h_w2o_w : v_c * d + P₂ = P₂ * r_c + v_q := h_281.1.2.2.1.1
  have h_w2o_s : z_c * d + P₃ = P₃ * r_c + z_q := h_281.1.2.2.1.2
  clear h_281
  have h_284 := unshifted_cofactor_vectors_global_remainder_and_corner_edge_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_wab_wbp : w_a * b + wbar_p = (t_a + 1) * Q₂ := h_284.1.1.1.2.1
  have h_sab_sbp : s_a * b + sbar_p = (t_a + 1) * Q₃ := h_284.1.1.1.2.2
  have h_wbara : wbar_a * b = Q₂ * (tbar_a - 1) + wbar_p := h_284.1.1.2.1.1
  have h_sbara : sbar_a * b = Q₃ * (tbar_a - 1) + sbar_p := h_284.1.1.2.1.2
  have h_wcd_vq : w_c * d + v_q = (u_c + 1) * P₂ := h_284.1.2.1.2.1
  have h_scd_zq : s_c * d + z_q = (u_c + 1) * P₃ := h_284.1.2.1.2.2
  have h_vcd : v_c * d = P₂ * (r_c - 1) + v_q := h_284.1.2.2.1.1
  have h_zcd : z_c * d = P₃ * (r_c - 1) + z_q := h_284.1.2.2.1.2
  clear h_284
  have h_292 := three_layer_global_remainder_gcds_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_det_u1z_wp : (w_a * b) * s_p = (s_a * b) * w_p + t_a * p := h_292.2.1.1.1.1.1
  have h_det_u2z_wp : (wbar_a * b) * s_p = (sbar_a * b) * w_p + tbar_a * p := h_292.2.1.1.1.1.2
  have h_det_w1z_wp : (w_c * d) * s_p = (s_c * d) * w_p + u_c * q := h_292.2.1.1.1.2.1
  have h_det_w2z_wp : (v_c * d) * s_p = (z_c * d) * w_p + r_c * q := h_292.2.1.1.1.2.2
  have h_det_u1o_wp : (w_a * b + Q₂) * s_p = (s_a * b + Q₃) * w_p + (t_a + 1) * p :=
    h_292.2.2.1.1.1.1
  have h_det_u2o_wp : (wbar_a * b + Q₂) * s_p = (sbar_a * b + Q₃) * w_p + (tbar_a + 1) * p :=
    h_292.2.2.1.1.1.2
  have h_det_w1o_wp : (w_c * d + P₂) * s_p = (s_c * d + P₃) * w_p + (u_c + 1) * q :=
    h_292.2.2.1.1.2.1
  have h_det_w2o_wp : (v_c * d + P₂) * s_p = (z_c * d + P₃) * w_p + (r_c + 1) * q :=
    h_292.2.2.1.1.2.2
  clear h_292
  have h_cgr := combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_comb : Nat.gcd (wbar_p + v_q) (sbar_p + z_q) = Nat.gcd (2 * p - 1) (2 * q + 1) :=
    h_cgr.1.2.1
  clear h_cgr
  -- 1. All 12 exact shifted inter-layer diagonal lattice decompositions via (wbar_p + v_q, sbar_p + z_q)
  have h_sh_01_u1_w1_w :
      (w_a * b + (w_c * d + P₂)) + (wbar_p + v_q) = Q₂ * (t_a + 1) + P₂ * (u_c + 2) := by
    calc (w_a * b + (w_c * d + P₂)) + (wbar_p + v_q)
        = (w_a * b + wbar_p) + ((w_c * d + P₂) + v_q) := by ring
      _ = (t_a + 1) * Q₂ + (u_c + 2) * P₂ := by rw [h_wab_wbp, h_w1o_vq_w]
      _ = Q₂ * (t_a + 1) + P₂ * (u_c + 2) := by ring
  have h_sh_01_u1_w1_s :
      (s_a * b + (s_c * d + P₃)) + (sbar_p + z_q) = Q₃ * (t_a + 1) + P₃ * (u_c + 2) := by
    calc (s_a * b + (s_c * d + P₃)) + (sbar_p + z_q)
        = (s_a * b + sbar_p) + ((s_c * d + P₃) + z_q) := by ring
      _ = (t_a + 1) * Q₃ + (u_c + 2) * P₃ := by rw [h_sab_sbp, h_w1o_vq_s]
      _ = Q₃ * (t_a + 1) + P₃ * (u_c + 2) := by ring
  have h_sh_10_u1_w1_w :
      ((w_a * b + Q₂) + w_c * d) + (wbar_p + v_q) = Q₂ * (t_a + 2) + P₂ * (u_c + 1) := by
    calc ((w_a * b + Q₂) + w_c * d) + (wbar_p + v_q)
        = ((w_a * b + Q₂) + wbar_p) + (w_c * d + v_q) := by ring
      _ = (t_a + 2) * Q₂ + (u_c + 1) * P₂ := by rw [h_u1o_wbar_w, h_wcd_vq]
      _ = Q₂ * (t_a + 2) + P₂ * (u_c + 1) := by ring
  have h_sh_10_u1_w1_s :
      ((s_a * b + Q₃) + s_c * d) + (sbar_p + z_q) = Q₃ * (t_a + 2) + P₃ * (u_c + 1) := by
    calc ((s_a * b + Q₃) + s_c * d) + (sbar_p + z_q)
        = ((s_a * b + Q₃) + sbar_p) + (s_c * d + z_q) := by ring
      _ = (t_a + 2) * Q₃ + (u_c + 1) * P₃ := by rw [h_u1o_wbar_s, h_scd_zq]
      _ = Q₃ * (t_a + 2) + P₃ * (u_c + 1) := by ring
  have h_sh_01_u2_w2_w :
      wbar_a * b + (v_c * d + P₂) = (Q₂ * (tbar_a - 1) + P₂ * r_c) + (wbar_p + v_q) := by
    calc wbar_a * b + (v_c * d + P₂)
        = (Q₂ * (tbar_a - 1) + wbar_p) + (P₂ * r_c + v_q) := by rw [h_wbara, h_w2o_w]
      _ = (Q₂ * (tbar_a - 1) + P₂ * r_c) + (wbar_p + v_q) := by ring
  have h_sh_01_u2_w2_s :
      sbar_a * b + (z_c * d + P₃) = (Q₃ * (tbar_a - 1) + P₃ * r_c) + (sbar_p + z_q) := by
    calc sbar_a * b + (z_c * d + P₃)
        = (Q₃ * (tbar_a - 1) + sbar_p) + (P₃ * r_c + z_q) := by rw [h_sbara, h_w2o_s]
      _ = (Q₃ * (tbar_a - 1) + P₃ * r_c) + (sbar_p + z_q) := by ring
  have h_sh_10_u2_w2_w :
      (wbar_a * b + Q₂) + v_c * d = (Q₂ * tbar_a + P₂ * (r_c - 1)) + (wbar_p + v_q) := by
    calc (wbar_a * b + Q₂) + v_c * d
        = (Q₂ * tbar_a + wbar_p) + (P₂ * (r_c - 1) + v_q) := by rw [h_u2o_w, h_vcd]
      _ = (Q₂ * tbar_a + P₂ * (r_c - 1)) + (wbar_p + v_q) := by ring
  have h_sh_10_u2_w2_s :
      (sbar_a * b + Q₃) + z_c * d = (Q₃ * tbar_a + P₃ * (r_c - 1)) + (sbar_p + z_q) := by
    calc (sbar_a * b + Q₃) + z_c * d
        = (Q₃ * tbar_a + sbar_p) + (P₃ * (r_c - 1) + z_q) := by rw [h_u2o_s, h_zcd]
      _ = (Q₃ * tbar_a + P₃ * (r_c - 1)) + (sbar_p + z_q) := by ring
  have h_sh_02_u1_w1_w :
      (2 * (w_a * b) + (2 * w_c * d + P₂)) + 2 * (wbar_p + v_q) =
        Q₂ * (2 * (t_a + 1)) + P₂ * (2 * u_c + 3) := by
    calc (2 * (w_a * b) + (2 * w_c * d + P₂)) + 2 * (wbar_p + v_q)
        = 2 * (w_a * b + wbar_p) + ((2 * w_c * d + P₂) + 2 * v_q) := by ring
      _ = 2 * ((t_a + 1) * Q₂) + P₂ * (2 * u_c + 3) := by rw [h_wab_wbp, h_w1_vq]
      _ = Q₂ * (2 * (t_a + 1)) + P₂ * (2 * u_c + 3) := by ring
  have h_sh_02_u1_w1_s :
      (2 * (s_a * b) + (2 * s_c * d + P₃)) + 2 * (sbar_p + z_q) =
        Q₃ * (2 * (t_a + 1)) + P₃ * (2 * u_c + 3) := by
    calc (2 * (s_a * b) + (2 * s_c * d + P₃)) + 2 * (sbar_p + z_q)
        = 2 * (s_a * b + sbar_p) + ((2 * s_c * d + P₃) + 2 * z_q) := by ring
      _ = 2 * ((t_a + 1) * Q₃) + P₃ * (2 * u_c + 3) := by rw [h_sab_sbp, h_w1_zq]
      _ = Q₃ * (2 * (t_a + 1)) + P₃ * (2 * u_c + 3) := by ring
  have h_sh_20_u1_w1_w :
      ((2 * w_a * b + Q₂) + 2 * (w_c * d)) + 2 * (wbar_p + v_q) =
        Q₂ * (2 * t_a + 3) + P₂ * (2 * (u_c + 1)) := by
    calc ((2 * w_a * b + Q₂) + 2 * (w_c * d)) + 2 * (wbar_p + v_q)
        = ((2 * w_a * b + Q₂) + 2 * wbar_p) + 2 * (w_c * d + v_q) := by ring
      _ = Q₂ * (2 * t_a + 3) + 2 * ((u_c + 1) * P₂) := by rw [h_u1_wbp, h_wcd_vq]
      _ = Q₂ * (2 * t_a + 3) + P₂ * (2 * (u_c + 1)) := by ring
  have h_sh_20_u1_w1_s :
      ((2 * s_a * b + Q₃) + 2 * (s_c * d)) + 2 * (sbar_p + z_q) =
        Q₃ * (2 * t_a + 3) + P₃ * (2 * (u_c + 1)) := by
    calc ((2 * s_a * b + Q₃) + 2 * (s_c * d)) + 2 * (sbar_p + z_q)
        = ((2 * s_a * b + Q₃) + 2 * sbar_p) + 2 * (s_c * d + z_q) := by ring
      _ = Q₃ * (2 * t_a + 3) + 2 * ((u_c + 1) * P₃) := by rw [h_u1_sbp, h_scd_zq]
      _ = Q₃ * (2 * t_a + 3) + P₃ * (2 * (u_c + 1)) := by ring
  have h_sh_02_u2_w2_w :
      2 * (wbar_a * b) + (2 * v_c * d + P₂) =
        (Q₂ * (2 * (tbar_a - 1)) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) := by
    calc 2 * (wbar_a * b) + (2 * v_c * d + P₂)
        = 2 * (Q₂ * (tbar_a - 1) + wbar_p) + (P₂ * (2 * r_c - 1) + 2 * v_q) := by
          rw [h_wbara, h_2vcd_P]
      _ = (Q₂ * (2 * (tbar_a - 1)) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) := by ring
  have h_sh_02_u2_w2_s :
      2 * (sbar_a * b) + (2 * z_c * d + P₃) =
        (Q₃ * (2 * (tbar_a - 1)) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q) := by
    calc 2 * (sbar_a * b) + (2 * z_c * d + P₃)
        = 2 * (Q₃ * (tbar_a - 1) + sbar_p) + (P₃ * (2 * r_c - 1) + 2 * z_q) := by
          rw [h_sbara, h_2zcd_P]
      _ = (Q₃ * (2 * (tbar_a - 1)) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q) := by ring
  have h_sh_20_u2_w2_w :
      (2 * wbar_a * b + Q₂) + 2 * (v_c * d) =
        (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * (r_c - 1))) + 2 * (wbar_p + v_q) := by
    calc (2 * wbar_a * b + Q₂) + 2 * (v_c * d)
        = (Q₂ * (2 * tbar_a - 1) + 2 * wbar_p) + 2 * (P₂ * (r_c - 1) + v_q) := by
          rw [h_2wbara_Q, h_vcd]
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * (r_c - 1))) + 2 * (wbar_p + v_q) := by ring
  have h_sh_20_u2_w2_s :
      (2 * sbar_a * b + Q₃) + 2 * (z_c * d) =
        (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * (r_c - 1))) + 2 * (sbar_p + z_q) := by
    calc (2 * sbar_a * b + Q₃) + 2 * (z_c * d)
        = (Q₃ * (2 * tbar_a - 1) + 2 * sbar_p) + 2 * (P₃ * (r_c - 1) + z_q) := by
          rw [h_2sbara_Q, h_zcd]
      _ = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * (r_c - 1))) + 2 * (sbar_p + z_q) := by ring
  have h_sh_12_u1_w1_w :
      (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) + 2 * (wbar_p + v_q) =
        Q₂ * (2 * (t_a + 2)) + P₂ * (2 * u_c + 3) := by
    calc (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) + 2 * (wbar_p + v_q)
        = 2 * ((w_a * b + Q₂) + wbar_p) + ((2 * w_c * d + P₂) + 2 * v_q) := by ring
      _ = 2 * ((t_a + 2) * Q₂) + P₂ * (2 * u_c + 3) := by rw [h_u1o_wbar_w, h_w1_vq]
      _ = Q₂ * (2 * (t_a + 2)) + P₂ * (2 * u_c + 3) := by ring
  have h_sh_12_u1_w1_s :
      (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) + 2 * (sbar_p + z_q) =
        Q₃ * (2 * (t_a + 2)) + P₃ * (2 * u_c + 3) := by
    calc (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) + 2 * (sbar_p + z_q)
        = 2 * ((s_a * b + Q₃) + sbar_p) + ((2 * s_c * d + P₃) + 2 * z_q) := by ring
      _ = 2 * ((t_a + 2) * Q₃) + P₃ * (2 * u_c + 3) := by rw [h_u1o_wbar_s, h_w1_zq]
      _ = Q₃ * (2 * (t_a + 2)) + P₃ * (2 * u_c + 3) := by ring
  have h_sh_21_u1_w1_w :
      ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) + 2 * (wbar_p + v_q) =
        Q₂ * (2 * t_a + 3) + P₂ * (2 * (u_c + 2)) := by
    calc ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) + 2 * (wbar_p + v_q)
        = ((2 * w_a * b + Q₂) + 2 * wbar_p) + 2 * ((w_c * d + P₂) + v_q) := by ring
      _ = Q₂ * (2 * t_a + 3) + 2 * ((u_c + 2) * P₂) := by rw [h_u1_wbp, h_w1o_vq_w]
      _ = Q₂ * (2 * t_a + 3) + P₂ * (2 * (u_c + 2)) := by ring
  have h_sh_21_u1_w1_s :
      ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) + 2 * (sbar_p + z_q) =
        Q₃ * (2 * t_a + 3) + P₃ * (2 * (u_c + 2)) := by
    calc ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) + 2 * (sbar_p + z_q)
        = ((2 * s_a * b + Q₃) + 2 * sbar_p) + 2 * ((s_c * d + P₃) + z_q) := by ring
      _ = Q₃ * (2 * t_a + 3) + 2 * ((u_c + 2) * P₃) := by rw [h_u1_sbp, h_w1o_vq_s]
      _ = Q₃ * (2 * t_a + 3) + P₃ * (2 * (u_c + 2)) := by ring
  have h_sh_12_u2_w2_w :
      2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂) =
        (Q₂ * (2 * tbar_a) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) := by
    calc 2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)
        = 2 * (Q₂ * tbar_a + wbar_p) + (P₂ * (2 * r_c - 1) + 2 * v_q) := by rw [h_u2o_w, h_2vcd_P]
      _ = (Q₂ * (2 * tbar_a) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) := by ring
  have h_sh_12_u2_w2_s :
      2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃) =
        (Q₃ * (2 * tbar_a) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q) := by
    calc 2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)
        = 2 * (Q₃ * tbar_a + sbar_p) + (P₃ * (2 * r_c - 1) + 2 * z_q) := by rw [h_u2o_s, h_2zcd_P]
      _ = (Q₃ * (2 * tbar_a) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q) := by ring
  have h_sh_21_u2_w2_w :
      (2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂) =
        (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c)) + 2 * (wbar_p + v_q) := by
    calc (2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)
        = (Q₂ * (2 * tbar_a - 1) + 2 * wbar_p) + 2 * (P₂ * r_c + v_q) := by rw [h_2wbara_Q, h_w2o_w]
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c)) + 2 * (wbar_p + v_q) := by ring
  have h_sh_21_u2_w2_s :
      (2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃) =
        (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c)) + 2 * (sbar_p + z_q) := by
    calc (2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)
        = (Q₃ * (2 * tbar_a - 1) + 2 * sbar_p) + 2 * (P₃ * r_c + z_q) := by rw [h_2sbara_Q, h_w2o_s]
      _ = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c)) + 2 * (sbar_p + z_q) := by ring
  -- 2. All 12 exact joint GCDs of the inter-layer diagonal sums with (wbar_p + v_q, sbar_p + z_q)
  have h_gcd_sl2 : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    have hu_id : (Q₂ * u + P₂ * v) * P₃ = (Q₃ * u + P₃ * v) * P₂ + u := by
      calc (Q₂ * u + P₂ * v) * P₃ = (P₃ * Q₂) * u + P₂ * P₃ * v := by ring
        _ = (Q₃ * P₂ + 1) * u + P₂ * P₃ * v := by rw [h_det3]
        _ = (Q₃ * u + P₃ * v) * P₂ + u := by ring
    have hv_id : (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := by
      calc (Q₃ * u + P₃ * v) * Q₂ = Q₂ * Q₃ * u + (P₃ * Q₂) * v := by ring
        _ = Q₂ * Q₃ * u + (Q₃ * P₂ + 1) * v := by rw [h_det3]
        _ = (Q₂ * u + P₂ * v) * Q₃ + v := by ring
    apply Nat.dvd_antisymm
    · have hX : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ Q₂ * u + P₂ * v :=
        Nat.gcd_dvd_left _ _
      have hY : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ Q₃ * u + P₃ * v :=
        Nat.gcd_dvd_right _ _
      have hu : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ u :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hY P₂)).mp (hu_id ▸ dvd_mul_of_dvd_left hX P₃)
      have hv : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ v :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hX Q₃)).mp (hv_id ▸ dvd_mul_of_dvd_left hY Q₂)
      exact Nat.dvd_gcd hu hv
    · exact Nat.dvd_gcd
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₂)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₂))
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₃)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₃))
  have h_shift_eq : ∀ X Y C_w C_s k : ℕ,
      Nat.gcd (Nat.gcd (X + k * C_w) (Y + k * C_s)) (Nat.gcd C_w C_s) =
        Nat.gcd (Nat.gcd X Y) (Nat.gcd C_w C_s) := by
    intro X Y C_w C_s k
    apply Nat.dvd_antisymm
    · have hX : Nat.gcd (Nat.gcd (X + k * C_w) (Y + k * C_s)) (Nat.gcd C_w C_s) ∣ X :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_right
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) k)).mp
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      have hY : Nat.gcd (Nat.gcd (X + k * C_w) (Y + k * C_s)) (Nat.gcd C_w C_s) ∣ Y :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_right
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) k)).mp
          (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
      exact Nat.dvd_gcd (Nat.dvd_gcd hX hY) (Nat.gcd_dvd_right _ _)
    · have hX : Nat.gcd (Nat.gcd X Y) (Nat.gcd C_w C_s) ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY : Nat.gcd (Nat.gcd X Y) (Nat.gcd C_w C_s) ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hCw : Nat.gcd (Nat.gcd X Y) (Nat.gcd C_w C_s) ∣ C_w :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hCs : Nat.gcd (Nat.gcd X Y) (Nat.gcd C_w C_s) ∣ C_s :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_add hX (dvd_mul_of_dvd_right hCw k))
          (dvd_add hY (dvd_mul_of_dvd_right hCs k)))
        (Nat.gcd_dvd_right _ _)
  have h_jg_add : ∀ X Y u v k : ℕ,
      X + k * (wbar_p + v_q) = Q₂ * u + P₂ * v →
      Y + k * (sbar_p + z_q) = Q₃ * u + P₃ * v →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    intro X Y u v k hX hY
    rw [← h_shift_eq X Y (wbar_p + v_q) (sbar_p + z_q) k, hX, hY, h_gcd_sl2, h_gcd_comb]
  have h_jg_sub : ∀ X Y u v k : ℕ,
      X = (Q₂ * u + P₂ * v) + k * (wbar_p + v_q) →
      Y = (Q₃ * u + P₃ * v) + k * (sbar_p + z_q) →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd u v) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    intro X Y u v k hX hY
    rw [hX, hY, h_shift_eq _ _ (wbar_p + v_q) (sbar_p + z_q) k, h_gcd_sl2, h_gcd_comb]
  have h_cop_2_odd_p : ∀ m : ℕ, Nat.Coprime 2 (2 * m + 3) := by
    intro m
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have h2 : Nat.gcd 2 (2 * m + 3) ∣ 2 * (m + 1) :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) (m + 1)
    have h2m3 : Nat.gcd 2 (2 * m + 3) ∣ 2 * (m + 1) + 1 := by
      have h_eq : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
      rw [h_eq]; exact Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right h2).mp h2m3
  have h_gcd_2u_2v3 : ∀ u v : ℕ, Nat.gcd (2 * u) (2 * v + 3) = Nat.gcd u (2 * v + 3) := by
    intro u v
    exact (h_cop_2_odd_p v).gcd_mul_left_cancel u
  have h_gcd_2u3_2v : ∀ u v : ℕ, Nat.gcd (2 * u + 3) (2 * v) = Nat.gcd (2 * u + 3) v := by
    intro u v
    rw [Nat.gcd_comm, h_gcd_2u_2v3, Nat.gcd_comm]
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_2tbar_pos : 1 ≤ 2 * tbar_a := le_trans htbar_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2tbar1 : 2 * tbar_a - 1 + 1 = 2 * tbar_a := Nat.sub_add_cancel h_2tbar_pos
  have h_2r1 : 2 * r_c - 1 + 1 = 2 * r_c :=
    Nat.sub_add_cancel (le_trans hr_pos (Nat.le_mul_of_pos_left _ (by decide)))
  have h_cop_2_2tbar1 : Nat.Coprime 2 (2 * tbar_a - 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have h2 : Nat.gcd 2 (2 * tbar_a - 1) ∣ 2 * tbar_a :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) tbar_a
    have h2t1 : Nat.gcd 2 (2 * tbar_a - 1) ∣ 2 * tbar_a - 1 := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right h2t1).mp (h_2tbar1.symm ▸ h2)
  have h_cop_2_2r1 : Nat.Coprime 2 (2 * r_c - 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have h2 : Nat.gcd 2 (2 * r_c - 1) ∣ 2 * r_c :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) r_c
    have h2r : Nat.gcd 2 (2 * r_c - 1) ∣ 2 * r_c - 1 := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right h2r).mp (h_2r1.symm ▸ h2)
  have h_gcd_2u_2r1 : ∀ u : ℕ, Nat.gcd (2 * u) (2 * r_c - 1) = Nat.gcd u (2 * r_c - 1) := by
    intro u
    exact h_cop_2_2r1.gcd_mul_left_cancel u
  have h_gcd_2tbar1_2v : ∀ v : ℕ, Nat.gcd (2 * tbar_a - 1) (2 * v) = Nat.gcd (2 * tbar_a - 1) v := by
    intro v
    rw [Nat.gcd_comm, h_cop_2_2tbar1.gcd_mul_left_cancel v, Nat.gcd_comm]
  have h_jg_01_u1_w1 := h_jg_add (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃)) (t_a + 1) (u_c + 2) 1
    (by rw [one_mul]; exact h_sh_01_u1_w1_w) (by rw [one_mul]; exact h_sh_01_u1_w1_s)
  have h_jg_10_u1_w1 := h_jg_add ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d) (t_a + 2) (u_c + 1) 1
    (by rw [one_mul]; exact h_sh_10_u1_w1_w) (by rw [one_mul]; exact h_sh_10_u1_w1_s)
  have h_jg_01_u2_w2 := h_jg_sub (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃)) (tbar_a - 1) r_c 1
    (by rw [one_mul]; exact h_sh_01_u2_w2_w) (by rw [one_mul]; exact h_sh_01_u2_w2_s)
  have h_jg_10_u2_w2 := h_jg_sub ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d) tbar_a (r_c - 1) 1
    (by rw [one_mul]; exact h_sh_10_u2_w2_w) (by rw [one_mul]; exact h_sh_10_u2_w2_s)
  have h_jg_02_u1_w1 :
      Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
        (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (t_a + 1) (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [h_jg_add _ _ (2 * (t_a + 1)) (2 * u_c + 3) 2 h_sh_02_u1_w1_w h_sh_02_u1_w1_s, h_gcd_2u_2v3]
  have h_jg_20_u1_w1 :
      Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
        (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (2 * t_a + 3) (u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [h_jg_add _ _ (2 * t_a + 3) (2 * (u_c + 1)) 2 h_sh_20_u1_w1_w h_sh_20_u1_w1_s, h_gcd_2u3_2v]
  have h_jg_02_u2_w2 :
      Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃)))
        (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (tbar_a - 1) (2 * r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [h_jg_sub _ _ (2 * (tbar_a - 1)) (2 * r_c - 1) 2 h_sh_02_u2_w2_w h_sh_02_u2_w2_s,
        h_gcd_2u_2r1]
  have h_jg_20_u2_w2 :
      Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)))
        (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (2 * tbar_a - 1) (r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [h_jg_sub _ _ (2 * tbar_a - 1) (2 * (r_c - 1)) 2 h_sh_20_u2_w2_w h_sh_20_u2_w2_s,
        h_gcd_2tbar1_2v]
  have h_jg_12_u1_w1 :
      Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)))
        (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (t_a + 2) (2 * u_c + 3)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [h_jg_add _ _ (2 * (t_a + 2)) (2 * u_c + 3) 2 h_sh_12_u1_w1_w h_sh_12_u1_w1_s, h_gcd_2u_2v3]
  have h_jg_21_u1_w1 :
      Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)))
        (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (2 * t_a + 3) (u_c + 2)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [h_jg_add _ _ (2 * t_a + 3) (2 * (u_c + 2)) 2 h_sh_21_u1_w1_w h_sh_21_u1_w1_s, h_gcd_2u3_2v]
  have h_jg_12_u2_w2 :
      Nat.gcd (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)))
        (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd tbar_a (2 * r_c - 1)) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [h_jg_sub _ _ (2 * tbar_a) (2 * r_c - 1) 2 h_sh_12_u2_w2_w h_sh_12_u2_w2_s, h_gcd_2u_2r1]
  have h_jg_21_u2_w2 :
      Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)))
        (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) =
        Nat.gcd (Nat.gcd (2 * tbar_a - 1) r_c) (Nat.gcd (2 * p - 1) (2 * q + 1)) := by
    rw [h_jg_sub _ _ (2 * tbar_a - 1) (2 * r_c) 2 h_sh_21_u2_w2_w h_sh_21_u2_w2_s, h_gcd_2tbar1_2v]
  -- 3. All 12 exact cross-determinants of the inter-layer diagonal sums with (w_p, s_p)
  have h_det_01_u1_w1 :
      (w_a * b + (w_c * d + P₂)) * s_p =
        (s_a * b + (s_c * d + P₃)) * w_p + p * t_a + q * (u_c + 1) := by
    calc (w_a * b + (w_c * d + P₂)) * s_p
        = (w_a * b) * s_p + (w_c * d + P₂) * s_p := by ring
      _ = ((s_a * b) * w_p + t_a * p) + ((s_c * d + P₃) * w_p + (u_c + 1) * q) := by
          rw [h_det_u1z_wp, h_det_w1o_wp]
      _ = (s_a * b + (s_c * d + P₃)) * w_p + p * t_a + q * (u_c + 1) := by ring
  have h_det_10_u1_w1 :
      ((w_a * b + Q₂) + w_c * d) * s_p =
        ((s_a * b + Q₃) + s_c * d) * w_p + p * (t_a + 1) + q * u_c := by
    calc ((w_a * b + Q₂) + w_c * d) * s_p
        = (w_a * b + Q₂) * s_p + (w_c * d) * s_p := by ring
      _ = ((s_a * b + Q₃) * w_p + (t_a + 1) * p) + ((s_c * d) * w_p + u_c * q) := by
          rw [h_det_u1o_wp, h_det_w1z_wp]
      _ = ((s_a * b + Q₃) + s_c * d) * w_p + p * (t_a + 1) + q * u_c := by ring
  have h_det_01_u2_w2 :
      (wbar_a * b + (v_c * d + P₂)) * s_p =
        (sbar_a * b + (z_c * d + P₃)) * w_p + p * tbar_a + q * (r_c + 1) := by
    calc (wbar_a * b + (v_c * d + P₂)) * s_p
        = (wbar_a * b) * s_p + (v_c * d + P₂) * s_p := by ring
      _ = ((sbar_a * b) * w_p + tbar_a * p) + ((z_c * d + P₃) * w_p + (r_c + 1) * q) := by
          rw [h_det_u2z_wp, h_det_w2o_wp]
      _ = (sbar_a * b + (z_c * d + P₃)) * w_p + p * tbar_a + q * (r_c + 1) := by ring
  have h_det_10_u2_w2 :
      ((wbar_a * b + Q₂) + v_c * d) * s_p =
        ((sbar_a * b + Q₃) + z_c * d) * w_p + p * (tbar_a + 1) + q * r_c := by
    calc ((wbar_a * b + Q₂) + v_c * d) * s_p
        = (wbar_a * b + Q₂) * s_p + (v_c * d) * s_p := by ring
      _ = ((sbar_a * b + Q₃) * w_p + (tbar_a + 1) * p) + ((z_c * d) * w_p + r_c * q) := by
          rw [h_det_u2o_wp, h_det_w2z_wp]
      _ = ((sbar_a * b + Q₃) + z_c * d) * w_p + p * (tbar_a + 1) + q * r_c := by ring
  have h_det_02_u1_w1 :
      (2 * (w_a * b) + (2 * w_c * d + P₂)) * s_p =
        (2 * (s_a * b) + (2 * s_c * d + P₃)) * w_p + p * (2 * t_a) + q * (2 * u_c + 1) := by
    calc (2 * (w_a * b) + (2 * w_c * d + P₂)) * s_p
        = 2 * ((w_a * b) * s_p) + (2 * w_c * d + P₂) * s_p := by ring
      _ = 2 * ((s_a * b) * w_p + t_a * p) + ((2 * s_c * d + P₃) * w_p + (2 * u_c + 1) * q) := by
          rw [h_det_u1z_wp, h_det_w1_wp]
      _ = (2 * (s_a * b) + (2 * s_c * d + P₃)) * w_p + p * (2 * t_a) + q * (2 * u_c + 1) := by ring
  have h_det_20_u1_w1 :
      ((2 * w_a * b + Q₂) + 2 * (w_c * d)) * s_p =
        ((2 * s_a * b + Q₃) + 2 * (s_c * d)) * w_p + p * (2 * t_a + 1) + q * (2 * u_c) := by
    calc ((2 * w_a * b + Q₂) + 2 * (w_c * d)) * s_p
        = (2 * w_a * b + Q₂) * s_p + 2 * ((w_c * d) * s_p) := by ring
      _ = ((2 * s_a * b + Q₃) * w_p + (2 * t_a + 1) * p) + 2 * ((s_c * d) * w_p + u_c * q) := by
          rw [h_det_u1_wp, h_det_w1z_wp]
      _ = ((2 * s_a * b + Q₃) + 2 * (s_c * d)) * w_p + p * (2 * t_a + 1) + q * (2 * u_c) := by ring
  have h_det_02_u2_w2 :
      (2 * (wbar_a * b) + (2 * v_c * d + P₂)) * s_p =
        (2 * (sbar_a * b) + (2 * z_c * d + P₃)) * w_p + p * (2 * tbar_a) + q * (2 * r_c + 1) := by
    calc (2 * (wbar_a * b) + (2 * v_c * d + P₂)) * s_p
        = 2 * ((wbar_a * b) * s_p) + (2 * v_c * d + P₂) * s_p := by ring
      _ = 2 * ((sbar_a * b) * w_p + tbar_a * p) + ((2 * z_c * d + P₃) * w_p + (2 * r_c + 1) * q) := by
          rw [h_det_u2z_wp, h_det_w2_wp]
      _ = (2 * (sbar_a * b) + (2 * z_c * d + P₃)) * w_p + p * (2 * tbar_a) + q * (2 * r_c + 1) := by ring
  have h_det_20_u2_w2 :
      ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) * s_p =
        ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) * w_p + p * (2 * tbar_a + 1) + q * (2 * r_c) := by
    calc ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) * s_p
        = (2 * wbar_a * b + Q₂) * s_p + 2 * ((v_c * d) * s_p) := by ring
      _ = ((2 * sbar_a * b + Q₃) * w_p + (2 * tbar_a + 1) * p) + 2 * ((z_c * d) * w_p + r_c * q) := by
          rw [h_det_u2_wp, h_det_w2z_wp]
      _ = ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) * w_p + p * (2 * tbar_a + 1) + q * (2 * r_c) := by ring
  have h_det_12_u1_w1 :
      (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) * s_p =
        (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) * w_p + p * (2 * t_a + 2) + q * (2 * u_c + 1) := by
    calc (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) * s_p
        = 2 * ((w_a * b + Q₂) * s_p) + (2 * w_c * d + P₂) * s_p := by ring
      _ = 2 * ((s_a * b + Q₃) * w_p + (t_a + 1) * p) +
          ((2 * s_c * d + P₃) * w_p + (2 * u_c + 1) * q) := by rw [h_det_u1o_wp, h_det_w1_wp]
      _ = (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) * w_p + p * (2 * t_a + 2) + q * (2 * u_c + 1) := by ring
  have h_det_21_u1_w1 :
      ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) * s_p =
        ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) * w_p + p * (2 * t_a + 1) + q * (2 * u_c + 2) := by
    calc ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) * s_p
        = (2 * w_a * b + Q₂) * s_p + 2 * ((w_c * d + P₂) * s_p) := by ring
      _ = ((2 * s_a * b + Q₃) * w_p + (2 * t_a + 1) * p) +
          2 * ((s_c * d + P₃) * w_p + (u_c + 1) * q) := by rw [h_det_u1_wp, h_det_w1o_wp]
      _ = ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) * w_p + p * (2 * t_a + 1) + q * (2 * u_c + 2) := by ring
  have h_det_12_u2_w2 :
      (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) * s_p =
        (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) * w_p + p * (2 * tbar_a + 2) + q * (2 * r_c + 1) := by
    calc (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) * s_p
        = 2 * ((wbar_a * b + Q₂) * s_p) + (2 * v_c * d + P₂) * s_p := by ring
      _ = 2 * ((sbar_a * b + Q₃) * w_p + (tbar_a + 1) * p) +
          ((2 * z_c * d + P₃) * w_p + (2 * r_c + 1) * q) := by rw [h_det_u2o_wp, h_det_w2_wp]
      _ = (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) * w_p + p * (2 * tbar_a + 2) + q * (2 * r_c + 1) := by ring
  have h_det_21_u2_w2 :
      ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) * s_p =
        ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) * w_p + p * (2 * tbar_a + 1) + q * (2 * r_c + 2) := by
    calc ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) * s_p
        = (2 * wbar_a * b + Q₂) * s_p + 2 * ((v_c * d + P₂) * s_p) := by ring
      _ = ((2 * sbar_a * b + Q₃) * w_p + (2 * tbar_a + 1) * p) +
          2 * ((z_c * d + P₃) * w_p + (r_c + 1) * q) := by rw [h_det_u2_wp, h_det_w2o_wp]
      _ = ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) * w_p + p * (2 * tbar_a + 1) + q * (2 * r_c + 2) := by ring
  exact ⟨⟨⟨⟨⟨⟨h_sh_01_u1_w1_w, h_sh_01_u1_w1_s⟩, ⟨h_sh_10_u1_w1_w, h_sh_10_u1_w1_s⟩⟩,
            ⟨⟨h_sh_01_u2_w2_w, h_sh_01_u2_w2_s⟩, ⟨h_sh_10_u2_w2_w, h_sh_10_u2_w2_s⟩⟩⟩,
           ⟨⟨⟨h_sh_02_u1_w1_w, h_sh_02_u1_w1_s⟩, ⟨h_sh_20_u1_w1_w, h_sh_20_u1_w1_s⟩⟩,
            ⟨⟨h_sh_02_u2_w2_w, h_sh_02_u2_w2_s⟩, ⟨h_sh_20_u2_w2_w, h_sh_20_u2_w2_s⟩⟩⟩⟩,
          ⟨⟨⟨h_sh_12_u1_w1_w, h_sh_12_u1_w1_s⟩, ⟨h_sh_21_u1_w1_w, h_sh_21_u1_w1_s⟩⟩,
           ⟨⟨h_sh_12_u2_w2_w, h_sh_12_u2_w2_s⟩, ⟨h_sh_21_u2_w2_w, h_sh_21_u2_w2_s⟩⟩⟩⟩,
         ⟨⟨⟨⟨h_jg_01_u1_w1, h_jg_10_u1_w1⟩, ⟨h_jg_01_u2_w2, h_jg_10_u2_w2⟩⟩,
           ⟨⟨h_jg_02_u1_w1, h_jg_20_u1_w1⟩, ⟨h_jg_02_u2_w2, h_jg_20_u2_w2⟩⟩⟩,
          ⟨⟨h_jg_12_u1_w1, h_jg_21_u1_w1⟩, ⟨h_jg_12_u2_w2, h_jg_21_u2_w2⟩⟩⟩,
         ⟨⟨⟨⟨h_det_01_u1_w1, h_det_10_u1_w1⟩, ⟨h_det_01_u2_w2, h_det_10_u2_w2⟩⟩,
           ⟨⟨h_det_02_u1_w1, h_det_20_u1_w1⟩, ⟨h_det_02_u2_w2, h_det_20_u2_w2⟩⟩⟩,
          ⟨⟨h_det_12_u1_w1, h_det_21_u1_w1⟩, ⟨h_det_12_u2_w2, h_det_21_u2_w2⟩⟩⟩⟩

/-- **Three-Layer Universal Remainder Cross-Determinants and Inter-Layer Remainder Bridges**:
    Under the hypotheses of `three_layer_inter_layer_diagonal_cross_determinants_and_shifted_gcds_of_lt_Q₃`:
    -- 1. Universal lattice cross-determinants with all four global remainder vectors:
       For every `u, v : ℕ` and `L(u, v) = (Q₂ * u + P₂ * v, Q₃ * u + P₃ * v)`:
       - `(Q₂ * u + P₂ * v) * s_p = (Q₃ * u + P₃ * v) * w_p + p * u + q * v`
       - `(Q₂ * u + P₂ * v) * sbar_p + p * u + (q + 1) * v = (Q₃ * u + P₃ * v) * wbar_p`
       - `(Q₂ * u + P₂ * v) * z_q + (p - 1) * u + q * v = (Q₃ * u + P₃ * v) * v_q`
       - `(Q₂ * u + P₂ * v) * (sbar_p + z_q) + (2 * p - 1) * u + (2 * q + 1) * v = (Q₃ * u + P₃ * v) * (wbar_p + v_q)`
    2. **All 12 exact cross-determinants of the inter-layer diagonal sums with `(wbar_p + v_q, sbar_p + z_q)`**
       across `(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)` (where the shift `± k * (wbar_p + v_q, sbar_p + z_q)` cancels identically).
    3. **All 24 exact cross-determinants of the inter-layer anti-diagonal sums with `(w_p, s_p)` and `(wbar_p + v_q, sbar_p + z_q)`**
       across `(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)`. -/
theorem three_layer_universal_remainder_and_inter_layer_cross_determinants_of_lt_Q₃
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
    -- 1. Universal lattice cross-determinants with all four global remainder vectors
    ((∀ u v : ℕ,
        ((Q₂ * u + P₂ * v) * s_p = (Q₃ * u + P₃ * v) * w_p + p * u + q * v ∧
         (Q₂ * u + P₂ * v) * sbar_p + p * u + (q + 1) * v = (Q₃ * u + P₃ * v) * wbar_p) ∧
        ((Q₂ * u + P₂ * v) * z_q + (p - 1) * u + q * v = (Q₃ * u + P₃ * v) * v_q ∧
         (Q₂ * u + P₂ * v) * (sbar_p + z_q) + (2 * p - 1) * u + (2 * q + 1) * v =
           (Q₃ * u + P₃ * v) * (wbar_p + v_q))) ∧
      -- 2. All 12 exact cross-determinants of the inter-layer diagonal sums with (wbar_p + v_q, sbar_p + z_q)
      (((((w_a * b + (w_c * d + P₂)) * (sbar_p + z_q) + (2 * p - 1) * (t_a + 1) + (2 * q + 1) * (u_c + 2) =
            (s_a * b + (s_c * d + P₃)) * (wbar_p + v_q) ∧
          ((w_a * b + Q₂) + w_c * d) * (sbar_p + z_q) + (2 * p - 1) * (t_a + 2) + (2 * q + 1) * (u_c + 1) =
            ((s_a * b + Q₃) + s_c * d) * (wbar_p + v_q)) ∧
         ((wbar_a * b + (v_c * d + P₂)) * (sbar_p + z_q) + (2 * p - 1) * (tbar_a - 1) + (2 * q + 1) * r_c =
            (sbar_a * b + (z_c * d + P₃)) * (wbar_p + v_q) ∧
          ((wbar_a * b + Q₂) + v_c * d) * (sbar_p + z_q) + (2 * p - 1) * tbar_a + (2 * q + 1) * (r_c - 1) =
            ((sbar_a * b + Q₃) + z_c * d) * (wbar_p + v_q))) ∧
        (((2 * (w_a * b) + (2 * w_c * d + P₂)) * (sbar_p + z_q) +
            (2 * p - 1) * (2 * (t_a + 1)) + (2 * q + 1) * (2 * u_c + 3) =
            (2 * (s_a * b) + (2 * s_c * d + P₃)) * (wbar_p + v_q) ∧
          ((2 * w_a * b + Q₂) + 2 * (w_c * d)) * (sbar_p + z_q) +
            (2 * p - 1) * (2 * t_a + 3) + (2 * q + 1) * (2 * (u_c + 1)) =
            ((2 * s_a * b + Q₃) + 2 * (s_c * d)) * (wbar_p + v_q)) ∧
         ((2 * (wbar_a * b) + (2 * v_c * d + P₂)) * (sbar_p + z_q) +
            (2 * p - 1) * (2 * (tbar_a - 1)) + (2 * q + 1) * (2 * r_c - 1) =
            (2 * (sbar_a * b) + (2 * z_c * d + P₃)) * (wbar_p + v_q) ∧
          ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) * (sbar_p + z_q) +
            (2 * p - 1) * (2 * tbar_a - 1) + (2 * q + 1) * (2 * (r_c - 1)) =
            ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) * (wbar_p + v_q)))) ∧
       (((2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) * (sbar_p + z_q) +
           (2 * p - 1) * (2 * (t_a + 2)) + (2 * q + 1) * (2 * u_c + 3) =
           (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) * (wbar_p + v_q) ∧
         ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) * (sbar_p + z_q) +
           (2 * p - 1) * (2 * t_a + 3) + (2 * q + 1) * (2 * (u_c + 2)) =
           ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) * (wbar_p + v_q)) ∧
        ((2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) * (sbar_p + z_q) +
           (2 * p - 1) * (2 * tbar_a) + (2 * q + 1) * (2 * r_c - 1) =
           (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) * (wbar_p + v_q) ∧
         ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) * (sbar_p + z_q) +
           (2 * p - 1) * (2 * tbar_a - 1) + (2 * q + 1) * (2 * r_c) =
           ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) * (wbar_p + v_q))))) ∧
    -- 3. All 24 exact cross-determinants of the inter-layer anti-diagonal sums with (w_p, s_p) and (wbar_p + v_q, sbar_p + z_q)
    ((((((w_a * b + (v_c * d + P₂)) * s_p =
           (s_a * b + (z_c * d + P₃)) * w_p + p * t_a + q * (r_c + 1) ∧
         (w_a * b + (v_c * d + P₂)) * (sbar_p + z_q) + (2 * p - 1) * t_a + (2 * q + 1) * (r_c + 1) =
           (s_a * b + (z_c * d + P₃)) * (wbar_p + v_q)) ∧
        (((w_a * b + Q₂) + v_c * d) * s_p =
           ((s_a * b + Q₃) + z_c * d) * w_p + p * (t_a + 1) + q * r_c ∧
         ((w_a * b + Q₂) + v_c * d) * (sbar_p + z_q) + (2 * p - 1) * (t_a + 1) + (2 * q + 1) * r_c =
           ((s_a * b + Q₃) + z_c * d) * (wbar_p + v_q))) ∧
       (((wbar_a * b + (w_c * d + P₂)) * s_p =
           (sbar_a * b + (s_c * d + P₃)) * w_p + p * tbar_a + q * (u_c + 1) ∧
         (wbar_a * b + (w_c * d + P₂)) * (sbar_p + z_q) + (2 * p - 1) * tbar_a + (2 * q + 1) * (u_c + 1) =
           (sbar_a * b + (s_c * d + P₃)) * (wbar_p + v_q)) ∧
        (((wbar_a * b + Q₂) + w_c * d) * s_p =
           ((sbar_a * b + Q₃) + s_c * d) * w_p + p * (tbar_a + 1) + q * u_c ∧
         ((wbar_a * b + Q₂) + w_c * d) * (sbar_p + z_q) + (2 * p - 1) * (tbar_a + 1) + (2 * q + 1) * u_c =
           ((sbar_a * b + Q₃) + s_c * d) * (wbar_p + v_q)))) ∧
      ((((2 * (w_a * b) + (2 * v_c * d + P₂)) * s_p =
           (2 * (s_a * b) + (2 * z_c * d + P₃)) * w_p + p * (2 * t_a) + q * (2 * r_c + 1) ∧
         (2 * (w_a * b) + (2 * v_c * d + P₂)) * (sbar_p + z_q) +
           (2 * p - 1) * (2 * t_a) + (2 * q + 1) * (2 * r_c + 1) =
           (2 * (s_a * b) + (2 * z_c * d + P₃)) * (wbar_p + v_q)) ∧
        (((2 * w_a * b + Q₂) + 2 * (v_c * d)) * s_p =
           ((2 * s_a * b + Q₃) + 2 * (z_c * d)) * w_p + p * (2 * t_a + 1) + q * (2 * r_c) ∧
         ((2 * w_a * b + Q₂) + 2 * (v_c * d)) * (sbar_p + z_q) +
           (2 * p - 1) * (2 * t_a + 1) + (2 * q + 1) * (2 * r_c) =
           ((2 * s_a * b + Q₃) + 2 * (z_c * d)) * (wbar_p + v_q))) ∧
       (((2 * (wbar_a * b) + (2 * w_c * d + P₂)) * s_p =
           (2 * (sbar_a * b) + (2 * s_c * d + P₃)) * w_p + p * (2 * tbar_a) + q * (2 * u_c + 1) ∧
         (2 * (wbar_a * b) + (2 * w_c * d + P₂)) * (sbar_p + z_q) +
           (2 * p - 1) * (2 * tbar_a) + (2 * q + 1) * (2 * u_c + 1) =
           (2 * (sbar_a * b) + (2 * s_c * d + P₃)) * (wbar_p + v_q)) ∧
        (((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) * s_p =
           ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) * w_p + p * (2 * tbar_a + 1) + q * (2 * u_c) ∧
         ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) * (sbar_p + z_q) +
           (2 * p - 1) * (2 * tbar_a + 1) + (2 * q + 1) * (2 * u_c) =
           ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) * (wbar_p + v_q))))) ∧
     ((((2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) * s_p =
          (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) * w_p + p * (2 * t_a + 2) + q * (2 * r_c + 1) ∧
        (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) * (sbar_p + z_q) +
          (2 * p - 1) * (2 * t_a + 2) + (2 * q + 1) * (2 * r_c + 1) =
          (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) * (wbar_p + v_q)) ∧
       (((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) * s_p =
          ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) * w_p + p * (2 * t_a + 1) + q * (2 * r_c + 2) ∧
        ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) * (sbar_p + z_q) +
          (2 * p - 1) * (2 * t_a + 1) + (2 * q + 1) * (2 * r_c + 2) =
          ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) * (wbar_p + v_q))) ∧
      (((2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) * s_p =
          (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) * w_p + p * (2 * tbar_a + 2) + q * (2 * u_c + 1) ∧
        (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) * (sbar_p + z_q) +
          (2 * p - 1) * (2 * tbar_a + 2) + (2 * q + 1) * (2 * u_c + 1) =
          (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) * (wbar_p + v_q)) ∧
       (((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) * s_p =
          ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) * w_p + p * (2 * tbar_a + 1) + q * (2 * u_c + 2) ∧
        ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) * (sbar_p + z_q) +
          (2 * p - 1) * (2 * tbar_a + 1) + (2 * q + 1) * (2 * u_c + 2) =
          ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) * (wbar_p + v_q))))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have h_cgr := combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cgr_Q : (wbar_p + v_q) * Q₃ = (sbar_p + z_q) * Q₂ + (2 * p - 1) := h_cgr.1.1.1
  have h_cgr_P : (wbar_p + v_q) * P₃ = (sbar_p + z_q) * P₂ + (2 * q + 1) := h_cgr.1.1.2.1
  clear h_cgr
  have h_ugr := universal_global_remainder_determinants_and_nine_point_grid_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_univ_wp : ∀ u v : ℕ, (Q₂ * u + P₂ * v) * s_p = (Q₃ * u + P₃ * v) * w_p + p * u + q * v :=
    h_ugr.1.1
  have h_univ_wbarp : ∀ u v : ℕ,
      (Q₂ * u + P₂ * v) * sbar_p + p * u + (q + 1) * v = (Q₃ * u + P₃ * v) * wbar_p :=
    fun u v => (h_ugr.1.2.1 u v).symm
  have h_univ_vq : ∀ u v : ℕ,
      (Q₂ * u + P₂ * v) * z_q + (p - 1) * u + q * v = (Q₃ * u + P₃ * v) * v_q :=
    fun u v => (h_ugr.1.2.2 u v).symm
  clear h_ugr
  have h_univ_comb : ∀ u v : ℕ,
      (Q₂ * u + P₂ * v) * (sbar_p + z_q) + (2 * p - 1) * u + (2 * q + 1) * v =
        (Q₃ * u + P₃ * v) * (wbar_p + v_q) := by
    intro u v
    calc (Q₂ * u + P₂ * v) * (sbar_p + z_q) + (2 * p - 1) * u + (2 * q + 1) * v
        = ((sbar_p + z_q) * Q₂ + (2 * p - 1)) * u + ((sbar_p + z_q) * P₂ + (2 * q + 1)) * v := by ring
      _ = ((wbar_p + v_q) * Q₃) * u + ((wbar_p + v_q) * P₃) * v := by rw [← h_cgr_Q, ← h_cgr_P]
      _ = (Q₃ * u + P₃ * v) * (wbar_p + v_q) := by ring
  -- 2. All 12 exact cross-determinants of the inter-layer diagonal sums with (wbar_p + v_q, sbar_p + z_q)
  have h_diag_comb_add : ∀ X Y u v k : ℕ,
      X + k * (wbar_p + v_q) = Q₂ * u + P₂ * v →
      Y + k * (sbar_p + z_q) = Q₃ * u + P₃ * v →
      X * (sbar_p + z_q) + (2 * p - 1) * u + (2 * q + 1) * v = Y * (wbar_p + v_q) := by
    intro X Y u v k hX hY
    apply Nat.add_right_cancel (m := k * (wbar_p + v_q) * (sbar_p + z_q))
    calc X * (sbar_p + z_q) + (2 * p - 1) * u + (2 * q + 1) * v + k * (wbar_p + v_q) * (sbar_p + z_q)
        = (X + k * (wbar_p + v_q)) * (sbar_p + z_q) + (2 * p - 1) * u + (2 * q + 1) * v := by ring
      _ = (Q₂ * u + P₂ * v) * (sbar_p + z_q) + (2 * p - 1) * u + (2 * q + 1) * v := by rw [hX]
      _ = (Q₃ * u + P₃ * v) * (wbar_p + v_q) := h_univ_comb u v
      _ = (Y + k * (sbar_p + z_q)) * (wbar_p + v_q) := by rw [← hY]
      _ = Y * (wbar_p + v_q) + k * (wbar_p + v_q) * (sbar_p + z_q) := by ring
  have h_diag_comb_sub : ∀ X Y u v k : ℕ,
      X = (Q₂ * u + P₂ * v) + k * (wbar_p + v_q) →
      Y = (Q₃ * u + P₃ * v) + k * (sbar_p + z_q) →
      X * (sbar_p + z_q) + (2 * p - 1) * u + (2 * q + 1) * v = Y * (wbar_p + v_q) := by
    intro X Y u v k hX hY
    calc X * (sbar_p + z_q) + (2 * p - 1) * u + (2 * q + 1) * v
        = ((Q₂ * u + P₂ * v) + k * (wbar_p + v_q)) * (sbar_p + z_q) + (2 * p - 1) * u + (2 * q + 1) * v := by
            rw [hX]
      _ = ((Q₂ * u + P₂ * v) * (sbar_p + z_q) + (2 * p - 1) * u + (2 * q + 1) * v) +
          k * (wbar_p + v_q) * (sbar_p + z_q) := by ring
      _ = (Q₃ * u + P₃ * v) * (wbar_p + v_q) + k * (wbar_p + v_q) * (sbar_p + z_q) := by
          rw [h_univ_comb u v]
      _ = ((Q₃ * u + P₃ * v) + k * (sbar_p + z_q)) * (wbar_p + v_q) := by ring
      _ = Y * (wbar_p + v_q) := by rw [← hY]
  have h_296 := three_layer_inter_layer_diagonal_cross_determinants_and_shifted_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_dc_01_u1_w1 := h_diag_comb_add (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃))
    (t_a + 1) (u_c + 2) 1
    (by rw [one_mul]; exact h_296.1.1.1.1.1.1) (by rw [one_mul]; exact h_296.1.1.1.1.1.2)
  have h_dc_10_u1_w1 := h_diag_comb_add ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d)
    (t_a + 2) (u_c + 1) 1
    (by rw [one_mul]; exact h_296.1.1.1.1.2.1) (by rw [one_mul]; exact h_296.1.1.1.1.2.2)
  have h_dc_01_u2_w2 := h_diag_comb_sub (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃))
    (tbar_a - 1) r_c 1
    (by rw [one_mul]; exact h_296.1.1.1.2.1.1) (by rw [one_mul]; exact h_296.1.1.1.2.1.2)
  have h_dc_10_u2_w2 := h_diag_comb_sub ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)
    tbar_a (r_c - 1) 1
    (by rw [one_mul]; exact h_296.1.1.1.2.2.1) (by rw [one_mul]; exact h_296.1.1.1.2.2.2)
  have h_dc_02_u1_w1 := h_diag_comb_add (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃))
    (2 * (t_a + 1)) (2 * u_c + 3) 2 h_296.1.1.2.1.1.1 h_296.1.1.2.1.1.2
  have h_dc_20_u1_w1 := h_diag_comb_add ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d))
    (2 * t_a + 3) (2 * (u_c + 1)) 2 h_296.1.1.2.1.2.1 h_296.1.1.2.1.2.2
  have h_dc_02_u2_w2 := h_diag_comb_sub (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))
    (2 * (tbar_a - 1)) (2 * r_c - 1) 2 h_296.1.1.2.2.1.1 h_296.1.1.2.2.1.2
  have h_dc_20_u2_w2 := h_diag_comb_sub ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))
    (2 * tbar_a - 1) (2 * (r_c - 1)) 2 h_296.1.1.2.2.2.1 h_296.1.1.2.2.2.2
  have h_dc_12_u1_w1 := h_diag_comb_add (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃))
    (2 * (t_a + 2)) (2 * u_c + 3) 2 h_296.1.2.1.1.1 h_296.1.2.1.1.2
  have h_dc_21_u1_w1 := h_diag_comb_add ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃))
    (2 * t_a + 3) (2 * (u_c + 2)) 2 h_296.1.2.1.2.1 h_296.1.2.1.2.2
  have h_dc_12_u2_w2 := h_diag_comb_sub (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))
    (2 * tbar_a) (2 * r_c - 1) 2 h_296.1.2.2.1.1 h_296.1.2.2.1.2
  have h_dc_21_u2_w2 := h_diag_comb_sub ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))
    (2 * tbar_a - 1) (2 * r_c) 2 h_296.1.2.2.2.1 h_296.1.2.2.2.2
  clear h_296
  -- 3. All 24 exact cross-determinants of the inter-layer anti-diagonal sums with (w_p, s_p) and (wbar_p + v_q, sbar_p + z_q)
  have h_anti_det : ∀ X Y u v : ℕ,
      X = Q₂ * u + P₂ * v → Y = Q₃ * u + P₃ * v →
      X * s_p = Y * w_p + p * u + q * v ∧
      X * (sbar_p + z_q) + (2 * p - 1) * u + (2 * q + 1) * v = Y * (wbar_p + v_q) := by
    intro X Y u v hX hY
    rw [hX, hY]
    exact ⟨h_univ_wp u v, h_univ_comb u v⟩
  have h_287 := three_layer_inter_layer_cross_domain_lattice_and_joint_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ad_01_u1_w2 := h_anti_det _ _ t_a (r_c + 1) h_287.1.1.1.1.1.1 h_287.1.1.1.1.1.2
  have h_ad_01_u2_w1 := h_anti_det _ _ tbar_a (u_c + 1) h_287.1.1.1.1.2.1 h_287.1.1.1.1.2.2
  have h_ad_10_u1_w2 := h_anti_det _ _ (t_a + 1) r_c h_287.1.1.1.2.1.1 h_287.1.1.1.2.1.2
  have h_ad_10_u2_w1 := h_anti_det _ _ (tbar_a + 1) u_c h_287.1.1.1.2.2.1 h_287.1.1.1.2.2.2
  have h_ad_02_u1_w2 := h_anti_det _ _ (2 * t_a) (2 * r_c + 1) h_287.1.1.2.1.1.1 h_287.1.1.2.1.1.2
  have h_ad_02_u2_w1 := h_anti_det _ _ (2 * tbar_a) (2 * u_c + 1) h_287.1.1.2.1.2.1 h_287.1.1.2.1.2.2
  have h_ad_20_u1_w2 := h_anti_det _ _ (2 * t_a + 1) (2 * r_c) h_287.1.1.2.2.1.1 h_287.1.1.2.2.1.2
  have h_ad_20_u2_w1 := h_anti_det _ _ (2 * tbar_a + 1) (2 * u_c) h_287.1.1.2.2.2.1 h_287.1.1.2.2.2.2
  have h_ad_12_u1_w2 := h_anti_det _ _ (2 * t_a + 2) (2 * r_c + 1) h_287.1.2.1.1.1 h_287.1.2.1.1.2
  have h_ad_12_u2_w1 := h_anti_det _ _ (2 * tbar_a + 2) (2 * u_c + 1) h_287.1.2.1.2.1 h_287.1.2.1.2.2
  have h_ad_21_u1_w2 := h_anti_det _ _ (2 * t_a + 1) (2 * r_c + 2) h_287.1.2.2.1.1 h_287.1.2.2.1.2
  have h_ad_21_u2_w1 := h_anti_det _ _ (2 * tbar_a + 1) (2 * u_c + 2) h_287.1.2.2.2.1 h_287.1.2.2.2.2
  clear h_287
  exact ⟨⟨fun u v => ⟨⟨h_univ_wp u v, h_univ_wbarp u v⟩, ⟨h_univ_vq u v, h_univ_comb u v⟩⟩,
          ⟨⟨⟨⟨h_dc_01_u1_w1, h_dc_10_u1_w1⟩, ⟨h_dc_01_u2_w2, h_dc_10_u2_w2⟩⟩,
            ⟨⟨h_dc_02_u1_w1, h_dc_20_u1_w1⟩, ⟨h_dc_02_u2_w2, h_dc_20_u2_w2⟩⟩⟩,
           ⟨⟨h_dc_12_u1_w1, h_dc_21_u1_w1⟩, ⟨h_dc_12_u2_w2, h_dc_21_u2_w2⟩⟩⟩⟩,
         ⟨⟨⟨⟨h_ad_01_u1_w2, h_ad_10_u1_w2⟩, ⟨h_ad_01_u2_w1, h_ad_10_u2_w1⟩⟩,
           ⟨⟨h_ad_02_u1_w2, h_ad_20_u1_w2⟩, ⟨h_ad_02_u2_w1, h_ad_20_u2_w1⟩⟩⟩,
          ⟨⟨h_ad_12_u1_w2, h_ad_21_u1_w2⟩, ⟨h_ad_12_u2_w1, h_ad_21_u2_w1⟩⟩⟩⟩

/-- **Three-Layer Inter-Layer Diagonal `(w_p, s_p)`-Shifted Decompositions, Joint GCDs, and Pair-GCD Conservation**:
    Under the hypotheses of `three_layer_universal_remainder_and_inter_layer_cross_determinants_of_lt_Q₃`:
    1. **All 12 exact `(w_p, s_p)`-shifted lattice decompositions of the inter-layer diagonal sums**
       across `(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)`.
    2. **All 12 exact joint GCDs of the inter-layer diagonal sums with `(w_p, s_p)`**
       (with automatic cancellation of `2` in `(0, 2), (2, 0), (1, 2), (2, 1)`).
    3. **All 12 exact joint-GCD conservation laws** equating `gcd(gcd(diag_sum), gcd(w_p, s_p))`
       with the inter-layer pair joint GCD `gcd(gcd(U), gcd(W))` across `(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)`. -/
theorem three_layer_inter_layer_diagonal_wp_decompositions_and_gcds_of_lt_Q₃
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
    -- 1. All 12 exact (w_p, s_p)-shifted lattice decompositions of the inter-layer diagonal sums
    (((((w_a * b + (w_c * d + P₂) = (Q₂ * t_a + P₂ * (u_c + 1)) + 2 * w_p ∧
          s_a * b + (s_c * d + P₃) = (Q₃ * t_a + P₃ * (u_c + 1)) + 2 * s_p) ∧
         ((w_a * b + Q₂) + w_c * d = (Q₂ * (t_a + 1) + P₂ * u_c) + 2 * w_p ∧
          (s_a * b + Q₃) + s_c * d = (Q₃ * (t_a + 1) + P₃ * u_c) + 2 * s_p)) ∧
        (((wbar_a * b + (v_c * d + P₂)) + 2 * w_p = Q₂ * tbar_a + P₂ * (r_c + 1) ∧
          (sbar_a * b + (z_c * d + P₃)) + 2 * s_p = Q₃ * tbar_a + P₃ * (r_c + 1)) ∧
         (((wbar_a * b + Q₂) + v_c * d) + 2 * w_p = Q₂ * (tbar_a + 1) + P₂ * r_c ∧
          ((sbar_a * b + Q₃) + z_c * d) + 2 * s_p = Q₃ * (tbar_a + 1) + P₃ * r_c))) ∧
       (((2 * (w_a * b) + (2 * w_c * d + P₂) = (Q₂ * (2 * t_a) + P₂ * (2 * u_c + 1)) + 4 * w_p ∧
          2 * (s_a * b) + (2 * s_c * d + P₃) = (Q₃ * (2 * t_a) + P₃ * (2 * u_c + 1)) + 4 * s_p) ∧
         ((2 * w_a * b + Q₂) + 2 * (w_c * d) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c)) + 4 * w_p ∧
          (2 * s_a * b + Q₃) + 2 * (s_c * d) = (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c)) + 4 * s_p)) ∧
        (((2 * (wbar_a * b) + (2 * v_c * d + P₂)) + 4 * w_p = Q₂ * (2 * tbar_a) + P₂ * (2 * r_c + 1) ∧
          (2 * (sbar_a * b) + (2 * z_c * d + P₃)) + 4 * s_p = Q₃ * (2 * tbar_a) + P₃ * (2 * r_c + 1)) ∧
         (((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) + 4 * w_p = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * r_c) ∧
          ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) + 4 * s_p = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * r_c))))) ∧
      (((2 * (w_a * b + Q₂) + (2 * w_c * d + P₂) = (Q₂ * (2 * (t_a + 1)) + P₂ * (2 * u_c + 1)) + 4 * w_p ∧
         2 * (s_a * b + Q₃) + (2 * s_c * d + P₃) = (Q₃ * (2 * (t_a + 1)) + P₃ * (2 * u_c + 1)) + 4 * s_p) ∧
        ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * (u_c + 1))) + 4 * w_p ∧
         (2 * s_a * b + Q₃) + 2 * (s_c * d + P₃) = (Q₃ * (2 * t_a + 1) + P₃ * (2 * (u_c + 1))) + 4 * s_p)) ∧
       (((2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) + 4 * w_p =
           Q₂ * (2 * (tbar_a + 1)) + P₂ * (2 * r_c + 1) ∧
         (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) + 4 * s_p =
           Q₃ * (2 * (tbar_a + 1)) + P₃ * (2 * r_c + 1)) ∧
        (((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) + 4 * w_p =
           Q₂ * (2 * tbar_a + 1) + P₂ * (2 * (r_c + 1)) ∧
         ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) + 4 * s_p =
           Q₃ * (2 * tbar_a + 1) + P₃ * (2 * (r_c + 1)))))) ∧
    -- 2. All 12 exact joint GCDs of the inter-layer diagonal sums with (w_p, s_p)
    ((((Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd t_a (u_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d)) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (t_a + 1) u_c) (Nat.gcd p q)) ∧
       (Nat.gcd (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd tbar_a (r_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (tbar_a + 1) r_c) (Nat.gcd p q))) ∧
      ((Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd t_a (2 * u_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (2 * t_a + 1) u_c) (Nat.gcd p q)) ∧
       (Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd tbar_a (2 * r_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (2 * tbar_a + 1) r_c) (Nat.gcd p q)))) ∧
     (((Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (t_a + 1) (2 * u_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (2 * t_a + 1) (u_c + 1)) (Nat.gcd p q)) ∧
       (Nat.gcd (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (tbar_a + 1) (2 * r_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (2 * tbar_a + 1) (r_c + 1)) (Nat.gcd p q))))) ∧
    -- 3. All 12 exact joint-GCD conservation laws with the inter-layer pair joint GCDs
    ((((Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) ∧
        Nat.gcd (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d)) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (w_c * d) (s_c * d))) ∧
       (Nat.gcd (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∧
        Nat.gcd (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (v_c * d) (z_c * d)))) ∧
      ((Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) ∧
        Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (w_c * d) (s_c * d))) ∧
       (Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∧
        Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (v_c * d) (z_c * d))))) ∧
     (((Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) ∧
        Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))) ∧
       (Nat.gcd (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∧
        Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) (Nat.gcd w_p s_p) =
          Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)))))) := by
  intro q q_a w_a w_p s_a s_p wbar_a sbar_a t_a tbar_a
    k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have h_271 := doubled_remainder_cofactor_coord_bridge_and_two_of_three_law_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_2wab_Q : 2 * w_a * b + Q₂ = Q₂ * (2 * t_a + 1) + 2 * w_p := h_271.1.1.1.1
  have h_2sab_Q : 2 * s_a * b + Q₃ = Q₃ * (2 * t_a + 1) + 2 * s_p := h_271.1.1.1.2
  have h_2wcd_P : 2 * w_c * d + P₂ = P₂ * (2 * u_c + 1) + 2 * w_p := h_271.1.1.2.2.1.1
  have h_2scd_P : 2 * s_c * d + P₃ = P₃ * (2 * u_c + 1) + 2 * s_p := h_271.1.1.2.2.1.2
  clear h_271
  have h_277 := doubled_cofactor_shift_global_remainder_gcds_and_opposite_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u2_wp : (2 * wbar_a * b + Q₂) + 2 * w_p = Q₂ * (2 * tbar_a + 1) := h_277.1.1.2.1.1
  have h_u2_sp : (2 * sbar_a * b + Q₃) + 2 * s_p = Q₃ * (2 * tbar_a + 1) := h_277.1.1.2.1.2
  have h_w2_wp : (2 * v_c * d + P₂) + 2 * w_p = P₂ * (2 * r_c + 1) := h_277.1.1.2.2.2.1
  have h_w2_sp : (2 * z_c * d + P₃) + 2 * s_p = P₃ * (2 * r_c + 1) := h_277.1.1.2.2.2.2
  clear h_277
  have h_284 := unshifted_cofactor_vectors_global_remainder_and_corner_edge_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_wab : w_a * b = Q₂ * t_a + w_p := h_284.1.1.1.1.1
  have h_sab : s_a * b = Q₃ * t_a + s_p := h_284.1.1.1.1.2
  have h_wbara_wp : wbar_a * b + w_p = tbar_a * Q₂ := h_284.1.1.2.2.1
  have h_sbara_sp : sbar_a * b + s_p = tbar_a * Q₃ := h_284.1.1.2.2.2
  have h_wcd : w_c * d = P₂ * u_c + w_p := h_284.1.2.1.1.1
  have h_scd : s_c * d = P₃ * u_c + s_p := h_284.1.2.1.1.2
  have h_vcd_wp : v_c * d + w_p = r_c * P₂ := h_284.1.2.2.2.1
  have h_zcd_sp : z_c * d + s_p = r_c * P₃ := h_284.1.2.2.2.2
  clear h_284
  have h_281 := single_shifted_cofactor_vectors_global_remainder_gcds_and_corner_edge_relations_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1o_w : w_a * b + Q₂ = Q₂ * (t_a + 1) + w_p := h_281.1.1.1.1.1
  have h_u1o_s : s_a * b + Q₃ = Q₃ * (t_a + 1) + s_p := h_281.1.1.1.1.2
  have h_u2o_wp_w : (wbar_a * b + Q₂) + w_p = (tbar_a + 1) * Q₂ := h_281.1.1.2.2.1
  have h_u2o_wp_s : (sbar_a * b + Q₃) + s_p = (tbar_a + 1) * Q₃ := h_281.1.1.2.2.2
  have h_w1o_w : w_c * d + P₂ = P₂ * (u_c + 1) + w_p := h_281.1.2.1.1.1
  have h_w1o_s : s_c * d + P₃ = P₃ * (u_c + 1) + s_p := h_281.1.2.1.1.2
  have h_w2o_wp_w : (v_c * d + P₂) + w_p = (r_c + 1) * P₂ := h_281.1.2.2.2.1
  have h_w2o_wp_s : (z_c * d + P₃) + s_p = (r_c + 1) * P₃ := h_281.1.2.2.2.2
  clear h_281
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq : Nat.gcd p q = Nat.gcd w_p s_p := h_col.1.1.1
  clear h_col
  -- 1. All 12 exact (w_p, s_p)-shifted lattice decompositions of the inter-layer diagonal sums
  have h_wp_01_u1_w1_w : w_a * b + (w_c * d + P₂) = (Q₂ * t_a + P₂ * (u_c + 1)) + 2 * w_p := by
    calc w_a * b + (w_c * d + P₂) = (Q₂ * t_a + w_p) + (P₂ * (u_c + 1) + w_p) := by rw [h_wab, h_w1o_w]
      _ = (Q₂ * t_a + P₂ * (u_c + 1)) + 2 * w_p := by ring
  have h_wp_01_u1_w1_s : s_a * b + (s_c * d + P₃) = (Q₃ * t_a + P₃ * (u_c + 1)) + 2 * s_p := by
    calc s_a * b + (s_c * d + P₃) = (Q₃ * t_a + s_p) + (P₃ * (u_c + 1) + s_p) := by rw [h_sab, h_w1o_s]
      _ = (Q₃ * t_a + P₃ * (u_c + 1)) + 2 * s_p := by ring
  have h_wp_10_u1_w1_w : (w_a * b + Q₂) + w_c * d = (Q₂ * (t_a + 1) + P₂ * u_c) + 2 * w_p := by
    calc (w_a * b + Q₂) + w_c * d = (Q₂ * (t_a + 1) + w_p) + (P₂ * u_c + w_p) := by rw [h_u1o_w, h_wcd]
      _ = (Q₂ * (t_a + 1) + P₂ * u_c) + 2 * w_p := by ring
  have h_wp_10_u1_w1_s : (s_a * b + Q₃) + s_c * d = (Q₃ * (t_a + 1) + P₃ * u_c) + 2 * s_p := by
    calc (s_a * b + Q₃) + s_c * d = (Q₃ * (t_a + 1) + s_p) + (P₃ * u_c + s_p) := by rw [h_u1o_s, h_scd]
      _ = (Q₃ * (t_a + 1) + P₃ * u_c) + 2 * s_p := by ring
  have h_wp_01_u2_w2_w : (wbar_a * b + (v_c * d + P₂)) + 2 * w_p = Q₂ * tbar_a + P₂ * (r_c + 1) := by
    calc (wbar_a * b + (v_c * d + P₂)) + 2 * w_p
        = (wbar_a * b + w_p) + ((v_c * d + P₂) + w_p) := by ring
      _ = tbar_a * Q₂ + (r_c + 1) * P₂ := by rw [h_wbara_wp, h_w2o_wp_w]
      _ = Q₂ * tbar_a + P₂ * (r_c + 1) := by ring
  have h_wp_01_u2_w2_s : (sbar_a * b + (z_c * d + P₃)) + 2 * s_p = Q₃ * tbar_a + P₃ * (r_c + 1) := by
    calc (sbar_a * b + (z_c * d + P₃)) + 2 * s_p
        = (sbar_a * b + s_p) + ((z_c * d + P₃) + s_p) := by ring
      _ = tbar_a * Q₃ + (r_c + 1) * P₃ := by rw [h_sbara_sp, h_w2o_wp_s]
      _ = Q₃ * tbar_a + P₃ * (r_c + 1) := by ring
  have h_wp_10_u2_w2_w : ((wbar_a * b + Q₂) + v_c * d) + 2 * w_p = Q₂ * (tbar_a + 1) + P₂ * r_c := by
    calc ((wbar_a * b + Q₂) + v_c * d) + 2 * w_p
        = ((wbar_a * b + Q₂) + w_p) + (v_c * d + w_p) := by ring
      _ = (tbar_a + 1) * Q₂ + r_c * P₂ := by rw [h_u2o_wp_w, h_vcd_wp]
      _ = Q₂ * (tbar_a + 1) + P₂ * r_c := by ring
  have h_wp_10_u2_w2_s : ((sbar_a * b + Q₃) + z_c * d) + 2 * s_p = Q₃ * (tbar_a + 1) + P₃ * r_c := by
    calc ((sbar_a * b + Q₃) + z_c * d) + 2 * s_p
        = ((sbar_a * b + Q₃) + s_p) + (z_c * d + s_p) := by ring
      _ = (tbar_a + 1) * Q₃ + r_c * P₃ := by rw [h_u2o_wp_s, h_zcd_sp]
      _ = Q₃ * (tbar_a + 1) + P₃ * r_c := by ring
  have h_wp_02_u1_w1_w :
      2 * (w_a * b) + (2 * w_c * d + P₂) = (Q₂ * (2 * t_a) + P₂ * (2 * u_c + 1)) + 4 * w_p := by
    calc 2 * (w_a * b) + (2 * w_c * d + P₂)
        = 2 * (Q₂ * t_a + w_p) + (P₂ * (2 * u_c + 1) + 2 * w_p) := by rw [h_wab, h_2wcd_P]
      _ = (Q₂ * (2 * t_a) + P₂ * (2 * u_c + 1)) + 4 * w_p := by ring
  have h_wp_02_u1_w1_s :
      2 * (s_a * b) + (2 * s_c * d + P₃) = (Q₃ * (2 * t_a) + P₃ * (2 * u_c + 1)) + 4 * s_p := by
    calc 2 * (s_a * b) + (2 * s_c * d + P₃)
        = 2 * (Q₃ * t_a + s_p) + (P₃ * (2 * u_c + 1) + 2 * s_p) := by rw [h_sab, h_2scd_P]
      _ = (Q₃ * (2 * t_a) + P₃ * (2 * u_c + 1)) + 4 * s_p := by ring
  have h_wp_20_u1_w1_w :
      (2 * w_a * b + Q₂) + 2 * (w_c * d) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c)) + 4 * w_p := by
    calc (2 * w_a * b + Q₂) + 2 * (w_c * d)
        = (Q₂ * (2 * t_a + 1) + 2 * w_p) + 2 * (P₂ * u_c + w_p) := by rw [h_2wab_Q, h_wcd]
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c)) + 4 * w_p := by ring
  have h_wp_20_u1_w1_s :
      (2 * s_a * b + Q₃) + 2 * (s_c * d) = (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c)) + 4 * s_p := by
    calc (2 * s_a * b + Q₃) + 2 * (s_c * d)
        = (Q₃ * (2 * t_a + 1) + 2 * s_p) + 2 * (P₃ * u_c + s_p) := by rw [h_2sab_Q, h_scd]
      _ = (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c)) + 4 * s_p := by ring
  have h_wp_02_u2_w2_w :
      (2 * (wbar_a * b) + (2 * v_c * d + P₂)) + 4 * w_p = Q₂ * (2 * tbar_a) + P₂ * (2 * r_c + 1) := by
    calc (2 * (wbar_a * b) + (2 * v_c * d + P₂)) + 4 * w_p
        = 2 * (wbar_a * b + w_p) + ((2 * v_c * d + P₂) + 2 * w_p) := by ring
      _ = 2 * (tbar_a * Q₂) + P₂ * (2 * r_c + 1) := by rw [h_wbara_wp, h_w2_wp]
      _ = Q₂ * (2 * tbar_a) + P₂ * (2 * r_c + 1) := by ring
  have h_wp_02_u2_w2_s :
      (2 * (sbar_a * b) + (2 * z_c * d + P₃)) + 4 * s_p = Q₃ * (2 * tbar_a) + P₃ * (2 * r_c + 1) := by
    calc (2 * (sbar_a * b) + (2 * z_c * d + P₃)) + 4 * s_p
        = 2 * (sbar_a * b + s_p) + ((2 * z_c * d + P₃) + 2 * s_p) := by ring
      _ = 2 * (tbar_a * Q₃) + P₃ * (2 * r_c + 1) := by rw [h_sbara_sp, h_w2_sp]
      _ = Q₃ * (2 * tbar_a) + P₃ * (2 * r_c + 1) := by ring
  have h_wp_20_u2_w2_w :
      ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) + 4 * w_p = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * r_c) := by
    calc ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) + 4 * w_p
        = ((2 * wbar_a * b + Q₂) + 2 * w_p) + 2 * (v_c * d + w_p) := by ring
      _ = Q₂ * (2 * tbar_a + 1) + 2 * (r_c * P₂) := by rw [h_u2_wp, h_vcd_wp]
      _ = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * r_c) := by ring
  have h_wp_20_u2_w2_s :
      ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) + 4 * s_p = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * r_c) := by
    calc ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) + 4 * s_p
        = ((2 * sbar_a * b + Q₃) + 2 * s_p) + 2 * (z_c * d + s_p) := by ring
      _ = Q₃ * (2 * tbar_a + 1) + 2 * (r_c * P₃) := by rw [h_u2_sp, h_zcd_sp]
      _ = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * r_c) := by ring
  have h_wp_12_u1_w1_w :
      2 * (w_a * b + Q₂) + (2 * w_c * d + P₂) = (Q₂ * (2 * (t_a + 1)) + P₂ * (2 * u_c + 1)) + 4 * w_p := by
    calc 2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)
        = 2 * (Q₂ * (t_a + 1) + w_p) + (P₂ * (2 * u_c + 1) + 2 * w_p) := by rw [h_u1o_w, h_2wcd_P]
      _ = (Q₂ * (2 * (t_a + 1)) + P₂ * (2 * u_c + 1)) + 4 * w_p := by ring
  have h_wp_12_u1_w1_s :
      2 * (s_a * b + Q₃) + (2 * s_c * d + P₃) = (Q₃ * (2 * (t_a + 1)) + P₃ * (2 * u_c + 1)) + 4 * s_p := by
    calc 2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)
        = 2 * (Q₃ * (t_a + 1) + s_p) + (P₃ * (2 * u_c + 1) + 2 * s_p) := by rw [h_u1o_s, h_2scd_P]
      _ = (Q₃ * (2 * (t_a + 1)) + P₃ * (2 * u_c + 1)) + 4 * s_p := by ring
  have h_wp_21_u1_w1_w :
      (2 * w_a * b + Q₂) + 2 * (w_c * d + P₂) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * (u_c + 1))) + 4 * w_p := by
    calc (2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)
        = (Q₂ * (2 * t_a + 1) + 2 * w_p) + 2 * (P₂ * (u_c + 1) + w_p) := by rw [h_2wab_Q, h_w1o_w]
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (2 * (u_c + 1))) + 4 * w_p := by ring
  have h_wp_21_u1_w1_s :
      (2 * s_a * b + Q₃) + 2 * (s_c * d + P₃) = (Q₃ * (2 * t_a + 1) + P₃ * (2 * (u_c + 1))) + 4 * s_p := by
    calc (2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)
        = (Q₃ * (2 * t_a + 1) + 2 * s_p) + 2 * (P₃ * (u_c + 1) + s_p) := by rw [h_2sab_Q, h_w1o_s]
      _ = (Q₃ * (2 * t_a + 1) + P₃ * (2 * (u_c + 1))) + 4 * s_p := by ring
  have h_wp_12_u2_w2_w :
      (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) + 4 * w_p =
        Q₂ * (2 * (tbar_a + 1)) + P₂ * (2 * r_c + 1) := by
    calc (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) + 4 * w_p
        = 2 * ((wbar_a * b + Q₂) + w_p) + ((2 * v_c * d + P₂) + 2 * w_p) := by ring
      _ = 2 * ((tbar_a + 1) * Q₂) + P₂ * (2 * r_c + 1) := by rw [h_u2o_wp_w, h_w2_wp]
      _ = Q₂ * (2 * (tbar_a + 1)) + P₂ * (2 * r_c + 1) := by ring
  have h_wp_12_u2_w2_s :
      (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) + 4 * s_p =
        Q₃ * (2 * (tbar_a + 1)) + P₃ * (2 * r_c + 1) := by
    calc (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) + 4 * s_p
        = 2 * ((sbar_a * b + Q₃) + s_p) + ((2 * z_c * d + P₃) + 2 * s_p) := by ring
      _ = 2 * ((tbar_a + 1) * Q₃) + P₃ * (2 * r_c + 1) := by rw [h_u2o_wp_s, h_w2_sp]
      _ = Q₃ * (2 * (tbar_a + 1)) + P₃ * (2 * r_c + 1) := by ring
  have h_wp_21_u2_w2_w :
      ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) + 4 * w_p =
        Q₂ * (2 * tbar_a + 1) + P₂ * (2 * (r_c + 1)) := by
    calc ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) + 4 * w_p
        = ((2 * wbar_a * b + Q₂) + 2 * w_p) + 2 * ((v_c * d + P₂) + w_p) := by ring
      _ = Q₂ * (2 * tbar_a + 1) + 2 * ((r_c + 1) * P₂) := by rw [h_u2_wp, h_w2o_wp_w]
      _ = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * (r_c + 1)) := by ring
  have h_wp_21_u2_w2_s :
      ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) + 4 * s_p =
        Q₃ * (2 * tbar_a + 1) + P₃ * (2 * (r_c + 1)) := by
    calc ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) + 4 * s_p
        = ((2 * sbar_a * b + Q₃) + 2 * s_p) + 2 * ((z_c * d + P₃) + s_p) := by ring
      _ = Q₃ * (2 * tbar_a + 1) + 2 * ((r_c + 1) * P₃) := by rw [h_u2_sp, h_w2o_wp_s]
      _ = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * (r_c + 1)) := by ring
  -- 2. All 12 exact joint GCDs of the inter-layer diagonal sums with (w_p, s_p)
  have h_gcd_sl2 : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · have h1 : (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := by
        calc (Q₃ * u + P₃ * v) * Q₂ = Q₂ * Q₃ * u + (P₃ * Q₂) * v := by ring
          _ = Q₂ * Q₃ * u + (Q₃ * P₂ + 1) * v := by rw [h_det3]
          _ = (Q₂ * u + P₂ * v) * Q₃ + v := by ring
      have h2 : (Q₂ * u + P₂ * v) * P₃ = (Q₃ * u + P₃ * v) * P₂ + u := by
        calc (Q₂ * u + P₂ * v) * P₃ = (P₃ * Q₂) * u + P₂ * P₃ * v := by ring
          _ = (Q₃ * P₂ + 1) * u + P₂ * P₃ * v := by rw [h_det3]
          _ = (Q₃ * u + P₃ * v) * P₂ + u := by ring
      have hL2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ Q₂ * u + P₂ * v := Nat.gcd_dvd_left _ _
      have hL3 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ Q₃ * u + P₃ * v := Nat.gcd_dvd_right _ _
      have hv : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ v :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hL2 Q₃)).mp (h1 ▸ dvd_mul_of_dvd_left hL3 Q₂)
      have hu : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ u :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hL3 P₂)).mp (h2 ▸ dvd_mul_of_dvd_left hL2 P₃)
      exact Nat.dvd_gcd hu hv
    · exact Nat.dvd_gcd
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₂)
                 (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₂))
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₃)
                 (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₃))
  have h_shift_eq : ∀ X Y C_w C_s k : ℕ,
      Nat.gcd (Nat.gcd (X + k * C_w) (Y + k * C_s)) (Nat.gcd C_w C_s) =
      Nat.gcd (Nat.gcd X Y) (Nat.gcd C_w C_s) := by
    intro X Y C_w C_s k
    apply Nat.dvd_antisymm
    · have hCw : Nat.gcd (Nat.gcd (X + k * C_w) (Y + k * C_s)) (Nat.gcd C_w C_s) ∣ k * C_w :=
        dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) k
      have hCs : Nat.gcd (Nat.gcd (X + k * C_w) (Y + k * C_s)) (Nat.gcd C_w C_s) ∣ k * C_s :=
        dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) k
      have hX : Nat.gcd (Nat.gcd (X + k * C_w) (Y + k * C_s)) (Nat.gcd C_w C_s) ∣ X :=
        (Nat.dvd_add_left hCw).mp (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      have hY : Nat.gcd (Nat.gcd (X + k * C_w) (Y + k * C_s)) (Nat.gcd C_w C_s) ∣ Y :=
        (Nat.dvd_add_left hCs).mp (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
      exact Nat.dvd_gcd (Nat.dvd_gcd hX hY) (Nat.gcd_dvd_right _ _)
    · have hCw : Nat.gcd (Nat.gcd X Y) (Nat.gcd C_w C_s) ∣ k * C_w :=
        dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) k
      have hCs : Nat.gcd (Nat.gcd X Y) (Nat.gcd C_w C_s) ∣ k * C_s :=
        dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) k
      have hX : Nat.gcd (Nat.gcd X Y) (Nat.gcd C_w C_s) ∣ X + k * C_w :=
        dvd_add (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) hCw
      have hY : Nat.gcd (Nat.gcd X Y) (Nat.gcd C_w C_s) ∣ Y + k * C_s :=
        dvd_add (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) hCs
      exact Nat.dvd_gcd (Nat.dvd_gcd hX hY) (Nat.gcd_dvd_right _ _)
  have h_jg_sub : ∀ X Y u v k : ℕ,
      X = (Q₂ * u + P₂ * v) + k * w_p →
      Y = (Q₃ * u + P₃ * v) + k * s_p →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd w_p s_p) = Nat.gcd (Nat.gcd u v) (Nat.gcd p q) := by
    intro X Y u v k hX hY
    rw [hX, hY, h_shift_eq, h_gcd_sl2, ← h_gcd_pq]
  have h_jg_add : ∀ X Y u v k : ℕ,
      X + k * w_p = Q₂ * u + P₂ * v →
      Y + k * s_p = Q₃ * u + P₃ * v →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd w_p s_p) = Nat.gcd (Nat.gcd u v) (Nat.gcd p q) := by
    intro X Y u v k hX hY
    rw [← h_shift_eq X Y w_p s_p k, hX, hY, h_gcd_sl2, ← h_gcd_pq]
  have h_cop_2_odd : ∀ m : ℕ, Nat.Coprime 2 (2 * m + 1) := by
    intro m
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have h2 : Nat.gcd 2 (2 * m + 1) ∣ 2 * m :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) m
    have h2m1 : Nat.gcd 2 (2 * m + 1) ∣ 2 * m + 1 := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right h2).mp h2m1
  have h_gcd_2u_2v1 : ∀ u v : ℕ, Nat.gcd (2 * u) (2 * v + 1) = Nat.gcd u (2 * v + 1) := by
    intro u v
    exact (h_cop_2_odd v).gcd_mul_left_cancel u
  have h_gcd_2u1_2v : ∀ u v : ℕ, Nat.gcd (2 * u + 1) (2 * v) = Nat.gcd (2 * u + 1) v := by
    intro u v
    rw [Nat.gcd_comm, h_gcd_2u_2v1, Nat.gcd_comm]
  have h_jg_01_u1_w1 := h_jg_sub _ _ t_a (u_c + 1) 2 h_wp_01_u1_w1_w h_wp_01_u1_w1_s
  have h_jg_10_u1_w1 := h_jg_sub _ _ (t_a + 1) u_c 2 h_wp_10_u1_w1_w h_wp_10_u1_w1_s
  have h_jg_01_u2_w2 := h_jg_add _ _ tbar_a (r_c + 1) 2 h_wp_01_u2_w2_w h_wp_01_u2_w2_s
  have h_jg_10_u2_w2 := h_jg_add _ _ (tbar_a + 1) r_c 2 h_wp_10_u2_w2_w h_wp_10_u2_w2_s
  have h_jg_02_u1_w1 :
      Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃))) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd t_a (2 * u_c + 1)) (Nat.gcd p q) := by
    rw [h_jg_sub _ _ (2 * t_a) (2 * u_c + 1) 4 h_wp_02_u1_w1_w h_wp_02_u1_w1_s, h_gcd_2u_2v1]
  have h_jg_20_u1_w1 :
      Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d))) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd (2 * t_a + 1) u_c) (Nat.gcd p q) := by
    rw [h_jg_sub _ _ (2 * t_a + 1) (2 * u_c) 4 h_wp_20_u1_w1_w h_wp_20_u1_w1_s, h_gcd_2u1_2v]
  have h_jg_02_u2_w2 :
      Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd tbar_a (2 * r_c + 1)) (Nat.gcd p q) := by
    rw [h_jg_add _ _ (2 * tbar_a) (2 * r_c + 1) 4 h_wp_02_u2_w2_w h_wp_02_u2_w2_s, h_gcd_2u_2v1]
  have h_jg_20_u2_w2 :
      Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd (2 * tbar_a + 1) r_c) (Nat.gcd p q) := by
    rw [h_jg_add _ _ (2 * tbar_a + 1) (2 * r_c) 4 h_wp_20_u2_w2_w h_wp_20_u2_w2_s, h_gcd_2u1_2v]
  have h_jg_12_u1_w1 :
      Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃))) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd (t_a + 1) (2 * u_c + 1)) (Nat.gcd p q) := by
    rw [h_jg_sub _ _ (2 * (t_a + 1)) (2 * u_c + 1) 4 h_wp_12_u1_w1_w h_wp_12_u1_w1_s, h_gcd_2u_2v1]
  have h_jg_21_u1_w1 :
      Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃))) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd (2 * t_a + 1) (u_c + 1)) (Nat.gcd p q) := by
    rw [h_jg_sub _ _ (2 * t_a + 1) (2 * (u_c + 1)) 4 h_wp_21_u1_w1_w h_wp_21_u1_w1_s, h_gcd_2u1_2v]
  have h_jg_12_u2_w2 :
      Nat.gcd (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd (tbar_a + 1) (2 * r_c + 1)) (Nat.gcd p q) := by
    rw [h_jg_add _ _ (2 * (tbar_a + 1)) (2 * r_c + 1) 4 h_wp_12_u2_w2_w h_wp_12_u2_w2_s, h_gcd_2u_2v1]
  have h_jg_21_u2_w2 :
      Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) (Nat.gcd w_p s_p) =
        Nat.gcd (Nat.gcd (2 * tbar_a + 1) (r_c + 1)) (Nat.gcd p q) := by
    rw [h_jg_add _ _ (2 * tbar_a + 1) (2 * (r_c + 1)) 4 h_wp_21_u2_w2_w h_wp_21_u2_w2_s, h_gcd_2u1_2v]
  -- 3. All 12 exact joint-GCD conservation laws with the inter-layer pair joint GCDs
  have h_287 := three_layer_inter_layer_cross_domain_lattice_and_joint_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cons_01_u1_w1 := h_jg_01_u1_w1.trans h_287.2.1.1.1.1.symm
  have h_cons_10_u1_w1 := h_jg_10_u1_w1.trans h_287.2.1.2.1.1.symm
  have h_cons_01_u2_w2 := h_jg_01_u2_w2.trans h_287.2.1.1.2.2.symm
  have h_cons_10_u2_w2 := h_jg_10_u2_w2.trans h_287.2.1.2.2.2.symm
  have h_cons_02_u1_w1 := h_jg_02_u1_w1.trans h_287.2.2.1.1.1.1.symm
  have h_cons_20_u1_w1 := h_jg_20_u1_w1.trans h_287.2.2.1.2.1.1.symm
  have h_cons_02_u2_w2 := h_jg_02_u2_w2.trans h_287.2.2.1.1.2.2.symm
  have h_cons_20_u2_w2 := h_jg_20_u2_w2.trans h_287.2.2.1.2.2.2.symm
  have h_cons_12_u1_w1 := h_jg_12_u1_w1.trans h_287.2.2.2.1.1.1.symm
  have h_cons_21_u1_w1 := h_jg_21_u1_w1.trans h_287.2.2.2.2.1.1.symm
  have h_cons_12_u2_w2 := h_jg_12_u2_w2.trans h_287.2.2.2.1.2.2.symm
  have h_cons_21_u2_w2 := h_jg_21_u2_w2.trans h_287.2.2.2.2.2.2.symm
  clear h_287
  exact ⟨⟨⟨⟨⟨⟨h_wp_01_u1_w1_w, h_wp_01_u1_w1_s⟩, ⟨h_wp_10_u1_w1_w, h_wp_10_u1_w1_s⟩⟩,
            ⟨⟨h_wp_01_u2_w2_w, h_wp_01_u2_w2_s⟩, ⟨h_wp_10_u2_w2_w, h_wp_10_u2_w2_s⟩⟩⟩,
           ⟨⟨⟨h_wp_02_u1_w1_w, h_wp_02_u1_w1_s⟩, ⟨h_wp_20_u1_w1_w, h_wp_20_u1_w1_s⟩⟩,
            ⟨⟨h_wp_02_u2_w2_w, h_wp_02_u2_w2_s⟩, ⟨h_wp_20_u2_w2_w, h_wp_20_u2_w2_s⟩⟩⟩⟩,
          ⟨⟨⟨h_wp_12_u1_w1_w, h_wp_12_u1_w1_s⟩, ⟨h_wp_21_u1_w1_w, h_wp_21_u1_w1_s⟩⟩,
           ⟨⟨h_wp_12_u2_w2_w, h_wp_12_u2_w2_s⟩, ⟨h_wp_21_u2_w2_w, h_wp_21_u2_w2_s⟩⟩⟩⟩,
         ⟨⟨⟨⟨h_jg_01_u1_w1, h_jg_10_u1_w1⟩, ⟨h_jg_01_u2_w2, h_jg_10_u2_w2⟩⟩,
           ⟨⟨h_jg_02_u1_w1, h_jg_20_u1_w1⟩, ⟨h_jg_02_u2_w2, h_jg_20_u2_w2⟩⟩⟩,
          ⟨⟨h_jg_12_u1_w1, h_jg_21_u1_w1⟩, ⟨h_jg_12_u2_w2, h_jg_21_u2_w2⟩⟩⟩,
         ⟨⟨⟨⟨h_cons_01_u1_w1, h_cons_10_u1_w1⟩, ⟨h_cons_01_u2_w2, h_cons_10_u2_w2⟩⟩,
           ⟨⟨h_cons_02_u1_w1, h_cons_20_u1_w1⟩, ⟨h_cons_02_u2_w2, h_cons_20_u2_w2⟩⟩⟩,
          ⟨⟨h_cons_12_u1_w1, h_cons_21_u1_w1⟩, ⟨h_cons_12_u2_w2, h_cons_21_u2_w2⟩⟩⟩⟩

/-- **Three-Layer Inter-Layer Summand-to-Sum GCD Absorption and Unconditional Oddness**:
    Under the hypotheses of `three_layer_inter_layer_diagonal_wp_decompositions_and_gcds_of_lt_Q₃`:
    1. **Universal Inter-Layer Summand-to-Sum GCD Absorption Laws**:
       - For any `U_w, U_s, W_w, W_s : ℕ`:
         `gcd(gcd(U_w, U_s), gcd(U_w + W_w, U_s + W_s)) = gcd(gcd(U_w, U_s), gcd(W_w, W_s))` and
         `gcd(gcd(W_w, W_s), gcd(U_w + W_w, U_s + W_s)) = gcd(gcd(U_w, U_s), gcd(W_w, W_s))`.
       - If `Nat.Coprime 2 (gcd(W_w, W_s))`, then `Nat.Coprime 2 (gcd(2 * U_w + W_w, 2 * U_s + W_s))` and
         both `gcd(gcd(U_w, U_s), gcd(2 * U_w + W_w, 2 * U_s + W_s))` and
         `gcd(gcd(W_w, W_s), gcd(2 * U_w + W_w, 2 * U_s + W_s))` equal `gcd(gcd(U_w, U_s), gcd(W_w, W_s))`.
       - If `Nat.Coprime 2 (gcd(U_w, U_s))`, then `Nat.Coprime 2 (gcd(U_w + 2 * W_w, U_s + 2 * W_s))` and
         both `gcd(gcd(U_w, U_s), gcd(U_w + 2 * W_w, U_s + 2 * W_s))` and
         `gcd(gcd(W_w, W_s), gcd(U_w + 2 * W_w, U_s + 2 * W_s))` equal `gcd(gcd(U_w, U_s), gcd(W_w, W_s))`.
    2. **All 24 Exact Summand-to-Diagonal-Sum Joint GCD Laws and 8 Oddness Laws**
       across `(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)`.
    3. **All 24 Exact Summand-to-Anti-Diagonal-Sum Joint GCD Laws and 8 Oddness Laws**
       across `(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)`. -/
theorem three_layer_inter_layer_summand_to_sum_gcd_absorption_of_lt_Q₃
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
    -- 1. Universal inter-layer summand-to-sum GCD absorption laws
    (((∀ U_w U_s W_w W_s : ℕ,
         Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (U_w + W_w) (U_s + W_s)) =
           Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) ∧
         Nat.gcd (Nat.gcd W_w W_s) (Nat.gcd (U_w + W_w) (U_s + W_s)) =
           Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s)) ∧
      (∀ U_w U_s W_w W_s : ℕ,
         Nat.Coprime 2 (Nat.gcd W_w W_s) →
         Nat.Coprime 2 (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) ∧
         Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) =
           Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) ∧
         Nat.gcd (Nat.gcd W_w W_s) (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) =
           Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s)) ∧
      (∀ U_w U_s W_w W_s : ℕ,
         Nat.Coprime 2 (Nat.gcd U_w U_s) →
         Nat.Coprime 2 (Nat.gcd (U_w + 2 * W_w) (U_s + 2 * W_s)) ∧
         Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (U_w + 2 * W_w) (U_s + 2 * W_s)) =
           Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) ∧
         Nat.gcd (Nat.gcd W_w W_s) (Nat.gcd (U_w + 2 * W_w) (U_s + 2 * W_s)) =
           Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s))) ∧
     -- 2. All 24 exact summand-to-diagonal-sum joint GCD laws and 8 oddness laws
     (((((Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
            (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃))) =
            Nat.gcd (Nat.gcd t_a (u_c + 1)) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
            (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃))) =
            Nat.gcd (Nat.gcd t_a (u_c + 1)) (Nat.gcd p q)) ∧
         (Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
            (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d)) =
            Nat.gcd (Nat.gcd (t_a + 1) u_c) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
            (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d)) =
            Nat.gcd (Nat.gcd (t_a + 1) u_c) (Nat.gcd p q))) ∧
        ((Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
            (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃))) =
            Nat.gcd (Nat.gcd tbar_a (r_c + 1)) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
            (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃))) =
            Nat.gcd (Nat.gcd tbar_a (r_c + 1)) (Nat.gcd p q)) ∧
         (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
            (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) =
            Nat.gcd (Nat.gcd (tbar_a + 1) r_c) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
            (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) =
            Nat.gcd (Nat.gcd (tbar_a + 1) r_c) (Nat.gcd p q)))) ∧
       (((Nat.Coprime 2 (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃))) ∧
          Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
            (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃))) =
            Nat.gcd (Nat.gcd t_a (2 * u_c + 1)) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
            (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃))) =
            Nat.gcd (Nat.gcd t_a (2 * u_c + 1)) (Nat.gcd p q)) ∧
         (Nat.Coprime 2 (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d))) ∧
          Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
            (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d))) =
            Nat.gcd (Nat.gcd (2 * t_a + 1) u_c) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
            (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d))) =
            Nat.gcd (Nat.gcd (2 * t_a + 1) u_c) (Nat.gcd p q))) ∧
        ((Nat.Coprime 2 (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) ∧
          Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
            (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) =
            Nat.gcd (Nat.gcd tbar_a (2 * r_c + 1)) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
            (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) =
            Nat.gcd (Nat.gcd tbar_a (2 * r_c + 1)) (Nat.gcd p q)) ∧
         (Nat.Coprime 2 (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))) ∧
          Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
            (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))) =
            Nat.gcd (Nat.gcd (2 * tbar_a + 1) r_c) (Nat.gcd p q) ∧
          Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
            (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))) =
            Nat.gcd (Nat.gcd (2 * tbar_a + 1) r_c) (Nat.gcd p q))))) ∧
      (((Nat.Coprime 2 (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃))) ∧
         Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
           (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃))) =
           Nat.gcd (Nat.gcd (t_a + 1) (2 * u_c + 1)) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
           (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃))) =
           Nat.gcd (Nat.gcd (t_a + 1) (2 * u_c + 1)) (Nat.gcd p q)) ∧
        (Nat.Coprime 2 (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃))) ∧
         Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
           (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * t_a + 1) (u_c + 1)) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
           (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * t_a + 1) (u_c + 1)) (Nat.gcd p q))) ∧
       ((Nat.Coprime 2 (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) ∧
         Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
           (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (tbar_a + 1) (2 * r_c + 1)) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
           (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (tbar_a + 1) (2 * r_c + 1)) (Nat.gcd p q)) ∧
        (Nat.Coprime 2 (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) ∧
         Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * tbar_a + 1) (r_c + 1)) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * tbar_a + 1) (r_c + 1)) (Nat.gcd p q)))))) ∧
    -- 3. All 24 exact summand-to-anti-diagonal-sum joint GCD laws and 8 oddness laws
    (((((Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
           (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd t_a (r_c + 1)) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
           (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd t_a (r_c + 1)) (Nat.gcd p q)) ∧
        (Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
           (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d)) =
           Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
           (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d)) =
           Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd p q))) ∧
       ((Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
           (Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃))) =
           Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
           (Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃))) =
           Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd p q)) ∧
        (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
           (Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d)) =
           Nat.gcd (Nat.gcd (tbar_a + 1) u_c) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
           (Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d)) =
           Nat.gcd (Nat.gcd (tbar_a + 1) u_c) (Nat.gcd p q)))) ∧
      (((Nat.Coprime 2 (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃))) ∧
         Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
           (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd t_a (2 * r_c + 1)) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
           (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd t_a (2 * r_c + 1)) (Nat.gcd p q)) ∧
        (Nat.Coprime 2 (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d))) ∧
         Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
           (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d))) =
           Nat.gcd (Nat.gcd (2 * t_a + 1) r_c) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
           (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d))) =
           Nat.gcd (Nat.gcd (2 * t_a + 1) r_c) (Nat.gcd p q))) ∧
       ((Nat.Coprime 2 (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃))) ∧
         Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
           (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃))) =
           Nat.gcd (Nat.gcd tbar_a (2 * u_c + 1)) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
           (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃))) =
           Nat.gcd (Nat.gcd tbar_a (2 * u_c + 1)) (Nat.gcd p q)) ∧
        (Nat.Coprime 2 (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d))) ∧
         Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d))) =
           Nat.gcd (Nat.gcd (2 * tbar_a + 1) u_c) (Nat.gcd p q) ∧
         Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d))) =
           Nat.gcd (Nat.gcd (2 * tbar_a + 1) u_c) (Nat.gcd p q))))) ∧
     (((Nat.Coprime 2 (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃))) ∧
        Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
          (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (t_a + 1) (2 * r_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
          (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (t_a + 1) (2 * r_c + 1)) (Nat.gcd p q)) ∧
       (Nat.Coprime 2 (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃))) ∧
        Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
          (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * t_a + 1) (r_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
          (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * t_a + 1) (r_c + 1)) (Nat.gcd p q))) ∧
      ((Nat.Coprime 2 (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃))) ∧
        Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
          (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃))) =
          Nat.gcd (Nat.gcd (tbar_a + 1) (2 * u_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
          (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃))) =
          Nat.gcd (Nat.gcd (tbar_a + 1) (2 * u_c + 1)) (Nat.gcd p q)) ∧
       (Nat.Coprime 2 (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃))) ∧
        Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
          (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * tbar_a + 1) (u_c + 1)) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * tbar_a + 1) (u_c + 1)) (Nat.gcd p q))))) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a
    k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  -- 1. Universal inter-layer summand-to-sum GCD absorption laws
  have h_abs_left : ∀ U_w U_s W_w W_s : ℕ,
      Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (U_w + W_w) (U_s + W_s)) =
      Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) := by
    intro U_w U_s W_w W_s
    apply Nat.dvd_antisymm
    · have hUw : Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (U_w + W_w) (U_s + W_s)) ∣ U_w :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hUs : Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (U_w + W_w) (U_s + W_s)) ∣ U_s :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hWw : Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (U_w + W_w) (U_s + W_s)) ∣ W_w :=
        (Nat.dvd_add_right hUw).mp (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      have hWs : Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (U_w + W_w) (U_s + W_s)) ∣ W_s :=
        (Nat.dvd_add_right hUs).mp (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd hWw hWs)
    · have hUw : Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) ∣ U_w :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hUs : Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) ∣ U_s :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hWw : Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) ∣ W_w :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hWs : Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) ∣ W_s :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (dvd_add hUw hWw) (dvd_add hUs hWs))
  have h_abs_right : ∀ U_w U_s W_w W_s : ℕ,
      Nat.gcd (Nat.gcd W_w W_s) (Nat.gcd (U_w + W_w) (U_s + W_s)) =
      Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) := by
    intro U_w U_s W_w W_s
    rw [Nat.add_comm U_w W_w, Nat.add_comm U_s W_s, h_abs_left, Nat.gcd_comm]
  have h_abs_11 : ∀ U_w U_s W_w W_s : ℕ,
      Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (U_w + W_w) (U_s + W_s)) =
        Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) ∧
      Nat.gcd (Nat.gcd W_w W_s) (Nat.gcd (U_w + W_w) (U_s + W_s)) =
        Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) :=
    fun U_w U_s W_w W_s => ⟨h_abs_left U_w U_s W_w W_s, h_abs_right U_w U_s W_w W_s⟩
  have h_abs_21 : ∀ U_w U_s W_w W_s : ℕ,
      Nat.Coprime 2 (Nat.gcd W_w W_s) →
      Nat.Coprime 2 (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) ∧
      Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) =
        Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) ∧
      Nat.gcd (Nat.gcd W_w W_s) (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) =
        Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) := by
    intro U_w U_s W_w W_s hcopW
    have hcopS : Nat.Coprime 2 (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) := by
      rw [Nat.Coprime]
      apply Nat.dvd_antisymm _ (one_dvd _)
      have h2 : Nat.gcd 2 (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) ∣ 2 := Nat.gcd_dvd_left _ _
      have hSw : Nat.gcd 2 (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) ∣ 2 * U_w + W_w :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hSs : Nat.gcd 2 (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) ∣ 2 * U_s + W_s :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hWw : Nat.gcd 2 (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) ∣ W_w :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left h2 U_w)).mp hSw
      have hWs : Nat.gcd 2 (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) ∣ W_s :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left h2 U_s)).mp hSs
      have hdvd : Nat.gcd 2 (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) ∣ Nat.gcd 2 (Nat.gcd W_w W_s) :=
        Nat.dvd_gcd h2 (Nat.dvd_gcd hWw hWs)
      rw [hcopW.gcd_eq_one] at hdvd
      exact hdvd
    have h1 : Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) =
        Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) := by
      calc Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s))
          = Nat.gcd (2 * Nat.gcd U_w U_s) (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) :=
              (hcopS.gcd_mul_left_cancel (Nat.gcd U_w U_s)).symm
        _ = Nat.gcd (Nat.gcd (2 * U_w) (2 * U_s)) (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) := by
              rw [Nat.gcd_mul_left]
        _ = Nat.gcd (Nat.gcd (2 * U_w) (2 * U_s)) (Nat.gcd W_w W_s) := h_abs_left (2 * U_w) (2 * U_s) W_w W_s
        _ = Nat.gcd (2 * Nat.gcd U_w U_s) (Nat.gcd W_w W_s) := by rw [← Nat.gcd_mul_left]
        _ = Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) := hcopW.gcd_mul_left_cancel (Nat.gcd U_w U_s)
    have h2 : Nat.gcd (Nat.gcd W_w W_s) (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) =
        Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) := by
      calc Nat.gcd (Nat.gcd W_w W_s) (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s))
          = Nat.gcd (Nat.gcd (2 * U_w) (2 * U_s)) (Nat.gcd W_w W_s) := h_abs_right (2 * U_w) (2 * U_s) W_w W_s
        _ = Nat.gcd (2 * Nat.gcd U_w U_s) (Nat.gcd W_w W_s) := by rw [← Nat.gcd_mul_left]
        _ = Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) := hcopW.gcd_mul_left_cancel (Nat.gcd U_w U_s)
    exact ⟨hcopS, h1, h2⟩
  have h_abs_12 : ∀ U_w U_s W_w W_s : ℕ,
      Nat.Coprime 2 (Nat.gcd U_w U_s) →
      Nat.Coprime 2 (Nat.gcd (U_w + 2 * W_w) (U_s + 2 * W_s)) ∧
      Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (U_w + 2 * W_w) (U_s + 2 * W_s)) =
        Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) ∧
      Nat.gcd (Nat.gcd W_w W_s) (Nat.gcd (U_w + 2 * W_w) (U_s + 2 * W_s)) =
        Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) := by
    intro U_w U_s W_w W_s hcopU
    have h := h_abs_21 W_w W_s U_w U_s hcopU
    rw [Nat.add_comm (2 * W_w) U_w, Nat.add_comm (2 * W_s) U_s,
        Nat.gcd_comm (Nat.gcd W_w W_s) (Nat.gcd U_w U_s)] at h
    exact ⟨h.1, h.2.2, h.2.1⟩
  have h_272 := doubled_cofactor_convergent_shift_vectors_and_unconditional_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_odd_u1 : Nat.Coprime 2 (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) := h_272.2.2.1.2.1
  have h_odd_u2 : Nat.Coprime 2 (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) := h_272.2.2.2.1.2.1
  have h_odd_w1 : Nat.Coprime 2 (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) := h_272.2.2.2.2.1.2.1
  have h_odd_w2 : Nat.Coprime 2 (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) := h_272.2.2.2.2.2.2.1
  clear h_272
  have h_287 := three_layer_inter_layer_cross_domain_lattice_and_joint_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_pair_11 : ∀ U_w U_s W_w W_s G : ℕ,
      Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) = G →
      Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (U_w + W_w) (U_s + W_s)) = G ∧
      Nat.gcd (Nat.gcd W_w W_s) (Nat.gcd (U_w + W_w) (U_s + W_s)) = G := by
    intro U_w U_s W_w W_s G hG
    exact ⟨(h_abs_left U_w U_s W_w W_s).trans hG, (h_abs_right U_w U_s W_w W_s).trans hG⟩
  have h_pair_21 : ∀ U_w U_s W_w W_s G : ℕ,
      Nat.Coprime 2 (Nat.gcd W_w W_s) →
      Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) = G →
      Nat.Coprime 2 (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) ∧
      Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) = G ∧
      Nat.gcd (Nat.gcd W_w W_s) (Nat.gcd (2 * U_w + W_w) (2 * U_s + W_s)) = G := by
    intro U_w U_s W_w W_s G hcop hG
    have h := h_abs_21 U_w U_s W_w W_s hcop
    exact ⟨h.1, h.2.1.trans hG, h.2.2.trans hG⟩
  have h_pair_12 : ∀ U_w U_s W_w W_s G : ℕ,
      Nat.Coprime 2 (Nat.gcd U_w U_s) →
      Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd W_w W_s) = G →
      Nat.Coprime 2 (Nat.gcd (U_w + 2 * W_w) (U_s + 2 * W_s)) ∧
      Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (U_w + 2 * W_w) (U_s + 2 * W_s)) = G ∧
      Nat.gcd (Nat.gcd W_w W_s) (Nat.gcd (U_w + 2 * W_w) (U_s + 2 * W_s)) = G := by
    intro U_w U_s W_w W_s G hcop hG
    have h := h_abs_12 U_w U_s W_w W_s hcop
    exact ⟨h.1, h.2.1.trans hG, h.2.2.trans hG⟩
  -- 2. All 24 exact summand-to-diagonal-sum joint GCD laws and 8 oddness laws
  have h_d_01_u1_w1 := h_pair_11 _ _ _ _ _ h_287.2.1.1.1.1
  have h_d_10_u1_w1 := h_pair_11 _ _ _ _ _ h_287.2.1.2.1.1
  have h_d_01_u2_w2 := h_pair_11 _ _ _ _ _ h_287.2.1.1.2.2
  have h_d_10_u2_w2 := h_pair_11 _ _ _ _ _ h_287.2.1.2.2.2
  have h_d_02_u1_w1 := h_pair_21 _ _ _ _ _ h_odd_w1 h_287.2.2.1.1.1.1
  have h_d_20_u1_w1 := h_pair_12 _ _ _ _ _ h_odd_u1 h_287.2.2.1.2.1.1
  have h_d_02_u2_w2 := h_pair_21 _ _ _ _ _ h_odd_w2 h_287.2.2.1.1.2.2
  have h_d_20_u2_w2 := h_pair_12 _ _ _ _ _ h_odd_u2 h_287.2.2.1.2.2.2
  have h_d_12_u1_w1 := h_pair_21 _ _ _ _ _ h_odd_w1 h_287.2.2.2.1.1.1
  have h_d_21_u1_w1 := h_pair_12 _ _ _ _ _ h_odd_u1 h_287.2.2.2.2.1.1
  have h_d_12_u2_w2 := h_pair_21 _ _ _ _ _ h_odd_w2 h_287.2.2.2.1.2.2
  have h_d_21_u2_w2 := h_pair_12 _ _ _ _ _ h_odd_u2 h_287.2.2.2.2.2.2
  -- 3. All 24 exact summand-to-anti-diagonal-sum joint GCD laws and 8 oddness laws
  have h_a_01_u1_w2 := h_pair_11 _ _ _ _ _ h_287.2.1.1.1.2
  have h_a_10_u1_w2 := h_pair_11 _ _ _ _ _ h_287.2.1.2.1.2
  have h_a_01_u2_w1 := h_pair_11 _ _ _ _ _ h_287.2.1.1.2.1
  have h_a_10_u2_w1 := h_pair_11 _ _ _ _ _ h_287.2.1.2.2.1
  have h_a_02_u1_w2 := h_pair_21 _ _ _ _ _ h_odd_w2 h_287.2.2.1.1.1.2
  have h_a_20_u1_w2 := h_pair_12 _ _ _ _ _ h_odd_u1 h_287.2.2.1.2.1.2
  have h_a_02_u2_w1 := h_pair_21 _ _ _ _ _ h_odd_w1 h_287.2.2.1.1.2.1
  have h_a_20_u2_w1 := h_pair_12 _ _ _ _ _ h_odd_u2 h_287.2.2.1.2.2.1
  have h_a_12_u1_w2 := h_pair_21 _ _ _ _ _ h_odd_w2 h_287.2.2.2.1.1.2
  have h_a_21_u1_w2 := h_pair_12 _ _ _ _ _ h_odd_u1 h_287.2.2.2.2.1.2
  have h_a_12_u2_w1 := h_pair_21 _ _ _ _ _ h_odd_w1 h_287.2.2.2.1.2.1
  have h_a_21_u2_w1 := h_pair_12 _ _ _ _ _ h_odd_u2 h_287.2.2.2.2.2.1
  clear h_287
  exact ⟨⟨⟨h_abs_11, h_abs_21, h_abs_12⟩,
          ⟨⟨⟨⟨h_d_01_u1_w1, h_d_10_u1_w1⟩, ⟨h_d_01_u2_w2, h_d_10_u2_w2⟩⟩,
            ⟨⟨h_d_02_u1_w1, h_d_20_u1_w1⟩, ⟨h_d_02_u2_w2, h_d_20_u2_w2⟩⟩⟩,
           ⟨⟨h_d_12_u1_w1, h_d_21_u1_w1⟩, ⟨h_d_12_u2_w2, h_d_21_u2_w2⟩⟩⟩⟩,
         ⟨⟨⟨⟨h_a_01_u1_w2, h_a_10_u1_w2⟩, ⟨h_a_01_u2_w1, h_a_10_u2_w1⟩⟩,
           ⟨⟨h_a_02_u1_w2, h_a_20_u1_w2⟩, ⟨h_a_02_u2_w1, h_a_20_u2_w1⟩⟩⟩,
          ⟨⟨h_a_12_u1_w2, h_a_21_u1_w2⟩, ⟨h_a_12_u2_w1, h_a_21_u2_w1⟩⟩⟩⟩

/-- **Three-Layer Inter-Layer Opposite Sums, Midpoint Bridges, and Opposite-Pair Joint GCDs**:
    Under the hypotheses of `three_layer_inter_layer_summand_to_sum_gcd_absorption_of_lt_Q₃`:
    1. **All 12 exact same-layer-pair opposite diagonal and anti-diagonal sums**
       across `(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)` into `L(b, d + 2)`, `L(b + 2, d)`,
       `2 * L(b, d + 1)`, `2 * L(b + 1, d)`, `2 * L(b + 2, d + 1)`, and `2 * L(b + 1, d + 2)`.
    2. **All 12 exact balanced cross-layer opposite diagonal and anti-diagonal sums**
       across `(0, 1) + (1, 0)`, `(0, 2) + (2, 0)`, and `(1, 2) + (2, 1)` into
       `L(b + 1, d + 1)`, `L(2 * b + 1, 2 * d + 1)`, and `L(2 * b + 3, 2 * d + 3)`.
    3. **All 24 exact opposite-pair joint GCD laws** (12 same-layer-pair with automatic cancellation of `2`
       and 12 balanced cross-layer) reducing `gcd(gcd(S₁), gcd(S₂))` to `gcd(gcd(S₁), gcd(u_sum, v_sum))`. -/
theorem three_layer_inter_layer_opposite_sums_and_joint_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α)
    (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let w_a := (P₂ * a) % Q₂
    let s_a := (P₃ * a) % Q₃
    let wbar_a := Q₂ - w_a
    let sbar_a := Q₃ - s_a
    let v_c := (Q₂ * c) % P₂
    let z_c := (Q₃ * c) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    q = c * d →
    -- 1. All 12 exact same-layer-pair opposite diagonal and anti-diagonal sums
    (((((((w_a * b + (w_c * d + P₂)) + (wbar_a * b + (v_c * d + P₂)) = Q₂ * b + P₂ * (d + 2) ∧
          (s_a * b + (s_c * d + P₃)) + (sbar_a * b + (z_c * d + P₃)) = Q₃ * b + P₃ * (d + 2)) ∧
         ((w_a * b + (v_c * d + P₂)) + (wbar_a * b + (w_c * d + P₂)) = Q₂ * b + P₂ * (d + 2) ∧
          (s_a * b + (z_c * d + P₃)) + (sbar_a * b + (s_c * d + P₃)) = Q₃ * b + P₃ * (d + 2))) ∧
        ((((w_a * b + Q₂) + w_c * d) + ((wbar_a * b + Q₂) + v_c * d) = Q₂ * (b + 2) + P₂ * d ∧
          ((s_a * b + Q₃) + s_c * d) + ((sbar_a * b + Q₃) + z_c * d) = Q₃ * (b + 2) + P₃ * d) ∧
         (((w_a * b + Q₂) + v_c * d) + ((wbar_a * b + Q₂) + w_c * d) = Q₂ * (b + 2) + P₂ * d ∧
          ((s_a * b + Q₃) + z_c * d) + ((sbar_a * b + Q₃) + s_c * d) = Q₃ * (b + 2) + P₃ * d))) ∧
       ((((2 * (w_a * b) + (2 * w_c * d + P₂)) + (2 * (wbar_a * b) + (2 * v_c * d + P₂)) =
            2 * (Q₂ * b + P₂ * (d + 1)) ∧
          (2 * (s_a * b) + (2 * s_c * d + P₃)) + (2 * (sbar_a * b) + (2 * z_c * d + P₃)) =
            2 * (Q₃ * b + P₃ * (d + 1))) ∧
         ((2 * (w_a * b) + (2 * v_c * d + P₂)) + (2 * (wbar_a * b) + (2 * w_c * d + P₂)) =
            2 * (Q₂ * b + P₂ * (d + 1)) ∧
          (2 * (s_a * b) + (2 * z_c * d + P₃)) + (2 * (sbar_a * b) + (2 * s_c * d + P₃)) =
            2 * (Q₃ * b + P₃ * (d + 1)))) ∧
        ((((2 * w_a * b + Q₂) + 2 * (w_c * d)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) =
            2 * (Q₂ * (b + 1) + P₂ * d) ∧
          ((2 * s_a * b + Q₃) + 2 * (s_c * d)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) =
            2 * (Q₃ * (b + 1) + P₃ * d)) ∧
         (((2 * w_a * b + Q₂) + 2 * (v_c * d)) + ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) =
            2 * (Q₂ * (b + 1) + P₂ * d) ∧
          ((2 * s_a * b + Q₃) + 2 * (z_c * d)) + ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) =
            2 * (Q₃ * (b + 1) + P₃ * d))))) ∧
      ((((2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) + (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) =
           2 * (Q₂ * (b + 2) + P₂ * (d + 1)) ∧
         (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) + (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) =
           2 * (Q₃ * (b + 2) + P₃ * (d + 1))) ∧
        ((2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) + (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) =
           2 * (Q₂ * (b + 2) + P₂ * (d + 1)) ∧
         (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) + (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) =
           2 * (Q₃ * (b + 2) + P₃ * (d + 1)))) ∧
       ((((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) =
           2 * (Q₂ * (b + 1) + P₂ * (d + 2)) ∧
         ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) =
           2 * (Q₃ * (b + 1) + P₃ * (d + 2))) ∧
        (((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) =
           2 * (Q₂ * (b + 1) + P₂ * (d + 2)) ∧
         ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) =
           2 * (Q₃ * (b + 1) + P₃ * (d + 2)))))) ∧
    -- 2. All 12 exact balanced cross-layer opposite diagonal and anti-diagonal sums
    ((((((w_a * b + (w_c * d + P₂)) + ((wbar_a * b + Q₂) + v_c * d) = Q₂ * (b + 1) + P₂ * (d + 1) ∧
         (s_a * b + (s_c * d + P₃)) + ((sbar_a * b + Q₃) + z_c * d) = Q₃ * (b + 1) + P₃ * (d + 1)) ∧
        (((w_a * b + Q₂) + w_c * d) + (wbar_a * b + (v_c * d + P₂)) = Q₂ * (b + 1) + P₂ * (d + 1) ∧
         ((s_a * b + Q₃) + s_c * d) + (sbar_a * b + (z_c * d + P₃)) = Q₃ * (b + 1) + P₃ * (d + 1))) ∧
       (((w_a * b + (v_c * d + P₂)) + ((wbar_a * b + Q₂) + w_c * d) = Q₂ * (b + 1) + P₂ * (d + 1) ∧
         (s_a * b + (z_c * d + P₃)) + ((sbar_a * b + Q₃) + s_c * d) = Q₃ * (b + 1) + P₃ * (d + 1)) ∧
        (((w_a * b + Q₂) + v_c * d) + (wbar_a * b + (w_c * d + P₂)) = Q₂ * (b + 1) + P₂ * (d + 1) ∧
         ((s_a * b + Q₃) + z_c * d) + (sbar_a * b + (s_c * d + P₃)) = Q₃ * (b + 1) + P₃ * (d + 1)))) ∧
      ((((2 * (w_a * b) + (2 * w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) =
           Q₂ * (2 * b + 1) + P₂ * (2 * d + 1) ∧
         (2 * (s_a * b) + (2 * s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) =
           Q₃ * (2 * b + 1) + P₃ * (2 * d + 1)) ∧
        (((2 * w_a * b + Q₂) + 2 * (w_c * d)) + (2 * (wbar_a * b) + (2 * v_c * d + P₂)) =
           Q₂ * (2 * b + 1) + P₂ * (2 * d + 1) ∧
         ((2 * s_a * b + Q₃) + 2 * (s_c * d)) + (2 * (sbar_a * b) + (2 * z_c * d + P₃)) =
           Q₃ * (2 * b + 1) + P₃ * (2 * d + 1))) ∧
       (((2 * (w_a * b) + (2 * v_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) =
           Q₂ * (2 * b + 1) + P₂ * (2 * d + 1) ∧
         (2 * (s_a * b) + (2 * z_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) =
           Q₃ * (2 * b + 1) + P₃ * (2 * d + 1)) ∧
        (((2 * w_a * b + Q₂) + 2 * (v_c * d)) + (2 * (wbar_a * b) + (2 * w_c * d + P₂)) =
           Q₂ * (2 * b + 1) + P₂ * (2 * d + 1) ∧
         ((2 * s_a * b + Q₃) + 2 * (z_c * d)) + (2 * (sbar_a * b) + (2 * s_c * d + P₃)) =
           Q₃ * (2 * b + 1) + P₃ * (2 * d + 1))))) ∧
     ((((2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) =
          Q₂ * (2 * b + 3) + P₂ * (2 * d + 3) ∧
        (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) =
          Q₃ * (2 * b + 3) + P₃ * (2 * d + 3)) ∧
       (((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) + (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) =
          Q₂ * (2 * b + 3) + P₂ * (2 * d + 3) ∧
        ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) + (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) =
          Q₃ * (2 * b + 3) + P₃ * (2 * d + 3))) ∧
      (((2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) =
          Q₂ * (2 * b + 3) + P₂ * (2 * d + 3) ∧
        (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) =
          Q₃ * (2 * b + 3) + P₃ * (2 * d + 3)) ∧
       (((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) + (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) =
          Q₂ * (2 * b + 3) + P₂ * (2 * d + 3) ∧
        ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) + (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) =
          Q₃ * (2 * b + 3) + P₃ * (2 * d + 3)))))) ∧
    -- 3. All 24 exact opposite-pair joint GCD laws
    (((((Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃)))
           (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃))) (Nat.gcd b (d + 2)) ∧
         Nat.gcd (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)))
           (Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃))) =
           Nat.gcd (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃))) (Nat.gcd b (d + 2))) ∧
        (Nat.gcd (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d))
           (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) =
           Nat.gcd (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d)) (Nat.gcd (b + 2) d) ∧
         Nat.gcd (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d))
           (Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d)) =
           Nat.gcd (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d)) (Nat.gcd (b + 2) d))) ∧
       ((Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
             (Nat.gcd b (d + 1)) ∧
         Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)))
             (Nat.gcd b (d + 1))) ∧
        (Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))) =
           Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
             (Nat.gcd (b + 1) d) ∧
         Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d))) =
           Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)))
             (Nat.gcd (b + 1) d)))) ∧
      (((Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)))
             (Nat.gcd (b + 2) (d + 1)) ∧
         Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)))
             (Nat.gcd (b + 2) (d + 1))) ∧
        (Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)))
             (Nat.gcd (b + 1) (d + 2)) ∧
         Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃))) =
           Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)))
             (Nat.gcd (b + 1) (d + 2)))))) ∧
     ((((Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃)))
           (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) =
           Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃)))
             (Nat.gcd (b + 1) (d + 1)) ∧
         Nat.gcd (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d))
           (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d))
             (Nat.gcd (b + 1) (d + 1))) ∧
        (Nat.gcd (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)))
           (Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d)) =
           Nat.gcd (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)))
             (Nat.gcd (b + 1) (d + 1)) ∧
         Nat.gcd (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d))
           (Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃))) =
           Nat.gcd (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d))
             (Nat.gcd (b + 1) (d + 1)))) ∧
       ((Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))) =
           Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
             (Nat.gcd (2 * b + 1) (2 * d + 1)) ∧
         Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
           (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
             (Nat.gcd (2 * b + 1) (2 * d + 1))) ∧
        (Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d))) =
           Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)))
             (Nat.gcd (2 * b + 1) (2 * d + 1)) ∧
         Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)))
           (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃))) =
           Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)))
             (Nat.gcd (2 * b + 1) (2 * d + 1))))) ∧
      (((Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)))
             (Nat.gcd (2 * b + 3) (2 * d + 3)) ∧
         Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)))
             (Nat.gcd (2 * b + 3) (2 * d + 3))) ∧
        (Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)))
             (Nat.gcd (2 * b + 3) (2 * d + 3)) ∧
         Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃))) =
           Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)))
             (Nat.gcd (2 * b + 3) (2 * d + 3))))))) := by
  intro q w_a s_a wbar_a sbar_a v_c z_c w_c s_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by
    by_contra h_le
    have h0 : P₃ = 0 := Nat.le_zero.mp (Nat.not_lt.mp h_le)
    have h_det0 : 0 = Q₃ * P₂ + 1 := by
      calc 0 = 0 * Q₂ := by ring
        _ = P₃ * Q₂ := by rw [h0]
        _ = Q₃ * P₂ + 1 := h_det3
    exact Nat.succ_ne_zero (Q₃ * P₂) h_det0.symm
  have h_wbar_a : w_a + wbar_a = Q₂ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₂))
  have h_sbar_a : s_a + sbar_a = Q₃ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₃))
  have h_wc_vc : w_c + v_c = P₂ := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hP₂))
  have h_sc_zc : s_c + z_c = P₃ := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hP₃))
  have h_u0_w : w_a * b + wbar_a * b = Q₂ * b := by
    calc w_a * b + wbar_a * b = (w_a + wbar_a) * b := by ring
      _ = Q₂ * b := by rw [h_wbar_a]
  have h_u0_s : s_a * b + sbar_a * b = Q₃ * b := by
    calc s_a * b + sbar_a * b = (s_a + sbar_a) * b := by ring
      _ = Q₃ * b := by rw [h_sbar_a]
  have h_w0_w : w_c * d + v_c * d = P₂ * d := by
    calc w_c * d + v_c * d = (w_c + v_c) * d := by ring
      _ = P₂ * d := by rw [h_wc_vc]
  have h_w0_s : s_c * d + z_c * d = P₃ * d := by
    calc s_c * d + z_c * d = (s_c + z_c) * d := by ring
      _ = P₃ * d := by rw [h_sc_zc]
  -- Helper lemmas for 1 and 2
  have h_s_01_d_w : (w_a * b + (w_c * d + P₂)) + (wbar_a * b + (v_c * d + P₂)) = Q₂ * b + P₂ * (d + 2) := by
    calc (w_a * b + (w_c * d + P₂)) + (wbar_a * b + (v_c * d + P₂))
        = (w_a * b + wbar_a * b) + (w_c * d + v_c * d) + 2 * P₂ := by ring
      _ = Q₂ * b + P₂ * d + 2 * P₂ := by rw [h_u0_w, h_w0_w]
      _ = Q₂ * b + P₂ * (d + 2) := by ring
  have h_s_01_d_s : (s_a * b + (s_c * d + P₃)) + (sbar_a * b + (z_c * d + P₃)) = Q₃ * b + P₃ * (d + 2) := by
    calc (s_a * b + (s_c * d + P₃)) + (sbar_a * b + (z_c * d + P₃))
        = (s_a * b + sbar_a * b) + (s_c * d + z_c * d) + 2 * P₃ := by ring
      _ = Q₃ * b + P₃ * d + 2 * P₃ := by rw [h_u0_s, h_w0_s]
      _ = Q₃ * b + P₃ * (d + 2) := by ring
  have h_s_01_a_w : (w_a * b + (v_c * d + P₂)) + (wbar_a * b + (w_c * d + P₂)) = Q₂ * b + P₂ * (d + 2) := by
    calc (w_a * b + (v_c * d + P₂)) + (wbar_a * b + (w_c * d + P₂))
        = (w_a * b + (w_c * d + P₂)) + (wbar_a * b + (v_c * d + P₂)) := by ring
      _ = Q₂ * b + P₂ * (d + 2) := h_s_01_d_w
  have h_s_01_a_s : (s_a * b + (z_c * d + P₃)) + (sbar_a * b + (s_c * d + P₃)) = Q₃ * b + P₃ * (d + 2) := by
    calc (s_a * b + (z_c * d + P₃)) + (sbar_a * b + (s_c * d + P₃))
        = (s_a * b + (s_c * d + P₃)) + (sbar_a * b + (z_c * d + P₃)) := by ring
      _ = Q₃ * b + P₃ * (d + 2) := h_s_01_d_s
  have h_s_10_d_w : ((w_a * b + Q₂) + w_c * d) + ((wbar_a * b + Q₂) + v_c * d) = Q₂ * (b + 2) + P₂ * d := by
    calc ((w_a * b + Q₂) + w_c * d) + ((wbar_a * b + Q₂) + v_c * d)
        = (w_a * b + wbar_a * b) + 2 * Q₂ + (w_c * d + v_c * d) := by ring
      _ = Q₂ * b + 2 * Q₂ + P₂ * d := by rw [h_u0_w, h_w0_w]
      _ = Q₂ * (b + 2) + P₂ * d := by ring
  have h_s_10_d_s : ((s_a * b + Q₃) + s_c * d) + ((sbar_a * b + Q₃) + z_c * d) = Q₃ * (b + 2) + P₃ * d := by
    calc ((s_a * b + Q₃) + s_c * d) + ((sbar_a * b + Q₃) + z_c * d)
        = (s_a * b + sbar_a * b) + 2 * Q₃ + (s_c * d + z_c * d) := by ring
      _ = Q₃ * b + 2 * Q₃ + P₃ * d := by rw [h_u0_s, h_w0_s]
      _ = Q₃ * (b + 2) + P₃ * d := by ring
  have h_s_10_a_w : ((w_a * b + Q₂) + v_c * d) + ((wbar_a * b + Q₂) + w_c * d) = Q₂ * (b + 2) + P₂ * d := by
    calc ((w_a * b + Q₂) + v_c * d) + ((wbar_a * b + Q₂) + w_c * d)
        = ((w_a * b + Q₂) + w_c * d) + ((wbar_a * b + Q₂) + v_c * d) := by ring
      _ = Q₂ * (b + 2) + P₂ * d := h_s_10_d_w
  have h_s_10_a_s : ((s_a * b + Q₃) + z_c * d) + ((sbar_a * b + Q₃) + s_c * d) = Q₃ * (b + 2) + P₃ * d := by
    calc ((s_a * b + Q₃) + z_c * d) + ((sbar_a * b + Q₃) + s_c * d)
        = ((s_a * b + Q₃) + s_c * d) + ((sbar_a * b + Q₃) + z_c * d) := by ring
      _ = Q₃ * (b + 2) + P₃ * d := h_s_10_d_s
  have h_s_02_d_w :
      (2 * (w_a * b) + (2 * w_c * d + P₂)) + (2 * (wbar_a * b) + (2 * v_c * d + P₂)) =
        2 * (Q₂ * b + P₂ * (d + 1)) := by
    calc (2 * (w_a * b) + (2 * w_c * d + P₂)) + (2 * (wbar_a * b) + (2 * v_c * d + P₂))
        = 2 * (w_a * b + wbar_a * b) + 2 * (w_c * d + v_c * d) + 2 * P₂ := by ring
      _ = 2 * (Q₂ * b) + 2 * (P₂ * d) + 2 * P₂ := by rw [h_u0_w, h_w0_w]
      _ = 2 * (Q₂ * b + P₂ * (d + 1)) := by ring
  have h_s_02_d_s :
      (2 * (s_a * b) + (2 * s_c * d + P₃)) + (2 * (sbar_a * b) + (2 * z_c * d + P₃)) =
        2 * (Q₃ * b + P₃ * (d + 1)) := by
    calc (2 * (s_a * b) + (2 * s_c * d + P₃)) + (2 * (sbar_a * b) + (2 * z_c * d + P₃))
        = 2 * (s_a * b + sbar_a * b) + 2 * (s_c * d + z_c * d) + 2 * P₃ := by ring
      _ = 2 * (Q₃ * b) + 2 * (P₃ * d) + 2 * P₃ := by rw [h_u0_s, h_w0_s]
      _ = 2 * (Q₃ * b + P₃ * (d + 1)) := by ring
  have h_s_02_a_w :
      (2 * (w_a * b) + (2 * v_c * d + P₂)) + (2 * (wbar_a * b) + (2 * w_c * d + P₂)) =
        2 * (Q₂ * b + P₂ * (d + 1)) := by
    calc (2 * (w_a * b) + (2 * v_c * d + P₂)) + (2 * (wbar_a * b) + (2 * w_c * d + P₂))
        = (2 * (w_a * b) + (2 * w_c * d + P₂)) + (2 * (wbar_a * b) + (2 * v_c * d + P₂)) := by ring
      _ = 2 * (Q₂ * b + P₂ * (d + 1)) := h_s_02_d_w
  have h_s_02_a_s :
      (2 * (s_a * b) + (2 * z_c * d + P₃)) + (2 * (sbar_a * b) + (2 * s_c * d + P₃)) =
        2 * (Q₃ * b + P₃ * (d + 1)) := by
    calc (2 * (s_a * b) + (2 * z_c * d + P₃)) + (2 * (sbar_a * b) + (2 * s_c * d + P₃))
        = (2 * (s_a * b) + (2 * s_c * d + P₃)) + (2 * (sbar_a * b) + (2 * z_c * d + P₃)) := by ring
      _ = 2 * (Q₃ * b + P₃ * (d + 1)) := h_s_02_d_s
  have h_s_20_d_w :
      ((2 * w_a * b + Q₂) + 2 * (w_c * d)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) =
        2 * (Q₂ * (b + 1) + P₂ * d) := by
    calc ((2 * w_a * b + Q₂) + 2 * (w_c * d)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d))
        = 2 * (w_a * b + wbar_a * b) + 2 * Q₂ + 2 * (w_c * d + v_c * d) := by ring
      _ = 2 * (Q₂ * b) + 2 * Q₂ + 2 * (P₂ * d) := by rw [h_u0_w, h_w0_w]
      _ = 2 * (Q₂ * (b + 1) + P₂ * d) := by ring
  have h_s_20_d_s :
      ((2 * s_a * b + Q₃) + 2 * (s_c * d)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) =
        2 * (Q₃ * (b + 1) + P₃ * d) := by
    calc ((2 * s_a * b + Q₃) + 2 * (s_c * d)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))
        = 2 * (s_a * b + sbar_a * b) + 2 * Q₃ + 2 * (s_c * d + z_c * d) := by ring
      _ = 2 * (Q₃ * b) + 2 * Q₃ + 2 * (P₃ * d) := by rw [h_u0_s, h_w0_s]
      _ = 2 * (Q₃ * (b + 1) + P₃ * d) := by ring
  have h_s_20_a_w :
      ((2 * w_a * b + Q₂) + 2 * (v_c * d)) + ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) =
        2 * (Q₂ * (b + 1) + P₂ * d) := by
    calc ((2 * w_a * b + Q₂) + 2 * (v_c * d)) + ((2 * wbar_a * b + Q₂) + 2 * (w_c * d))
        = ((2 * w_a * b + Q₂) + 2 * (w_c * d)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) := by ring
      _ = 2 * (Q₂ * (b + 1) + P₂ * d) := h_s_20_d_w
  have h_s_20_a_s :
      ((2 * s_a * b + Q₃) + 2 * (z_c * d)) + ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) =
        2 * (Q₃ * (b + 1) + P₃ * d) := by
    calc ((2 * s_a * b + Q₃) + 2 * (z_c * d)) + ((2 * sbar_a * b + Q₃) + 2 * (s_c * d))
        = ((2 * s_a * b + Q₃) + 2 * (s_c * d)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) := by ring
      _ = 2 * (Q₃ * (b + 1) + P₃ * d) := h_s_20_d_s
  have h_s_12_d_w :
      (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) + (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) =
        2 * (Q₂ * (b + 2) + P₂ * (d + 1)) := by
    calc (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) + (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂))
        = 2 * (w_a * b + wbar_a * b) + 4 * Q₂ + 2 * (w_c * d + v_c * d) + 2 * P₂ := by ring
      _ = 2 * (Q₂ * b) + 4 * Q₂ + 2 * (P₂ * d) + 2 * P₂ := by rw [h_u0_w, h_w0_w]
      _ = 2 * (Q₂ * (b + 2) + P₂ * (d + 1)) := by ring
  have h_s_12_d_s :
      (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) + (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) =
        2 * (Q₃ * (b + 2) + P₃ * (d + 1)) := by
    calc (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) + (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))
        = 2 * (s_a * b + sbar_a * b) + 4 * Q₃ + 2 * (s_c * d + z_c * d) + 2 * P₃ := by ring
      _ = 2 * (Q₃ * b) + 4 * Q₃ + 2 * (P₃ * d) + 2 * P₃ := by rw [h_u0_s, h_w0_s]
      _ = 2 * (Q₃ * (b + 2) + P₃ * (d + 1)) := by ring
  have h_s_12_a_w :
      (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) + (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) =
        2 * (Q₂ * (b + 2) + P₂ * (d + 1)) := by
    calc (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) + (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂))
        = (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) + (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) := by ring
      _ = 2 * (Q₂ * (b + 2) + P₂ * (d + 1)) := h_s_12_d_w
  have h_s_12_a_s :
      (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) + (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) =
        2 * (Q₃ * (b + 2) + P₃ * (d + 1)) := by
    calc (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) + (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃))
        = (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) + (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) := by ring
      _ = 2 * (Q₃ * (b + 2) + P₃ * (d + 1)) := h_s_12_d_s
  have h_s_21_d_w :
      ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) =
        2 * (Q₂ * (b + 1) + P₂ * (d + 2)) := by
    calc ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂))
        = 2 * (w_a * b + wbar_a * b) + 2 * Q₂ + 2 * (w_c * d + v_c * d) + 4 * P₂ := by ring
      _ = 2 * (Q₂ * b) + 2 * Q₂ + 2 * (P₂ * d) + 4 * P₂ := by rw [h_u0_w, h_w0_w]
      _ = 2 * (Q₂ * (b + 1) + P₂ * (d + 2)) := by ring
  have h_s_21_d_s :
      ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) =
        2 * (Q₃ * (b + 1) + P₃ * (d + 2)) := by
    calc ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))
        = 2 * (s_a * b + sbar_a * b) + 2 * Q₃ + 2 * (s_c * d + z_c * d) + 4 * P₃ := by ring
      _ = 2 * (Q₃ * b) + 2 * Q₃ + 2 * (P₃ * d) + 4 * P₃ := by rw [h_u0_s, h_w0_s]
      _ = 2 * (Q₃ * (b + 1) + P₃ * (d + 2)) := by ring
  have h_s_21_a_w :
      ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) =
        2 * (Q₂ * (b + 1) + P₂ * (d + 2)) := by
    calc ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂))
        = ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) := by ring
      _ = 2 * (Q₂ * (b + 1) + P₂ * (d + 2)) := h_s_21_d_w
  have h_s_21_a_s :
      ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) =
        2 * (Q₃ * (b + 1) + P₃ * (d + 2)) := by
    calc ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃))
        = ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) := by ring
      _ = 2 * (Q₃ * (b + 1) + P₃ * (d + 2)) := h_s_21_d_s
  -- 2. Balanced cross-layer opposite sums
  have h_b_01_d1_w : (w_a * b + (w_c * d + P₂)) + ((wbar_a * b + Q₂) + v_c * d) = Q₂ * (b + 1) + P₂ * (d + 1) := by
    calc (w_a * b + (w_c * d + P₂)) + ((wbar_a * b + Q₂) + v_c * d)
        = (w_a * b + wbar_a * b) + Q₂ + (w_c * d + v_c * d) + P₂ := by ring
      _ = Q₂ * b + Q₂ + P₂ * d + P₂ := by rw [h_u0_w, h_w0_w]
      _ = Q₂ * (b + 1) + P₂ * (d + 1) := by ring
  have h_b_01_d1_s : (s_a * b + (s_c * d + P₃)) + ((sbar_a * b + Q₃) + z_c * d) = Q₃ * (b + 1) + P₃ * (d + 1) := by
    calc (s_a * b + (s_c * d + P₃)) + ((sbar_a * b + Q₃) + z_c * d)
        = (s_a * b + sbar_a * b) + Q₃ + (s_c * d + z_c * d) + P₃ := by ring
      _ = Q₃ * b + Q₃ + P₃ * d + P₃ := by rw [h_u0_s, h_w0_s]
      _ = Q₃ * (b + 1) + P₃ * (d + 1) := by ring
  have h_b_01_d2_w : ((w_a * b + Q₂) + w_c * d) + (wbar_a * b + (v_c * d + P₂)) = Q₂ * (b + 1) + P₂ * (d + 1) := by
    calc ((w_a * b + Q₂) + w_c * d) + (wbar_a * b + (v_c * d + P₂))
        = (w_a * b + (w_c * d + P₂)) + ((wbar_a * b + Q₂) + v_c * d) := by ring
      _ = Q₂ * (b + 1) + P₂ * (d + 1) := h_b_01_d1_w
  have h_b_01_d2_s : ((s_a * b + Q₃) + s_c * d) + (sbar_a * b + (z_c * d + P₃)) = Q₃ * (b + 1) + P₃ * (d + 1) := by
    calc ((s_a * b + Q₃) + s_c * d) + (sbar_a * b + (z_c * d + P₃))
        = (s_a * b + (s_c * d + P₃)) + ((sbar_a * b + Q₃) + z_c * d) := by ring
      _ = Q₃ * (b + 1) + P₃ * (d + 1) := h_b_01_d1_s
  have h_b_01_a1_w : (w_a * b + (v_c * d + P₂)) + ((wbar_a * b + Q₂) + w_c * d) = Q₂ * (b + 1) + P₂ * (d + 1) := by
    calc (w_a * b + (v_c * d + P₂)) + ((wbar_a * b + Q₂) + w_c * d)
        = (w_a * b + (w_c * d + P₂)) + ((wbar_a * b + Q₂) + v_c * d) := by ring
      _ = Q₂ * (b + 1) + P₂ * (d + 1) := h_b_01_d1_w
  have h_b_01_a1_s : (s_a * b + (z_c * d + P₃)) + ((sbar_a * b + Q₃) + s_c * d) = Q₃ * (b + 1) + P₃ * (d + 1) := by
    calc (s_a * b + (z_c * d + P₃)) + ((sbar_a * b + Q₃) + s_c * d)
        = (s_a * b + (s_c * d + P₃)) + ((sbar_a * b + Q₃) + z_c * d) := by ring
      _ = Q₃ * (b + 1) + P₃ * (d + 1) := h_b_01_d1_s
  have h_b_01_a2_w : ((w_a * b + Q₂) + v_c * d) + (wbar_a * b + (w_c * d + P₂)) = Q₂ * (b + 1) + P₂ * (d + 1) := by
    calc ((w_a * b + Q₂) + v_c * d) + (wbar_a * b + (w_c * d + P₂))
        = (w_a * b + (w_c * d + P₂)) + ((wbar_a * b + Q₂) + v_c * d) := by ring
      _ = Q₂ * (b + 1) + P₂ * (d + 1) := h_b_01_d1_w
  have h_b_01_a2_s : ((s_a * b + Q₃) + z_c * d) + (sbar_a * b + (s_c * d + P₃)) = Q₃ * (b + 1) + P₃ * (d + 1) := by
    calc ((s_a * b + Q₃) + z_c * d) + (sbar_a * b + (s_c * d + P₃))
        = (s_a * b + (s_c * d + P₃)) + ((sbar_a * b + Q₃) + z_c * d) := by ring
      _ = Q₃ * (b + 1) + P₃ * (d + 1) := h_b_01_d1_s
  have h_b_02_d1_w :
      (2 * (w_a * b) + (2 * w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) =
        Q₂ * (2 * b + 1) + P₂ * (2 * d + 1) := by
    calc (2 * (w_a * b) + (2 * w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d))
        = 2 * (w_a * b + wbar_a * b) + Q₂ + 2 * (w_c * d + v_c * d) + P₂ := by ring
      _ = 2 * (Q₂ * b) + Q₂ + 2 * (P₂ * d) + P₂ := by rw [h_u0_w, h_w0_w]
      _ = Q₂ * (2 * b + 1) + P₂ * (2 * d + 1) := by ring
  have h_b_02_d1_s :
      (2 * (s_a * b) + (2 * s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) =
        Q₃ * (2 * b + 1) + P₃ * (2 * d + 1) := by
    calc (2 * (s_a * b) + (2 * s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))
        = 2 * (s_a * b + sbar_a * b) + Q₃ + 2 * (s_c * d + z_c * d) + P₃ := by ring
      _ = 2 * (Q₃ * b) + Q₃ + 2 * (P₃ * d) + P₃ := by rw [h_u0_s, h_w0_s]
      _ = Q₃ * (2 * b + 1) + P₃ * (2 * d + 1) := by ring
  have h_b_02_d2_w :
      ((2 * w_a * b + Q₂) + 2 * (w_c * d)) + (2 * (wbar_a * b) + (2 * v_c * d + P₂)) =
        Q₂ * (2 * b + 1) + P₂ * (2 * d + 1) := by
    calc ((2 * w_a * b + Q₂) + 2 * (w_c * d)) + (2 * (wbar_a * b) + (2 * v_c * d + P₂))
        = (2 * (w_a * b) + (2 * w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) := by ring
      _ = Q₂ * (2 * b + 1) + P₂ * (2 * d + 1) := h_b_02_d1_w
  have h_b_02_d2_s :
      ((2 * s_a * b + Q₃) + 2 * (s_c * d)) + (2 * (sbar_a * b) + (2 * z_c * d + P₃)) =
        Q₃ * (2 * b + 1) + P₃ * (2 * d + 1) := by
    calc ((2 * s_a * b + Q₃) + 2 * (s_c * d)) + (2 * (sbar_a * b) + (2 * z_c * d + P₃))
        = (2 * (s_a * b) + (2 * s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) := by ring
      _ = Q₃ * (2 * b + 1) + P₃ * (2 * d + 1) := h_b_02_d1_s
  have h_b_02_a1_w :
      (2 * (w_a * b) + (2 * v_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) =
        Q₂ * (2 * b + 1) + P₂ * (2 * d + 1) := by
    calc (2 * (w_a * b) + (2 * v_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (w_c * d))
        = (2 * (w_a * b) + (2 * w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) := by ring
      _ = Q₂ * (2 * b + 1) + P₂ * (2 * d + 1) := h_b_02_d1_w
  have h_b_02_a1_s :
      (2 * (s_a * b) + (2 * z_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) =
        Q₃ * (2 * b + 1) + P₃ * (2 * d + 1) := by
    calc (2 * (s_a * b) + (2 * z_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (s_c * d))
        = (2 * (s_a * b) + (2 * s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) := by ring
      _ = Q₃ * (2 * b + 1) + P₃ * (2 * d + 1) := h_b_02_d1_s
  have h_b_02_a2_w :
      ((2 * w_a * b + Q₂) + 2 * (v_c * d)) + (2 * (wbar_a * b) + (2 * w_c * d + P₂)) =
        Q₂ * (2 * b + 1) + P₂ * (2 * d + 1) := by
    calc ((2 * w_a * b + Q₂) + 2 * (v_c * d)) + (2 * (wbar_a * b) + (2 * w_c * d + P₂))
        = (2 * (w_a * b) + (2 * w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) := by ring
      _ = Q₂ * (2 * b + 1) + P₂ * (2 * d + 1) := h_b_02_d1_w
  have h_b_02_a2_s :
      ((2 * s_a * b + Q₃) + 2 * (z_c * d)) + (2 * (sbar_a * b) + (2 * s_c * d + P₃)) =
        Q₃ * (2 * b + 1) + P₃ * (2 * d + 1) := by
    calc ((2 * s_a * b + Q₃) + 2 * (z_c * d)) + (2 * (sbar_a * b) + (2 * s_c * d + P₃))
        = (2 * (s_a * b) + (2 * s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) := by ring
      _ = Q₃ * (2 * b + 1) + P₃ * (2 * d + 1) := h_b_02_d1_s
  have h_b_12_d1_w :
      (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) =
        Q₂ * (2 * b + 3) + P₂ * (2 * d + 3) := by
    calc (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂))
        = 2 * (w_a * b + wbar_a * b) + 3 * Q₂ + 2 * (w_c * d + v_c * d) + 3 * P₂ := by ring
      _ = 2 * (Q₂ * b) + 3 * Q₂ + 2 * (P₂ * d) + 3 * P₂ := by rw [h_u0_w, h_w0_w]
      _ = Q₂ * (2 * b + 3) + P₂ * (2 * d + 3) := by ring
  have h_b_12_d1_s :
      (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) =
        Q₃ * (2 * b + 3) + P₃ * (2 * d + 3) := by
    calc (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))
        = 2 * (s_a * b + sbar_a * b) + 3 * Q₃ + 2 * (s_c * d + z_c * d) + 3 * P₃ := by ring
      _ = 2 * (Q₃ * b) + 3 * Q₃ + 2 * (P₃ * d) + 3 * P₃ := by rw [h_u0_s, h_w0_s]
      _ = Q₃ * (2 * b + 3) + P₃ * (2 * d + 3) := by ring
  have h_b_12_d2_w :
      ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) + (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) =
        Q₂ * (2 * b + 3) + P₂ * (2 * d + 3) := by
    calc ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) + (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂))
        = (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) := by ring
      _ = Q₂ * (2 * b + 3) + P₂ * (2 * d + 3) := h_b_12_d1_w
  have h_b_12_d2_s :
      ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) + (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) =
        Q₃ * (2 * b + 3) + P₃ * (2 * d + 3) := by
    calc ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) + (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))
        = (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) := by ring
      _ = Q₃ * (2 * b + 3) + P₃ * (2 * d + 3) := h_b_12_d1_s
  have h_b_12_a1_w :
      (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) =
        Q₂ * (2 * b + 3) + P₂ * (2 * d + 3) := by
    calc (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂))
        = (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) := by ring
      _ = Q₂ * (2 * b + 3) + P₂ * (2 * d + 3) := h_b_12_d1_w
  have h_b_12_a1_s :
      (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) =
        Q₃ * (2 * b + 3) + P₃ * (2 * d + 3) := by
    calc (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃))
        = (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) := by ring
      _ = Q₃ * (2 * b + 3) + P₃ * (2 * d + 3) := h_b_12_d1_s
  have h_b_12_a2_w :
      ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) + (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) =
        Q₂ * (2 * b + 3) + P₂ * (2 * d + 3) := by
    calc ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) + (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂))
        = (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) + ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) := by ring
      _ = Q₂ * (2 * b + 3) + P₂ * (2 * d + 3) := h_b_12_d1_w
  have h_b_12_a2_s :
      ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) + (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) =
        Q₃ * (2 * b + 3) + P₃ * (2 * d + 3) := by
    calc ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) + (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃))
        = (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) + ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) := by ring
      _ = Q₃ * (2 * b + 3) + P₃ * (2 * d + 3) := h_b_12_d1_s
  -- 3. All 24 exact opposite-pair joint GCD laws
  have h_gcd_sl2 : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · have h1 : (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := by
        calc (Q₃ * u + P₃ * v) * Q₂ = Q₂ * Q₃ * u + (P₃ * Q₂) * v := by ring
          _ = Q₂ * Q₃ * u + (Q₃ * P₂ + 1) * v := by rw [h_det3]
          _ = (Q₂ * u + P₂ * v) * Q₃ + v := by ring
      have h2 : (Q₂ * u + P₂ * v) * P₃ = (Q₃ * u + P₃ * v) * P₂ + u := by
        calc (Q₂ * u + P₂ * v) * P₃ = (P₃ * Q₂) * u + P₂ * P₃ * v := by ring
          _ = (Q₃ * P₂ + 1) * u + P₂ * P₃ * v := by rw [h_det3]
          _ = (Q₃ * u + P₃ * v) * P₂ + u := by ring
      have hL2 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ Q₂ * u + P₂ * v := Nat.gcd_dvd_left _ _
      have hL3 : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ Q₃ * u + P₃ * v := Nat.gcd_dvd_right _ _
      have hv : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ v :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hL2 Q₃)).mp (h1 ▸ dvd_mul_of_dvd_left hL3 Q₂)
      have hu : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ u :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hL3 P₂)).mp (h2 ▸ dvd_mul_of_dvd_left hL2 P₃)
      exact Nat.dvd_gcd hu hv
    · exact Nat.dvd_gcd
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₂)
                 (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₂))
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) Q₃)
                 (dvd_mul_of_dvd_right (Nat.gcd_dvd_right u v) P₃))
  have h_299 := three_layer_inter_layer_summand_to_sum_gcd_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_abs_11 := h_299.1.1.1
  have h_odd_d_02_1 := h_299.1.2.1.2.1.1.1
  have h_odd_d_20_1 := h_299.1.2.1.2.1.2.1
  have h_odd_d_12_1 := h_299.1.2.2.1.1.1
  have h_odd_d_21_1 := h_299.1.2.2.1.2.1
  have h_odd_a_02_1 := h_299.2.1.2.1.1.1
  have h_odd_a_20_1 := h_299.2.1.2.1.2.1
  have h_odd_a_12_1 := h_299.2.2.1.1.1
  have h_odd_a_21_1 := h_299.2.2.1.2.1
  clear h_299
  have h_opp_1 : ∀ X_w X_s Y_w Y_s u v : ℕ,
      X_w + Y_w = Q₂ * u + P₂ * v →
      X_s + Y_s = Q₃ * u + P₃ * v →
      Nat.gcd (Nat.gcd X_w X_s) (Nat.gcd Y_w Y_s) =
      Nat.gcd (Nat.gcd X_w X_s) (Nat.gcd u v) := by
    intro X_w X_s Y_w Y_s u v hW hS
    rw [← (h_abs_11 X_w X_s Y_w Y_s).1, hW, hS, h_gcd_sl2]
  have h_opp_2 : ∀ X_w X_s Y_w Y_s u v : ℕ,
      Nat.Coprime 2 (Nat.gcd X_w X_s) →
      X_w + Y_w = 2 * (Q₂ * u + P₂ * v) →
      X_s + Y_s = 2 * (Q₃ * u + P₃ * v) →
      Nat.gcd (Nat.gcd X_w X_s) (Nat.gcd Y_w Y_s) =
      Nat.gcd (Nat.gcd X_w X_s) (Nat.gcd u v) := by
    intro X_w X_s Y_w Y_s u v hcop hW hS
    rw [← (h_abs_11 X_w X_s Y_w Y_s).1, hW, hS, Nat.gcd_mul_left, h_gcd_sl2,
        Nat.gcd_comm, hcop.gcd_mul_left_cancel (Nat.gcd u v), Nat.gcd_comm]
  exact ⟨⟨⟨⟨⟨⟨⟨h_s_01_d_w, h_s_01_d_s⟩, ⟨h_s_01_a_w, h_s_01_a_s⟩⟩,
             ⟨⟨h_s_10_d_w, h_s_10_d_s⟩, ⟨h_s_10_a_w, h_s_10_a_s⟩⟩⟩,
            ⟨⟨⟨h_s_02_d_w, h_s_02_d_s⟩, ⟨h_s_02_a_w, h_s_02_a_s⟩⟩,
             ⟨⟨h_s_20_d_w, h_s_20_d_s⟩, ⟨h_s_20_a_w, h_s_20_a_s⟩⟩⟩⟩,
           ⟨⟨⟨h_s_12_d_w, h_s_12_d_s⟩, ⟨h_s_12_a_w, h_s_12_a_s⟩⟩,
            ⟨⟨h_s_21_d_w, h_s_21_d_s⟩, ⟨h_s_21_a_w, h_s_21_a_s⟩⟩⟩⟩,
          ⟨⟨⟨⟨⟨h_b_01_d1_w, h_b_01_d1_s⟩, ⟨h_b_01_d2_w, h_b_01_d2_s⟩⟩,
             ⟨⟨h_b_01_a1_w, h_b_01_a1_s⟩, ⟨h_b_01_a2_w, h_b_01_a2_s⟩⟩⟩,
            ⟨⟨⟨h_b_02_d1_w, h_b_02_d1_s⟩, ⟨h_b_02_d2_w, h_b_02_d2_s⟩⟩,
             ⟨⟨h_b_02_a1_w, h_b_02_a1_s⟩, ⟨h_b_02_a2_w, h_b_02_a2_s⟩⟩⟩⟩,
           ⟨⟨⟨h_b_12_d1_w, h_b_12_d1_s⟩, ⟨h_b_12_d2_w, h_b_12_d2_s⟩⟩,
            ⟨⟨h_b_12_a1_w, h_b_12_a1_s⟩, ⟨h_b_12_a2_w, h_b_12_a2_s⟩⟩⟩⟩⟩,
         ⟨⟨⟨⟨⟨h_opp_1 _ _ _ _ b (d + 2) h_s_01_d_w h_s_01_d_s,
              h_opp_1 _ _ _ _ b (d + 2) h_s_01_a_w h_s_01_a_s⟩,
             ⟨h_opp_1 _ _ _ _ (b + 2) d h_s_10_d_w h_s_10_d_s,
              h_opp_1 _ _ _ _ (b + 2) d h_s_10_a_w h_s_10_a_s⟩⟩,
            ⟨⟨h_opp_2 _ _ _ _ b (d + 1) h_odd_d_02_1 h_s_02_d_w h_s_02_d_s,
              h_opp_2 _ _ _ _ b (d + 1) h_odd_a_02_1 h_s_02_a_w h_s_02_a_s⟩,
             ⟨h_opp_2 _ _ _ _ (b + 1) d h_odd_d_20_1 h_s_20_d_w h_s_20_d_s,
              h_opp_2 _ _ _ _ (b + 1) d h_odd_a_20_1 h_s_20_a_w h_s_20_a_s⟩⟩⟩,
           ⟨⟨h_opp_2 _ _ _ _ (b + 2) (d + 1) h_odd_d_12_1 h_s_12_d_w h_s_12_d_s,
             h_opp_2 _ _ _ _ (b + 2) (d + 1) h_odd_a_12_1 h_s_12_a_w h_s_12_a_s⟩,
            ⟨h_opp_2 _ _ _ _ (b + 1) (d + 2) h_odd_d_21_1 h_s_21_d_w h_s_21_d_s,
             h_opp_2 _ _ _ _ (b + 1) (d + 2) h_odd_a_21_1 h_s_21_a_w h_s_21_a_s⟩⟩⟩,
          ⟨⟨⟨⟨h_opp_1 _ _ _ _ (b + 1) (d + 1) h_b_01_d1_w h_b_01_d1_s,
              h_opp_1 _ _ _ _ (b + 1) (d + 1) h_b_01_d2_w h_b_01_d2_s⟩,
             ⟨h_opp_1 _ _ _ _ (b + 1) (d + 1) h_b_01_a1_w h_b_01_a1_s,
              h_opp_1 _ _ _ _ (b + 1) (d + 1) h_b_01_a2_w h_b_01_a2_s⟩⟩,
            ⟨⟨h_opp_1 _ _ _ _ (2 * b + 1) (2 * d + 1) h_b_02_d1_w h_b_02_d1_s,
              h_opp_1 _ _ _ _ (2 * b + 1) (2 * d + 1) h_b_02_d2_w h_b_02_d2_s⟩,
             ⟨h_opp_1 _ _ _ _ (2 * b + 1) (2 * d + 1) h_b_02_a1_w h_b_02_a1_s,
              h_opp_1 _ _ _ _ (2 * b + 1) (2 * d + 1) h_b_02_a2_w h_b_02_a2_s⟩⟩⟩,
           ⟨⟨h_opp_1 _ _ _ _ (2 * b + 3) (2 * d + 3) h_b_12_d1_w h_b_12_d1_s,
             h_opp_1 _ _ _ _ (2 * b + 3) (2 * d + 3) h_b_12_d2_w h_b_12_d2_s⟩,
            ⟨h_opp_1 _ _ _ _ (2 * b + 3) (2 * d + 3) h_b_12_a1_w h_b_12_a1_s,
             h_opp_1 _ _ _ _ (2 * b + 3) (2 * d + 3) h_b_12_a2_w h_b_12_a2_s⟩⟩⟩⟩⟩

/-- **Three-Layer Inter-Layer Universal Lattice Cross-Determinants and Opposite-Pair Cross-Determinants**:
    Under the hypotheses of `three_layer_inter_layer_opposite_sums_and_joint_gcds_of_lt_Q₃`:
    1. **Universal `SL₂(ℤ)` Lattice Cross-Determinant Identity and Universal `L(u, v)` Cross-Determinants for All 12 Inter-Layer Diagonal Sums**:
       - For all `u₁, v₁, u₂, v₂ : ℕ`:
         `(Q₃ * u₁ + P₃ * v₁) * (Q₂ * u₂ + P₂ * v₂) + u₁ * v₂ = (Q₂ * u₁ + P₂ * v₁) * (Q₃ * u₂ + P₃ * v₂) + v₁ * u₂`.
       - Universal cross-determinant identities of all 12 inter-layer diagonal sums with `L(u, v) = (Q₂ * u + P₂ * v, Q₃ * u + P₃ * v)`
         for all `u, v : ℕ` across `(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)`.
    2. **All 12 Exact Same-Layer-Pair Opposite Diagonal and Anti-Diagonal Cross-Determinants**
       across `(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)`.
    3. **All 12 Exact Balanced Cross-Layer Opposite Diagonal and Anti-Diagonal Cross-Determinants**
       across `(0, 1) + (1, 0)`, `(0, 2) + (2, 0)`, and `(1, 2) + (2, 1)`. -/
theorem three_layer_inter_layer_opposite_cross_determinants_of_lt_Q₃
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
    -- 1. Universal SL₂(ℤ) lattice cross-determinant and universal L(u, v) cross-determinants for all 12 diagonal sums
    (((∀ u₁ v₁ u₂ v₂ : ℕ,
         (Q₃ * u₁ + P₃ * v₁) * (Q₂ * u₂ + P₂ * v₂) + u₁ * v₂ =
           (Q₂ * u₁ + P₂ * v₁) * (Q₃ * u₂ + P₃ * v₂) + v₁ * u₂) ∧
      (∀ u v : ℕ,
         (((s_a * b + (s_c * d + P₃)) * (Q₂ * u + P₂ * v) + t_a * v =
             (w_a * b + (w_c * d + P₂)) * (Q₃ * u + P₃ * v) + (u_c + 1) * u + 2 * (p * u + q * v) ∧
           ((s_a * b + Q₃) + s_c * d) * (Q₂ * u + P₂ * v) + (t_a + 1) * v =
             ((w_a * b + Q₂) + w_c * d) * (Q₃ * u + P₃ * v) + u_c * u + 2 * (p * u + q * v)) ∧
          ((wbar_a * b + (v_c * d + P₂)) * (Q₃ * u + P₃ * v) + (r_c + 1) * u =
             (sbar_a * b + (z_c * d + P₃)) * (Q₂ * u + P₂ * v) + tbar_a * v + 2 * (p * u + q * v) ∧
           ((wbar_a * b + Q₂) + v_c * d) * (Q₃ * u + P₃ * v) + r_c * u =
             ((sbar_a * b + Q₃) + z_c * d) * (Q₂ * u + P₂ * v) + (tbar_a + 1) * v + 2 * (p * u + q * v))) ∧
         (((2 * (s_a * b) + (2 * s_c * d + P₃)) * (Q₂ * u + P₂ * v) + (2 * t_a) * v =
             (2 * (w_a * b) + (2 * w_c * d + P₂)) * (Q₃ * u + P₃ * v) + (2 * u_c + 1) * u + 4 * (p * u + q * v) ∧
           ((2 * s_a * b + Q₃) + 2 * (s_c * d)) * (Q₂ * u + P₂ * v) + (2 * t_a + 1) * v =
             ((2 * w_a * b + Q₂) + 2 * (w_c * d)) * (Q₃ * u + P₃ * v) + (2 * u_c) * u + 4 * (p * u + q * v)) ∧
          ((2 * (wbar_a * b) + (2 * v_c * d + P₂)) * (Q₃ * u + P₃ * v) + (2 * r_c + 1) * u =
             (2 * (sbar_a * b) + (2 * z_c * d + P₃)) * (Q₂ * u + P₂ * v) + (2 * tbar_a) * v + 4 * (p * u + q * v) ∧
           ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) * (Q₃ * u + P₃ * v) + (2 * r_c) * u =
             ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) * (Q₂ * u + P₂ * v) + (2 * tbar_a + 1) * v + 4 * (p * u + q * v))) ∧
         (((2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) * (Q₂ * u + P₂ * v) + (2 * (t_a + 1)) * v =
             (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) * (Q₃ * u + P₃ * v) + (2 * u_c + 1) * u + 4 * (p * u + q * v) ∧
           ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) * (Q₂ * u + P₂ * v) + (2 * t_a + 1) * v =
             ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) * (Q₃ * u + P₃ * v) + (2 * (u_c + 1)) * u + 4 * (p * u + q * v)) ∧
          ((2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) * (Q₃ * u + P₃ * v) + (2 * r_c + 1) * u =
             (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) * (Q₂ * u + P₂ * v) + (2 * (tbar_a + 1)) * v + 4 * (p * u + q * v) ∧
           ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) * (Q₃ * u + P₃ * v) + (2 * (r_c + 1)) * u =
             ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) * (Q₂ * u + P₂ * v) + (2 * tbar_a + 1) * v + 4 * (p * u + q * v))))) ∧
     -- 2. All 12 exact same-layer-pair opposite diagonal and anti-diagonal cross-determinants
     (((((s_a * b + (s_c * d + P₃)) * (wbar_a * b + (v_c * d + P₂)) + t_a * (d + 2) =
           (w_a * b + (w_c * d + P₂)) * (sbar_a * b + (z_c * d + P₃)) + (u_c + 1) * b + 2 * (p * b + q * (d + 2)) ∧
         (s_a * b + (z_c * d + P₃)) * (wbar_a * b + (w_c * d + P₂)) + t_a * (d + 2) =
           (w_a * b + (v_c * d + P₂)) * (sbar_a * b + (s_c * d + P₃)) + (r_c + 1) * b) ∧
        (((s_a * b + Q₃) + s_c * d) * ((wbar_a * b + Q₂) + v_c * d) + (t_a + 1) * d =
           ((w_a * b + Q₂) + w_c * d) * ((sbar_a * b + Q₃) + z_c * d) + u_c * (b + 2) + 2 * (p * (b + 2) + q * d) ∧
         ((s_a * b + Q₃) + z_c * d) * ((wbar_a * b + Q₂) + w_c * d) + (t_a + 1) * d =
           ((w_a * b + Q₂) + v_c * d) * ((sbar_a * b + Q₃) + s_c * d) + r_c * (b + 2))) ∧
       (((2 * (s_a * b) + (2 * s_c * d + P₃)) * (2 * (wbar_a * b) + (2 * v_c * d + P₂)) + (2 * t_a) * (2 * (d + 1)) =
           (2 * (w_a * b) + (2 * w_c * d + P₂)) * (2 * (sbar_a * b) + (2 * z_c * d + P₃)) +
             (2 * u_c + 1) * (2 * b) + 4 * (p * (2 * b) + q * (2 * (d + 1))) ∧
         (2 * (s_a * b) + (2 * z_c * d + P₃)) * (2 * (wbar_a * b) + (2 * w_c * d + P₂)) + (2 * t_a) * (2 * (d + 1)) =
           (2 * (w_a * b) + (2 * v_c * d + P₂)) * (2 * (sbar_a * b) + (2 * s_c * d + P₃)) + (2 * r_c + 1) * (2 * b)) ∧
        (((2 * s_a * b + Q₃) + 2 * (s_c * d)) * ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) + (2 * t_a + 1) * (2 * d) =
           ((2 * w_a * b + Q₂) + 2 * (w_c * d)) * ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) +
             (2 * u_c) * (2 * (b + 1)) + 4 * (p * (2 * (b + 1)) + q * (2 * d)) ∧
         ((2 * s_a * b + Q₃) + 2 * (z_c * d)) * ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) + (2 * t_a + 1) * (2 * d) =
           ((2 * w_a * b + Q₂) + 2 * (v_c * d)) * ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) + (2 * r_c) * (2 * (b + 1))))) ∧
      (((2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) * (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) +
          (2 * (t_a + 1)) * (2 * (d + 1)) =
          (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) * (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) +
            (2 * u_c + 1) * (2 * (b + 2)) + 4 * (p * (2 * (b + 2)) + q * (2 * (d + 1))) ∧
        (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) * (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) +
          (2 * t_a + 2) * (2 * (d + 1)) =
          (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) * (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) +
            (2 * r_c + 1) * (2 * (b + 2))) ∧
       (((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) * ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) +
          (2 * t_a + 1) * (2 * (d + 2)) =
          ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) * ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) +
            (2 * (u_c + 1)) * (2 * (b + 1)) + 4 * (p * (2 * (b + 1)) + q * (2 * (d + 2))) ∧
        ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) * ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) +
          (2 * t_a + 1) * (2 * (d + 2)) =
          ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) * ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) +
            (2 * r_c + 2) * (2 * (b + 1)))))) ∧
    -- 3. All 12 exact balanced cross-layer opposite diagonal and anti-diagonal cross-determinants
    (((((s_a * b + (s_c * d + P₃)) * ((wbar_a * b + Q₂) + v_c * d) + t_a * (d + 1) =
          (w_a * b + (w_c * d + P₂)) * ((sbar_a * b + Q₃) + z_c * d) + (u_c + 1) * (b + 1) +
            2 * (p * (b + 1) + q * (d + 1)) ∧
        ((s_a * b + Q₃) + s_c * d) * (wbar_a * b + (v_c * d + P₂)) + (t_a + 1) * (d + 1) =
          ((w_a * b + Q₂) + w_c * d) * (sbar_a * b + (z_c * d + P₃)) + u_c * (b + 1) +
            2 * (p * (b + 1) + q * (d + 1))) ∧
       ((s_a * b + (z_c * d + P₃)) * ((wbar_a * b + Q₂) + w_c * d) + t_a * (d + 1) =
          (w_a * b + (v_c * d + P₂)) * ((sbar_a * b + Q₃) + s_c * d) + (r_c + 1) * (b + 1) ∧
        ((s_a * b + Q₃) + z_c * d) * (wbar_a * b + (w_c * d + P₂)) + (t_a + 1) * (d + 1) =
          ((w_a * b + Q₂) + v_c * d) * (sbar_a * b + (s_c * d + P₃)) + r_c * (b + 1))) ∧
      (((2 * (s_a * b) + (2 * s_c * d + P₃)) * ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) + (2 * t_a) * (2 * d + 1) =
          (2 * (w_a * b) + (2 * w_c * d + P₂)) * ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)) +
            (2 * u_c + 1) * (2 * b + 1) + 4 * (p * (2 * b + 1) + q * (2 * d + 1)) ∧
        ((2 * s_a * b + Q₃) + 2 * (s_c * d)) * (2 * (wbar_a * b) + (2 * v_c * d + P₂)) + (2 * t_a + 1) * (2 * d + 1) =
          ((2 * w_a * b + Q₂) + 2 * (w_c * d)) * (2 * (sbar_a * b) + (2 * z_c * d + P₃)) +
            (2 * u_c) * (2 * b + 1) + 4 * (p * (2 * b + 1) + q * (2 * d + 1))) ∧
       ((2 * (s_a * b) + (2 * z_c * d + P₃)) * ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) + (2 * t_a) * (2 * d + 1) =
          (2 * (w_a * b) + (2 * v_c * d + P₂)) * ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) +
            (2 * r_c + 1) * (2 * b + 1) ∧
        ((2 * s_a * b + Q₃) + 2 * (z_c * d)) * (2 * (wbar_a * b) + (2 * w_c * d + P₂)) + (2 * t_a + 1) * (2 * d + 1) =
          ((2 * w_a * b + Q₂) + 2 * (v_c * d)) * (2 * (sbar_a * b) + (2 * s_c * d + P₃)) +
            (2 * r_c) * (2 * b + 1)))) ∧
     (((2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)) * ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) +
         (2 * (t_a + 1)) * (2 * d + 3) =
         (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) * ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃)) +
           (2 * u_c + 1) * (2 * b + 3) + 4 * (p * (2 * b + 3) + q * (2 * d + 3)) ∧
       ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)) * (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) +
         (2 * t_a + 1) * (2 * d + 3) =
         ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) * (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)) +
           (2 * (u_c + 1)) * (2 * b + 3) + 4 * (p * (2 * b + 3) + q * (2 * d + 3))) ∧
      ((2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) * ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) +
         (2 * t_a + 2) * (2 * d + 3) =
         (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) * ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) +
           (2 * r_c + 1) * (2 * b + 3) ∧
       ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) * (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) +
         (2 * t_a + 1) * (2 * d + 3) =
         ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) * (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) +
           (2 * r_c + 2) * (2 * b + 3)))) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  let w_p := (P₂ * p) % Q₂
  let s_p := (P₃ * p) % Q₃
  have h_sl2_det : ∀ u₁ v₁ u₂ v₂ : ℕ,
      (Q₃ * u₁ + P₃ * v₁) * (Q₂ * u₂ + P₂ * v₂) + u₁ * v₂ =
        (Q₂ * u₁ + P₂ * v₁) * (Q₃ * u₂ + P₃ * v₂) + v₁ * u₂ := by
    intro u₁ v₁ u₂ v₂
    calc (Q₃ * u₁ + P₃ * v₁) * (Q₂ * u₂ + P₂ * v₂) + u₁ * v₂
        = Q₂ * Q₃ * (u₁ * u₂) + (Q₃ * P₂ + 1) * (u₁ * v₂) + (P₃ * Q₂) * (v₁ * u₂) + P₂ * P₃ * (v₁ * v₂) := by ring
      _ = Q₂ * Q₃ * (u₁ * u₂) + (P₃ * Q₂) * (u₁ * v₂) + (Q₃ * P₂ + 1) * (v₁ * u₂) + P₂ * P₃ * (v₁ * v₂) := by
            rw [h_det3]
      _ = (Q₂ * u₁ + P₂ * v₁) * (Q₃ * u₂ + P₃ * v₂) + v₁ * u₂ := by ring
  have h_297 := three_layer_universal_remainder_and_inter_layer_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_L_wp : ∀ u v : ℕ, (Q₂ * u + P₂ * v) * s_p = (Q₃ * u + P₃ * v) * w_p + p * u + q * v :=
    fun u v => (h_297.1.1 u v).1.1
  clear h_297
  have h_diag1_L : ∀ X_w X_s u₁ v₁ k : ℕ,
      X_w = (Q₂ * u₁ + P₂ * v₁) + k * w_p →
      X_s = (Q₃ * u₁ + P₃ * v₁) + k * s_p →
      ∀ u v : ℕ,
      X_s * (Q₂ * u + P₂ * v) + u₁ * v =
        X_w * (Q₃ * u + P₃ * v) + v₁ * u + k * (p * u + q * v) := by
    intro X_w X_s u₁ v₁ k hX_w hX_s u v
    calc X_s * (Q₂ * u + P₂ * v) + u₁ * v
        = ((Q₃ * u₁ + P₃ * v₁) * (Q₂ * u + P₂ * v) + u₁ * v) + k * ((Q₂ * u + P₂ * v) * s_p) := by
            rw [hX_s]; ring
      _ = ((Q₂ * u₁ + P₂ * v₁) * (Q₃ * u + P₃ * v) + v₁ * u) +
          k * ((Q₃ * u + P₃ * v) * w_p + p * u + q * v) := by
            rw [h_sl2_det u₁ v₁ u v, h_L_wp u v]
      _ = ((Q₂ * u₁ + P₂ * v₁) + k * w_p) * (Q₃ * u + P₃ * v) + v₁ * u + k * (p * u + q * v) := by ring
      _ = X_w * (Q₃ * u + P₃ * v) + v₁ * u + k * (p * u + q * v) := by rw [← hX_w]
  have h_diag2_L : ∀ Y_w Y_s u₂ v₂ k : ℕ,
      Y_w + k * w_p = Q₂ * u₂ + P₂ * v₂ →
      Y_s + k * s_p = Q₃ * u₂ + P₃ * v₂ →
      ∀ u v : ℕ,
      Y_w * (Q₃ * u + P₃ * v) + v₂ * u =
        Y_s * (Q₂ * u + P₂ * v) + u₂ * v + k * (p * u + q * v) := by
    intro Y_w Y_s u₂ v₂ k hY_w hY_s u v
    apply Nat.add_right_cancel (m := k * ((Q₃ * u + P₃ * v) * w_p))
    calc (Y_w * (Q₃ * u + P₃ * v) + v₂ * u) + k * ((Q₃ * u + P₃ * v) * w_p)
        = (Y_w + k * w_p) * (Q₃ * u + P₃ * v) + v₂ * u := by ring
      _ = (Q₂ * u₂ + P₂ * v₂) * (Q₃ * u + P₃ * v) + v₂ * u := by rw [hY_w]
      _ = (Q₃ * u₂ + P₃ * v₂) * (Q₂ * u + P₂ * v) + u₂ * v := (h_sl2_det u₂ v₂ u v).symm
      _ = (Y_s + k * s_p) * (Q₂ * u + P₂ * v) + u₂ * v := by rw [← hY_s]
      _ = Y_s * (Q₂ * u + P₂ * v) + u₂ * v + k * ((Q₂ * u + P₂ * v) * s_p) := by ring
      _ = Y_s * (Q₂ * u + P₂ * v) + u₂ * v + k * ((Q₃ * u + P₃ * v) * w_p + p * u + q * v) := by
            rw [h_L_wp u v]
      _ = (Y_s * (Q₂ * u + P₂ * v) + u₂ * v + k * (p * u + q * v)) + k * ((Q₃ * u + P₃ * v) * w_p) := by ring
  have h_anti_opp_1 : ∀ X_w X_s Y_w Y_s u₁ v₁ u_sum v_sum : ℕ,
      X_w = Q₂ * u₁ + P₂ * v₁ →
      X_s = Q₃ * u₁ + P₃ * v₁ →
      X_w + Y_w = Q₂ * u_sum + P₂ * v_sum →
      X_s + Y_s = Q₃ * u_sum + P₃ * v_sum →
      X_s * Y_w + u₁ * v_sum = X_w * Y_s + v₁ * u_sum := by
    intro X_w X_s Y_w Y_s u₁ v₁ u_sum v_sum hX_w hX_s hsum_w hsum_s
    apply Nat.add_right_cancel (m := X_s * X_w)
    calc (X_s * Y_w + u₁ * v_sum) + X_s * X_w
        = X_s * (X_w + Y_w) + u₁ * v_sum := by ring
      _ = (Q₃ * u₁ + P₃ * v₁) * (Q₂ * u_sum + P₂ * v_sum) + u₁ * v_sum := by rw [hX_s, hsum_w]
      _ = (Q₂ * u₁ + P₂ * v₁) * (Q₃ * u_sum + P₃ * v_sum) + v₁ * u_sum := h_sl2_det u₁ v₁ u_sum v_sum
      _ = X_w * (X_s + Y_s) + v₁ * u_sum := by rw [← hX_w, ← hsum_s]
      _ = (X_w * Y_s + v₁ * u_sum) + X_s * X_w := by ring
  have h_anti_opp_2 : ∀ X_w X_s Y_w Y_s u₁ v₁ u_sum v_sum : ℕ,
      X_w = Q₂ * u₁ + P₂ * v₁ →
      X_s = Q₃ * u₁ + P₃ * v₁ →
      X_w + Y_w = 2 * (Q₂ * u_sum + P₂ * v_sum) →
      X_s + Y_s = 2 * (Q₃ * u_sum + P₃ * v_sum) →
      X_s * Y_w + u₁ * (2 * v_sum) = X_w * Y_s + v₁ * (2 * u_sum) := by
    intro X_w X_s Y_w Y_s u₁ v₁ u_sum v_sum hX_w hX_s hsum_w hsum_s
    have hsum_w' : X_w + Y_w = Q₂ * (2 * u_sum) + P₂ * (2 * v_sum) := by
      calc X_w + Y_w = 2 * (Q₂ * u_sum + P₂ * v_sum) := hsum_w
        _ = Q₂ * (2 * u_sum) + P₂ * (2 * v_sum) := by ring
    have hsum_s' : X_s + Y_s = Q₃ * (2 * u_sum) + P₃ * (2 * v_sum) := by
      calc X_s + Y_s = 2 * (Q₃ * u_sum + P₃ * v_sum) := hsum_s
        _ = Q₃ * (2 * u_sum) + P₃ * (2 * v_sum) := by ring
    exact h_anti_opp_1 X_w X_s Y_w Y_s u₁ v₁ (2 * u_sum) (2 * v_sum) hX_w hX_s hsum_w' hsum_s'
  have h_diag_opp_1 : ∀ X_w X_s Y_w Y_s u₁ v₁ k u_sum v_sum : ℕ,
      X_w = (Q₂ * u₁ + P₂ * v₁) + k * w_p →
      X_s = (Q₃ * u₁ + P₃ * v₁) + k * s_p →
      X_w + Y_w = Q₂ * u_sum + P₂ * v_sum →
      X_s + Y_s = Q₃ * u_sum + P₃ * v_sum →
      X_s * Y_w + u₁ * v_sum = X_w * Y_s + v₁ * u_sum + k * (p * u_sum + q * v_sum) := by
    intro X_w X_s Y_w Y_s u₁ v₁ k u_sum v_sum hX_w hX_s hsum_w hsum_s
    apply Nat.add_right_cancel (m := X_s * X_w)
    calc (X_s * Y_w + u₁ * v_sum) + X_s * X_w
        = X_s * (X_w + Y_w) + u₁ * v_sum := by ring
      _ = X_s * (Q₂ * u_sum + P₂ * v_sum) + u₁ * v_sum := by rw [hsum_w]
      _ = X_w * (Q₃ * u_sum + P₃ * v_sum) + v₁ * u_sum + k * (p * u_sum + q * v_sum) :=
            h_diag1_L X_w X_s u₁ v₁ k hX_w hX_s u_sum v_sum
      _ = X_w * (X_s + Y_s) + v₁ * u_sum + k * (p * u_sum + q * v_sum) := by rw [← hsum_s]
      _ = (X_w * Y_s + v₁ * u_sum + k * (p * u_sum + q * v_sum)) + X_s * X_w := by ring
  have h_diag_opp_2 : ∀ X_w X_s Y_w Y_s u₁ v₁ k u_sum v_sum : ℕ,
      X_w = (Q₂ * u₁ + P₂ * v₁) + k * w_p →
      X_s = (Q₃ * u₁ + P₃ * v₁) + k * s_p →
      X_w + Y_w = 2 * (Q₂ * u_sum + P₂ * v_sum) →
      X_s + Y_s = 2 * (Q₃ * u_sum + P₃ * v_sum) →
      X_s * Y_w + u₁ * (2 * v_sum) = X_w * Y_s + v₁ * (2 * u_sum) + k * (p * (2 * u_sum) + q * (2 * v_sum)) := by
    intro X_w X_s Y_w Y_s u₁ v₁ k u_sum v_sum hX_w hX_s hsum_w hsum_s
    have hsum_w' : X_w + Y_w = Q₂ * (2 * u_sum) + P₂ * (2 * v_sum) := by
      calc X_w + Y_w = 2 * (Q₂ * u_sum + P₂ * v_sum) := hsum_w
        _ = Q₂ * (2 * u_sum) + P₂ * (2 * v_sum) := by ring
    have hsum_s' : X_s + Y_s = Q₃ * (2 * u_sum) + P₃ * (2 * v_sum) := by
      calc X_s + Y_s = 2 * (Q₃ * u_sum + P₃ * v_sum) := hsum_s
        _ = Q₃ * (2 * u_sum) + P₃ * (2 * v_sum) := by ring
    exact h_diag_opp_1 X_w X_s Y_w Y_s u₁ v₁ k (2 * u_sum) (2 * v_sum) hX_w hX_s hsum_w' hsum_s'
  have h_287 := three_layer_inter_layer_cross_domain_lattice_and_joint_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_a01_w : w_a * b + (v_c * d + P₂) = Q₂ * t_a + P₂ * (r_c + 1) := h_287.1.1.1.1.1.1
  have h_a01_s : s_a * b + (z_c * d + P₃) = Q₃ * t_a + P₃ * (r_c + 1) := h_287.1.1.1.1.1.2
  have h_a10_w : (w_a * b + Q₂) + v_c * d = Q₂ * (t_a + 1) + P₂ * r_c := h_287.1.1.1.2.1.1
  have h_a10_s : (s_a * b + Q₃) + z_c * d = Q₃ * (t_a + 1) + P₃ * r_c := h_287.1.1.1.2.1.2
  have h_a02_w : 2 * (w_a * b) + (2 * v_c * d + P₂) = Q₂ * (2 * t_a) + P₂ * (2 * r_c + 1) := h_287.1.1.2.1.1.1
  have h_a02_s : 2 * (s_a * b) + (2 * z_c * d + P₃) = Q₃ * (2 * t_a) + P₃ * (2 * r_c + 1) := h_287.1.1.2.1.1.2
  have h_a20_w : (2 * w_a * b + Q₂) + 2 * (v_c * d) = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c) := h_287.1.1.2.2.1.1
  have h_a20_s : (2 * s_a * b + Q₃) + 2 * (z_c * d) = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c) := h_287.1.1.2.2.1.2
  have h_a12_w : 2 * (w_a * b + Q₂) + (2 * v_c * d + P₂) = Q₂ * (2 * t_a + 2) + P₂ * (2 * r_c + 1) := h_287.1.2.1.1.1
  have h_a12_s : 2 * (s_a * b + Q₃) + (2 * z_c * d + P₃) = Q₃ * (2 * t_a + 2) + P₃ * (2 * r_c + 1) := h_287.1.2.1.1.2
  have h_a21_w : (2 * w_a * b + Q₂) + 2 * (v_c * d + P₂) = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c + 2) := h_287.1.2.2.1.1
  have h_a21_s : (2 * s_a * b + Q₃) + 2 * (z_c * d + P₃) = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c + 2) := h_287.1.2.2.1.2
  clear h_287
  have h_298 := three_layer_inter_layer_diagonal_wp_decompositions_and_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_wp_01_1_w := h_298.1.1.1.1.1.1
  have h_wp_01_1_s := h_298.1.1.1.1.1.2
  have h_wp_10_1_w := h_298.1.1.1.1.2.1
  have h_wp_10_1_s := h_298.1.1.1.1.2.2
  have h_wp_01_2_w := h_298.1.1.1.2.1.1
  have h_wp_01_2_s := h_298.1.1.1.2.1.2
  have h_wp_10_2_w := h_298.1.1.1.2.2.1
  have h_wp_10_2_s := h_298.1.1.1.2.2.2
  have h_wp_02_1_w := h_298.1.1.2.1.1.1
  have h_wp_02_1_s := h_298.1.1.2.1.1.2
  have h_wp_20_1_w := h_298.1.1.2.1.2.1
  have h_wp_20_1_s := h_298.1.1.2.1.2.2
  have h_wp_02_2_w := h_298.1.1.2.2.1.1
  have h_wp_02_2_s := h_298.1.1.2.2.1.2
  have h_wp_20_2_w := h_298.1.1.2.2.2.1
  have h_wp_20_2_s := h_298.1.1.2.2.2.2
  have h_wp_12_1_w := h_298.1.2.1.1.1
  have h_wp_12_1_s := h_298.1.2.1.1.2
  have h_wp_21_1_w := h_298.1.2.1.2.1
  have h_wp_21_1_s := h_298.1.2.1.2.2
  have h_wp_12_2_w := h_298.1.2.2.1.1
  have h_wp_12_2_s := h_298.1.2.2.1.2
  have h_wp_21_2_w := h_298.1.2.2.2.1
  have h_wp_21_2_s := h_298.1.2.2.2.2
  clear h_298
  have h_300 := three_layer_inter_layer_opposite_sums_and_joint_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_s_01_d_w := h_300.1.1.1.1.1.1.1
  have h_s_01_d_s := h_300.1.1.1.1.1.1.2
  have h_s_01_a_w := h_300.1.1.1.1.1.2.1
  have h_s_01_a_s := h_300.1.1.1.1.1.2.2
  have h_s_10_d_w := h_300.1.1.1.1.2.1.1
  have h_s_10_d_s := h_300.1.1.1.1.2.1.2
  have h_s_10_a_w := h_300.1.1.1.1.2.2.1
  have h_s_10_a_s := h_300.1.1.1.1.2.2.2
  have h_s_02_d_w := h_300.1.1.1.2.1.1.1
  have h_s_02_d_s := h_300.1.1.1.2.1.1.2
  have h_s_02_a_w := h_300.1.1.1.2.1.2.1
  have h_s_02_a_s := h_300.1.1.1.2.1.2.2
  have h_s_20_d_w := h_300.1.1.1.2.2.1.1
  have h_s_20_d_s := h_300.1.1.1.2.2.1.2
  have h_s_20_a_w := h_300.1.1.1.2.2.2.1
  have h_s_20_a_s := h_300.1.1.1.2.2.2.2
  have h_s_12_d_w := h_300.1.1.2.1.1.1
  have h_s_12_d_s := h_300.1.1.2.1.1.2
  have h_s_12_a_w := h_300.1.1.2.1.2.1
  have h_s_12_a_s := h_300.1.1.2.1.2.2
  have h_s_21_d_w := h_300.1.1.2.2.1.1
  have h_s_21_d_s := h_300.1.1.2.2.1.2
  have h_s_21_a_w := h_300.1.1.2.2.2.1
  have h_s_21_a_s := h_300.1.1.2.2.2.2
  have h_b_01_d1_w := h_300.1.2.1.1.1.1.1
  have h_b_01_d1_s := h_300.1.2.1.1.1.1.2
  have h_b_01_d2_w := h_300.1.2.1.1.1.2.1
  have h_b_01_d2_s := h_300.1.2.1.1.1.2.2
  have h_b_01_a1_w := h_300.1.2.1.1.2.1.1
  have h_b_01_a1_s := h_300.1.2.1.1.2.1.2
  have h_b_01_a2_w := h_300.1.2.1.1.2.2.1
  have h_b_01_a2_s := h_300.1.2.1.1.2.2.2
  have h_b_02_d1_w := h_300.1.2.1.2.1.1.1
  have h_b_02_d1_s := h_300.1.2.1.2.1.1.2
  have h_b_02_d2_w := h_300.1.2.1.2.1.2.1
  have h_b_02_d2_s := h_300.1.2.1.2.1.2.2
  have h_b_02_a1_w := h_300.1.2.1.2.2.1.1
  have h_b_02_a1_s := h_300.1.2.1.2.2.1.2
  have h_b_02_a2_w := h_300.1.2.1.2.2.2.1
  have h_b_02_a2_s := h_300.1.2.1.2.2.2.2
  have h_b_12_d1_w := h_300.1.2.2.1.1.1
  have h_b_12_d1_s := h_300.1.2.2.1.1.2
  have h_b_12_d2_w := h_300.1.2.2.1.2.1
  have h_b_12_d2_s := h_300.1.2.2.1.2.2
  have h_b_12_a1_w := h_300.1.2.2.2.1.1
  have h_b_12_a1_s := h_300.1.2.2.2.1.2
  have h_b_12_a2_w := h_300.1.2.2.2.2.1
  have h_b_12_a2_s := h_300.1.2.2.2.2.2
  clear h_300
  exact ⟨⟨⟨h_sl2_det,
           fun u v =>
             ⟨⟨⟨h_diag1_L _ _ t_a (u_c + 1) 2 h_wp_01_1_w h_wp_01_1_s u v,
                h_diag1_L _ _ (t_a + 1) u_c 2 h_wp_10_1_w h_wp_10_1_s u v⟩,
               ⟨h_diag2_L _ _ tbar_a (r_c + 1) 2 h_wp_01_2_w h_wp_01_2_s u v,
                h_diag2_L _ _ (tbar_a + 1) r_c 2 h_wp_10_2_w h_wp_10_2_s u v⟩⟩,
              ⟨⟨h_diag1_L _ _ (2 * t_a) (2 * u_c + 1) 4 h_wp_02_1_w h_wp_02_1_s u v,
                h_diag1_L _ _ (2 * t_a + 1) (2 * u_c) 4 h_wp_20_1_w h_wp_20_1_s u v⟩,
               ⟨h_diag2_L _ _ (2 * tbar_a) (2 * r_c + 1) 4 h_wp_02_2_w h_wp_02_2_s u v,
                h_diag2_L _ _ (2 * tbar_a + 1) (2 * r_c) 4 h_wp_20_2_w h_wp_20_2_s u v⟩⟩,
              ⟨⟨h_diag1_L _ _ (2 * (t_a + 1)) (2 * u_c + 1) 4 h_wp_12_1_w h_wp_12_1_s u v,
                h_diag1_L _ _ (2 * t_a + 1) (2 * (u_c + 1)) 4 h_wp_21_1_w h_wp_21_1_s u v⟩,
               ⟨h_diag2_L _ _ (2 * (tbar_a + 1)) (2 * r_c + 1) 4 h_wp_12_2_w h_wp_12_2_s u v,
                h_diag2_L _ _ (2 * tbar_a + 1) (2 * (r_c + 1)) 4 h_wp_21_2_w h_wp_21_2_s u v⟩⟩⟩⟩,
          ⟨⟨⟨⟨h_diag_opp_1 _ _ _ _ t_a (u_c + 1) 2 b (d + 2) h_wp_01_1_w h_wp_01_1_s h_s_01_d_w h_s_01_d_s,
              h_anti_opp_1 _ _ _ _ t_a (r_c + 1) b (d + 2) h_a01_w h_a01_s h_s_01_a_w h_s_01_a_s⟩,
             ⟨h_diag_opp_1 _ _ _ _ (t_a + 1) u_c 2 (b + 2) d h_wp_10_1_w h_wp_10_1_s h_s_10_d_w h_s_10_d_s,
              h_anti_opp_1 _ _ _ _ (t_a + 1) r_c (b + 2) d h_a10_w h_a10_s h_s_10_a_w h_s_10_a_s⟩⟩,
            ⟨⟨h_diag_opp_2 _ _ _ _ (2 * t_a) (2 * u_c + 1) 4 b (d + 1) h_wp_02_1_w h_wp_02_1_s h_s_02_d_w h_s_02_d_s,
              h_anti_opp_2 _ _ _ _ (2 * t_a) (2 * r_c + 1) b (d + 1) h_a02_w h_a02_s h_s_02_a_w h_s_02_a_s⟩,
             ⟨h_diag_opp_2 _ _ _ _ (2 * t_a + 1) (2 * u_c) 4 (b + 1) d h_wp_20_1_w h_wp_20_1_s h_s_20_d_w h_s_20_d_s,
              h_anti_opp_2 _ _ _ _ (2 * t_a + 1) (2 * r_c) (b + 1) d h_a20_w h_a20_s h_s_20_a_w h_s_20_a_s⟩⟩⟩,
           ⟨⟨h_diag_opp_2 _ _ _ _ (2 * (t_a + 1)) (2 * u_c + 1) 4 (b + 2) (d + 1) h_wp_12_1_w h_wp_12_1_s h_s_12_d_w h_s_12_d_s,
             h_anti_opp_2 _ _ _ _ (2 * t_a + 2) (2 * r_c + 1) (b + 2) (d + 1) h_a12_w h_a12_s h_s_12_a_w h_s_12_a_s⟩,
            ⟨h_diag_opp_2 _ _ _ _ (2 * t_a + 1) (2 * (u_c + 1)) 4 (b + 1) (d + 2) h_wp_21_1_w h_wp_21_1_s h_s_21_d_w h_s_21_d_s,
             h_anti_opp_2 _ _ _ _ (2 * t_a + 1) (2 * r_c + 2) (b + 1) (d + 2) h_a21_w h_a21_s h_s_21_a_w h_s_21_a_s⟩⟩⟩⟩,
         ⟨⟨⟨⟨h_diag_opp_1 _ _ _ _ t_a (u_c + 1) 2 (b + 1) (d + 1) h_wp_01_1_w h_wp_01_1_s h_b_01_d1_w h_b_01_d1_s,
             h_diag_opp_1 _ _ _ _ (t_a + 1) u_c 2 (b + 1) (d + 1) h_wp_10_1_w h_wp_10_1_s h_b_01_d2_w h_b_01_d2_s⟩,
            ⟨h_anti_opp_1 _ _ _ _ t_a (r_c + 1) (b + 1) (d + 1) h_a01_w h_a01_s h_b_01_a1_w h_b_01_a1_s,
             h_anti_opp_1 _ _ _ _ (t_a + 1) r_c (b + 1) (d + 1) h_a10_w h_a10_s h_b_01_a2_w h_b_01_a2_s⟩⟩,
           ⟨⟨h_diag_opp_1 _ _ _ _ (2 * t_a) (2 * u_c + 1) 4 (2 * b + 1) (2 * d + 1) h_wp_02_1_w h_wp_02_1_s h_b_02_d1_w h_b_02_d1_s,
             h_diag_opp_1 _ _ _ _ (2 * t_a + 1) (2 * u_c) 4 (2 * b + 1) (2 * d + 1) h_wp_20_1_w h_wp_20_1_s h_b_02_d2_w h_b_02_d2_s⟩,
            ⟨h_anti_opp_1 _ _ _ _ (2 * t_a) (2 * r_c + 1) (2 * b + 1) (2 * d + 1) h_a02_w h_a02_s h_b_02_a1_w h_b_02_a1_s,
             h_anti_opp_1 _ _ _ _ (2 * t_a + 1) (2 * r_c) (2 * b + 1) (2 * d + 1) h_a20_w h_a20_s h_b_02_a2_w h_b_02_a2_s⟩⟩⟩,
          ⟨⟨h_diag_opp_1 _ _ _ _ (2 * (t_a + 1)) (2 * u_c + 1) 4 (2 * b + 3) (2 * d + 3) h_wp_12_1_w h_wp_12_1_s h_b_12_d1_w h_b_12_d1_s,
            h_diag_opp_1 _ _ _ _ (2 * t_a + 1) (2 * (u_c + 1)) 4 (2 * b + 3) (2 * d + 3) h_wp_21_1_w h_wp_21_1_s h_b_12_d2_w h_b_12_d2_s⟩,
           ⟨h_anti_opp_1 _ _ _ _ (2 * t_a + 2) (2 * r_c + 1) (2 * b + 3) (2 * d + 3) h_a12_w h_a12_s h_b_12_a1_w h_b_12_a1_s,
            h_anti_opp_1 _ _ _ _ (2 * t_a + 1) (2 * r_c + 2) (2 * b + 3) (2 * d + 3) h_a21_w h_a21_s h_b_12_a2_w h_b_12_a2_s⟩⟩⟩⟩

/-- **Three-Layer Same-Branch Inter-Layer Additive Bridges and Joint GCD Conservation Laws**:
    Under the hypotheses of `three_layer_inter_layer_opposite_cross_determinants_of_lt_Q₃`:
    1. **Universal Same-Branch Three-Layer Additive Bridges and Joint GCD Conservation Laws**:
       For any `U_w, U_s, W_w, W_s : ℕ` (representing any of the 4 cross-domain branches
       `(U₁, W₁), (U₂, W₂), (U₁, W₂), (U₂, W₁)`):
       - `S_01 + S_10 = S_22`, `S_02 + S_12 = 2 * S_22`, and `S_20 + S_21 = 2 * S_22`,
       - `S_00 + S_01 = S_02`, `S_00 + S_10 = S_20`, `S_11 + S_10 = S_12`, and `S_11 + S_01 = S_21`,
       - `gcd(gcd(S_01), gcd(S_10)) = gcd(gcd(S_01), gcd(S_22))`,
         `gcd(gcd(S_01), gcd(S_02)) = gcd(gcd(S_01), gcd(S_00))`,
         `gcd(gcd(S_10), gcd(S_20)) = gcd(gcd(S_10), gcd(S_00))`,
         `gcd(gcd(S_10), gcd(S_12)) = gcd(gcd(S_10), gcd(S_11))`, and
         `gcd(gcd(S_01), gcd(S_21)) = gcd(gcd(S_01), gcd(S_11))`.
    2. **All 28 Exact Same-Branch Inter-Layer Joint GCD Conservation Laws Across All 4 Cross-Domain Branches**
       `(U₁, W₁), (U₂, W₂), (U₁, W₂), (U₂, W₁)` (including automatic cancellation of `2` in
       `gcd(gcd(S_02), gcd(S_12)) = gcd(gcd(S_02), gcd(S_22))` and
       `gcd(gcd(S_20), gcd(S_21)) = gcd(gcd(S_20), gcd(S_22))`). -/
theorem three_layer_inter_layer_same_branch_bridges_and_joint_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α)
    (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let w_a := (P₂ * a) % Q₂
    let s_a := (P₃ * a) % Q₃
    let wbar_a := Q₂ - w_a
    let sbar_a := Q₃ - s_a
    let v_c := (Q₂ * c) % P₂
    let z_c := (Q₃ * c) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    q = c * d →
    -- 1. Universal same-branch three-layer additive bridges and joint GCD conservation laws
    (∀ U_w U_s W_w W_s : ℕ,
       ((((U_w + (W_w + P₂)) + ((U_w + Q₂) + W_w) = (2 * U_w + Q₂) + (2 * W_w + P₂) ∧
          (U_s + (W_s + P₃)) + ((U_s + Q₃) + W_s) = (2 * U_s + Q₃) + (2 * W_s + P₃)) ∧
         ((2 * U_w + (2 * W_w + P₂)) + (2 * (U_w + Q₂) + (2 * W_w + P₂)) =
            2 * ((2 * U_w + Q₂) + (2 * W_w + P₂)) ∧
          (2 * U_s + (2 * W_s + P₃)) + (2 * (U_s + Q₃) + (2 * W_s + P₃)) =
            2 * ((2 * U_s + Q₃) + (2 * W_s + P₃))) ∧
         (((2 * U_w + Q₂) + 2 * W_w) + ((2 * U_w + Q₂) + 2 * (W_w + P₂)) =
            2 * ((2 * U_w + Q₂) + (2 * W_w + P₂)) ∧
          ((2 * U_s + Q₃) + 2 * W_s) + ((2 * U_s + Q₃) + 2 * (W_s + P₃)) =
            2 * ((2 * U_s + Q₃) + (2 * W_s + P₃)))) ∧
        (((U_w + W_w) + (U_w + (W_w + P₂)) = 2 * U_w + (2 * W_w + P₂) ∧
          (U_s + W_s) + (U_s + (W_s + P₃)) = 2 * U_s + (2 * W_s + P₃)) ∧
         ((U_w + W_w) + ((U_w + Q₂) + W_w) = (2 * U_w + Q₂) + 2 * W_w ∧
          (U_s + W_s) + ((U_s + Q₃) + W_s) = (2 * U_s + Q₃) + 2 * W_s) ∧
         (((U_w + Q₂) + (W_w + P₂)) + ((U_w + Q₂) + W_w) = 2 * (U_w + Q₂) + (2 * W_w + P₂) ∧
          ((U_s + Q₃) + (W_s + P₃)) + ((U_s + Q₃) + W_s) = 2 * (U_s + Q₃) + (2 * W_s + P₃)) ∧
         (((U_w + Q₂) + (W_w + P₂)) + (U_w + (W_w + P₂)) = (2 * U_w + Q₂) + 2 * (W_w + P₂) ∧
          ((U_s + Q₃) + (W_s + P₃)) + (U_s + (W_s + P₃)) = (2 * U_s + Q₃) + 2 * (W_s + P₃)))) ∧
       (Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
          (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s)) =
          Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
            (Nat.gcd ((2 * U_w + Q₂) + (2 * W_w + P₂)) ((2 * U_s + Q₃) + (2 * W_s + P₃))) ∧
        Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
          (Nat.gcd (2 * U_w + (2 * W_w + P₂)) (2 * U_s + (2 * W_s + P₃))) =
          Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
            (Nat.gcd (U_w + W_w) (U_s + W_s)) ∧
        Nat.gcd (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s))
          (Nat.gcd ((2 * U_w + Q₂) + 2 * W_w) ((2 * U_s + Q₃) + 2 * W_s)) =
          Nat.gcd (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s))
            (Nat.gcd (U_w + W_w) (U_s + W_s)) ∧
        Nat.gcd (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s))
          (Nat.gcd (2 * (U_w + Q₂) + (2 * W_w + P₂)) (2 * (U_s + Q₃) + (2 * W_s + P₃))) =
          Nat.gcd (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s))
            (Nat.gcd ((U_w + Q₂) + (W_w + P₂)) ((U_s + Q₃) + (W_s + P₃))) ∧
        Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
          (Nat.gcd ((2 * U_w + Q₂) + 2 * (W_w + P₂)) ((2 * U_s + Q₃) + 2 * (W_s + P₃))) =
          Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
            (Nat.gcd ((U_w + Q₂) + (W_w + P₂)) ((U_s + Q₃) + (W_s + P₃))))) ∧
    -- 2. All 8 exact Layer-(0,2)/Layer-(1,2) and Layer-(2,0)/Layer-(2,1) joint GCD conservation laws with automatic cancellation of 2
    (((Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
          (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
            (Nat.gcd ((2 * w_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * s_c * d + P₃))) ∧
        Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
          (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃))) =
          Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
            (Nat.gcd ((2 * w_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * s_c * d + P₃)))) ∧
       (Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃)))
          (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃)))
            (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃))) ∧
        Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)))
          (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) =
          Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d)))
            (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃))))) ∧
      ((Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)))
          (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)))
            (Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃))) ∧
        Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)))
          (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃))) =
          Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)))
            (Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)))) ∧
       (Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃)))
          (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃)))
            (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃))) ∧
        Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)))
          (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃))) =
          Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)))
            (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)))))) := by
  intro q w_a s_a wbar_a sbar_a v_c z_c w_c s_c hq_fac
  have h_299 := three_layer_inter_layer_summand_to_sum_gcd_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_abs_11 := h_299.1.1.1
  have h_odd_d_02_1 := h_299.1.2.1.2.1.1.1
  have h_odd_d_20_1 := h_299.1.2.1.2.1.2.1
  have h_odd_d_02_2 := h_299.1.2.1.2.2.1.1
  have h_odd_d_20_2 := h_299.1.2.1.2.2.2.1
  have h_odd_a_02_1 := h_299.2.1.2.1.1.1
  have h_odd_a_20_1 := h_299.2.1.2.1.2.1
  have h_odd_a_02_2 := h_299.2.1.2.2.1.1
  have h_odd_a_20_2 := h_299.2.1.2.2.2.1
  clear h_299
  have h_univ : ∀ U_w U_s W_w W_s : ℕ,
      ((((U_w + (W_w + P₂)) + ((U_w + Q₂) + W_w) = (2 * U_w + Q₂) + (2 * W_w + P₂) ∧
         (U_s + (W_s + P₃)) + ((U_s + Q₃) + W_s) = (2 * U_s + Q₃) + (2 * W_s + P₃)) ∧
        ((2 * U_w + (2 * W_w + P₂)) + (2 * (U_w + Q₂) + (2 * W_w + P₂)) =
           2 * ((2 * U_w + Q₂) + (2 * W_w + P₂)) ∧
         (2 * U_s + (2 * W_s + P₃)) + (2 * (U_s + Q₃) + (2 * W_s + P₃)) =
           2 * ((2 * U_s + Q₃) + (2 * W_s + P₃))) ∧
        (((2 * U_w + Q₂) + 2 * W_w) + ((2 * U_w + Q₂) + 2 * (W_w + P₂)) =
           2 * ((2 * U_w + Q₂) + (2 * W_w + P₂)) ∧
         ((2 * U_s + Q₃) + 2 * W_s) + ((2 * U_s + Q₃) + 2 * (W_s + P₃)) =
           2 * ((2 * U_s + Q₃) + (2 * W_s + P₃)))) ∧
       (((U_w + W_w) + (U_w + (W_w + P₂)) = 2 * U_w + (2 * W_w + P₂) ∧
         (U_s + W_s) + (U_s + (W_s + P₃)) = 2 * U_s + (2 * W_s + P₃)) ∧
        ((U_w + W_w) + ((U_w + Q₂) + W_w) = (2 * U_w + Q₂) + 2 * W_w ∧
         (U_s + W_s) + ((U_s + Q₃) + W_s) = (2 * U_s + Q₃) + 2 * W_s) ∧
        (((U_w + Q₂) + (W_w + P₂)) + ((U_w + Q₂) + W_w) = 2 * (U_w + Q₂) + (2 * W_w + P₂) ∧
         ((U_s + Q₃) + (W_s + P₃)) + ((U_s + Q₃) + W_s) = 2 * (U_s + Q₃) + (2 * W_s + P₃)) ∧
        (((U_w + Q₂) + (W_w + P₂)) + (U_w + (W_w + P₂)) = (2 * U_w + Q₂) + 2 * (W_w + P₂) ∧
         ((U_s + Q₃) + (W_s + P₃)) + (U_s + (W_s + P₃)) = (2 * U_s + Q₃) + 2 * (W_s + P₃)))) ∧
      (Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
         (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s)) =
         Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
           (Nat.gcd ((2 * U_w + Q₂) + (2 * W_w + P₂)) ((2 * U_s + Q₃) + (2 * W_s + P₃))) ∧
       Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
         (Nat.gcd (2 * U_w + (2 * W_w + P₂)) (2 * U_s + (2 * W_s + P₃))) =
         Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
           (Nat.gcd (U_w + W_w) (U_s + W_s)) ∧
       Nat.gcd (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s))
         (Nat.gcd ((2 * U_w + Q₂) + 2 * W_w) ((2 * U_s + Q₃) + 2 * W_s)) =
         Nat.gcd (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s))
           (Nat.gcd (U_w + W_w) (U_s + W_s)) ∧
       Nat.gcd (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s))
         (Nat.gcd (2 * (U_w + Q₂) + (2 * W_w + P₂)) (2 * (U_s + Q₃) + (2 * W_s + P₃))) =
         Nat.gcd (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s))
           (Nat.gcd ((U_w + Q₂) + (W_w + P₂)) ((U_s + Q₃) + (W_s + P₃))) ∧
       Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
         (Nat.gcd ((2 * U_w + Q₂) + 2 * (W_w + P₂)) ((2 * U_s + Q₃) + 2 * (W_s + P₃))) =
         Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
           (Nat.gcd ((U_w + Q₂) + (W_w + P₂)) ((U_s + Q₃) + (W_s + P₃)))) := by
    intro U_w U_s W_w W_s
    have h1_w : (U_w + (W_w + P₂)) + ((U_w + Q₂) + W_w) = (2 * U_w + Q₂) + (2 * W_w + P₂) := by ring
    have h1_s : (U_s + (W_s + P₃)) + ((U_s + Q₃) + W_s) = (2 * U_s + Q₃) + (2 * W_s + P₃) := by ring
    have h2_w : (2 * U_w + (2 * W_w + P₂)) + (2 * (U_w + Q₂) + (2 * W_w + P₂)) =
        2 * ((2 * U_w + Q₂) + (2 * W_w + P₂)) := by ring
    have h2_s : (2 * U_s + (2 * W_s + P₃)) + (2 * (U_s + Q₃) + (2 * W_s + P₃)) =
        2 * ((2 * U_s + Q₃) + (2 * W_s + P₃)) := by ring
    have h3_w : ((2 * U_w + Q₂) + 2 * W_w) + ((2 * U_w + Q₂) + 2 * (W_w + P₂)) =
        2 * ((2 * U_w + Q₂) + (2 * W_w + P₂)) := by ring
    have h3_s : ((2 * U_s + Q₃) + 2 * W_s) + ((2 * U_s + Q₃) + 2 * (W_s + P₃)) =
        2 * ((2 * U_s + Q₃) + (2 * W_s + P₃)) := by ring
    have h4_w : (U_w + W_w) + (U_w + (W_w + P₂)) = 2 * U_w + (2 * W_w + P₂) := by ring
    have h4_s : (U_s + W_s) + (U_s + (W_s + P₃)) = 2 * U_s + (2 * W_s + P₃) := by ring
    have h5_w : (U_w + W_w) + ((U_w + Q₂) + W_w) = (2 * U_w + Q₂) + 2 * W_w := by ring
    have h5_s : (U_s + W_s) + ((U_s + Q₃) + W_s) = (2 * U_s + Q₃) + 2 * W_s := by ring
    have h6_w : ((U_w + Q₂) + (W_w + P₂)) + ((U_w + Q₂) + W_w) = 2 * (U_w + Q₂) + (2 * W_w + P₂) := by ring
    have h6_s : ((U_s + Q₃) + (W_s + P₃)) + ((U_s + Q₃) + W_s) = 2 * (U_s + Q₃) + (2 * W_s + P₃) := by ring
    have h7_w : ((U_w + Q₂) + (W_w + P₂)) + (U_w + (W_w + P₂)) = (2 * U_w + Q₂) + 2 * (W_w + P₂) := by ring
    have h7_s : ((U_s + Q₃) + (W_s + P₃)) + (U_s + (W_s + P₃)) = (2 * U_s + Q₃) + 2 * (W_s + P₃) := by ring
    have hjg1 : Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
        (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s)) =
        Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
          (Nat.gcd ((2 * U_w + Q₂) + (2 * W_w + P₂)) ((2 * U_s + Q₃) + (2 * W_s + P₃))) := by
      rw [← (h_abs_11 (U_w + (W_w + P₂)) (U_s + (W_s + P₃)) ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s)).1, h1_w, h1_s]
    have hjg2 : Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
        (Nat.gcd (2 * U_w + (2 * W_w + P₂)) (2 * U_s + (2 * W_s + P₃))) =
        Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
          (Nat.gcd (U_w + W_w) (U_s + W_s)) := by
      rw [← h4_w, ← h4_s, (h_abs_11 (U_w + W_w) (U_s + W_s) (U_w + (W_w + P₂)) (U_s + (W_s + P₃))).2, Nat.gcd_comm]
    have hjg3 : Nat.gcd (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s))
        (Nat.gcd ((2 * U_w + Q₂) + 2 * W_w) ((2 * U_s + Q₃) + 2 * W_s)) =
        Nat.gcd (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s))
          (Nat.gcd (U_w + W_w) (U_s + W_s)) := by
      rw [← h5_w, ← h5_s, (h_abs_11 (U_w + W_w) (U_s + W_s) ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s)).2, Nat.gcd_comm]
    have hjg4 : Nat.gcd (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s))
        (Nat.gcd (2 * (U_w + Q₂) + (2 * W_w + P₂)) (2 * (U_s + Q₃) + (2 * W_s + P₃))) =
        Nat.gcd (Nat.gcd ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s))
          (Nat.gcd ((U_w + Q₂) + (W_w + P₂)) ((U_s + Q₃) + (W_s + P₃))) := by
      rw [← h6_w, ← h6_s, (h_abs_11 ((U_w + Q₂) + (W_w + P₂)) ((U_s + Q₃) + (W_s + P₃))
            ((U_w + Q₂) + W_w) ((U_s + Q₃) + W_s)).2, Nat.gcd_comm]
    have hjg5 : Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
        (Nat.gcd ((2 * U_w + Q₂) + 2 * (W_w + P₂)) ((2 * U_s + Q₃) + 2 * (W_s + P₃))) =
        Nat.gcd (Nat.gcd (U_w + (W_w + P₂)) (U_s + (W_s + P₃)))
          (Nat.gcd ((U_w + Q₂) + (W_w + P₂)) ((U_s + Q₃) + (W_s + P₃))) := by
      rw [← h7_w, ← h7_s, (h_abs_11 ((U_w + Q₂) + (W_w + P₂)) ((U_s + Q₃) + (W_s + P₃))
            (U_w + (W_w + P₂)) (U_s + (W_s + P₃))).2, Nat.gcd_comm]
    exact ⟨⟨⟨⟨h1_w, h1_s⟩, ⟨h2_w, h2_s⟩, ⟨h3_w, h3_s⟩⟩,
            ⟨⟨h4_w, h4_s⟩, ⟨h5_w, h5_s⟩, ⟨h6_w, h6_s⟩, ⟨h7_w, h7_s⟩⟩⟩,
           ⟨hjg1, hjg2, hjg3, hjg4, hjg5⟩⟩
  have h_jg_double : ∀ u_w u_s w_w w_s : ℕ,
      Nat.Coprime 2 (Nat.gcd (2 * (u_w * b) + (2 * w_w * d + P₂)) (2 * (u_s * b) + (2 * w_s * d + P₃))) →
      Nat.Coprime 2 (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (w_w * d)) ((2 * u_s * b + Q₃) + 2 * (w_s * d))) →
      Nat.gcd (Nat.gcd (2 * (u_w * b) + (2 * w_w * d + P₂)) (2 * (u_s * b) + (2 * w_s * d + P₃)))
        (Nat.gcd (2 * (u_w * b + Q₂) + (2 * w_w * d + P₂)) (2 * (u_s * b + Q₃) + (2 * w_s * d + P₃))) =
        Nat.gcd (Nat.gcd (2 * (u_w * b) + (2 * w_w * d + P₂)) (2 * (u_s * b) + (2 * w_s * d + P₃)))
          (Nat.gcd ((2 * u_w * b + Q₂) + (2 * w_w * d + P₂)) ((2 * u_s * b + Q₃) + (2 * w_s * d + P₃))) ∧
      Nat.gcd (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (w_w * d)) ((2 * u_s * b + Q₃) + 2 * (w_s * d)))
        (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (w_w * d + P₂)) ((2 * u_s * b + Q₃) + 2 * (w_s * d + P₃))) =
        Nat.gcd (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (w_w * d)) ((2 * u_s * b + Q₃) + 2 * (w_s * d)))
          (Nat.gcd ((2 * u_w * b + Q₂) + (2 * w_w * d + P₂)) ((2 * u_s * b + Q₃) + (2 * w_s * d + P₃))) := by
    intro u_w u_s w_w w_s hcop02 hcop20
    have h2_w : (2 * (u_w * b) + (2 * w_w * d + P₂)) + (2 * (u_w * b + Q₂) + (2 * w_w * d + P₂)) =
        2 * ((2 * u_w * b + Q₂) + (2 * w_w * d + P₂)) := by ring
    have h2_s : (2 * (u_s * b) + (2 * w_s * d + P₃)) + (2 * (u_s * b + Q₃) + (2 * w_s * d + P₃)) =
        2 * ((2 * u_s * b + Q₃) + (2 * w_s * d + P₃)) := by ring
    have h3_w : ((2 * u_w * b + Q₂) + 2 * (w_w * d)) + ((2 * u_w * b + Q₂) + 2 * (w_w * d + P₂)) =
        2 * ((2 * u_w * b + Q₂) + (2 * w_w * d + P₂)) := by ring
    have h3_s : ((2 * u_s * b + Q₃) + 2 * (w_s * d)) + ((2 * u_s * b + Q₃) + 2 * (w_s * d + P₃)) =
        2 * ((2 * u_s * b + Q₃) + (2 * w_s * d + P₃)) := by ring
    have h02_12 : Nat.gcd (Nat.gcd (2 * (u_w * b) + (2 * w_w * d + P₂)) (2 * (u_s * b) + (2 * w_s * d + P₃)))
        (Nat.gcd (2 * (u_w * b + Q₂) + (2 * w_w * d + P₂)) (2 * (u_s * b + Q₃) + (2 * w_s * d + P₃))) =
        Nat.gcd (Nat.gcd (2 * (u_w * b) + (2 * w_w * d + P₂)) (2 * (u_s * b) + (2 * w_s * d + P₃)))
          (Nat.gcd ((2 * u_w * b + Q₂) + (2 * w_w * d + P₂)) ((2 * u_s * b + Q₃) + (2 * w_s * d + P₃))) := by
      rw [← (h_abs_11 (2 * (u_w * b) + (2 * w_w * d + P₂)) (2 * (u_s * b) + (2 * w_s * d + P₃))
            (2 * (u_w * b + Q₂) + (2 * w_w * d + P₂)) (2 * (u_s * b + Q₃) + (2 * w_s * d + P₃))).1,
          h2_w, h2_s, Nat.gcd_mul_left, Nat.gcd_comm,
          hcop02.gcd_mul_left_cancel
            (Nat.gcd ((2 * u_w * b + Q₂) + (2 * w_w * d + P₂)) ((2 * u_s * b + Q₃) + (2 * w_s * d + P₃))),
          Nat.gcd_comm]
    have h20_21 : Nat.gcd (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (w_w * d)) ((2 * u_s * b + Q₃) + 2 * (w_s * d)))
        (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (w_w * d + P₂)) ((2 * u_s * b + Q₃) + 2 * (w_s * d + P₃))) =
        Nat.gcd (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (w_w * d)) ((2 * u_s * b + Q₃) + 2 * (w_s * d)))
          (Nat.gcd ((2 * u_w * b + Q₂) + (2 * w_w * d + P₂)) ((2 * u_s * b + Q₃) + (2 * w_s * d + P₃))) := by
      rw [← (h_abs_11 ((2 * u_w * b + Q₂) + 2 * (w_w * d)) ((2 * u_s * b + Q₃) + 2 * (w_s * d))
            ((2 * u_w * b + Q₂) + 2 * (w_w * d + P₂)) ((2 * u_s * b + Q₃) + 2 * (w_s * d + P₃))).1,
          h3_w, h3_s, Nat.gcd_mul_left, Nat.gcd_comm,
          hcop20.gcd_mul_left_cancel
            (Nat.gcd ((2 * u_w * b + Q₂) + (2 * w_w * d + P₂)) ((2 * u_s * b + Q₃) + (2 * w_s * d + P₃))),
          Nat.gcd_comm]
    exact ⟨h02_12, h20_21⟩
  exact ⟨h_univ,
         ⟨⟨h_jg_double w_a s_a w_c s_c h_odd_d_02_1 h_odd_d_20_1,
           h_jg_double wbar_a sbar_a v_c z_c h_odd_d_02_2 h_odd_d_20_2⟩,
          ⟨h_jg_double w_a s_a v_c z_c h_odd_a_02_1 h_odd_a_20_1,
           h_jg_double wbar_a sbar_a w_c s_c h_odd_a_02_2 h_odd_a_20_2⟩⟩⟩

/-- **Three-Layer Nine-Grid Coprimality and Product Divisibility Synthesis (Theorem 303)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`,
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Universal `3 × 3` Outer-Product Grid Coprimality and Row/Column Product Divisibility**:
   For any `u, v : ℕ`:
   - `Nat.Coprime u (u + 1) ∧ Nat.Coprime u (2 * u + 1) ∧ Nat.Coprime (u + 1) (2 * u + 1)`,
   - Row triple products divide `u, u + 1, 2 * u + 1` and column triple products divide `v, v + 1, 2 * v + 1`,
   - The 9-fold grid product `∏_{i, j ∈ {0, 1, 2}} gcd(u_i, v_j)` divides `gcd(u * (u + 1) * (2 * u + 1), v * (v + 1) * (2 * v + 1))`.
2. **Row and Column Triple Product Divisibility of the 9 Anti-Diagonal Lattice Sums**:
   - In the `(U₁, W₂)` anti-diagonal branch, the 3 row triple products of the coordinate GCDs divide `t_a, t_a + 1, 2 * t_a + 1` and the 3 column triple products divide `r_c, r_c + 1, 2 * r_c + 1`,
   - In the `(U₂, W₁)` anti-diagonal branch, the 3 row triple products of the coordinate GCDs divide `tbar_a, tbar_a + 1, 2 * tbar_a + 1` and the 3 column triple products divide `u_c, u_c + 1, 2 * u_c + 1`.
3. **All 4 Nine-Fold Cross-Domain Joint GCD Product Divisibilities into `gcd(p, q)` and All 4 Four-Fold Layer-(1,2) Joint GCD Product Divisibilities into `gcd(a, c)`**:
   - For each of the 4 cross-domain branches `(U₁, W₁), (U₂, W₂), (U₁, W₂), (U₂, W₁)`, the 9-fold product `∏_{i, j ∈ {0, 1, 2}} gcd(gcd(U_α^{(i)}), gcd(W_β^{(j)}))` divides `gcd(p, q)` and the 4-fold Layer-(1,2) product `∏_{i, j ∈ {1, 2}} gcd(gcd(U_α^{(i)}), gcd(W_β^{(j)}))` divides `gcd(a, c)`. -/
theorem three_layer_nine_grid_coprimality_and_product_divisibility_of_lt_Q₃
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
    -- 1. Universal 3 × 3 outer-product grid coprimality and row/column product divisibility
    (∀ u v : ℕ,
       (Nat.Coprime u (u + 1) ∧ Nat.Coprime u (2 * u + 1) ∧ Nat.Coprime (u + 1) (2 * u + 1)) ∧
       ((Nat.gcd u v * Nat.gcd u (v + 1) * Nat.gcd u (2 * v + 1) ∣ u ∧
         Nat.gcd (u + 1) v * Nat.gcd (u + 1) (v + 1) * Nat.gcd (u + 1) (2 * v + 1) ∣ u + 1 ∧
         Nat.gcd (2 * u + 1) v * Nat.gcd (2 * u + 1) (v + 1) * Nat.gcd (2 * u + 1) (2 * v + 1) ∣ 2 * u + 1) ∧
        (Nat.gcd u v * Nat.gcd (u + 1) v * Nat.gcd (2 * u + 1) v ∣ v ∧
         Nat.gcd u (v + 1) * Nat.gcd (u + 1) (v + 1) * Nat.gcd (2 * u + 1) (v + 1) ∣ v + 1 ∧
         Nat.gcd u (2 * v + 1) * Nat.gcd (u + 1) (2 * v + 1) * Nat.gcd (2 * u + 1) (2 * v + 1) ∣ 2 * v + 1)) ∧
       (Nat.gcd u v * Nat.gcd u (v + 1) * Nat.gcd u (2 * v + 1)) *
       (Nat.gcd (u + 1) v * Nat.gcd (u + 1) (v + 1) * Nat.gcd (u + 1) (2 * v + 1)) *
       (Nat.gcd (2 * u + 1) v * Nat.gcd (2 * u + 1) (v + 1) * Nat.gcd (2 * u + 1) (2 * v + 1)) ∣
         Nat.gcd (u * (u + 1) * (2 * u + 1)) (v * (v + 1) * (2 * v + 1))) ∧
    -- 2. Row and column triple product divisibility of the 9 anti-diagonal lattice sums in both branches
    (((Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d) *
         Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)) *
         Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)) ∣ t_a ∧
       Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d) *
         Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃)) *
         Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) ∣ t_a + 1 ∧
       Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)) *
         Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) *
         Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)) ∣ 2 * t_a + 1) ∧
      (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d) *
         Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d) *
         Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)) ∣ r_c ∧
       Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)) *
         Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃)) *
         Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) ∣ r_c + 1 ∧
       Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)) *
         Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) *
         Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)) ∣ 2 * r_c + 1)) ∧
     ((Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d) *
         Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃)) *
         Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃)) ∣ tbar_a ∧
       Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d) *
         Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃)) *
         Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) ∣ tbar_a + 1 ∧
       Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) *
         Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) *
         Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)) ∣ 2 * tbar_a + 1) ∧
      (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d) *
         Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d) *
         Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) ∣ u_c ∧
       Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃)) *
         Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃)) *
         Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) ∣ u_c + 1 ∧
       Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃)) *
         Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) *
         Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)) ∣ 2 * u_c + 1))) ∧
    -- 3. All 4 nine-fold cross-domain joint GCD product divisibilities into gcd(p, q) and 4-fold Layer-(1,2) divisibilities into gcd(a, c)
    ((((Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (w_c * d) (s_c * d)) *
          Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) *
          Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))) *
        (Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (w_c * d) (s_c * d)) *
          Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) *
          Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))) *
        (Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (w_c * d) (s_c * d)) *
          Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) *
          Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))) ∣
          Nat.gcd p q ∧
        (Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) *
          Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))) *
        (Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) *
          Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))) ∣
          Nat.gcd a c) ∧
       ((Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (v_c * d) (z_c * d)) *
          Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) *
          Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))) *
        (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (v_c * d) (z_c * d)) *
          Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) *
          Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))) *
        (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (v_c * d) (z_c * d)) *
          Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) *
          Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))) ∣
          Nat.gcd p q ∧
        (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) *
          Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))) *
        (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) *
          Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))) ∣
          Nat.gcd a c)) ∧
      (((Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (v_c * d) (z_c * d)) *
          Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) *
          Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))) *
        (Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (v_c * d) (z_c * d)) *
          Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) *
          Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))) *
        (Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (v_c * d) (z_c * d)) *
          Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) *
          Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))) ∣
          Nat.gcd p q ∧
        (Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) *
          Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))) *
        (Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) *
          Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))) ∣
          Nat.gcd a c) ∧
       ((Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (w_c * d) (s_c * d)) *
          Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) *
          Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))) *
        (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (w_c * d) (s_c * d)) *
          Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) *
          Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))) *
        (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (w_c * d) (s_c * d)) *
          Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) *
          Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))) ∣
          Nat.gcd p q ∧
        (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) *
          Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))) *
        (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) *
          Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))) ∣
          Nat.gcd a c))) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  -- Universal row/column and 9-grid product divisibility helpers
  have h_row3_dvd : ∀ U W₀ W₁ W₂ P Q : ℕ,
      U ∣ P → W₀ ∣ Q → W₁ ∣ Q → W₂ ∣ Q →
      Nat.Coprime W₀ W₁ → Nat.Coprime W₀ W₂ → Nat.Coprime W₁ W₂ →
      Nat.gcd U W₀ * Nat.gcd U W₁ * Nat.gcd U W₂ ∣ U ∧
      Nat.gcd U W₀ * Nat.gcd U W₁ * Nat.gcd U W₂ ∣ Nat.gcd P Q := by
    intro U W₀ W₁ W₂ P Q hUP hW₀Q hW₁Q hW₂Q h01 h02 h12
    have hc01 : Nat.Coprime (Nat.gcd U W₀) (Nat.gcd U W₁) :=
      (h01.coprime_dvd_left (Nat.gcd_dvd_right U W₀)).coprime_dvd_right (Nat.gcd_dvd_right U W₁)
    have hc02 : Nat.Coprime (Nat.gcd U W₀) (Nat.gcd U W₂) :=
      (h02.coprime_dvd_left (Nat.gcd_dvd_right U W₀)).coprime_dvd_right (Nat.gcd_dvd_right U W₂)
    have hc12 : Nat.Coprime (Nat.gcd U W₁) (Nat.gcd U W₂) :=
      (h12.coprime_dvd_left (Nat.gcd_dvd_right U W₁)).coprime_dvd_right (Nat.gcd_dvd_right U W₂)
    have hdU : Nat.gcd U W₀ * Nat.gcd U W₁ * Nat.gcd U W₂ ∣ U :=
      (hc02.mul_left hc12).mul_dvd_of_dvd_of_dvd
        (hc01.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left U W₀) (Nat.gcd_dvd_left U W₁))
        (Nat.gcd_dvd_left U W₂)
    have hdQ : Nat.gcd U W₀ * Nat.gcd U W₁ * Nat.gcd U W₂ ∣ Q :=
      (hc02.mul_left hc12).mul_dvd_of_dvd_of_dvd
        (hc01.mul_dvd_of_dvd_of_dvd
          (dvd_trans (Nat.gcd_dvd_right U W₀) hW₀Q)
          (dvd_trans (Nat.gcd_dvd_right U W₁) hW₁Q))
        (dvd_trans (Nat.gcd_dvd_right U W₂) hW₂Q)
    exact ⟨hdU, Nat.dvd_gcd (dvd_trans hdU hUP) hdQ⟩
  have h_col3_dvd : ∀ U₀ U₁ U₂ W : ℕ,
      Nat.Coprime U₀ U₁ → Nat.Coprime U₀ U₂ → Nat.Coprime U₁ U₂ →
      Nat.gcd U₀ W * Nat.gcd U₁ W * Nat.gcd U₂ W ∣ W := by
    intro U₀ U₁ U₂ W h01 h02 h12
    have hc01 : Nat.Coprime (Nat.gcd U₀ W) (Nat.gcd U₁ W) :=
      (h01.coprime_dvd_left (Nat.gcd_dvd_left U₀ W)).coprime_dvd_right (Nat.gcd_dvd_left U₁ W)
    have hc02 : Nat.Coprime (Nat.gcd U₀ W) (Nat.gcd U₂ W) :=
      (h02.coprime_dvd_left (Nat.gcd_dvd_left U₀ W)).coprime_dvd_right (Nat.gcd_dvd_left U₂ W)
    have hc12 : Nat.Coprime (Nat.gcd U₁ W) (Nat.gcd U₂ W) :=
      (h12.coprime_dvd_left (Nat.gcd_dvd_left U₁ W)).coprime_dvd_right (Nat.gcd_dvd_left U₂ W)
    exact (hc02.mul_left hc12).mul_dvd_of_dvd_of_dvd
      (hc01.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right U₀ W) (Nat.gcd_dvd_right U₁ W))
      (Nat.gcd_dvd_right U₂ W)
  have h_grid9_dvd : ∀ U₀ U₁ U₂ W₀ W₁ W₂ P Q : ℕ,
      U₀ ∣ P → U₁ ∣ P → U₂ ∣ P →
      W₀ ∣ Q → W₁ ∣ Q → W₂ ∣ Q →
      Nat.Coprime U₀ U₁ → Nat.Coprime U₀ U₂ → Nat.Coprime U₁ U₂ →
      Nat.Coprime W₀ W₁ → Nat.Coprime W₀ W₂ → Nat.Coprime W₁ W₂ →
      ((Nat.gcd U₀ W₀ * Nat.gcd U₀ W₁ * Nat.gcd U₀ W₂ ∣ U₀ ∧
        Nat.gcd U₁ W₀ * Nat.gcd U₁ W₁ * Nat.gcd U₁ W₂ ∣ U₁ ∧
        Nat.gcd U₂ W₀ * Nat.gcd U₂ W₁ * Nat.gcd U₂ W₂ ∣ U₂) ∧
       (Nat.gcd U₀ W₀ * Nat.gcd U₁ W₀ * Nat.gcd U₂ W₀ ∣ W₀ ∧
        Nat.gcd U₀ W₁ * Nat.gcd U₁ W₁ * Nat.gcd U₂ W₁ ∣ W₁ ∧
        Nat.gcd U₀ W₂ * Nat.gcd U₁ W₂ * Nat.gcd U₂ W₂ ∣ W₂)) ∧
      (Nat.gcd U₀ W₀ * Nat.gcd U₀ W₁ * Nat.gcd U₀ W₂) *
      (Nat.gcd U₁ W₀ * Nat.gcd U₁ W₁ * Nat.gcd U₁ W₂) *
      (Nat.gcd U₂ W₀ * Nat.gcd U₂ W₁ * Nat.gcd U₂ W₂) ∣ Nat.gcd P Q := by
    intro U₀ U₁ U₂ W₀ W₁ W₂ P Q hU₀P hU₁P hU₂P hW₀Q hW₁Q hW₂Q hU01 hU02 hU12 hW01 hW02 hW12
    have hr0 := h_row3_dvd U₀ W₀ W₁ W₂ P Q hU₀P hW₀Q hW₁Q hW₂Q hW01 hW02 hW12
    have hr1 := h_row3_dvd U₁ W₀ W₁ W₂ P Q hU₁P hW₀Q hW₁Q hW₂Q hW01 hW02 hW12
    have hr2 := h_row3_dvd U₂ W₀ W₁ W₂ P Q hU₂P hW₀Q hW₁Q hW₂Q hW01 hW02 hW12
    have hcR01 : Nat.Coprime (Nat.gcd U₀ W₀ * Nat.gcd U₀ W₁ * Nat.gcd U₀ W₂)
        (Nat.gcd U₁ W₀ * Nat.gcd U₁ W₁ * Nat.gcd U₁ W₂) :=
      (hU01.coprime_dvd_left hr0.1).coprime_dvd_right hr1.1
    have hcR02 : Nat.Coprime (Nat.gcd U₀ W₀ * Nat.gcd U₀ W₁ * Nat.gcd U₀ W₂)
        (Nat.gcd U₂ W₀ * Nat.gcd U₂ W₁ * Nat.gcd U₂ W₂) :=
      (hU02.coprime_dvd_left hr0.1).coprime_dvd_right hr2.1
    have hcR12 : Nat.Coprime (Nat.gcd U₁ W₀ * Nat.gcd U₁ W₁ * Nat.gcd U₁ W₂)
        (Nat.gcd U₂ W₀ * Nat.gcd U₂ W₁ * Nat.gcd U₂ W₂) :=
      (hU12.coprime_dvd_left hr1.1).coprime_dvd_right hr2.1
    refine ⟨⟨⟨hr0.1, hr1.1, hr2.1⟩,
             ⟨h_col3_dvd U₀ U₁ U₂ W₀ hU01 hU02 hU12,
              h_col3_dvd U₀ U₁ U₂ W₁ hU01 hU02 hU12,
              h_col3_dvd U₀ U₁ U₂ W₂ hU01 hU02 hU12⟩⟩,
            (hcR02.mul_left hcR12).mul_dvd_of_dvd_of_dvd
              (hcR01.mul_dvd_of_dvd_of_dvd hr0.2 hr1.2) hr2.2⟩
  have h_grid4_dvd : ∀ U₁ U₂ W₁ W₂ A C : ℕ,
      U₁ ∣ A → U₂ ∣ A → W₁ ∣ C → W₂ ∣ C →
      Nat.Coprime U₁ U₂ → Nat.Coprime W₁ W₂ →
      (Nat.gcd U₁ W₁ * Nat.gcd U₁ W₂) * (Nat.gcd U₂ W₁ * Nat.gcd U₂ W₂) ∣ Nat.gcd A C := by
    intro U₁ U₂ W₁ W₂ A C hU₁A hU₂A hW₁C hW₂C hU12 hW12
    have hc_r1 : Nat.Coprime (Nat.gcd U₁ W₁) (Nat.gcd U₁ W₂) :=
      (hW12.coprime_dvd_left (Nat.gcd_dvd_right U₁ W₁)).coprime_dvd_right (Nat.gcd_dvd_right U₁ W₂)
    have hc_r2 : Nat.Coprime (Nat.gcd U₂ W₁) (Nat.gcd U₂ W₂) :=
      (hW12.coprime_dvd_left (Nat.gcd_dvd_right U₂ W₁)).coprime_dvd_right (Nat.gcd_dvd_right U₂ W₂)
    have hd_r1_U : Nat.gcd U₁ W₁ * Nat.gcd U₁ W₂ ∣ U₁ :=
      hc_r1.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left U₁ W₁) (Nat.gcd_dvd_left U₁ W₂)
    have hd_r2_U : Nat.gcd U₂ W₁ * Nat.gcd U₂ W₂ ∣ U₂ :=
      hc_r2.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left U₂ W₁) (Nat.gcd_dvd_left U₂ W₂)
    have hd_r1_C : Nat.gcd U₁ W₁ * Nat.gcd U₁ W₂ ∣ C :=
      hc_r1.mul_dvd_of_dvd_of_dvd
        (dvd_trans (Nat.gcd_dvd_right U₁ W₁) hW₁C)
        (dvd_trans (Nat.gcd_dvd_right U₁ W₂) hW₂C)
    have hd_r2_C : Nat.gcd U₂ W₁ * Nat.gcd U₂ W₂ ∣ C :=
      hc_r2.mul_dvd_of_dvd_of_dvd
        (dvd_trans (Nat.gcd_dvd_right U₂ W₁) hW₁C)
        (dvd_trans (Nat.gcd_dvd_right U₂ W₂) hW₂C)
    have hc_r12 : Nat.Coprime (Nat.gcd U₁ W₁ * Nat.gcd U₁ W₂) (Nat.gcd U₂ W₁ * Nat.gcd U₂ W₂) :=
      (hU12.coprime_dvd_left hd_r1_U).coprime_dvd_right hd_r2_U
    exact hc_r12.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd (dvd_trans hd_r1_U hU₁A) hd_r1_C)
      (Nat.dvd_gcd (dvd_trans hd_r2_U hU₂A) hd_r2_C)
  -- 1. Universal 3 × 3 outer-product grid coprimality and row/column product divisibility
  have h_cop_3layer : ∀ u : ℕ,
      Nat.Coprime u (u + 1) ∧ Nat.Coprime u (2 * u + 1) ∧ Nat.Coprime (u + 1) (2 * u + 1) := by
    intro u
    have hc01 : Nat.Coprime u (u + 1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right u)
    have hc02 : Nat.Coprime u (2 * u + 1) := by
      rw [Nat.Coprime]
      apply Nat.dvd_antisymm _ (Nat.one_dvd _)
      have hu : Nat.gcd u (2 * u + 1) ∣ 2 * u :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left u (2 * u + 1)) 2
      exact (Nat.dvd_add_right hu).mp (Nat.gcd_dvd_right u (2 * u + 1))
    have hc12 : Nat.Coprime (u + 1) (2 * u + 1) := by
      rw [Nat.Coprime]
      apply Nat.dvd_antisymm _ (Nat.one_dvd _)
      have h1 : Nat.gcd (u + 1) (2 * u + 1) ∣ 2 * (u + 1) :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left (u + 1) (2 * u + 1)) 2
      have h2 : Nat.gcd (u + 1) (2 * u + 1) ∣ 2 * u + 1 :=
        Nat.gcd_dvd_right (u + 1) (2 * u + 1)
      have h_id : (2 * u + 1) + 1 = 2 * (u + 1) := by ring
      exact (Nat.dvd_add_right h2).mp (h_id.symm ▸ h1)
    exact ⟨hc01, hc02, hc12⟩
  have h_part1 : ∀ u v : ℕ,
      (Nat.Coprime u (u + 1) ∧ Nat.Coprime u (2 * u + 1) ∧ Nat.Coprime (u + 1) (2 * u + 1)) ∧
      ((Nat.gcd u v * Nat.gcd u (v + 1) * Nat.gcd u (2 * v + 1) ∣ u ∧
        Nat.gcd (u + 1) v * Nat.gcd (u + 1) (v + 1) * Nat.gcd (u + 1) (2 * v + 1) ∣ u + 1 ∧
        Nat.gcd (2 * u + 1) v * Nat.gcd (2 * u + 1) (v + 1) * Nat.gcd (2 * u + 1) (2 * v + 1) ∣ 2 * u + 1) ∧
       (Nat.gcd u v * Nat.gcd (u + 1) v * Nat.gcd (2 * u + 1) v ∣ v ∧
        Nat.gcd u (v + 1) * Nat.gcd (u + 1) (v + 1) * Nat.gcd (2 * u + 1) (v + 1) ∣ v + 1 ∧
        Nat.gcd u (2 * v + 1) * Nat.gcd (u + 1) (2 * v + 1) * Nat.gcd (2 * u + 1) (2 * v + 1) ∣ 2 * v + 1)) ∧
      (Nat.gcd u v * Nat.gcd u (v + 1) * Nat.gcd u (2 * v + 1)) *
      (Nat.gcd (u + 1) v * Nat.gcd (u + 1) (v + 1) * Nat.gcd (u + 1) (2 * v + 1)) *
      (Nat.gcd (2 * u + 1) v * Nat.gcd (2 * u + 1) (v + 1) * Nat.gcd (2 * u + 1) (2 * v + 1)) ∣
        Nat.gcd (u * (u + 1) * (2 * u + 1)) (v * (v + 1) * (2 * v + 1)) := by
    intro u v
    have hcu := h_cop_3layer u
    have hcv := h_cop_3layer v
    have hg := h_grid9_dvd u (u + 1) (2 * u + 1) v (v + 1) (2 * v + 1)
      (u * (u + 1) * (2 * u + 1)) (v * (v + 1) * (2 * v + 1))
      (dvd_mul_of_dvd_left (dvd_mul_right u (u + 1)) (2 * u + 1))
      (dvd_mul_of_dvd_left (dvd_mul_left (u + 1) u) (2 * u + 1))
      (dvd_mul_left (2 * u + 1) (u * (u + 1)))
      (dvd_mul_of_dvd_left (dvd_mul_right v (v + 1)) (2 * v + 1))
      (dvd_mul_of_dvd_left (dvd_mul_left (v + 1) v) (2 * v + 1))
      (dvd_mul_left (2 * v + 1) (v * (v + 1)))
      hcu.1 hcu.2.1 hcu.2.2 hcv.1 hcv.2.1 hcv.2.2
    exact ⟨hcu, hg.1, hg.2⟩
  -- 2. Extract the 9 anti-diagonal coordinate GCDs in both branches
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
  have h_284 := unshifted_cofactor_vectors_global_remainder_and_corner_edge_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1z_w2z_w : w_a * b + v_c * d = Q₂ * t_a + P₂ * r_c := h_284.2.2.1.1.1.1.1
  have h_u1z_w2z_s : s_a * b + z_c * d = Q₃ * t_a + P₃ * r_c := h_284.2.2.1.1.1.1.2
  have h_u2z_w1z_w : wbar_a * b + w_c * d = Q₂ * tbar_a + P₂ * u_c := h_284.2.2.1.1.1.2.1
  have h_u2z_w1z_s : sbar_a * b + s_c * d = Q₃ * tbar_a + P₃ * u_c := h_284.2.2.1.1.1.2.2
  clear h_284
  have h_cg_00_1 : Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d) = Nat.gcd t_a r_c := by
    rw [h_u1z_w2z_w, h_u1z_w2z_s, h_gcd_sl2]
  have h_cg_00_2 : Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d) = Nat.gcd tbar_a u_c := by
    rw [h_u2z_w1z_w, h_u2z_w1z_s, h_gcd_sl2]
  have h_cg_11_1 : Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂))
      ((s_a * b + Q₃) + (z_c * d + P₃)) = Nat.gcd (t_a + 1) (r_c + 1) := by
    rw [show (w_a * b + Q₂) + (v_c * d + P₂) = (w_a * b + v_c * d) + Q₂ + P₂ by ring,
        show (s_a * b + Q₃) + (z_c * d + P₃) = (s_a * b + z_c * d) + Q₃ + P₃ by ring,
        h_u1z_w2z_w, h_u1z_w2z_s,
        show (Q₂ * t_a + P₂ * r_c) + Q₂ + P₂ = Q₂ * (t_a + 1) + P₂ * (r_c + 1) by ring,
        show (Q₃ * t_a + P₃ * r_c) + Q₃ + P₃ = Q₃ * (t_a + 1) + P₃ * (r_c + 1) by ring,
        h_gcd_sl2]
  have h_cg_11_2 : Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂))
      ((sbar_a * b + Q₃) + (s_c * d + P₃)) = Nat.gcd (tbar_a + 1) (u_c + 1) := by
    rw [show (wbar_a * b + Q₂) + (w_c * d + P₂) = (wbar_a * b + w_c * d) + Q₂ + P₂ by ring,
        show (sbar_a * b + Q₃) + (s_c * d + P₃) = (sbar_a * b + s_c * d) + Q₃ + P₃ by ring,
        h_u2z_w1z_w, h_u2z_w1z_s,
        show (Q₂ * tbar_a + P₂ * u_c) + Q₂ + P₂ = Q₂ * (tbar_a + 1) + P₂ * (u_c + 1) by ring,
        show (Q₃ * tbar_a + P₃ * u_c) + Q₃ + P₃ = Q₃ * (tbar_a + 1) + P₃ * (u_c + 1) by ring,
        h_gcd_sl2]
  have h_cg_22_1 : Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂))
      ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)) = Nat.gcd (2 * t_a + 1) (2 * r_c + 1) := by
    rw [show (2 * w_a * b + Q₂) + (2 * v_c * d + P₂) = 2 * (w_a * b + v_c * d) + Q₂ + P₂ by ring,
        show (2 * s_a * b + Q₃) + (2 * z_c * d + P₃) = 2 * (s_a * b + z_c * d) + Q₃ + P₃ by ring,
        h_u1z_w2z_w, h_u1z_w2z_s,
        show 2 * (Q₂ * t_a + P₂ * r_c) + Q₂ + P₂ = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c + 1) by ring,
        show 2 * (Q₃ * t_a + P₃ * r_c) + Q₃ + P₃ = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c + 1) by ring,
        h_gcd_sl2]
  have h_cg_22_2 : Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂))
      ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)) = Nat.gcd (2 * tbar_a + 1) (2 * u_c + 1) := by
    rw [show (2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂) = 2 * (wbar_a * b + w_c * d) + Q₂ + P₂ by ring,
        show (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃) = 2 * (sbar_a * b + s_c * d) + Q₃ + P₃ by ring,
        h_u2z_w1z_w, h_u2z_w1z_s,
        show 2 * (Q₂ * tbar_a + P₂ * u_c) + Q₂ + P₂ = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * u_c + 1) by ring,
        show 2 * (Q₃ * tbar_a + P₃ * u_c) + Q₃ + P₃ = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * u_c + 1) by ring,
        h_gcd_sl2]
  have h_288 := three_layer_inter_layer_lattice_coord_gcds_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cg_01_1 := h_288.1.1.1.1.1
  have h_cg_01_2 := h_288.1.1.1.1.2
  have h_cg_10_1 := h_288.1.1.1.2.1
  have h_cg_10_2 := h_288.1.1.1.2.2
  have h_cg_02_1 := h_288.1.1.2.1.1
  have h_cg_02_2 := h_288.1.1.2.1.2
  have h_cg_20_1 := h_288.1.1.2.2.1
  have h_cg_20_2 := h_288.1.1.2.2.2
  have h_cg_12_1 := h_288.1.2.1.1
  have h_cg_12_2 := h_288.1.2.1.2
  have h_cg_21_1 := h_288.1.2.2.1
  have h_cg_21_2 := h_288.1.2.2.2
  clear h_288
  have h_part2_1 :
      (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d) *
         Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)) *
         Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)) ∣ t_a ∧
       Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d) *
         Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃)) *
         Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) ∣ t_a + 1 ∧
       Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)) *
         Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) *
         Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)) ∣ 2 * t_a + 1) ∧
      (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d) *
         Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d) *
         Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)) ∣ r_c ∧
       Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)) *
         Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃)) *
         Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) ∣ r_c + 1 ∧
       Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)) *
         Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) *
         Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)) ∣ 2 * r_c + 1) := by
    rw [h_cg_00_1, h_cg_01_1, h_cg_02_1, h_cg_10_1, h_cg_11_1, h_cg_12_1, h_cg_20_1, h_cg_21_1, h_cg_22_1]
    exact (h_part1 t_a r_c).2.1
  have h_part2_2 :
      (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d) *
         Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃)) *
         Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃)) ∣ tbar_a ∧
       Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d) *
         Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃)) *
         Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) ∣ tbar_a + 1 ∧
       Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) *
         Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) *
         Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)) ∣ 2 * tbar_a + 1) ∧
      (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d) *
         Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d) *
         Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) ∣ u_c ∧
       Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃)) *
         Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃)) *
         Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) ∣ u_c + 1 ∧
       Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃)) *
         Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) *
         Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)) ∣ 2 * u_c + 1) := by
    rw [h_cg_00_2, h_cg_01_2, h_cg_02_2, h_cg_10_2, h_cg_11_2, h_cg_12_2, h_cg_20_2, h_cg_21_2, h_cg_22_2]
    exact (h_part1 tbar_a u_c).2.1
  -- 3. Extract divisibility and coprimality for the 12 three-layer cofactor vectors
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_dvd_p : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) ∣ p :=
    h_277.2.1.1.1.1.symm ▸ Nat.gcd_dvd_left p (2 * b * q_a - 1)
  have h_u1_dvd_a : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) ∣ a :=
    h_277.2.1.1.1.2.symm ▸ Nat.gcd_dvd_left a (2 * b * q_a - 1)
  have h_u2_dvd_p : Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) ∣ p :=
    h_277.2.1.1.2.1.symm ▸ Nat.gcd_dvd_left p (2 * b * (q_a + 1) + 1)
  have h_u2_dvd_a : Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) ∣ a :=
    h_277.2.1.1.2.2.symm ▸ Nat.gcd_dvd_left a (2 * b * (q_a + 1) + 1)
  have h_w1_dvd_q : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) ∣ q :=
    h_277.2.1.2.1.1.symm ▸ Nat.gcd_dvd_left q (2 * d * p_c + 1)
  have h_w1_dvd_c : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) ∣ c :=
    h_277.2.1.2.1.2.symm ▸ Nat.gcd_dvd_left c (2 * d * p_c + 1)
  have h_w2_dvd_c : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ c := h_277.2.1.2.2.1
  have h_w2_dvd_q : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ q := by
    rw [hq_fac]; exact dvd_mul_of_dvd_left h_w2_dvd_c d
  clear h_277
  have h_280 := single_shifted_cofactor_vectors_unimodular_inversion_and_inter_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1o_dvd_p : Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) ∣ p :=
    h_280.2.1.1.1.1.symm ▸ Nat.gcd_dvd_left p (b * q_a - 1)
  have h_u1o_dvd_a : Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) ∣ a :=
    h_280.2.1.1.1.2.symm ▸ Nat.gcd_dvd_left a (b * q_a - 1)
  have h_u2o_dvd_p : Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) ∣ p :=
    h_280.2.1.1.2.1.symm ▸ Nat.gcd_dvd_left p (b * (q_a + 1) + 1)
  have h_u2o_dvd_a : Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) ∣ a :=
    h_280.2.1.1.2.2.symm ▸ Nat.gcd_dvd_left a (b * (q_a + 1) + 1)
  have h_w1o_dvd_q : Nat.gcd (w_c * d + P₂) (s_c * d + P₃) ∣ q :=
    h_280.2.1.2.1.1.symm ▸ Nat.gcd_dvd_left q (d * p_c + 1)
  have h_w1o_dvd_c : Nat.gcd (w_c * d + P₂) (s_c * d + P₃) ∣ c :=
    h_280.2.1.2.1.2.symm ▸ Nat.gcd_dvd_left c (d * p_c + 1)
  have h_w2o_dvd_c : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ c := h_280.2.1.2.2.1
  have h_w2o_dvd_q : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ q := by
    rw [hq_fac]; exact dvd_mul_of_dvd_left h_w2o_dvd_c d
  clear h_280
  have h_283 := unshifted_cofactor_vectors_unimodular_inversion_and_three_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1z_dvd_p : Nat.gcd (w_a * b) (s_a * b) ∣ p :=
    h_283.2.1.1.1.1.1.symm ▸ Nat.gcd_dvd_left p (b * q_a)
  have h_u2z_dvd_p : Nat.gcd (wbar_a * b) (sbar_a * b) ∣ p :=
    h_283.2.1.1.1.2.1.symm ▸ Nat.gcd_dvd_left p (b * (q_a + 1))
  have h_w1z_dvd_q : Nat.gcd (w_c * d) (s_c * d) ∣ q :=
    h_283.2.1.1.2.1.1.symm ▸ Nat.gcd_dvd_left q (d * p_c)
  have h_w2z_dvd_q : Nat.gcd (v_c * d) (z_c * d) ∣ q :=
    h_283.2.1.1.2.2.1.symm ▸ Nat.gcd_dvd_left q (d * k_c)
  have h_cop_u1_01 : Nat.Coprime (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) :=
    h_283.2.2.1.2.1.1.1
  have h_cop_u1_02 : Nat.Coprime (Nat.gcd (w_a * b) (s_a * b))
      (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) := h_283.2.2.1.2.1.1.2.1
  have h_cop_u1_12 : Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
      (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) := h_283.2.2.1.2.1.1.2.2
  have h_cop_u2_01 : Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b))
      (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) := h_283.2.2.1.2.1.2.1
  have h_cop_u2_02 : Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b))
      (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) := h_283.2.2.1.2.1.2.2.1
  have h_cop_u2_12 : Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
      (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) := h_283.2.2.1.2.1.2.2.2
  have h_cop_w1_01 : Nat.Coprime (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) :=
    h_283.2.2.1.2.2.1.1
  have h_cop_w1_02 : Nat.Coprime (Nat.gcd (w_c * d) (s_c * d))
      (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) := h_283.2.2.1.2.2.1.2.1
  have h_cop_w1_12 : Nat.Coprime (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
      (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) := h_283.2.2.1.2.2.1.2.2
  have h_cop_w2_01 : Nat.Coprime (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) :=
    h_283.2.2.1.2.2.2.1
  have h_cop_w2_02 : Nat.Coprime (Nat.gcd (v_c * d) (z_c * d))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) := h_283.2.2.1.2.2.2.2.1
  have h_cop_w2_12 : Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) := h_283.2.2.1.2.2.2.2.2
  clear h_283
  exact ⟨h_part1, ⟨h_part2_1, h_part2_2⟩,
         ⟨⟨⟨(h_grid9_dvd _ _ _ _ _ _ p q h_u1z_dvd_p h_u1o_dvd_p h_u1_dvd_p h_w1z_dvd_q h_w1o_dvd_q h_w1_dvd_q
               h_cop_u1_01 h_cop_u1_02 h_cop_u1_12 h_cop_w1_01 h_cop_w1_02 h_cop_w1_12).2,
            h_grid4_dvd _ _ _ _ a c h_u1o_dvd_a h_u1_dvd_a h_w1o_dvd_c h_w1_dvd_c h_cop_u1_12 h_cop_w1_12⟩,
           ⟨(h_grid9_dvd _ _ _ _ _ _ p q h_u2z_dvd_p h_u2o_dvd_p h_u2_dvd_p h_w2z_dvd_q h_w2o_dvd_q h_w2_dvd_q
               h_cop_u2_01 h_cop_u2_02 h_cop_u2_12 h_cop_w2_01 h_cop_w2_02 h_cop_w2_12).2,
            h_grid4_dvd _ _ _ _ a c h_u2o_dvd_a h_u2_dvd_a h_w2o_dvd_c h_w2_dvd_c h_cop_u2_12 h_cop_w2_12⟩⟩,
          ⟨⟨(h_grid9_dvd _ _ _ _ _ _ p q h_u1z_dvd_p h_u1o_dvd_p h_u1_dvd_p h_w2z_dvd_q h_w2o_dvd_q h_w2_dvd_q
               h_cop_u1_01 h_cop_u1_02 h_cop_u1_12 h_cop_w2_01 h_cop_w2_02 h_cop_w2_12).2,
            h_grid4_dvd _ _ _ _ a c h_u1o_dvd_a h_u1_dvd_a h_w2o_dvd_c h_w2_dvd_c h_cop_u1_12 h_cop_w2_12⟩,
           ⟨(h_grid9_dvd _ _ _ _ _ _ p q h_u2z_dvd_p h_u2o_dvd_p h_u2_dvd_p h_w1z_dvd_q h_w1o_dvd_q h_w1_dvd_q
               h_cop_u2_01 h_cop_u2_02 h_cop_u2_12 h_cop_w1_01 h_cop_w1_02 h_cop_w1_12).2,
            h_grid4_dvd _ _ _ _ a c h_u2o_dvd_a h_u2_dvd_a h_w1o_dvd_c h_w1_dvd_c h_cop_u2_12 h_cop_w1_12⟩⟩⟩⟩

/-- **Three-Layer Shared-Summand Bridges and Joint GCDs (Theorem 304)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`,
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Universal Shared-`U` and Shared-`W` Three-Layer Additive Bridges**:
   - For any `U_w, U_s : ℕ`, adding a `W₁`-branch sum and a `W₂`-branch sum with shared `U` yields `2 * U + d * (P₂, P₃)`, `2 * U + (d + 2) * (P₂, P₃)`, `(2 * U + (Q₂, Q₃)) + (d + 1) * (P₂, P₃)`, `2 * (2 * U + (d + 1) * (P₂, P₃))`, `2 * (U + d * (P₂, P₃))`, and `2 * (U + (d + 2) * (P₂, P₃))`,
   - For any `W_w, W_s : ℕ`, adding a `U₁`-branch sum and a `U₂`-branch sum with shared `W` yields `b * (Q₂, Q₃) + 2 * W`, `(b + 2) * (Q₂, Q₃) + 2 * W`, `(b + 1) * (Q₂, Q₃) + (2 * W + (P₂, P₃))`, `2 * ((b + 1) * (Q₂, Q₃) + 2 * W)`, `2 * (b * (Q₂, Q₃) + W)`, and `2 * ((b + 2) * (Q₂, Q₃) + W)`.
2. **Universal Convergent-Multiple Shift GCD Absorption Laws**:
   For any `U_w, U_s, K : ℕ`:
   - `gcd(gcd(U), gcd(U + K * (P₂, P₃))) = gcd(gcd(U), gcd(K * (Q₂, Q₃) + U)) = gcd(gcd(U), K)`,
   - Under `Nat.Coprime 2 (gcd(U))`, `gcd(gcd(U), gcd(2 * U + K * (P₂, P₃))) = gcd(gcd(U), gcd(K * (Q₂, Q₃) + 2 * U)) = gcd(gcd(U), K)`.
3. **All 16 Shared-Summand Layer-(0,2)/Layer-(1,2)/Layer-(2,0)/Layer-(2,1) Joint GCD Conservation Laws with Automatic Cancellation of `2`**:
   - All 8 shared-`U_α` joint GCD conservation laws across Layers `(0, 2), (1, 2), (2, 0), (2, 1)`,
   - All 8 shared-`W_β` joint GCD conservation laws across Layers `(2, 0), (2, 1), (0, 2), (1, 2)`. -/
theorem three_layer_shared_summand_bridges_and_joint_gcds_of_lt_Q₃
    {α : ℝ} {P₂ Q₂ P₃ Q₃ p a b c d : ℕ}
    (hQ₂ : 0 < Q₂) (hQ₂_le_P₂ : Q₂ ≤ P₂) (hQ₂_le_Q₃ : Q₂ ≤ Q₃)
    (hα_lo : (P₂ : ℝ) / Q₂ ≤ α) (hα_hi : α - (P₂ : ℝ) / Q₂ < 1 / ((Q₂ : ℝ) * Q₃))
    (h_det3 : P₃ * Q₂ = Q₃ * P₂ + 1)
    (hp_lt : p < Q₃) (hp_ndvd : ¬ Q₂ ∣ p)
    (hb_pos : 0 < b) (hp_fac : p = a * b)
    (hd_pos : 0 < d) :
    let q := ⌊α * (p : ℝ)⌋₊
    let w_a := (P₂ * a) % Q₂
    let s_a := (P₃ * a) % Q₃
    let wbar_a := Q₂ - w_a
    let sbar_a := Q₃ - s_a
    let v_c := (Q₂ * c) % P₂
    let z_c := (Q₃ * c) % P₃
    let w_c := P₂ - v_c
    let s_c := P₃ - z_c
    q = c * d →
    -- 1. Universal shared-U and shared-W three-layer additive bridges
    ((∀ U_w U_s : ℕ,
        (((U_w + w_c * d) + (U_w + v_c * d) = 2 * U_w + d * P₂ ∧
          (U_s + s_c * d) + (U_s + z_c * d) = 2 * U_s + d * P₃) ∧
         ((U_w + (w_c * d + P₂)) + (U_w + (v_c * d + P₂)) = 2 * U_w + (d + 2) * P₂ ∧
          (U_s + (s_c * d + P₃)) + (U_s + (z_c * d + P₃)) = 2 * U_s + (d + 2) * P₃) ∧
         ((U_w + (w_c * d + P₂)) + ((U_w + Q₂) + v_c * d) = (2 * U_w + Q₂) + (d + 1) * P₂ ∧
          (U_s + (s_c * d + P₃)) + ((U_s + Q₃) + z_c * d) = (2 * U_s + Q₃) + (d + 1) * P₃) ∧
         ((U_w + (v_c * d + P₂)) + ((U_w + Q₂) + w_c * d) = (2 * U_w + Q₂) + (d + 1) * P₂ ∧
          (U_s + (z_c * d + P₃)) + ((U_s + Q₃) + s_c * d) = (2 * U_s + Q₃) + (d + 1) * P₃)) ∧
        (((2 * U_w + (2 * w_c * d + P₂)) + (2 * U_w + (2 * v_c * d + P₂)) =
            2 * (2 * U_w + (d + 1) * P₂) ∧
          (2 * U_s + (2 * s_c * d + P₃)) + (2 * U_s + (2 * z_c * d + P₃)) =
            2 * (2 * U_s + (d + 1) * P₃)) ∧
         ((U_w + 2 * (w_c * d)) + (U_w + 2 * (v_c * d)) = 2 * (U_w + d * P₂) ∧
          (U_s + 2 * (s_c * d)) + (U_s + 2 * (z_c * d)) = 2 * (U_s + d * P₃)) ∧
         ((U_w + 2 * (w_c * d + P₂)) + (U_w + 2 * (v_c * d + P₂)) = 2 * (U_w + (d + 2) * P₂) ∧
          (U_s + 2 * (s_c * d + P₃)) + (U_s + 2 * (z_c * d + P₃)) = 2 * (U_s + (d + 2) * P₃)))) ∧
     (∀ W_w W_s : ℕ,
        (((w_a * b + W_w) + (wbar_a * b + W_w) = b * Q₂ + 2 * W_w ∧
          (s_a * b + W_s) + (sbar_a * b + W_s) = b * Q₃ + 2 * W_s) ∧
         (((w_a * b + Q₂) + W_w) + ((wbar_a * b + Q₂) + W_w) = (b + 2) * Q₂ + 2 * W_w ∧
          ((s_a * b + Q₃) + W_s) + ((sbar_a * b + Q₃) + W_s) = (b + 2) * Q₃ + 2 * W_s) ∧
         ((w_a * b + (W_w + P₂)) + ((wbar_a * b + Q₂) + W_w) = (b + 1) * Q₂ + (2 * W_w + P₂) ∧
          (s_a * b + (W_s + P₃)) + ((sbar_a * b + Q₃) + W_s) = (b + 1) * Q₃ + (2 * W_s + P₃)) ∧
         ((wbar_a * b + (W_w + P₂)) + ((w_a * b + Q₂) + W_w) = (b + 1) * Q₂ + (2 * W_w + P₂) ∧
          (sbar_a * b + (W_s + P₃)) + ((s_a * b + Q₃) + W_s) = (b + 1) * Q₃ + (2 * W_s + P₃))) ∧
        ((((2 * w_a * b + Q₂) + 2 * W_w) + ((2 * wbar_a * b + Q₂) + 2 * W_w) =
            2 * ((b + 1) * Q₂ + 2 * W_w) ∧
          ((2 * s_a * b + Q₃) + 2 * W_s) + ((2 * sbar_a * b + Q₃) + 2 * W_s) =
            2 * ((b + 1) * Q₃ + 2 * W_s)) ∧
         ((2 * (w_a * b) + W_w) + (2 * (wbar_a * b) + W_w) = 2 * (b * Q₂ + W_w) ∧
          (2 * (s_a * b) + W_s) + (2 * (sbar_a * b) + W_s) = 2 * (b * Q₃ + W_s)) ∧
         ((2 * (w_a * b + Q₂) + W_w) + (2 * (wbar_a * b + Q₂) + W_w) = 2 * ((b + 2) * Q₂ + W_w) ∧
          (2 * (s_a * b + Q₃) + W_s) + (2 * (sbar_a * b + Q₃) + W_s) = 2 * ((b + 2) * Q₃ + W_s))))) ∧
    -- 2. Universal convergent-multiple shift GCD absorption laws
    (∀ U_w U_s K : ℕ,
       (Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (U_w + K * P₂) (U_s + K * P₃)) =
          Nat.gcd (Nat.gcd U_w U_s) K ∧
        Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (K * Q₂ + U_w) (K * Q₃ + U_s)) =
          Nat.gcd (Nat.gcd U_w U_s) K) ∧
       (Nat.Coprime 2 K →
        Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (2 * U_w + K * P₂) (2 * U_s + K * P₃)) =
          Nat.gcd (Nat.gcd U_w U_s) K ∧
        Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (K * Q₂ + 2 * U_w) (K * Q₃ + 2 * U_s)) =
          Nat.gcd (Nat.gcd U_w U_s) K)) ∧
    -- 3. All 16 shared-summand Layer-(0,2)/Layer-(1,2)/Layer-(2,0)/Layer-(2,1) joint GCD conservation laws with automatic cancellation of 2
    (((Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
          (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
            (Nat.gcd (2 * (w_a * b) + (d + 1) * P₂) (2 * (s_a * b) + (d + 1) * P₃)) ∧
        Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)))
          (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)))
            (Nat.gcd (2 * (w_a * b + Q₂) + (d + 1) * P₂) (2 * (s_a * b + Q₃) + (d + 1) * P₃)) ∧
        Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
          (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d))) =
          Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
            (Nat.gcd ((2 * w_a * b + Q₂) + d * P₂) ((2 * s_a * b + Q₃) + d * P₃)) ∧
        Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)))
          (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃))) =
          Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)))
            (Nat.gcd ((2 * w_a * b + Q₂) + (d + 2) * P₂) ((2 * s_a * b + Q₃) + (d + 2) * P₃))) ∧
       (Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃)))
          (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃)))
            (Nat.gcd (2 * (wbar_a * b) + (d + 1) * P₂) (2 * (sbar_a * b) + (d + 1) * P₃)) ∧
        Nat.gcd (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)))
          (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)))
            (Nat.gcd (2 * (wbar_a * b + Q₂) + (d + 1) * P₂) (2 * (sbar_a * b + Q₃) + (d + 1) * P₃)) ∧
        Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)))
          (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))) =
          Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)))
            (Nat.gcd ((2 * wbar_a * b + Q₂) + d * P₂) ((2 * sbar_a * b + Q₃) + d * P₃)) ∧
        Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)))
          (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) =
          Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)))
            (Nat.gcd ((2 * wbar_a * b + Q₂) + (d + 2) * P₂) ((2 * sbar_a * b + Q₃) + (d + 2) * P₃)))) ∧
      ((Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
          (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d))) =
          Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
            (Nat.gcd ((b + 1) * Q₂ + 2 * (w_c * d)) ((b + 1) * Q₃ + 2 * (s_c * d))) ∧
        Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)))
          (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃))) =
          Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)))
            (Nat.gcd ((b + 1) * Q₂ + 2 * (w_c * d + P₂)) ((b + 1) * Q₃ + 2 * (s_c * d + P₃))) ∧
        Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
          (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
            (Nat.gcd (b * Q₂ + (2 * w_c * d + P₂)) (b * Q₃ + (2 * s_c * d + P₃))) ∧
        Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)))
          (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)))
            (Nat.gcd ((b + 2) * Q₂ + (2 * w_c * d + P₂)) ((b + 2) * Q₃ + (2 * s_c * d + P₃)))) ∧
       (Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)))
          (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))) =
          Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)))
            (Nat.gcd ((b + 1) * Q₂ + 2 * (v_c * d)) ((b + 1) * Q₃ + 2 * (z_c * d))) ∧
        Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)))
          (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) =
          Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)))
            (Nat.gcd ((b + 1) * Q₂ + 2 * (v_c * d + P₂)) ((b + 1) * Q₃ + 2 * (z_c * d + P₃))) ∧
        Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)))
          (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)))
            (Nat.gcd (b * Q₂ + (2 * v_c * d + P₂)) (b * Q₃ + (2 * z_c * d + P₃))) ∧
        Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)))
          (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
          Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)))
            (Nat.gcd ((b + 2) * Q₂ + (2 * v_c * d + P₂)) ((b + 2) * Q₃ + (2 * z_c * d + P₃)))))) := by
  intro q w_a s_a wbar_a sbar_a v_c z_c w_c s_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by
    by_contra h_le
    have h0 : P₃ = 0 := Nat.le_zero.mp (Nat.not_lt.mp h_le)
    have h_det0 : 0 = Q₃ * P₂ + 1 := by
      calc 0 = 0 * Q₂ := by ring
        _ = P₃ * Q₂ := by rw [h0]
        _ = Q₃ * P₂ + 1 := h_det3
    exact Nat.succ_ne_zero (Q₃ * P₂) h_det0.symm
  have h_wbar_a : w_a + wbar_a = Q₂ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₂))
  have h_sbar_a : s_a + sbar_a = Q₃ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₃))
  have h_wc_vc : w_c + v_c = P₂ := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hP₂))
  have h_sc_zc : s_c + z_c = P₃ := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hP₃))
  have h_opp_u_w : w_a * b + wbar_a * b = b * Q₂ := by
    calc w_a * b + wbar_a * b = b * (w_a + wbar_a) := by ring
      _ = b * Q₂ := by rw [h_wbar_a]
  have h_opp_u_s : s_a * b + sbar_a * b = b * Q₃ := by
    calc s_a * b + sbar_a * b = b * (s_a + sbar_a) := by ring
      _ = b * Q₃ := by rw [h_sbar_a]
  have h_opp_w_w : w_c * d + v_c * d = d * P₂ := by
    calc w_c * d + v_c * d = d * (w_c + v_c) := by ring
      _ = d * P₂ := by rw [h_wc_vc]
  have h_opp_w_s : s_c * d + z_c * d = d * P₃ := by
    calc s_c * d + z_c * d = d * (s_c + z_c) := by ring
      _ = d * P₃ := by rw [h_sc_zc]
  -- 1. Universal shared-U and shared-W three-layer additive bridges
  have h_univ_U : ∀ U_w U_s : ℕ,
      (((U_w + w_c * d) + (U_w + v_c * d) = 2 * U_w + d * P₂ ∧
        (U_s + s_c * d) + (U_s + z_c * d) = 2 * U_s + d * P₃) ∧
       ((U_w + (w_c * d + P₂)) + (U_w + (v_c * d + P₂)) = 2 * U_w + (d + 2) * P₂ ∧
        (U_s + (s_c * d + P₃)) + (U_s + (z_c * d + P₃)) = 2 * U_s + (d + 2) * P₃) ∧
       ((U_w + (w_c * d + P₂)) + ((U_w + Q₂) + v_c * d) = (2 * U_w + Q₂) + (d + 1) * P₂ ∧
        (U_s + (s_c * d + P₃)) + ((U_s + Q₃) + z_c * d) = (2 * U_s + Q₃) + (d + 1) * P₃) ∧
       ((U_w + (v_c * d + P₂)) + ((U_w + Q₂) + w_c * d) = (2 * U_w + Q₂) + (d + 1) * P₂ ∧
        (U_s + (z_c * d + P₃)) + ((U_s + Q₃) + s_c * d) = (2 * U_s + Q₃) + (d + 1) * P₃)) ∧
      (((2 * U_w + (2 * w_c * d + P₂)) + (2 * U_w + (2 * v_c * d + P₂)) =
          2 * (2 * U_w + (d + 1) * P₂) ∧
        (2 * U_s + (2 * s_c * d + P₃)) + (2 * U_s + (2 * z_c * d + P₃)) =
          2 * (2 * U_s + (d + 1) * P₃)) ∧
       ((U_w + 2 * (w_c * d)) + (U_w + 2 * (v_c * d)) = 2 * (U_w + d * P₂) ∧
        (U_s + 2 * (s_c * d)) + (U_s + 2 * (z_c * d)) = 2 * (U_s + d * P₃)) ∧
       ((U_w + 2 * (w_c * d + P₂)) + (U_w + 2 * (v_c * d + P₂)) = 2 * (U_w + (d + 2) * P₂) ∧
        (U_s + 2 * (s_c * d + P₃)) + (U_s + 2 * (z_c * d + P₃)) = 2 * (U_s + (d + 2) * P₃))) := by
    intro U_w U_s
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · calc (U_w + w_c * d) + (U_w + v_c * d) = 2 * U_w + (w_c * d + v_c * d) := by ring
        _ = 2 * U_w + d * P₂ := by rw [h_opp_w_w]
    · calc (U_s + s_c * d) + (U_s + z_c * d) = 2 * U_s + (s_c * d + z_c * d) := by ring
        _ = 2 * U_s + d * P₃ := by rw [h_opp_w_s]
    · calc (U_w + (w_c * d + P₂)) + (U_w + (v_c * d + P₂)) = 2 * U_w + (w_c * d + v_c * d) + 2 * P₂ := by ring
        _ = 2 * U_w + d * P₂ + 2 * P₂ := by rw [h_opp_w_w]
        _ = 2 * U_w + (d + 2) * P₂ := by ring
    · calc (U_s + (s_c * d + P₃)) + (U_s + (z_c * d + P₃)) = 2 * U_s + (s_c * d + z_c * d) + 2 * P₃ := by ring
        _ = 2 * U_s + d * P₃ + 2 * P₃ := by rw [h_opp_w_s]
        _ = 2 * U_s + (d + 2) * P₃ := by ring
    · calc (U_w + (w_c * d + P₂)) + ((U_w + Q₂) + v_c * d) = (2 * U_w + Q₂) + (w_c * d + v_c * d) + P₂ := by ring
        _ = (2 * U_w + Q₂) + d * P₂ + P₂ := by rw [h_opp_w_w]
        _ = (2 * U_w + Q₂) + (d + 1) * P₂ := by ring
    · calc (U_s + (s_c * d + P₃)) + ((U_s + Q₃) + z_c * d) = (2 * U_s + Q₃) + (s_c * d + z_c * d) + P₃ := by ring
        _ = (2 * U_s + Q₃) + d * P₃ + P₃ := by rw [h_opp_w_s]
        _ = (2 * U_s + Q₃) + (d + 1) * P₃ := by ring
    · calc (U_w + (v_c * d + P₂)) + ((U_w + Q₂) + w_c * d) = (2 * U_w + Q₂) + (w_c * d + v_c * d) + P₂ := by ring
        _ = (2 * U_w + Q₂) + d * P₂ + P₂ := by rw [h_opp_w_w]
        _ = (2 * U_w + Q₂) + (d + 1) * P₂ := by ring
    · calc (U_s + (z_c * d + P₃)) + ((U_s + Q₃) + s_c * d) = (2 * U_s + Q₃) + (s_c * d + z_c * d) + P₃ := by ring
        _ = (2 * U_s + Q₃) + d * P₃ + P₃ := by rw [h_opp_w_s]
        _ = (2 * U_s + Q₃) + (d + 1) * P₃ := by ring
    · calc (2 * U_w + (2 * w_c * d + P₂)) + (2 * U_w + (2 * v_c * d + P₂))
          = 4 * U_w + 2 * (w_c * d + v_c * d) + 2 * P₂ := by ring
        _ = 4 * U_w + 2 * (d * P₂) + 2 * P₂ := by rw [h_opp_w_w]
        _ = 2 * (2 * U_w + (d + 1) * P₂) := by ring
    · calc (2 * U_s + (2 * s_c * d + P₃)) + (2 * U_s + (2 * z_c * d + P₃))
          = 4 * U_s + 2 * (s_c * d + z_c * d) + 2 * P₃ := by ring
        _ = 4 * U_s + 2 * (d * P₃) + 2 * P₃ := by rw [h_opp_w_s]
        _ = 2 * (2 * U_s + (d + 1) * P₃) := by ring
    · calc (U_w + 2 * (w_c * d)) + (U_w + 2 * (v_c * d)) = 2 * U_w + 2 * (w_c * d + v_c * d) := by ring
        _ = 2 * U_w + 2 * (d * P₂) := by rw [h_opp_w_w]
        _ = 2 * (U_w + d * P₂) := by ring
    · calc (U_s + 2 * (s_c * d)) + (U_s + 2 * (z_c * d)) = 2 * U_s + 2 * (s_c * d + z_c * d) := by ring
        _ = 2 * U_s + 2 * (d * P₃) := by rw [h_opp_w_s]
        _ = 2 * (U_s + d * P₃) := by ring
    · calc (U_w + 2 * (w_c * d + P₂)) + (U_w + 2 * (v_c * d + P₂))
          = 2 * U_w + 2 * (w_c * d + v_c * d) + 4 * P₂ := by ring
        _ = 2 * U_w + 2 * (d * P₂) + 4 * P₂ := by rw [h_opp_w_w]
        _ = 2 * (U_w + (d + 2) * P₂) := by ring
    · calc (U_s + 2 * (s_c * d + P₃)) + (U_s + 2 * (z_c * d + P₃))
          = 2 * U_s + 2 * (s_c * d + z_c * d) + 4 * P₃ := by ring
        _ = 2 * U_s + 2 * (d * P₃) + 4 * P₃ := by rw [h_opp_w_s]
        _ = 2 * (U_s + (d + 2) * P₃) := by ring
  have h_univ_W : ∀ W_w W_s : ℕ,
      (((w_a * b + W_w) + (wbar_a * b + W_w) = b * Q₂ + 2 * W_w ∧
        (s_a * b + W_s) + (sbar_a * b + W_s) = b * Q₃ + 2 * W_s) ∧
       (((w_a * b + Q₂) + W_w) + ((wbar_a * b + Q₂) + W_w) = (b + 2) * Q₂ + 2 * W_w ∧
        ((s_a * b + Q₃) + W_s) + ((sbar_a * b + Q₃) + W_s) = (b + 2) * Q₃ + 2 * W_s) ∧
       ((w_a * b + (W_w + P₂)) + ((wbar_a * b + Q₂) + W_w) = (b + 1) * Q₂ + (2 * W_w + P₂) ∧
        (s_a * b + (W_s + P₃)) + ((sbar_a * b + Q₃) + W_s) = (b + 1) * Q₃ + (2 * W_s + P₃)) ∧
       ((wbar_a * b + (W_w + P₂)) + ((w_a * b + Q₂) + W_w) = (b + 1) * Q₂ + (2 * W_w + P₂) ∧
        (sbar_a * b + (W_s + P₃)) + ((s_a * b + Q₃) + W_s) = (b + 1) * Q₃ + (2 * W_s + P₃))) ∧
      ((((2 * w_a * b + Q₂) + 2 * W_w) + ((2 * wbar_a * b + Q₂) + 2 * W_w) =
          2 * ((b + 1) * Q₂ + 2 * W_w) ∧
        ((2 * s_a * b + Q₃) + 2 * W_s) + ((2 * sbar_a * b + Q₃) + 2 * W_s) =
          2 * ((b + 1) * Q₃ + 2 * W_s)) ∧
       ((2 * (w_a * b) + W_w) + (2 * (wbar_a * b) + W_w) = 2 * (b * Q₂ + W_w) ∧
        (2 * (s_a * b) + W_s) + (2 * (sbar_a * b) + W_s) = 2 * (b * Q₃ + W_s)) ∧
       ((2 * (w_a * b + Q₂) + W_w) + (2 * (wbar_a * b + Q₂) + W_w) = 2 * ((b + 2) * Q₂ + W_w) ∧
        (2 * (s_a * b + Q₃) + W_s) + (2 * (sbar_a * b + Q₃) + W_s) = 2 * ((b + 2) * Q₃ + W_s))) := by
    intro W_w W_s
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · calc (w_a * b + W_w) + (wbar_a * b + W_w) = (w_a * b + wbar_a * b) + 2 * W_w := by ring
        _ = b * Q₂ + 2 * W_w := by rw [h_opp_u_w]
    · calc (s_a * b + W_s) + (sbar_a * b + W_s) = (s_a * b + sbar_a * b) + 2 * W_s := by ring
        _ = b * Q₃ + 2 * W_s := by rw [h_opp_u_s]
    · calc ((w_a * b + Q₂) + W_w) + ((wbar_a * b + Q₂) + W_w)
          = (w_a * b + wbar_a * b) + 2 * Q₂ + 2 * W_w := by ring
        _ = b * Q₂ + 2 * Q₂ + 2 * W_w := by rw [h_opp_u_w]
        _ = (b + 2) * Q₂ + 2 * W_w := by ring
    · calc ((s_a * b + Q₃) + W_s) + ((sbar_a * b + Q₃) + W_s)
          = (s_a * b + sbar_a * b) + 2 * Q₃ + 2 * W_s := by ring
        _ = b * Q₃ + 2 * Q₃ + 2 * W_s := by rw [h_opp_u_s]
        _ = (b + 2) * Q₃ + 2 * W_s := by ring
    · calc (w_a * b + (W_w + P₂)) + ((wbar_a * b + Q₂) + W_w)
          = (w_a * b + wbar_a * b) + Q₂ + (2 * W_w + P₂) := by ring
        _ = b * Q₂ + Q₂ + (2 * W_w + P₂) := by rw [h_opp_u_w]
        _ = (b + 1) * Q₂ + (2 * W_w + P₂) := by ring
    · calc (s_a * b + (W_s + P₃)) + ((sbar_a * b + Q₃) + W_s)
          = (s_a * b + sbar_a * b) + Q₃ + (2 * W_s + P₃) := by ring
        _ = b * Q₃ + Q₃ + (2 * W_s + P₃) := by rw [h_opp_u_s]
        _ = (b + 1) * Q₃ + (2 * W_s + P₃) := by ring
    · calc (wbar_a * b + (W_w + P₂)) + ((w_a * b + Q₂) + W_w)
          = (w_a * b + wbar_a * b) + Q₂ + (2 * W_w + P₂) := by ring
        _ = b * Q₂ + Q₂ + (2 * W_w + P₂) := by rw [h_opp_u_w]
        _ = (b + 1) * Q₂ + (2 * W_w + P₂) := by ring
    · calc (sbar_a * b + (W_s + P₃)) + ((s_a * b + Q₃) + W_s)
          = (s_a * b + sbar_a * b) + Q₃ + (2 * W_s + P₃) := by ring
        _ = b * Q₃ + Q₃ + (2 * W_s + P₃) := by rw [h_opp_u_s]
        _ = (b + 1) * Q₃ + (2 * W_s + P₃) := by ring
    · calc ((2 * w_a * b + Q₂) + 2 * W_w) + ((2 * wbar_a * b + Q₂) + 2 * W_w)
          = 2 * (w_a * b + wbar_a * b) + 2 * Q₂ + 4 * W_w := by ring
        _ = 2 * (b * Q₂) + 2 * Q₂ + 4 * W_w := by rw [h_opp_u_w]
        _ = 2 * ((b + 1) * Q₂ + 2 * W_w) := by ring
    · calc ((2 * s_a * b + Q₃) + 2 * W_s) + ((2 * sbar_a * b + Q₃) + 2 * W_s)
          = 2 * (s_a * b + sbar_a * b) + 2 * Q₃ + 4 * W_s := by ring
        _ = 2 * (b * Q₃) + 2 * Q₃ + 4 * W_s := by rw [h_opp_u_s]
        _ = 2 * ((b + 1) * Q₃ + 2 * W_s) := by ring
    · calc (2 * (w_a * b) + W_w) + (2 * (wbar_a * b) + W_w)
          = 2 * (w_a * b + wbar_a * b) + 2 * W_w := by ring
        _ = 2 * (b * Q₂) + 2 * W_w := by rw [h_opp_u_w]
        _ = 2 * (b * Q₂ + W_w) := by ring
    · calc (2 * (s_a * b) + W_s) + (2 * (sbar_a * b) + W_s)
          = 2 * (s_a * b + sbar_a * b) + 2 * W_s := by ring
        _ = 2 * (b * Q₃) + 2 * W_s := by rw [h_opp_u_s]
        _ = 2 * (b * Q₃ + W_s) := by ring
    · calc (2 * (w_a * b + Q₂) + W_w) + (2 * (wbar_a * b + Q₂) + W_w)
          = 2 * (w_a * b + wbar_a * b) + 4 * Q₂ + 2 * W_w := by ring
        _ = 2 * (b * Q₂) + 4 * Q₂ + 2 * W_w := by rw [h_opp_u_w]
        _ = 2 * ((b + 2) * Q₂ + W_w) := by ring
    · calc (2 * (s_a * b + Q₃) + W_s) + (2 * (sbar_a * b + Q₃) + W_s)
          = 2 * (s_a * b + sbar_a * b) + 4 * Q₃ + 2 * W_s := by ring
        _ = 2 * (b * Q₃) + 4 * Q₃ + 2 * W_s := by rw [h_opp_u_s]
        _ = 2 * ((b + 2) * Q₃ + W_s) := by ring
  -- 2. Universal convergent-multiple shift GCD absorption laws
  have h_299 := three_layer_inter_layer_summand_to_sum_gcd_absorption_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_abs_11 := h_299.1.1.1
  have h_abs_21 := h_299.1.1.2.1
  have h_abs_12 := h_299.1.1.2.2
  have h_odd_d_02_1 := h_299.1.2.1.2.1.1.1
  have h_odd_d_20_1 := h_299.1.2.1.2.1.2.1
  have h_odd_d_02_2 := h_299.1.2.1.2.2.1.1
  have h_odd_d_20_2 := h_299.1.2.1.2.2.2.1
  have h_odd_d_12_1 := h_299.1.2.2.1.1.1
  have h_odd_d_21_1 := h_299.1.2.2.1.2.1
  have h_odd_d_12_2 := h_299.1.2.2.2.1.1
  have h_odd_d_21_2 := h_299.1.2.2.2.2.1
  have h_odd_a_02_1 := h_299.2.1.2.1.1.1
  have h_odd_a_20_1 := h_299.2.1.2.1.2.1
  have h_odd_a_02_2 := h_299.2.1.2.2.1.1
  have h_odd_a_20_2 := h_299.2.1.2.2.2.1
  have h_odd_a_12_1 := h_299.2.2.1.1.1
  have h_odd_a_21_1 := h_299.2.2.1.2.1
  have h_odd_a_12_2 := h_299.2.2.2.1.1
  have h_odd_a_21_2 := h_299.2.2.2.2.1
  clear h_299
  have h_gcd_P : Nat.gcd P₂ P₃ = 1 := by
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h1 : Nat.gcd P₂ P₃ ∣ P₃ * Q₂ := dvd_mul_of_dvd_left (Nat.gcd_dvd_right P₂ P₃) Q₂
    have h2 : Nat.gcd P₂ P₃ ∣ Q₃ * P₂ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left P₂ P₃) Q₃
    exact (Nat.dvd_add_right h2).mp (h_det3 ▸ h1)
  have h_gcd_Q : Nat.gcd Q₂ Q₃ = 1 := by
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h1 : Nat.gcd Q₂ Q₃ ∣ P₃ * Q₂ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left Q₂ Q₃) P₃
    have h2 : Nat.gcd Q₂ Q₃ ∣ Q₃ * P₂ := dvd_mul_of_dvd_left (Nat.gcd_dvd_right Q₂ Q₃) P₂
    exact (Nat.dvd_add_right h2).mp (h_det3 ▸ h1)
  have h_part2 : ∀ U_w U_s K : ℕ,
      (Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (U_w + K * P₂) (U_s + K * P₃)) =
         Nat.gcd (Nat.gcd U_w U_s) K ∧
       Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (K * Q₂ + U_w) (K * Q₃ + U_s)) =
         Nat.gcd (Nat.gcd U_w U_s) K) ∧
      (Nat.Coprime 2 K →
       Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (2 * U_w + K * P₂) (2 * U_s + K * P₃)) =
         Nat.gcd (Nat.gcd U_w U_s) K ∧
       Nat.gcd (Nat.gcd U_w U_s) (Nat.gcd (K * Q₂ + 2 * U_w) (K * Q₃ + 2 * U_s)) =
         Nat.gcd (Nat.gcd U_w U_s) K) := by
    intro U_w U_s K
    refine ⟨⟨?_, ?_⟩, fun hcop => ⟨?_, ?_⟩⟩
    · rw [(h_abs_11 U_w U_s (K * P₂) (K * P₃)).1, Nat.gcd_mul_left, h_gcd_P, mul_one]
    · rw [(h_abs_11 (K * Q₂) (K * Q₃) U_w U_s).2, Nat.gcd_mul_left, h_gcd_Q, mul_one, Nat.gcd_comm]
    · have hcopP : Nat.Coprime 2 (Nat.gcd (K * P₂) (K * P₃)) := by
        rw [Nat.gcd_mul_left, h_gcd_P, mul_one]; exact hcop
      rw [(h_abs_21 U_w U_s (K * P₂) (K * P₃) hcopP).2.1, Nat.gcd_mul_left, h_gcd_P, mul_one]
    · have hcopQ : Nat.Coprime 2 (Nat.gcd (K * Q₂) (K * Q₃)) := by
        rw [Nat.gcd_mul_left, h_gcd_Q, mul_one]; exact hcop
      rw [(h_abs_12 (K * Q₂) (K * Q₃) U_w U_s hcopQ).2.2, Nat.gcd_mul_left, h_gcd_Q, mul_one, Nat.gcd_comm]
  -- 3. All 16 shared-summand joint GCD conservation laws with automatic cancellation of 2
  have h_jg_shared_U : ∀ u_w u_s : ℕ,
      Nat.Coprime 2 (Nat.gcd (2 * (u_w * b) + (2 * w_c * d + P₂)) (2 * (u_s * b) + (2 * s_c * d + P₃))) →
      Nat.Coprime 2 (Nat.gcd (2 * (u_w * b + Q₂) + (2 * w_c * d + P₂)) (2 * (u_s * b + Q₃) + (2 * s_c * d + P₃))) →
      Nat.Coprime 2 (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (w_c * d)) ((2 * u_s * b + Q₃) + 2 * (s_c * d))) →
      Nat.Coprime 2 (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * u_s * b + Q₃) + 2 * (s_c * d + P₃))) →
      Nat.gcd (Nat.gcd (2 * (u_w * b) + (2 * w_c * d + P₂)) (2 * (u_s * b) + (2 * s_c * d + P₃)))
        (Nat.gcd (2 * (u_w * b) + (2 * v_c * d + P₂)) (2 * (u_s * b) + (2 * z_c * d + P₃))) =
        Nat.gcd (Nat.gcd (2 * (u_w * b) + (2 * w_c * d + P₂)) (2 * (u_s * b) + (2 * s_c * d + P₃)))
          (Nat.gcd (2 * (u_w * b) + (d + 1) * P₂) (2 * (u_s * b) + (d + 1) * P₃)) ∧
      Nat.gcd (Nat.gcd (2 * (u_w * b + Q₂) + (2 * w_c * d + P₂)) (2 * (u_s * b + Q₃) + (2 * s_c * d + P₃)))
        (Nat.gcd (2 * (u_w * b + Q₂) + (2 * v_c * d + P₂)) (2 * (u_s * b + Q₃) + (2 * z_c * d + P₃))) =
        Nat.gcd (Nat.gcd (2 * (u_w * b + Q₂) + (2 * w_c * d + P₂)) (2 * (u_s * b + Q₃) + (2 * s_c * d + P₃)))
          (Nat.gcd (2 * (u_w * b + Q₂) + (d + 1) * P₂) (2 * (u_s * b + Q₃) + (d + 1) * P₃)) ∧
      Nat.gcd (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (w_c * d)) ((2 * u_s * b + Q₃) + 2 * (s_c * d)))
        (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (v_c * d)) ((2 * u_s * b + Q₃) + 2 * (z_c * d))) =
        Nat.gcd (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (w_c * d)) ((2 * u_s * b + Q₃) + 2 * (s_c * d)))
          (Nat.gcd ((2 * u_w * b + Q₂) + d * P₂) ((2 * u_s * b + Q₃) + d * P₃)) ∧
      Nat.gcd (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * u_s * b + Q₃) + 2 * (s_c * d + P₃)))
        (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * u_s * b + Q₃) + 2 * (z_c * d + P₃))) =
        Nat.gcd (Nat.gcd ((2 * u_w * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * u_s * b + Q₃) + 2 * (s_c * d + P₃)))
          (Nat.gcd ((2 * u_w * b + Q₂) + (d + 2) * P₂) ((2 * u_s * b + Q₃) + (d + 2) * P₃)) := by
    intro u_w u_s hcop02 hcop12 hcop20 hcop21
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← (h_abs_11 (2 * (u_w * b) + (2 * w_c * d + P₂)) (2 * (u_s * b) + (2 * s_c * d + P₃))
            (2 * (u_w * b) + (2 * v_c * d + P₂)) (2 * (u_s * b) + (2 * z_c * d + P₃))).1,
          (h_univ_U (u_w * b) (u_s * b)).2.1.1, (h_univ_U (u_w * b) (u_s * b)).2.1.2,
          Nat.gcd_mul_left, Nat.gcd_comm,
          hcop02.gcd_mul_left_cancel
            (Nat.gcd (2 * (u_w * b) + (d + 1) * P₂) (2 * (u_s * b) + (d + 1) * P₃)),
          Nat.gcd_comm]
    · rw [← (h_abs_11 (2 * (u_w * b + Q₂) + (2 * w_c * d + P₂)) (2 * (u_s * b + Q₃) + (2 * s_c * d + P₃))
            (2 * (u_w * b + Q₂) + (2 * v_c * d + P₂)) (2 * (u_s * b + Q₃) + (2 * z_c * d + P₃))).1,
          (h_univ_U (u_w * b + Q₂) (u_s * b + Q₃)).2.1.1, (h_univ_U (u_w * b + Q₂) (u_s * b + Q₃)).2.1.2,
          Nat.gcd_mul_left, Nat.gcd_comm,
          hcop12.gcd_mul_left_cancel
            (Nat.gcd (2 * (u_w * b + Q₂) + (d + 1) * P₂) (2 * (u_s * b + Q₃) + (d + 1) * P₃)),
          Nat.gcd_comm]
    · rw [← (h_abs_11 ((2 * u_w * b + Q₂) + 2 * (w_c * d)) ((2 * u_s * b + Q₃) + 2 * (s_c * d))
            ((2 * u_w * b + Q₂) + 2 * (v_c * d)) ((2 * u_s * b + Q₃) + 2 * (z_c * d))).1,
          (h_univ_U (2 * u_w * b + Q₂) (2 * u_s * b + Q₃)).2.2.1.1,
          (h_univ_U (2 * u_w * b + Q₂) (2 * u_s * b + Q₃)).2.2.1.2,
          Nat.gcd_mul_left, Nat.gcd_comm,
          hcop20.gcd_mul_left_cancel
            (Nat.gcd ((2 * u_w * b + Q₂) + d * P₂) ((2 * u_s * b + Q₃) + d * P₃)),
          Nat.gcd_comm]
    · rw [← (h_abs_11 ((2 * u_w * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * u_s * b + Q₃) + 2 * (s_c * d + P₃))
            ((2 * u_w * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * u_s * b + Q₃) + 2 * (z_c * d + P₃))).1,
          (h_univ_U (2 * u_w * b + Q₂) (2 * u_s * b + Q₃)).2.2.2.1,
          (h_univ_U (2 * u_w * b + Q₂) (2 * u_s * b + Q₃)).2.2.2.2,
          Nat.gcd_mul_left, Nat.gcd_comm,
          hcop21.gcd_mul_left_cancel
            (Nat.gcd ((2 * u_w * b + Q₂) + (d + 2) * P₂) ((2 * u_s * b + Q₃) + (d + 2) * P₃)),
          Nat.gcd_comm]
  have h_jg_shared_W : ∀ w_w w_s : ℕ,
      Nat.Coprime 2 (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_w * d)) ((2 * s_a * b + Q₃) + 2 * (w_s * d))) →
      Nat.Coprime 2 (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_w * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (w_s * d + P₃))) →
      Nat.Coprime 2 (Nat.gcd (2 * (w_a * b) + (2 * w_w * d + P₂)) (2 * (s_a * b) + (2 * w_s * d + P₃))) →
      Nat.Coprime 2 (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_w * d + P₂)) (2 * (s_a * b + Q₃) + (2 * w_s * d + P₃))) →
      Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_w * d)) ((2 * s_a * b + Q₃) + 2 * (w_s * d)))
        (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_w * d)) ((2 * sbar_a * b + Q₃) + 2 * (w_s * d))) =
        Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_w * d)) ((2 * s_a * b + Q₃) + 2 * (w_s * d)))
          (Nat.gcd ((b + 1) * Q₂ + 2 * (w_w * d)) ((b + 1) * Q₃ + 2 * (w_s * d))) ∧
      Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_w * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (w_s * d + P₃)))
        (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_w * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (w_s * d + P₃))) =
        Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_w * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (w_s * d + P₃)))
          (Nat.gcd ((b + 1) * Q₂ + 2 * (w_w * d + P₂)) ((b + 1) * Q₃ + 2 * (w_s * d + P₃))) ∧
      Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_w * d + P₂)) (2 * (s_a * b) + (2 * w_s * d + P₃)))
        (Nat.gcd (2 * (wbar_a * b) + (2 * w_w * d + P₂)) (2 * (sbar_a * b) + (2 * w_s * d + P₃))) =
        Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_w * d + P₂)) (2 * (s_a * b) + (2 * w_s * d + P₃)))
          (Nat.gcd (b * Q₂ + (2 * w_w * d + P₂)) (b * Q₃ + (2 * w_s * d + P₃))) ∧
      Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_w * d + P₂)) (2 * (s_a * b + Q₃) + (2 * w_s * d + P₃)))
        (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_w * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * w_s * d + P₃))) =
        Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_w * d + P₂)) (2 * (s_a * b + Q₃) + (2 * w_s * d + P₃)))
          (Nat.gcd ((b + 2) * Q₂ + (2 * w_w * d + P₂)) ((b + 2) * Q₃ + (2 * w_s * d + P₃))) := by
    intro w_w w_s hcop20 hcop21 hcop02 hcop12
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← (h_abs_11 ((2 * w_a * b + Q₂) + 2 * (w_w * d)) ((2 * s_a * b + Q₃) + 2 * (w_s * d))
            ((2 * wbar_a * b + Q₂) + 2 * (w_w * d)) ((2 * sbar_a * b + Q₃) + 2 * (w_s * d))).1,
          (h_univ_W (w_w * d) (w_s * d)).2.1.1, (h_univ_W (w_w * d) (w_s * d)).2.1.2,
          Nat.gcd_mul_left, Nat.gcd_comm,
          hcop20.gcd_mul_left_cancel
            (Nat.gcd ((b + 1) * Q₂ + 2 * (w_w * d)) ((b + 1) * Q₃ + 2 * (w_s * d))),
          Nat.gcd_comm]
    · rw [← (h_abs_11 ((2 * w_a * b + Q₂) + 2 * (w_w * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (w_s * d + P₃))
            ((2 * wbar_a * b + Q₂) + 2 * (w_w * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (w_s * d + P₃))).1,
          (h_univ_W (w_w * d + P₂) (w_s * d + P₃)).2.1.1, (h_univ_W (w_w * d + P₂) (w_s * d + P₃)).2.1.2,
          Nat.gcd_mul_left, Nat.gcd_comm,
          hcop21.gcd_mul_left_cancel
            (Nat.gcd ((b + 1) * Q₂ + 2 * (w_w * d + P₂)) ((b + 1) * Q₃ + 2 * (w_s * d + P₃))),
          Nat.gcd_comm]
    · rw [← (h_abs_11 (2 * (w_a * b) + (2 * w_w * d + P₂)) (2 * (s_a * b) + (2 * w_s * d + P₃))
            (2 * (wbar_a * b) + (2 * w_w * d + P₂)) (2 * (sbar_a * b) + (2 * w_s * d + P₃))).1,
          (h_univ_W (2 * w_w * d + P₂) (2 * w_s * d + P₃)).2.2.1.1,
          (h_univ_W (2 * w_w * d + P₂) (2 * w_s * d + P₃)).2.2.1.2,
          Nat.gcd_mul_left, Nat.gcd_comm,
          hcop02.gcd_mul_left_cancel
            (Nat.gcd (b * Q₂ + (2 * w_w * d + P₂)) (b * Q₃ + (2 * w_s * d + P₃))),
          Nat.gcd_comm]
    · rw [← (h_abs_11 (2 * (w_a * b + Q₂) + (2 * w_w * d + P₂)) (2 * (s_a * b + Q₃) + (2 * w_s * d + P₃))
            (2 * (wbar_a * b + Q₂) + (2 * w_w * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * w_s * d + P₃))).1,
          (h_univ_W (2 * w_w * d + P₂) (2 * w_s * d + P₃)).2.2.2.1,
          (h_univ_W (2 * w_w * d + P₂) (2 * w_s * d + P₃)).2.2.2.2,
          Nat.gcd_mul_left, Nat.gcd_comm,
          hcop12.gcd_mul_left_cancel
            (Nat.gcd ((b + 2) * Q₂ + (2 * w_w * d + P₂)) ((b + 2) * Q₃ + (2 * w_s * d + P₃))),
          Nat.gcd_comm]
  exact ⟨⟨h_univ_U, h_univ_W⟩, h_part2,
         ⟨⟨h_jg_shared_U w_a s_a h_odd_d_02_1 h_odd_d_12_1 h_odd_d_20_1 h_odd_d_21_1,
           h_jg_shared_U wbar_a sbar_a h_odd_a_02_2 h_odd_a_12_2 h_odd_a_20_2 h_odd_a_21_2⟩,
          ⟨h_jg_shared_W w_c s_c h_odd_d_20_1 h_odd_d_21_1 h_odd_d_02_1 h_odd_d_12_1,
           h_jg_shared_W v_c z_c h_odd_a_20_1 h_odd_a_21_1 h_odd_a_02_1 h_odd_a_12_1⟩⟩⟩

/-- **Three-Layer Convergent-Shifted Cofactor GCDs and Cross-Determinants (Theorem 305)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`,
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Universal `SL₂(ℤ)` Linear-System Coordinate GCD and Cross-Determinant Principles**:
   - Whenever `X + A * Q₂ = B * P₂` and `Y + A * Q₃ = B * P₃`, we have `P₃ * X + A = P₂ * Y`, `Q₃ * X + B = Q₂ * Y`, and `gcd(X, Y) = gcd(A, B)`,
   - Whenever `X + A * P₂ = B * Q₂` and `Y + A * P₃ = B * Q₃`, we have `P₂ * Y + B = P₃ * X`, `Q₂ * Y + A = Q₃ * X`, and `gcd(X, Y) = gcd(A, B)`.
2. **Exact Coordinate GCDs and Cross-Determinants of `(P₂, P₃)`-Shifted Cofactor Vectors (for all `K : ℕ`)**:
   - `gcd(U₁⁰ + K * (P₂, P₃)) = gcd(b * q_a, p + K)`, `gcd(U₁° + K * (P₂, P₃)) = gcd(b * q_a - 1, p + K)`, and `gcd(U₁ + K * (P₂, P₃)) = gcd(2 * b * q_a - 1, 2 * p + K)`,
   - `gcd(2 * U₁⁰ + K * (P₂, P₃)) = gcd(2 * b * q_a, 2 * p + K)` and `gcd(2 * U₁° + K * (P₂, P₃)) = gcd(2 * (b * q_a - 1), 2 * p + K)`,
   - `gcd(W₁⁰ + K * (P₂, P₃)) = gcd(q, d * p_c + K)`, `gcd(W₁° + K * (P₂, P₃)) = gcd(q, d * p_c + 1 + K)`, and `gcd(W₁ + K * (P₂, P₃)) = gcd(2 * q, 2 * d * p_c + 1 + K)`.
3. **Exact Coordinate GCDs and Cross-Determinants of `(Q₂, Q₃)`-Shifted Cofactor Vectors (for all `K : ℕ`)**:
   - `gcd(K * (Q₂, Q₃) + W₂⁰) = gcd(d * k_c, q + K)` and `gcd(K * (Q₂, Q₃) + 2 * W₂⁰) = gcd(2 * d * k_c, 2 * q + K)`,
   - `gcd(K * (Q₂, Q₃) + U₂⁰) = gcd(p, b * (q_a + 1) + K)`, `gcd(K * (Q₂, Q₃) + U₂°) = gcd(p, b * (q_a + 1) + 1 + K)`, and `gcd(K * (Q₂, Q₃) + U₂) = gcd(2 * p, 2 * b * (q_a + 1) + 1 + K)`. -/
theorem three_layer_convergent_shifted_cofactor_gcds_and_cross_determinants_of_lt_Q₃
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
    -- 1. Universal SL₂(ℤ) linear-system coordinate GCD and cross-determinant principles
    ((∀ X Y A B : ℕ,
        X + A * Q₂ = B * P₂ → Y + A * Q₃ = B * P₃ →
        (P₃ * X + A = P₂ * Y ∧ Q₃ * X + B = Q₂ * Y) ∧ Nat.gcd X Y = Nat.gcd A B) ∧
     (∀ X Y A B : ℕ,
        X + A * P₂ = B * Q₂ → Y + A * P₃ = B * Q₃ →
        (P₂ * Y + B = P₃ * X ∧ Q₂ * Y + A = Q₃ * X) ∧ Nat.gcd X Y = Nat.gcd A B)) ∧
    -- 2. Exact coordinate GCDs of (P₂, P₃)-shifted cofactor vectors (for all K : ℕ)
    (∀ K : ℕ,
       ((Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃) = Nat.gcd (b * q_a) (p + K) ∧
         Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃) =
           Nat.gcd (b * q_a - 1) (p + K) ∧
         Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃) =
           Nat.gcd (2 * b * q_a - 1) (2 * p + K)) ∧
        (Nat.gcd (2 * (w_a * b) + K * P₂) (2 * (s_a * b) + K * P₃) =
           Nat.gcd (2 * b * q_a) (2 * p + K) ∧
         Nat.gcd (2 * (w_a * b + Q₂) + K * P₂) (2 * (s_a * b + Q₃) + K * P₃) =
           Nat.gcd (2 * (b * q_a - 1)) (2 * p + K))) ∧
       (Nat.gcd (w_c * d + K * P₂) (s_c * d + K * P₃) = Nat.gcd q (d * p_c + K) ∧
        Nat.gcd ((w_c * d + P₂) + K * P₂) ((s_c * d + P₃) + K * P₃) =
          Nat.gcd q (d * p_c + 1 + K) ∧
        Nat.gcd ((2 * w_c * d + P₂) + K * P₂) ((2 * s_c * d + P₃) + K * P₃) =
          Nat.gcd (2 * q) (2 * d * p_c + 1 + K))) ∧
    -- 3. Exact coordinate GCDs of (Q₂, Q₃)-shifted cofactor vectors (for all K : ℕ)
    (∀ K : ℕ,
       (Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d) = Nat.gcd (d * k_c) (q + K) ∧
        Nat.gcd (K * Q₂ + 2 * (v_c * d)) (K * Q₃ + 2 * (z_c * d)) =
          Nat.gcd (2 * d * k_c) (2 * q + K)) ∧
       (Nat.gcd (K * Q₂ + wbar_a * b) (K * Q₃ + sbar_a * b) =
          Nat.gcd p (b * (q_a + 1) + K) ∧
        Nat.gcd (K * Q₂ + (wbar_a * b + Q₂)) (K * Q₃ + (sbar_a * b + Q₃)) =
          Nat.gcd p (b * (q_a + 1) + 1 + K) ∧
        Nat.gcd (K * Q₂ + (2 * wbar_a * b + Q₂)) (K * Q₃ + (2 * sbar_a * b + Q₃)) =
          Nat.gcd (2 * p) (2 * b * (q_a + 1) + 1 + K))) := by
  intro q q_a w_a s_a wbar_a sbar_a k_c p_c v_c z_c w_c s_c hq_fac
  -- 1. Universal SL₂(ℤ) linear-system coordinate GCD and cross-determinant principles
  have h_coord_gcd_P : ∀ X Y A B : ℕ,
      X + A * Q₂ = B * P₂ → Y + A * Q₃ = B * P₃ →
      (P₃ * X + A = P₂ * Y ∧ Q₃ * X + B = Q₂ * Y) ∧ Nat.gcd X Y = Nat.gcd A B := by
    intro X Y A B hX hY
    have h_detP : P₃ * X + A = P₂ * Y := by
      apply Nat.add_right_cancel (m := A * Q₃ * P₂)
      calc (P₃ * X + A) + A * Q₃ * P₂
          = P₃ * X + A * (Q₃ * P₂ + 1) := by ring
        _ = P₃ * X + A * (P₃ * Q₂) := by rw [← h_det3]
        _ = P₃ * (X + A * Q₂) := by ring
        _ = P₃ * (B * P₂) := by rw [hX]
        _ = P₂ * (B * P₃) := by ring
        _ = P₂ * (Y + A * Q₃) := by rw [← hY]
        _ = P₂ * Y + A * Q₃ * P₂ := by ring
    have h_detQ : Q₃ * X + B = Q₂ * Y := by
      apply Nat.add_right_cancel (m := A * Q₂ * Q₃ + B * Q₃ * P₂)
      calc (Q₃ * X + B) + (A * Q₂ * Q₃ + B * Q₃ * P₂)
          = Q₃ * (X + A * Q₂) + B * (Q₃ * P₂ + 1) := by ring
        _ = Q₃ * (B * P₂) + B * (P₃ * Q₂) := by rw [hX, ← h_det3]
        _ = Q₂ * (B * P₃) + B * Q₃ * P₂ := by ring
        _ = Q₂ * (Y + A * Q₃) + B * Q₃ * P₂ := by rw [← hY]
        _ = Q₂ * Y + (A * Q₂ * Q₃ + B * Q₃ * P₂) := by ring
    have h_gcd : Nat.gcd X Y = Nat.gcd A B := by
      apply Nat.dvd_antisymm
      · have hX_dvd : Nat.gcd X Y ∣ X := Nat.gcd_dvd_left X Y
        have hY_dvd : Nat.gcd X Y ∣ Y := Nat.gcd_dvd_right X Y
        have hA : Nat.gcd X Y ∣ A :=
          (Nat.dvd_add_right (dvd_mul_of_dvd_right hX_dvd P₃)).mp
            (h_detP.symm ▸ dvd_mul_of_dvd_right hY_dvd P₂)
        have hB : Nat.gcd X Y ∣ B :=
          (Nat.dvd_add_right (dvd_mul_of_dvd_right hX_dvd Q₃)).mp
            (h_detQ.symm ▸ dvd_mul_of_dvd_right hY_dvd Q₂)
        exact Nat.dvd_gcd hA hB
      · have hA_dvd : Nat.gcd A B ∣ A := Nat.gcd_dvd_left A B
        have hB_dvd : Nat.gcd A B ∣ B := Nat.gcd_dvd_right A B
        have hX_dvd : Nat.gcd A B ∣ X :=
          (Nat.dvd_add_left (dvd_mul_of_dvd_left hA_dvd Q₂)).mp
            (hX.symm ▸ dvd_mul_of_dvd_left hB_dvd P₂)
        have hY_dvd : Nat.gcd A B ∣ Y :=
          (Nat.dvd_add_left (dvd_mul_of_dvd_left hA_dvd Q₃)).mp
            (hY.symm ▸ dvd_mul_of_dvd_left hB_dvd P₃)
        exact Nat.dvd_gcd hX_dvd hY_dvd
    exact ⟨⟨h_detP, h_detQ⟩, h_gcd⟩
  have h_coord_gcd_Q : ∀ X Y A B : ℕ,
      X + A * P₂ = B * Q₂ → Y + A * P₃ = B * Q₃ →
      (P₂ * Y + B = P₃ * X ∧ Q₂ * Y + A = Q₃ * X) ∧ Nat.gcd X Y = Nat.gcd A B := by
    intro X Y A B hX hY
    have h_detP : P₂ * Y + B = P₃ * X := by
      apply Nat.add_right_cancel (m := A * P₂ * P₃ + B * Q₃ * P₂)
      calc (P₂ * Y + B) + (A * P₂ * P₃ + B * Q₃ * P₂)
          = P₂ * (Y + A * P₃) + B * (Q₃ * P₂ + 1) := by ring
        _ = P₂ * (B * Q₃) + B * (P₃ * Q₂) := by rw [hY, ← h_det3]
        _ = P₃ * (B * Q₂) + B * Q₃ * P₂ := by ring
        _ = P₃ * (X + A * P₂) + B * Q₃ * P₂ := by rw [← hX]
        _ = P₃ * X + (A * P₂ * P₃ + B * Q₃ * P₂) := by ring
    have h_detQ : Q₂ * Y + A = Q₃ * X := by
      apply Nat.add_right_cancel (m := A * Q₃ * P₂)
      calc (Q₂ * Y + A) + A * Q₃ * P₂
          = Q₂ * Y + A * (Q₃ * P₂ + 1) := by ring
        _ = Q₂ * Y + A * (P₃ * Q₂) := by rw [← h_det3]
        _ = Q₂ * (Y + A * P₃) := by ring
        _ = Q₂ * (B * Q₃) := by rw [hY]
        _ = Q₃ * (B * Q₂) := by ring
        _ = Q₃ * (X + A * P₂) := by rw [← hX]
        _ = Q₃ * X + A * Q₃ * P₂ := by ring
    have h_gcd : Nat.gcd X Y = Nat.gcd A B := by
      apply Nat.dvd_antisymm
      · have hX_dvd : Nat.gcd X Y ∣ X := Nat.gcd_dvd_left X Y
        have hY_dvd : Nat.gcd X Y ∣ Y := Nat.gcd_dvd_right X Y
        have hB : Nat.gcd X Y ∣ B :=
          (Nat.dvd_add_right (dvd_mul_of_dvd_right hY_dvd P₂)).mp
            (h_detP.symm ▸ dvd_mul_of_dvd_right hX_dvd P₃)
        have hA : Nat.gcd X Y ∣ A :=
          (Nat.dvd_add_right (dvd_mul_of_dvd_right hY_dvd Q₂)).mp
            (h_detQ.symm ▸ dvd_mul_of_dvd_right hX_dvd Q₃)
        exact Nat.dvd_gcd hA hB
      · have hA_dvd : Nat.gcd A B ∣ A := Nat.gcd_dvd_left A B
        have hB_dvd : Nat.gcd A B ∣ B := Nat.gcd_dvd_right A B
        have hX_dvd : Nat.gcd A B ∣ X :=
          (Nat.dvd_add_left (dvd_mul_of_dvd_left hA_dvd P₂)).mp
            (hX.symm ▸ dvd_mul_of_dvd_left hB_dvd Q₂)
        have hY_dvd : Nat.gcd A B ∣ Y :=
          (Nat.dvd_add_left (dvd_mul_of_dvd_left hA_dvd P₃)).mp
            (hY.symm ▸ dvd_mul_of_dvd_left hB_dvd Q₃)
        exact Nat.dvd_gcd hX_dvd hY_dvd
    exact ⟨⟨h_detP, h_detQ⟩, h_gcd⟩
  -- Extract base unimodular inversion equations from Theorems 277, 280, 283
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_inv1 : (2 * w_a * b + Q₂) + (2 * b * q_a - 1) * Q₂ = 2 * p * P₂ := h_277.1.1.2.2.1
  have h_u1_inv2 : (2 * s_a * b + Q₃) + (2 * b * q_a - 1) * Q₃ = 2 * p * P₃ := h_277.1.1.2.2.2
  have h_u2_inv1 : (2 * wbar_a * b + Q₂) + 2 * p * P₂ = (2 * b * (q_a + 1) + 1) * Q₂ := h_277.1.2.1.1
  have h_u2_inv2 : (2 * sbar_a * b + Q₃) + 2 * p * P₃ = (2 * b * (q_a + 1) + 1) * Q₃ := h_277.1.2.1.2
  have h_w1_inv1 : (2 * w_c * d + P₂) + 2 * q * Q₂ = (2 * d * p_c + 1) * P₂ := h_277.1.2.2.1.1
  have h_w1_inv2 : (2 * s_c * d + P₃) + 2 * q * Q₃ = (2 * d * p_c + 1) * P₃ := h_277.1.2.2.1.2
  clear h_277
  have h_280 := single_shifted_cofactor_vectors_unimodular_inversion_and_inter_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1o_inv1 : (w_a * b + Q₂) + (b * q_a - 1) * Q₂ = p * P₂ := h_280.1.1.1.1
  have h_u1o_inv2 : (s_a * b + Q₃) + (b * q_a - 1) * Q₃ = p * P₃ := h_280.1.1.1.2
  have h_u2o_inv1 : (wbar_a * b + Q₂) + p * P₂ = (b * (q_a + 1) + 1) * Q₂ := h_280.1.1.2.1
  have h_u2o_inv2 : (sbar_a * b + Q₃) + p * P₃ = (b * (q_a + 1) + 1) * Q₃ := h_280.1.1.2.2
  have h_w1o_inv1 : (w_c * d + P₂) + q * Q₂ = (d * p_c + 1) * P₂ := h_280.1.2.1.1
  have h_w1o_inv2 : (s_c * d + P₃) + q * Q₃ = (d * p_c + 1) * P₃ := h_280.1.2.1.2
  clear h_280
  have h_283 := unshifted_cofactor_vectors_unimodular_inversion_and_three_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1z_inv1 : w_a * b + b * q_a * Q₂ = p * P₂ := h_283.1.1.1.1
  have h_u1z_inv2 : s_a * b + b * q_a * Q₃ = p * P₃ := h_283.1.1.1.2
  have h_u2z_inv1 : wbar_a * b + p * P₂ = b * (q_a + 1) * Q₂ := h_283.1.1.2.1
  have h_u2z_inv2 : sbar_a * b + p * P₃ = b * (q_a + 1) * Q₃ := h_283.1.1.2.2
  have h_w1z_inv1 : w_c * d + q * Q₂ = d * p_c * P₂ := h_283.1.2.1.1
  have h_w1z_inv2 : s_c * d + q * Q₃ = d * p_c * P₃ := h_283.1.2.1.2
  have h_w2z_inv1 : v_c * d + d * k_c * P₂ = q * Q₂ := h_283.1.2.2.1
  have h_w2z_inv2 : z_c * d + d * k_c * P₃ = q * Q₃ := h_283.1.2.2.2
  clear h_283
  -- 2. Exact coordinate GCDs of (P₂, P₃)-shifted cofactor vectors
  have h_part2 : ∀ K : ℕ,
      ((Nat.gcd (w_a * b + K * P₂) (s_a * b + K * P₃) = Nat.gcd (b * q_a) (p + K) ∧
        Nat.gcd ((w_a * b + Q₂) + K * P₂) ((s_a * b + Q₃) + K * P₃) =
          Nat.gcd (b * q_a - 1) (p + K) ∧
        Nat.gcd ((2 * w_a * b + Q₂) + K * P₂) ((2 * s_a * b + Q₃) + K * P₃) =
          Nat.gcd (2 * b * q_a - 1) (2 * p + K)) ∧
       (Nat.gcd (2 * (w_a * b) + K * P₂) (2 * (s_a * b) + K * P₃) =
          Nat.gcd (2 * b * q_a) (2 * p + K) ∧
        Nat.gcd (2 * (w_a * b + Q₂) + K * P₂) (2 * (s_a * b + Q₃) + K * P₃) =
          Nat.gcd (2 * (b * q_a - 1)) (2 * p + K))) ∧
      (Nat.gcd (w_c * d + K * P₂) (s_c * d + K * P₃) = Nat.gcd q (d * p_c + K) ∧
       Nat.gcd ((w_c * d + P₂) + K * P₂) ((s_c * d + P₃) + K * P₃) =
         Nat.gcd q (d * p_c + 1 + K) ∧
       Nat.gcd ((2 * w_c * d + P₂) + K * P₂) ((2 * s_c * d + P₃) + K * P₃) =
         Nat.gcd (2 * q) (2 * d * p_c + 1 + K)) := by
    intro K
    refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_, ?_⟩⟩
    · exact (h_coord_gcd_P _ _ (b * q_a) (p + K)
        (by calc (w_a * b + K * P₂) + b * q_a * Q₂ = (w_a * b + b * q_a * Q₂) + K * P₂ := by ring
              _ = p * P₂ + K * P₂ := by rw [h_u1z_inv1]
              _ = (p + K) * P₂ := by ring)
        (by calc (s_a * b + K * P₃) + b * q_a * Q₃ = (s_a * b + b * q_a * Q₃) + K * P₃ := by ring
              _ = p * P₃ + K * P₃ := by rw [h_u1z_inv2]
              _ = (p + K) * P₃ := by ring)).2
    · exact (h_coord_gcd_P _ _ (b * q_a - 1) (p + K)
        (by calc ((w_a * b + Q₂) + K * P₂) + (b * q_a - 1) * Q₂
                = ((w_a * b + Q₂) + (b * q_a - 1) * Q₂) + K * P₂ := by ring
              _ = p * P₂ + K * P₂ := by rw [h_u1o_inv1]
              _ = (p + K) * P₂ := by ring)
        (by calc ((s_a * b + Q₃) + K * P₃) + (b * q_a - 1) * Q₃
                = ((s_a * b + Q₃) + (b * q_a - 1) * Q₃) + K * P₃ := by ring
              _ = p * P₃ + K * P₃ := by rw [h_u1o_inv2]
              _ = (p + K) * P₃ := by ring)).2
    · exact (h_coord_gcd_P _ _ (2 * b * q_a - 1) (2 * p + K)
        (by calc ((2 * w_a * b + Q₂) + K * P₂) + (2 * b * q_a - 1) * Q₂
                = ((2 * w_a * b + Q₂) + (2 * b * q_a - 1) * Q₂) + K * P₂ := by ring
              _ = 2 * p * P₂ + K * P₂ := by rw [h_u1_inv1]
              _ = (2 * p + K) * P₂ := by ring)
        (by calc ((2 * s_a * b + Q₃) + K * P₃) + (2 * b * q_a - 1) * Q₃
                = ((2 * s_a * b + Q₃) + (2 * b * q_a - 1) * Q₃) + K * P₃ := by ring
              _ = 2 * p * P₃ + K * P₃ := by rw [h_u1_inv2]
              _ = (2 * p + K) * P₃ := by ring)).2
    · exact (h_coord_gcd_P _ _ (2 * b * q_a) (2 * p + K)
        (by calc (2 * (w_a * b) + K * P₂) + (2 * b * q_a) * Q₂
                = 2 * (w_a * b + b * q_a * Q₂) + K * P₂ := by ring
              _ = 2 * (p * P₂) + K * P₂ := by rw [h_u1z_inv1]
              _ = (2 * p + K) * P₂ := by ring)
        (by calc (2 * (s_a * b) + K * P₃) + (2 * b * q_a) * Q₃
                = 2 * (s_a * b + b * q_a * Q₃) + K * P₃ := by ring
              _ = 2 * (p * P₃) + K * P₃ := by rw [h_u1z_inv2]
              _ = (2 * p + K) * P₃ := by ring)).2
    · exact (h_coord_gcd_P _ _ (2 * (b * q_a - 1)) (2 * p + K)
        (by calc (2 * (w_a * b + Q₂) + K * P₂) + (2 * (b * q_a - 1)) * Q₂
                = 2 * ((w_a * b + Q₂) + (b * q_a - 1) * Q₂) + K * P₂ := by ring
              _ = 2 * (p * P₂) + K * P₂ := by rw [h_u1o_inv1]
              _ = (2 * p + K) * P₂ := by ring)
        (by calc (2 * (s_a * b + Q₃) + K * P₃) + (2 * (b * q_a - 1)) * Q₃
                = 2 * ((s_a * b + Q₃) + (b * q_a - 1) * Q₃) + K * P₃ := by ring
              _ = 2 * (p * P₃) + K * P₃ := by rw [h_u1o_inv2]
              _ = (2 * p + K) * P₃ := by ring)).2
    · exact (h_coord_gcd_P _ _ q (d * p_c + K)
        (by calc (w_c * d + K * P₂) + q * Q₂ = (w_c * d + q * Q₂) + K * P₂ := by ring
              _ = d * p_c * P₂ + K * P₂ := by rw [h_w1z_inv1]
              _ = (d * p_c + K) * P₂ := by ring)
        (by calc (s_c * d + K * P₃) + q * Q₃ = (s_c * d + q * Q₃) + K * P₃ := by ring
              _ = d * p_c * P₃ + K * P₃ := by rw [h_w1z_inv2]
              _ = (d * p_c + K) * P₃ := by ring)).2
    · exact (h_coord_gcd_P _ _ q (d * p_c + 1 + K)
        (by calc ((w_c * d + P₂) + K * P₂) + q * Q₂ = ((w_c * d + P₂) + q * Q₂) + K * P₂ := by ring
              _ = (d * p_c + 1) * P₂ + K * P₂ := by rw [h_w1o_inv1]
              _ = (d * p_c + 1 + K) * P₂ := by ring)
        (by calc ((s_c * d + P₃) + K * P₃) + q * Q₃ = ((s_c * d + P₃) + q * Q₃) + K * P₃ := by ring
              _ = (d * p_c + 1) * P₃ + K * P₃ := by rw [h_w1o_inv2]
              _ = (d * p_c + 1 + K) * P₃ := by ring)).2
    · exact (h_coord_gcd_P _ _ (2 * q) (2 * d * p_c + 1 + K)
        (by calc ((2 * w_c * d + P₂) + K * P₂) + (2 * q) * Q₂
                = ((2 * w_c * d + P₂) + 2 * q * Q₂) + K * P₂ := by ring
              _ = (2 * d * p_c + 1) * P₂ + K * P₂ := by rw [h_w1_inv1]
              _ = (2 * d * p_c + 1 + K) * P₂ := by ring)
        (by calc ((2 * s_c * d + P₃) + K * P₃) + (2 * q) * Q₃
                = ((2 * s_c * d + P₃) + 2 * q * Q₃) + K * P₃ := by ring
              _ = (2 * d * p_c + 1) * P₃ + K * P₃ := by rw [h_w1_inv2]
              _ = (2 * d * p_c + 1 + K) * P₃ := by ring)).2
  -- 3. Exact coordinate GCDs of (Q₂, Q₃)-shifted cofactor vectors
  have h_part3 : ∀ K : ℕ,
      (Nat.gcd (K * Q₂ + v_c * d) (K * Q₃ + z_c * d) = Nat.gcd (d * k_c) (q + K) ∧
       Nat.gcd (K * Q₂ + 2 * (v_c * d)) (K * Q₃ + 2 * (z_c * d)) =
         Nat.gcd (2 * d * k_c) (2 * q + K)) ∧
      (Nat.gcd (K * Q₂ + wbar_a * b) (K * Q₃ + sbar_a * b) =
         Nat.gcd p (b * (q_a + 1) + K) ∧
       Nat.gcd (K * Q₂ + (wbar_a * b + Q₂)) (K * Q₃ + (sbar_a * b + Q₃)) =
         Nat.gcd p (b * (q_a + 1) + 1 + K) ∧
       Nat.gcd (K * Q₂ + (2 * wbar_a * b + Q₂)) (K * Q₃ + (2 * sbar_a * b + Q₃)) =
         Nat.gcd (2 * p) (2 * b * (q_a + 1) + 1 + K)) := by
    intro K
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · exact (h_coord_gcd_Q _ _ (d * k_c) (q + K)
        (by calc (K * Q₂ + v_c * d) + d * k_c * P₂ = (v_c * d + d * k_c * P₂) + K * Q₂ := by ring
              _ = q * Q₂ + K * Q₂ := by rw [h_w2z_inv1]
              _ = (q + K) * Q₂ := by ring)
        (by calc (K * Q₃ + z_c * d) + d * k_c * P₃ = (z_c * d + d * k_c * P₃) + K * Q₃ := by ring
              _ = q * Q₃ + K * Q₃ := by rw [h_w2z_inv2]
              _ = (q + K) * Q₃ := by ring)).2
    · exact (h_coord_gcd_Q _ _ (2 * d * k_c) (2 * q + K)
        (by calc (K * Q₂ + 2 * (v_c * d)) + (2 * d * k_c) * P₂
                = 2 * (v_c * d + d * k_c * P₂) + K * Q₂ := by ring
              _ = 2 * (q * Q₂) + K * Q₂ := by rw [h_w2z_inv1]
              _ = (2 * q + K) * Q₂ := by ring)
        (by calc (K * Q₃ + 2 * (z_c * d)) + (2 * d * k_c) * P₃
                = 2 * (z_c * d + d * k_c * P₃) + K * Q₃ := by ring
              _ = 2 * (q * Q₃) + K * Q₃ := by rw [h_w2z_inv2]
              _ = (2 * q + K) * Q₃ := by ring)).2
    · exact (h_coord_gcd_Q _ _ p (b * (q_a + 1) + K)
        (by calc (K * Q₂ + wbar_a * b) + p * P₂ = (wbar_a * b + p * P₂) + K * Q₂ := by ring
              _ = b * (q_a + 1) * Q₂ + K * Q₂ := by rw [h_u2z_inv1]
              _ = (b * (q_a + 1) + K) * Q₂ := by ring)
        (by calc (K * Q₃ + sbar_a * b) + p * P₃ = (sbar_a * b + p * P₃) + K * Q₃ := by ring
              _ = b * (q_a + 1) * Q₃ + K * Q₃ := by rw [h_u2z_inv2]
              _ = (b * (q_a + 1) + K) * Q₃ := by ring)).2
    · exact (h_coord_gcd_Q _ _ p (b * (q_a + 1) + 1 + K)
        (by calc (K * Q₂ + (wbar_a * b + Q₂)) + p * P₂
                = ((wbar_a * b + Q₂) + p * P₂) + K * Q₂ := by ring
              _ = (b * (q_a + 1) + 1) * Q₂ + K * Q₂ := by rw [h_u2o_inv1]
              _ = (b * (q_a + 1) + 1 + K) * Q₂ := by ring)
        (by calc (K * Q₃ + (sbar_a * b + Q₃)) + p * P₃
                = ((sbar_a * b + Q₃) + p * P₃) + K * Q₃ := by ring
              _ = (b * (q_a + 1) + 1) * Q₃ + K * Q₃ := by rw [h_u2o_inv2]
              _ = (b * (q_a + 1) + 1 + K) * Q₃ := by ring)).2
    · exact (h_coord_gcd_Q _ _ (2 * p) (2 * b * (q_a + 1) + 1 + K)
        (by calc (K * Q₂ + (2 * wbar_a * b + Q₂)) + (2 * p) * P₂
                = ((2 * wbar_a * b + Q₂) + 2 * p * P₂) + K * Q₂ := by ring
              _ = (2 * b * (q_a + 1) + 1) * Q₂ + K * Q₂ := by rw [h_u2_inv1]
              _ = (2 * b * (q_a + 1) + 1 + K) * Q₂ := by ring)
        (by calc (K * Q₃ + (2 * sbar_a * b + Q₃)) + (2 * p) * P₃
                = ((2 * sbar_a * b + Q₃) + 2 * p * P₃) + K * Q₃ := by ring
              _ = (2 * b * (q_a + 1) + 1) * Q₃ + K * Q₃ := by rw [h_u2_inv2]
              _ = (2 * b * (q_a + 1) + 1 + K) * Q₃ := by ring)).2
  exact ⟨⟨h_coord_gcd_P, h_coord_gcd_Q⟩, h_part2, h_part3⟩

/-- **Three-Layer Subtractive Convergent-Shifted Cofactor GCDs (Theorem 306)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`,
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Subtractive `(P₂, P₃)`-Shifted Coordinate GCDs of `U₂⁰, U₂°, U₂`**:
   - For all `K ≤ p`, `gcd(U₂⁰ + K * (P₂, P₃)) = gcd(p - K, b * (q_a + 1))` and `gcd(U₂° + K * (P₂, P₃)) = gcd(p - K, b * (q_a + 1) + 1)`,
   - For all `K ≤ 2 * p`, `gcd(U₂ + K * (P₂, P₃)) = gcd(2 * p - K, 2 * b * (q_a + 1) + 1)`, `gcd(2 * U₂⁰ + K * (P₂, P₃)) = gcd(2 * p - K, 2 * b * (q_a + 1))`, and `gcd(2 * U₂° + K * (P₂, P₃)) = gcd(2 * p - K, 2 * (b * (q_a + 1) + 1))`.
2. **Subtractive `(Q₂, Q₃)`-Shifted Coordinate GCDs of `W₁⁰, W₁°, W₁`**:
   - For all `K ≤ q`, `gcd(K * (Q₂, Q₃) + W₁⁰) = gcd(q - K, d * p_c)` and `gcd(K * (Q₂, Q₃) + W₁°) = gcd(q - K, d * p_c + 1)`,
   - For all `K ≤ 2 * q`, `gcd(K * (Q₂, Q₃) + W₁) = gcd(2 * q - K, 2 * d * p_c + 1)`, `gcd(K * (Q₂, Q₃) + 2 * W₁⁰) = gcd(2 * q - K, 2 * d * p_c)`, and `gcd(K * (Q₂, Q₃) + 2 * W₁°) = gcd(2 * q - K, 2 * (d * p_c + 1))`.
3. **Complete `(Q₂, Q₃)`-Shifted Coordinate GCDs of `W₂°` and `W₂` (for all `K : ℕ`)**:
   - Under `k_c = 0`, `Nat.Coprime (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃))` and `Nat.Coprime (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃))`,
   - Under `1 ≤ k_c`, `gcd(K * (Q₂, Q₃) + W₂°) = gcd(d * k_c - 1, q + K)`, `gcd(K * (Q₂, Q₃) + W₂) = gcd(2 * d * k_c - 1, 2 * q + K)`, and `gcd(K * (Q₂, Q₃) + 2 * W₂°) = gcd(2 * (d * k_c - 1), 2 * q + K)`. -/
theorem three_layer_subtractive_convergent_shifted_cofactor_gcds_of_lt_Q₃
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
    -- 1. Subtractive (P₂, P₃)-shifted coordinate GCDs of U₂⁰, U₂°, U₂
    ((∀ K : ℕ, K ≤ p →
        Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃) =
          Nat.gcd (p - K) (b * (q_a + 1)) ∧
        Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃) =
          Nat.gcd (p - K) (b * (q_a + 1) + 1)) ∧
     (∀ K : ℕ, K ≤ 2 * p →
        Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃) =
          Nat.gcd (2 * p - K) (2 * b * (q_a + 1) + 1) ∧
        Nat.gcd (2 * (wbar_a * b) + K * P₂) (2 * (sbar_a * b) + K * P₃) =
          Nat.gcd (2 * p - K) (2 * b * (q_a + 1)) ∧
        Nat.gcd (2 * (wbar_a * b + Q₂) + K * P₂) (2 * (sbar_a * b + Q₃) + K * P₃) =
          Nat.gcd (2 * p - K) (2 * (b * (q_a + 1) + 1)))) ∧
    -- 2. Subtractive (Q₂, Q₃)-shifted coordinate GCDs of W₁⁰, W₁°, W₁
    ((∀ K : ℕ, K ≤ q →
        Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d) = Nat.gcd (q - K) (d * p_c) ∧
        Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)) =
          Nat.gcd (q - K) (d * p_c + 1)) ∧
     (∀ K : ℕ, K ≤ 2 * q →
        Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)) =
          Nat.gcd (2 * q - K) (2 * d * p_c + 1) ∧
        Nat.gcd (K * Q₂ + 2 * (w_c * d)) (K * Q₃ + 2 * (s_c * d)) =
          Nat.gcd (2 * q - K) (2 * d * p_c) ∧
        Nat.gcd (K * Q₂ + 2 * (w_c * d + P₂)) (K * Q₃ + 2 * (s_c * d + P₃)) =
          Nat.gcd (2 * q - K) (2 * (d * p_c + 1)))) ∧
    -- 3. Complete (Q₂, Q₃)-shifted coordinate GCDs of W₂° and W₂ (for all K : ℕ)
    ((k_c = 0 → ∀ K : ℕ,
        Nat.Coprime (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃)) ∧
        Nat.Coprime (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃))) ∧
     (1 ≤ k_c → ∀ K : ℕ,
        Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃)) =
          Nat.gcd (d * k_c - 1) (q + K) ∧
        Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃)) =
          Nat.gcd (2 * d * k_c - 1) (2 * q + K) ∧
        Nat.gcd (K * Q₂ + 2 * (v_c * d + P₂)) (K * Q₃ + 2 * (z_c * d + P₃)) =
          Nat.gcd (2 * (d * k_c - 1)) (2 * q + K))) := by
  intro q q_a w_a s_a wbar_a sbar_a k_c p_c v_c z_c w_c s_c hq_fac
  have h_305 := three_layer_convergent_shifted_cofactor_gcds_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_coord_gcd_P := h_305.1.1
  have h_coord_gcd_Q := h_305.1.2
  clear h_305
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
  have h_w2z_inv1 : v_c * d + d * k_c * P₂ = q * Q₂ := h_283.1.2.2.1
  have h_w2z_inv2 : z_c * d + d * k_c * P₃ = q * Q₃ := h_283.1.2.2.2
  clear h_283
  -- 1. Subtractive (P₂, P₃)-shifted coordinate GCDs of U₂⁰, U₂°, U₂
  have h_part1 :
      (∀ K : ℕ, K ≤ p →
        Nat.gcd (wbar_a * b + K * P₂) (sbar_a * b + K * P₃) =
          Nat.gcd (p - K) (b * (q_a + 1)) ∧
        Nat.gcd ((wbar_a * b + Q₂) + K * P₂) ((sbar_a * b + Q₃) + K * P₃) =
          Nat.gcd (p - K) (b * (q_a + 1) + 1)) ∧
      (∀ K : ℕ, K ≤ 2 * p →
        Nat.gcd ((2 * wbar_a * b + Q₂) + K * P₂) ((2 * sbar_a * b + Q₃) + K * P₃) =
          Nat.gcd (2 * p - K) (2 * b * (q_a + 1) + 1) ∧
        Nat.gcd (2 * (wbar_a * b) + K * P₂) (2 * (sbar_a * b) + K * P₃) =
          Nat.gcd (2 * p - K) (2 * b * (q_a + 1)) ∧
        Nat.gcd (2 * (wbar_a * b + Q₂) + K * P₂) (2 * (sbar_a * b + Q₃) + K * P₃) =
          Nat.gcd (2 * p - K) (2 * (b * (q_a + 1) + 1))) := by
    refine ⟨fun K hK => ?_, fun K hK => ?_⟩
    · have h_sub : K + (p - K) = p := Nat.add_sub_of_le hK
      refine ⟨?_, ?_⟩
      · exact (h_coord_gcd_Q _ _ (p - K) (b * (q_a + 1))
          (by calc (wbar_a * b + K * P₂) + (p - K) * P₂
                  = wbar_a * b + (K + (p - K)) * P₂ := by ring
                _ = wbar_a * b + p * P₂ := by rw [h_sub]
                _ = b * (q_a + 1) * Q₂ := h_u2z_inv1)
          (by calc (sbar_a * b + K * P₃) + (p - K) * P₃
                  = sbar_a * b + (K + (p - K)) * P₃ := by ring
                _ = sbar_a * b + p * P₃ := by rw [h_sub]
                _ = b * (q_a + 1) * Q₃ := h_u2z_inv2)).2
      · exact (h_coord_gcd_Q _ _ (p - K) (b * (q_a + 1) + 1)
          (by calc ((wbar_a * b + Q₂) + K * P₂) + (p - K) * P₂
                  = (wbar_a * b + Q₂) + (K + (p - K)) * P₂ := by ring
                _ = (wbar_a * b + Q₂) + p * P₂ := by rw [h_sub]
                _ = (b * (q_a + 1) + 1) * Q₂ := h_u2o_inv1)
          (by calc ((sbar_a * b + Q₃) + K * P₃) + (p - K) * P₃
                  = (sbar_a * b + Q₃) + (K + (p - K)) * P₃ := by ring
                _ = (sbar_a * b + Q₃) + p * P₃ := by rw [h_sub]
                _ = (b * (q_a + 1) + 1) * Q₃ := h_u2o_inv2)).2
    · have h_sub : K + (2 * p - K) = 2 * p := Nat.add_sub_of_le hK
      refine ⟨?_, ?_, ?_⟩
      · exact (h_coord_gcd_Q _ _ (2 * p - K) (2 * b * (q_a + 1) + 1)
          (by calc ((2 * wbar_a * b + Q₂) + K * P₂) + (2 * p - K) * P₂
                  = (2 * wbar_a * b + Q₂) + (K + (2 * p - K)) * P₂ := by ring
                _ = (2 * wbar_a * b + Q₂) + 2 * p * P₂ := by rw [h_sub]
                _ = (2 * b * (q_a + 1) + 1) * Q₂ := h_u2_inv1)
          (by calc ((2 * sbar_a * b + Q₃) + K * P₃) + (2 * p - K) * P₃
                  = (2 * sbar_a * b + Q₃) + (K + (2 * p - K)) * P₃ := by ring
                _ = (2 * sbar_a * b + Q₃) + 2 * p * P₃ := by rw [h_sub]
                _ = (2 * b * (q_a + 1) + 1) * Q₃ := h_u2_inv2)).2
      · exact (h_coord_gcd_Q _ _ (2 * p - K) (2 * b * (q_a + 1))
          (by calc (2 * (wbar_a * b) + K * P₂) + (2 * p - K) * P₂
                  = 2 * (wbar_a * b) + (K + (2 * p - K)) * P₂ := by ring
                _ = 2 * (wbar_a * b) + 2 * p * P₂ := by rw [h_sub]
                _ = 2 * (wbar_a * b + p * P₂) := by ring
                _ = 2 * (b * (q_a + 1) * Q₂) := by rw [h_u2z_inv1]
                _ = (2 * b * (q_a + 1)) * Q₂ := by ring)
          (by calc (2 * (sbar_a * b) + K * P₃) + (2 * p - K) * P₃
                  = 2 * (sbar_a * b) + (K + (2 * p - K)) * P₃ := by ring
                _ = 2 * (sbar_a * b) + 2 * p * P₃ := by rw [h_sub]
                _ = 2 * (sbar_a * b + p * P₃) := by ring
                _ = 2 * (b * (q_a + 1) * Q₃) := by rw [h_u2z_inv2]
                _ = (2 * b * (q_a + 1)) * Q₃ := by ring)).2
      · exact (h_coord_gcd_Q _ _ (2 * p - K) (2 * (b * (q_a + 1) + 1))
          (by calc (2 * (wbar_a * b + Q₂) + K * P₂) + (2 * p - K) * P₂
                  = 2 * (wbar_a * b + Q₂) + (K + (2 * p - K)) * P₂ := by ring
                _ = 2 * (wbar_a * b + Q₂) + 2 * p * P₂ := by rw [h_sub]
                _ = 2 * ((wbar_a * b + Q₂) + p * P₂) := by ring
                _ = 2 * ((b * (q_a + 1) + 1) * Q₂) := by rw [h_u2o_inv1]
                _ = (2 * (b * (q_a + 1) + 1)) * Q₂ := by ring)
          (by calc (2 * (sbar_a * b + Q₃) + K * P₃) + (2 * p - K) * P₃
                  = 2 * (sbar_a * b + Q₃) + (K + (2 * p - K)) * P₃ := by ring
                _ = 2 * (sbar_a * b + Q₃) + 2 * p * P₃ := by rw [h_sub]
                _ = 2 * ((sbar_a * b + Q₃) + p * P₃) := by ring
                _ = 2 * ((b * (q_a + 1) + 1) * Q₃) := by rw [h_u2o_inv2]
                _ = (2 * (b * (q_a + 1) + 1)) * Q₃ := by ring)).2
  -- 2. Subtractive (Q₂, Q₃)-shifted coordinate GCDs of W₁⁰, W₁°, W₁
  have h_part2 :
      (∀ K : ℕ, K ≤ q →
        Nat.gcd (K * Q₂ + w_c * d) (K * Q₃ + s_c * d) = Nat.gcd (q - K) (d * p_c) ∧
        Nat.gcd (K * Q₂ + (w_c * d + P₂)) (K * Q₃ + (s_c * d + P₃)) =
          Nat.gcd (q - K) (d * p_c + 1)) ∧
      (∀ K : ℕ, K ≤ 2 * q →
        Nat.gcd (K * Q₂ + (2 * w_c * d + P₂)) (K * Q₃ + (2 * s_c * d + P₃)) =
          Nat.gcd (2 * q - K) (2 * d * p_c + 1) ∧
        Nat.gcd (K * Q₂ + 2 * (w_c * d)) (K * Q₃ + 2 * (s_c * d)) =
          Nat.gcd (2 * q - K) (2 * d * p_c) ∧
        Nat.gcd (K * Q₂ + 2 * (w_c * d + P₂)) (K * Q₃ + 2 * (s_c * d + P₃)) =
          Nat.gcd (2 * q - K) (2 * (d * p_c + 1))) := by
    refine ⟨fun K hK => ?_, fun K hK => ?_⟩
    · have h_sub : K + (q - K) = q := Nat.add_sub_of_le hK
      refine ⟨?_, ?_⟩
      · exact (h_coord_gcd_P _ _ (q - K) (d * p_c)
          (by calc (K * Q₂ + w_c * d) + (q - K) * Q₂
                  = w_c * d + (K + (q - K)) * Q₂ := by ring
                _ = w_c * d + q * Q₂ := by rw [h_sub]
                _ = d * p_c * P₂ := h_w1z_inv1)
          (by calc (K * Q₃ + s_c * d) + (q - K) * Q₃
                  = s_c * d + (K + (q - K)) * Q₃ := by ring
                _ = s_c * d + q * Q₃ := by rw [h_sub]
                _ = d * p_c * P₃ := h_w1z_inv2)).2
      · exact (h_coord_gcd_P _ _ (q - K) (d * p_c + 1)
          (by calc (K * Q₂ + (w_c * d + P₂)) + (q - K) * Q₂
                  = (w_c * d + P₂) + (K + (q - K)) * Q₂ := by ring
                _ = (w_c * d + P₂) + q * Q₂ := by rw [h_sub]
                _ = (d * p_c + 1) * P₂ := h_w1o_inv1)
          (by calc (K * Q₃ + (s_c * d + P₃)) + (q - K) * Q₃
                  = (s_c * d + P₃) + (K + (q - K)) * Q₃ := by ring
                _ = (s_c * d + P₃) + q * Q₃ := by rw [h_sub]
                _ = (d * p_c + 1) * P₃ := h_w1o_inv2)).2
    · have h_sub : K + (2 * q - K) = 2 * q := Nat.add_sub_of_le hK
      refine ⟨?_, ?_, ?_⟩
      · exact (h_coord_gcd_P _ _ (2 * q - K) (2 * d * p_c + 1)
          (by calc (K * Q₂ + (2 * w_c * d + P₂)) + (2 * q - K) * Q₂
                  = (2 * w_c * d + P₂) + (K + (2 * q - K)) * Q₂ := by ring
                _ = (2 * w_c * d + P₂) + 2 * q * Q₂ := by rw [h_sub]
                _ = (2 * d * p_c + 1) * P₂ := h_w1_inv1)
          (by calc (K * Q₃ + (2 * s_c * d + P₃)) + (2 * q - K) * Q₃
                  = (2 * s_c * d + P₃) + (K + (2 * q - K)) * Q₃ := by ring
                _ = (2 * s_c * d + P₃) + 2 * q * Q₃ := by rw [h_sub]
                _ = (2 * d * p_c + 1) * P₃ := h_w1_inv2)).2
      · exact (h_coord_gcd_P _ _ (2 * q - K) (2 * d * p_c)
          (by calc (K * Q₂ + 2 * (w_c * d)) + (2 * q - K) * Q₂
                  = 2 * (w_c * d) + (K + (2 * q - K)) * Q₂ := by ring
                _ = 2 * (w_c * d) + 2 * q * Q₂ := by rw [h_sub]
                _ = 2 * (w_c * d + q * Q₂) := by ring
                _ = 2 * (d * p_c * P₂) := by rw [h_w1z_inv1]
                _ = (2 * d * p_c) * P₂ := by ring)
          (by calc (K * Q₃ + 2 * (s_c * d)) + (2 * q - K) * Q₃
                  = 2 * (s_c * d) + (K + (2 * q - K)) * Q₃ := by ring
                _ = 2 * (s_c * d) + 2 * q * Q₃ := by rw [h_sub]
                _ = 2 * (s_c * d + q * Q₃) := by ring
                _ = 2 * (d * p_c * P₃) := by rw [h_w1z_inv2]
                _ = (2 * d * p_c) * P₃ := by ring)).2
      · exact (h_coord_gcd_P _ _ (2 * q - K) (2 * (d * p_c + 1))
          (by calc (K * Q₂ + 2 * (w_c * d + P₂)) + (2 * q - K) * Q₂
                  = 2 * (w_c * d + P₂) + (K + (2 * q - K)) * Q₂ := by ring
                _ = 2 * (w_c * d + P₂) + 2 * q * Q₂ := by rw [h_sub]
                _ = 2 * ((w_c * d + P₂) + q * Q₂) := by ring
                _ = 2 * ((d * p_c + 1) * P₂) := by rw [h_w1o_inv1]
                _ = (2 * (d * p_c + 1)) * P₂ := by ring)
          (by calc (K * Q₃ + 2 * (s_c * d + P₃)) + (2 * q - K) * Q₃
                  = 2 * (s_c * d + P₃) + (K + (2 * q - K)) * Q₃ := by ring
                _ = 2 * (s_c * d + P₃) + 2 * q * Q₃ := by rw [h_sub]
                _ = 2 * ((s_c * d + P₃) + q * Q₃) := by ring
                _ = 2 * ((d * p_c + 1) * P₃) := by rw [h_w1o_inv2]
                _ = (2 * (d * p_c + 1)) * P₃ := by ring)).2
  -- 3. Complete (Q₂, Q₃)-shifted coordinate GCDs of W₂° and W₂ (for all K : ℕ)
  have h_part3 :
      (k_c = 0 → ∀ K : ℕ,
        Nat.Coprime (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃)) ∧
        Nat.Coprime (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃))) ∧
      (1 ≤ k_c → ∀ K : ℕ,
        Nat.gcd (K * Q₂ + (v_c * d + P₂)) (K * Q₃ + (z_c * d + P₃)) =
          Nat.gcd (d * k_c - 1) (q + K) ∧
        Nat.gcd (K * Q₂ + (2 * v_c * d + P₂)) (K * Q₃ + (2 * z_c * d + P₃)) =
          Nat.gcd (2 * d * k_c - 1) (2 * q + K) ∧
        Nat.gcd (K * Q₂ + 2 * (v_c * d + P₂)) (K * Q₃ + 2 * (z_c * d + P₃)) =
          Nat.gcd (2 * (d * k_c - 1)) (2 * q + K)) := by
    refine ⟨fun hkc0 K => ?_, fun hkc1 K => ?_⟩
    · have hv0 : v_c * d = q * Q₂ := by
        calc v_c * d = v_c * d + d * 0 * P₂ := by ring
          _ = v_c * d + d * k_c * P₂ := by rw [← hkc0]
          _ = q * Q₂ := h_w2z_inv1
      have hz0 : z_c * d = q * Q₃ := by
        calc z_c * d = z_c * d + d * 0 * P₃ := by ring
          _ = z_c * d + d * k_c * P₃ := by rw [← hkc0]
          _ = q * Q₃ := h_w2z_inv2
      have h_cop_QP : ∀ M : ℕ, Nat.Coprime (M * Q₂ + P₂) (M * Q₃ + P₃) := by
        intro M
        rw [Nat.Coprime]
        apply Nat.dvd_antisymm _ (Nat.one_dvd _)
        have hX : Nat.gcd (M * Q₂ + P₂) (M * Q₃ + P₃) ∣ M * Q₂ + P₂ := Nat.gcd_dvd_left _ _
        have hY : Nat.gcd (M * Q₂ + P₂) (M * Q₃ + P₃) ∣ M * Q₃ + P₃ := Nat.gcd_dvd_right _ _
        have h_id : P₃ * (M * Q₂ + P₂) = P₂ * (M * Q₃ + P₃) + M := by
          calc P₃ * (M * Q₂ + P₂) = M * (P₃ * Q₂) + P₃ * P₂ := by ring
            _ = M * (Q₃ * P₂ + 1) + P₃ * P₂ := by rw [h_det3]
            _ = P₂ * (M * Q₃ + P₃) + M := by ring
        have hM : Nat.gcd (M * Q₂ + P₂) (M * Q₃ + P₃) ∣ M :=
          (Nat.dvd_add_right (dvd_mul_of_dvd_right hY P₂)).mp
            (h_id ▸ dvd_mul_of_dvd_right hX P₃)
        have hP₂_dvd : Nat.gcd (M * Q₂ + P₂) (M * Q₃ + P₃) ∣ P₂ :=
          (Nat.dvd_add_right (dvd_mul_of_dvd_left hM Q₂)).mp hX
        have hP₃_dvd : Nat.gcd (M * Q₂ + P₂) (M * Q₃ + P₃) ∣ P₃ :=
          (Nat.dvd_add_right (dvd_mul_of_dvd_left hM Q₃)).mp hY
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hP₂_dvd Q₃)).mp
          (h_det3 ▸ dvd_mul_of_dvd_left hP₃_dvd Q₂)
      refine ⟨?_, ?_⟩
      · rw [show K * Q₂ + (v_c * d + P₂) = K * Q₂ + v_c * d + P₂ by ring,
            show K * Q₃ + (z_c * d + P₃) = K * Q₃ + z_c * d + P₃ by ring,
            hv0, hz0,
            show K * Q₂ + q * Q₂ + P₂ = (q + K) * Q₂ + P₂ by ring,
            show K * Q₃ + q * Q₃ + P₃ = (q + K) * Q₃ + P₃ by ring]
        exact h_cop_QP (q + K)
      · rw [show K * Q₂ + (2 * v_c * d + P₂) = K * Q₂ + 2 * (v_c * d) + P₂ by ring,
            show K * Q₃ + (2 * z_c * d + P₃) = K * Q₃ + 2 * (z_c * d) + P₃ by ring,
            hv0, hz0,
            show K * Q₂ + 2 * (q * Q₂) + P₂ = (2 * q + K) * Q₂ + P₂ by ring,
            show K * Q₃ + 2 * (q * Q₃) + P₃ = (2 * q + K) * Q₃ + P₃ by ring]
        exact h_cop_QP (2 * q + K)
    · have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc1
      have h_dkc_sub : (d * k_c - 1) + 1 = d * k_c := Nat.sub_add_cancel h_dkc_pos
      have h_2dkc_pos : 1 ≤ 2 * d * k_c := by
        have h_le : d * k_c ≤ 2 * d * k_c := by
          calc d * k_c ≤ d * k_c + d * k_c := Nat.le_add_right _ _
            _ = 2 * d * k_c := by ring
        exact le_trans h_dkc_pos h_le
      have h_2dkc_sub : (2 * d * k_c - 1) + 1 = 2 * d * k_c := Nat.sub_add_cancel h_2dkc_pos
      have h_w2o_sub1 : (v_c * d + P₂) + (d * k_c - 1) * P₂ = q * Q₂ := by
        apply Nat.add_right_cancel (m := P₂)
        calc ((v_c * d + P₂) + (d * k_c - 1) * P₂) + P₂
            = v_c * d + ((d * k_c - 1) + 1) * P₂ + P₂ := by ring
          _ = (v_c * d + d * k_c * P₂) + P₂ := by rw [h_dkc_sub]
          _ = q * Q₂ + P₂ := by rw [h_w2z_inv1]
      have h_w2o_sub2 : (z_c * d + P₃) + (d * k_c - 1) * P₃ = q * Q₃ := by
        apply Nat.add_right_cancel (m := P₃)
        calc ((z_c * d + P₃) + (d * k_c - 1) * P₃) + P₃
            = z_c * d + ((d * k_c - 1) + 1) * P₃ + P₃ := by ring
          _ = (z_c * d + d * k_c * P₃) + P₃ := by rw [h_dkc_sub]
          _ = q * Q₃ + P₃ := by rw [h_w2z_inv2]
      have h_w2_sub1 : (2 * v_c * d + P₂) + (2 * d * k_c - 1) * P₂ = 2 * q * Q₂ := by
        apply Nat.add_right_cancel (m := P₂)
        calc ((2 * v_c * d + P₂) + (2 * d * k_c - 1) * P₂) + P₂
            = 2 * (v_c * d) + ((2 * d * k_c - 1) + 1) * P₂ + P₂ := by ring
          _ = 2 * (v_c * d) + (2 * d * k_c) * P₂ + P₂ := by rw [h_2dkc_sub]
          _ = 2 * (v_c * d + d * k_c * P₂) + P₂ := by ring
          _ = 2 * (q * Q₂) + P₂ := by rw [h_w2z_inv1]
          _ = 2 * q * Q₂ + P₂ := by ring
      have h_w2_sub2 : (2 * z_c * d + P₃) + (2 * d * k_c - 1) * P₃ = 2 * q * Q₃ := by
        apply Nat.add_right_cancel (m := P₃)
        calc ((2 * z_c * d + P₃) + (2 * d * k_c - 1) * P₃) + P₃
            = 2 * (z_c * d) + ((2 * d * k_c - 1) + 1) * P₃ + P₃ := by ring
          _ = 2 * (z_c * d) + (2 * d * k_c) * P₃ + P₃ := by rw [h_2dkc_sub]
          _ = 2 * (z_c * d + d * k_c * P₃) + P₃ := by ring
          _ = 2 * (q * Q₃) + P₃ := by rw [h_w2z_inv2]
          _ = 2 * q * Q₃ + P₃ := by ring
      refine ⟨?_, ?_, ?_⟩
      · exact (h_coord_gcd_Q _ _ (d * k_c - 1) (q + K)
          (by calc (K * Q₂ + (v_c * d + P₂)) + (d * k_c - 1) * P₂
                  = ((v_c * d + P₂) + (d * k_c - 1) * P₂) + K * Q₂ := by ring
                _ = q * Q₂ + K * Q₂ := by rw [h_w2o_sub1]
                _ = (q + K) * Q₂ := by ring)
          (by calc (K * Q₃ + (z_c * d + P₃)) + (d * k_c - 1) * P₃
                  = ((z_c * d + P₃) + (d * k_c - 1) * P₃) + K * Q₃ := by ring
                _ = q * Q₃ + K * Q₃ := by rw [h_w2o_sub2]
                _ = (q + K) * Q₃ := by ring)).2
      · exact (h_coord_gcd_Q _ _ (2 * d * k_c - 1) (2 * q + K)
          (by calc (K * Q₂ + (2 * v_c * d + P₂)) + (2 * d * k_c - 1) * P₂
                  = ((2 * v_c * d + P₂) + (2 * d * k_c - 1) * P₂) + K * Q₂ := by ring
                _ = 2 * q * Q₂ + K * Q₂ := by rw [h_w2_sub1]
                _ = (2 * q + K) * Q₂ := by ring)
          (by calc (K * Q₃ + (2 * z_c * d + P₃)) + (2 * d * k_c - 1) * P₃
                  = ((2 * z_c * d + P₃) + (2 * d * k_c - 1) * P₃) + K * Q₃ := by ring
                _ = 2 * q * Q₃ + K * Q₃ := by rw [h_w2_sub2]
                _ = (2 * q + K) * Q₃ := by ring)).2
      · exact (h_coord_gcd_Q _ _ (2 * (d * k_c - 1)) (2 * q + K)
          (by calc (K * Q₂ + 2 * (v_c * d + P₂)) + (2 * (d * k_c - 1)) * P₂
                  = 2 * ((v_c * d + P₂) + (d * k_c - 1) * P₂) + K * Q₂ := by ring
                _ = 2 * (q * Q₂) + K * Q₂ := by rw [h_w2o_sub1]
                _ = (2 * q + K) * Q₂ := by ring)
          (by calc (K * Q₃ + 2 * (z_c * d + P₃)) + (2 * (d * k_c - 1)) * P₃
                  = 2 * ((z_c * d + P₃) + (d * k_c - 1) * P₃) + K * Q₃ := by ring
                _ = 2 * (q * Q₃) + K * Q₃ := by rw [h_w2o_sub2]
                _ = (2 * q + K) * Q₃ := by ring)).2
  exact ⟨h_part1, h_part2, h_part3⟩

/-- **Three-Layer Shared-Summand Explicit Quotient-Remainder GCDs (Theorem 307)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`,
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Universal Quotient-Remainder GCD Collapse Laws**:
   - `gcd(t_a, b * q_a) = gcd(t_a, q)`, `gcd(t_a + 1, b * q_a - 1) = gcd(t_a + 1, q)`, and `gcd(2 * t_a + 1, 2 * b * q_a - 1) = gcd(2 * t_a + 1, q)`,
   - `gcd(tbar_a, b * (q_a + 1)) = gcd(tbar_a, q)`, `gcd(tbar_a + 1, b * (q_a + 1) + 1) = gcd(tbar_a + 1, q)`, and `gcd(2 * tbar_a + 1, 2 * b * (q_a + 1) + 1) = gcd(2 * tbar_a + 1, q)`,
   - `gcd(u_c, d * p_c) = gcd(u_c, p)`, `gcd(u_c + 1, d * p_c + 1) = gcd(u_c + 1, p)`, and `gcd(2 * u_c + 1, 2 * d * p_c + 1) = gcd(2 * u_c + 1, p)`,
   - `gcd(r_c, d * k_c) = gcd(r_c, p)`, and under `1 ≤ k_c`, `gcd(r_c + 1, d * k_c - 1) = gcd(r_c + 1, p)` and `gcd(2 * r_c + 1, 2 * d * k_c - 1) = gcd(2 * r_c + 1, p)`.
2. **Explicit Quotient-Remainder Joint GCDs for All 8 Shared-`U` Pairs**:
   - All 4 shared-`U₁` pairs collapse unconditionally to `gcd(gcd(T, R), gcd(q, 2 * p + K))`,
   - All 4 shared-`U₂` pairs collapse under `K ≤ 2 * p` to `gcd(gcd(T, R), gcd(q, 2 * p - K))`.
3. **Explicit Quotient-Remainder Joint GCDs for All 8 Shared-`W` Pairs**:
   - The first 3 shared-`W₁` pairs collapse unconditionally (`b ≤ q ∧ 1 ≤ q ∧ b ≤ 2 * q ∧ b + 1 ≤ 2 * q`) and the 4th under `b + 2 ≤ 2 * q` to `gcd(gcd(T, R), gcd(p, 2 * q - K))`,
   - All 4 shared-`W₂` pairs collapse (`W₂⁰` unconditionally, `W₂°` and `W₂` under `1 ≤ k_c`, with coprimality under `k_c = 0`) to `gcd(gcd(T, R), gcd(p, 2 * q + K))`. -/
theorem three_layer_shared_summand_explicit_quotient_gcds_of_lt_Q₃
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
    -- 1. All 12 universal quotient-remainder GCD collapse laws
    (((Nat.gcd t_a (b * q_a) = Nat.gcd t_a q ∧
       Nat.gcd (t_a + 1) (b * q_a - 1) = Nat.gcd (t_a + 1) q ∧
       Nat.gcd (2 * t_a + 1) (2 * b * q_a - 1) = Nat.gcd (2 * t_a + 1) q) ∧
      (Nat.gcd tbar_a (b * (q_a + 1)) = Nat.gcd tbar_a q ∧
       Nat.gcd (tbar_a + 1) (b * (q_a + 1) + 1) = Nat.gcd (tbar_a + 1) q ∧
       Nat.gcd (2 * tbar_a + 1) (2 * b * (q_a + 1) + 1) = Nat.gcd (2 * tbar_a + 1) q)) ∧
     ((Nat.gcd u_c (d * p_c) = Nat.gcd u_c p ∧
       Nat.gcd (u_c + 1) (d * p_c + 1) = Nat.gcd (u_c + 1) p ∧
       Nat.gcd (2 * u_c + 1) (2 * d * p_c + 1) = Nat.gcd (2 * u_c + 1) p) ∧
      (Nat.gcd r_c (d * k_c) = Nat.gcd r_c p ∧
       (1 ≤ k_c →
         Nat.gcd (r_c + 1) (d * k_c - 1) = Nat.gcd (r_c + 1) p ∧
         Nat.gcd (2 * r_c + 1) (2 * d * k_c - 1) = Nat.gcd (2 * r_c + 1) p)))) ∧
    -- 2. Explicit quotient-remainder joint GCDs for all 8 shared-U pairs
    ((Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
        (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃))) =
        Nat.gcd (Nat.gcd t_a (2 * r_c + 1)) (Nat.gcd q (2 * p + (d + 1))) ∧
      Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)))
        (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃))) =
        Nat.gcd (Nat.gcd (t_a + 1) (2 * r_c + 1)) (Nat.gcd q (2 * p + (d + 1))) ∧
      Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
        (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d))) =
        Nat.gcd (Nat.gcd (2 * t_a + 1) r_c) (Nat.gcd q (2 * p + d)) ∧
      Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)))
        (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃))) =
        Nat.gcd (Nat.gcd (2 * t_a + 1) (r_c + 1)) (Nat.gcd q (2 * p + (d + 2)))) ∧
     ((d + 1 ≤ 2 * p →
         Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd tbar_a (2 * u_c + 1)) (Nat.gcd q (2 * p - (d + 1))) ∧
         Nat.gcd (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (tbar_a + 1) (2 * u_c + 1)) (Nat.gcd q (2 * p - (d + 1)))) ∧
      (d ≤ 2 * p →
         Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))) =
           Nat.gcd (Nat.gcd (2 * tbar_a + 1) u_c) (Nat.gcd q (2 * p - d))) ∧
      (d + 2 ≤ 2 * p →
         Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * tbar_a + 1) (u_c + 1)) (Nat.gcd q (2 * p - (d + 2)))))) ∧
    -- 3. Explicit quotient-remainder joint GCDs for all 8 shared-W pairs
    ((((b ≤ q ∧ 1 ≤ q ∧ b ≤ 2 * q ∧ b + 1 ≤ 2 * q) ∧
       Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
         (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d))) =
         Nat.gcd (Nat.gcd (2 * tbar_a + 1) u_c) (Nat.gcd p (2 * q - (b + 1))) ∧
       Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)))
         (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃))) =
         Nat.gcd (Nat.gcd (2 * tbar_a + 1) (u_c + 1)) (Nat.gcd p (2 * q - (b + 1))) ∧
       Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
         (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃))) =
         Nat.gcd (Nat.gcd tbar_a (2 * u_c + 1)) (Nat.gcd p (2 * q - b))) ∧
      (b + 2 ≤ 2 * q →
         Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃))) =
           Nat.gcd (Nat.gcd (tbar_a + 1) (2 * u_c + 1)) (Nat.gcd p (2 * q - (b + 2))))) ∧
     (Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)))
        (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))) =
        Nat.gcd (Nat.gcd (2 * t_a + 1) r_c) (Nat.gcd p (2 * q + (b + 1))) ∧
      (k_c = 0 →
         Nat.Coprime
           (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) ∧
         Nat.Coprime
           (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)))) ∧
      (1 ≤ k_c →
         Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * t_a + 1) (r_c + 1)) (Nat.gcd p (2 * q + (b + 1))) ∧
         Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd t_a (2 * r_c + 1)) (Nat.gcd p (2 * q + b)) ∧
         Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (t_a + 1) (2 * r_c + 1)) (Nat.gcd p (2 * q + (b + 2)))))) := by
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
  have h_2bqa_pos : 1 ≤ 2 * b * q_a := by
    have h_le : b * q_a ≤ 2 * b * q_a := by
      calc b * q_a ≤ b * q_a + b * q_a := Nat.le_add_right _ _
        _ = 2 * b * q_a := by ring
    exact le_trans h_bqa_pos h_le
  have h_2bqa1 : (2 * b * q_a - 1) + 1 = 2 * b * q_a := Nat.sub_add_cancel h_2bqa_pos
  -- Extract anti-diagonal coordinate GCDs from Theorem 288
  have h_288 := three_layer_inter_layer_lattice_coord_gcds_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cg_02_1 : Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂))
      (2 * (s_a * b) + (2 * z_c * d + P₃)) = Nat.gcd t_a (2 * r_c + 1) := h_288.1.1.2.1.1
  have h_cg_02_2 : Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂))
      (2 * (sbar_a * b) + (2 * s_c * d + P₃)) = Nat.gcd tbar_a (2 * u_c + 1) := h_288.1.1.2.1.2
  have h_cg_20_1 : Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d))
      ((2 * s_a * b + Q₃) + 2 * (z_c * d)) = Nat.gcd (2 * t_a + 1) r_c := h_288.1.1.2.2.1
  have h_cg_20_2 : Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d))
      ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)) = Nat.gcd (2 * tbar_a + 1) u_c := h_288.1.1.2.2.2
  have h_cg_12_1 : Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂))
      (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)) = Nat.gcd (t_a + 1) (2 * r_c + 1) := h_288.1.2.1.1
  have h_cg_12_2 : Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂))
      (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)) = Nat.gcd (tbar_a + 1) (2 * u_c + 1) := h_288.1.2.1.2
  have h_cg_21_1 : Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂))
      ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)) = Nat.gcd (2 * t_a + 1) (r_c + 1) := h_288.1.2.2.1
  have h_cg_21_2 : Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂))
      ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)) = Nat.gcd (2 * tbar_a + 1) (u_c + 1) := h_288.1.2.2.2
  clear h_288
  -- Extract shared-summand bridges and joint GCDs from Theorem 304
  have h_304 := three_layer_shared_summand_bridges_and_joint_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_br_U := h_304.1.1
  have h_br_W := h_304.1.2
  have h_u20_sh := h_304.2.2.1.2.1
  have h_u21_sh := h_304.2.2.1.2.2.1
  have h_u22_0_sh := h_304.2.2.1.2.2.2.1
  have h_u22_1_sh := h_304.2.2.1.2.2.2.2
  have h_w20_sh := h_304.2.2.2.2.1
  have h_w21_sh := h_304.2.2.2.2.2.1
  have h_w22_0_sh := h_304.2.2.2.2.2.2.1
  have h_w22_1_sh := h_304.2.2.2.2.2.2.2
  clear h_304
  -- Extract shifted coordinate GCDs from Theorem 305 and Theorem 306
  have h_305 := three_layer_convergent_shifted_cofactor_gcds_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_305_U := h_305.2.1
  have h_305_W := h_305.2.2
  clear h_305
  have h_306 := three_layer_subtractive_convergent_shifted_cofactor_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_306_U := h_306.1.2
  have h_306_W1 := h_306.2.1.2
  have h_306_W2_0 := h_306.2.2.1
  have h_306_W2_1 := h_306.2.2.2
  clear h_306
  -- Universal oddness and GCD collapse helpers
  have h_odd_K : ∀ m : ℕ, Nat.Coprime 2 (2 * m + 1) := by
    intro m
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hm : Nat.gcd 2 (2 * m + 1) ∣ 2 * m :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left 2 (2 * m + 1)) m
    exact (Nat.dvd_add_right hm).mp (Nat.gcd_dvd_right 2 (2 * m + 1))
  have h_gcd_odd_2v : ∀ m v : ℕ, Nat.gcd (2 * m + 1) (2 * v) = Nat.gcd (2 * m + 1) v := by
    intro m v
    rw [Nat.gcd_comm, (h_odd_K m).gcd_mul_left_cancel v, Nat.gcd_comm]
  have h_gcd_add_collapse : ∀ A B C : ℕ, A + B = C → Nat.gcd B A = Nat.gcd B C := by
    intro A B C hABC
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left B A)
        (hABC ▸ dvd_add (Nat.gcd_dvd_right B A) (Nat.gcd_dvd_left B A))
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left B C)
        ((Nat.dvd_add_left (Nat.gcd_dvd_left B C)).mp (hABC.symm ▸ Nat.gcd_dvd_right B C))
  have h_comb_T_M : ∀ T R M Q K : ℕ,
      Nat.gcd T M = Nat.gcd T Q →
      Nat.gcd (Nat.gcd T R) (Nat.gcd M K) =
        Nat.gcd (Nat.gcd T R) (Nat.gcd Q K) := by
    intro T R M Q K hTM
    rw [← Nat.gcd_assoc, Nat.gcd_comm (Nat.gcd T R) M,
        ← Nat.gcd_assoc M T R, Nat.gcd_comm M T, hTM,
        Nat.gcd_assoc T Q R, Nat.gcd_comm Q R, ← Nat.gcd_assoc T R Q, Nat.gcd_assoc]
  have h_comb_T_2M : ∀ T m M Q K : ℕ,
      Nat.gcd T M = Nat.gcd T Q →
      Nat.gcd (Nat.gcd T (2 * m + 1)) (Nat.gcd (2 * M) K) =
        Nat.gcd (Nat.gcd T (2 * m + 1)) (Nat.gcd Q K) := by
    intro T m M Q K hTM
    have h_odd : Nat.Coprime 2 (Nat.gcd T (2 * m + 1)) :=
      (h_odd_K m).coprime_dvd_right (Nat.gcd_dvd_right T (2 * m + 1))
    rw [← Nat.gcd_assoc, Nat.gcd_comm _ (2 * M), h_odd.gcd_mul_left_cancel M,
        Nat.gcd_comm M _, Nat.gcd_assoc]
    exact h_comb_T_M T (2 * m + 1) M Q K hTM
  have h_comb_R_M : ∀ T R M P K : ℕ,
      Nat.gcd R M = Nat.gcd R P →
      Nat.gcd (Nat.gcd T R) (Nat.gcd M K) =
        Nat.gcd (Nat.gcd T R) (Nat.gcd P K) := by
    intro T R M P K hRM
    rw [Nat.gcd_comm T R, h_comb_T_M R T M P K hRM, Nat.gcd_comm R T]
  have h_comb_R_2M : ∀ m R M P K : ℕ,
      Nat.gcd R M = Nat.gcd R P →
      Nat.gcd (Nat.gcd (2 * m + 1) R) (Nat.gcd (2 * M) K) =
        Nat.gcd (Nat.gcd (2 * m + 1) R) (Nat.gcd P K) := by
    intro m R M P K hRM
    rw [Nat.gcd_comm (2 * m + 1) R, h_comb_T_2M R m M P K hRM, Nat.gcd_comm R (2 * m + 1)]
  have h_gcd_2sum_right : ∀ A_w A_s B_w B_s C_w C_s : ℕ,
      A_w + B_w = 2 * C_w → A_s + B_s = 2 * C_s →
      Nat.Coprime 2 (Nat.gcd B_w B_s) →
      Nat.gcd (Nat.gcd A_w A_s) (Nat.gcd B_w B_s) =
        Nat.gcd (Nat.gcd B_w B_s) (Nat.gcd C_w C_s) := by
    intro A_w A_s B_w B_s C_w C_s h_w h_s h_odd
    have h_2C : Nat.gcd (Nat.gcd A_w A_s) (Nat.gcd B_w B_s) =
        Nat.gcd (Nat.gcd B_w B_s) (2 * Nat.gcd C_w C_s) := by
      rw [← Nat.gcd_mul_left 2 C_w C_s]
      apply Nat.dvd_antisymm
      · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_gcd ?_ ?_)
        · rw [← h_w]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left A_w A_s))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left B_w B_s))
        · rw [← h_s]
          exact dvd_add
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right A_w A_s))
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right B_w B_s))
      · refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.gcd_dvd_left _ _)
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left B_w B_s))).mp
            (h_w.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_left
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right B_w B_s))).mp
            (h_s.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    rw [h_2C, Nat.gcd_comm, h_odd.gcd_mul_left_cancel (Nat.gcd C_w C_s), Nat.gcd_comm]
  -- 1. All 12 universal quotient-remainder GCD collapse laws
  have h_col_ta_0 : Nat.gcd t_a (b * q_a) = Nat.gcd t_a q :=
    h_gcd_add_collapse (b * q_a) t_a q h_bqa_ta
  have h_col_ta_1 : Nat.gcd (t_a + 1) (b * q_a - 1) = Nat.gcd (t_a + 1) q :=
    h_gcd_add_collapse (b * q_a - 1) (t_a + 1) q (by
      calc (b * q_a - 1) + (t_a + 1) = ((b * q_a - 1) + 1) + t_a := by ring
        _ = b * q_a + t_a := by rw [h_bqa1]
        _ = q := h_bqa_ta)
  have h_col_ta_2 : Nat.gcd (2 * t_a + 1) (2 * b * q_a - 1) = Nat.gcd (2 * t_a + 1) q := by
    rw [h_gcd_add_collapse (2 * b * q_a - 1) (2 * t_a + 1) (2 * q) (by
          calc (2 * b * q_a - 1) + (2 * t_a + 1)
              = ((2 * b * q_a - 1) + 1) + 2 * t_a := by ring
            _ = 2 * b * q_a + 2 * t_a := by rw [h_2bqa1]
            _ = 2 * (b * q_a + t_a) := by ring
            _ = 2 * q := by rw [h_bqa_ta]),
        h_gcd_odd_2v t_a q]
  have h_col_tbar_0 : Nat.gcd tbar_a (b * (q_a + 1)) = Nat.gcd tbar_a q :=
    (h_gcd_add_collapse q tbar_a (b * (q_a + 1)) h_tbar_add).symm
  have h_col_tbar_1 : Nat.gcd (tbar_a + 1) (b * (q_a + 1) + 1) = Nat.gcd (tbar_a + 1) q :=
    (h_gcd_add_collapse q (tbar_a + 1) (b * (q_a + 1) + 1) (by
      calc q + (tbar_a + 1) = (q + tbar_a) + 1 := by ring
        _ = b * (q_a + 1) + 1 := by rw [h_tbar_add])).symm
  have h_col_tbar_2 : Nat.gcd (2 * tbar_a + 1) (2 * b * (q_a + 1) + 1) =
      Nat.gcd (2 * tbar_a + 1) q := by
    rw [(h_gcd_add_collapse (2 * q) (2 * tbar_a + 1) (2 * b * (q_a + 1) + 1) (by
          calc 2 * q + (2 * tbar_a + 1) = 2 * (q + tbar_a) + 1 := by ring
            _ = 2 * (b * (q_a + 1)) + 1 := by rw [h_tbar_add]
            _ = 2 * b * (q_a + 1) + 1 := by ring)).symm,
        h_gcd_odd_2v tbar_a q]
  have h_col_uc_0 : Nat.gcd u_c (d * p_c) = Nat.gcd u_c p :=
    (h_gcd_add_collapse p u_c (d * p_c) h_p_uc).symm
  have h_col_uc_1 : Nat.gcd (u_c + 1) (d * p_c + 1) = Nat.gcd (u_c + 1) p :=
    (h_gcd_add_collapse p (u_c + 1) (d * p_c + 1) (by
      calc p + (u_c + 1) = (p + u_c) + 1 := by ring
        _ = d * p_c + 1 := by rw [h_p_uc])).symm
  have h_col_uc_2 : Nat.gcd (2 * u_c + 1) (2 * d * p_c + 1) = Nat.gcd (2 * u_c + 1) p := by
    rw [(h_gcd_add_collapse (2 * p) (2 * u_c + 1) (2 * d * p_c + 1) (by
          calc 2 * p + (2 * u_c + 1) = 2 * (p + u_c) + 1 := by ring
            _ = 2 * (d * p_c) + 1 := by rw [h_p_uc]
            _ = 2 * d * p_c + 1 := by ring)).symm,
        h_gcd_odd_2v u_c p]
  have h_col_rc_0 : Nat.gcd r_c (d * k_c) = Nat.gcd r_c p :=
    h_gcd_add_collapse (d * k_c) r_c p h_rc_add
  have h_col_rc_pos : 1 ≤ k_c →
      Nat.gcd (r_c + 1) (d * k_c - 1) = Nat.gcd (r_c + 1) p ∧
      Nat.gcd (2 * r_c + 1) (2 * d * k_c - 1) = Nat.gcd (2 * r_c + 1) p := by
    intro hkc1
    have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc1
    have h_dkc1 : (d * k_c - 1) + 1 = d * k_c := Nat.sub_add_cancel h_dkc_pos
    have h_2dkc_pos : 1 ≤ 2 * d * k_c := by
      have h_le : d * k_c ≤ 2 * d * k_c := by
        calc d * k_c ≤ d * k_c + d * k_c := Nat.le_add_right _ _
          _ = 2 * d * k_c := by ring
      exact le_trans h_dkc_pos h_le
    have h_2dkc1 : (2 * d * k_c - 1) + 1 = 2 * d * k_c := Nat.sub_add_cancel h_2dkc_pos
    refine ⟨?_, ?_⟩
    · exact h_gcd_add_collapse (d * k_c - 1) (r_c + 1) p (by
        calc (d * k_c - 1) + (r_c + 1) = ((d * k_c - 1) + 1) + r_c := by ring
          _ = d * k_c + r_c := by rw [h_dkc1]
          _ = p := h_rc_add)
    · rw [h_gcd_add_collapse (2 * d * k_c - 1) (2 * r_c + 1) (2 * p) (by
            calc (2 * d * k_c - 1) + (2 * r_c + 1)
                = ((2 * d * k_c - 1) + 1) + 2 * r_c := by ring
              _ = 2 * d * k_c + 2 * r_c := by rw [h_2dkc1]
              _ = 2 * (d * k_c + r_c) := by ring
              _ = 2 * p := by rw [h_rc_add]),
          h_gcd_odd_2v r_c p]
  -- 2. Explicit quotient-remainder joint GCDs for all 8 shared-U pairs
  have h_part2 :
      (Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
        (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃))) =
        Nat.gcd (Nat.gcd t_a (2 * r_c + 1)) (Nat.gcd q (2 * p + (d + 1))) ∧
      Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)))
        (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃))) =
        Nat.gcd (Nat.gcd (t_a + 1) (2 * r_c + 1)) (Nat.gcd q (2 * p + (d + 1))) ∧
      Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
        (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d))) =
        Nat.gcd (Nat.gcd (2 * t_a + 1) r_c) (Nat.gcd q (2 * p + d)) ∧
      Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)))
        (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃))) =
        Nat.gcd (Nat.gcd (2 * t_a + 1) (r_c + 1)) (Nat.gcd q (2 * p + (d + 2)))) ∧
     ((d + 1 ≤ 2 * p →
         Nat.gcd (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd tbar_a (2 * u_c + 1)) (Nat.gcd q (2 * p - (d + 1))) ∧
         Nat.gcd (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (tbar_a + 1) (2 * u_c + 1)) (Nat.gcd q (2 * p - (d + 1)))) ∧
      (d ≤ 2 * p →
         Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))) =
           Nat.gcd (Nat.gcd (2 * tbar_a + 1) u_c) (Nat.gcd q (2 * p - d))) ∧
      (d + 2 ≤ 2 * p →
         Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * tbar_a + 1) (u_c + 1)) (Nat.gcd q (2 * p - (d + 2))))) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨fun hd1 => ⟨?_, ?_⟩, fun hd0 => ?_, fun hd2 => ?_⟩⟩
    · rw [h_gcd_2sum_right _ _ _ _ _ _
            (h_br_U (w_a * b) (s_a * b)).2.1.1 (h_br_U (w_a * b) (s_a * b)).2.1.2
            (h_cg_02_1 ▸ (h_odd_K r_c).coprime_dvd_right (Nat.gcd_dvd_right t_a (2 * r_c + 1))),
          h_cg_02_1, (h_305_U (d + 1)).1.2.1,
          show 2 * b * q_a = 2 * (b * q_a) by ring]
      exact h_comb_T_2M t_a r_c (b * q_a) q (2 * p + (d + 1)) h_col_ta_0
    · rw [h_gcd_2sum_right _ _ _ _ _ _
            (h_br_U (w_a * b + Q₂) (s_a * b + Q₃)).2.1.1 (h_br_U (w_a * b + Q₂) (s_a * b + Q₃)).2.1.2
            (h_cg_12_1 ▸ (h_odd_K r_c).coprime_dvd_right (Nat.gcd_dvd_right (t_a + 1) (2 * r_c + 1))),
          h_cg_12_1, (h_305_U (d + 1)).1.2.2]
      exact h_comb_T_2M (t_a + 1) r_c (b * q_a - 1) q (2 * p + (d + 1)) h_col_ta_1
    · rw [h_gcd_2sum_right _ _ _ _ _ _
            (h_br_U (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)).2.2.1.1
            (h_br_U (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)).2.2.1.2
            (h_cg_20_1 ▸ (h_odd_K t_a).coprime_dvd_right (Nat.gcd_dvd_left (2 * t_a + 1) r_c)),
          h_cg_20_1, (h_305_U d).1.1.2.2]
      exact h_comb_T_M (2 * t_a + 1) r_c (2 * b * q_a - 1) q (2 * p + d) h_col_ta_2
    · rw [h_gcd_2sum_right _ _ _ _ _ _
            (h_br_U (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)).2.2.2.1
            (h_br_U (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)).2.2.2.2
            (h_cg_21_1 ▸ (h_odd_K t_a).coprime_dvd_right (Nat.gcd_dvd_left (2 * t_a + 1) (r_c + 1))),
          h_cg_21_1, (h_305_U (d + 2)).1.1.2.2]
      exact h_comb_T_M (2 * t_a + 1) (r_c + 1) (2 * b * q_a - 1) q (2 * p + (d + 2)) h_col_ta_2
    · rw [h_u20_sh, h_cg_02_2, (h_306_U (d + 1) hd1).2.1,
          Nat.gcd_comm (2 * p - (d + 1)) _,
          show 2 * b * (q_a + 1) = 2 * (b * (q_a + 1)) by ring]
      exact h_comb_T_2M tbar_a u_c (b * (q_a + 1)) q (2 * p - (d + 1)) h_col_tbar_0
    · rw [h_u21_sh, h_cg_12_2, (h_306_U (d + 1) hd1).2.2,
          Nat.gcd_comm (2 * p - (d + 1)) _]
      exact h_comb_T_2M (tbar_a + 1) u_c (b * (q_a + 1) + 1) q (2 * p - (d + 1)) h_col_tbar_1
    · rw [h_u22_0_sh, h_cg_20_2, (h_306_U d hd0).1,
          Nat.gcd_comm (2 * p - d) _]
      exact h_comb_T_M (2 * tbar_a + 1) u_c (2 * b * (q_a + 1) + 1) q (2 * p - d) h_col_tbar_2
    · rw [h_u22_1_sh, h_cg_21_2, (h_306_U (d + 2) hd2).1,
          Nat.gcd_comm (2 * p - (d + 2)) _]
      exact h_comb_T_M (2 * tbar_a + 1) (u_c + 1) (2 * b * (q_a + 1) + 1) q (2 * p - (d + 2)) h_col_tbar_2
  -- 3. Explicit quotient-remainder joint GCDs for all 8 shared-W pairs
  have h_b_le_q : b ≤ q := by
    calc b = b * 1 := (Nat.mul_one b).symm
      _ ≤ b * q_a := Nat.mul_le_mul_left b hqa_pos
      _ ≤ b * q_a + t_a := Nat.le_add_right _ _
      _ = q := h_bqa_ta
  have h_1_le_q : 1 ≤ q := le_trans hb_pos h_b_le_q
  have h_b_le_2q : b ≤ 2 * q := by
    calc b ≤ q := h_b_le_q
      _ ≤ q + q := Nat.le_add_right q q
      _ = 2 * q := by ring
  have h_b1_le_2q : b + 1 ≤ 2 * q := by
    calc b + 1 ≤ q + q := Nat.add_le_add h_b_le_q h_1_le_q
      _ = 2 * q := by ring
  have h_part3 :
      (((b ≤ q ∧ 1 ≤ q ∧ b ≤ 2 * q ∧ b + 1 ≤ 2 * q) ∧
       Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d)) ((2 * s_a * b + Q₃) + 2 * (s_c * d)))
         (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d))) =
         Nat.gcd (Nat.gcd (2 * tbar_a + 1) u_c) (Nat.gcd p (2 * q - (b + 1))) ∧
       Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (s_c * d + P₃)))
         (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (s_c * d + P₃))) =
         Nat.gcd (Nat.gcd (2 * tbar_a + 1) (u_c + 1)) (Nat.gcd p (2 * q - (b + 1))) ∧
       Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * w_c * d + P₂)) (2 * (s_a * b) + (2 * s_c * d + P₃)))
         (Nat.gcd (2 * (wbar_a * b) + (2 * w_c * d + P₂)) (2 * (sbar_a * b) + (2 * s_c * d + P₃))) =
         Nat.gcd (Nat.gcd tbar_a (2 * u_c + 1)) (Nat.gcd p (2 * q - b))) ∧
      (b + 2 ≤ 2 * q →
         Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * s_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * w_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * s_c * d + P₃))) =
           Nat.gcd (Nat.gcd (tbar_a + 1) (2 * u_c + 1)) (Nat.gcd p (2 * q - (b + 2))))) ∧
     (Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d)) ((2 * s_a * b + Q₃) + 2 * (z_c * d)))
        (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d))) =
        Nat.gcd (Nat.gcd (2 * t_a + 1) r_c) (Nat.gcd p (2 * q + (b + 1))) ∧
      (k_c = 0 →
         Nat.Coprime
           (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) ∧
         Nat.Coprime
           (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃)))) ∧
      (1 ≤ k_c →
         Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * s_a * b + Q₃) + 2 * (z_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + 2 * (v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + 2 * (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * t_a + 1) (r_c + 1)) (Nat.gcd p (2 * q + (b + 1))) ∧
         Nat.gcd (Nat.gcd (2 * (w_a * b) + (2 * v_c * d + P₂)) (2 * (s_a * b) + (2 * z_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b) + (2 * v_c * d + P₂)) (2 * (sbar_a * b) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd t_a (2 * r_c + 1)) (Nat.gcd p (2 * q + b)) ∧
         Nat.gcd (Nat.gcd (2 * (w_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (s_a * b + Q₃) + (2 * z_c * d + P₃)))
           (Nat.gcd (2 * (wbar_a * b + Q₂) + (2 * v_c * d + P₂)) (2 * (sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (t_a + 1) (2 * r_c + 1)) (Nat.gcd p (2 * q + (b + 2))))) := by
    refine ⟨⟨⟨⟨h_b_le_q, h_1_le_q, h_b_le_2q, h_b1_le_2q⟩, ?_, ?_, ?_⟩, fun hb2 => ?_⟩,
            ⟨?_, fun hkc0 => ⟨?_, ?_⟩, fun hkc1 => ⟨?_, ?_, ?_⟩⟩⟩
    · rw [h_gcd_2sum_right _ _ _ _ _ _
            (h_br_W (w_c * d) (s_c * d)).2.1.1 (h_br_W (w_c * d) (s_c * d)).2.1.2
            (h_cg_20_2 ▸ (h_odd_K tbar_a).coprime_dvd_right (Nat.gcd_dvd_left (2 * tbar_a + 1) u_c)),
          h_cg_20_2, (h_306_W1 (b + 1) h_b1_le_2q).2.1,
          Nat.gcd_comm (2 * q - (b + 1)) _,
          show 2 * d * p_c = 2 * (d * p_c) by ring]
      exact h_comb_R_2M tbar_a u_c (d * p_c) p (2 * q - (b + 1)) h_col_uc_0
    · rw [h_gcd_2sum_right _ _ _ _ _ _
            (h_br_W (w_c * d + P₂) (s_c * d + P₃)).2.1.1 (h_br_W (w_c * d + P₂) (s_c * d + P₃)).2.1.2
            (h_cg_21_2 ▸ (h_odd_K tbar_a).coprime_dvd_right (Nat.gcd_dvd_left (2 * tbar_a + 1) (u_c + 1))),
          h_cg_21_2, (h_306_W1 (b + 1) h_b1_le_2q).2.2,
          Nat.gcd_comm (2 * q - (b + 1)) _]
      exact h_comb_R_2M tbar_a (u_c + 1) (d * p_c + 1) p (2 * q - (b + 1)) h_col_uc_1
    · rw [h_gcd_2sum_right _ _ _ _ _ _
            (h_br_W (2 * w_c * d + P₂) (2 * s_c * d + P₃)).2.2.1.1
            (h_br_W (2 * w_c * d + P₂) (2 * s_c * d + P₃)).2.2.1.2
            (h_cg_02_2 ▸ (h_odd_K u_c).coprime_dvd_right (Nat.gcd_dvd_right tbar_a (2 * u_c + 1))),
          h_cg_02_2, (h_306_W1 b h_b_le_2q).1,
          Nat.gcd_comm (2 * q - b) _]
      exact h_comb_R_M tbar_a (2 * u_c + 1) (2 * d * p_c + 1) p (2 * q - b) h_col_uc_2
    · rw [h_gcd_2sum_right _ _ _ _ _ _
            (h_br_W (2 * w_c * d + P₂) (2 * s_c * d + P₃)).2.2.2.1
            (h_br_W (2 * w_c * d + P₂) (2 * s_c * d + P₃)).2.2.2.2
            (h_cg_12_2 ▸ (h_odd_K u_c).coprime_dvd_right (Nat.gcd_dvd_right (tbar_a + 1) (2 * u_c + 1))),
          h_cg_12_2, (h_306_W1 (b + 2) hb2).1,
          Nat.gcd_comm (2 * q - (b + 2)) _]
      exact h_comb_R_M (tbar_a + 1) (2 * u_c + 1) (2 * d * p_c + 1) p (2 * q - (b + 2)) h_col_uc_2
    · rw [h_w20_sh, h_cg_20_1, (h_305_W (b + 1)).1.2,
          show 2 * d * k_c = 2 * (d * k_c) by ring]
      exact h_comb_R_2M t_a r_c (d * k_c) p (2 * q + (b + 1)) h_col_rc_0
    · rw [Nat.Coprime, h_w22_0_sh, (h_306_W2_0 hkc0 b).2, Nat.gcd_one_right]
    · rw [Nat.Coprime, h_w22_1_sh, (h_306_W2_0 hkc0 (b + 2)).2, Nat.gcd_one_right]
    · rw [h_w21_sh, h_cg_21_1, (h_306_W2_1 hkc1 (b + 1)).2.2]
      exact h_comb_R_2M t_a (r_c + 1) (d * k_c - 1) p (2 * q + (b + 1)) (h_col_rc_pos hkc1).1
    · rw [h_w22_0_sh, h_cg_02_1, (h_306_W2_1 hkc1 b).2.1]
      exact h_comb_R_M t_a (2 * r_c + 1) (2 * d * k_c - 1) p (2 * q + b) (h_col_rc_pos hkc1).2
    · rw [h_w22_1_sh, h_cg_12_1, (h_306_W2_1 hkc1 (b + 2)).2.1]
      exact h_comb_R_M (t_a + 1) (2 * r_c + 1) (2 * d * k_c - 1) p (2 * q + (b + 2)) (h_col_rc_pos hkc1).2
  exact ⟨⟨⟨⟨h_col_ta_0, h_col_ta_1, h_col_ta_2⟩,
           ⟨h_col_tbar_0, h_col_tbar_1, h_col_tbar_2⟩⟩,
          ⟨⟨h_col_uc_0, h_col_uc_1, h_col_uc_2⟩,
           ⟨h_col_rc_0, h_col_rc_pos⟩⟩⟩,
         h_part2, h_part3⟩

/-- **Three-Layer Mixed Layer-(0,1)/Layer-(1,0) Cross-Branch Bridges and Explicit Doubled-Quotient GCDs (Theorem 308)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`,
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Universal Doubled-Quotient Parity-Shifted GCD Collapse Laws**:
   - `gcd(t_a, 2 * b * q_a - 1) = gcd(t_a, 2 * q - 1)` and `gcd(t_a + 1, 2 * b * q_a - 1) = gcd(t_a + 1, 2 * q + 1)`,
   - `gcd(tbar_a, 2 * b * (q_a + 1) + 1) = gcd(tbar_a, 2 * q + 1)` and `gcd(tbar_a + 1, 2 * b * (q_a + 1) + 1) = gcd(tbar_a + 1, 2 * q - 1)`,
   - `gcd(u_c, 2 * d * p_c + 1) = gcd(u_c, 2 * p + 1)` and `gcd(u_c + 1, 2 * d * p_c + 1) = gcd(u_c + 1, 2 * p - 1)`,
   - Under `1 ≤ k_c`, `gcd(r_c, 2 * d * k_c - 1) = gcd(r_c, 2 * p - 1)` and `gcd(r_c + 1, 2 * d * k_c - 1) = gcd(r_c + 1, 2 * p + 1)`.
2. **All 4 Mixed Layer-(0, 1)/Layer-(1, 0) Shared-`U` Branch Joint GCDs**:
   - `gcd(gcd(U₁⁰ + W₁°), gcd(U₁° + W₂⁰)) = gcd(gcd(t_a + 1, r_c), gcd(2 * q + 1, 2 * p + (d + 1)))`,
   - `gcd(gcd(U₁⁰ + W₂°), gcd(U₁° + W₁⁰)) = gcd(gcd(t_a, r_c + 1), gcd(2 * q - 1, 2 * p + (d + 1)))`,
   - Under `d + 1 ≤ 2 * p`, `gcd(gcd(U₂⁰ + W₁°), gcd(U₂° + W₂⁰)) = gcd(gcd(tbar_a, u_c + 1), gcd(2 * q + 1, 2 * p - (d + 1)))` and `gcd(gcd(U₂⁰ + W₂°), gcd(U₂° + W₁⁰)) = gcd(gcd(tbar_a + 1, u_c), gcd(2 * q - 1, 2 * p - (d + 1)))`.
3. **All 4 Mixed Layer-(0, 1)/Layer-(1, 0) Shared-`W` Branch Joint GCDs**:
   - `gcd(gcd(U₁⁰ + W₁°), gcd(U₂° + W₁⁰)) = gcd(gcd(tbar_a + 1, u_c), gcd(2 * p + 1, 2 * q - (b + 1)))`,
   - `gcd(gcd(U₂⁰ + W₁°), gcd(U₁° + W₁⁰)) = gcd(gcd(tbar_a, u_c + 1), gcd(2 * p - 1, 2 * q - (b + 1)))`,
   - Under `k_c = 0`, `Coprime (gcd(U₁⁰ + W₂°)) (gcd(U₂° + W₂⁰))` and `Coprime (gcd(U₂⁰ + W₂°)) (gcd(U₁° + W₂⁰))`,
   - Under `1 ≤ k_c`, `gcd(gcd(U₁⁰ + W₂°), gcd(U₂° + W₂⁰)) = gcd(gcd(t_a, r_c + 1), gcd(2 * p + 1, 2 * q + (b + 1)))` and `gcd(gcd(U₂⁰ + W₂°), gcd(U₁° + W₂⁰)) = gcd(gcd(t_a + 1, r_c), gcd(2 * p - 1, 2 * q + (b + 1)))`. -/
theorem three_layer_mixed_layer_zero_one_cross_branch_bridges_and_gcds_of_lt_Q₃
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
    -- 1. All 8 universal doubled-quotient parity-shifted GCD collapse laws
    (((Nat.gcd t_a (2 * b * q_a - 1) = Nat.gcd t_a (2 * q - 1) ∧
       Nat.gcd (t_a + 1) (2 * b * q_a - 1) = Nat.gcd (t_a + 1) (2 * q + 1)) ∧
      (Nat.gcd tbar_a (2 * b * (q_a + 1) + 1) = Nat.gcd tbar_a (2 * q + 1) ∧
       Nat.gcd (tbar_a + 1) (2 * b * (q_a + 1) + 1) = Nat.gcd (tbar_a + 1) (2 * q - 1))) ∧
     ((Nat.gcd u_c (2 * d * p_c + 1) = Nat.gcd u_c (2 * p + 1) ∧
       Nat.gcd (u_c + 1) (2 * d * p_c + 1) = Nat.gcd (u_c + 1) (2 * p - 1)) ∧
      (1 ≤ k_c →
         Nat.gcd r_c (2 * d * k_c - 1) = Nat.gcd r_c (2 * p - 1) ∧
         Nat.gcd (r_c + 1) (2 * d * k_c - 1) = Nat.gcd (r_c + 1) (2 * p + 1)))) ∧
    -- 2. All 4 mixed Layer-(0, 1)/Layer-(1, 0) shared-U branch joint GCDs
    ((Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃)))
        (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d)) =
        Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd (2 * q + 1) (2 * p + (d + 1))) ∧
      Nat.gcd (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)))
        (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d)) =
        Nat.gcd (Nat.gcd t_a (r_c + 1)) (Nat.gcd (2 * q - 1) (2 * p + (d + 1)))) ∧
     (d + 1 ≤ 2 * p →
        Nat.gcd (Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃)))
          (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) =
          Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd (2 * q + 1) (2 * p - (d + 1))) ∧
        Nat.gcd (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃)))
          (Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d)) =
          Nat.gcd (Nat.gcd (tbar_a + 1) u_c) (Nat.gcd (2 * q - 1) (2 * p - (d + 1))))) ∧
    -- 3. All 4 mixed Layer-(0, 1)/Layer-(1, 0) shared-W branch joint GCDs
    ((Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃)))
        (Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d)) =
        Nat.gcd (Nat.gcd (tbar_a + 1) u_c) (Nat.gcd (2 * p + 1) (2 * q - (b + 1))) ∧
      Nat.gcd (Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃)))
        (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d)) =
        Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q - (b + 1)))) ∧
     ((k_c = 0 →
         Nat.Coprime
           (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)))
           (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) ∧
         Nat.Coprime
           (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃)))
           (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d))) ∧
      (1 ≤ k_c →
         Nat.gcd (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)))
           (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) =
           Nat.gcd (Nat.gcd t_a (r_c + 1)) (Nat.gcd (2 * p + 1) (2 * q + (b + 1))) ∧
         Nat.gcd (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃)))
           (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d)) =
           Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd (2 * p - 1) (2 * q + (b + 1)))))) := by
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
  have hp_pos : 1 ≤ p := by
    by_contra h_le
    have hp0 : p = 0 := Nat.le_zero.mp (Nat.not_lt.mp h_le)
    exact hp_ndvd (hp0 ▸ dvd_zero Q₂)
  have h_2p_pos : 1 ≤ 2 * p := by
    have h_le : p ≤ 2 * p := by
      calc p ≤ p + p := Nat.le_add_right p p
        _ = 2 * p := by ring
    exact le_trans hp_pos h_le
  have h_2p1 : (2 * p - 1) + 1 = 2 * p := Nat.sub_add_cancel h_2p_pos
  have h_bqa_pos : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
  have h_2bqa_pos : 1 ≤ 2 * b * q_a := by
    have h_le : b * q_a ≤ 2 * b * q_a := by
      calc b * q_a ≤ b * q_a + b * q_a := Nat.le_add_right _ _
        _ = 2 * b * q_a := by ring
    exact le_trans h_bqa_pos h_le
  have h_2bqa1 : (2 * b * q_a - 1) + 1 = 2 * b * q_a := Nat.sub_add_cancel h_2bqa_pos
  have h_b_le_q : b ≤ q := by
    calc b = b * 1 := (Nat.mul_one b).symm
      _ ≤ b * q_a := Nat.mul_le_mul_left b hqa_pos
      _ ≤ b * q_a + t_a := Nat.le_add_right _ _
      _ = q := h_bqa_ta
  have h_1_le_q : 1 ≤ q := le_trans hb_pos h_b_le_q
  have h_2q_pos : 1 ≤ 2 * q := by
    have h_le : q ≤ 2 * q := by
      calc q ≤ q + q := Nat.le_add_right q q
        _ = 2 * q := by ring
    exact le_trans h_1_le_q h_le
  have h_2q1 : (2 * q - 1) + 1 = 2 * q := Nat.sub_add_cancel h_2q_pos
  have h_b1_le_2q : b + 1 ≤ 2 * q := by
    calc b + 1 ≤ q + q := Nat.add_le_add h_b_le_q h_1_le_q
      _ = 2 * q := by ring
  -- Extract Layer-(0,1) and Layer-(1,0) anti-diagonal coordinate GCDs from Theorem 288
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
  -- Extract shared-U and shared-W bridges from Theorem 304
  have h_304 := three_layer_shared_summand_bridges_and_joint_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_br_U := h_304.1.1
  have h_br_W := h_304.1.2
  clear h_304
  -- Extract shifted coordinate GCDs from Theorem 305 and Theorem 306
  have h_305 := three_layer_convergent_shifted_cofactor_gcds_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_305_U1 := (h_305.2.1 (d + 1)).1.1.2.2
  clear h_305
  have h_306 := three_layer_subtractive_convergent_shifted_cofactor_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_306_U2 := h_306.1.2
  have h_306_W1 := (h_306.2.1.2 (b + 1) h_b1_le_2q).1
  have h_306_W2_0 := h_306.2.2.1
  have h_306_W2_1 := h_306.2.2.2
  clear h_306
  -- Universal GCD collapse and vector-sum helpers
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
  -- 1. All 8 universal doubled-quotient parity-shifted GCD collapse laws
  have h_col2_ta_0 : Nat.gcd t_a (2 * b * q_a - 1) = Nat.gcd t_a (2 * q - 1) :=
    h_gcd_add_2mul_collapse (2 * b * q_a - 1) t_a (2 * q - 1) (by
      apply Nat.add_right_cancel (m := 1)
      calc ((2 * b * q_a - 1) + 2 * t_a) + 1
          = ((2 * b * q_a - 1) + 1) + 2 * t_a := by ring
        _ = 2 * b * q_a + 2 * t_a := by rw [h_2bqa1]
        _ = 2 * (b * q_a + t_a) := by ring
        _ = 2 * q := by rw [h_bqa_ta]
        _ = (2 * q - 1) + 1 := h_2q1.symm)
  have h_col2_ta_1 : Nat.gcd (t_a + 1) (2 * b * q_a - 1) = Nat.gcd (t_a + 1) (2 * q + 1) :=
    h_gcd_add_2mul_collapse (2 * b * q_a - 1) (t_a + 1) (2 * q + 1) (by
      calc (2 * b * q_a - 1) + 2 * (t_a + 1)
          = ((2 * b * q_a - 1) + 1) + 2 * t_a + 1 := by ring
        _ = 2 * b * q_a + 2 * t_a + 1 := by rw [h_2bqa1]
        _ = 2 * (b * q_a + t_a) + 1 := by ring
        _ = 2 * q + 1 := by rw [h_bqa_ta])
  have h_col2_tbar_0 : Nat.gcd tbar_a (2 * b * (q_a + 1) + 1) = Nat.gcd tbar_a (2 * q + 1) :=
    (h_gcd_add_2mul_collapse (2 * q + 1) tbar_a (2 * b * (q_a + 1) + 1) (by
      calc (2 * q + 1) + 2 * tbar_a = 2 * (q + tbar_a) + 1 := by ring
        _ = 2 * (b * (q_a + 1)) + 1 := by rw [h_tbar_add]
        _ = 2 * b * (q_a + 1) + 1 := by ring)).symm
  have h_col2_tbar_1 : Nat.gcd (tbar_a + 1) (2 * b * (q_a + 1) + 1) =
      Nat.gcd (tbar_a + 1) (2 * q - 1) :=
    (h_gcd_add_2mul_collapse (2 * q - 1) (tbar_a + 1) (2 * b * (q_a + 1) + 1) (by
      calc (2 * q - 1) + 2 * (tbar_a + 1)
          = ((2 * q - 1) + 1) + 2 * tbar_a + 1 := by ring
        _ = 2 * q + 2 * tbar_a + 1 := by rw [h_2q1]
        _ = 2 * (q + tbar_a) + 1 := by ring
        _ = 2 * (b * (q_a + 1)) + 1 := by rw [h_tbar_add]
        _ = 2 * b * (q_a + 1) + 1 := by ring)).symm
  have h_col2_uc_0 : Nat.gcd u_c (2 * d * p_c + 1) = Nat.gcd u_c (2 * p + 1) :=
    (h_gcd_add_2mul_collapse (2 * p + 1) u_c (2 * d * p_c + 1) (by
      calc (2 * p + 1) + 2 * u_c = 2 * (p + u_c) + 1 := by ring
        _ = 2 * (d * p_c) + 1 := by rw [h_p_uc]
        _ = 2 * d * p_c + 1 := by ring)).symm
  have h_col2_uc_1 : Nat.gcd (u_c + 1) (2 * d * p_c + 1) = Nat.gcd (u_c + 1) (2 * p - 1) :=
    (h_gcd_add_2mul_collapse (2 * p - 1) (u_c + 1) (2 * d * p_c + 1) (by
      calc (2 * p - 1) + 2 * (u_c + 1)
          = ((2 * p - 1) + 1) + 2 * u_c + 1 := by ring
        _ = 2 * p + 2 * u_c + 1 := by rw [h_2p1]
        _ = 2 * (p + u_c) + 1 := by ring
        _ = 2 * (d * p_c) + 1 := by rw [h_p_uc]
        _ = 2 * d * p_c + 1 := by ring)).symm
  have h_col2_rc_pos : 1 ≤ k_c →
      Nat.gcd r_c (2 * d * k_c - 1) = Nat.gcd r_c (2 * p - 1) ∧
      Nat.gcd (r_c + 1) (2 * d * k_c - 1) = Nat.gcd (r_c + 1) (2 * p + 1) := by
    intro hkc1
    have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc1
    have h_2dkc_pos : 1 ≤ 2 * d * k_c := by
      have h_le : d * k_c ≤ 2 * d * k_c := by
        calc d * k_c ≤ d * k_c + d * k_c := Nat.le_add_right _ _
          _ = 2 * d * k_c := by ring
      exact le_trans h_dkc_pos h_le
    have h_2dkc1 : (2 * d * k_c - 1) + 1 = 2 * d * k_c := Nat.sub_add_cancel h_2dkc_pos
    refine ⟨?_, ?_⟩
    · exact h_gcd_add_2mul_collapse (2 * d * k_c - 1) r_c (2 * p - 1) (by
        apply Nat.add_right_cancel (m := 1)
        calc ((2 * d * k_c - 1) + 2 * r_c) + 1
            = ((2 * d * k_c - 1) + 1) + 2 * r_c := by ring
          _ = 2 * d * k_c + 2 * r_c := by rw [h_2dkc1]
          _ = 2 * (d * k_c + r_c) := by ring
          _ = 2 * p := by rw [h_rc_add]
          _ = (2 * p - 1) + 1 := h_2p1.symm)
    · exact h_gcd_add_2mul_collapse (2 * d * k_c - 1) (r_c + 1) (2 * p + 1) (by
        calc (2 * d * k_c - 1) + 2 * (r_c + 1)
            = ((2 * d * k_c - 1) + 1) + 2 * r_c + 1 := by ring
          _ = 2 * d * k_c + 2 * r_c + 1 := by rw [h_2dkc1]
          _ = 2 * (d * k_c + r_c) + 1 := by ring
          _ = 2 * p + 1 := by rw [h_rc_add])
  -- 2. All 4 mixed Layer-(0, 1)/Layer-(1, 0) shared-U branch joint GCDs
  have h_part2 :
      (Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃)))
        (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d)) =
        Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd (2 * q + 1) (2 * p + (d + 1))) ∧
      Nat.gcd (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)))
        (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d)) =
        Nat.gcd (Nat.gcd t_a (r_c + 1)) (Nat.gcd (2 * q - 1) (2 * p + (d + 1)))) ∧
     (d + 1 ≤ 2 * p →
        Nat.gcd (Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃)))
          (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) =
          Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd (2 * q + 1) (2 * p - (d + 1))) ∧
        Nat.gcd (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃)))
          (Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d)) =
          Nat.gcd (Nat.gcd (tbar_a + 1) u_c) (Nat.gcd (2 * q - 1) (2 * p - (d + 1)))) := by
    refine ⟨⟨?_, ?_⟩, fun hd1 => ⟨?_, ?_⟩⟩
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_U (w_a * b) (s_a * b)).1.2.2.1.1 (h_br_U (w_a * b) (s_a * b)).1.2.2.1.2,
          h_cg_10_1,
          show 2 * (w_a * b) + Q₂ = 2 * w_a * b + Q₂ by ring,
          show 2 * (s_a * b) + Q₃ = 2 * s_a * b + Q₃ by ring,
          h_305_U1]
      exact h_comb_T_M (t_a + 1) r_c (2 * b * q_a - 1) (2 * q + 1) (2 * p + (d + 1)) h_col2_ta_1
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_U (w_a * b) (s_a * b)).1.2.2.2.1 (h_br_U (w_a * b) (s_a * b)).1.2.2.2.2,
          h_cg_01_1,
          show 2 * (w_a * b) + Q₂ = 2 * w_a * b + Q₂ by ring,
          show 2 * (s_a * b) + Q₃ = 2 * s_a * b + Q₃ by ring,
          h_305_U1]
      exact h_comb_T_M t_a (r_c + 1) (2 * b * q_a - 1) (2 * q - 1) (2 * p + (d + 1)) h_col2_ta_0
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_U (wbar_a * b) (sbar_a * b)).1.2.2.1.1 (h_br_U (wbar_a * b) (sbar_a * b)).1.2.2.1.2,
          h_cg_01_2,
          show 2 * (wbar_a * b) + Q₂ = 2 * wbar_a * b + Q₂ by ring,
          show 2 * (sbar_a * b) + Q₃ = 2 * sbar_a * b + Q₃ by ring,
          (h_306_U2 (d + 1) hd1).1, Nat.gcd_comm (2 * p - (d + 1)) _]
      exact h_comb_T_M tbar_a (u_c + 1) (2 * b * (q_a + 1) + 1) (2 * q + 1) (2 * p - (d + 1)) h_col2_tbar_0
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_U (wbar_a * b) (sbar_a * b)).1.2.2.2.1 (h_br_U (wbar_a * b) (sbar_a * b)).1.2.2.2.2,
          h_cg_10_2,
          show 2 * (wbar_a * b) + Q₂ = 2 * wbar_a * b + Q₂ by ring,
          show 2 * (sbar_a * b) + Q₃ = 2 * sbar_a * b + Q₃ by ring,
          (h_306_U2 (d + 1) hd1).1, Nat.gcd_comm (2 * p - (d + 1)) _]
      exact h_comb_T_M (tbar_a + 1) u_c (2 * b * (q_a + 1) + 1) (2 * q - 1) (2 * p - (d + 1)) h_col2_tbar_1
  -- 3. All 4 mixed Layer-(0, 1)/Layer-(1, 0) shared-W branch joint GCDs
  have h_part3 :
      (Nat.gcd (Nat.gcd (w_a * b + (w_c * d + P₂)) (s_a * b + (s_c * d + P₃)))
        (Nat.gcd ((wbar_a * b + Q₂) + w_c * d) ((sbar_a * b + Q₃) + s_c * d)) =
        Nat.gcd (Nat.gcd (tbar_a + 1) u_c) (Nat.gcd (2 * p + 1) (2 * q - (b + 1))) ∧
      Nat.gcd (Nat.gcd (wbar_a * b + (w_c * d + P₂)) (sbar_a * b + (s_c * d + P₃)))
        (Nat.gcd ((w_a * b + Q₂) + w_c * d) ((s_a * b + Q₃) + s_c * d)) =
        Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q - (b + 1)))) ∧
     ((k_c = 0 →
         Nat.Coprime
           (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)))
           (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) ∧
         Nat.Coprime
           (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃)))
           (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d))) ∧
      (1 ≤ k_c →
         Nat.gcd (Nat.gcd (w_a * b + (v_c * d + P₂)) (s_a * b + (z_c * d + P₃)))
           (Nat.gcd ((wbar_a * b + Q₂) + v_c * d) ((sbar_a * b + Q₃) + z_c * d)) =
           Nat.gcd (Nat.gcd t_a (r_c + 1)) (Nat.gcd (2 * p + 1) (2 * q + (b + 1))) ∧
         Nat.gcd (Nat.gcd (wbar_a * b + (v_c * d + P₂)) (sbar_a * b + (z_c * d + P₃)))
           (Nat.gcd ((w_a * b + Q₂) + v_c * d) ((s_a * b + Q₃) + z_c * d)) =
           Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd (2 * p - 1) (2 * q + (b + 1))))) := by
    refine ⟨⟨?_, ?_⟩, ⟨fun hkc0 => ⟨?_, ?_⟩, fun hkc1 => ⟨?_, ?_⟩⟩⟩
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_W (w_c * d) (s_c * d)).1.2.2.1.1 (h_br_W (w_c * d) (s_c * d)).1.2.2.1.2,
          h_cg_10_2,
          show 2 * (w_c * d) + P₂ = 2 * w_c * d + P₂ by ring,
          show 2 * (s_c * d) + P₃ = 2 * s_c * d + P₃ by ring,
          h_306_W1, Nat.gcd_comm (2 * q - (b + 1)) _]
      exact h_comb_R_M (tbar_a + 1) u_c (2 * d * p_c + 1) (2 * p + 1) (2 * q - (b + 1)) h_col2_uc_0
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_W (w_c * d) (s_c * d)).1.2.2.2.1 (h_br_W (w_c * d) (s_c * d)).1.2.2.2.2,
          h_cg_01_2,
          show 2 * (w_c * d) + P₂ = 2 * w_c * d + P₂ by ring,
          show 2 * (s_c * d) + P₃ = 2 * s_c * d + P₃ by ring,
          h_306_W1, Nat.gcd_comm (2 * q - (b + 1)) _]
      exact h_comb_R_M tbar_a (u_c + 1) (2 * d * p_c + 1) (2 * p - 1) (2 * q - (b + 1)) h_col2_uc_1
    · rw [Nat.Coprime,
          h_gcd_sum_left _ _ _ _ _ _
            (h_br_W (v_c * d) (z_c * d)).1.2.2.1.1 (h_br_W (v_c * d) (z_c * d)).1.2.2.1.2,
          show 2 * (v_c * d) + P₂ = 2 * v_c * d + P₂ by ring,
          show 2 * (z_c * d) + P₃ = 2 * z_c * d + P₃ by ring,
          (h_306_W2_0 hkc0 (b + 1)).2, Nat.gcd_one_right]
    · rw [Nat.Coprime,
          h_gcd_sum_right _ _ _ _ _ _
            (h_br_W (v_c * d) (z_c * d)).1.2.2.2.1 (h_br_W (v_c * d) (z_c * d)).1.2.2.2.2,
          show 2 * (v_c * d) + P₂ = 2 * v_c * d + P₂ by ring,
          show 2 * (z_c * d) + P₃ = 2 * z_c * d + P₃ by ring,
          (h_306_W2_0 hkc0 (b + 1)).2, Nat.gcd_one_right]
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_W (v_c * d) (z_c * d)).1.2.2.1.1 (h_br_W (v_c * d) (z_c * d)).1.2.2.1.2,
          h_cg_01_1,
          show 2 * (v_c * d) + P₂ = 2 * v_c * d + P₂ by ring,
          show 2 * (z_c * d) + P₃ = 2 * z_c * d + P₃ by ring,
          (h_306_W2_1 hkc1 (b + 1)).2.1]
      exact h_comb_R_M t_a (r_c + 1) (2 * d * k_c - 1) (2 * p + 1) (2 * q + (b + 1)) (h_col2_rc_pos hkc1).2
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_W (v_c * d) (z_c * d)).1.2.2.2.1 (h_br_W (v_c * d) (z_c * d)).1.2.2.2.2,
          h_cg_10_1,
          show 2 * (v_c * d) + P₂ = 2 * v_c * d + P₂ by ring,
          show 2 * (z_c * d) + P₃ = 2 * z_c * d + P₃ by ring,
          (h_306_W2_1 hkc1 (b + 1)).2.1]
      exact h_comb_R_M (t_a + 1) r_c (2 * d * k_c - 1) (2 * p - 1) (2 * q + (b + 1)) (h_col2_rc_pos hkc1).1
  exact ⟨⟨⟨⟨h_col2_ta_0, h_col2_ta_1⟩, ⟨h_col2_tbar_0, h_col2_tbar_1⟩⟩,
          ⟨⟨h_col2_uc_0, h_col2_uc_1⟩, h_col2_rc_pos⟩⟩,
         h_part2, h_part3⟩

/-- **Three-Layer Layer-(2,2) Shared-Summand and Mixed Layer-(0,0)/Layer-(1,1) Cross-Branch GCDs (Theorem 309)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`,
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`,
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Universal Layer-(2,2) Shared-Summand and Mixed Layer-(0,0)/Layer-(1,1) Cross-Branch Bridges**:
   - All 6 same-layer anti-diagonal coordinate GCDs `gcd(U₁⁰ + W₂⁰) = gcd(t_a, r_c)`, `gcd(U₂⁰ + W₁⁰) = gcd(tbar_a, u_c)`, `gcd(U₁° + W₂°) = gcd(t_a + 1, r_c + 1)`, `gcd(U₂° + W₁°) = gcd(tbar_a + 1, u_c + 1)`, `gcd(U₁ + W₂) = gcd(2 * t_a + 1, 2 * r_c + 1)`, `gcd(U₂ + W₁) = gcd(2 * tbar_a + 1, 2 * u_c + 1)`,
   - Universal Layer-(2,2) shared-`U` and shared-`W` bridges `(U + W₁) + (U + W₂) = 2 * (U + (d + 1) * (P₂, P₃))` and `(U₁ + W) + (U₂ + W) = 2 * ((b + 1) * (Q₂, Q₃) + W)`,
   - Universal mixed Layer-(0,0)/Layer-(1,1) cross-branch bridges `(U + W₁⁰) + ((U + (Q₂, Q₃)) + W₂°) = (U + W₂⁰) + ((U + (Q₂, Q₃)) + W₁°) = (2 * U + (Q₂, Q₃)) + (d + 1) * (P₂, P₃)` and `(U₁⁰ + W) + (U₂° + (W + (P₂, P₃))) = (U₂⁰ + W) + (U₁° + (W + (P₂, P₃))) = (b + 1) * (Q₂, Q₃) + (2 * W + (P₂, P₃))`.
2. **All 4 Layer-(2,2) Shared-`U` and Shared-`W` Explicit Quotient-Remainder Joint GCDs**:
   - `gcd(gcd(U₁ + W₁), gcd(U₁ + W₂)) = gcd(gcd(2 * t_a + 1, 2 * r_c + 1), gcd(q, 2 * p + (d + 1)))`,
   - Under `d + 1 ≤ 2 * p`, `gcd(gcd(U₂ + W₁), gcd(U₂ + W₂)) = gcd(gcd(2 * tbar_a + 1, 2 * u_c + 1), gcd(q, 2 * p - (d + 1)))`,
   - `gcd(gcd(U₁ + W₁), gcd(U₂ + W₁)) = gcd(gcd(2 * tbar_a + 1, 2 * u_c + 1), gcd(p, 2 * q - (b + 1)))`,
   - Under `k_c = 0`, `Coprime (gcd(U₁ + W₂)) (gcd(U₂ + W₂))`, and under `1 ≤ k_c`, `gcd(gcd(U₁ + W₂), gcd(U₂ + W₂)) = gcd(gcd(2 * t_a + 1, 2 * r_c + 1), gcd(p, 2 * q + (b + 1)))`.
3. **All 8 Mixed Layer-(0,0)/Layer-(1,1) Shared-`U` and Shared-`W` Explicit Doubled-Quotient Joint GCDs**:
   - `gcd(gcd(U₁⁰ + W₁⁰), gcd(U₁° + W₂°)) = gcd(gcd(t_a + 1, r_c + 1), gcd(2 * q + 1, 2 * p + (d + 1)))` and `gcd(gcd(U₁⁰ + W₂⁰), gcd(U₁° + W₁°)) = gcd(gcd(t_a, r_c), gcd(2 * q - 1, 2 * p + (d + 1)))`,
   - Under `d + 1 ≤ 2 * p`, `gcd(gcd(U₂⁰ + W₁⁰), gcd(U₂° + W₂°)) = gcd(gcd(tbar_a, u_c), gcd(2 * q + 1, 2 * p - (d + 1)))` and `gcd(gcd(U₂⁰ + W₂⁰), gcd(U₂° + W₁°)) = gcd(gcd(tbar_a + 1, u_c + 1), gcd(2 * q - 1, 2 * p - (d + 1)))`,
   - `gcd(gcd(U₁⁰ + W₁⁰), gcd(U₂° + W₁°)) = gcd(gcd(tbar_a + 1, u_c + 1), gcd(2 * p - 1, 2 * q - (b + 1)))` and `gcd(gcd(U₂⁰ + W₁⁰), gcd(U₁° + W₁°)) = gcd(gcd(tbar_a, u_c), gcd(2 * p + 1, 2 * q - (b + 1)))`,
   - Under `k_c = 0`, `Coprime (gcd(U₁⁰ + W₂⁰)) (gcd(U₂° + W₂°))` and `Coprime (gcd(U₂⁰ + W₂⁰)) (gcd(U₁° + W₂°))`, and under `1 ≤ k_c`, `gcd(gcd(U₁⁰ + W₂⁰), gcd(U₂° + W₂°)) = gcd(gcd(t_a, r_c), gcd(2 * p - 1, 2 * q + (b + 1)))` and `gcd(gcd(U₂⁰ + W₂⁰), gcd(U₁° + W₂°)) = gcd(gcd(t_a + 1, r_c + 1), gcd(2 * p + 1, 2 * q + (b + 1)))`. -/
theorem three_layer_layer_two_and_mixed_zero_one_diagonal_cross_branch_gcds_of_lt_Q₃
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
    -- 1. All 6 same-layer anti-diagonal coordinate GCDs and universal Layer-(2,2) / mixed Layer-(0,0)-(1,1) bridges
    ((((Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d) = Nat.gcd t_a r_c ∧
        Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d) = Nat.gcd tbar_a u_c) ∧
       (Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃)) =
          Nat.gcd (t_a + 1) (r_c + 1) ∧
        Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃)) =
          Nat.gcd (tbar_a + 1) (u_c + 1)) ∧
       (Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂))
          ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)) = Nat.gcd (2 * t_a + 1) (2 * r_c + 1) ∧
        Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂))
          ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)) =
          Nat.gcd (2 * tbar_a + 1) (2 * u_c + 1))) ∧
      ((∀ U_w U_s : ℕ,
          ((U_w + (2 * w_c * d + P₂)) + (U_w + (2 * v_c * d + P₂)) =
             2 * (U_w + (d + 1) * P₂) ∧
           (U_s + (2 * s_c * d + P₃)) + (U_s + (2 * z_c * d + P₃)) =
             2 * (U_s + (d + 1) * P₃)) ∧
          (((U_w + w_c * d) + ((U_w + Q₂) + (v_c * d + P₂)) =
              (2 * U_w + Q₂) + (d + 1) * P₂ ∧
            (U_s + s_c * d) + ((U_s + Q₃) + (z_c * d + P₃)) =
              (2 * U_s + Q₃) + (d + 1) * P₃) ∧
           ((U_w + v_c * d) + ((U_w + Q₂) + (w_c * d + P₂)) =
              (2 * U_w + Q₂) + (d + 1) * P₂ ∧
            (U_s + z_c * d) + ((U_s + Q₃) + (s_c * d + P₃)) =
              (2 * U_s + Q₃) + (d + 1) * P₃))) ∧
       (∀ W_w W_s : ℕ,
          (((2 * w_a * b + Q₂) + W_w) + ((2 * wbar_a * b + Q₂) + W_w) =
             2 * ((b + 1) * Q₂ + W_w) ∧
           ((2 * s_a * b + Q₃) + W_s) + ((2 * sbar_a * b + Q₃) + W_s) =
             2 * ((b + 1) * Q₃ + W_s)) ∧
          (((w_a * b + W_w) + ((wbar_a * b + Q₂) + (W_w + P₂)) =
              (b + 1) * Q₂ + (2 * W_w + P₂) ∧
            (s_a * b + W_s) + ((sbar_a * b + Q₃) + (W_s + P₃)) =
              (b + 1) * Q₃ + (2 * W_s + P₃)) ∧
           ((wbar_a * b + W_w) + ((w_a * b + Q₂) + (W_w + P₂)) =
              (b + 1) * Q₂ + (2 * W_w + P₂) ∧
            (sbar_a * b + W_s) + ((s_a * b + Q₃) + (W_s + P₃)) =
              (b + 1) * Q₃ + (2 * W_s + P₃))))))) ∧
    -- 2. All 4 Layer-(2,2) shared-U and shared-W explicit quotient-remainder joint GCDs
    ((Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * s_c * d + P₃)))
        (Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃))) =
        Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * r_c + 1)) (Nat.gcd q (2 * p + (d + 1))) ∧
      (d + 1 ≤ 2 * p →
         Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * u_c + 1)) (Nat.gcd q (2 * p - (d + 1))))) ∧
     (Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * s_c * d + P₃)))
        (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃))) =
        Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * u_c + 1)) (Nat.gcd p (2 * q - (b + 1))) ∧
      (k_c = 0 →
         Nat.Coprime
           (Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃)))) ∧
      (1 ≤ k_c →
         Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * r_c + 1)) (Nat.gcd p (2 * q + (b + 1)))))) ∧
    -- 3. All 8 mixed Layer-(0,0)/Layer-(1,1) shared-U and shared-W explicit doubled-quotient joint GCDs
    (((Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d))
         (Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃))) =
         Nat.gcd (Nat.gcd (t_a + 1) (r_c + 1)) (Nat.gcd (2 * q + 1) (2 * p + (d + 1))) ∧
       Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d))
         (Nat.gcd ((w_a * b + Q₂) + (w_c * d + P₂)) ((s_a * b + Q₃) + (s_c * d + P₃))) =
         Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd (2 * q - 1) (2 * p + (d + 1)))) ∧
      (d + 1 ≤ 2 * p →
         Nat.gcd (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d))
           (Nat.gcd ((wbar_a * b + Q₂) + (v_c * d + P₂)) ((sbar_a * b + Q₃) + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd (2 * q + 1) (2 * p - (d + 1))) ∧
         Nat.gcd (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d))
           (Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃))) =
           Nat.gcd (Nat.gcd (tbar_a + 1) (u_c + 1)) (Nat.gcd (2 * q - 1) (2 * p - (d + 1))))) ∧
     ((Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d))
         (Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃))) =
         Nat.gcd (Nat.gcd (tbar_a + 1) (u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q - (b + 1))) ∧
       Nat.gcd (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d))
         (Nat.gcd ((w_a * b + Q₂) + (w_c * d + P₂)) ((s_a * b + Q₃) + (s_c * d + P₃))) =
         Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd (2 * p + 1) (2 * q - (b + 1)))) ∧
      ((k_c = 0 →
          Nat.Coprime
            (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d))
            (Nat.gcd ((wbar_a * b + Q₂) + (v_c * d + P₂)) ((sbar_a * b + Q₃) + (z_c * d + P₃))) ∧
          Nat.Coprime
            (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d))
            (Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃)))) ∧
       (1 ≤ k_c →
          Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d))
            (Nat.gcd ((wbar_a * b + Q₂) + (v_c * d + P₂)) ((sbar_a * b + Q₃) + (z_c * d + P₃))) =
            Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd (2 * p - 1) (2 * q + (b + 1))) ∧
          Nat.gcd (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d))
            (Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃))) =
            Nat.gcd (Nat.gcd (t_a + 1) (r_c + 1)) (Nat.gcd (2 * p + 1) (2 * q + (b + 1))))))) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by
    by_contra h_le
    have h0 : P₃ = 0 := Nat.le_zero.mp (Nat.not_lt.mp h_le)
    have h_det0 : 0 = Q₃ * P₂ + 1 := by
      calc 0 = 0 * Q₂ := by ring
        _ = P₃ * Q₂ := by rw [h0]
        _ = Q₃ * P₂ + 1 := h_det3
    exact Nat.succ_ne_zero (Q₃ * P₂) h_det0.symm
  have h_wbar_a : w_a + wbar_a = Q₂ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₂))
  have h_sbar_a : s_a + sbar_a = Q₃ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₃))
  have h_wc_vc : w_c + v_c = P₂ := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hP₂))
  have h_sc_zc : s_c + z_c = P₃ := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hP₃))
  have h_opp_u_w : w_a * b + wbar_a * b = b * Q₂ := by
    calc w_a * b + wbar_a * b = b * (w_a + wbar_a) := by ring
      _ = b * Q₂ := by rw [h_wbar_a]
  have h_opp_u_s : s_a * b + sbar_a * b = b * Q₃ := by
    calc s_a * b + sbar_a * b = b * (s_a + sbar_a) := by ring
      _ = b * Q₃ := by rw [h_sbar_a]
  have h_opp_w_w : w_c * d + v_c * d = d * P₂ := by
    calc w_c * d + v_c * d = (w_c + v_c) * d := by ring
      _ = d * P₂ := by rw [h_wc_vc]; ring
  have h_opp_w_s : s_c * d + z_c * d = d * P₃ := by
    calc s_c * d + z_c * d = (s_c + z_c) * d := by ring
      _ = d * P₃ := by rw [h_sc_zc]; ring
  -- 1. Same-layer anti-diagonal coordinate GCDs and universal bridges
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
  have h_284 := unshifted_cofactor_vectors_global_remainder_and_corner_edge_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1z_w2z_w : w_a * b + v_c * d = Q₂ * t_a + P₂ * r_c := h_284.2.2.1.1.1.1.1
  have h_u1z_w2z_s : s_a * b + z_c * d = Q₃ * t_a + P₃ * r_c := h_284.2.2.1.1.1.1.2
  have h_u2z_w1z_w : wbar_a * b + w_c * d = Q₂ * tbar_a + P₂ * u_c := h_284.2.2.1.1.1.2.1
  have h_u2z_w1z_s : sbar_a * b + s_c * d = Q₃ * tbar_a + P₃ * u_c := h_284.2.2.1.1.1.2.2
  clear h_284
  have h_cg_00_1 : Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d) = Nat.gcd t_a r_c := by
    rw [h_u1z_w2z_w, h_u1z_w2z_s, h_gcd_sl2]
  have h_cg_00_2 : Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d) = Nat.gcd tbar_a u_c := by
    rw [h_u2z_w1z_w, h_u2z_w1z_s, h_gcd_sl2]
  have h_cg_11_1 : Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂))
      ((s_a * b + Q₃) + (z_c * d + P₃)) = Nat.gcd (t_a + 1) (r_c + 1) := by
    rw [show (w_a * b + Q₂) + (v_c * d + P₂) = (w_a * b + v_c * d) + Q₂ + P₂ by ring,
        show (s_a * b + Q₃) + (z_c * d + P₃) = (s_a * b + z_c * d) + Q₃ + P₃ by ring,
        h_u1z_w2z_w, h_u1z_w2z_s,
        show (Q₂ * t_a + P₂ * r_c) + Q₂ + P₂ = Q₂ * (t_a + 1) + P₂ * (r_c + 1) by ring,
        show (Q₃ * t_a + P₃ * r_c) + Q₃ + P₃ = Q₃ * (t_a + 1) + P₃ * (r_c + 1) by ring,
        h_gcd_sl2]
  have h_cg_11_2 : Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂))
      ((sbar_a * b + Q₃) + (s_c * d + P₃)) = Nat.gcd (tbar_a + 1) (u_c + 1) := by
    rw [show (wbar_a * b + Q₂) + (w_c * d + P₂) = (wbar_a * b + w_c * d) + Q₂ + P₂ by ring,
        show (sbar_a * b + Q₃) + (s_c * d + P₃) = (sbar_a * b + s_c * d) + Q₃ + P₃ by ring,
        h_u2z_w1z_w, h_u2z_w1z_s,
        show (Q₂ * tbar_a + P₂ * u_c) + Q₂ + P₂ = Q₂ * (tbar_a + 1) + P₂ * (u_c + 1) by ring,
        show (Q₃ * tbar_a + P₃ * u_c) + Q₃ + P₃ = Q₃ * (tbar_a + 1) + P₃ * (u_c + 1) by ring,
        h_gcd_sl2]
  have h_cg_22_1 : Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂))
      ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)) = Nat.gcd (2 * t_a + 1) (2 * r_c + 1) := by
    rw [show (2 * w_a * b + Q₂) + (2 * v_c * d + P₂) = 2 * (w_a * b + v_c * d) + Q₂ + P₂ by ring,
        show (2 * s_a * b + Q₃) + (2 * z_c * d + P₃) = 2 * (s_a * b + z_c * d) + Q₃ + P₃ by ring,
        h_u1z_w2z_w, h_u1z_w2z_s,
        show 2 * (Q₂ * t_a + P₂ * r_c) + Q₂ + P₂ = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c + 1) by ring,
        show 2 * (Q₃ * t_a + P₃ * r_c) + Q₃ + P₃ = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c + 1) by ring,
        h_gcd_sl2]
  have h_cg_22_2 : Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂))
      ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)) = Nat.gcd (2 * tbar_a + 1) (2 * u_c + 1) := by
    rw [show (2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂) = 2 * (wbar_a * b + w_c * d) + Q₂ + P₂ by ring,
        show (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃) = 2 * (sbar_a * b + s_c * d) + Q₃ + P₃ by ring,
        h_u2z_w1z_w, h_u2z_w1z_s,
        show 2 * (Q₂ * tbar_a + P₂ * u_c) + Q₂ + P₂ = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * u_c + 1) by ring,
        show 2 * (Q₃ * tbar_a + P₃ * u_c) + Q₃ + P₃ = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * u_c + 1) by ring,
        h_gcd_sl2]
  have h_br_U2 : ∀ U_w U_s : ℕ,
      ((U_w + (2 * w_c * d + P₂)) + (U_w + (2 * v_c * d + P₂)) =
         2 * (U_w + (d + 1) * P₂) ∧
       (U_s + (2 * s_c * d + P₃)) + (U_s + (2 * z_c * d + P₃)) =
         2 * (U_s + (d + 1) * P₃)) ∧
      (((U_w + w_c * d) + ((U_w + Q₂) + (v_c * d + P₂)) =
          (2 * U_w + Q₂) + (d + 1) * P₂ ∧
        (U_s + s_c * d) + ((U_s + Q₃) + (z_c * d + P₃)) =
          (2 * U_s + Q₃) + (d + 1) * P₃) ∧
       ((U_w + v_c * d) + ((U_w + Q₂) + (w_c * d + P₂)) =
          (2 * U_w + Q₂) + (d + 1) * P₂ ∧
        (U_s + z_c * d) + ((U_s + Q₃) + (s_c * d + P₃)) =
          (2 * U_s + Q₃) + (d + 1) * P₃)) := by
    intro U_w U_s
    refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · calc (U_w + (2 * w_c * d + P₂)) + (U_w + (2 * v_c * d + P₂))
          = 2 * U_w + 2 * (w_c * d + v_c * d) + 2 * P₂ := by ring
        _ = 2 * U_w + 2 * (d * P₂) + 2 * P₂ := by rw [h_opp_w_w]
        _ = 2 * (U_w + (d + 1) * P₂) := by ring
    · calc (U_s + (2 * s_c * d + P₃)) + (U_s + (2 * z_c * d + P₃))
          = 2 * U_s + 2 * (s_c * d + z_c * d) + 2 * P₃ := by ring
        _ = 2 * U_s + 2 * (d * P₃) + 2 * P₃ := by rw [h_opp_w_s]
        _ = 2 * (U_s + (d + 1) * P₃) := by ring
    · calc (U_w + w_c * d) + ((U_w + Q₂) + (v_c * d + P₂))
          = (2 * U_w + Q₂) + (w_c * d + v_c * d) + P₂ := by ring
        _ = (2 * U_w + Q₂) + d * P₂ + P₂ := by rw [h_opp_w_w]
        _ = (2 * U_w + Q₂) + (d + 1) * P₂ := by ring
    · calc (U_s + s_c * d) + ((U_s + Q₃) + (z_c * d + P₃))
          = (2 * U_s + Q₃) + (s_c * d + z_c * d) + P₃ := by ring
        _ = (2 * U_s + Q₃) + d * P₃ + P₃ := by rw [h_opp_w_s]
        _ = (2 * U_s + Q₃) + (d + 1) * P₃ := by ring
    · calc (U_w + v_c * d) + ((U_w + Q₂) + (w_c * d + P₂))
          = (2 * U_w + Q₂) + (w_c * d + v_c * d) + P₂ := by ring
        _ = (2 * U_w + Q₂) + d * P₂ + P₂ := by rw [h_opp_w_w]
        _ = (2 * U_w + Q₂) + (d + 1) * P₂ := by ring
    · calc (U_s + z_c * d) + ((U_s + Q₃) + (s_c * d + P₃))
          = (2 * U_s + Q₃) + (s_c * d + z_c * d) + P₃ := by ring
        _ = (2 * U_s + Q₃) + d * P₃ + P₃ := by rw [h_opp_w_s]
        _ = (2 * U_s + Q₃) + (d + 1) * P₃ := by ring
  have h_br_W2 : ∀ W_w W_s : ℕ,
      (((2 * w_a * b + Q₂) + W_w) + ((2 * wbar_a * b + Q₂) + W_w) =
         2 * ((b + 1) * Q₂ + W_w) ∧
       ((2 * s_a * b + Q₃) + W_s) + ((2 * sbar_a * b + Q₃) + W_s) =
         2 * ((b + 1) * Q₃ + W_s)) ∧
      (((w_a * b + W_w) + ((wbar_a * b + Q₂) + (W_w + P₂)) =
          (b + 1) * Q₂ + (2 * W_w + P₂) ∧
        (s_a * b + W_s) + ((sbar_a * b + Q₃) + (W_s + P₃)) =
          (b + 1) * Q₃ + (2 * W_s + P₃)) ∧
       ((wbar_a * b + W_w) + ((w_a * b + Q₂) + (W_w + P₂)) =
          (b + 1) * Q₂ + (2 * W_w + P₂) ∧
        (sbar_a * b + W_s) + ((s_a * b + Q₃) + (W_s + P₃)) =
          (b + 1) * Q₃ + (2 * W_s + P₃))) := by
    intro W_w W_s
    refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · calc ((2 * w_a * b + Q₂) + W_w) + ((2 * wbar_a * b + Q₂) + W_w)
          = 2 * (w_a * b + wbar_a * b) + 2 * Q₂ + 2 * W_w := by ring
        _ = 2 * (b * Q₂) + 2 * Q₂ + 2 * W_w := by rw [h_opp_u_w]
        _ = 2 * ((b + 1) * Q₂ + W_w) := by ring
    · calc ((2 * s_a * b + Q₃) + W_s) + ((2 * sbar_a * b + Q₃) + W_s)
          = 2 * (s_a * b + sbar_a * b) + 2 * Q₃ + 2 * W_s := by ring
        _ = 2 * (b * Q₃) + 2 * Q₃ + 2 * W_s := by rw [h_opp_u_s]
        _ = 2 * ((b + 1) * Q₃ + W_s) := by ring
    · calc (w_a * b + W_w) + ((wbar_a * b + Q₂) + (W_w + P₂))
          = (w_a * b + wbar_a * b) + Q₂ + (2 * W_w + P₂) := by ring
        _ = b * Q₂ + Q₂ + (2 * W_w + P₂) := by rw [h_opp_u_w]
        _ = (b + 1) * Q₂ + (2 * W_w + P₂) := by ring
    · calc (s_a * b + W_s) + ((sbar_a * b + Q₃) + (W_s + P₃))
          = (s_a * b + sbar_a * b) + Q₃ + (2 * W_s + P₃) := by ring
        _ = b * Q₃ + Q₃ + (2 * W_s + P₃) := by rw [h_opp_u_s]
        _ = (b + 1) * Q₃ + (2 * W_s + P₃) := by ring
    · calc (wbar_a * b + W_w) + ((w_a * b + Q₂) + (W_w + P₂))
          = (w_a * b + wbar_a * b) + Q₂ + (2 * W_w + P₂) := by ring
        _ = b * Q₂ + Q₂ + (2 * W_w + P₂) := by rw [h_opp_u_w]
        _ = (b + 1) * Q₂ + (2 * W_w + P₂) := by ring
    · calc (sbar_a * b + W_s) + ((s_a * b + Q₃) + (W_s + P₃))
          = (s_a * b + sbar_a * b) + Q₃ + (2 * W_s + P₃) := by ring
        _ = b * Q₃ + Q₃ + (2 * W_s + P₃) := by rw [h_opp_u_s]
        _ = (b + 1) * Q₃ + (2 * W_s + P₃) := by ring
  -- Extract quotient-remainder and doubled-quotient GCD collapse laws from Theorems 307 and 308
  have h_307 := three_layer_shared_summand_explicit_quotient_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_col_ta_2 := h_307.1.1.1.2.2
  have h_col_tbar_2 := h_307.1.1.2.2.2
  have h_col_uc_2 := h_307.1.2.1.2.2
  have h_col_rc_pos := h_307.1.2.2.2
  have h_b1_le_2q : b + 1 ≤ 2 * q := h_307.2.2.1.1.1.2.2.2
  clear h_307
  have h_308 := three_layer_mixed_layer_zero_one_cross_branch_bridges_and_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_col2_ta_0 := h_308.1.1.1.1
  have h_col2_ta_1 := h_308.1.1.1.2
  have h_col2_tbar_0 := h_308.1.1.2.1
  have h_col2_tbar_1 := h_308.1.1.2.2
  have h_col2_uc_0 := h_308.1.2.1.1
  have h_col2_uc_1 := h_308.1.2.1.2
  have h_col2_rc_pos := h_308.1.2.2
  clear h_308
  have h_305 := three_layer_convergent_shifted_cofactor_gcds_and_cross_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_305_U1 := (h_305.2.1 (d + 1)).1.1.2.2
  clear h_305
  have h_306 := three_layer_subtractive_convergent_shifted_cofactor_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_306_U2 := h_306.1.2
  have h_306_W1 := (h_306.2.1.2 (b + 1) h_b1_le_2q).1
  have h_306_W2_0 := h_306.2.2.1
  have h_306_W2_1 := h_306.2.2.2
  clear h_306
  -- Universal helpers
  have h_odd_K : ∀ m : ℕ, Nat.Coprime 2 (2 * m + 1) := by
    intro m
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hm : Nat.gcd 2 (2 * m + 1) ∣ 2 * m :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left 2 (2 * m + 1)) m
    exact (Nat.dvd_add_right hm).mp (Nat.gcd_dvd_right 2 (2 * m + 1))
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
  have h_gcd_2sum_left : ∀ A_w A_s B_w B_s C_w C_s : ℕ,
      A_w + B_w = 2 * C_w → A_s + B_s = 2 * C_s →
      Nat.Coprime 2 (Nat.gcd A_w A_s) →
      Nat.gcd (Nat.gcd A_w A_s) (Nat.gcd B_w B_s) =
        Nat.gcd (Nat.gcd A_w A_s) (Nat.gcd C_w C_s) := by
    intro A_w A_s B_w B_s C_w C_s h_w h_s h_odd
    have h_2C : Nat.gcd (Nat.gcd A_w A_s) (Nat.gcd B_w B_s) =
        Nat.gcd (Nat.gcd A_w A_s) (2 * Nat.gcd C_w C_s) := by
      rw [← Nat.gcd_mul_left 2 C_w C_s]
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
            (h_w.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        · exact (Nat.dvd_add_right
            (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right A_w A_s))).mp
            (h_s.symm ▸ dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    rw [h_2C, Nat.gcd_comm, h_odd.gcd_mul_left_cancel (Nat.gcd C_w C_s), Nat.gcd_comm]
  have h_gcd_2sum_right : ∀ A_w A_s B_w B_s C_w C_s : ℕ,
      A_w + B_w = 2 * C_w → A_s + B_s = 2 * C_s →
      Nat.Coprime 2 (Nat.gcd B_w B_s) →
      Nat.gcd (Nat.gcd A_w A_s) (Nat.gcd B_w B_s) =
        Nat.gcd (Nat.gcd B_w B_s) (Nat.gcd C_w C_s) := by
    intro A_w A_s B_w B_s C_w C_s h_w h_s h_odd
    rw [Nat.gcd_comm (Nat.gcd A_w A_s) (Nat.gcd B_w B_s)]
    exact h_gcd_2sum_left B_w B_s A_w A_s C_w C_s
      (by rw [Nat.add_comm]; exact h_w) (by rw [Nat.add_comm]; exact h_s) h_odd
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
  -- 2. All 4 Layer-(2,2) shared-U and shared-W explicit quotient-remainder joint GCDs
  have h_part2 :
      (Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * s_c * d + P₃)))
        (Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃))) =
        Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * r_c + 1)) (Nat.gcd q (2 * p + (d + 1))) ∧
      (d + 1 ≤ 2 * p →
         Nat.gcd (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * u_c + 1)) (Nat.gcd q (2 * p - (d + 1))))) ∧
     (Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * s_c * d + P₃)))
        (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃))) =
        Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * u_c + 1)) (Nat.gcd p (2 * q - (b + 1))) ∧
      (k_c = 0 →
         Nat.Coprime
           (Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃)))) ∧
      (1 ≤ k_c →
         Nat.gcd (Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)))
           (Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃))) =
           Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * r_c + 1)) (Nat.gcd p (2 * q + (b + 1))))) := by
    refine ⟨⟨?_, fun hd1 => ?_⟩, ⟨?_, fun hkc0 => ?_, fun hkc1 => ?_⟩⟩
    · rw [h_gcd_2sum_right _ _ _ _ _ _
            (h_br_U2 (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)).1.1
            (h_br_U2 (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)).1.2
            (h_cg_22_1 ▸ (h_odd_K t_a).coprime_dvd_right (Nat.gcd_dvd_left (2 * t_a + 1) (2 * r_c + 1))),
          h_cg_22_1, h_305_U1]
      exact h_comb_T_M (2 * t_a + 1) (2 * r_c + 1) (2 * b * q_a - 1) q (2 * p + (d + 1)) h_col_ta_2
    · rw [h_gcd_2sum_left _ _ _ _ _ _
            (h_br_U2 (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)).1.1
            (h_br_U2 (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)).1.2
            (h_cg_22_2 ▸ (h_odd_K tbar_a).coprime_dvd_right (Nat.gcd_dvd_left (2 * tbar_a + 1) (2 * u_c + 1))),
          h_cg_22_2, (h_306_U2 (d + 1) hd1).1, Nat.gcd_comm (2 * p - (d + 1)) _]
      exact h_comb_T_M (2 * tbar_a + 1) (2 * u_c + 1) (2 * b * (q_a + 1) + 1) q (2 * p - (d + 1)) h_col_tbar_2
    · rw [h_gcd_2sum_right _ _ _ _ _ _
            (h_br_W2 (2 * w_c * d + P₂) (2 * s_c * d + P₃)).1.1
            (h_br_W2 (2 * w_c * d + P₂) (2 * s_c * d + P₃)).1.2
            (h_cg_22_2 ▸ (h_odd_K u_c).coprime_dvd_right (Nat.gcd_dvd_right (2 * tbar_a + 1) (2 * u_c + 1))),
          h_cg_22_2, h_306_W1, Nat.gcd_comm (2 * q - (b + 1)) _]
      exact h_comb_R_M (2 * tbar_a + 1) (2 * u_c + 1) (2 * d * p_c + 1) p (2 * q - (b + 1)) h_col_uc_2
    · rw [Nat.Coprime,
          h_gcd_2sum_left _ _ _ _ _ _
            (h_br_W2 (2 * v_c * d + P₂) (2 * z_c * d + P₃)).1.1
            (h_br_W2 (2 * v_c * d + P₂) (2 * z_c * d + P₃)).1.2
            (h_cg_22_1 ▸ (h_odd_K t_a).coprime_dvd_right (Nat.gcd_dvd_left (2 * t_a + 1) (2 * r_c + 1))),
          (h_306_W2_0 hkc0 (b + 1)).2, Nat.gcd_one_right]
    · rw [h_gcd_2sum_left _ _ _ _ _ _
            (h_br_W2 (2 * v_c * d + P₂) (2 * z_c * d + P₃)).1.1
            (h_br_W2 (2 * v_c * d + P₂) (2 * z_c * d + P₃)).1.2
            (h_cg_22_1 ▸ (h_odd_K t_a).coprime_dvd_right (Nat.gcd_dvd_left (2 * t_a + 1) (2 * r_c + 1))),
          h_cg_22_1, (h_306_W2_1 hkc1 (b + 1)).2.1]
      exact h_comb_R_M (2 * t_a + 1) (2 * r_c + 1) (2 * d * k_c - 1) p (2 * q + (b + 1)) (h_col_rc_pos hkc1).2
  -- 3. All 8 mixed Layer-(0,0)/Layer-(1,1) shared-U and shared-W explicit doubled-quotient joint GCDs
  have h_part3 :
      ((Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d))
         (Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃))) =
         Nat.gcd (Nat.gcd (t_a + 1) (r_c + 1)) (Nat.gcd (2 * q + 1) (2 * p + (d + 1))) ∧
       Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d))
         (Nat.gcd ((w_a * b + Q₂) + (w_c * d + P₂)) ((s_a * b + Q₃) + (s_c * d + P₃))) =
         Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd (2 * q - 1) (2 * p + (d + 1)))) ∧
      (d + 1 ≤ 2 * p →
         Nat.gcd (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d))
           (Nat.gcd ((wbar_a * b + Q₂) + (v_c * d + P₂)) ((sbar_a * b + Q₃) + (z_c * d + P₃))) =
           Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd (2 * q + 1) (2 * p - (d + 1))) ∧
         Nat.gcd (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d))
           (Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃))) =
           Nat.gcd (Nat.gcd (tbar_a + 1) (u_c + 1)) (Nat.gcd (2 * q - 1) (2 * p - (d + 1))))) ∧
     ((Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d))
         (Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃))) =
         Nat.gcd (Nat.gcd (tbar_a + 1) (u_c + 1)) (Nat.gcd (2 * p - 1) (2 * q - (b + 1))) ∧
       Nat.gcd (Nat.gcd (wbar_a * b + w_c * d) (sbar_a * b + s_c * d))
         (Nat.gcd ((w_a * b + Q₂) + (w_c * d + P₂)) ((s_a * b + Q₃) + (s_c * d + P₃))) =
         Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd (2 * p + 1) (2 * q - (b + 1)))) ∧
      ((k_c = 0 →
          Nat.Coprime
            (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d))
            (Nat.gcd ((wbar_a * b + Q₂) + (v_c * d + P₂)) ((sbar_a * b + Q₃) + (z_c * d + P₃))) ∧
          Nat.Coprime
            (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d))
            (Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃)))) ∧
       (1 ≤ k_c →
          Nat.gcd (Nat.gcd (w_a * b + v_c * d) (s_a * b + z_c * d))
            (Nat.gcd ((wbar_a * b + Q₂) + (v_c * d + P₂)) ((sbar_a * b + Q₃) + (z_c * d + P₃))) =
            Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd (2 * p - 1) (2 * q + (b + 1))) ∧
          Nat.gcd (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d))
            (Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃))) =
            Nat.gcd (Nat.gcd (t_a + 1) (r_c + 1)) (Nat.gcd (2 * p + 1) (2 * q + (b + 1)))))) := by
    refine ⟨⟨⟨?_, ?_⟩, fun hd1 => ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨fun hkc0 => ⟨?_, ?_⟩, fun hkc1 => ⟨?_, ?_⟩⟩⟩⟩
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_U2 (w_a * b) (s_a * b)).2.1.1 (h_br_U2 (w_a * b) (s_a * b)).2.1.2,
          h_cg_11_1,
          show 2 * (w_a * b) + Q₂ = 2 * w_a * b + Q₂ by ring,
          show 2 * (s_a * b) + Q₃ = 2 * s_a * b + Q₃ by ring,
          h_305_U1]
      exact h_comb_T_M (t_a + 1) (r_c + 1) (2 * b * q_a - 1) (2 * q + 1) (2 * p + (d + 1)) h_col2_ta_1
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_U2 (w_a * b) (s_a * b)).2.2.1 (h_br_U2 (w_a * b) (s_a * b)).2.2.2,
          h_cg_00_1,
          show 2 * (w_a * b) + Q₂ = 2 * w_a * b + Q₂ by ring,
          show 2 * (s_a * b) + Q₃ = 2 * s_a * b + Q₃ by ring,
          h_305_U1]
      exact h_comb_T_M t_a r_c (2 * b * q_a - 1) (2 * q - 1) (2 * p + (d + 1)) h_col2_ta_0
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_U2 (wbar_a * b) (sbar_a * b)).2.1.1 (h_br_U2 (wbar_a * b) (sbar_a * b)).2.1.2,
          h_cg_00_2,
          show 2 * (wbar_a * b) + Q₂ = 2 * wbar_a * b + Q₂ by ring,
          show 2 * (sbar_a * b) + Q₃ = 2 * sbar_a * b + Q₃ by ring,
          (h_306_U2 (d + 1) hd1).1, Nat.gcd_comm (2 * p - (d + 1)) _]
      exact h_comb_T_M tbar_a u_c (2 * b * (q_a + 1) + 1) (2 * q + 1) (2 * p - (d + 1)) h_col2_tbar_0
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_U2 (wbar_a * b) (sbar_a * b)).2.2.1 (h_br_U2 (wbar_a * b) (sbar_a * b)).2.2.2,
          h_cg_11_2,
          show 2 * (wbar_a * b) + Q₂ = 2 * wbar_a * b + Q₂ by ring,
          show 2 * (sbar_a * b) + Q₃ = 2 * sbar_a * b + Q₃ by ring,
          (h_306_U2 (d + 1) hd1).1, Nat.gcd_comm (2 * p - (d + 1)) _]
      exact h_comb_T_M (tbar_a + 1) (u_c + 1) (2 * b * (q_a + 1) + 1) (2 * q - 1) (2 * p - (d + 1)) h_col2_tbar_1
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_W2 (w_c * d) (s_c * d)).2.1.1 (h_br_W2 (w_c * d) (s_c * d)).2.1.2,
          h_cg_11_2,
          show 2 * (w_c * d) + P₂ = 2 * w_c * d + P₂ by ring,
          show 2 * (s_c * d) + P₃ = 2 * s_c * d + P₃ by ring,
          h_306_W1, Nat.gcd_comm (2 * q - (b + 1)) _]
      exact h_comb_R_M (tbar_a + 1) (u_c + 1) (2 * d * p_c + 1) (2 * p - 1) (2 * q - (b + 1)) h_col2_uc_1
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_W2 (w_c * d) (s_c * d)).2.2.1 (h_br_W2 (w_c * d) (s_c * d)).2.2.2,
          h_cg_00_2,
          show 2 * (w_c * d) + P₂ = 2 * w_c * d + P₂ by ring,
          show 2 * (s_c * d) + P₃ = 2 * s_c * d + P₃ by ring,
          h_306_W1, Nat.gcd_comm (2 * q - (b + 1)) _]
      exact h_comb_R_M tbar_a u_c (2 * d * p_c + 1) (2 * p + 1) (2 * q - (b + 1)) h_col2_uc_0
    · rw [Nat.Coprime,
          h_gcd_sum_left _ _ _ _ _ _
            (h_br_W2 (v_c * d) (z_c * d)).2.1.1 (h_br_W2 (v_c * d) (z_c * d)).2.1.2,
          show 2 * (v_c * d) + P₂ = 2 * v_c * d + P₂ by ring,
          show 2 * (z_c * d) + P₃ = 2 * z_c * d + P₃ by ring,
          (h_306_W2_0 hkc0 (b + 1)).2, Nat.gcd_one_right]
    · rw [Nat.Coprime,
          h_gcd_sum_right _ _ _ _ _ _
            (h_br_W2 (v_c * d) (z_c * d)).2.2.1 (h_br_W2 (v_c * d) (z_c * d)).2.2.2,
          show 2 * (v_c * d) + P₂ = 2 * v_c * d + P₂ by ring,
          show 2 * (z_c * d) + P₃ = 2 * z_c * d + P₃ by ring,
          (h_306_W2_0 hkc0 (b + 1)).2, Nat.gcd_one_right]
    · rw [h_gcd_sum_left _ _ _ _ _ _
            (h_br_W2 (v_c * d) (z_c * d)).2.1.1 (h_br_W2 (v_c * d) (z_c * d)).2.1.2,
          h_cg_00_1,
          show 2 * (v_c * d) + P₂ = 2 * v_c * d + P₂ by ring,
          show 2 * (z_c * d) + P₃ = 2 * z_c * d + P₃ by ring,
          (h_306_W2_1 hkc1 (b + 1)).2.1]
      exact h_comb_R_M t_a r_c (2 * d * k_c - 1) (2 * p - 1) (2 * q + (b + 1)) (h_col2_rc_pos hkc1).1
    · rw [h_gcd_sum_right _ _ _ _ _ _
            (h_br_W2 (v_c * d) (z_c * d)).2.2.1 (h_br_W2 (v_c * d) (z_c * d)).2.2.2,
          h_cg_11_1,
          show 2 * (v_c * d) + P₂ = 2 * v_c * d + P₂ by ring,
          show 2 * (z_c * d) + P₃ = 2 * z_c * d + P₃ by ring,
          (h_306_W2_1 hkc1 (b + 1)).2.1]
      exact h_comb_R_M (t_a + 1) (r_c + 1) (2 * d * k_c - 1) (2 * p + 1) (2 * q + (b + 1)) (h_col2_rc_pos hkc1).2
  exact ⟨⟨⟨⟨h_cg_00_1, h_cg_00_2⟩, ⟨h_cg_11_1, h_cg_11_2⟩, ⟨h_cg_22_1, h_cg_22_2⟩⟩,
          ⟨h_br_U2, h_br_W2⟩⟩,
         h_part2, h_part3⟩


end Erdos972
