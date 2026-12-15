import Submission.CrossDomainSieve

/-!
# Doubled-and-Shifted Remainder Lattice, Midpoint Collapse, and Edge-Sum Bridges

This module extends `Submission.CrossDomainSieve` with the deeper algebraic and number-theoretic
structure of the doubled-and-shifted remainder lattice `(2 * t_a + 1, 2 * tbar_a - 1, 2 * u_c + 1, 2 * r_c - 1)`,
the shifted edge-sum vectors `E₁', E₂', F₁', F₂'`, and the midpoint divisibility collapse criteria
`b ∣ 2 * q + 1 ↔ 2 * t_a + 1 = b` and `d ∣ 2 * p - 1 ↔ 2 * r_c - 1 = d`.
-/

namespace Erdos972

/-- **Edge-Sum Doubled Lattice Decomposition and Shifted Pairwise Determinants Theorem**
(`edge_sum_doubled_lattice_decomposition_and_pairwise_determinants_of_lt_Q₃`):
For any `p = a * b < Q₃` (`Q₂ ∤ p`) and `q = ⌊α * p⌋₊ = c * d`, let
`E₁' = E₁ + (wbar_p + v_q, sbar_p + z_q) = L(2 * t_a + 1, d + 1)`,
`E₂' = E₂ - (wbar_p + v_q, sbar_p + z_q) = L(2 * tbar_a - 1, d - 1)`,
`F₁' = F₁ + (wbar_p + v_q, sbar_p + z_q) = L(b + 1, 2 * u_c + 1)`,
`F₂' = F₂ - (wbar_p + v_q, sbar_p + z_q) = L(b - 1, 2 * r_c - 1)`. Then:
1. **Row/Column Average Decompositions of `R₁'', R₂'', V₁'', V₂''` and Opposite-Edge Sums**:
   - `(Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) = 2 * (Q₂ * b + P₂ * d)`
     and `(Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) = 2 * (Q₃ * b + P₃ * d)`
   - `(Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) = 2 * (Q₂ * b + P₂ * d)`
     and `(Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) = 2 * (Q₃ * b + P₃ * d)`
   - `(Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + 2 * P₂ = 2 * ((2 * w_a * b + P₂ * d) + (wbar_p + v_q))`
     and `(Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + 2 * P₃ = 2 * ((2 * s_a * b + P₃ * d) + (sbar_p + z_q))`
   - `(Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) = 2 * (2 * wbar_a * b + P₂ * d) + 2 * P₂`
     and `(Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q) = 2 * (2 * sbar_a * b + P₃ * d) + 2 * P₃`
   - `(Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + 2 * Q₂ = 2 * ((Q₂ * b + 2 * w_c * d) + (wbar_p + v_q))`
     and `(Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + 2 * Q₃ = 2 * ((Q₃ * b + 2 * s_c * d) + (sbar_p + z_q))`
   - `(Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) = 2 * (Q₂ * b + 2 * v_c * d) + 2 * Q₂`
     and `(Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q) = 2 * (Q₃ * b + 2 * z_c * d) + 2 * Q₃`
2. **Coordinate GCDs of `E₁', E₂', F₁', F₂'`**:
   - `Nat.gcd ((2 * w_a * b + P₂ * d) + (wbar_p + v_q)) ((2 * s_a * b + P₃ * d) + (sbar_p + z_q)) = Nat.gcd (2 * t_a + 1) (d + 1)`
   - `Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) = Nat.gcd (2 * tbar_a - 1) (d - 1)`
   - `Nat.gcd ((Q₂ * b + 2 * w_c * d) + (wbar_p + v_q)) ((Q₃ * b + 2 * s_c * d) + (sbar_p + z_q)) = Nat.gcd (b + 1) (2 * u_c + 1)`
   - `Nat.gcd (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) = Nat.gcd (b - 1) (2 * r_c - 1)`
3. **Opposite and Adjacent Shifted Edge-Sum Cross-Determinants & Four-Quadrant Balance**:
   - `(Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + (2 * t_a + 1) * (d - 1) = (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) + (2 * tbar_a - 1) * (d + 1)`
   - `(Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (b + 1) * (2 * r_c - 1) = (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (b - 1) * (2 * u_c + 1)`
   - `(Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + (2 * t_a + 1) * (2 * u_c + 1) = (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (b + 1) * (d + 1)`
   - `(Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (2 * tbar_a - 1) * (2 * r_c - 1) = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (b - 1) * (d - 1)`
   - `(Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (2 * t_a + 1) * (2 * r_c - 1) = (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (b - 1) * (d + 1)`
   - `(Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + (2 * tbar_a - 1) * (2 * u_c + 1) = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (b + 1) * (d - 1)`
   - `(2 * t_a + 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * r_c - 1) + (2 * t_a + 1) * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * u_c + 1) = 4 * b * d`
   - `(b + 1) * (d + 1) + (b - 1) * (d - 1) + (b - 1) * (d + 1) + (b + 1) * (d - 1) = 4 * b * d` -/
theorem edge_sum_doubled_lattice_decomposition_and_pairwise_determinants_of_lt_Q₃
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
    -- 1. Row/column average decompositions and opposite-edge sums
    (((Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) = 2 * (Q₂ * b + P₂ * d) ∧
      (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) = 2 * (Q₃ * b + P₃ * d)) ∧
     ((Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) = 2 * (Q₂ * b + P₂ * d) ∧
      (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) = 2 * (Q₃ * b + P₃ * d)) ∧
     ((Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + 2 * P₂ =
        2 * ((2 * w_a * b + P₂ * d) + (wbar_p + v_q)) ∧
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + 2 * P₃ =
        2 * ((2 * s_a * b + P₃ * d) + (sbar_p + z_q))) ∧
     ((Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) =
        2 * (2 * wbar_a * b + P₂ * d) + 2 * P₂ ∧
      (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q) =
        2 * (2 * sbar_a * b + P₃ * d) + 2 * P₃) ∧
     ((Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + 2 * Q₂ =
        2 * ((Q₂ * b + 2 * w_c * d) + (wbar_p + v_q)) ∧
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + 2 * Q₃ =
        2 * ((Q₃ * b + 2 * s_c * d) + (sbar_p + z_q))) ∧
     ((Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) =
        2 * (Q₂ * b + 2 * v_c * d) + 2 * Q₂ ∧
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q) =
        2 * (Q₃ * b + 2 * z_c * d) + 2 * Q₃)) ∧
    -- 2. Coordinate GCDs of E₁', E₂', F₁', F₂'
    (Nat.gcd ((2 * w_a * b + P₂ * d) + (wbar_p + v_q)) ((2 * s_a * b + P₃ * d) + (sbar_p + z_q)) =
       Nat.gcd (2 * t_a + 1) (d + 1) ∧
     Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) =
       Nat.gcd (2 * tbar_a - 1) (d - 1) ∧
     Nat.gcd ((Q₂ * b + 2 * w_c * d) + (wbar_p + v_q)) ((Q₃ * b + 2 * s_c * d) + (sbar_p + z_q)) =
       Nat.gcd (b + 1) (2 * u_c + 1) ∧
     Nat.gcd (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) =
       Nat.gcd (b - 1) (2 * r_c - 1)) ∧
    -- 3. Opposite and adjacent shifted edge-sum cross-determinants & four-quadrant balance
    ((Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + (2 * t_a + 1) * (d - 1) =
       (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) + (2 * tbar_a - 1) * (d + 1) ∧
     (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (b + 1) * (2 * r_c - 1) =
       (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (b - 1) * (2 * u_c + 1) ∧
     (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + (2 * t_a + 1) * (2 * u_c + 1) =
       (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (b + 1) * (d + 1) ∧
     (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (2 * tbar_a - 1) * (2 * r_c - 1) =
       (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (b - 1) * (d - 1) ∧
     (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (2 * t_a + 1) * (2 * r_c - 1) =
       (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (b - 1) * (d + 1) ∧
     (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + (2 * tbar_a - 1) * (2 * u_c + 1) =
       (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (b + 1) * (d - 1) ∧
     (2 * t_a + 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * r_c - 1) +
         (2 * t_a + 1) * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * u_c + 1) = 4 * b * d ∧
     (b + 1) * (d + 1) + (b - 1) * (d - 1) + (b - 1) * (d + 1) + (b + 1) * (d - 1) = 4 * b * d) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb_pos
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
  have h_ds := doubly_shifted_remainder_lattice_and_triple_coprime_factorization_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sum_2b : (2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b := h_ds.1.1.1
  have h_sum_2d : (2 * r_c - 1) + (2 * u_c + 1) = 2 * d := h_ds.1.1.2.2.1
  clear h_ds
  have h_es := edge_sum_uncoupled_remainder_shifts_and_global_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_e1_c_w : (2 * w_a * b + P₂ * d) + (wbar_p + v_q) = Q₂ * (2 * t_a + 1) + P₂ * (d + 1) := h_es.1.2.1.1
  have h_e1_c_s : (2 * s_a * b + P₃ * d) + (sbar_p + z_q) = Q₃ * (2 * t_a + 1) + P₃ * (d + 1) := h_es.1.2.1.2
  have h_e2_c_w : 2 * wbar_a * b + P₂ * d = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + (wbar_p + v_q) := h_es.1.2.2.1.1
  have h_e2_c_s : 2 * sbar_a * b + P₃ * d = (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) + (sbar_p + z_q) := h_es.1.2.2.1.2
  have h_f1_c_w : (Q₂ * b + 2 * w_c * d) + (wbar_p + v_q) = Q₂ * (b + 1) + P₂ * (2 * u_c + 1) := h_es.1.2.2.2.1.1
  have h_f1_c_s : (Q₃ * b + 2 * s_c * d) + (sbar_p + z_q) = Q₃ * (b + 1) + P₃ * (2 * u_c + 1) := h_es.1.2.2.2.1.2
  have h_f2_c_w : Q₂ * b + 2 * v_c * d = (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q) := h_es.1.2.2.2.2.1
  have h_f2_c_s : Q₃ * b + 2 * z_c * d = (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q) := h_es.1.2.2.2.2.2
  clear h_es
  have h_bil := universal_bilinear_remainder_shift_determinants_and_complement_switched_grid_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_bilin : ∀ x₁ y₁ x₂ y₂ : ℕ,
      (Q₃ * x₁ + P₃ * y₁) * (Q₂ * x₂ + P₂ * y₂) + x₁ * y₂ =
      (Q₂ * x₁ + P₂ * y₁) * (Q₃ * x₂ + P₃ * y₂) + y₁ * x₂ := h_bil.1.1
  clear h_bil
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
  have h_gcd_sl2 : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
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
  -- 1. Row/column average decompositions and opposite-edge sums
  have h_sum_d2 : (d + 1) + (d - 1) = 2 * d := by
    calc (d + 1) + (d - 1) = d + (d - 1 + 1) := by ring
      _ = d + d := by rw [hd1]
      _ = 2 * d := by ring
  have h_sum_b2 : (b + 1) + (b - 1) = 2 * b := by
    calc (b + 1) + (b - 1) = b + (b - 1 + 1) := by ring
      _ = b + b := by rw [hb1]
      _ = 2 * b := by ring
  have h_opp_e_w : (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) = 2 * (Q₂ * b + P₂ * d) := by
    calc (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1))
        = Q₂ * ((2 * t_a + 1) + (2 * tbar_a - 1)) + P₂ * ((d + 1) + (d - 1)) := by ring
      _ = Q₂ * (2 * b) + P₂ * (2 * d) := by rw [h_sum_2b, h_sum_d2]
      _ = 2 * (Q₂ * b + P₂ * d) := by ring
  have h_opp_e_s : (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) = 2 * (Q₃ * b + P₃ * d) := by
    calc (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1))
        = Q₃ * ((2 * t_a + 1) + (2 * tbar_a - 1)) + P₃ * ((d + 1) + (d - 1)) := by ring
      _ = Q₃ * (2 * b) + P₃ * (2 * d) := by rw [h_sum_2b, h_sum_d2]
      _ = 2 * (Q₃ * b + P₃ * d) := by ring
  have h_opp_f_w : (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) = 2 * (Q₂ * b + P₂ * d) := by
    calc (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (b - 1) + P₂ * (2 * r_c - 1))
        = Q₂ * ((b + 1) + (b - 1)) + P₂ * ((2 * r_c - 1) + (2 * u_c + 1)) := by ring
      _ = Q₂ * (2 * b) + P₂ * (2 * d) := by rw [h_sum_b2, h_sum_2d]
      _ = 2 * (Q₂ * b + P₂ * d) := by ring
  have h_opp_f_s : (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) = 2 * (Q₃ * b + P₃ * d) := by
    calc (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (b - 1) + P₃ * (2 * r_c - 1))
        = Q₃ * ((b + 1) + (b - 1)) + P₃ * ((2 * r_c - 1) + (2 * u_c + 1)) := by ring
      _ = Q₃ * (2 * b) + P₃ * (2 * d) := by rw [h_sum_b2, h_sum_2d]
      _ = 2 * (Q₃ * b + P₃ * d) := by ring
  have h_r1_w : (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + 2 * P₂ =
      2 * ((2 * w_a * b + P₂ * d) + (wbar_p + v_q)) := by
    calc (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + 2 * P₂
        = 2 * Q₂ * (2 * t_a + 1) + P₂ * ((2 * r_c - 1) + (2 * u_c + 1)) + 2 * P₂ := by ring
      _ = 2 * Q₂ * (2 * t_a + 1) + P₂ * (2 * d) + 2 * P₂ := by rw [h_sum_2d]
      _ = 2 * (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) := by ring
      _ = 2 * ((2 * w_a * b + P₂ * d) + (wbar_p + v_q)) := by rw [← h_e1_c_w]
  have h_r1_s : (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + 2 * P₃ =
      2 * ((2 * s_a * b + P₃ * d) + (sbar_p + z_q)) := by
    calc (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + 2 * P₃
        = 2 * Q₃ * (2 * t_a + 1) + P₃ * ((2 * r_c - 1) + (2 * u_c + 1)) + 2 * P₃ := by ring
      _ = 2 * Q₃ * (2 * t_a + 1) + P₃ * (2 * d) + 2 * P₃ := by rw [h_sum_2d]
      _ = 2 * (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) := by ring
      _ = 2 * ((2 * s_a * b + P₃ * d) + (sbar_p + z_q)) := by rw [← h_e1_c_s]
  have h_r2_w : (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) =
      2 * (2 * wbar_a * b + P₂ * d) + 2 * P₂ := by
    calc (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q)
        = 2 * Q₂ * (2 * tbar_a - 1) + P₂ * ((2 * r_c - 1) + (2 * u_c + 1)) + 2 * (wbar_p + v_q) := by ring
      _ = 2 * Q₂ * (2 * tbar_a - 1) + P₂ * (2 * d) + 2 * (wbar_p + v_q) := by rw [h_sum_2d]
      _ = 2 * Q₂ * (2 * tbar_a - 1) + P₂ * (2 * (d - 1 + 1)) + 2 * (wbar_p + v_q) := by rw [hd1]
      _ = 2 * ((Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + (wbar_p + v_q)) + 2 * P₂ := by ring
      _ = 2 * (2 * wbar_a * b + P₂ * d) + 2 * P₂ := by rw [← h_e2_c_w]
  have h_r2_s : (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q) =
      2 * (2 * sbar_a * b + P₃ * d) + 2 * P₃ := by
    calc (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q)
        = 2 * Q₃ * (2 * tbar_a - 1) + P₃ * ((2 * r_c - 1) + (2 * u_c + 1)) + 2 * (sbar_p + z_q) := by ring
      _ = 2 * Q₃ * (2 * tbar_a - 1) + P₃ * (2 * d) + 2 * (sbar_p + z_q) := by rw [h_sum_2d]
      _ = 2 * Q₃ * (2 * tbar_a - 1) + P₃ * (2 * (d - 1 + 1)) + 2 * (sbar_p + z_q) := by rw [hd1]
      _ = 2 * ((Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) + (sbar_p + z_q)) + 2 * P₃ := by ring
      _ = 2 * (2 * sbar_a * b + P₃ * d) + 2 * P₃ := by rw [← h_e2_c_s]
  have h_c1_w : (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + 2 * Q₂ =
      2 * ((Q₂ * b + 2 * w_c * d) + (wbar_p + v_q)) := by
    calc (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + 2 * Q₂
        = Q₂ * ((2 * t_a + 1) + (2 * tbar_a - 1)) + 2 * P₂ * (2 * u_c + 1) + 2 * Q₂ := by ring
      _ = Q₂ * (2 * b) + 2 * P₂ * (2 * u_c + 1) + 2 * Q₂ := by rw [h_sum_2b]
      _ = 2 * (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) := by ring
      _ = 2 * ((Q₂ * b + 2 * w_c * d) + (wbar_p + v_q)) := by rw [← h_f1_c_w]
  have h_c1_s : (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + 2 * Q₃ =
      2 * ((Q₃ * b + 2 * s_c * d) + (sbar_p + z_q)) := by
    calc (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + 2 * Q₃
        = Q₃ * ((2 * t_a + 1) + (2 * tbar_a - 1)) + 2 * P₃ * (2 * u_c + 1) + 2 * Q₃ := by ring
      _ = Q₃ * (2 * b) + 2 * P₃ * (2 * u_c + 1) + 2 * Q₃ := by rw [h_sum_2b]
      _ = 2 * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) := by ring
      _ = 2 * ((Q₃ * b + 2 * s_c * d) + (sbar_p + z_q)) := by rw [← h_f1_c_s]
  have h_c2_w : (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) =
      2 * (Q₂ * b + 2 * v_c * d) + 2 * Q₂ := by
    calc (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q)
        = Q₂ * ((2 * t_a + 1) + (2 * tbar_a - 1)) + 2 * P₂ * (2 * r_c - 1) + 2 * (wbar_p + v_q) := by ring
      _ = Q₂ * (2 * b) + 2 * P₂ * (2 * r_c - 1) + 2 * (wbar_p + v_q) := by rw [h_sum_2b]
      _ = Q₂ * (2 * (b - 1 + 1)) + 2 * P₂ * (2 * r_c - 1) + 2 * (wbar_p + v_q) := by rw [hb1]
      _ = 2 * ((Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (wbar_p + v_q)) + 2 * Q₂ := by ring
      _ = 2 * (Q₂ * b + 2 * v_c * d) + 2 * Q₂ := by rw [← h_f2_c_w]
  have h_c2_s : (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q) =
      2 * (Q₃ * b + 2 * z_c * d) + 2 * Q₃ := by
    calc (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q)
        = Q₃ * ((2 * t_a + 1) + (2 * tbar_a - 1)) + 2 * P₃ * (2 * r_c - 1) + 2 * (sbar_p + z_q) := by ring
      _ = Q₃ * (2 * b) + 2 * P₃ * (2 * r_c - 1) + 2 * (sbar_p + z_q) := by rw [h_sum_2b]
      _ = Q₃ * (2 * (b - 1 + 1)) + 2 * P₃ * (2 * r_c - 1) + 2 * (sbar_p + z_q) := by rw [hb1]
      _ = 2 * ((Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (sbar_p + z_q)) + 2 * Q₃ := by ring
      _ = 2 * (Q₃ * b + 2 * z_c * d) + 2 * Q₃ := by rw [← h_f2_c_s]
  -- 2. Coordinate GCDs of E₁', E₂', F₁', F₂'
  have h_gcd_e1 : Nat.gcd ((2 * w_a * b + P₂ * d) + (wbar_p + v_q)) ((2 * s_a * b + P₃ * d) + (sbar_p + z_q)) =
      Nat.gcd (2 * t_a + 1) (d + 1) := by
    rw [h_e1_c_w, h_e1_c_s]
    exact h_gcd_sl2 (2 * t_a + 1) (d + 1)
  have h_gcd_e2 : Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) =
      Nat.gcd (2 * tbar_a - 1) (d - 1) := h_gcd_sl2 (2 * tbar_a - 1) (d - 1)
  have h_gcd_f1 : Nat.gcd ((Q₂ * b + 2 * w_c * d) + (wbar_p + v_q)) ((Q₃ * b + 2 * s_c * d) + (sbar_p + z_q)) =
      Nat.gcd (b + 1) (2 * u_c + 1) := by
    rw [h_f1_c_w, h_f1_c_s]
    exact h_gcd_sl2 (b + 1) (2 * u_c + 1)
  have h_gcd_f2 : Nat.gcd (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) =
      Nat.gcd (b - 1) (2 * r_c - 1) := h_gcd_sl2 (b - 1) (2 * r_c - 1)
  -- 3. Opposite and adjacent shifted edge-sum cross-determinants & four-quadrant balance
  have h_det_e1_e2 : (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + (2 * t_a + 1) * (d - 1) =
      (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) + (2 * tbar_a - 1) * (d + 1) := by
    calc (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + (2 * t_a + 1) * (d - 1)
        = (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) + (d + 1) * (2 * tbar_a - 1) :=
          h_bilin (2 * t_a + 1) (d + 1) (2 * tbar_a - 1) (d - 1)
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) + (2 * tbar_a - 1) * (d + 1) := by ring
  have h_det_f1_f2 : (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (b + 1) * (2 * r_c - 1) =
      (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (b - 1) * (2 * u_c + 1) := by
    calc (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (b + 1) * (2 * r_c - 1)
        = (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (2 * u_c + 1) * (b - 1) :=
          h_bilin (b + 1) (2 * u_c + 1) (b - 1) (2 * r_c - 1)
      _ = (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (b - 1) * (2 * u_c + 1) := by ring
  have h_det_e1_f1 : (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + (2 * t_a + 1) * (2 * u_c + 1) =
      (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (b + 1) * (d + 1) := by
    calc (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + (2 * t_a + 1) * (2 * u_c + 1)
        = (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (d + 1) * (b + 1) :=
          h_bilin (2 * t_a + 1) (d + 1) (b + 1) (2 * u_c + 1)
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (b + 1) * (d + 1) := by ring
  have h_det_e2_f2 : (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (2 * tbar_a - 1) * (2 * r_c - 1) =
      (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (b - 1) * (d - 1) := by
    calc (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (2 * tbar_a - 1) * (2 * r_c - 1)
        = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (d - 1) * (b - 1) :=
          h_bilin (2 * tbar_a - 1) (d - 1) (b - 1) (2 * r_c - 1)
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (b - 1) * (d - 1) := by ring
  have h_det_e1_f2 : (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (2 * t_a + 1) * (2 * r_c - 1) =
      (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (b - 1) * (d + 1) := by
    calc (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + (2 * t_a + 1) * (2 * r_c - 1)
        = (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (d + 1) * (b - 1) :=
          h_bilin (2 * t_a + 1) (d + 1) (b - 1) (2 * r_c - 1)
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) + (b - 1) * (d + 1) := by ring
  have h_det_e2_f1 : (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + (2 * tbar_a - 1) * (2 * u_c + 1) =
      (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (b + 1) * (d - 1) := by
    calc (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + (2 * tbar_a - 1) * (2 * u_c + 1)
        = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (d - 1) * (b + 1) :=
          h_bilin (2 * tbar_a - 1) (d - 1) (b + 1) (2 * u_c + 1)
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (b + 1) * (d - 1) := by ring
  have h_4bd_rem : (2 * t_a + 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * r_c - 1) +
      (2 * t_a + 1) * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * u_c + 1) = 4 * b * d := by
    calc (2 * t_a + 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * r_c - 1) +
          (2 * t_a + 1) * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * u_c + 1)
        = ((2 * t_a + 1) + (2 * tbar_a - 1)) * ((2 * r_c - 1) + (2 * u_c + 1)) := by ring
      _ = (2 * b) * (2 * d) := by rw [h_sum_2b, h_sum_2d]
      _ = 4 * b * d := by ring
  have h_4bd_fac : (b + 1) * (d + 1) + (b - 1) * (d - 1) + (b - 1) * (d + 1) + (b + 1) * (d - 1) = 4 * b * d := by
    calc (b + 1) * (d + 1) + (b - 1) * (d - 1) + (b - 1) * (d + 1) + (b + 1) * (d - 1)
        = ((b + 1) + (b - 1)) * ((d + 1) + (d - 1)) := by ring
      _ = (2 * b) * (2 * d) := by rw [h_sum_b2, h_sum_d2]
      _ = 4 * b * d := by ring
  exact ⟨⟨⟨h_opp_e_w, h_opp_e_s⟩, ⟨h_opp_f_w, h_opp_f_s⟩,
          ⟨h_r1_w, h_r1_s⟩, ⟨h_r2_w, h_r2_s⟩,
          ⟨h_c1_w, h_c1_s⟩, ⟨h_c2_w, h_c2_s⟩⟩,
         ⟨h_gcd_e1, h_gcd_e2, h_gcd_f1, h_gcd_f2⟩,
         ⟨h_det_e1_e2, h_det_f1_f2, h_det_e1_f1, h_det_e2_f2,
          h_det_e1_f2, h_det_e2_f1, h_4bd_rem, h_4bd_fac⟩⟩

/-- **Doubled-Remainder Four-Quadrant Identities, Unshifted-Shifted Bridges, and Global Perimeter Law**
(`doubled_remainder_four_quadrant_identities_and_perimeter_law_of_lt_Q₃`):
For any `p = a * b < Q₃` (`Q₂ ∤ p`) and `q = ⌊α * p⌋₊ = c * d`:
1. **Unshifted-Plus-Shifted Decompositions and Strict Bounds of Doubled Remainders**:
   - `2 * t_a + 1 = t_a + (t_a + 1)` and `2 * tbar_a - 1 = tbar_a + (tbar_a - 1)`
   - `2 * u_c + 1 = u_c + (u_c + 1)` and `2 * r_c - 1 = r_c + (r_c - 1)`
   - `1 ≤ 2 * t_a + 1 ∧ 2 * t_a + 1 < 2 * b` and `1 ≤ 2 * tbar_a - 1 ∧ 2 * tbar_a - 1 < 2 * b`
   - `1 ≤ 2 * u_c + 1 ∧ 2 * u_c + 1 < 2 * d` and `1 ≤ 2 * r_c - 1 ∧ 2 * r_c - 1 < 2 * d`
   - `Nat.Coprime 2 (2 * t_a + 1) ∧ Nat.Coprime 2 (2 * tbar_a - 1) ∧ Nat.Coprime 2 (2 * u_c + 1) ∧ Nat.Coprime 2 (2 * r_c - 1)`
2. **Exact Bridges Between Doubled-Remainder Products and Unshifted + Shifted Remainder Products**:
   - `(2 * t_a + 1) * (2 * r_c - 1) = 2 * (t_a * r_c + (t_a + 1) * (r_c - 1)) + 1`
   - `(2 * tbar_a - 1) * (2 * u_c + 1) = 2 * (tbar_a * u_c + (tbar_a - 1) * (u_c + 1)) + 1`
   - `(2 * t_a + 1) * (2 * u_c + 1) + 1 = 2 * (t_a * u_c + (t_a + 1) * (u_c + 1))`
   - `(2 * tbar_a - 1) * (2 * r_c - 1) + 1 = 2 * (tbar_a * r_c + (tbar_a - 1) * (r_c - 1))`
3. **Doubled-Remainder Four-Quadrant Row/Column Balances and Global Perimeter Law**:
   - `(2 * t_a + 1) * (2 * u_c + 1) + (2 * t_a + 1) * (2 * r_c - 1) = 2 * d * (2 * t_a + 1)`
   - `(2 * tbar_a - 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * r_c - 1) = 2 * d * (2 * tbar_a - 1)`
   - `(2 * t_a + 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * u_c + 1) = 2 * b * (2 * u_c + 1)`
   - `(2 * t_a + 1) * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * r_c - 1) = 2 * b * (2 * r_c - 1)`
   - `4 * (k_c + q_a + 1) * b * d + (2 * t_a + 1) * (2 * r_c - 1) = 2 * (2 * p - 1) * b + 2 * (2 * q + 1) * d + (2 * tbar_a - 1) * (2 * u_c + 1)`
   - `((2 * t_a + 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * r_c - 1)) + 2 * (2 * t_a + 1) * (2 * r_c - 1) = 2 * d * (2 * t_a + 1) + 2 * b * (2 * r_c - 1)` -/
theorem doubled_remainder_four_quadrant_identities_and_perimeter_law_of_lt_Q₃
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
    -- 1. Unshifted-plus-shifted decompositions, strict bounds, and oddness
    ((2 * t_a + 1 = t_a + (t_a + 1) ∧
      2 * tbar_a - 1 = tbar_a + (tbar_a - 1) ∧
      2 * u_c + 1 = u_c + (u_c + 1) ∧
      2 * r_c - 1 = r_c + (r_c - 1)) ∧
     ((1 ≤ 2 * t_a + 1 ∧ 2 * t_a + 1 < 2 * b) ∧
      (1 ≤ 2 * tbar_a - 1 ∧ 2 * tbar_a - 1 < 2 * b) ∧
      (1 ≤ 2 * u_c + 1 ∧ 2 * u_c + 1 < 2 * d) ∧
      (1 ≤ 2 * r_c - 1 ∧ 2 * r_c - 1 < 2 * d)) ∧
     (Nat.Coprime 2 (2 * t_a + 1) ∧
      Nat.Coprime 2 (2 * tbar_a - 1) ∧
      Nat.Coprime 2 (2 * u_c + 1) ∧
      Nat.Coprime 2 (2 * r_c - 1))) ∧
    -- 2. Exact bridges between doubled-remainder products and unshifted + shifted remainder products
    ((2 * t_a + 1) * (2 * r_c - 1) = 2 * (t_a * r_c + (t_a + 1) * (r_c - 1)) + 1 ∧
     (2 * tbar_a - 1) * (2 * u_c + 1) = 2 * (tbar_a * u_c + (tbar_a - 1) * (u_c + 1)) + 1 ∧
     (2 * t_a + 1) * (2 * u_c + 1) + 1 = 2 * (t_a * u_c + (t_a + 1) * (u_c + 1)) ∧
     (2 * tbar_a - 1) * (2 * r_c - 1) + 1 = 2 * (tbar_a * r_c + (tbar_a - 1) * (r_c - 1))) ∧
    -- 3. Four-quadrant row/column balances and global perimeter law
    ((2 * t_a + 1) * (2 * u_c + 1) + (2 * t_a + 1) * (2 * r_c - 1) = 2 * d * (2 * t_a + 1) ∧
     (2 * tbar_a - 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * r_c - 1) = 2 * d * (2 * tbar_a - 1) ∧
     (2 * t_a + 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * u_c + 1) = 2 * b * (2 * u_c + 1) ∧
     (2 * t_a + 1) * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * r_c - 1) = 2 * b * (2 * r_c - 1) ∧
     4 * (k_c + q_a + 1) * b * d + (2 * t_a + 1) * (2 * r_c - 1) =
       2 * (2 * p - 1) * b + 2 * (2 * q + 1) * d + (2 * tbar_a - 1) * (2 * u_c + 1) ∧
     ((2 * t_a + 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * r_c - 1)) +
         2 * (2 * t_a + 1) * (2 * r_c - 1) =
       2 * d * (2 * t_a + 1) + 2 * b * (2 * r_c - 1)) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c hq_fac
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have htbar1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel htbar_pos
  have hr1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel hr_pos
  have h_2tbar_pos : 1 ≤ 2 * tbar_a := le_trans htbar_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2tbar1 : 2 * tbar_a - 1 + 1 = 2 * tbar_a := Nat.sub_add_cancel h_2tbar_pos
  have h_2rc_pos : 1 ≤ 2 * r_c := le_trans hr_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2r1 : 2 * r_c - 1 + 1 = 2 * r_c := Nat.sub_add_cancel h_2rc_pos
  have h_ds := doubly_shifted_remainder_lattice_and_triple_coprime_factorization_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sum_2b : (2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b := h_ds.1.1.1
  have h_2bqa_2ta : 2 * b * q_a + (2 * t_a + 1) = 2 * q + 1 := h_ds.1.1.2.1
  have h_sum_2d : (2 * r_c - 1) + (2 * u_c + 1) = 2 * d := h_ds.1.1.2.2.1
  have h_2dkc_2rc : 2 * d * k_c + (2 * r_c - 1) = 2 * p - 1 := h_ds.1.1.2.2.2
  clear h_ds
  -- 1. Unshifted-plus-shifted decompositions, strict bounds, and oddness
  have h_dec_ta : 2 * t_a + 1 = t_a + (t_a + 1) := by ring
  have h_dec_tbar : 2 * tbar_a - 1 = tbar_a + (tbar_a - 1) := by
    apply Nat.add_right_cancel (m := 1)
    calc (2 * tbar_a - 1) + 1 = 2 * tbar_a := h_2tbar1
      _ = tbar_a + (tbar_a - 1 + 1) := by rw [htbar1]; ring
      _ = (tbar_a + (tbar_a - 1)) + 1 := by ring
  have h_dec_uc : 2 * u_c + 1 = u_c + (u_c + 1) := by ring
  have h_dec_rc : 2 * r_c - 1 = r_c + (r_c - 1) := by
    apply Nat.add_right_cancel (m := 1)
    calc (2 * r_c - 1) + 1 = 2 * r_c := h_2r1
      _ = r_c + (r_c - 1 + 1) := by rw [hr1]; ring
      _ = (r_c + (r_c - 1)) + 1 := by ring
  have h_eq_tbar_odd : 2 * tbar_a - 1 = 2 * (tbar_a - 1) + 1 := by
    calc 2 * tbar_a - 1 = tbar_a + (tbar_a - 1) := h_dec_tbar
      _ = (tbar_a - 1 + 1) + (tbar_a - 1) := by rw [htbar1]
      _ = 2 * (tbar_a - 1) + 1 := by ring
  have h_eq_rc_odd : 2 * r_c - 1 = 2 * (r_c - 1) + 1 := by
    calc 2 * r_c - 1 = r_c + (r_c - 1) := h_dec_rc
      _ = (r_c - 1 + 1) + (r_c - 1) := by rw [hr1]
      _ = 2 * (r_c - 1) + 1 := by ring
  have h_ta_pos : 1 ≤ 2 * t_a + 1 := Nat.le_add_left 1 (2 * t_a)
  have h_tbar_odd_pos : 1 ≤ 2 * tbar_a - 1 := by
    rw [h_eq_tbar_odd]
    exact Nat.le_add_left 1 (2 * (tbar_a - 1))
  have h_uc_pos : 1 ≤ 2 * u_c + 1 := Nat.le_add_left 1 (2 * u_c)
  have h_rc_odd_pos : 1 ≤ 2 * r_c - 1 := by
    rw [h_eq_rc_odd]
    exact Nat.le_add_left 1 (2 * (r_c - 1))
  have h_bd_ta : 1 ≤ 2 * t_a + 1 ∧ 2 * t_a + 1 < 2 * b :=
    ⟨h_ta_pos, h_sum_2b ▸ Nat.lt_add_of_pos_right h_tbar_odd_pos⟩
  have h_bd_tbar : 1 ≤ 2 * tbar_a - 1 ∧ 2 * tbar_a - 1 < 2 * b :=
    ⟨h_tbar_odd_pos, h_sum_2b ▸ Nat.lt_add_of_pos_left h_ta_pos⟩
  have h_bd_uc : 1 ≤ 2 * u_c + 1 ∧ 2 * u_c + 1 < 2 * d :=
    ⟨h_uc_pos, h_sum_2d ▸ Nat.lt_add_of_pos_left h_rc_odd_pos⟩
  have h_bd_rc : 1 ≤ 2 * r_c - 1 ∧ 2 * r_c - 1 < 2 * d :=
    ⟨h_rc_odd_pos, h_sum_2d ▸ Nat.lt_add_of_pos_right h_uc_pos⟩
  have h_odd_helper : ∀ m : ℕ, Nat.Coprime 2 (2 * m + 1) := by
    intro m
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hg2 : Nat.gcd 2 (2 * m + 1) ∣ 2 * m := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) m
    have hg_odd : Nat.gcd 2 (2 * m + 1) ∣ 2 * m + 1 := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_iff_right hg2).mpr hg_odd
  have h_cop2_ta : Nat.Coprime 2 (2 * t_a + 1) := h_odd_helper t_a
  have h_cop2_tbar : Nat.Coprime 2 (2 * tbar_a - 1) := by
    rw [h_eq_tbar_odd]
    exact h_odd_helper (tbar_a - 1)
  have h_cop2_uc : Nat.Coprime 2 (2 * u_c + 1) := h_odd_helper u_c
  have h_cop2_rc : Nat.Coprime 2 (2 * r_c - 1) := by
    rw [h_eq_rc_odd]
    exact h_odd_helper (r_c - 1)
  -- 2. Exact bridges between doubled-remainder products and unshifted + shifted remainder products
  have h_prod_ta_rc : (2 * t_a + 1) * (2 * r_c - 1) = 2 * (t_a * r_c + (t_a + 1) * (r_c - 1)) + 1 := by
    calc (2 * t_a + 1) * (2 * r_c - 1)
        = (2 * t_a + 1) * (2 * (r_c - 1) + 1) := by rw [h_eq_rc_odd]
      _ = 2 * (t_a * (r_c - 1 + 1) + (t_a + 1) * (r_c - 1)) + 1 := by ring
      _ = 2 * (t_a * r_c + (t_a + 1) * (r_c - 1)) + 1 := by rw [hr1]
  have h_prod_tbar_uc : (2 * tbar_a - 1) * (2 * u_c + 1) = 2 * (tbar_a * u_c + (tbar_a - 1) * (u_c + 1)) + 1 := by
    calc (2 * tbar_a - 1) * (2 * u_c + 1)
        = (2 * (tbar_a - 1) + 1) * (2 * u_c + 1) := by rw [h_eq_tbar_odd]
      _ = 2 * ((tbar_a - 1 + 1) * u_c + (tbar_a - 1) * (u_c + 1)) + 1 := by ring
      _ = 2 * (tbar_a * u_c + (tbar_a - 1) * (u_c + 1)) + 1 := by rw [htbar1]
  have h_prod_ta_uc : (2 * t_a + 1) * (2 * u_c + 1) + 1 = 2 * (t_a * u_c + (t_a + 1) * (u_c + 1)) := by
    ring
  have h_prod_tbar_rc : (2 * tbar_a - 1) * (2 * r_c - 1) + 1 = 2 * (tbar_a * r_c + (tbar_a - 1) * (r_c - 1)) := by
    calc (2 * tbar_a - 1) * (2 * r_c - 1) + 1
        = (2 * (tbar_a - 1) + 1) * (2 * (r_c - 1) + 1) + 1 := by rw [h_eq_tbar_odd, h_eq_rc_odd]
      _ = 2 * ((tbar_a - 1 + 1) * (r_c - 1 + 1) + (tbar_a - 1) * (r_c - 1)) := by ring
      _ = 2 * (tbar_a * r_c + (tbar_a - 1) * (r_c - 1)) := by rw [htbar1, hr1]
  -- 3. Four-quadrant row/column balances and global perimeter law
  have h_row1 : (2 * t_a + 1) * (2 * u_c + 1) + (2 * t_a + 1) * (2 * r_c - 1) = 2 * d * (2 * t_a + 1) := by
    calc (2 * t_a + 1) * (2 * u_c + 1) + (2 * t_a + 1) * (2 * r_c - 1)
        = ((2 * r_c - 1) + (2 * u_c + 1)) * (2 * t_a + 1) := by ring
      _ = 2 * d * (2 * t_a + 1) := by rw [h_sum_2d]
  have h_row2 : (2 * tbar_a - 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * r_c - 1) = 2 * d * (2 * tbar_a - 1) := by
    calc (2 * tbar_a - 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * r_c - 1)
        = ((2 * r_c - 1) + (2 * u_c + 1)) * (2 * tbar_a - 1) := by ring
      _ = 2 * d * (2 * tbar_a - 1) := by rw [h_sum_2d]
  have h_col1 : (2 * t_a + 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * u_c + 1) = 2 * b * (2 * u_c + 1) := by
    calc (2 * t_a + 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * u_c + 1)
        = ((2 * t_a + 1) + (2 * tbar_a - 1)) * (2 * u_c + 1) := by ring
      _ = 2 * b * (2 * u_c + 1) := by rw [h_sum_2b]
  have h_col2 : (2 * t_a + 1) * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * r_c - 1) = 2 * b * (2 * r_c - 1) := by
    calc (2 * t_a + 1) * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * r_c - 1)
        = ((2 * t_a + 1) + (2 * tbar_a - 1)) * (2 * r_c - 1) := by ring
      _ = 2 * b * (2 * r_c - 1) := by rw [h_sum_2b]
  have h_perim_2 : 4 * (k_c + q_a + 1) * b * d + (2 * t_a + 1) * (2 * r_c - 1) =
      2 * (2 * p - 1) * b + 2 * (2 * q + 1) * d + (2 * tbar_a - 1) * (2 * u_c + 1) := by
    apply Nat.add_right_cancel (m := (2 * t_a + 1) * (2 * u_c + 1))
    calc (4 * (k_c + q_a + 1) * b * d + (2 * t_a + 1) * (2 * r_c - 1)) + (2 * t_a + 1) * (2 * u_c + 1)
        = 4 * k_c * b * d + 4 * q_a * b * d + 2 * b * (2 * d) +
            (2 * t_a + 1) * ((2 * r_c - 1) + (2 * u_c + 1)) := by ring
      _ = 4 * k_c * b * d + 4 * q_a * b * d + 2 * b * (2 * d) +
            (2 * t_a + 1) * (2 * d) := by rw [h_sum_2d]
      _ = 4 * k_c * b * d + 4 * q_a * b * d + d * (4 * t_a + 2) +
            2 * b * (2 * d) := by ring
      _ = 4 * k_c * b * d + 4 * q_a * b * d + d * (4 * t_a + 2) +
            2 * b * ((2 * r_c - 1) + (2 * u_c + 1)) := by rw [← h_sum_2d]
      _ = 2 * (2 * d * k_c + (2 * r_c - 1)) * b + 2 * (2 * b * q_a + (2 * t_a + 1)) * d +
            (2 * b) * (2 * u_c + 1) := by ring
      _ = 2 * (2 * p - 1) * b + 2 * (2 * q + 1) * d +
            (2 * b) * (2 * u_c + 1) := by rw [h_2dkc_2rc, h_2bqa_2ta]
      _ = b * (2 * (2 * p - 1)) + 2 * (2 * q + 1) * d + (2 * b) * (2 * u_c + 1) := by ring
      _ = b * (2 * (2 * p - 1)) + 2 * (2 * q + 1) * d +
            ((2 * t_a + 1) + (2 * tbar_a - 1)) * (2 * u_c + 1) := by rw [← h_sum_2b]
      _ = (2 * (2 * p - 1) * b + 2 * (2 * q + 1) * d + (2 * tbar_a - 1) * (2 * u_c + 1)) +
            (2 * t_a + 1) * (2 * u_c + 1) := by ring
  have h_diag_anti : ((2 * t_a + 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * r_c - 1)) +
      2 * (2 * t_a + 1) * (2 * r_c - 1) =
      2 * d * (2 * t_a + 1) + 2 * b * (2 * r_c - 1) := by
    calc ((2 * t_a + 1) * (2 * u_c + 1) + (2 * tbar_a - 1) * (2 * r_c - 1)) +
          2 * (2 * t_a + 1) * (2 * r_c - 1)
        = ((2 * t_a + 1) * (2 * u_c + 1) + (2 * t_a + 1) * (2 * r_c - 1)) +
            ((2 * t_a + 1) * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * r_c - 1)) := by ring
      _ = 2 * d * (2 * t_a + 1) + 2 * b * (2 * r_c - 1) := by rw [h_row1, h_col2]
  exact ⟨⟨⟨h_dec_ta, h_dec_tbar, h_dec_uc, h_dec_rc⟩,
          ⟨h_bd_ta, h_bd_tbar, h_bd_uc, h_bd_rc⟩,
          ⟨h_cop2_ta, h_cop2_tbar, h_cop2_uc, h_cop2_rc⟩⟩,
         ⟨h_prod_ta_rc, h_prod_tbar_uc, h_prod_ta_uc, h_prod_tbar_rc⟩,
         ⟨h_row1, h_row2, h_col1, h_col2, h_perim_2, h_diag_anti⟩⟩

/-- **Doubled-Remainder Midpoint Collapse, Cofactor Identity, and Coprime Rigidity Theorem**
(`doubled_remainder_midpoint_collapse_and_coprime_rigidity_of_lt_Q₃`):
For any `p = a * b < Q₃` (`Q₂ ∤ p`) and `q = ⌊α * p⌋₊ = c * d`:
1. **Factor-Remainder GCD Bridges**:
   - `Nat.gcd b (2 * t_a + 1) = Nat.gcd b (2 * q + 1)` and `Nat.gcd b (2 * tbar_a - 1) = Nat.gcd b (2 * q + 1)`
   - `Nat.gcd d (2 * r_c - 1) = Nat.gcd d (2 * p - 1)` and `Nat.gcd d (2 * u_c + 1) = Nat.gcd d (2 * p - 1)`
2. **Midpoint Divisibility Collapse Equivalences (`b ∣ 2 * q + 1` and `d ∣ 2 * p - 1`)**:
   - `b ∣ 2 * q + 1 ↔ b ∣ 2 * t_a + 1 ↔ b ∣ 2 * tbar_a - 1 ↔ 2 * t_a + 1 = b ↔ 2 * tbar_a - 1 = b ↔ 2 * t_a + 1 = 2 * tbar_a - 1 ↔ t_a + 1 = tbar_a`
   - `d ∣ 2 * p - 1 ↔ d ∣ 2 * r_c - 1 ↔ d ∣ 2 * u_c + 1 ↔ 2 * r_c - 1 = d ↔ 2 * u_c + 1 = d ↔ 2 * r_c - 1 = 2 * u_c + 1 ↔ u_c + 1 = r_c`
   - When `b ∣ 2 * q + 1`, `2 * (w_a * b) + (wbar_p + v_q) = Q₂ * b + P₂`, `2 * (s_a * b) + (sbar_p + z_q) = Q₃ * b + P₃`,
     `2 * (wbar_a * b) + P₂ = Q₂ * b + (wbar_p + v_q)`, `2 * (sbar_a * b) + P₃ = Q₃ * b + (sbar_p + z_q)`, and `a * (2 * q + 1) = p * (2 * q_a + 1)`
   - When `d ∣ 2 * p - 1`, `2 * (w_c * d) + (wbar_p + v_q) = Q₂ + P₂ * d`, `2 * (s_c * d) + (sbar_p + z_q) = Q₃ + P₃ * d`,
     `2 * (v_c * d) + Q₂ = P₂ * d + (wbar_p + v_q)`, `2 * (z_c * d) + Q₃ = P₃ * d + (sbar_p + z_q)`, and `c * (2 * p - 1) = q * (2 * k_c + 1)`
3. **Coprime Midpoint Rigidity and Pairwise Mutual Exclusivity of `{q, q + 1, 2 * q + 1}` / `{p, p - 1, 2 * p - 1}`**:
   - `(2 * tbar_a - 1) * (2 * r_c - 1) = (2 * t_a + 1) * (2 * u_c + 1) ↔ b * (2 * r_c - 1) = d * (2 * t_a + 1)`
   - If `Nat.Coprime b d`, then:
     `((2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔ (b ∣ 2 * q + 1 ∧ d ∣ 2 * p - 1))`
     and
     `((2 * tbar_a - 1) * (2 * r_c - 1) = (2 * t_a + 1) * (2 * u_c + 1) ↔ (b ∣ 2 * q + 1 ∧ d ∣ 2 * p - 1))`
   - If `b ∣ 2 * q + 1`, then `Nat.Coprime b q ∧ Nat.Coprime b (q + 1)`
   - If `d ∣ 2 * p - 1`, then `Nat.Coprime d p ∧ Nat.Coprime d (p - 1)` -/
theorem doubled_remainder_midpoint_collapse_and_coprime_rigidity_of_lt_Q₃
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
    -- 1. Factor-remainder GCD bridges
    (Nat.gcd b (2 * t_a + 1) = Nat.gcd b (2 * q + 1) ∧
     Nat.gcd b (2 * tbar_a - 1) = Nat.gcd b (2 * q + 1) ∧
     Nat.gcd d (2 * r_c - 1) = Nat.gcd d (2 * p - 1) ∧
     Nat.gcd d (2 * u_c + 1) = Nat.gcd d (2 * p - 1)) ∧
    -- 2. Midpoint divisibility collapse equivalences and cofactor identities
    (((b ∣ 2 * q + 1 ↔ b ∣ 2 * t_a + 1) ∧
      (b ∣ 2 * q + 1 ↔ b ∣ 2 * tbar_a - 1) ∧
      (b ∣ 2 * q + 1 ↔ 2 * t_a + 1 = b) ∧
      (b ∣ 2 * q + 1 ↔ 2 * tbar_a - 1 = b) ∧
      (b ∣ 2 * q + 1 ↔ 2 * t_a + 1 = 2 * tbar_a - 1) ∧
      (b ∣ 2 * q + 1 ↔ t_a + 1 = tbar_a)) ∧
     ((d ∣ 2 * p - 1 ↔ d ∣ 2 * r_c - 1) ∧
      (d ∣ 2 * p - 1 ↔ d ∣ 2 * u_c + 1) ∧
      (d ∣ 2 * p - 1 ↔ 2 * r_c - 1 = d) ∧
      (d ∣ 2 * p - 1 ↔ 2 * u_c + 1 = d) ∧
      (d ∣ 2 * p - 1 ↔ 2 * r_c - 1 = 2 * u_c + 1) ∧
      (d ∣ 2 * p - 1 ↔ u_c + 1 = r_c)) ∧
     (b ∣ 2 * q + 1 →
        2 * (w_a * b) + (wbar_p + v_q) = Q₂ * b + P₂ ∧
        2 * (s_a * b) + (sbar_p + z_q) = Q₃ * b + P₃ ∧
        2 * (wbar_a * b) + P₂ = Q₂ * b + (wbar_p + v_q) ∧
        2 * (sbar_a * b) + P₃ = Q₃ * b + (sbar_p + z_q) ∧
        a * (2 * q + 1) = p * (2 * q_a + 1)) ∧
     (d ∣ 2 * p - 1 →
        2 * (w_c * d) + (wbar_p + v_q) = Q₂ + P₂ * d ∧
        2 * (s_c * d) + (sbar_p + z_q) = Q₃ + P₃ * d ∧
        2 * (v_c * d) + Q₂ = P₂ * d + (wbar_p + v_q) ∧
        2 * (z_c * d) + Q₃ = P₃ * d + (sbar_p + z_q) ∧
        c * (2 * p - 1) = q * (2 * k_c + 1))) ∧
    -- 3. Coprime midpoint rigidity and mutual exclusivity
    (((2 * tbar_a - 1) * (2 * r_c - 1) = (2 * t_a + 1) * (2 * u_c + 1) ↔
        b * (2 * r_c - 1) = d * (2 * t_a + 1)) ∧
     (Nat.Coprime b d →
        (((2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔
            (b ∣ 2 * q + 1 ∧ d ∣ 2 * p - 1)) ∧
         ((2 * tbar_a - 1) * (2 * r_c - 1) = (2 * t_a + 1) * (2 * u_c + 1) ↔
            (b ∣ 2 * q + 1 ∧ d ∣ 2 * p - 1)))) ∧
     (b ∣ 2 * q + 1 → Nat.Coprime b q ∧ Nat.Coprime b (q + 1)) ∧
     (d ∣ 2 * p - 1 → Nat.Coprime d p ∧ Nat.Coprime d (p - 1))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_2tbar_pos : 1 ≤ 2 * tbar_a := le_trans htbar_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2tbar1 : (2 * tbar_a - 1) + 1 = 2 * tbar_a := Nat.sub_add_cancel h_2tbar_pos
  have h_2rc_pos : 1 ≤ 2 * r_c := le_trans hr_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2r1 : (2 * r_c - 1) + 1 = 2 * r_c := Nat.sub_add_cancel h_2rc_pos
  have h_ds := doubly_shifted_remainder_lattice_and_triple_coprime_factorization_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sum_2b : (2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b := h_ds.1.1.1
  have h_2bqa_2ta : 2 * b * q_a + (2 * t_a + 1) = 2 * q + 1 := h_ds.1.1.2.1
  have h_sum_2d : (2 * r_c - 1) + (2 * u_c + 1) = 2 * d := h_ds.1.1.2.2.1
  have h_2dkc_2rc : 2 * d * k_c + (2 * r_c - 1) = 2 * p - 1 := h_ds.1.1.2.2.2
  have h_gcd_b : Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) = Nat.gcd b (2 * q + 1) := h_ds.1.2.1.1
  have h_gcd_b_ta : Nat.gcd b (2 * t_a + 1) = Nat.gcd b (2 * q + 1) := h_ds.1.2.1.2.1
  have h_gcd_b_tbar : Nat.gcd b (2 * tbar_a - 1) = Nat.gcd b (2 * q + 1) := h_ds.1.2.1.2.2
  have h_gcd_d : Nat.gcd (2 * r_c - 1) (2 * u_c + 1) = Nat.gcd d (2 * p - 1) := h_ds.1.2.2.1
  have h_gcd_d_rc : Nat.gcd d (2 * r_c - 1) = Nat.gcd d (2 * p - 1) := h_ds.1.2.2.2.1
  have h_gcd_d_uc : Nat.gcd d (2 * u_c + 1) = Nat.gcd d (2 * p - 1) := h_ds.1.2.2.2.2
  have h_cop_b13 : Nat.Coprime (Nat.gcd t_a tbar_a) (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) := h_ds.2.1.1.1.1
  have h_cop_b23 : Nat.Coprime (Nat.gcd (t_a + 1) (tbar_a - 1)) (Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1)) := h_ds.2.1.1.1.2
  have h_cop_d13 : Nat.Coprime (Nat.gcd r_c u_c) (Nat.gcd (2 * r_c - 1) (2 * u_c + 1)) := h_ds.2.1.2.1.1
  have h_cop_d23 : Nat.Coprime (Nat.gcd (r_c - 1) (u_c + 1)) (Nat.gcd (2 * r_c - 1) (2 * u_c + 1)) := h_ds.2.1.2.1.2
  have h_2wab_c : 2 * (w_a * b) + (wbar_p + v_q) = Q₂ * (2 * t_a + 1) + P₂ := h_ds.2.2.2.1.1.1
  have h_2sab_c : 2 * (s_a * b) + (sbar_p + z_q) = Q₃ * (2 * t_a + 1) + P₃ := h_ds.2.2.2.1.1.2
  have h_2wbara_c : 2 * (wbar_a * b) + P₂ = Q₂ * (2 * tbar_a - 1) + (wbar_p + v_q) := h_ds.2.2.2.1.2.1.1
  have h_2sbara_c : 2 * (sbar_a * b) + P₃ = Q₃ * (2 * tbar_a - 1) + (sbar_p + z_q) := h_ds.2.2.2.1.2.1.2
  have h_2wcd_c : 2 * (w_c * d) + (wbar_p + v_q) = Q₂ + P₂ * (2 * u_c + 1) := h_ds.2.2.2.1.2.2.1.1
  have h_2scd_c : 2 * (s_c * d) + (sbar_p + z_q) = Q₃ + P₃ * (2 * u_c + 1) := h_ds.2.2.2.1.2.2.1.2
  have h_2vcd_c : 2 * (v_c * d) + Q₂ = P₂ * (2 * r_c - 1) + (wbar_p + v_q) := h_ds.2.2.2.1.2.2.2.1
  have h_2zcd_c : 2 * (z_c * d) + Q₃ = P₃ * (2 * r_c - 1) + (sbar_p + z_q) := h_ds.2.2.2.1.2.2.2.2
  clear h_ds
  have h_fq := doubled_remainder_four_quadrant_identities_and_perimeter_law_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_bd_ta : 1 ≤ 2 * t_a + 1 ∧ 2 * t_a + 1 < 2 * b := h_fq.1.2.1.1
  have h_bd_tbar : 1 ≤ 2 * tbar_a - 1 ∧ 2 * tbar_a - 1 < 2 * b := h_fq.1.2.1.2.1
  have h_bd_uc : 1 ≤ 2 * u_c + 1 ∧ 2 * u_c + 1 < 2 * d := h_fq.1.2.1.2.2.1
  have h_bd_rc : 1 ≤ 2 * r_c - 1 ∧ 2 * r_c - 1 < 2 * d := h_fq.1.2.1.2.2.2
  have h_row1 : (2 * t_a + 1) * (2 * u_c + 1) + (2 * t_a + 1) * (2 * r_c - 1) = 2 * d * (2 * t_a + 1) := h_fq.2.2.1
  have h_col2 : (2 * t_a + 1) * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * r_c - 1) = 2 * b * (2 * r_c - 1) := h_fq.2.2.2.2.2.1
  clear h_fq
  have h_dsl := doubly_shifted_lattice_determinants_and_doubly_uncoupled_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_collin_diag : (2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔
      d * (2 * t_a + 1) = b * (2 * u_c + 1) := h_dsl.2.2.1.2.2.2.2
  clear h_dsl
  have h_fc := four_corner_remainder_gcd_row_col_synthesis_and_global_shift_invariance_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_bq : Nat.gcd t_a tbar_a = Nat.gcd b q := h_fc.2.1.1.1
  have h_gcd_dp : Nat.gcd r_c u_c = Nat.gcd d p := h_fc.2.1.2.1.1
  clear h_fc
  have h_cds := complementary_and_dual_shift_grids_and_uncoupled_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_bq1 : Nat.gcd (t_a + 1) (tbar_a - 1) = Nat.gcd b (q + 1) := h_cds.2.1.1.1
  have h_gcd_dp1 : Nat.gcd (r_c - 1) (u_c + 1) = Nat.gcd d (p - 1) := h_cds.2.1.2.1.1
  clear h_cds
  -- Helper for midpoint bound: if `m ∣ x` and `1 ≤ x` and `x < 2 * m`, then `x = m`
  have h_mid_eq : ∀ m x : ℕ, m ∣ x → 1 ≤ x → x < 2 * m → x = m := by
    intro m x ⟨k, hk⟩ hx_pos hx_lt
    rcases k with _ | _ | k
    · rw [mul_zero] at hk
      exact absurd (hk ▸ hx_pos) (by decide)
    · rw [hk]; ring
    · have h2m : 2 * m ≤ m * (k + 2) := by
        calc 2 * m = m * 2 := by ring
          _ ≤ m * (k + 2) := Nat.mul_le_mul_left m (Nat.le_add_left 2 k)
      exact absurd (lt_of_lt_of_le hx_lt (hk ▸ h2m)) (lt_irrefl x)
  -- 2. Midpoint divisibility collapse equivalences and cofactor identities
  have h_b_iff_ta : b ∣ 2 * q + 1 ↔ b ∣ 2 * t_a + 1 := by
    rw [← Nat.gcd_eq_left_iff_dvd, ← h_gcd_b_ta, Nat.gcd_eq_left_iff_dvd]
  have h_b_iff_tbar : b ∣ 2 * q + 1 ↔ b ∣ 2 * tbar_a - 1 := by
    rw [← Nat.gcd_eq_left_iff_dvd, ← h_gcd_b_tbar, Nat.gcd_eq_left_iff_dvd]
  have h_b_iff_eq_ta : b ∣ 2 * q + 1 ↔ 2 * t_a + 1 = b := by
    rw [h_b_iff_ta]
    exact ⟨fun hdvd => h_mid_eq b (2 * t_a + 1) hdvd h_bd_ta.1 h_bd_ta.2,
           fun heq => heq ▸ dvd_refl b⟩
  have h_b_iff_eq_tbar : b ∣ 2 * q + 1 ↔ 2 * tbar_a - 1 = b := by
    rw [h_b_iff_tbar]
    exact ⟨fun hdvd => h_mid_eq b (2 * tbar_a - 1) hdvd h_bd_tbar.1 h_bd_tbar.2,
           fun heq => heq ▸ dvd_refl b⟩
  have h_b_iff_eq_both : b ∣ 2 * q + 1 ↔ 2 * t_a + 1 = 2 * tbar_a - 1 := by
    constructor
    · intro hb
      rw [h_b_iff_eq_ta.mp hb, h_b_iff_eq_tbar.mp hb]
    · intro h_eq
      rw [h_b_iff_eq_ta]
      apply Nat.mul_left_cancel (by decide : 0 < 2)
      calc 2 * (2 * t_a + 1) = (2 * t_a + 1) + (2 * t_a + 1) := by ring
        _ = (2 * t_a + 1) + (2 * tbar_a - 1) := congrArg ((2 * t_a + 1) + ·) h_eq
        _ = 2 * b := h_sum_2b
  have h_b_iff_step : b ∣ 2 * q + 1 ↔ t_a + 1 = tbar_a := by
    rw [h_b_iff_eq_both]
    constructor
    · intro h_eq
      apply Nat.mul_left_cancel (by decide : 0 < 2)
      calc 2 * (t_a + 1) = (2 * t_a + 1) + 1 := by ring
        _ = (2 * tbar_a - 1) + 1 := by rw [h_eq]
        _ = 2 * tbar_a := h_2tbar1
    · intro h_step
      apply Nat.add_right_cancel (m := 1)
      calc (2 * t_a + 1) + 1 = 2 * (t_a + 1) := by ring
        _ = 2 * tbar_a := by rw [h_step]
        _ = (2 * tbar_a - 1) + 1 := h_2tbar1.symm
  have h_d_iff_rc : d ∣ 2 * p - 1 ↔ d ∣ 2 * r_c - 1 := by
    rw [← Nat.gcd_eq_left_iff_dvd, ← h_gcd_d_rc, Nat.gcd_eq_left_iff_dvd]
  have h_d_iff_uc : d ∣ 2 * p - 1 ↔ d ∣ 2 * u_c + 1 := by
    rw [← Nat.gcd_eq_left_iff_dvd, ← h_gcd_d_uc, Nat.gcd_eq_left_iff_dvd]
  have h_d_iff_eq_rc : d ∣ 2 * p - 1 ↔ 2 * r_c - 1 = d := by
    rw [h_d_iff_rc]
    exact ⟨fun hdvd => h_mid_eq d (2 * r_c - 1) hdvd h_bd_rc.1 h_bd_rc.2,
           fun heq => heq ▸ dvd_refl d⟩
  have h_d_iff_eq_uc : d ∣ 2 * p - 1 ↔ 2 * u_c + 1 = d := by
    rw [h_d_iff_uc]
    exact ⟨fun hdvd => h_mid_eq d (2 * u_c + 1) hdvd h_bd_uc.1 h_bd_uc.2,
           fun heq => heq ▸ dvd_refl d⟩
  have h_d_iff_eq_both : d ∣ 2 * p - 1 ↔ 2 * r_c - 1 = 2 * u_c + 1 := by
    constructor
    · intro hd
      rw [h_d_iff_eq_rc.mp hd, h_d_iff_eq_uc.mp hd]
    · intro h_eq
      rw [h_d_iff_eq_rc]
      apply Nat.mul_left_cancel (by decide : 0 < 2)
      calc 2 * (2 * r_c - 1) = (2 * r_c - 1) + (2 * r_c - 1) := by ring
        _ = (2 * r_c - 1) + (2 * u_c + 1) := congrArg ((2 * r_c - 1) + ·) h_eq
        _ = 2 * d := h_sum_2d
  have h_d_iff_step : d ∣ 2 * p - 1 ↔ u_c + 1 = r_c := by
    rw [h_d_iff_eq_both]
    constructor
    · intro h_eq
      apply Nat.mul_left_cancel (by decide : 0 < 2)
      calc 2 * (u_c + 1) = (2 * u_c + 1) + 1 := by ring
        _ = (2 * r_c - 1) + 1 := by rw [← h_eq]
        _ = 2 * r_c := h_2r1
    · intro h_step
      apply Nat.add_right_cancel (m := 1)
      calc (2 * r_c - 1) + 1 = 2 * r_c := h_2r1
        _ = 2 * (u_c + 1) := by rw [← h_step]
        _ = (2 * u_c + 1) + 1 := by ring
  have h_b_cof : b ∣ 2 * q + 1 →
      2 * (w_a * b) + (wbar_p + v_q) = Q₂ * b + P₂ ∧
      2 * (s_a * b) + (sbar_p + z_q) = Q₃ * b + P₃ ∧
      2 * (wbar_a * b) + P₂ = Q₂ * b + (wbar_p + v_q) ∧
      2 * (sbar_a * b) + P₃ = Q₃ * b + (sbar_p + z_q) ∧
      a * (2 * q + 1) = p * (2 * q_a + 1) := by
    intro hb
    have hta : 2 * t_a + 1 = b := h_b_iff_eq_ta.mp hb
    have htbar : 2 * tbar_a - 1 = b := h_b_iff_eq_tbar.mp hb
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h_2wab_c, hta]
    · rw [h_2sab_c, hta]
    · rw [h_2wbara_c, htbar]
    · rw [h_2sbara_c, htbar]
    · calc a * (2 * q + 1) = a * (2 * b * q_a + (2 * t_a + 1)) := by rw [← h_2bqa_2ta]
        _ = a * (2 * b * q_a + b) := by rw [hta]
        _ = (a * b) * (2 * q_a + 1) := by ring
        _ = p * (2 * q_a + 1) := by rw [← hp_fac]
  have h_d_cof : d ∣ 2 * p - 1 →
      2 * (w_c * d) + (wbar_p + v_q) = Q₂ + P₂ * d ∧
      2 * (s_c * d) + (sbar_p + z_q) = Q₃ + P₃ * d ∧
      2 * (v_c * d) + Q₂ = P₂ * d + (wbar_p + v_q) ∧
      2 * (z_c * d) + Q₃ = P₃ * d + (sbar_p + z_q) ∧
      c * (2 * p - 1) = q * (2 * k_c + 1) := by
    intro hd
    have hrc : 2 * r_c - 1 = d := h_d_iff_eq_rc.mp hd
    have huc : 2 * u_c + 1 = d := h_d_iff_eq_uc.mp hd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h_2wcd_c, huc]
    · rw [h_2scd_c, huc]
    · rw [h_2vcd_c, hrc]
    · rw [h_2zcd_c, hrc]
    · calc c * (2 * p - 1) = c * (2 * d * k_c + (2 * r_c - 1)) := by rw [← h_2dkc_2rc]
        _ = c * (2 * d * k_c + d) := by rw [hrc]
        _ = (c * d) * (2 * k_c + 1) := by ring
        _ = q * (2 * k_c + 1) := by rw [← hq_fac]
  -- 3. Coprime midpoint rigidity and mutual exclusivity
  have h_collin_anti : (2 * tbar_a - 1) * (2 * r_c - 1) = (2 * t_a + 1) * (2 * u_c + 1) ↔
      b * (2 * r_c - 1) = d * (2 * t_a + 1) := by
    constructor
    · intro h
      apply Nat.mul_left_cancel (by decide : 0 < 2)
      calc 2 * (b * (2 * r_c - 1)) = 2 * b * (2 * r_c - 1) := by ring
        _ = (2 * t_a + 1) * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * r_c - 1) := h_col2.symm
        _ = (2 * t_a + 1) * (2 * r_c - 1) + (2 * t_a + 1) * (2 * u_c + 1) := by rw [h]
        _ = (2 * t_a + 1) * (2 * u_c + 1) + (2 * t_a + 1) * (2 * r_c - 1) := by ring
        _ = 2 * d * (2 * t_a + 1) := h_row1
        _ = 2 * (d * (2 * t_a + 1)) := by ring
    · intro h
      apply Nat.add_left_cancel (n := (2 * t_a + 1) * (2 * r_c - 1))
      calc (2 * t_a + 1) * (2 * r_c - 1) + (2 * tbar_a - 1) * (2 * r_c - 1)
          = 2 * (b * (2 * r_c - 1)) := by rw [h_col2]; ring
        _ = 2 * (d * (2 * t_a + 1)) := by rw [h]
        _ = 2 * d * (2 * t_a + 1) := by ring
        _ = (2 * t_a + 1) * (2 * u_c + 1) + (2 * t_a + 1) * (2 * r_c - 1) := h_row1.symm
        _ = (2 * t_a + 1) * (2 * r_c - 1) + (2 * t_a + 1) * (2 * u_c + 1) := by ring
  have h_cop_rig : Nat.Coprime b d →
      (((2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔
          (b ∣ 2 * q + 1 ∧ d ∣ 2 * p - 1)) ∧
       ((2 * tbar_a - 1) * (2 * r_c - 1) = (2 * t_a + 1) * (2 * u_c + 1) ↔
          (b ∣ 2 * q + 1 ∧ d ∣ 2 * p - 1))) := by
    intro hcop
    constructor
    · rw [h_collin_diag]
      constructor
      · intro h_eq
        have hb_dvd : b ∣ d * (2 * t_a + 1) := ⟨2 * u_c + 1, h_eq⟩
        have hd_dvd : d ∣ b * (2 * u_c + 1) := ⟨2 * t_a + 1, h_eq.symm⟩
        exact ⟨h_b_iff_ta.mpr (hcop.dvd_of_dvd_mul_left hb_dvd),
               h_d_iff_uc.mpr (hcop.symm.dvd_of_dvd_mul_left hd_dvd)⟩
      · rintro ⟨hb, hd⟩
        rw [h_b_iff_eq_ta.mp hb, h_d_iff_eq_uc.mp hd, mul_comm]
    · rw [h_collin_anti]
      constructor
      · intro h_eq
        have hb_dvd : b ∣ d * (2 * t_a + 1) := ⟨2 * r_c - 1, h_eq.symm⟩
        have hd_dvd : d ∣ b * (2 * r_c - 1) := ⟨2 * t_a + 1, h_eq⟩
        exact ⟨h_b_iff_ta.mpr (hcop.dvd_of_dvd_mul_left hb_dvd),
               h_d_iff_rc.mpr (hcop.symm.dvd_of_dvd_mul_left hd_dvd)⟩
      · rintro ⟨hb, hd⟩
        rw [h_b_iff_eq_ta.mp hb, h_d_iff_eq_rc.mp hd, mul_comm]
  have h_b_excl : b ∣ 2 * q + 1 → Nat.Coprime b q ∧ Nat.Coprime b (q + 1) := by
    intro hb
    have hb_gcd : Nat.gcd (2 * t_a + 1) (2 * tbar_a - 1) = b := by
      rw [h_gcd_b]
      exact Nat.gcd_eq_left hb
    constructor
    · rw [Nat.Coprime]
      have h1 : Nat.Coprime (Nat.gcd b q) b := by
        rw [← h_gcd_bq, ← hb_gcd]
        exact h_cop_b13
      have h2 : Nat.gcd (Nat.gcd b q) b = Nat.gcd b q :=
        Nat.gcd_eq_left (Nat.gcd_dvd_left b q)
      rw [← h2]
      exact h1
    · rw [Nat.Coprime]
      have h1 : Nat.Coprime (Nat.gcd b (q + 1)) b := by
        rw [← h_gcd_bq1, ← hb_gcd]
        exact h_cop_b23
      have h2 : Nat.gcd (Nat.gcd b (q + 1)) b = Nat.gcd b (q + 1) :=
        Nat.gcd_eq_left (Nat.gcd_dvd_left b (q + 1))
      rw [← h2]
      exact h1
  have h_d_excl : d ∣ 2 * p - 1 → Nat.Coprime d p ∧ Nat.Coprime d (p - 1) := by
    intro hd
    have hd_gcd : Nat.gcd (2 * r_c - 1) (2 * u_c + 1) = d := by
      rw [h_gcd_d]
      exact Nat.gcd_eq_left hd
    constructor
    · rw [Nat.Coprime]
      have h1 : Nat.Coprime (Nat.gcd d p) d := by
        rw [← h_gcd_dp, ← hd_gcd]
        exact h_cop_d13
      have h2 : Nat.gcd (Nat.gcd d p) d = Nat.gcd d p :=
        Nat.gcd_eq_left (Nat.gcd_dvd_left d p)
      rw [← h2]
      exact h1
    · rw [Nat.Coprime]
      have h1 : Nat.Coprime (Nat.gcd d (p - 1)) d := by
        rw [← h_gcd_dp1, ← hd_gcd]
        exact h_cop_d23
      have h2 : Nat.gcd (Nat.gcd d (p - 1)) d = Nat.gcd d (p - 1) :=
        Nat.gcd_eq_left (Nat.gcd_dvd_left d (p - 1))
      rw [← h2]
      exact h1
  exact ⟨⟨h_gcd_b_ta, h_gcd_b_tbar, h_gcd_d_rc, h_gcd_d_uc⟩,
         ⟨⟨h_b_iff_ta, h_b_iff_tbar, h_b_iff_eq_ta, h_b_iff_eq_tbar, h_b_iff_eq_both, h_b_iff_step⟩,
          ⟨h_d_iff_rc, h_d_iff_uc, h_d_iff_eq_rc, h_d_iff_eq_uc, h_d_iff_eq_both, h_d_iff_step⟩,
          h_b_cof, h_d_cof⟩,
         ⟨h_collin_anti, h_cop_rig, h_b_excl, h_d_excl⟩⟩

/-- **Shift-Vector Sum Duality and Unshifted Edge-Sum Bridge Theorem**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`:
1. **Fundamental Shift-Vector Sum Duality & Coprimality**:
   - `(wbar_p + v_q) + 2 * w_p = Q₂ + P₂` and `(sbar_p + z_q) + 2 * s_p = Q₃ + P₃`.
   - Exact cross-determinant between the two global shift vectors:
     `(wbar_p + v_q) * s_p = (sbar_p + z_q) * w_p + p + q`.
   - Convergent-sum unimodular coprimality and shift-vector coprimality:
     `Nat.Coprime (Q₂ + P₂) (Q₃ + P₃)`,
     `Nat.Coprime (Nat.gcd (2 * w_p) (2 * s_p)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q))`,
     `Nat.Coprime 2 (Nat.gcd (wbar_p + v_q) (sbar_p + z_q))`, and
     `Nat.Coprime (Nat.gcd w_p s_p) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q))`.
2. **Exact Bridge for the `2(w_p, s_p)`-Shifted Edge-Sum Lattice Vectors `E₁°, E₂°, F₁°, F₂°`**:
   - Coordinate GCDs:
     `Nat.gcd (Q₂ * (2 * t_a) + P₂ * d) (Q₃ * (2 * t_a) + P₃ * d) = Nat.gcd (2 * t_a) d`,
     `Nat.gcd (Q₂ * (2 * tbar_a) + P₂ * d) (Q₃ * (2 * tbar_a) + P₃ * d) = Nat.gcd (2 * tbar_a) d`,
     `Nat.gcd (Q₂ * b + P₂ * (2 * u_c)) (Q₃ * b + P₃ * (2 * u_c)) = Nat.gcd b (2 * u_c)`,
     `Nat.gcd (Q₂ * b + P₂ * (2 * r_c)) (Q₃ * b + P₃ * (2 * r_c)) = Nat.gcd b (2 * r_c)`.
   - Opposite-pair midpoint sums:
     `E₁° + E₂° = F₁° + F₂° = 2 * M = 2 * (Q₂ * b + P₂ * d, Q₃ * b + P₃ * d)`.
   - Shift-free linear relations between `(E₁, F₁)` and `(E₂, F₂)`:
     `(Q₂ * b + 2 * w_c * d) + (Q₂ * (2 * t_a) + P₂ * d) = (2 * w_a * b + P₂ * d) + (Q₂ * b + P₂ * (2 * u_c))`,
     `(Q₃ * b + 2 * s_c * d) + (Q₃ * (2 * t_a) + P₃ * d) = (2 * s_a * b + P₃ * d) + (Q₃ * b + P₃ * (2 * u_c))`,
     `(Q₂ * b + 2 * v_c * d) + (Q₂ * (2 * tbar_a) + P₂ * d) = (2 * wbar_a * b + P₂ * d) + (Q₂ * b + P₂ * (2 * r_c))`,
     `(Q₃ * b + 2 * z_c * d) + (Q₃ * (2 * tbar_a) + P₃ * d) = (2 * sbar_a * b + P₃ * d) + (Q₃ * b + P₃ * (2 * r_c))`.
3. **All 6 Pairwise Cross-Determinants of `E₁°, E₂°, F₁°, F₂°` and 4 Midpoint Cross-Determinants with `M`**:
   - Opposite-pair cross-determinants of `(E₁°, E₂°)` and `(F₂°, F₁°)`.
   - All 4 adjacent cross-determinants of `{E₁°, E₂°}` with `{F₁°, F₂°}`.
   - All 4 midpoint cross-determinants of `E₁', E₂', F₁', F₂'` with `M = (Q₂ * b + P₂ * d, Q₃ * b + P₃ * d)`.
4. **Midpoint Divisibility Collapse of `E₁', E₂', F₁', F₂'`**:
   - `b ∣ 2 * q + 1 ↔ Q₂ * (2 * t_a + 1) + P₂ * (d + 1) = (Q₂ * b + P₂ * d) + P₂ ↔ Q₂ * (2 * t_a + 1) + P₂ * (d + 1) = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + 2 * P₂`.
   - `d ∣ 2 * p - 1 ↔ Q₂ * (b + 1) + P₂ * (2 * u_c + 1) = (Q₂ * b + P₂ * d) + Q₂ ↔ Q₂ * (b + 1) + P₂ * (2 * u_c + 1) = (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + 2 * Q₂`. -/
theorem shift_vector_sum_duality_and_unshifted_edge_sum_bridge_of_lt_Q₃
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
    -- 1. Shift-vector sum duality & coprimality
    (((wbar_p + v_q) + 2 * w_p = Q₂ + P₂ ∧
      (sbar_p + z_q) + 2 * s_p = Q₃ + P₃) ∧
     (wbar_p + v_q) * s_p = (sbar_p + z_q) * w_p + p + q ∧
     Nat.Coprime (Q₂ + P₂) (Q₃ + P₃) ∧
     Nat.Coprime (Nat.gcd (2 * w_p) (2 * s_p)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
     Nat.Coprime 2 (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
     Nat.Coprime (Nat.gcd w_p s_p) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q))) ∧
    -- 2. Coordinate GCDs, midpoint sums, and shift-free linear relations for E₁°, E₂°, F₁°, F₂°
    ((Nat.gcd (Q₂ * (2 * t_a) + P₂ * d) (Q₃ * (2 * t_a) + P₃ * d) = Nat.gcd (2 * t_a) d ∧
      Nat.gcd (Q₂ * (2 * tbar_a) + P₂ * d) (Q₃ * (2 * tbar_a) + P₃ * d) = Nat.gcd (2 * tbar_a) d ∧
      Nat.gcd (Q₂ * b + P₂ * (2 * u_c)) (Q₃ * b + P₃ * (2 * u_c)) = Nat.gcd b (2 * u_c) ∧
      Nat.gcd (Q₂ * b + P₂ * (2 * r_c)) (Q₃ * b + P₃ * (2 * r_c)) = Nat.gcd b (2 * r_c)) ∧
     ((Q₂ * (2 * t_a) + P₂ * d) + (Q₂ * (2 * tbar_a) + P₂ * d) = 2 * (Q₂ * b + P₂ * d) ∧
      (Q₃ * (2 * t_a) + P₃ * d) + (Q₃ * (2 * tbar_a) + P₃ * d) = 2 * (Q₃ * b + P₃ * d) ∧
      (Q₂ * b + P₂ * (2 * u_c)) + (Q₂ * b + P₂ * (2 * r_c)) = 2 * (Q₂ * b + P₂ * d) ∧
      (Q₃ * b + P₃ * (2 * u_c)) + (Q₃ * b + P₃ * (2 * r_c)) = 2 * (Q₃ * b + P₃ * d)) ∧
     ((Q₂ * b + 2 * w_c * d) + (Q₂ * (2 * t_a) + P₂ * d) =
        (2 * w_a * b + P₂ * d) + (Q₂ * b + P₂ * (2 * u_c)) ∧
      (Q₃ * b + 2 * s_c * d) + (Q₃ * (2 * t_a) + P₃ * d) =
        (2 * s_a * b + P₃ * d) + (Q₃ * b + P₃ * (2 * u_c)) ∧
      (Q₂ * b + 2 * v_c * d) + (Q₂ * (2 * tbar_a) + P₂ * d) =
        (2 * wbar_a * b + P₂ * d) + (Q₂ * b + P₂ * (2 * r_c)) ∧
      (Q₃ * b + 2 * z_c * d) + (Q₃ * (2 * tbar_a) + P₃ * d) =
        (2 * sbar_a * b + P₃ * d) + (Q₃ * b + P₃ * (2 * r_c)))) ∧
    -- 3. Pairwise cross-determinants of E₁°, E₂°, F₁°, F₂° and midpoint cross-determinants with M
    (((Q₃ * (2 * t_a) + P₃ * d) * (Q₂ * (2 * tbar_a) + P₂ * d) + 2 * t_a * d =
        (Q₂ * (2 * t_a) + P₂ * d) * (Q₃ * (2 * tbar_a) + P₃ * d) + 2 * tbar_a * d ∧
      (Q₃ * b + P₃ * (2 * r_c)) * (Q₂ * b + P₂ * (2 * u_c)) + 2 * b * u_c =
        (Q₂ * b + P₂ * (2 * r_c)) * (Q₃ * b + P₃ * (2 * u_c)) + 2 * b * r_c ∧
      (Q₃ * b + P₃ * (2 * u_c)) * (Q₂ * (2 * t_a) + P₂ * d) + b * d =
        (Q₂ * b + P₂ * (2 * u_c)) * (Q₃ * (2 * t_a) + P₃ * d) + 4 * t_a * u_c ∧
      (Q₃ * b + P₃ * (2 * r_c)) * (Q₂ * (2 * tbar_a) + P₂ * d) + b * d =
        (Q₂ * b + P₂ * (2 * r_c)) * (Q₃ * (2 * tbar_a) + P₃ * d) + 4 * tbar_a * r_c ∧
      (Q₃ * b + P₃ * (2 * r_c)) * (Q₂ * (2 * t_a) + P₂ * d) + b * d =
        (Q₂ * b + P₂ * (2 * r_c)) * (Q₃ * (2 * t_a) + P₃ * d) + 4 * t_a * r_c ∧
      (Q₃ * b + P₃ * (2 * u_c)) * (Q₂ * (2 * tbar_a) + P₂ * d) + b * d =
        (Q₂ * b + P₂ * (2 * u_c)) * (Q₃ * (2 * tbar_a) + P₃ * d) + 4 * tbar_a * u_c) ∧
     ((Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * b + P₂ * d) + (2 * t_a + 1) * d =
        (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * b + P₃ * d) + b * (d + 1) ∧
      (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * b + P₂ * d) + (2 * tbar_a - 1) * d =
        (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * b + P₃ * d) + b * (d - 1) ∧
      (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * b + P₂ * d) + (b + 1) * d =
        (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * b + P₃ * d) + b * (2 * u_c + 1) ∧
      (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * d) + (b - 1) * d =
        (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * d) + b * (2 * r_c - 1))) ∧
    -- 4. Midpoint divisibility collapse of E₁', E₂', F₁', F₂'
    (((b ∣ 2 * q + 1 ↔ Q₂ * (2 * t_a + 1) + P₂ * (d + 1) = (Q₂ * b + P₂ * d) + P₂) ∧
      (b ∣ 2 * q + 1 ↔
        Q₂ * (2 * t_a + 1) + P₂ * (d + 1) = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + 2 * P₂)) ∧
     ((d ∣ 2 * p - 1 ↔ Q₂ * (b + 1) + P₂ * (2 * u_c + 1) = (Q₂ * b + P₂ * d) + Q₂) ∧
      (d ∣ 2 * p - 1 ↔
        Q₂ * (b + 1) + P₂ * (2 * u_c + 1) = (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + 2 * Q₂))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hP₂ : 0 < P₂ := Nat.lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb_pos
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_2tbar_pos : 1 ≤ 2 * tbar_a := le_trans htbar_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2tbar1 : 2 * tbar_a - 1 + 1 = 2 * tbar_a := Nat.sub_add_cancel h_2tbar_pos
  have h_2rc_pos : 1 ≤ 2 * r_c := le_trans hr_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2r1 : 2 * r_c - 1 + 1 = 2 * r_c := Nat.sub_add_cancel h_2rc_pos
  have h_ds := doubly_shifted_remainder_lattice_and_triple_coprime_factorization_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sum_2b : (2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b := h_ds.1.1.1
  have h_sum_2d : (2 * r_c - 1) + (2 * u_c + 1) = 2 * d := h_ds.1.1.2.2.1
  clear h_ds
  have h_sum_b : 2 * t_a + 2 * tbar_a = 2 * b := by
    calc 2 * t_a + 2 * tbar_a = 2 * t_a + (2 * tbar_a - 1 + 1) := by rw [h_2tbar1]
      _ = (2 * t_a + 1) + (2 * tbar_a - 1) := by ring
      _ = 2 * b := h_sum_2b
  have h_sum_d : 2 * u_c + 2 * r_c = 2 * d := by
    calc 2 * u_c + 2 * r_c = 2 * u_c + (2 * r_c - 1 + 1) := by rw [h_2r1]
      _ = (2 * r_c - 1) + (2 * u_c + 1) := by ring
      _ = 2 * d := h_sum_2d
  have h_es := edge_sum_uncoupled_remainder_shifts_and_global_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_e1_wp_w : 2 * w_a * b + P₂ * d = (Q₂ * (2 * t_a) + P₂ * d) + 2 * w_p := h_es.1.1.1.1
  have h_e1_wp_s : 2 * s_a * b + P₃ * d = (Q₃ * (2 * t_a) + P₃ * d) + 2 * s_p := h_es.1.1.1.2
  have h_e2_wp_w : (2 * wbar_a * b + P₂ * d) + 2 * w_p = Q₂ * (2 * tbar_a) + P₂ * d := h_es.1.1.2.1.1
  have h_e2_wp_s : (2 * sbar_a * b + P₃ * d) + 2 * s_p = Q₃ * (2 * tbar_a) + P₃ * d := h_es.1.1.2.1.2
  have h_f1_wp_w : Q₂ * b + 2 * w_c * d = (Q₂ * b + P₂ * (2 * u_c)) + 2 * w_p := h_es.1.1.2.2.1.1
  have h_f1_wp_s : Q₃ * b + 2 * s_c * d = (Q₃ * b + P₃ * (2 * u_c)) + 2 * s_p := h_es.1.1.2.2.1.2
  have h_f2_wp_w : (Q₂ * b + 2 * v_c * d) + 2 * w_p = Q₂ * b + P₂ * (2 * r_c) := h_es.1.1.2.2.2.1
  have h_f2_wp_s : (Q₃ * b + 2 * z_c * d) + 2 * s_p = Q₃ * b + P₃ * (2 * r_c) := h_es.1.1.2.2.2.2
  have h_e1_c_w : (2 * w_a * b + P₂ * d) + (wbar_p + v_q) = Q₂ * (2 * t_a + 1) + P₂ * (d + 1) := h_es.1.2.1.1
  have h_e1_c_s : (2 * s_a * b + P₃ * d) + (sbar_p + z_q) = Q₃ * (2 * t_a + 1) + P₃ * (d + 1) := h_es.1.2.1.2
  clear h_es
  have h_bil := universal_bilinear_remainder_shift_determinants_and_complement_switched_grid_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_bilin : ∀ x₁ y₁ x₂ y₂ : ℕ,
      (Q₃ * x₁ + P₃ * y₁) * (Q₂ * x₂ + P₂ * y₂) + x₁ * y₂ =
      (Q₂ * x₁ + P₂ * y₁) * (Q₃ * x₂ + P₃ * y₂) + y₁ * x₂ := h_bil.1.1
  clear h_bil
  have h_ugr := universal_global_remainder_determinants_and_nine_point_grid_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_univ_wp : ∀ x y : ℕ,
      (Q₂ * x + P₂ * y) * s_p = (Q₃ * x + P₃ * y) * w_p + p * x + q * y := h_ugr.1.1
  clear h_ugr
  have h_mc := doubled_remainder_midpoint_collapse_and_coprime_rigidity_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_b_iff_eq_ta : b ∣ 2 * q + 1 ↔ 2 * t_a + 1 = b := h_mc.2.1.1.2.2.1
  have h_b_iff_eq_both : b ∣ 2 * q + 1 ↔ 2 * t_a + 1 = 2 * tbar_a - 1 := h_mc.2.1.1.2.2.2.2.1
  have h_d_iff_eq_uc : d ∣ 2 * p - 1 ↔ 2 * u_c + 1 = d := h_mc.2.1.2.1.2.2.2.1
  have h_d_iff_eq_both : d ∣ 2 * p - 1 ↔ 2 * r_c - 1 = 2 * u_c + 1 := h_mc.2.1.2.1.2.2.2.2.1
  clear h_mc
  -- 1. Shift-vector sum duality & coprimality
  have h_shift_sum_w : (wbar_p + v_q) + 2 * w_p = Q₂ + P₂ := by
    apply Nat.add_left_cancel (n := Q₂ * (2 * t_a) + P₂ * d)
    calc (Q₂ * (2 * t_a) + P₂ * d) + ((wbar_p + v_q) + 2 * w_p)
        = ((Q₂ * (2 * t_a) + P₂ * d) + 2 * w_p) + (wbar_p + v_q) := by ring
      _ = (2 * w_a * b + P₂ * d) + (wbar_p + v_q) := by rw [← h_e1_wp_w]
      _ = Q₂ * (2 * t_a + 1) + P₂ * (d + 1) := h_e1_c_w
      _ = (Q₂ * (2 * t_a) + P₂ * d) + (Q₂ + P₂) := by ring
  have h_shift_sum_s : (sbar_p + z_q) + 2 * s_p = Q₃ + P₃ := by
    apply Nat.add_left_cancel (n := Q₃ * (2 * t_a) + P₃ * d)
    calc (Q₃ * (2 * t_a) + P₃ * d) + ((sbar_p + z_q) + 2 * s_p)
        = ((Q₃ * (2 * t_a) + P₃ * d) + 2 * s_p) + (sbar_p + z_q) := by ring
      _ = (2 * s_a * b + P₃ * d) + (sbar_p + z_q) := by rw [← h_e1_wp_s]
      _ = Q₃ * (2 * t_a + 1) + P₃ * (d + 1) := h_e1_c_s
      _ = (Q₃ * (2 * t_a) + P₃ * d) + (Q₃ + P₃) := by ring
  have h_shift_det : (wbar_p + v_q) * s_p = (sbar_p + z_q) * w_p + p + q := by
    apply Nat.add_right_cancel (m := 2 * w_p * s_p)
    have h1 := h_univ_wp 1 1
    calc (wbar_p + v_q) * s_p + 2 * w_p * s_p
        = ((wbar_p + v_q) + 2 * w_p) * s_p := by ring
      _ = (Q₂ + P₂) * s_p := by rw [h_shift_sum_w]
      _ = (Q₂ * 1 + P₂ * 1) * s_p := by ring
      _ = (Q₃ * 1 + P₃ * 1) * w_p + p * 1 + q * 1 := h1
      _ = (Q₃ + P₃) * w_p + p + q := by ring
      _ = ((sbar_p + z_q) + 2 * s_p) * w_p + p + q := by rw [← h_shift_sum_s]
      _ = ((sbar_p + z_q) * w_p + p + q) + 2 * w_p * s_p := by ring
  -- Helper: SL₂(ℤ) GCD preservation for L(x, y) = (Q₂*x + P₂*y, Q₃*x + P₃*y)
  have h_sl2_gcd : ∀ x y : ℕ,
      Nat.gcd (Q₂ * x + P₂ * y) (Q₃ * x + P₃ * y) = Nat.gcd x y := by
    intro x y
    apply Nat.dvd_antisymm
    · have h_x' : (Q₂ * x + P₂ * y) * P₃ = (Q₃ * x + P₃ * y) * P₂ + x := by
        calc (Q₂ * x + P₂ * y) * P₃
            = (P₃ * Q₂) * x + P₃ * P₂ * y := by ring
          _ = (Q₃ * P₂ + 1) * x + P₃ * P₂ * y := by rw [h_det3]
          _ = (Q₃ * x + P₃ * y) * P₂ + x := by ring
      have h_y' : (Q₃ * x + P₃ * y) * Q₂ = (Q₂ * x + P₂ * y) * Q₃ + y := by
        calc (Q₃ * x + P₃ * y) * Q₂
            = Q₃ * Q₂ * x + (P₃ * Q₂) * y := by ring
          _ = Q₃ * Q₂ * x + (Q₃ * P₂ + 1) * y := by rw [h_det3]
          _ = (Q₂ * x + P₂ * y) * Q₃ + y := by ring
      have hg_w : Nat.gcd (Q₂ * x + P₂ * y) (Q₃ * x + P₃ * y) ∣ Q₂ * x + P₂ * y :=
        Nat.gcd_dvd_left _ _
      have hg_s : Nat.gcd (Q₂ * x + P₂ * y) (Q₃ * x + P₃ * y) ∣ Q₃ * x + P₃ * y :=
        Nat.gcd_dvd_right _ _
      have hg_x : Nat.gcd (Q₂ * x + P₂ * y) (Q₃ * x + P₃ * y) ∣ x := by
        have h1 : Nat.gcd (Q₂ * x + P₂ * y) (Q₃ * x + P₃ * y) ∣ (Q₃ * x + P₃ * y) * P₂ + x := by
          rw [← h_x']
          exact dvd_mul_of_dvd_left hg_w P₃
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hg_s P₂)).mp h1
      have hg_y : Nat.gcd (Q₂ * x + P₂ * y) (Q₃ * x + P₃ * y) ∣ y := by
        have h1 : Nat.gcd (Q₂ * x + P₂ * y) (Q₃ * x + P₃ * y) ∣ (Q₂ * x + P₂ * y) * Q₃ + y := by
          rw [← h_y']
          exact dvd_mul_of_dvd_left hg_s Q₂
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hg_w Q₃)).mp h1
      exact Nat.dvd_gcd hg_x hg_y
    · exact Nat.dvd_gcd
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) Q₂)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) P₂))
        (dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) Q₃)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) P₃))
  have h_cop_QP : Nat.Coprime (Q₂ + P₂) (Q₃ + P₃) := by
    rw [Nat.Coprime]
    have h := h_sl2_gcd 1 1
    simp only [mul_one] at h
    exact h
  have h_cop_shifts :
      Nat.Coprime (Nat.gcd (2 * w_p) (2 * s_p)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hg1 : Nat.gcd (Nat.gcd (2 * w_p) (2 * s_p)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣ Q₂ + P₂ := by
      rw [← h_shift_sum_w]
      exact dvd_add
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    have hg2 : Nat.gcd (Nat.gcd (2 * w_p) (2 * s_p)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣ Q₃ + P₃ := by
      rw [← h_shift_sum_s]
      exact dvd_add
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have hg : Nat.gcd (Nat.gcd (2 * w_p) (2 * s_p)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        Nat.gcd (Q₂ + P₂) (Q₃ + P₃) := Nat.dvd_gcd hg1 hg2
    rwa [h_cop_QP] at hg
  have h_2_dvd_gcd : 2 ∣ Nat.gcd (2 * w_p) (2 * s_p) :=
    Nat.dvd_gcd ⟨w_p, rfl⟩ ⟨s_p, rfl⟩
  have h_wp_dvd_gcd : Nat.gcd w_p s_p ∣ Nat.gcd (2 * w_p) (2 * s_p) :=
    Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left w_p s_p) 2)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right w_p s_p) 2)
  have h_cop_2_comb : Nat.Coprime 2 (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) :=
    h_cop_shifts.of_dvd_left h_2_dvd_gcd
  have h_cop_wp_comb : Nat.Coprime (Nat.gcd w_p s_p) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) :=
    h_cop_shifts.of_dvd_left h_wp_dvd_gcd
  -- 2. Coordinate GCDs, midpoint sums, and shift-free linear relations for E₁°, E₂°, F₁°, F₂°
  have h_sum_e0_w : (Q₂ * (2 * t_a) + P₂ * d) + (Q₂ * (2 * tbar_a) + P₂ * d) = 2 * (Q₂ * b + P₂ * d) := by
    calc (Q₂ * (2 * t_a) + P₂ * d) + (Q₂ * (2 * tbar_a) + P₂ * d)
        = Q₂ * (2 * t_a + 2 * tbar_a) + 2 * (P₂ * d) := by ring
      _ = Q₂ * (2 * b) + 2 * (P₂ * d) := by rw [h_sum_b]
      _ = 2 * (Q₂ * b + P₂ * d) := by ring
  have h_sum_e0_s : (Q₃ * (2 * t_a) + P₃ * d) + (Q₃ * (2 * tbar_a) + P₃ * d) = 2 * (Q₃ * b + P₃ * d) := by
    calc (Q₃ * (2 * t_a) + P₃ * d) + (Q₃ * (2 * tbar_a) + P₃ * d)
        = Q₃ * (2 * t_a + 2 * tbar_a) + 2 * (P₃ * d) := by ring
      _ = Q₃ * (2 * b) + 2 * (P₃ * d) := by rw [h_sum_b]
      _ = 2 * (Q₃ * b + P₃ * d) := by ring
  have h_sum_f0_w : (Q₂ * b + P₂ * (2 * u_c)) + (Q₂ * b + P₂ * (2 * r_c)) = 2 * (Q₂ * b + P₂ * d) := by
    calc (Q₂ * b + P₂ * (2 * u_c)) + (Q₂ * b + P₂ * (2 * r_c))
        = 2 * (Q₂ * b) + P₂ * (2 * u_c + 2 * r_c) := by ring
      _ = 2 * (Q₂ * b) + P₂ * (2 * d) := by rw [h_sum_d]
      _ = 2 * (Q₂ * b + P₂ * d) := by ring
  have h_sum_f0_s : (Q₃ * b + P₃ * (2 * u_c)) + (Q₃ * b + P₃ * (2 * r_c)) = 2 * (Q₃ * b + P₃ * d) := by
    calc (Q₃ * b + P₃ * (2 * u_c)) + (Q₃ * b + P₃ * (2 * r_c))
        = 2 * (Q₃ * b) + P₃ * (2 * u_c + 2 * r_c) := by ring
      _ = 2 * (Q₃ * b) + P₃ * (2 * d) := by rw [h_sum_d]
      _ = 2 * (Q₃ * b + P₃ * d) := by ring
  have h_rel_ef1_w : (Q₂ * b + 2 * w_c * d) + (Q₂ * (2 * t_a) + P₂ * d) =
      (2 * w_a * b + P₂ * d) + (Q₂ * b + P₂ * (2 * u_c)) := by
    calc (Q₂ * b + 2 * w_c * d) + (Q₂ * (2 * t_a) + P₂ * d)
        = ((Q₂ * b + P₂ * (2 * u_c)) + 2 * w_p) + (Q₂ * (2 * t_a) + P₂ * d) := by rw [h_f1_wp_w]
      _ = ((Q₂ * (2 * t_a) + P₂ * d) + 2 * w_p) + (Q₂ * b + P₂ * (2 * u_c)) := by ring
      _ = (2 * w_a * b + P₂ * d) + (Q₂ * b + P₂ * (2 * u_c)) := by rw [← h_e1_wp_w]
  have h_rel_ef1_s : (Q₃ * b + 2 * s_c * d) + (Q₃ * (2 * t_a) + P₃ * d) =
      (2 * s_a * b + P₃ * d) + (Q₃ * b + P₃ * (2 * u_c)) := by
    calc (Q₃ * b + 2 * s_c * d) + (Q₃ * (2 * t_a) + P₃ * d)
        = ((Q₃ * b + P₃ * (2 * u_c)) + 2 * s_p) + (Q₃ * (2 * t_a) + P₃ * d) := by rw [h_f1_wp_s]
      _ = ((Q₃ * (2 * t_a) + P₃ * d) + 2 * s_p) + (Q₃ * b + P₃ * (2 * u_c)) := by ring
      _ = (2 * s_a * b + P₃ * d) + (Q₃ * b + P₃ * (2 * u_c)) := by rw [← h_e1_wp_s]
  have h_rel_ef2_w : (Q₂ * b + 2 * v_c * d) + (Q₂ * (2 * tbar_a) + P₂ * d) =
      (2 * wbar_a * b + P₂ * d) + (Q₂ * b + P₂ * (2 * r_c)) := by
    calc (Q₂ * b + 2 * v_c * d) + (Q₂ * (2 * tbar_a) + P₂ * d)
        = (Q₂ * b + 2 * v_c * d) + ((2 * wbar_a * b + P₂ * d) + 2 * w_p) := by rw [← h_e2_wp_w]
      _ = (2 * wbar_a * b + P₂ * d) + ((Q₂ * b + 2 * v_c * d) + 2 * w_p) := by ring
      _ = (2 * wbar_a * b + P₂ * d) + (Q₂ * b + P₂ * (2 * r_c)) := by rw [h_f2_wp_w]
  have h_rel_ef2_s : (Q₃ * b + 2 * z_c * d) + (Q₃ * (2 * tbar_a) + P₃ * d) =
      (2 * sbar_a * b + P₃ * d) + (Q₃ * b + P₃ * (2 * r_c)) := by
    calc (Q₃ * b + 2 * z_c * d) + (Q₃ * (2 * tbar_a) + P₃ * d)
        = (Q₃ * b + 2 * z_c * d) + ((2 * sbar_a * b + P₃ * d) + 2 * s_p) := by rw [← h_e2_wp_s]
      _ = (2 * sbar_a * b + P₃ * d) + ((Q₃ * b + 2 * z_c * d) + 2 * s_p) := by ring
      _ = (2 * sbar_a * b + P₃ * d) + (Q₃ * b + P₃ * (2 * r_c)) := by rw [h_f2_wp_s]
  -- 3. Pairwise cross-determinants of E₁°, E₂°, F₁°, F₂° and midpoint cross-determinants with M
  have h_det_e0 : (Q₃ * (2 * t_a) + P₃ * d) * (Q₂ * (2 * tbar_a) + P₂ * d) + 2 * t_a * d =
      (Q₂ * (2 * t_a) + P₂ * d) * (Q₃ * (2 * tbar_a) + P₃ * d) + 2 * tbar_a * d := by
    have h := h_bilin (2 * t_a) d (2 * tbar_a) d
    calc (Q₃ * (2 * t_a) + P₃ * d) * (Q₂ * (2 * tbar_a) + P₂ * d) + 2 * t_a * d
        = (Q₂ * (2 * t_a) + P₂ * d) * (Q₃ * (2 * tbar_a) + P₃ * d) + d * (2 * tbar_a) := h
      _ = (Q₂ * (2 * t_a) + P₂ * d) * (Q₃ * (2 * tbar_a) + P₃ * d) + 2 * tbar_a * d := by ring
  have h_det_f0 : (Q₃ * b + P₃ * (2 * r_c)) * (Q₂ * b + P₂ * (2 * u_c)) + 2 * b * u_c =
      (Q₂ * b + P₂ * (2 * r_c)) * (Q₃ * b + P₃ * (2 * u_c)) + 2 * b * r_c := by
    have h := h_bilin b (2 * r_c) b (2 * u_c)
    calc (Q₃ * b + P₃ * (2 * r_c)) * (Q₂ * b + P₂ * (2 * u_c)) + 2 * b * u_c
        = (Q₃ * b + P₃ * (2 * r_c)) * (Q₂ * b + P₂ * (2 * u_c)) + b * (2 * u_c) := by ring
      _ = (Q₂ * b + P₂ * (2 * r_c)) * (Q₃ * b + P₃ * (2 * u_c)) + (2 * r_c) * b := h
      _ = (Q₂ * b + P₂ * (2 * r_c)) * (Q₃ * b + P₃ * (2 * u_c)) + 2 * b * r_c := by ring
  have h_det_f01_e01 : (Q₃ * b + P₃ * (2 * u_c)) * (Q₂ * (2 * t_a) + P₂ * d) + b * d =
      (Q₂ * b + P₂ * (2 * u_c)) * (Q₃ * (2 * t_a) + P₃ * d) + 4 * t_a * u_c := by
    have h := h_bilin b (2 * u_c) (2 * t_a) d
    calc (Q₃ * b + P₃ * (2 * u_c)) * (Q₂ * (2 * t_a) + P₂ * d) + b * d
        = (Q₂ * b + P₂ * (2 * u_c)) * (Q₃ * (2 * t_a) + P₃ * d) + (2 * u_c) * (2 * t_a) := h
      _ = (Q₂ * b + P₂ * (2 * u_c)) * (Q₃ * (2 * t_a) + P₃ * d) + 4 * t_a * u_c := by ring
  have h_det_f02_e02 : (Q₃ * b + P₃ * (2 * r_c)) * (Q₂ * (2 * tbar_a) + P₂ * d) + b * d =
      (Q₂ * b + P₂ * (2 * r_c)) * (Q₃ * (2 * tbar_a) + P₃ * d) + 4 * tbar_a * r_c := by
    have h := h_bilin b (2 * r_c) (2 * tbar_a) d
    calc (Q₃ * b + P₃ * (2 * r_c)) * (Q₂ * (2 * tbar_a) + P₂ * d) + b * d
        = (Q₂ * b + P₂ * (2 * r_c)) * (Q₃ * (2 * tbar_a) + P₃ * d) + (2 * r_c) * (2 * tbar_a) := h
      _ = (Q₂ * b + P₂ * (2 * r_c)) * (Q₃ * (2 * tbar_a) + P₃ * d) + 4 * tbar_a * r_c := by ring
  have h_det_f02_e01 : (Q₃ * b + P₃ * (2 * r_c)) * (Q₂ * (2 * t_a) + P₂ * d) + b * d =
      (Q₂ * b + P₂ * (2 * r_c)) * (Q₃ * (2 * t_a) + P₃ * d) + 4 * t_a * r_c := by
    have h := h_bilin b (2 * r_c) (2 * t_a) d
    calc (Q₃ * b + P₃ * (2 * r_c)) * (Q₂ * (2 * t_a) + P₂ * d) + b * d
        = (Q₂ * b + P₂ * (2 * r_c)) * (Q₃ * (2 * t_a) + P₃ * d) + (2 * r_c) * (2 * t_a) := h
      _ = (Q₂ * b + P₂ * (2 * r_c)) * (Q₃ * (2 * t_a) + P₃ * d) + 4 * t_a * r_c := by ring
  have h_det_f01_e02 : (Q₃ * b + P₃ * (2 * u_c)) * (Q₂ * (2 * tbar_a) + P₂ * d) + b * d =
      (Q₂ * b + P₂ * (2 * u_c)) * (Q₃ * (2 * tbar_a) + P₃ * d) + 4 * tbar_a * u_c := by
    have h := h_bilin b (2 * u_c) (2 * tbar_a) d
    calc (Q₃ * b + P₃ * (2 * u_c)) * (Q₂ * (2 * tbar_a) + P₂ * d) + b * d
        = (Q₂ * b + P₂ * (2 * u_c)) * (Q₃ * (2 * tbar_a) + P₃ * d) + (2 * u_c) * (2 * tbar_a) := h
      _ = (Q₂ * b + P₂ * (2 * u_c)) * (Q₃ * (2 * tbar_a) + P₃ * d) + 4 * tbar_a * u_c := by ring
  have h_det_e1_m : (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * b + P₂ * d) + (2 * t_a + 1) * d =
      (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * b + P₃ * d) + b * (d + 1) := by
    have h := h_bilin (2 * t_a + 1) (d + 1) b d
    calc (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) * (Q₂ * b + P₂ * d) + (2 * t_a + 1) * d
        = (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * b + P₃ * d) + (d + 1) * b := h
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) * (Q₃ * b + P₃ * d) + b * (d + 1) := by ring
  have h_det_e2_m : (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * b + P₂ * d) + (2 * tbar_a - 1) * d =
      (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * b + P₃ * d) + b * (d - 1) := by
    have h := h_bilin (2 * tbar_a - 1) (d - 1) b d
    calc (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * b + P₂ * d) + (2 * tbar_a - 1) * d
        = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * b + P₃ * d) + (d - 1) * b := h
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * b + P₃ * d) + b * (d - 1) := by ring
  have h_det_f1_m : (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * b + P₂ * d) + (b + 1) * d =
      (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * b + P₃ * d) + b * (2 * u_c + 1) := by
    have h := h_bilin (b + 1) (2 * u_c + 1) b d
    calc (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * b + P₂ * d) + (b + 1) * d
        = (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * b + P₃ * d) + (2 * u_c + 1) * b := h
      _ = (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * b + P₃ * d) + b * (2 * u_c + 1) := by ring
  have h_det_f2_m : (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * d) + (b - 1) * d =
      (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * d) + b * (2 * r_c - 1) := by
    have h := h_bilin (b - 1) (2 * r_c - 1) b d
    calc (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * d) + (b - 1) * d
        = (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * d) + (2 * r_c - 1) * b := h
      _ = (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * d) + b * (2 * r_c - 1) := by ring
  -- 4. Midpoint divisibility collapse of E₁', E₂', F₁', F₂'
  have h_b_e1_m : b ∣ 2 * q + 1 ↔ Q₂ * (2 * t_a + 1) + P₂ * (d + 1) = (Q₂ * b + P₂ * d) + P₂ := by
    rw [h_b_iff_eq_ta]
    constructor
    · intro h
      rw [h]
      ring
    · intro h
      have h1 : Q₂ * (2 * t_a + 1) + P₂ * (d + 1) = Q₂ * b + P₂ * (d + 1) := by
        calc Q₂ * (2 * t_a + 1) + P₂ * (d + 1) = (Q₂ * b + P₂ * d) + P₂ := h
          _ = Q₂ * b + P₂ * (d + 1) := by ring
      exact Nat.eq_of_mul_eq_mul_left hQ₂ (Nat.add_right_cancel h1)
  have h_b_e1_e2 : b ∣ 2 * q + 1 ↔
      Q₂ * (2 * t_a + 1) + P₂ * (d + 1) = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + 2 * P₂ := by
    rw [h_b_iff_eq_both]
    constructor
    · intro h
      calc Q₂ * (2 * t_a + 1) + P₂ * (d + 1)
          = Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1 + 1 + 1) := by rw [h, hd1]
        _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + 2 * P₂ := by ring
    · intro h
      have h1 : Q₂ * (2 * t_a + 1) + P₂ * (d + 1) = Q₂ * (2 * tbar_a - 1) + P₂ * (d + 1) := by
        calc Q₂ * (2 * t_a + 1) + P₂ * (d + 1)
            = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) + 2 * P₂ := h
          _ = Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1 + 1 + 1) := by ring
          _ = Q₂ * (2 * tbar_a - 1) + P₂ * (d + 1) := by rw [hd1]
      exact Nat.eq_of_mul_eq_mul_left hQ₂ (Nat.add_right_cancel h1)
  have h_d_f1_m : d ∣ 2 * p - 1 ↔ Q₂ * (b + 1) + P₂ * (2 * u_c + 1) = (Q₂ * b + P₂ * d) + Q₂ := by
    rw [h_d_iff_eq_uc]
    constructor
    · intro h
      rw [h]
      ring
    · intro h
      have h1 : Q₂ * (b + 1) + P₂ * (2 * u_c + 1) = Q₂ * (b + 1) + P₂ * d := by
        calc Q₂ * (b + 1) + P₂ * (2 * u_c + 1) = (Q₂ * b + P₂ * d) + Q₂ := h
          _ = Q₂ * (b + 1) + P₂ * d := by ring
      exact Nat.eq_of_mul_eq_mul_left hP₂ (Nat.add_left_cancel h1)
  have h_d_f1_f2 : d ∣ 2 * p - 1 ↔
      Q₂ * (b + 1) + P₂ * (2 * u_c + 1) = (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + 2 * Q₂ := by
    rw [h_d_iff_eq_both]
    constructor
    · intro h
      calc Q₂ * (b + 1) + P₂ * (2 * u_c + 1)
          = Q₂ * (b - 1 + 1 + 1) + P₂ * (2 * r_c - 1) := by rw [← h, hb1]
        _ = (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + 2 * Q₂ := by ring
    · intro h
      have h1 : Q₂ * (b + 1) + P₂ * (2 * u_c + 1) = Q₂ * (b + 1) + P₂ * (2 * r_c - 1) := by
        calc Q₂ * (b + 1) + P₂ * (2 * u_c + 1)
            = (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) + 2 * Q₂ := h
          _ = Q₂ * (b - 1 + 1 + 1) + P₂ * (2 * r_c - 1) := by ring
          _ = Q₂ * (b + 1) + P₂ * (2 * r_c - 1) := by rw [hb1]
      exact (Nat.eq_of_mul_eq_mul_left hP₂ (Nat.add_left_cancel h1)).symm
  exact ⟨⟨⟨h_shift_sum_w, h_shift_sum_s⟩, h_shift_det, h_cop_QP, h_cop_shifts, h_cop_2_comb, h_cop_wp_comb⟩,
         ⟨⟨h_sl2_gcd (2 * t_a) d, h_sl2_gcd (2 * tbar_a) d, h_sl2_gcd b (2 * u_c), h_sl2_gcd b (2 * r_c)⟩,
          ⟨h_sum_e0_w, h_sum_e0_s, h_sum_f0_w, h_sum_f0_s⟩,
          ⟨h_rel_ef1_w, h_rel_ef1_s, h_rel_ef2_w, h_rel_ef2_s⟩⟩,
         ⟨⟨h_det_e0, h_det_f0, h_det_f01_e01, h_det_f02_e02, h_det_f02_e01, h_det_f01_e02⟩,
          ⟨h_det_e1_m, h_det_e2_m, h_det_f1_m, h_det_f2_m⟩⟩,
         ⟨⟨h_b_e1_m, h_b_e1_e2⟩, ⟨h_d_f1_m, h_d_f1_f2⟩⟩⟩

/-- **Three-Layer Corner and Edge-Sum Pairwise Coprimality and Cross-Determinant Theorem**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`:
1. **Additive Corner Decompositions Across All Four Quadrants**:
   - `R₁ + R₁' = R₁''`, `R₂ + R₂' = R₂''`, `V₁ + V₁' = V₁''`, `V₂ + V₂' = V₂''`.
2. **Universal Pairwise Coprimality of Coordinate GCDs Across All Three Corner Layers and Both Edge-Sum Layers**:
   - In every quadrant `(t_a, u_c)`, `(tbar_a, r_c)`, `(t_a, r_c)`, `(tbar_a, u_c)`, the unshifted, shifted, and doubled-and-shifted coordinate GCDs are pairwise coprime.
   - Between the `2(w_p, s_p)`-shifted and `(wbar_p + v_q, sbar_p + z_q)`-shifted edge-sum layers:
     `Nat.Coprime (Nat.gcd (2 * t_a) d) (Nat.gcd (2 * t_a + 1) (d + 1))`,
     `Nat.Coprime (Nat.gcd (2 * tbar_a) d) (Nat.gcd (2 * tbar_a - 1) (d - 1))`,
     `Nat.Coprime (Nat.gcd b (2 * u_c)) (Nat.gcd (b + 1) (2 * u_c + 1))`, and
     `Nat.Coprime (Nat.gcd b (2 * r_c)) (Nat.gcd (b - 1) (2 * r_c - 1))`.
3. **Exact Inter-Layer Cross-Determinants & Strict Off-Diagonal Non-Collinearity**:
   - Exact cross-determinants of `(R₁', R₁)`, `(R₂, R₂')`, `(V₁, V₁')`, `(V₂', V₂)`.
   - Strict inequalities `(Q₂ * t_a + P₂ * r_c) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) < (Q₃ * t_a + P₃ * r_c) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1))`
     and `(Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) < (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * tbar_a + P₂ * u_c)`.
   - Exact cross-determinants of `(E₁°, E₁')`, `(E₂', E₂°)`, `(F₁°, F₁')`, `(F₂', F₂°)`. -/
theorem three_layer_corner_and_edge_sum_coprimality_and_determinants_of_lt_Q₃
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
    -- 1. Additive corner decompositions across all four quadrants
    (((Q₂ * t_a + P₂ * u_c) + (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) = Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1) ∧
      (Q₃ * t_a + P₃ * u_c) + (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) = Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) ∧
     ((Q₂ * tbar_a + P₂ * r_c) + (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) = Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1) ∧
      (Q₃ * tbar_a + P₃ * r_c) + (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) = Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) ∧
     ((Q₂ * t_a + P₂ * r_c) + (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1) ∧
      (Q₃ * t_a + P₃ * r_c) + (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) ∧
     ((Q₂ * tbar_a + P₂ * u_c) + (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) = Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1) ∧
      (Q₃ * tbar_a + P₃ * u_c) + (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) = Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1))) ∧
    -- 2. Universal pairwise coprimality of coordinate GCDs across all three corner layers and both edge-sum layers
    (((Nat.Coprime (Nat.gcd t_a u_c) (Nat.gcd (t_a + 1) (u_c + 1)) ∧
       Nat.Coprime (Nat.gcd t_a u_c) (Nat.gcd (2 * t_a + 1) (2 * u_c + 1)) ∧
       Nat.Coprime (Nat.gcd (t_a + 1) (u_c + 1)) (Nat.gcd (2 * t_a + 1) (2 * u_c + 1))) ∧
      (Nat.Coprime (Nat.gcd tbar_a r_c) (Nat.gcd (tbar_a - 1) (r_c - 1)) ∧
       Nat.Coprime (Nat.gcd tbar_a r_c) (Nat.gcd (2 * tbar_a - 1) (2 * r_c - 1)) ∧
       Nat.Coprime (Nat.gcd (tbar_a - 1) (r_c - 1)) (Nat.gcd (2 * tbar_a - 1) (2 * r_c - 1))) ∧
      (Nat.Coprime (Nat.gcd t_a r_c) (Nat.gcd (t_a + 1) (r_c - 1)) ∧
       Nat.Coprime (Nat.gcd t_a r_c) (Nat.gcd (2 * t_a + 1) (2 * r_c - 1)) ∧
       Nat.Coprime (Nat.gcd (t_a + 1) (r_c - 1)) (Nat.gcd (2 * t_a + 1) (2 * r_c - 1))) ∧
      (Nat.Coprime (Nat.gcd tbar_a u_c) (Nat.gcd (tbar_a - 1) (u_c + 1)) ∧
       Nat.Coprime (Nat.gcd tbar_a u_c) (Nat.gcd (2 * tbar_a - 1) (2 * u_c + 1)) ∧
       Nat.Coprime (Nat.gcd (tbar_a - 1) (u_c + 1)) (Nat.gcd (2 * tbar_a - 1) (2 * u_c + 1)))) ∧
     (Nat.Coprime (Nat.gcd (2 * t_a) d) (Nat.gcd (2 * t_a + 1) (d + 1)) ∧
      Nat.Coprime (Nat.gcd (2 * tbar_a) d) (Nat.gcd (2 * tbar_a - 1) (d - 1)) ∧
      Nat.Coprime (Nat.gcd b (2 * u_c)) (Nat.gcd (b + 1) (2 * u_c + 1)) ∧
      Nat.Coprime (Nat.gcd b (2 * r_c)) (Nat.gcd (b - 1) (2 * r_c - 1)))) ∧
    -- 3. Exact inter-layer cross-determinants & strict off-diagonal non-collinearity
    (((Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * t_a + P₂ * u_c) + u_c =
        (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * t_a + P₃ * u_c) + t_a ∧
      (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + r_c =
        (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + tbar_a ∧
      (Q₃ * t_a + P₃ * r_c) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) =
        (Q₂ * t_a + P₂ * r_c) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + t_a + r_c ∧
      (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * tbar_a + P₂ * u_c) =
        (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) + tbar_a + u_c) ∧
     ((Q₂ * t_a + P₂ * r_c) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) <
        (Q₃ * t_a + P₃ * r_c) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) ∧
      (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) <
        (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * tbar_a + P₂ * u_c)) ∧
     ((Q₃ * (2 * t_a) + P₃ * d) * (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) + 2 * t_a =
        (Q₂ * (2 * t_a) + P₂ * d) * (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) + d ∧
      (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * (2 * tbar_a) + P₂ * d) + (2 * tbar_a - 1) =
        (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (2 * tbar_a) + P₃ * d) + (d - 1) ∧
      (Q₃ * b + P₃ * (2 * u_c)) * (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + b =
        (Q₂ * b + P₂ * (2 * u_c)) * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + 2 * u_c ∧
      (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * (2 * r_c)) + (b - 1) =
        (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * (2 * r_c)) + (2 * r_c - 1))) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c hq_fac
  have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel hb_pos
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have htbar1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel htbar_pos
  have hr1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel hr_pos
  have h_fq := doubled_remainder_four_quadrant_identities_and_perimeter_law_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_dec_ta : 2 * t_a + 1 = t_a + (t_a + 1) := h_fq.1.1.1
  have h_dec_tbar : 2 * tbar_a - 1 = tbar_a + (tbar_a - 1) := h_fq.1.1.2.1
  have h_dec_uc : 2 * u_c + 1 = u_c + (u_c + 1) := h_fq.1.1.2.2.1
  have h_dec_rc : 2 * r_c - 1 = r_c + (r_c - 1) := h_fq.1.1.2.2.2
  clear h_fq
  have h_bil := universal_bilinear_remainder_shift_determinants_and_complement_switched_grid_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_bilin : ∀ x₁ y₁ x₂ y₂ : ℕ,
      (Q₃ * x₁ + P₃ * y₁) * (Q₂ * x₂ + P₂ * y₂) + x₁ * y₂ =
      (Q₂ * x₁ + P₂ * y₁) * (Q₃ * x₂ + P₃ * y₂) + y₁ * x₂ := h_bil.1.1
  clear h_bil
  -- 1. Additive corner decompositions across all four quadrants
  have h_add_r1_w : (Q₂ * t_a + P₂ * u_c) + (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) =
      Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1) := by ring
  have h_add_r1_s : (Q₃ * t_a + P₃ * u_c) + (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) =
      Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1) := by ring
  have h_add_r2_w : (Q₂ * tbar_a + P₂ * r_c) + (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) =
      Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1) := by
    calc (Q₂ * tbar_a + P₂ * r_c) + (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1))
        = Q₂ * (tbar_a + (tbar_a - 1)) + P₂ * (r_c + (r_c - 1)) := by ring
      _ = Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1) := by rw [← h_dec_tbar, ← h_dec_rc]
  have h_add_r2_s : (Q₃ * tbar_a + P₃ * r_c) + (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) =
      Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1) := by
    calc (Q₃ * tbar_a + P₃ * r_c) + (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1))
        = Q₃ * (tbar_a + (tbar_a - 1)) + P₃ * (r_c + (r_c - 1)) := by ring
      _ = Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1) := by rw [← h_dec_tbar, ← h_dec_rc]
  have h_add_v1_w : (Q₂ * t_a + P₂ * r_c) + (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) =
      Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1) := by
    calc (Q₂ * t_a + P₂ * r_c) + (Q₂ * (t_a + 1) + P₂ * (r_c - 1))
        = Q₂ * (2 * t_a + 1) + P₂ * (r_c + (r_c - 1)) := by ring
      _ = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1) := by rw [← h_dec_rc]
  have h_add_v1_s : (Q₃ * t_a + P₃ * r_c) + (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) =
      Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1) := by
    calc (Q₃ * t_a + P₃ * r_c) + (Q₃ * (t_a + 1) + P₃ * (r_c - 1))
        = Q₃ * (2 * t_a + 1) + P₃ * (r_c + (r_c - 1)) := by ring
      _ = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1) := by rw [← h_dec_rc]
  have h_add_v2_w : (Q₂ * tbar_a + P₂ * u_c) + (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) =
      Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1) := by
    calc (Q₂ * tbar_a + P₂ * u_c) + (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1))
        = Q₂ * (tbar_a + (tbar_a - 1)) + P₂ * (2 * u_c + 1) := by ring
      _ = Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1) := by rw [← h_dec_tbar]
  have h_add_v2_s : (Q₃ * tbar_a + P₃ * u_c) + (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) =
      Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1) := by
    calc (Q₃ * tbar_a + P₃ * u_c) + (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1))
        = Q₃ * (tbar_a + (tbar_a - 1)) + P₃ * (2 * u_c + 1) := by ring
      _ = Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1) := by rw [← h_dec_tbar]
  -- 2. Universal pairwise coprimality of coordinate GCDs
  have h_cop_succ : ∀ n : ℕ, Nat.Coprime n (n + 1) := fun n => Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have h_cop_2n1 : ∀ n : ℕ, Nat.Coprime n (2 * n + 1) := by
    intro n
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h1 : Nat.gcd n (2 * n + 1) ∣ 2 * n := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
    have h2 : Nat.gcd n (2 * n + 1) ∣ 2 * n + 1 := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right h1).mp h2
  have h_cop_n1_2n1 : ∀ n : ℕ, Nat.Coprime (n + 1) (2 * n + 1) := by
    intro n
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h1 : Nat.gcd (n + 1) (2 * n + 1) ∣ 2 * n + 1 := Nat.gcd_dvd_right _ _
    have h2 : Nat.gcd (n + 1) (2 * n + 1) ∣ (2 * n + 1) + 1 := by
      rw [show (2 * n + 1) + 1 = 2 * (n + 1) by ring]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
    exact (Nat.dvd_add_right h1).mp h2
  have h_cop_tbar_pred : Nat.Coprime tbar_a (tbar_a - 1) := by
    rw [← htbar1]
    exact (h_cop_succ (tbar_a - 1)).symm
  have h_cop_tbar_2tbar1 : Nat.Coprime tbar_a (2 * tbar_a - 1) := by
    have h_eq : 2 * tbar_a - 1 = 2 * (tbar_a - 1) + 1 := by
      calc 2 * tbar_a - 1 = tbar_a + (tbar_a - 1) := h_dec_tbar
        _ = (tbar_a - 1 + 1) + (tbar_a - 1) := by rw [htbar1]
        _ = 2 * (tbar_a - 1) + 1 := by ring
    rw [h_eq, ← htbar1]
    exact h_cop_n1_2n1 (tbar_a - 1)
  have h_cop_tbar1_2tbar1 : Nat.Coprime (tbar_a - 1) (2 * tbar_a - 1) := by
    have h_eq : 2 * tbar_a - 1 = 2 * (tbar_a - 1) + 1 := by
      calc 2 * tbar_a - 1 = tbar_a + (tbar_a - 1) := h_dec_tbar
        _ = (tbar_a - 1 + 1) + (tbar_a - 1) := by rw [htbar1]
        _ = 2 * (tbar_a - 1) + 1 := by ring
    rw [h_eq]
    exact h_cop_2n1 (tbar_a - 1)
  have h_cop_q1 :
      Nat.Coprime (Nat.gcd t_a u_c) (Nat.gcd (t_a + 1) (u_c + 1)) ∧
      Nat.Coprime (Nat.gcd t_a u_c) (Nat.gcd (2 * t_a + 1) (2 * u_c + 1)) ∧
      Nat.Coprime (Nat.gcd (t_a + 1) (u_c + 1)) (Nat.gcd (2 * t_a + 1) (2 * u_c + 1)) :=
    ⟨((h_cop_succ t_a).of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _),
     ((h_cop_2n1 t_a).of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _),
     ((h_cop_n1_2n1 t_a).of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _)⟩
  have h_cop_q2 :
      Nat.Coprime (Nat.gcd tbar_a r_c) (Nat.gcd (tbar_a - 1) (r_c - 1)) ∧
      Nat.Coprime (Nat.gcd tbar_a r_c) (Nat.gcd (2 * tbar_a - 1) (2 * r_c - 1)) ∧
      Nat.Coprime (Nat.gcd (tbar_a - 1) (r_c - 1)) (Nat.gcd (2 * tbar_a - 1) (2 * r_c - 1)) :=
    ⟨(h_cop_tbar_pred.of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _),
     (h_cop_tbar_2tbar1.of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _),
     (h_cop_tbar1_2tbar1.of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _)⟩
  have h_cop_q3 :
      Nat.Coprime (Nat.gcd t_a r_c) (Nat.gcd (t_a + 1) (r_c - 1)) ∧
      Nat.Coprime (Nat.gcd t_a r_c) (Nat.gcd (2 * t_a + 1) (2 * r_c - 1)) ∧
      Nat.Coprime (Nat.gcd (t_a + 1) (r_c - 1)) (Nat.gcd (2 * t_a + 1) (2 * r_c - 1)) :=
    ⟨((h_cop_succ t_a).of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _),
     ((h_cop_2n1 t_a).of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _),
     ((h_cop_n1_2n1 t_a).of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _)⟩
  have h_cop_q4 :
      Nat.Coprime (Nat.gcd tbar_a u_c) (Nat.gcd (tbar_a - 1) (u_c + 1)) ∧
      Nat.Coprime (Nat.gcd tbar_a u_c) (Nat.gcd (2 * tbar_a - 1) (2 * u_c + 1)) ∧
      Nat.Coprime (Nat.gcd (tbar_a - 1) (u_c + 1)) (Nat.gcd (2 * tbar_a - 1) (2 * u_c + 1)) :=
    ⟨(h_cop_tbar_pred.of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _),
     (h_cop_tbar_2tbar1.of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _),
     (h_cop_tbar1_2tbar1.of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _)⟩
  have h_cop_es1 : Nat.Coprime (Nat.gcd (2 * t_a) d) (Nat.gcd (2 * t_a + 1) (d + 1)) :=
    ((h_cop_succ (2 * t_a)).of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _)
  have h_cop_es2 : Nat.Coprime (Nat.gcd (2 * tbar_a) d) (Nat.gcd (2 * tbar_a - 1) (d - 1)) := by
    have h_cop_d : Nat.Coprime d (d - 1) := by
      rw [← hd1]
      exact (h_cop_succ (d - 1)).symm
    exact (h_cop_d.of_dvd_left (Nat.gcd_dvd_right _ _)).of_dvd_right (Nat.gcd_dvd_right _ _)
  have h_cop_es3 : Nat.Coprime (Nat.gcd b (2 * u_c)) (Nat.gcd (b + 1) (2 * u_c + 1)) :=
    ((h_cop_succ b).of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _)
  have h_cop_es4 : Nat.Coprime (Nat.gcd b (2 * r_c)) (Nat.gcd (b - 1) (2 * r_c - 1)) := by
    have h_cop_b : Nat.Coprime b (b - 1) := by
      rw [← hb1]
      exact (h_cop_succ (b - 1)).symm
    exact (h_cop_b.of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right (Nat.gcd_dvd_left _ _)
  -- 3. Exact inter-layer cross-determinants & strict off-diagonal non-collinearity
  have h_det_r1p_r1 : (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * t_a + P₂ * u_c) + u_c =
      (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * t_a + P₃ * u_c) + t_a := by
    apply Nat.add_right_cancel (m := t_a * u_c)
    have h := h_bilin (t_a + 1) (u_c + 1) t_a u_c
    calc (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * t_a + P₂ * u_c) + u_c + t_a * u_c
        = (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * t_a + P₂ * u_c) + (t_a + 1) * u_c := by ring
      _ = (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * t_a + P₃ * u_c) + (u_c + 1) * t_a := h
      _ = (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * t_a + P₃ * u_c) + t_a + t_a * u_c := by ring
  have h_det_r2_r2p : (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + r_c =
      (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + tbar_a := by
    apply Nat.add_right_cancel (m := (tbar_a - 1) * (r_c - 1))
    have h := h_bilin tbar_a r_c (tbar_a - 1) (r_c - 1)
    calc (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + r_c + (tbar_a - 1) * (r_c - 1)
        = (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) +
            (r_c - 1 + 1) + (tbar_a - 1) * (r_c - 1) := by rw [hr1]
      _ = (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) +
            (tbar_a - 1 + 1) * (r_c - 1) + 1 := by ring
      _ = (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) +
            tbar_a * (r_c - 1) + 1 := by rw [htbar1]
      _ = ((Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) +
            r_c * (tbar_a - 1)) + 1 := by rw [h]
      _ = (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) +
            (r_c - 1 + 1) * (tbar_a - 1) + 1 := by rw [hr1]
      _ = (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) +
            (tbar_a - 1 + 1) + (tbar_a - 1) * (r_c - 1) := by ring
      _ = (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) +
            tbar_a + (tbar_a - 1) * (r_c - 1) := by rw [htbar1]
  have h_det_v1_v1p : (Q₃ * t_a + P₃ * r_c) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) =
      (Q₂ * t_a + P₂ * r_c) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + t_a + r_c := by
    apply Nat.add_right_cancel (m := t_a * (r_c - 1))
    have h := h_bilin t_a r_c (t_a + 1) (r_c - 1)
    calc (Q₃ * t_a + P₃ * r_c) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) + t_a * (r_c - 1)
        = (Q₂ * t_a + P₂ * r_c) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + r_c * (t_a + 1) := h
      _ = (Q₂ * t_a + P₂ * r_c) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + (r_c - 1 + 1) * (t_a + 1) := by rw [hr1]
      _ = ((Q₂ * t_a + P₂ * r_c) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + t_a + (r_c - 1 + 1)) +
            t_a * (r_c - 1) := by ring
      _ = ((Q₂ * t_a + P₂ * r_c) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + t_a + r_c) +
            t_a * (r_c - 1) := by rw [hr1]
  have h_det_v2p_v2 : (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * tbar_a + P₂ * u_c) =
      (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) + tbar_a + u_c := by
    apply Nat.add_right_cancel (m := (tbar_a - 1) * u_c)
    have h := h_bilin (tbar_a - 1) (u_c + 1) tbar_a u_c
    calc (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * tbar_a + P₂ * u_c) + (tbar_a - 1) * u_c
        = (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) + (u_c + 1) * tbar_a := h
      _ = (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) + (u_c + 1) * (tbar_a - 1 + 1) := by
          rw [htbar1]
      _ = ((Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) + (tbar_a - 1 + 1) + u_c) +
            (tbar_a - 1) * u_c := by ring
      _ = ((Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) + tbar_a + u_c) +
            (tbar_a - 1) * u_c := by rw [htbar1]
  have h_lt_v1 : (Q₂ * t_a + P₂ * r_c) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) <
      (Q₃ * t_a + P₃ * r_c) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) := by
    rw [h_det_v1_v1p, add_assoc]
    exact Nat.lt_add_of_pos_right (Nat.add_pos_right t_a hr_pos)
  have h_lt_v2 : (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) <
      (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * tbar_a + P₂ * u_c) := by
    rw [h_det_v2p_v2, add_assoc]
    exact Nat.lt_add_of_pos_right (Nat.add_pos_left htbar_pos u_c)
  have h_det_e01_e1p : (Q₃ * (2 * t_a) + P₃ * d) * (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) + 2 * t_a =
      (Q₂ * (2 * t_a) + P₂ * d) * (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) + d := by
    apply Nat.add_right_cancel (m := 2 * t_a * d)
    have h := h_bilin (2 * t_a) d (2 * t_a + 1) (d + 1)
    calc (Q₃ * (2 * t_a) + P₃ * d) * (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) + 2 * t_a + 2 * t_a * d
        = (Q₃ * (2 * t_a) + P₃ * d) * (Q₂ * (2 * t_a + 1) + P₂ * (d + 1)) + (2 * t_a) * (d + 1) := by ring
      _ = (Q₂ * (2 * t_a) + P₂ * d) * (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) + d * (2 * t_a + 1) := h
      _ = (Q₂ * (2 * t_a) + P₂ * d) * (Q₃ * (2 * t_a + 1) + P₃ * (d + 1)) + d + 2 * t_a * d := by ring
  have h_det_e2p_e02 : (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * (2 * tbar_a) + P₂ * d) + (2 * tbar_a - 1) =
      (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (2 * tbar_a) + P₃ * d) + (d - 1) := by
    apply Nat.add_right_cancel (m := (2 * tbar_a - 1) * (d - 1))
    have h := h_bilin (2 * tbar_a - 1) (d - 1) (2 * tbar_a) d
    have h_2tbar1 : 2 * tbar_a - 1 + 1 = 2 * tbar_a := by
      calc 2 * tbar_a - 1 + 1 = (tbar_a + (tbar_a - 1)) + 1 := by rw [h_dec_tbar]
        _ = tbar_a + (tbar_a - 1 + 1) := by ring
        _ = tbar_a + tbar_a := by rw [htbar1]
        _ = 2 * tbar_a := by ring
    calc (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * (2 * tbar_a) + P₂ * d) +
          (2 * tbar_a - 1) + (2 * tbar_a - 1) * (d - 1)
        = (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * (2 * tbar_a) + P₂ * d) +
            (2 * tbar_a - 1) * (d - 1 + 1) := by ring
      _ = (Q₃ * (2 * tbar_a - 1) + P₃ * (d - 1)) * (Q₂ * (2 * tbar_a) + P₂ * d) +
            (2 * tbar_a - 1) * d := by rw [hd1]
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (2 * tbar_a) + P₃ * d) +
            (d - 1) * (2 * tbar_a) := h
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (2 * tbar_a) + P₃ * d) +
            (d - 1) * (2 * tbar_a - 1 + 1) := by rw [h_2tbar1]
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (d - 1)) * (Q₃ * (2 * tbar_a) + P₃ * d) +
            (d - 1) + (2 * tbar_a - 1) * (d - 1) := by ring
  have h_det_f01_f1p : (Q₃ * b + P₃ * (2 * u_c)) * (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + b =
      (Q₂ * b + P₂ * (2 * u_c)) * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + 2 * u_c := by
    apply Nat.add_right_cancel (m := 2 * b * u_c)
    have h := h_bilin b (2 * u_c) (b + 1) (2 * u_c + 1)
    calc (Q₃ * b + P₃ * (2 * u_c)) * (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + b + 2 * b * u_c
        = (Q₃ * b + P₃ * (2 * u_c)) * (Q₂ * (b + 1) + P₂ * (2 * u_c + 1)) + b * (2 * u_c + 1) := by ring
      _ = (Q₂ * b + P₂ * (2 * u_c)) * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + (2 * u_c) * (b + 1) := h
      _ = (Q₂ * b + P₂ * (2 * u_c)) * (Q₃ * (b + 1) + P₃ * (2 * u_c + 1)) + 2 * u_c + 2 * b * u_c := by ring
  have h_det_f2p_f02 : (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * (2 * r_c)) + (b - 1) =
      (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * (2 * r_c)) + (2 * r_c - 1) := by
    apply Nat.add_right_cancel (m := (b - 1) * (2 * r_c - 1))
    have h := h_bilin (b - 1) (2 * r_c - 1) b (2 * r_c)
    have h_2r1 : 2 * r_c - 1 + 1 = 2 * r_c := by
      calc 2 * r_c - 1 + 1 = (r_c + (r_c - 1)) + 1 := by rw [h_dec_rc]
        _ = r_c + (r_c - 1 + 1) := by ring
        _ = r_c + r_c := by rw [hr1]
        _ = 2 * r_c := by ring
    calc (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * (2 * r_c)) +
          (b - 1) + (b - 1) * (2 * r_c - 1)
        = (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * (2 * r_c)) +
            (b - 1) * (2 * r_c - 1 + 1) := by ring
      _ = (Q₃ * (b - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * (2 * r_c)) +
            (b - 1) * (2 * r_c) := by rw [h_2r1]
      _ = (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * (2 * r_c)) +
            (2 * r_c - 1) * b := h
      _ = (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * (2 * r_c)) +
            (2 * r_c - 1) * (b - 1 + 1) := by rw [hb1]
      _ = (Q₂ * (b - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * (2 * r_c)) +
            (2 * r_c - 1) + (b - 1) * (2 * r_c - 1) := by ring
  exact ⟨⟨⟨h_add_r1_w, h_add_r1_s⟩, ⟨h_add_r2_w, h_add_r2_s⟩,
          ⟨h_add_v1_w, h_add_v1_s⟩, ⟨h_add_v2_w, h_add_v2_s⟩⟩,
         ⟨⟨h_cop_q1, h_cop_q2, h_cop_q3, h_cop_q4⟩,
          ⟨h_cop_es1, h_cop_es2, h_cop_es3, h_cop_es4⟩⟩,
         ⟨⟨h_det_r1p_r1, h_det_r2_r2p, h_det_v1_v1p, h_det_v2p_v2⟩,
          ⟨h_lt_v1, h_lt_v2⟩,
          ⟨h_det_e01_e1p, h_det_e2p_e02, h_det_f01_f1p, h_det_f2p_f02⟩⟩⟩

/-- **Doubled-and-Shifted Corner Inter-Layer and Midpoint Determinant Theorem**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`:
1. **Exact Cross-Determinants of `R₁'', R₂'', V₁'', V₂''` with `(R₁, R₁')`, `(R₂, R₂')`, `(V₁, V₁')`, `(V₂, V₂')`**:
   - `(Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * t_a + P₂ * u_c) + u_c = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * t_a + P₃ * u_c) + t_a`,
   - `(Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + u_c = (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + t_a`,
   - `(Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + r_c = (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + tbar_a`,
   - `(Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + r_c = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + tbar_a`,
   - `(Q₃ * t_a + P₃ * r_c) * (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) = (Q₂ * t_a + P₂ * r_c) * (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + t_a + r_c`,
   - `(Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + t_a + r_c`,
   - `(Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) * (Q₂ * tbar_a + P₂ * u_c) = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) + tbar_a + u_c`,
   - `(Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) = (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + tbar_a + u_c`.
2. **Exact Cross-Determinants of `R₁'', R₂'', V₁'', V₂''` with the Midpoint Vector `M = (Q₂ * b + P₂ * d, Q₃ * b + P₃ * d)`**:
   - `(Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * b + P₂ * d) + (2 * t_a + 1) * d = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * b + P₃ * d) + b * (2 * u_c + 1)`,
   - `(Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * d) + (2 * tbar_a - 1) * d = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * d) + b * (2 * r_c - 1)`,
   - `(Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * d) + (2 * t_a + 1) * d = (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * d) + b * (2 * r_c - 1)`,
   - `(Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) * (Q₂ * b + P₂ * d) + (2 * tbar_a - 1) * d = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) * (Q₃ * b + P₃ * d) + b * (2 * u_c + 1)`.
3. **Inter-Layer Collinearity Equivalences in the `(R₁, R₁', R₁'')` and `(R₂, R₂', R₂'')` Quadrants**:
   - `(Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * t_a + P₂ * u_c) = (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * t_a + P₃ * u_c) ↔ t_a = u_c`,
   - `(Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * t_a + P₂ * u_c) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * t_a + P₃ * u_c) ↔ 2 * t_a + 1 = 2 * u_c + 1`,
   - `(Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) = (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) ↔ tbar_a = r_c`,
   - `(Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) = (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) ↔ 2 * tbar_a - 1 = 2 * r_c - 1`. -/
theorem doubled_shifted_corner_inter_layer_and_midpoint_determinants_of_lt_Q₃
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
    -- 1. Cross-determinants of R₁'', R₂'', V₁'', V₂'' with their unshifted and shifted components
    (((Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * t_a + P₂ * u_c) + u_c =
        (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * t_a + P₃ * u_c) + t_a ∧
      (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + u_c =
        (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + t_a) ∧
     ((Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + r_c =
        (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + tbar_a ∧
      (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + r_c =
        (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + tbar_a) ∧
     ((Q₃ * t_a + P₃ * r_c) * (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) =
        (Q₂ * t_a + P₂ * r_c) * (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + t_a + r_c ∧
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) =
        (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + t_a + r_c) ∧
     ((Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) * (Q₂ * tbar_a + P₂ * u_c) =
        (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) + tbar_a + u_c ∧
      (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) =
        (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + tbar_a + u_c)) ∧
    -- 2. Cross-determinants of R₁'', R₂'', V₁'', V₂'' with M = (Q₂ * b + P₂ * d, Q₃ * b + P₃ * d)
    ((Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * b + P₂ * d) + (2 * t_a + 1) * d =
       (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * b + P₃ * d) + b * (2 * u_c + 1) ∧
     (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * d) + (2 * tbar_a - 1) * d =
       (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * d) + b * (2 * r_c - 1) ∧
     (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * d) + (2 * t_a + 1) * d =
       (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * d) + b * (2 * r_c - 1) ∧
     (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) * (Q₂ * b + P₂ * d) + (2 * tbar_a - 1) * d =
       (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) * (Q₃ * b + P₃ * d) + b * (2 * u_c + 1)) ∧
    -- 3. Inter-layer collinearity equivalences in the (R₁, R₁', R₁'') and (R₂, R₂', R₂'') quadrants
    (((Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * t_a + P₂ * u_c) =
        (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * t_a + P₃ * u_c) ↔ t_a = u_c) ∧
     ((Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * t_a + P₂ * u_c) =
        (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * t_a + P₃ * u_c) ↔ 2 * t_a + 1 = 2 * u_c + 1) ∧
     ((Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) =
        (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) ↔ tbar_a = r_c) ∧
     ((Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) =
        (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) ↔ 2 * tbar_a - 1 = 2 * r_c - 1)) := by
  intro q q_a t_a tbar_a k_c p_c u_c r_c hq_fac
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_2tbar_pos : 1 ≤ 2 * tbar_a := le_trans htbar_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2tbar1 : 2 * tbar_a - 1 + 1 = 2 * tbar_a := Nat.sub_add_cancel h_2tbar_pos
  have h_2rc_pos : 1 ≤ 2 * r_c := le_trans hr_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2r1 : 2 * r_c - 1 + 1 = 2 * r_c := Nat.sub_add_cancel h_2rc_pos
  have h_tl := three_layer_corner_and_edge_sum_coprimality_and_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_add_r1_w : (Q₂ * t_a + P₂ * u_c) + (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) =
      Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1) := h_tl.1.1.1
  have h_add_r1_s : (Q₃ * t_a + P₃ * u_c) + (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) =
      Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1) := h_tl.1.1.2
  have h_add_r2_w : (Q₂ * tbar_a + P₂ * r_c) + (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) =
      Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1) := h_tl.1.2.1.1
  have h_add_r2_s : (Q₃ * tbar_a + P₃ * r_c) + (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) =
      Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1) := h_tl.1.2.1.2
  have h_add_v1_w : (Q₂ * t_a + P₂ * r_c) + (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) =
      Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1) := h_tl.1.2.2.1.1
  have h_add_v1_s : (Q₃ * t_a + P₃ * r_c) + (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) =
      Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1) := h_tl.1.2.2.1.2
  have h_add_v2_w : (Q₂ * tbar_a + P₂ * u_c) + (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) =
      Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1) := h_tl.1.2.2.2.1
  have h_add_v2_s : (Q₃ * tbar_a + P₃ * u_c) + (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) =
      Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1) := h_tl.1.2.2.2.2
  have h_det_r1p_r1 : (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * t_a + P₂ * u_c) + u_c =
      (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * t_a + P₃ * u_c) + t_a := h_tl.2.2.1.1
  have h_det_r2_r2p : (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + r_c =
      (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + tbar_a := h_tl.2.2.1.2.1
  have h_det_v1_v1p : (Q₃ * t_a + P₃ * r_c) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) =
      (Q₂ * t_a + P₂ * r_c) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + t_a + r_c := h_tl.2.2.1.2.2.1
  have h_det_v2p_v2 : (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * tbar_a + P₂ * u_c) =
      (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) + tbar_a + u_c := h_tl.2.2.1.2.2.2
  clear h_tl
  have h_bil := universal_bilinear_remainder_shift_determinants_and_complement_switched_grid_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_bilin : ∀ x₁ y₁ x₂ y₂ : ℕ,
      (Q₃ * x₁ + P₃ * y₁) * (Q₂ * x₂ + P₂ * y₂) + x₁ * y₂ =
      (Q₂ * x₁ + P₂ * y₁) * (Q₃ * x₂ + P₃ * y₂) + y₁ * x₂ := h_bil.1.1
  clear h_bil
  -- 1. Cross-determinants of R₁'', R₂'', V₁'', V₂'' with their unshifted and shifted components
  have h_det_r1pp_r1 : (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * t_a + P₂ * u_c) + u_c =
      (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * t_a + P₃ * u_c) + t_a := by
    calc (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * t_a + P₂ * u_c) + u_c
        = ((Q₃ * t_a + P₃ * u_c) + (Q₃ * (t_a + 1) + P₃ * (u_c + 1))) * (Q₂ * t_a + P₂ * u_c) + u_c := by
            rw [← h_add_r1_s]
      _ = (Q₃ * t_a + P₃ * u_c) * (Q₂ * t_a + P₂ * u_c) +
            ((Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * t_a + P₂ * u_c) + u_c) := by ring
      _ = (Q₃ * t_a + P₃ * u_c) * (Q₂ * t_a + P₂ * u_c) +
            ((Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * t_a + P₃ * u_c) + t_a) := by rw [h_det_r1p_r1]
      _ = ((Q₂ * t_a + P₂ * u_c) + (Q₂ * (t_a + 1) + P₂ * (u_c + 1))) * (Q₃ * t_a + P₃ * u_c) + t_a := by ring
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * t_a + P₃ * u_c) + t_a := by rw [h_add_r1_w]
  have h_det_r1p_r1pp : (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + u_c =
      (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + t_a := by
    calc (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + u_c
        = (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * ((Q₂ * t_a + P₂ * u_c) + (Q₂ * (t_a + 1) + P₂ * (u_c + 1))) + u_c := by
            rw [← h_add_r1_w]
      _ = ((Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * t_a + P₂ * u_c) + u_c) +
            (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) := by ring
      _ = ((Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * t_a + P₃ * u_c) + t_a) +
            (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) := by rw [h_det_r1p_r1]
      _ = (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * ((Q₃ * t_a + P₃ * u_c) + (Q₃ * (t_a + 1) + P₃ * (u_c + 1))) + t_a := by ring
      _ = (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + t_a := by rw [h_add_r1_s]
  have h_det_r2_r2pp : (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + r_c =
      (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + tbar_a := by
    calc (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + r_c
        = (Q₃ * tbar_a + P₃ * r_c) * ((Q₂ * tbar_a + P₂ * r_c) + (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1))) + r_c := by
            rw [← h_add_r2_w]
      _ = (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * tbar_a + P₂ * r_c) +
            ((Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + r_c) := by ring
      _ = (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * tbar_a + P₂ * r_c) +
            ((Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + tbar_a) := by rw [h_det_r2_r2p]
      _ = (Q₂ * tbar_a + P₂ * r_c) * ((Q₃ * tbar_a + P₃ * r_c) + (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1))) + tbar_a := by ring
      _ = (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + tbar_a := by rw [h_add_r2_s]
  have h_det_r2pp_r2p : (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + r_c =
      (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + tbar_a := by
    calc (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + r_c
        = ((Q₃ * tbar_a + P₃ * r_c) + (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1))) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + r_c := by
            rw [← h_add_r2_s]
      _ = ((Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) + r_c) +
            (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) := by ring
      _ = ((Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + tbar_a) +
            (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) := by rw [h_det_r2_r2p]
      _ = ((Q₂ * tbar_a + P₂ * r_c) + (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1))) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + tbar_a := by ring
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) + tbar_a := by rw [h_add_r2_w]
  have h_det_v1_v1pp : (Q₃ * t_a + P₃ * r_c) * (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) =
      (Q₂ * t_a + P₂ * r_c) * (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + t_a + r_c := by
    calc (Q₃ * t_a + P₃ * r_c) * (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1))
        = (Q₃ * t_a + P₃ * r_c) * ((Q₂ * t_a + P₂ * r_c) + (Q₂ * (t_a + 1) + P₂ * (r_c - 1))) := by rw [← h_add_v1_w]
      _ = (Q₃ * t_a + P₃ * r_c) * (Q₂ * t_a + P₂ * r_c) +
            (Q₃ * t_a + P₃ * r_c) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) := by ring
      _ = (Q₃ * t_a + P₃ * r_c) * (Q₂ * t_a + P₂ * r_c) +
            ((Q₂ * t_a + P₂ * r_c) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + t_a + r_c) := by rw [h_det_v1_v1p]
      _ = (Q₂ * t_a + P₂ * r_c) * ((Q₃ * t_a + P₃ * r_c) + (Q₃ * (t_a + 1) + P₃ * (r_c - 1))) + t_a + r_c := by ring
      _ = (Q₂ * t_a + P₂ * r_c) * (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + t_a + r_c := by rw [h_add_v1_s]
  have h_det_v1pp_v1p : (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) =
      (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + t_a + r_c := by
    calc (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1))
        = ((Q₃ * t_a + P₃ * r_c) + (Q₃ * (t_a + 1) + P₃ * (r_c - 1))) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) := by
            rw [← h_add_v1_s]
      _ = (Q₃ * t_a + P₃ * r_c) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) +
            (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) := by ring
      _ = ((Q₂ * t_a + P₂ * r_c) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + t_a + r_c) +
            (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) * (Q₂ * (t_a + 1) + P₂ * (r_c - 1)) := by rw [h_det_v1_v1p]
      _ = ((Q₂ * t_a + P₂ * r_c) + (Q₂ * (t_a + 1) + P₂ * (r_c - 1))) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + t_a + r_c := by ring
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) * (Q₃ * (t_a + 1) + P₃ * (r_c - 1)) + t_a + r_c := by rw [h_add_v1_w]
  have h_det_v2pp_v2 : (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) * (Q₂ * tbar_a + P₂ * u_c) =
      (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) + tbar_a + u_c := by
    calc (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) * (Q₂ * tbar_a + P₂ * u_c)
        = ((Q₃ * tbar_a + P₃ * u_c) + (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1))) * (Q₂ * tbar_a + P₂ * u_c) := by
            rw [← h_add_v2_s]
      _ = (Q₃ * tbar_a + P₃ * u_c) * (Q₂ * tbar_a + P₂ * u_c) +
            (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * tbar_a + P₂ * u_c) := by ring
      _ = (Q₃ * tbar_a + P₃ * u_c) * (Q₂ * tbar_a + P₂ * u_c) +
            ((Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) + tbar_a + u_c) := by rw [h_det_v2p_v2]
      _ = ((Q₂ * tbar_a + P₂ * u_c) + (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1))) * (Q₃ * tbar_a + P₃ * u_c) + tbar_a + u_c := by ring
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) + tbar_a + u_c := by rw [h_add_v2_w]
  have h_det_v2p_v2pp : (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) =
      (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + tbar_a + u_c := by
    calc (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1))
        = (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * ((Q₂ * tbar_a + P₂ * u_c) + (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1))) := by
            rw [← h_add_v2_w]
      _ = (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * tbar_a + P₂ * u_c) +
            (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) := by ring
      _ = ((Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * tbar_a + P₃ * u_c) + tbar_a + u_c) +
            (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1)) * (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) := by rw [h_det_v2p_v2]
      _ = (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * ((Q₃ * tbar_a + P₃ * u_c) + (Q₃ * (tbar_a - 1) + P₃ * (u_c + 1))) + tbar_a + u_c := by ring
      _ = (Q₂ * (tbar_a - 1) + P₂ * (u_c + 1)) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + tbar_a + u_c := by rw [h_add_v2_s]
  -- 2. Cross-determinants of R₁'', R₂'', V₁'', V₂'' with M = (Q₂ * b + P₂ * d, Q₃ * b + P₃ * d)
  have h_det_r1pp_m : (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * b + P₂ * d) + (2 * t_a + 1) * d =
      (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * b + P₃ * d) + b * (2 * u_c + 1) := by
    have h := h_bilin (2 * t_a + 1) (2 * u_c + 1) b d
    calc (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * b + P₂ * d) + (2 * t_a + 1) * d
        = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * b + P₃ * d) + (2 * u_c + 1) * b := h
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * b + P₃ * d) + b * (2 * u_c + 1) := by ring
  have h_det_r2pp_m : (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * d) + (2 * tbar_a - 1) * d =
      (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * d) + b * (2 * r_c - 1) := by
    have h := h_bilin (2 * tbar_a - 1) (2 * r_c - 1) b d
    calc (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * d) + (2 * tbar_a - 1) * d
        = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * d) + (2 * r_c - 1) * b := h
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * d) + b * (2 * r_c - 1) := by ring
  have h_det_v1pp_m : (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * d) + (2 * t_a + 1) * d =
      (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * d) + b * (2 * r_c - 1) := by
    have h := h_bilin (2 * t_a + 1) (2 * r_c - 1) b d
    calc (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) * (Q₂ * b + P₂ * d) + (2 * t_a + 1) * d
        = (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * d) + (2 * r_c - 1) * b := h
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) * (Q₃ * b + P₃ * d) + b * (2 * r_c - 1) := by ring
  have h_det_v2pp_m : (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) * (Q₂ * b + P₂ * d) + (2 * tbar_a - 1) * d =
      (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) * (Q₃ * b + P₃ * d) + b * (2 * u_c + 1) := by
    have h := h_bilin (2 * tbar_a - 1) (2 * u_c + 1) b d
    calc (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) * (Q₂ * b + P₂ * d) + (2 * tbar_a - 1) * d
        = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) * (Q₃ * b + P₃ * d) + (2 * u_c + 1) * b := h
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) * (Q₃ * b + P₃ * d) + b * (2 * u_c + 1) := by ring
  -- 3. Inter-layer collinearity equivalences
  have h_col_r1p_r1 :
      (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) * (Q₂ * t_a + P₂ * u_c) =
        (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) * (Q₃ * t_a + P₃ * u_c) ↔ t_a = u_c :=
    ⟨fun h => (Nat.add_left_cancel ((congrArg (· + u_c) h).symm.trans h_det_r1p_r1)).symm,
     fun h => by rw [h]; ring⟩
  have h_col_r1pp_r1 :
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) * (Q₂ * t_a + P₂ * u_c) =
        (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) * (Q₃ * t_a + P₃ * u_c) ↔ 2 * t_a + 1 = 2 * u_c + 1 := by
    have h_iff : t_a = u_c ↔ 2 * t_a + 1 = 2 * u_c + 1 :=
      ⟨fun h => by rw [h],
       fun h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel h)⟩
    rw [← h_iff]
    exact ⟨fun h => (Nat.add_left_cancel ((congrArg (· + u_c) h).symm.trans h_det_r1pp_r1)).symm,
           fun h => by rw [h]; ring⟩
  have h_col_r2_r2p :
      (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (tbar_a - 1) + P₂ * (r_c - 1)) =
        (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (tbar_a - 1) + P₃ * (r_c - 1)) ↔ tbar_a = r_c :=
    ⟨fun h => (Nat.add_left_cancel ((congrArg (· + r_c) h).symm.trans h_det_r2_r2p)).symm,
     fun h => by rw [h]; ring⟩
  have h_col_r2_r2pp :
      (Q₃ * tbar_a + P₃ * r_c) * (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) =
        (Q₂ * tbar_a + P₂ * r_c) * (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) ↔ 2 * tbar_a - 1 = 2 * r_c - 1 := by
    have h_iff : tbar_a = r_c ↔ 2 * tbar_a - 1 = 2 * r_c - 1 := by
      constructor
      · intro h; rw [h]
      · intro h
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        calc 2 * tbar_a = 2 * tbar_a - 1 + 1 := h_2tbar1.symm
          _ = 2 * r_c - 1 + 1 := by rw [h]
          _ = 2 * r_c := h_2r1
    rw [← h_iff]
    exact ⟨fun h => (Nat.add_left_cancel ((congrArg (· + r_c) h).symm.trans h_det_r2_r2pp)).symm,
           fun h => by rw [h]; ring⟩
  exact ⟨⟨⟨h_det_r1pp_r1, h_det_r1p_r1pp⟩,
          ⟨h_det_r2_r2pp, h_det_r2pp_r2p⟩,
          ⟨h_det_v1_v1pp, h_det_v1pp_v1p⟩,
          ⟨h_det_v2pp_v2, h_det_v2p_v2pp⟩⟩,
         ⟨h_det_r1pp_m, h_det_r2pp_m, h_det_v1pp_m, h_det_v2pp_m⟩,
         ⟨h_col_r1p_r1, h_col_r1pp_r1, h_col_r2_r2p, h_col_r2_r2pp⟩⟩

/-- **Doubled-Remainder Cofactor Coordinate Bridge and Two-Out-Of-Three Law Theorem**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`:
1. **Unconditional Doubled-Remainder Cofactor Coordinate Equations**:
   - `2 * w_a * b + Q₂ = Q₂ * (2 * t_a + 1) + 2 * w_p` and `2 * s_a * b + Q₃ = Q₃ * (2 * t_a + 1) + 2 * s_p`,
   - `2 * wbar_a * b + Q₂ = Q₂ * (2 * tbar_a - 1) + 2 * wbar_p` and `2 * sbar_a * b + Q₃ = Q₃ * (2 * tbar_a - 1) + 2 * sbar_p`,
   - `2 * w_c * d + P₂ = P₂ * (2 * u_c + 1) + 2 * w_p` and `2 * s_c * d + P₃ = P₃ * (2 * u_c + 1) + 2 * s_p`,
   - `2 * v_c * d + P₂ = P₂ * (2 * r_c - 1) + 2 * v_q` and `2 * z_c * d + P₃ = P₃ * (2 * r_c - 1) + 2 * z_q`.
2. **Cofactor-Remainder Step Balance & Midpoint Coordinate Collapse Criteria**:
   - `(w_a * b + wbar_p) + Q₂ * tbar_a = Q₂ * (t_a + 1) + (wbar_a * b + w_p)`,
   - `(s_a * b + sbar_p) + Q₃ * tbar_a = Q₃ * (t_a + 1) + (sbar_a * b + s_p)`,
   - `(w_c * d + v_q) + P₂ * r_c = P₂ * (u_c + 1) + (v_c * d + w_p)`,
   - `(s_c * d + z_q) + P₃ * r_c = P₃ * (u_c + 1) + (z_c * d + s_p)`.
   - `b ∣ 2 * q + 1 ↔ w_a * b + wbar_p = wbar_a * b + w_p ↔ s_a * b + sbar_p = sbar_a * b + s_p ↔ 2 * w_a * b + Q₂ = Q₂ * b + 2 * w_p ↔ 2 * wbar_a * b + Q₂ = Q₂ * b + 2 * wbar_p`.
   - `d ∣ 2 * p - 1 ↔ w_c * d + v_q = v_c * d + w_p ↔ s_c * d + z_q = z_c * d + s_p ↔ 2 * w_c * d + P₂ = P₂ * d + 2 * w_p ↔ 2 * v_c * d + P₂ = P₂ * d + 2 * v_q`.
3. **Unconditional Coprimality of `Nat.gcd b d` to All Doubled Remainders & Automatic Factor Coprimality**:
   - `Nat.Coprime (Nat.gcd b d) (2 * q + 1)` and `Nat.Coprime (Nat.gcd b d) (2 * p - 1)`,
   - `Nat.Coprime (Nat.gcd b d) (2 * t_a + 1)`, `Nat.Coprime (Nat.gcd b d) (2 * tbar_a - 1)`,
     `Nat.Coprime (Nat.gcd b d) (2 * u_c + 1)`, and `Nat.Coprime (Nat.gcd b d) (2 * r_c - 1)`.
   - `(b ∣ 2 * q + 1 → Nat.Coprime b d)` and `(d ∣ 2 * p - 1 → Nat.Coprime b d)`.
4. **Two-Out-Of-Three Law & Simultaneous Midpoint Collapse**:
   - `b ∣ 2 * q + 1 → ((2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔ d ∣ 2 * p - 1)`,
   - `d ∣ 2 * p - 1 → ((2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔ b ∣ 2 * q + 1)`,
   - `b ∣ 2 * q + 1 → ((2 * tbar_a - 1) * (2 * r_c - 1) = (2 * t_a + 1) * (2 * u_c + 1) ↔ d ∣ 2 * p - 1)`,
   - `d ∣ 2 * p - 1 → ((2 * tbar_a - 1) * (2 * r_c - 1) = (2 * t_a + 1) * (2 * u_c + 1) ↔ b ∣ 2 * q + 1)`,
   - `(b ∣ 2 * q + 1 ∧ d ∣ 2 * p - 1) → 2 * (k_c + q_a + 1) * b * d = (2 * p - 1) * b + (2 * q + 1) * d ∧ b * d ∣ (2 * p - 1) * b + (2 * q + 1) * d`. -/
theorem doubled_remainder_cofactor_coord_bridge_and_two_of_three_law_of_lt_Q₃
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
    -- 1. Unconditional doubled-remainder cofactor coordinate equations
    (((2 * w_a * b + Q₂ = Q₂ * (2 * t_a + 1) + 2 * w_p ∧
       2 * s_a * b + Q₃ = Q₃ * (2 * t_a + 1) + 2 * s_p) ∧
      (2 * wbar_a * b + Q₂ = Q₂ * (2 * tbar_a - 1) + 2 * wbar_p ∧
       2 * sbar_a * b + Q₃ = Q₃ * (2 * tbar_a - 1) + 2 * sbar_p) ∧
      (2 * w_c * d + P₂ = P₂ * (2 * u_c + 1) + 2 * w_p ∧
       2 * s_c * d + P₃ = P₃ * (2 * u_c + 1) + 2 * s_p) ∧
      (2 * v_c * d + P₂ = P₂ * (2 * r_c - 1) + 2 * v_q ∧
       2 * z_c * d + P₃ = P₃ * (2 * r_c - 1) + 2 * z_q)) ∧
     -- 2. Cofactor-remainder step balance & midpoint coordinate collapse criteria
     (((w_a * b + wbar_p) + Q₂ * tbar_a = Q₂ * (t_a + 1) + (wbar_a * b + w_p) ∧
       (s_a * b + sbar_p) + Q₃ * tbar_a = Q₃ * (t_a + 1) + (sbar_a * b + s_p) ∧
       (w_c * d + v_q) + P₂ * r_c = P₂ * (u_c + 1) + (v_c * d + w_p) ∧
       (s_c * d + z_q) + P₃ * r_c = P₃ * (u_c + 1) + (z_c * d + s_p)) ∧
      ((b ∣ 2 * q + 1 ↔ w_a * b + wbar_p = wbar_a * b + w_p) ∧
       (b ∣ 2 * q + 1 ↔ s_a * b + sbar_p = sbar_a * b + s_p) ∧
       (b ∣ 2 * q + 1 ↔ 2 * w_a * b + Q₂ = Q₂ * b + 2 * w_p) ∧
       (b ∣ 2 * q + 1 ↔ 2 * wbar_a * b + Q₂ = Q₂ * b + 2 * wbar_p)) ∧
      ((d ∣ 2 * p - 1 ↔ w_c * d + v_q = v_c * d + w_p) ∧
       (d ∣ 2 * p - 1 ↔ s_c * d + z_q = z_c * d + s_p) ∧
       (d ∣ 2 * p - 1 ↔ 2 * w_c * d + P₂ = P₂ * d + 2 * w_p) ∧
       (d ∣ 2 * p - 1 ↔ 2 * v_c * d + P₂ = P₂ * d + 2 * v_q)))) ∧
    -- 3. Unconditional coprimality of gcd(b, d) to all doubled remainders & automatic factor coprimality
    (((Nat.Coprime (Nat.gcd b d) (2 * q + 1) ∧ Nat.Coprime (Nat.gcd b d) (2 * p - 1)) ∧
      (Nat.Coprime (Nat.gcd b d) (2 * t_a + 1) ∧
       Nat.Coprime (Nat.gcd b d) (2 * tbar_a - 1) ∧
       Nat.Coprime (Nat.gcd b d) (2 * u_c + 1) ∧
       Nat.Coprime (Nat.gcd b d) (2 * r_c - 1))) ∧
     ((b ∣ 2 * q + 1 → Nat.Coprime b d) ∧
      (d ∣ 2 * p - 1 → Nat.Coprime b d))) ∧
    -- 4. Two-out-of-three law & simultaneous midpoint collapse
    (((b ∣ 2 * q + 1 → ((2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔ d ∣ 2 * p - 1)) ∧
      (d ∣ 2 * p - 1 → ((2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔ b ∣ 2 * q + 1)) ∧
      (b ∣ 2 * q + 1 → ((2 * tbar_a - 1) * (2 * r_c - 1) = (2 * t_a + 1) * (2 * u_c + 1) ↔ d ∣ 2 * p - 1)) ∧
      (d ∣ 2 * p - 1 → ((2 * tbar_a - 1) * (2 * r_c - 1) = (2 * t_a + 1) * (2 * u_c + 1) ↔ b ∣ 2 * q + 1))) ∧
     ((b ∣ 2 * q + 1 ∧ d ∣ 2 * p - 1) →
       2 * (k_c + q_a + 1) * b * d = (2 * p - 1) * b + (2 * q + 1) * d ∧
       b * d ∣ (2 * p - 1) * b + (2 * q + 1) * d)) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hP₂ : 0 < P₂ := Nat.lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hQ₃ : 0 < Q₃ := Nat.lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₃ : 0 < P₃ := by
    apply Nat.pos_of_ne_zero
    intro h0
    have h1 : P₃ * Q₂ = 0 := by rw [h0, zero_mul]
    rw [h_det3] at h1
    exact Nat.succ_ne_zero _ h1
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
  have h2p_pos : 1 ≤ 2 * p := le_trans hp_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h2p1 : 2 * p - 1 + 1 = 2 * p := Nat.sub_add_cancel h2p_pos
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have htbar1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel htbar_pos
  have hr1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel hr_pos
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
  have h_sh := shifted_cofactor_coord_bridge_and_additive_duality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_wbara_tbar1 : wbar_a * b = Q₂ * (tbar_a - 1) + wbar_p := h_sh.1.2.1.1
  have h_sbara_tbar1 : sbar_a * b = Q₃ * (tbar_a - 1) + sbar_p := h_sh.1.2.1.2
  have h_vcd_r1 : v_c * d = P₂ * (r_c - 1) + v_q := h_sh.2.1.2.1.1
  have h_zcd_r1 : z_c * d = P₃ * (r_c - 1) + z_q := h_sh.2.1.2.1.2
  clear h_sh
  have h_fq := doubled_remainder_four_quadrant_identities_and_perimeter_law_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_dec_tbar : 2 * tbar_a - 1 = tbar_a + (tbar_a - 1) := h_fq.1.1.2.1
  have h_dec_rc : 2 * r_c - 1 = r_c + (r_c - 1) := h_fq.1.1.2.2.2
  have h_perim_2 : 4 * (k_c + q_a + 1) * b * d + (2 * t_a + 1) * (2 * r_c - 1) =
      2 * (2 * p - 1) * b + 2 * (2 * q + 1) * d + (2 * tbar_a - 1) * (2 * u_c + 1) := h_fq.2.2.2.2.2.2.1
  clear h_fq
  have h_mc := doubled_remainder_midpoint_collapse_and_coprime_rigidity_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_b_ta : Nat.gcd b (2 * t_a + 1) = Nat.gcd b (2 * q + 1) := h_mc.1.1
  have h_gcd_b_tbar : Nat.gcd b (2 * tbar_a - 1) = Nat.gcd b (2 * q + 1) := h_mc.1.2.1
  have h_gcd_d_rc : Nat.gcd d (2 * r_c - 1) = Nat.gcd d (2 * p - 1) := h_mc.1.2.2.1
  have h_gcd_d_uc : Nat.gcd d (2 * u_c + 1) = Nat.gcd d (2 * p - 1) := h_mc.1.2.2.2
  have h_b_iff_eq_ta : b ∣ 2 * q + 1 ↔ 2 * t_a + 1 = b := h_mc.2.1.1.2.2.1
  have h_b_iff_eq_tbar : b ∣ 2 * q + 1 ↔ 2 * tbar_a - 1 = b := h_mc.2.1.1.2.2.2.1
  have h_b_iff_step : b ∣ 2 * q + 1 ↔ t_a + 1 = tbar_a := h_mc.2.1.1.2.2.2.2.2
  have h_d_iff_eq_rc : d ∣ 2 * p - 1 ↔ 2 * r_c - 1 = d := h_mc.2.1.2.1.2.2.1
  have h_d_iff_eq_uc : d ∣ 2 * p - 1 ↔ 2 * u_c + 1 = d := h_mc.2.1.2.1.2.2.2.1
  have h_d_iff_step : d ∣ 2 * p - 1 ↔ u_c + 1 = r_c := h_mc.2.1.2.1.2.2.2.2.2
  have h_cop_rig : Nat.Coprime b d →
      (((2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔
        (b ∣ 2 * q + 1 ∧ d ∣ 2 * p - 1)) ∧
       ((2 * tbar_a - 1) * (2 * r_c - 1) = (2 * t_a + 1) * (2 * u_c + 1) ↔
        (b ∣ 2 * q + 1 ∧ d ∣ 2 * p - 1))) := h_mc.2.2.2.1
  clear h_mc
  -- Derive w_p + wbar_p = Q₂, s_p + sbar_p = Q₃, w_p + v_q = P₂, s_p + z_q = P₃
  have h_wp_wbar : w_p + wbar_p = Q₂ := by
    apply Nat.add_left_cancel (n := Q₂ * (tbar_a - 1))
    calc Q₂ * (tbar_a - 1) + (w_p + wbar_p)
        = (Q₂ * (tbar_a - 1) + wbar_p) + w_p := by ring
      _ = wbar_a * b + w_p := by rw [← h_wbara_tbar1]
      _ = Q₂ * tbar_a := h_wbara
      _ = Q₂ * (tbar_a - 1 + 1) := by rw [htbar1]
      _ = Q₂ * (tbar_a - 1) + Q₂ := by ring
  have h_sp_sbar : s_p + sbar_p = Q₃ := by
    apply Nat.add_left_cancel (n := Q₃ * (tbar_a - 1))
    calc Q₃ * (tbar_a - 1) + (s_p + sbar_p)
        = (Q₃ * (tbar_a - 1) + sbar_p) + s_p := by ring
      _ = sbar_a * b + s_p := by rw [← h_sbara_tbar1]
      _ = Q₃ * tbar_a := h_sbara
      _ = Q₃ * (tbar_a - 1 + 1) := by rw [htbar1]
      _ = Q₃ * (tbar_a - 1) + Q₃ := by ring
  have h_wp_vq : w_p + v_q = P₂ := by
    apply Nat.add_left_cancel (n := P₂ * (r_c - 1))
    calc P₂ * (r_c - 1) + (w_p + v_q)
        = (P₂ * (r_c - 1) + v_q) + w_p := by ring
      _ = v_c * d + w_p := by rw [← h_vcd_r1]
      _ = P₂ * r_c := h_vcd
      _ = P₂ * (r_c - 1 + 1) := by rw [hr1]
      _ = P₂ * (r_c - 1) + P₂ := by ring
  have h_sp_zq : s_p + z_q = P₃ := by
    apply Nat.add_left_cancel (n := P₃ * (r_c - 1))
    calc P₃ * (r_c - 1) + (s_p + z_q)
        = (P₃ * (r_c - 1) + z_q) + s_p := by ring
      _ = z_c * d + s_p := by rw [← h_zcd_r1]
      _ = P₃ * r_c := h_zcd
      _ = P₃ * (r_c - 1 + 1) := by rw [hr1]
      _ = P₃ * (r_c - 1) + P₃ := by ring
  -- 1. Unconditional doubled-remainder cofactor coordinate equations
  have h_2wab_Q : 2 * w_a * b + Q₂ = Q₂ * (2 * t_a + 1) + 2 * w_p := by
    calc 2 * w_a * b + Q₂ = 2 * (w_a * b) + Q₂ := by ring
      _ = 2 * (Q₂ * t_a + w_p) + Q₂ := by rw [h_wab]
      _ = Q₂ * (2 * t_a + 1) + 2 * w_p := by ring
  have h_2sab_Q : 2 * s_a * b + Q₃ = Q₃ * (2 * t_a + 1) + 2 * s_p := by
    calc 2 * s_a * b + Q₃ = 2 * (s_a * b) + Q₃ := by ring
      _ = 2 * (Q₃ * t_a + s_p) + Q₃ := by rw [h_sab]
      _ = Q₃ * (2 * t_a + 1) + 2 * s_p := by ring
  have h_2wbara_Q : 2 * wbar_a * b + Q₂ = Q₂ * (2 * tbar_a - 1) + 2 * wbar_p := by
    calc 2 * wbar_a * b + Q₂
        = (wbar_a * b + w_p) + wbar_a * b + wbar_p := by rw [← h_wp_wbar]; ring
      _ = Q₂ * tbar_a + (Q₂ * (tbar_a - 1) + wbar_p) + wbar_p := by rw [h_wbara, h_wbara_tbar1]
      _ = Q₂ * (tbar_a + (tbar_a - 1)) + 2 * wbar_p := by ring
      _ = Q₂ * (2 * tbar_a - 1) + 2 * wbar_p := by rw [← h_dec_tbar]
  have h_2sbara_Q : 2 * sbar_a * b + Q₃ = Q₃ * (2 * tbar_a - 1) + 2 * sbar_p := by
    calc 2 * sbar_a * b + Q₃
        = (sbar_a * b + s_p) + sbar_a * b + sbar_p := by rw [← h_sp_sbar]; ring
      _ = Q₃ * tbar_a + (Q₃ * (tbar_a - 1) + sbar_p) + sbar_p := by rw [h_sbara, h_sbara_tbar1]
      _ = Q₃ * (tbar_a + (tbar_a - 1)) + 2 * sbar_p := by ring
      _ = Q₃ * (2 * tbar_a - 1) + 2 * sbar_p := by rw [← h_dec_tbar]
  have h_2wcd_P : 2 * w_c * d + P₂ = P₂ * (2 * u_c + 1) + 2 * w_p := by
    calc 2 * w_c * d + P₂ = 2 * (w_c * d) + P₂ := by ring
      _ = 2 * (P₂ * u_c + w_p) + P₂ := by rw [h_wcd]
      _ = P₂ * (2 * u_c + 1) + 2 * w_p := by ring
  have h_2scd_P : 2 * s_c * d + P₃ = P₃ * (2 * u_c + 1) + 2 * s_p := by
    calc 2 * s_c * d + P₃ = 2 * (s_c * d) + P₃ := by ring
      _ = 2 * (P₃ * u_c + s_p) + P₃ := by rw [h_scd]
      _ = P₃ * (2 * u_c + 1) + 2 * s_p := by ring
  have h_2vcd_P : 2 * v_c * d + P₂ = P₂ * (2 * r_c - 1) + 2 * v_q := by
    calc 2 * v_c * d + P₂
        = (v_c * d + w_p) + v_c * d + v_q := by rw [← h_wp_vq]; ring
      _ = P₂ * r_c + (P₂ * (r_c - 1) + v_q) + v_q := by rw [h_vcd, h_vcd_r1]
      _ = P₂ * (r_c + (r_c - 1)) + 2 * v_q := by ring
      _ = P₂ * (2 * r_c - 1) + 2 * v_q := by rw [← h_dec_rc]
  have h_2zcd_P : 2 * z_c * d + P₃ = P₃ * (2 * r_c - 1) + 2 * z_q := by
    calc 2 * z_c * d + P₃
        = (z_c * d + s_p) + z_c * d + z_q := by rw [← h_sp_zq]; ring
      _ = P₃ * r_c + (P₃ * (r_c - 1) + z_q) + z_q := by rw [h_zcd, h_zcd_r1]
      _ = P₃ * (r_c + (r_c - 1)) + 2 * z_q := by ring
      _ = P₃ * (2 * r_c - 1) + 2 * z_q := by rw [← h_dec_rc]
  -- 2. Cofactor-remainder step balance & midpoint coordinate collapse criteria
  have h_step_w_b : (w_a * b + wbar_p) + Q₂ * tbar_a = Q₂ * (t_a + 1) + (wbar_a * b + w_p) := by
    calc (w_a * b + wbar_p) + Q₂ * tbar_a
        = ((Q₂ * t_a + w_p) + wbar_p) + (wbar_a * b + w_p) := by rw [h_wab, ← h_wbara]
      _ = (Q₂ * t_a + (w_p + wbar_p)) + (wbar_a * b + w_p) := by ring
      _ = (Q₂ * t_a + Q₂) + (wbar_a * b + w_p) := by rw [h_wp_wbar]
      _ = Q₂ * (t_a + 1) + (wbar_a * b + w_p) := by ring
  have h_step_s_b : (s_a * b + sbar_p) + Q₃ * tbar_a = Q₃ * (t_a + 1) + (sbar_a * b + s_p) := by
    calc (s_a * b + sbar_p) + Q₃ * tbar_a
        = ((Q₃ * t_a + s_p) + sbar_p) + (sbar_a * b + s_p) := by rw [h_sab, ← h_sbara]
      _ = (Q₃ * t_a + (s_p + sbar_p)) + (sbar_a * b + s_p) := by ring
      _ = (Q₃ * t_a + Q₃) + (sbar_a * b + s_p) := by rw [h_sp_sbar]
      _ = Q₃ * (t_a + 1) + (sbar_a * b + s_p) := by ring
  have h_step_w_d : (w_c * d + v_q) + P₂ * r_c = P₂ * (u_c + 1) + (v_c * d + w_p) := by
    calc (w_c * d + v_q) + P₂ * r_c
        = ((P₂ * u_c + w_p) + v_q) + (v_c * d + w_p) := by rw [h_wcd, ← h_vcd]
      _ = (P₂ * u_c + (w_p + v_q)) + (v_c * d + w_p) := by ring
      _ = (P₂ * u_c + P₂) + (v_c * d + w_p) := by rw [h_wp_vq]
      _ = P₂ * (u_c + 1) + (v_c * d + w_p) := by ring
  have h_step_s_d : (s_c * d + z_q) + P₃ * r_c = P₃ * (u_c + 1) + (z_c * d + s_p) := by
    calc (s_c * d + z_q) + P₃ * r_c
        = ((P₃ * u_c + s_p) + z_q) + (z_c * d + s_p) := by rw [h_scd, ← h_zcd]
      _ = (P₃ * u_c + (s_p + z_q)) + (z_c * d + s_p) := by ring
      _ = (P₃ * u_c + P₃) + (z_c * d + s_p) := by rw [h_sp_zq]
      _ = P₃ * (u_c + 1) + (z_c * d + s_p) := by ring
  have h_b_iff_wab_eq : b ∣ 2 * q + 1 ↔ w_a * b + wbar_p = wbar_a * b + w_p := by
    rw [h_b_iff_step]
    constructor
    · intro h
      apply Nat.add_right_cancel (m := Q₂ * tbar_a)
      calc (w_a * b + wbar_p) + Q₂ * tbar_a
          = Q₂ * (t_a + 1) + (wbar_a * b + w_p) := h_step_w_b
        _ = Q₂ * tbar_a + (wbar_a * b + w_p) := by rw [h]
        _ = (wbar_a * b + w_p) + Q₂ * tbar_a := by ring
    · intro h
      apply Nat.eq_of_mul_eq_mul_left hQ₂
      apply Nat.add_right_cancel (m := wbar_a * b + w_p)
      calc Q₂ * (t_a + 1) + (wbar_a * b + w_p)
          = (w_a * b + wbar_p) + Q₂ * tbar_a := h_step_w_b.symm
        _ = (wbar_a * b + w_p) + Q₂ * tbar_a := by rw [h]
        _ = Q₂ * tbar_a + (wbar_a * b + w_p) := by ring
  have h_b_iff_sab_eq : b ∣ 2 * q + 1 ↔ s_a * b + sbar_p = sbar_a * b + s_p := by
    rw [h_b_iff_step]
    constructor
    · intro h
      apply Nat.add_right_cancel (m := Q₃ * tbar_a)
      calc (s_a * b + sbar_p) + Q₃ * tbar_a
          = Q₃ * (t_a + 1) + (sbar_a * b + s_p) := h_step_s_b
        _ = Q₃ * tbar_a + (sbar_a * b + s_p) := by rw [h]
        _ = (sbar_a * b + s_p) + Q₃ * tbar_a := by ring
    · intro h
      apply Nat.eq_of_mul_eq_mul_left hQ₃
      apply Nat.add_right_cancel (m := sbar_a * b + s_p)
      calc Q₃ * (t_a + 1) + (sbar_a * b + s_p)
          = (s_a * b + sbar_p) + Q₃ * tbar_a := h_step_s_b.symm
        _ = (sbar_a * b + s_p) + Q₃ * tbar_a := by rw [h]
        _ = Q₃ * tbar_a + (sbar_a * b + s_p) := by ring
  have h_b_iff_2wab : b ∣ 2 * q + 1 ↔ 2 * w_a * b + Q₂ = Q₂ * b + 2 * w_p := by
    rw [h_b_iff_eq_ta, h_2wab_Q]
    exact ⟨fun h => by rw [h],
           fun h => Nat.eq_of_mul_eq_mul_left hQ₂ (Nat.add_right_cancel h)⟩
  have h_b_iff_2wbara : b ∣ 2 * q + 1 ↔ 2 * wbar_a * b + Q₂ = Q₂ * b + 2 * wbar_p := by
    rw [h_b_iff_eq_tbar, h_2wbara_Q]
    exact ⟨fun h => by rw [h],
           fun h => Nat.eq_of_mul_eq_mul_left hQ₂ (Nat.add_right_cancel h)⟩
  have h_d_iff_wcd_eq : d ∣ 2 * p - 1 ↔ w_c * d + v_q = v_c * d + w_p := by
    rw [h_d_iff_step]
    constructor
    · intro h
      apply Nat.add_right_cancel (m := P₂ * r_c)
      calc (w_c * d + v_q) + P₂ * r_c
          = P₂ * (u_c + 1) + (v_c * d + w_p) := h_step_w_d
        _ = P₂ * r_c + (v_c * d + w_p) := by rw [h]
        _ = (v_c * d + w_p) + P₂ * r_c := by ring
    · intro h
      apply Nat.eq_of_mul_eq_mul_left hP₂
      apply Nat.add_right_cancel (m := v_c * d + w_p)
      calc P₂ * (u_c + 1) + (v_c * d + w_p)
          = (w_c * d + v_q) + P₂ * r_c := h_step_w_d.symm
        _ = (v_c * d + w_p) + P₂ * r_c := by rw [h]
        _ = P₂ * r_c + (v_c * d + w_p) := by ring
  have h_d_iff_scd_eq : d ∣ 2 * p - 1 ↔ s_c * d + z_q = z_c * d + s_p := by
    rw [h_d_iff_step]
    constructor
    · intro h
      apply Nat.add_right_cancel (m := P₃ * r_c)
      calc (s_c * d + z_q) + P₃ * r_c
          = P₃ * (u_c + 1) + (z_c * d + s_p) := h_step_s_d
        _ = P₃ * r_c + (z_c * d + s_p) := by rw [h]
        _ = (z_c * d + s_p) + P₃ * r_c := by ring
    · intro h
      apply Nat.eq_of_mul_eq_mul_left hP₃
      apply Nat.add_right_cancel (m := z_c * d + s_p)
      calc P₃ * (u_c + 1) + (z_c * d + s_p)
          = (s_c * d + z_q) + P₃ * r_c := h_step_s_d.symm
        _ = (z_c * d + s_p) + P₃ * r_c := by rw [h]
        _ = P₃ * r_c + (z_c * d + s_p) := by ring
  have h_d_iff_2wcd : d ∣ 2 * p - 1 ↔ 2 * w_c * d + P₂ = P₂ * d + 2 * w_p := by
    rw [h_d_iff_eq_uc, h_2wcd_P]
    exact ⟨fun h => by rw [h],
           fun h => Nat.eq_of_mul_eq_mul_left hP₂ (Nat.add_right_cancel h)⟩
  have h_d_iff_2vcd : d ∣ 2 * p - 1 ↔ 2 * v_c * d + P₂ = P₂ * d + 2 * v_q := by
    rw [h_d_iff_eq_rc, h_2vcd_P]
    exact ⟨fun h => by rw [h],
           fun h => Nat.eq_of_mul_eq_mul_left hP₂ (Nat.add_right_cancel h)⟩
  -- 3. Unconditional coprimality of gcd(b, d) to all doubled remainders & automatic factor coprimality
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have h_cop_q_2q1 : Nat.Coprime q (2 * q + 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h1 : Nat.gcd q (2 * q + 1) ∣ 2 * q := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
    have h2 : Nat.gcd q (2 * q + 1) ∣ 2 * q + 1 := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right h1).mp h2
  have h_cop_p_2p1 : Nat.Coprime p (2 * p - 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h1 : Nat.gcd p (2 * p - 1) ∣ 2 * p - 1 := Nat.gcd_dvd_right _ _
    have h2 : Nat.gcd p (2 * p - 1) ∣ (2 * p - 1) + 1 := by
      rw [h2p1]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
    exact (Nat.dvd_add_right h1).mp h2
  have h_cop_g_2q1 : Nat.Coprime (Nat.gcd b d) (2 * q + 1) :=
    h_cop_q_2q1.of_dvd_left (dvd_trans (Nat.gcd_dvd_right b d) hd_dvd_q)
  have h_cop_g_2p1 : Nat.Coprime (Nat.gcd b d) (2 * p - 1) :=
    h_cop_p_2p1.of_dvd_left (dvd_trans (Nat.gcd_dvd_left b d) hb_dvd_p)
  have h_cop_g_ta : Nat.Coprime (Nat.gcd b d) (2 * t_a + 1) := by
    rw [Nat.Coprime]
    have h1 : Nat.gcd (Nat.gcd b d) (2 * t_a + 1) = Nat.gcd (Nat.gcd b d) (Nat.gcd b (2 * t_a + 1)) := by
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left b d)) (Nat.gcd_dvd_right _ _))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    rw [h1, h_gcd_b_ta]
    exact h_cop_g_2q1.of_dvd_right (Nat.gcd_dvd_right b (2 * q + 1))
  have h_cop_g_tbar : Nat.Coprime (Nat.gcd b d) (2 * tbar_a - 1) := by
    rw [Nat.Coprime]
    have h1 : Nat.gcd (Nat.gcd b d) (2 * tbar_a - 1) = Nat.gcd (Nat.gcd b d) (Nat.gcd b (2 * tbar_a - 1)) := by
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left b d)) (Nat.gcd_dvd_right _ _))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    rw [h1, h_gcd_b_tbar]
    exact h_cop_g_2q1.of_dvd_right (Nat.gcd_dvd_right b (2 * q + 1))
  have h_cop_g_uc : Nat.Coprime (Nat.gcd b d) (2 * u_c + 1) := by
    rw [Nat.Coprime]
    have h1 : Nat.gcd (Nat.gcd b d) (2 * u_c + 1) = Nat.gcd (Nat.gcd b d) (Nat.gcd d (2 * u_c + 1)) := by
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right b d)) (Nat.gcd_dvd_right _ _))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    rw [h1, h_gcd_d_uc]
    exact h_cop_g_2p1.of_dvd_right (Nat.gcd_dvd_right d (2 * p - 1))
  have h_cop_g_rc : Nat.Coprime (Nat.gcd b d) (2 * r_c - 1) := by
    rw [Nat.Coprime]
    have h1 : Nat.gcd (Nat.gcd b d) (2 * r_c - 1) = Nat.gcd (Nat.gcd b d) (Nat.gcd d (2 * r_c - 1)) := by
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right b d)) (Nat.gcd_dvd_right _ _))
      · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    rw [h1, h_gcd_d_rc]
    exact h_cop_g_2p1.of_dvd_right (Nat.gcd_dvd_right d (2 * p - 1))
  have h_b_imp_cop : b ∣ 2 * q + 1 → Nat.Coprime b d := by
    intro hb
    rw [Nat.Coprime]
    have h1 : Nat.Coprime (Nat.gcd b d) b := h_cop_g_2q1.of_dvd_right hb
    have h2 : Nat.gcd (Nat.gcd b d) b = Nat.gcd b d := Nat.gcd_eq_left (Nat.gcd_dvd_left b d)
    rw [← h2]
    exact h1
  have h_d_imp_cop : d ∣ 2 * p - 1 → Nat.Coprime b d := by
    intro hd
    rw [Nat.Coprime]
    have h1 : Nat.Coprime (Nat.gcd b d) d := h_cop_g_2p1.of_dvd_right hd
    have h2 : Nat.gcd (Nat.gcd b d) d = Nat.gcd b d := Nat.gcd_eq_left (Nat.gcd_dvd_right b d)
    rw [← h2]
    exact h1
  -- 4. Two-out-of-three law & simultaneous midpoint collapse
  have h_23_1 : b ∣ 2 * q + 1 →
      ((2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔ d ∣ 2 * p - 1) := by
    intro hb
    rw [(h_cop_rig (h_b_imp_cop hb)).1]
    exact ⟨And.right, fun hd => ⟨hb, hd⟩⟩
  have h_23_2 : d ∣ 2 * p - 1 →
      ((2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) ↔ b ∣ 2 * q + 1) := by
    intro hd
    rw [(h_cop_rig (h_d_imp_cop hd)).1]
    exact ⟨And.left, fun hb => ⟨hb, hd⟩⟩
  have h_23_3 : b ∣ 2 * q + 1 →
      ((2 * tbar_a - 1) * (2 * r_c - 1) = (2 * t_a + 1) * (2 * u_c + 1) ↔ d ∣ 2 * p - 1) := by
    intro hb
    rw [(h_cop_rig (h_b_imp_cop hb)).2]
    exact ⟨And.right, fun hd => ⟨hb, hd⟩⟩
  have h_23_4 : d ∣ 2 * p - 1 →
      ((2 * tbar_a - 1) * (2 * r_c - 1) = (2 * t_a + 1) * (2 * u_c + 1) ↔ b ∣ 2 * q + 1) := by
    intro hd
    rw [(h_cop_rig (h_d_imp_cop hd)).2]
    exact ⟨And.left, fun hb => ⟨hb, hd⟩⟩
  have h_sim_mid : (b ∣ 2 * q + 1 ∧ d ∣ 2 * p - 1) →
      2 * (k_c + q_a + 1) * b * d = (2 * p - 1) * b + (2 * q + 1) * d ∧
      b * d ∣ (2 * p - 1) * b + (2 * q + 1) * d := by
    rintro ⟨hb, hd⟩
    have h_eq_prod : (2 * t_a + 1) * (2 * r_c - 1) = (2 * tbar_a - 1) * (2 * u_c + 1) :=
      ((h_cop_rig (h_b_imp_cop hb)).1).mpr ⟨hb, hd⟩
    have h_perim_4 : 2 * (2 * (k_c + q_a + 1) * b * d) = 2 * ((2 * p - 1) * b + (2 * q + 1) * d) := by
      apply Nat.add_right_cancel (m := (2 * t_a + 1) * (2 * r_c - 1))
      calc 2 * (2 * (k_c + q_a + 1) * b * d) + (2 * t_a + 1) * (2 * r_c - 1)
          = 4 * (k_c + q_a + 1) * b * d + (2 * t_a + 1) * (2 * r_c - 1) := by ring
        _ = 2 * (2 * p - 1) * b + 2 * (2 * q + 1) * d + (2 * tbar_a - 1) * (2 * u_c + 1) := h_perim_2
        _ = 2 * ((2 * p - 1) * b + (2 * q + 1) * d) + (2 * t_a + 1) * (2 * r_c - 1) := by
            rw [← h_eq_prod]; ring
    have h_perim_1 : 2 * (k_c + q_a + 1) * b * d = (2 * p - 1) * b + (2 * q + 1) * d :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h_perim_4
    refine ⟨h_perim_1, ?_⟩
    exact ⟨2 * (k_c + q_a + 1), by rw [← h_perim_1]; ring⟩
  exact ⟨⟨⟨⟨h_2wab_Q, h_2sab_Q⟩, ⟨h_2wbara_Q, h_2sbara_Q⟩,
           ⟨h_2wcd_P, h_2scd_P⟩, ⟨h_2vcd_P, h_2zcd_P⟩⟩,
          ⟨⟨h_step_w_b, h_step_s_b, h_step_w_d, h_step_s_d⟩,
           ⟨h_b_iff_wab_eq, h_b_iff_sab_eq, h_b_iff_2wab, h_b_iff_2wbara⟩,
           ⟨h_d_iff_wcd_eq, h_d_iff_scd_eq, h_d_iff_2wcd, h_d_iff_2vcd⟩⟩⟩,
         ⟨⟨⟨h_cop_g_2q1, h_cop_g_2p1⟩, ⟨h_cop_g_ta, h_cop_g_tbar, h_cop_g_uc, h_cop_g_rc⟩⟩,
          ⟨h_b_imp_cop, h_d_imp_cop⟩⟩,
         ⟨⟨h_23_1, h_23_2, h_23_3, h_23_4⟩, h_sim_mid⟩⟩

/-- **Doubled-Cofactor Convergent-Shift Vectors and Unconditional Coprimality Theorem**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Cross-Domain Corner Decompositions of `U₁, U₂, W₁, W₂`**:
   - `(2 * w_a * b + Q₂) + (2 * v_c * d + P₂) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + 2 * P₂`,
   - `(2 * s_a * b + Q₃) + (2 * z_c * d + P₃) = (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + 2 * P₃`,
   - `(2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂) = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + 2 * Q₂`,
   - `(2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃) = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + 2 * Q₃`.
2. **Exact Convergent Determinants of `U₁, U₂, W₁, W₂` with `(Q₂, Q₃)` and `(P₂, P₃)`**:
   - `(2 * s_a * b + Q₃) * Q₂ = (2 * w_a * b + Q₂) * Q₃ + 2 * p`,
   - `(2 * wbar_a * b + Q₂) * Q₃ = (2 * sbar_a * b + Q₃) * Q₂ + 2 * p`,
   - `(2 * s_c * d + P₃) * P₂ = (2 * w_c * d + P₂) * P₃ + 2 * q`,
   - `(2 * v_c * d + P₂) * P₃ = (2 * z_c * d + P₃) * P₂ + 2 * q`,
   - `(2 * s_a * b + Q₃) * P₂ + 1 = (2 * w_a * b + Q₂) * P₃ + 2 * b * q_a`,
   - `(2 * wbar_a * b + Q₂) * P₃ = (2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1`,
   - `(2 * s_c * d + P₃) * Q₂ = (2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1`,
   - `(2 * v_c * d + P₂) * Q₃ + 1 = (2 * z_c * d + P₃) * Q₂ + 2 * d * k_c`.
3. **Unconditional Oddness and Factor-Quotient Coprimality of `U₁, U₂, W₁, W₂`**:
   - `Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * b * q_a)` and `Nat.Coprime 2 (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))`,
   - `Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * b * (q_a + 1))` and `Nat.Coprime 2 (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))`,
   - `Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * d * p_c)` and `Nat.Coprime 2 (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))`,
   - `Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * d * k_c)` and `Nat.Coprime 2 (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))`. -/
theorem doubled_cofactor_convergent_shift_vectors_and_unconditional_coprimality_of_lt_Q₃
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
    -- 1. Cross-domain corner decompositions of U₁, U₂, W₁, W₂
    (((2 * w_a * b + Q₂) + (2 * v_c * d + P₂) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + 2 * P₂ ∧
      (2 * s_a * b + Q₃) + (2 * z_c * d + P₃) = (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + 2 * P₃) ∧
     ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂) = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + 2 * Q₂ ∧
      (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃) = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + 2 * Q₃)) ∧
    -- 2. Exact convergent determinants of U₁, U₂, W₁, W₂ with (Q₂, Q₃) and (P₂, P₃)
    (((2 * s_a * b + Q₃) * Q₂ = (2 * w_a * b + Q₂) * Q₃ + 2 * p ∧
      (2 * wbar_a * b + Q₂) * Q₃ = (2 * sbar_a * b + Q₃) * Q₂ + 2 * p ∧
      (2 * s_c * d + P₃) * P₂ = (2 * w_c * d + P₂) * P₃ + 2 * q ∧
      (2 * v_c * d + P₂) * P₃ = (2 * z_c * d + P₃) * P₂ + 2 * q) ∧
     ((2 * s_a * b + Q₃) * P₂ + 1 = (2 * w_a * b + Q₂) * P₃ + 2 * b * q_a ∧
      (2 * wbar_a * b + Q₂) * P₃ = (2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1 ∧
      (2 * s_c * d + P₃) * Q₂ = (2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1 ∧
      (2 * v_c * d + P₂) * Q₃ + 1 = (2 * z_c * d + P₃) * Q₂ + 2 * d * k_c)) ∧
    -- 3. Unconditional oddness and factor-quotient coprimality of U₁, U₂, W₁, W₂
    ((Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * b * q_a) ∧
      Nat.Coprime 2 (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) ∧
      Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) b) ∧
     (Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * b * (q_a + 1)) ∧
      Nat.Coprime 2 (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) ∧
      Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) b) ∧
     (Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * d * p_c) ∧
      Nat.Coprime 2 (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) ∧
      Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) d) ∧
     (Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * d * k_c) ∧
      Nat.Coprime 2 (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∧
      Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) d)) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have h_dsl := doubly_shifted_lattice_determinants_and_doubly_uncoupled_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_v1pp_w : (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + P₂ = 2 * (w_a * b + v_c * d) + Q₂ :=
    h_dsl.1.2.1.1.1
  have h_v1pp_s : (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + P₃ = 2 * (s_a * b + z_c * d) + Q₃ :=
    h_dsl.1.2.1.1.2
  have h_v2pp_w : (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + Q₂ = 2 * (wbar_a * b + w_c * d) + P₂ :=
    h_dsl.1.2.1.2.1
  have h_v2pp_s : (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + Q₃ = 2 * (sbar_a * b + s_c * d) + P₃ :=
    h_dsl.1.2.1.2.2
  clear h_dsl
  have h_unc := uncoupled_cofactor_vectors_and_midpoint_determinant_conservation_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_a1_detQ : (s_a * b + P₃ * d) * Q₂ = (w_a * b + P₂ * d) * Q₃ + p + d := h_unc.2.1.1.1.1
  have h_a1_detP : (s_a * b + P₃ * d) * P₂ = (w_a * b + P₂ * d) * P₃ + b * q_a := h_unc.2.1.1.1.2
  have h_a2_detQ : (wbar_a * b + P₂ * d) * Q₃ + d = (sbar_a * b + P₃ * d) * Q₂ + p := h_unc.2.1.1.2.1
  have h_a2_detP : (wbar_a * b + P₂ * d) * P₃ = (sbar_a * b + P₃ * d) * P₂ + b * (q_a + 1) := h_unc.2.1.1.2.2
  have h_b1_detQ : (Q₃ * b + s_c * d) * Q₂ = (Q₂ * b + w_c * d) * Q₃ + d * p_c := h_unc.2.1.2.1.1
  have h_b1_detP : (Q₃ * b + s_c * d) * P₂ + b = (Q₂ * b + w_c * d) * P₃ + q := h_unc.2.1.2.1.2
  have h_b2_detQ : (Q₂ * b + v_c * d) * Q₃ = (Q₃ * b + z_c * d) * Q₂ + d * k_c := h_unc.2.1.2.2.1
  have h_b2_detP : (Q₂ * b + v_c * d) * P₃ = (Q₃ * b + z_c * d) * P₂ + q + b := h_unc.2.1.2.2.2
  clear h_unc
  -- 1. Cross-domain corner decompositions of U₁, U₂, W₁, W₂
  have h_u1w2_w : (2 * w_a * b + Q₂) + (2 * v_c * d + P₂) =
      (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + 2 * P₂ := by
    calc (2 * w_a * b + Q₂) + (2 * v_c * d + P₂)
        = (2 * (w_a * b + v_c * d) + Q₂) + P₂ := by ring
      _ = ((Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + P₂) + P₂ := by rw [← h_v1pp_w]
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + 2 * P₂ := by ring
  have h_u1w2_s : (2 * s_a * b + Q₃) + (2 * z_c * d + P₃) =
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + 2 * P₃ := by
    calc (2 * s_a * b + Q₃) + (2 * z_c * d + P₃)
        = (2 * (s_a * b + z_c * d) + Q₃) + P₃ := by ring
      _ = ((Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + P₃) + P₃ := by rw [← h_v1pp_s]
      _ = (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + 2 * P₃ := by ring
  have h_u2w1_w : (2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂) =
      (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + 2 * Q₂ := by
    calc (2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)
        = (2 * (wbar_a * b + w_c * d) + P₂) + Q₂ := by ring
      _ = ((Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + Q₂) + Q₂ := by rw [← h_v2pp_w]
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + 2 * Q₂ := by ring
  have h_u2w1_s : (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃) =
      (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + 2 * Q₃ := by
    calc (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)
        = (2 * (sbar_a * b + s_c * d) + P₃) + Q₃ := by ring
      _ = ((Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + Q₃) + Q₃ := by rw [← h_v2pp_s]
      _ = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + 2 * Q₃ := by ring
  -- 2. Exact convergent determinants of U₁, U₂, W₁, W₂
  have h_u1_Q : (2 * s_a * b + Q₃) * Q₂ = (2 * w_a * b + Q₂) * Q₃ + 2 * p := by
    apply Nat.add_right_cancel (m := 2 * (Q₃ * P₂ + 1) * d)
    calc (2 * s_a * b + Q₃) * Q₂ + 2 * (Q₃ * P₂ + 1) * d
        = (2 * s_a * b + Q₃) * Q₂ + 2 * (P₃ * Q₂) * d := by rw [← h_det3]
      _ = 2 * ((s_a * b + P₃ * d) * Q₂) + Q₃ * Q₂ := by ring
      _ = 2 * ((w_a * b + P₂ * d) * Q₃ + p + d) + Q₃ * Q₂ := by rw [h_a1_detQ]
      _ = ((2 * w_a * b + Q₂) * Q₃ + 2 * p) + 2 * (Q₃ * P₂ + 1) * d := by ring
  have h_u2_Q : (2 * wbar_a * b + Q₂) * Q₃ = (2 * sbar_a * b + Q₃) * Q₂ + 2 * p := by
    apply Nat.add_right_cancel (m := 2 * (Q₃ * P₂ + 1) * d)
    calc (2 * wbar_a * b + Q₂) * Q₃ + 2 * (Q₃ * P₂ + 1) * d
        = 2 * ((wbar_a * b + P₂ * d) * Q₃ + d) + Q₂ * Q₃ := by ring
      _ = 2 * ((sbar_a * b + P₃ * d) * Q₂ + p) + Q₂ * Q₃ := by rw [h_a2_detQ]
      _ = (2 * sbar_a * b + Q₃) * Q₂ + 2 * p + 2 * (P₃ * Q₂) * d := by ring
      _ = ((2 * sbar_a * b + Q₃) * Q₂ + 2 * p) + 2 * (Q₃ * P₂ + 1) * d := by rw [h_det3]
  have h_w1_P : (2 * s_c * d + P₃) * P₂ = (2 * w_c * d + P₂) * P₃ + 2 * q := by
    apply Nat.add_right_cancel (m := 2 * (Q₃ * P₂ + 1) * b)
    calc (2 * s_c * d + P₃) * P₂ + 2 * (Q₃ * P₂ + 1) * b
        = 2 * ((Q₃ * b + s_c * d) * P₂ + b) + P₃ * P₂ := by ring
      _ = 2 * ((Q₂ * b + w_c * d) * P₃ + q) + P₃ * P₂ := by rw [h_b1_detP]
      _ = (2 * w_c * d + P₂) * P₃ + 2 * q + 2 * (P₃ * Q₂) * b := by ring
      _ = ((2 * w_c * d + P₂) * P₃ + 2 * q) + 2 * (Q₃ * P₂ + 1) * b := by rw [h_det3]
  have h_w2_P : (2 * v_c * d + P₂) * P₃ = (2 * z_c * d + P₃) * P₂ + 2 * q := by
    apply Nat.add_right_cancel (m := 2 * (Q₃ * P₂ + 1) * b)
    calc (2 * v_c * d + P₂) * P₃ + 2 * (Q₃ * P₂ + 1) * b
        = (2 * v_c * d + P₂) * P₃ + 2 * (P₃ * Q₂) * b := by rw [← h_det3]
      _ = 2 * ((Q₂ * b + v_c * d) * P₃) + P₂ * P₃ := by ring
      _ = 2 * ((Q₃ * b + z_c * d) * P₂ + q + b) + P₂ * P₃ := by rw [h_b2_detP]
      _ = ((2 * z_c * d + P₃) * P₂ + 2 * q) + 2 * (Q₃ * P₂ + 1) * b := by ring
  have h_u1_P : (2 * s_a * b + Q₃) * P₂ + 1 = (2 * w_a * b + Q₂) * P₃ + 2 * b * q_a := by
    apply Nat.add_right_cancel (m := 2 * P₃ * P₂ * d)
    calc (2 * s_a * b + Q₃) * P₂ + 1 + 2 * P₃ * P₂ * d
        = 2 * ((s_a * b + P₃ * d) * P₂) + (Q₃ * P₂ + 1) := by ring
      _ = 2 * ((w_a * b + P₂ * d) * P₃ + b * q_a) + (P₃ * Q₂) := by rw [h_a1_detP, ← h_det3]
      _ = ((2 * w_a * b + Q₂) * P₃ + 2 * b * q_a) + 2 * P₃ * P₂ * d := by ring
  have h_u2_P : (2 * wbar_a * b + Q₂) * P₃ = (2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1 := by
    apply Nat.add_right_cancel (m := 2 * P₂ * P₃ * d)
    calc (2 * wbar_a * b + Q₂) * P₃ + 2 * P₂ * P₃ * d
        = 2 * ((wbar_a * b + P₂ * d) * P₃) + P₃ * Q₂ := by ring
      _ = 2 * ((sbar_a * b + P₃ * d) * P₂ + b * (q_a + 1)) + (Q₃ * P₂ + 1) := by rw [h_a2_detP, h_det3]
      _ = ((2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1) + 2 * P₂ * P₃ * d := by ring
  have h_w1_Q : (2 * s_c * d + P₃) * Q₂ = (2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1 := by
    apply Nat.add_right_cancel (m := 2 * Q₃ * Q₂ * b)
    calc (2 * s_c * d + P₃) * Q₂ + 2 * Q₃ * Q₂ * b
        = 2 * ((Q₃ * b + s_c * d) * Q₂) + P₃ * Q₂ := by ring
      _ = 2 * ((Q₂ * b + w_c * d) * Q₃ + d * p_c) + (Q₃ * P₂ + 1) := by rw [h_b1_detQ, h_det3]
      _ = ((2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1) + 2 * Q₃ * Q₂ * b := by ring
  have h_w2_Q : (2 * v_c * d + P₂) * Q₃ + 1 = (2 * z_c * d + P₃) * Q₂ + 2 * d * k_c := by
    apply Nat.add_right_cancel (m := 2 * Q₂ * Q₃ * b)
    calc (2 * v_c * d + P₂) * Q₃ + 1 + 2 * Q₂ * Q₃ * b
        = 2 * ((Q₂ * b + v_c * d) * Q₃) + (Q₃ * P₂ + 1) := by ring
      _ = 2 * ((Q₃ * b + z_c * d) * Q₂ + d * k_c) + P₃ * Q₂ := by rw [h_b2_detQ, ← h_det3]
      _ = ((2 * z_c * d + P₃) * Q₂ + 2 * d * k_c) + 2 * Q₂ * Q₃ * b := by ring
  -- 3. Unconditional oddness and factor-quotient coprimality of U₁, U₂, W₁, W₂
  have h_cop_u1 : Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * b * q_a) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h1 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * b * q_a) ∣
        (2 * s_a * b + Q₃) * P₂ :=
      dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) P₂
    have h2 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * b * q_a) ∣
        (2 * s_a * b + Q₃) * P₂ + 1 := by
      rw [h_u1_P]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) P₃)
        (Nat.gcd_dvd_right _ _)
    exact (Nat.dvd_add_right h1).mp h2
  have h_cop_2_u1 : Nat.Coprime 2 (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) := by
    have h_2_P : (2 * s_a * b + Q₃) * P₂ + 1 = (2 * w_a * b + Q₂) * P₃ + 2 * (b * q_a) := by
      calc (2 * s_a * b + Q₃) * P₂ + 1
          = (2 * w_a * b + Q₂) * P₃ + 2 * b * q_a := h_u1_P
        _ = (2 * w_a * b + Q₂) * P₃ + 2 * (b * q_a) := by ring
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h1 : Nat.gcd 2 (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) ∣ (2 * s_a * b + Q₃) * P₂ :=
      dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) P₂
    have h2 : Nat.gcd 2 (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) ∣ (2 * s_a * b + Q₃) * P₂ + 1 := by
      rw [h_2_P]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) P₃)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) (b * q_a))
    exact (Nat.dvd_add_right h1).mp h2
  have h_cop_u1_b : Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) b := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h1 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) b ∣ (2 * s_a * b + Q₃) * P₂ :=
      dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) P₂
    have h2 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) b ∣ (2 * s_a * b + Q₃) * P₂ + 1 := by
      rw [h_u1_P, show 2 * b * q_a = b * (2 * q_a) by ring]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) P₃)
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) (2 * q_a))
    exact (Nat.dvd_add_right h1).mp h2
  have h_cop_u2 : Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * b * (q_a + 1)) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h1 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * b * (q_a + 1)) ∣
        (2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) :=
      dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) P₂)
        (Nat.gcd_dvd_right _ _)
    have h2 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * b * (q_a + 1)) ∣
        (2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1 := by
      rw [← h_u2_P]
      exact dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) P₃
    exact (Nat.dvd_add_right h1).mp h2
  have h_cop_2_u2 : Nat.Coprime 2 (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) :=
    (h_cop_u2.of_dvd_right ⟨b * (q_a + 1), by ring⟩).symm
  have h_cop_u2_b : Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) b :=
    h_cop_u2.of_dvd_right ⟨2 * (q_a + 1), by ring⟩
  have h_cop_w1 : Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * d * p_c) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h1 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * d * p_c) ∣
        (2 * w_c * d + P₂) * Q₃ + 2 * d * p_c :=
      dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) Q₃)
        (Nat.gcd_dvd_right _ _)
    have h2 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * d * p_c) ∣
        (2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1 := by
      rw [← h_w1_Q]
      exact dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) Q₂
    exact (Nat.dvd_add_right h1).mp h2
  have h_cop_2_w1 : Nat.Coprime 2 (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) :=
    (h_cop_w1.of_dvd_right ⟨d * p_c, by ring⟩).symm
  have h_cop_w1_d : Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) d :=
    h_cop_w1.of_dvd_right ⟨2 * p_c, by ring⟩
  have h_cop_w2 : Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * d * k_c) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h1 : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * d * k_c) ∣
        (2 * v_c * d + P₂) * Q₃ :=
      dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) Q₃
    have h2 : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * d * k_c) ∣
        (2 * v_c * d + P₂) * Q₃ + 1 := by
      rw [h_w2_Q]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) Q₂)
        (Nat.gcd_dvd_right _ _)
    exact (Nat.dvd_add_right h1).mp h2
  have h_cop_2_w2 : Nat.Coprime 2 (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) :=
    (h_cop_w2.of_dvd_right ⟨d * k_c, by ring⟩).symm
  have h_cop_w2_d : Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) d :=
    h_cop_w2.of_dvd_right ⟨2 * k_c, by ring⟩
  exact ⟨⟨⟨h_u1w2_w, h_u1w2_s⟩, ⟨h_u2w1_w, h_u2w1_s⟩⟩,
         ⟨⟨h_u1_Q, h_u2_Q, h_w1_P, h_w2_P⟩, ⟨h_u1_P, h_u2_P, h_w1_Q, h_w2_Q⟩⟩,
         ⟨⟨h_cop_u1, h_cop_2_u1, h_cop_u1_b⟩,
          ⟨h_cop_u2, h_cop_2_u2, h_cop_u2_b⟩,
          ⟨h_cop_w1, h_cop_2_w1, h_cop_w1_d⟩,
          ⟨h_cop_w2, h_cop_2_w2, h_cop_w2_d⟩⟩⟩

/-- **Doubled-Cofactor Convergent-Shift Global Remainder GCDs and Opposite-Pair Determinants Theorem**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Complementary Global-Remainder Collapse and `(wbar_p + v_q, sbar_p + z_q)` Shift Bridges**:
   - `(2 * w_a * b + Q₂) + 2 * wbar_p = Q₂ * (2 * t_a + 3)` and `(2 * s_a * b + Q₃) + 2 * sbar_p = Q₃ * (2 * t_a + 3)`,
   - `(2 * wbar_a * b + Q₂) + 2 * w_p = Q₂ * (2 * tbar_a + 1)` and `(2 * sbar_a * b + Q₃) + 2 * s_p = Q₃ * (2 * tbar_a + 1)`,
   - `(2 * w_c * d + P₂) + 2 * v_q = P₂ * (2 * u_c + 3)` and `(2 * s_c * d + P₃) + 2 * z_q = P₃ * (2 * u_c + 3)`,
   - `(2 * v_c * d + P₂) + 2 * w_p = P₂ * (2 * r_c + 1)` and `(2 * z_c * d + P₃) + 2 * s_p = P₃ * (2 * r_c + 1)`,
   - `(2 * w_a * b + Q₂) + (wbar_p + v_q) = Q₂ * (2 * t_a + 2) + P₂` and `(2 * s_a * b + Q₃) + (sbar_p + z_q) = Q₃ * (2 * t_a + 2) + P₃`,
   - `(2 * wbar_a * b + Q₂) + P₂ = Q₂ * (2 * tbar_a) + (wbar_p + v_q)` and `(2 * sbar_a * b + Q₃) + P₃ = Q₃ * (2 * tbar_a) + (sbar_p + z_q)`,
   - `(2 * w_c * d + P₂) + (wbar_p + v_q) = Q₂ + P₂ * (2 * u_c + 2)` and `(2 * s_c * d + P₃) + (sbar_p + z_q) = Q₃ + P₃ * (2 * u_c + 2)`,
   - `(2 * v_c * d + P₂) + Q₂ = P₂ * (2 * r_c) + (wbar_p + v_q)` and `(2 * z_c * d + P₃) + Q₃ = P₃ * (2 * r_c) + (sbar_p + z_q)`.
2. **Complete `4 × 4` Table of Joint GCDs and Unconditional Coprimalities with `(w_p, s_p), (wbar_p, sbar_p), (v_q, z_q), (wbar_p + v_q, sbar_p + z_q)`**:
   - Exact joint GCDs with `(w_p, s_p)`, `(wbar_p, sbar_p)`, and `(v_q, z_q)` in terms of `2 * t_a + 1`, `2 * t_a + 3`, `2 * tbar_a + 1`, `2 * tbar_a - 1`, `2 * u_c + 1`, `2 * u_c + 3`, `2 * r_c + 1`, `2 * r_c - 1`,
   - Unconditional coprimalities of `U₁, U₂` to `(v_q, z_q)`, of `W₁, W₂` to `(wbar_p, sbar_p)`, and of all four `U₁, U₂, W₁, W₂` to `(wbar_p + v_q, sbar_p + z_q)`.
3. **Opposite-Pair Convergent Sums, Cross-Determinants, and Joint GCD Divisibility Bounds**:
   - `U₁ + U₂ = 2 * (b + 1) * (Q₂, Q₃)` and `W₁ + W₂ = 2 * (d + 1) * (P₂, P₃)`,
   - `(2 * wbar_a * b + Q₂) * (2 * s_a * b + Q₃) = (2 * sbar_a * b + Q₃) * (2 * w_a * b + Q₂) + 4 * (b + 1) * p`,
   - `(2 * v_c * d + P₂) * (2 * s_c * d + P₃) = (2 * z_c * d + P₃) * (2 * w_c * d + P₂) + 4 * (d + 1) * q`,
   - `gcd(gcd(U₁), gcd(U₂)) ∣ gcd(b + 1, 2 * q_a + 1)` and `gcd(gcd(W₁), gcd(W₂)) ∣ gcd(d + 1, 2 * k_c + 1)`. -/
theorem doubled_cofactor_shift_global_remainder_gcds_and_opposite_determinants_of_lt_Q₃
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
    -- 1. Complementary global-remainder collapse and (wbar_p + v_q, sbar_p + z_q) shift bridges
    ((((2 * w_a * b + Q₂) + 2 * wbar_p = Q₂ * (2 * t_a + 3) ∧
       (2 * s_a * b + Q₃) + 2 * sbar_p = Q₃ * (2 * t_a + 3)) ∧
      ((2 * wbar_a * b + Q₂) + 2 * w_p = Q₂ * (2 * tbar_a + 1) ∧
       (2 * sbar_a * b + Q₃) + 2 * s_p = Q₃ * (2 * tbar_a + 1)) ∧
      ((2 * w_c * d + P₂) + 2 * v_q = P₂ * (2 * u_c + 3) ∧
       (2 * s_c * d + P₃) + 2 * z_q = P₃ * (2 * u_c + 3)) ∧
      ((2 * v_c * d + P₂) + 2 * w_p = P₂ * (2 * r_c + 1) ∧
       (2 * z_c * d + P₃) + 2 * s_p = P₃ * (2 * r_c + 1))) ∧
     (((2 * w_a * b + Q₂) + (wbar_p + v_q) = Q₂ * (2 * t_a + 2) + P₂ ∧
       (2 * s_a * b + Q₃) + (sbar_p + z_q) = Q₃ * (2 * t_a + 2) + P₃) ∧
      ((2 * wbar_a * b + Q₂) + P₂ = Q₂ * (2 * tbar_a) + (wbar_p + v_q) ∧
       (2 * sbar_a * b + Q₃) + P₃ = Q₃ * (2 * tbar_a) + (sbar_p + z_q)) ∧
      ((2 * w_c * d + P₂) + (wbar_p + v_q) = Q₂ + P₂ * (2 * u_c + 2) ∧
       (2 * s_c * d + P₃) + (sbar_p + z_q) = Q₃ + P₃ * (2 * u_c + 2)) ∧
      ((2 * v_c * d + P₂) + Q₂ = P₂ * (2 * r_c) + (wbar_p + v_q) ∧
       (2 * z_c * d + P₃) + Q₃ = P₃ * (2 * r_c) + (sbar_p + z_q)))) ∧
    -- 2. Complete 4×4 table of joint GCDs and unconditional coprimalities with global remainder vectors
    (((Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd w_p s_p) =
         Nat.gcd (2 * t_a + 1) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd wbar_p sbar_p) =
         Nat.gcd (2 * t_a + 3) (Nat.gcd p (q + 1)) ∧
       Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd w_p s_p) =
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd wbar_p sbar_p) =
         Nat.gcd (2 * tbar_a - 1) (Nat.gcd p (q + 1))) ∧
      (Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd w_p s_p) =
         Nat.gcd (2 * u_c + 1) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd v_q z_q) =
         Nat.gcd (2 * u_c + 3) (Nat.gcd (p - 1) q) ∧
       Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd w_p s_p) =
         Nat.gcd (2 * r_c + 1) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd v_q z_q) =
         Nat.gcd (2 * r_c - 1) (Nat.gcd (p - 1) q))) ∧
     ((Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd v_q z_q) ∧
       Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd v_q z_q) ∧
       Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd wbar_p sbar_p) ∧
       Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd wbar_p sbar_p)) ∧
      (Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
       Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
       Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∧
       Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q))))) ∧
    -- 3. Opposite-pair convergent sums, cross-determinants, and joint GCD divisibility bounds
    ((((2 * w_a * b + Q₂) + (2 * wbar_a * b + Q₂) = 2 * (b + 1) * Q₂ ∧
       (2 * s_a * b + Q₃) + (2 * sbar_a * b + Q₃) = 2 * (b + 1) * Q₃) ∧
      ((2 * w_c * d + P₂) + (2 * v_c * d + P₂) = 2 * (d + 1) * P₂ ∧
       (2 * s_c * d + P₃) + (2 * z_c * d + P₃) = 2 * (d + 1) * P₃)) ∧
     ((2 * wbar_a * b + Q₂) * (2 * s_a * b + Q₃) =
        (2 * sbar_a * b + Q₃) * (2 * w_a * b + Q₂) + 4 * (b + 1) * p ∧
      (2 * v_c * d + P₂) * (2 * s_c * d + P₃) =
        (2 * z_c * d + P₃) * (2 * w_c * d + P₂) + 4 * (d + 1) * q) ∧
     (Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
        (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) ∣ Nat.gcd (b + 1) (2 * q_a + 1) ∧
      Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
        (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∣ Nat.gcd (d + 1) (2 * k_c + 1))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have h_271 := doubled_remainder_cofactor_coord_bridge_and_two_of_three_law_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_2wab_Q : 2 * w_a * b + Q₂ = Q₂ * (2 * t_a + 1) + 2 * w_p := h_271.1.1.1.1
  have h_2sab_Q : 2 * s_a * b + Q₃ = Q₃ * (2 * t_a + 1) + 2 * s_p := h_271.1.1.1.2
  have h_2wbara_Q : 2 * wbar_a * b + Q₂ = Q₂ * (2 * tbar_a - 1) + 2 * wbar_p := h_271.1.1.2.1.1
  have h_2sbara_Q : 2 * sbar_a * b + Q₃ = Q₃ * (2 * tbar_a - 1) + 2 * sbar_p := h_271.1.1.2.1.2
  have h_2wcd_P : 2 * w_c * d + P₂ = P₂ * (2 * u_c + 1) + 2 * w_p := h_271.1.1.2.2.1.1
  have h_2scd_P : 2 * s_c * d + P₃ = P₃ * (2 * u_c + 1) + 2 * s_p := h_271.1.1.2.2.1.2
  have h_2vcd_P : 2 * v_c * d + P₂ = P₂ * (2 * r_c - 1) + 2 * v_q := h_271.1.1.2.2.2.1
  have h_2zcd_P : 2 * z_c * d + P₃ = P₃ * (2 * r_c - 1) + 2 * z_q := h_271.1.1.2.2.2.2
  clear h_271
  have h_272 := doubled_cofactor_convergent_shift_vectors_and_unconditional_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_Q : (2 * s_a * b + Q₃) * Q₂ = (2 * w_a * b + Q₂) * Q₃ + 2 * p := h_272.2.1.1.1
  have h_u2_Q : (2 * wbar_a * b + Q₂) * Q₃ = (2 * sbar_a * b + Q₃) * Q₂ + 2 * p := h_272.2.1.1.2.1
  have h_w1_P : (2 * s_c * d + P₃) * P₂ = (2 * w_c * d + P₂) * P₃ + 2 * q := h_272.2.1.1.2.2.1
  have h_w2_P : (2 * v_c * d + P₂) * P₃ = (2 * z_c * d + P₃) * P₂ + 2 * q := h_272.2.1.1.2.2.2
  have h_u1_P : (2 * s_a * b + Q₃) * P₂ + 1 = (2 * w_a * b + Q₂) * P₃ + 2 * b * q_a := h_272.2.1.2.1
  have h_w2_Q : (2 * v_c * d + P₂) * Q₃ + 1 = (2 * z_c * d + P₃) * Q₂ + 2 * d * k_c := h_272.2.1.2.2.2.2
  have h_cop_2_u1 : Nat.Coprime 2 (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) := h_272.2.2.1.2.1
  have h_cop_2_u2 : Nat.Coprime 2 (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) := h_272.2.2.2.1.2.1
  have h_cop_2_w1 : Nat.Coprime 2 (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) := h_272.2.2.2.2.1.2.1
  have h_cop_2_w2 : Nat.Coprime 2 (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) := h_272.2.2.2.2.2.2.1
  clear h_272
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
  have h_fq := doubled_remainder_four_quadrant_identities_and_perimeter_law_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_2tbar1_eq : tbar_a + (tbar_a - 1) = 2 * tbar_a - 1 := h_fq.1.1.2.1.symm
  have h_2rc1_eq : r_c + (r_c - 1) = 2 * r_c - 1 := h_fq.1.1.2.2.2.symm
  clear h_fq
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_ge : 1 ≤ tbar_a := h_jd.1.1.2.1
  have h_rc_ge : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq1 : Nat.gcd p (q + 1) = Nat.gcd wbar_p sbar_p := h_sh.1.2.2.1.1
  have h_gcd_p1q : Nat.gcd (p - 1) q = Nat.gcd v_q z_q := h_sh.1.2.2.2.2.2.2.1.1
  clear h_sh
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_pq : Nat.gcd p q = Nat.gcd w_p s_p := h_col.1.1.1
  clear h_col
  have h_wa_wbar : w_a + wbar_a = Q₂ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₂))
  have h_wp_wbar : w_p + wbar_p = Q₂ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₂))
  have hQ₃_pos : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have h_sa_sbar : s_a + sbar_a = Q₃ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₃_pos))
  have h_sp_sbar : s_p + sbar_p = Q₃ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₃_pos))
  have hP₂_pos : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have h_vc_wc : w_c + v_c = P₂ := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hP₂_pos))
  have hP₃_pos : 0 < P₃ := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0, zero_mul] at h_det3
    exact Nat.succ_ne_zero _ h_det3.symm)
  have h_zc_sc : s_c + z_c = P₃ := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hP₃_pos))
  have h_268 := shift_vector_sum_duality_and_unshifted_edge_sum_bridge_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_shift_sum_w : (wbar_p + v_q) + 2 * w_p = Q₂ + P₂ := h_268.1.1.1
  have h_shift_sum_s : (sbar_p + z_q) + 2 * s_p = Q₃ + P₃ := h_268.1.1.2
  clear h_268
  have h_wp_vq : w_p + v_q = P₂ := by
    apply Nat.add_left_cancel (n := Q₂)
    calc Q₂ + (w_p + v_q)
        = (w_p + wbar_p) + (w_p + v_q) := by rw [← h_wp_wbar]
      _ = (wbar_p + v_q) + 2 * w_p := by ring
      _ = Q₂ + P₂ := h_shift_sum_w
  have h_sp_zq : s_p + z_q = P₃ := by
    apply Nat.add_left_cancel (n := Q₃)
    calc Q₃ + (s_p + z_q)
        = (s_p + sbar_p) + (s_p + z_q) := by rw [← h_sp_sbar]
      _ = (sbar_p + z_q) + 2 * s_p := by ring
      _ = Q₃ + P₃ := h_shift_sum_s
  have h_2tbar1_p1 : (2 * tbar_a - 1) + 1 = 2 * tbar_a := by
    have h1 : tbar_a - 1 + 1 = tbar_a := Nat.sub_add_cancel h_tbar_ge
    calc (2 * tbar_a - 1) + 1 = tbar_a + (tbar_a - 1 + 1) := by rw [← h_2tbar1_eq]; ring
      _ = 2 * tbar_a := by rw [h1]; ring
  have h_2rc1_p1 : (2 * r_c - 1) + 1 = 2 * r_c := by
    have h1 : r_c - 1 + 1 = r_c := Nat.sub_add_cancel h_rc_ge
    calc (2 * r_c - 1) + 1 = r_c + (r_c - 1 + 1) := by rw [← h_2rc1_eq]; ring
      _ = 2 * r_c := by rw [h1]; ring
  -- 1. Complementary global-remainder collapse and (wbar_p + v_q, sbar_p + z_q) shift bridges
  have h_u1_wbar : (2 * w_a * b + Q₂) + 2 * wbar_p = Q₂ * (2 * t_a + 3) := by
    calc (2 * w_a * b + Q₂) + 2 * wbar_p
        = Q₂ * (2 * t_a + 1) + 2 * (w_p + wbar_p) := by rw [h_2wab_Q]; ring
      _ = Q₂ * (2 * t_a + 3) := by rw [h_wp_wbar]; ring
  have h_u1_sbar : (2 * s_a * b + Q₃) + 2 * sbar_p = Q₃ * (2 * t_a + 3) := by
    calc (2 * s_a * b + Q₃) + 2 * sbar_p
        = Q₃ * (2 * t_a + 1) + 2 * (s_p + sbar_p) := by rw [h_2sab_Q]; ring
      _ = Q₃ * (2 * t_a + 3) := by rw [h_sp_sbar]; ring
  have h_u2_wp : (2 * wbar_a * b + Q₂) + 2 * w_p = Q₂ * (2 * tbar_a + 1) := by
    calc (2 * wbar_a * b + Q₂) + 2 * w_p
        = Q₂ * (2 * tbar_a - 1) + 2 * (w_p + wbar_p) := by rw [h_2wbara_Q]; ring
      _ = Q₂ * ((2 * tbar_a - 1) + 1) + Q₂ := by rw [h_wp_wbar]; ring
      _ = Q₂ * (2 * tbar_a + 1) := by rw [h_2tbar1_p1]; ring
  have h_u2_sp : (2 * sbar_a * b + Q₃) + 2 * s_p = Q₃ * (2 * tbar_a + 1) := by
    calc (2 * sbar_a * b + Q₃) + 2 * s_p
        = Q₃ * (2 * tbar_a - 1) + 2 * (s_p + sbar_p) := by rw [h_2sbara_Q]; ring
      _ = Q₃ * ((2 * tbar_a - 1) + 1) + Q₃ := by rw [h_sp_sbar]; ring
      _ = Q₃ * (2 * tbar_a + 1) := by rw [h_2tbar1_p1]; ring
  have h_w1_vq : (2 * w_c * d + P₂) + 2 * v_q = P₂ * (2 * u_c + 3) := by
    calc (2 * w_c * d + P₂) + 2 * v_q
        = P₂ * (2 * u_c + 1) + 2 * (w_p + v_q) := by rw [h_2wcd_P]; ring
      _ = P₂ * (2 * u_c + 3) := by rw [h_wp_vq]; ring
  have h_w1_zq : (2 * s_c * d + P₃) + 2 * z_q = P₃ * (2 * u_c + 3) := by
    calc (2 * s_c * d + P₃) + 2 * z_q
        = P₃ * (2 * u_c + 1) + 2 * (s_p + z_q) := by rw [h_2scd_P]; ring
      _ = P₃ * (2 * u_c + 3) := by rw [h_sp_zq]; ring
  have h_w2_wp : (2 * v_c * d + P₂) + 2 * w_p = P₂ * (2 * r_c + 1) := by
    calc (2 * v_c * d + P₂) + 2 * w_p
        = P₂ * (2 * r_c - 1) + 2 * (w_p + v_q) := by rw [h_2vcd_P]; ring
      _ = P₂ * ((2 * r_c - 1) + 1) + P₂ := by rw [h_wp_vq]; ring
      _ = P₂ * (2 * r_c + 1) := by rw [h_2rc1_p1]; ring
  have h_w2_sp : (2 * z_c * d + P₃) + 2 * s_p = P₃ * (2 * r_c + 1) := by
    calc (2 * z_c * d + P₃) + 2 * s_p
        = P₃ * (2 * r_c - 1) + 2 * (s_p + z_q) := by rw [h_2zcd_P]; ring
      _ = P₃ * ((2 * r_c - 1) + 1) + P₃ := by rw [h_sp_zq]; ring
      _ = P₃ * (2 * r_c + 1) := by rw [h_2rc1_p1]; ring
  have h_u1_cgr_w : (2 * w_a * b + Q₂) + (wbar_p + v_q) = Q₂ * (2 * t_a + 2) + P₂ := by
    calc (2 * w_a * b + Q₂) + (wbar_p + v_q)
        = (2 * (w_a * b) + (wbar_p + v_q)) + Q₂ := by ring
      _ = (Q₂ * (2 * t_a + 1) + P₂) + Q₂ := by rw [h_2wab_c]
      _ = Q₂ * (2 * t_a + 2) + P₂ := by ring
  have h_u1_cgr_s : (2 * s_a * b + Q₃) + (sbar_p + z_q) = Q₃ * (2 * t_a + 2) + P₃ := by
    calc (2 * s_a * b + Q₃) + (sbar_p + z_q)
        = (2 * (s_a * b) + (sbar_p + z_q)) + Q₃ := by ring
      _ = (Q₃ * (2 * t_a + 1) + P₃) + Q₃ := by rw [h_2sab_c]
      _ = Q₃ * (2 * t_a + 2) + P₃ := by ring
  have h_u2_cgr_w : (2 * wbar_a * b + Q₂) + P₂ = Q₂ * (2 * tbar_a) + (wbar_p + v_q) := by
    calc (2 * wbar_a * b + Q₂) + P₂
        = (2 * (wbar_a * b) + P₂) + Q₂ := by ring
      _ = (Q₂ * (2 * tbar_a - 1) + (wbar_p + v_q)) + Q₂ := by rw [h_2wbara_c]
      _ = Q₂ * ((2 * tbar_a - 1) + 1) + (wbar_p + v_q) := by ring
      _ = Q₂ * (2 * tbar_a) + (wbar_p + v_q) := by rw [h_2tbar1_p1]
  have h_u2_cgr_s : (2 * sbar_a * b + Q₃) + P₃ = Q₃ * (2 * tbar_a) + (sbar_p + z_q) := by
    calc (2 * sbar_a * b + Q₃) + P₃
        = (2 * (sbar_a * b) + P₃) + Q₃ := by ring
      _ = (Q₃ * (2 * tbar_a - 1) + (sbar_p + z_q)) + Q₃ := by rw [h_2sbara_c]
      _ = Q₃ * ((2 * tbar_a - 1) + 1) + (sbar_p + z_q) := by ring
      _ = Q₃ * (2 * tbar_a) + (sbar_p + z_q) := by rw [h_2tbar1_p1]
  have h_w1_cgr_w : (2 * w_c * d + P₂) + (wbar_p + v_q) = Q₂ + P₂ * (2 * u_c + 2) := by
    calc (2 * w_c * d + P₂) + (wbar_p + v_q)
        = (2 * (w_c * d) + (wbar_p + v_q)) + P₂ := by ring
      _ = (Q₂ + P₂ * (2 * u_c + 1)) + P₂ := by rw [h_2wcd_c]
      _ = Q₂ + P₂ * (2 * u_c + 2) := by ring
  have h_w1_cgr_s : (2 * s_c * d + P₃) + (sbar_p + z_q) = Q₃ + P₃ * (2 * u_c + 2) := by
    calc (2 * s_c * d + P₃) + (sbar_p + z_q)
        = (2 * (s_c * d) + (sbar_p + z_q)) + P₃ := by ring
      _ = (Q₃ + P₃ * (2 * u_c + 1)) + P₃ := by rw [h_2scd_c]
      _ = Q₃ + P₃ * (2 * u_c + 2) := by ring
  have h_w2_cgr_w : (2 * v_c * d + P₂) + Q₂ = P₂ * (2 * r_c) + (wbar_p + v_q) := by
    calc (2 * v_c * d + P₂) + Q₂
        = (2 * (v_c * d) + Q₂) + P₂ := by ring
      _ = (P₂ * (2 * r_c - 1) + (wbar_p + v_q)) + P₂ := by rw [h_2vcd_c]
      _ = P₂ * ((2 * r_c - 1) + 1) + (wbar_p + v_q) := by ring
      _ = P₂ * (2 * r_c) + (wbar_p + v_q) := by rw [h_2rc1_p1]
  have h_w2_cgr_s : (2 * z_c * d + P₃) + Q₃ = P₃ * (2 * r_c) + (sbar_p + z_q) := by
    calc (2 * z_c * d + P₃) + Q₃
        = (2 * (z_c * d) + Q₃) + P₃ := by ring
      _ = (P₃ * (2 * r_c - 1) + (sbar_p + z_q)) + P₃ := by rw [h_2zcd_c]
      _ = P₃ * ((2 * r_c - 1) + 1) + (sbar_p + z_q) := by ring
      _ = P₃ * (2 * r_c) + (sbar_p + z_q) := by rw [h_2rc1_p1]
  -- 2. Complete 4×4 table of joint GCDs and unconditional coprimalities
  have h_gcd_Q : ∀ x : ℕ, Nat.gcd (Q₂ * x) (Q₃ * x) = x := by
    intro x
    apply Nat.dvd_antisymm
    · have h1 : (Q₂ * x) * P₃ = (Q₃ * x) * P₂ + x := by
        calc (Q₂ * x) * P₃ = (P₃ * Q₂) * x := by ring
          _ = (Q₃ * P₂ + 1) * x := by rw [h_det3]
          _ = (Q₃ * x) * P₂ + x := by ring
      have hd1 : Nat.gcd (Q₂ * x) (Q₃ * x) ∣ (Q₃ * x) * P₂ :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) P₂
      have hd2 : Nat.gcd (Q₂ * x) (Q₃ * x) ∣ (Q₂ * x) * P₃ :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) P₃
      exact (Nat.dvd_add_right hd1).mp (h1 ▸ hd2)
    · exact Nat.dvd_gcd (dvd_mul_left x Q₂) (dvd_mul_left x Q₃)
  have h_gcd_P : ∀ y : ℕ, Nat.gcd (P₂ * y) (P₃ * y) = y := by
    intro y
    apply Nat.dvd_antisymm
    · have h1 : (P₃ * y) * Q₂ = (P₂ * y) * Q₃ + y := by
        calc (P₃ * y) * Q₂ = (P₃ * Q₂) * y := by ring
          _ = (Q₃ * P₂ + 1) * y := by rw [h_det3]
          _ = (P₂ * y) * Q₃ + y := by ring
      have hd1 : Nat.gcd (P₂ * y) (P₃ * y) ∣ (P₂ * y) * Q₃ :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) Q₃
      have hd2 : Nat.gcd (P₂ * y) (P₃ * y) ∣ (P₃ * y) * Q₂ :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) Q₂
      exact (Nat.dvd_add_right hd1).mp (h1 ▸ hd2)
    · exact Nat.dvd_gcd (dvd_mul_left y P₂) (dvd_mul_left y P₃)
  have h_shift_pos : ∀ A B w s : ℕ,
      Nat.gcd (Nat.gcd (A + 2 * w) (B + 2 * s)) (Nat.gcd w s) =
      Nat.gcd (Nat.gcd A B) (Nat.gcd w s) := by
    intro A B w s
    apply Nat.dvd_antisymm
    · have hgAw : Nat.gcd (Nat.gcd (A + 2 * w) (B + 2 * s)) (Nat.gcd w s) ∣ A + 2 * w :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hgBs : Nat.gcd (Nat.gcd (A + 2 * w) (B + 2 * s)) (Nat.gcd w s) ∣ B + 2 * s :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hgw : Nat.gcd (Nat.gcd (A + 2 * w) (B + 2 * s)) (Nat.gcd w s) ∣ w :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left w s)
      have hgs : Nat.gcd (Nat.gcd (A + 2 * w) (B + 2 * s)) (Nat.gcd w s) ∣ s :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right w s)
      have hgA : Nat.gcd (Nat.gcd (A + 2 * w) (B + 2 * s)) (Nat.gcd w s) ∣ A :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_right hgw 2)).mp hgAw
      have hgB : Nat.gcd (Nat.gcd (A + 2 * w) (B + 2 * s)) (Nat.gcd w s) ∣ B :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_right hgs 2)).mp hgBs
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
        (Nat.dvd_gcd (dvd_add hgA (dvd_mul_of_dvd_right hgw 2))
          (dvd_add hgB (dvd_mul_of_dvd_right hgs 2)))
        (Nat.gcd_dvd_right _ _)
  have h_gcd_u1_wp : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd w_p s_p) =
      Nat.gcd (2 * t_a + 1) (Nat.gcd p q) := by
    rw [h_2wab_Q, h_2sab_Q, h_shift_pos, h_gcd_Q, ← h_gcd_pq]
  have h_gcd_u1_wbar : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (2 * t_a + 3) (Nat.gcd p (q + 1)) := by
    rw [← h_shift_pos (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) wbar_p sbar_p,
        h_u1_wbar, h_u1_sbar, h_gcd_Q, ← h_gcd_pq1]
  have h_gcd_u2_wp : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd w_p s_p) =
      Nat.gcd (2 * tbar_a + 1) (Nat.gcd p q) := by
    rw [← h_shift_pos (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) w_p s_p,
        h_u2_wp, h_u2_sp, h_gcd_Q, ← h_gcd_pq]
  have h_gcd_u2_wbar : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (2 * tbar_a - 1) (Nat.gcd p (q + 1)) := by
    rw [h_2wbara_Q, h_2sbara_Q, h_shift_pos, h_gcd_Q, ← h_gcd_pq1]
  have h_gcd_w1_wp : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd w_p s_p) =
      Nat.gcd (2 * u_c + 1) (Nat.gcd p q) := by
    rw [h_2wcd_P, h_2scd_P, h_shift_pos, h_gcd_P, ← h_gcd_pq]
  have h_gcd_w1_vq : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd v_q z_q) =
      Nat.gcd (2 * u_c + 3) (Nat.gcd (p - 1) q) := by
    rw [← h_shift_pos (2 * w_c * d + P₂) (2 * s_c * d + P₃) v_q z_q,
        h_w1_vq, h_w1_zq, h_gcd_P, ← h_gcd_p1q]
  have h_gcd_w2_wp : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd w_p s_p) =
      Nat.gcd (2 * r_c + 1) (Nat.gcd p q) := by
    rw [← h_shift_pos (2 * v_c * d + P₂) (2 * z_c * d + P₃) w_p s_p,
        h_w2_wp, h_w2_sp, h_gcd_P, ← h_gcd_pq]
  have h_gcd_w2_vq : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd v_q z_q) =
      Nat.gcd (2 * r_c - 1) (Nat.gcd (p - 1) q) := by
    rw [h_2vcd_P, h_2zcd_P, h_shift_pos, h_gcd_P, ← h_gcd_p1q]
  have h_cop_u1_vq : Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd v_q z_q) := by
    have h_u1_2vq_w : (2 * w_a * b + Q₂) + 2 * v_q = Q₂ * (2 * t_a + 1) + 2 * P₂ := by
      calc (2 * w_a * b + Q₂) + 2 * v_q
          = Q₂ * (2 * t_a + 1) + 2 * (w_p + v_q) := by rw [h_2wab_Q]; ring
        _ = Q₂ * (2 * t_a + 1) + 2 * P₂ := by rw [h_wp_vq]
    have h_u1_2vq_s : (2 * s_a * b + Q₃) + 2 * z_q = Q₃ * (2 * t_a + 1) + 2 * P₃ := by
      calc (2 * s_a * b + Q₃) + 2 * z_q
          = Q₃ * (2 * t_a + 1) + 2 * (s_p + z_q) := by rw [h_2sab_Q]; ring
        _ = Q₃ * (2 * t_a + 1) + 2 * P₃ := by rw [h_sp_zq]
    have h_id : (2 * w_a * b + Q₂) * Q₃ + 2 * v_q * Q₃ + 2 = (2 * s_a * b + Q₃) * Q₂ + 2 * z_q * Q₂ := by
      calc (2 * w_a * b + Q₂) * Q₃ + 2 * v_q * Q₃ + 2
          = ((2 * w_a * b + Q₂) + 2 * v_q) * Q₃ + 2 := by ring
        _ = (Q₂ * (2 * t_a + 1) + 2 * P₂) * Q₃ + 2 := by rw [h_u1_2vq_w]
        _ = Q₂ * Q₃ * (2 * t_a + 1) + 2 * (Q₃ * P₂ + 1) := by ring
        _ = Q₂ * Q₃ * (2 * t_a + 1) + 2 * (P₃ * Q₂) := by rw [← h_det3]
        _ = (Q₃ * (2 * t_a + 1) + 2 * P₃) * Q₂ := by ring
        _ = ((2 * s_a * b + Q₃) + 2 * z_q) * Q₂ := by rw [← h_u1_2vq_s]
        _ = (2 * s_a * b + Q₃) * Q₂ + 2 * z_q * Q₂ := by ring
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h_cop2 : Nat.Coprime 2 (Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd v_q z_q)) :=
      h_cop_2_u1.of_dvd_right (Nat.gcd_dvd_left _ _)
    have hd1 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd v_q z_q) ∣
        (2 * w_a * b + Q₂) * Q₃ + 2 * v_q * Q₃ := by
      rw [show 2 * v_q * Q₃ = v_q * (2 * Q₃) by ring]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) Q₃)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) (2 * Q₃))
    have hd2 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd v_q z_q) ∣
        (2 * w_a * b + Q₂) * Q₃ + 2 * v_q * Q₃ + 2 := by
      rw [h_id, show 2 * z_q * Q₂ = z_q * (2 * Q₂) by ring]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) Q₂)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) (2 * Q₂))
    have hd_2 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd v_q z_q) ∣ 2 * 1 := by
      rw [mul_one]
      exact (Nat.dvd_add_right hd1).mp hd2
    exact h_cop2.symm.dvd_of_dvd_mul_left hd_2
  have h_cop_u2_vq : Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd v_q z_q) := by
    have h_u2_2vq_w : (2 * wbar_a * b + Q₂) + 2 * P₂ = Q₂ * (2 * tbar_a + 1) + 2 * v_q := by
      calc (2 * wbar_a * b + Q₂) + 2 * P₂
          = (2 * wbar_a * b + Q₂) + 2 * (w_p + v_q) := by rw [← h_wp_vq]
        _ = ((2 * wbar_a * b + Q₂) + 2 * w_p) + 2 * v_q := by ring
        _ = Q₂ * (2 * tbar_a + 1) + 2 * v_q := by rw [h_u2_wp]
    have h_u2_2vq_s : (2 * sbar_a * b + Q₃) + 2 * P₃ = Q₃ * (2 * tbar_a + 1) + 2 * z_q := by
      calc (2 * sbar_a * b + Q₃) + 2 * P₃
          = (2 * sbar_a * b + Q₃) + 2 * (s_p + z_q) := by rw [← h_sp_zq]
        _ = ((2 * sbar_a * b + Q₃) + 2 * s_p) + 2 * z_q := by ring
        _ = Q₃ * (2 * tbar_a + 1) + 2 * z_q := by rw [h_u2_sp]
    have h_id : (2 * sbar_a * b + Q₃) * Q₂ + 2 * v_q * Q₃ + 2 = (2 * wbar_a * b + Q₂) * Q₃ + 2 * z_q * Q₂ := by
      apply Nat.add_left_cancel (n := 2 * Q₃ * P₂)
      calc 2 * Q₃ * P₂ + ((2 * sbar_a * b + Q₃) * Q₂ + 2 * v_q * Q₃ + 2)
          = (2 * sbar_a * b + Q₃) * Q₂ + 2 * (Q₃ * P₂ + 1) + 2 * v_q * Q₃ := by ring
        _ = (2 * sbar_a * b + Q₃) * Q₂ + 2 * (P₃ * Q₂) + 2 * v_q * Q₃ := by rw [← h_det3]
        _ = ((2 * sbar_a * b + Q₃) + 2 * P₃) * Q₂ + 2 * v_q * Q₃ := by ring
        _ = (Q₃ * (2 * tbar_a + 1) + 2 * z_q) * Q₂ + 2 * v_q * Q₃ := by rw [h_u2_2vq_s]
        _ = (Q₂ * (2 * tbar_a + 1) + 2 * v_q) * Q₃ + 2 * z_q * Q₂ := by ring
        _ = ((2 * wbar_a * b + Q₂) + 2 * P₂) * Q₃ + 2 * z_q * Q₂ := by rw [← h_u2_2vq_w]
        _ = 2 * Q₃ * P₂ + ((2 * wbar_a * b + Q₂) * Q₃ + 2 * z_q * Q₂) := by ring
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h_cop2 : Nat.Coprime 2 (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd v_q z_q)) :=
      h_cop_2_u2.of_dvd_right (Nat.gcd_dvd_left _ _)
    have hd1 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd v_q z_q) ∣
        (2 * sbar_a * b + Q₃) * Q₂ + 2 * v_q * Q₃ := by
      rw [show 2 * v_q * Q₃ = v_q * (2 * Q₃) by ring]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) Q₂)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) (2 * Q₃))
    have hd2 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd v_q z_q) ∣
        (2 * sbar_a * b + Q₃) * Q₂ + 2 * v_q * Q₃ + 2 := by
      rw [h_id, show 2 * z_q * Q₂ = z_q * (2 * Q₂) by ring]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) Q₃)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) (2 * Q₂))
    have hd_2 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd v_q z_q) ∣ 2 * 1 := by
      rw [mul_one]
      exact (Nat.dvd_add_right hd1).mp hd2
    exact h_cop2.symm.dvd_of_dvd_mul_left hd_2
  have h_cop_w1_wbar : Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd wbar_p sbar_p) := by
    have h_w1_2wbar_w : (2 * w_c * d + P₂) + 2 * wbar_p = 2 * Q₂ + P₂ * (2 * u_c + 1) := by
      calc (2 * w_c * d + P₂) + 2 * wbar_p
          = 2 * (w_p + wbar_p) + P₂ * (2 * u_c + 1) := by rw [h_2wcd_P]; ring
        _ = 2 * Q₂ + P₂ * (2 * u_c + 1) := by rw [h_wp_wbar]
    have h_w1_2wbar_s : (2 * s_c * d + P₃) + 2 * sbar_p = 2 * Q₃ + P₃ * (2 * u_c + 1) := by
      calc (2 * s_c * d + P₃) + 2 * sbar_p
          = 2 * (s_p + sbar_p) + P₃ * (2 * u_c + 1) := by rw [h_2scd_P]; ring
        _ = 2 * Q₃ + P₃ * (2 * u_c + 1) := by rw [h_sp_sbar]
    have h_id : (2 * s_c * d + P₃) * P₂ + 2 * sbar_p * P₂ + 2 = (2 * w_c * d + P₂) * P₃ + 2 * wbar_p * P₃ := by
      calc (2 * s_c * d + P₃) * P₂ + 2 * sbar_p * P₂ + 2
          = ((2 * s_c * d + P₃) + 2 * sbar_p) * P₂ + 2 := by ring
        _ = (2 * Q₃ + P₃ * (2 * u_c + 1)) * P₂ + 2 := by rw [h_w1_2wbar_s]
        _ = 2 * (Q₃ * P₂ + 1) + P₂ * P₃ * (2 * u_c + 1) := by ring
        _ = 2 * (P₃ * Q₂) + P₂ * P₃ * (2 * u_c + 1) := by rw [← h_det3]
        _ = (2 * Q₂ + P₂ * (2 * u_c + 1)) * P₃ := by ring
        _ = ((2 * w_c * d + P₂) + 2 * wbar_p) * P₃ := by rw [← h_w1_2wbar_w]
        _ = (2 * w_c * d + P₂) * P₃ + 2 * wbar_p * P₃ := by ring
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h_cop2 : Nat.Coprime 2 (Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd wbar_p sbar_p)) :=
      h_cop_2_w1.of_dvd_right (Nat.gcd_dvd_left _ _)
    have hd1 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd wbar_p sbar_p) ∣
        (2 * s_c * d + P₃) * P₂ + 2 * sbar_p * P₂ := by
      rw [show 2 * sbar_p * P₂ = sbar_p * (2 * P₂) by ring]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) P₂)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) (2 * P₂))
    have hd2 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd wbar_p sbar_p) ∣
        (2 * s_c * d + P₃) * P₂ + 2 * sbar_p * P₂ + 2 := by
      rw [h_id, show 2 * wbar_p * P₃ = wbar_p * (2 * P₃) by ring]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) P₃)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) (2 * P₃))
    have hd_2 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd wbar_p sbar_p) ∣ 2 * 1 := by
      rw [mul_one]
      exact (Nat.dvd_add_right hd1).mp hd2
    exact h_cop2.symm.dvd_of_dvd_mul_left hd_2
  have h_cop_w2_wbar : Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd wbar_p sbar_p) := by
    have h_w2_2wbar_w : (2 * v_c * d + P₂) + 2 * Q₂ = 2 * wbar_p + P₂ * (2 * r_c + 1) := by
      calc (2 * v_c * d + P₂) + 2 * Q₂
          = (2 * v_c * d + P₂) + 2 * (w_p + wbar_p) := by rw [← h_wp_wbar]
        _ = 2 * wbar_p + ((2 * v_c * d + P₂) + 2 * w_p) := by ring
        _ = 2 * wbar_p + P₂ * (2 * r_c + 1) := by rw [h_w2_wp]
    have h_w2_2wbar_s : (2 * z_c * d + P₃) + 2 * Q₃ = 2 * sbar_p + P₃ * (2 * r_c + 1) := by
      calc (2 * z_c * d + P₃) + 2 * Q₃
          = (2 * z_c * d + P₃) + 2 * (s_p + sbar_p) := by rw [← h_sp_sbar]
        _ = 2 * sbar_p + ((2 * z_c * d + P₃) + 2 * s_p) := by ring
        _ = 2 * sbar_p + P₃ * (2 * r_c + 1) := by rw [h_w2_sp]
    have h_id : (2 * z_c * d + P₃) * P₂ + 2 * wbar_p * P₃ = (2 * v_c * d + P₂) * P₃ + 2 * sbar_p * P₂ + 2 := by
      apply Nat.add_left_cancel (n := 2 * Q₃ * P₂)
      calc 2 * Q₃ * P₂ + ((2 * z_c * d + P₃) * P₂ + 2 * wbar_p * P₃)
          = ((2 * z_c * d + P₃) + 2 * Q₃) * P₂ + 2 * wbar_p * P₃ := by ring
        _ = (2 * sbar_p + P₃ * (2 * r_c + 1)) * P₂ + 2 * wbar_p * P₃ := by rw [h_w2_2wbar_s]
        _ = (2 * wbar_p + P₂ * (2 * r_c + 1)) * P₃ + 2 * sbar_p * P₂ := by ring
        _ = ((2 * v_c * d + P₂) + 2 * Q₂) * P₃ + 2 * sbar_p * P₂ := by rw [← h_w2_2wbar_w]
        _ = 2 * (P₃ * Q₂) + (2 * v_c * d + P₂) * P₃ + 2 * sbar_p * P₂ := by ring
        _ = 2 * (Q₃ * P₂ + 1) + (2 * v_c * d + P₂) * P₃ + 2 * sbar_p * P₂ := by rw [h_det3]
        _ = 2 * Q₃ * P₂ + ((2 * v_c * d + P₂) * P₃ + 2 * sbar_p * P₂ + 2) := by ring
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have h_cop2 : Nat.Coprime 2 (Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd wbar_p sbar_p)) :=
      h_cop_2_w2.of_dvd_right (Nat.gcd_dvd_left _ _)
    have hd1 : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd wbar_p sbar_p) ∣
        (2 * v_c * d + P₂) * P₃ + 2 * sbar_p * P₂ := by
      rw [show 2 * sbar_p * P₂ = sbar_p * (2 * P₂) by ring]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) P₃)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) (2 * P₂))
    have hd2 : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd wbar_p sbar_p) ∣
        (2 * v_c * d + P₂) * P₃ + 2 * sbar_p * P₂ + 2 := by
      rw [← h_id, show 2 * wbar_p * P₃ = wbar_p * (2 * P₃) by ring]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) P₂)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) (2 * P₃))
    have hd_2 : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd wbar_p sbar_p) ∣ 2 * 1 := by
      rw [mul_one]
      exact (Nat.dvd_add_right hd1).mp hd2
    exact h_cop2.symm.dvd_of_dvd_mul_left hd_2
  have h_cop_u1_cgr : Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
      (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    have h_id : (2 * w_a * b + Q₂) * Q₃ + (wbar_p + v_q) * Q₃ + 1 =
        (2 * s_a * b + Q₃) * Q₂ + (sbar_p + z_q) * Q₂ := by
      calc (2 * w_a * b + Q₂) * Q₃ + (wbar_p + v_q) * Q₃ + 1
          = ((2 * w_a * b + Q₂) + (wbar_p + v_q)) * Q₃ + 1 := by ring
        _ = (Q₂ * (2 * t_a + 2) + P₂) * Q₃ + 1 := by rw [h_u1_cgr_w]
        _ = Q₂ * Q₃ * (2 * t_a + 2) + (Q₃ * P₂ + 1) := by ring
        _ = Q₂ * Q₃ * (2 * t_a + 2) + P₃ * Q₂ := by rw [← h_det3]
        _ = (Q₃ * (2 * t_a + 2) + P₃) * Q₂ := by ring
        _ = ((2 * s_a * b + Q₃) + (sbar_p + z_q)) * Q₂ := by rw [← h_u1_cgr_s]
        _ = (2 * s_a * b + Q₃) * Q₂ + (sbar_p + z_q) * Q₂ := by ring
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hd1 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        (2 * w_a * b + Q₂) * Q₃ + (wbar_p + v_q) * Q₃ :=
      dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) Q₃)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) Q₃)
    have hd2 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        (2 * w_a * b + Q₂) * Q₃ + (wbar_p + v_q) * Q₃ + 1 := by
      rw [h_id]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) Q₂)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) Q₂)
    exact (Nat.dvd_add_right hd1).mp hd2
  have h_cop_u2_cgr : Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
      (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    have h_id : (2 * sbar_a * b + Q₃) * Q₂ + (wbar_p + v_q) * Q₃ + 1 =
        (2 * wbar_a * b + Q₂) * Q₃ + (sbar_p + z_q) * Q₂ := by
      apply Nat.add_left_cancel (n := Q₃ * P₂)
      calc Q₃ * P₂ + ((2 * sbar_a * b + Q₃) * Q₂ + (wbar_p + v_q) * Q₃ + 1)
          = (2 * sbar_a * b + Q₃) * Q₂ + (Q₃ * P₂ + 1) + (wbar_p + v_q) * Q₃ := by ring
        _ = (2 * sbar_a * b + Q₃) * Q₂ + P₃ * Q₂ + (wbar_p + v_q) * Q₃ := by rw [← h_det3]
        _ = ((2 * sbar_a * b + Q₃) + P₃) * Q₂ + (wbar_p + v_q) * Q₃ := by ring
        _ = (Q₃ * (2 * tbar_a) + (sbar_p + z_q)) * Q₂ + (wbar_p + v_q) * Q₃ := by rw [h_u2_cgr_s]
        _ = (Q₂ * (2 * tbar_a) + (wbar_p + v_q)) * Q₃ + (sbar_p + z_q) * Q₂ := by ring
        _ = ((2 * wbar_a * b + Q₂) + P₂) * Q₃ + (sbar_p + z_q) * Q₂ := by rw [← h_u2_cgr_w]
        _ = Q₃ * P₂ + ((2 * wbar_a * b + Q₂) * Q₃ + (sbar_p + z_q) * Q₂) := by ring
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hd1 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        (2 * sbar_a * b + Q₃) * Q₂ + (wbar_p + v_q) * Q₃ :=
      dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) Q₂)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) Q₃)
    have hd2 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        (2 * sbar_a * b + Q₃) * Q₂ + (wbar_p + v_q) * Q₃ + 1 := by
      rw [h_id]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) Q₃)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) Q₂)
    exact (Nat.dvd_add_right hd1).mp hd2
  have h_cop_w1_cgr : Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
      (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    have h_id : (2 * s_c * d + P₃) * P₂ + (sbar_p + z_q) * P₂ + 1 =
        (2 * w_c * d + P₂) * P₃ + (wbar_p + v_q) * P₃ := by
      calc (2 * s_c * d + P₃) * P₂ + (sbar_p + z_q) * P₂ + 1
          = ((2 * s_c * d + P₃) + (sbar_p + z_q)) * P₂ + 1 := by ring
        _ = (Q₃ + P₃ * (2 * u_c + 2)) * P₂ + 1 := by rw [h_w1_cgr_s]
        _ = (Q₃ * P₂ + 1) + P₂ * P₃ * (2 * u_c + 2) := by ring
        _ = P₃ * Q₂ + P₂ * P₃ * (2 * u_c + 2) := by rw [← h_det3]
        _ = (Q₂ + P₂ * (2 * u_c + 2)) * P₃ := by ring
        _ = ((2 * w_c * d + P₂) + (wbar_p + v_q)) * P₃ := by rw [← h_w1_cgr_w]
        _ = (2 * w_c * d + P₂) * P₃ + (wbar_p + v_q) * P₃ := by ring
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hd1 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        (2 * s_c * d + P₃) * P₂ + (sbar_p + z_q) * P₂ :=
      dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) P₂)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) P₂)
    have hd2 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        (2 * s_c * d + P₃) * P₂ + (sbar_p + z_q) * P₂ + 1 := by
      rw [h_id]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) P₃)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) P₃)
    exact (Nat.dvd_add_right hd1).mp hd2
  have h_cop_w2_cgr : Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
      (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) := by
    have h_id : (2 * v_c * d + P₂) * P₃ + (sbar_p + z_q) * P₂ + 1 =
        (2 * z_c * d + P₃) * P₂ + (wbar_p + v_q) * P₃ := by
      apply Nat.add_left_cancel (n := Q₃ * P₂)
      calc Q₃ * P₂ + ((2 * v_c * d + P₂) * P₃ + (sbar_p + z_q) * P₂ + 1)
          = (2 * v_c * d + P₂) * P₃ + (Q₃ * P₂ + 1) + (sbar_p + z_q) * P₂ := by ring
        _ = (2 * v_c * d + P₂) * P₃ + P₃ * Q₂ + (sbar_p + z_q) * P₂ := by rw [← h_det3]
        _ = ((2 * v_c * d + P₂) + Q₂) * P₃ + (sbar_p + z_q) * P₂ := by ring
        _ = (P₂ * (2 * r_c) + (wbar_p + v_q)) * P₃ + (sbar_p + z_q) * P₂ := by rw [h_w2_cgr_w]
        _ = (P₃ * (2 * r_c) + (sbar_p + z_q)) * P₂ + (wbar_p + v_q) * P₃ := by ring
        _ = ((2 * z_c * d + P₃) + Q₃) * P₂ + (wbar_p + v_q) * P₃ := by rw [← h_w2_cgr_s]
        _ = Q₃ * P₂ + ((2 * z_c * d + P₃) * P₂ + (wbar_p + v_q) * P₃) := by ring
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (Nat.one_dvd _)
    have hd1 : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        (2 * v_c * d + P₂) * P₃ + (sbar_p + z_q) * P₂ :=
      dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) P₃)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) P₂)
    have hd2 : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd (wbar_p + v_q) (sbar_p + z_q)) ∣
        (2 * v_c * d + P₂) * P₃ + (sbar_p + z_q) * P₂ + 1 := by
      rw [h_id]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) P₂)
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) P₃)
    exact (Nat.dvd_add_right hd1).mp hd2
  -- 3. Opposite-pair convergent sums, cross-determinants, and joint GCD divisibility bounds
  have h_u1u2_w : (2 * w_a * b + Q₂) + (2 * wbar_a * b + Q₂) = 2 * (b + 1) * Q₂ := by
    calc (2 * w_a * b + Q₂) + (2 * wbar_a * b + Q₂)
        = 2 * (w_a + wbar_a) * b + 2 * Q₂ := by ring
      _ = 2 * (b + 1) * Q₂ := by rw [h_wa_wbar]; ring
  have h_u1u2_s : (2 * s_a * b + Q₃) + (2 * sbar_a * b + Q₃) = 2 * (b + 1) * Q₃ := by
    calc (2 * s_a * b + Q₃) + (2 * sbar_a * b + Q₃)
        = 2 * (s_a + sbar_a) * b + 2 * Q₃ := by ring
      _ = 2 * (b + 1) * Q₃ := by rw [h_sa_sbar]; ring
  have h_w1w2_w : (2 * w_c * d + P₂) + (2 * v_c * d + P₂) = 2 * (d + 1) * P₂ := by
    calc (2 * w_c * d + P₂) + (2 * v_c * d + P₂)
        = 2 * (w_c + v_c) * d + 2 * P₂ := by ring
      _ = 2 * (d + 1) * P₂ := by rw [h_vc_wc]; ring
  have h_w1w2_s : (2 * s_c * d + P₃) + (2 * z_c * d + P₃) = 2 * (d + 1) * P₃ := by
    calc (2 * s_c * d + P₃) + (2 * z_c * d + P₃)
        = 2 * (s_c + z_c) * d + 2 * P₃ := by ring
      _ = 2 * (d + 1) * P₃ := by rw [h_zc_sc]; ring
  have h_det_u2_u1 : (2 * wbar_a * b + Q₂) * (2 * s_a * b + Q₃) =
      (2 * sbar_a * b + Q₃) * (2 * w_a * b + Q₂) + 4 * (b + 1) * p := by
    apply Nat.add_left_cancel (n := (2 * w_a * b + Q₂) * (2 * s_a * b + Q₃))
    calc (2 * w_a * b + Q₂) * (2 * s_a * b + Q₃) + (2 * wbar_a * b + Q₂) * (2 * s_a * b + Q₃)
        = ((2 * w_a * b + Q₂) + (2 * wbar_a * b + Q₂)) * (2 * s_a * b + Q₃) := by ring
      _ = (2 * (b + 1) * Q₂) * (2 * s_a * b + Q₃) := by rw [h_u1u2_w]
      _ = 2 * (b + 1) * ((2 * s_a * b + Q₃) * Q₂) := by ring
      _ = 2 * (b + 1) * ((2 * w_a * b + Q₂) * Q₃ + 2 * p) := by rw [h_u1_Q]
      _ = (2 * (b + 1) * Q₃) * (2 * w_a * b + Q₂) + 4 * (b + 1) * p := by ring
      _ = ((2 * s_a * b + Q₃) + (2 * sbar_a * b + Q₃)) * (2 * w_a * b + Q₂) + 4 * (b + 1) * p := by
          rw [← h_u1u2_s]
      _ = (2 * w_a * b + Q₂) * (2 * s_a * b + Q₃) +
          ((2 * sbar_a * b + Q₃) * (2 * w_a * b + Q₂) + 4 * (b + 1) * p) := by ring
  have h_det_w2_w1 : (2 * v_c * d + P₂) * (2 * s_c * d + P₃) =
      (2 * z_c * d + P₃) * (2 * w_c * d + P₂) + 4 * (d + 1) * q := by
    apply Nat.add_left_cancel (n := (2 * w_c * d + P₂) * (2 * s_c * d + P₃))
    calc (2 * w_c * d + P₂) * (2 * s_c * d + P₃) + (2 * v_c * d + P₂) * (2 * s_c * d + P₃)
        = ((2 * w_c * d + P₂) + (2 * v_c * d + P₂)) * (2 * s_c * d + P₃) := by ring
      _ = (2 * (d + 1) * P₂) * (2 * s_c * d + P₃) := by rw [h_w1w2_w]
      _ = 2 * (d + 1) * ((2 * s_c * d + P₃) * P₂) := by ring
      _ = 2 * (d + 1) * ((2 * w_c * d + P₂) * P₃ + 2 * q) := by rw [h_w1_P]
      _ = (2 * (d + 1) * P₃) * (2 * w_c * d + P₂) + 4 * (d + 1) * q := by ring
      _ = ((2 * s_c * d + P₃) + (2 * z_c * d + P₃)) * (2 * w_c * d + P₂) + 4 * (d + 1) * q := by
          rw [← h_w1w2_s]
      _ = (2 * w_c * d + P₂) * (2 * s_c * d + P₃) +
          ((2 * z_c * d + P₃) * (2 * w_c * d + P₂) + 4 * (d + 1) * q) := by ring
  have h_dvd_u1_u2 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
      (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) ∣ Nat.gcd (b + 1) (2 * q_a + 1) := by
    have h_cop2 : Nat.Coprime 2 (Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
        (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))) :=
      h_cop_2_u1.of_dvd_right (Nat.gcd_dvd_left _ _)
    have hd_w : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
        (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) ∣ Q₂ * (2 * (b + 1)) := by
      rw [show Q₂ * (2 * (b + 1)) = 2 * (b + 1) * Q₂ by ring, ← h_u1u2_w]
      exact dvd_add
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hd_s : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
        (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) ∣ Q₃ * (2 * (b + 1)) := by
      rw [show Q₃ * (2 * (b + 1)) = 2 * (b + 1) * Q₃ by ring, ← h_u1u2_s]
      exact dvd_add
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have hd_2b1 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
        (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) ∣ 2 * (b + 1) := by
      rw [← h_gcd_Q (2 * (b + 1))]
      exact Nat.dvd_gcd hd_w hd_s
    have hd_b1 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
        (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) ∣ b + 1 :=
      h_cop2.symm.dvd_of_dvd_mul_left hd_2b1
    have h_id_qa : (2 * s_a * b + Q₃) * P₂ + (2 * q_a + 1) =
        (2 * w_a * b + Q₂) * P₃ + (b + 1) * (2 * q_a) := by
      calc (2 * s_a * b + Q₃) * P₂ + (2 * q_a + 1)
          = ((2 * s_a * b + Q₃) * P₂ + 1) + 2 * q_a := by ring
        _ = ((2 * w_a * b + Q₂) * P₃ + 2 * b * q_a) + 2 * q_a := by rw [h_u1_P]
        _ = (2 * w_a * b + Q₂) * P₃ + (b + 1) * (2 * q_a) := by ring
    have hd_qa1 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
        (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) ∣ (2 * s_a * b + Q₃) * P₂ :=
      dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) P₂
    have hd_qa2 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
        (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) ∣ (2 * s_a * b + Q₃) * P₂ + (2 * q_a + 1) := by
      rw [h_id_qa]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) P₃)
        (dvd_mul_of_dvd_left hd_b1 (2 * q_a))
    exact Nat.dvd_gcd hd_b1 ((Nat.dvd_add_right hd_qa1).mp hd_qa2)
  have h_dvd_w1_w2 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∣ Nat.gcd (d + 1) (2 * k_c + 1) := by
    have h_cop2 : Nat.Coprime 2 (Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
        (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))) :=
      h_cop_2_w1.of_dvd_right (Nat.gcd_dvd_left _ _)
    have hd_w : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
        (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∣ P₂ * (2 * (d + 1)) := by
      rw [show P₂ * (2 * (d + 1)) = 2 * (d + 1) * P₂ by ring, ← h_w1w2_w]
      exact dvd_add
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hd_s : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
        (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∣ P₃ * (2 * (d + 1)) := by
      rw [show P₃ * (2 * (d + 1)) = 2 * (d + 1) * P₃ by ring, ← h_w1w2_s]
      exact dvd_add
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have hd_2d1 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
        (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∣ 2 * (d + 1) := by
      rw [← h_gcd_P (2 * (d + 1))]
      exact Nat.dvd_gcd hd_w hd_s
    have hd_d1 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
        (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∣ d + 1 :=
      h_cop2.symm.dvd_of_dvd_mul_left hd_2d1
    have h_id_kc : (2 * v_c * d + P₂) * Q₃ + (2 * k_c + 1) =
        (2 * z_c * d + P₃) * Q₂ + (d + 1) * (2 * k_c) := by
      calc (2 * v_c * d + P₂) * Q₃ + (2 * k_c + 1)
          = ((2 * v_c * d + P₂) * Q₃ + 1) + 2 * k_c := by ring
        _ = ((2 * z_c * d + P₃) * Q₂ + 2 * d * k_c) + 2 * k_c := by rw [h_w2_Q]
        _ = (2 * z_c * d + P₃) * Q₂ + (d + 1) * (2 * k_c) := by ring
    have hd_kc1 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
        (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∣ (2 * v_c * d + P₂) * Q₃ :=
      dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) Q₃
    have hd_kc2 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
        (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∣ (2 * v_c * d + P₂) * Q₃ + (2 * k_c + 1) := by
      rw [h_id_kc]
      exact dvd_add
        (dvd_mul_of_dvd_left (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) Q₂)
        (dvd_mul_of_dvd_left hd_d1 (2 * k_c))
    exact Nat.dvd_gcd hd_d1 ((Nat.dvd_add_right hd_kc1).mp hd_kc2)
  exact ⟨⟨⟨⟨h_u1_wbar, h_u1_sbar⟩, ⟨h_u2_wp, h_u2_sp⟩, ⟨h_w1_vq, h_w1_zq⟩, ⟨h_w2_wp, h_w2_sp⟩⟩,
          ⟨⟨h_u1_cgr_w, h_u1_cgr_s⟩, ⟨h_u2_cgr_w, h_u2_cgr_s⟩,
           ⟨h_w1_cgr_w, h_w1_cgr_s⟩, ⟨h_w2_cgr_w, h_w2_cgr_s⟩⟩⟩,
         ⟨⟨⟨h_gcd_u1_wp, h_gcd_u1_wbar, h_gcd_u2_wp, h_gcd_u2_wbar⟩,
           ⟨h_gcd_w1_wp, h_gcd_w1_vq, h_gcd_w2_wp, h_gcd_w2_vq⟩⟩,
          ⟨⟨h_cop_u1_vq, h_cop_u2_vq, h_cop_w1_wbar, h_cop_w2_wbar⟩,
           ⟨h_cop_u1_cgr, h_cop_u2_cgr, h_cop_w1_cgr, h_cop_w2_cgr⟩⟩⟩,
         ⟨⟨⟨h_u1u2_w, h_u1u2_s⟩, ⟨h_w1w2_w, h_w1w2_s⟩⟩,
          ⟨h_det_u2_u1, h_det_w2_w1⟩,
          ⟨h_dvd_u1_u2, h_dvd_w1_w2⟩⟩⟩

/-- **Doubled-Cofactor Convergent-Shift Cross-Domain Determinants and Diagonal Sums Theorem**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Cross-Domain Diagonal Sums and Shifted Lattice Decompositions**:
   - `U₁ + W₁ = R₁'' + 4 * (w_p, s_p)` and `U₁ + W₁ + 2 * (wbar_p + v_q, sbar_p + z_q) = L(2 * t_a + 3, 2 * u_c + 3)`,
   - `U₂ + W₂ = R₂'' + 2 * (wbar_p + v_q, sbar_p + z_q)` and `U₂ + W₂ + 4 * (w_p, s_p) = L(2 * tbar_a + 1, 2 * r_c + 1)`,
   - `U₁ + U₂ + W₁ + W₂ = 2 * L(b + 1, d + 1)`.
2. **Quotient-Product Cross-Domain Cross-Determinants of `(U₁, W₁), (U₂, W₂), (U₁, W₂), (U₂, W₁)`**:
   - `(2 * w_a * b + Q₂) * (2 * s_c * d + P₃) + 2 * b * q_a * (2 * d * p_c + 1) = (2 * s_a * b + Q₃) * (2 * w_c * d + P₂) + 4 * p * q + (2 * d * p_c + 1)`,
   - `(2 * wbar_a * b + Q₂) * (2 * z_c * d + P₃) + (2 * b * (q_a + 1) + 1) * (2 * d * k_c) = (2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) + 4 * p * q + (2 * b * (q_a + 1) + 1)`,
   - `(2 * w_a * b + Q₂) * (2 * z_c * d + P₃) + 4 * p * q + 2 * b * q_a + 2 * d * k_c = (2 * s_a * b + Q₃) * (2 * v_c * d + P₂) + 4 * b * d * q_a * k_c + 1`,
   - `(2 * wbar_a * b + Q₂) * (2 * s_c * d + P₃) + 4 * p * q = (2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂) + (2 * b * (q_a + 1) + 1) * (2 * d * p_c + 1)`.
3. **Doubled-Remainder Cross-Domain Cross-Determinants of `(U₁, W₁), (U₂, W₂), (U₁, W₂), (U₂, W₁)`**:
   - `(2 * w_a * b + Q₂) * (2 * s_c * d + P₃) + 2 * q * (2 * u_c + 1) = (2 * s_a * b + Q₃) * (2 * w_c * d + P₂) + (2 * t_a + 1) * (2 * u_c + 1) + 2 * p * (2 * t_a + 1)`,
   - `(2 * wbar_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (2 * tbar_a + 1) = (2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) + (2 * tbar_a + 1) * (2 * r_c + 1) + 2 * q * (2 * r_c + 1)`,
   - `(2 * w_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (2 * t_a + 1) + 2 * q * (2 * r_c + 1) = (2 * s_a * b + Q₃) * (2 * v_c * d + P₂) + (2 * t_a + 1) * (2 * r_c + 1)`,
   - `(2 * wbar_a * b + Q₂) * (2 * s_c * d + P₃) = (2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂) + (2 * tbar_a + 1) * (2 * u_c + 1) + 2 * p * (2 * tbar_a + 1) + 2 * q * (2 * u_c + 1)`. -/
theorem doubled_cofactor_shift_cross_domain_determinants_and_diagonal_sums_of_lt_Q₃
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
    -- 1. Cross-domain diagonal sums and shifted lattice decompositions
    ((((2 * w_a * b + Q₂) + (2 * w_c * d + P₂) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + 4 * w_p ∧
       (2 * s_a * b + Q₃) + (2 * s_c * d + P₃) = (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + 4 * s_p) ∧
      ((2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂) = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) ∧
       (2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃) = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q))) ∧
     (((2 * w_a * b + Q₂) + (2 * w_c * d + P₂) + 2 * (wbar_p + v_q) = Q₂ * (2 * t_a + 3) + P₂ * (2 * u_c + 3) ∧
       (2 * s_a * b + Q₃) + (2 * s_c * d + P₃) + 2 * (sbar_p + z_q) = Q₃ * (2 * t_a + 3) + P₃ * (2 * u_c + 3)) ∧
      ((2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂) + 4 * w_p = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * r_c + 1) ∧
       (2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃) + 4 * s_p = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * r_c + 1))) ∧
     ((2 * w_a * b + Q₂) + (2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂) + (2 * v_c * d + P₂) =
        2 * (Q₂ * (b + 1) + P₂ * (d + 1)) ∧
      (2 * s_a * b + Q₃) + (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃) + (2 * z_c * d + P₃) =
        2 * (Q₃ * (b + 1) + P₃ * (d + 1)))) ∧
    -- 2. Quotient-product cross-domain cross-determinants
    (((2 * w_a * b + Q₂) * (2 * s_c * d + P₃) + 2 * b * q_a * (2 * d * p_c + 1) =
        (2 * s_a * b + Q₃) * (2 * w_c * d + P₂) + 4 * p * q + (2 * d * p_c + 1) ∧
      (2 * wbar_a * b + Q₂) * (2 * z_c * d + P₃) + (2 * b * (q_a + 1) + 1) * (2 * d * k_c) =
        (2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) + 4 * p * q + (2 * b * (q_a + 1) + 1)) ∧
     ((2 * w_a * b + Q₂) * (2 * z_c * d + P₃) + 4 * p * q + 2 * b * q_a + 2 * d * k_c =
        (2 * s_a * b + Q₃) * (2 * v_c * d + P₂) + 4 * b * d * q_a * k_c + 1 ∧
      (2 * wbar_a * b + Q₂) * (2 * s_c * d + P₃) + 4 * p * q =
        (2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂) + (2 * b * (q_a + 1) + 1) * (2 * d * p_c + 1))) ∧
    -- 3. Doubled-remainder cross-domain cross-determinants
    (((2 * w_a * b + Q₂) * (2 * s_c * d + P₃) + 2 * q * (2 * u_c + 1) =
        (2 * s_a * b + Q₃) * (2 * w_c * d + P₂) + (2 * t_a + 1) * (2 * u_c + 1) + 2 * p * (2 * t_a + 1) ∧
      (2 * wbar_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (2 * tbar_a + 1) =
        (2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) + (2 * tbar_a + 1) * (2 * r_c + 1) + 2 * q * (2 * r_c + 1)) ∧
     ((2 * w_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (2 * t_a + 1) + 2 * q * (2 * r_c + 1) =
        (2 * s_a * b + Q₃) * (2 * v_c * d + P₂) + (2 * t_a + 1) * (2 * r_c + 1) ∧
      (2 * wbar_a * b + Q₂) * (2 * s_c * d + P₃) =
        (2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂) + (2 * tbar_a + 1) * (2 * u_c + 1) +
          2 * p * (2 * tbar_a + 1) + 2 * q * (2 * u_c + 1))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have h_271 := doubled_remainder_cofactor_coord_bridge_and_two_of_three_law_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_2wab_Q : 2 * w_a * b + Q₂ = Q₂ * (2 * t_a + 1) + 2 * w_p := h_271.1.1.1.1
  have h_2sab_Q : 2 * s_a * b + Q₃ = Q₃ * (2 * t_a + 1) + 2 * s_p := h_271.1.1.1.2
  have h_2wbara_Q : 2 * wbar_a * b + Q₂ = Q₂ * (2 * tbar_a - 1) + 2 * wbar_p := h_271.1.1.2.1.1
  have h_2sbara_Q : 2 * sbar_a * b + Q₃ = Q₃ * (2 * tbar_a - 1) + 2 * sbar_p := h_271.1.1.2.1.2
  have h_2wcd_P : 2 * w_c * d + P₂ = P₂ * (2 * u_c + 1) + 2 * w_p := h_271.1.1.2.2.1.1
  have h_2scd_P : 2 * s_c * d + P₃ = P₃ * (2 * u_c + 1) + 2 * s_p := h_271.1.1.2.2.1.2
  have h_2vcd_P : 2 * v_c * d + P₂ = P₂ * (2 * r_c - 1) + 2 * v_q := h_271.1.1.2.2.2.1
  have h_2zcd_P : 2 * z_c * d + P₃ = P₃ * (2 * r_c - 1) + 2 * z_q := h_271.1.1.2.2.2.2
  clear h_271
  have h_272 := doubled_cofactor_convergent_shift_vectors_and_unconditional_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_Q : (2 * s_a * b + Q₃) * Q₂ = (2 * w_a * b + Q₂) * Q₃ + 2 * p := h_272.2.1.1.1
  have h_u2_Q : (2 * wbar_a * b + Q₂) * Q₃ = (2 * sbar_a * b + Q₃) * Q₂ + 2 * p := h_272.2.1.1.2.1
  have h_w1_P : (2 * s_c * d + P₃) * P₂ = (2 * w_c * d + P₂) * P₃ + 2 * q := h_272.2.1.1.2.2.1
  have h_w2_P : (2 * v_c * d + P₂) * P₃ = (2 * z_c * d + P₃) * P₂ + 2 * q := h_272.2.1.1.2.2.2
  have h_u1_P : (2 * s_a * b + Q₃) * P₂ + 1 = (2 * w_a * b + Q₂) * P₃ + 2 * b * q_a := h_272.2.1.2.1
  have h_u2_P : (2 * wbar_a * b + Q₂) * P₃ = (2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1 := h_272.2.1.2.2.1
  have h_w1_Q : (2 * s_c * d + P₃) * Q₂ = (2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1 := h_272.2.1.2.2.2.1
  have h_w2_Q : (2 * v_c * d + P₂) * Q₃ + 1 = (2 * z_c * d + P₃) * Q₂ + 2 * d * k_c := h_272.2.1.2.2.2.2
  clear h_272
  have h_273 := doubled_cofactor_shift_global_remainder_gcds_and_opposite_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u2_wp : (2 * wbar_a * b + Q₂) + 2 * w_p = Q₂ * (2 * tbar_a + 1) := h_273.1.1.2.1.1
  have h_u2_sp : (2 * sbar_a * b + Q₃) + 2 * s_p = Q₃ * (2 * tbar_a + 1) := h_273.1.1.2.1.2
  have h_w2_wp : (2 * v_c * d + P₂) + 2 * w_p = P₂ * (2 * r_c + 1) := h_273.1.1.2.2.2.1
  have h_w2_sp : (2 * z_c * d + P₃) + 2 * s_p = P₃ * (2 * r_c + 1) := h_273.1.1.2.2.2.2
  have h_u1_cgr_w : (2 * w_a * b + Q₂) + (wbar_p + v_q) = Q₂ * (2 * t_a + 2) + P₂ := h_273.1.2.1.1
  have h_u1_cgr_s : (2 * s_a * b + Q₃) + (sbar_p + z_q) = Q₃ * (2 * t_a + 2) + P₃ := h_273.1.2.1.2
  have h_w1_cgr_w : (2 * w_c * d + P₂) + (wbar_p + v_q) = Q₂ + P₂ * (2 * u_c + 2) := h_273.1.2.2.2.1.1
  have h_w1_cgr_s : (2 * s_c * d + P₃) + (sbar_p + z_q) = Q₃ + P₃ * (2 * u_c + 2) := h_273.1.2.2.2.1.2
  have h_u1u2_w : (2 * w_a * b + Q₂) + (2 * wbar_a * b + Q₂) = 2 * (b + 1) * Q₂ := h_273.2.2.1.1.1
  have h_u1u2_s : (2 * s_a * b + Q₃) + (2 * sbar_a * b + Q₃) = 2 * (b + 1) * Q₃ := h_273.2.2.1.1.2
  have h_w1w2_w : (2 * w_c * d + P₂) + (2 * v_c * d + P₂) = 2 * (d + 1) * P₂ := h_273.2.2.1.2.1
  have h_w1w2_s : (2 * s_c * d + P₃) + (2 * z_c * d + P₃) = 2 * (d + 1) * P₃ := h_273.2.2.1.2.2
  clear h_273
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_2tbar_pos : 1 ≤ 2 * tbar_a := le_trans htbar_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2tbar1 : 2 * tbar_a - 1 + 1 = 2 * tbar_a := Nat.sub_add_cancel h_2tbar_pos
  have h_2rc_pos : 1 ≤ 2 * r_c := le_trans hr_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2r1 : 2 * r_c - 1 + 1 = 2 * r_c := Nat.sub_add_cancel h_2rc_pos
  have h_ds := doubly_shifted_remainder_lattice_and_triple_coprime_factorization_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sum_2b : (2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b := h_ds.1.1.1
  have h_row_ta : 2 * b * q_a + (2 * t_a + 1) = 2 * q + 1 := h_ds.1.1.2.1
  have h_sum_2d : (2 * r_c - 1) + (2 * u_c + 1) = 2 * d := h_ds.1.1.2.2.1
  have h_col_rc : 2 * d * k_c + (2 * r_c - 1) = 2 * p - 1 := h_ds.1.1.2.2.2
  clear h_ds
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have h2p_ge : 1 ≤ 2 * p := le_trans hp_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h2p1_p1 : (2 * p - 1) + 1 = 2 * p := Nat.sub_add_cancel h2p_ge
  have h_pc : p_c = k_c + 1 := rfl
  have h_2dpc_uc : 2 * d * p_c + 1 = 2 * p + (2 * u_c + 1) := by
    calc 2 * d * p_c + 1
        = 2 * d * (k_c + 1) + 1 := by rw [h_pc]
      _ = 2 * d * k_c + 2 * d + 1 := by ring
      _ = 2 * d * k_c + ((2 * r_c - 1) + (2 * u_c + 1)) + 1 := by rw [← h_sum_2d]
      _ = (2 * d * k_c + (2 * r_c - 1)) + (2 * u_c + 1) + 1 := by ring
      _ = ((2 * p - 1) + 1) + (2 * u_c + 1) := by rw [h_col_rc]; ring
      _ = 2 * p + (2 * u_c + 1) := by rw [h2p1_p1]
  have h_2bqa1_tbar : 2 * b * (q_a + 1) + 1 = 2 * q + (2 * tbar_a + 1) := by
    calc 2 * b * (q_a + 1) + 1
        = 2 * b * q_a + 2 * b + 1 := by ring
      _ = 2 * b * q_a + ((2 * t_a + 1) + (2 * tbar_a - 1)) + 1 := by rw [← h_sum_2b]
      _ = (2 * b * q_a + (2 * t_a + 1)) + ((2 * tbar_a - 1) + 1) := by ring
      _ = (2 * q + 1) + 2 * tbar_a := by rw [h_row_ta, h_2tbar1]
      _ = 2 * q + (2 * tbar_a + 1) := by ring
  have h_2dkc_rc1 : 2 * d * k_c + (2 * r_c + 1) = 2 * p + 1 := by
    calc 2 * d * k_c + (2 * r_c + 1)
        = 2 * d * k_c + ((2 * r_c - 1 + 1) + 1) := by rw [h_2r1]
      _ = (2 * d * k_c + (2 * r_c - 1)) + 1 + 1 := by ring
      _ = ((2 * p - 1) + 1) + 1 := by rw [h_col_rc]
      _ = 2 * p + 1 := by rw [h2p1_p1]
  -- 1. Cross-domain diagonal sums and shifted lattice decompositions
  have h_u1w1_w : (2 * w_a * b + Q₂) + (2 * w_c * d + P₂) =
      (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + 4 * w_p := by
    calc (2 * w_a * b + Q₂) + (2 * w_c * d + P₂)
        = (Q₂ * (2 * t_a + 1) + 2 * w_p) + (P₂ * (2 * u_c + 1) + 2 * w_p) := by rw [h_2wab_Q, h_2wcd_P]
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) + 4 * w_p := by ring
  have h_u1w1_s : (2 * s_a * b + Q₃) + (2 * s_c * d + P₃) =
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + 4 * s_p := by
    calc (2 * s_a * b + Q₃) + (2 * s_c * d + P₃)
        = (Q₃ * (2 * t_a + 1) + 2 * s_p) + (P₃ * (2 * u_c + 1) + 2 * s_p) := by rw [h_2sab_Q, h_2scd_P]
      _ = (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1)) + 4 * s_p := by ring
  have h_u2w2_w : (2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂) =
      (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) := by
    calc (2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂)
        = (Q₂ * (2 * tbar_a - 1) + 2 * wbar_p) + (P₂ * (2 * r_c - 1) + 2 * v_q) := by rw [h_2wbara_Q, h_2vcd_P]
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) + 2 * (wbar_p + v_q) := by ring
  have h_u2w2_s : (2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃) =
      (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q) := by
    calc (2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃)
        = (Q₃ * (2 * tbar_a - 1) + 2 * sbar_p) + (P₃ * (2 * r_c - 1) + 2 * z_q) := by rw [h_2sbara_Q, h_2zcd_P]
      _ = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)) + 2 * (sbar_p + z_q) := by ring
  have h_u1w1_sh_w : (2 * w_a * b + Q₂) + (2 * w_c * d + P₂) + 2 * (wbar_p + v_q) =
      Q₂ * (2 * t_a + 3) + P₂ * (2 * u_c + 3) := by
    calc (2 * w_a * b + Q₂) + (2 * w_c * d + P₂) + 2 * (wbar_p + v_q)
        = ((2 * w_a * b + Q₂) + (wbar_p + v_q)) + ((2 * w_c * d + P₂) + (wbar_p + v_q)) := by ring
      _ = (Q₂ * (2 * t_a + 2) + P₂) + (Q₂ + P₂ * (2 * u_c + 2)) := by rw [h_u1_cgr_w, h_w1_cgr_w]
      _ = Q₂ * (2 * t_a + 3) + P₂ * (2 * u_c + 3) := by ring
  have h_u1w1_sh_s : (2 * s_a * b + Q₃) + (2 * s_c * d + P₃) + 2 * (sbar_p + z_q) =
      Q₃ * (2 * t_a + 3) + P₃ * (2 * u_c + 3) := by
    calc (2 * s_a * b + Q₃) + (2 * s_c * d + P₃) + 2 * (sbar_p + z_q)
        = ((2 * s_a * b + Q₃) + (sbar_p + z_q)) + ((2 * s_c * d + P₃) + (sbar_p + z_q)) := by ring
      _ = (Q₃ * (2 * t_a + 2) + P₃) + (Q₃ + P₃ * (2 * u_c + 2)) := by rw [h_u1_cgr_s, h_w1_cgr_s]
      _ = Q₃ * (2 * t_a + 3) + P₃ * (2 * u_c + 3) := by ring
  have h_u2w2_sh_w : (2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂) + 4 * w_p =
      Q₂ * (2 * tbar_a + 1) + P₂ * (2 * r_c + 1) := by
    calc (2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂) + 4 * w_p
        = ((2 * wbar_a * b + Q₂) + 2 * w_p) + ((2 * v_c * d + P₂) + 2 * w_p) := by ring
      _ = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * r_c + 1) := by rw [h_u2_wp, h_w2_wp]
  have h_u2w2_sh_s : (2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃) + 4 * s_p =
      Q₃ * (2 * tbar_a + 1) + P₃ * (2 * r_c + 1) := by
    calc (2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃) + 4 * s_p
        = ((2 * sbar_a * b + Q₃) + 2 * s_p) + ((2 * z_c * d + P₃) + 2 * s_p) := by ring
      _ = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * r_c + 1) := by rw [h_u2_sp, h_w2_sp]
  have h_tot_w : (2 * w_a * b + Q₂) + (2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂) + (2 * v_c * d + P₂) =
      2 * (Q₂ * (b + 1) + P₂ * (d + 1)) := by
    calc (2 * w_a * b + Q₂) + (2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂) + (2 * v_c * d + P₂)
        = ((2 * w_a * b + Q₂) + (2 * wbar_a * b + Q₂)) + ((2 * w_c * d + P₂) + (2 * v_c * d + P₂)) := by ring
      _ = 2 * (b + 1) * Q₂ + 2 * (d + 1) * P₂ := by rw [h_u1u2_w, h_w1w2_w]
      _ = 2 * (Q₂ * (b + 1) + P₂ * (d + 1)) := by ring
  have h_tot_s : (2 * s_a * b + Q₃) + (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃) + (2 * z_c * d + P₃) =
      2 * (Q₃ * (b + 1) + P₃ * (d + 1)) := by
    calc (2 * s_a * b + Q₃) + (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃) + (2 * z_c * d + P₃)
        = ((2 * s_a * b + Q₃) + (2 * sbar_a * b + Q₃)) + ((2 * s_c * d + P₃) + (2 * z_c * d + P₃)) := by ring
      _ = 2 * (b + 1) * Q₃ + 2 * (d + 1) * P₃ := by rw [h_u1u2_s, h_w1w2_s]
      _ = 2 * (Q₃ * (b + 1) + P₃ * (d + 1)) := by ring
  -- 2. Quotient-product cross-domain cross-determinants
  have h_rect : ∀ u v x y A B : ℕ, u = v + A → x = y + B → u * x + v * y = u * y + v * x + A * B := by
    intro u v x y A B hu hx
    calc u * x + v * y = (v + A) * (y + B) + v * y := by rw [hu, hx]
      _ = (v + A) * y + v * (y + B) + A * B := by ring
      _ = u * y + v * x + A * B := by rw [← hu, ← hx]
  have h_unimod_prod : ∀ m n : ℕ, m * n * (P₃ * Q₂) = m * n * (Q₃ * P₂) + m * n := by
    intro m n
    calc m * n * (P₃ * Q₂) = m * n * (Q₃ * P₂ + 1) := by rw [h_det3]
      _ = m * n * (Q₃ * P₂) + m * n := by ring
  have h_det_u1_w1 : (2 * w_a * b + Q₂) * (2 * s_c * d + P₃) + 2 * b * q_a * (2 * d * p_c + 1) =
      (2 * s_a * b + Q₃) * (2 * w_c * d + P₂) + 4 * p * q + (2 * d * p_c + 1) := by
    have hQ := h_rect ((2 * s_a * b + Q₃) * Q₂) ((2 * w_a * b + Q₂) * Q₃)
      ((2 * s_c * d + P₃) * P₂) ((2 * w_c * d + P₂) * P₃) (2 * p) (2 * q) h_u1_Q h_w1_P
    have hP := h_rect ((2 * s_a * b + Q₃) * P₂ + 1) ((2 * w_a * b + Q₂) * P₃)
      ((2 * s_c * d + P₃) * Q₂) ((2 * w_c * d + P₂) * Q₃) (2 * b * q_a) (2 * d * p_c + 1) h_u1_P h_w1_Q
    apply Nat.add_left_cancel (n := ((2 * s_a * b + Q₃) * P₂ + 1) * ((2 * w_c * d + P₂) * Q₃) +
      ((2 * w_a * b + Q₂) * Q₃) * ((2 * s_c * d + P₃) * P₂) +
      ((2 * s_a * b + Q₃) * P₂) * ((2 * w_c * d + P₂) * Q₃))
    calc (((2 * s_a * b + Q₃) * P₂ + 1) * ((2 * w_c * d + P₂) * Q₃) +
          ((2 * w_a * b + Q₂) * Q₃) * ((2 * s_c * d + P₃) * P₂) +
          ((2 * s_a * b + Q₃) * P₂) * ((2 * w_c * d + P₂) * Q₃)) +
          ((2 * w_a * b + Q₂) * (2 * s_c * d + P₃) + 2 * b * q_a * (2 * d * p_c + 1))
        = (((2 * w_a * b + Q₂) * (2 * s_c * d + P₃) * (Q₃ * P₂) +
            (2 * w_a * b + Q₂) * (2 * s_c * d + P₃)) +
           (((2 * s_a * b + Q₃) * P₂ + 1) * ((2 * w_c * d + P₂) * Q₃) +
            (2 * b * q_a) * (2 * d * p_c + 1))) +
          ((2 * s_a * b + Q₃) * P₂) * ((2 * w_c * d + P₂) * Q₃) := by ring
      _ = ((2 * w_a * b + Q₂) * (2 * s_c * d + P₃) * (P₃ * Q₂) +
           (((2 * s_a * b + Q₃) * P₂ + 1) * ((2 * w_c * d + P₂) * Q₃) +
            (2 * b * q_a) * (2 * d * p_c + 1))) +
          ((2 * s_a * b + Q₃) * P₂) * ((2 * w_c * d + P₂) * Q₃) := by
          rw [← h_unimod_prod (2 * w_a * b + Q₂) (2 * s_c * d + P₃)]
      _ = (((2 * s_a * b + Q₃) * P₂ + 1) * ((2 * w_c * d + P₂) * Q₃) +
           ((2 * w_a * b + Q₂) * P₃) * ((2 * s_c * d + P₃) * Q₂) +
           (2 * b * q_a) * (2 * d * p_c + 1)) +
          ((2 * s_a * b + Q₃) * P₂) * ((2 * w_c * d + P₂) * Q₃) := by ring
      _ = (((2 * s_a * b + Q₃) * P₂ + 1) * ((2 * s_c * d + P₃) * Q₂) +
           ((2 * w_a * b + Q₂) * P₃) * ((2 * w_c * d + P₂) * Q₃)) +
          ((2 * s_a * b + Q₃) * P₂) * ((2 * w_c * d + P₂) * Q₃) := by rw [← hP]
      _ = (((2 * s_a * b + Q₃) * Q₂) * ((2 * s_c * d + P₃) * P₂) +
           ((2 * w_a * b + Q₂) * Q₃) * ((2 * w_c * d + P₂) * P₃)) +
          ((2 * s_c * d + P₃) * Q₂) +
          ((2 * s_a * b + Q₃) * P₂) * ((2 * w_c * d + P₂) * Q₃) := by ring
      _ = (((2 * s_a * b + Q₃) * Q₂) * ((2 * w_c * d + P₂) * P₃) +
           ((2 * w_a * b + Q₂) * Q₃) * ((2 * s_c * d + P₃) * P₂) + (2 * p) * (2 * q)) +
          ((2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1) +
          ((2 * s_a * b + Q₃) * P₂) * ((2 * w_c * d + P₂) * Q₃) := by rw [hQ, h_w1_Q]
      _ = (2 * s_a * b + Q₃) * (2 * w_c * d + P₂) * (P₃ * Q₂) +
          ((2 * w_a * b + Q₂) * Q₃) * ((2 * s_c * d + P₃) * P₂) +
          ((2 * s_a * b + Q₃) * P₂) * ((2 * w_c * d + P₂) * Q₃) +
          ((2 * w_c * d + P₂) * Q₃ + 4 * p * q + (2 * d * p_c + 1)) := by ring
      _ = ((2 * s_a * b + Q₃) * (2 * w_c * d + P₂) * (Q₃ * P₂) +
           (2 * s_a * b + Q₃) * (2 * w_c * d + P₂)) +
          ((2 * w_a * b + Q₂) * Q₃) * ((2 * s_c * d + P₃) * P₂) +
          ((2 * s_a * b + Q₃) * P₂) * ((2 * w_c * d + P₂) * Q₃) +
          ((2 * w_c * d + P₂) * Q₃ + 4 * p * q + (2 * d * p_c + 1)) := by
          rw [h_unimod_prod (2 * s_a * b + Q₃) (2 * w_c * d + P₂)]
      _ = (((2 * s_a * b + Q₃) * P₂ + 1) * ((2 * w_c * d + P₂) * Q₃) +
           ((2 * w_a * b + Q₂) * Q₃) * ((2 * s_c * d + P₃) * P₂) +
           ((2 * s_a * b + Q₃) * P₂) * ((2 * w_c * d + P₂) * Q₃)) +
          ((2 * s_a * b + Q₃) * (2 * w_c * d + P₂) + 4 * p * q + (2 * d * p_c + 1)) := by ring
  have h_det_u2_w2 : (2 * wbar_a * b + Q₂) * (2 * z_c * d + P₃) + (2 * b * (q_a + 1) + 1) * (2 * d * k_c) =
      (2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) + 4 * p * q + (2 * b * (q_a + 1) + 1) := by
    have hQ := h_rect ((2 * wbar_a * b + Q₂) * Q₃) ((2 * sbar_a * b + Q₃) * Q₂)
      ((2 * v_c * d + P₂) * P₃) ((2 * z_c * d + P₃) * P₂) (2 * p) (2 * q) h_u2_Q h_w2_P
    have hP := h_rect ((2 * wbar_a * b + Q₂) * P₃) ((2 * sbar_a * b + Q₃) * P₂)
      ((2 * v_c * d + P₂) * Q₃ + 1) ((2 * z_c * d + P₃) * Q₂) (2 * b * (q_a + 1) + 1) (2 * d * k_c) h_u2_P h_w2_Q
    apply Nat.add_left_cancel (n := ((2 * wbar_a * b + Q₂) * Q₃) * ((2 * z_c * d + P₃) * P₂) +
      ((2 * sbar_a * b + Q₃) * P₂) * ((2 * v_c * d + P₂) * Q₃ + 1))
    calc (((2 * wbar_a * b + Q₂) * Q₃) * ((2 * z_c * d + P₃) * P₂) +
          ((2 * sbar_a * b + Q₃) * P₂) * ((2 * v_c * d + P₂) * Q₃ + 1)) +
          ((2 * wbar_a * b + Q₂) * (2 * z_c * d + P₃) + (2 * b * (q_a + 1) + 1) * (2 * d * k_c))
        = ((2 * wbar_a * b + Q₂) * (2 * z_c * d + P₃) * (Q₃ * P₂) +
           (2 * wbar_a * b + Q₂) * (2 * z_c * d + P₃)) +
          ((2 * sbar_a * b + Q₃) * P₂) * ((2 * v_c * d + P₂) * Q₃ + 1) +
          (2 * b * (q_a + 1) + 1) * (2 * d * k_c) := by ring
      _ = (2 * wbar_a * b + Q₂) * (2 * z_c * d + P₃) * (P₃ * Q₂) +
          ((2 * sbar_a * b + Q₃) * P₂) * ((2 * v_c * d + P₂) * Q₃ + 1) +
          (2 * b * (q_a + 1) + 1) * (2 * d * k_c) := by
          rw [← h_unimod_prod (2 * wbar_a * b + Q₂) (2 * z_c * d + P₃)]
      _ = ((2 * wbar_a * b + Q₂) * P₃) * ((2 * z_c * d + P₃) * Q₂) +
          ((2 * sbar_a * b + Q₃) * P₂) * ((2 * v_c * d + P₂) * Q₃ + 1) +
          (2 * b * (q_a + 1) + 1) * (2 * d * k_c) := by ring
      _ = ((2 * wbar_a * b + Q₂) * P₃) * ((2 * v_c * d + P₂) * Q₃ + 1) +
          ((2 * sbar_a * b + Q₃) * P₂) * ((2 * z_c * d + P₃) * Q₂) := by rw [← hP]
      _ = (((2 * wbar_a * b + Q₂) * Q₃) * ((2 * v_c * d + P₂) * P₃) +
           ((2 * sbar_a * b + Q₃) * Q₂) * ((2 * z_c * d + P₃) * P₂)) +
          ((2 * wbar_a * b + Q₂) * P₃) := by ring
      _ = (((2 * wbar_a * b + Q₂) * Q₃) * ((2 * z_c * d + P₃) * P₂) +
           ((2 * sbar_a * b + Q₃) * Q₂) * ((2 * v_c * d + P₂) * P₃) + (2 * p) * (2 * q)) +
          ((2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1) := by rw [hQ, h_u2_P]
      _ = ((2 * wbar_a * b + Q₂) * Q₃) * ((2 * z_c * d + P₃) * P₂) +
          (2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) * (P₃ * Q₂) +
          ((2 * sbar_a * b + Q₃) * P₂ + 4 * p * q + (2 * b * (q_a + 1) + 1)) := by ring
      _ = ((2 * wbar_a * b + Q₂) * Q₃) * ((2 * z_c * d + P₃) * P₂) +
          ((2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) * (Q₃ * P₂) +
           (2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂)) +
          ((2 * sbar_a * b + Q₃) * P₂ + 4 * p * q + (2 * b * (q_a + 1) + 1)) := by
          rw [h_unimod_prod (2 * sbar_a * b + Q₃) (2 * v_c * d + P₂)]
      _ = (((2 * wbar_a * b + Q₂) * Q₃) * ((2 * z_c * d + P₃) * P₂) +
           ((2 * sbar_a * b + Q₃) * P₂) * ((2 * v_c * d + P₂) * Q₃ + 1)) +
          ((2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) + 4 * p * q + (2 * b * (q_a + 1) + 1)) := by ring
  have h_det_u1_w2 : (2 * w_a * b + Q₂) * (2 * z_c * d + P₃) + 4 * p * q + 2 * b * q_a + 2 * d * k_c =
      (2 * s_a * b + Q₃) * (2 * v_c * d + P₂) + 4 * b * d * q_a * k_c + 1 := by
    have hQ := h_rect ((2 * s_a * b + Q₃) * Q₂) ((2 * w_a * b + Q₂) * Q₃)
      ((2 * v_c * d + P₂) * P₃) ((2 * z_c * d + P₃) * P₂) (2 * p) (2 * q) h_u1_Q h_w2_P
    have hP := h_rect ((2 * s_a * b + Q₃) * P₂ + 1) ((2 * w_a * b + Q₂) * P₃)
      ((2 * v_c * d + P₂) * Q₃ + 1) ((2 * z_c * d + P₃) * Q₂) (2 * b * q_a) (2 * d * k_c) h_u1_P h_w2_Q
    apply Nat.add_left_cancel (n := ((2 * s_a * b + Q₃) * Q₂) * ((2 * z_c * d + P₃) * P₂) +
      ((2 * w_a * b + Q₂) * Q₃) * ((2 * v_c * d + P₂) * P₃) +
      (2 * w_a * b + Q₂) * P₃ + (2 * z_c * d + P₃) * Q₂)
    calc (((2 * s_a * b + Q₃) * Q₂) * ((2 * z_c * d + P₃) * P₂) +
          ((2 * w_a * b + Q₂) * Q₃) * ((2 * v_c * d + P₂) * P₃) +
          (2 * w_a * b + Q₂) * P₃ + (2 * z_c * d + P₃) * Q₂) +
          ((2 * w_a * b + Q₂) * (2 * z_c * d + P₃) + 4 * p * q + 2 * b * q_a + 2 * d * k_c)
        = (((2 * s_a * b + Q₃) * Q₂) * ((2 * z_c * d + P₃) * P₂) +
           ((2 * w_a * b + Q₂) * Q₃) * ((2 * v_c * d + P₂) * P₃) + (2 * p) * (2 * q)) +
          ((2 * w_a * b + Q₂) * P₃ + 2 * b * q_a) +
          ((2 * z_c * d + P₃) * Q₂ + 2 * d * k_c) +
          (2 * w_a * b + Q₂) * (2 * z_c * d + P₃) := by ring
      _ = (((2 * s_a * b + Q₃) * Q₂) * ((2 * v_c * d + P₂) * P₃) +
           ((2 * w_a * b + Q₂) * Q₃) * ((2 * z_c * d + P₃) * P₂)) +
          ((2 * s_a * b + Q₃) * P₂ + 1) +
          ((2 * v_c * d + P₂) * Q₃ + 1) +
          (2 * w_a * b + Q₂) * (2 * z_c * d + P₃) := by rw [← hQ, ← h_u1_P, ← h_w2_Q]
      _ = (2 * s_a * b + Q₃) * (2 * v_c * d + P₂) * (P₃ * Q₂) +
          ((2 * w_a * b + Q₂) * (2 * z_c * d + P₃) * (Q₃ * P₂) +
           (2 * w_a * b + Q₂) * (2 * z_c * d + P₃)) +
          ((2 * s_a * b + Q₃) * P₂ + 1) +
          ((2 * v_c * d + P₂) * Q₃ + 1) := by ring
      _ = ((2 * s_a * b + Q₃) * (2 * v_c * d + P₂) * (Q₃ * P₂) +
           (2 * s_a * b + Q₃) * (2 * v_c * d + P₂)) +
          (2 * w_a * b + Q₂) * (2 * z_c * d + P₃) * (P₃ * Q₂) +
          ((2 * s_a * b + Q₃) * P₂ + 1) +
          ((2 * v_c * d + P₂) * Q₃ + 1) := by
          rw [h_unimod_prod (2 * s_a * b + Q₃) (2 * v_c * d + P₂),
              ← h_unimod_prod (2 * w_a * b + Q₂) (2 * z_c * d + P₃)]
      _ = (((2 * s_a * b + Q₃) * P₂ + 1) * ((2 * v_c * d + P₂) * Q₃ + 1) +
           ((2 * w_a * b + Q₂) * P₃) * ((2 * z_c * d + P₃) * Q₂)) +
          (2 * s_a * b + Q₃) * (2 * v_c * d + P₂) + 1 := by ring
      _ = (((2 * s_a * b + Q₃) * P₂ + 1) * ((2 * z_c * d + P₃) * Q₂) +
           ((2 * w_a * b + Q₂) * P₃) * ((2 * v_c * d + P₂) * Q₃ + 1) +
           (2 * b * q_a) * (2 * d * k_c)) +
          (2 * s_a * b + Q₃) * (2 * v_c * d + P₂) + 1 := by rw [hP]
      _ = (((2 * s_a * b + Q₃) * Q₂) * ((2 * z_c * d + P₃) * P₂) +
           ((2 * w_a * b + Q₂) * Q₃) * ((2 * v_c * d + P₂) * P₃) +
           (2 * w_a * b + Q₂) * P₃ + (2 * z_c * d + P₃) * Q₂) +
          ((2 * s_a * b + Q₃) * (2 * v_c * d + P₂) + 4 * b * d * q_a * k_c + 1) := by ring
  have h_det_u2_w1 : (2 * wbar_a * b + Q₂) * (2 * s_c * d + P₃) + 4 * p * q =
      (2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂) + (2 * b * (q_a + 1) + 1) * (2 * d * p_c + 1) := by
    have hQ := h_rect ((2 * wbar_a * b + Q₂) * Q₃) ((2 * sbar_a * b + Q₃) * Q₂)
      ((2 * s_c * d + P₃) * P₂) ((2 * w_c * d + P₂) * P₃) (2 * p) (2 * q) h_u2_Q h_w1_P
    have hP := h_rect ((2 * wbar_a * b + Q₂) * P₃) ((2 * sbar_a * b + Q₃) * P₂)
      ((2 * s_c * d + P₃) * Q₂) ((2 * w_c * d + P₂) * Q₃) (2 * b * (q_a + 1) + 1) (2 * d * p_c + 1) h_u2_P h_w1_Q
    apply Nat.add_left_cancel (n := ((2 * wbar_a * b + Q₂) * Q₃) * ((2 * w_c * d + P₂) * P₃) +
      ((2 * sbar_a * b + Q₃) * Q₂) * ((2 * s_c * d + P₃) * P₂))
    calc (((2 * wbar_a * b + Q₂) * Q₃) * ((2 * w_c * d + P₂) * P₃) +
          ((2 * sbar_a * b + Q₃) * Q₂) * ((2 * s_c * d + P₃) * P₂)) +
          ((2 * wbar_a * b + Q₂) * (2 * s_c * d + P₃) + 4 * p * q)
        = (((2 * wbar_a * b + Q₂) * Q₃) * ((2 * w_c * d + P₂) * P₃) +
           ((2 * sbar_a * b + Q₃) * Q₂) * ((2 * s_c * d + P₃) * P₂) + (2 * p) * (2 * q)) +
          (2 * wbar_a * b + Q₂) * (2 * s_c * d + P₃) := by ring
      _ = (((2 * wbar_a * b + Q₂) * Q₃) * ((2 * s_c * d + P₃) * P₂) +
           ((2 * sbar_a * b + Q₃) * Q₂) * ((2 * w_c * d + P₂) * P₃)) +
          (2 * wbar_a * b + Q₂) * (2 * s_c * d + P₃) := by rw [← hQ]
      _ = ((2 * wbar_a * b + Q₂) * (2 * s_c * d + P₃) * (Q₃ * P₂) +
           (2 * wbar_a * b + Q₂) * (2 * s_c * d + P₃)) +
          (2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂) * (P₃ * Q₂) := by ring
      _ = (2 * wbar_a * b + Q₂) * (2 * s_c * d + P₃) * (P₃ * Q₂) +
          ((2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂) * (Q₃ * P₂) +
           (2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂)) := by
          rw [← h_unimod_prod (2 * wbar_a * b + Q₂) (2 * s_c * d + P₃),
              h_unimod_prod (2 * sbar_a * b + Q₃) (2 * w_c * d + P₂)]
      _ = (((2 * wbar_a * b + Q₂) * P₃) * ((2 * s_c * d + P₃) * Q₂) +
           ((2 * sbar_a * b + Q₃) * P₂) * ((2 * w_c * d + P₂) * Q₃)) +
          (2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂) := by ring
      _ = (((2 * wbar_a * b + Q₂) * P₃) * ((2 * w_c * d + P₂) * Q₃) +
           ((2 * sbar_a * b + Q₃) * P₂) * ((2 * s_c * d + P₃) * Q₂) +
           (2 * b * (q_a + 1) + 1) * (2 * d * p_c + 1)) +
          (2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂) := by rw [hP]
      _ = (((2 * wbar_a * b + Q₂) * Q₃) * ((2 * w_c * d + P₂) * P₃) +
           ((2 * sbar_a * b + Q₃) * Q₂) * ((2 * s_c * d + P₃) * P₂)) +
          ((2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂) +
           (2 * b * (q_a + 1) + 1) * (2 * d * p_c + 1)) := by ring
  -- 3. Doubled-remainder cross-domain cross-determinants
  have h_rem_u1_w1 : (2 * w_a * b + Q₂) * (2 * s_c * d + P₃) + 2 * q * (2 * u_c + 1) =
      (2 * s_a * b + Q₃) * (2 * w_c * d + P₂) + (2 * t_a + 1) * (2 * u_c + 1) + 2 * p * (2 * t_a + 1) := by
    apply Nat.add_left_cancel (n := 2 * b * q_a * (2 * d * p_c + 1))
    calc 2 * b * q_a * (2 * d * p_c + 1) +
          ((2 * w_a * b + Q₂) * (2 * s_c * d + P₃) + 2 * q * (2 * u_c + 1))
        = ((2 * w_a * b + Q₂) * (2 * s_c * d + P₃) + 2 * b * q_a * (2 * d * p_c + 1)) +
          2 * q * (2 * u_c + 1) := by ring
      _ = ((2 * s_a * b + Q₃) * (2 * w_c * d + P₂) + 4 * p * q + (2 * d * p_c + 1)) +
          2 * q * (2 * u_c + 1) := by rw [h_det_u1_w1]
      _ = (2 * s_a * b + Q₃) * (2 * w_c * d + P₂) + 4 * p * q + (2 * p + (2 * u_c + 1)) +
          2 * q * (2 * u_c + 1) := by rw [h_2dpc_uc]
      _ = (2 * s_a * b + Q₃) * (2 * w_c * d + P₂) + (2 * q + 1) * (2 * p + (2 * u_c + 1)) := by ring
      _ = (2 * s_a * b + Q₃) * (2 * w_c * d + P₂) +
          (2 * b * q_a + (2 * t_a + 1)) * (2 * p + (2 * u_c + 1)) := by rw [← h_row_ta]
      _ = 2 * b * q_a * (2 * p + (2 * u_c + 1)) +
          ((2 * s_a * b + Q₃) * (2 * w_c * d + P₂) + (2 * t_a + 1) * (2 * u_c + 1) +
           2 * p * (2 * t_a + 1)) := by ring
      _ = 2 * b * q_a * (2 * d * p_c + 1) +
          ((2 * s_a * b + Q₃) * (2 * w_c * d + P₂) + (2 * t_a + 1) * (2 * u_c + 1) +
           2 * p * (2 * t_a + 1)) := by rw [← h_2dpc_uc]
  have h_rem_u2_w2 : (2 * wbar_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (2 * tbar_a + 1) =
      (2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) + (2 * tbar_a + 1) * (2 * r_c + 1) + 2 * q * (2 * r_c + 1) := by
    apply Nat.add_left_cancel (n := (2 * b * (q_a + 1) + 1) * (2 * d * k_c))
    calc (2 * b * (q_a + 1) + 1) * (2 * d * k_c) +
          ((2 * wbar_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (2 * tbar_a + 1))
        = ((2 * wbar_a * b + Q₂) * (2 * z_c * d + P₃) + (2 * b * (q_a + 1) + 1) * (2 * d * k_c)) +
          2 * p * (2 * tbar_a + 1) := by ring
      _ = ((2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) + 4 * p * q + (2 * b * (q_a + 1) + 1)) +
          2 * p * (2 * tbar_a + 1) := by rw [h_det_u2_w2]
      _ = (2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) + 4 * p * q + (2 * q + (2 * tbar_a + 1)) +
          2 * p * (2 * tbar_a + 1) := by rw [h_2bqa1_tbar]
      _ = (2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) + (2 * q + (2 * tbar_a + 1)) * (2 * p + 1) := by ring
      _ = (2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) +
          (2 * q + (2 * tbar_a + 1)) * (2 * d * k_c + (2 * r_c + 1)) := by rw [← h_2dkc_rc1]
      _ = (2 * q + (2 * tbar_a + 1)) * (2 * d * k_c) +
          ((2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) + (2 * tbar_a + 1) * (2 * r_c + 1) +
           2 * q * (2 * r_c + 1)) := by ring
      _ = (2 * b * (q_a + 1) + 1) * (2 * d * k_c) +
          ((2 * sbar_a * b + Q₃) * (2 * v_c * d + P₂) + (2 * tbar_a + 1) * (2 * r_c + 1) +
           2 * q * (2 * r_c + 1)) := by rw [← h_2bqa1_tbar]
  have h_rem_u1_w2 : (2 * w_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (2 * t_a + 1) + 2 * q * (2 * r_c + 1) =
      (2 * s_a * b + Q₃) * (2 * v_c * d + P₂) + (2 * t_a + 1) * (2 * r_c + 1) := by
    have h_ta_symm : 2 * q + 1 = (2 * t_a + 1) + 2 * b * q_a := by rw [← h_row_ta]; ring
    have h_rc_symm : 2 * p + 1 = (2 * r_c + 1) + 2 * d * k_c := by rw [← h_2dkc_rc1]; ring
    have hR := h_rect (2 * q + 1) (2 * t_a + 1) (2 * p + 1) (2 * r_c + 1)
      (2 * b * q_a) (2 * d * k_c) h_ta_symm h_rc_symm
    apply Nat.add_left_cancel (n := 4 * p * q + 2 * b * q_a + 2 * d * k_c + (2 * t_a + 1) + (2 * r_c + 1) + 1)
    calc (4 * p * q + 2 * b * q_a + 2 * d * k_c + (2 * t_a + 1) + (2 * r_c + 1) + 1) +
          ((2 * w_a * b + Q₂) * (2 * z_c * d + P₃) + 2 * p * (2 * t_a + 1) + 2 * q * (2 * r_c + 1))
        = ((2 * w_a * b + Q₂) * (2 * z_c * d + P₃) + 4 * p * q + 2 * b * q_a + 2 * d * k_c) +
          (2 * p * (2 * t_a + 1) + 2 * q * (2 * r_c + 1) + (2 * t_a + 1) + (2 * r_c + 1) + 1) := by ring
      _ = ((2 * s_a * b + Q₃) * (2 * v_c * d + P₂) + 4 * b * d * q_a * k_c + 1) +
          (2 * p * (2 * t_a + 1) + 2 * q * (2 * r_c + 1) + (2 * t_a + 1) + (2 * r_c + 1) + 1) := by
          rw [h_det_u1_w2]
      _ = (2 * s_a * b + Q₃) * (2 * v_c * d + P₂) +
          ((2 * q + 1) * (2 * r_c + 1) + (2 * t_a + 1) * (2 * p + 1) + (2 * b * q_a) * (2 * d * k_c)) + 2 := by ring
      _ = (2 * s_a * b + Q₃) * (2 * v_c * d + P₂) +
          ((2 * q + 1) * (2 * p + 1) + (2 * t_a + 1) * (2 * r_c + 1)) + 2 := by rw [← hR]
      _ = (2 * s_a * b + Q₃) * (2 * v_c * d + P₂) +
          (4 * p * q + (2 * q + 1) + (2 * p + 1) + (2 * t_a + 1) * (2 * r_c + 1)) + 1 := by ring
      _ = (2 * s_a * b + Q₃) * (2 * v_c * d + P₂) +
          (4 * p * q + (2 * b * q_a + (2 * t_a + 1)) + (2 * d * k_c + (2 * r_c + 1)) +
           (2 * t_a + 1) * (2 * r_c + 1)) + 1 := by rw [← h_row_ta, ← h_2dkc_rc1]
      _ = (4 * p * q + 2 * b * q_a + 2 * d * k_c + (2 * t_a + 1) + (2 * r_c + 1) + 1) +
          ((2 * s_a * b + Q₃) * (2 * v_c * d + P₂) + (2 * t_a + 1) * (2 * r_c + 1)) := by ring
  have h_rem_u2_w1 : (2 * wbar_a * b + Q₂) * (2 * s_c * d + P₃) =
      (2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂) + (2 * tbar_a + 1) * (2 * u_c + 1) +
        2 * p * (2 * tbar_a + 1) + 2 * q * (2 * u_c + 1) := by
    apply Nat.add_right_cancel (m := 4 * p * q)
    calc (2 * wbar_a * b + Q₂) * (2 * s_c * d + P₃) + 4 * p * q
        = (2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂) +
          (2 * b * (q_a + 1) + 1) * (2 * d * p_c + 1) := h_det_u2_w1
      _ = (2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂) +
          (2 * q + (2 * tbar_a + 1)) * (2 * p + (2 * u_c + 1)) := by rw [h_2bqa1_tbar, h_2dpc_uc]
      _ = ((2 * sbar_a * b + Q₃) * (2 * w_c * d + P₂) + (2 * tbar_a + 1) * (2 * u_c + 1) +
           2 * p * (2 * tbar_a + 1) + 2 * q * (2 * u_c + 1)) + 4 * p * q := by ring
  exact ⟨⟨⟨⟨h_u1w1_w, h_u1w1_s⟩, ⟨h_u2w2_w, h_u2w2_s⟩⟩,
          ⟨⟨h_u1w1_sh_w, h_u1w1_sh_s⟩, ⟨h_u2w2_sh_w, h_u2w2_sh_s⟩⟩,
          ⟨h_tot_w, h_tot_s⟩⟩,
         ⟨⟨h_det_u1_w1, h_det_u2_w2⟩, ⟨h_det_u1_w2, h_det_u2_w1⟩⟩,
         ⟨⟨h_rem_u1_w1, h_rem_u2_w2⟩, ⟨h_rem_u1_w2, h_rem_u2_w1⟩⟩⟩

/-- **Doubled-Cofactor Convergent-Shift Global Remainder and Midpoint Cross-Determinants Theorem**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`,
and `M = (Q₂ * b + P₂ * d, Q₃ * b + P₃ * d)`:
1. **Cross-Determinants of `U₁, U₂, W₁, W₂` with `(w_p, s_p), (wbar_p, sbar_p), (v_q, z_q)`**:
   - `(2 * w_a * b + Q₂) * s_p = (2 * s_a * b + Q₃) * w_p + (2 * t_a + 1) * p` and `(2 * wbar_a * b + Q₂) * s_p = (2 * sbar_a * b + Q₃) * w_p + (2 * tbar_a + 1) * p`,
   - `(2 * w_c * d + P₂) * s_p = (2 * s_c * d + P₃) * w_p + (2 * u_c + 1) * q` and `(2 * v_c * d + P₂) * s_p = (2 * z_c * d + P₃) * w_p + (2 * r_c + 1) * q`,
   - `(2 * s_a * b + Q₃) * wbar_p = (2 * w_a * b + Q₂) * sbar_p + (2 * t_a + 3) * p` and `(2 * sbar_a * b + Q₃) * wbar_p = (2 * wbar_a * b + Q₂) * sbar_p + (2 * tbar_a - 1) * p`,
   - `(2 * s_c * d + P₃) * v_q = (2 * w_c * d + P₂) * z_q + (2 * u_c + 3) * q` and `(2 * z_c * d + P₃) * v_q = (2 * v_c * d + P₂) * z_q + (2 * r_c - 1) * q`.
2. **Cross-Determinants of `U₁, U₂, W₁, W₂` with `(wbar_p + v_q, sbar_p + z_q)`**:
   - `(wbar_p + v_q) * (2 * s_a * b + Q₃) = (sbar_p + z_q) * (2 * w_a * b + Q₂) + (2 * t_a + 2) * (2 * p - 1) + (2 * q + 1)`,
   - `(wbar_p + v_q) * (2 * sbar_a * b + Q₃) + (2 * q + 1) = (sbar_p + z_q) * (2 * wbar_a * b + Q₂) + 2 * tbar_a * (2 * p - 1)`,
   - `(wbar_p + v_q) * (2 * s_c * d + P₃) = (sbar_p + z_q) * (2 * w_c * d + P₂) + (2 * p - 1) + (2 * u_c + 2) * (2 * q + 1)`,
   - `(wbar_p + v_q) * (2 * z_c * d + P₃) + (2 * p - 1) = (sbar_p + z_q) * (2 * v_c * d + P₂) + 2 * r_c * (2 * q + 1)`.
3. **Quotient-Product and Doubled-Remainder Midpoint Cross-Determinants of `U₁, U₂, W₁, W₂` with `M`**:
   - `(2 * s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d = (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * b * p + 2 * b * d * q_a` and `(2 * s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d * (2 * t_a + 1) = (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * (b * p + d * q)`,
   - `(2 * wbar_a * b + Q₂) * (Q₃ * b + P₃ * d) = (2 * sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + 2 * b * p + 2 * b * d * (q_a + 1) + d` and `(2 * wbar_a * b + Q₂) * (Q₃ * b + P₃ * d) = (2 * sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + 2 * (b * p + d * q) + d * (2 * tbar_a + 1)`,
   - `(2 * s_c * d + P₃) * (Q₂ * b + P₂ * d) = (2 * w_c * d + P₂) * (Q₃ * b + P₃ * d) + 2 * d * q + 2 * b * d * p_c + b` and `(2 * s_c * d + P₃) * (Q₂ * b + P₂ * d) = (2 * w_c * d + P₂) * (Q₃ * b + P₃ * d) + 2 * (b * p + d * q) + b * (2 * u_c + 1)`,
   - `(2 * v_c * d + P₂) * (Q₃ * b + P₃ * d) + b = (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + 2 * d * q + 2 * b * d * k_c` and `(2 * v_c * d + P₂) * (Q₃ * b + P₃ * d) + b * (2 * r_c + 1) = (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + 2 * (b * p + d * q)`. -/
theorem doubled_cofactor_shift_remainder_and_midpoint_determinants_of_lt_Q₃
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
    -- 1. Cross-determinants of U₁, U₂, W₁, W₂ with (w_p, s_p), (wbar_p, sbar_p), (v_q, z_q)
    ((((2 * w_a * b + Q₂) * s_p = (2 * s_a * b + Q₃) * w_p + (2 * t_a + 1) * p ∧
       (2 * wbar_a * b + Q₂) * s_p = (2 * sbar_a * b + Q₃) * w_p + (2 * tbar_a + 1) * p) ∧
      ((2 * w_c * d + P₂) * s_p = (2 * s_c * d + P₃) * w_p + (2 * u_c + 1) * q ∧
       (2 * v_c * d + P₂) * s_p = (2 * z_c * d + P₃) * w_p + (2 * r_c + 1) * q)) ∧
     (((2 * s_a * b + Q₃) * wbar_p = (2 * w_a * b + Q₂) * sbar_p + (2 * t_a + 3) * p ∧
       (2 * sbar_a * b + Q₃) * wbar_p = (2 * wbar_a * b + Q₂) * sbar_p + (2 * tbar_a - 1) * p) ∧
      ((2 * s_c * d + P₃) * v_q = (2 * w_c * d + P₂) * z_q + (2 * u_c + 3) * q ∧
       (2 * z_c * d + P₃) * v_q = (2 * v_c * d + P₂) * z_q + (2 * r_c - 1) * q))) ∧
    -- 2. Cross-determinants of U₁, U₂, W₁, W₂ with (wbar_p + v_q, sbar_p + z_q)
    (((wbar_p + v_q) * (2 * s_a * b + Q₃) =
        (sbar_p + z_q) * (2 * w_a * b + Q₂) + (2 * t_a + 2) * (2 * p - 1) + (2 * q + 1) ∧
      (wbar_p + v_q) * (2 * sbar_a * b + Q₃) + (2 * q + 1) =
        (sbar_p + z_q) * (2 * wbar_a * b + Q₂) + 2 * tbar_a * (2 * p - 1)) ∧
     ((wbar_p + v_q) * (2 * s_c * d + P₃) =
        (sbar_p + z_q) * (2 * w_c * d + P₂) + (2 * p - 1) + (2 * u_c + 2) * (2 * q + 1) ∧
      (wbar_p + v_q) * (2 * z_c * d + P₃) + (2 * p - 1) =
        (sbar_p + z_q) * (2 * v_c * d + P₂) + 2 * r_c * (2 * q + 1))) ∧
    -- 3. Quotient-product and doubled-remainder midpoint cross-determinants with M = L(b, d)
    ((((2 * s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d =
         (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * b * p + 2 * b * d * q_a ∧
       (2 * wbar_a * b + Q₂) * (Q₃ * b + P₃ * d) =
         (2 * sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + 2 * b * p + 2 * b * d * (q_a + 1) + d) ∧
      ((2 * s_c * d + P₃) * (Q₂ * b + P₂ * d) =
         (2 * w_c * d + P₂) * (Q₃ * b + P₃ * d) + 2 * d * q + 2 * b * d * p_c + b ∧
       (2 * v_c * d + P₂) * (Q₃ * b + P₃ * d) + b =
         (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + 2 * d * q + 2 * b * d * k_c)) ∧
     (((2 * s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d * (2 * t_a + 1) =
         (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * (b * p + d * q) ∧
       (2 * wbar_a * b + Q₂) * (Q₃ * b + P₃ * d) =
         (2 * sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + 2 * (b * p + d * q) + d * (2 * tbar_a + 1)) ∧
      ((2 * s_c * d + P₃) * (Q₂ * b + P₂ * d) =
         (2 * w_c * d + P₂) * (Q₃ * b + P₃ * d) + 2 * (b * p + d * q) + b * (2 * u_c + 1) ∧
       (2 * v_c * d + P₂) * (Q₃ * b + P₃ * d) + b * (2 * r_c + 1) =
         (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + 2 * (b * p + d * q)))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have h_271 := doubled_remainder_cofactor_coord_bridge_and_two_of_three_law_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_2wab_Q : 2 * w_a * b + Q₂ = Q₂ * (2 * t_a + 1) + 2 * w_p := h_271.1.1.1.1
  have h_2sab_Q : 2 * s_a * b + Q₃ = Q₃ * (2 * t_a + 1) + 2 * s_p := h_271.1.1.1.2
  have h_2wbara_Q : 2 * wbar_a * b + Q₂ = Q₂ * (2 * tbar_a - 1) + 2 * wbar_p := h_271.1.1.2.1.1
  have h_2sbara_Q : 2 * sbar_a * b + Q₃ = Q₃ * (2 * tbar_a - 1) + 2 * sbar_p := h_271.1.1.2.1.2
  have h_2wcd_P : 2 * w_c * d + P₂ = P₂ * (2 * u_c + 1) + 2 * w_p := h_271.1.1.2.2.1.1
  have h_2scd_P : 2 * s_c * d + P₃ = P₃ * (2 * u_c + 1) + 2 * s_p := h_271.1.1.2.2.1.2
  have h_2vcd_P : 2 * v_c * d + P₂ = P₂ * (2 * r_c - 1) + 2 * v_q := h_271.1.1.2.2.2.1
  have h_2zcd_P : 2 * z_c * d + P₃ = P₃ * (2 * r_c - 1) + 2 * z_q := h_271.1.1.2.2.2.2
  clear h_271
  have h_272 := doubled_cofactor_convergent_shift_vectors_and_unconditional_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_Q : (2 * s_a * b + Q₃) * Q₂ = (2 * w_a * b + Q₂) * Q₃ + 2 * p := h_272.2.1.1.1
  have h_u2_Q : (2 * wbar_a * b + Q₂) * Q₃ = (2 * sbar_a * b + Q₃) * Q₂ + 2 * p := h_272.2.1.1.2.1
  have h_w1_P : (2 * s_c * d + P₃) * P₂ = (2 * w_c * d + P₂) * P₃ + 2 * q := h_272.2.1.1.2.2.1
  have h_w2_P : (2 * v_c * d + P₂) * P₃ = (2 * z_c * d + P₃) * P₂ + 2 * q := h_272.2.1.1.2.2.2
  have h_u1_P : (2 * s_a * b + Q₃) * P₂ + 1 = (2 * w_a * b + Q₂) * P₃ + 2 * b * q_a := h_272.2.1.2.1
  have h_u2_P : (2 * wbar_a * b + Q₂) * P₃ = (2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1 := h_272.2.1.2.2.1
  have h_w1_Q : (2 * s_c * d + P₃) * Q₂ = (2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1 := h_272.2.1.2.2.2.1
  have h_w2_Q : (2 * v_c * d + P₂) * Q₃ + 1 = (2 * z_c * d + P₃) * Q₂ + 2 * d * k_c := h_272.2.1.2.2.2.2
  clear h_272
  have h_273 := doubled_cofactor_shift_global_remainder_gcds_and_opposite_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_wbp : (2 * w_a * b + Q₂) + 2 * wbar_p = Q₂ * (2 * t_a + 3) := h_273.1.1.1.1
  have h_u1_sbp : (2 * s_a * b + Q₃) + 2 * sbar_p = Q₃ * (2 * t_a + 3) := h_273.1.1.1.2
  have h_u2_wp : (2 * wbar_a * b + Q₂) + 2 * w_p = Q₂ * (2 * tbar_a + 1) := h_273.1.1.2.1.1
  have h_u2_sp : (2 * sbar_a * b + Q₃) + 2 * s_p = Q₃ * (2 * tbar_a + 1) := h_273.1.1.2.1.2
  have h_w1_vq : (2 * w_c * d + P₂) + 2 * v_q = P₂ * (2 * u_c + 3) := h_273.1.1.2.2.1.1
  have h_w1_zq : (2 * s_c * d + P₃) + 2 * z_q = P₃ * (2 * u_c + 3) := h_273.1.1.2.2.1.2
  have h_w2_wp : (2 * v_c * d + P₂) + 2 * w_p = P₂ * (2 * r_c + 1) := h_273.1.1.2.2.2.1
  have h_w2_sp : (2 * z_c * d + P₃) + 2 * s_p = P₃ * (2 * r_c + 1) := h_273.1.1.2.2.2.2
  have h_u1_cgr_w : (2 * w_a * b + Q₂) + (wbar_p + v_q) = Q₂ * (2 * t_a + 2) + P₂ := h_273.1.2.1.1
  have h_u1_cgr_s : (2 * s_a * b + Q₃) + (sbar_p + z_q) = Q₃ * (2 * t_a + 2) + P₃ := h_273.1.2.1.2
  have h_u2_cgr_w : (2 * wbar_a * b + Q₂) + P₂ = Q₂ * (2 * tbar_a) + (wbar_p + v_q) := h_273.1.2.2.1.1
  have h_u2_cgr_s : (2 * sbar_a * b + Q₃) + P₃ = Q₃ * (2 * tbar_a) + (sbar_p + z_q) := h_273.1.2.2.1.2
  have h_w1_cgr_w : (2 * w_c * d + P₂) + (wbar_p + v_q) = Q₂ + P₂ * (2 * u_c + 2) := h_273.1.2.2.2.1.1
  have h_w1_cgr_s : (2 * s_c * d + P₃) + (sbar_p + z_q) = Q₃ + P₃ * (2 * u_c + 2) := h_273.1.2.2.2.1.2
  have h_w2_cgr_w : (2 * v_c * d + P₂) + Q₂ = P₂ * (2 * r_c) + (wbar_p + v_q) := h_273.1.2.2.2.2.1
  have h_w2_cgr_s : (2 * z_c * d + P₃) + Q₃ = P₃ * (2 * r_c) + (sbar_p + z_q) := h_273.1.2.2.2.2.2
  clear h_273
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
  have h_cgr := combined_global_remainder_vector_and_shifted_lattice_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cgr_Q : (wbar_p + v_q) * Q₃ = (sbar_p + z_q) * Q₂ + (2 * p - 1) := h_cgr.1.1.1
  have h_cgr_P : (wbar_p + v_q) * P₃ = (sbar_p + z_q) * P₂ + (2 * q + 1) := h_cgr.1.1.2.1
  have h_univ_cgr : ∀ x y : ℕ,
      (Q₃ * x + P₃ * y) * (wbar_p + v_q) =
      (Q₂ * x + P₂ * y) * (sbar_p + z_q) + (2 * p - 1) * x + (2 * q + 1) * y := h_cgr.2.1.1
  clear h_cgr
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_2tbar_pos : 1 ≤ 2 * tbar_a := le_trans htbar_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2tbar1 : 2 * tbar_a - 1 + 1 = 2 * tbar_a := Nat.sub_add_cancel h_2tbar_pos
  have h_2rc_pos : 1 ≤ 2 * r_c := le_trans hr_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2r1 : 2 * r_c - 1 + 1 = 2 * r_c := Nat.sub_add_cancel h_2rc_pos
  have h_ds := doubly_shifted_remainder_lattice_and_triple_coprime_factorization_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sum_2b : (2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b := h_ds.1.1.1
  have h_row_ta : 2 * b * q_a + (2 * t_a + 1) = 2 * q + 1 := h_ds.1.1.2.1
  have h_sum_2d : (2 * r_c - 1) + (2 * u_c + 1) = 2 * d := h_ds.1.1.2.2.1
  have h_col_rc : 2 * d * k_c + (2 * r_c - 1) = 2 * p - 1 := h_ds.1.1.2.2.2
  clear h_ds
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have h2p_ge : 1 ≤ 2 * p := le_trans hp_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h2p1_p1 : (2 * p - 1) + 1 = 2 * p := Nat.sub_add_cancel h2p_ge
  have h_pc : p_c = k_c + 1 := rfl
  have h_2dpc_uc : 2 * d * p_c + 1 = 2 * p + (2 * u_c + 1) := by
    calc 2 * d * p_c + 1
        = 2 * d * (k_c + 1) + 1 := by rw [h_pc]
      _ = 2 * d * k_c + 2 * d + 1 := by ring
      _ = 2 * d * k_c + ((2 * r_c - 1) + (2 * u_c + 1)) + 1 := by rw [← h_sum_2d]
      _ = (2 * d * k_c + (2 * r_c - 1)) + (2 * u_c + 1) + 1 := by ring
      _ = ((2 * p - 1) + 1) + (2 * u_c + 1) := by rw [h_col_rc]; ring
      _ = 2 * p + (2 * u_c + 1) := by rw [h2p1_p1]
  have h_2bqa1_tbar : 2 * b * (q_a + 1) + 1 = 2 * q + (2 * tbar_a + 1) := by
    calc 2 * b * (q_a + 1) + 1
        = 2 * b * q_a + 2 * b + 1 := by ring
      _ = 2 * b * q_a + ((2 * t_a + 1) + (2 * tbar_a - 1)) + 1 := by rw [← h_sum_2b]
      _ = (2 * b * q_a + (2 * t_a + 1)) + ((2 * tbar_a - 1) + 1) := by ring
      _ = (2 * q + 1) + 2 * tbar_a := by rw [h_row_ta, h_2tbar1]
      _ = 2 * q + (2 * tbar_a + 1) := by ring
  have h_2dkc_rc1 : 2 * d * k_c + (2 * r_c + 1) = 2 * p + 1 := by
    calc 2 * d * k_c + (2 * r_c + 1)
        = 2 * d * k_c + ((2 * r_c - 1 + 1) + 1) := by rw [h_2r1]
      _ = (2 * d * k_c + (2 * r_c - 1)) + 1 + 1 := by ring
      _ = ((2 * p - 1) + 1) + 1 := by rw [h_col_rc]
      _ = 2 * p + 1 := by rw [h2p1_p1]
  -- 1. Cross-determinants of U₁, U₂, W₁, W₂ with (w_p, s_p), (wbar_p, sbar_p), (v_q, z_q)
  have h_det_u1_wp : (2 * w_a * b + Q₂) * s_p = (2 * s_a * b + Q₃) * w_p + (2 * t_a + 1) * p := by
    have h0 := h_univ_wp (2 * t_a + 1) 0
    rw [mul_zero, add_zero, mul_zero, add_zero, mul_zero, add_zero] at h0
    calc (2 * w_a * b + Q₂) * s_p
        = (Q₂ * (2 * t_a + 1) + 2 * w_p) * s_p := by rw [h_2wab_Q]
      _ = (Q₂ * (2 * t_a + 1)) * s_p + 2 * w_p * s_p := by ring
      _ = ((Q₃ * (2 * t_a + 1)) * w_p + p * (2 * t_a + 1)) + 2 * w_p * s_p := by rw [h0]
      _ = (Q₃ * (2 * t_a + 1) + 2 * s_p) * w_p + (2 * t_a + 1) * p := by ring
      _ = (2 * s_a * b + Q₃) * w_p + (2 * t_a + 1) * p := by rw [← h_2sab_Q]
  have h_det_u2_wp : (2 * wbar_a * b + Q₂) * s_p = (2 * sbar_a * b + Q₃) * w_p + (2 * tbar_a + 1) * p := by
    have h0 := h_univ_wp (2 * tbar_a + 1) 0
    rw [mul_zero, add_zero, mul_zero, add_zero, mul_zero, add_zero] at h0
    apply Nat.add_right_cancel (m := 2 * w_p * s_p)
    calc (2 * wbar_a * b + Q₂) * s_p + 2 * w_p * s_p
        = ((2 * wbar_a * b + Q₂) + 2 * w_p) * s_p := by ring
      _ = (Q₂ * (2 * tbar_a + 1)) * s_p := by rw [h_u2_wp]
      _ = (Q₃ * (2 * tbar_a + 1)) * w_p + p * (2 * tbar_a + 1) := h0
      _ = ((2 * sbar_a * b + Q₃) + 2 * s_p) * w_p + p * (2 * tbar_a + 1) := by rw [← h_u2_sp]
      _ = ((2 * sbar_a * b + Q₃) * w_p + (2 * tbar_a + 1) * p) + 2 * w_p * s_p := by ring
  have h_det_w1_wp : (2 * w_c * d + P₂) * s_p = (2 * s_c * d + P₃) * w_p + (2 * u_c + 1) * q := by
    have h0 := h_univ_wp 0 (2 * u_c + 1)
    rw [mul_zero, zero_add, mul_zero, zero_add, mul_zero, add_zero] at h0
    calc (2 * w_c * d + P₂) * s_p
        = (P₂ * (2 * u_c + 1) + 2 * w_p) * s_p := by rw [h_2wcd_P]
      _ = (P₂ * (2 * u_c + 1)) * s_p + 2 * w_p * s_p := by ring
      _ = ((P₃ * (2 * u_c + 1)) * w_p + q * (2 * u_c + 1)) + 2 * w_p * s_p := by rw [h0]
      _ = (P₃ * (2 * u_c + 1) + 2 * s_p) * w_p + (2 * u_c + 1) * q := by ring
      _ = (2 * s_c * d + P₃) * w_p + (2 * u_c + 1) * q := by rw [← h_2scd_P]
  have h_det_w2_wp : (2 * v_c * d + P₂) * s_p = (2 * z_c * d + P₃) * w_p + (2 * r_c + 1) * q := by
    have h0 := h_univ_wp 0 (2 * r_c + 1)
    rw [mul_zero, zero_add, mul_zero, zero_add, mul_zero, add_zero] at h0
    apply Nat.add_right_cancel (m := 2 * w_p * s_p)
    calc (2 * v_c * d + P₂) * s_p + 2 * w_p * s_p
        = ((2 * v_c * d + P₂) + 2 * w_p) * s_p := by ring
      _ = (P₂ * (2 * r_c + 1)) * s_p := by rw [h_w2_wp]
      _ = (P₃ * (2 * r_c + 1)) * w_p + q * (2 * r_c + 1) := h0
      _ = ((2 * z_c * d + P₃) + 2 * s_p) * w_p + q * (2 * r_c + 1) := by rw [← h_w2_sp]
      _ = ((2 * z_c * d + P₃) * w_p + (2 * r_c + 1) * q) + 2 * w_p * s_p := by ring
  have h_det_u1_wbp : (2 * s_a * b + Q₃) * wbar_p = (2 * w_a * b + Q₂) * sbar_p + (2 * t_a + 3) * p := by
    have h0 := h_univ_wbarp (2 * t_a + 3) 0
    rw [mul_zero, add_zero, mul_zero, add_zero, mul_zero, add_zero] at h0
    apply Nat.add_right_cancel (m := 2 * wbar_p * sbar_p)
    calc (2 * s_a * b + Q₃) * wbar_p + 2 * wbar_p * sbar_p
        = ((2 * s_a * b + Q₃) + 2 * sbar_p) * wbar_p := by ring
      _ = (Q₃ * (2 * t_a + 3)) * wbar_p := by rw [h_u1_sbp]
      _ = (Q₂ * (2 * t_a + 3)) * sbar_p + p * (2 * t_a + 3) := h0
      _ = ((2 * w_a * b + Q₂) + 2 * wbar_p) * sbar_p + p * (2 * t_a + 3) := by rw [← h_u1_wbp]
      _ = ((2 * w_a * b + Q₂) * sbar_p + (2 * t_a + 3) * p) + 2 * wbar_p * sbar_p := by ring
  have h_det_u2_wbp : (2 * sbar_a * b + Q₃) * wbar_p = (2 * wbar_a * b + Q₂) * sbar_p + (2 * tbar_a - 1) * p := by
    have h0 := h_univ_wbarp (2 * tbar_a - 1) 0
    rw [mul_zero, add_zero, mul_zero, add_zero, mul_zero, add_zero] at h0
    calc (2 * sbar_a * b + Q₃) * wbar_p
        = (Q₃ * (2 * tbar_a - 1) + 2 * sbar_p) * wbar_p := by rw [h_2sbara_Q]
      _ = (Q₃ * (2 * tbar_a - 1)) * wbar_p + 2 * wbar_p * sbar_p := by ring
      _ = ((Q₂ * (2 * tbar_a - 1)) * sbar_p + p * (2 * tbar_a - 1)) + 2 * wbar_p * sbar_p := by rw [h0]
      _ = (Q₂ * (2 * tbar_a - 1) + 2 * wbar_p) * sbar_p + (2 * tbar_a - 1) * p := by ring
      _ = (2 * wbar_a * b + Q₂) * sbar_p + (2 * tbar_a - 1) * p := by rw [← h_2wbara_Q]
  have h_det_w1_vq : (2 * s_c * d + P₃) * v_q = (2 * w_c * d + P₂) * z_q + (2 * u_c + 3) * q := by
    have h0 := h_univ_vq 0 (2 * u_c + 3)
    rw [mul_zero, zero_add, mul_zero, zero_add, mul_zero, add_zero] at h0
    apply Nat.add_right_cancel (m := 2 * v_q * z_q)
    calc (2 * s_c * d + P₃) * v_q + 2 * v_q * z_q
        = ((2 * s_c * d + P₃) + 2 * z_q) * v_q := by ring
      _ = (P₃ * (2 * u_c + 3)) * v_q := by rw [h_w1_zq]
      _ = (P₂ * (2 * u_c + 3)) * z_q + q * (2 * u_c + 3) := h0
      _ = ((2 * w_c * d + P₂) + 2 * v_q) * z_q + q * (2 * u_c + 3) := by rw [← h_w1_vq]
      _ = ((2 * w_c * d + P₂) * z_q + (2 * u_c + 3) * q) + 2 * v_q * z_q := by ring
  have h_det_w2_vq : (2 * z_c * d + P₃) * v_q = (2 * v_c * d + P₂) * z_q + (2 * r_c - 1) * q := by
    have h0 := h_univ_vq 0 (2 * r_c - 1)
    rw [mul_zero, zero_add, mul_zero, zero_add, mul_zero, add_zero] at h0
    calc (2 * z_c * d + P₃) * v_q
        = (P₃ * (2 * r_c - 1) + 2 * z_q) * v_q := by rw [h_2zcd_P]
      _ = (P₃ * (2 * r_c - 1)) * v_q + 2 * v_q * z_q := by ring
      _ = ((P₂ * (2 * r_c - 1)) * z_q + q * (2 * r_c - 1)) + 2 * v_q * z_q := by rw [h0]
      _ = (P₂ * (2 * r_c - 1) + 2 * v_q) * z_q + (2 * r_c - 1) * q := by ring
      _ = (2 * v_c * d + P₂) * z_q + (2 * r_c - 1) * q := by rw [← h_2vcd_P]
  -- 2. Cross-determinants of U₁, U₂, W₁, W₂ with (wbar_p + v_q, sbar_p + z_q)
  have h_det_u1_cgr : (wbar_p + v_q) * (2 * s_a * b + Q₃) =
      (sbar_p + z_q) * (2 * w_a * b + Q₂) + (2 * t_a + 2) * (2 * p - 1) + (2 * q + 1) := by
    have h0 := h_univ_cgr (2 * t_a + 2) 1
    rw [mul_one, mul_one, mul_one] at h0
    apply Nat.add_right_cancel (m := (wbar_p + v_q) * (sbar_p + z_q))
    calc (wbar_p + v_q) * (2 * s_a * b + Q₃) + (wbar_p + v_q) * (sbar_p + z_q)
        = ((2 * s_a * b + Q₃) + (sbar_p + z_q)) * (wbar_p + v_q) := by ring
      _ = (Q₃ * (2 * t_a + 2) + P₃) * (wbar_p + v_q) := by rw [h_u1_cgr_s]
      _ = (Q₂ * (2 * t_a + 2) + P₂) * (sbar_p + z_q) + (2 * p - 1) * (2 * t_a + 2) + (2 * q + 1) := h0
      _ = ((2 * w_a * b + Q₂) + (wbar_p + v_q)) * (sbar_p + z_q) +
          (2 * p - 1) * (2 * t_a + 2) + (2 * q + 1) := by rw [← h_u1_cgr_w]
      _ = ((sbar_p + z_q) * (2 * w_a * b + Q₂) + (2 * t_a + 2) * (2 * p - 1) + (2 * q + 1)) +
          (wbar_p + v_q) * (sbar_p + z_q) := by ring
  have h_det_u2_cgr : (wbar_p + v_q) * (2 * sbar_a * b + Q₃) + (2 * q + 1) =
      (sbar_p + z_q) * (2 * wbar_a * b + Q₂) + 2 * tbar_a * (2 * p - 1) := by
    have h0 := h_univ_cgr (2 * tbar_a) 0
    rw [mul_zero, add_zero, mul_zero, add_zero, mul_zero, add_zero] at h0
    apply Nat.add_right_cancel (m := (sbar_p + z_q) * P₂)
    calc ((wbar_p + v_q) * (2 * sbar_a * b + Q₃) + (2 * q + 1)) + (sbar_p + z_q) * P₂
        = (wbar_p + v_q) * (2 * sbar_a * b + Q₃) + ((sbar_p + z_q) * P₂ + (2 * q + 1)) := by ring
      _ = (wbar_p + v_q) * (2 * sbar_a * b + Q₃) + (wbar_p + v_q) * P₃ := by rw [← h_cgr_P]
      _ = ((2 * sbar_a * b + Q₃) + P₃) * (wbar_p + v_q) := by ring
      _ = (Q₃ * (2 * tbar_a) + (sbar_p + z_q)) * (wbar_p + v_q) := by rw [h_u2_cgr_s]
      _ = (Q₃ * (2 * tbar_a)) * (wbar_p + v_q) + (sbar_p + z_q) * (wbar_p + v_q) := by ring
      _ = ((Q₂ * (2 * tbar_a)) * (sbar_p + z_q) + (2 * p - 1) * (2 * tbar_a)) +
          (sbar_p + z_q) * (wbar_p + v_q) := by rw [h0]
      _ = (Q₂ * (2 * tbar_a) + (wbar_p + v_q)) * (sbar_p + z_q) + 2 * tbar_a * (2 * p - 1) := by ring
      _ = ((2 * wbar_a * b + Q₂) + P₂) * (sbar_p + z_q) + 2 * tbar_a * (2 * p - 1) := by rw [← h_u2_cgr_w]
      _ = ((sbar_p + z_q) * (2 * wbar_a * b + Q₂) + 2 * tbar_a * (2 * p - 1)) +
          (sbar_p + z_q) * P₂ := by ring
  have h_det_w1_cgr : (wbar_p + v_q) * (2 * s_c * d + P₃) =
      (sbar_p + z_q) * (2 * w_c * d + P₂) + (2 * p - 1) + (2 * u_c + 2) * (2 * q + 1) := by
    have h0 := h_univ_cgr 1 (2 * u_c + 2)
    rw [mul_one, mul_one, mul_one] at h0
    apply Nat.add_right_cancel (m := (wbar_p + v_q) * (sbar_p + z_q))
    calc (wbar_p + v_q) * (2 * s_c * d + P₃) + (wbar_p + v_q) * (sbar_p + z_q)
        = ((2 * s_c * d + P₃) + (sbar_p + z_q)) * (wbar_p + v_q) := by ring
      _ = (Q₃ + P₃ * (2 * u_c + 2)) * (wbar_p + v_q) := by rw [h_w1_cgr_s]
      _ = (Q₂ + P₂ * (2 * u_c + 2)) * (sbar_p + z_q) + (2 * p - 1) + (2 * q + 1) * (2 * u_c + 2) := h0
      _ = ((2 * w_c * d + P₂) + (wbar_p + v_q)) * (sbar_p + z_q) +
          (2 * p - 1) + (2 * q + 1) * (2 * u_c + 2) := by rw [← h_w1_cgr_w]
      _ = ((sbar_p + z_q) * (2 * w_c * d + P₂) + (2 * p - 1) + (2 * u_c + 2) * (2 * q + 1)) +
          (wbar_p + v_q) * (sbar_p + z_q) := by ring
  have h_det_w2_cgr : (wbar_p + v_q) * (2 * z_c * d + P₃) + (2 * p - 1) =
      (sbar_p + z_q) * (2 * v_c * d + P₂) + 2 * r_c * (2 * q + 1) := by
    have h0 := h_univ_cgr 0 (2 * r_c)
    rw [mul_zero, zero_add, mul_zero, zero_add, mul_zero, add_zero] at h0
    apply Nat.add_right_cancel (m := (sbar_p + z_q) * Q₂)
    calc ((wbar_p + v_q) * (2 * z_c * d + P₃) + (2 * p - 1)) + (sbar_p + z_q) * Q₂
        = (wbar_p + v_q) * (2 * z_c * d + P₃) + ((sbar_p + z_q) * Q₂ + (2 * p - 1)) := by ring
      _ = (wbar_p + v_q) * (2 * z_c * d + P₃) + (wbar_p + v_q) * Q₃ := by rw [← h_cgr_Q]
      _ = ((2 * z_c * d + P₃) + Q₃) * (wbar_p + v_q) := by ring
      _ = (P₃ * (2 * r_c) + (sbar_p + z_q)) * (wbar_p + v_q) := by rw [h_w2_cgr_s]
      _ = (P₃ * (2 * r_c)) * (wbar_p + v_q) + (sbar_p + z_q) * (wbar_p + v_q) := by ring
      _ = ((P₂ * (2 * r_c)) * (sbar_p + z_q) + (2 * q + 1) * (2 * r_c)) +
          (sbar_p + z_q) * (wbar_p + v_q) := by rw [h0]
      _ = (P₂ * (2 * r_c) + (wbar_p + v_q)) * (sbar_p + z_q) + 2 * r_c * (2 * q + 1) := by ring
      _ = ((2 * v_c * d + P₂) + Q₂) * (sbar_p + z_q) + 2 * r_c * (2 * q + 1) := by rw [← h_w2_cgr_w]
      _ = ((sbar_p + z_q) * (2 * v_c * d + P₂) + 2 * r_c * (2 * q + 1)) +
          (sbar_p + z_q) * Q₂ := by ring
  -- 3. Quotient-product and doubled-remainder midpoint cross-determinants with M = L(b, d)
  have h_mid_u1_q : (2 * s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d =
      (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * b * p + 2 * b * d * q_a := by
    calc (2 * s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d
        = ((2 * s_a * b + Q₃) * Q₂) * b + ((2 * s_a * b + Q₃) * P₂ + 1) * d := by ring
      _ = ((2 * w_a * b + Q₂) * Q₃ + 2 * p) * b + ((2 * w_a * b + Q₂) * P₃ + 2 * b * q_a) * d := by
          rw [h_u1_Q, h_u1_P]
      _ = (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * b * p + 2 * b * d * q_a := by ring
  have h_mid_u2_q : (2 * wbar_a * b + Q₂) * (Q₃ * b + P₃ * d) =
      (2 * sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + 2 * b * p + 2 * b * d * (q_a + 1) + d := by
    calc (2 * wbar_a * b + Q₂) * (Q₃ * b + P₃ * d)
        = ((2 * wbar_a * b + Q₂) * Q₃) * b + ((2 * wbar_a * b + Q₂) * P₃) * d := by ring
      _ = ((2 * sbar_a * b + Q₃) * Q₂ + 2 * p) * b +
          ((2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1) * d := by rw [h_u2_Q, h_u2_P]
      _ = (2 * sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + 2 * b * p + 2 * b * d * (q_a + 1) + d := by ring
  have h_mid_w1_q : (2 * s_c * d + P₃) * (Q₂ * b + P₂ * d) =
      (2 * w_c * d + P₂) * (Q₃ * b + P₃ * d) + 2 * d * q + 2 * b * d * p_c + b := by
    calc (2 * s_c * d + P₃) * (Q₂ * b + P₂ * d)
        = ((2 * s_c * d + P₃) * Q₂) * b + ((2 * s_c * d + P₃) * P₂) * d := by ring
      _ = ((2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1) * b +
          ((2 * w_c * d + P₂) * P₃ + 2 * q) * d := by rw [h_w1_Q, h_w1_P]
      _ = (2 * w_c * d + P₂) * (Q₃ * b + P₃ * d) + 2 * d * q + 2 * b * d * p_c + b := by ring
  have h_mid_w2_q : (2 * v_c * d + P₂) * (Q₃ * b + P₃ * d) + b =
      (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + 2 * d * q + 2 * b * d * k_c := by
    calc (2 * v_c * d + P₂) * (Q₃ * b + P₃ * d) + b
        = ((2 * v_c * d + P₂) * Q₃ + 1) * b + ((2 * v_c * d + P₂) * P₃) * d := by ring
      _ = ((2 * z_c * d + P₃) * Q₂ + 2 * d * k_c) * b +
          ((2 * z_c * d + P₃) * P₂ + 2 * q) * d := by rw [h_w2_Q, h_w2_P]
      _ = (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + 2 * d * q + 2 * b * d * k_c := by ring
  have h_mid_u1_r : (2 * s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d * (2 * t_a + 1) =
      (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * (b * p + d * q) := by
    apply Nat.add_right_cancel (m := d)
    calc ((2 * s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d * (2 * t_a + 1)) + d
        = ((2 * s_a * b + Q₃) * (Q₂ * b + P₂ * d) + d) + d * (2 * t_a + 1) := by ring
      _ = ((2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * b * p + 2 * b * d * q_a) +
          d * (2 * t_a + 1) := by rw [h_mid_u1_q]
      _ = (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * b * p + d * (2 * b * q_a + (2 * t_a + 1)) := by ring
      _ = (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * b * p + d * (2 * q + 1) := by rw [h_row_ta]
      _ = ((2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * (b * p + d * q)) + d := by ring
  have h_mid_u2_r : (2 * wbar_a * b + Q₂) * (Q₃ * b + P₃ * d) =
      (2 * sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + 2 * (b * p + d * q) + d * (2 * tbar_a + 1) := by
    calc (2 * wbar_a * b + Q₂) * (Q₃ * b + P₃ * d)
        = (2 * sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + 2 * b * p + 2 * b * d * (q_a + 1) + d := h_mid_u2_q
      _ = (2 * sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + 2 * b * p + d * (2 * b * (q_a + 1) + 1) := by ring
      _ = (2 * sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + 2 * b * p + d * (2 * q + (2 * tbar_a + 1)) := by
          rw [h_2bqa1_tbar]
      _ = (2 * sbar_a * b + Q₃) * (Q₂ * b + P₂ * d) + 2 * (b * p + d * q) + d * (2 * tbar_a + 1) := by ring
  have h_mid_w1_r : (2 * s_c * d + P₃) * (Q₂ * b + P₂ * d) =
      (2 * w_c * d + P₂) * (Q₃ * b + P₃ * d) + 2 * (b * p + d * q) + b * (2 * u_c + 1) := by
    calc (2 * s_c * d + P₃) * (Q₂ * b + P₂ * d)
        = (2 * w_c * d + P₂) * (Q₃ * b + P₃ * d) + 2 * d * q + 2 * b * d * p_c + b := h_mid_w1_q
      _ = (2 * w_c * d + P₂) * (Q₃ * b + P₃ * d) + 2 * d * q + b * (2 * d * p_c + 1) := by ring
      _ = (2 * w_c * d + P₂) * (Q₃ * b + P₃ * d) + 2 * d * q + b * (2 * p + (2 * u_c + 1)) := by
          rw [h_2dpc_uc]
      _ = (2 * w_c * d + P₂) * (Q₃ * b + P₃ * d) + 2 * (b * p + d * q) + b * (2 * u_c + 1) := by ring
  have h_mid_w2_r : (2 * v_c * d + P₂) * (Q₃ * b + P₃ * d) + b * (2 * r_c + 1) =
      (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + 2 * (b * p + d * q) := by
    apply Nat.add_right_cancel (m := b)
    calc ((2 * v_c * d + P₂) * (Q₃ * b + P₃ * d) + b * (2 * r_c + 1)) + b
        = ((2 * v_c * d + P₂) * (Q₃ * b + P₃ * d) + b) + b * (2 * r_c + 1) := by ring
      _ = ((2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + 2 * d * q + 2 * b * d * k_c) +
          b * (2 * r_c + 1) := by rw [h_mid_w2_q]
      _ = (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + 2 * d * q + b * (2 * d * k_c + (2 * r_c + 1)) := by ring
      _ = (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + 2 * d * q + b * (2 * p + 1) := by rw [h_2dkc_rc1]
      _ = ((2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + 2 * (b * p + d * q)) + b := by ring
  exact ⟨⟨⟨⟨h_det_u1_wp, h_det_u2_wp⟩, ⟨h_det_w1_wp, h_det_w2_wp⟩⟩,
          ⟨⟨h_det_u1_wbp, h_det_u2_wbp⟩, ⟨h_det_w1_vq, h_det_w2_vq⟩⟩⟩,
         ⟨⟨h_det_u1_cgr, h_det_u2_cgr⟩, ⟨h_det_w1_cgr, h_det_w2_cgr⟩⟩,
         ⟨⟨⟨h_mid_u1_q, h_mid_u2_q⟩, ⟨h_mid_w1_q, h_mid_w2_q⟩⟩,
          ⟨⟨h_mid_u1_r, h_mid_u2_r⟩, ⟨h_mid_w1_r, h_mid_w2_r⟩⟩⟩⟩

/-- **Doubled-Cofactor Convergent-Shift Cross-Domain Joint GCDs and Universal Coprimality Theorem**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Unshifted Lattice Decompositions and Exact Coordinate GCDs of `U₁ + W₂` and `U₂ + W₁`**:
   - `U₁ + W₂ = L(2 * t_a + 1, 2 * r_c + 1)` and `U₂ + W₁ = L(2 * tbar_a + 1, 2 * u_c + 1)`,
   - `gcd(U₁ + W₂) = gcd(2 * t_a + 1, 2 * r_c + 1)` and `gcd(U₂ + W₁) = gcd(2 * tbar_a + 1, 2 * u_c + 1)`.
2. **Single-Vector Shifted-Remainder GCD Laws**:
   - `gcd(gcd(U₁), 2 * t_a + 1) = gcd(2 * t_a + 1, gcd(p, q))` and `gcd(gcd(U₂), 2 * tbar_a + 1) = gcd(2 * tbar_a + 1, gcd(p, q))`,
   - `gcd(gcd(W₁), 2 * u_c + 1) = gcd(2 * u_c + 1, gcd(p, q))` and `gcd(gcd(W₂), 2 * r_c + 1) = gcd(2 * r_c + 1, gcd(p, q))`,
   - `gcd(gcd(U₁), 2 * t_a + 3) = gcd(2 * t_a + 3, gcd(p, q + 1))` and `gcd(gcd(U₂), 2 * tbar_a - 1) = gcd(2 * tbar_a - 1, gcd(p, q + 1))`,
   - `gcd(gcd(W₁), 2 * u_c + 3) = gcd(2 * u_c + 3, gcd(p - 1, q))` and `gcd(gcd(W₂), 2 * r_c - 1) = gcd(2 * r_c - 1, gcd(p - 1, q))`.
3. **Exact Cross-Domain Joint GCD Laws and Universal Coprimality under `Coprime p q`**:
   - `gcd(gcd(U₁), gcd(W₁)) = gcd(gcd(2 * t_a + 1, 2 * u_c + 1), gcd(p, q))`,
   - `gcd(gcd(U₂), gcd(W₂)) = gcd(gcd(2 * tbar_a + 1, 2 * r_c + 1), gcd(p, q))`,
   - `gcd(gcd(U₁), gcd(W₂)) = gcd(gcd(2 * t_a + 1, 2 * r_c + 1), gcd(p, q))`,
   - `gcd(gcd(U₂), gcd(W₁)) = gcd(gcd(2 * tbar_a + 1, 2 * u_c + 1), gcd(p, q))`,
   - `Nat.Coprime p q → Nat.Coprime (gcd(U₁)) (gcd(W₁)) ∧ Nat.Coprime (gcd(U₂)) (gcd(W₂)) ∧ Nat.Coprime (gcd(U₁)) (gcd(W₂)) ∧ Nat.Coprime (gcd(U₂)) (gcd(W₁))`. -/
theorem doubled_cofactor_shift_cross_domain_joint_gcds_and_coprimality_of_lt_Q₃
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
    -- 1. Unshifted lattice decompositions and exact coordinate GCDs of U₁ + W₂ and U₂ + W₁
    ((((2 * w_a * b + Q₂) + (2 * v_c * d + P₂) = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c + 1) ∧
       (2 * s_a * b + Q₃) + (2 * z_c * d + P₃) = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c + 1)) ∧
      ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂) = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * u_c + 1) ∧
       (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃) = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * u_c + 1))) ∧
     (Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)) =
        Nat.gcd (2 * t_a + 1) (2 * r_c + 1) ∧
      Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)) =
        Nat.gcd (2 * tbar_a + 1) (2 * u_c + 1))) ∧
    -- 2. Single-vector shifted-remainder GCD laws
    (((Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * t_a + 1) =
         Nat.gcd (2 * t_a + 1) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * tbar_a + 1) =
         Nat.gcd (2 * tbar_a + 1) (Nat.gcd p q)) ∧
      (Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * u_c + 1) =
         Nat.gcd (2 * u_c + 1) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * r_c + 1) =
         Nat.gcd (2 * r_c + 1) (Nat.gcd p q))) ∧
     ((Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * t_a + 3) =
         Nat.gcd (2 * t_a + 3) (Nat.gcd p (q + 1)) ∧
       Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * tbar_a - 1) =
         Nat.gcd (2 * tbar_a - 1) (Nat.gcd p (q + 1))) ∧
      (Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * u_c + 3) =
         Nat.gcd (2 * u_c + 3) (Nat.gcd (p - 1) q) ∧
       Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * r_c - 1) =
         Nat.gcd (2 * r_c - 1) (Nat.gcd (p - 1) q)))) ∧
    -- 3. Exact cross-domain joint GCD laws and universal coprimality under Coprime p q
    (((Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
         (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) =
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * u_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
         (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
         Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * r_c + 1)) (Nat.gcd p q)) ∧
      (Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
         (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * r_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
         (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) =
         Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * u_c + 1)) (Nat.gcd p q))) ∧
     (Nat.Coprime p q →
       Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
         (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) ∧
       Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
         (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∧
       Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
         (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∧
       Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
         (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)))) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  let w_p := (P₂ * p) % Q₂
  let s_p := (P₃ * p) % Q₃
  let wbar_p := Q₂ - w_p
  let sbar_p := Q₃ - s_p
  let v_q := (Q₂ * q) % P₂
  let z_q := (Q₃ * q) % P₃
  have h_271 := doubled_remainder_cofactor_coord_bridge_and_two_of_three_law_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_2wab_Q : 2 * w_a * b + Q₂ = Q₂ * (2 * t_a + 1) + 2 * w_p := h_271.1.1.1.1
  have h_2sab_Q : 2 * s_a * b + Q₃ = Q₃ * (2 * t_a + 1) + 2 * s_p := h_271.1.1.1.2
  have h_2wbara_Q : 2 * wbar_a * b + Q₂ = Q₂ * (2 * tbar_a - 1) + 2 * wbar_p := h_271.1.1.2.1.1
  have h_2sbara_Q : 2 * sbar_a * b + Q₃ = Q₃ * (2 * tbar_a - 1) + 2 * sbar_p := h_271.1.1.2.1.2
  have h_2wcd_P : 2 * w_c * d + P₂ = P₂ * (2 * u_c + 1) + 2 * w_p := h_271.1.1.2.2.1.1
  have h_2scd_P : 2 * s_c * d + P₃ = P₃ * (2 * u_c + 1) + 2 * s_p := h_271.1.1.2.2.1.2
  have h_2vcd_P : 2 * v_c * d + P₂ = P₂ * (2 * r_c - 1) + 2 * v_q := h_271.1.1.2.2.2.1
  have h_2zcd_P : 2 * z_c * d + P₃ = P₃ * (2 * r_c - 1) + 2 * z_q := h_271.1.1.2.2.2.2
  clear h_271
  have h_272 := doubled_cofactor_convergent_shift_vectors_and_unconditional_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_Q : (2 * s_a * b + Q₃) * Q₂ = (2 * w_a * b + Q₂) * Q₃ + 2 * p := h_272.2.1.1.1
  have h_u2_Q : (2 * wbar_a * b + Q₂) * Q₃ = (2 * sbar_a * b + Q₃) * Q₂ + 2 * p := h_272.2.1.1.2.1
  have h_w1_P : (2 * s_c * d + P₃) * P₂ = (2 * w_c * d + P₂) * P₃ + 2 * q := h_272.2.1.1.2.2.1
  have h_w2_P : (2 * v_c * d + P₂) * P₃ = (2 * z_c * d + P₃) * P₂ + 2 * q := h_272.2.1.1.2.2.2
  have h_u1_P : (2 * s_a * b + Q₃) * P₂ + 1 = (2 * w_a * b + Q₂) * P₃ + 2 * b * q_a := h_272.2.1.2.1
  have h_u2_P : (2 * wbar_a * b + Q₂) * P₃ = (2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1 := h_272.2.1.2.2.1
  have h_w1_Q : (2 * s_c * d + P₃) * Q₂ = (2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1 := h_272.2.1.2.2.2.1
  have h_w2_Q : (2 * v_c * d + P₂) * Q₃ + 1 = (2 * z_c * d + P₃) * Q₂ + 2 * d * k_c := h_272.2.1.2.2.2.2
  have h_cop_2_u1 : Nat.Coprime 2 (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) := h_272.2.2.1.2.1
  have h_cop_2_u2 : Nat.Coprime 2 (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) := h_272.2.2.2.1.2.1
  have h_cop_2_w1 : Nat.Coprime 2 (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) := h_272.2.2.2.2.1.2.1
  have h_cop_2_w2 : Nat.Coprime 2 (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) := h_272.2.2.2.2.2.2.1
  clear h_272
  have h_273 := doubled_cofactor_shift_global_remainder_gcds_and_opposite_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_wbp : (2 * w_a * b + Q₂) + 2 * wbar_p = Q₂ * (2 * t_a + 3) := h_273.1.1.1.1
  have h_u1_sbp : (2 * s_a * b + Q₃) + 2 * sbar_p = Q₃ * (2 * t_a + 3) := h_273.1.1.1.2
  have h_u2_wp : (2 * wbar_a * b + Q₂) + 2 * w_p = Q₂ * (2 * tbar_a + 1) := h_273.1.1.2.1.1
  have h_u2_sp : (2 * sbar_a * b + Q₃) + 2 * s_p = Q₃ * (2 * tbar_a + 1) := h_273.1.1.2.1.2
  have h_w1_vq : (2 * w_c * d + P₂) + 2 * v_q = P₂ * (2 * u_c + 3) := h_273.1.1.2.2.1.1
  have h_w1_zq : (2 * s_c * d + P₃) + 2 * z_q = P₃ * (2 * u_c + 3) := h_273.1.1.2.2.1.2
  have h_w2_wp : (2 * v_c * d + P₂) + 2 * w_p = P₂ * (2 * r_c + 1) := h_273.1.1.2.2.2.1
  have h_w2_sp : (2 * z_c * d + P₃) + 2 * s_p = P₃ * (2 * r_c + 1) := h_273.1.1.2.2.2.2
  have h_gcd_u1_wp : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd w_p s_p) =
      Nat.gcd (2 * t_a + 1) (Nat.gcd p q) := h_273.2.1.1.1.1
  have h_gcd_u1_wbp : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (2 * t_a + 3) (Nat.gcd p (q + 1)) := h_273.2.1.1.1.2.1
  have h_gcd_u2_wp : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd w_p s_p) =
      Nat.gcd (2 * tbar_a + 1) (Nat.gcd p q) := h_273.2.1.1.1.2.2.1
  have h_gcd_u2_wbp : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (2 * tbar_a - 1) (Nat.gcd p (q + 1)) := h_273.2.1.1.1.2.2.2
  have h_gcd_w1_wp : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd w_p s_p) =
      Nat.gcd (2 * u_c + 1) (Nat.gcd p q) := h_273.2.1.1.2.1
  have h_gcd_w1_vq : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (Nat.gcd v_q z_q) =
      Nat.gcd (2 * u_c + 3) (Nat.gcd (p - 1) q) := h_273.2.1.1.2.2.1
  have h_gcd_w2_wp : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd w_p s_p) =
      Nat.gcd (2 * r_c + 1) (Nat.gcd p q) := h_273.2.1.1.2.2.2.1
  have h_gcd_w2_vq : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (Nat.gcd v_q z_q) =
      Nat.gcd (2 * r_c - 1) (Nat.gcd (p - 1) q) := h_273.2.1.1.2.2.2.2
  clear h_273
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_2tbar_pos : 1 ≤ 2 * tbar_a := le_trans htbar_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2tbar1 : 2 * tbar_a - 1 + 1 = 2 * tbar_a := Nat.sub_add_cancel h_2tbar_pos
  have h_2rc_pos : 1 ≤ 2 * r_c := le_trans hr_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2r1 : 2 * r_c - 1 + 1 = 2 * r_c := Nat.sub_add_cancel h_2rc_pos
  have h_ds := doubly_shifted_remainder_lattice_and_triple_coprime_factorization_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sum_2b : (2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b := h_ds.1.1.1
  have h_row_ta : 2 * b * q_a + (2 * t_a + 1) = 2 * q + 1 := h_ds.1.1.2.1
  have h_sum_2d : (2 * r_c - 1) + (2 * u_c + 1) = 2 * d := h_ds.1.1.2.2.1
  have h_col_rc : 2 * d * k_c + (2 * r_c - 1) = 2 * p - 1 := h_ds.1.1.2.2.2
  clear h_ds
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have h2p_ge : 1 ≤ 2 * p := le_trans hp_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h2p1_p1 : (2 * p - 1) + 1 = 2 * p := Nat.sub_add_cancel h2p_ge
  have h_pc : p_c = k_c + 1 := rfl
  have h_2dpc_uc : 2 * d * p_c + 1 = 2 * p + (2 * u_c + 1) := by
    calc 2 * d * p_c + 1
        = 2 * d * (k_c + 1) + 1 := by rw [h_pc]
      _ = 2 * d * k_c + 2 * d + 1 := by ring
      _ = 2 * d * k_c + ((2 * r_c - 1) + (2 * u_c + 1)) + 1 := by rw [← h_sum_2d]
      _ = (2 * d * k_c + (2 * r_c - 1)) + (2 * u_c + 1) + 1 := by ring
      _ = ((2 * p - 1) + 1) + (2 * u_c + 1) := by rw [h_col_rc]; ring
      _ = 2 * p + (2 * u_c + 1) := by rw [h2p1_p1]
  have h_2bqa1_tbar : 2 * b * (q_a + 1) + 1 = 2 * q + (2 * tbar_a + 1) := by
    calc 2 * b * (q_a + 1) + 1
        = 2 * b * q_a + 2 * b + 1 := by ring
      _ = 2 * b * q_a + ((2 * t_a + 1) + (2 * tbar_a - 1)) + 1 := by rw [← h_sum_2b]
      _ = (2 * b * q_a + (2 * t_a + 1)) + ((2 * tbar_a - 1) + 1) := by ring
      _ = (2 * q + 1) + 2 * tbar_a := by rw [h_row_ta, h_2tbar1]
      _ = 2 * q + (2 * tbar_a + 1) := by ring
  have h_2dkc_rc1 : 2 * d * k_c + (2 * r_c + 1) = 2 * p + 1 := by
    calc 2 * d * k_c + (2 * r_c + 1)
        = 2 * d * k_c + ((2 * r_c - 1 + 1) + 1) := by rw [h_2r1]
      _ = (2 * d * k_c + (2 * r_c - 1)) + 1 + 1 := by ring
      _ = ((2 * p - 1) + 1) + 1 := by rw [h_col_rc]
      _ = 2 * p + 1 := by rw [h2p1_p1]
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
  have h_gcd_sl2 : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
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
  -- 1. Unshifted lattice decompositions and exact coordinate GCDs of U₁ + W₂ and U₂ + W₁
  have h_u1w2_w : (2 * w_a * b + Q₂) + (2 * v_c * d + P₂) = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c + 1) := by
    apply Nat.add_right_cancel (m := 2 * w_p)
    calc ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) + 2 * w_p
        = (2 * w_a * b + Q₂) + ((2 * v_c * d + P₂) + 2 * w_p) := by ring
      _ = (Q₂ * (2 * t_a + 1) + 2 * w_p) + P₂ * (2 * r_c + 1) := by rw [h_2wab_Q, h_w2_wp]
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c + 1)) + 2 * w_p := by ring
  have h_u1w2_s : (2 * s_a * b + Q₃) + (2 * z_c * d + P₃) = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c + 1) := by
    apply Nat.add_right_cancel (m := 2 * s_p)
    calc ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)) + 2 * s_p
        = (2 * s_a * b + Q₃) + ((2 * z_c * d + P₃) + 2 * s_p) := by ring
      _ = (Q₃ * (2 * t_a + 1) + 2 * s_p) + P₃ * (2 * r_c + 1) := by rw [h_2sab_Q, h_w2_sp]
      _ = (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c + 1)) + 2 * s_p := by ring
  have h_u2w1_w : (2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂) = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * u_c + 1) := by
    apply Nat.add_right_cancel (m := 2 * w_p)
    calc ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)) + 2 * w_p
        = ((2 * wbar_a * b + Q₂) + 2 * w_p) + (2 * w_c * d + P₂) := by ring
      _ = Q₂ * (2 * tbar_a + 1) + (P₂ * (2 * u_c + 1) + 2 * w_p) := by rw [h_u2_wp, h_2wcd_P]
      _ = (Q₂ * (2 * tbar_a + 1) + P₂ * (2 * u_c + 1)) + 2 * w_p := by ring
  have h_u2w1_s : (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃) = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * u_c + 1) := by
    apply Nat.add_right_cancel (m := 2 * s_p)
    calc ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)) + 2 * s_p
        = ((2 * sbar_a * b + Q₃) + 2 * s_p) + (2 * s_c * d + P₃) := by ring
      _ = Q₃ * (2 * tbar_a + 1) + (P₃ * (2 * u_c + 1) + 2 * s_p) := by rw [h_u2_sp, h_2scd_P]
      _ = (Q₃ * (2 * tbar_a + 1) + P₃ * (2 * u_c + 1)) + 2 * s_p := by ring
  have h_gcd_u1w2 : Nat.gcd ((2 * w_a * b + Q₂) + (2 * v_c * d + P₂)) ((2 * s_a * b + Q₃) + (2 * z_c * d + P₃)) =
      Nat.gcd (2 * t_a + 1) (2 * r_c + 1) := by
    rw [h_u1w2_w, h_u1w2_s]
    exact h_gcd_sl2 (2 * t_a + 1) (2 * r_c + 1)
  have h_gcd_u2w1 : Nat.gcd ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)) ((2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)) =
      Nat.gcd (2 * tbar_a + 1) (2 * u_c + 1) := by
    rw [h_u2w1_w, h_u2w1_s]
    exact h_gcd_sl2 (2 * tbar_a + 1) (2 * u_c + 1)
  -- 2. Single-vector shifted-remainder GCD laws
  have h_single_pos : ∀ X Y B₂ B₃ R W S K : ℕ,
      X = B₂ * R + 2 * W →
      Y = B₃ * R + 2 * S →
      Nat.Coprime 2 (Nat.gcd X Y) →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd W S) = Nat.gcd R K →
      Nat.gcd (Nat.gcd X Y) R = Nat.gcd R K := by
    intro X Y B₂ B₃ R W S K hX hY h_odd hGK
    apply Nat.dvd_antisymm
    · have hX_dvd : Nat.gcd (Nat.gcd X Y) R ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left X Y)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) R ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right X Y)
      have hB₂R : Nat.gcd (Nat.gcd X Y) R ∣ B₂ * R :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) B₂
      have hB₃R : Nat.gcd (Nat.gcd X Y) R ∣ B₃ * R :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) B₃
      have h2W : Nat.gcd (Nat.gcd X Y) R ∣ 2 * W :=
        (Nat.dvd_add_right hB₂R).mp (hX ▸ hX_dvd)
      have h2S : Nat.gcd (Nat.gcd X Y) R ∣ 2 * S :=
        (Nat.dvd_add_right hB₃R).mp (hY ▸ hY_dvd)
      have h_cop2 : Nat.Coprime (Nat.gcd (Nat.gcd X Y) R) 2 :=
        (h_odd.of_dvd_right (Nat.gcd_dvd_left _ _)).symm
      have hWS : Nat.gcd (Nat.gcd X Y) R ∣ Nat.gcd W S :=
        Nat.dvd_gcd (h_cop2.dvd_of_dvd_mul_left h2W) (h_cop2.dvd_of_dvd_mul_left h2S)
      rw [← hGK]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hWS
    · have hR : Nat.gcd R K ∣ R := Nat.gcd_dvd_left R K
      have hG : Nat.gcd R K ∣ Nat.gcd X Y := by
        rw [← hGK]
        exact Nat.gcd_dvd_left (Nat.gcd X Y) (Nat.gcd W S)
      exact Nat.dvd_gcd hG hR
  have h_single_neg : ∀ X Y B₂ B₃ R W S K : ℕ,
      X + 2 * W = B₂ * R →
      Y + 2 * S = B₃ * R →
      Nat.Coprime 2 (Nat.gcd X Y) →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd W S) = Nat.gcd R K →
      Nat.gcd (Nat.gcd X Y) R = Nat.gcd R K := by
    intro X Y B₂ B₃ R W S K hX hY h_odd hGK
    apply Nat.dvd_antisymm
    · have hX_dvd : Nat.gcd (Nat.gcd X Y) R ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left X Y)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) R ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right X Y)
      have hB₂R : Nat.gcd (Nat.gcd X Y) R ∣ B₂ * R :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) B₂
      have hB₃R : Nat.gcd (Nat.gcd X Y) R ∣ B₃ * R :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) B₃
      have h2W : Nat.gcd (Nat.gcd X Y) R ∣ 2 * W :=
        (Nat.dvd_add_right hX_dvd).mp (hX.symm ▸ hB₂R)
      have h2S : Nat.gcd (Nat.gcd X Y) R ∣ 2 * S :=
        (Nat.dvd_add_right hY_dvd).mp (hY.symm ▸ hB₃R)
      have h_cop2 : Nat.Coprime (Nat.gcd (Nat.gcd X Y) R) 2 :=
        (h_odd.of_dvd_right (Nat.gcd_dvd_left _ _)).symm
      have hWS : Nat.gcd (Nat.gcd X Y) R ∣ Nat.gcd W S :=
        Nat.dvd_gcd (h_cop2.dvd_of_dvd_mul_left h2W) (h_cop2.dvd_of_dvd_mul_left h2S)
      rw [← hGK]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hWS
    · have hR : Nat.gcd R K ∣ R := Nat.gcd_dvd_left R K
      have hG : Nat.gcd R K ∣ Nat.gcd X Y := by
        rw [← hGK]
        exact Nat.gcd_dvd_left (Nat.gcd X Y) (Nat.gcd W S)
      exact Nat.dvd_gcd hG hR
  have h_sg_u1_ta1 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * t_a + 1) =
      Nat.gcd (2 * t_a + 1) (Nat.gcd p q) :=
    h_single_pos _ _ Q₂ Q₃ (2 * t_a + 1) w_p s_p (Nat.gcd p q) h_2wab_Q h_2sab_Q h_cop_2_u1 h_gcd_u1_wp
  have h_sg_u2_tbar1 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * tbar_a + 1) =
      Nat.gcd (2 * tbar_a + 1) (Nat.gcd p q) :=
    h_single_neg _ _ Q₂ Q₃ (2 * tbar_a + 1) w_p s_p (Nat.gcd p q) h_u2_wp h_u2_sp h_cop_2_u2 h_gcd_u2_wp
  have h_sg_w1_uc1 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * u_c + 1) =
      Nat.gcd (2 * u_c + 1) (Nat.gcd p q) :=
    h_single_pos _ _ P₂ P₃ (2 * u_c + 1) w_p s_p (Nat.gcd p q) h_2wcd_P h_2scd_P h_cop_2_w1 h_gcd_w1_wp
  have h_sg_w2_rc1 : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * r_c + 1) =
      Nat.gcd (2 * r_c + 1) (Nat.gcd p q) :=
    h_single_neg _ _ P₂ P₃ (2 * r_c + 1) w_p s_p (Nat.gcd p q) h_w2_wp h_w2_sp h_cop_2_w2 h_gcd_w2_wp
  have h_sg_u1_ta3 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * t_a + 3) =
      Nat.gcd (2 * t_a + 3) (Nat.gcd p (q + 1)) :=
    h_single_neg _ _ Q₂ Q₃ (2 * t_a + 3) wbar_p sbar_p (Nat.gcd p (q + 1)) h_u1_wbp h_u1_sbp h_cop_2_u1 h_gcd_u1_wbp
  have h_sg_u2_tbar_m1 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * tbar_a - 1) =
      Nat.gcd (2 * tbar_a - 1) (Nat.gcd p (q + 1)) :=
    h_single_pos _ _ Q₂ Q₃ (2 * tbar_a - 1) wbar_p sbar_p (Nat.gcd p (q + 1)) h_2wbara_Q h_2sbara_Q h_cop_2_u2 h_gcd_u2_wbp
  have h_sg_w1_uc3 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * u_c + 3) =
      Nat.gcd (2 * u_c + 3) (Nat.gcd (p - 1) q) :=
    h_single_neg _ _ P₂ P₃ (2 * u_c + 3) v_q z_q (Nat.gcd (p - 1) q) h_w1_vq h_w1_zq h_cop_2_w1 h_gcd_w1_vq
  have h_sg_w2_rc_m1 : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * r_c - 1) =
      Nat.gcd (2 * r_c - 1) (Nat.gcd (p - 1) q) :=
    h_single_pos _ _ P₂ P₃ (2 * r_c - 1) v_q z_q (Nat.gcd (p - 1) q) h_2vcd_P h_2zcd_P h_cop_2_w2 h_gcd_w2_vq
  -- 3. Exact cross-domain joint GCD laws and universal coprimality under Coprime p q
  have h_cross_gcd : ∀ G H R S K : ℕ,
      Nat.gcd G R = Nat.gcd R K →
      Nat.gcd H S = Nat.gcd S K →
      Nat.gcd G H ∣ R →
      Nat.gcd G H ∣ S →
      Nat.gcd G H = Nat.gcd (Nat.gcd R S) K := by
    intro G H R S K hGR hHS hR hS
    apply Nat.dvd_antisymm
    · have hG : Nat.gcd G H ∣ G := Nat.gcd_dvd_left G H
      have hGR_dvd : Nat.gcd G H ∣ Nat.gcd R K := hGR ▸ Nat.dvd_gcd hG hR
      exact Nat.dvd_gcd (Nat.dvd_gcd hR hS) (dvd_trans hGR_dvd (Nat.gcd_dvd_right R K))
    · have hRK : Nat.gcd (Nat.gcd R S) K ∣ Nat.gcd R K :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left R S)) (Nat.gcd_dvd_right _ _)
      have hSK : Nat.gcd (Nat.gcd R S) K ∣ Nat.gcd S K :=
        Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right R S)) (Nat.gcd_dvd_right _ _)
      rw [← hGR] at hRK
      rw [← hHS] at hSK
      exact Nat.dvd_gcd (dvd_trans hRK (Nat.gcd_dvd_left G R)) (dvd_trans hSK (Nat.gcd_dvd_left H S))
  have h_elim_u1w1_ta : (2 * w_a * b + Q₂) * P₃ + (2 * s_c * d + P₃) * P₂ =
      ((2 * s_a * b + Q₃) * P₂ + (2 * w_c * d + P₂) * P₃) + (2 * t_a + 1) := by
    apply Nat.add_right_cancel (m := 2 * b * q_a)
    calc ((2 * w_a * b + Q₂) * P₃ + (2 * s_c * d + P₃) * P₂) + 2 * b * q_a
        = ((2 * w_a * b + Q₂) * P₃ + 2 * b * q_a) + (2 * s_c * d + P₃) * P₂ := by ring
      _ = ((2 * s_a * b + Q₃) * P₂ + 1) + ((2 * w_c * d + P₂) * P₃ + 2 * q) := by rw [← h_u1_P, h_w1_P]
      _ = (2 * s_a * b + Q₃) * P₂ + (2 * w_c * d + P₂) * P₃ + (2 * q + 1) := by ring
      _ = (2 * s_a * b + Q₃) * P₂ + (2 * w_c * d + P₂) * P₃ + (2 * b * q_a + (2 * t_a + 1)) := by
          rw [← h_row_ta]
      _ = (((2 * s_a * b + Q₃) * P₂ + (2 * w_c * d + P₂) * P₃) + (2 * t_a + 1)) + 2 * b * q_a := by ring
  have h_elim_u1w1_uc : (2 * w_a * b + Q₂) * Q₃ + (2 * s_c * d + P₃) * Q₂ =
      ((2 * s_a * b + Q₃) * Q₂ + (2 * w_c * d + P₂) * Q₃) + (2 * u_c + 1) := by
    apply Nat.add_right_cancel (m := 2 * p)
    calc ((2 * w_a * b + Q₂) * Q₃ + (2 * s_c * d + P₃) * Q₂) + 2 * p
        = ((2 * w_a * b + Q₂) * Q₃ + 2 * p) + ((2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1) := by
          rw [h_w1_Q]; ring
      _ = (2 * s_a * b + Q₃) * Q₂ + (2 * w_c * d + P₂) * Q₃ + (2 * d * p_c + 1) := by
          rw [← h_u1_Q]; ring
      _ = (2 * s_a * b + Q₃) * Q₂ + (2 * w_c * d + P₂) * Q₃ + (2 * p + (2 * u_c + 1)) := by
          rw [h_2dpc_uc]
      _ = (((2 * s_a * b + Q₃) * Q₂ + (2 * w_c * d + P₂) * Q₃) + (2 * u_c + 1)) + 2 * p := by ring
  have h_elim_u2w2_tbar : (2 * wbar_a * b + Q₂) * P₃ + (2 * z_c * d + P₃) * P₂ =
      ((2 * sbar_a * b + Q₃) * P₂ + (2 * v_c * d + P₂) * P₃) + (2 * tbar_a + 1) := by
    apply Nat.add_right_cancel (m := 2 * q)
    calc ((2 * wbar_a * b + Q₂) * P₃ + (2 * z_c * d + P₃) * P₂) + 2 * q
        = ((2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1) + ((2 * z_c * d + P₃) * P₂ + 2 * q) := by
          rw [h_u2_P]; ring
      _ = (2 * sbar_a * b + Q₃) * P₂ + (2 * v_c * d + P₂) * P₃ + (2 * b * (q_a + 1) + 1) := by
          rw [← h_w2_P]; ring
      _ = (2 * sbar_a * b + Q₃) * P₂ + (2 * v_c * d + P₂) * P₃ + (2 * q + (2 * tbar_a + 1)) := by
          rw [h_2bqa1_tbar]
      _ = (((2 * sbar_a * b + Q₃) * P₂ + (2 * v_c * d + P₂) * P₃) + (2 * tbar_a + 1)) + 2 * q := by ring
  have h_elim_u2w2_rc : (2 * wbar_a * b + Q₂) * Q₃ + (2 * z_c * d + P₃) * Q₂ =
      ((2 * sbar_a * b + Q₃) * Q₂ + (2 * v_c * d + P₂) * Q₃) + (2 * r_c + 1) := by
    apply Nat.add_right_cancel (m := 2 * d * k_c)
    calc ((2 * wbar_a * b + Q₂) * Q₃ + (2 * z_c * d + P₃) * Q₂) + 2 * d * k_c
        = (2 * wbar_a * b + Q₂) * Q₃ + ((2 * z_c * d + P₃) * Q₂ + 2 * d * k_c) := by ring
      _ = ((2 * sbar_a * b + Q₃) * Q₂ + 2 * p) + ((2 * v_c * d + P₂) * Q₃ + 1) := by
          rw [h_u2_Q, ← h_w2_Q]
      _ = ((2 * sbar_a * b + Q₃) * Q₂ + (2 * v_c * d + P₂) * Q₃) + (2 * p + 1) := by ring
      _ = ((2 * sbar_a * b + Q₃) * Q₂ + (2 * v_c * d + P₂) * Q₃) + (2 * d * k_c + (2 * r_c + 1)) := by
          rw [← h_2dkc_rc1]
      _ = (((2 * sbar_a * b + Q₃) * Q₂ + (2 * v_c * d + P₂) * Q₃) + (2 * r_c + 1)) + 2 * d * k_c := by ring
  have h_dvd_from_elim : ∀ X₁ Y₁ X₂ Y₂ A₁ B₁ A₂ B₂ R : ℕ,
      X₁ * A₁ + Y₂ * B₁ = (Y₁ * A₂ + X₂ * B₂) + R →
      Nat.gcd (Nat.gcd X₁ Y₁) (Nat.gcd X₂ Y₂) ∣ R := by
    intro X₁ Y₁ X₂ Y₂ A₁ B₁ A₂ B₂ R h_eq
    have hX₁ : Nat.gcd (Nat.gcd X₁ Y₁) (Nat.gcd X₂ Y₂) ∣ X₁ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left X₁ Y₁)
    have hY₁ : Nat.gcd (Nat.gcd X₁ Y₁) (Nat.gcd X₂ Y₂) ∣ Y₁ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right X₁ Y₁)
    have hX₂ : Nat.gcd (Nat.gcd X₁ Y₁) (Nat.gcd X₂ Y₂) ∣ X₂ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left X₂ Y₂)
    have hY₂ : Nat.gcd (Nat.gcd X₁ Y₁) (Nat.gcd X₂ Y₂) ∣ Y₂ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right X₂ Y₂)
    have hL : Nat.gcd (Nat.gcd X₁ Y₁) (Nat.gcd X₂ Y₂) ∣ X₁ * A₁ + Y₂ * B₁ :=
      dvd_add (dvd_mul_of_dvd_left hX₁ A₁) (dvd_mul_of_dvd_left hY₂ B₁)
    have hR : Nat.gcd (Nat.gcd X₁ Y₁) (Nat.gcd X₂ Y₂) ∣ Y₁ * A₂ + X₂ * B₂ :=
      dvd_add (dvd_mul_of_dvd_left hY₁ A₂) (dvd_mul_of_dvd_left hX₂ B₂)
    exact (Nat.dvd_add_right hR).mp (h_eq ▸ hL)
  have h_dvd_from_sum : ∀ X₁ Y₁ X₂ Y₂ R S : ℕ,
      Nat.gcd (X₁ + X₂) (Y₁ + Y₂) = Nat.gcd R S →
      Nat.gcd (Nat.gcd X₁ Y₁) (Nat.gcd X₂ Y₂) ∣ R ∧
      Nat.gcd (Nat.gcd X₁ Y₁) (Nat.gcd X₂ Y₂) ∣ S := by
    intro X₁ Y₁ X₂ Y₂ R S h_sum
    have hX₁ : Nat.gcd (Nat.gcd X₁ Y₁) (Nat.gcd X₂ Y₂) ∣ X₁ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left X₁ Y₁)
    have hY₁ : Nat.gcd (Nat.gcd X₁ Y₁) (Nat.gcd X₂ Y₂) ∣ Y₁ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right X₁ Y₁)
    have hX₂ : Nat.gcd (Nat.gcd X₁ Y₁) (Nat.gcd X₂ Y₂) ∣ X₂ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left X₂ Y₂)
    have hY₂ : Nat.gcd (Nat.gcd X₁ Y₁) (Nat.gcd X₂ Y₂) ∣ Y₂ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right X₂ Y₂)
    have hRS : Nat.gcd (Nat.gcd X₁ Y₁) (Nat.gcd X₂ Y₂) ∣ Nat.gcd R S := by
      rw [← h_sum]
      exact Nat.dvd_gcd (dvd_add hX₁ hX₂) (dvd_add hY₁ hY₂)
    exact ⟨dvd_trans hRS (Nat.gcd_dvd_left R S), dvd_trans hRS (Nat.gcd_dvd_right R S)⟩
  have h_jg_u1_w1 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
      (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) =
      Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * u_c + 1)) (Nat.gcd p q) :=
    h_cross_gcd _ _ (2 * t_a + 1) (2 * u_c + 1) (Nat.gcd p q) h_sg_u1_ta1 h_sg_w1_uc1
      (h_dvd_from_elim _ _ _ _ P₃ P₂ P₂ P₃ (2 * t_a + 1) h_elim_u1w1_ta)
      (h_dvd_from_elim _ _ _ _ Q₃ Q₂ Q₂ Q₃ (2 * u_c + 1) h_elim_u1w1_uc)
  have h_jg_u2_w2 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
      Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * r_c + 1)) (Nat.gcd p q) :=
    h_cross_gcd _ _ (2 * tbar_a + 1) (2 * r_c + 1) (Nat.gcd p q) h_sg_u2_tbar1 h_sg_w2_rc1
      (h_dvd_from_elim _ _ _ _ P₃ P₂ P₂ P₃ (2 * tbar_a + 1) h_elim_u2w2_tbar)
      (h_dvd_from_elim _ _ _ _ Q₃ Q₂ Q₂ Q₃ (2 * r_c + 1) h_elim_u2w2_rc)
  have h_jg_u1_w2 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
      Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * r_c + 1)) (Nat.gcd p q) :=
    h_cross_gcd _ _ (2 * t_a + 1) (2 * r_c + 1) (Nat.gcd p q) h_sg_u1_ta1 h_sg_w2_rc1
      (h_dvd_from_sum _ _ _ _ (2 * t_a + 1) (2 * r_c + 1) h_gcd_u1w2).1
      (h_dvd_from_sum _ _ _ _ (2 * t_a + 1) (2 * r_c + 1) h_gcd_u1w2).2
  have h_jg_u2_w1 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
      (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) =
      Nat.gcd (Nat.gcd (2 * tbar_a + 1) (2 * u_c + 1)) (Nat.gcd p q) :=
    h_cross_gcd _ _ (2 * tbar_a + 1) (2 * u_c + 1) (Nat.gcd p q) h_sg_u2_tbar1 h_sg_w1_uc1
      (h_dvd_from_sum _ _ _ _ (2 * tbar_a + 1) (2 * u_c + 1) h_gcd_u2w1).1
      (h_dvd_from_sum _ _ _ _ (2 * tbar_a + 1) (2 * u_c + 1) h_gcd_u2w1).2
  have h_cop_all : Nat.Coprime p q →
      Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
        (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) ∧
      Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
        (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∧
      Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
        (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∧
      Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
        (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) := by
    intro hpq
    have hpq1 : Nat.gcd p q = 1 := hpq.gcd_eq_one
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Nat.Coprime, h_jg_u1_w1, hpq1, Nat.gcd_one_right]
    · rw [Nat.Coprime, h_jg_u2_w2, hpq1, Nat.gcd_one_right]
    · rw [Nat.Coprime, h_jg_u1_w2, hpq1, Nat.gcd_one_right]
    · rw [Nat.Coprime, h_jg_u2_w1, hpq1, Nat.gcd_one_right]
  exact ⟨⟨⟨⟨h_u1w2_w, h_u1w2_s⟩, ⟨h_u2w1_w, h_u2w1_s⟩⟩, ⟨h_gcd_u1w2, h_gcd_u2w1⟩⟩,
         ⟨⟨⟨h_sg_u1_ta1, h_sg_u2_tbar1⟩, ⟨h_sg_w1_uc1, h_sg_w2_rc1⟩⟩,
          ⟨⟨h_sg_u1_ta3, h_sg_u2_tbar_m1⟩, ⟨h_sg_w1_uc3, h_sg_w2_rc_m1⟩⟩⟩,
         ⟨⟨⟨h_jg_u1_w1, h_jg_u2_w2⟩, ⟨h_jg_u1_w2, h_jg_u2_w1⟩⟩, h_cop_all⟩⟩

/-- **Doubled-Cofactor Convergent-Shift Unimodular Inversion and Exact Coordinate GCDs (Theorem 277)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Unimodular `SL₂(ℤ)` Global Inversion Identities of `U₁, U₂, W₁, W₂`**:
   - `(2 * w_a * b + Q₂) + 2 * b * q_a * Q₂ = 2 * p * P₂ + Q₂` and `(2 * s_a * b + Q₃) + 2 * b * q_a * Q₃ = 2 * p * P₃ + Q₃`,
   - `1 ≤ q_a`, `(2 * w_a * b + Q₂) + (2 * b * q_a - 1) * Q₂ = 2 * p * P₂`, and `(2 * s_a * b + Q₃) + (2 * b * q_a - 1) * Q₃ = 2 * p * P₃`,
   - `(2 * wbar_a * b + Q₂) + 2 * p * P₂ = (2 * b * (q_a + 1) + 1) * Q₂` and `(2 * sbar_a * b + Q₃) + 2 * p * P₃ = (2 * b * (q_a + 1) + 1) * Q₃`,
   - `(2 * w_c * d + P₂) + 2 * q * Q₂ = (2 * d * p_c + 1) * P₂` and `(2 * s_c * d + P₃) + 2 * q * Q₃ = (2 * d * p_c + 1) * P₃`,
   - `(2 * v_c * d + P₂) + 2 * d * k_c * P₂ = 2 * q * Q₂ + P₂` and `(2 * z_c * d + P₃) + 2 * d * k_c * P₃ = 2 * q * Q₃ + P₃`.
2. **Exact Single-Vector Coordinate GCD Formulas for `U₁, U₂, W₁, W₂`**:
   - `gcd(2 * w_a * b + Q₂, 2 * s_a * b + Q₃) = gcd(p, 2 * b * q_a - 1)` and `gcd(2 * w_a * b + Q₂, 2 * s_a * b + Q₃) = gcd(a, 2 * b * q_a - 1)`,
   - `gcd(2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃) = gcd(p, 2 * b * (q_a + 1) + 1)` and `gcd(2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃) = gcd(a, 2 * b * (q_a + 1) + 1)`,
   - `gcd(2 * w_c * d + P₂, 2 * s_c * d + P₃) = gcd(q, 2 * d * p_c + 1)` and `gcd(2 * w_c * d + P₂, 2 * s_c * d + P₃) = gcd(c, 2 * d * p_c + 1)`,
   - `gcd(2 * v_c * d + P₂, 2 * z_c * d + P₃) ∣ c`, `(k_c = 0 → Coprime (2 * v_c * d + P₂) (2 * z_c * d + P₃))`, and `(1 ≤ k_c → gcd(2 * v_c * d + P₂, 2 * z_c * d + P₃) = gcd(q, 2 * d * k_c - 1) ∧ gcd(2 * v_c * d + P₂, 2 * z_c * d + P₃) = gcd(c, 2 * d * k_c - 1))`.
3. **Exact Opposite-Pair Joint GCD Laws for `(U₁, U₂)` and `(W₁, W₂)`**:
   - `gcd(2 * b * q_a - 1, 2 * b * (q_a + 1) + 1) = gcd(b + 1, 2 * q_a + 1)`,
   - `gcd(gcd(2 * w_a * b + Q₂, 2 * s_a * b + Q₃), gcd(2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)) = gcd(a, gcd(b + 1, 2 * q_a + 1))` and `= gcd(p, gcd(b + 1, 2 * q_a + 1))`,
   - `gcd(gcd(2 * w_c * d + P₂, 2 * s_c * d + P₃), gcd(2 * v_c * d + P₂, 2 * z_c * d + P₃)) = gcd(c, gcd(d + 1, 2 * k_c + 1))` and `= gcd(q, gcd(d + 1, 2 * k_c + 1))`.
4. **Universal Lattice Cross-Determinants and Strict Midpoint Non-Collinearity**:
   - For all `x y : ℕ`:
     - `(2 * s_a * b + Q₃) * (Q₂ * x + P₂ * y) = (2 * w_a * b + Q₂) * (Q₃ * x + P₃ * y) + 2 * p * x + (2 * b * q_a - 1) * y`,
     - `(2 * wbar_a * b + Q₂) * (Q₃ * x + P₃ * y) = (2 * sbar_a * b + Q₃) * (Q₂ * x + P₂ * y) + 2 * p * x + (2 * b * (q_a + 1) + 1) * y`,
     - `(2 * s_c * d + P₃) * (Q₂ * x + P₂ * y) = (2 * w_c * d + P₂) * (Q₃ * x + P₃ * y) + (2 * d * p_c + 1) * x + 2 * q * y`,
     - `(2 * v_c * d + P₂) * (Q₃ * x + P₃ * y) + x = (2 * z_c * d + P₃) * (Q₂ * x + P₂ * y) + 2 * d * k_c * x + 2 * q * y`,
   - And at `M = (Q₂ * b + P₂ * d, Q₃ * b + P₃ * d)`:
     - `(2 * s_a * b + Q₃) * (Q₂ * b + P₂ * d) = (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * b * p + d * (2 * b * q_a - 1)`,
     - `(2 * v_c * d + P₂) * (Q₃ * b + P₃ * d) = (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + (2 * d * q - b) + 2 * b * d * k_c`,
     - `(2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) < (2 * v_c * d + P₂) * (Q₃ * b + P₃ * d)`. -/
theorem doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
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
    -- 1. Unimodular SL₂(ℤ) global inversion identities of U₁, U₂, W₁, W₂
    ((((2 * w_a * b + Q₂) + 2 * b * q_a * Q₂ = 2 * p * P₂ + Q₂ ∧
       (2 * s_a * b + Q₃) + 2 * b * q_a * Q₃ = 2 * p * P₃ + Q₃) ∧
      (1 ≤ q_a ∧
       (2 * w_a * b + Q₂) + (2 * b * q_a - 1) * Q₂ = 2 * p * P₂ ∧
       (2 * s_a * b + Q₃) + (2 * b * q_a - 1) * Q₃ = 2 * p * P₃)) ∧
     (((2 * wbar_a * b + Q₂) + 2 * p * P₂ = (2 * b * (q_a + 1) + 1) * Q₂ ∧
       (2 * sbar_a * b + Q₃) + 2 * p * P₃ = (2 * b * (q_a + 1) + 1) * Q₃) ∧
      (((2 * w_c * d + P₂) + 2 * q * Q₂ = (2 * d * p_c + 1) * P₂ ∧
        (2 * s_c * d + P₃) + 2 * q * Q₃ = (2 * d * p_c + 1) * P₃) ∧
       ((2 * v_c * d + P₂) + 2 * d * k_c * P₂ = 2 * q * Q₂ + P₂ ∧
        (2 * z_c * d + P₃) + 2 * d * k_c * P₃ = 2 * q * Q₃ + P₃)))) ∧
    -- 2. Exact single-vector coordinate GCD formulas for U₁, U₂, W₁, W₂
    (((Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) = Nat.gcd p (2 * b * q_a - 1) ∧
       Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) = Nat.gcd a (2 * b * q_a - 1)) ∧
      (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) = Nat.gcd p (2 * b * (q_a + 1) + 1) ∧
       Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) = Nat.gcd a (2 * b * (q_a + 1) + 1))) ∧
     ((Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) = Nat.gcd q (2 * d * p_c + 1) ∧
       Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) = Nat.gcd c (2 * d * p_c + 1)) ∧
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ c ∧
       (k_c = 0 → Nat.Coprime (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∧
       (1 ≤ k_c →
         Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) = Nat.gcd q (2 * d * k_c - 1) ∧
         Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) = Nat.gcd c (2 * d * k_c - 1))))) ∧
    -- 3. Exact opposite-pair joint GCD laws for (U₁, U₂) and (W₁, W₂)
    ((Nat.gcd (2 * b * q_a - 1) (2 * b * (q_a + 1) + 1) = Nat.gcd (b + 1) (2 * q_a + 1) ∧
      Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
        (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) =
        Nat.gcd a (Nat.gcd (b + 1) (2 * q_a + 1)) ∧
      Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
        (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) =
        Nat.gcd p (Nat.gcd (b + 1) (2 * q_a + 1))) ∧
     (Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
        (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
        Nat.gcd c (Nat.gcd (d + 1) (2 * k_c + 1)) ∧
      Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
        (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
        Nat.gcd q (Nat.gcd (d + 1) (2 * k_c + 1)))) ∧
    -- 4. Universal lattice cross-determinants and strict midpoint non-collinearity
    (((∀ x y : ℕ,
         (2 * s_a * b + Q₃) * (Q₂ * x + P₂ * y) =
         (2 * w_a * b + Q₂) * (Q₃ * x + P₃ * y) + 2 * p * x + (2 * b * q_a - 1) * y) ∧
      (∀ x y : ℕ,
         (2 * wbar_a * b + Q₂) * (Q₃ * x + P₃ * y) =
         (2 * sbar_a * b + Q₃) * (Q₂ * x + P₂ * y) + 2 * p * x + (2 * b * (q_a + 1) + 1) * y) ∧
      (∀ x y : ℕ,
         (2 * s_c * d + P₃) * (Q₂ * x + P₂ * y) =
         (2 * w_c * d + P₂) * (Q₃ * x + P₃ * y) + (2 * d * p_c + 1) * x + 2 * q * y) ∧
      (∀ x y : ℕ,
         (2 * v_c * d + P₂) * (Q₃ * x + P₃ * y) + x =
         (2 * z_c * d + P₃) * (Q₂ * x + P₂ * y) + 2 * d * k_c * x + 2 * q * y)) ∧
     ((2 * s_a * b + Q₃) * (Q₂ * b + P₂ * d) =
        (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * b * p + d * (2 * b * q_a - 1) ∧
      (2 * v_c * d + P₂) * (Q₃ * b + P₃ * d) =
        (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + (2 * d * q - b) + 2 * b * d * k_c ∧
      (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) <
        (2 * v_c * d + P₂) * (Q₃ * b + P₃ * d))) := by
  intro q q_a w_a s_a wbar_a sbar_a k_c p_c v_c z_c w_c s_c hq_fac
  let w_p := (P₂ * p) % Q₂
  let s_p := (P₃ * p) % Q₃
  let t_a := q - b * q_a
  let tbar_a := b * (q_a + 1) - q
  let u_c := d * p_c - p
  let r_c := p - d * k_c
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  obtain ⟨⟨hq_P₂, hq_P₃⟩, _, _⟩ :=
    floor_eq_div_even_and_odd_of_lt_Q₃ hQ₂ hQ₃ hα_lo hα_hi h_det3 hp_lt
  change q = (P₂ * p) / Q₂ at hq_P₂
  change q = (P₃ * p) / Q₃ at hq_P₃
  have h_P₂p : P₂ * p = Q₂ * q + w_p := by
    have h := (Nat.div_add_mod (P₂ * p) Q₂).symm
    rwa [← hq_P₂] at h
  have h_P₃p : P₃ * p = Q₃ * q + s_p := by
    have h := (Nat.div_add_mod (P₃ * p) Q₃).symm
    rwa [← hq_P₃] at h
  clear hq_P₂ hq_P₃
  have h_271 := doubled_remainder_cofactor_coord_bridge_and_two_of_three_law_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_2wab_Q : 2 * w_a * b + Q₂ = Q₂ * (2 * t_a + 1) + 2 * w_p := h_271.1.1.1.1
  have h_2sab_Q : 2 * s_a * b + Q₃ = Q₃ * (2 * t_a + 1) + 2 * s_p := h_271.1.1.1.2
  have h_2wcd_P : 2 * w_c * d + P₂ = P₂ * (2 * u_c + 1) + 2 * w_p := h_271.1.1.2.2.1.1
  have h_2scd_P : 2 * s_c * d + P₃ = P₃ * (2 * u_c + 1) + 2 * s_p := h_271.1.1.2.2.1.2
  clear h_271
  have h_272 := doubled_cofactor_convergent_shift_vectors_and_unconditional_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1_Q : (2 * s_a * b + Q₃) * Q₂ = (2 * w_a * b + Q₂) * Q₃ + 2 * p := h_272.2.1.1.1
  have h_u2_Q : (2 * wbar_a * b + Q₂) * Q₃ = (2 * sbar_a * b + Q₃) * Q₂ + 2 * p := h_272.2.1.1.2.1
  have h_w1_P : (2 * s_c * d + P₃) * P₂ = (2 * w_c * d + P₂) * P₃ + 2 * q := h_272.2.1.1.2.2.1
  have h_w2_P : (2 * v_c * d + P₂) * P₃ = (2 * z_c * d + P₃) * P₂ + 2 * q := h_272.2.1.1.2.2.2
  have h_u1_P : (2 * s_a * b + Q₃) * P₂ + 1 = (2 * w_a * b + Q₂) * P₃ + 2 * b * q_a := h_272.2.1.2.1
  have h_u2_P : (2 * wbar_a * b + Q₂) * P₃ = (2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1 := h_272.2.1.2.2.1
  have h_w1_Q : (2 * s_c * d + P₃) * Q₂ = (2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1 := h_272.2.1.2.2.2.1
  have h_w2_Q : (2 * v_c * d + P₂) * Q₃ + 1 = (2 * z_c * d + P₃) * Q₂ + 2 * d * k_c := h_272.2.1.2.2.2.2
  have h_cop_u1_2 : Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) 2 := h_272.2.2.1.2.1.symm
  have h_cop_u2_2 : Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) 2 := h_272.2.2.2.1.2.1.symm
  have h_cop_w1_2 : Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) 2 := h_272.2.2.2.2.1.2.1.symm
  have h_cop_w2_2 : Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) 2 := h_272.2.2.2.2.2.2.1.symm
  have h_cop_u1_b : Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) b := h_272.2.2.1.2.2
  have h_cop_u2_b : Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) b := h_272.2.2.2.1.2.2
  have h_cop_w1_d : Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) d := h_272.2.2.2.2.1.2.2
  have h_cop_w2_d : Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) d := h_272.2.2.2.2.2.2.2
  clear h_272
  have h_273 := doubled_cofactor_shift_global_remainder_gcds_and_opposite_determinants_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u2_wp : (2 * wbar_a * b + Q₂) + 2 * w_p = Q₂ * (2 * tbar_a + 1) := h_273.1.1.2.1.1
  have h_u2_sp : (2 * sbar_a * b + Q₃) + 2 * s_p = Q₃ * (2 * tbar_a + 1) := h_273.1.1.2.1.2
  have h_w2_wp : (2 * v_c * d + P₂) + 2 * w_p = P₂ * (2 * r_c + 1) := h_273.1.1.2.2.2.1
  have h_w2_sp : (2 * z_c * d + P₃) + 2 * s_p = P₃ * (2 * r_c + 1) := h_273.1.1.2.2.2.2
  have h_sum_u1u2_w : (2 * w_a * b + Q₂) + (2 * wbar_a * b + Q₂) = 2 * (b + 1) * Q₂ := h_273.2.2.1.1.1
  have h_sum_u1u2_s : (2 * s_a * b + Q₃) + (2 * sbar_a * b + Q₃) = 2 * (b + 1) * Q₃ := h_273.2.2.1.1.2
  have h_sum_w1w2_w : (2 * w_c * d + P₂) + (2 * v_c * d + P₂) = 2 * (d + 1) * P₂ := h_273.2.2.1.2.1
  have h_sum_w1w2_s : (2 * s_c * d + P₃) + (2 * z_c * d + P₃) = 2 * (d + 1) * P₃ := h_273.2.2.1.2.2
  have h_dvd_u1u2_opp : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
      (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) ∣ Nat.gcd (b + 1) (2 * q_a + 1) :=
    h_273.2.2.2.2.1
  have h_dvd_w1w2_opp : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∣ Nat.gcd (d + 1) (2 * k_c + 1) :=
    h_273.2.2.2.2.2
  clear h_273
  have h_ds := doubly_shifted_remainder_lattice_and_triple_coprime_factorization_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_sum_2b : (2 * t_a + 1) + (2 * tbar_a - 1) = 2 * b := h_ds.1.1.1
  have h_row_ta : 2 * b * q_a + (2 * t_a + 1) = 2 * q + 1 := h_ds.1.1.2.1
  have h_sum_2d : (2 * r_c - 1) + (2 * u_c + 1) = 2 * d := h_ds.1.1.2.2.1
  have h_col_rc : 2 * d * k_c + (2 * r_c - 1) = 2 * p - 1 := h_ds.1.1.2.2.2
  clear h_ds
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_2tbar_pos : 1 ≤ 2 * tbar_a := le_trans htbar_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2tbar1 : 2 * tbar_a - 1 + 1 = 2 * tbar_a := Nat.sub_add_cancel h_2tbar_pos
  have h_2rc_pos : 1 ≤ 2 * r_c := le_trans hr_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2r1 : 2 * r_c - 1 + 1 = 2 * r_c := Nat.sub_add_cancel h_2rc_pos
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have h2p_ge : 1 ≤ 2 * p := le_trans hp_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h2p1_p1 : (2 * p - 1) + 1 = 2 * p := Nat.sub_add_cancel h2p_ge
  have h_pc : p_c = k_c + 1 := rfl
  have h_2dpc_uc : 2 * d * p_c + 1 = 2 * p + (2 * u_c + 1) := by
    calc 2 * d * p_c + 1
        = 2 * d * (k_c + 1) + 1 := by rw [h_pc]
      _ = 2 * d * k_c + 2 * d + 1 := by ring
      _ = 2 * d * k_c + ((2 * r_c - 1) + (2 * u_c + 1)) + 1 := by rw [← h_sum_2d]
      _ = (2 * d * k_c + (2 * r_c - 1)) + 1 + (2 * u_c + 1) := by ring
      _ = ((2 * p - 1) + 1) + (2 * u_c + 1) := by rw [h_col_rc]
      _ = 2 * p + (2 * u_c + 1) := by rw [h2p1_p1]
  have h_2bqa1_tbar : 2 * b * (q_a + 1) + 1 = 2 * q + (2 * tbar_a + 1) := by
    calc 2 * b * (q_a + 1) + 1
        = 2 * b * q_a + 2 * b + 1 := by ring
      _ = 2 * b * q_a + ((2 * t_a + 1) + (2 * tbar_a - 1)) + 1 := by rw [← h_sum_2b]
      _ = (2 * b * q_a + (2 * t_a + 1)) + (2 * tbar_a - 1 + 1) := by ring
      _ = (2 * q + 1) + 2 * tbar_a := by rw [h_row_ta, h_2tbar1]
      _ = 2 * q + (2 * tbar_a + 1) := by ring
  have h_2dkc_rc1 : 2 * d * k_c + (2 * r_c + 1) = 2 * p + 1 := by
    calc 2 * d * k_c + (2 * r_c + 1)
        = 2 * d * k_c + (2 * r_c - 1 + 1 + 1) := by rw [h_2r1]
      _ = (2 * d * k_c + (2 * r_c - 1)) + 1 + 1 := by ring
      _ = (2 * p - 1 + 1) + 1 := by rw [h_col_rc]
      _ = 2 * p + 1 := by rw [h2p1_p1]
  -- 1. Unimodular SL₂(ℤ) global inversion identities
  have h_inv_u1_w0 : (2 * w_a * b + Q₂) + 2 * b * q_a * Q₂ = 2 * p * P₂ + Q₂ := by
    calc (2 * w_a * b + Q₂) + 2 * b * q_a * Q₂
        = (Q₂ * (2 * t_a + 1) + 2 * w_p) + 2 * b * q_a * Q₂ := by rw [h_2wab_Q]
      _ = Q₂ * (2 * b * q_a + (2 * t_a + 1)) + 2 * w_p := by ring
      _ = Q₂ * (2 * q + 1) + 2 * w_p := by rw [h_row_ta]
      _ = 2 * (Q₂ * q + w_p) + Q₂ := by ring
      _ = 2 * (P₂ * p) + Q₂ := by rw [← h_P₂p]
      _ = 2 * p * P₂ + Q₂ := by ring
  have h_inv_u1_s0 : (2 * s_a * b + Q₃) + 2 * b * q_a * Q₃ = 2 * p * P₃ + Q₃ := by
    calc (2 * s_a * b + Q₃) + 2 * b * q_a * Q₃
        = (Q₃ * (2 * t_a + 1) + 2 * s_p) + 2 * b * q_a * Q₃ := by rw [h_2sab_Q]
      _ = Q₃ * (2 * b * q_a + (2 * t_a + 1)) + 2 * s_p := by ring
      _ = Q₃ * (2 * q + 1) + 2 * s_p := by rw [h_row_ta]
      _ = 2 * (Q₃ * q + s_p) + Q₃ := by ring
      _ = 2 * (P₃ * p) + Q₃ := by rw [← h_P₃p]
      _ = 2 * p * P₃ + Q₃ := by ring
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (by
    rw [hp_fac, h0, zero_mul]
    exact dvd_zero Q₂))
  have hqa_pos : 1 ≤ q_a := by
    apply Nat.pos_of_ne_zero
    intro hqa0
    have h_wa_lt : w_a < Q₂ := Nat.mod_lt (P₂ * a) hQ₂
    have h_wa_lt_P2a : w_a < P₂ * a :=
      lt_of_lt_of_le (lt_of_lt_of_le h_wa_lt hQ₂_le_P₂) (Nat.le_mul_of_pos_right P₂ ha_pos)
    have h2 : 2 * w_a * b < 2 * (P₂ * a) * b := by
      have h1 : 2 * w_a < 2 * (P₂ * a) := Nat.mul_lt_mul_of_pos_left h_wa_lt_P2a (by decide)
      exact Nat.mul_lt_mul_of_pos_right h1 hb_pos
    have h_eq : 2 * w_a * b = 2 * (P₂ * a) * b := by
      apply Nat.add_right_cancel (m := Q₂)
      calc 2 * w_a * b + Q₂
          = (2 * w_a * b + Q₂) + 2 * b * 0 * Q₂ := by ring
        _ = (2 * w_a * b + Q₂) + 2 * b * q_a * Q₂ := by rw [← hqa0]
        _ = 2 * p * P₂ + Q₂ := h_inv_u1_w0
        _ = 2 * (a * b) * P₂ + Q₂ := by rw [hp_fac]
        _ = 2 * (P₂ * a) * b + Q₂ := by ring
    exact Nat.ne_of_lt h2 h_eq
  have h_2bqa_pos : 1 ≤ 2 * b * q_a := by
    have h_bqa_pos : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
    calc 1 ≤ b * q_a := h_bqa_pos
      _ ≤ 2 * (b * q_a) := Nat.le_mul_of_pos_left _ (by decide)
      _ = 2 * b * q_a := by ring
  have h_2bqa1 : (2 * b * q_a - 1) + 1 = 2 * b * q_a := Nat.sub_add_cancel h_2bqa_pos
  have h_inv_u1_w : (2 * w_a * b + Q₂) + (2 * b * q_a - 1) * Q₂ = 2 * p * P₂ := by
    apply Nat.add_right_cancel (m := Q₂)
    calc ((2 * w_a * b + Q₂) + (2 * b * q_a - 1) * Q₂) + Q₂
        = (2 * w_a * b + Q₂) + ((2 * b * q_a - 1) + 1) * Q₂ := by ring
      _ = (2 * w_a * b + Q₂) + 2 * b * q_a * Q₂ := by rw [h_2bqa1]
      _ = 2 * p * P₂ + Q₂ := h_inv_u1_w0
  have h_inv_u1_s : (2 * s_a * b + Q₃) + (2 * b * q_a - 1) * Q₃ = 2 * p * P₃ := by
    apply Nat.add_right_cancel (m := Q₃)
    calc ((2 * s_a * b + Q₃) + (2 * b * q_a - 1) * Q₃) + Q₃
        = (2 * s_a * b + Q₃) + ((2 * b * q_a - 1) + 1) * Q₃ := by ring
      _ = (2 * s_a * b + Q₃) + 2 * b * q_a * Q₃ := by rw [h_2bqa1]
      _ = 2 * p * P₃ + Q₃ := h_inv_u1_s0
  have h_inv_u2_w : (2 * wbar_a * b + Q₂) + 2 * p * P₂ = (2 * b * (q_a + 1) + 1) * Q₂ := by
    calc (2 * wbar_a * b + Q₂) + 2 * p * P₂
        = (2 * wbar_a * b + Q₂) + 2 * (P₂ * p) := by ring
      _ = (2 * wbar_a * b + Q₂) + 2 * (Q₂ * q + w_p) := by rw [h_P₂p]
      _ = ((2 * wbar_a * b + Q₂) + 2 * w_p) + 2 * Q₂ * q := by ring
      _ = Q₂ * (2 * tbar_a + 1) + 2 * Q₂ * q := by rw [h_u2_wp]
      _ = (2 * q + (2 * tbar_a + 1)) * Q₂ := by ring
      _ = (2 * b * (q_a + 1) + 1) * Q₂ := by rw [← h_2bqa1_tbar]
  have h_inv_u2_s : (2 * sbar_a * b + Q₃) + 2 * p * P₃ = (2 * b * (q_a + 1) + 1) * Q₃ := by
    calc (2 * sbar_a * b + Q₃) + 2 * p * P₃
        = (2 * sbar_a * b + Q₃) + 2 * (P₃ * p) := by ring
      _ = (2 * sbar_a * b + Q₃) + 2 * (Q₃ * q + s_p) := by rw [h_P₃p]
      _ = ((2 * sbar_a * b + Q₃) + 2 * s_p) + 2 * Q₃ * q := by ring
      _ = Q₃ * (2 * tbar_a + 1) + 2 * Q₃ * q := by rw [h_u2_sp]
      _ = (2 * q + (2 * tbar_a + 1)) * Q₃ := by ring
      _ = (2 * b * (q_a + 1) + 1) * Q₃ := by rw [← h_2bqa1_tbar]
  have h_inv_w1_w : (2 * w_c * d + P₂) + 2 * q * Q₂ = (2 * d * p_c + 1) * P₂ := by
    calc (2 * w_c * d + P₂) + 2 * q * Q₂
        = (P₂ * (2 * u_c + 1) + 2 * w_p) + 2 * q * Q₂ := by rw [h_2wcd_P]
      _ = P₂ * (2 * u_c + 1) + 2 * (Q₂ * q + w_p) := by ring
      _ = P₂ * (2 * u_c + 1) + 2 * (P₂ * p) := by rw [← h_P₂p]
      _ = (2 * p + (2 * u_c + 1)) * P₂ := by ring
      _ = (2 * d * p_c + 1) * P₂ := by rw [← h_2dpc_uc]
  have h_inv_w1_s : (2 * s_c * d + P₃) + 2 * q * Q₃ = (2 * d * p_c + 1) * P₃ := by
    calc (2 * s_c * d + P₃) + 2 * q * Q₃
        = (P₃ * (2 * u_c + 1) + 2 * s_p) + 2 * q * Q₃ := by rw [h_2scd_P]
      _ = P₃ * (2 * u_c + 1) + 2 * (Q₃ * q + s_p) := by ring
      _ = P₃ * (2 * u_c + 1) + 2 * (P₃ * p) := by rw [← h_P₃p]
      _ = (2 * p + (2 * u_c + 1)) * P₃ := by ring
      _ = (2 * d * p_c + 1) * P₃ := by rw [← h_2dpc_uc]
  have h_inv_w2_w : (2 * v_c * d + P₂) + 2 * d * k_c * P₂ = 2 * q * Q₂ + P₂ := by
    apply Nat.add_right_cancel (m := 2 * w_p)
    calc ((2 * v_c * d + P₂) + 2 * d * k_c * P₂) + 2 * w_p
        = ((2 * v_c * d + P₂) + 2 * w_p) + 2 * d * k_c * P₂ := by ring
      _ = P₂ * (2 * r_c + 1) + 2 * d * k_c * P₂ := by rw [h_w2_wp]
      _ = P₂ * (2 * d * k_c + (2 * r_c + 1)) := by ring
      _ = P₂ * (2 * p + 1) := by rw [h_2dkc_rc1]
      _ = 2 * (P₂ * p) + P₂ := by ring
      _ = 2 * (Q₂ * q + w_p) + P₂ := by rw [h_P₂p]
      _ = (2 * q * Q₂ + P₂) + 2 * w_p := by ring
  have h_inv_w2_s : (2 * z_c * d + P₃) + 2 * d * k_c * P₃ = 2 * q * Q₃ + P₃ := by
    apply Nat.add_right_cancel (m := 2 * s_p)
    calc ((2 * z_c * d + P₃) + 2 * d * k_c * P₃) + 2 * s_p
        = ((2 * z_c * d + P₃) + 2 * s_p) + 2 * d * k_c * P₃ := by ring
      _ = P₃ * (2 * r_c + 1) + 2 * d * k_c * P₃ := by rw [h_w2_sp]
      _ = P₃ * (2 * d * k_c + (2 * r_c + 1)) := by ring
      _ = P₃ * (2 * p + 1) := by rw [h_2dkc_rc1]
      _ = 2 * (P₃ * p) + P₃ := by ring
      _ = 2 * (Q₃ * q + s_p) + P₃ := by rw [h_P₃p]
      _ = (2 * q * Q₃ + P₃) + 2 * s_p := by ring
  -- 2. Exact single-vector coordinate GCD formulas for U₁, U₂, W₁, W₂
  have h_u1_P' : (2 * s_a * b + Q₃) * P₂ = (2 * w_a * b + Q₂) * P₃ + (2 * b * q_a - 1) := by
    apply Nat.add_right_cancel (m := 1)
    calc (2 * s_a * b + Q₃) * P₂ + 1
        = (2 * w_a * b + Q₂) * P₃ + 2 * b * q_a := h_u1_P
      _ = (2 * w_a * b + Q₂) * P₃ + ((2 * b * q_a - 1) + 1) := by rw [h_2bqa1]
      _ = ((2 * w_a * b + Q₂) * P₃ + (2 * b * q_a - 1)) + 1 := by ring
  have h_u1_dvd_p : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) ∣ p := by
    have hX : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) ∣ 2 * w_a * b + Q₂ := Nat.gcd_dvd_left _ _
    have hY : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) ∣ 2 * s_a * b + Q₃ := Nat.gcd_dvd_right _ _
    have h2p : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) ∣ 2 * p :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_left hX Q₃)).mp (h_u1_Q ▸ dvd_mul_of_dvd_left hY Q₂)
    exact h_cop_u1_2.dvd_of_dvd_mul_left h2p
  have h_u1_dvd_a : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) ∣ a := by
    have hab : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) ∣ b * a := by
      rw [mul_comm b a, ← hp_fac]; exact h_u1_dvd_p
    exact h_cop_u1_b.dvd_of_dvd_mul_left hab
  have h_u1_dvd_2bqa1 : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) ∣ 2 * b * q_a - 1 := by
    have hX : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) ∣ 2 * w_a * b + Q₂ := Nat.gcd_dvd_left _ _
    have hY : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) ∣ 2 * s_a * b + Q₃ := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hX P₃)).mp (h_u1_P' ▸ dvd_mul_of_dvd_left hY P₂)
  have h_p_2bqa1_dvd_u1 : Nat.gcd p (2 * b * q_a - 1) ∣ Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) := by
    have hp : Nat.gcd p (2 * b * q_a - 1) ∣ p := Nat.gcd_dvd_left _ _
    have h2b : Nat.gcd p (2 * b * q_a - 1) ∣ 2 * b * q_a - 1 := Nat.gcd_dvd_right _ _
    have h2p : Nat.gcd p (2 * b * q_a - 1) ∣ 2 * p := dvd_mul_of_dvd_right hp 2
    have hX : Nat.gcd p (2 * b * q_a - 1) ∣ 2 * w_a * b + Q₂ :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_left h2b Q₂)).mp (h_inv_u1_w.symm ▸ dvd_mul_of_dvd_left h2p P₂)
    have hY : Nat.gcd p (2 * b * q_a - 1) ∣ 2 * s_a * b + Q₃ :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_left h2b Q₃)).mp (h_inv_u1_s.symm ▸ dvd_mul_of_dvd_left h2p P₃)
    exact Nat.dvd_gcd hX hY
  have h_gcd_u1_p : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) = Nat.gcd p (2 * b * q_a - 1) :=
    Nat.dvd_antisymm (Nat.dvd_gcd h_u1_dvd_p h_u1_dvd_2bqa1) h_p_2bqa1_dvd_u1
  have h_gcd_u1_a : Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃) = Nat.gcd a (2 * b * q_a - 1) := by
    apply Nat.dvd_antisymm (Nat.dvd_gcd h_u1_dvd_a h_u1_dvd_2bqa1)
    have ha_dvd_p : a ∣ p := ⟨b, hp_fac⟩
    exact dvd_trans (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) ha_dvd_p) (Nat.gcd_dvd_right _ _))
      h_p_2bqa1_dvd_u1
  have h_u2_dvd_p : Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) ∣ p := by
    have hX : Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) ∣ 2 * wbar_a * b + Q₂ := Nat.gcd_dvd_left _ _
    have hY : Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) ∣ 2 * sbar_a * b + Q₃ := Nat.gcd_dvd_right _ _
    have h2p : Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) ∣ 2 * p :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_left hY Q₂)).mp (h_u2_Q ▸ dvd_mul_of_dvd_left hX Q₃)
    exact h_cop_u2_2.dvd_of_dvd_mul_left h2p
  have h_u2_dvd_a : Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) ∣ a := by
    have hab : Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) ∣ b * a := by
      rw [mul_comm b a, ← hp_fac]; exact h_u2_dvd_p
    exact h_cop_u2_b.dvd_of_dvd_mul_left hab
  have h_u2_dvd_2bqa1_p : Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) ∣ 2 * b * (q_a + 1) + 1 := by
    have hX : Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) ∣ 2 * wbar_a * b + Q₂ := Nat.gcd_dvd_left _ _
    have hY : Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) ∣ 2 * sbar_a * b + Q₃ := Nat.gcd_dvd_right _ _
    have h_eq : (2 * wbar_a * b + Q₂) * P₃ = (2 * sbar_a * b + Q₃) * P₂ + (2 * b * (q_a + 1) + 1) := by
      rw [h_u2_P]; ring
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hY P₂)).mp (h_eq ▸ dvd_mul_of_dvd_left hX P₃)
  have h_p_2bqa1_dvd_u2 :
      Nat.gcd p (2 * b * (q_a + 1) + 1) ∣ Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) := by
    have hp : Nat.gcd p (2 * b * (q_a + 1) + 1) ∣ p := Nat.gcd_dvd_left _ _
    have h2b : Nat.gcd p (2 * b * (q_a + 1) + 1) ∣ 2 * b * (q_a + 1) + 1 := Nat.gcd_dvd_right _ _
    have h2p : Nat.gcd p (2 * b * (q_a + 1) + 1) ∣ 2 * p := dvd_mul_of_dvd_right hp 2
    have hX : Nat.gcd p (2 * b * (q_a + 1) + 1) ∣ 2 * wbar_a * b + Q₂ :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_left h2p P₂)).mp (h_inv_u2_w.symm ▸ dvd_mul_of_dvd_left h2b Q₂)
    have hY : Nat.gcd p (2 * b * (q_a + 1) + 1) ∣ 2 * sbar_a * b + Q₃ :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_left h2p P₃)).mp (h_inv_u2_s.symm ▸ dvd_mul_of_dvd_left h2b Q₃)
    exact Nat.dvd_gcd hX hY
  have h_gcd_u2_p :
      Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) = Nat.gcd p (2 * b * (q_a + 1) + 1) :=
    Nat.dvd_antisymm (Nat.dvd_gcd h_u2_dvd_p h_u2_dvd_2bqa1_p) h_p_2bqa1_dvd_u2
  have h_gcd_u2_a :
      Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃) = Nat.gcd a (2 * b * (q_a + 1) + 1) := by
    apply Nat.dvd_antisymm (Nat.dvd_gcd h_u2_dvd_a h_u2_dvd_2bqa1_p)
    have ha_dvd_p : a ∣ p := ⟨b, hp_fac⟩
    exact dvd_trans (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) ha_dvd_p) (Nat.gcd_dvd_right _ _))
      h_p_2bqa1_dvd_u2
  have h_w1_dvd_q : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) ∣ q := by
    have hX : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) ∣ 2 * w_c * d + P₂ := Nat.gcd_dvd_left _ _
    have hY : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) ∣ 2 * s_c * d + P₃ := Nat.gcd_dvd_right _ _
    have h2q : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) ∣ 2 * q :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_left hX P₃)).mp (h_w1_P ▸ dvd_mul_of_dvd_left hY P₂)
    exact h_cop_w1_2.dvd_of_dvd_mul_left h2q
  have h_w1_dvd_c : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) ∣ c := by
    have hcd : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) ∣ d * c := by
      rw [mul_comm d c, ← hq_fac]; exact h_w1_dvd_q
    exact h_cop_w1_d.dvd_of_dvd_mul_left hcd
  have h_w1_dvd_2dpc1 : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) ∣ 2 * d * p_c + 1 := by
    have hX : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) ∣ 2 * w_c * d + P₂ := Nat.gcd_dvd_left _ _
    have hY : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) ∣ 2 * s_c * d + P₃ := Nat.gcd_dvd_right _ _
    have h_eq : (2 * s_c * d + P₃) * Q₂ = (2 * w_c * d + P₂) * Q₃ + (2 * d * p_c + 1) := by
      rw [h_w1_Q]; ring
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hX Q₃)).mp (h_eq ▸ dvd_mul_of_dvd_left hY Q₂)
  have h_q_2dpc1_dvd_w1 :
      Nat.gcd q (2 * d * p_c + 1) ∣ Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) := by
    have hq : Nat.gcd q (2 * d * p_c + 1) ∣ q := Nat.gcd_dvd_left _ _
    have h2d : Nat.gcd q (2 * d * p_c + 1) ∣ 2 * d * p_c + 1 := Nat.gcd_dvd_right _ _
    have h2q : Nat.gcd q (2 * d * p_c + 1) ∣ 2 * q := dvd_mul_of_dvd_right hq 2
    have hX : Nat.gcd q (2 * d * p_c + 1) ∣ 2 * w_c * d + P₂ :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_left h2q Q₂)).mp (h_inv_w1_w.symm ▸ dvd_mul_of_dvd_left h2d P₂)
    have hY : Nat.gcd q (2 * d * p_c + 1) ∣ 2 * s_c * d + P₃ :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_left h2q Q₃)).mp (h_inv_w1_s.symm ▸ dvd_mul_of_dvd_left h2d P₃)
    exact Nat.dvd_gcd hX hY
  have h_gcd_w1_q : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) = Nat.gcd q (2 * d * p_c + 1) :=
    Nat.dvd_antisymm (Nat.dvd_gcd h_w1_dvd_q h_w1_dvd_2dpc1) h_q_2dpc1_dvd_w1
  have h_gcd_w1_c : Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) = Nat.gcd c (2 * d * p_c + 1) := by
    apply Nat.dvd_antisymm (Nat.dvd_gcd h_w1_dvd_c h_w1_dvd_2dpc1)
    have hc_dvd_q : c ∣ q := ⟨d, hq_fac⟩
    exact dvd_trans (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hc_dvd_q) (Nat.gcd_dvd_right _ _))
      h_q_2dpc1_dvd_w1
  have h_w2_dvd_q : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ q := by
    have hX : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ 2 * v_c * d + P₂ := Nat.gcd_dvd_left _ _
    have hY : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ 2 * z_c * d + P₃ := Nat.gcd_dvd_right _ _
    have h2q : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ 2 * q :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_left hY P₂)).mp (h_w2_P ▸ dvd_mul_of_dvd_left hX P₃)
    exact h_cop_w2_2.dvd_of_dvd_mul_left h2q
  have h_w2_dvd_c : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ c := by
    have hcd : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ d * c := by
      rw [mul_comm d c, ← hq_fac]; exact h_w2_dvd_q
    exact h_cop_w2_d.dvd_of_dvd_mul_left hcd
  have h_w2_kc0 : k_c = 0 → Nat.Coprime (2 * v_c * d + P₂) (2 * z_c * d + P₃) := by
    intro hkc0
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hX : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ 2 * v_c * d + P₂ := Nat.gcd_dvd_left _ _
    have hY : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ 2 * z_c * d + P₃ := Nat.gcd_dvd_right _ _
    have h_eq : (2 * z_c * d + P₃) * Q₂ = (2 * v_c * d + P₂) * Q₃ + 1 := by
      calc (2 * z_c * d + P₃) * Q₂
          = (2 * z_c * d + P₃) * Q₂ + 2 * d * 0 := by ring
        _ = (2 * z_c * d + P₃) * Q₂ + 2 * d * k_c := by rw [← hkc0]
        _ = (2 * v_c * d + P₂) * Q₃ + 1 := h_w2_Q.symm
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hX Q₃)).mp (h_eq ▸ dvd_mul_of_dvd_left hY Q₂)
  have h_w2_kc_pos : 1 ≤ k_c →
      Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) = Nat.gcd q (2 * d * k_c - 1) ∧
      Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) = Nat.gcd c (2 * d * k_c - 1) := by
    intro hkc_pos
    have h_2dkc_pos : 1 ≤ 2 * d * k_c := by
      have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc_pos
      calc 1 ≤ d * k_c := h_dkc_pos
        _ ≤ 2 * (d * k_c) := Nat.le_mul_of_pos_left _ (by decide)
        _ = 2 * d * k_c := by ring
    have h_2dkc1 : (2 * d * k_c - 1) + 1 = 2 * d * k_c := Nat.sub_add_cancel h_2dkc_pos
    have h_w2_Q' : (2 * v_c * d + P₂) * Q₃ = (2 * z_c * d + P₃) * Q₂ + (2 * d * k_c - 1) := by
      apply Nat.add_right_cancel (m := 1)
      calc (2 * v_c * d + P₂) * Q₃ + 1
          = (2 * z_c * d + P₃) * Q₂ + 2 * d * k_c := h_w2_Q
        _ = (2 * z_c * d + P₃) * Q₂ + ((2 * d * k_c - 1) + 1) := by rw [h_2dkc1]
        _ = ((2 * z_c * d + P₃) * Q₂ + (2 * d * k_c - 1)) + 1 := by ring
    have h_inv_w2_w' : (2 * v_c * d + P₂) + (2 * d * k_c - 1) * P₂ = 2 * q * Q₂ := by
      apply Nat.add_right_cancel (m := P₂)
      calc ((2 * v_c * d + P₂) + (2 * d * k_c - 1) * P₂) + P₂
          = (2 * v_c * d + P₂) + ((2 * d * k_c - 1) + 1) * P₂ := by ring
        _ = (2 * v_c * d + P₂) + 2 * d * k_c * P₂ := by rw [h_2dkc1]
        _ = 2 * q * Q₂ + P₂ := h_inv_w2_w
    have h_inv_w2_s' : (2 * z_c * d + P₃) + (2 * d * k_c - 1) * P₃ = 2 * q * Q₃ := by
      apply Nat.add_right_cancel (m := P₃)
      calc ((2 * z_c * d + P₃) + (2 * d * k_c - 1) * P₃) + P₃
          = (2 * z_c * d + P₃) + ((2 * d * k_c - 1) + 1) * P₃ := by ring
        _ = (2 * z_c * d + P₃) + 2 * d * k_c * P₃ := by rw [h_2dkc1]
        _ = 2 * q * Q₃ + P₃ := h_inv_w2_s
    have h_w2_dvd_2dkc1 : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ 2 * d * k_c - 1 := by
      have hX : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ 2 * v_c * d + P₂ := Nat.gcd_dvd_left _ _
      have hY : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) ∣ 2 * z_c * d + P₃ := Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hY Q₂)).mp (h_w2_Q' ▸ dvd_mul_of_dvd_left hX Q₃)
    have h_q_2dkc1_dvd_w2 :
        Nat.gcd q (2 * d * k_c - 1) ∣ Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) := by
      have hq : Nat.gcd q (2 * d * k_c - 1) ∣ q := Nat.gcd_dvd_left _ _
      have h2d : Nat.gcd q (2 * d * k_c - 1) ∣ 2 * d * k_c - 1 := Nat.gcd_dvd_right _ _
      have h2q : Nat.gcd q (2 * d * k_c - 1) ∣ 2 * q := dvd_mul_of_dvd_right hq 2
      have hX : Nat.gcd q (2 * d * k_c - 1) ∣ 2 * v_c * d + P₂ :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left h2d P₂)).mp (h_inv_w2_w'.symm ▸ dvd_mul_of_dvd_left h2q Q₂)
      have hY : Nat.gcd q (2 * d * k_c - 1) ∣ 2 * z_c * d + P₃ :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left h2d P₃)).mp (h_inv_w2_s'.symm ▸ dvd_mul_of_dvd_left h2q Q₃)
      exact Nat.dvd_gcd hX hY
    have h_eq_q : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) = Nat.gcd q (2 * d * k_c - 1) :=
      Nat.dvd_antisymm (Nat.dvd_gcd h_w2_dvd_q h_w2_dvd_2dkc1) h_q_2dkc1_dvd_w2
    have h_eq_c : Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃) = Nat.gcd c (2 * d * k_c - 1) := by
      apply Nat.dvd_antisymm (Nat.dvd_gcd h_w2_dvd_c h_w2_dvd_2dkc1)
      have hc_dvd_q : c ∣ q := ⟨d, hq_fac⟩
      exact dvd_trans (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hc_dvd_q) (Nat.gcd_dvd_right _ _))
        h_q_2dkc1_dvd_w2
    exact ⟨h_eq_q, h_eq_c⟩
  -- 3. Exact opposite-pair joint GCD laws for (U₁, U₂) and (W₁, W₂)
  have h_gcd_2bqa : Nat.gcd (2 * b * q_a - 1) (2 * b * (q_a + 1) + 1) = Nat.gcd (b + 1) (2 * q_a + 1) := by
    have h_diff : 2 * b * (q_a + 1) + 1 = (2 * b * q_a - 1) + 2 * (b + 1) := by
      apply Nat.add_right_cancel (m := 1)
      calc (2 * b * (q_a + 1) + 1) + 1
          = 2 * b * q_a + 2 * (b + 1) := by ring
        _ = ((2 * b * q_a - 1) + 1) + 2 * (b + 1) := by rw [h_2bqa1]
        _ = ((2 * b * q_a - 1) + 2 * (b + 1)) + 1 := by ring
    have h_comb : (2 * b * q_a - 1) + (2 * q_a + 1) = 2 * q_a * (b + 1) := by
      calc (2 * b * q_a - 1) + (2 * q_a + 1)
          = ((2 * b * q_a - 1) + 1) + 2 * q_a := by ring
        _ = 2 * b * q_a + 2 * q_a := by rw [h_2bqa1]
        _ = 2 * q_a * (b + 1) := by ring
    apply Nat.dvd_antisymm
    · have hL : Nat.gcd (2 * b * q_a - 1) (2 * b * (q_a + 1) + 1) ∣ 2 * b * q_a - 1 := Nat.gcd_dvd_left _ _
      have hR : Nat.gcd (2 * b * q_a - 1) (2 * b * (q_a + 1) + 1) ∣ 2 * b * (q_a + 1) + 1 := Nat.gcd_dvd_right _ _
      have h_odd : Nat.Coprime (2 * b * q_a - 1) 2 := by
        have h_eq : 1 + 2 * (b * q_a - 1) = 2 * b * q_a - 1 := by
          have h_bqa_pos : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
          have h1 : (b * q_a - 1) + 1 = b * q_a := Nat.sub_add_cancel h_bqa_pos
          apply Nat.add_right_cancel (m := 1)
          calc (1 + 2 * (b * q_a - 1)) + 1
              = 2 * ((b * q_a - 1) + 1) := by ring
            _ = 2 * (b * q_a) := by rw [h1]
            _ = 2 * b * q_a := by ring
            _ = (2 * b * q_a - 1) + 1 := h_2bqa1.symm
        rw [← h_eq]
        exact (Nat.coprime_add_mul_left_left 1 2 (b * q_a - 1)).mpr (by decide)
      have h_cop2 : Nat.Coprime (Nat.gcd (2 * b * q_a - 1) (2 * b * (q_a + 1) + 1)) 2 :=
        h_odd.coprime_dvd_left hL
      have h2b1 : Nat.gcd (2 * b * q_a - 1) (2 * b * (q_a + 1) + 1) ∣ 2 * (b + 1) :=
        (Nat.dvd_add_right hL).mp (h_diff ▸ hR)
      have hb1 : Nat.gcd (2 * b * q_a - 1) (2 * b * (q_a + 1) + 1) ∣ b + 1 :=
        h_cop2.dvd_of_dvd_mul_left h2b1
      have h2qa1 : Nat.gcd (2 * b * q_a - 1) (2 * b * (q_a + 1) + 1) ∣ 2 * q_a + 1 :=
        (Nat.dvd_add_right hL).mp (h_comb.symm ▸ dvd_mul_of_dvd_right hb1 (2 * q_a))
      exact Nat.dvd_gcd hb1 h2qa1
    · have hb1 : Nat.gcd (b + 1) (2 * q_a + 1) ∣ b + 1 := Nat.gcd_dvd_left _ _
      have h2qa1 : Nat.gcd (b + 1) (2 * q_a + 1) ∣ 2 * q_a + 1 := Nat.gcd_dvd_right _ _
      have hL : Nat.gcd (b + 1) (2 * q_a + 1) ∣ 2 * b * q_a - 1 :=
        (Nat.dvd_add_left h2qa1).mp (h_comb.symm ▸ dvd_mul_of_dvd_right hb1 (2 * q_a))
      have hR : Nat.gcd (b + 1) (2 * q_a + 1) ∣ 2 * b * (q_a + 1) + 1 := by
        rw [h_diff]
        exact dvd_add hL (dvd_mul_of_dvd_right hb1 2)
      exact Nat.dvd_gcd hL hR
  have h_opp_u1_u2_a : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
      (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) =
      Nat.gcd a (Nat.gcd (b + 1) (2 * q_a + 1)) := by
    rw [h_gcd_u1_a, h_gcd_u2_a, ← h_gcd_2bqa, ← Nat.gcd_assoc,
        Nat.gcd_comm (Nat.gcd a (2 * b * q_a - 1)) a, ← Nat.gcd_assoc, Nat.gcd_self, Nat.gcd_assoc]
  have h_opp_u1_u2_p : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
      (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) =
      Nat.gcd p (Nat.gcd (b + 1) (2 * q_a + 1)) := by
    rw [h_gcd_u1_p, h_gcd_u2_p, ← h_gcd_2bqa, ← Nat.gcd_assoc,
        Nat.gcd_comm (Nat.gcd p (2 * b * q_a - 1)) p, ← Nat.gcd_assoc, Nat.gcd_self, Nat.gcd_assoc]
  have h_opp_w1_w2_c : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
      Nat.gcd c (Nat.gcd (d + 1) (2 * k_c + 1)) := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) h_w1_dvd_c) h_dvd_w1w2_opp
    · have hc : Nat.gcd c (Nat.gcd (d + 1) (2 * k_c + 1)) ∣ c := Nat.gcd_dvd_left _ _
      have hd1 : Nat.gcd c (Nat.gcd (d + 1) (2 * k_c + 1)) ∣ d + 1 :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have h2kc1 : Nat.gcd c (Nat.gcd (d + 1) (2 * k_c + 1)) ∣ 2 * k_c + 1 :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have h_comb_c : (2 * d * p_c + 1) + (2 * k_c + 1) = 2 * p_c * (d + 1) := by
        rw [h_pc]; ring
      have h_2dpc1 : Nat.gcd c (Nat.gcd (d + 1) (2 * k_c + 1)) ∣ 2 * d * p_c + 1 :=
        (Nat.dvd_add_left h2kc1).mp (h_comb_c.symm ▸ dvd_mul_of_dvd_right hd1 (2 * p_c))
      have h_dvd_w1 : Nat.gcd c (Nat.gcd (d + 1) (2 * k_c + 1)) ∣
          Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃) := by
        rw [h_gcd_w1_c]
        exact Nat.dvd_gcd hc h_2dpc1
      have h_dvd_w1X : Nat.gcd c (Nat.gcd (d + 1) (2 * k_c + 1)) ∣ 2 * w_c * d + P₂ :=
        dvd_trans h_dvd_w1 (Nat.gcd_dvd_left _ _)
      have h_dvd_w1Y : Nat.gcd c (Nat.gcd (d + 1) (2 * k_c + 1)) ∣ 2 * s_c * d + P₃ :=
        dvd_trans h_dvd_w1 (Nat.gcd_dvd_right _ _)
      have h_dvd_sumX : Nat.gcd c (Nat.gcd (d + 1) (2 * k_c + 1)) ∣ 2 * (d + 1) * P₂ :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd1 2) P₂
      have h_dvd_sumY : Nat.gcd c (Nat.gcd (d + 1) (2 * k_c + 1)) ∣ 2 * (d + 1) * P₃ :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd1 2) P₃
      have h_dvd_w2X : Nat.gcd c (Nat.gcd (d + 1) (2 * k_c + 1)) ∣ 2 * v_c * d + P₂ :=
        (Nat.dvd_add_right h_dvd_w1X).mp (h_sum_w1w2_w.symm ▸ h_dvd_sumX)
      have h_dvd_w2Y : Nat.gcd c (Nat.gcd (d + 1) (2 * k_c + 1)) ∣ 2 * z_c * d + P₃ :=
        (Nat.dvd_add_right h_dvd_w1Y).mp (h_sum_w1w2_s.symm ▸ h_dvd_sumY)
      exact Nat.dvd_gcd h_dvd_w1 (Nat.dvd_gcd h_dvd_w2X h_dvd_w2Y)
  have h_opp_w1_w2_q : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) =
      Nat.gcd q (Nat.gcd (d + 1) (2 * k_c + 1)) := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) h_w1_dvd_q) h_dvd_w1w2_opp
    · rw [h_opp_w1_w2_c]
      have hq : Nat.gcd q (Nat.gcd (d + 1) (2 * k_c + 1)) ∣ q := Nat.gcd_dvd_left _ _
      have hd1 : Nat.gcd q (Nat.gcd (d + 1) (2 * k_c + 1)) ∣ d + 1 :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have h_cop_d_d1 : Nat.Coprime (d + 1) d :=
        (Nat.coprime_self_add_left (m := d) (n := 1)).mpr (Nat.coprime_one_left d)
      have h_cop_d : Nat.Coprime (Nat.gcd q (Nat.gcd (d + 1) (2 * k_c + 1))) d :=
        h_cop_d_d1.coprime_dvd_left hd1
      have hcd : Nat.gcd q (Nat.gcd (d + 1) (2 * k_c + 1)) ∣ d * c := by
        rw [mul_comm d c, ← hq_fac]; exact hq
      exact Nat.dvd_gcd (h_cop_d.dvd_of_dvd_mul_left hcd) (Nat.gcd_dvd_right _ _)
  -- 4. Universal lattice cross-determinants and strict midpoint non-collinearity
  have h_univ_u1 : ∀ x y : ℕ,
      (2 * s_a * b + Q₃) * (Q₂ * x + P₂ * y) =
      (2 * w_a * b + Q₂) * (Q₃ * x + P₃ * y) + 2 * p * x + (2 * b * q_a - 1) * y := by
    intro x y
    calc (2 * s_a * b + Q₃) * (Q₂ * x + P₂ * y)
        = ((2 * s_a * b + Q₃) * Q₂) * x + ((2 * s_a * b + Q₃) * P₂) * y := by ring
      _ = ((2 * w_a * b + Q₂) * Q₃ + 2 * p) * x +
          ((2 * w_a * b + Q₂) * P₃ + (2 * b * q_a - 1)) * y := by rw [h_u1_Q, h_u1_P']
      _ = (2 * w_a * b + Q₂) * (Q₃ * x + P₃ * y) + 2 * p * x + (2 * b * q_a - 1) * y := by ring
  have h_univ_u2 : ∀ x y : ℕ,
      (2 * wbar_a * b + Q₂) * (Q₃ * x + P₃ * y) =
      (2 * sbar_a * b + Q₃) * (Q₂ * x + P₂ * y) + 2 * p * x + (2 * b * (q_a + 1) + 1) * y := by
    intro x y
    calc (2 * wbar_a * b + Q₂) * (Q₃ * x + P₃ * y)
        = ((2 * wbar_a * b + Q₂) * Q₃) * x + ((2 * wbar_a * b + Q₂) * P₃) * y := by ring
      _ = ((2 * sbar_a * b + Q₃) * Q₂ + 2 * p) * x +
          ((2 * sbar_a * b + Q₃) * P₂ + 2 * b * (q_a + 1) + 1) * y := by rw [h_u2_Q, h_u2_P]
      _ = (2 * sbar_a * b + Q₃) * (Q₂ * x + P₂ * y) + 2 * p * x + (2 * b * (q_a + 1) + 1) * y := by ring
  have h_univ_w1 : ∀ x y : ℕ,
      (2 * s_c * d + P₃) * (Q₂ * x + P₂ * y) =
      (2 * w_c * d + P₂) * (Q₃ * x + P₃ * y) + (2 * d * p_c + 1) * x + 2 * q * y := by
    intro x y
    calc (2 * s_c * d + P₃) * (Q₂ * x + P₂ * y)
        = ((2 * s_c * d + P₃) * Q₂) * x + ((2 * s_c * d + P₃) * P₂) * y := by ring
      _ = ((2 * w_c * d + P₂) * Q₃ + 2 * d * p_c + 1) * x +
          ((2 * w_c * d + P₂) * P₃ + 2 * q) * y := by rw [h_w1_Q, h_w1_P]
      _ = (2 * w_c * d + P₂) * (Q₃ * x + P₃ * y) + (2 * d * p_c + 1) * x + 2 * q * y := by ring
  have h_univ_w2 : ∀ x y : ℕ,
      (2 * v_c * d + P₂) * (Q₃ * x + P₃ * y) + x =
      (2 * z_c * d + P₃) * (Q₂ * x + P₂ * y) + 2 * d * k_c * x + 2 * q * y := by
    intro x y
    calc (2 * v_c * d + P₂) * (Q₃ * x + P₃ * y) + x
        = ((2 * v_c * d + P₂) * Q₃ + 1) * x + ((2 * v_c * d + P₂) * P₃) * y := by ring
      _ = ((2 * z_c * d + P₃) * Q₂ + 2 * d * k_c) * x +
          ((2 * z_c * d + P₃) * P₂ + 2 * q) * y := by rw [h_w2_Q, h_w2_P]
      _ = (2 * z_c * d + P₃) * (Q₂ * x + P₂ * y) + 2 * d * k_c * x + 2 * q * y := by ring
  have h_mid_u1_pos : (2 * s_a * b + Q₃) * (Q₂ * b + P₂ * d) =
      (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * b * p + d * (2 * b * q_a - 1) := by
    calc (2 * s_a * b + Q₃) * (Q₂ * b + P₂ * d)
        = (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * p * b + (2 * b * q_a - 1) * d := h_univ_u1 b d
      _ = (2 * w_a * b + Q₂) * (Q₃ * b + P₃ * d) + 2 * b * p + d * (2 * b * q_a - 1) := by ring
  have hp_le_q : p ≤ q := by
    have h_wp_lt : w_p < Q₂ := Nat.mod_lt (P₂ * p) hQ₂
    have h1 : Q₂ * p < Q₂ * (q + 1) := by
      calc Q₂ * p ≤ P₂ * p := Nat.mul_le_mul_right p hQ₂_le_P₂
        _ = Q₂ * q + w_p := h_P₂p
        _ < Q₂ * q + Q₂ := Nat.add_lt_add_left h_wp_lt (Q₂ * q)
        _ = Q₂ * (q + 1) := by ring
    exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left h1 (Nat.zero_le Q₂))
  have hb_lt_2dq : b < 2 * d * q := by
    have hb_le_p : b ≤ p := by rw [hp_fac]; exact Nat.le_mul_of_pos_left b ha_pos
    have hb_le_q : b ≤ q := le_trans hb_le_p hp_le_q
    have hq_le_dq : q ≤ d * q := Nat.le_mul_of_pos_left q hd_pos
    have hb_le_dq : b ≤ d * q := le_trans hb_le_q hq_le_dq
    have hdq_pos : 0 < d * q := lt_of_lt_of_le hb_pos hb_le_dq
    calc b ≤ d * q := hb_le_dq
      _ < d * q + d * q := Nat.lt_add_of_pos_right hdq_pos
      _ = 2 * d * q := by ring
  have h_2dq_sub : (2 * d * q - b) + b = 2 * d * q := Nat.sub_add_cancel (le_of_lt hb_lt_2dq)
  have h_mid_w2_pos : (2 * v_c * d + P₂) * (Q₃ * b + P₃ * d) =
      (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + (2 * d * q - b) + 2 * b * d * k_c := by
    apply Nat.add_right_cancel (m := b)
    calc (2 * v_c * d + P₂) * (Q₃ * b + P₃ * d) + b
        = (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + 2 * d * k_c * b + 2 * q * d := h_univ_w2 b d
      _ = (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + 2 * d * q + 2 * b * d * k_c := by ring
      _ = (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + ((2 * d * q - b) + b) + 2 * b * d * k_c := by
          rw [h_2dq_sub]
      _ = ((2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) + (2 * d * q - b) + 2 * b * d * k_c) + b := by ring
  have h_mid_w2_lt :
      (2 * z_c * d + P₃) * (Q₂ * b + P₂ * d) < (2 * v_c * d + P₂) * (Q₃ * b + P₃ * d) := by
    have h_diff_pos : 0 < (2 * d * q - b) + 2 * b * d * k_c :=
      Nat.add_pos_left (Nat.sub_pos_of_lt hb_lt_2dq) _
    rw [h_mid_w2_pos, add_assoc]
    exact Nat.lt_add_of_pos_right h_diff_pos
  exact ⟨⟨⟨⟨h_inv_u1_w0, h_inv_u1_s0⟩, ⟨hqa_pos, h_inv_u1_w, h_inv_u1_s⟩⟩,
          ⟨⟨h_inv_u2_w, h_inv_u2_s⟩, ⟨⟨h_inv_w1_w, h_inv_w1_s⟩, ⟨h_inv_w2_w, h_inv_w2_s⟩⟩⟩⟩,
         ⟨⟨⟨h_gcd_u1_p, h_gcd_u1_a⟩, ⟨h_gcd_u2_p, h_gcd_u2_a⟩⟩,
          ⟨⟨h_gcd_w1_q, h_gcd_w1_c⟩, ⟨h_w2_dvd_c, h_w2_kc0, h_w2_kc_pos⟩⟩⟩,
         ⟨⟨h_gcd_2bqa, h_opp_u1_u2_a, h_opp_u1_u2_p⟩, ⟨h_opp_w1_w2_c, h_opp_w1_w2_q⟩⟩,
         ⟨⟨h_univ_u1, h_univ_u2, h_univ_w1, h_univ_w2⟩,
          ⟨h_mid_u1_pos, h_mid_w2_pos, h_mid_w2_lt⟩⟩⟩

/-- **Doubled-Cofactor Shift Corner and Edge-Sum Decompositions and Joint GCDs (Theorem 278)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁ = (2 * w_a * b + Q₂, 2 * s_a * b + Q₃)`, `U₂ = (2 * wbar_a * b + Q₂, 2 * sbar_a * b + Q₃)`,
`W₁ = (2 * w_c * d + P₂, 2 * s_c * d + P₃)`, `W₂ = (2 * v_c * d + P₂, 2 * z_c * d + P₃)`:
1. **Off-Diagonal Corner Shifts and Shifted Edge-Sum Decompositions**:
   - `U₁ + W₂ = V₁'' + 2 * (P₂, P₃)` and `U₂ + W₁ = V₂'' + 2 * (Q₂, Q₃)`,
   - `U₁ + d * (P₂, P₃) = E₁' + 2 * (w_p, s_p)` and `U₂ + d * (P₂, P₃) = E₂' + 2 * (wbar_p, sbar_p)`,
   - `b * (Q₂, Q₃) + W₁ = F₁' + 2 * (w_p, s_p)` and `b * (Q₂, Q₃) + W₂ = F₂' + 2 * (v_q, z_q)`.
2. **Exact Joint GCDs of `U₁, U₂, W₁, W₂` with the Doubled Shifted Corners `R₁'', R₂'', V₁'', V₂''`**:
   - `gcd(gcd(U₁), gcd(R₁'')) = gcd(gcd(2 * t_a + 1, 2 * u_c + 1), gcd(p, q))` and `gcd(gcd(W₁), gcd(R₁'')) = gcd(gcd(2 * t_a + 1, 2 * u_c + 1), gcd(p, q))`,
   - `gcd(gcd(U₂), gcd(R₂'')) = gcd(gcd(2 * tbar_a - 1, 2 * r_c - 1), gcd(p, q + 1))`, `gcd(gcd(W₂), gcd(R₂'')) = gcd(gcd(2 * tbar_a - 1, 2 * r_c - 1), gcd(p - 1, q))`, and `Coprime (gcd(gcd(U₂), gcd(R₂''))) (gcd(gcd(W₂), gcd(R₂'')))`,
   - `gcd(gcd(U₁), gcd(V₁'')) = gcd(gcd(2 * t_a + 1, 2 * r_c - 1), gcd(p, q))` and `gcd(gcd(W₂), gcd(V₁'')) = gcd(gcd(2 * t_a + 1, 2 * r_c - 1), gcd(p - 1, q))`,
   - `gcd(gcd(U₂), gcd(V₂'')) = gcd(gcd(2 * tbar_a - 1, 2 * u_c + 1), gcd(p, q + 1))` and `gcd(gcd(W₁), gcd(V₂'')) = gcd(gcd(2 * tbar_a - 1, 2 * u_c + 1), gcd(p, q))`.
3. **Exact Joint GCDs and Unconditional Coprimalities with `E₁', E₂', F₁', F₂'` and `M = L(b, d)`**:
   - `gcd(gcd(U₁), gcd(E₁')) = gcd(2 * t_a + 1, gcd(p, d))` and `gcd(gcd(W₁), gcd(F₁')) = gcd(2 * u_c + 1, gcd(b, q))`,
   - `Coprime (gcd(U₂)) (gcd(E₂'))` and `Coprime (gcd(W₂)) (gcd(F₂'))`,
   - `U₁` and `U₂` are unconditionally coprime to `F₁', F₂', M`, and `W₁` and `W₂` are unconditionally coprime to `E₁', E₂', M`. -/
theorem doubled_cofactor_shift_corner_and_edge_sum_decompositions_and_gcds_of_lt_Q₃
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
    -- 1. Off-diagonal corner shifts and shifted edge-sum decompositions
    (((((2 * w_a * b + Q₂) + (2 * v_c * d + P₂) = (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + 2 * P₂ ∧
        (2 * s_a * b + Q₃) + (2 * z_c * d + P₃) = (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + 2 * P₃) ∧
       ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂) = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + 2 * Q₂ ∧
        (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃) = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + 2 * Q₃)) ∧
      (((2 * w_a * b + Q₂) + P₂ * d = (Q₂ * (2 * t_a + 1) + P₂ * d) + 2 * w_p ∧
        (2 * s_a * b + Q₃) + P₃ * d = (Q₃ * (2 * t_a + 1) + P₃ * d) + 2 * s_p) ∧
       ((2 * wbar_a * b + Q₂) + P₂ * d = (Q₂ * (2 * tbar_a - 1) + P₂ * d) + 2 * wbar_p ∧
        (2 * sbar_a * b + Q₃) + P₃ * d = (Q₃ * (2 * tbar_a - 1) + P₃ * d) + 2 * sbar_p))) ∧
     ((Q₂ * b + (2 * w_c * d + P₂) = (Q₂ * b + P₂ * (2 * u_c + 1)) + 2 * w_p ∧
       Q₃ * b + (2 * s_c * d + P₃) = (Q₃ * b + P₃ * (2 * u_c + 1)) + 2 * s_p) ∧
      (Q₂ * b + (2 * v_c * d + P₂) = (Q₂ * b + P₂ * (2 * r_c - 1)) + 2 * v_q ∧
       Q₃ * b + (2 * z_c * d + P₃) = (Q₃ * b + P₃ * (2 * r_c - 1)) + 2 * z_q))) ∧
    -- 2. Exact joint GCDs with R₁'', R₂'', V₁'', V₂''
    (((Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
         (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1))) =
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * u_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
         (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1))) =
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * u_c + 1)) (Nat.gcd p q)) ∧
      (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
         (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1))) =
         Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * r_c - 1)) (Nat.gcd p (q + 1)) ∧
       Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
         (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1))) =
         Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * r_c - 1)) (Nat.gcd (p - 1) q) ∧
       Nat.Coprime
         (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
           (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1))))
         (Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
           (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)))))) ∧
     ((Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
         (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1))) =
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * r_c - 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
         (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1))) =
         Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * r_c - 1)) (Nat.gcd (p - 1) q)) ∧
      (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
         (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1))) =
         Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * u_c + 1)) (Nat.gcd p (q + 1)) ∧
       Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
         (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1))) =
         Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * u_c + 1)) (Nat.gcd p q)))) ∧
    -- 3. Exact joint GCDs and unconditional coprimalities with E₁', E₂', F₁', F₂', and M
    (((Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
         (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * d) (Q₃ * (2 * t_a + 1) + P₃ * d)) =
         Nat.gcd (2 * t_a + 1) (Nat.gcd p d) ∧
       Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
         (Nat.gcd (Q₂ * b + P₂ * (2 * u_c + 1)) (Q₃ * b + P₃ * (2 * u_c + 1))) =
         Nat.gcd (2 * u_c + 1) (Nat.gcd b q)) ∧
      (Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
         (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * d) (Q₃ * (2 * tbar_a - 1) + P₃ * d)) ∧
       Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
         (Nat.gcd (Q₂ * b + P₂ * (2 * r_c - 1)) (Q₃ * b + P₃ * (2 * r_c - 1))))) ∧
     (((Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
          (Nat.gcd (Q₂ * b + P₂ * (2 * u_c + 1)) (Q₃ * b + P₃ * (2 * u_c + 1))) ∧
        Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
          (Nat.gcd (Q₂ * b + P₂ * (2 * r_c - 1)) (Q₃ * b + P₃ * (2 * r_c - 1))) ∧
        Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d))) ∧
       (Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
          (Nat.gcd (Q₂ * b + P₂ * (2 * u_c + 1)) (Q₃ * b + P₃ * (2 * u_c + 1))) ∧
        Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
          (Nat.gcd (Q₂ * b + P₂ * (2 * r_c - 1)) (Q₃ * b + P₃ * (2 * r_c - 1))) ∧
        Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)))) ∧
      ((Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
          (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * d) (Q₃ * (2 * t_a + 1) + P₃ * d)) ∧
        Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
          (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * d) (Q₃ * (2 * tbar_a - 1) + P₃ * d)) ∧
        Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d))) ∧
       (Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
          (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * d) (Q₃ * (2 * t_a + 1) + P₃ * d)) ∧
        Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
          (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * d) (Q₃ * (2 * tbar_a - 1) + P₃ * d)) ∧
        Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)))))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
    k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have h_271 := doubled_remainder_cofactor_coord_bridge_and_two_of_three_law_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_2wab_Q : 2 * w_a * b + Q₂ = Q₂ * (2 * t_a + 1) + 2 * w_p := h_271.1.1.1.1
  have h_2sab_Q : 2 * s_a * b + Q₃ = Q₃ * (2 * t_a + 1) + 2 * s_p := h_271.1.1.1.2
  have h_2wbara_Q : 2 * wbar_a * b + Q₂ = Q₂ * (2 * tbar_a - 1) + 2 * wbar_p := h_271.1.1.2.1.1
  have h_2sbara_Q : 2 * sbar_a * b + Q₃ = Q₃ * (2 * tbar_a - 1) + 2 * sbar_p := h_271.1.1.2.1.2
  have h_2wcd_P : 2 * w_c * d + P₂ = P₂ * (2 * u_c + 1) + 2 * w_p := h_271.1.1.2.2.1.1
  have h_2scd_P : 2 * s_c * d + P₃ = P₃ * (2 * u_c + 1) + 2 * s_p := h_271.1.1.2.2.1.2
  have h_2vcd_P : 2 * v_c * d + P₂ = P₂ * (2 * r_c - 1) + 2 * v_q := h_271.1.1.2.2.2.1
  have h_2zcd_P : 2 * z_c * d + P₃ = P₃ * (2 * r_c - 1) + 2 * z_q := h_271.1.1.2.2.2.2
  clear h_271
  have h_272 := doubled_cofactor_convergent_shift_vectors_and_unconditional_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cop_u1_b : Nat.Coprime (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) b := h_272.2.2.1.2.2
  have h_cop_u2_b : Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) b := h_272.2.2.2.1.2.2
  have h_cop_w1_d : Nat.Coprime (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) d := h_272.2.2.2.2.1.2.2
  have h_cop_w2_d : Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) d := h_272.2.2.2.2.2.2.2
  clear h_272
  have h_276 := doubled_cofactor_shift_cross_domain_joint_gcds_and_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1w2_w : (2 * w_a * b + Q₂) + (2 * v_c * d + P₂) = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c + 1) :=
    h_276.1.1.1.1
  have h_u1w2_s : (2 * s_a * b + Q₃) + (2 * z_c * d + P₃) = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c + 1) :=
    h_276.1.1.1.2
  have h_u2w1_w : (2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂) = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * u_c + 1) :=
    h_276.1.1.2.1
  have h_u2w1_s : (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃) = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * u_c + 1) :=
    h_276.1.1.2.2
  have h_sg_u1_ta1 : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) (2 * t_a + 1) =
      Nat.gcd (2 * t_a + 1) (Nat.gcd p q) := h_276.2.1.1.1.1
  have h_sg_w1_uc1 : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) (2 * u_c + 1) =
      Nat.gcd (2 * u_c + 1) (Nat.gcd p q) := h_276.2.1.1.2.1
  have h_sg_u2_tbar_m1 : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) (2 * tbar_a - 1) =
      Nat.gcd (2 * tbar_a - 1) (Nat.gcd p (q + 1)) := h_276.2.1.2.1.2
  have h_sg_w2_rc_m1 : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) (2 * r_c - 1) =
      Nat.gcd (2 * r_c - 1) (Nat.gcd (p - 1) q) := h_276.2.1.2.2.2
  clear h_276
  have h_jd := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_2tbar_pos : 1 ≤ 2 * tbar_a := le_trans htbar_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2tbar1 : 2 * tbar_a - 1 + 1 = 2 * tbar_a := Nat.sub_add_cancel h_2tbar_pos
  have h_2rc_pos : 1 ≤ 2 * r_c := le_trans hr_pos (Nat.le_mul_of_pos_left _ (by decide))
  have h_2r1 : 2 * r_c - 1 + 1 = 2 * r_c := Nat.sub_add_cancel h_2rc_pos
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  -- 1. Off-diagonal corner shifts and shifted edge-sum decompositions
  have h_v1pp_w : (2 * w_a * b + Q₂) + (2 * v_c * d + P₂) =
      (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + 2 * P₂ := by
    calc (2 * w_a * b + Q₂) + (2 * v_c * d + P₂)
        = Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c + 1) := h_u1w2_w
      _ = Q₂ * (2 * t_a + 1) + P₂ * ((2 * r_c - 1 + 1) + 1) := by rw [h_2r1]
      _ = (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) + 2 * P₂ := by ring
  have h_v1pp_s : (2 * s_a * b + Q₃) + (2 * z_c * d + P₃) =
      (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + 2 * P₃ := by
    calc (2 * s_a * b + Q₃) + (2 * z_c * d + P₃)
        = Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c + 1) := h_u1w2_s
      _ = Q₃ * (2 * t_a + 1) + P₃ * ((2 * r_c - 1 + 1) + 1) := by rw [h_2r1]
      _ = (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1)) + 2 * P₃ := by ring
  have h_v2pp_w : (2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂) =
      (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + 2 * Q₂ := by
    calc (2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂)
        = Q₂ * (2 * tbar_a + 1) + P₂ * (2 * u_c + 1) := h_u2w1_w
      _ = Q₂ * ((2 * tbar_a - 1 + 1) + 1) + P₂ * (2 * u_c + 1) := by rw [h_2tbar1]
      _ = (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) + 2 * Q₂ := by ring
  have h_v2pp_s : (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃) =
      (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + 2 * Q₃ := by
    calc (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃)
        = Q₃ * (2 * tbar_a + 1) + P₃ * (2 * u_c + 1) := h_u2w1_s
      _ = Q₃ * ((2 * tbar_a - 1 + 1) + 1) + P₃ * (2 * u_c + 1) := by rw [h_2tbar1]
      _ = (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1)) + 2 * Q₃ := by ring
  have h_e1p_w : (2 * w_a * b + Q₂) + P₂ * d = (Q₂ * (2 * t_a + 1) + P₂ * d) + 2 * w_p := by
    rw [h_2wab_Q]; ring
  have h_e1p_s : (2 * s_a * b + Q₃) + P₃ * d = (Q₃ * (2 * t_a + 1) + P₃ * d) + 2 * s_p := by
    rw [h_2sab_Q]; ring
  have h_e2p_w : (2 * wbar_a * b + Q₂) + P₂ * d = (Q₂ * (2 * tbar_a - 1) + P₂ * d) + 2 * wbar_p := by
    rw [h_2wbara_Q]; ring
  have h_e2p_s : (2 * sbar_a * b + Q₃) + P₃ * d = (Q₃ * (2 * tbar_a - 1) + P₃ * d) + 2 * sbar_p := by
    rw [h_2sbara_Q]; ring
  have h_f1p_w : Q₂ * b + (2 * w_c * d + P₂) = (Q₂ * b + P₂ * (2 * u_c + 1)) + 2 * w_p := by
    rw [h_2wcd_P]; ring
  have h_f1p_s : Q₃ * b + (2 * s_c * d + P₃) = (Q₃ * b + P₃ * (2 * u_c + 1)) + 2 * s_p := by
    rw [h_2scd_P]; ring
  have h_f2p_w : Q₂ * b + (2 * v_c * d + P₂) = (Q₂ * b + P₂ * (2 * r_c - 1)) + 2 * v_q := by
    rw [h_2vcd_P]; ring
  have h_f2p_s : Q₃ * b + (2 * z_c * d + P₃) = (Q₃ * b + P₃ * (2 * r_c - 1)) + 2 * z_q := by
    rw [h_2zcd_P]; ring
  -- 2. Exact joint GCDs with R₁'', R₂'', V₁'', V₂''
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
  have h_gcd_sl2 : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
    intro u v
    apply Nat.dvd_antisymm
    · have hX : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ Q₂ * u + P₂ * v := Nat.gcd_dvd_left _ _
      have hY : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ Q₃ * u + P₃ * v := Nat.gcd_dvd_right _ _
      have hv : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ v :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hX Q₃)).mp (h_sl2_Q u v ▸ dvd_mul_of_dvd_left hY Q₂)
      have hu : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ u :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hY P₂)).mp ((h_sl2_P u v).symm ▸ dvd_mul_of_dvd_left hX P₃)
      exact Nat.dvd_gcd hu hv
    · have hu : Nat.gcd u v ∣ u := Nat.gcd_dvd_left u v
      have hv : Nat.gcd u v ∣ v := Nat.gcd_dvd_right u v
      exact Nat.dvd_gcd (dvd_add (dvd_mul_of_dvd_right hu Q₂) (dvd_mul_of_dvd_right hv P₂))
        (dvd_add (dvd_mul_of_dvd_right hu Q₃) (dvd_mul_of_dvd_right hv P₃))
  have h_gcd_left_corner : ∀ G X Y Z : ℕ,
      Nat.gcd G X = Nat.gcd X Z →
      Nat.gcd G (Nat.gcd X Y) = Nat.gcd (Nat.gcd X Y) Z := by
    intro G X Y Z hGX
    rw [← Nat.gcd_assoc, hGX, Nat.gcd_assoc, Nat.gcd_comm Z Y, ← Nat.gcd_assoc]
  have h_gcd_right_corner : ∀ G X Y Z : ℕ,
      Nat.gcd G Y = Nat.gcd Y Z →
      Nat.gcd G (Nat.gcd X Y) = Nat.gcd (Nat.gcd X Y) Z := by
    intro G X Y Z hGY
    rw [Nat.gcd_comm X Y, ← Nat.gcd_assoc, hGY, Nat.gcd_assoc, Nat.gcd_comm Z X, ← Nat.gcd_assoc,
        Nat.gcd_comm Y X]
  have h_u1_r1pp : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
      (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1))) =
      Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * u_c + 1)) (Nat.gcd p q) := by
    rw [h_gcd_sl2]
    exact h_gcd_left_corner _ _ _ _ h_sg_u1_ta1
  have h_w1_r1pp : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
      (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * u_c + 1))) =
      Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * u_c + 1)) (Nat.gcd p q) := by
    rw [h_gcd_sl2]
    exact h_gcd_right_corner _ _ _ _ h_sg_w1_uc1
  have h_u2_r2pp : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
      (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1))) =
      Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * r_c - 1)) (Nat.gcd p (q + 1)) := by
    rw [h_gcd_sl2]
    exact h_gcd_left_corner _ _ _ _ h_sg_u2_tbar_m1
  have h_w2_r2pp : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
      (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1))) =
      Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * r_c - 1)) (Nat.gcd (p - 1) q) := by
    rw [h_gcd_sl2]
    exact h_gcd_right_corner _ _ _ _ h_sg_w2_rc_m1
  have h_cop_r2pp_pair : Nat.Coprime
      (Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
        (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1))))
      (Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
        (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * r_c - 1)))) := by
    rw [h_u2_r2pp, h_w2_r2pp]
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pos
    have h_cop_p : Nat.Coprime p (p - 1) := by
      rw [← hp1]
      exact (Nat.coprime_self_add_left (m := p - 1) (n := 1)).mpr (Nat.coprime_one_left (p - 1))
    have h_cop_pq : Nat.Coprime (Nat.gcd p (q + 1)) (Nat.gcd (p - 1) q) :=
      (h_cop_p.coprime_dvd_left (Nat.gcd_dvd_left p (q + 1))).coprime_dvd_right
        (Nat.gcd_dvd_left (p - 1) q)
    exact (h_cop_pq.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
  have h_u1_v1pp : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
      (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1))) =
      Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * r_c - 1)) (Nat.gcd p q) := by
    rw [h_gcd_sl2]
    exact h_gcd_left_corner _ _ _ _ h_sg_u1_ta1
  have h_w2_v1pp : Nat.gcd (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
      (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * (2 * r_c - 1)) (Q₃ * (2 * t_a + 1) + P₃ * (2 * r_c - 1))) =
      Nat.gcd (Nat.gcd (2 * t_a + 1) (2 * r_c - 1)) (Nat.gcd (p - 1) q) := by
    rw [h_gcd_sl2]
    exact h_gcd_right_corner _ _ _ _ h_sg_w2_rc_m1
  have h_u2_v2pp : Nat.gcd (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
      (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1))) =
      Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * u_c + 1)) (Nat.gcd p (q + 1)) := by
    rw [h_gcd_sl2]
    exact h_gcd_left_corner _ _ _ _ h_sg_u2_tbar_m1
  have h_w1_v2pp : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
      (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * (2 * u_c + 1)) (Q₃ * (2 * tbar_a - 1) + P₃ * (2 * u_c + 1))) =
      Nat.gcd (Nat.gcd (2 * tbar_a - 1) (2 * u_c + 1)) (Nat.gcd p q) := by
    rw [h_gcd_sl2]
    exact h_gcd_right_corner _ _ _ _ h_sg_w1_uc1
  -- 3. Exact joint GCDs and unconditional coprimalities with E₁', E₂', F₁', F₂', and M
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have h_gcd_dq : Nat.gcd d q = d := Nat.gcd_eq_left hd_dvd_q
  have h_gcd_bp : Nat.gcd b p = b := Nat.gcd_eq_left hb_dvd_p
  have h_u1_e1p : Nat.gcd (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))
      (Nat.gcd (Q₂ * (2 * t_a + 1) + P₂ * d) (Q₃ * (2 * t_a + 1) + P₃ * d)) =
      Nat.gcd (2 * t_a + 1) (Nat.gcd p d) := by
    rw [h_gcd_sl2, h_gcd_left_corner _ _ _ _ h_sg_u1_ta1, Nat.gcd_assoc, ← Nat.gcd_assoc d p q,
        Nat.gcd_comm d p, Nat.gcd_assoc p d q, h_gcd_dq]
  have h_w1_f1p : Nat.gcd (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))
      (Nat.gcd (Q₂ * b + P₂ * (2 * u_c + 1)) (Q₃ * b + P₃ * (2 * u_c + 1))) =
      Nat.gcd (2 * u_c + 1) (Nat.gcd b q) := by
    rw [h_gcd_sl2, h_gcd_right_corner _ _ _ _ h_sg_w1_uc1, Nat.gcd_comm b (2 * u_c + 1),
        Nat.gcd_assoc, ← Nat.gcd_assoc b p q, h_gcd_bp]
  have h_cop_u2_e2p : Nat.Coprime (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))
      (Nat.gcd (Q₂ * (2 * tbar_a - 1) + P₂ * d) (Q₃ * (2 * tbar_a - 1) + P₃ * d)) := by
    rw [Nat.Coprime, h_gcd_sl2, h_gcd_left_corner _ _ _ _ h_sg_u2_tbar_m1]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hd : Nat.gcd (Nat.gcd (2 * tbar_a - 1) d) (Nat.gcd p (q + 1)) ∣ d :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hq : Nat.gcd (Nat.gcd (2 * tbar_a - 1) d) (Nat.gcd p (q + 1)) ∣ q :=
      dvd_trans hd hd_dvd_q
    have hq1 : Nat.gcd (Nat.gcd (2 * tbar_a - 1) d) (Nat.gcd p (q + 1)) ∣ q + 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    exact (Nat.dvd_add_right hq).mp hq1
  have h_cop_w2_f2p : Nat.Coprime (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))
      (Nat.gcd (Q₂ * b + P₂ * (2 * r_c - 1)) (Q₃ * b + P₃ * (2 * r_c - 1))) := by
    rw [Nat.Coprime, h_gcd_sl2, h_gcd_right_corner _ _ _ _ h_sg_w2_rc_m1]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hb : Nat.gcd (Nat.gcd b (2 * r_c - 1)) (Nat.gcd (p - 1) q) ∣ b :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hp : Nat.gcd (Nat.gcd b (2 * r_c - 1)) (Nat.gcd (p - 1) q) ∣ p :=
      dvd_trans hb hb_dvd_p
    have hp1 : Nat.gcd (Nat.gcd b (2 * r_c - 1)) (Nat.gcd (p - 1) q) ∣ p - 1 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have h_eq : (p - 1) + 1 = p := Nat.sub_add_cancel hp_pos
    exact (Nat.dvd_add_right hp1).mp (h_eq ▸ hp)
  have h_cop_from_b : ∀ G Y : ℕ, Nat.Coprime G b →
      Nat.Coprime G (Nat.gcd (Q₂ * b + P₂ * Y) (Q₃ * b + P₃ * Y)) := by
    intro G Y hGb
    rw [h_gcd_sl2]
    exact hGb.coprime_dvd_right (Nat.gcd_dvd_left b Y)
  have h_cop_from_d : ∀ G X : ℕ, Nat.Coprime G d →
      Nat.Coprime G (Nat.gcd (Q₂ * X + P₂ * d) (Q₃ * X + P₃ * d)) := by
    intro G X hGd
    rw [h_gcd_sl2]
    exact hGd.coprime_dvd_right (Nat.gcd_dvd_right X d)
  exact ⟨⟨⟨⟨⟨h_v1pp_w, h_v1pp_s⟩, ⟨h_v2pp_w, h_v2pp_s⟩⟩,
           ⟨⟨h_e1p_w, h_e1p_s⟩, ⟨h_e2p_w, h_e2p_s⟩⟩⟩,
          ⟨⟨h_f1p_w, h_f1p_s⟩, ⟨h_f2p_w, h_f2p_s⟩⟩⟩,
         ⟨⟨⟨h_u1_r1pp, h_w1_r1pp⟩, ⟨h_u2_r2pp, h_w2_r2pp, h_cop_r2pp_pair⟩⟩,
          ⟨⟨h_u1_v1pp, h_w2_v1pp⟩, ⟨h_u2_v2pp, h_w1_v2pp⟩⟩⟩,
         ⟨⟨⟨h_u1_e1p, h_w1_f1p⟩, ⟨h_cop_u2_e2p, h_cop_w2_f2p⟩⟩,
          ⟨⟨⟨h_cop_from_b _ _ h_cop_u1_b, h_cop_from_b _ _ h_cop_u1_b, h_cop_from_b _ _ h_cop_u1_b⟩,
            ⟨h_cop_from_b _ _ h_cop_u2_b, h_cop_from_b _ _ h_cop_u2_b, h_cop_from_b _ _ h_cop_u2_b⟩⟩,
           ⟨⟨h_cop_from_d _ _ h_cop_w1_d, h_cop_from_d _ _ h_cop_w1_d, h_cop_from_d _ _ h_cop_w1_d⟩,
            ⟨h_cop_from_d _ _ h_cop_w2_d, h_cop_from_d _ _ h_cop_w2_d, h_cop_from_d _ _ h_cop_w2_d⟩⟩⟩⟩⟩

/-- **Unimodular Global Inversion and Exact Coordinate GCDs of Diagonal and Mixed Vectors (Theorem 279)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`D₁ = (w_a * b + w_c * d, s_a * b + s_c * d)`, `D₂ = (wbar_a * b + v_c * d, sbar_a * b + z_c * d)`,
`A₁ = (w_a * b + P₂ * d, s_a * b + P₃ * d)`, `A₂ = (wbar_a * b + P₂ * d, sbar_a * b + P₃ * d)`,
`B₁ = (Q₂ * b + w_c * d, Q₃ * b + s_c * d)`, `B₂ = (Q₂ * b + v_c * d, Q₃ * b + z_c * d)`:
1. **Unimodular `SL₂(ℤ)` Global Inversion of `D₁, D₂, A₁, A₂, B₁, B₂`**:
   - `(w_a * b + w_c * d) + (q + b * q_a) * Q₂ = (p + d * p_c) * P₂` and `(s_a * b + s_c * d) + (q + b * q_a) * Q₃ = (p + d * p_c) * P₃`,
   - `(wbar_a * b + v_c * d) + (p + d * k_c) * P₂ = (q + b * (q_a + 1)) * Q₂` and `(sbar_a * b + z_c * d) + (p + d * k_c) * P₃ = (q + b * (q_a + 1)) * Q₃`,
   - `(w_a * b + P₂ * d) + b * q_a * Q₂ = (p + d) * P₂` and `(s_a * b + P₃ * d) + b * q_a * Q₃ = (p + d) * P₃`,
   - `(wbar_a * b + P₂ * d) + p * P₂ = b * (q_a + 1) * Q₂ + d * P₂` and `(sbar_a * b + P₃ * d) + p * P₃ = b * (q_a + 1) * Q₃ + d * P₃`,
   - `b ≤ q`, `(Q₂ * b + w_c * d) + (q - b) * Q₂ = d * p_c * P₂`, and `(Q₃ * b + s_c * d) + (q - b) * Q₃ = d * p_c * P₃`,
   - `(Q₂ * b + v_c * d) + d * k_c * P₂ = (q + b) * Q₂` and `(Q₃ * b + z_c * d) + d * k_c * P₃ = (q + b) * Q₃`.
2. **Exact Convergent-Free Coordinate GCDs of `D₁, D₂, A₁, A₂, B₁, B₂`**:
   - `gcd(w_a * b + w_c * d, s_a * b + s_c * d) = gcd(p + d * p_c, q + b * q_a)` and `= gcd(2 * p + u_c, q + b * q_a)`,
   - `gcd(wbar_a * b + v_c * d, sbar_a * b + z_c * d) = gcd(p + d * k_c, q + b * (q_a + 1))` and `= gcd(p + d * k_c, 2 * q + tbar_a)`,
   - `gcd(w_a * b + P₂ * d, s_a * b + P₃ * d) = gcd(p + d, b * q_a)`,
   - `(d ≤ p → gcd(wbar_a * b + P₂ * d, sbar_a * b + P₃ * d) = gcd(p - d, b * (q_a + 1)))` and `(p ≤ d → gcd(wbar_a * b + P₂ * d, sbar_a * b + P₃ * d) = gcd(b * (q_a + 1), d - p))`,
   - `gcd(Q₂ * b + w_c * d, Q₃ * b + s_c * d) = gcd(d * p_c, q - b)` and `gcd(Q₂ * b + v_c * d, Q₃ * b + z_c * d) = gcd(d * k_c, q + b)`.
3. **Exact Joint GCDs of Opposite Mixed Pairs `(A₁, A₂)`, `(B₁, B₂)` and Diagonal Pair `(D₁, D₂)`**:
   - `gcd(gcd(w_a * b + P₂ * d, s_a * b + P₃ * d), gcd(wbar_a * b + P₂ * d, sbar_a * b + P₃ * d)) = gcd(b, d)`,
   - `gcd(gcd(Q₂ * b + w_c * d, Q₃ * b + s_c * d), gcd(Q₂ * b + v_c * d, Q₃ * b + z_c * d)) = gcd(b, d)`,
   - `gcd(gcd(w_a * b + w_c * d, s_a * b + s_c * d), gcd(wbar_a * b + v_c * d, sbar_a * b + z_c * d)) = gcd(b, d)`.
4. **Bridges from `(D₁, D₂, O₁, O₂)` to `(U₁, U₂, W₁, W₂)`**:
   - `U₁ + W₁ = 2 * D₁ + (Q₂ + P₂, Q₃ + P₃)` and `U₂ + W₂ = 2 * D₂ + (Q₂ + P₂, Q₃ + P₃)`,
   - `U₁ + W₂ = 2 * O₁ + (Q₂ + P₂, Q₃ + P₃)` and `U₂ + W₁ = 2 * O₂ + (Q₂ + P₂, Q₃ + P₃)`. -/
theorem unimodular_global_inversion_and_exact_coord_gcds_of_diagonal_and_mixed_vectors_of_lt_Q₃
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
    -- 1. Unimodular SL₂(ℤ) global inversion of D₁, D₂, A₁, A₂, B₁, B₂
    (((((w_a * b + w_c * d) + (q + b * q_a) * Q₂ = (p + d * p_c) * P₂ ∧
        (s_a * b + s_c * d) + (q + b * q_a) * Q₃ = (p + d * p_c) * P₃) ∧
       ((wbar_a * b + v_c * d) + (p + d * k_c) * P₂ = (q + b * (q_a + 1)) * Q₂ ∧
        (sbar_a * b + z_c * d) + (p + d * k_c) * P₃ = (q + b * (q_a + 1)) * Q₃)) ∧
      (((w_a * b + P₂ * d) + b * q_a * Q₂ = (p + d) * P₂ ∧
        (s_a * b + P₃ * d) + b * q_a * Q₃ = (p + d) * P₃) ∧
       ((wbar_a * b + P₂ * d) + p * P₂ = b * (q_a + 1) * Q₂ + d * P₂ ∧
        (sbar_a * b + P₃ * d) + p * P₃ = b * (q_a + 1) * Q₃ + d * P₃))) ∧
     ((b ≤ q ∧
       (Q₂ * b + w_c * d) + (q - b) * Q₂ = d * p_c * P₂ ∧
       (Q₃ * b + s_c * d) + (q - b) * Q₃ = d * p_c * P₃) ∧
      ((Q₂ * b + v_c * d) + d * k_c * P₂ = (q + b) * Q₂ ∧
       (Q₃ * b + z_c * d) + d * k_c * P₃ = (q + b) * Q₃))) ∧
    -- 2. Exact convergent-free coordinate GCDs of D₁, D₂, A₁, A₂, B₁, B₂
    (((Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d) = Nat.gcd (p + d * p_c) (q + b * q_a) ∧
       Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d) = Nat.gcd (2 * p + u_c) (q + b * q_a)) ∧
      (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d) = Nat.gcd (p + d * k_c) (q + b * (q_a + 1)) ∧
       Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d) = Nat.gcd (p + d * k_c) (2 * q + tbar_a))) ∧
     ((Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d) = Nat.gcd (p + d) (b * q_a) ∧
       (d ≤ p → Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d) = Nat.gcd (p - d) (b * (q_a + 1))) ∧
       (p ≤ d → Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d) = Nat.gcd (b * (q_a + 1)) (d - p))) ∧
      (Nat.gcd (Q₂ * b + w_c * d) (Q₃ * b + s_c * d) = Nat.gcd (d * p_c) (q - b) ∧
       Nat.gcd (Q₂ * b + v_c * d) (Q₃ * b + z_c * d) = Nat.gcd (d * k_c) (q + b)))) ∧
    -- 3. Exact joint GCDs of opposite mixed pairs (A₁, A₂), (B₁, B₂) and diagonal pair (D₁, D₂)
    (Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d))
       (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) = Nat.gcd b d ∧
     Nat.gcd (Nat.gcd (Q₂ * b + w_c * d) (Q₃ * b + s_c * d))
       (Nat.gcd (Q₂ * b + v_c * d) (Q₃ * b + z_c * d)) = Nat.gcd b d ∧
     Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d))
       (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d)) = Nat.gcd b d) ∧
    -- 4. Bridges from (D₁, D₂, O₁, O₂) to (U₁, U₂, W₁, W₂)
    ((((2 * w_a * b + Q₂) + (2 * w_c * d + P₂) = 2 * (w_a * b + w_c * d) + (Q₂ + P₂) ∧
       (2 * s_a * b + Q₃) + (2 * s_c * d + P₃) = 2 * (s_a * b + s_c * d) + (Q₃ + P₃)) ∧
      ((2 * wbar_a * b + Q₂) + (2 * v_c * d + P₂) = 2 * (wbar_a * b + v_c * d) + (Q₂ + P₂) ∧
       (2 * sbar_a * b + Q₃) + (2 * z_c * d + P₃) = 2 * (sbar_a * b + z_c * d) + (Q₃ + P₃))) ∧
     (((2 * w_a * b + Q₂) + (2 * v_c * d + P₂) = 2 * (w_a * b + v_c * d) + (Q₂ + P₂) ∧
       (2 * s_a * b + Q₃) + (2 * z_c * d + P₃) = 2 * (s_a * b + z_c * d) + (Q₃ + P₃)) ∧
      ((2 * wbar_a * b + Q₂) + (2 * w_c * d + P₂) = 2 * (wbar_a * b + w_c * d) + (Q₂ + P₂) ∧
       (2 * sbar_a * b + Q₃) + (2 * s_c * d + P₃) = 2 * (sbar_a * b + s_c * d) + (Q₃ + P₃)))) := by
  intro q q_a w_a s_a wbar_a sbar_a tbar_a k_c p_c v_c z_c w_c s_c u_c hq_fac
  let w_p := (P₂ * p) % Q₂
  let s_p := (P₃ * p) % Q₃
  let t_a := q - b * q_a
  let r_c := p - d * k_c
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  obtain ⟨⟨hq_P₂, hq_P₃⟩, _, _⟩ :=
    floor_eq_div_even_and_odd_of_lt_Q₃ hQ₂ hQ₃ hα_lo hα_hi h_det3 hp_lt
  change q = (P₂ * p) / Q₂ at hq_P₂
  change q = (P₃ * p) / Q₃ at hq_P₃
  have h_P₂p : P₂ * p = Q₂ * q + w_p := by
    have h := (Nat.div_add_mod (P₂ * p) Q₂).symm
    rwa [← hq_P₂] at h
  have h_P₃p : P₃ * p = Q₃ * q + s_p := by
    have h := (Nat.div_add_mod (P₃ * p) Q₃).symm
    rwa [← hq_P₃] at h
  clear hq_P₂ hq_P₃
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
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_add : q + tbar_a = b * (q_a + 1) := h_diag.1.1.2.2.2
  have h_rc_add : d * k_c + r_c = p := h_diag.1.2.2.2.2
  clear h_diag
  have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (h0 ▸ dvd_zero Q₂))
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 => hp_ndvd (by
    rw [hp_fac, h0, zero_mul]
    exact dvd_zero Q₂))
  have hp_le_q : p ≤ q := by
    have h_wp_lt : w_p < Q₂ := Nat.mod_lt (P₂ * p) hQ₂
    have h1 : Q₂ * p < Q₂ * (q + 1) := by
      calc Q₂ * p ≤ P₂ * p := Nat.mul_le_mul_right p hQ₂_le_P₂
        _ = Q₂ * q + w_p := h_P₂p
        _ < Q₂ * q + Q₂ := Nat.add_lt_add_left h_wp_lt (Q₂ * q)
        _ = Q₂ * (q + 1) := by ring
    exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left h1 (Nat.zero_le Q₂))
  have hb_le_q : b ≤ q := by
    have hb_le_p : b ≤ p := by rw [hp_fac]; exact Nat.le_mul_of_pos_left b ha_pos
    exact le_trans hb_le_p hp_le_q
  have h_qb : (q - b) + b = q := Nat.sub_add_cancel hb_le_q
  -- Basic cofactor global inversions
  have h_inv_wa : w_a * b + b * q_a * Q₂ = p * P₂ := by
    calc w_a * b + b * q_a * Q₂
        = (Q₂ * t_a + w_p) + b * q_a * Q₂ := by rw [h_wab]
      _ = Q₂ * (b * q_a + t_a) + w_p := by ring
      _ = Q₂ * q + w_p := by rw [h_bqa_ta]
      _ = P₂ * p := h_P₂p.symm
      _ = p * P₂ := by ring
  have h_inv_sa : s_a * b + b * q_a * Q₃ = p * P₃ := by
    calc s_a * b + b * q_a * Q₃
        = (Q₃ * t_a + s_p) + b * q_a * Q₃ := by rw [h_sab]
      _ = Q₃ * (b * q_a + t_a) + s_p := by ring
      _ = Q₃ * q + s_p := by rw [h_bqa_ta]
      _ = P₃ * p := h_P₃p.symm
      _ = p * P₃ := by ring
  have h_inv_wbara : wbar_a * b + p * P₂ = b * (q_a + 1) * Q₂ := by
    calc wbar_a * b + p * P₂
        = wbar_a * b + P₂ * p := by ring
      _ = wbar_a * b + (Q₂ * q + w_p) := by rw [h_P₂p]
      _ = (wbar_a * b + w_p) + Q₂ * q := by ring
      _ = Q₂ * tbar_a + Q₂ * q := by rw [h_wbara]
      _ = (q + tbar_a) * Q₂ := by ring
      _ = b * (q_a + 1) * Q₂ := by rw [h_tbar_add]
  have h_inv_sbara : sbar_a * b + p * P₃ = b * (q_a + 1) * Q₃ := by
    calc sbar_a * b + p * P₃
        = sbar_a * b + P₃ * p := by ring
      _ = sbar_a * b + (Q₃ * q + s_p) := by rw [h_P₃p]
      _ = (sbar_a * b + s_p) + Q₃ * q := by ring
      _ = Q₃ * tbar_a + Q₃ * q := by rw [h_sbara]
      _ = (q + tbar_a) * Q₃ := by ring
      _ = b * (q_a + 1) * Q₃ := by rw [h_tbar_add]
  have h_inv_wc : w_c * d + q * Q₂ = d * p_c * P₂ := by
    calc w_c * d + q * Q₂
        = (P₂ * u_c + w_p) + q * Q₂ := by rw [h_wcd]
      _ = P₂ * u_c + (Q₂ * q + w_p) := by ring
      _ = P₂ * u_c + P₂ * p := by rw [← h_P₂p]
      _ = (p + u_c) * P₂ := by ring
      _ = d * p_c * P₂ := by rw [h_p_uc]
  have h_inv_sc : s_c * d + q * Q₃ = d * p_c * P₃ := by
    calc s_c * d + q * Q₃
        = (P₃ * u_c + s_p) + q * Q₃ := by rw [h_scd]
      _ = P₃ * u_c + (Q₃ * q + s_p) := by ring
      _ = P₃ * u_c + P₃ * p := by rw [← h_P₃p]
      _ = (p + u_c) * P₃ := by ring
      _ = d * p_c * P₃ := by rw [h_p_uc]
  have h_inv_vc : v_c * d + d * k_c * P₂ = q * Q₂ := by
    apply Nat.add_right_cancel (m := w_p)
    calc (v_c * d + d * k_c * P₂) + w_p
        = (v_c * d + w_p) + d * k_c * P₂ := by ring
      _ = P₂ * r_c + d * k_c * P₂ := by rw [h_vcd]
      _ = P₂ * (d * k_c + r_c) := by ring
      _ = P₂ * p := by rw [h_rc_add]
      _ = Q₂ * q + w_p := h_P₂p
      _ = q * Q₂ + w_p := by ring
  have h_inv_zc : z_c * d + d * k_c * P₃ = q * Q₃ := by
    apply Nat.add_right_cancel (m := s_p)
    calc (z_c * d + d * k_c * P₃) + s_p
        = (z_c * d + s_p) + d * k_c * P₃ := by ring
      _ = P₃ * r_c + d * k_c * P₃ := by rw [h_zcd]
      _ = P₃ * (d * k_c + r_c) := by ring
      _ = P₃ * p := by rw [h_rc_add]
      _ = Q₃ * q + s_p := h_P₃p
      _ = q * Q₃ + s_p := by ring
  -- 1. Unimodular SL₂(ℤ) global inversion of D₁, D₂, A₁, A₂, B₁, B₂
  have h_inv_d1_w : (w_a * b + w_c * d) + (q + b * q_a) * Q₂ = (p + d * p_c) * P₂ := by
    calc (w_a * b + w_c * d) + (q + b * q_a) * Q₂
        = (w_a * b + b * q_a * Q₂) + (w_c * d + q * Q₂) := by ring
      _ = p * P₂ + d * p_c * P₂ := by rw [h_inv_wa, h_inv_wc]
      _ = (p + d * p_c) * P₂ := by ring
  have h_inv_d1_s : (s_a * b + s_c * d) + (q + b * q_a) * Q₃ = (p + d * p_c) * P₃ := by
    calc (s_a * b + s_c * d) + (q + b * q_a) * Q₃
        = (s_a * b + b * q_a * Q₃) + (s_c * d + q * Q₃) := by ring
      _ = p * P₃ + d * p_c * P₃ := by rw [h_inv_sa, h_inv_sc]
      _ = (p + d * p_c) * P₃ := by ring
  have h_inv_d2_w : (wbar_a * b + v_c * d) + (p + d * k_c) * P₂ = (q + b * (q_a + 1)) * Q₂ := by
    calc (wbar_a * b + v_c * d) + (p + d * k_c) * P₂
        = (wbar_a * b + p * P₂) + (v_c * d + d * k_c * P₂) := by ring
      _ = b * (q_a + 1) * Q₂ + q * Q₂ := by rw [h_inv_wbara, h_inv_vc]
      _ = (q + b * (q_a + 1)) * Q₂ := by ring
  have h_inv_d2_s : (sbar_a * b + z_c * d) + (p + d * k_c) * P₃ = (q + b * (q_a + 1)) * Q₃ := by
    calc (sbar_a * b + z_c * d) + (p + d * k_c) * P₃
        = (sbar_a * b + p * P₃) + (z_c * d + d * k_c * P₃) := by ring
      _ = b * (q_a + 1) * Q₃ + q * Q₃ := by rw [h_inv_sbara, h_inv_zc]
      _ = (q + b * (q_a + 1)) * Q₃ := by ring
  have h_inv_a1_w : (w_a * b + P₂ * d) + b * q_a * Q₂ = (p + d) * P₂ := by
    calc (w_a * b + P₂ * d) + b * q_a * Q₂
        = (w_a * b + b * q_a * Q₂) + P₂ * d := by ring
      _ = p * P₂ + P₂ * d := by rw [h_inv_wa]
      _ = (p + d) * P₂ := by ring
  have h_inv_a1_s : (s_a * b + P₃ * d) + b * q_a * Q₃ = (p + d) * P₃ := by
    calc (s_a * b + P₃ * d) + b * q_a * Q₃
        = (s_a * b + b * q_a * Q₃) + P₃ * d := by ring
      _ = p * P₃ + P₃ * d := by rw [h_inv_sa]
      _ = (p + d) * P₃ := by ring
  have h_inv_a2_w : (wbar_a * b + P₂ * d) + p * P₂ = b * (q_a + 1) * Q₂ + d * P₂ := by
    calc (wbar_a * b + P₂ * d) + p * P₂
        = (wbar_a * b + p * P₂) + d * P₂ := by ring
      _ = b * (q_a + 1) * Q₂ + d * P₂ := by rw [h_inv_wbara]
  have h_inv_a2_s : (sbar_a * b + P₃ * d) + p * P₃ = b * (q_a + 1) * Q₃ + d * P₃ := by
    calc (sbar_a * b + P₃ * d) + p * P₃
        = (sbar_a * b + p * P₃) + d * P₃ := by ring
      _ = b * (q_a + 1) * Q₃ + d * P₃ := by rw [h_inv_sbara]
  have h_inv_b1_w : (Q₂ * b + w_c * d) + (q - b) * Q₂ = d * p_c * P₂ := by
    calc (Q₂ * b + w_c * d) + (q - b) * Q₂
        = w_c * d + ((q - b) + b) * Q₂ := by ring
      _ = w_c * d + q * Q₂ := by rw [h_qb]
      _ = d * p_c * P₂ := h_inv_wc
  have h_inv_b1_s : (Q₃ * b + s_c * d) + (q - b) * Q₃ = d * p_c * P₃ := by
    calc (Q₃ * b + s_c * d) + (q - b) * Q₃
        = s_c * d + ((q - b) + b) * Q₃ := by ring
      _ = s_c * d + q * Q₃ := by rw [h_qb]
      _ = d * p_c * P₃ := h_inv_sc
  have h_inv_b2_w : (Q₂ * b + v_c * d) + d * k_c * P₂ = (q + b) * Q₂ := by
    calc (Q₂ * b + v_c * d) + d * k_c * P₂
        = (v_c * d + d * k_c * P₂) + Q₂ * b := by ring
      _ = q * Q₂ + Q₂ * b := by rw [h_inv_vc]
      _ = (q + b) * Q₂ := by ring
  have h_inv_b2_s : (Q₃ * b + z_c * d) + d * k_c * P₃ = (q + b) * Q₃ := by
    calc (Q₃ * b + z_c * d) + d * k_c * P₃
        = (z_c * d + d * k_c * P₃) + Q₃ * b := by ring
      _ = q * Q₃ + Q₃ * b := by rw [h_inv_zc]
      _ = (q + b) * Q₃ := by ring
  -- 2. Universal unimodular GCD lemmas and coordinate GCDs
  have h_gcd_from_inv_P : ∀ X Y U V : ℕ,
      X + V * Q₂ = U * P₂ → Y + V * Q₃ = U * P₃ → Nat.gcd X Y = Nat.gcd U V := by
    intro X Y U V hX hY
    have h_detQ : Y * Q₂ = X * Q₃ + U := by
      apply Nat.add_right_cancel (m := V * Q₂ * Q₃)
      calc Y * Q₂ + V * Q₂ * Q₃
          = (Y + V * Q₃) * Q₂ := by ring
        _ = (U * P₃) * Q₂ := by rw [hY]
        _ = U * (P₃ * Q₂) := by ring
        _ = U * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = (U * P₂) * Q₃ + U := by ring
        _ = (X + V * Q₂) * Q₃ + U := by rw [← hX]
        _ = (X * Q₃ + U) + V * Q₂ * Q₃ := by ring
    have h_detP : Y * P₂ = X * P₃ + V := by
      apply Nat.add_right_cancel (m := V * P₂ * Q₃)
      calc Y * P₂ + V * P₂ * Q₃
          = (Y + V * Q₃) * P₂ := by ring
        _ = (U * P₃) * P₂ := by rw [hY]
        _ = (U * P₂) * P₃ := by ring
        _ = (X + V * Q₂) * P₃ := by rw [← hX]
        _ = X * P₃ + V * (P₃ * Q₂) := by ring
        _ = X * P₃ + V * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = (X * P₃ + V) + V * P₂ * Q₃ := by ring
    apply Nat.dvd_antisymm
    · have hdX : Nat.gcd X Y ∣ X := Nat.gcd_dvd_left X Y
      have hdY : Nat.gcd X Y ∣ Y := Nat.gcd_dvd_right X Y
      have hdU : Nat.gcd X Y ∣ U :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hdX Q₃)).mp (h_detQ ▸ dvd_mul_of_dvd_left hdY Q₂)
      have hdV : Nat.gcd X Y ∣ V :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hdX P₃)).mp (h_detP ▸ dvd_mul_of_dvd_left hdY P₂)
      exact Nat.dvd_gcd hdU hdV
    · have hdU : Nat.gcd U V ∣ U := Nat.gcd_dvd_left U V
      have hdV : Nat.gcd U V ∣ V := Nat.gcd_dvd_right U V
      have hdX : Nat.gcd U V ∣ X :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hdV Q₂)).mp (hX.symm ▸ dvd_mul_of_dvd_left hdU P₂)
      have hdY : Nat.gcd U V ∣ Y :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hdV Q₃)).mp (hY.symm ▸ dvd_mul_of_dvd_left hdU P₃)
      exact Nat.dvd_gcd hdX hdY
  have h_gcd_from_inv_Q : ∀ X Y U V : ℕ,
      X + U * P₂ = V * Q₂ → Y + U * P₃ = V * Q₃ → Nat.gcd X Y = Nat.gcd U V := by
    intro X Y U V hX hY
    have h_detQ : X * Q₃ = Y * Q₂ + U := by
      apply Nat.add_right_cancel (m := U * P₂ * Q₃)
      calc X * Q₃ + U * P₂ * Q₃
          = (X + U * P₂) * Q₃ := by ring
        _ = (V * Q₂) * Q₃ := by rw [hX]
        _ = (V * Q₃) * Q₂ := by ring
        _ = (Y + U * P₃) * Q₂ := by rw [← hY]
        _ = Y * Q₂ + U * (P₃ * Q₂) := by ring
        _ = Y * Q₂ + U * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = (Y * Q₂ + U) + U * P₂ * Q₃ := by ring
    have h_detP : X * P₃ = Y * P₂ + V := by
      apply Nat.add_right_cancel (m := U * P₂ * P₃)
      calc X * P₃ + U * P₂ * P₃
          = (X + U * P₂) * P₃ := by ring
        _ = (V * Q₂) * P₃ := by rw [hX]
        _ = V * (P₃ * Q₂) := by ring
        _ = V * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = (V * Q₃) * P₂ + V := by ring
        _ = (Y + U * P₃) * P₂ + V := by rw [← hY]
        _ = (Y * P₂ + V) + U * P₂ * P₃ := by ring
    apply Nat.dvd_antisymm
    · have hdX : Nat.gcd X Y ∣ X := Nat.gcd_dvd_left X Y
      have hdY : Nat.gcd X Y ∣ Y := Nat.gcd_dvd_right X Y
      have hdU : Nat.gcd X Y ∣ U :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hdY Q₂)).mp (h_detQ ▸ dvd_mul_of_dvd_left hdX Q₃)
      have hdV : Nat.gcd X Y ∣ V :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hdY P₂)).mp (h_detP ▸ dvd_mul_of_dvd_left hdX P₃)
      exact Nat.dvd_gcd hdU hdV
    · have hdU : Nat.gcd U V ∣ U := Nat.gcd_dvd_left U V
      have hdV : Nat.gcd U V ∣ V := Nat.gcd_dvd_right U V
      have hdX : Nat.gcd U V ∣ X :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hdU P₂)).mp (hX.symm ▸ dvd_mul_of_dvd_left hdV Q₂)
      have hdY : Nat.gcd U V ∣ Y :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hdU P₃)).mp (hY.symm ▸ dvd_mul_of_dvd_left hdV Q₃)
      exact Nat.dvd_gcd hdX hdY
  have h_gcd_d1_1 : Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d) =
      Nat.gcd (p + d * p_c) (q + b * q_a) :=
    h_gcd_from_inv_P _ _ _ _ h_inv_d1_w h_inv_d1_s
  have h_2p_uc : 2 * p + u_c = p + d * p_c := by
    calc 2 * p + u_c = p + (p + u_c) := by ring
      _ = p + d * p_c := by rw [h_p_uc]
  have h_gcd_d1_2 : Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d) =
      Nat.gcd (2 * p + u_c) (q + b * q_a) := by
    rw [h_2p_uc]; exact h_gcd_d1_1
  have h_gcd_d2_1 : Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d) =
      Nat.gcd (p + d * k_c) (q + b * (q_a + 1)) :=
    h_gcd_from_inv_Q _ _ _ _ h_inv_d2_w h_inv_d2_s
  have h_2q_tbar : 2 * q + tbar_a = q + b * (q_a + 1) := by
    calc 2 * q + tbar_a = q + (q + tbar_a) := by ring
      _ = q + b * (q_a + 1) := by rw [h_tbar_add]
  have h_gcd_d2_2 : Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d) =
      Nat.gcd (p + d * k_c) (2 * q + tbar_a) := by
    rw [h_2q_tbar]; exact h_gcd_d2_1
  have h_gcd_a1 : Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d) = Nat.gcd (p + d) (b * q_a) :=
    h_gcd_from_inv_P _ _ _ _ h_inv_a1_w h_inv_a1_s
  have h_gcd_a2_le_p : d ≤ p →
      Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d) = Nat.gcd (p - d) (b * (q_a + 1)) := by
    intro h_le
    have h_pd : (p - d) + d = p := Nat.sub_add_cancel h_le
    have hw : (wbar_a * b + P₂ * d) + (p - d) * P₂ = b * (q_a + 1) * Q₂ := by
      apply Nat.add_right_cancel (m := d * P₂)
      calc ((wbar_a * b + P₂ * d) + (p - d) * P₂) + d * P₂
          = (wbar_a * b + P₂ * d) + ((p - d) + d) * P₂ := by ring
        _ = (wbar_a * b + P₂ * d) + p * P₂ := by rw [h_pd]
        _ = b * (q_a + 1) * Q₂ + d * P₂ := h_inv_a2_w
    have hs : (sbar_a * b + P₃ * d) + (p - d) * P₃ = b * (q_a + 1) * Q₃ := by
      apply Nat.add_right_cancel (m := d * P₃)
      calc ((sbar_a * b + P₃ * d) + (p - d) * P₃) + d * P₃
          = (sbar_a * b + P₃ * d) + ((p - d) + d) * P₃ := by ring
        _ = (sbar_a * b + P₃ * d) + p * P₃ := by rw [h_pd]
        _ = b * (q_a + 1) * Q₃ + d * P₃ := h_inv_a2_s
    exact h_gcd_from_inv_Q _ _ _ _ hw hs
  have h_gcd_a2_le_d : p ≤ d →
      Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d) = Nat.gcd (b * (q_a + 1)) (d - p) := by
    intro h_le
    have h_dp : (d - p) + p = d := Nat.sub_add_cancel h_le
    have hw : wbar_a * b + P₂ * d = Q₂ * (b * (q_a + 1)) + P₂ * (d - p) := by
      apply Nat.add_right_cancel (m := p * P₂)
      calc (wbar_a * b + P₂ * d) + p * P₂
          = b * (q_a + 1) * Q₂ + d * P₂ := h_inv_a2_w
        _ = b * (q_a + 1) * Q₂ + ((d - p) + p) * P₂ := by rw [h_dp]
        _ = (Q₂ * (b * (q_a + 1)) + P₂ * (d - p)) + p * P₂ := by ring
    have hs : sbar_a * b + P₃ * d = Q₃ * (b * (q_a + 1)) + P₃ * (d - p) := by
      apply Nat.add_right_cancel (m := p * P₃)
      calc (sbar_a * b + P₃ * d) + p * P₃
          = b * (q_a + 1) * Q₃ + d * P₃ := h_inv_a2_s
        _ = b * (q_a + 1) * Q₃ + ((d - p) + p) * P₃ := by rw [h_dp]
        _ = (Q₃ * (b * (q_a + 1)) + P₃ * (d - p)) + p * P₃ := by ring
    rw [hw, hs]
    let u := b * (q_a + 1)
    let v := d - p
    have h_sl2_Q : (Q₃ * u + P₃ * v) * Q₂ = (Q₂ * u + P₂ * v) * Q₃ + v := by
      calc (Q₃ * u + P₃ * v) * Q₂ = Q₂ * Q₃ * u + (P₃ * Q₂) * v := by ring
        _ = Q₂ * Q₃ * u + (Q₃ * P₂ + 1) * v := by rw [h_det3]
        _ = (Q₂ * u + P₂ * v) * Q₃ + v := by ring
    have h_sl2_P : (Q₃ * u + P₃ * v) * P₂ + u = (Q₂ * u + P₂ * v) * P₃ := by
      calc (Q₃ * u + P₃ * v) * P₂ + u = (Q₃ * P₂ + 1) * u + P₂ * P₃ * v := by ring
        _ = (P₃ * Q₂) * u + P₂ * P₃ * v := by rw [← h_det3]
        _ = (Q₂ * u + P₂ * v) * P₃ := by ring
    apply Nat.dvd_antisymm
    · have hX : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ Q₂ * u + P₂ * v := Nat.gcd_dvd_left _ _
      have hY : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ Q₃ * u + P₃ * v := Nat.gcd_dvd_right _ _
      have hv : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ v :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hX Q₃)).mp (h_sl2_Q ▸ dvd_mul_of_dvd_left hY Q₂)
      have hu : Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) ∣ u :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hY P₂)).mp (h_sl2_P.symm ▸ dvd_mul_of_dvd_left hX P₃)
      exact Nat.dvd_gcd hu hv
    · have hu : Nat.gcd u v ∣ u := Nat.gcd_dvd_left u v
      have hv : Nat.gcd u v ∣ v := Nat.gcd_dvd_right u v
      exact Nat.dvd_gcd (dvd_add (dvd_mul_of_dvd_right hu Q₂) (dvd_mul_of_dvd_right hv P₂))
        (dvd_add (dvd_mul_of_dvd_right hu Q₃) (dvd_mul_of_dvd_right hv P₃))
  have h_gcd_b1 : Nat.gcd (Q₂ * b + w_c * d) (Q₃ * b + s_c * d) = Nat.gcd (d * p_c) (q - b) :=
    h_gcd_from_inv_P _ _ _ _ h_inv_b1_w h_inv_b1_s
  have h_gcd_b2 : Nat.gcd (Q₂ * b + v_c * d) (Q₃ * b + z_c * d) = Nat.gcd (d * k_c) (q + b) :=
    h_gcd_from_inv_Q _ _ _ _ h_inv_b2_w h_inv_b2_s
  -- 3. Exact joint GCDs of (A₁, A₂), (B₁, B₂), and (D₁, D₂)
  have hb_dvd_p : b ∣ p := ⟨a, by rw [hp_fac, mul_comm]⟩
  have hd_dvd_q : d ∣ q := ⟨c, by rw [hq_fac, mul_comm]⟩
  have h_pc : p_c = k_c + 1 := rfl
  have h_jg_a1_a2 : Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d))
      (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) = Nat.gcd b d := by
    apply Nat.dvd_antisymm
    · have h1 : Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d))
          (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) ∣
          Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d) := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d))
          (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) ∣
          Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d) := Nat.gcd_dvd_right _ _
      have h_pd : Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d))
          (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) ∣ p + d :=
        dvd_trans h1 (h_gcd_a1.symm ▸ Nat.gcd_dvd_left _ _)
      have h_bqa : Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d))
          (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) ∣ b * q_a :=
        dvd_trans h1 (h_gcd_a1.symm ▸ Nat.gcd_dvd_right _ _)
      have h_bqa1 : Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d))
          (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) ∣ b * (q_a + 1) := by
        rcases le_total d p with hle | hle
        · exact dvd_trans h2 ((h_gcd_a2_le_p hle).symm ▸ Nat.gcd_dvd_right _ _)
        · exact dvd_trans h2 ((h_gcd_a2_le_d hle).symm ▸ Nat.gcd_dvd_left _ _)
      have h_b_step : b * q_a + b = b * (q_a + 1) := by ring
      have hb : Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d))
          (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) ∣ b :=
        (Nat.dvd_add_right h_bqa).mp (h_b_step.symm ▸ h_bqa1)
      have hp : Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d))
          (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) ∣ p := dvd_trans hb hb_dvd_p
      have hd : Nat.gcd (Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d))
          (Nat.gcd (wbar_a * b + P₂ * d) (sbar_a * b + P₃ * d)) ∣ d :=
        (Nat.dvd_add_right hp).mp h_pd
      exact Nat.dvd_gcd hb hd
    · have hb : Nat.gcd b d ∣ b := Nat.gcd_dvd_left b d
      have hd : Nat.gcd b d ∣ d := Nat.gcd_dvd_right b d
      have hp : Nat.gcd b d ∣ p := dvd_trans hb hb_dvd_p
      have h_dvd1 : Nat.gcd b d ∣ Nat.gcd (w_a * b + P₂ * d) (s_a * b + P₃ * d) := by
        rw [h_gcd_a1]
        exact Nat.dvd_gcd (dvd_add hp hd) (dvd_mul_of_dvd_left hb q_a)
      have h_dvd2X : Nat.gcd b d ∣ wbar_a * b + P₂ * d :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hp P₂)).mp
          (h_inv_a2_w.symm ▸ dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb (q_a + 1)) Q₂)
            (dvd_mul_of_dvd_left hd P₂))
      have h_dvd2Y : Nat.gcd b d ∣ sbar_a * b + P₃ * d :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hp P₃)).mp
          (h_inv_a2_s.symm ▸ dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb (q_a + 1)) Q₃)
            (dvd_mul_of_dvd_left hd P₃))
      exact Nat.dvd_gcd h_dvd1 (Nat.dvd_gcd h_dvd2X h_dvd2Y)
  have h_jg_b1_b2 : Nat.gcd (Nat.gcd (Q₂ * b + w_c * d) (Q₃ * b + s_c * d))
      (Nat.gcd (Q₂ * b + v_c * d) (Q₃ * b + z_c * d)) = Nat.gcd b d := by
    rw [h_gcd_b1, h_gcd_b2]
    apply Nat.dvd_antisymm
    · have h_dpc : Nat.gcd (Nat.gcd (d * p_c) (q - b)) (Nat.gcd (d * k_c) (q + b)) ∣ d * p_c :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have h_dkc : Nat.gcd (Nat.gcd (d * p_c) (q - b)) (Nat.gcd (d * k_c) (q + b)) ∣ d * k_c :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have h_qb_dvd : Nat.gcd (Nat.gcd (d * p_c) (q - b)) (Nat.gcd (d * k_c) (q + b)) ∣ q - b :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have h_d_step : d * k_c + d = d * p_c := by rw [h_pc]; ring
      have hd : Nat.gcd (Nat.gcd (d * p_c) (q - b)) (Nat.gcd (d * k_c) (q + b)) ∣ d :=
        (Nat.dvd_add_right h_dkc).mp (h_d_step.symm ▸ h_dpc)
      have hq : Nat.gcd (Nat.gcd (d * p_c) (q - b)) (Nat.gcd (d * k_c) (q + b)) ∣ q :=
        dvd_trans hd hd_dvd_q
      have hb : Nat.gcd (Nat.gcd (d * p_c) (q - b)) (Nat.gcd (d * k_c) (q + b)) ∣ b :=
        (Nat.dvd_add_right h_qb_dvd).mp (h_qb.symm ▸ hq)
      exact Nat.dvd_gcd hb hd
    · have hb : Nat.gcd b d ∣ b := Nat.gcd_dvd_left b d
      have hd : Nat.gcd b d ∣ d := Nat.gcd_dvd_right b d
      have hq : Nat.gcd b d ∣ q := dvd_trans hd hd_dvd_q
      have h_qb_dvd : Nat.gcd b d ∣ q - b := (Nat.dvd_add_left hb).mp (h_qb.symm ▸ hq)
      exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_mul_of_dvd_left hd p_c) h_qb_dvd)
        (Nat.dvd_gcd (dvd_mul_of_dvd_left hd k_c) (dvd_add hq hb))
  have h_jg_d1_d2 : Nat.gcd (Nat.gcd (w_a * b + w_c * d) (s_a * b + s_c * d))
      (Nat.gcd (wbar_a * b + v_c * d) (sbar_a * b + z_c * d)) = Nat.gcd b d := by
    rw [h_gcd_d1_1, h_gcd_d2_1]
    apply Nat.dvd_antisymm
    · have h1 : Nat.gcd (Nat.gcd (p + d * p_c) (q + b * q_a))
          (Nat.gcd (p + d * k_c) (q + b * (q_a + 1))) ∣ p + d * p_c :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have h2 : Nat.gcd (Nat.gcd (p + d * p_c) (q + b * q_a))
          (Nat.gcd (p + d * k_c) (q + b * (q_a + 1))) ∣ q + b * q_a :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have h3 : Nat.gcd (Nat.gcd (p + d * p_c) (q + b * q_a))
          (Nat.gcd (p + d * k_c) (q + b * (q_a + 1))) ∣ p + d * k_c :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have h4 : Nat.gcd (Nat.gcd (p + d * p_c) (q + b * q_a))
          (Nat.gcd (p + d * k_c) (q + b * (q_a + 1))) ∣ q + b * (q_a + 1) :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have h_d_step : (p + d * k_c) + d = p + d * p_c := by rw [h_pc]; ring
      have h_b_step : (q + b * q_a) + b = q + b * (q_a + 1) := by ring
      have hd : Nat.gcd (Nat.gcd (p + d * p_c) (q + b * q_a))
          (Nat.gcd (p + d * k_c) (q + b * (q_a + 1))) ∣ d :=
        (Nat.dvd_add_right h3).mp (h_d_step.symm ▸ h1)
      have hb : Nat.gcd (Nat.gcd (p + d * p_c) (q + b * q_a))
          (Nat.gcd (p + d * k_c) (q + b * (q_a + 1))) ∣ b :=
        (Nat.dvd_add_right h2).mp (h_b_step.symm ▸ h4)
      exact Nat.dvd_gcd hb hd
    · have hb : Nat.gcd b d ∣ b := Nat.gcd_dvd_left b d
      have hd : Nat.gcd b d ∣ d := Nat.gcd_dvd_right b d
      have hp : Nat.gcd b d ∣ p := dvd_trans hb hb_dvd_p
      have hq : Nat.gcd b d ∣ q := dvd_trans hd hd_dvd_q
      exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_add hp (dvd_mul_of_dvd_left hd p_c)) (dvd_add hq (dvd_mul_of_dvd_left hb q_a)))
        (Nat.dvd_gcd (dvd_add hp (dvd_mul_of_dvd_left hd k_c))
          (dvd_add hq (dvd_mul_of_dvd_left hb (q_a + 1))))
  -- 4. Bridges from (D₁, D₂, O₁, O₂) to (U₁, U₂, W₁, W₂)
  exact ⟨⟨⟨⟨⟨h_inv_d1_w, h_inv_d1_s⟩, ⟨h_inv_d2_w, h_inv_d2_s⟩⟩,
           ⟨⟨h_inv_a1_w, h_inv_a1_s⟩, ⟨h_inv_a2_w, h_inv_a2_s⟩⟩⟩,
          ⟨⟨hb_le_q, h_inv_b1_w, h_inv_b1_s⟩, ⟨h_inv_b2_w, h_inv_b2_s⟩⟩⟩,
         ⟨⟨⟨h_gcd_d1_1, h_gcd_d1_2⟩, ⟨h_gcd_d2_1, h_gcd_d2_2⟩⟩,
          ⟨⟨h_gcd_a1, h_gcd_a2_le_p, h_gcd_a2_le_d⟩, ⟨h_gcd_b1, h_gcd_b2⟩⟩⟩,
         ⟨h_jg_a1_a2, h_jg_b1_b2, h_jg_d1_d2⟩,
         ⟨⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩,
          ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩⟩⟩

/-- **Single-Shifted Cofactor Vectors Unimodular Inversion and Inter-Layer Coprimality (Theorem 280)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`:
1. **Unimodular `SL₂(ℤ)` Global Inversion Identities of `U₁°, U₂°, W₁°, W₂°`**:
   - `(w_a * b + Q₂) + (b * q_a - 1) * Q₂ = p * P₂` and `(s_a * b + Q₃) + (b * q_a - 1) * Q₃ = p * P₃`,
   - `(wbar_a * b + Q₂) + p * P₂ = (b * (q_a + 1) + 1) * Q₂` and `(sbar_a * b + Q₃) + p * P₃ = (b * (q_a + 1) + 1) * Q₃`,
   - `(w_c * d + P₂) + q * Q₂ = (d * p_c + 1) * P₂` and `(s_c * d + P₃) + q * Q₃ = (d * p_c + 1) * P₃`,
   - `(v_c * d + P₂) + d * k_c * P₂ = q * Q₂ + P₂` and `(z_c * d + P₃) + d * k_c * P₃ = q * Q₃ + P₃`.
2. **Exact Single-Vector Coordinate GCD Formulas for `U₁°, U₂°, W₁°, W₂°`**:
   - `gcd(w_a * b + Q₂, s_a * b + Q₃) = gcd(p, b * q_a - 1)` and `= gcd(a, b * q_a - 1)`,
   - `gcd(wbar_a * b + Q₂, sbar_a * b + Q₃) = gcd(p, b * (q_a + 1) + 1)` and `= gcd(a, b * (q_a + 1) + 1)`,
   - `gcd(w_c * d + P₂, s_c * d + P₃) = gcd(q, d * p_c + 1)` and `= gcd(c, d * p_c + 1)`,
   - `gcd(v_c * d + P₂, z_c * d + P₃) ∣ c`, `(k_c = 0 → Coprime (v_c * d + P₂) (z_c * d + P₃))`, and `(1 ≤ k_c → gcd(v_c * d + P₂, z_c * d + P₃) = gcd(q, d * k_c - 1) ∧ gcd(v_c * d + P₂, z_c * d + P₃) = gcd(c, d * k_c - 1))`.
3. **Opposite-Pair Sums and Exact Opposite-Pair Joint GCD Laws for `(U₁°, U₂°)` and `(W₁°, W₂°)`**:
   - `U₁° + U₂° = (b + 2) * (Q₂, Q₃)` and `W₁° + W₂° = (d + 2) * (P₂, P₃)`,
   - `gcd(b * q_a - 1, b * (q_a + 1) + 1) = gcd(b + 2, 2 * q_a + 1)`,
   - `gcd(gcd(w_a * b + Q₂, s_a * b + Q₃), gcd(wbar_a * b + Q₂, sbar_a * b + Q₃)) = gcd(a, gcd(b + 2, 2 * q_a + 1))`,
   - `gcd(gcd(w_c * d + P₂, s_c * d + P₃), gcd(v_c * d + P₂, z_c * d + P₃)) = gcd(c, gcd(d + 2, 2 * k_c + 1))`.
4. **Inter-Layer Doubling Bridges and Unconditional Coprimality with `(U₁, U₂, W₁, W₂)`**:
   - `2 * U₁° = U₁ + (Q₂, Q₃)`, `2 * U₂° = U₂ + (Q₂, Q₃)`, `2 * W₁° = W₁ + (P₂, P₃)`, `2 * W₂° = W₂ + (P₂, P₃)`,
   - `Coprime (gcd(U₁°)) (gcd(U₁))`, `Coprime (gcd(U₂°)) (gcd(U₂))`, `Coprime (gcd(W₁°)) (gcd(W₁))`, `Coprime (gcd(W₂°)) (gcd(W₂))`. -/
theorem single_shifted_cofactor_vectors_unimodular_inversion_and_inter_layer_coprimality_of_lt_Q₃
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
    -- 1. Unimodular SL₂(ℤ) global inversion identities of U₁°, U₂°, W₁°, W₂°
    ((((w_a * b + Q₂) + (b * q_a - 1) * Q₂ = p * P₂ ∧
       (s_a * b + Q₃) + (b * q_a - 1) * Q₃ = p * P₃) ∧
      ((wbar_a * b + Q₂) + p * P₂ = (b * (q_a + 1) + 1) * Q₂ ∧
       (sbar_a * b + Q₃) + p * P₃ = (b * (q_a + 1) + 1) * Q₃)) ∧
     (((w_c * d + P₂) + q * Q₂ = (d * p_c + 1) * P₂ ∧
       (s_c * d + P₃) + q * Q₃ = (d * p_c + 1) * P₃) ∧
      ((v_c * d + P₂) + d * k_c * P₂ = q * Q₂ + P₂ ∧
       (z_c * d + P₃) + d * k_c * P₃ = q * Q₃ + P₃))) ∧
    -- 2. Exact single-vector coordinate GCD formulas for U₁°, U₂°, W₁°, W₂°
    (((Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) = Nat.gcd p (b * q_a - 1) ∧
       Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) = Nat.gcd a (b * q_a - 1)) ∧
      (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) = Nat.gcd p (b * (q_a + 1) + 1) ∧
       Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) = Nat.gcd a (b * (q_a + 1) + 1))) ∧
     ((Nat.gcd (w_c * d + P₂) (s_c * d + P₃) = Nat.gcd q (d * p_c + 1) ∧
       Nat.gcd (w_c * d + P₂) (s_c * d + P₃) = Nat.gcd c (d * p_c + 1)) ∧
      (Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ c ∧
       (k_c = 0 → Nat.Coprime (v_c * d + P₂) (z_c * d + P₃)) ∧
       (1 ≤ k_c →
         Nat.gcd (v_c * d + P₂) (z_c * d + P₃) = Nat.gcd q (d * k_c - 1) ∧
         Nat.gcd (v_c * d + P₂) (z_c * d + P₃) = Nat.gcd c (d * k_c - 1))))) ∧
    -- 3. Opposite-pair sums and exact opposite-pair joint GCD laws
    (((((w_a * b + Q₂) + (wbar_a * b + Q₂) = (b + 2) * Q₂ ∧
        (s_a * b + Q₃) + (sbar_a * b + Q₃) = (b + 2) * Q₃) ∧
       ((w_c * d + P₂) + (v_c * d + P₂) = (d + 2) * P₂ ∧
        (s_c * d + P₃) + (z_c * d + P₃) = (d + 2) * P₃)) ∧
      Nat.gcd (b * q_a - 1) (b * (q_a + 1) + 1) = Nat.gcd (b + 2) (2 * q_a + 1)) ∧
     (Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
        (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) =
        Nat.gcd a (Nat.gcd (b + 2) (2 * q_a + 1)) ∧
      Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
        (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) =
        Nat.gcd c (Nat.gcd (d + 2) (2 * k_c + 1)))) ∧
    -- 4. Inter-layer doubling bridges and unconditional coprimality with (U₁, U₂, W₁, W₂)
    ((((2 * (w_a * b + Q₂) = (2 * w_a * b + Q₂) + Q₂ ∧
        2 * (s_a * b + Q₃) = (2 * s_a * b + Q₃) + Q₃) ∧
       (2 * (wbar_a * b + Q₂) = (2 * wbar_a * b + Q₂) + Q₂ ∧
        2 * (sbar_a * b + Q₃) = (2 * sbar_a * b + Q₃) + Q₃)) ∧
      ((2 * (w_c * d + P₂) = (2 * w_c * d + P₂) + P₂ ∧
        2 * (s_c * d + P₃) = (2 * s_c * d + P₃) + P₃) ∧
       (2 * (v_c * d + P₂) = (2 * v_c * d + P₂) + P₂ ∧
        2 * (z_c * d + P₃) = (2 * z_c * d + P₃) + P₃))) ∧
     ((Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
         (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) ∧
       Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
         (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃))) ∧
      (Nat.Coprime (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
         (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) ∧
       Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
         (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃))))) := by
  intro q q_a w_a s_a wbar_a sbar_a k_c p_c v_c z_c w_c s_c hq_fac
  let w_p := (P₂ * p) % Q₂
  let s_p := (P₃ * p) % Q₃
  let t_a := q - b * q_a
  let tbar_a := b * (q_a + 1) - q
  let u_c := d * p_c - p
  let r_c := p - d * k_c
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  obtain ⟨⟨hq_P₂, hq_P₃⟩, _, _⟩ :=
    floor_eq_div_even_and_odd_of_lt_Q₃ hQ₂ hQ₃ hα_lo hα_hi h_det3 hp_lt
  change q = (P₂ * p) / Q₂ at hq_P₂
  change q = (P₃ * p) / Q₃ at hq_P₃
  have h_P₂p : P₂ * p = Q₂ * q + w_p := by
    have h := (Nat.div_add_mod (P₂ * p) Q₂).symm
    rwa [← hq_P₂] at h
  have h_P₃p : P₃ * p = Q₃ * q + s_p := by
    have h := (Nat.div_add_mod (P₃ * p) Q₃).symm
    rwa [← hq_P₃] at h
  clear hq_P₂ hq_P₃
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
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_ta_tbar : t_a + tbar_a = b := h_diag.1.1.1
  have h_tbar_add : q + tbar_a = b * (q_a + 1) := h_diag.1.1.2.2.2
  have h_rc_uc : r_c + u_c = d := h_diag.1.2.1
  have h_rc_add : d * k_c + r_c = p := h_diag.1.2.2.2.2
  clear h_diag
  have h_277 := doubled_cofactor_shift_unimodular_inversion_and_exact_coord_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have hqa_pos : 1 ≤ q_a := h_277.1.1.2.1
  clear h_277
  have h_bqa_pos : 1 ≤ b * q_a := Nat.mul_pos hb_pos hqa_pos
  have h_bqa1 : (b * q_a - 1) + 1 = b * q_a := Nat.sub_add_cancel h_bqa_pos
  -- Basic cofactor global inversions
  have h_inv_wa : w_a * b + b * q_a * Q₂ = p * P₂ := by
    calc w_a * b + b * q_a * Q₂
        = (Q₂ * t_a + w_p) + b * q_a * Q₂ := by rw [h_wab]
      _ = Q₂ * (b * q_a + t_a) + w_p := by ring
      _ = Q₂ * q + w_p := by rw [h_bqa_ta]
      _ = P₂ * p := h_P₂p.symm
      _ = p * P₂ := by ring
  have h_inv_sa : s_a * b + b * q_a * Q₃ = p * P₃ := by
    calc s_a * b + b * q_a * Q₃
        = (Q₃ * t_a + s_p) + b * q_a * Q₃ := by rw [h_sab]
      _ = Q₃ * (b * q_a + t_a) + s_p := by ring
      _ = Q₃ * q + s_p := by rw [h_bqa_ta]
      _ = P₃ * p := h_P₃p.symm
      _ = p * P₃ := by ring
  have h_inv_wbara : wbar_a * b + p * P₂ = b * (q_a + 1) * Q₂ := by
    calc wbar_a * b + p * P₂
        = wbar_a * b + P₂ * p := by ring
      _ = wbar_a * b + (Q₂ * q + w_p) := by rw [h_P₂p]
      _ = (wbar_a * b + w_p) + Q₂ * q := by ring
      _ = Q₂ * tbar_a + Q₂ * q := by rw [h_wbara]
      _ = (q + tbar_a) * Q₂ := by ring
      _ = b * (q_a + 1) * Q₂ := by rw [h_tbar_add]
  have h_inv_sbara : sbar_a * b + p * P₃ = b * (q_a + 1) * Q₃ := by
    calc sbar_a * b + p * P₃
        = sbar_a * b + P₃ * p := by ring
      _ = sbar_a * b + (Q₃ * q + s_p) := by rw [h_P₃p]
      _ = (sbar_a * b + s_p) + Q₃ * q := by ring
      _ = Q₃ * tbar_a + Q₃ * q := by rw [h_sbara]
      _ = (q + tbar_a) * Q₃ := by ring
      _ = b * (q_a + 1) * Q₃ := by rw [h_tbar_add]
  have h_inv_wc : w_c * d + q * Q₂ = d * p_c * P₂ := by
    calc w_c * d + q * Q₂
        = (P₂ * u_c + w_p) + q * Q₂ := by rw [h_wcd]
      _ = P₂ * u_c + (Q₂ * q + w_p) := by ring
      _ = P₂ * u_c + P₂ * p := by rw [← h_P₂p]
      _ = (p + u_c) * P₂ := by ring
      _ = d * p_c * P₂ := by rw [h_p_uc]
  have h_inv_sc : s_c * d + q * Q₃ = d * p_c * P₃ := by
    calc s_c * d + q * Q₃
        = (P₃ * u_c + s_p) + q * Q₃ := by rw [h_scd]
      _ = P₃ * u_c + (Q₃ * q + s_p) := by ring
      _ = P₃ * u_c + P₃ * p := by rw [← h_P₃p]
      _ = (p + u_c) * P₃ := by ring
      _ = d * p_c * P₃ := by rw [h_p_uc]
  have h_inv_vc : v_c * d + d * k_c * P₂ = q * Q₂ := by
    apply Nat.add_right_cancel (m := w_p)
    calc (v_c * d + d * k_c * P₂) + w_p
        = (v_c * d + w_p) + d * k_c * P₂ := by ring
      _ = P₂ * r_c + d * k_c * P₂ := by rw [h_vcd]
      _ = P₂ * (d * k_c + r_c) := by ring
      _ = P₂ * p := by rw [h_rc_add]
      _ = Q₂ * q + w_p := h_P₂p
      _ = q * Q₂ + w_p := by ring
  have h_inv_zc : z_c * d + d * k_c * P₃ = q * Q₃ := by
    apply Nat.add_right_cancel (m := s_p)
    calc (z_c * d + d * k_c * P₃) + s_p
        = (z_c * d + s_p) + d * k_c * P₃ := by ring
      _ = P₃ * r_c + d * k_c * P₃ := by rw [h_zcd]
      _ = P₃ * (d * k_c + r_c) := by ring
      _ = P₃ * p := by rw [h_rc_add]
      _ = Q₃ * q + s_p := h_P₃p
      _ = q * Q₃ + s_p := by ring
  -- 1. Unimodular SL₂(ℤ) global inversion identities of U₁°, U₂°, W₁°, W₂°
  have h_inv_u1o_w : (w_a * b + Q₂) + (b * q_a - 1) * Q₂ = p * P₂ := by
    calc (w_a * b + Q₂) + (b * q_a - 1) * Q₂
        = w_a * b + ((b * q_a - 1) + 1) * Q₂ := by ring
      _ = w_a * b + b * q_a * Q₂ := by rw [h_bqa1]
      _ = p * P₂ := h_inv_wa
  have h_inv_u1o_s : (s_a * b + Q₃) + (b * q_a - 1) * Q₃ = p * P₃ := by
    calc (s_a * b + Q₃) + (b * q_a - 1) * Q₃
        = s_a * b + ((b * q_a - 1) + 1) * Q₃ := by ring
      _ = s_a * b + b * q_a * Q₃ := by rw [h_bqa1]
      _ = p * P₃ := h_inv_sa
  have h_inv_u2o_w : (wbar_a * b + Q₂) + p * P₂ = (b * (q_a + 1) + 1) * Q₂ := by
    calc (wbar_a * b + Q₂) + p * P₂
        = (wbar_a * b + p * P₂) + Q₂ := by ring
      _ = b * (q_a + 1) * Q₂ + Q₂ := by rw [h_inv_wbara]
      _ = (b * (q_a + 1) + 1) * Q₂ := by ring
  have h_inv_u2o_s : (sbar_a * b + Q₃) + p * P₃ = (b * (q_a + 1) + 1) * Q₃ := by
    calc (sbar_a * b + Q₃) + p * P₃
        = (sbar_a * b + p * P₃) + Q₃ := by ring
      _ = b * (q_a + 1) * Q₃ + Q₃ := by rw [h_inv_sbara]
      _ = (b * (q_a + 1) + 1) * Q₃ := by ring
  have h_inv_w1o_w : (w_c * d + P₂) + q * Q₂ = (d * p_c + 1) * P₂ := by
    calc (w_c * d + P₂) + q * Q₂
        = (w_c * d + q * Q₂) + P₂ := by ring
      _ = d * p_c * P₂ + P₂ := by rw [h_inv_wc]
      _ = (d * p_c + 1) * P₂ := by ring
  have h_inv_w1o_s : (s_c * d + P₃) + q * Q₃ = (d * p_c + 1) * P₃ := by
    calc (s_c * d + P₃) + q * Q₃
        = (s_c * d + q * Q₃) + P₃ := by ring
      _ = d * p_c * P₃ + P₃ := by rw [h_inv_sc]
      _ = (d * p_c + 1) * P₃ := by ring
  have h_inv_w2o_w : (v_c * d + P₂) + d * k_c * P₂ = q * Q₂ + P₂ := by
    calc (v_c * d + P₂) + d * k_c * P₂
        = (v_c * d + d * k_c * P₂) + P₂ := by ring
      _ = q * Q₂ + P₂ := by rw [h_inv_vc]
  have h_inv_w2o_s : (z_c * d + P₃) + d * k_c * P₃ = q * Q₃ + P₃ := by
    calc (z_c * d + P₃) + d * k_c * P₃
        = (z_c * d + d * k_c * P₃) + P₃ := by ring
      _ = q * Q₃ + P₃ := by rw [h_inv_zc]
  -- 2. Exact single-vector coordinate GCD formulas for U₁°, U₂°, W₁°, W₂°
  have h_gcd_from_inv_P : ∀ X Y U V : ℕ,
      X + V * Q₂ = U * P₂ → Y + V * Q₃ = U * P₃ → Nat.gcd X Y = Nat.gcd U V := by
    intro X Y U V hX hY
    have h_detQ : Y * Q₂ = X * Q₃ + U := by
      apply Nat.add_right_cancel (m := V * Q₂ * Q₃)
      calc Y * Q₂ + V * Q₂ * Q₃
          = (Y + V * Q₃) * Q₂ := by ring
        _ = (U * P₃) * Q₂ := by rw [hY]
        _ = U * (P₃ * Q₂) := by ring
        _ = U * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = (U * P₂) * Q₃ + U := by ring
        _ = (X + V * Q₂) * Q₃ + U := by rw [← hX]
        _ = (X * Q₃ + U) + V * Q₂ * Q₃ := by ring
    have h_detP : Y * P₂ = X * P₃ + V := by
      apply Nat.add_right_cancel (m := V * P₂ * Q₃)
      calc Y * P₂ + V * P₂ * Q₃
          = (Y + V * Q₃) * P₂ := by ring
        _ = (U * P₃) * P₂ := by rw [hY]
        _ = (U * P₂) * P₃ := by ring
        _ = (X + V * Q₂) * P₃ := by rw [← hX]
        _ = X * P₃ + V * (P₃ * Q₂) := by ring
        _ = X * P₃ + V * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = (X * P₃ + V) + V * P₂ * Q₃ := by ring
    apply Nat.dvd_antisymm
    · have hdX : Nat.gcd X Y ∣ X := Nat.gcd_dvd_left X Y
      have hdY : Nat.gcd X Y ∣ Y := Nat.gcd_dvd_right X Y
      have hdU : Nat.gcd X Y ∣ U :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hdX Q₃)).mp (h_detQ ▸ dvd_mul_of_dvd_left hdY Q₂)
      have hdV : Nat.gcd X Y ∣ V :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hdX P₃)).mp (h_detP ▸ dvd_mul_of_dvd_left hdY P₂)
      exact Nat.dvd_gcd hdU hdV
    · have hdU : Nat.gcd U V ∣ U := Nat.gcd_dvd_left U V
      have hdV : Nat.gcd U V ∣ V := Nat.gcd_dvd_right U V
      have hdX : Nat.gcd U V ∣ X :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hdV Q₂)).mp (hX.symm ▸ dvd_mul_of_dvd_left hdU P₂)
      have hdY : Nat.gcd U V ∣ Y :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hdV Q₃)).mp (hY.symm ▸ dvd_mul_of_dvd_left hdU P₃)
      exact Nat.dvd_gcd hdX hdY
  have h_gcd_from_inv_Q : ∀ X Y U V : ℕ,
      X + U * P₂ = V * Q₂ → Y + U * P₃ = V * Q₃ → Nat.gcd X Y = Nat.gcd U V := by
    intro X Y U V hX hY
    have h_detQ : X * Q₃ = Y * Q₂ + U := by
      apply Nat.add_right_cancel (m := U * P₂ * Q₃)
      calc X * Q₃ + U * P₂ * Q₃
          = (X + U * P₂) * Q₃ := by ring
        _ = (V * Q₂) * Q₃ := by rw [hX]
        _ = (V * Q₃) * Q₂ := by ring
        _ = (Y + U * P₃) * Q₂ := by rw [← hY]
        _ = Y * Q₂ + U * (P₃ * Q₂) := by ring
        _ = Y * Q₂ + U * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = (Y * Q₂ + U) + U * P₂ * Q₃ := by ring
    have h_detP : X * P₃ = Y * P₂ + V := by
      apply Nat.add_right_cancel (m := U * P₂ * P₃)
      calc X * P₃ + U * P₂ * P₃
          = (X + U * P₂) * P₃ := by ring
        _ = (V * Q₂) * P₃ := by rw [hX]
        _ = V * (P₃ * Q₂) := by ring
        _ = V * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = (V * Q₃) * P₂ + V := by ring
        _ = (Y + U * P₃) * P₂ + V := by rw [← hY]
        _ = (Y * P₂ + V) + U * P₂ * P₃ := by ring
    apply Nat.dvd_antisymm
    · have hdX : Nat.gcd X Y ∣ X := Nat.gcd_dvd_left X Y
      have hdY : Nat.gcd X Y ∣ Y := Nat.gcd_dvd_right X Y
      have hdU : Nat.gcd X Y ∣ U :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hdY Q₂)).mp (h_detQ ▸ dvd_mul_of_dvd_left hdX Q₃)
      have hdV : Nat.gcd X Y ∣ V :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hdY P₂)).mp (h_detP ▸ dvd_mul_of_dvd_left hdX P₃)
      exact Nat.dvd_gcd hdU hdV
    · have hdU : Nat.gcd U V ∣ U := Nat.gcd_dvd_left U V
      have hdV : Nat.gcd U V ∣ V := Nat.gcd_dvd_right U V
      have hdX : Nat.gcd U V ∣ X :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hdU P₂)).mp (hX.symm ▸ dvd_mul_of_dvd_left hdV Q₂)
      have hdY : Nat.gcd U V ∣ Y :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hdU P₃)).mp (hY.symm ▸ dvd_mul_of_dvd_left hdV Q₃)
      exact Nat.dvd_gcd hdX hdY
  have h_gcd_mul_coprime : ∀ A B M : ℕ, Nat.Coprime B M → Nat.gcd (A * B) M = Nat.gcd A M := by
    intro A B M hBM
    apply Nat.dvd_antisymm
    · have hAB : Nat.gcd (A * B) M ∣ B * A := by rw [mul_comm]; exact Nat.gcd_dvd_left _ _
      have hM : Nat.gcd (A * B) M ∣ M := Nat.gcd_dvd_right _ _
      have hcop : Nat.Coprime (Nat.gcd (A * B) M) B := (hBM.coprime_dvd_right hM).symm
      exact Nat.dvd_gcd (hcop.dvd_of_dvd_mul_left hAB) hM
    · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left A M) B) (Nat.gcd_dvd_right A M)
  have h_gcd_u1o_p : Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) = Nat.gcd p (b * q_a - 1) :=
    h_gcd_from_inv_P _ _ _ _ h_inv_u1o_w h_inv_u1o_s
  have h_cop_b_bqa1 : Nat.Coprime b (b * q_a - 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hb : Nat.gcd b (b * q_a - 1) ∣ b * q_a := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) q_a
    have hm : Nat.gcd b (b * q_a - 1) ∣ b * q_a - 1 := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right hm).mp (h_bqa1.symm ▸ hb)
  have h_gcd_u1o_a : Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) = Nat.gcd a (b * q_a - 1) := by
    rw [h_gcd_u1o_p, hp_fac]
    exact h_gcd_mul_coprime a b (b * q_a - 1) h_cop_b_bqa1
  have h_gcd_u2o_p : Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) = Nat.gcd p (b * (q_a + 1) + 1) :=
    h_gcd_from_inv_Q _ _ _ _ h_inv_u2o_w h_inv_u2o_s
  have h_cop_b_bqa1p : Nat.Coprime b (b * (q_a + 1) + 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hb : Nat.gcd b (b * (q_a + 1) + 1) ∣ b * (q_a + 1) :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) (q_a + 1)
    have hm : Nat.gcd b (b * (q_a + 1) + 1) ∣ b * (q_a + 1) + 1 := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right hb).mp hm
  have h_gcd_u2o_a : Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) = Nat.gcd a (b * (q_a + 1) + 1) := by
    rw [h_gcd_u2o_p, hp_fac]
    exact h_gcd_mul_coprime a b (b * (q_a + 1) + 1) h_cop_b_bqa1p
  have h_gcd_w1o_q : Nat.gcd (w_c * d + P₂) (s_c * d + P₃) = Nat.gcd (d * p_c + 1) q :=
    h_gcd_from_inv_P _ _ _ _ h_inv_w1o_w h_inv_w1o_s
  have h_gcd_w1o_q' : Nat.gcd (w_c * d + P₂) (s_c * d + P₃) = Nat.gcd q (d * p_c + 1) := by
    rw [h_gcd_w1o_q, Nat.gcd_comm]
  have h_cop_d_dpc1 : Nat.Coprime d (d * p_c + 1) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hd : Nat.gcd d (d * p_c + 1) ∣ d * p_c := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) p_c
    have hm : Nat.gcd d (d * p_c + 1) ∣ d * p_c + 1 := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right hd).mp hm
  have h_gcd_w1o_c : Nat.gcd (w_c * d + P₂) (s_c * d + P₃) = Nat.gcd c (d * p_c + 1) := by
    rw [h_gcd_w1o_q', hq_fac]
    exact h_gcd_mul_coprime c d (d * p_c + 1) h_cop_d_dpc1
  have h_w2o_detP : (v_c * d + P₂) * P₃ = (z_c * d + P₃) * P₂ + q := by
    apply Nat.add_right_cancel (m := d * k_c * P₂ * P₃)
    calc (v_c * d + P₂) * P₃ + d * k_c * P₂ * P₃
        = ((v_c * d + P₂) + d * k_c * P₂) * P₃ := by ring
      _ = (q * Q₂ + P₂) * P₃ := by rw [h_inv_w2o_w]
      _ = q * (P₃ * Q₂) + P₂ * P₃ := by ring
      _ = q * (Q₃ * P₂ + 1) + P₂ * P₃ := by rw [h_det3]
      _ = (q * Q₃ + P₃) * P₂ + q := by ring
      _ = ((z_c * d + P₃) + d * k_c * P₃) * P₂ + q := by rw [← h_inv_w2o_s]
      _ = ((z_c * d + P₃) * P₂ + q) + d * k_c * P₂ * P₃ := by ring
  have h_w2o_dvd_q : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ q := by
    have hX : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ v_c * d + P₂ := Nat.gcd_dvd_left _ _
    have hY : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ z_c * d + P₃ := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hY P₂)).mp (h_w2o_detP ▸ dvd_mul_of_dvd_left hX P₃)
  have h_cop_w2o_d : Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) d := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hX : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) d ∣ v_c * d + P₂ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hY : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) d ∣ z_c * d + P₃ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hd : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) d ∣ d := Nat.gcd_dvd_right _ _
    have hP₂ : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) d ∣ P₂ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hd v_c)).mp hX
    have hP₃ : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) d ∣ P₃ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hd z_c)).mp hY
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hP₂ Q₃)).mp (h_det3 ▸ dvd_mul_of_dvd_left hP₃ Q₂)
  have h_w2o_dvd_c : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ c := by
    have hcd : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ d * c := by
      rw [mul_comm d c, ← hq_fac]; exact h_w2o_dvd_q
    exact h_cop_w2o_d.dvd_of_dvd_mul_left hcd
  have h_w2o_kc0 : k_c = 0 → Nat.Coprime (v_c * d + P₂) (z_c * d + P₃) := by
    intro hkc0
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hw : v_c * d + P₂ = Q₂ * q + P₂ := by
      calc v_c * d + P₂ = (v_c * d + P₂) + d * 0 * P₂ := by ring
        _ = (v_c * d + P₂) + d * k_c * P₂ := by rw [← hkc0]
        _ = q * Q₂ + P₂ := h_inv_w2o_w
        _ = Q₂ * q + P₂ := by ring
    have hs : z_c * d + P₃ = Q₃ * q + P₃ := by
      calc z_c * d + P₃ = (z_c * d + P₃) + d * 0 * P₃ := by ring
        _ = (z_c * d + P₃) + d * k_c * P₃ := by rw [← hkc0]
        _ = q * Q₃ + P₃ := h_inv_w2o_s
        _ = Q₃ * q + P₃ := by ring
    have h_det1 : (z_c * d + P₃) * Q₂ = (v_c * d + P₂) * Q₃ + 1 := by
      calc (z_c * d + P₃) * Q₂ = (Q₃ * q + P₃) * Q₂ := by rw [hs]
        _ = Q₂ * Q₃ * q + P₃ * Q₂ := by ring
        _ = Q₂ * Q₃ * q + (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = (Q₂ * q + P₂) * Q₃ + 1 := by ring
        _ = (v_c * d + P₂) * Q₃ + 1 := by rw [← hw]
    have hX : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ v_c * d + P₂ := Nat.gcd_dvd_left _ _
    have hY : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ z_c * d + P₃ := Nat.gcd_dvd_right _ _
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hX Q₃)).mp (h_det1 ▸ dvd_mul_of_dvd_left hY Q₂)
  have h_w2o_kc_pos : 1 ≤ k_c →
      Nat.gcd (v_c * d + P₂) (z_c * d + P₃) = Nat.gcd q (d * k_c - 1) ∧
      Nat.gcd (v_c * d + P₂) (z_c * d + P₃) = Nat.gcd c (d * k_c - 1) := by
    intro hkc_pos
    have h_dkc_pos : 1 ≤ d * k_c := Nat.mul_pos hd_pos hkc_pos
    have h_dkc1 : (d * k_c - 1) + 1 = d * k_c := Nat.sub_add_cancel h_dkc_pos
    have hw : (v_c * d + P₂) + (d * k_c - 1) * P₂ = q * Q₂ := by
      apply Nat.add_right_cancel (m := P₂)
      calc ((v_c * d + P₂) + (d * k_c - 1) * P₂) + P₂
          = (v_c * d + P₂) + ((d * k_c - 1) + 1) * P₂ := by ring
        _ = (v_c * d + P₂) + d * k_c * P₂ := by rw [h_dkc1]
        _ = q * Q₂ + P₂ := h_inv_w2o_w
    have hs : (z_c * d + P₃) + (d * k_c - 1) * P₃ = q * Q₃ := by
      apply Nat.add_right_cancel (m := P₃)
      calc ((z_c * d + P₃) + (d * k_c - 1) * P₃) + P₃
          = (z_c * d + P₃) + ((d * k_c - 1) + 1) * P₃ := by ring
        _ = (z_c * d + P₃) + d * k_c * P₃ := by rw [h_dkc1]
        _ = q * Q₃ + P₃ := h_inv_w2o_s
    have h_eq_q : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) = Nat.gcd q (d * k_c - 1) := by
      rw [h_gcd_from_inv_Q _ _ _ _ hw hs, Nat.gcd_comm]
    have h_cop_d : Nat.Coprime d (d * k_c - 1) := by
      rw [Nat.Coprime]
      apply Nat.dvd_antisymm _ (one_dvd _)
      have hd : Nat.gcd d (d * k_c - 1) ∣ d * k_c := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) k_c
      have hm : Nat.gcd d (d * k_c - 1) ∣ d * k_c - 1 := Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_right hm).mp (h_dkc1.symm ▸ hd)
    have h_eq_c : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) = Nat.gcd c (d * k_c - 1) := by
      rw [h_eq_q, hq_fac]
      exact h_gcd_mul_coprime c d (d * k_c - 1) h_cop_d
    exact ⟨h_eq_q, h_eq_c⟩
  -- 3. Opposite-pair sums and exact opposite-pair joint GCD laws
  have h_sum_u1o_u2o_w : (w_a * b + Q₂) + (wbar_a * b + Q₂) = (b + 2) * Q₂ := by
    calc (w_a * b + Q₂) + (wbar_a * b + Q₂)
        = w_a * b + wbar_a * b + 2 * Q₂ := by ring
      _ = (Q₂ * t_a + w_p) + wbar_a * b + 2 * Q₂ := by rw [h_wab]
      _ = Q₂ * t_a + (wbar_a * b + w_p) + 2 * Q₂ := by ring
      _ = Q₂ * t_a + Q₂ * tbar_a + 2 * Q₂ := by rw [h_wbara]
      _ = (t_a + tbar_a + 2) * Q₂ := by ring
      _ = (b + 2) * Q₂ := by rw [h_ta_tbar]
  have h_sum_u1o_u2o_s : (s_a * b + Q₃) + (sbar_a * b + Q₃) = (b + 2) * Q₃ := by
    calc (s_a * b + Q₃) + (sbar_a * b + Q₃)
        = s_a * b + sbar_a * b + 2 * Q₃ := by ring
      _ = (Q₃ * t_a + s_p) + sbar_a * b + 2 * Q₃ := by rw [h_sab]
      _ = Q₃ * t_a + (sbar_a * b + s_p) + 2 * Q₃ := by ring
      _ = Q₃ * t_a + Q₃ * tbar_a + 2 * Q₃ := by rw [h_sbara]
      _ = (t_a + tbar_a + 2) * Q₃ := by ring
      _ = (b + 2) * Q₃ := by rw [h_ta_tbar]
  have h_sum_w1o_w2o_w : (w_c * d + P₂) + (v_c * d + P₂) = (d + 2) * P₂ := by
    calc (w_c * d + P₂) + (v_c * d + P₂)
        = w_c * d + v_c * d + 2 * P₂ := by ring
      _ = (P₂ * u_c + w_p) + v_c * d + 2 * P₂ := by rw [h_wcd]
      _ = P₂ * u_c + (v_c * d + w_p) + 2 * P₂ := by ring
      _ = P₂ * u_c + P₂ * r_c + 2 * P₂ := by rw [h_vcd]
      _ = (r_c + u_c + 2) * P₂ := by ring
      _ = (d + 2) * P₂ := by rw [h_rc_uc]
  have h_sum_w1o_w2o_s : (s_c * d + P₃) + (z_c * d + P₃) = (d + 2) * P₃ := by
    calc (s_c * d + P₃) + (z_c * d + P₃)
        = s_c * d + z_c * d + 2 * P₃ := by ring
      _ = (P₃ * u_c + s_p) + z_c * d + 2 * P₃ := by rw [h_scd]
      _ = P₃ * u_c + (z_c * d + s_p) + 2 * P₃ := by ring
      _ = P₃ * u_c + P₃ * r_c + 2 * P₃ := by rw [h_zcd]
      _ = (r_c + u_c + 2) * P₃ := by ring
      _ = (d + 2) * P₃ := by rw [h_rc_uc]
  have h_gcd_bqa : Nat.gcd (b * q_a - 1) (b * (q_a + 1) + 1) = Nat.gcd (b + 2) (2 * q_a + 1) := by
    have h_diff : b * (q_a + 1) + 1 = (b * q_a - 1) + (b + 2) := by
      apply Nat.add_right_cancel (m := 1)
      calc (b * (q_a + 1) + 1) + 1
          = b * q_a + (b + 2) := by ring
        _ = ((b * q_a - 1) + 1) + (b + 2) := by rw [h_bqa1]
        _ = ((b * q_a - 1) + (b + 2)) + 1 := by ring
    have h_comb : (b * q_a - 1) + (2 * q_a + 1) = q_a * (b + 2) := by
      calc (b * q_a - 1) + (2 * q_a + 1)
          = ((b * q_a - 1) + 1) + 2 * q_a := by ring
        _ = b * q_a + 2 * q_a := by rw [h_bqa1]
        _ = q_a * (b + 2) := by ring
    apply Nat.dvd_antisymm
    · have hL : Nat.gcd (b * q_a - 1) (b * (q_a + 1) + 1) ∣ b * q_a - 1 := Nat.gcd_dvd_left _ _
      have hR : Nat.gcd (b * q_a - 1) (b * (q_a + 1) + 1) ∣ b * (q_a + 1) + 1 := Nat.gcd_dvd_right _ _
      have hb2 : Nat.gcd (b * q_a - 1) (b * (q_a + 1) + 1) ∣ b + 2 :=
        (Nat.dvd_add_right hL).mp (h_diff ▸ hR)
      have h2qa1 : Nat.gcd (b * q_a - 1) (b * (q_a + 1) + 1) ∣ 2 * q_a + 1 :=
        (Nat.dvd_add_right hL).mp (h_comb.symm ▸ dvd_mul_of_dvd_right hb2 q_a)
      exact Nat.dvd_gcd hb2 h2qa1
    · have hb2 : Nat.gcd (b + 2) (2 * q_a + 1) ∣ b + 2 := Nat.gcd_dvd_left _ _
      have h2qa1 : Nat.gcd (b + 2) (2 * q_a + 1) ∣ 2 * q_a + 1 := Nat.gcd_dvd_right _ _
      have hL : Nat.gcd (b + 2) (2 * q_a + 1) ∣ b * q_a - 1 :=
        (Nat.dvd_add_left h2qa1).mp (h_comb.symm ▸ dvd_mul_of_dvd_right hb2 q_a)
      have hR : Nat.gcd (b + 2) (2 * q_a + 1) ∣ b * (q_a + 1) + 1 := by
        rw [h_diff]; exact dvd_add hL hb2
      exact Nat.dvd_gcd hL hR
  have h_opp_u1o_u2o : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
      (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) =
      Nat.gcd a (Nat.gcd (b + 2) (2 * q_a + 1)) := by
    rw [h_gcd_u1o_a, h_gcd_u2o_a, ← h_gcd_bqa, ← Nat.gcd_assoc,
        Nat.gcd_comm (Nat.gcd a (b * q_a - 1)) a, ← Nat.gcd_assoc, Nat.gcd_self, Nat.gcd_assoc]
  have h_pc : p_c = k_c + 1 := rfl
  have h_opp_w1o_w2o : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
      (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) =
      Nat.gcd c (Nat.gcd (d + 2) (2 * k_c + 1)) := by
    have h_comb_c : (d * p_c + 1) + (2 * k_c + 1) = p_c * (d + 2) := by rw [h_pc]; ring
    apply Nat.dvd_antisymm
    · have h1 : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∣ Nat.gcd (w_c * d + P₂) (s_c * d + P₃) :=
        Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∣ Nat.gcd (v_c * d + P₂) (z_c * d + P₃) :=
        Nat.gcd_dvd_right _ _
      have hc : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∣ c :=
        dvd_trans h1 (h_gcd_w1o_c.symm ▸ Nat.gcd_dvd_left _ _)
      have h_dpc1 : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∣ d * p_c + 1 :=
        dvd_trans h1 (h_gcd_w1o_c.symm ▸ Nat.gcd_dvd_right _ _)
      have h1X : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∣ w_c * d + P₂ :=
        dvd_trans h1 (Nat.gcd_dvd_left _ _)
      have h1Y : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∣ s_c * d + P₃ :=
        dvd_trans h1 (Nat.gcd_dvd_right _ _)
      have h2X : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∣ v_c * d + P₂ :=
        dvd_trans h2 (Nat.gcd_dvd_left _ _)
      have h2Y : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∣ z_c * d + P₃ :=
        dvd_trans h2 (Nat.gcd_dvd_right _ _)
      have h_sumX : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∣ (d + 2) * P₂ :=
        h_sum_w1o_w2o_w ▸ dvd_add h1X h2X
      have h_sumY : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∣ (d + 2) * P₃ :=
        h_sum_w1o_w2o_s ▸ dvd_add h1Y h2Y
      have h_det_d2 : (d + 2) * P₃ * Q₂ = (d + 2) * P₂ * Q₃ + (d + 2) := by
        calc (d + 2) * P₃ * Q₂ = (d + 2) * (P₃ * Q₂) := by ring
          _ = (d + 2) * (Q₃ * P₂ + 1) := by rw [h_det3]
          _ = (d + 2) * P₂ * Q₃ + (d + 2) := by ring
      have hd2 : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∣ d + 2 :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left h_sumX Q₃)).mp
          (h_det_d2 ▸ dvd_mul_of_dvd_left h_sumY Q₂)
      have h_2kc1 : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∣ 2 * k_c + 1 :=
        (Nat.dvd_add_right h_dpc1).mp (h_comb_c.symm ▸ dvd_mul_of_dvd_right hd2 p_c)
      exact Nat.dvd_gcd hc (Nat.dvd_gcd hd2 h_2kc1)
    · have hc : Nat.gcd c (Nat.gcd (d + 2) (2 * k_c + 1)) ∣ c := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd c (Nat.gcd (d + 2) (2 * k_c + 1)) ∣ d + 2 :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have h2kc1 : Nat.gcd c (Nat.gcd (d + 2) (2 * k_c + 1)) ∣ 2 * k_c + 1 :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have h_dpc1 : Nat.gcd c (Nat.gcd (d + 2) (2 * k_c + 1)) ∣ d * p_c + 1 :=
        (Nat.dvd_add_left h2kc1).mp (h_comb_c.symm ▸ dvd_mul_of_dvd_right hd2 p_c)
      have h_dvd1 : Nat.gcd c (Nat.gcd (d + 2) (2 * k_c + 1)) ∣
          Nat.gcd (w_c * d + P₂) (s_c * d + P₃) := by
        rw [h_gcd_w1o_c]; exact Nat.dvd_gcd hc h_dpc1
      have h_dvd1X : Nat.gcd c (Nat.gcd (d + 2) (2 * k_c + 1)) ∣ w_c * d + P₂ :=
        dvd_trans h_dvd1 (Nat.gcd_dvd_left _ _)
      have h_dvd1Y : Nat.gcd c (Nat.gcd (d + 2) (2 * k_c + 1)) ∣ s_c * d + P₃ :=
        dvd_trans h_dvd1 (Nat.gcd_dvd_right _ _)
      have h_dvd2X : Nat.gcd c (Nat.gcd (d + 2) (2 * k_c + 1)) ∣ v_c * d + P₂ :=
        (Nat.dvd_add_right h_dvd1X).mp (h_sum_w1o_w2o_w.symm ▸ dvd_mul_of_dvd_left hd2 P₂)
      have h_dvd2Y : Nat.gcd c (Nat.gcd (d + 2) (2 * k_c + 1)) ∣ z_c * d + P₃ :=
        (Nat.dvd_add_right h_dvd1Y).mp (h_sum_w1o_w2o_s.symm ▸ dvd_mul_of_dvd_left hd2 P₃)
      exact Nat.dvd_gcd h_dvd1 (Nat.dvd_gcd h_dvd2X h_dvd2Y)
  -- 4. Inter-layer doubling bridges and unconditional coprimality with (U₁, U₂, W₁, W₂)
  have h_cop_inter_Q : ∀ X Y : ℕ,
      Nat.Coprime (Nat.gcd (X + Q₂) (Y + Q₃)) (Nat.gcd (2 * X + Q₂) (2 * Y + Q₃)) := by
    intro X Y
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have h1X : Nat.gcd (Nat.gcd (X + Q₂) (Y + Q₃)) (Nat.gcd (2 * X + Q₂) (2 * Y + Q₃)) ∣ X + Q₂ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have h1Y : Nat.gcd (Nat.gcd (X + Q₂) (Y + Q₃)) (Nat.gcd (2 * X + Q₂) (2 * Y + Q₃)) ∣ Y + Q₃ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have h2X : Nat.gcd (Nat.gcd (X + Q₂) (Y + Q₃)) (Nat.gcd (2 * X + Q₂) (2 * Y + Q₃)) ∣ 2 * X + Q₂ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have h2Y : Nat.gcd (Nat.gcd (X + Q₂) (Y + Q₃)) (Nat.gcd (2 * X + Q₂) (2 * Y + Q₃)) ∣ 2 * Y + Q₃ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have h_eqX : 2 * (X + Q₂) = (2 * X + Q₂) + Q₂ := by ring
    have h_eqY : 2 * (Y + Q₃) = (2 * Y + Q₃) + Q₃ := by ring
    have hQ₂_dvd : Nat.gcd (Nat.gcd (X + Q₂) (Y + Q₃)) (Nat.gcd (2 * X + Q₂) (2 * Y + Q₃)) ∣ Q₂ :=
      (Nat.dvd_add_right h2X).mp (h_eqX ▸ dvd_mul_of_dvd_right h1X 2)
    have hQ₃_dvd : Nat.gcd (Nat.gcd (X + Q₂) (Y + Q₃)) (Nat.gcd (2 * X + Q₂) (2 * Y + Q₃)) ∣ Q₃ :=
      (Nat.dvd_add_right h2Y).mp (h_eqY ▸ dvd_mul_of_dvd_right h1Y 2)
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hQ₃_dvd P₂)).mp
      (h_det3 ▸ dvd_mul_of_dvd_right hQ₂_dvd P₃)
  have h_cop_inter_P : ∀ X Y : ℕ,
      Nat.Coprime (Nat.gcd (X + P₂) (Y + P₃)) (Nat.gcd (2 * X + P₂) (2 * Y + P₃)) := by
    intro X Y
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have h1X : Nat.gcd (Nat.gcd (X + P₂) (Y + P₃)) (Nat.gcd (2 * X + P₂) (2 * Y + P₃)) ∣ X + P₂ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have h1Y : Nat.gcd (Nat.gcd (X + P₂) (Y + P₃)) (Nat.gcd (2 * X + P₂) (2 * Y + P₃)) ∣ Y + P₃ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have h2X : Nat.gcd (Nat.gcd (X + P₂) (Y + P₃)) (Nat.gcd (2 * X + P₂) (2 * Y + P₃)) ∣ 2 * X + P₂ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have h2Y : Nat.gcd (Nat.gcd (X + P₂) (Y + P₃)) (Nat.gcd (2 * X + P₂) (2 * Y + P₃)) ∣ 2 * Y + P₃ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have h_eqX : 2 * (X + P₂) = (2 * X + P₂) + P₂ := by ring
    have h_eqY : 2 * (Y + P₃) = (2 * Y + P₃) + P₃ := by ring
    have hP₂_dvd : Nat.gcd (Nat.gcd (X + P₂) (Y + P₃)) (Nat.gcd (2 * X + P₂) (2 * Y + P₃)) ∣ P₂ :=
      (Nat.dvd_add_right h2X).mp (h_eqX ▸ dvd_mul_of_dvd_right h1X 2)
    have hP₃_dvd : Nat.gcd (Nat.gcd (X + P₂) (Y + P₃)) (Nat.gcd (2 * X + P₂) (2 * Y + P₃)) ∣ P₃ :=
      (Nat.dvd_add_right h2Y).mp (h_eqY ▸ dvd_mul_of_dvd_right h1Y 2)
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hP₂_dvd Q₃)).mp
      (h_det3 ▸ dvd_mul_of_dvd_left hP₃_dvd Q₂)
  have h_cop_u1o_u1 : Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
      (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) := by
    have h := h_cop_inter_Q (w_a * b) (s_a * b)
    have h1 : 2 * (w_a * b) = 2 * w_a * b := by ring
    have h2 : 2 * (s_a * b) = 2 * s_a * b := by ring
    rwa [h1, h2] at h
  have h_cop_u2o_u2 : Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
      (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) := by
    have h := h_cop_inter_Q (wbar_a * b) (sbar_a * b)
    have h1 : 2 * (wbar_a * b) = 2 * wbar_a * b := by ring
    have h2 : 2 * (sbar_a * b) = 2 * sbar_a * b := by ring
    rwa [h1, h2] at h
  have h_cop_w1o_w1 : Nat.Coprime (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
      (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) := by
    have h := h_cop_inter_P (w_c * d) (s_c * d)
    have h1 : 2 * (w_c * d) = 2 * w_c * d := by ring
    have h2 : 2 * (s_c * d) = 2 * s_c * d := by ring
    rwa [h1, h2] at h
  have h_cop_w2o_w2 : Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) := by
    have h := h_cop_inter_P (v_c * d) (z_c * d)
    have h1 : 2 * (v_c * d) = 2 * v_c * d := by ring
    have h2 : 2 * (z_c * d) = 2 * z_c * d := by ring
    rwa [h1, h2] at h
  exact ⟨⟨⟨⟨h_inv_u1o_w, h_inv_u1o_s⟩, ⟨h_inv_u2o_w, h_inv_u2o_s⟩⟩,
          ⟨⟨h_inv_w1o_w, h_inv_w1o_s⟩, ⟨h_inv_w2o_w, h_inv_w2o_s⟩⟩⟩,
         ⟨⟨⟨h_gcd_u1o_p, h_gcd_u1o_a⟩, ⟨h_gcd_u2o_p, h_gcd_u2o_a⟩⟩,
          ⟨⟨h_gcd_w1o_q', h_gcd_w1o_c⟩, ⟨h_w2o_dvd_c, h_w2o_kc0, h_w2o_kc_pos⟩⟩⟩,
         ⟨⟨⟨⟨h_sum_u1o_u2o_w, h_sum_u1o_u2o_s⟩, ⟨h_sum_w1o_w2o_w, h_sum_w1o_w2o_s⟩⟩, h_gcd_bqa⟩,
          ⟨h_opp_u1o_u2o, h_opp_w1o_w2o⟩⟩,
         ⟨⟨⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩,
           ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩⟩,
          ⟨⟨h_cop_u1o_u1, h_cop_u2o_u2⟩, ⟨h_cop_w1o_w1, h_cop_w2o_w2⟩⟩⟩⟩

/-- **Single-Shifted Cofactor Vectors Global Remainder GCDs and Corner/Edge Relations (Theorem 281)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`:
1. **Remainder Decompositions and Complementary Global Remainder Collapse**:
   - `U₁° = (Q₂ * (t_a + 1) + w_p, Q₃ * (t_a + 1) + s_p)` and `U₁° + (wbar_p, sbar_p) = (t_a + 2) * (Q₂, Q₃)`,
   - `U₂° = (Q₂ * tbar_a + wbar_p, Q₃ * tbar_a + sbar_p)` and `U₂° + (w_p, s_p) = (tbar_a + 1) * (Q₂, Q₃)`,
   - `W₁° = (P₂ * (u_c + 1) + w_p, P₃ * (u_c + 1) + s_p)` and `W₁° + (v_q, z_q) = (u_c + 2) * (P₂, P₃)`,
   - `W₂° = (P₂ * r_c + v_q, P₃ * r_c + z_q)` and `W₂° + (w_p, s_p) = (r_c + 1) * (P₂, P₃)`.
2. **Exact Single-Vector Shifted-Remainder Joint GCD Laws**:
   - `gcd(gcd(U₁°), gcd(w_p, s_p)) = gcd(t_a + 1, gcd(p, q))` and `gcd(gcd(U₁°), gcd(wbar_p, sbar_p)) = gcd(t_a + 2, gcd(p, q + 1))`,
   - `gcd(gcd(U₂°), gcd(w_p, s_p)) = gcd(tbar_a + 1, gcd(p, q))` and `gcd(gcd(U₂°), gcd(wbar_p, sbar_p)) = gcd(tbar_a, gcd(p, q + 1))`,
   - `gcd(gcd(W₁°), gcd(w_p, s_p)) = gcd(u_c + 1, gcd(p, q))` and `gcd(gcd(W₁°), gcd(v_q, z_q)) = gcd(u_c + 2, gcd(p - 1, q))`,
   - `gcd(gcd(W₂°), gcd(w_p, s_p)) = gcd(r_c + 1, gcd(p, q))` and `gcd(gcd(W₂°), gcd(v_q, z_q)) = gcd(r_c, gcd(p - 1, q))`.
3. **Cross-Domain Lattice Decompositions and Exact Cross-Domain Joint GCD Laws**:
   - `U₁° + W₂° = L(t_a + 1, r_c + 1) = V₁' + (P₂, P₃)`, `U₂° + W₁° = L(tbar_a + 1, u_c + 1) = V₂' + (Q₂, Q₃)`, `U₁° + W₁° = R₁' + 2 * (w_p, s_p)`, `U₂° + W₂° = R₂' + (wbar_p + v_q, sbar_p + z_q)`,
   - `gcd(U₁° + W₂°) = gcd(t_a + 1, r_c + 1)` and `gcd(U₂° + W₁°) = gcd(tbar_a + 1, u_c + 1)`,
   - `gcd(gcd(U₁°), gcd(W₁°)) = gcd(gcd(t_a + 1, u_c + 1), gcd(p, q))`,
   - `gcd(gcd(U₂°), gcd(W₂°)) = gcd(gcd(tbar_a + 1, r_c + 1), gcd(p, q))`,
   - `gcd(gcd(U₁°), gcd(W₂°)) = gcd(gcd(t_a + 1, r_c + 1), gcd(p, q))`,
   - `gcd(gcd(U₂°), gcd(W₁°)) = gcd(gcd(tbar_a + 1, u_c + 1), gcd(p, q))`.
4. **Edge-Sum Relations, Exact Joint GCDs, and Unconditional Coprimalities with `E₁°, E₂°, F₁°, F₂°, M`**:
   - `U₁° + d * (P₂, P₃) = E₁° + (w_p, s_p)`, `U₂° + d * (P₂, P₃) = E₂° + (wbar_p, sbar_p)`, `b * (Q₂, Q₃) + W₁° = F₁° + (w_p, s_p)`, `b * (Q₂, Q₃) + W₂° = F₂° + (v_q, z_q)`,
   - `gcd(gcd(U₁°), gcd(E₁°)) = gcd(t_a + 1, gcd(p, d))` and `gcd(gcd(W₁°), gcd(F₁°)) = gcd(u_c + 1, gcd(b, q))`,
   - `Coprime (gcd(U₂°)) (gcd(E₂°))` and `Coprime (gcd(W₂°)) (gcd(F₂°))`,
   - Unconditional cross-domain coprimality of `U₁°, U₂°` with `F₁°, F₂°, M` and of `W₁°, W₂°` with `E₁°, E₂°, M`. -/
theorem single_shifted_cofactor_vectors_global_remainder_gcds_and_corner_edge_relations_of_lt_Q₃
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
    -- 1. Remainder decompositions and complementary global remainder collapse
    ((((w_a * b + Q₂ = Q₂ * (t_a + 1) + w_p ∧
        s_a * b + Q₃ = Q₃ * (t_a + 1) + s_p) ∧
       ((w_a * b + Q₂) + wbar_p = (t_a + 2) * Q₂ ∧
        (s_a * b + Q₃) + sbar_p = (t_a + 2) * Q₃)) ∧
      ((wbar_a * b + Q₂ = Q₂ * tbar_a + wbar_p ∧
        sbar_a * b + Q₃ = Q₃ * tbar_a + sbar_p) ∧
       ((wbar_a * b + Q₂) + w_p = (tbar_a + 1) * Q₂ ∧
        (sbar_a * b + Q₃) + s_p = (tbar_a + 1) * Q₃))) ∧
     (((w_c * d + P₂ = P₂ * (u_c + 1) + w_p ∧
        s_c * d + P₃ = P₃ * (u_c + 1) + s_p) ∧
       ((w_c * d + P₂) + v_q = (u_c + 2) * P₂ ∧
        (s_c * d + P₃) + z_q = (u_c + 2) * P₃)) ∧
      ((v_c * d + P₂ = P₂ * r_c + v_q ∧
        z_c * d + P₃ = P₃ * r_c + z_q) ∧
       ((v_c * d + P₂) + w_p = (r_c + 1) * P₂ ∧
        (z_c * d + P₃) + s_p = (r_c + 1) * P₃)))) ∧
    -- 2. Exact single-vector shifted-remainder joint GCD laws
    (((Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd w_p s_p) =
         Nat.gcd (t_a + 1) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd wbar_p sbar_p) =
         Nat.gcd (t_a + 2) (Nat.gcd p (q + 1))) ∧
      (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd w_p s_p) =
         Nat.gcd (tbar_a + 1) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd wbar_p sbar_p) =
         Nat.gcd tbar_a (Nat.gcd p (q + 1)))) ∧
     ((Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (Nat.gcd w_p s_p) =
         Nat.gcd (u_c + 1) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (Nat.gcd v_q z_q) =
         Nat.gcd (u_c + 2) (Nat.gcd (p - 1) q)) ∧
      (Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) (Nat.gcd w_p s_p) =
         Nat.gcd (r_c + 1) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) (Nat.gcd v_q z_q) =
         Nat.gcd r_c (Nat.gcd (p - 1) q)))) ∧
    -- 3. Cross-domain lattice decompositions and exact cross-domain joint GCD laws
    ((((((w_a * b + Q₂) + (v_c * d + P₂) = Q₂ * (t_a + 1) + P₂ * (r_c + 1) ∧
         (s_a * b + Q₃) + (z_c * d + P₃) = Q₃ * (t_a + 1) + P₃ * (r_c + 1)) ∧
        ((wbar_a * b + Q₂) + (w_c * d + P₂) = Q₂ * (tbar_a + 1) + P₂ * (u_c + 1) ∧
         (sbar_a * b + Q₃) + (s_c * d + P₃) = Q₃ * (tbar_a + 1) + P₃ * (u_c + 1))) ∧
       (((w_a * b + Q₂) + (w_c * d + P₂) = (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) + 2 * w_p ∧
         (s_a * b + Q₃) + (s_c * d + P₃) = (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) + 2 * s_p) ∧
        ((wbar_a * b + Q₂) + (v_c * d + P₂) = (Q₂ * tbar_a + P₂ * r_c) + (wbar_p + v_q) ∧
         (sbar_a * b + Q₃) + (z_c * d + P₃) = (Q₃ * tbar_a + P₃ * r_c) + (sbar_p + z_q)))) ∧
      (Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃)) =
         Nat.gcd (t_a + 1) (r_c + 1) ∧
       Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃)) =
         Nat.gcd (tbar_a + 1) (u_c + 1))) ∧
     ((Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
         (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) =
         Nat.gcd (Nat.gcd (t_a + 1) (u_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
         (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) =
         Nat.gcd (Nat.gcd (tbar_a + 1) (r_c + 1)) (Nat.gcd p q)) ∧
      (Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
         (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) =
         Nat.gcd (Nat.gcd (t_a + 1) (r_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
         (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) =
         Nat.gcd (Nat.gcd (tbar_a + 1) (u_c + 1)) (Nat.gcd p q)))) ∧
    -- 4. Edge-sum relations, exact joint GCDs, and unconditional coprimalities
    (((((w_a * b + Q₂) + d * P₂ = (Q₂ * (t_a + 1) + P₂ * d) + w_p ∧
        (s_a * b + Q₃) + d * P₃ = (Q₃ * (t_a + 1) + P₃ * d) + s_p) ∧
       ((wbar_a * b + Q₂) + d * P₂ = (Q₂ * tbar_a + P₂ * d) + wbar_p ∧
        (sbar_a * b + Q₃) + d * P₃ = (Q₃ * tbar_a + P₃ * d) + sbar_p)) ∧
      ((b * Q₂ + (w_c * d + P₂) = (Q₂ * b + P₂ * (u_c + 1)) + w_p ∧
        b * Q₃ + (s_c * d + P₃) = (Q₃ * b + P₃ * (u_c + 1)) + s_p) ∧
       (b * Q₂ + (v_c * d + P₂) = (Q₂ * b + P₂ * r_c) + v_q ∧
        b * Q₃ + (z_c * d + P₃) = (Q₃ * b + P₃ * r_c) + z_q))) ∧
     (((Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
          (Nat.gcd (Q₂ * (t_a + 1) + P₂ * d) (Q₃ * (t_a + 1) + P₃ * d)) =
          Nat.gcd (t_a + 1) (Nat.gcd p d) ∧
        Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * (u_c + 1)) (Q₃ * b + P₃ * (u_c + 1))) =
          Nat.gcd (u_c + 1) (Nat.gcd b q)) ∧
       (Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
          (Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d)) ∧
        Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c)))) ∧
      ((Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) ∧
        Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d))) ∧
       (Nat.Coprime (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) ∧
        Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)))))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
        k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have h_wbar_p : w_p + wbar_p = Q₂ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₂))
  have h_sbar_p : s_p + sbar_p = Q₃ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₃))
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
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_wbarp : Nat.gcd wbar_p sbar_p = Nat.gcd p (q + 1) := h_sh.1.2.2.1.1.symm
  have h_gcd_vq : Nat.gcd v_q z_q = Nat.gcd (p - 1) q := h_sh.1.2.2.2.2.2.2.1.1.symm
  clear h_sh
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_wp : Nat.gcd w_p s_p = Nat.gcd p q := h_col.1.1.1.symm
  clear h_col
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
  have h_280 := single_shifted_cofactor_vectors_unimodular_inversion_and_inter_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_u1o_p : Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) = Nat.gcd p (b * q_a - 1) :=
    h_280.2.1.1.1.1
  have h_gcd_u1o_a : Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) = Nat.gcd a (b * q_a - 1) :=
    h_280.2.1.1.1.2
  have h_gcd_u2o_p : Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) = Nat.gcd p (b * (q_a + 1) + 1) :=
    h_280.2.1.1.2.1
  have h_gcd_u2o_a : Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) = Nat.gcd a (b * (q_a + 1) + 1) :=
    h_280.2.1.1.2.2
  have h_gcd_w1o_q : Nat.gcd (w_c * d + P₂) (s_c * d + P₃) = Nat.gcd q (d * p_c + 1) :=
    h_280.2.1.2.1.1
  have h_gcd_w1o_c : Nat.gcd (w_c * d + P₂) (s_c * d + P₃) = Nat.gcd c (d * p_c + 1) :=
    h_280.2.1.2.1.2
  have h_w2o_dvd_c : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ c :=
    h_280.2.1.2.2.1
  clear h_280
  have h_w2o_dvd_q : Nat.gcd (v_c * d + P₂) (z_c * d + P₃) ∣ q := by
    rw [hq_fac]; exact dvd_mul_of_dvd_left h_w2o_dvd_c d
  -- 1. Remainder decompositions and complementary global remainder collapse
  have h_u1o_w : w_a * b + Q₂ = Q₂ * (t_a + 1) + w_p := by
    calc w_a * b + Q₂ = (Q₂ * t_a + w_p) + Q₂ := by rw [h_wab]
      _ = Q₂ * (t_a + 1) + w_p := by ring
  have h_u1o_s : s_a * b + Q₃ = Q₃ * (t_a + 1) + s_p := by
    calc s_a * b + Q₃ = (Q₃ * t_a + s_p) + Q₃ := by rw [h_sab]
      _ = Q₃ * (t_a + 1) + s_p := by ring
  have h_u1o_wbar_w : (w_a * b + Q₂) + wbar_p = (t_a + 2) * Q₂ := by
    calc (w_a * b + Q₂) + wbar_p
        = Q₂ * (t_a + 1) + (w_p + wbar_p) := by rw [h_u1o_w]; ring
      _ = Q₂ * (t_a + 1) + Q₂ := by rw [h_wbar_p]
      _ = (t_a + 2) * Q₂ := by ring
  have h_u1o_wbar_s : (s_a * b + Q₃) + sbar_p = (t_a + 2) * Q₃ := by
    calc (s_a * b + Q₃) + sbar_p
        = Q₃ * (t_a + 1) + (s_p + sbar_p) := by rw [h_u1o_s]; ring
      _ = Q₃ * (t_a + 1) + Q₃ := by rw [h_sbar_p]
      _ = (t_a + 2) * Q₃ := by ring
  have h_u2o_w : wbar_a * b + Q₂ = Q₂ * tbar_a + wbar_p := by
    apply Nat.add_right_cancel (m := w_p)
    calc (wbar_a * b + Q₂) + w_p
        = (wbar_a * b + w_p) + Q₂ := by ring
      _ = Q₂ * tbar_a + Q₂ := by rw [h_wbara]
      _ = Q₂ * tbar_a + (w_p + wbar_p) := by rw [← h_wbar_p]
      _ = (Q₂ * tbar_a + wbar_p) + w_p := by ring
  have h_u2o_s : sbar_a * b + Q₃ = Q₃ * tbar_a + sbar_p := by
    apply Nat.add_right_cancel (m := s_p)
    calc (sbar_a * b + Q₃) + s_p
        = (sbar_a * b + s_p) + Q₃ := by ring
      _ = Q₃ * tbar_a + Q₃ := by rw [h_sbara]
      _ = Q₃ * tbar_a + (s_p + sbar_p) := by rw [← h_sbar_p]
      _ = (Q₃ * tbar_a + sbar_p) + s_p := by ring
  have h_u2o_wp_w : (wbar_a * b + Q₂) + w_p = (tbar_a + 1) * Q₂ := by
    calc (wbar_a * b + Q₂) + w_p
        = (wbar_a * b + w_p) + Q₂ := by ring
      _ = Q₂ * tbar_a + Q₂ := by rw [h_wbara]
      _ = (tbar_a + 1) * Q₂ := by ring
  have h_u2o_wp_s : (sbar_a * b + Q₃) + s_p = (tbar_a + 1) * Q₃ := by
    calc (sbar_a * b + Q₃) + s_p
        = (sbar_a * b + s_p) + Q₃ := by ring
      _ = Q₃ * tbar_a + Q₃ := by rw [h_sbara]
      _ = (tbar_a + 1) * Q₃ := by ring
  have h_w1o_w : w_c * d + P₂ = P₂ * (u_c + 1) + w_p := by
    calc w_c * d + P₂ = (P₂ * u_c + w_p) + P₂ := by rw [h_wcd]
      _ = P₂ * (u_c + 1) + w_p := by ring
  have h_w1o_s : s_c * d + P₃ = P₃ * (u_c + 1) + s_p := by
    calc s_c * d + P₃ = (P₃ * u_c + s_p) + P₃ := by rw [h_scd]
      _ = P₃ * (u_c + 1) + s_p := by ring
  have h_w1o_vq_w : (w_c * d + P₂) + v_q = (u_c + 2) * P₂ := by
    calc (w_c * d + P₂) + v_q
        = P₂ * (u_c + 1) + (w_p + v_q) := by rw [h_w1o_w]; ring
      _ = P₂ * (u_c + 1) + P₂ := by rw [h_vq_add]
      _ = (u_c + 2) * P₂ := by ring
  have h_w1o_vq_s : (s_c * d + P₃) + z_q = (u_c + 2) * P₃ := by
    calc (s_c * d + P₃) + z_q
        = P₃ * (u_c + 1) + (s_p + z_q) := by rw [h_w1o_s]; ring
      _ = P₃ * (u_c + 1) + P₃ := by rw [h_zq_add]
      _ = (u_c + 2) * P₃ := by ring
  have h_w2o_w : v_c * d + P₂ = P₂ * r_c + v_q := by
    apply Nat.add_right_cancel (m := w_p)
    calc (v_c * d + P₂) + w_p
        = (v_c * d + w_p) + P₂ := by ring
      _ = P₂ * r_c + P₂ := by rw [h_vcd]
      _ = P₂ * r_c + (w_p + v_q) := by rw [← h_vq_add]
      _ = (P₂ * r_c + v_q) + w_p := by ring
  have h_w2o_s : z_c * d + P₃ = P₃ * r_c + z_q := by
    apply Nat.add_right_cancel (m := s_p)
    calc (z_c * d + P₃) + s_p
        = (z_c * d + s_p) + P₃ := by ring
      _ = P₃ * r_c + P₃ := by rw [h_zcd]
      _ = P₃ * r_c + (s_p + z_q) := by rw [← h_zq_add]
      _ = (P₃ * r_c + z_q) + s_p := by ring
  have h_w2o_wp_w : (v_c * d + P₂) + w_p = (r_c + 1) * P₂ := by
    calc (v_c * d + P₂) + w_p
        = (v_c * d + w_p) + P₂ := by ring
      _ = P₂ * r_c + P₂ := by rw [h_vcd]
      _ = (r_c + 1) * P₂ := by ring
  have h_w2o_wp_s : (z_c * d + P₃) + s_p = (r_c + 1) * P₃ := by
    calc (z_c * d + P₃) + s_p
        = (z_c * d + s_p) + P₃ := by ring
      _ = P₃ * r_c + P₃ := by rw [h_zcd]
      _ = (r_c + 1) * P₃ := by ring
  -- 2. Exact single-vector shifted-remainder joint GCD laws
  have h_gcd_shift_Q : ∀ X Y R S K : ℕ,
      X = Q₂ * K + R → Y = Q₃ * K + S →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd K (Nat.gcd R S) := by
    intro X Y R S K hX hY
    have h_detK : K * P₃ * Q₂ = K * P₂ * Q₃ + K := by
      calc K * P₃ * Q₂ = K * (P₃ * Q₂) := by ring
        _ = K * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = K * P₂ * Q₃ + K := by ring
    apply Nat.dvd_antisymm
    · have hX_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hR_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ R :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hS_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ S :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hKQ₂ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ Q₂ * K :=
        (Nat.dvd_add_left hR_dvd).mp (hX ▸ hX_dvd)
      have hKQ₃ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ Q₃ * K :=
        (Nat.dvd_add_left hS_dvd).mp (hY ▸ hY_dvd)
      have h1 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₃ * Q₂ := by
        have h_eq : K * P₃ * Q₂ = (Q₂ * K) * P₃ := by ring
        rw [h_eq]; exact dvd_mul_of_dvd_left hKQ₂ P₃
      have h2 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₂ * Q₃ := by
        have h_eq : K * P₂ * Q₃ = (Q₃ * K) * P₂ := by ring
        rw [h_eq]; exact dvd_mul_of_dvd_left hKQ₃ P₂
      have hK : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K :=
        (Nat.dvd_add_right h2).mp (h_detK ▸ h1)
      exact Nat.dvd_gcd hK (Nat.gcd_dvd_right _ _)
    · have hK : Nat.gcd K (Nat.gcd R S) ∣ K := Nat.gcd_dvd_left _ _
      have hR : Nat.gcd K (Nat.gcd R S) ∣ R :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hS : Nat.gcd K (Nat.gcd R S) ∣ S :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hX_dvd : Nat.gcd K (Nat.gcd R S) ∣ X := by
        rw [hX]; exact dvd_add (dvd_mul_of_dvd_right hK Q₂) hR
      have hY_dvd : Nat.gcd K (Nat.gcd R S) ∣ Y := by
        rw [hY]; exact dvd_add (dvd_mul_of_dvd_right hK Q₃) hS
      exact Nat.dvd_gcd (Nat.dvd_gcd hX_dvd hY_dvd) (Nat.gcd_dvd_right _ _)
  have h_gcd_sum_Q : ∀ X Y R S K : ℕ,
      X + R = K * Q₂ → Y + S = K * Q₃ →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd K (Nat.gcd R S) := by
    intro X Y R S K hX hY
    have h_detK : K * P₃ * Q₂ = K * P₂ * Q₃ + K := by
      calc K * P₃ * Q₂ = K * (P₃ * Q₂) := by ring
        _ = K * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = K * P₂ * Q₃ + K := by ring
    apply Nat.dvd_antisymm
    · have hX_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hR_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ R :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hS_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ S :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hKQ₂ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * Q₂ :=
        hX ▸ dvd_add hX_dvd hR_dvd
      have hKQ₃ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * Q₃ :=
        hY ▸ dvd_add hY_dvd hS_dvd
      have h1 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₃ * Q₂ := by
        have h_eq : K * P₃ * Q₂ = (K * Q₂) * P₃ := by ring
        rw [h_eq]; exact dvd_mul_of_dvd_left hKQ₂ P₃
      have h2 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₂ * Q₃ := by
        have h_eq : K * P₂ * Q₃ = (K * Q₃) * P₂ := by ring
        rw [h_eq]; exact dvd_mul_of_dvd_left hKQ₃ P₂
      have hK : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K :=
        (Nat.dvd_add_right h2).mp (h_detK ▸ h1)
      exact Nat.dvd_gcd hK (Nat.gcd_dvd_right _ _)
    · have hK : Nat.gcd K (Nat.gcd R S) ∣ K := Nat.gcd_dvd_left _ _
      have hR : Nat.gcd K (Nat.gcd R S) ∣ R :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hS : Nat.gcd K (Nat.gcd R S) ∣ S :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hX_dvd : Nat.gcd K (Nat.gcd R S) ∣ X :=
        (Nat.dvd_add_left hR).mp (hX.symm ▸ dvd_mul_of_dvd_left hK Q₂)
      have hY_dvd : Nat.gcd K (Nat.gcd R S) ∣ Y :=
        (Nat.dvd_add_left hS).mp (hY.symm ▸ dvd_mul_of_dvd_left hK Q₃)
      exact Nat.dvd_gcd (Nat.dvd_gcd hX_dvd hY_dvd) (Nat.gcd_dvd_right _ _)
  have h_gcd_shift_P : ∀ X Y R S K : ℕ,
      X = P₂ * K + R → Y = P₃ * K + S →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd K (Nat.gcd R S) := by
    intro X Y R S K hX hY
    have h_detK : K * P₃ * Q₂ = K * P₂ * Q₃ + K := by
      calc K * P₃ * Q₂ = K * (P₃ * Q₂) := by ring
        _ = K * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = K * P₂ * Q₃ + K := by ring
    apply Nat.dvd_antisymm
    · have hX_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hR_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ R :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hS_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ S :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hKP₂ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ P₂ * K :=
        (Nat.dvd_add_left hR_dvd).mp (hX ▸ hX_dvd)
      have hKP₃ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ P₃ * K :=
        (Nat.dvd_add_left hS_dvd).mp (hY ▸ hY_dvd)
      have h1 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₃ * Q₂ := by
        have h_eq : K * P₃ * Q₂ = (P₃ * K) * Q₂ := by ring
        rw [h_eq]; exact dvd_mul_of_dvd_left hKP₃ Q₂
      have h2 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₂ * Q₃ := by
        have h_eq : K * P₂ * Q₃ = (P₂ * K) * Q₃ := by ring
        rw [h_eq]; exact dvd_mul_of_dvd_left hKP₂ Q₃
      have hK : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K :=
        (Nat.dvd_add_right h2).mp (h_detK ▸ h1)
      exact Nat.dvd_gcd hK (Nat.gcd_dvd_right _ _)
    · have hK : Nat.gcd K (Nat.gcd R S) ∣ K := Nat.gcd_dvd_left _ _
      have hR : Nat.gcd K (Nat.gcd R S) ∣ R :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hS : Nat.gcd K (Nat.gcd R S) ∣ S :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hX_dvd : Nat.gcd K (Nat.gcd R S) ∣ X := by
        rw [hX]; exact dvd_add (dvd_mul_of_dvd_right hK P₂) hR
      have hY_dvd : Nat.gcd K (Nat.gcd R S) ∣ Y := by
        rw [hY]; exact dvd_add (dvd_mul_of_dvd_right hK P₃) hS
      exact Nat.dvd_gcd (Nat.dvd_gcd hX_dvd hY_dvd) (Nat.gcd_dvd_right _ _)
  have h_gcd_sum_P : ∀ X Y R S K : ℕ,
      X + R = K * P₂ → Y + S = K * P₃ →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd K (Nat.gcd R S) := by
    intro X Y R S K hX hY
    have h_detK : K * P₃ * Q₂ = K * P₂ * Q₃ + K := by
      calc K * P₃ * Q₂ = K * (P₃ * Q₂) := by ring
        _ = K * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = K * P₂ * Q₃ + K := by ring
    apply Nat.dvd_antisymm
    · have hX_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hR_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ R :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hS_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ S :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hKP₂ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₂ :=
        hX ▸ dvd_add hX_dvd hR_dvd
      have hKP₃ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₃ :=
        hY ▸ dvd_add hY_dvd hS_dvd
      have h1 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₃ * Q₂ := by
        have h_eq : K * P₃ * Q₂ = (K * P₃) * Q₂ := by ring
        rw [h_eq]; exact dvd_mul_of_dvd_left hKP₃ Q₂
      have h2 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₂ * Q₃ := by
        have h_eq : K * P₂ * Q₃ = (K * P₂) * Q₃ := by ring
        rw [h_eq]; exact dvd_mul_of_dvd_left hKP₂ Q₃
      have hK : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K :=
        (Nat.dvd_add_right h2).mp (h_detK ▸ h1)
      exact Nat.dvd_gcd hK (Nat.gcd_dvd_right _ _)
    · have hK : Nat.gcd K (Nat.gcd R S) ∣ K := Nat.gcd_dvd_left _ _
      have hR : Nat.gcd K (Nat.gcd R S) ∣ R :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hS : Nat.gcd K (Nat.gcd R S) ∣ S :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hX_dvd : Nat.gcd K (Nat.gcd R S) ∣ X :=
        (Nat.dvd_add_left hR).mp (hX.symm ▸ dvd_mul_of_dvd_left hK P₂)
      have hY_dvd : Nat.gcd K (Nat.gcd R S) ∣ Y :=
        (Nat.dvd_add_left hS).mp (hY.symm ▸ dvd_mul_of_dvd_left hK P₃)
      exact Nat.dvd_gcd (Nat.dvd_gcd hX_dvd hY_dvd) (Nat.gcd_dvd_right _ _)
  have h_u1o_wp_gcd :
      Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd w_p s_p) =
        Nat.gcd (t_a + 1) (Nat.gcd p q) := by
    rw [h_gcd_shift_Q _ _ _ _ _ h_u1o_w h_u1o_s, h_gcd_wp]
  have h_u1o_wbarp_gcd :
      Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd wbar_p sbar_p) =
        Nat.gcd (t_a + 2) (Nat.gcd p (q + 1)) := by
    rw [h_gcd_sum_Q _ _ _ _ _ h_u1o_wbar_w h_u1o_wbar_s, h_gcd_wbarp]
  have h_u2o_wp_gcd :
      Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd w_p s_p) =
        Nat.gcd (tbar_a + 1) (Nat.gcd p q) := by
    rw [h_gcd_sum_Q _ _ _ _ _ h_u2o_wp_w h_u2o_wp_s, h_gcd_wp]
  have h_u2o_wbarp_gcd :
      Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd wbar_p sbar_p) =
        Nat.gcd tbar_a (Nat.gcd p (q + 1)) := by
    rw [h_gcd_shift_Q _ _ _ _ _ h_u2o_w h_u2o_s, h_gcd_wbarp]
  have h_w1o_wp_gcd :
      Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (Nat.gcd w_p s_p) =
        Nat.gcd (u_c + 1) (Nat.gcd p q) := by
    rw [h_gcd_shift_P _ _ _ _ _ h_w1o_w h_w1o_s, h_gcd_wp]
  have h_w1o_vq_gcd :
      Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (Nat.gcd v_q z_q) =
        Nat.gcd (u_c + 2) (Nat.gcd (p - 1) q) := by
    rw [h_gcd_sum_P _ _ _ _ _ h_w1o_vq_w h_w1o_vq_s, h_gcd_vq]
  have h_w2o_wp_gcd :
      Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) (Nat.gcd w_p s_p) =
        Nat.gcd (r_c + 1) (Nat.gcd p q) := by
    rw [h_gcd_sum_P _ _ _ _ _ h_w2o_wp_w h_w2o_wp_s, h_gcd_wp]
  have h_w2o_vq_gcd :
      Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) (Nat.gcd v_q z_q) =
        Nat.gcd r_c (Nat.gcd (p - 1) q) := by
    rw [h_gcd_shift_P _ _ _ _ _ h_w2o_w h_w2o_s, h_gcd_vq]
  -- 3. Cross-domain lattice decompositions and exact cross-domain joint GCD laws
  have h_u1o_w2o_w : (w_a * b + Q₂) + (v_c * d + P₂) = Q₂ * (t_a + 1) + P₂ * (r_c + 1) := by
    calc (w_a * b + Q₂) + (v_c * d + P₂)
        = (Q₂ * (t_a + 1) + w_p) + (v_c * d + P₂) := by rw [h_u1o_w]
      _ = Q₂ * (t_a + 1) + ((v_c * d + P₂) + w_p) := by ring
      _ = Q₂ * (t_a + 1) + (r_c + 1) * P₂ := by rw [h_w2o_wp_w]
      _ = Q₂ * (t_a + 1) + P₂ * (r_c + 1) := by ring
  have h_u1o_w2o_s : (s_a * b + Q₃) + (z_c * d + P₃) = Q₃ * (t_a + 1) + P₃ * (r_c + 1) := by
    calc (s_a * b + Q₃) + (z_c * d + P₃)
        = (Q₃ * (t_a + 1) + s_p) + (z_c * d + P₃) := by rw [h_u1o_s]
      _ = Q₃ * (t_a + 1) + ((z_c * d + P₃) + s_p) := by ring
      _ = Q₃ * (t_a + 1) + (r_c + 1) * P₃ := by rw [h_w2o_wp_s]
      _ = Q₃ * (t_a + 1) + P₃ * (r_c + 1) := by ring
  have h_u2o_w1o_w : (wbar_a * b + Q₂) + (w_c * d + P₂) = Q₂ * (tbar_a + 1) + P₂ * (u_c + 1) := by
    calc (wbar_a * b + Q₂) + (w_c * d + P₂)
        = (wbar_a * b + Q₂) + (P₂ * (u_c + 1) + w_p) := by rw [h_w1o_w]
      _ = ((wbar_a * b + Q₂) + w_p) + P₂ * (u_c + 1) := by ring
      _ = (tbar_a + 1) * Q₂ + P₂ * (u_c + 1) := by rw [h_u2o_wp_w]
      _ = Q₂ * (tbar_a + 1) + P₂ * (u_c + 1) := by ring
  have h_u2o_w1o_s : (sbar_a * b + Q₃) + (s_c * d + P₃) = Q₃ * (tbar_a + 1) + P₃ * (u_c + 1) := by
    calc (sbar_a * b + Q₃) + (s_c * d + P₃)
        = (sbar_a * b + Q₃) + (P₃ * (u_c + 1) + s_p) := by rw [h_w1o_s]
      _ = ((sbar_a * b + Q₃) + s_p) + P₃ * (u_c + 1) := by ring
      _ = (tbar_a + 1) * Q₃ + P₃ * (u_c + 1) := by rw [h_u2o_wp_s]
      _ = Q₃ * (tbar_a + 1) + P₃ * (u_c + 1) := by ring
  have h_u1o_w1o_w : (w_a * b + Q₂) + (w_c * d + P₂) =
      (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) + 2 * w_p := by
    calc (w_a * b + Q₂) + (w_c * d + P₂)
        = (Q₂ * (t_a + 1) + w_p) + (P₂ * (u_c + 1) + w_p) := by rw [h_u1o_w, h_w1o_w]
      _ = (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) + 2 * w_p := by ring
  have h_u1o_w1o_s : (s_a * b + Q₃) + (s_c * d + P₃) =
      (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) + 2 * s_p := by
    calc (s_a * b + Q₃) + (s_c * d + P₃)
        = (Q₃ * (t_a + 1) + s_p) + (P₃ * (u_c + 1) + s_p) := by rw [h_u1o_s, h_w1o_s]
      _ = (Q₃ * (t_a + 1) + P₃ * (u_c + 1)) + 2 * s_p := by ring
  have h_u2o_w2o_w : (wbar_a * b + Q₂) + (v_c * d + P₂) =
      (Q₂ * tbar_a + P₂ * r_c) + (wbar_p + v_q) := by
    calc (wbar_a * b + Q₂) + (v_c * d + P₂)
        = (Q₂ * tbar_a + wbar_p) + (P₂ * r_c + v_q) := by rw [h_u2o_w, h_w2o_w]
      _ = (Q₂ * tbar_a + P₂ * r_c) + (wbar_p + v_q) := by ring
  have h_u2o_w2o_s : (sbar_a * b + Q₃) + (z_c * d + P₃) =
      (Q₃ * tbar_a + P₃ * r_c) + (sbar_p + z_q) := by
    calc (sbar_a * b + Q₃) + (z_c * d + P₃)
        = (Q₃ * tbar_a + sbar_p) + (P₃ * r_c + z_q) := by rw [h_u2o_s, h_w2o_s]
      _ = (Q₃ * tbar_a + P₃ * r_c) + (sbar_p + z_q) := by ring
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
  have h_gcd_sl2 : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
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
  have h_gcd_u1o_w2o_sum :
      Nat.gcd ((w_a * b + Q₂) + (v_c * d + P₂)) ((s_a * b + Q₃) + (z_c * d + P₃)) =
        Nat.gcd (t_a + 1) (r_c + 1) := by
    rw [h_u1o_w2o_w, h_u1o_w2o_s]
    exact h_gcd_sl2 (t_a + 1) (r_c + 1)
  have h_gcd_u2o_w1o_sum :
      Nat.gcd ((wbar_a * b + Q₂) + (w_c * d + P₂)) ((sbar_a * b + Q₃) + (s_c * d + P₃)) =
        Nat.gcd (tbar_a + 1) (u_c + 1) := by
    rw [h_u2o_w1o_w, h_u2o_w1o_s]
    exact h_gcd_sl2 (tbar_a + 1) (u_c + 1)
  have h_u1o_dvd_p : Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) ∣ p :=
    h_gcd_u1o_p.symm ▸ Nat.gcd_dvd_left _ _
  have h_u2o_dvd_p : Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) ∣ p :=
    h_gcd_u2o_p.symm ▸ Nat.gcd_dvd_left _ _
  have h_w1o_dvd_q : Nat.gcd (w_c * d + P₂) (s_c * d + P₃) ∣ q :=
    h_gcd_w1o_q.symm ▸ Nat.gcd_dvd_left _ _
  have h_cross_gcd : ∀ U_X U_Y W_X W_Y K_U K_W : ℕ,
      Nat.gcd U_X U_Y ∣ p → Nat.gcd W_X W_Y ∣ q →
      Nat.gcd (Nat.gcd U_X U_Y) (Nat.gcd w_p s_p) = Nat.gcd K_U (Nat.gcd p q) →
      Nat.gcd (Nat.gcd W_X W_Y) (Nat.gcd w_p s_p) = Nat.gcd K_W (Nat.gcd p q) →
      Nat.gcd (Nat.gcd U_X U_Y) (Nat.gcd W_X W_Y) = Nat.gcd (Nat.gcd K_U K_W) (Nat.gcd p q) := by
    intro U_X U_Y W_X W_Y K_U K_W hUp hWq hU_wp hW_wp
    apply Nat.dvd_antisymm
    · have hU : Nat.gcd (Nat.gcd U_X U_Y) (Nat.gcd W_X W_Y) ∣ Nat.gcd U_X U_Y :=
        Nat.gcd_dvd_left _ _
      have hW : Nat.gcd (Nat.gcd U_X U_Y) (Nat.gcd W_X W_Y) ∣ Nat.gcd W_X W_Y :=
        Nat.gcd_dvd_right _ _
      have hpq : Nat.gcd (Nat.gcd U_X U_Y) (Nat.gcd W_X W_Y) ∣ Nat.gcd p q :=
        Nat.dvd_gcd (dvd_trans hU hUp) (dvd_trans hW hWq)
      have h_wp_dvd : Nat.gcd (Nat.gcd U_X U_Y) (Nat.gcd W_X W_Y) ∣ Nat.gcd w_p s_p :=
        h_gcd_wp.symm ▸ hpq
      have hKU : Nat.gcd (Nat.gcd U_X U_Y) (Nat.gcd W_X W_Y) ∣ K_U :=
        dvd_trans (Nat.dvd_gcd hU h_wp_dvd) (hU_wp.symm ▸ Nat.gcd_dvd_left _ _)
      have hKW : Nat.gcd (Nat.gcd U_X U_Y) (Nat.gcd W_X W_Y) ∣ K_W :=
        dvd_trans (Nat.dvd_gcd hW h_wp_dvd) (hW_wp.symm ▸ Nat.gcd_dvd_left _ _)
      exact Nat.dvd_gcd (Nat.dvd_gcd hKU hKW) hpq
    · have hKU : Nat.gcd (Nat.gcd K_U K_W) (Nat.gcd p q) ∣ K_U :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hKW : Nat.gcd (Nat.gcd K_U K_W) (Nat.gcd p q) ∣ K_W :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hpq : Nat.gcd (Nat.gcd K_U K_W) (Nat.gcd p q) ∣ Nat.gcd p q :=
        Nat.gcd_dvd_right _ _
      have hU : Nat.gcd (Nat.gcd K_U K_W) (Nat.gcd p q) ∣ Nat.gcd U_X U_Y :=
        dvd_trans (hU_wp ▸ Nat.dvd_gcd hKU hpq) (Nat.gcd_dvd_left _ _)
      have hW : Nat.gcd (Nat.gcd K_U K_W) (Nat.gcd p q) ∣ Nat.gcd W_X W_Y :=
        dvd_trans (hW_wp ▸ Nat.dvd_gcd hKW hpq) (Nat.gcd_dvd_left _ _)
      exact Nat.dvd_gcd hU hW
  have h_cross_u1o_w1o :
      Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
        (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) =
        Nat.gcd (Nat.gcd (t_a + 1) (u_c + 1)) (Nat.gcd p q) :=
    h_cross_gcd _ _ _ _ _ _ h_u1o_dvd_p h_w1o_dvd_q h_u1o_wp_gcd h_w1o_wp_gcd
  have h_cross_u2o_w2o :
      Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
        (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) =
        Nat.gcd (Nat.gcd (tbar_a + 1) (r_c + 1)) (Nat.gcd p q) :=
    h_cross_gcd _ _ _ _ _ _ h_u2o_dvd_p h_w2o_dvd_q h_u2o_wp_gcd h_w2o_wp_gcd
  have h_cross_u1o_w2o :
      Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
        (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) =
        Nat.gcd (Nat.gcd (t_a + 1) (r_c + 1)) (Nat.gcd p q) :=
    h_cross_gcd _ _ _ _ _ _ h_u1o_dvd_p h_w2o_dvd_q h_u1o_wp_gcd h_w2o_wp_gcd
  have h_cross_u2o_w1o :
      Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
        (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) =
        Nat.gcd (Nat.gcd (tbar_a + 1) (u_c + 1)) (Nat.gcd p q) :=
    h_cross_gcd _ _ _ _ _ _ h_u2o_dvd_p h_w1o_dvd_q h_u2o_wp_gcd h_w1o_wp_gcd
  -- 4. Edge-sum relations, exact joint GCDs, and unconditional coprimalities
  have h_edge_u1o_w : (w_a * b + Q₂) + d * P₂ = (Q₂ * (t_a + 1) + P₂ * d) + w_p := by
    rw [h_u1o_w]; ring
  have h_edge_u1o_s : (s_a * b + Q₃) + d * P₃ = (Q₃ * (t_a + 1) + P₃ * d) + s_p := by
    rw [h_u1o_s]; ring
  have h_edge_u2o_w : (wbar_a * b + Q₂) + d * P₂ = (Q₂ * tbar_a + P₂ * d) + wbar_p := by
    rw [h_u2o_w]; ring
  have h_edge_u2o_s : (sbar_a * b + Q₃) + d * P₃ = (Q₃ * tbar_a + P₃ * d) + sbar_p := by
    rw [h_u2o_s]; ring
  have h_edge_w1o_w : b * Q₂ + (w_c * d + P₂) = (Q₂ * b + P₂ * (u_c + 1)) + w_p := by
    rw [h_w1o_w]; ring
  have h_edge_w1o_s : b * Q₃ + (s_c * d + P₃) = (Q₃ * b + P₃ * (u_c + 1)) + s_p := by
    rw [h_w1o_s]; ring
  have h_edge_w2o_w : b * Q₂ + (v_c * d + P₂) = (Q₂ * b + P₂ * r_c) + v_q := by
    rw [h_w2o_w]; ring
  have h_edge_w2o_s : b * Q₃ + (z_c * d + P₃) = (Q₃ * b + P₃ * r_c) + z_q := by
    rw [h_w2o_s]; ring
  have h_gcd_E1o :
      Nat.gcd (Q₂ * (t_a + 1) + P₂ * d) (Q₃ * (t_a + 1) + P₃ * d) = Nat.gcd (t_a + 1) d :=
    h_gcd_sl2 (t_a + 1) d
  have h_gcd_E2o :
      Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d) = Nat.gcd tbar_a d :=
    h_gcd_sl2 tbar_a d
  have h_gcd_F1o :
      Nat.gcd (Q₂ * b + P₂ * (u_c + 1)) (Q₃ * b + P₃ * (u_c + 1)) = Nat.gcd b (u_c + 1) :=
    h_gcd_sl2 b (u_c + 1)
  have h_gcd_F2o :
      Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c) = Nat.gcd b r_c :=
    h_gcd_sl2 b r_c
  have h_gcd_M :
      Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d) = Nat.gcd b d :=
    h_gcd_sl2 b d
  have h_d_dvd_q : d ∣ q := by rw [hq_fac]; exact dvd_mul_left d c
  have h_b_dvd_p : b ∣ p := by rw [hp_fac]; exact dvd_mul_left b a
  have h_u1o_E1o :
      Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
        (Nat.gcd (Q₂ * (t_a + 1) + P₂ * d) (Q₃ * (t_a + 1) + P₃ * d)) =
        Nat.gcd (t_a + 1) (Nat.gcd p d) := by
    apply Nat.dvd_antisymm
    · have hU : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
          (Nat.gcd (Q₂ * (t_a + 1) + P₂ * d) (Q₃ * (t_a + 1) + P₃ * d)) ∣
          Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) := Nat.gcd_dvd_left _ _
      have hE : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
          (Nat.gcd (Q₂ * (t_a + 1) + P₂ * d) (Q₃ * (t_a + 1) + P₃ * d)) ∣
          Nat.gcd (Q₂ * (t_a + 1) + P₂ * d) (Q₃ * (t_a + 1) + P₃ * d) := Nat.gcd_dvd_right _ _
      have hta1 : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
          (Nat.gcd (Q₂ * (t_a + 1) + P₂ * d) (Q₃ * (t_a + 1) + P₃ * d)) ∣ t_a + 1 :=
        dvd_trans hE (h_gcd_E1o.symm ▸ Nat.gcd_dvd_left _ _)
      have hd : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
          (Nat.gcd (Q₂ * (t_a + 1) + P₂ * d) (Q₃ * (t_a + 1) + P₃ * d)) ∣ d :=
        dvd_trans hE (h_gcd_E1o.symm ▸ Nat.gcd_dvd_right _ _)
      have hp : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
          (Nat.gcd (Q₂ * (t_a + 1) + P₂ * d) (Q₃ * (t_a + 1) + P₃ * d)) ∣ p :=
        dvd_trans hU h_u1o_dvd_p
      exact Nat.dvd_gcd hta1 (Nat.dvd_gcd hp hd)
    · have hta1 : Nat.gcd (t_a + 1) (Nat.gcd p d) ∣ t_a + 1 := Nat.gcd_dvd_left _ _
      have hp : Nat.gcd (t_a + 1) (Nat.gcd p d) ∣ p :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hd : Nat.gcd (t_a + 1) (Nat.gcd p d) ∣ d :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hq : Nat.gcd (t_a + 1) (Nat.gcd p d) ∣ q := dvd_trans hd h_d_dvd_q
      have hU : Nat.gcd (t_a + 1) (Nat.gcd p d) ∣ Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃) :=
        dvd_trans (h_u1o_wp_gcd ▸ Nat.dvd_gcd hta1 (Nat.dvd_gcd hp hq)) (Nat.gcd_dvd_left _ _)
      have hE : Nat.gcd (t_a + 1) (Nat.gcd p d) ∣
          Nat.gcd (Q₂ * (t_a + 1) + P₂ * d) (Q₃ * (t_a + 1) + P₃ * d) := by
        rw [h_gcd_E1o]; exact Nat.dvd_gcd hta1 hd
      exact Nat.dvd_gcd hU hE
  have h_w1o_F1o :
      Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
        (Nat.gcd (Q₂ * b + P₂ * (u_c + 1)) (Q₃ * b + P₃ * (u_c + 1))) =
        Nat.gcd (u_c + 1) (Nat.gcd b q) := by
    apply Nat.dvd_antisymm
    · have hW : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * (u_c + 1)) (Q₃ * b + P₃ * (u_c + 1))) ∣
          Nat.gcd (w_c * d + P₂) (s_c * d + P₃) := Nat.gcd_dvd_left _ _
      have hF : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * (u_c + 1)) (Q₃ * b + P₃ * (u_c + 1))) ∣
          Nat.gcd (Q₂ * b + P₂ * (u_c + 1)) (Q₃ * b + P₃ * (u_c + 1)) := Nat.gcd_dvd_right _ _
      have hb : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * (u_c + 1)) (Q₃ * b + P₃ * (u_c + 1))) ∣ b :=
        dvd_trans hF (h_gcd_F1o.symm ▸ Nat.gcd_dvd_left _ _)
      have huc1 : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * (u_c + 1)) (Q₃ * b + P₃ * (u_c + 1))) ∣ u_c + 1 :=
        dvd_trans hF (h_gcd_F1o.symm ▸ Nat.gcd_dvd_right _ _)
      have hq : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (Q₂ * b + P₂ * (u_c + 1)) (Q₃ * b + P₃ * (u_c + 1))) ∣ q :=
        dvd_trans hW h_w1o_dvd_q
      exact Nat.dvd_gcd huc1 (Nat.dvd_gcd hb hq)
    · have huc1 : Nat.gcd (u_c + 1) (Nat.gcd b q) ∣ u_c + 1 := Nat.gcd_dvd_left _ _
      have hb : Nat.gcd (u_c + 1) (Nat.gcd b q) ∣ b :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hq : Nat.gcd (u_c + 1) (Nat.gcd b q) ∣ q :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
      have hp : Nat.gcd (u_c + 1) (Nat.gcd b q) ∣ p := dvd_trans hb h_b_dvd_p
      have hW : Nat.gcd (u_c + 1) (Nat.gcd b q) ∣ Nat.gcd (w_c * d + P₂) (s_c * d + P₃) :=
        dvd_trans (h_w1o_wp_gcd ▸ Nat.dvd_gcd huc1 (Nat.dvd_gcd hp hq)) (Nat.gcd_dvd_left _ _)
      have hF : Nat.gcd (u_c + 1) (Nat.gcd b q) ∣
          Nat.gcd (Q₂ * b + P₂ * (u_c + 1)) (Q₃ * b + P₃ * (u_c + 1)) := by
        rw [h_gcd_F1o]; exact Nat.dvd_gcd hb huc1
      exact Nat.dvd_gcd hW hF
  have h_cop_u2o_E2o :
      Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
        (Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d)) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hU : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
        (Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d)) ∣
        Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃) := Nat.gcd_dvd_left _ _
    have hE : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
        (Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d)) ∣
        Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d) := Nat.gcd_dvd_right _ _
    have htbar : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
        (Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d)) ∣ tbar_a :=
      dvd_trans hE (h_gcd_E2o.symm ▸ Nat.gcd_dvd_left _ _)
    have hd : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
        (Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d)) ∣ d :=
      dvd_trans hE (h_gcd_E2o.symm ▸ Nat.gcd_dvd_right _ _)
    have hp : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
        (Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d)) ∣ p :=
      dvd_trans hU h_u2o_dvd_p
    have hq : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
        (Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d)) ∣ q :=
      dvd_trans hd h_d_dvd_q
    have h_wp : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
        (Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d)) ∣ Nat.gcd w_p s_p :=
      h_gcd_wp.symm ▸ Nat.dvd_gcd hp hq
    have htbar1 : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
        (Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d)) ∣ tbar_a + 1 :=
      dvd_trans (Nat.dvd_gcd hU h_wp) (h_u2o_wp_gcd.symm ▸ Nat.gcd_dvd_left _ _)
    exact (Nat.dvd_add_right htbar).mp htbar1
  have h_cop_w2o_F2o :
      Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
        (Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c)) := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hW : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
        (Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c)) ∣
        Nat.gcd (v_c * d + P₂) (z_c * d + P₃) := Nat.gcd_dvd_left _ _
    have hF : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
        (Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c)) ∣
        Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c) := Nat.gcd_dvd_right _ _
    have hb : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
        (Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c)) ∣ b :=
      dvd_trans hF (h_gcd_F2o.symm ▸ Nat.gcd_dvd_left _ _)
    have hrc : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
        (Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c)) ∣ r_c :=
      dvd_trans hF (h_gcd_F2o.symm ▸ Nat.gcd_dvd_right _ _)
    have hp : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
        (Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c)) ∣ p :=
      dvd_trans hb h_b_dvd_p
    have hq : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
        (Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c)) ∣ q :=
      dvd_trans hW h_w2o_dvd_q
    have h_wp : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
        (Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c)) ∣ Nat.gcd w_p s_p :=
      h_gcd_wp.symm ▸ Nat.dvd_gcd hp hq
    have hrc1 : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
        (Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c)) ∣ r_c + 1 :=
      dvd_trans (Nat.dvd_gcd hW h_wp) (h_w2o_wp_gcd.symm ▸ Nat.gcd_dvd_left _ _)
    exact (Nat.dvd_add_right hrc).mp hrc1
  have h_cop_u1o_b : Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) b := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hX : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) b ∣ w_a * b + Q₂ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hY : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) b ∣ s_a * b + Q₃ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hb : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) b ∣ b := Nat.gcd_dvd_right _ _
    have hQ₂ : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) b ∣ Q₂ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hb w_a)).mp hX
    have hQ₃ : Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) b ∣ Q₃ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hb s_a)).mp hY
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hQ₃ P₂)).mp
      (h_det3 ▸ dvd_mul_of_dvd_right hQ₂ P₃)
  have h_cop_u2o_b : Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) b := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hX : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) b ∣ wbar_a * b + Q₂ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hY : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) b ∣ sbar_a * b + Q₃ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hb : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) b ∣ b := Nat.gcd_dvd_right _ _
    have hQ₂ : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) b ∣ Q₂ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hb wbar_a)).mp hX
    have hQ₃ : Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) b ∣ Q₃ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hb sbar_a)).mp hY
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hQ₃ P₂)).mp
      (h_det3 ▸ dvd_mul_of_dvd_right hQ₂ P₃)
  have h_cop_w1o_d : Nat.Coprime (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) d := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hX : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) d ∣ w_c * d + P₂ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hY : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) d ∣ s_c * d + P₃ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hd : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) d ∣ d := Nat.gcd_dvd_right _ _
    have hP₂ : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) d ∣ P₂ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hd w_c)).mp hX
    have hP₃ : Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) d ∣ P₃ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hd s_c)).mp hY
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hP₂ Q₃)).mp
      (h_det3 ▸ dvd_mul_of_dvd_left hP₃ Q₂)
  have h_cop_w2o_d : Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) d := by
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hX : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) d ∣ v_c * d + P₂ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hY : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) d ∣ z_c * d + P₃ :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hd : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) d ∣ d := Nat.gcd_dvd_right _ _
    have hP₂ : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) d ∣ P₂ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hd v_c)).mp hX
    have hP₃ : Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) d ∣ P₃ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hd z_c)).mp hY
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hP₂ Q₃)).mp
      (h_det3 ▸ dvd_mul_of_dvd_left hP₃ Q₂)
  have h_cop_u1o_M :
      Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
        (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) := by
    rw [h_gcd_M]
    exact h_cop_u1o_b.coprime_dvd_right (Nat.gcd_dvd_left b d)
  have h_cop_u2o_M :
      Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
        (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) := by
    rw [h_gcd_M]
    exact h_cop_u2o_b.coprime_dvd_right (Nat.gcd_dvd_left b d)
  have h_cop_w1o_M :
      Nat.Coprime (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
        (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) := by
    rw [h_gcd_M]
    exact h_cop_w1o_d.coprime_dvd_right (Nat.gcd_dvd_right b d)
  have h_cop_w2o_M :
      Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
        (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) := by
    rw [h_gcd_M]
    exact h_cop_w2o_d.coprime_dvd_right (Nat.gcd_dvd_right b d)
  exact ⟨⟨⟨⟨⟨h_u1o_w, h_u1o_s⟩, ⟨h_u1o_wbar_w, h_u1o_wbar_s⟩⟩,
           ⟨⟨h_u2o_w, h_u2o_s⟩, ⟨h_u2o_wp_w, h_u2o_wp_s⟩⟩⟩,
          ⟨⟨⟨h_w1o_w, h_w1o_s⟩, ⟨h_w1o_vq_w, h_w1o_vq_s⟩⟩,
           ⟨⟨h_w2o_w, h_w2o_s⟩, ⟨h_w2o_wp_w, h_w2o_wp_s⟩⟩⟩⟩,
         ⟨⟨⟨h_u1o_wp_gcd, h_u1o_wbarp_gcd⟩, ⟨h_u2o_wp_gcd, h_u2o_wbarp_gcd⟩⟩,
          ⟨⟨h_w1o_wp_gcd, h_w1o_vq_gcd⟩, ⟨h_w2o_wp_gcd, h_w2o_vq_gcd⟩⟩⟩,
         ⟨⟨⟨⟨⟨h_u1o_w2o_w, h_u1o_w2o_s⟩, ⟨h_u2o_w1o_w, h_u2o_w1o_s⟩⟩,
            ⟨⟨h_u1o_w1o_w, h_u1o_w1o_s⟩, ⟨h_u2o_w2o_w, h_u2o_w2o_s⟩⟩⟩,
           ⟨h_gcd_u1o_w2o_sum, h_gcd_u2o_w1o_sum⟩⟩,
          ⟨⟨h_cross_u1o_w1o, h_cross_u2o_w2o⟩, ⟨h_cross_u1o_w2o, h_cross_u2o_w1o⟩⟩⟩,
         ⟨⟨⟨⟨h_edge_u1o_w, h_edge_u1o_s⟩, ⟨h_edge_u2o_w, h_edge_u2o_s⟩⟩,
           ⟨⟨h_edge_w1o_w, h_edge_w1o_s⟩, ⟨h_edge_w2o_w, h_edge_w2o_s⟩⟩⟩,
          ⟨⟨⟨h_u1o_E1o, h_w1o_F1o⟩, ⟨h_cop_u2o_E2o, h_cop_w2o_F2o⟩⟩,
           ⟨⟨h_cop_u1o_M, h_cop_u2o_M⟩, ⟨h_cop_w1o_M, h_cop_w2o_M⟩⟩⟩⟩⟩

/-- **Single-Shifted Cofactor Vectors Cross-Determinants and Corner GCDs (Theorem 282)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁° = (w_a * b + Q₂, s_a * b + Q₃)`, `U₂° = (wbar_a * b + Q₂, sbar_a * b + Q₃)`,
`W₁° = (w_c * d + P₂, s_c * d + P₃)`, `W₂° = (v_c * d + P₂, z_c * d + P₃)`:
1. **Universal Lattice Cross-Determinants and Convergent Cross-Determinants**:
   - `∀ u v : ℕ, (s_a * b + Q₃) * (Q₂ * u + P₂ * v) = (w_a * b + Q₂) * (Q₃ * u + P₃ * v) + p * u + (b * q_a - 1) * v`,
   - `∀ u v : ℕ, (wbar_a * b + Q₂) * (Q₃ * u + P₃ * v) = (sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + p * u + (b * (q_a + 1) + 1) * v`,
   - `∀ u v : ℕ, (s_c * d + P₃) * (Q₂ * u + P₂ * v) = (w_c * d + P₂) * (Q₃ * u + P₃ * v) + (d * p_c + 1) * u + q * v`,
   - `∀ u v : ℕ, (z_c * d + P₃) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v = (v_c * d + P₂) * (Q₃ * u + P₃ * v) + u`,
   - Exact cross-determinants with `(Q₂, Q₃)` and `(P₂, P₃)`.
2. **Opposite-Pair and Cross-Domain Cross-Determinants**:
   - `(s_a * b + Q₃) * (wbar_a * b + Q₂) = (w_a * b + Q₂) * (sbar_a * b + Q₃) + (b + 2) * p`,
   - `(s_c * d + P₃) * (v_c * d + P₂) = (w_c * d + P₂) * (z_c * d + P₃) + (d + 2) * q`,
   - `(s_a * b + Q₃) * (w_c * d + P₂) + p * q = (w_a * b + Q₂) * (s_c * d + P₃) + (b * q_a - 1) * (d * p_c + 1)`,
   - `(wbar_a * b + Q₂) * (s_c * d + P₃) + p * q = (sbar_a * b + Q₃) * (w_c * d + P₂) + (b * (q_a + 1) + 1) * (d * p_c + 1)`,
   - `(w_a * b + Q₂) * (z_c * d + P₃) + p * q + (b * q_a - 1) = (s_a * b + Q₃) * (v_c * d + P₂) + (b * q_a - 1) * d * k_c`,
   - `(sbar_a * b + Q₃) * (v_c * d + P₂) + p * q + (b * (q_a + 1) + 1) = (wbar_a * b + Q₂) * (z_c * d + P₃) + (b * (q_a + 1) + 1) * d * k_c`.
3. **Exact Single-Vector Shifted-Remainder GCD Laws**:
   - `gcd(gcd(U₁°), t_a + 1) = gcd(t_a + 1, gcd(p, q))` and `gcd(gcd(U₁°), t_a + 2) = gcd(t_a + 2, gcd(p, q + 1))`,
   - `gcd(gcd(U₂°), tbar_a + 1) = gcd(tbar_a + 1, gcd(p, q))` and `gcd(gcd(U₂°), tbar_a) = gcd(tbar_a, gcd(p, q + 1))`,
   - `gcd(gcd(W₁°), u_c + 1) = gcd(u_c + 1, gcd(p, q))` and `gcd(gcd(W₁°), u_c + 2) = gcd(u_c + 2, gcd(p - 1, q))`,
   - `gcd(gcd(W₂°), r_c + 1) = gcd(r_c + 1, gcd(p, q))` and `gcd(gcd(W₂°), r_c) = gcd(r_c, gcd(p - 1, q))`.
4. **Exact Joint GCDs with Shifted Corners `R₁', R₂', V₁', V₂'`**:
   - `gcd(gcd(U₁°), gcd(R₁')) = gcd(gcd(t_a + 1, u_c + 1), gcd(p, q)) = gcd(gcd(W₁°), gcd(R₁'))`,
   - `gcd(gcd(U₂°), gcd(R₂')) = gcd(gcd(tbar_a, r_c), gcd(p, q + 1))`, `gcd(gcd(W₂°), gcd(R₂')) = gcd(gcd(tbar_a, r_c), gcd(p - 1, q))`, and `Coprime(gcd(gcd(U₂°), gcd(R₂')), gcd(gcd(W₂°), gcd(R₂')))`,
   - `gcd(gcd(U₁°), gcd(V₁')) = gcd(gcd(t_a + 1, r_c), gcd(p, q))` and `gcd(gcd(W₂°), gcd(V₁')) = gcd(gcd(t_a + 1, r_c), gcd(p - 1, q))`,
   - `gcd(gcd(U₂°), gcd(V₂')) = gcd(gcd(tbar_a, u_c + 1), gcd(p, q + 1))` and `gcd(gcd(W₁°), gcd(V₂')) = gcd(gcd(tbar_a, u_c + 1), gcd(p, q))`. -/
theorem single_shifted_cofactor_vectors_cross_determinants_and_corner_gcds_of_lt_Q₃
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
    -- 1. Universal lattice cross-determinants and convergent cross-determinants
    ((((∀ u v : ℕ,
          (s_a * b + Q₃) * (Q₂ * u + P₂ * v) =
            (w_a * b + Q₂) * (Q₃ * u + P₃ * v) + p * u + (b * q_a - 1) * v) ∧
       (∀ u v : ℕ,
          (wbar_a * b + Q₂) * (Q₃ * u + P₃ * v) =
            (sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + p * u + (b * (q_a + 1) + 1) * v)) ∧
      ((∀ u v : ℕ,
          (s_c * d + P₃) * (Q₂ * u + P₂ * v) =
            (w_c * d + P₂) * (Q₃ * u + P₃ * v) + (d * p_c + 1) * u + q * v) ∧
       (∀ u v : ℕ,
          (z_c * d + P₃) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v =
            (v_c * d + P₂) * (Q₃ * u + P₃ * v) + u))) ∧
     ((((s_a * b + Q₃) * Q₂ = (w_a * b + Q₂) * Q₃ + p ∧
        (s_a * b + Q₃) * P₂ = (w_a * b + Q₂) * P₃ + (b * q_a - 1)) ∧
       ((wbar_a * b + Q₂) * Q₃ = (sbar_a * b + Q₃) * Q₂ + p ∧
        (wbar_a * b + Q₂) * P₃ = (sbar_a * b + Q₃) * P₂ + (b * (q_a + 1) + 1))) ∧
      (((s_c * d + P₃) * Q₂ = (w_c * d + P₂) * Q₃ + (d * p_c + 1) ∧
        (s_c * d + P₃) * P₂ = (w_c * d + P₂) * P₃ + q) ∧
       ((z_c * d + P₃) * Q₂ + d * k_c = (v_c * d + P₂) * Q₃ + 1 ∧
        (v_c * d + P₂) * P₃ = (z_c * d + P₃) * P₂ + q)))) ∧
    -- 2. Opposite-pair and cross-domain cross-determinants
    ((((s_a * b + Q₃) * (wbar_a * b + Q₂) = (w_a * b + Q₂) * (sbar_a * b + Q₃) + (b + 2) * p ∧
       (s_c * d + P₃) * (v_c * d + P₂) = (w_c * d + P₂) * (z_c * d + P₃) + (d + 2) * q) ∧
      ((s_a * b + Q₃) * (w_c * d + P₂) + p * q =
         (w_a * b + Q₂) * (s_c * d + P₃) + (b * q_a - 1) * (d * p_c + 1) ∧
       (wbar_a * b + Q₂) * (s_c * d + P₃) + p * q =
         (sbar_a * b + Q₃) * (w_c * d + P₂) + (b * (q_a + 1) + 1) * (d * p_c + 1))) ∧
     ((w_a * b + Q₂) * (z_c * d + P₃) + p * q + (b * q_a - 1) =
        (s_a * b + Q₃) * (v_c * d + P₂) + (b * q_a - 1) * d * k_c ∧
      (sbar_a * b + Q₃) * (v_c * d + P₂) + p * q + (b * (q_a + 1) + 1) =
        (wbar_a * b + Q₂) * (z_c * d + P₃) + (b * (q_a + 1) + 1) * d * k_c)) ∧
    -- 3. Exact single-vector shifted-remainder GCD laws
    (((Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (t_a + 1) =
         Nat.gcd (t_a + 1) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (t_a + 2) =
         Nat.gcd (t_a + 2) (Nat.gcd p (q + 1))) ∧
      (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (tbar_a + 1) =
         Nat.gcd (tbar_a + 1) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) tbar_a =
         Nat.gcd tbar_a (Nat.gcd p (q + 1)))) ∧
     ((Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (u_c + 1) =
         Nat.gcd (u_c + 1) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (u_c + 2) =
         Nat.gcd (u_c + 2) (Nat.gcd (p - 1) q)) ∧
      (Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) (r_c + 1) =
         Nat.gcd (r_c + 1) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) r_c =
         Nat.gcd r_c (Nat.gcd (p - 1) q)))) ∧
    -- 4. Exact joint GCDs with shifted corners R₁', R₂', V₁', V₂'
    (((Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
         (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1))) =
         Nat.gcd (Nat.gcd (t_a + 1) (u_c + 1)) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
         (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1))) =
         Nat.gcd (Nat.gcd (t_a + 1) (u_c + 1)) (Nat.gcd p q)) ∧
      (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
         (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c)) =
         Nat.gcd (Nat.gcd tbar_a r_c) (Nat.gcd p (q + 1)) ∧
       Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
         (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c)) =
         Nat.gcd (Nat.gcd tbar_a r_c) (Nat.gcd (p - 1) q) ∧
       Nat.Coprime
         (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
           (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c)))
         (Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
           (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c))))) ∧
     ((Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
         (Nat.gcd (Q₂ * (t_a + 1) + P₂ * r_c) (Q₃ * (t_a + 1) + P₃ * r_c)) =
         Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
         (Nat.gcd (Q₂ * (t_a + 1) + P₂ * r_c) (Q₃ * (t_a + 1) + P₃ * r_c)) =
         Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd (p - 1) q)) ∧
      (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
         (Nat.gcd (Q₂ * tbar_a + P₂ * (u_c + 1)) (Q₃ * tbar_a + P₃ * (u_c + 1))) =
         Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd p (q + 1)) ∧
       Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
         (Nat.gcd (Q₂ * tbar_a + P₂ * (u_c + 1)) (Q₃ * tbar_a + P₃ * (u_c + 1))) =
         Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd p q)))) := by
  intro q q_a w_a s_a wbar_a sbar_a t_a tbar_a k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  let w_p := (P₂ * p) % Q₂
  let s_p := (P₃ * p) % Q₃
  let wbar_p := Q₂ - w_p
  let sbar_p := Q₃ - s_p
  let v_q := (Q₂ * q) % P₂
  let z_q := (Q₃ * q) % P₃
  have h_280 := single_shifted_cofactor_vectors_unimodular_inversion_and_inter_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_inv_u1o_w : (w_a * b + Q₂) + (b * q_a - 1) * Q₂ = p * P₂ := h_280.1.1.1.1
  have h_inv_u1o_s : (s_a * b + Q₃) + (b * q_a - 1) * Q₃ = p * P₃ := h_280.1.1.1.2
  have h_inv_u2o_w : (wbar_a * b + Q₂) + p * P₂ = (b * (q_a + 1) + 1) * Q₂ := h_280.1.1.2.1
  have h_inv_u2o_s : (sbar_a * b + Q₃) + p * P₃ = (b * (q_a + 1) + 1) * Q₃ := h_280.1.1.2.2
  have h_inv_w1o_w : (w_c * d + P₂) + q * Q₂ = (d * p_c + 1) * P₂ := h_280.1.2.1.1
  have h_inv_w1o_s : (s_c * d + P₃) + q * Q₃ = (d * p_c + 1) * P₃ := h_280.1.2.1.2
  have h_inv_w2o_w : (v_c * d + P₂) + d * k_c * P₂ = q * Q₂ + P₂ := h_280.1.2.2.1
  have h_inv_w2o_s : (z_c * d + P₃) + d * k_c * P₃ = q * Q₃ + P₃ := h_280.1.2.2.2
  have h_sum_u1o_u2o_w : (w_a * b + Q₂) + (wbar_a * b + Q₂) = (b + 2) * Q₂ := h_280.2.2.1.1.1.1.1
  have h_sum_u1o_u2o_s : (s_a * b + Q₃) + (sbar_a * b + Q₃) = (b + 2) * Q₃ := h_280.2.2.1.1.1.1.2
  have h_sum_w1o_w2o_w : (w_c * d + P₂) + (v_c * d + P₂) = (d + 2) * P₂ := h_280.2.2.1.1.1.2.1
  have h_sum_w1o_w2o_s : (s_c * d + P₃) + (z_c * d + P₃) = (d + 2) * P₃ := h_280.2.2.1.1.1.2.2
  clear h_280
  have h_281 := single_shifted_cofactor_vectors_global_remainder_gcds_and_corner_edge_relations_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_u1o_w : w_a * b + Q₂ = Q₂ * (t_a + 1) + w_p := h_281.1.1.1.1.1
  have h_u1o_s : s_a * b + Q₃ = Q₃ * (t_a + 1) + s_p := h_281.1.1.1.1.2
  have h_u1o_wbar_w : (w_a * b + Q₂) + wbar_p = (t_a + 2) * Q₂ := h_281.1.1.1.2.1
  have h_u1o_wbar_s : (s_a * b + Q₃) + sbar_p = (t_a + 2) * Q₃ := h_281.1.1.1.2.2
  have h_u2o_w : wbar_a * b + Q₂ = Q₂ * tbar_a + wbar_p := h_281.1.1.2.1.1
  have h_u2o_s : sbar_a * b + Q₃ = Q₃ * tbar_a + sbar_p := h_281.1.1.2.1.2
  have h_u2o_wp_w : (wbar_a * b + Q₂) + w_p = (tbar_a + 1) * Q₂ := h_281.1.1.2.2.1
  have h_u2o_wp_s : (sbar_a * b + Q₃) + s_p = (tbar_a + 1) * Q₃ := h_281.1.1.2.2.2
  have h_w1o_w : w_c * d + P₂ = P₂ * (u_c + 1) + w_p := h_281.1.2.1.1.1
  have h_w1o_s : s_c * d + P₃ = P₃ * (u_c + 1) + s_p := h_281.1.2.1.1.2
  have h_w1o_vq_w : (w_c * d + P₂) + v_q = (u_c + 2) * P₂ := h_281.1.2.1.2.1
  have h_w1o_vq_s : (s_c * d + P₃) + z_q = (u_c + 2) * P₃ := h_281.1.2.1.2.2
  have h_w2o_w : v_c * d + P₂ = P₂ * r_c + v_q := h_281.1.2.2.1.1
  have h_w2o_s : z_c * d + P₃ = P₃ * r_c + z_q := h_281.1.2.2.1.2
  have h_w2o_wp_w : (v_c * d + P₂) + w_p = (r_c + 1) * P₂ := h_281.1.2.2.2.1
  have h_w2o_wp_s : (z_c * d + P₃) + s_p = (r_c + 1) * P₃ := h_281.1.2.2.2.2
  have h_u1o_wp_gcd :
      Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd w_p s_p) =
        Nat.gcd (t_a + 1) (Nat.gcd p q) := h_281.2.1.1.1.1
  have h_u1o_wbarp_gcd :
      Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (Nat.gcd wbar_p sbar_p) =
        Nat.gcd (t_a + 2) (Nat.gcd p (q + 1)) := h_281.2.1.1.1.2
  have h_u2o_wp_gcd :
      Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd w_p s_p) =
        Nat.gcd (tbar_a + 1) (Nat.gcd p q) := h_281.2.1.1.2.1
  have h_u2o_wbarp_gcd :
      Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (Nat.gcd wbar_p sbar_p) =
        Nat.gcd tbar_a (Nat.gcd p (q + 1)) := h_281.2.1.1.2.2
  have h_w1o_wp_gcd :
      Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (Nat.gcd w_p s_p) =
        Nat.gcd (u_c + 1) (Nat.gcd p q) := h_281.2.1.2.1.1
  have h_w1o_vq_gcd :
      Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (Nat.gcd v_q z_q) =
        Nat.gcd (u_c + 2) (Nat.gcd (p - 1) q) := h_281.2.1.2.1.2
  have h_w2o_wp_gcd :
      Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) (Nat.gcd w_p s_p) =
        Nat.gcd (r_c + 1) (Nat.gcd p q) := h_281.2.1.2.2.1
  have h_w2o_vq_gcd :
      Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) (Nat.gcd v_q z_q) =
        Nat.gcd r_c (Nat.gcd (p - 1) q) := h_281.2.1.2.2.2
  clear h_281
  -- 1. Universal lattice cross-determinants and convergent cross-determinants
  have h_lat_u1o : ∀ u v : ℕ,
      (s_a * b + Q₃) * (Q₂ * u + P₂ * v) =
        (w_a * b + Q₂) * (Q₃ * u + P₃ * v) + p * u + (b * q_a - 1) * v := by
    intro u v
    apply Nat.add_right_cancel (m := (b * q_a - 1) * Q₃ * (Q₂ * u + P₂ * v))
    calc (s_a * b + Q₃) * (Q₂ * u + P₂ * v) + (b * q_a - 1) * Q₃ * (Q₂ * u + P₂ * v)
        = ((s_a * b + Q₃) + (b * q_a - 1) * Q₃) * (Q₂ * u + P₂ * v) := by ring
      _ = (p * P₃) * (Q₂ * u + P₂ * v) := by rw [h_inv_u1o_s]
      _ = p * (P₃ * Q₂) * u + (p * P₂) * P₃ * v := by ring
      _ = p * (Q₃ * P₂ + 1) * u + ((w_a * b + Q₂) + (b * q_a - 1) * Q₂) * P₃ * v := by
          rw [h_det3, ← h_inv_u1o_w]
      _ = (p * P₂) * Q₃ * u + p * u + (w_a * b + Q₂) * P₃ * v +
          (b * q_a - 1) * (P₃ * Q₂) * v := by ring
      _ = ((w_a * b + Q₂) + (b * q_a - 1) * Q₂) * Q₃ * u + p * u + (w_a * b + Q₂) * P₃ * v +
          (b * q_a - 1) * (Q₃ * P₂ + 1) * v := by rw [← h_inv_u1o_w, h_det3]
      _ = ((w_a * b + Q₂) * (Q₃ * u + P₃ * v) + p * u + (b * q_a - 1) * v) +
          (b * q_a - 1) * Q₃ * (Q₂ * u + P₂ * v) := by ring
  have h_lat_u2o : ∀ u v : ℕ,
      (wbar_a * b + Q₂) * (Q₃ * u + P₃ * v) =
        (sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + p * u + (b * (q_a + 1) + 1) * v := by
    intro u v
    apply Nat.add_right_cancel (m := p * P₂ * (Q₃ * u + P₃ * v))
    calc (wbar_a * b + Q₂) * (Q₃ * u + P₃ * v) + p * P₂ * (Q₃ * u + P₃ * v)
        = ((wbar_a * b + Q₂) + p * P₂) * (Q₃ * u + P₃ * v) := by ring
      _ = ((b * (q_a + 1) + 1) * Q₂) * (Q₃ * u + P₃ * v) := by rw [h_inv_u2o_w]
      _ = ((b * (q_a + 1) + 1) * Q₃) * Q₂ * u +
          (b * (q_a + 1) + 1) * (P₃ * Q₂) * v := by ring
      _ = ((sbar_a * b + Q₃) + p * P₃) * Q₂ * u +
          (b * (q_a + 1) + 1) * (Q₃ * P₂ + 1) * v := by rw [← h_inv_u2o_s, h_det3]
      _ = (sbar_a * b + Q₃) * Q₂ * u + p * (P₃ * Q₂) * u +
          ((b * (q_a + 1) + 1) * Q₃) * P₂ * v + (b * (q_a + 1) + 1) * v := by ring
      _ = (sbar_a * b + Q₃) * Q₂ * u + p * (Q₃ * P₂ + 1) * u +
          ((sbar_a * b + Q₃) + p * P₃) * P₂ * v + (b * (q_a + 1) + 1) * v := by
          rw [h_det3, ← h_inv_u2o_s]
      _ = ((sbar_a * b + Q₃) * (Q₂ * u + P₂ * v) + p * u + (b * (q_a + 1) + 1) * v) +
          p * P₂ * (Q₃ * u + P₃ * v) := by ring
  have h_lat_w1o : ∀ u v : ℕ,
      (s_c * d + P₃) * (Q₂ * u + P₂ * v) =
        (w_c * d + P₂) * (Q₃ * u + P₃ * v) + (d * p_c + 1) * u + q * v := by
    intro u v
    apply Nat.add_right_cancel (m := q * Q₃ * (Q₂ * u + P₂ * v))
    calc (s_c * d + P₃) * (Q₂ * u + P₂ * v) + q * Q₃ * (Q₂ * u + P₂ * v)
        = ((s_c * d + P₃) + q * Q₃) * (Q₂ * u + P₂ * v) := by ring
      _ = ((d * p_c + 1) * P₃) * (Q₂ * u + P₂ * v) := by rw [h_inv_w1o_s]
      _ = (d * p_c + 1) * (P₃ * Q₂) * u + ((d * p_c + 1) * P₂) * P₃ * v := by ring
      _ = (d * p_c + 1) * (Q₃ * P₂ + 1) * u + ((w_c * d + P₂) + q * Q₂) * P₃ * v := by
          rw [h_det3, ← h_inv_w1o_w]
      _ = ((d * p_c + 1) * P₂) * Q₃ * u + (d * p_c + 1) * u +
          (w_c * d + P₂) * P₃ * v + q * (P₃ * Q₂) * v := by ring
      _ = ((w_c * d + P₂) + q * Q₂) * Q₃ * u + (d * p_c + 1) * u +
          (w_c * d + P₂) * P₃ * v + q * (Q₃ * P₂ + 1) * v := by rw [← h_inv_w1o_w, h_det3]
      _ = ((w_c * d + P₂) * (Q₃ * u + P₃ * v) + (d * p_c + 1) * u + q * v) +
          q * Q₃ * (Q₂ * u + P₂ * v) := by ring
  have h_det_w2o_Q : (z_c * d + P₃) * Q₂ + d * k_c = (v_c * d + P₂) * Q₃ + 1 := by
    apply Nat.add_right_cancel (m := d * k_c * P₂ * Q₃)
    calc ((z_c * d + P₃) * Q₂ + d * k_c) + d * k_c * P₂ * Q₃
        = (z_c * d + P₃) * Q₂ + d * k_c * (Q₃ * P₂ + 1) := by ring
      _ = (z_c * d + P₃) * Q₂ + d * k_c * (P₃ * Q₂) := by rw [← h_det3]
      _ = ((z_c * d + P₃) + d * k_c * P₃) * Q₂ := by ring
      _ = (q * Q₃ + P₃) * Q₂ := by rw [h_inv_w2o_s]
      _ = q * Q₂ * Q₃ + P₃ * Q₂ := by ring
      _ = q * Q₂ * Q₃ + (Q₃ * P₂ + 1) := by rw [h_det3]
      _ = (q * Q₂ + P₂) * Q₃ + 1 := by ring
      _ = ((v_c * d + P₂) + d * k_c * P₂) * Q₃ + 1 := by rw [← h_inv_w2o_w]
      _ = ((v_c * d + P₂) * Q₃ + 1) + d * k_c * P₂ * Q₃ := by ring
  have h_det_w2o_P : (v_c * d + P₂) * P₃ = (z_c * d + P₃) * P₂ + q := by
    apply Nat.add_right_cancel (m := d * k_c * P₂ * P₃)
    calc (v_c * d + P₂) * P₃ + d * k_c * P₂ * P₃
        = ((v_c * d + P₂) + d * k_c * P₂) * P₃ := by ring
      _ = (q * Q₂ + P₂) * P₃ := by rw [h_inv_w2o_w]
      _ = q * (P₃ * Q₂) + P₂ * P₃ := by ring
      _ = q * (Q₃ * P₂ + 1) + P₂ * P₃ := by rw [h_det3]
      _ = (q * Q₃ + P₃) * P₂ + q := by ring
      _ = ((z_c * d + P₃) + d * k_c * P₃) * P₂ + q := by rw [← h_inv_w2o_s]
      _ = ((z_c * d + P₃) * P₂ + q) + d * k_c * P₂ * P₃ := by ring
  have h_lat_w2o : ∀ u v : ℕ,
      (z_c * d + P₃) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v =
        (v_c * d + P₂) * (Q₃ * u + P₃ * v) + u := by
    intro u v
    calc (z_c * d + P₃) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v
        = ((z_c * d + P₃) * Q₂ + d * k_c) * u + ((z_c * d + P₃) * P₂ + q) * v := by ring
      _ = ((v_c * d + P₂) * Q₃ + 1) * u + ((v_c * d + P₂) * P₃) * v := by
          rw [h_det_w2o_Q, ← h_det_w2o_P]
      _ = (v_c * d + P₂) * (Q₃ * u + P₃ * v) + u := by ring
  have h_det_u1o_Q : (s_a * b + Q₃) * Q₂ = (w_a * b + Q₂) * Q₃ + p := by
    have h := h_lat_u1o 1 0; ring_nf at h ⊢; exact h
  have h_det_u1o_P : (s_a * b + Q₃) * P₂ = (w_a * b + Q₂) * P₃ + (b * q_a - 1) := by
    have h := h_lat_u1o 0 1; ring_nf at h ⊢; exact h
  have h_det_u2o_Q : (wbar_a * b + Q₂) * Q₃ = (sbar_a * b + Q₃) * Q₂ + p := by
    have h := h_lat_u2o 1 0; ring_nf at h ⊢; exact h
  have h_det_u2o_P : (wbar_a * b + Q₂) * P₃ = (sbar_a * b + Q₃) * P₂ + (b * (q_a + 1) + 1) := by
    have h := h_lat_u2o 0 1; ring_nf at h ⊢; exact h
  have h_det_w1o_Q : (s_c * d + P₃) * Q₂ = (w_c * d + P₂) * Q₃ + (d * p_c + 1) := by
    have h := h_lat_w1o 1 0; ring_nf at h ⊢; exact h
  have h_det_w1o_P : (s_c * d + P₃) * P₂ = (w_c * d + P₂) * P₃ + q := by
    have h := h_lat_w1o 0 1; ring_nf at h ⊢; exact h
  -- 2. Opposite-pair and cross-domain cross-determinants
  have h_opp_det_u :
      (s_a * b + Q₃) * (wbar_a * b + Q₂) =
        (w_a * b + Q₂) * (sbar_a * b + Q₃) + (b + 2) * p := by
    apply Nat.add_right_cancel (m := (w_a * b + Q₂) * (s_a * b + Q₃))
    calc (s_a * b + Q₃) * (wbar_a * b + Q₂) + (w_a * b + Q₂) * (s_a * b + Q₃)
        = (s_a * b + Q₃) * ((w_a * b + Q₂) + (wbar_a * b + Q₂)) := by ring
      _ = (s_a * b + Q₃) * ((b + 2) * Q₂) := by rw [h_sum_u1o_u2o_w]
      _ = (b + 2) * ((s_a * b + Q₃) * Q₂) := by ring
      _ = (b + 2) * ((w_a * b + Q₂) * Q₃ + p) := by rw [h_det_u1o_Q]
      _ = (w_a * b + Q₂) * ((b + 2) * Q₃) + (b + 2) * p := by ring
      _ = (w_a * b + Q₂) * ((s_a * b + Q₃) + (sbar_a * b + Q₃)) + (b + 2) * p := by
          rw [← h_sum_u1o_u2o_s]
      _ = ((w_a * b + Q₂) * (sbar_a * b + Q₃) + (b + 2) * p) +
          (w_a * b + Q₂) * (s_a * b + Q₃) := by ring
  have h_opp_det_w :
      (s_c * d + P₃) * (v_c * d + P₂) =
        (w_c * d + P₂) * (z_c * d + P₃) + (d + 2) * q := by
    apply Nat.add_right_cancel (m := (w_c * d + P₂) * (s_c * d + P₃))
    calc (s_c * d + P₃) * (v_c * d + P₂) + (w_c * d + P₂) * (s_c * d + P₃)
        = (s_c * d + P₃) * ((w_c * d + P₂) + (v_c * d + P₂)) := by ring
      _ = (s_c * d + P₃) * ((d + 2) * P₂) := by rw [h_sum_w1o_w2o_w]
      _ = (d + 2) * ((s_c * d + P₃) * P₂) := by ring
      _ = (d + 2) * ((w_c * d + P₂) * P₃ + q) := by rw [h_det_w1o_P]
      _ = (w_c * d + P₂) * ((d + 2) * P₃) + (d + 2) * q := by ring
      _ = (w_c * d + P₂) * ((s_c * d + P₃) + (z_c * d + P₃)) + (d + 2) * q := by
          rw [← h_sum_w1o_w2o_s]
      _ = ((w_c * d + P₂) * (z_c * d + P₃) + (d + 2) * q) +
          (w_c * d + P₂) * (s_c * d + P₃) := by ring
  have h_cd_u1o_w1o :
      (s_a * b + Q₃) * (w_c * d + P₂) + p * q =
        (w_a * b + Q₂) * (s_c * d + P₃) + (b * q_a - 1) * (d * p_c + 1) := by
    apply Nat.add_right_cancel (m := (w_a * b + Q₂) * q * Q₃)
    calc ((s_a * b + Q₃) * (w_c * d + P₂) + p * q) + (w_a * b + Q₂) * q * Q₃
        = (s_a * b + Q₃) * (w_c * d + P₂) + ((w_a * b + Q₂) * Q₃ + p) * q := by ring
      _ = (s_a * b + Q₃) * (w_c * d + P₂) + ((s_a * b + Q₃) * Q₂) * q := by rw [← h_det_u1o_Q]
      _ = (s_a * b + Q₃) * ((w_c * d + P₂) + q * Q₂) := by ring
      _ = (s_a * b + Q₃) * ((d * p_c + 1) * P₂) := by rw [h_inv_w1o_w]
      _ = ((s_a * b + Q₃) * P₂) * (d * p_c + 1) := by ring
      _ = ((w_a * b + Q₂) * P₃ + (b * q_a - 1)) * (d * p_c + 1) := by rw [h_det_u1o_P]
      _ = (w_a * b + Q₂) * ((d * p_c + 1) * P₃) + (b * q_a - 1) * (d * p_c + 1) := by ring
      _ = (w_a * b + Q₂) * ((s_c * d + P₃) + q * Q₃) + (b * q_a - 1) * (d * p_c + 1) := by
          rw [← h_inv_w1o_s]
      _ = ((w_a * b + Q₂) * (s_c * d + P₃) + (b * q_a - 1) * (d * p_c + 1)) +
          (w_a * b + Q₂) * q * Q₃ := by ring
  have h_cd_u2o_w1o :
      (wbar_a * b + Q₂) * (s_c * d + P₃) + p * q =
        (sbar_a * b + Q₃) * (w_c * d + P₂) + (b * (q_a + 1) + 1) * (d * p_c + 1) := by
    apply Nat.add_right_cancel (m := (sbar_a * b + Q₃) * q * Q₂)
    calc ((wbar_a * b + Q₂) * (s_c * d + P₃) + p * q) + (sbar_a * b + Q₃) * q * Q₂
        = (wbar_a * b + Q₂) * (s_c * d + P₃) + ((sbar_a * b + Q₃) * Q₂ + p) * q := by ring
      _ = (wbar_a * b + Q₂) * (s_c * d + P₃) + ((wbar_a * b + Q₂) * Q₃) * q := by
          rw [← h_det_u2o_Q]
      _ = (wbar_a * b + Q₂) * ((s_c * d + P₃) + q * Q₃) := by ring
      _ = (wbar_a * b + Q₂) * ((d * p_c + 1) * P₃) := by rw [h_inv_w1o_s]
      _ = ((wbar_a * b + Q₂) * P₃) * (d * p_c + 1) := by ring
      _ = ((sbar_a * b + Q₃) * P₂ + (b * (q_a + 1) + 1)) * (d * p_c + 1) := by rw [h_det_u2o_P]
      _ = (sbar_a * b + Q₃) * ((d * p_c + 1) * P₂) + (b * (q_a + 1) + 1) * (d * p_c + 1) := by ring
      _ = (sbar_a * b + Q₃) * ((w_c * d + P₂) + q * Q₂) +
          (b * (q_a + 1) + 1) * (d * p_c + 1) := by rw [← h_inv_w1o_w]
      _ = ((sbar_a * b + Q₃) * (w_c * d + P₂) + (b * (q_a + 1) + 1) * (d * p_c + 1)) +
          (sbar_a * b + Q₃) * q * Q₂ := by ring
  have h_cd_u1o_w2o :
      (w_a * b + Q₂) * (z_c * d + P₃) + p * q + (b * q_a - 1) =
        (s_a * b + Q₃) * (v_c * d + P₂) + (b * q_a - 1) * d * k_c := by
    apply Nat.add_right_cancel (m := (w_a * b + Q₂) * d * k_c * P₃)
    calc ((w_a * b + Q₂) * (z_c * d + P₃) + p * q + (b * q_a - 1)) +
          (w_a * b + Q₂) * d * k_c * P₃
        = (w_a * b + Q₂) * ((z_c * d + P₃) + d * k_c * P₃) + p * q + (b * q_a - 1) := by ring
      _ = (w_a * b + Q₂) * (q * Q₃ + P₃) + p * q + (b * q_a - 1) := by rw [h_inv_w2o_s]
      _ = ((w_a * b + Q₂) * Q₃ + p) * q + ((w_a * b + Q₂) * P₃ + (b * q_a - 1)) := by ring
      _ = ((s_a * b + Q₃) * Q₂) * q + (s_a * b + Q₃) * P₂ := by rw [← h_det_u1o_Q, ← h_det_u1o_P]
      _ = (s_a * b + Q₃) * (q * Q₂ + P₂) := by ring
      _ = (s_a * b + Q₃) * ((v_c * d + P₂) + d * k_c * P₂) := by rw [← h_inv_w2o_w]
      _ = (s_a * b + Q₃) * (v_c * d + P₂) + ((s_a * b + Q₃) * P₂) * d * k_c := by ring
      _ = (s_a * b + Q₃) * (v_c * d + P₂) +
          ((w_a * b + Q₂) * P₃ + (b * q_a - 1)) * d * k_c := by rw [h_det_u1o_P]
      _ = ((s_a * b + Q₃) * (v_c * d + P₂) + (b * q_a - 1) * d * k_c) +
          (w_a * b + Q₂) * d * k_c * P₃ := by ring
  have h_cd_u2o_w2o :
      (sbar_a * b + Q₃) * (v_c * d + P₂) + p * q + (b * (q_a + 1) + 1) =
        (wbar_a * b + Q₂) * (z_c * d + P₃) + (b * (q_a + 1) + 1) * d * k_c := by
    apply Nat.add_right_cancel (m := (sbar_a * b + Q₃) * d * k_c * P₂)
    calc ((sbar_a * b + Q₃) * (v_c * d + P₂) + p * q + (b * (q_a + 1) + 1)) +
          (sbar_a * b + Q₃) * d * k_c * P₂
        = (sbar_a * b + Q₃) * ((v_c * d + P₂) + d * k_c * P₂) + p * q +
          (b * (q_a + 1) + 1) := by ring
      _ = (sbar_a * b + Q₃) * (q * Q₂ + P₂) + p * q + (b * (q_a + 1) + 1) := by rw [h_inv_w2o_w]
      _ = ((sbar_a * b + Q₃) * Q₂ + p) * q +
          ((sbar_a * b + Q₃) * P₂ + (b * (q_a + 1) + 1)) := by ring
      _ = ((wbar_a * b + Q₂) * Q₃) * q + (wbar_a * b + Q₂) * P₃ := by
          rw [← h_det_u2o_Q, ← h_det_u2o_P]
      _ = (wbar_a * b + Q₂) * (q * Q₃ + P₃) := by ring
      _ = (wbar_a * b + Q₂) * ((z_c * d + P₃) + d * k_c * P₃) := by rw [← h_inv_w2o_s]
      _ = (wbar_a * b + Q₂) * (z_c * d + P₃) +
          ((wbar_a * b + Q₂) * P₃) * d * k_c := by ring
      _ = (wbar_a * b + Q₂) * (z_c * d + P₃) +
          ((sbar_a * b + Q₃) * P₂ + (b * (q_a + 1) + 1)) * d * k_c := by rw [h_det_u2o_P]
      _ = ((wbar_a * b + Q₂) * (z_c * d + P₃) + (b * (q_a + 1) + 1) * d * k_c) +
          (sbar_a * b + Q₃) * d * k_c * P₂ := by ring
  -- 3. Exact single-vector shifted-remainder GCD laws
  have h_sg_pos : ∀ X Y B₂ B₃ R W S K : ℕ,
      X = B₂ * R + W → Y = B₃ * R + S →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd W S) = Nat.gcd R K →
      Nat.gcd (Nat.gcd X Y) R = Nat.gcd R K := by
    intro X Y B₂ B₃ R W S K hX hY hGK
    apply Nat.dvd_antisymm
    · have hX_dvd : Nat.gcd (Nat.gcd X Y) R ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) R ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hR_dvd : Nat.gcd (Nat.gcd X Y) R ∣ R := Nat.gcd_dvd_right _ _
      have hW : Nat.gcd (Nat.gcd X Y) R ∣ W :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hR_dvd B₂)).mp (hX ▸ hX_dvd)
      have hS : Nat.gcd (Nat.gcd X Y) R ∣ S :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hR_dvd B₃)).mp (hY ▸ hY_dvd)
      exact hGK ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd hW hS)
    · have hR : Nat.gcd R K ∣ R := Nat.gcd_dvd_left R K
      have hXY : Nat.gcd R K ∣ Nat.gcd X Y :=
        hGK ▸ Nat.gcd_dvd_left (Nat.gcd X Y) (Nat.gcd W S)
      exact Nat.dvd_gcd hXY hR
  have h_sg_sum : ∀ X Y B₂ B₃ R W S K : ℕ,
      X + W = R * B₂ → Y + S = R * B₃ →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd W S) = Nat.gcd R K →
      Nat.gcd (Nat.gcd X Y) R = Nat.gcd R K := by
    intro X Y B₂ B₃ R W S K hX hY hGK
    apply Nat.dvd_antisymm
    · have hX_dvd : Nat.gcd (Nat.gcd X Y) R ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) R ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hR_dvd : Nat.gcd (Nat.gcd X Y) R ∣ R := Nat.gcd_dvd_right _ _
      have hW : Nat.gcd (Nat.gcd X Y) R ∣ W :=
        (Nat.dvd_add_right hX_dvd).mp (hX.symm ▸ dvd_mul_of_dvd_left hR_dvd B₂)
      have hS : Nat.gcd (Nat.gcd X Y) R ∣ S :=
        (Nat.dvd_add_right hY_dvd).mp (hY.symm ▸ dvd_mul_of_dvd_left hR_dvd B₃)
      exact hGK ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd hW hS)
    · have hR : Nat.gcd R K ∣ R := Nat.gcd_dvd_left R K
      have hXY : Nat.gcd R K ∣ Nat.gcd X Y :=
        hGK ▸ Nat.gcd_dvd_left (Nat.gcd X Y) (Nat.gcd W S)
      exact Nat.dvd_gcd hXY hR
  have h_sg_u1o_ta1 :
      Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (t_a + 1) =
        Nat.gcd (t_a + 1) (Nat.gcd p q) :=
    h_sg_pos _ _ _ _ _ _ _ _ h_u1o_w h_u1o_s h_u1o_wp_gcd
  have h_sg_u1o_ta2 :
      Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) (t_a + 2) =
        Nat.gcd (t_a + 2) (Nat.gcd p (q + 1)) :=
    h_sg_sum _ _ _ _ _ _ _ _ h_u1o_wbar_w h_u1o_wbar_s h_u1o_wbarp_gcd
  have h_sg_u2o_tbar1 :
      Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) (tbar_a + 1) =
        Nat.gcd (tbar_a + 1) (Nat.gcd p q) :=
    h_sg_sum _ _ _ _ _ _ _ _ h_u2o_wp_w h_u2o_wp_s h_u2o_wp_gcd
  have h_sg_u2o_tbar :
      Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) tbar_a =
        Nat.gcd tbar_a (Nat.gcd p (q + 1)) :=
    h_sg_pos _ _ _ _ _ _ _ _ h_u2o_w h_u2o_s h_u2o_wbarp_gcd
  have h_sg_w1o_uc1 :
      Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (u_c + 1) =
        Nat.gcd (u_c + 1) (Nat.gcd p q) :=
    h_sg_pos _ _ _ _ _ _ _ _ h_w1o_w h_w1o_s h_w1o_wp_gcd
  have h_sg_w1o_uc2 :
      Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) (u_c + 2) =
        Nat.gcd (u_c + 2) (Nat.gcd (p - 1) q) :=
    h_sg_sum _ _ _ _ _ _ _ _ h_w1o_vq_w h_w1o_vq_s h_w1o_vq_gcd
  have h_sg_w2o_rc1 :
      Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) (r_c + 1) =
        Nat.gcd (r_c + 1) (Nat.gcd p q) :=
    h_sg_sum _ _ _ _ _ _ _ _ h_w2o_wp_w h_w2o_wp_s h_w2o_wp_gcd
  have h_sg_w2o_rc :
      Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) r_c =
        Nat.gcd r_c (Nat.gcd (p - 1) q) :=
    h_sg_pos _ _ _ _ _ _ _ _ h_w2o_w h_w2o_s h_w2o_vq_gcd
  -- 4. Exact joint GCDs with shifted corners R₁', R₂', V₁', V₂'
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
  have h_gcd_sl2 : ∀ u v : ℕ, Nat.gcd (Q₂ * u + P₂ * v) (Q₃ * u + P₃ * v) = Nat.gcd u v := by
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
  have h_corner_u1o_R1p :
      Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
        (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1))) =
        Nat.gcd (Nat.gcd (t_a + 1) (u_c + 1)) (Nat.gcd p q) := by
    rw [h_gcd_sl2, ← Nat.gcd_assoc, h_sg_u1o_ta1,
        Nat.gcd_comm (t_a + 1) (Nat.gcd p q), Nat.gcd_assoc, Nat.gcd_comm (Nat.gcd p q)]
  have h_corner_w1o_R1p :
      Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
        (Nat.gcd (Q₂ * (t_a + 1) + P₂ * (u_c + 1)) (Q₃ * (t_a + 1) + P₃ * (u_c + 1))) =
        Nat.gcd (Nat.gcd (t_a + 1) (u_c + 1)) (Nat.gcd p q) := by
    rw [h_gcd_sl2, Nat.gcd_comm (t_a + 1) (u_c + 1), ← Nat.gcd_assoc, h_sg_w1o_uc1,
        Nat.gcd_comm (u_c + 1) (Nat.gcd p q), Nat.gcd_assoc,
        Nat.gcd_comm (u_c + 1) (t_a + 1), Nat.gcd_comm (Nat.gcd p q)]
  have h_corner_u2o_R2p :
      Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
        (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c)) =
        Nat.gcd (Nat.gcd tbar_a r_c) (Nat.gcd p (q + 1)) := by
    rw [h_gcd_sl2, ← Nat.gcd_assoc, h_sg_u2o_tbar,
        Nat.gcd_comm tbar_a (Nat.gcd p (q + 1)), Nat.gcd_assoc, Nat.gcd_comm (Nat.gcd p (q + 1))]
  have h_corner_w2o_R2p :
      Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
        (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c)) =
        Nat.gcd (Nat.gcd tbar_a r_c) (Nat.gcd (p - 1) q) := by
    rw [h_gcd_sl2, Nat.gcd_comm tbar_a r_c, ← Nat.gcd_assoc, h_sg_w2o_rc,
        Nat.gcd_comm r_c (Nat.gcd (p - 1) q), Nat.gcd_assoc,
        Nat.gcd_comm r_c tbar_a, Nat.gcd_comm (Nat.gcd (p - 1) q)]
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
  have h_cop_u2o_w2o_R2p :
      Nat.Coprime
        (Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
          (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c)))
        (Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
          (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c))) := by
    rw [h_corner_u2o_R2p, h_corner_w2o_R2p]
    exact (h_cop_pq1_p1q.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right
      (Nat.gcd_dvd_right _ _)
  have h_corner_u1o_V1p :
      Nat.gcd (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
        (Nat.gcd (Q₂ * (t_a + 1) + P₂ * r_c) (Q₃ * (t_a + 1) + P₃ * r_c)) =
        Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd p q) := by
    rw [h_gcd_sl2, ← Nat.gcd_assoc, h_sg_u1o_ta1,
        Nat.gcd_comm (t_a + 1) (Nat.gcd p q), Nat.gcd_assoc, Nat.gcd_comm (Nat.gcd p q)]
  have h_corner_w2o_V1p :
      Nat.gcd (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
        (Nat.gcd (Q₂ * (t_a + 1) + P₂ * r_c) (Q₃ * (t_a + 1) + P₃ * r_c)) =
        Nat.gcd (Nat.gcd (t_a + 1) r_c) (Nat.gcd (p - 1) q) := by
    rw [h_gcd_sl2, Nat.gcd_comm (t_a + 1) r_c, ← Nat.gcd_assoc, h_sg_w2o_rc,
        Nat.gcd_comm r_c (Nat.gcd (p - 1) q), Nat.gcd_assoc,
        Nat.gcd_comm r_c (t_a + 1), Nat.gcd_comm (Nat.gcd (p - 1) q)]
  have h_corner_u2o_V2p :
      Nat.gcd (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
        (Nat.gcd (Q₂ * tbar_a + P₂ * (u_c + 1)) (Q₃ * tbar_a + P₃ * (u_c + 1))) =
        Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd p (q + 1)) := by
    rw [h_gcd_sl2, ← Nat.gcd_assoc, h_sg_u2o_tbar,
        Nat.gcd_comm tbar_a (Nat.gcd p (q + 1)), Nat.gcd_assoc, Nat.gcd_comm (Nat.gcd p (q + 1))]
  have h_corner_w1o_V2p :
      Nat.gcd (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
        (Nat.gcd (Q₂ * tbar_a + P₂ * (u_c + 1)) (Q₃ * tbar_a + P₃ * (u_c + 1))) =
        Nat.gcd (Nat.gcd tbar_a (u_c + 1)) (Nat.gcd p q) := by
    rw [h_gcd_sl2, Nat.gcd_comm tbar_a (u_c + 1), ← Nat.gcd_assoc, h_sg_w1o_uc1,
        Nat.gcd_comm (u_c + 1) (Nat.gcd p q), Nat.gcd_assoc,
        Nat.gcd_comm (u_c + 1) tbar_a, Nat.gcd_comm (Nat.gcd p q)]
  exact ⟨⟨⟨⟨h_lat_u1o, h_lat_u2o⟩, ⟨h_lat_w1o, h_lat_w2o⟩⟩,
          ⟨⟨⟨h_det_u1o_Q, h_det_u1o_P⟩, ⟨h_det_u2o_Q, h_det_u2o_P⟩⟩,
           ⟨⟨h_det_w1o_Q, h_det_w1o_P⟩, ⟨h_det_w2o_Q, h_det_w2o_P⟩⟩⟩⟩,
         ⟨⟨⟨h_opp_det_u, h_opp_det_w⟩, ⟨h_cd_u1o_w1o, h_cd_u2o_w1o⟩⟩,
          ⟨h_cd_u1o_w2o, h_cd_u2o_w2o⟩⟩,
         ⟨⟨⟨h_sg_u1o_ta1, h_sg_u1o_ta2⟩, ⟨h_sg_u2o_tbar1, h_sg_u2o_tbar⟩⟩,
          ⟨⟨h_sg_w1o_uc1, h_sg_w1o_uc2⟩, ⟨h_sg_w2o_rc1, h_sg_w2o_rc⟩⟩⟩,
         ⟨⟨⟨h_corner_u1o_R1p, h_corner_w1o_R1p⟩,
           ⟨h_corner_u2o_R2p, h_corner_w2o_R2p, h_cop_u2o_w2o_R2p⟩⟩,
          ⟨⟨h_corner_u1o_V1p, h_corner_w2o_V1p⟩, ⟨h_corner_u2o_V2p, h_corner_w1o_V2p⟩⟩⟩⟩

/-- **Unshifted Cofactor Vectors Unimodular Inversion and Three-Layer Coprimality (Theorem 283)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`:
1. **Unimodular `SL₂(ℤ)` Global Inversion Identities of `U₁⁰, U₂⁰, W₁⁰, W₂⁰`**:
   - `w_a * b + b * q_a * Q₂ = p * P₂` and `s_a * b + b * q_a * Q₃ = p * P₃`,
   - `wbar_a * b + p * P₂ = b * (q_a + 1) * Q₂` and `sbar_a * b + p * P₃ = b * (q_a + 1) * Q₃`,
   - `w_c * d + q * Q₂ = d * p_c * P₂` and `s_c * d + q * Q₃ = d * p_c * P₃`,
   - `v_c * d + d * k_c * P₂ = q * Q₂` and `z_c * d + d * k_c * P₃ = q * Q₃`.
2. **Exact Coordinate GCDs and Opposite-Pair Joint GCD Laws for `U₁⁰, U₂⁰, W₁⁰, W₂⁰`**:
   - `gcd(w_a * b, s_a * b) = gcd(p, b * q_a) = b * gcd(a, q_a)`,
   - `gcd(wbar_a * b, sbar_a * b) = gcd(p, b * (q_a + 1)) = b * gcd(a, q_a + 1)`,
   - `gcd(w_c * d, s_c * d) = gcd(q, d * p_c) = d * gcd(c, p_c)`,
   - `gcd(v_c * d, z_c * d) = gcd(q, d * k_c) = d * gcd(c, k_c)`,
   - `gcd(gcd(w_a * b, s_a * b), gcd(wbar_a * b, sbar_a * b)) = b` and `gcd(gcd(w_c * d, s_c * d), gcd(v_c * d, z_c * d)) = d`.
3. **Three-Layer Additive Recurrence and Universal Three-Layer Pairwise Coprimality**:
   - `U₁⁰ + U₁° = U₁`, `U₂⁰ + U₂° = U₂`, `W₁⁰ + W₁° = W₁`, `W₂⁰ + W₂° = W₂`,
   - All pairs across `(U₁⁰, U₁°, U₁)`, `(U₂⁰, U₂°, U₂)`, `(W₁⁰, W₁°, W₁)`, `(W₂⁰, W₂°, W₂)` have coprime coordinate GCDs.
4. **Exact Three-Layer Cross-Determinants**:
   - `(s_a * b) * (w_a * b + Q₂) = (w_a * b) * (s_a * b + Q₃) + p`,
     `(s_a * b) * (2 * w_a * b + Q₂) = (w_a * b) * (2 * s_a * b + Q₃) + p`,
     `(2 * s_a * b + Q₃) * (w_a * b + Q₂) = (2 * w_a * b + Q₂) * (s_a * b + Q₃) + p`,
   - `(wbar_a * b) * (sbar_a * b + Q₃) = (sbar_a * b) * (wbar_a * b + Q₂) + p`,
     `(wbar_a * b) * (2 * sbar_a * b + Q₃) = (sbar_a * b) * (2 * wbar_a * b + Q₂) + p`,
     `(2 * wbar_a * b + Q₂) * (sbar_a * b + Q₃) = (2 * sbar_a * b + Q₃) * (wbar_a * b + Q₂) + p`,
   - `(s_c * d) * (w_c * d + P₂) = (w_c * d) * (s_c * d + P₃) + q`,
     `(s_c * d) * (2 * w_c * d + P₂) = (w_c * d) * (2 * s_c * d + P₃) + q`,
     `(2 * s_c * d + P₃) * (w_c * d + P₂) = (2 * w_c * d + P₂) * (s_c * d + P₃) + q`,
   - `(v_c * d) * (z_c * d + P₃) = (z_c * d) * (v_c * d + P₂) + q`,
     `(v_c * d) * (2 * z_c * d + P₃) = (z_c * d) * (2 * v_c * d + P₂) + q`,
     `(2 * v_c * d + P₂) * (z_c * d + P₃) = (2 * z_c * d + P₃) * (v_c * d + P₂) + q`. -/
theorem unshifted_cofactor_vectors_unimodular_inversion_and_three_layer_coprimality_of_lt_Q₃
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
    -- 1. Unimodular SL₂(ℤ) global inversion identities of U₁⁰, U₂⁰, W₁⁰, W₂⁰
    (((w_a * b + b * q_a * Q₂ = p * P₂ ∧
       s_a * b + b * q_a * Q₃ = p * P₃) ∧
      (wbar_a * b + p * P₂ = b * (q_a + 1) * Q₂ ∧
       sbar_a * b + p * P₃ = b * (q_a + 1) * Q₃)) ∧
     ((w_c * d + q * Q₂ = d * p_c * P₂ ∧
       s_c * d + q * Q₃ = d * p_c * P₃) ∧
      (v_c * d + d * k_c * P₂ = q * Q₂ ∧
       z_c * d + d * k_c * P₃ = q * Q₃))) ∧
    -- 2. Exact coordinate GCDs and opposite-pair joint GCD laws for U₁⁰, U₂⁰, W₁⁰, W₂⁰
    ((((Nat.gcd (w_a * b) (s_a * b) = Nat.gcd p (b * q_a) ∧
        Nat.gcd (w_a * b) (s_a * b) = b * Nat.gcd a q_a) ∧
       (Nat.gcd (wbar_a * b) (sbar_a * b) = Nat.gcd p (b * (q_a + 1)) ∧
        Nat.gcd (wbar_a * b) (sbar_a * b) = b * Nat.gcd a (q_a + 1))) ∧
      ((Nat.gcd (w_c * d) (s_c * d) = Nat.gcd q (d * p_c) ∧
        Nat.gcd (w_c * d) (s_c * d) = d * Nat.gcd c p_c) ∧
       (Nat.gcd (v_c * d) (z_c * d) = Nat.gcd q (d * k_c) ∧
        Nat.gcd (v_c * d) (z_c * d) = d * Nat.gcd c k_c))) ∧
     (Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (wbar_a * b) (sbar_a * b)) = b ∧
      Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd (v_c * d) (z_c * d)) = d)) ∧
    -- 3. Three-layer additive recurrence and universal three-layer pairwise coprimality
    ((((w_a * b + (w_a * b + Q₂) = 2 * w_a * b + Q₂ ∧
        s_a * b + (s_a * b + Q₃) = 2 * s_a * b + Q₃) ∧
       (wbar_a * b + (wbar_a * b + Q₂) = 2 * wbar_a * b + Q₂ ∧
        sbar_a * b + (sbar_a * b + Q₃) = 2 * sbar_a * b + Q₃)) ∧
      ((w_c * d + (w_c * d + P₂) = 2 * w_c * d + P₂ ∧
        s_c * d + (s_c * d + P₃) = 2 * s_c * d + P₃) ∧
       (v_c * d + (v_c * d + P₂) = 2 * v_c * d + P₂ ∧
        z_c * d + (z_c * d + P₃) = 2 * z_c * d + P₃))) ∧
     (((Nat.Coprime (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃)) ∧
        Nat.Coprime (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) ∧
        Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
          (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃))) ∧
       (Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b))
          (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃)) ∧
        Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b))
          (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) ∧
        Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
          (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)))) ∧
      ((Nat.Coprime (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd (w_c * d + P₂) (s_c * d + P₃)) ∧
        Nat.Coprime (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) ∧
        Nat.Coprime (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
          (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃))) ∧
       (Nat.Coprime (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd (v_c * d + P₂) (z_c * d + P₃)) ∧
        Nat.Coprime (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) ∧
        Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
          (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)))))) ∧
    -- 4. Exact three-layer cross-determinants
    ((((s_a * b) * (w_a * b + Q₂) = (w_a * b) * (s_a * b + Q₃) + p ∧
       (s_a * b) * (2 * w_a * b + Q₂) = (w_a * b) * (2 * s_a * b + Q₃) + p ∧
       (2 * s_a * b + Q₃) * (w_a * b + Q₂) = (2 * w_a * b + Q₂) * (s_a * b + Q₃) + p) ∧
      ((wbar_a * b) * (sbar_a * b + Q₃) = (sbar_a * b) * (wbar_a * b + Q₂) + p ∧
       (wbar_a * b) * (2 * sbar_a * b + Q₃) = (sbar_a * b) * (2 * wbar_a * b + Q₂) + p ∧
       (2 * wbar_a * b + Q₂) * (sbar_a * b + Q₃) = (2 * sbar_a * b + Q₃) * (wbar_a * b + Q₂) + p)) ∧
     (((s_c * d) * (w_c * d + P₂) = (w_c * d) * (s_c * d + P₃) + q ∧
       (s_c * d) * (2 * w_c * d + P₂) = (w_c * d) * (2 * s_c * d + P₃) + q ∧
       (2 * s_c * d + P₃) * (w_c * d + P₂) = (2 * w_c * d + P₂) * (s_c * d + P₃) + q) ∧
      ((v_c * d) * (z_c * d + P₃) = (z_c * d) * (v_c * d + P₂) + q ∧
       (v_c * d) * (2 * z_c * d + P₃) = (z_c * d) * (2 * v_c * d + P₂) + q ∧
       (2 * v_c * d + P₂) * (z_c * d + P₃) = (2 * z_c * d + P₃) * (v_c * d + P₂) + q))) := by
  intro q q_a w_a s_a wbar_a sbar_a k_c p_c v_c z_c w_c s_c hq_fac
  let w_p := (P₂ * p) % Q₂
  let s_p := (P₃ * p) % Q₃
  let t_a := q - b * q_a
  let tbar_a := b * (q_a + 1) - q
  let u_c := d * p_c - p
  let r_c := p - d * k_c
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  obtain ⟨⟨hq_P₂, hq_P₃⟩, _⟩ :=
    floor_eq_div_even_and_odd_of_lt_Q₃ hQ₂ hQ₃ hα_lo hα_hi h_det3 hp_lt
  change q = (P₂ * p) / Q₂ at hq_P₂
  change q = (P₃ * p) / Q₃ at hq_P₃
  have h_P₂p : P₂ * p = Q₂ * q + w_p := by
    have h := (Nat.div_add_mod (P₂ * p) Q₂).symm
    rwa [← hq_P₂] at h
  have h_P₃p : P₃ * p = Q₃ * q + s_p := by
    have h := (Nat.div_add_mod (P₃ * p) Q₃).symm
    rwa [← hq_P₃] at h
  clear hq_P₂ hq_P₃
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
  have h_diag := joint_divisor_diagonal_corner_decompositions_and_divisibility_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_tbar_add : q + tbar_a = b * (q_a + 1) := h_diag.1.1.2.2.2
  have h_rc_add : d * k_c + r_c = p := h_diag.1.2.2.2.2
  clear h_diag
  -- 1. Unimodular SL₂(ℤ) global inversion identities of U₁⁰, U₂⁰, W₁⁰, W₂⁰
  have h_inv_wa : w_a * b + b * q_a * Q₂ = p * P₂ := by
    calc w_a * b + b * q_a * Q₂
        = (Q₂ * t_a + w_p) + b * q_a * Q₂ := by rw [h_wab]
      _ = Q₂ * (b * q_a + t_a) + w_p := by ring
      _ = Q₂ * q + w_p := by rw [h_bqa_ta]
      _ = P₂ * p := h_P₂p.symm
      _ = p * P₂ := by ring
  have h_inv_sa : s_a * b + b * q_a * Q₃ = p * P₃ := by
    calc s_a * b + b * q_a * Q₃
        = (Q₃ * t_a + s_p) + b * q_a * Q₃ := by rw [h_sab]
      _ = Q₃ * (b * q_a + t_a) + s_p := by ring
      _ = Q₃ * q + s_p := by rw [h_bqa_ta]
      _ = P₃ * p := h_P₃p.symm
      _ = p * P₃ := by ring
  have h_inv_wbara : wbar_a * b + p * P₂ = b * (q_a + 1) * Q₂ := by
    calc wbar_a * b + p * P₂
        = wbar_a * b + P₂ * p := by ring
      _ = wbar_a * b + (Q₂ * q + w_p) := by rw [h_P₂p]
      _ = (wbar_a * b + w_p) + Q₂ * q := by ring
      _ = Q₂ * tbar_a + Q₂ * q := by rw [h_wbara]
      _ = (q + tbar_a) * Q₂ := by ring
      _ = b * (q_a + 1) * Q₂ := by rw [h_tbar_add]
  have h_inv_sbara : sbar_a * b + p * P₃ = b * (q_a + 1) * Q₃ := by
    calc sbar_a * b + p * P₃
        = sbar_a * b + P₃ * p := by ring
      _ = sbar_a * b + (Q₃ * q + s_p) := by rw [h_P₃p]
      _ = (sbar_a * b + s_p) + Q₃ * q := by ring
      _ = Q₃ * tbar_a + Q₃ * q := by rw [h_sbara]
      _ = (q + tbar_a) * Q₃ := by ring
      _ = b * (q_a + 1) * Q₃ := by rw [h_tbar_add]
  have h_inv_wc : w_c * d + q * Q₂ = d * p_c * P₂ := by
    calc w_c * d + q * Q₂
        = (P₂ * u_c + w_p) + q * Q₂ := by rw [h_wcd]
      _ = P₂ * u_c + (Q₂ * q + w_p) := by ring
      _ = P₂ * u_c + P₂ * p := by rw [← h_P₂p]
      _ = (p + u_c) * P₂ := by ring
      _ = d * p_c * P₂ := by rw [h_p_uc]
  have h_inv_sc : s_c * d + q * Q₃ = d * p_c * P₃ := by
    calc s_c * d + q * Q₃
        = (P₃ * u_c + s_p) + q * Q₃ := by rw [h_scd]
      _ = P₃ * u_c + (Q₃ * q + s_p) := by ring
      _ = P₃ * u_c + P₃ * p := by rw [← h_P₃p]
      _ = (p + u_c) * P₃ := by ring
      _ = d * p_c * P₃ := by rw [h_p_uc]
  have h_inv_vc : v_c * d + d * k_c * P₂ = q * Q₂ := by
    apply Nat.add_right_cancel (m := w_p)
    calc (v_c * d + d * k_c * P₂) + w_p
        = (v_c * d + w_p) + d * k_c * P₂ := by ring
      _ = P₂ * r_c + d * k_c * P₂ := by rw [h_vcd]
      _ = P₂ * (d * k_c + r_c) := by ring
      _ = P₂ * p := by rw [h_rc_add]
      _ = Q₂ * q + w_p := h_P₂p
      _ = q * Q₂ + w_p := by ring
  have h_inv_zc : z_c * d + d * k_c * P₃ = q * Q₃ := by
    apply Nat.add_right_cancel (m := s_p)
    calc (z_c * d + d * k_c * P₃) + s_p
        = (z_c * d + s_p) + d * k_c * P₃ := by ring
      _ = P₃ * r_c + d * k_c * P₃ := by rw [h_zcd]
      _ = P₃ * (d * k_c + r_c) := by ring
      _ = P₃ * p := by rw [h_rc_add]
      _ = Q₃ * q + s_p := h_P₃p
      _ = q * Q₃ + s_p := by ring
  -- 2. Exact coordinate GCDs and opposite-pair joint GCD laws for U₁⁰, U₂⁰, W₁⁰, W₂⁰
  have h_gcd_from_inv_P : ∀ X Y U V : ℕ,
      X + V * Q₂ = U * P₂ → Y + V * Q₃ = U * P₃ → Nat.gcd X Y = Nat.gcd U V := by
    intro X Y U V hX hY
    have h_detQ : Y * Q₂ = X * Q₃ + U := by
      apply Nat.add_right_cancel (m := V * Q₂ * Q₃)
      calc Y * Q₂ + V * Q₂ * Q₃
          = (Y + V * Q₃) * Q₂ := by ring
        _ = (U * P₃) * Q₂ := by rw [hY]
        _ = U * (P₃ * Q₂) := by ring
        _ = U * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = (U * P₂) * Q₃ + U := by ring
        _ = (X + V * Q₂) * Q₃ + U := by rw [← hX]
        _ = (X * Q₃ + U) + V * Q₂ * Q₃ := by ring
    have h_detP : Y * P₂ = X * P₃ + V := by
      apply Nat.add_right_cancel (m := V * P₂ * Q₃)
      calc Y * P₂ + V * P₂ * Q₃
          = (Y + V * Q₃) * P₂ := by ring
        _ = (U * P₃) * P₂ := by rw [hY]
        _ = (U * P₂) * P₃ := by ring
        _ = (X + V * Q₂) * P₃ := by rw [← hX]
        _ = X * P₃ + V * (P₃ * Q₂) := by ring
        _ = X * P₃ + V * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = (X * P₃ + V) + V * P₂ * Q₃ := by ring
    apply Nat.dvd_antisymm
    · have hdX : Nat.gcd X Y ∣ X := Nat.gcd_dvd_left X Y
      have hdY : Nat.gcd X Y ∣ Y := Nat.gcd_dvd_right X Y
      have hdU : Nat.gcd X Y ∣ U :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hdX Q₃)).mp (h_detQ ▸ dvd_mul_of_dvd_left hdY Q₂)
      have hdV : Nat.gcd X Y ∣ V :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hdX P₃)).mp (h_detP ▸ dvd_mul_of_dvd_left hdY P₂)
      exact Nat.dvd_gcd hdU hdV
    · have hdU : Nat.gcd U V ∣ U := Nat.gcd_dvd_left U V
      have hdV : Nat.gcd U V ∣ V := Nat.gcd_dvd_right U V
      have hdX : Nat.gcd U V ∣ X :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hdV Q₂)).mp (hX.symm ▸ dvd_mul_of_dvd_left hdU P₂)
      have hdY : Nat.gcd U V ∣ Y :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hdV Q₃)).mp (hY.symm ▸ dvd_mul_of_dvd_left hdU P₃)
      exact Nat.dvd_gcd hdX hdY
  have h_gcd_from_inv_Q : ∀ X Y U V : ℕ,
      X + U * P₂ = V * Q₂ → Y + U * P₃ = V * Q₃ → Nat.gcd X Y = Nat.gcd U V := by
    intro X Y U V hX hY
    have h_detQ : X * Q₃ = Y * Q₂ + U := by
      apply Nat.add_right_cancel (m := U * P₂ * Q₃)
      calc X * Q₃ + U * P₂ * Q₃
          = (X + U * P₂) * Q₃ := by ring
        _ = (V * Q₂) * Q₃ := by rw [hX]
        _ = (V * Q₃) * Q₂ := by ring
        _ = (Y + U * P₃) * Q₂ := by rw [← hY]
        _ = Y * Q₂ + U * (P₃ * Q₂) := by ring
        _ = Y * Q₂ + U * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = (Y * Q₂ + U) + U * P₂ * Q₃ := by ring
    have h_detP : X * P₃ = Y * P₂ + V := by
      apply Nat.add_right_cancel (m := U * P₂ * P₃)
      calc X * P₃ + U * P₂ * P₃
          = (X + U * P₂) * P₃ := by ring
        _ = (V * Q₂) * P₃ := by rw [hX]
        _ = V * (P₃ * Q₂) := by ring
        _ = V * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = (V * Q₃) * P₂ + V := by ring
        _ = (Y + U * P₃) * P₂ + V := by rw [← hY]
        _ = (Y * P₂ + V) + U * P₂ * P₃ := by ring
    apply Nat.dvd_antisymm
    · have hdX : Nat.gcd X Y ∣ X := Nat.gcd_dvd_left X Y
      have hdY : Nat.gcd X Y ∣ Y := Nat.gcd_dvd_right X Y
      have hdU : Nat.gcd X Y ∣ U :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hdY Q₂)).mp (h_detQ ▸ dvd_mul_of_dvd_left hdX Q₃)
      have hdV : Nat.gcd X Y ∣ V :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_left hdY P₂)).mp (h_detP ▸ dvd_mul_of_dvd_left hdX P₃)
      exact Nat.dvd_gcd hdU hdV
    · have hdU : Nat.gcd U V ∣ U := Nat.gcd_dvd_left U V
      have hdV : Nat.gcd U V ∣ V := Nat.gcd_dvd_right U V
      have hdX : Nat.gcd U V ∣ X :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hdU P₂)).mp (hX.symm ▸ dvd_mul_of_dvd_left hdV Q₂)
      have hdY : Nat.gcd U V ∣ Y :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hdU P₃)).mp (hY.symm ▸ dvd_mul_of_dvd_left hdV Q₃)
      exact Nat.dvd_gcd hdX hdY
  have h_gcd_u1z_p : Nat.gcd (w_a * b) (s_a * b) = Nat.gcd p (b * q_a) :=
    h_gcd_from_inv_P _ _ _ _ h_inv_wa h_inv_sa
  have h_gcd_u1z_a : Nat.gcd (w_a * b) (s_a * b) = b * Nat.gcd a q_a := by
    rw [h_gcd_u1z_p, hp_fac, mul_comm a b, Nat.gcd_mul_left]
  have h_gcd_u2z_p : Nat.gcd (wbar_a * b) (sbar_a * b) = Nat.gcd p (b * (q_a + 1)) :=
    h_gcd_from_inv_Q _ _ _ _ h_inv_wbara h_inv_sbara
  have h_gcd_u2z_a : Nat.gcd (wbar_a * b) (sbar_a * b) = b * Nat.gcd a (q_a + 1) := by
    rw [h_gcd_u2z_p, hp_fac, mul_comm a b, Nat.gcd_mul_left]
  have h_gcd_w1z_q : Nat.gcd (w_c * d) (s_c * d) = Nat.gcd q (d * p_c) := by
    rw [h_gcd_from_inv_P _ _ _ _ h_inv_wc h_inv_sc, Nat.gcd_comm]
  have h_gcd_w1z_c : Nat.gcd (w_c * d) (s_c * d) = d * Nat.gcd c p_c := by
    rw [h_gcd_w1z_q, hq_fac, mul_comm c d, Nat.gcd_mul_left]
  have h_gcd_w2z_q : Nat.gcd (v_c * d) (z_c * d) = Nat.gcd q (d * k_c) := by
    rw [h_gcd_from_inv_Q _ _ _ _ h_inv_vc h_inv_zc, Nat.gcd_comm]
  have h_gcd_w2z_c : Nat.gcd (v_c * d) (z_c * d) = d * Nat.gcd c k_c := by
    rw [h_gcd_w2z_q, hq_fac, mul_comm c d, Nat.gcd_mul_left]
  have h_cop_qa : Nat.gcd q_a (q_a + 1) = 1 := by
    apply Nat.dvd_antisymm _ (one_dvd _)
    exact (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)
  have h_opp_u1z_u2z :
      Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (wbar_a * b) (sbar_a * b)) = b := by
    rw [h_gcd_u1z_a, h_gcd_u2z_a, Nat.gcd_mul_left b (Nat.gcd a q_a) (Nat.gcd a (q_a + 1)),
        ← Nat.gcd_assoc, Nat.gcd_comm (Nat.gcd a q_a) a, ← Nat.gcd_assoc,
        Nat.gcd_self, Nat.gcd_assoc, h_cop_qa, Nat.gcd_one_right, mul_one]
  have h_pc : p_c = k_c + 1 := rfl
  have h_cop_kc : Nat.gcd p_c k_c = 1 := by
    rw [h_pc, Nat.gcd_comm]
    apply Nat.dvd_antisymm _ (one_dvd _)
    exact (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)
  have h_opp_w1z_w2z :
      Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd (v_c * d) (z_c * d)) = d := by
    rw [h_gcd_w1z_c, h_gcd_w2z_c, Nat.gcd_mul_left d (Nat.gcd c p_c) (Nat.gcd c k_c),
        ← Nat.gcd_assoc, Nat.gcd_comm (Nat.gcd c p_c) c, ← Nat.gcd_assoc,
        Nat.gcd_self, Nat.gcd_assoc, h_cop_kc, Nat.gcd_one_right, mul_one]
  -- 3. Three-layer additive recurrence and universal three-layer pairwise coprimality
  have h_280 := single_shifted_cofactor_vectors_unimodular_inversion_and_inter_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_cop_u1o_u1 : Nat.Coprime (Nat.gcd (w_a * b + Q₂) (s_a * b + Q₃))
      (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) := h_280.2.2.2.2.1.1
  have h_cop_u2o_u2 : Nat.Coprime (Nat.gcd (wbar_a * b + Q₂) (sbar_a * b + Q₃))
      (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) := h_280.2.2.2.2.1.2
  have h_cop_w1o_w1 : Nat.Coprime (Nat.gcd (w_c * d + P₂) (s_c * d + P₃))
      (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) := h_280.2.2.2.2.2.1
  have h_cop_w2o_w2 : Nat.Coprime (Nat.gcd (v_c * d + P₂) (z_c * d + P₃))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) := h_280.2.2.2.2.2.2
  clear h_280
  have h_cop_z_o_Q : ∀ X Y : ℕ,
      Nat.Coprime (Nat.gcd X Y) (Nat.gcd (X + Q₂) (Y + Q₃)) := by
    intro X Y
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hX : Nat.gcd (Nat.gcd X Y) (Nat.gcd (X + Q₂) (Y + Q₃)) ∣ X :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hY : Nat.gcd (Nat.gcd X Y) (Nat.gcd (X + Q₂) (Y + Q₃)) ∣ Y :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hXQ : Nat.gcd (Nat.gcd X Y) (Nat.gcd (X + Q₂) (Y + Q₃)) ∣ X + Q₂ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hYQ : Nat.gcd (Nat.gcd X Y) (Nat.gcd (X + Q₂) (Y + Q₃)) ∣ Y + Q₃ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hQ₂_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd (X + Q₂) (Y + Q₃)) ∣ Q₂ :=
      (Nat.dvd_add_right hX).mp hXQ
    have hQ₃_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd (X + Q₂) (Y + Q₃)) ∣ Q₃ :=
      (Nat.dvd_add_right hY).mp hYQ
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hQ₃_dvd P₂)).mp
      (h_det3 ▸ dvd_mul_of_dvd_right hQ₂_dvd P₃)
  have h_cop_z_2_Q : ∀ X Y : ℕ,
      Nat.Coprime (Nat.gcd X Y) (Nat.gcd (2 * X + Q₂) (2 * Y + Q₃)) := by
    intro X Y
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hX : Nat.gcd (Nat.gcd X Y) (Nat.gcd (2 * X + Q₂) (2 * Y + Q₃)) ∣ X :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hY : Nat.gcd (Nat.gcd X Y) (Nat.gcd (2 * X + Q₂) (2 * Y + Q₃)) ∣ Y :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hXQ : Nat.gcd (Nat.gcd X Y) (Nat.gcd (2 * X + Q₂) (2 * Y + Q₃)) ∣ 2 * X + Q₂ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hYQ : Nat.gcd (Nat.gcd X Y) (Nat.gcd (2 * X + Q₂) (2 * Y + Q₃)) ∣ 2 * Y + Q₃ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hQ₂_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd (2 * X + Q₂) (2 * Y + Q₃)) ∣ Q₂ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hX 2)).mp hXQ
    have hQ₃_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd (2 * X + Q₂) (2 * Y + Q₃)) ∣ Q₃ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hY 2)).mp hYQ
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hQ₃_dvd P₂)).mp
      (h_det3 ▸ dvd_mul_of_dvd_right hQ₂_dvd P₃)
  have h_cop_z_o_P : ∀ X Y : ℕ,
      Nat.Coprime (Nat.gcd X Y) (Nat.gcd (X + P₂) (Y + P₃)) := by
    intro X Y
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hX : Nat.gcd (Nat.gcd X Y) (Nat.gcd (X + P₂) (Y + P₃)) ∣ X :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hY : Nat.gcd (Nat.gcd X Y) (Nat.gcd (X + P₂) (Y + P₃)) ∣ Y :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hXP : Nat.gcd (Nat.gcd X Y) (Nat.gcd (X + P₂) (Y + P₃)) ∣ X + P₂ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hYP : Nat.gcd (Nat.gcd X Y) (Nat.gcd (X + P₂) (Y + P₃)) ∣ Y + P₃ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hP₂_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd (X + P₂) (Y + P₃)) ∣ P₂ :=
      (Nat.dvd_add_right hX).mp hXP
    have hP₃_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd (X + P₂) (Y + P₃)) ∣ P₃ :=
      (Nat.dvd_add_right hY).mp hYP
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hP₂_dvd Q₃)).mp
      (h_det3 ▸ dvd_mul_of_dvd_left hP₃_dvd Q₂)
  have h_cop_z_2_P : ∀ X Y : ℕ,
      Nat.Coprime (Nat.gcd X Y) (Nat.gcd (2 * X + P₂) (2 * Y + P₃)) := by
    intro X Y
    rw [Nat.Coprime]
    apply Nat.dvd_antisymm _ (one_dvd _)
    have hX : Nat.gcd (Nat.gcd X Y) (Nat.gcd (2 * X + P₂) (2 * Y + P₃)) ∣ X :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hY : Nat.gcd (Nat.gcd X Y) (Nat.gcd (2 * X + P₂) (2 * Y + P₃)) ∣ Y :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hXP : Nat.gcd (Nat.gcd X Y) (Nat.gcd (2 * X + P₂) (2 * Y + P₃)) ∣ 2 * X + P₂ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hYP : Nat.gcd (Nat.gcd X Y) (Nat.gcd (2 * X + P₂) (2 * Y + P₃)) ∣ 2 * Y + P₃ :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hP₂_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd (2 * X + P₂) (2 * Y + P₃)) ∣ P₂ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hX 2)).mp hXP
    have hP₃_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd (2 * X + P₂) (2 * Y + P₃)) ∣ P₃ :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_right hY 2)).mp hYP
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hP₂_dvd Q₃)).mp
      (h_det3 ▸ dvd_mul_of_dvd_left hP₃_dvd Q₂)
  have h_cop_u1z_u1 : Nat.Coprime (Nat.gcd (w_a * b) (s_a * b))
      (Nat.gcd (2 * w_a * b + Q₂) (2 * s_a * b + Q₃)) := by
    have h := h_cop_z_2_Q (w_a * b) (s_a * b)
    have h1 : 2 * (w_a * b) = 2 * w_a * b := by ring
    have h2 : 2 * (s_a * b) = 2 * s_a * b := by ring
    rwa [h1, h2] at h
  have h_cop_u2z_u2 : Nat.Coprime (Nat.gcd (wbar_a * b) (sbar_a * b))
      (Nat.gcd (2 * wbar_a * b + Q₂) (2 * sbar_a * b + Q₃)) := by
    have h := h_cop_z_2_Q (wbar_a * b) (sbar_a * b)
    have h1 : 2 * (wbar_a * b) = 2 * wbar_a * b := by ring
    have h2 : 2 * (sbar_a * b) = 2 * sbar_a * b := by ring
    rwa [h1, h2] at h
  have h_cop_w1z_w1 : Nat.Coprime (Nat.gcd (w_c * d) (s_c * d))
      (Nat.gcd (2 * w_c * d + P₂) (2 * s_c * d + P₃)) := by
    have h := h_cop_z_2_P (w_c * d) (s_c * d)
    have h1 : 2 * (w_c * d) = 2 * w_c * d := by ring
    have h2 : 2 * (s_c * d) = 2 * s_c * d := by ring
    rwa [h1, h2] at h
  have h_cop_w2z_w2 : Nat.Coprime (Nat.gcd (v_c * d) (z_c * d))
      (Nat.gcd (2 * v_c * d + P₂) (2 * z_c * d + P₃)) := by
    have h := h_cop_z_2_P (v_c * d) (z_c * d)
    have h1 : 2 * (v_c * d) = 2 * v_c * d := by ring
    have h2 : 2 * (z_c * d) = 2 * z_c * d := by ring
    rwa [h1, h2] at h
  -- 4. Exact three-layer cross-determinants
  have h_det_u1z_Q : (s_a * b) * Q₂ = (w_a * b) * Q₃ + p := by
    apply Nat.add_right_cancel (m := b * q_a * Q₂ * Q₃)
    calc (s_a * b) * Q₂ + b * q_a * Q₂ * Q₃
        = (s_a * b + b * q_a * Q₃) * Q₂ := by ring
      _ = (p * P₃) * Q₂ := by rw [h_inv_sa]
      _ = p * (P₃ * Q₂) := by ring
      _ = p * (Q₃ * P₂ + 1) := by rw [h_det3]
      _ = (p * P₂) * Q₃ + p := by ring
      _ = (w_a * b + b * q_a * Q₂) * Q₃ + p := by rw [← h_inv_wa]
      _ = ((w_a * b) * Q₃ + p) + b * q_a * Q₂ * Q₃ := by ring
  have h_det_u2z_Q : (wbar_a * b) * Q₃ = (sbar_a * b) * Q₂ + p := by
    apply Nat.add_right_cancel (m := p * P₂ * Q₃)
    calc (wbar_a * b) * Q₃ + p * P₂ * Q₃
        = (wbar_a * b + p * P₂) * Q₃ := by ring
      _ = (b * (q_a + 1) * Q₂) * Q₃ := by rw [h_inv_wbara]
      _ = (b * (q_a + 1) * Q₃) * Q₂ := by ring
      _ = (sbar_a * b + p * P₃) * Q₂ := by rw [← h_inv_sbara]
      _ = (sbar_a * b) * Q₂ + p * (P₃ * Q₂) := by ring
      _ = (sbar_a * b) * Q₂ + p * (Q₃ * P₂ + 1) := by rw [h_det3]
      _ = ((sbar_a * b) * Q₂ + p) + p * P₂ * Q₃ := by ring
  have h_det_w1z_P : (s_c * d) * P₂ = (w_c * d) * P₃ + q := by
    apply Nat.add_right_cancel (m := q * P₂ * Q₃)
    calc (s_c * d) * P₂ + q * P₂ * Q₃
        = (s_c * d + q * Q₃) * P₂ := by ring
      _ = (d * p_c * P₃) * P₂ := by rw [h_inv_sc]
      _ = (d * p_c * P₂) * P₃ := by ring
      _ = (w_c * d + q * Q₂) * P₃ := by rw [← h_inv_wc]
      _ = (w_c * d) * P₃ + q * (P₃ * Q₂) := by ring
      _ = (w_c * d) * P₃ + q * (Q₃ * P₂ + 1) := by rw [h_det3]
      _ = ((w_c * d) * P₃ + q) + q * P₂ * Q₃ := by ring
  have h_det_w2z_P : (v_c * d) * P₃ = (z_c * d) * P₂ + q := by
    apply Nat.add_right_cancel (m := d * k_c * P₂ * P₃)
    calc (v_c * d) * P₃ + d * k_c * P₂ * P₃
        = (v_c * d + d * k_c * P₂) * P₃ := by ring
      _ = (q * Q₂) * P₃ := by rw [h_inv_vc]
      _ = q * (P₃ * Q₂) := by ring
      _ = q * (Q₃ * P₂ + 1) := by rw [h_det3]
      _ = (q * Q₃) * P₂ + q := by ring
      _ = (z_c * d + d * k_c * P₃) * P₂ + q := by rw [← h_inv_zc]
      _ = ((z_c * d) * P₂ + q) + d * k_c * P₂ * P₃ := by ring
  have h_3layer_det : ∀ X Y B₂ B₃ D : ℕ,
      Y * B₂ = X * B₃ + D →
      Y * (X + B₂) = X * (Y + B₃) + D ∧
      Y * (2 * X + B₂) = X * (2 * Y + B₃) + D ∧
      (2 * Y + B₃) * (X + B₂) = (2 * X + B₂) * (Y + B₃) + D := by
    intro X Y B₂ B₃ D hD
    refine ⟨?_, ?_, ?_⟩
    · calc Y * (X + B₂) = X * Y + Y * B₂ := by ring
        _ = X * Y + (X * B₃ + D) := by rw [hD]
        _ = X * (Y + B₃) + D := by ring
    · calc Y * (2 * X + B₂) = 2 * X * Y + Y * B₂ := by ring
        _ = 2 * X * Y + (X * B₃ + D) := by rw [hD]
        _ = X * (2 * Y + B₃) + D := by ring
    · calc (2 * Y + B₃) * (X + B₂)
          = (2 * X * Y + X * B₃ + B₂ * B₃) + Y * B₂ + Y * B₂ := by ring
        _ = (2 * X * Y + X * B₃ + B₂ * B₃) + (X * B₃ + D) + Y * B₂ := by rw [hD]
        _ = (2 * X + B₂) * (Y + B₃) + D := by ring
  have h_det_u1_3 := h_3layer_det (w_a * b) (s_a * b) Q₂ Q₃ p h_det_u1z_Q
  have h_det_u2_3 := h_3layer_det (sbar_a * b) (wbar_a * b) Q₃ Q₂ p h_det_u2z_Q
  have h_det_w1_3 := h_3layer_det (w_c * d) (s_c * d) P₂ P₃ q h_det_w1z_P
  have h_det_w2_3 := h_3layer_det (z_c * d) (v_c * d) P₃ P₂ q h_det_w2z_P
  exact ⟨⟨⟨⟨h_inv_wa, h_inv_sa⟩, ⟨h_inv_wbara, h_inv_sbara⟩⟩,
          ⟨⟨h_inv_wc, h_inv_sc⟩, ⟨h_inv_vc, h_inv_zc⟩⟩⟩,
         ⟨⟨⟨⟨h_gcd_u1z_p, h_gcd_u1z_a⟩, ⟨h_gcd_u2z_p, h_gcd_u2z_a⟩⟩,
           ⟨⟨h_gcd_w1z_q, h_gcd_w1z_c⟩, ⟨h_gcd_w2z_q, h_gcd_w2z_c⟩⟩⟩,
          ⟨h_opp_u1z_u2z, h_opp_w1z_w2z⟩⟩,
         ⟨⟨⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩,
           ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩⟩,
          ⟨⟨⟨h_cop_z_o_Q (w_a * b) (s_a * b), h_cop_u1z_u1, h_cop_u1o_u1⟩,
            ⟨h_cop_z_o_Q (wbar_a * b) (sbar_a * b), h_cop_u2z_u2, h_cop_u2o_u2⟩⟩,
           ⟨⟨h_cop_z_o_P (w_c * d) (s_c * d), h_cop_w1z_w1, h_cop_w1o_w1⟩,
            ⟨h_cop_z_o_P (v_c * d) (z_c * d), h_cop_w2z_w2, h_cop_w2o_w2⟩⟩⟩⟩,
         ⟨⟨⟨h_det_u1_3.1,
            by have h := h_det_u1_3.2.1; ring_nf at h ⊢; exact h,
            by have h := h_det_u1_3.2.2; ring_nf at h ⊢; exact h⟩,
           ⟨h_det_u2_3.1,
            by have h := h_det_u2_3.2.1; ring_nf at h ⊢; exact h,
            by have h := h_det_u2_3.2.2; ring_nf at h ⊢; exact h⟩⟩,
          ⟨⟨h_det_w1_3.1,
            by have h := h_det_w1_3.2.1; ring_nf at h ⊢; exact h,
            by have h := h_det_w1_3.2.2; ring_nf at h ⊢; exact h⟩,
           ⟨h_det_w2_3.1,
            by have h := h_det_w2_3.2.1; ring_nf at h ⊢; exact h,
            by have h := h_det_w2_3.2.2; ring_nf at h ⊢; exact h⟩⟩⟩⟩

/-- **Unshifted Cofactor Vectors Global Remainder and Corner/Edge GCDs (Theorem 284)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`:
1. **Remainder Decompositions and Complementary Global Remainder Collapse**:
   - `U₁⁰ = (Q₂ * t_a + w_p, Q₃ * t_a + s_p)` and `U₁⁰ + (wbar_p, sbar_p) = (t_a + 1) * (Q₂, Q₃)`,
   - `U₂⁰ = (Q₂ * (tbar_a - 1) + wbar_p, Q₃ * (tbar_a - 1) + sbar_p)` and `U₂⁰ + (w_p, s_p) = tbar_a * (Q₂, Q₃)`,
   - `W₁⁰ = (P₂ * u_c + w_p, P₃ * u_c + s_p)` and `W₁⁰ + (v_q, z_q) = (u_c + 1) * (P₂, P₃)`,
   - `W₂⁰ = (P₂ * (r_c - 1) + v_q, P₃ * (r_c - 1) + z_q)` and `W₂⁰ + (w_p, s_p) = r_c * (P₂, P₃)`.
2. **Exact Single-Vector Shifted-Remainder Joint GCD Laws**:
   - `gcd(gcd(U₁⁰), gcd(w_p, s_p)) = gcd(gcd(U₁⁰), t_a) = gcd(t_a, gcd(p, q))` and `gcd(gcd(U₁⁰), gcd(wbar_p, sbar_p)) = gcd(gcd(U₁⁰), t_a + 1) = gcd(t_a + 1, gcd(p, q + 1))`,
   - `gcd(gcd(U₂⁰), gcd(w_p, s_p)) = gcd(gcd(U₂⁰), tbar_a) = gcd(tbar_a, gcd(p, q))` and `gcd(gcd(U₂⁰), gcd(wbar_p, sbar_p)) = gcd(gcd(U₂⁰), tbar_a - 1) = gcd(tbar_a - 1, gcd(p, q + 1))`,
   - `gcd(gcd(W₁⁰), gcd(w_p, s_p)) = gcd(gcd(W₁⁰), u_c) = gcd(u_c, gcd(p, q))` and `gcd(gcd(W₁⁰), gcd(v_q, z_q)) = gcd(gcd(W₁⁰), u_c + 1) = gcd(u_c + 1, gcd(p - 1, q))`,
   - `gcd(gcd(W₂⁰), gcd(w_p, s_p)) = gcd(gcd(W₂⁰), r_c) = gcd(r_c, gcd(p, q))` and `gcd(gcd(W₂⁰), gcd(v_q, z_q)) = gcd(gcd(W₂⁰), r_c - 1) = gcd(r_c - 1, gcd(p - 1, q))`.
3. **Cross-Domain Lattice Decompositions and Exact Cross-Domain Joint GCD Laws**:
   - `U₁⁰ + W₂⁰ = V₁ = L(t_a, r_c)`, `U₂⁰ + W₁⁰ = V₂ = L(tbar_a, u_c)`, `U₁⁰ + W₁⁰ = R₁ + 2 * (w_p, s_p)`, `U₂⁰ + W₂⁰ + 2 * (w_p, s_p) = R₂`,
   - `gcd(gcd(U₁⁰), gcd(W₁⁰)) = gcd(gcd(t_a, u_c), gcd(p, q))`,
   - `gcd(gcd(U₂⁰), gcd(W₂⁰)) = gcd(gcd(tbar_a, r_c), gcd(p, q))`,
   - `gcd(gcd(U₁⁰), gcd(W₂⁰)) = gcd(gcd(t_a, r_c), gcd(p, q))`,
   - `gcd(gcd(U₂⁰), gcd(W₁⁰)) = gcd(gcd(tbar_a, u_c), gcd(p, q))`.
4. **Exact Joint GCDs with Unshifted Corners `R₁, R₂, V₁, V₂`, Edge-Sums `E₁, E₂, F₁, F₂`, and Midpoint `M`**:
   - `gcd(gcd(U₁⁰), gcd(R₁)) = gcd(gcd(W₁⁰), gcd(R₁)) = gcd(gcd(t_a, u_c), gcd(p, q))`,
   - `gcd(gcd(U₂⁰), gcd(R₂)) = gcd(gcd(W₂⁰), gcd(R₂)) = gcd(gcd(tbar_a, r_c), gcd(p, q))`,
   - `gcd(gcd(U₁⁰), gcd(V₁)) = gcd(gcd(W₂⁰), gcd(V₁)) = gcd(gcd(t_a, r_c), gcd(p, q))`,
   - `gcd(gcd(U₂⁰), gcd(V₂)) = gcd(gcd(W₁⁰), gcd(V₂)) = gcd(gcd(tbar_a, u_c), gcd(p, q))`,
   - `gcd(gcd(U₁⁰), gcd(E₁)) = gcd(t_a, gcd(p, d))`, `gcd(gcd(U₂⁰), gcd(E₂)) = gcd(tbar_a, gcd(p, d))`,
     `gcd(gcd(W₁⁰), gcd(F₁)) = gcd(u_c, gcd(b, q))`, `gcd(gcd(W₂⁰), gcd(F₂)) = gcd(r_c, gcd(b, q))`,
   - `gcd(gcd(U₁⁰), gcd(M)) = gcd(gcd(U₂⁰), gcd(M)) = gcd(gcd(W₁⁰), gcd(M)) = gcd(gcd(W₂⁰), gcd(M)) = gcd(b, d)`. -/
theorem unshifted_cofactor_vectors_global_remainder_and_corner_edge_gcds_of_lt_Q₃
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
    -- 1. Remainder decompositions and complementary global remainder collapse
    ((((w_a * b = Q₂ * t_a + w_p ∧
        s_a * b = Q₃ * t_a + s_p) ∧
       (w_a * b + wbar_p = (t_a + 1) * Q₂ ∧
        s_a * b + sbar_p = (t_a + 1) * Q₃)) ∧
      ((wbar_a * b = Q₂ * (tbar_a - 1) + wbar_p ∧
        sbar_a * b = Q₃ * (tbar_a - 1) + sbar_p) ∧
       (wbar_a * b + w_p = tbar_a * Q₂ ∧
        sbar_a * b + s_p = tbar_a * Q₃))) ∧
     (((w_c * d = P₂ * u_c + w_p ∧
        s_c * d = P₃ * u_c + s_p) ∧
       (w_c * d + v_q = (u_c + 1) * P₂ ∧
        s_c * d + z_q = (u_c + 1) * P₃)) ∧
      ((v_c * d = P₂ * (r_c - 1) + v_q ∧
        z_c * d = P₃ * (r_c - 1) + z_q) ∧
       (v_c * d + w_p = r_c * P₂ ∧
        z_c * d + s_p = r_c * P₃)))) ∧
    -- 2. Exact single-vector shifted-remainder joint GCD laws
    ((((Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd w_p s_p) = Nat.gcd t_a (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) t_a = Nat.gcd t_a (Nat.gcd p q)) ∧
       (Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd wbar_p sbar_p) =
          Nat.gcd (t_a + 1) (Nat.gcd p (q + 1)) ∧
        Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (t_a + 1) =
          Nat.gcd (t_a + 1) (Nat.gcd p (q + 1)))) ∧
      ((Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd w_p s_p) =
          Nat.gcd tbar_a (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) tbar_a =
          Nat.gcd tbar_a (Nat.gcd p q)) ∧
       (Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd wbar_p sbar_p) =
          Nat.gcd (tbar_a - 1) (Nat.gcd p (q + 1)) ∧
        Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (tbar_a - 1) =
          Nat.gcd (tbar_a - 1) (Nat.gcd p (q + 1))))) ∧
     (((Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd w_p s_p) = Nat.gcd u_c (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) u_c = Nat.gcd u_c (Nat.gcd p q)) ∧
       (Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd v_q z_q) =
          Nat.gcd (u_c + 1) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (u_c + 1) =
          Nat.gcd (u_c + 1) (Nat.gcd (p - 1) q))) ∧
      ((Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd w_p s_p) = Nat.gcd r_c (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) r_c = Nat.gcd r_c (Nat.gcd p q)) ∧
       (Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd v_q z_q) =
          Nat.gcd (r_c - 1) (Nat.gcd (p - 1) q) ∧
        Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (r_c - 1) =
          Nat.gcd (r_c - 1) (Nat.gcd (p - 1) q))))) ∧
    -- 3. Cross-domain lattice decompositions and exact cross-domain joint GCD laws
    ((((w_a * b + v_c * d = Q₂ * t_a + P₂ * r_c ∧
        s_a * b + z_c * d = Q₃ * t_a + P₃ * r_c) ∧
       (wbar_a * b + w_c * d = Q₂ * tbar_a + P₂ * u_c ∧
        sbar_a * b + s_c * d = Q₃ * tbar_a + P₃ * u_c)) ∧
      ((w_a * b + w_c * d = (Q₂ * t_a + P₂ * u_c) + 2 * w_p ∧
        s_a * b + s_c * d = (Q₃ * t_a + P₃ * u_c) + 2 * s_p) ∧
       ((wbar_a * b + v_c * d) + 2 * w_p = Q₂ * tbar_a + P₂ * r_c ∧
        (sbar_a * b + z_c * d) + 2 * s_p = Q₃ * tbar_a + P₃ * r_c))) ∧
     ((Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (w_c * d) (s_c * d)) =
         Nat.gcd (Nat.gcd t_a u_c) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (v_c * d) (z_c * d)) =
         Nat.gcd (Nat.gcd tbar_a r_c) (Nat.gcd p q)) ∧
      (Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd (v_c * d) (z_c * d)) =
         Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd p q) ∧
       Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd (w_c * d) (s_c * d)) =
         Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd p q)))) ∧
    -- 4. Exact joint GCDs with unshifted corners R₁, R₂, V₁, V₂, edge-sums E₁, E₂, F₁, F₂, and M
    ((((Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
          (Nat.gcd (Q₂ * t_a + P₂ * u_c) (Q₃ * t_a + P₃ * u_c)) =
          Nat.gcd (Nat.gcd t_a u_c) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
          (Nat.gcd (Q₂ * t_a + P₂ * u_c) (Q₃ * t_a + P₃ * u_c)) =
          Nat.gcd (Nat.gcd t_a u_c) (Nat.gcd p q)) ∧
       (Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
          (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c)) =
          Nat.gcd (Nat.gcd tbar_a r_c) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
          (Nat.gcd (Q₂ * tbar_a + P₂ * r_c) (Q₃ * tbar_a + P₃ * r_c)) =
          Nat.gcd (Nat.gcd tbar_a r_c) (Nat.gcd p q))) ∧
      ((Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
          (Nat.gcd (Q₂ * t_a + P₂ * r_c) (Q₃ * t_a + P₃ * r_c)) =
          Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
          (Nat.gcd (Q₂ * t_a + P₂ * r_c) (Q₃ * t_a + P₃ * r_c)) =
          Nat.gcd (Nat.gcd t_a r_c) (Nat.gcd p q)) ∧
       (Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
          (Nat.gcd (Q₂ * tbar_a + P₂ * u_c) (Q₃ * tbar_a + P₃ * u_c)) =
          Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd p q) ∧
        Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
          (Nat.gcd (Q₂ * tbar_a + P₂ * u_c) (Q₃ * tbar_a + P₃ * u_c)) =
          Nat.gcd (Nat.gcd tbar_a u_c) (Nat.gcd p q)))) ∧
     (((Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
          (Nat.gcd (Q₂ * t_a + P₂ * d) (Q₃ * t_a + P₃ * d)) =
          Nat.gcd t_a (Nat.gcd p d) ∧
        Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
          (Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d)) =
          Nat.gcd tbar_a (Nat.gcd p d)) ∧
       (Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
          (Nat.gcd (Q₂ * b + P₂ * u_c) (Q₃ * b + P₃ * u_c)) =
          Nat.gcd u_c (Nat.gcd b q) ∧
        Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
          (Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c)) =
          Nat.gcd r_c (Nat.gcd b q))) ∧
      ((Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) = Nat.gcd b d ∧
        Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) = Nat.gcd b d) ∧
       (Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) = Nat.gcd b d ∧
        Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
          (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) = Nat.gcd b d)))) := by
  intro q q_a w_a w_p s_a s_p wbar_a wbar_p sbar_a sbar_p t_a tbar_a
        k_c p_c v_c v_q z_c z_q w_c s_c u_c r_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have h_wbar_p : w_p + wbar_p = Q₂ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₂))
  have h_sbar_p : s_p + sbar_p = Q₃ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₃))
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
  have htbar_pos : 1 ≤ tbar_a := h_jd.1.1.2.1
  have hr_pos : 1 ≤ r_c := h_jd.1.2.2.1
  clear h_jd
  have h_tbar1 : (tbar_a - 1) + 1 = tbar_a := Nat.sub_add_cancel htbar_pos
  have h_rc1 : (r_c - 1) + 1 = r_c := Nat.sub_add_cancel hr_pos
  have h_sh := complementary_unit_remainder_collapse_and_shifted_gcd_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_wbarp : Nat.gcd wbar_p sbar_p = Nat.gcd p (q + 1) := h_sh.1.2.2.1.1.symm
  have h_gcd_vq : Nat.gcd v_q z_q = Nat.gcd (p - 1) q := h_sh.1.2.2.2.2.2.2.1.1.symm
  clear h_sh
  have h_col := cofactor_dvd_wp_sp_collapse_and_bounds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_wp : Nat.gcd w_p s_p = Nat.gcd p q := h_col.1.1.1.symm
  clear h_col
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
  have h_283 := unshifted_cofactor_vectors_unimodular_inversion_and_three_layer_coprimality_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_gcd_u1z_p : Nat.gcd (w_a * b) (s_a * b) = Nat.gcd p (b * q_a) := h_283.2.1.1.1.1.1
  have h_gcd_u1z_a : Nat.gcd (w_a * b) (s_a * b) = b * Nat.gcd a q_a := h_283.2.1.1.1.1.2
  have h_gcd_u2z_p : Nat.gcd (wbar_a * b) (sbar_a * b) = Nat.gcd p (b * (q_a + 1)) := h_283.2.1.1.1.2.1
  have h_gcd_u2z_a : Nat.gcd (wbar_a * b) (sbar_a * b) = b * Nat.gcd a (q_a + 1) := h_283.2.1.1.1.2.2
  have h_gcd_w1z_q : Nat.gcd (w_c * d) (s_c * d) = Nat.gcd q (d * p_c) := h_283.2.1.1.2.1.1
  have h_gcd_w1z_c : Nat.gcd (w_c * d) (s_c * d) = d * Nat.gcd c p_c := h_283.2.1.1.2.1.2
  have h_gcd_w2z_q : Nat.gcd (v_c * d) (z_c * d) = Nat.gcd q (d * k_c) := h_283.2.1.1.2.2.1
  have h_gcd_w2z_c : Nat.gcd (v_c * d) (z_c * d) = d * Nat.gcd c k_c := h_283.2.1.1.2.2.2
  clear h_283
  -- 1. Remainder decompositions and complementary global remainder collapse
  have h_u1z_wbar_w : w_a * b + wbar_p = (t_a + 1) * Q₂ := by
    calc w_a * b + wbar_p
        = Q₂ * t_a + (w_p + wbar_p) := by rw [h_wab]; ring
      _ = Q₂ * t_a + Q₂ := by rw [h_wbar_p]
      _ = (t_a + 1) * Q₂ := by ring
  have h_u1z_wbar_s : s_a * b + sbar_p = (t_a + 1) * Q₃ := by
    calc s_a * b + sbar_p
        = Q₃ * t_a + (s_p + sbar_p) := by rw [h_sab]; ring
      _ = Q₃ * t_a + Q₃ := by rw [h_sbar_p]
      _ = (t_a + 1) * Q₃ := by ring
  have h_u2z_w : wbar_a * b = Q₂ * (tbar_a - 1) + wbar_p := by
    apply Nat.add_right_cancel (m := w_p)
    calc wbar_a * b + w_p
        = Q₂ * tbar_a := h_wbara
      _ = Q₂ * ((tbar_a - 1) + 1) := by rw [h_tbar1]
      _ = Q₂ * (tbar_a - 1) + Q₂ := by ring
      _ = Q₂ * (tbar_a - 1) + (w_p + wbar_p) := by rw [← h_wbar_p]
      _ = (Q₂ * (tbar_a - 1) + wbar_p) + w_p := by ring
  have h_u2z_s : sbar_a * b = Q₃ * (tbar_a - 1) + sbar_p := by
    apply Nat.add_right_cancel (m := s_p)
    calc sbar_a * b + s_p
        = Q₃ * tbar_a := h_sbara
      _ = Q₃ * ((tbar_a - 1) + 1) := by rw [h_tbar1]
      _ = Q₃ * (tbar_a - 1) + Q₃ := by ring
      _ = Q₃ * (tbar_a - 1) + (s_p + sbar_p) := by rw [← h_sbar_p]
      _ = (Q₃ * (tbar_a - 1) + sbar_p) + s_p := by ring
  have h_u2z_wp_w : wbar_a * b + w_p = tbar_a * Q₂ := by rw [h_wbara]; ring
  have h_u2z_wp_s : sbar_a * b + s_p = tbar_a * Q₃ := by rw [h_sbara]; ring
  have h_w1z_vq_w : w_c * d + v_q = (u_c + 1) * P₂ := by
    calc w_c * d + v_q
        = P₂ * u_c + (w_p + v_q) := by rw [h_wcd]; ring
      _ = P₂ * u_c + P₂ := by rw [h_vq_add]
      _ = (u_c + 1) * P₂ := by ring
  have h_w1z_vq_s : s_c * d + z_q = (u_c + 1) * P₃ := by
    calc s_c * d + z_q
        = P₃ * u_c + (s_p + z_q) := by rw [h_scd]; ring
      _ = P₃ * u_c + P₃ := by rw [h_zq_add]
      _ = (u_c + 1) * P₃ := by ring
  have h_w2z_w : v_c * d = P₂ * (r_c - 1) + v_q := by
    apply Nat.add_right_cancel (m := w_p)
    calc v_c * d + w_p
        = P₂ * r_c := h_vcd
      _ = P₂ * ((r_c - 1) + 1) := by rw [h_rc1]
      _ = P₂ * (r_c - 1) + P₂ := by ring
      _ = P₂ * (r_c - 1) + (w_p + v_q) := by rw [← h_vq_add]
      _ = (P₂ * (r_c - 1) + v_q) + w_p := by ring
  have h_w2z_s : z_c * d = P₃ * (r_c - 1) + z_q := by
    apply Nat.add_right_cancel (m := s_p)
    calc z_c * d + s_p
        = P₃ * r_c := h_zcd
      _ = P₃ * ((r_c - 1) + 1) := by rw [h_rc1]
      _ = P₃ * (r_c - 1) + P₃ := by ring
      _ = P₃ * (r_c - 1) + (s_p + z_q) := by rw [← h_zq_add]
      _ = (P₃ * (r_c - 1) + z_q) + s_p := by ring
  have h_w2z_wp_w : v_c * d + w_p = r_c * P₂ := by rw [h_vcd]; ring
  have h_w2z_wp_s : z_c * d + s_p = r_c * P₃ := by rw [h_zcd]; ring
  -- 2. Exact single-vector shifted-remainder joint GCD laws
  have h_gcd_shift_Q : ∀ X Y R S K : ℕ,
      X = Q₂ * K + R → Y = Q₃ * K + S →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd K (Nat.gcd R S) ∧
      Nat.gcd (Nat.gcd X Y) K = Nat.gcd K (Nat.gcd R S) := by
    intro X Y R S K hX hY
    have h_detK : K * P₃ * Q₂ = K * P₂ * Q₃ + K := by
      calc K * P₃ * Q₂ = K * (P₃ * Q₂) := by ring
        _ = K * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = K * P₂ * Q₃ + K := by ring
    have h_eq1 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd K (Nat.gcd R S) := by
      apply Nat.dvd_antisymm
      · have hX_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ X :=
          dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        have hY_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ Y :=
          dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have hR_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ R :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        have hS_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ S :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
        have hKQ₂ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ Q₂ * K :=
          (Nat.dvd_add_left hR_dvd).mp (hX ▸ hX_dvd)
        have hKQ₃ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ Q₃ * K :=
          (Nat.dvd_add_left hS_dvd).mp (hY ▸ hY_dvd)
        have h1 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₃ * Q₂ := by
          have h_eq : K * P₃ * Q₂ = (Q₂ * K) * P₃ := by ring
          rw [h_eq]; exact dvd_mul_of_dvd_left hKQ₂ P₃
        have h2 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₂ * Q₃ := by
          have h_eq : K * P₂ * Q₃ = (Q₃ * K) * P₂ := by ring
          rw [h_eq]; exact dvd_mul_of_dvd_left hKQ₃ P₂
        have hK : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K :=
          (Nat.dvd_add_right h2).mp (h_detK ▸ h1)
        exact Nat.dvd_gcd hK (Nat.gcd_dvd_right _ _)
      · have hK : Nat.gcd K (Nat.gcd R S) ∣ K := Nat.gcd_dvd_left _ _
        have hR : Nat.gcd K (Nat.gcd R S) ∣ R :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        have hS : Nat.gcd K (Nat.gcd R S) ∣ S :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
        have hX_dvd : Nat.gcd K (Nat.gcd R S) ∣ X := by
          rw [hX]; exact dvd_add (dvd_mul_of_dvd_right hK Q₂) hR
        have hY_dvd : Nat.gcd K (Nat.gcd R S) ∣ Y := by
          rw [hY]; exact dvd_add (dvd_mul_of_dvd_right hK Q₃) hS
        exact Nat.dvd_gcd (Nat.dvd_gcd hX_dvd hY_dvd) (Nat.gcd_dvd_right _ _)
    refine ⟨h_eq1, ?_⟩
    apply Nat.dvd_antisymm
    · have hX_dvd : Nat.gcd (Nat.gcd X Y) K ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) K ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hK_dvd : Nat.gcd (Nat.gcd X Y) K ∣ K := Nat.gcd_dvd_right _ _
      have hR : Nat.gcd (Nat.gcd X Y) K ∣ R :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hK_dvd Q₂)).mp (hX ▸ hX_dvd)
      have hS : Nat.gcd (Nat.gcd X Y) K ∣ S :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hK_dvd Q₃)).mp (hY ▸ hY_dvd)
      exact Nat.dvd_gcd hK_dvd (Nat.dvd_gcd hR hS)
    · have hK : Nat.gcd K (Nat.gcd R S) ∣ K := Nat.gcd_dvd_left _ _
      have hXY : Nat.gcd K (Nat.gcd R S) ∣ Nat.gcd X Y :=
        h_eq1 ▸ Nat.gcd_dvd_left (Nat.gcd X Y) (Nat.gcd R S)
      exact Nat.dvd_gcd hXY hK
  have h_gcd_sum_Q : ∀ X Y R S K : ℕ,
      X + R = K * Q₂ → Y + S = K * Q₃ →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd K (Nat.gcd R S) ∧
      Nat.gcd (Nat.gcd X Y) K = Nat.gcd K (Nat.gcd R S) := by
    intro X Y R S K hX hY
    have h_detK : K * P₃ * Q₂ = K * P₂ * Q₃ + K := by
      calc K * P₃ * Q₂ = K * (P₃ * Q₂) := by ring
        _ = K * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = K * P₂ * Q₃ + K := by ring
    have h_eq1 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd K (Nat.gcd R S) := by
      apply Nat.dvd_antisymm
      · have hX_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ X :=
          dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        have hY_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ Y :=
          dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have hR_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ R :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        have hS_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ S :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
        have hKQ₂ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * Q₂ :=
          hX ▸ dvd_add hX_dvd hR_dvd
        have hKQ₃ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * Q₃ :=
          hY ▸ dvd_add hY_dvd hS_dvd
        have h1 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₃ * Q₂ := by
          have h_eq : K * P₃ * Q₂ = (K * Q₂) * P₃ := by ring
          rw [h_eq]; exact dvd_mul_of_dvd_left hKQ₂ P₃
        have h2 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₂ * Q₃ := by
          have h_eq : K * P₂ * Q₃ = (K * Q₃) * P₂ := by ring
          rw [h_eq]; exact dvd_mul_of_dvd_left hKQ₃ P₂
        have hK : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K :=
          (Nat.dvd_add_right h2).mp (h_detK ▸ h1)
        exact Nat.dvd_gcd hK (Nat.gcd_dvd_right _ _)
      · have hK : Nat.gcd K (Nat.gcd R S) ∣ K := Nat.gcd_dvd_left _ _
        have hR : Nat.gcd K (Nat.gcd R S) ∣ R :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        have hS : Nat.gcd K (Nat.gcd R S) ∣ S :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
        have hX_dvd : Nat.gcd K (Nat.gcd R S) ∣ X :=
          (Nat.dvd_add_left hR).mp (hX.symm ▸ dvd_mul_of_dvd_left hK Q₂)
        have hY_dvd : Nat.gcd K (Nat.gcd R S) ∣ Y :=
          (Nat.dvd_add_left hS).mp (hY.symm ▸ dvd_mul_of_dvd_left hK Q₃)
        exact Nat.dvd_gcd (Nat.dvd_gcd hX_dvd hY_dvd) (Nat.gcd_dvd_right _ _)
    refine ⟨h_eq1, ?_⟩
    apply Nat.dvd_antisymm
    · have hX_dvd : Nat.gcd (Nat.gcd X Y) K ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) K ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hK_dvd : Nat.gcd (Nat.gcd X Y) K ∣ K := Nat.gcd_dvd_right _ _
      have hR : Nat.gcd (Nat.gcd X Y) K ∣ R :=
        (Nat.dvd_add_right hX_dvd).mp (hX.symm ▸ dvd_mul_of_dvd_left hK_dvd Q₂)
      have hS : Nat.gcd (Nat.gcd X Y) K ∣ S :=
        (Nat.dvd_add_right hY_dvd).mp (hY.symm ▸ dvd_mul_of_dvd_left hK_dvd Q₃)
      exact Nat.dvd_gcd hK_dvd (Nat.dvd_gcd hR hS)
    · have hK : Nat.gcd K (Nat.gcd R S) ∣ K := Nat.gcd_dvd_left _ _
      have hXY : Nat.gcd K (Nat.gcd R S) ∣ Nat.gcd X Y :=
        h_eq1 ▸ Nat.gcd_dvd_left (Nat.gcd X Y) (Nat.gcd R S)
      exact Nat.dvd_gcd hXY hK
  have h_gcd_shift_P : ∀ X Y R S K : ℕ,
      X = P₂ * K + R → Y = P₃ * K + S →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd K (Nat.gcd R S) ∧
      Nat.gcd (Nat.gcd X Y) K = Nat.gcd K (Nat.gcd R S) := by
    intro X Y R S K hX hY
    have h_detK : K * P₃ * Q₂ = K * P₂ * Q₃ + K := by
      calc K * P₃ * Q₂ = K * (P₃ * Q₂) := by ring
        _ = K * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = K * P₂ * Q₃ + K := by ring
    have h_eq1 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd K (Nat.gcd R S) := by
      apply Nat.dvd_antisymm
      · have hX_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ X :=
          dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        have hY_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ Y :=
          dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have hR_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ R :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        have hS_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ S :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
        have hKP₂ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ P₂ * K :=
          (Nat.dvd_add_left hR_dvd).mp (hX ▸ hX_dvd)
        have hKP₃ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ P₃ * K :=
          (Nat.dvd_add_left hS_dvd).mp (hY ▸ hY_dvd)
        have h1 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₃ * Q₂ := by
          have h_eq : K * P₃ * Q₂ = (P₃ * K) * Q₂ := by ring
          rw [h_eq]; exact dvd_mul_of_dvd_left hKP₃ Q₂
        have h2 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₂ * Q₃ := by
          have h_eq : K * P₂ * Q₃ = (P₂ * K) * Q₃ := by ring
          rw [h_eq]; exact dvd_mul_of_dvd_left hKP₂ Q₃
        have hK : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K :=
          (Nat.dvd_add_right h2).mp (h_detK ▸ h1)
        exact Nat.dvd_gcd hK (Nat.gcd_dvd_right _ _)
      · have hK : Nat.gcd K (Nat.gcd R S) ∣ K := Nat.gcd_dvd_left _ _
        have hR : Nat.gcd K (Nat.gcd R S) ∣ R :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        have hS : Nat.gcd K (Nat.gcd R S) ∣ S :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
        have hX_dvd : Nat.gcd K (Nat.gcd R S) ∣ X := by
          rw [hX]; exact dvd_add (dvd_mul_of_dvd_right hK P₂) hR
        have hY_dvd : Nat.gcd K (Nat.gcd R S) ∣ Y := by
          rw [hY]; exact dvd_add (dvd_mul_of_dvd_right hK P₃) hS
        exact Nat.dvd_gcd (Nat.dvd_gcd hX_dvd hY_dvd) (Nat.gcd_dvd_right _ _)
    refine ⟨h_eq1, ?_⟩
    apply Nat.dvd_antisymm
    · have hX_dvd : Nat.gcd (Nat.gcd X Y) K ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) K ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hK_dvd : Nat.gcd (Nat.gcd X Y) K ∣ K := Nat.gcd_dvd_right _ _
      have hR : Nat.gcd (Nat.gcd X Y) K ∣ R :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hK_dvd P₂)).mp (hX ▸ hX_dvd)
      have hS : Nat.gcd (Nat.gcd X Y) K ∣ S :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hK_dvd P₃)).mp (hY ▸ hY_dvd)
      exact Nat.dvd_gcd hK_dvd (Nat.dvd_gcd hR hS)
    · have hK : Nat.gcd K (Nat.gcd R S) ∣ K := Nat.gcd_dvd_left _ _
      have hXY : Nat.gcd K (Nat.gcd R S) ∣ Nat.gcd X Y :=
        h_eq1 ▸ Nat.gcd_dvd_left (Nat.gcd X Y) (Nat.gcd R S)
      exact Nat.dvd_gcd hXY hK
  have h_gcd_sum_P : ∀ X Y R S K : ℕ,
      X + R = K * P₂ → Y + S = K * P₃ →
      Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd K (Nat.gcd R S) ∧
      Nat.gcd (Nat.gcd X Y) K = Nat.gcd K (Nat.gcd R S) := by
    intro X Y R S K hX hY
    have h_detK : K * P₃ * Q₂ = K * P₂ * Q₃ + K := by
      calc K * P₃ * Q₂ = K * (P₃ * Q₂) := by ring
        _ = K * (Q₃ * P₂ + 1) := by rw [h_det3]
        _ = K * P₂ * Q₃ + K := by ring
    have h_eq1 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) = Nat.gcd K (Nat.gcd R S) := by
      apply Nat.dvd_antisymm
      · have hX_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ X :=
          dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        have hY_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ Y :=
          dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have hR_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ R :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        have hS_dvd : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ S :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
        have hKP₂ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₂ :=
          hX ▸ dvd_add hX_dvd hR_dvd
        have hKP₃ : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₃ :=
          hY ▸ dvd_add hY_dvd hS_dvd
        have h1 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₃ * Q₂ := by
          have h_eq : K * P₃ * Q₂ = (K * P₃) * Q₂ := by ring
          rw [h_eq]; exact dvd_mul_of_dvd_left hKP₃ Q₂
        have h2 : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K * P₂ * Q₃ := by
          have h_eq : K * P₂ * Q₃ = (K * P₂) * Q₃ := by ring
          rw [h_eq]; exact dvd_mul_of_dvd_left hKP₂ Q₃
        have hK : Nat.gcd (Nat.gcd X Y) (Nat.gcd R S) ∣ K :=
          (Nat.dvd_add_right h2).mp (h_detK ▸ h1)
        exact Nat.dvd_gcd hK (Nat.gcd_dvd_right _ _)
      · have hK : Nat.gcd K (Nat.gcd R S) ∣ K := Nat.gcd_dvd_left _ _
        have hR : Nat.gcd K (Nat.gcd R S) ∣ R :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        have hS : Nat.gcd K (Nat.gcd R S) ∣ S :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
        have hX_dvd : Nat.gcd K (Nat.gcd R S) ∣ X :=
          (Nat.dvd_add_left hR).mp (hX.symm ▸ dvd_mul_of_dvd_left hK P₂)
        have hY_dvd : Nat.gcd K (Nat.gcd R S) ∣ Y :=
          (Nat.dvd_add_left hS).mp (hY.symm ▸ dvd_mul_of_dvd_left hK P₃)
        exact Nat.dvd_gcd (Nat.dvd_gcd hX_dvd hY_dvd) (Nat.gcd_dvd_right _ _)
    refine ⟨h_eq1, ?_⟩
    apply Nat.dvd_antisymm
    · have hX_dvd : Nat.gcd (Nat.gcd X Y) K ∣ X :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hY_dvd : Nat.gcd (Nat.gcd X Y) K ∣ Y :=
        dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hK_dvd : Nat.gcd (Nat.gcd X Y) K ∣ K := Nat.gcd_dvd_right _ _
      have hR : Nat.gcd (Nat.gcd X Y) K ∣ R :=
        (Nat.dvd_add_right hX_dvd).mp (hX.symm ▸ dvd_mul_of_dvd_left hK_dvd P₂)
      have hS : Nat.gcd (Nat.gcd X Y) K ∣ S :=
        (Nat.dvd_add_right hY_dvd).mp (hY.symm ▸ dvd_mul_of_dvd_left hK_dvd P₃)
      exact Nat.dvd_gcd hK_dvd (Nat.dvd_gcd hR hS)
    · have hK : Nat.gcd K (Nat.gcd R S) ∣ K := Nat.gcd_dvd_left _ _
      have hXY : Nat.gcd K (Nat.gcd R S) ∣ Nat.gcd X Y :=
        h_eq1 ▸ Nat.gcd_dvd_left (Nat.gcd X Y) (Nat.gcd R S)
      exact Nat.dvd_gcd hXY hK
  have h_u1z_wp : Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd w_p s_p) = Nat.gcd t_a (Nat.gcd p q) ∧
      Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) t_a = Nat.gcd t_a (Nat.gcd p q) := by
    have h := h_gcd_shift_Q _ _ _ _ _ h_wab h_sab
    exact ⟨h.1.trans (by rw [h_gcd_wp]), h.2.trans (by rw [h_gcd_wp])⟩
  have h_u1z_wbarp : Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (t_a + 1) (Nat.gcd p (q + 1)) ∧
      Nat.gcd (Nat.gcd (w_a * b) (s_a * b)) (t_a + 1) = Nat.gcd (t_a + 1) (Nat.gcd p (q + 1)) := by
    have h := h_gcd_sum_Q _ _ _ _ _ h_u1z_wbar_w h_u1z_wbar_s
    exact ⟨h.1.trans (by rw [h_gcd_wbarp]), h.2.trans (by rw [h_gcd_wbarp])⟩
  have h_u2z_wp : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd w_p s_p) =
      Nat.gcd tbar_a (Nat.gcd p q) ∧
      Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) tbar_a = Nat.gcd tbar_a (Nat.gcd p q) := by
    have h := h_gcd_sum_Q _ _ _ _ _ h_u2z_wp_w h_u2z_wp_s
    exact ⟨h.1.trans (by rw [h_gcd_wp]), h.2.trans (by rw [h_gcd_wp])⟩
  have h_u2z_wbarp : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (Nat.gcd wbar_p sbar_p) =
      Nat.gcd (tbar_a - 1) (Nat.gcd p (q + 1)) ∧
      Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b)) (tbar_a - 1) =
      Nat.gcd (tbar_a - 1) (Nat.gcd p (q + 1)) := by
    have h := h_gcd_shift_Q _ _ _ _ _ h_u2z_w h_u2z_s
    exact ⟨h.1.trans (by rw [h_gcd_wbarp]), h.2.trans (by rw [h_gcd_wbarp])⟩
  have h_w1z_wp : Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd w_p s_p) = Nat.gcd u_c (Nat.gcd p q) ∧
      Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) u_c = Nat.gcd u_c (Nat.gcd p q) := by
    have h := h_gcd_shift_P _ _ _ _ _ h_wcd h_scd
    exact ⟨h.1.trans (by rw [h_gcd_wp]), h.2.trans (by rw [h_gcd_wp])⟩
  have h_w1z_vq : Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (Nat.gcd v_q z_q) =
      Nat.gcd (u_c + 1) (Nat.gcd (p - 1) q) ∧
      Nat.gcd (Nat.gcd (w_c * d) (s_c * d)) (u_c + 1) = Nat.gcd (u_c + 1) (Nat.gcd (p - 1) q) := by
    have h := h_gcd_sum_P _ _ _ _ _ h_w1z_vq_w h_w1z_vq_s
    exact ⟨h.1.trans (by rw [h_gcd_vq]), h.2.trans (by rw [h_gcd_vq])⟩
  have h_w2z_wp : Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd w_p s_p) = Nat.gcd r_c (Nat.gcd p q) ∧
      Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) r_c = Nat.gcd r_c (Nat.gcd p q) := by
    have h := h_gcd_sum_P _ _ _ _ _ h_w2z_wp_w h_w2z_wp_s
    exact ⟨h.1.trans (by rw [h_gcd_wp]), h.2.trans (by rw [h_gcd_wp])⟩
  have h_w2z_vq : Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (Nat.gcd v_q z_q) =
      Nat.gcd (r_c - 1) (Nat.gcd (p - 1) q) ∧
      Nat.gcd (Nat.gcd (v_c * d) (z_c * d)) (r_c - 1) = Nat.gcd (r_c - 1) (Nat.gcd (p - 1) q) := by
    have h := h_gcd_shift_P _ _ _ _ _ h_w2z_w h_w2z_s
    exact ⟨h.1.trans (by rw [h_gcd_vq]), h.2.trans (by rw [h_gcd_vq])⟩
  -- 3. Cross-domain lattice decompositions and exact cross-domain joint GCD laws
  have h_u1z_w2z_w : w_a * b + v_c * d = Q₂ * t_a + P₂ * r_c := by
    calc w_a * b + v_c * d
        = (Q₂ * t_a + w_p) + v_c * d := by rw [h_wab]
      _ = Q₂ * t_a + (v_c * d + w_p) := by ring
      _ = Q₂ * t_a + P₂ * r_c := by rw [h_vcd]
  have h_u1z_w2z_s : s_a * b + z_c * d = Q₃ * t_a + P₃ * r_c := by
    calc s_a * b + z_c * d
        = (Q₃ * t_a + s_p) + z_c * d := by rw [h_sab]
      _ = Q₃ * t_a + (z_c * d + s_p) := by ring
      _ = Q₃ * t_a + P₃ * r_c := by rw [h_zcd]
  have h_u2z_w1z_w : wbar_a * b + w_c * d = Q₂ * tbar_a + P₂ * u_c := by
    calc wbar_a * b + w_c * d
        = wbar_a * b + (P₂ * u_c + w_p) := by rw [h_wcd]
      _ = (wbar_a * b + w_p) + P₂ * u_c := by ring
      _ = Q₂ * tbar_a + P₂ * u_c := by rw [h_wbara]
  have h_u2z_w1z_s : sbar_a * b + s_c * d = Q₃ * tbar_a + P₃ * u_c := by
    calc sbar_a * b + s_c * d
        = sbar_a * b + (P₃ * u_c + s_p) := by rw [h_scd]
      _ = (sbar_a * b + s_p) + P₃ * u_c := by ring
      _ = Q₃ * tbar_a + P₃ * u_c := by rw [h_sbara]
  have h_u1z_w1z_w : w_a * b + w_c * d = (Q₂ * t_a + P₂ * u_c) + 2 * w_p := by
    calc w_a * b + w_c * d
        = (Q₂ * t_a + w_p) + (P₂ * u_c + w_p) := by rw [h_wab, h_wcd]
      _ = (Q₂ * t_a + P₂ * u_c) + 2 * w_p := by ring
  have h_u1z_w1z_s : s_a * b + s_c * d = (Q₃ * t_a + P₃ * u_c) + 2 * s_p := by
    calc s_a * b + s_c * d
        = (Q₃ * t_a + s_p) + (P₃ * u_c + s_p) := by rw [h_sab, h_scd]
      _ = (Q₃ * t_a + P₃ * u_c) + 2 * s_p := by ring
  have h_u2z_w2z_w : (wbar_a * b + v_c * d) + 2 * w_p = Q₂ * tbar_a + P₂ * r_c := by
    calc (wbar_a * b + v_c * d) + 2 * w_p
        = (wbar_a * b + w_p) + (v_c * d + w_p) := by ring
      _ = Q₂ * tbar_a + P₂ * r_c := by rw [h_wbara, h_vcd]
  have h_u2z_w2z_s : (sbar_a * b + z_c * d) + 2 * s_p = Q₃ * tbar_a + P₃ * r_c := by
    calc (sbar_a * b + z_c * d) + 2 * s_p
        = (sbar_a * b + s_p) + (z_c * d + s_p) := by ring
      _ = Q₃ * tbar_a + P₃ * r_c := by rw [h_sbara, h_zcd]
  have h_u1_dvd_p : Nat.gcd (w_a * b) (s_a * b) ∣ p :=
    h_gcd_u1z_p.symm ▸ Nat.gcd_dvd_left p (b * q_a)
  have h_u2_dvd_p : Nat.gcd (wbar_a * b) (sbar_a * b) ∣ p :=
    h_gcd_u2z_p.symm ▸ Nat.gcd_dvd_left p (b * (q_a + 1))
  have h_w1_dvd_q : Nat.gcd (w_c * d) (s_c * d) ∣ q :=
    h_gcd_w1z_q.symm ▸ Nat.gcd_dvd_left q (d * p_c)
  have h_w2_dvd_q : Nat.gcd (v_c * d) (z_c * d) ∣ q :=
    h_gcd_w2z_q.symm ▸ Nat.gcd_dvd_left q (d * k_c)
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
  have h_cd_11 := h_cross_gcd _ _ _ _ h_u1_dvd_p h_w1_dvd_q
    (h_gcd_wp ▸ h_u1z_wp.1) (h_gcd_wp ▸ h_w1z_wp.1)
  have h_cd_22 := h_cross_gcd _ _ _ _ h_u2_dvd_p h_w2_dvd_q
    (h_gcd_wp ▸ h_u2z_wp.1) (h_gcd_wp ▸ h_w2z_wp.1)
  have h_cd_12 := h_cross_gcd _ _ _ _ h_u1_dvd_p h_w2_dvd_q
    (h_gcd_wp ▸ h_u1z_wp.1) (h_gcd_wp ▸ h_w2z_wp.1)
  have h_cd_21 := h_cross_gcd _ _ _ _ h_u2_dvd_p h_w1_dvd_q
    (h_gcd_wp ▸ h_u2z_wp.1) (h_gcd_wp ▸ h_w1z_wp.1)
  -- 4. Exact joint GCDs with unshifted corners R₁, R₂, V₁, V₂, edge-sums E₁, E₂, F₁, F₂, and M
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
  have h_corner_u : ∀ U T R : ℕ,
      Nat.gcd U T = Nat.gcd T (Nat.gcd p q) →
      Nat.gcd U (Nat.gcd (Q₂ * T + P₂ * R) (Q₃ * T + P₃ * R)) =
        Nat.gcd (Nat.gcd T R) (Nat.gcd p q) := by
    intro U T R hUT
    rw [h_gcd_sl2, ← Nat.gcd_assoc, hUT, Nat.gcd_assoc, Nat.gcd_comm (Nat.gcd p q) R,
        ← Nat.gcd_assoc]
  have h_corner_w : ∀ W T R : ℕ,
      Nat.gcd W R = Nat.gcd R (Nat.gcd p q) →
      Nat.gcd W (Nat.gcd (Q₂ * T + P₂ * R) (Q₃ * T + P₃ * R)) =
        Nat.gcd (Nat.gcd T R) (Nat.gcd p q) := by
    intro W T R hWR
    rw [h_gcd_sl2, Nat.gcd_comm T R, ← Nat.gcd_assoc, hWR, Nat.gcd_assoc,
        Nat.gcd_comm (Nat.gcd p q) T, ← Nat.gcd_assoc, Nat.gcd_comm R T]
  have h_c_u1_r1 := h_corner_u _ t_a u_c h_u1z_wp.2
  have h_c_w1_r1 := h_corner_w _ t_a u_c h_w1z_wp.2
  have h_c_u2_r2 := h_corner_u _ tbar_a r_c h_u2z_wp.2
  have h_c_w2_r2 := h_corner_w _ tbar_a r_c h_w2z_wp.2
  have h_c_u1_v1 := h_corner_u _ t_a r_c h_u1z_wp.2
  have h_c_w2_v1 := h_corner_w _ t_a r_c h_w2z_wp.2
  have h_c_u2_v2 := h_corner_u _ tbar_a u_c h_u2z_wp.2
  have h_c_w1_v2 := h_corner_w _ tbar_a u_c h_w1z_wp.2
  have h_d_dvd_q : d ∣ q := ⟨c, by rw [hq_fac]; ring⟩
  have h_b_dvd_p : b ∣ p := ⟨a, by rw [hp_fac]; ring⟩
  have h_gcd_pq_d : Nat.gcd (Nat.gcd p q) d = Nat.gcd p d := by
    rw [Nat.gcd_assoc, Nat.gcd_eq_right h_d_dvd_q]
  have h_gcd_b_pq : Nat.gcd b (Nat.gcd p q) = Nat.gcd b q := by
    rw [← Nat.gcd_assoc, Nat.gcd_eq_left h_b_dvd_p]
  have h_e1_gcd : Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
      (Nat.gcd (Q₂ * t_a + P₂ * d) (Q₃ * t_a + P₃ * d)) = Nat.gcd t_a (Nat.gcd p d) := by
    rw [h_gcd_sl2, ← Nat.gcd_assoc, h_u1z_wp.2, Nat.gcd_assoc, h_gcd_pq_d]
  have h_e2_gcd : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
      (Nat.gcd (Q₂ * tbar_a + P₂ * d) (Q₃ * tbar_a + P₃ * d)) = Nat.gcd tbar_a (Nat.gcd p d) := by
    rw [h_gcd_sl2, ← Nat.gcd_assoc, h_u2z_wp.2, Nat.gcd_assoc, h_gcd_pq_d]
  have h_f1_gcd : Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
      (Nat.gcd (Q₂ * b + P₂ * u_c) (Q₃ * b + P₃ * u_c)) = Nat.gcd u_c (Nat.gcd b q) := by
    rw [h_gcd_sl2, Nat.gcd_comm b u_c, ← Nat.gcd_assoc, h_w1z_wp.2, Nat.gcd_assoc,
        Nat.gcd_comm (Nat.gcd p q) b, h_gcd_b_pq]
  have h_f2_gcd : Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
      (Nat.gcd (Q₂ * b + P₂ * r_c) (Q₃ * b + P₃ * r_c)) = Nat.gcd r_c (Nat.gcd b q) := by
    rw [h_gcd_sl2, Nat.gcd_comm b r_c, ← Nat.gcd_assoc, h_w2z_wp.2, Nat.gcd_assoc,
        Nat.gcd_comm (Nat.gcd p q) b, h_gcd_b_pq]
  have h_m_u1 : Nat.gcd (Nat.gcd (w_a * b) (s_a * b))
      (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) = Nat.gcd b d := by
    rw [h_gcd_sl2, h_gcd_u1z_a]
    exact Nat.gcd_eq_right (dvd_trans (Nat.gcd_dvd_left b d) (dvd_mul_right b _))
  have h_m_u2 : Nat.gcd (Nat.gcd (wbar_a * b) (sbar_a * b))
      (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) = Nat.gcd b d := by
    rw [h_gcd_sl2, h_gcd_u2z_a]
    exact Nat.gcd_eq_right (dvd_trans (Nat.gcd_dvd_left b d) (dvd_mul_right b _))
  have h_m_w1 : Nat.gcd (Nat.gcd (w_c * d) (s_c * d))
      (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) = Nat.gcd b d := by
    rw [h_gcd_sl2, h_gcd_w1z_c]
    exact Nat.gcd_eq_right (dvd_trans (Nat.gcd_dvd_right b d) (dvd_mul_right d _))
  have h_m_w2 : Nat.gcd (Nat.gcd (v_c * d) (z_c * d))
      (Nat.gcd (Q₂ * b + P₂ * d) (Q₃ * b + P₃ * d)) = Nat.gcd b d := by
    rw [h_gcd_sl2, h_gcd_w2z_c]
    exact Nat.gcd_eq_right (dvd_trans (Nat.gcd_dvd_right b d) (dvd_mul_right d _))
  exact ⟨⟨⟨⟨⟨h_wab, h_sab⟩, ⟨h_u1z_wbar_w, h_u1z_wbar_s⟩⟩,
           ⟨⟨h_u2z_w, h_u2z_s⟩, ⟨h_u2z_wp_w, h_u2z_wp_s⟩⟩⟩,
          ⟨⟨⟨h_wcd, h_scd⟩, ⟨h_w1z_vq_w, h_w1z_vq_s⟩⟩,
           ⟨⟨h_w2z_w, h_w2z_s⟩, ⟨h_w2z_wp_w, h_w2z_wp_s⟩⟩⟩⟩,
        ⟨⟨⟨h_u1z_wp, h_u1z_wbarp⟩, ⟨h_u2z_wp, h_u2z_wbarp⟩⟩,
         ⟨⟨h_w1z_wp, h_w1z_vq⟩, ⟨h_w2z_wp, h_w2z_vq⟩⟩⟩,
        ⟨⟨⟨⟨h_u1z_w2z_w, h_u1z_w2z_s⟩, ⟨h_u2z_w1z_w, h_u2z_w1z_s⟩⟩,
          ⟨⟨h_u1z_w1z_w, h_u1z_w1z_s⟩, ⟨h_u2z_w2z_w, h_u2z_w2z_s⟩⟩⟩,
         ⟨⟨h_cd_11, h_cd_22⟩, ⟨h_cd_12, h_cd_21⟩⟩⟩,
        ⟨⟨⟨⟨h_c_u1_r1, h_c_w1_r1⟩, ⟨h_c_u2_r2, h_c_w2_r2⟩⟩,
          ⟨⟨h_c_u1_v1, h_c_w2_v1⟩, ⟨h_c_u2_v2, h_c_w1_v2⟩⟩⟩,
         ⟨⟨⟨h_e1_gcd, h_e2_gcd⟩, ⟨h_f1_gcd, h_f2_gcd⟩⟩,
          ⟨⟨h_m_u1, h_m_u2⟩, ⟨h_m_w1, h_m_w2⟩⟩⟩⟩⟩

/-- **Unshifted Cofactor Vectors Cross-Determinants and Midpoint Relations (Theorem 285)**:
For any `p < Q₃` with `¬ Q₂ ∣ p`, `p = a * b`, and `q = ⌊α * p⌋₊ = c * d`, let
`U₁⁰ = (w_a * b, s_a * b)`, `U₂⁰ = (wbar_a * b, sbar_a * b)`,
`W₁⁰ = (w_c * d, s_c * d)`, `W₂⁰ = (v_c * d, z_c * d)`:
1. **Convergent Cross-Determinants and Universal Lattice Cross-Determinants**:
   - `(s_a * b) * Q₂ = (w_a * b) * Q₃ + p`, `(s_a * b) * P₂ = (w_a * b) * P₃ + b * q_a`,
     and for all `u, v : ℕ`: `(s_a * b) * (Q₂ * u + P₂ * v) = (w_a * b) * (Q₃ * u + P₃ * v) + p * u + b * q_a * v`,
   - `(wbar_a * b) * Q₃ = (sbar_a * b) * Q₂ + p`, `(wbar_a * b) * P₃ = (sbar_a * b) * P₂ + b * (q_a + 1)`,
     and for all `u, v : ℕ`: `(wbar_a * b) * (Q₃ * u + P₃ * v) = (sbar_a * b) * (Q₂ * u + P₂ * v) + p * u + b * (q_a + 1) * v`,
   - `(s_c * d) * Q₂ = (w_c * d) * Q₃ + d * p_c`, `(s_c * d) * P₂ = (w_c * d) * P₃ + q`,
     and for all `u, v : ℕ`: `(s_c * d) * (Q₂ * u + P₂ * v) = (w_c * d) * (Q₃ * u + P₃ * v) + d * p_c * u + q * v`,
   - `(v_c * d) * Q₃ = (z_c * d) * Q₂ + d * k_c`, `(v_c * d) * P₃ = (z_c * d) * P₂ + q`,
     and for all `u, v : ℕ`: `(v_c * d) * (Q₃ * u + P₃ * v) = (z_c * d) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v`.
2. **Opposite-Pair Sums, Opposite-Pair Cross-Determinants, and Midpoint Decomposition**:
   - `U₁⁰ + U₂⁰ = (Q₂ * b, Q₃ * b)` and `W₁⁰ + W₂⁰ = (P₂ * d, P₃ * d)`,
   - `(U₁⁰ + U₂⁰) + (W₁⁰ + W₂⁰) = M = (Q₂ * b + P₂ * d, Q₃ * b + P₃ * d)`,
   - `(s_a * b) * (wbar_a * b) = (w_a * b) * (sbar_a * b) + b * p`,
   - `(s_c * d) * (v_c * d) = (w_c * d) * (z_c * d) + d * q`.
3. **Cross-Domain Cross-Determinants of `(U₁⁰, W₁⁰), (U₂⁰, W₁⁰), (U₁⁰, W₂⁰), (U₂⁰, W₂⁰)`**:
   - `(w_a * b) * (s_c * d) + (b * q_a) * (d * p_c) = (s_a * b) * (w_c * d) + p * q` and
     `(w_a * b) * (s_c * d) + b * q_a * u_c = (s_a * b) * (w_c * d) + p * t_a`,
   - `(wbar_a * b) * (s_c * d) + p * q = (sbar_a * b) * (w_c * d) + (b * (q_a + 1)) * (d * p_c)` and
     `(wbar_a * b) * (s_c * d) = (sbar_a * b) * (w_c * d) + p * tbar_a + b * (q_a + 1) * u_c`,
   - `(s_a * b) * (v_c * d) + (b * q_a) * (d * k_c) = (w_a * b) * (z_c * d) + p * q` and
     `(s_a * b) * (v_c * d) = (w_a * b) * (z_c * d) + p * t_a + b * q_a * r_c`,
   - `(wbar_a * b) * (z_c * d) + (b * (q_a + 1)) * (d * k_c) = (sbar_a * b) * (v_c * d) + p * q` and
     `(wbar_a * b) * (z_c * d) + p * tbar_a = (sbar_a * b) * (v_c * d) + b * (q_a + 1) * r_c`.
4. **Edge-Sum Decompositions and Cross-Determinants with Midpoint `M`**:
   - `U₁⁰ + (P₂ * d, P₃ * d) = E₁ + (w_p, s_p)` and `U₂⁰ + (w_p, s_p) + (P₂ * d, P₃ * d) = E₂`,
   - `W₁⁰ + (Q₂ * b, Q₃ * b) = F₁ + (w_p, s_p)` and `W₂⁰ + (w_p, s_p) + (Q₂ * b, Q₃ * b) = F₂`,
   - `(s_a * b) * (Q₂ * b + P₂ * d) = (w_a * b) * (Q₃ * b + P₃ * d) + b * (p + d * q_a)`,
   - `(wbar_a * b) * (Q₃ * b + P₃ * d) = (sbar_a * b) * (Q₂ * b + P₂ * d) + b * (p + d * (q_a + 1))`,
   - `(s_c * d) * (Q₂ * b + P₂ * d) = (w_c * d) * (Q₃ * b + P₃ * d) + d * (b * p_c + q)`,
   - `(v_c * d) * (Q₃ * b + P₃ * d) = (z_c * d) * (Q₂ * b + P₂ * d) + d * (b * k_c + q)`. -/
theorem unshifted_cofactor_vectors_cross_determinants_and_midpoint_relations_of_lt_Q₃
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
    -- 1. Convergent cross-determinants and universal lattice cross-determinants
    ((((s_a * b) * Q₂ = (w_a * b) * Q₃ + p ∧
       (s_a * b) * P₂ = (w_a * b) * P₃ + b * q_a ∧
       ∀ u v : ℕ,
         (s_a * b) * (Q₂ * u + P₂ * v) = (w_a * b) * (Q₃ * u + P₃ * v) + p * u + b * q_a * v) ∧
      ((wbar_a * b) * Q₃ = (sbar_a * b) * Q₂ + p ∧
       (wbar_a * b) * P₃ = (sbar_a * b) * P₂ + b * (q_a + 1) ∧
       ∀ u v : ℕ,
         (wbar_a * b) * (Q₃ * u + P₃ * v) =
           (sbar_a * b) * (Q₂ * u + P₂ * v) + p * u + b * (q_a + 1) * v)) ∧
     (((s_c * d) * Q₂ = (w_c * d) * Q₃ + d * p_c ∧
       (s_c * d) * P₂ = (w_c * d) * P₃ + q ∧
       ∀ u v : ℕ,
         (s_c * d) * (Q₂ * u + P₂ * v) = (w_c * d) * (Q₃ * u + P₃ * v) + d * p_c * u + q * v) ∧
      ((v_c * d) * Q₃ = (z_c * d) * Q₂ + d * k_c ∧
       (v_c * d) * P₃ = (z_c * d) * P₂ + q ∧
       ∀ u v : ℕ,
         (v_c * d) * (Q₃ * u + P₃ * v) = (z_c * d) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v))) ∧
    -- 2. Opposite-pair sums, opposite-pair cross-determinants, and midpoint decomposition
    (((w_a * b + wbar_a * b = Q₂ * b ∧
       s_a * b + sbar_a * b = Q₃ * b) ∧
      (w_c * d + v_c * d = P₂ * d ∧
       s_c * d + z_c * d = P₃ * d)) ∧
     (((w_a * b + wbar_a * b) + (w_c * d + v_c * d) = Q₂ * b + P₂ * d ∧
       (s_a * b + sbar_a * b) + (s_c * d + z_c * d) = Q₃ * b + P₃ * d) ∧
      ((s_a * b) * (wbar_a * b) = (w_a * b) * (sbar_a * b) + b * p ∧
       (s_c * d) * (v_c * d) = (w_c * d) * (z_c * d) + d * q))) ∧
    -- 3. Cross-domain cross-determinants of (U₁⁰, W₁⁰), (U₂⁰, W₁⁰), (U₁⁰, W₂⁰), (U₂⁰, W₂⁰)
    ((((w_a * b) * (s_c * d) + (b * q_a) * (d * p_c) = (s_a * b) * (w_c * d) + p * q ∧
       (w_a * b) * (s_c * d) + b * q_a * u_c = (s_a * b) * (w_c * d) + p * t_a) ∧
      ((wbar_a * b) * (s_c * d) + p * q = (sbar_a * b) * (w_c * d) + (b * (q_a + 1)) * (d * p_c) ∧
       (wbar_a * b) * (s_c * d) = (sbar_a * b) * (w_c * d) + p * tbar_a + b * (q_a + 1) * u_c)) ∧
     (((s_a * b) * (v_c * d) + (b * q_a) * (d * k_c) = (w_a * b) * (z_c * d) + p * q ∧
       (s_a * b) * (v_c * d) = (w_a * b) * (z_c * d) + p * t_a + b * q_a * r_c) ∧
      ((wbar_a * b) * (z_c * d) + (b * (q_a + 1)) * (d * k_c) = (sbar_a * b) * (v_c * d) + p * q ∧
       (wbar_a * b) * (z_c * d) + p * tbar_a = (sbar_a * b) * (v_c * d) + b * (q_a + 1) * r_c))) ∧
    -- 4. Edge-sum decompositions and cross-determinants with midpoint M
    ((((w_a * b + P₂ * d = (Q₂ * t_a + P₂ * d) + w_p ∧
        s_a * b + P₃ * d = (Q₃ * t_a + P₃ * d) + s_p) ∧
       (wbar_a * b + w_p + P₂ * d = Q₂ * tbar_a + P₂ * d ∧
        sbar_a * b + s_p + P₃ * d = Q₃ * tbar_a + P₃ * d)) ∧
      ((w_c * d + Q₂ * b = (Q₂ * b + P₂ * u_c) + w_p ∧
        s_c * d + Q₃ * b = (Q₃ * b + P₃ * u_c) + s_p) ∧
       (v_c * d + w_p + Q₂ * b = Q₂ * b + P₂ * r_c ∧
        z_c * d + s_p + Q₃ * b = Q₃ * b + P₃ * r_c))) ∧
     (((s_a * b) * (Q₂ * b + P₂ * d) = (w_a * b) * (Q₃ * b + P₃ * d) + b * (p + d * q_a) ∧
       (wbar_a * b) * (Q₃ * b + P₃ * d) =
         (sbar_a * b) * (Q₂ * b + P₂ * d) + b * (p + d * (q_a + 1))) ∧
      ((s_c * d) * (Q₂ * b + P₂ * d) = (w_c * d) * (Q₃ * b + P₃ * d) + d * (b * p_c + q) ∧
       (v_c * d) * (Q₃ * b + P₃ * d) = (z_c * d) * (Q₂ * b + P₂ * d) + d * (b * k_c + q)))) := by
  intro q q_a w_a w_p s_a s_p wbar_a sbar_a t_a tbar_a
        k_c p_c v_c z_c w_c s_c u_c r_c hq_fac
  have hQ₃ : 0 < Q₃ := lt_of_lt_of_le hQ₂ hQ₂_le_Q₃
  have hP₂ : 0 < P₂ := lt_of_lt_of_le hQ₂ hQ₂_le_P₂
  have hP₃ : 0 < P₃ := by
    by_contra h_le
    have h0 : P₃ = 0 := Nat.le_zero.mp ( Nat.not_lt.mp h_le )
    have h_det0 : 0 = Q₃ * P₂ + 1 := by
      calc 0 = 0 * Q₂ := by ring
        _ = P₃ * Q₂ := by rw [h0]
        _ = Q₃ * P₂ + 1 := h_det3
    exact Nat.succ_ne_zero (Q₃ * P₂) h_det0.symm
  have h_wbar_a : w_a + wbar_a = Q₂ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₂))
  have h_sbar_a : s_a + sbar_a = Q₃ := Nat.add_sub_of_le (le_of_lt (Nat.mod_lt _ hQ₃))
  have h_wc_vc : w_c + v_c = P₂ := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hP₂))
  have h_sc_zc : s_c + z_c = P₃ := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hP₃))
  have h_opp_u_w : w_a * b + wbar_a * b = Q₂ * b := by
    calc w_a * b + wbar_a * b
        = (w_a + wbar_a) * b := by ring
      _ = Q₂ * b := by rw [h_wbar_a]
  have h_opp_u_s : s_a * b + sbar_a * b = Q₃ * b := by
    calc s_a * b + sbar_a * b
        = (s_a + sbar_a) * b := by ring
      _ = Q₃ * b := by rw [h_sbar_a]
  have h_opp_w_w : w_c * d + v_c * d = P₂ * d := by
    calc w_c * d + v_c * d
        = (w_c + v_c) * d := by ring
      _ = P₂ * d := by rw [h_wc_vc]
  have h_opp_w_s : s_c * d + z_c * d = P₃ * d := by
    calc s_c * d + z_c * d
        = (s_c + z_c) * d := by ring
      _ = P₃ * d := by rw [h_sc_zc]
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
  have h_284 := unshifted_cofactor_vectors_global_remainder_and_corner_edge_gcds_of_lt_Q₃
    hQ₂ hQ₂_le_P₂ hQ₂_le_Q₃ hα_lo hα_hi h_det3 hp_lt hp_ndvd hb_pos hp_fac hd_pos hq_fac
  have h_wab : w_a * b = Q₂ * t_a + w_p := h_284.1.1.1.1.1
  have h_sab : s_a * b = Q₃ * t_a + s_p := h_284.1.1.1.1.2
  have h_wbara : wbar_a * b + w_p = tbar_a * Q₂ := h_284.1.1.2.2.1
  have h_sbara : sbar_a * b + s_p = tbar_a * Q₃ := h_284.1.1.2.2.2
  have h_wcd : w_c * d = P₂ * u_c + w_p := h_284.1.2.1.1.1
  have h_scd : s_c * d = P₃ * u_c + s_p := h_284.1.2.1.1.2
  have h_vcd : v_c * d + w_p = r_c * P₂ := h_284.1.2.2.2.1
  have h_zcd : z_c * d + s_p = r_c * P₃ := h_284.1.2.2.2.2
  have h_u1z_w2z_w : w_a * b + v_c * d = Q₂ * t_a + P₂ * r_c := h_284.2.2.1.1.1.1.1
  have h_u1z_w2z_s : s_a * b + z_c * d = Q₃ * t_a + P₃ * r_c := h_284.2.2.1.1.1.1.2
  have h_u2z_w1z_w : wbar_a * b + w_c * d = Q₂ * tbar_a + P₂ * u_c := h_284.2.2.1.1.1.2.1
  have h_u2z_w1z_s : sbar_a * b + s_c * d = Q₃ * tbar_a + P₃ * u_c := h_284.2.2.1.1.1.2.2
  clear h_284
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
  -- 1. Convergent cross-determinants and universal lattice cross-determinants
  have h_u1_detQ : (s_a * b) * Q₂ = (w_a * b) * Q₃ + p := by
    apply Nat.add_right_cancel (m := b * q_a * Q₂ * Q₃)
    calc (s_a * b) * Q₂ + b * q_a * Q₂ * Q₃
        = (s_a * b + b * q_a * Q₃) * Q₂ := by ring
      _ = (p * P₃) * Q₂ := by rw [h_u1z_inv2]
      _ = p * (P₃ * Q₂) := by ring
      _ = p * (Q₃ * P₂ + 1) := by rw [h_det3]
      _ = (p * P₂) * Q₃ + p := by ring
      _ = (w_a * b + b * q_a * Q₂) * Q₃ + p := by rw [← h_u1z_inv1]
      _ = ((w_a * b) * Q₃ + p) + b * q_a * Q₂ * Q₃ := by ring
  have h_u1_detP : (s_a * b) * P₂ = (w_a * b) * P₃ + b * q_a := by
    apply Nat.add_right_cancel (m := b * q_a * Q₃ * P₂)
    calc (s_a * b) * P₂ + b * q_a * Q₃ * P₂
        = (s_a * b + b * q_a * Q₃) * P₂ := by ring
      _ = (p * P₃) * P₂ := by rw [h_u1z_inv2]
      _ = (p * P₂) * P₃ := by ring
      _ = (w_a * b + b * q_a * Q₂) * P₃ := by rw [← h_u1z_inv1]
      _ = (w_a * b) * P₃ + b * q_a * (P₃ * Q₂) := by ring
      _ = (w_a * b) * P₃ + b * q_a * (Q₃ * P₂ + 1) := by rw [h_det3]
      _ = ((w_a * b) * P₃ + b * q_a) + b * q_a * Q₃ * P₂ := by ring
  have h_u1_lat : ∀ u v : ℕ,
      (s_a * b) * (Q₂ * u + P₂ * v) = (w_a * b) * (Q₃ * u + P₃ * v) + p * u + b * q_a * v := by
    intro u v
    calc (s_a * b) * (Q₂ * u + P₂ * v)
        = ((s_a * b) * Q₂) * u + ((s_a * b) * P₂) * v := by ring
      _ = ((w_a * b) * Q₃ + p) * u + ((w_a * b) * P₃ + b * q_a) * v := by
          rw [h_u1_detQ, h_u1_detP]
      _ = (w_a * b) * (Q₃ * u + P₃ * v) + p * u + b * q_a * v := by ring
  have h_u2_detQ : (wbar_a * b) * Q₃ = (sbar_a * b) * Q₂ + p := by
    apply Nat.add_right_cancel (m := p * Q₃ * P₂)
    calc (wbar_a * b) * Q₃ + p * Q₃ * P₂
        = (wbar_a * b + p * P₂) * Q₃ := by ring
      _ = (b * (q_a + 1) * Q₂) * Q₃ := by rw [h_u2z_inv1]
      _ = (b * (q_a + 1) * Q₃) * Q₂ := by ring
      _ = (sbar_a * b + p * P₃) * Q₂ := by rw [← h_u2z_inv2]
      _ = (sbar_a * b) * Q₂ + p * (P₃ * Q₂) := by ring
      _ = (sbar_a * b) * Q₂ + p * (Q₃ * P₂ + 1) := by rw [h_det3]
      _ = ((sbar_a * b) * Q₂ + p) + p * Q₃ * P₂ := by ring
  have h_u2_detP : (wbar_a * b) * P₃ = (sbar_a * b) * P₂ + b * (q_a + 1) := by
    apply Nat.add_right_cancel (m := p * P₂ * P₃)
    calc (wbar_a * b) * P₃ + p * P₂ * P₃
        = (wbar_a * b + p * P₂) * P₃ := by ring
      _ = (b * (q_a + 1) * Q₂) * P₃ := by rw [h_u2z_inv1]
      _ = b * (q_a + 1) * (P₃ * Q₂) := by ring
      _ = b * (q_a + 1) * (Q₃ * P₂ + 1) := by rw [h_det3]
      _ = (b * (q_a + 1) * Q₃) * P₂ + b * (q_a + 1) := by ring
      _ = (sbar_a * b + p * P₃) * P₂ + b * (q_a + 1) := by rw [← h_u2z_inv2]
      _ = ((sbar_a * b) * P₂ + b * (q_a + 1)) + p * P₂ * P₃ := by ring
  have h_u2_lat : ∀ u v : ℕ,
      (wbar_a * b) * (Q₃ * u + P₃ * v) =
        (sbar_a * b) * (Q₂ * u + P₂ * v) + p * u + b * (q_a + 1) * v := by
    intro u v
    calc (wbar_a * b) * (Q₃ * u + P₃ * v)
        = ((wbar_a * b) * Q₃) * u + ((wbar_a * b) * P₃) * v := by ring
      _ = ((sbar_a * b) * Q₂ + p) * u + ((sbar_a * b) * P₂ + b * (q_a + 1)) * v := by
          rw [h_u2_detQ, h_u2_detP]
      _ = (sbar_a * b) * (Q₂ * u + P₂ * v) + p * u + b * (q_a + 1) * v := by ring
  have h_w1_detQ : (s_c * d) * Q₂ = (w_c * d) * Q₃ + d * p_c := by
    apply Nat.add_right_cancel (m := q * Q₂ * Q₃)
    calc (s_c * d) * Q₂ + q * Q₂ * Q₃
        = (s_c * d + q * Q₃) * Q₂ := by ring
      _ = (d * p_c * P₃) * Q₂ := by rw [h_w1z_inv2]
      _ = d * p_c * (P₃ * Q₂) := by ring
      _ = d * p_c * (Q₃ * P₂ + 1) := by rw [h_det3]
      _ = (d * p_c * P₂) * Q₃ + d * p_c := by ring
      _ = (w_c * d + q * Q₂) * Q₃ + d * p_c := by rw [← h_w1z_inv1]
      _ = ((w_c * d) * Q₃ + d * p_c) + q * Q₂ * Q₃ := by ring
  have h_w1_detP : (s_c * d) * P₂ = (w_c * d) * P₃ + q := by
    apply Nat.add_right_cancel (m := q * Q₃ * P₂)
    calc (s_c * d) * P₂ + q * Q₃ * P₂
        = (s_c * d + q * Q₃) * P₂ := by ring
      _ = (d * p_c * P₃) * P₂ := by rw [h_w1z_inv2]
      _ = (d * p_c * P₂) * P₃ := by ring
      _ = (w_c * d + q * Q₂) * P₃ := by rw [← h_w1z_inv1]
      _ = (w_c * d) * P₃ + q * (P₃ * Q₂) := by ring
      _ = (w_c * d) * P₃ + q * (Q₃ * P₂ + 1) := by rw [h_det3]
      _ = ((w_c * d) * P₃ + q) + q * Q₃ * P₂ := by ring
  have h_w1_lat : ∀ u v : ℕ,
      (s_c * d) * (Q₂ * u + P₂ * v) = (w_c * d) * (Q₃ * u + P₃ * v) + d * p_c * u + q * v := by
    intro u v
    calc (s_c * d) * (Q₂ * u + P₂ * v)
        = ((s_c * d) * Q₂) * u + ((s_c * d) * P₂) * v := by ring
      _ = ((w_c * d) * Q₃ + d * p_c) * u + ((w_c * d) * P₃ + q) * v := by
          rw [h_w1_detQ, h_w1_detP]
      _ = (w_c * d) * (Q₃ * u + P₃ * v) + d * p_c * u + q * v := by ring
  have h_w2_detQ : (v_c * d) * Q₃ = (z_c * d) * Q₂ + d * k_c := by
    apply Nat.add_right_cancel (m := d * k_c * Q₃ * P₂)
    calc (v_c * d) * Q₃ + d * k_c * Q₃ * P₂
        = (v_c * d + d * k_c * P₂) * Q₃ := by ring
      _ = (q * Q₂) * Q₃ := by rw [h_w2z_inv1]
      _ = (q * Q₃) * Q₂ := by ring
      _ = (z_c * d + d * k_c * P₃) * Q₂ := by rw [← h_w2z_inv2]
      _ = (z_c * d) * Q₂ + d * k_c * (P₃ * Q₂) := by ring
      _ = (z_c * d) * Q₂ + d * k_c * (Q₃ * P₂ + 1) := by rw [h_det3]
      _ = ((z_c * d) * Q₂ + d * k_c) + d * k_c * Q₃ * P₂ := by ring
  have h_w2_detP : (v_c * d) * P₃ = (z_c * d) * P₂ + q := by
    apply Nat.add_right_cancel (m := d * k_c * P₂ * P₃)
    calc (v_c * d) * P₃ + d * k_c * P₂ * P₃
        = (v_c * d + d * k_c * P₂) * P₃ := by ring
      _ = (q * Q₂) * P₃ := by rw [h_w2z_inv1]
      _ = q * (P₃ * Q₂) := by ring
      _ = q * (Q₃ * P₂ + 1) := by rw [h_det3]
      _ = (q * Q₃) * P₂ + q := by ring
      _ = (z_c * d + d * k_c * P₃) * P₂ + q := by rw [← h_w2z_inv2]
      _ = ((z_c * d) * P₂ + q) + d * k_c * P₂ * P₃ := by ring
  have h_w2_lat : ∀ u v : ℕ,
      (v_c * d) * (Q₃ * u + P₃ * v) = (z_c * d) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v := by
    intro u v
    calc (v_c * d) * (Q₃ * u + P₃ * v)
        = ((v_c * d) * Q₃) * u + ((v_c * d) * P₃) * v := by ring
      _ = ((z_c * d) * Q₂ + d * k_c) * u + ((z_c * d) * P₂ + q) * v := by
          rw [h_w2_detQ, h_w2_detP]
      _ = (z_c * d) * (Q₂ * u + P₂ * v) + d * k_c * u + q * v := by ring
  -- 2. Opposite-pair sums, opposite-pair cross-determinants, and midpoint decomposition
  have h_mid_w : (w_a * b + wbar_a * b) + (w_c * d + v_c * d) = Q₂ * b + P₂ * d := by
    rw [h_opp_u_w, h_opp_w_w]
  have h_mid_s : (s_a * b + sbar_a * b) + (s_c * d + z_c * d) = Q₃ * b + P₃ * d := by
    rw [h_opp_u_s, h_opp_w_s]
  have h_opp_det_u : (s_a * b) * (wbar_a * b) = (w_a * b) * (sbar_a * b) + b * p := by
    apply Nat.add_left_cancel (n := (s_a * b) * (w_a * b))
    calc (s_a * b) * (w_a * b) + (s_a * b) * (wbar_a * b)
        = (s_a * b) * (w_a * b + wbar_a * b) := by ring
      _ = (s_a * b) * (Q₂ * b + P₂ * 0) := by rw [h_opp_u_w]; ring
      _ = (w_a * b) * (Q₃ * b + P₃ * 0) + p * b + b * q_a * 0 := h_u1_lat b 0
      _ = (w_a * b) * (Q₃ * b) + b * p := by ring
      _ = (w_a * b) * (s_a * b + sbar_a * b) + b * p := by rw [← h_opp_u_s]
      _ = (s_a * b) * (w_a * b) + ((w_a * b) * (sbar_a * b) + b * p) := by ring
  have h_opp_det_w : (s_c * d) * (v_c * d) = (w_c * d) * (z_c * d) + d * q := by
    apply Nat.add_left_cancel (n := (s_c * d) * (w_c * d))
    calc (s_c * d) * (w_c * d) + (s_c * d) * (v_c * d)
        = (s_c * d) * (w_c * d + v_c * d) := by ring
      _ = (s_c * d) * (Q₂ * 0 + P₂ * d) := by rw [h_opp_w_w]; ring
      _ = (w_c * d) * (Q₃ * 0 + P₃ * d) + d * p_c * 0 + q * d := h_w1_lat 0 d
      _ = (w_c * d) * (P₃ * d) + d * q := by ring
      _ = (w_c * d) * (s_c * d + z_c * d) + d * q := by rw [← h_opp_w_s]
      _ = (s_c * d) * (w_c * d) + ((w_c * d) * (z_c * d) + d * q) := by ring
  -- 3. Cross-domain cross-determinants of (U₁⁰, W₁⁰), (U₂⁰, W₁⁰), (U₁⁰, W₂⁰), (U₂⁰, W₂⁰)
  have h_cd_u1_w2_rem : (s_a * b) * (v_c * d) = (w_a * b) * (z_c * d) + p * t_a + b * q_a * r_c := by
    apply Nat.add_left_cancel (n := (s_a * b) * (w_a * b))
    calc (s_a * b) * (w_a * b) + (s_a * b) * (v_c * d)
        = (s_a * b) * (w_a * b + v_c * d) := by ring
      _ = (s_a * b) * (Q₂ * t_a + P₂ * r_c) := by rw [h_u1z_w2z_w]
      _ = (w_a * b) * (Q₃ * t_a + P₃ * r_c) + p * t_a + b * q_a * r_c := h_u1_lat t_a r_c
      _ = (w_a * b) * (s_a * b + z_c * d) + p * t_a + b * q_a * r_c := by rw [← h_u1z_w2z_s]
      _ = (s_a * b) * (w_a * b) + ((w_a * b) * (z_c * d) + p * t_a + b * q_a * r_c) := by ring
  have h_cd_u1_w2_qp : (s_a * b) * (v_c * d) + (b * q_a) * (d * k_c) =
      (w_a * b) * (z_c * d) + p * q := by
    calc (s_a * b) * (v_c * d) + (b * q_a) * (d * k_c)
        = (w_a * b) * (z_c * d) + p * t_a + b * q_a * (d * k_c + r_c) := by
          rw [h_cd_u1_w2_rem]; ring
      _ = (w_a * b) * (z_c * d) + p * (b * q_a + t_a) := by rw [h_rc_add]; ring
      _ = (w_a * b) * (z_c * d) + p * q := by rw [h_ta_add]
  have h_cd_u2_w1_rem : (wbar_a * b) * (s_c * d) =
      (sbar_a * b) * (w_c * d) + p * tbar_a + b * (q_a + 1) * u_c := by
    apply Nat.add_left_cancel (n := (wbar_a * b) * (sbar_a * b))
    calc (wbar_a * b) * (sbar_a * b) + (wbar_a * b) * (s_c * d)
        = (wbar_a * b) * (sbar_a * b + s_c * d) := by ring
      _ = (wbar_a * b) * (Q₃ * tbar_a + P₃ * u_c) := by rw [h_u2z_w1z_s]
      _ = (sbar_a * b) * (Q₂ * tbar_a + P₂ * u_c) + p * tbar_a + b * (q_a + 1) * u_c :=
          h_u2_lat tbar_a u_c
      _ = (sbar_a * b) * (wbar_a * b + w_c * d) + p * tbar_a + b * (q_a + 1) * u_c := by
          rw [← h_u2z_w1z_w]
      _ = (wbar_a * b) * (sbar_a * b) +
          ((sbar_a * b) * (w_c * d) + p * tbar_a + b * (q_a + 1) * u_c) := by ring
  have h_cd_u2_w1_qp : (wbar_a * b) * (s_c * d) + p * q =
      (sbar_a * b) * (w_c * d) + (b * (q_a + 1)) * (d * p_c) := by
    calc (wbar_a * b) * (s_c * d) + p * q
        = (sbar_a * b) * (w_c * d) + p * (q + tbar_a) + b * (q_a + 1) * u_c := by
          rw [h_cd_u2_w1_rem]; ring
      _ = (sbar_a * b) * (w_c * d) + b * (q_a + 1) * (p + u_c) := by rw [h_tbar_add]; ring
      _ = (sbar_a * b) * (w_c * d) + (b * (q_a + 1)) * (d * p_c) := by rw [h_uc_add]
  have h_w1_sum_u : (s_c * d) * (w_a * b + wbar_a * b) =
      (w_c * d) * (s_a * b + sbar_a * b) + b * d * p_c := by
    calc (s_c * d) * (w_a * b + wbar_a * b)
        = (s_c * d) * (Q₂ * b + P₂ * 0) := by rw [h_opp_u_w]; ring
      _ = (w_c * d) * (Q₃ * b + P₃ * 0) + d * p_c * b + q * 0 := h_w1_lat b 0
      _ = (w_c * d) * (Q₃ * b) + b * d * p_c := by ring
      _ = (w_c * d) * (s_a * b + sbar_a * b) + b * d * p_c := by rw [← h_opp_u_s]
  have h_cd_u1_w1_qp : (w_a * b) * (s_c * d) + (b * q_a) * (d * p_c) =
      (s_a * b) * (w_c * d) + p * q := by
    apply Nat.add_left_cancel (n := (wbar_a * b) * (s_c * d) + b * d * p_c)
    calc ((wbar_a * b) * (s_c * d) + b * d * p_c) + ((w_a * b) * (s_c * d) + (b * q_a) * (d * p_c))
        = (s_c * d) * (w_a * b + wbar_a * b) + (b * (q_a + 1)) * (d * p_c) := by ring
      _ = ((w_c * d) * (s_a * b + sbar_a * b) + b * d * p_c) + (b * (q_a + 1)) * (d * p_c) := by
          rw [h_w1_sum_u]
      _ = ((sbar_a * b) * (w_c * d) + (b * (q_a + 1)) * (d * p_c)) +
          (s_a * b) * (w_c * d) + b * d * p_c := by ring
      _ = ((wbar_a * b) * (s_c * d) + p * q) + (s_a * b) * (w_c * d) + b * d * p_c := by
          rw [← h_cd_u2_w1_qp]
      _ = ((wbar_a * b) * (s_c * d) + b * d * p_c) + ((s_a * b) * (w_c * d) + p * q) := by ring
  have h_cd_u1_w1_rem : (w_a * b) * (s_c * d) + b * q_a * u_c =
      (s_a * b) * (w_c * d) + p * t_a := by
    apply Nat.add_right_cancel (m := b * q_a * p)
    calc ((w_a * b) * (s_c * d) + b * q_a * u_c) + b * q_a * p
        = (w_a * b) * (s_c * d) + (b * q_a) * (p + u_c) := by ring
      _ = (w_a * b) * (s_c * d) + (b * q_a) * (d * p_c) := by rw [h_uc_add]
      _ = (s_a * b) * (w_c * d) + p * q := h_cd_u1_w1_qp
      _ = (s_a * b) * (w_c * d) + p * (b * q_a + t_a) := by rw [← h_ta_add]
      _ = ((s_a * b) * (w_c * d) + p * t_a) + b * q_a * p := by ring
  have h_w2_sum_u : (v_c * d) * (s_a * b + sbar_a * b) =
      (z_c * d) * (w_a * b + wbar_a * b) + b * d * k_c := by
    calc (v_c * d) * (s_a * b + sbar_a * b)
        = (v_c * d) * (Q₃ * b + P₃ * 0) := by rw [h_opp_u_s]; ring
      _ = (z_c * d) * (Q₂ * b + P₂ * 0) + d * k_c * b + q * 0 := h_w2_lat b 0
      _ = (z_c * d) * (Q₂ * b) + b * d * k_c := by ring
      _ = (z_c * d) * (w_a * b + wbar_a * b) + b * d * k_c := by rw [← h_opp_u_w]
  have h_cd_u2_w2_qp : (wbar_a * b) * (z_c * d) + (b * (q_a + 1)) * (d * k_c) =
      (sbar_a * b) * (v_c * d) + p * q := by
    apply Nat.add_left_cancel (n := (w_a * b) * (z_c * d))
    calc (w_a * b) * (z_c * d) + ((wbar_a * b) * (z_c * d) + (b * (q_a + 1)) * (d * k_c))
        = ((z_c * d) * (w_a * b + wbar_a * b) + b * d * k_c) + (b * q_a) * (d * k_c) := by ring
      _ = (v_c * d) * (s_a * b + sbar_a * b) + (b * q_a) * (d * k_c) := by rw [← h_w2_sum_u]
      _ = ((s_a * b) * (v_c * d) + (b * q_a) * (d * k_c)) + (sbar_a * b) * (v_c * d) := by ring
      _ = ((w_a * b) * (z_c * d) + p * q) + (sbar_a * b) * (v_c * d) := by rw [h_cd_u1_w2_qp]
      _ = (w_a * b) * (z_c * d) + ((sbar_a * b) * (v_c * d) + p * q) := by ring
  have h_cd_u2_w2_rem : (wbar_a * b) * (z_c * d) + p * tbar_a =
      (sbar_a * b) * (v_c * d) + b * (q_a + 1) * r_c := by
    apply Nat.add_right_cancel (m := (b * (q_a + 1)) * (d * k_c) + p * q)
    calc ((wbar_a * b) * (z_c * d) + p * tbar_a) + ((b * (q_a + 1)) * (d * k_c) + p * q)
        = ((wbar_a * b) * (z_c * d) + (b * (q_a + 1)) * (d * k_c)) + p * (q + tbar_a) := by ring
      _ = ((sbar_a * b) * (v_c * d) + p * q) + p * (b * (q_a + 1)) := by
          rw [h_cd_u2_w2_qp, h_tbar_add]
      _ = (sbar_a * b) * (v_c * d) + p * q + (d * k_c + r_c) * (b * (q_a + 1)) := by
          rw [← h_rc_add]
      _ = ((sbar_a * b) * (v_c * d) + b * (q_a + 1) * r_c) +
          ((b * (q_a + 1)) * (d * k_c) + p * q) := by ring
  -- 4. Edge-sum decompositions and cross-determinants with midpoint M
  have h_e1_w : w_a * b + P₂ * d = (Q₂ * t_a + P₂ * d) + w_p := by rw [h_wab]; ring
  have h_e1_s : s_a * b + P₃ * d = (Q₃ * t_a + P₃ * d) + s_p := by rw [h_sab]; ring
  have h_e2_w : wbar_a * b + w_p + P₂ * d = Q₂ * tbar_a + P₂ * d := by rw [h_wbara]; ring
  have h_e2_s : sbar_a * b + s_p + P₃ * d = Q₃ * tbar_a + P₃ * d := by rw [h_sbara]; ring
  have h_f1_w : w_c * d + Q₂ * b = (Q₂ * b + P₂ * u_c) + w_p := by rw [h_wcd]; ring
  have h_f1_s : s_c * d + Q₃ * b = (Q₃ * b + P₃ * u_c) + s_p := by rw [h_scd]; ring
  have h_f2_w : v_c * d + w_p + Q₂ * b = Q₂ * b + P₂ * r_c := by rw [h_vcd]; ring
  have h_f2_s : z_c * d + s_p + Q₃ * b = Q₃ * b + P₃ * r_c := by rw [h_zcd]; ring
  have h_m_det_u1 : (s_a * b) * (Q₂ * b + P₂ * d) =
      (w_a * b) * (Q₃ * b + P₃ * d) + b * (p + d * q_a) := by
    calc (s_a * b) * (Q₂ * b + P₂ * d)
        = (w_a * b) * (Q₃ * b + P₃ * d) + p * b + b * q_a * d := h_u1_lat b d
      _ = (w_a * b) * (Q₃ * b + P₃ * d) + b * (p + d * q_a) := by ring
  have h_m_det_u2 : (wbar_a * b) * (Q₃ * b + P₃ * d) =
      (sbar_a * b) * (Q₂ * b + P₂ * d) + b * (p + d * (q_a + 1)) := by
    calc (wbar_a * b) * (Q₃ * b + P₃ * d)
        = (sbar_a * b) * (Q₂ * b + P₂ * d) + p * b + b * (q_a + 1) * d := h_u2_lat b d
      _ = (sbar_a * b) * (Q₂ * b + P₂ * d) + b * (p + d * (q_a + 1)) := by ring
  have h_m_det_w1 : (s_c * d) * (Q₂ * b + P₂ * d) =
      (w_c * d) * (Q₃ * b + P₃ * d) + d * (b * p_c + q) := by
    calc (s_c * d) * (Q₂ * b + P₂ * d)
        = (w_c * d) * (Q₃ * b + P₃ * d) + d * p_c * b + q * d := h_w1_lat b d
      _ = (w_c * d) * (Q₃ * b + P₃ * d) + d * (b * p_c + q) := by ring
  have h_m_det_w2 : (v_c * d) * (Q₃ * b + P₃ * d) =
      (z_c * d) * (Q₂ * b + P₂ * d) + d * (b * k_c + q) := by
    calc (v_c * d) * (Q₃ * b + P₃ * d)
        = (z_c * d) * (Q₂ * b + P₂ * d) + d * k_c * b + q * d := h_w2_lat b d
      _ = (z_c * d) * (Q₂ * b + P₂ * d) + d * (b * k_c + q) := by ring
  exact ⟨⟨⟨⟨h_u1_detQ, h_u1_detP, h_u1_lat⟩, ⟨h_u2_detQ, h_u2_detP, h_u2_lat⟩⟩,
          ⟨⟨h_w1_detQ, h_w1_detP, h_w1_lat⟩, ⟨h_w2_detQ, h_w2_detP, h_w2_lat⟩⟩⟩,
        ⟨⟨⟨h_opp_u_w, h_opp_u_s⟩, ⟨h_opp_w_w, h_opp_w_s⟩⟩,
         ⟨⟨h_mid_w, h_mid_s⟩, ⟨h_opp_det_u, h_opp_det_w⟩⟩⟩,
        ⟨⟨⟨h_cd_u1_w1_qp, h_cd_u1_w1_rem⟩, ⟨h_cd_u2_w1_qp, h_cd_u2_w1_rem⟩⟩,
         ⟨⟨h_cd_u1_w2_qp, h_cd_u1_w2_rem⟩, ⟨h_cd_u2_w2_qp, h_cd_u2_w2_rem⟩⟩⟩,
        ⟨⟨⟨⟨h_e1_w, h_e1_s⟩, ⟨h_e2_w, h_e2_s⟩⟩, ⟨⟨h_f1_w, h_f1_s⟩, ⟨h_f2_w, h_f2_s⟩⟩⟩,
         ⟨⟨h_m_det_u1, h_m_det_u2⟩, ⟨h_m_det_w1, h_m_det_w2⟩⟩⟩⟩

end Erdos972
