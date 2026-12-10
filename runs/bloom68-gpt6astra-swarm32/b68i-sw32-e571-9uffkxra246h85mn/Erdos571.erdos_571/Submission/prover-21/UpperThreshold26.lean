import FormalConjecturesUtil

/-! # Absorbing finite order and minimum-degree thresholds

Almost-regular embedding arguments often apply only above fixed thresholds for
both the number of vertices and the minimum degree. These lemmas turn such
bounds into the all-host bound required by regularization.
-/

namespace Erdos571.UpperThreshold26

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A deliberately coarse universal edge bound, including the empty host. -/
theorem card_edges_le_card_sq :
    (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
  have hs : ∑ v : V, G.degree v ≤ Fintype.card V * Fintype.card V := by
    calc
      ∑ v : V, G.degree v ≤ ∑ _v : V, Fintype.card V :=
        Finset.sum_le_sum fun v _ => (G.degree_lt_card_verts v).le
      _ = _ := by simp
  rw [G.sum_degrees_eq_twice_card_edges] at hs
  have he : G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by omega
  have he' : (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * Fintype.card V := by
    exact_mod_cast he
  simpa only [pow_two] using he'

/-- The edge count is at most the order times the maximum degree. -/
theorem card_edges_le_card_mul_maxDegree :
    (G.edgeFinset.card : ℝ) ≤
      (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
  have hs : ∑ v : V, G.degree v ≤ Fintype.card V * G.maxDegree := by
    calc
      ∑ v : V, G.degree v ≤ ∑ _v : V, G.maxDegree :=
        Finset.sum_le_sum fun v _ => G.degree_le_maxDegree v
      _ = _ := by simp
  rw [G.sum_degrees_eq_twice_card_edges] at hs
  have he : G.edgeFinset.card ≤ Fintype.card V * G.maxDegree := by omega
  exact_mod_cast he

/-- A large-order, high-minimum-degree edge bound extends to every balanced host. -/
theorem card_edges_bound_of_threshold_bound
    (r K D₀ C : ℝ) (N₀ : ℕ)
    (hr : 1 ≤ r) (hK : 0 ≤ K) (hD : 0 ≤ D₀) (hC : 0 ≤ C)
    (hbalanced : G.IsBalanced K)
    (hlarge : N₀ ≤ Fintype.card V → D₀ ≤ (G.minDegree : ℝ) →
      (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ) ^ r) :
    (G.edgeFinset.card : ℝ) ≤
      ((N₀ : ℝ) + K * D₀ + C) * (Fintype.card V : ℝ) ^ r := by
  have hcoef : 0 ≤ (N₀ : ℝ) + K * D₀ + C := by positivity
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ r := Real.rpow_nonneg hn0 r
  by_cases hn : Fintype.card V = 0
  · have he := card_edges_le_card_sq G
    simp only [hn, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at he
    exact he.trans (mul_nonneg hcoef hp0)
  have hn1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hnpow : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) ^ r :=
    Real.self_le_rpow_of_one_le hn1 hr
  by_cases hnlarge : N₀ ≤ Fintype.card V
  · by_cases hdlarge : D₀ ≤ (G.minDegree : ℝ)
    · have hc : C ≤ (N₀ : ℝ) + K * D₀ + C := by
        nlinarith [mul_nonneg hK hD, Nat.cast_nonneg (α := ℝ) N₀]
      exact (hlarge hnlarge hdlarge).trans (mul_le_mul_of_nonneg_right hc hp0)
    · have hd : (G.minDegree : ℝ) ≤ D₀ := le_of_lt (lt_of_not_ge hdlarge)
      have hb : (G.maxDegree : ℝ) ≤ K * D₀ :=
        hbalanced.trans (mul_le_mul_of_nonneg_left hd hK)
      calc
        (G.edgeFinset.card : ℝ) ≤
            (Fintype.card V : ℝ) * (G.maxDegree : ℝ) :=
          card_edges_le_card_mul_maxDegree G
        _ ≤ (Fintype.card V : ℝ) * (K * D₀) := mul_le_mul_of_nonneg_left hb hn0
        _ ≤ ((N₀ : ℝ) + K * D₀ + C) * (Fintype.card V : ℝ) ^ r := by
          have hcoef' : K * D₀ ≤ (N₀ : ℝ) + K * D₀ + C := by
            linarith [Nat.cast_nonneg (α := ℝ) N₀]
          calc
            (Fintype.card V : ℝ) * (K * D₀) =
                (K * D₀) * (Fintype.card V : ℝ) := mul_comm _ _
            _ ≤ (K * D₀) * (Fintype.card V : ℝ) ^ r :=
              mul_le_mul_of_nonneg_left hnpow (mul_nonneg hK hD)
            _ ≤ _ := mul_le_mul_of_nonneg_right hcoef' hp0
  · have hsmall : (Fintype.card V : ℝ) ≤ N₀ := by
      exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hnlarge))
    have hcoef' : (N₀ : ℝ) ≤ (N₀ : ℝ) + K * D₀ + C := by
      nlinarith [mul_nonneg hK hD]
    calc
      (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := card_edges_le_card_sq G
      _ ≤ (N₀ : ℝ) * (Fintype.card V : ℝ) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hsmall hn0
      _ ≤ (N₀ : ℝ) * (Fintype.card V : ℝ) ^ r :=
        mul_le_mul_of_nonneg_left hnpow (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef' hp0

/-- A degree-power estimate on a balanced host gives the expected power edge bound. -/
theorem card_edges_bound_of_degree_power
    (t K C : ℝ) (ht : 0 < t) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hbalanced : G.IsBalanced K)
    (hpower : (G.minDegree : ℝ) ^ t ≤ C * (Fintype.card V : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤
      (K * C ^ (1 / t)) * (Fintype.card V : ℝ) ^ (1 + 1 / t) := by
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ G.minDegree := Nat.cast_nonneg _
  have hd : (G.minDegree : ℝ) ≤ C ^ (1 / t) * (Fintype.card V : ℝ) ^ (1 / t) := by
    have h := (Real.le_rpow_inv_iff_of_pos hd0 (mul_nonneg hC hn0) ht).mpr hpower
    simpa only [one_div, Real.mul_rpow hC hn0] using h
  have hb : (G.maxDegree : ℝ) ≤
      K * (C ^ (1 / t) * (Fintype.card V : ℝ) ^ (1 / t)) :=
    hbalanced.trans (mul_le_mul_of_nonneg_left hd hK)
  calc
    (G.edgeFinset.card : ℝ) ≤
        (Fintype.card V : ℝ) * (G.maxDegree : ℝ) :=
      card_edges_le_card_mul_maxDegree G
    _ ≤ (Fintype.card V : ℝ) *
        (K * (C ^ (1 / t) * (Fintype.card V : ℝ) ^ (1 / t))) :=
      mul_le_mul_of_nonneg_left hb hn0
    _ = (K * C ^ (1 / t)) * (Fintype.card V : ℝ) ^ (1 + 1 / t) := by
      by_cases hn : Fintype.card V = 0
      · simp only [hn, Nat.cast_zero, zero_mul]
        rw [Real.zero_rpow (by positivity : (1 : ℝ) + 1 / t ≠ 0), mul_zero]
      have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [Real.rpow_add hnpos, Real.rpow_one]
      ring

/-- Both finite thresholds are absorbed into one explicit all-host constant. -/
theorem card_edges_bound_of_eventual_degree_power
    (t K D₀ C : ℝ) (N₀ : ℕ)
    (ht : 0 < t) (hK : 0 ≤ K) (hD : 0 ≤ D₀) (hC : 0 ≤ C)
    (hbalanced : G.IsBalanced K)
    (hlarge : N₀ ≤ Fintype.card V → D₀ ≤ (G.minDegree : ℝ) →
      (G.minDegree : ℝ) ^ t ≤ C * (Fintype.card V : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤
      ((N₀ : ℝ) + K * D₀ + K * C ^ (1 / t)) *
        (Fintype.card V : ℝ) ^ (1 + 1 / t) := by
  apply card_edges_bound_of_threshold_bound G (1 + 1 / t) K D₀
    (K * C ^ (1 / t)) N₀ (by have h := one_div_pos.mpr ht; linarith)
    hK hD (by positivity) hbalanced
  intro hn hd
  exact card_edges_bound_of_degree_power G t K C ht hK hC hbalanced (hlarge hn hd)

end Erdos571.UpperThreshold26
