import Submission.Upper.Anchored.Estimate

/-! # Real powers and a uniform almost-regular edge bound -/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Erdos571Proof.Anchored

/-- The transfer denominator is strictly larger than one, including `m=1`. -/
theorem denominator_gt_one {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x < 1) :
    1 < (m : ℝ) + 1 - x := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem transfer_exponent_pos_lt_one {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : x < 1) :
    0 < 1 / ((m : ℝ) + 1 - x) ∧ 1 / ((m : ℝ) + 1 - x) < 1 := by
  have ha := denominator_gt_one hm hx
  constructor
  · positivity
  · exact (div_lt_one (by linarith)).mpr ha

/-- Cancel the positive factors in the path count, then raise to the reciprocal
power. This is the exact exponent, with no logarithmic or epsilon loss. -/
theorem degree_bound_of_count {m : ℕ} (hm : 1 ≤ m) {x n d C : ℝ}
    (hx : x < 1) (hn : 0 < n) (hd : 0 < d) (hC : 0 < C)
    (hcount : n * d ^ (m + 2) ≤ C * n ^ 2 * d ^ (1 + x)) :
    d ≤ C ^ (1 / ((m : ℝ) + 1 - x)) * n ^ (1 / ((m : ℝ) + 1 - x)) := by
  have ha : 0 < (m : ℝ) + 1 - x := lt_trans (by norm_num) (denominator_gt_one hm hx)
  have hp : d ^ (m + 2) = d ^ ((m : ℝ) + 1 - x) * d ^ (1 + x) := by
    have hh := Real.rpow_add hd ((m : ℝ) + 1 - x) (1 + x)
    have he : ((m : ℝ) + 1 - x) + (1 + x) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [he, Real.rpow_natCast] at hh
    exact hh
  rw [hp] at hcount
  have hfactor : 0 < n * d ^ (1 + x) := mul_pos hn (Real.rpow_pos_of_pos hd _)
  have hcancel : (n * d ^ (1 + x)) * d ^ ((m : ℝ) + 1 - x) ≤
      (n * d ^ (1 + x)) * (C * n) := by nlinarith only [hcount]
  have hpower := (mul_le_mul_iff_right₀ hfactor).mp hcancel
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hd.le _) hpower (by positivity : 0 ≤ 1 / ((m : ℝ) + 1 - x))
  have he : ((m : ℝ) + 1 - x) * (1 / ((m : ℝ) + 1 - x)) = 1 := by field_simp
  rw [← Real.rpow_mul hd.le, he, Real.rpow_one, Real.mul_rpow hC.le hn.le] at hraise
  exact hraise

variable {V : Type*} [Fintype V] {J : SimpleGraph V} {c : J.Coloring (Fin 2)}

/-- A fixed natural degree ratio gives a uniform edge-bound constant for every
finite host. Small degrees and the empty host are included explicitly. -/
theorem uniform_almost_regular_bound {m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (hconn : J.Connected) {x A : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hA : 0 < A)
    (hupper : ∀ n : ℕ, (extremalNumber n J : ℝ) ≤ A * (n : ℝ) ^ (1 + x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (Bm J c m).Free G → G.maxDegree ≤ K * G.minDegree →
      (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ (1 + 1 / ((m : ℝ) + 1 - x)) := by
  let ε : ℝ := 1 / ((m : ℝ) + 1 - x)
  have hε : 0 < ε := (transfer_exponent_pos_lt_one hm hx1).1
  let C₀ := countConstant J c m K x A
  have hC₀ : 0 < C₀ := countConstant_pos hK hA
  let D : ℝ := degreeCutoff J c m K + C₀ ^ ε + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hKreal : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hDcut : (degreeCutoff J c m K : ℝ) ≤ D := by
    dsimp [D]
    linarith only [Real.rpow_nonneg hC₀.le ε]
  have hDpow : C₀ ^ ε ≤ D := by
    dsimp [D]
    linarith only [Nat.cast_nonneg (α := ℝ) (degreeCutoff J c m K)]
  refine ⟨(K : ℝ) * D, mul_pos hKreal hD, ?_⟩
  intro n G _ hfree hreg
  have hedge : G.edgeFinset.card ≤ n * G.maxDegree := by
    simpa only [Fintype.card_fin] using edge_count_le_card_maxDegree (G := G)
  by_cases hn : n = 0
  · have hz : n * G.maxDegree = 0 := by simp only [hn, zero_mul]
    have he : G.edgeFinset.card = 0 := Nat.eq_zero_of_le_zero (hedge.trans_eq hz)
    rw [he]
    simp only [Nat.cast_zero]
    positivity
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hdegree : (G.minDegree : ℝ) ≤ D * (n : ℝ) ^ ε := by
    by_cases hd : degreeCutoff J c m K ≤ G.minDegree
    · have hdpos : 0 < (G.minDegree : ℝ) := by
        exact_mod_cast (show 0 < G.minDegree by unfold degreeCutoff at hd; omega)
      have hc := almost_regular_count hm hK hconn hd hreg hfree hx0 hA hupper
      simp only [Fintype.card_fin] at hc
      have hb := degree_bound_of_count hm hx1 hnpos hdpos hC₀ hc
      exact hb.trans (mul_le_mul_of_nonneg_right hDpow (Real.rpow_nonneg hnpos.le _))
    · have hsmall : (G.minDegree : ℝ) ≤ degreeCutoff J c m K := by
        exact_mod_cast (show G.minDegree ≤ degreeCutoff J c m K by omega)
      have hnε : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
      calc
        (G.minDegree : ℝ) ≤ degreeCutoff J c m K := hsmall
        _ ≤ (degreeCutoff J c m K : ℝ) * (n : ℝ) ^ ε := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hnε (Nat.cast_nonneg (degreeCutoff J c m K))
        _ ≤ _ := mul_le_mul_of_nonneg_right hDcut (Real.rpow_nonneg hnpos.le _)
  have hmax : (G.maxDegree : ℝ) ≤ (K : ℝ) * G.minDegree := by exact_mod_cast hreg
  calc
    (G.edgeFinset.card : ℝ) ≤ (n : ℝ) * G.maxDegree := by exact_mod_cast hedge
    _ ≤ (n : ℝ) * ((K : ℝ) * G.minDegree) := mul_le_mul_of_nonneg_left hmax hnpos.le
    _ ≤ (n : ℝ) * ((K : ℝ) * (D * (n : ℝ) ^ ε)) := by gcongr
    _ = ((K : ℝ) * D) * (n : ℝ) ^ (1 + ε) := by
      rw [Real.rpow_add hnpos, Real.rpow_one]
      ring

end Erdos571Proof.Anchored
