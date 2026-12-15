import Submission.Power
import Submission.Sampling

/-! ## A lower endpoint from deletion for every subgraph of the forbidden graph. -/

open SimpleGraph Filter Asymptotics

namespace Erdos713
variable {q : ℕ} {H : SimpleGraph (Fin q)} [DecidableRel H.Adj]

lemma deletion_lower (he : 2 ≤ H.edgeFinset.card) {n : ℕ} (hn : 2 ≤ n) :
    1 / 64 * (n : ℝ) ^ (2 + (2 - (q : ℝ)) / ((H.edgeFinset.card : ℝ) - 1)) ≤
      (extremalNumber n H : ℝ) := by
  have hq : 2 ≤ q := by
    by_contra! h
    have h' := he.trans card_edgeFinset_le_card_choose_two
    rw [Fintype.card_fin, Nat.choose_eq_zero_of_lt h] at h'
    omega
  have hH : H ≠ ⊥ := fun h => by
    rw [edgeFinset_eq_empty.mpr h, Finset.card_empty] at he
    omega
  let x := (2 - (q : ℝ)) / ((H.edgeFinset.card : ℝ) - 1)
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have he' : 2 ≤ (H.edgeFinset.card : ℝ) := by exact_mod_cast he
  have he0 : 0 < (H.edgeFinset.card : ℝ) - 1 := by linarith
  have hx : x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) he0.le
  have h1 : (n : ℝ) ^ x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hx
  have hs := sample_top n hH (p := 1/8 * (n : ℝ) ^ x) (by positivity) (by linarith)
  have hpow : q + x * H.edgeFinset.card = 2 + x := by
    have h : x * ((H.edgeFinset.card : ℝ) - 1) = 2 - (q : ℝ) := div_mul_cancel₀ _ he0.ne'
    linarith
  have h2 : (1/8 : ℝ) ^ H.edgeFinset.card ≤ 1/64 := by
    convert! pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) he using 1
    norm_num
  rw [mul_pow, mul_left_comm ((n : ℝ) ^ q),
    ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_natCast (n : ℝ) q,
    ← Real.rpow_add hn0, hpow] at hs
  have hb := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (n : ℝ) ^ (2+x))
  change 1/64 * (n : ℝ) ^ (2+x) ≤ _
  rw [Real.rpow_add hn0, Real.rpow_two] at hb hs ⊢
  have hnn : (n : ℝ) ^ 2 ≤ 2 * (n * ((n : ℝ) - 1)) := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hnn (by positivity : 0 ≤ (n : ℝ)^x)
  linarith

variable {r : ℕ} {G : SimpleGraph (Fin r)} {α c : ℝ}

lemma lower_exponent (he : 2 ≤ H.edgeFinset.card) (h : H ⊑ G) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) :
    2 + (2 - (q : ℝ)) / ((H.edgeFinset.card : ℝ) - 1) ≤ α := by
  have hl (n : ℕ) (hn : 2 ≤ n) := (deletion_lower he hn).trans
    (Nat.cast_le (α := ℝ) |>.mpr (h.extremalNumber_le (n := n)))
  rw [← mul_one α, ← Nat.cast_one (R := ℝ)]
  apply lower_of_monomial hc hf (by norm_num : 0 < (1 / 64 : ℝ))
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 2] with n hn
  simpa using hl n hn

lemma lower_exponent_strict (he : 2 ≤ H.edgeFinset.card) (h : H ⊑ G) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) (hi : α ∉ Set.range ((↑) : ℚ → ℝ)) :
    2 + (2 - (q : ℝ)) / ((H.edgeFinset.card : ℝ) - 1) < α := by
  refine lt_of_le_of_ne (lower_exponent he h hc hf) fun heq => ?_
  apply hi
  exact ⟨2 + (2 - (q : ℚ)) / ((H.edgeFinset.card : ℚ) - 1), by push_cast; exact heq⟩

end Erdos713
