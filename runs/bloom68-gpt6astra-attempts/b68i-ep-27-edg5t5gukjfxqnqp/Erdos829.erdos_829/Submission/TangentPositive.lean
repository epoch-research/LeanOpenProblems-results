import Submission.TangentArithmetic

/-! Elementary return to positive rational coordinates. -/

namespace Erdos829.Tangent

def Positive (p : ℚ × ℚ) : Prop := 0 < p.1 ∧ 0 < p.2

def negativeSize (p : ℚ × ℚ) : ℚ := max (-p.1) (-p.2)

private theorem F_swap (p : ℚ × ℚ) : F p.swap = (F p).swap := by
  apply Prod.ext <;> dsimp [F] <;>
    rw [show p.1 ^ 3 - p.2 ^ 3 = -(p.2 ^ 3 - p.1 ^ 3) by ring, div_neg] <;> ring

private theorem signed_step_decrease {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (hc : a ^ 3 - b ^ 3 = 9) (hbad : ¬ Positive (F (a, -b))) :
    negativeSize (F (a, -b)) + 1 ≤ negativeSize (a, -b) := by
  have hab : b < a := ((by decide : Odd 3).strictMono_pow.lt_iff_lt).mp (by linarith : b ^ 3 < a ^ 3)
  have hd : 0 < a ^ 3 + b ^ 3 := by positivity
  have hdn : (-b) ^ 3 - a ^ 3 ≠ 0 := by nlinarith [pow_pos ha 3, pow_pos hb 3]
  have hF : F (a, -b) =
      (b * (2 * a ^ 3 - b ^ 3) / (a ^ 3 + b ^ 3),
        a * (a ^ 3 - 2 * b ^ 3) / (a ^ 3 + b ^ 3)) := by
    apply Prod.ext <;> dsimp [F] <;>
      rw [show (-b) ^ 3 - a ^ 3 = -(a ^ 3 + b ^ 3) by ring, div_neg] <;> ring
  have hu : 0 < b * (2 * a ^ 3 - b ^ 3) / (a ^ 3 + b ^ 3) := by
    apply div_pos (mul_pos hb _) hd
    nlinarith [pow_pos ha 3]
  have hv : a * (a ^ 3 - 2 * b ^ 3) / (a ^ 3 + b ^ 3) ≤ 0 := by
    rw [hF] at hbad
    exact le_of_not_gt (fun h => hbad ⟨hu, h⟩)
  have hnum : a * (a ^ 3 - 2 * b ^ 3) ≤ 0 := by simpa using (div_le_iff₀ hd).mp hv
  have hb3 : 9 ≤ b ^ 3 := by nlinarith
  have hb2 : 2 < b := ((by decide : Odd 3).strictMono_pow.lt_iff_lt).mp (by norm_num; linarith : (2 : ℚ) ^ 3 < b ^ 3)
  have hfac : 0 < 2 * a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 - b ^ 3 := by
    have hp : 0 < b ^ 2 * (3 * a - b) := mul_pos (sq_pos_of_pos hb) (by linarith)
    nlinarith [pow_pos ha 3, mul_nonneg (sq_nonneg a) hb.le]
  have hstrict : a * (2 * b ^ 3 - a ^ 3) / (a ^ 3 + b ^ 3) < b / 2 := by
    apply (div_lt_iff₀ hd).mpr
    have hp := mul_pos (sub_pos.mpr hab) hfac
    nlinarith
  rw [hF]
  have hs₁ : negativeSize
      (b * (2 * a ^ 3 - b ^ 3) / (a ^ 3 + b ^ 3),
        a * (a ^ 3 - 2 * b ^ 3) / (a ^ 3 + b ^ 3)) =
      a * (2 * b ^ 3 - a ^ 3) / (a ^ 3 + b ^ 3) := by
    unfold negativeSize
    dsimp
    rw [max_eq_right (by linarith)]
    ring
  have hs₀ : negativeSize (a, -b) = b := by
    simp only [negativeSize, neg_neg]
    exact max_eq_right (by linarith)
  rw [hs₁, hs₀]
  linarith

private theorem negativeSize_nonneg {p : ℚ × ℚ} (hbad : ¬ Positive p) :
    0 ≤ negativeSize p := by
  by_cases h : 0 < p.1
  · have hy : p.2 ≤ 0 := le_of_not_gt (fun hy => hbad ⟨h, hy⟩)
    exact (neg_nonneg.mpr hy).trans (le_max_right _ _)
  · exact (neg_nonneg.mpr (le_of_not_gt h)).trans (le_max_left _ _)

private theorem step_negativeSize_decrease {p : ℚ × ℚ}
    (hc : p.1 ^ 3 + p.2 ^ 3 = 9) (hx : p.1 ≠ 0) (hy : p.2 ≠ 0)
    (hbad : ¬ Positive p) (hbad' : ¬ Positive (F p)) :
    negativeSize (F p) + 1 ≤ negativeSize p := by
  have hcase {x y : ℚ} (heq : x ^ 3 + y ^ 3 = 9) (hyn : y < 0) : 0 < x := by
    have hy3 : y ^ 3 < 0 := by simpa using (by decide : Odd 3).strictMono_pow hyn
    exact ((by decide : Odd 3).strictMono_pow.lt_iff_lt).mp (by norm_num; linarith : (0 : ℚ) ^ 3 < x ^ 3)
  by_cases hyn : p.2 < 0
  · have hxpos := hcase hc hyn
    have heq : p.1 ^ 3 - (-p.2) ^ 3 = 9 := by nlinarith [hc]
    have he := signed_step_decrease hxpos (neg_pos.mpr hyn) heq
    simpa using he (by simpa using hbad')
  · have hypos : 0 < p.2 := lt_of_le_of_ne (le_of_not_gt hyn) (Ne.symm hy)
    have hxneg : p.1 < 0 := lt_of_le_of_ne (le_of_not_gt (fun h => hbad ⟨h, hypos⟩)) hx
    have heq : p.2 ^ 3 - (-p.1) ^ 3 = 9 := by nlinarith [hc]
    have hbs : ¬ Positive (F p.swap) := by
      rw [F_swap]
      intro h
      exact hbad' ⟨h.2, h.1⟩
    have he := signed_step_decrease hypos (neg_pos.mpr hxneg) heq
      (by simpa [Prod.swap] using hbs)
    have hs : ∀ q : ℚ × ℚ, negativeSize q.swap = negativeSize q := by
      intro q
      exact max_comm _ _
    have he' : negativeSize (F p.swap) + 1 ≤ negativeSize p.swap := by simpa [Prod.swap] using he
    rwa [F_swap, hs, hs] at he'

/-- Every tail of the rational orbit contains a positive point. -/
theorem exists_positive_ge (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ Positive (seqPoint n) := by
  by_contra hn
  have hbad (n : ℕ) (h : N ≤ n) : ¬ Positive (seqPoint n) := by
    exact fun hp => hn ⟨n, h, hp⟩
  have hstep (k : ℕ) : negativeSize (seqPoint (N + k + 1)) + 1 ≤
      negativeSize (seqPoint (N + k)) := by
    rw [seqPoint_succ]
    exact step_negativeSize_decrease (seqPoint_curve _) (seqPoint_fst_ne_zero _)
      (seqPoint_snd_ne_zero _) (hbad _ (by omega)) (by
        rw [← seqPoint_succ]
        exact hbad _ (by omega))
  have hbound (k : ℕ) : negativeSize (seqPoint (N + k)) + (k : ℚ) ≤
      negativeSize (seqPoint N) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hstep k
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show N + (k + 1) = N + k + 1 by omega]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (negativeSize (seqPoint N))
  have hnonneg := negativeSize_nonneg (hbad (N + k) (by omega))
  have hb := hbound k
  linarith

end Erdos829.Tangent
