import Submission.StartData
/-! A prime with high conditional entropy has many light atoms. -/
noncomputable section
namespace Moat.Start
open Finset
open scoped BigOperators

/-- For a light atom we allow the error `1 / p`; a heavy atom saves `b` bits. -/
private theorem atom_le {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (b : ℕ) :
    q * (-Real.log q) ≤ q * Real.log p + p⁻¹ -
      b * Real.log 2 * (if E b < p * q then q else 0) := by
  rcases hq.eq_or_lt with rfl | hq
  · simp [hp.le]
  split
  · rename_i h
    have hlog := (E_le_iff_log _ (mul_pos hp hq)).mp h.le
    rw [Int.cast_natCast, Real.log_mul hp.ne' hq.ne'] at hlog
    linear_combination q * hlog + inv_nonneg.mpr hp.le
  · have h := mul_le_mul_of_nonneg_left (Real.neg_inv_le_log (mul_pos hp hq).le) hq.le
    rw [mul_neg, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul,
      Real.log_mul hp.ne' hq.ne'] at h
    linear_combination h

private theorem entropy_le {j : ℕ} {i : SP} (hp : i.p < 2^(j+1))
    (b : ℕ) (q : F i → ℝ) (hn : ∀ x, 0 ≤ q x) (hm : ∑ x, q x = 1) :
    (∑ x, q x * (-Real.log (q x) / Real.log 2)) ≤
      (j:ℝ) + 3 - b + b * (1 - heavy b q) := by
  have hip : 0 < (i.p:ℝ) := Nat.cast_pos.mpr i.prime.pos
  have hsum := sum_le_sum (s := univ) fun x _ ↦ atom_le hip (hn x) b
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, hm, one_mul, sum_const,
    card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ hip.ne', ← mul_sum] at hsum
  have hlog := (le_E_iff_log _ hip).mp (nat_E hp.le)
  push_cast at hlog
  have htwo : 1 ≤ 2 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
  simp_rw [← mul_div_assoc, ← sum_div]
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  refine hsum.trans ?_
  unfold heavy
  linear_combination hlog + htwo

theorem price_le {j : ℕ} {i : SP} (hp : i.p < 2^(j+1))
    (b l : ℕ) (z : Path) (D : Pref) :
    price l z D i ≤ (j:ℝ) + 3 - b + b * light b l z D i := by
  unfold price light
  rw [← avg_cell (times l) (prior z clear (D i)), mul_expect,
    ← expect_const (times_ne l) ((j:ℝ) + 3 - b), ← expect_add_distrib]
  refine expect_le_expect fun t ht ↦ ?_
  let S := part l z clear (D i) t
  let q := freq S z i
  -- With no masking, the prediction is just a translate of the cell law.
  have hraw (x : F i) : raw l z clear (D i) i t x = q x := by
    simp [q, S, freq, raw, law, obs, clear]
  have hheavy : heavy b (predict l z clear D i t) = heavy b q := by
    simp only [heavy, predict, hraw]
    exact shift_sum (pos z i t) (fun x ↦ if E b < (i.p:ℝ) * q x then q x else 0)
  rw [hheavy]
  have hm : ∑ x, q x = 1 := law_total (cell_ne ht (prior z clear (D i))) (pos z i)
  refine le_trans (le_of_eq ?_) (entropy_le hp b q (fun _ ↦ law_nn ..) hm)
  refine Eq.trans ?_ (law_sum S (pos z i) (fun x ↦ -Real.log (q x) / Real.log 2)).symm
  refine expect_congr rfl fun u hu ↦ ?_
  -- Inserting the coordinate restricts this cell to the observed residue.
  have hpart : part l z clear (insert i (D i)) u =
      (part l z clear (D i) u).filter fun s ↦ pos z i s = pos z i u := by
    ext s
    simp [part, cell, prior_insert, obs, clear, and_assoc]
  have hS : part l z clear (D i) u = S := cell_same hu
  rw [hpart, hS]
  simp only [q, freq, law, ← Real.log_inv, inv_div]

end Moat.Start
