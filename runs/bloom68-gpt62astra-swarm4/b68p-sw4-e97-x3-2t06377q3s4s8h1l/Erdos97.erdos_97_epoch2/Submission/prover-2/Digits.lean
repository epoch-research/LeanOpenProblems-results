import FormalConjecturesUtil

/-! # Separated digit sums for the Erdős 97 construction -/

namespace Erdos97.Digits

noncomputable section

/-- The positive digit attached to coordinate `j`. -/
def digit (j : Fin 15) : ℝ := (1000 : ℝ) ^ j.val

def x (s : Finset (Fin 15)) : ℝ := ∑ j ∈ s, digit j

def w (s : Finset (Fin 15)) : ℝ := ∑ j ∈ s, (digit j) ^ 2

private lemma digit_pos (j : Fin 15) : 0 < digit j := pow_pos (by norm_num) _

lemma step (s : Finset (Fin 15)) (j : Fin 15) (hj : j ∉ s) :
    0 < x (insert j s) - x s ∧ w (insert j s) - w s = (x (insert j s) - x s)^2 := by
  simp [x, w, Finset.sum_insert hj, digit_pos]

private lemma cancelCommon (s t : Finset (Fin 15)) (f : Fin 15 → ℝ) :
    s.sum f - t.sum f = (s \ t).sum f - (t \ s).sum f := by
  have hs := Finset.sum_inter_add_sum_sdiff s t f
  have ht := Finset.sum_inter_add_sum_sdiff t s f
  rw [Finset.inter_comm t s] at ht
  linarith only [hs, ht]

/-- Even all of the lower digits total at most one tenth of the leading digit. -/
private lemma lower_digits (b : Finset (Fin 15)) (m : Fin 15) (h : ∀ j ∈ b, j < m) :
    10 * x b ≤ digit m := by
  have hj : ∀ j ∈ b, digit j ≤ digit m / 1000 := by
    intro j hj
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1000)
      (show j.val + 1 ≤ m.val from h j hj)
    rw [pow_succ] at hpow
    exact (le_div_iff₀ (by norm_num)).2 hpow
  have hcard : (b.card : ℝ) ≤ 15 := by exact_mod_cast card_finset_fin_le b
  have hb : x b ≤ 15 * (digit m / 1000) := calc
    x b ≤ b.card • (digit m / 1000) := Finset.sum_le_card_nsmul b digit _ hj
    _ = (b.card : ℝ) * (digit m / 1000) := nsmul_eq_mul ..
    _ ≤ 15 * (digit m / 1000) := mul_le_mul_of_nonneg_right hcard (by positivity [digit_pos m])
  linarith only [hb, digit_pos m]

private lemma w_nonneg (a : Finset (Fin 15)) : 0 ≤ w a :=
  Finset.sum_nonneg fun j _ => sq_nonneg (digit j)

private lemma w_le_sq (a : Finset (Fin 15)) : w a ≤ (x a)^2 :=
  Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => (digit_pos j).le

private lemma oriented_gap (a b : Finset (Fin 15)) (m : Fin 15)
    (hma : m ∈ a) (hmb : ∀ j ∈ b, j < m) :
    |w a - w b| < (3/2 : ℝ) * (x a - x b)^2 := by
  have hm : digit m ≤ x a := Finset.single_le_sum (fun j _ => (digit_pos j).le) hma
  have ha := (digit_pos m).trans_le hm
  have hb : 0 ≤ x b := Finset.sum_nonneg fun j _ => (digit_pos j).le
  have hdom := (lower_digits b m hmb).trans hm
  have hab : x b ≤ x a := by linarith
  have hw := (w_le_sq b).trans ((sq_le_sq₀ hb ha.le).2 hab)
  have hsq : ((9/10 : ℝ) * x a)^2 ≤ (x a - x b)^2 := by
    apply (sq_le_sq₀ (by positivity) (sub_nonneg.mpr hab)).2
    linarith only [hdom]
  have hlt : (x a)^2 < (3/2 : ℝ) * (x a - x b)^2 := by
    nlinarith only [hsq, sq_pos_of_pos ha]
  exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith only [hw, w_nonneg a],
    by linarith only [w_le_sq a, w_nonneg b]⟩) hlt

lemma gap (s t : Finset (Fin 15)) (hne : s ≠ t) :
    |w s - w t| < (3/2 : ℝ) * (x s - x t)^2 := by
  let u := (s \ t) ∪ (t \ s)
  have hu : u.Nonempty := Finset.symmDiff_nonempty.mpr hne
  let m := u.max' hu
  have hm : m ∈ u := u.max'_mem hu
  have hmax (j : Fin 15) (hj : j ∈ u) : j ≤ m := u.le_max' j hj
  have hx : x s - x t = x (s \ t) - x (t \ s) := cancelCommon s t digit
  have hw : w s - w t = w (s \ t) - w (t \ s) := cancelCommon s t (fun j => (digit j)^2)
  rw [hx, hw]
  rcases Finset.mem_union.mp hm with h | h
  · apply oriented_gap _ _ m h
    intro j hj
    refine lt_of_le_of_ne (hmax j (Finset.mem_union_right _ hj)) ?_
    rintro rfl
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hj).1
  · rw [abs_sub_comm, sub_sq_comm]
    apply oriented_gap _ _ m h
    intro j hj
    refine lt_of_le_of_ne (hmax j (Finset.mem_union_left _ hj)) ?_
    rintro rfl
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hj).1

end

end Erdos97.Digits
