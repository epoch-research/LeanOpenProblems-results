import Mathlib

/-! HeightContact9. -/

namespace Erdos101.HeightContact9
noncomputable section
open Finset Real

variable {K : Type*} [Field K] {ι : Type*} [Finite ι]

def box (v : AbsoluteValue K ℝ) (x : ι → K) : ℝ := ⨆ i, v (x i)

lemma coord_le (v : AbsoluteValue K ℝ) (x : ι → K) (i : ι) : v (x i) ≤ box v x :=
  Finite.le_ciSup (fun j => v (x j)) i

lemma box_pos (v : AbsoluteValue K ℝ) {x : ι → K} (hx : x ≠ 0) : 0 < box v x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (v.pos hi) (coord_le v x i)

lemma box_scale [Nonempty ι] (v : AbsoluteValue K ℝ) (x : ι → K) (c : K) :
    box v (c • x) = v c * box v x := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => v (x i))
  apply le_antisymm
  · refine ciSup_le (fun j => ?_)
    simpa only [Pi.smul_apply, smul_eq_mul, map_mul]
      using mul_le_mul_of_nonneg_left (coord_le v x j) (v.nonneg c)
  · change v (x i) = box v x at hi
    rw [← hi, ← map_mul]
    exact coord_le v (c • x) i

lemma log_box_scale (v : AbsoluteValue K ℝ) {x : ι → K} {c : K} (hx : x ≠ 0) (hc : c ≠ 0) :
    log (box v (c • x)) = log (v c) + log (box v x) := by
  have : Nonempty ι := ⟨(Function.ne_iff.mp hx).choose⟩
  rw [box_scale, Real.log_mul (v.pos hc).ne' (box_pos v hx).ne']

def wedge (x y : ι → K) (a : ι × ι) : K := x a.1 * y a.2 - x a.2 * y a.1

omit [Finite ι] in
lemma wedge_left_gain (x y : ι → K) (h g : K) :
    wedge x (h • (x - g • y)) = (-(h*g)) • wedge x y := by
  ext ⟨i,j⟩
  simp only [wedge, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

omit [Finite ι] in
lemma wedge_right_gain (x y : ι → K) (h g : K) :
    wedge y (h • (x - g • y)) = (-h) • wedge x y := by
  ext ⟨i,j⟩
  simp only [wedge, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

def contact (v : AbsoluteValue K ℝ) (x y : ι → K) : ℝ :=
  log (box v x) + log (box v y) - log (box v (wedge x y))

omit [Finite ι] in
private theorem nne_of_wedge {x y : ι → K} (hw : wedge x y ≠ 0) : x ≠ 0 ∧ y ≠ 0 := by
  constructor <;> rintro rfl <;> apply hw <;> ext <;> simp [wedge]

lemma box_wedge_le [Nonempty ι] (v : AbsoluteValue K ℝ) (hn : IsNonarchimedean v)
    (x y : ι → K) : box v (wedge x y) ≤ box v x * box v y := by
  refine ciSup_le (fun ⟨i,j⟩ => ?_)
  dsimp only [wedge]
  rw [sub_eq_add_neg]
  refine (hn _ _).trans ?_
  simp only [v.map_neg, map_mul, sup_le_iff]
  exact ⟨mul_le_mul (coord_le v x i) (coord_le v y j) (v.nonneg _)
    ((v.nonneg _).trans (coord_le v x i)),
    mul_le_mul (coord_le v x j) (coord_le v y i) (v.nonneg _)
    ((v.nonneg _).trans (coord_le v x j))⟩

lemma contact_nonneg (v : AbsoluteValue K ℝ) (hn : IsNonarchimedean v)
    {x y : ι → K} (hw : wedge x y ≠ 0) : 0 ≤ contact v x y := by
  obtain ⟨hx,hy⟩ := nne_of_wedge hw
  have : Nonempty ι := ⟨(Function.ne_iff.mp hx).choose⟩
  unfold contact
  rw [← Real.log_mul (box_pos v hx).ne' (box_pos v hy).ne']
  exact sub_nonneg.mpr <| Real.log_le_log (box_pos v hw) (box_wedge_le v hn x y)

theorem contact_sub_contact (v : AbsoluteValue K ℝ) {x y b : ι → K} {h g : K}
    (hw : wedge x y ≠ 0) (hh : h ≠ 0) (hg : g ≠ 0) (hb : b = h • (x - g • y)) :
    contact v x b - contact v y b = log (box v x) - log (box v y) - log (v g) := by
  subst b
  simp only [contact, wedge_left_gain, wedge_right_gain,
    log_box_scale v hw (neg_ne_zero.mpr (mul_ne_zero hh hg)),
    log_box_scale v hw (neg_ne_zero.mpr hh), v.map_neg, map_mul,
    Real.log_mul (v.pos hh).ne' (v.pos hg).ne']
  ring

theorem gain_abs_le_contacts (v : AbsoluteValue K ℝ) (hn : IsNonarchimedean v)
    {x y b : ι → K} {h g : K} (hw : wedge x y ≠ 0) (hh : h ≠ 0) (hg : g ≠ 0)
    (hb : b = h • (x - g • y)) :
    |log (box v x) - log (box v y) - log (v g)| ≤ contact v x b + contact v y b := by
  rw [← contact_sub_contact v hw hh hg hb]
  subst b
  have hx' : wedge x (h • (x - g • y)) ≠ 0 := by
    rw [wedge_left_gain]; exact smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hh hg)) hw
  have hy' : wedge y (h • (x - g • y)) ≠ 0 := by
    rw [wedge_right_gain]; exact smul_ne_zero (neg_ne_zero.mpr hh) hw
  exact (abs_sub ..).trans_eq (by rw [abs_of_nonneg (contact_nonneg v hn hx'),
    abs_of_nonneg (contact_nonneg v hn hy')])

lemma joined_log_box {ι' : Type*} [Finite ι'] (v : AbsoluteValue K ℝ)
    {x : ι → K} {y : ι' → K} {g : K} (hx : x ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0) :
    log (box v (Sum.elim x (g • y))) = max (log (box v x)) (log (box v y) + log (v g)) := by
  have : Nonempty ι := ⟨(Function.ne_iff.mp hx).choose⟩
  have : Nonempty ι' := ⟨(Function.ne_iff.mp hy).choose⟩
  have h : box v (Sum.elim x (g • y)) = max (box v x) (box v (g • y)) := by
    apply le_antisymm
    · refine ciSup_le (fun i => ?_)
      cases i with
      | inl a => exact (coord_le v x a).trans (le_max_left ..)
      | inr a => exact (coord_le v (g • y) a).trans (le_max_right ..)
    · apply max_le <;> apply ciSup_le
      · intro j; exact coord_le v (Sum.elim x (g • y)) (.inl j)
      · intro j; exact coord_le v (Sum.elim x (g • y)) (.inr j)
  rw [h, add_comm (log (box v y)), ← log_box_scale v hy hg]
  rcases le_total (box v x) (box v (g • y)) with h|h
  · rw [max_eq_right h, max_eq_right (log_le_log (box_pos v hx) h)]
  · rw [max_eq_left h, max_eq_left (log_le_log (box_pos v (smul_ne_zero hg hy)) h)]

section Catalogs
variable {V E A : Type*}
def mismatch (P : Finset V) (m g X Y : V → ℝ) : ℝ :=
  ∑ v ∈ P, m v * |X v - Y v - g v|

theorem mismatch_eq (P : Finset V) (m g X Y : V → ℝ) (hPF : ∑ v ∈ P, m v * g v = 0) :
    mismatch P m g X Y = 2 * ∑ v ∈ P, m v * max (X v) (Y v + g v) -
      ∑ v ∈ P, m v * X v - ∑ v ∈ P, m v * Y v := by
  have h : ∀ v, m v * |X v - Y v - g v| =
      2 * (m v * max (X v) (Y v + g v)) - m v * X v - m v * Y v - m v * g v := by
    intro v
    rcases le_total (X v) (Y v + g v) with h|h
    · rw [max_eq_right h, abs_of_nonpos (by linarith : X v - Y v - g v ≤ 0)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith : 0 ≤ X v - Y v - g v)]; ring
  simp only [mismatch,h, sum_sub_distrib, ← mul_sum, hPF, sub_zero]

theorem joined_height (P : Finset V) (m : V → ℝ) (v : V → AbsoluteValue K ℝ)
    (x y : V → ι → K) {g : K} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) (hg : g ≠ 0)
    (hPF : ∑ i ∈ P, m i * log (v i g) = 0) :
    mismatch P m (fun i => log (v i g)) (fun i => log (box (v i) (x i)))
      (fun i => log (box (v i) (y i))) =
    2 * ∑ i ∈ P, m i * log (box (v i) (Sum.elim (x i) (g • y i))) -
      ∑ i ∈ P, m i * log (box (v i) (x i)) - ∑ i ∈ P, m i * log (box (v i) (y i)) := by
  simp_rw [joined_log_box _ (hx _) (hy _) hg]
  exact mismatch_eq P m _ _ _ hPF

variable [Fintype E]
theorem cycle_height (P : Finset V) (m : V → ℝ) (hm : ∀ i ∈ P, 0 ≤ m i)
    (v : V → AbsoluteValue K ℝ) (N : V → A → ℝ) (src : E → A) (next : E ≃ E)
    (g : E → K) (hg : ∀ e, g e ≠ 0) (hPF : ∀ e, ∑ i ∈ P, m i * log (v i (g e)) = 0) :
    2 * ∑ i ∈ P, m i * max (log (v i (∏ e, g e))) 0 ≤
    ∑ e, mismatch P m (fun i => log (v i (g e))) (fun i => N i (src e))
      (fun i => N i (src (next e))) := by
  have hlog (i : V) : log (v i (∏ e, g e)) = ∑ e, log (v i (g e)) := by
    rw [map_prod, Real.log_prod (fun e _ => ((v i).pos (hg e)).ne')]
  have hPFall : ∑ i ∈ P, m i * log (v i (∏ e, g e)) = 0 := by
    simp_rw [hlog, mul_sum]
    rw [sum_comm]; simp [hPF]
  have h : ∀ a : ℝ, 2 * max a 0 = |a| + a := by
    intro a
    rcases le_total a 0 with h|h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have hav (i : V) : |log (v i (∏ e, g e))| ≤
      ∑ e, |N i (src e) - N i (src (next e)) - log (v i (g e))| := by
    have hs : ∑ e, (N i (src e) - N i (src (next e)) - log (v i (g e))) =
        -log (v i (∏ e, g e)) := by
      simp only [sum_sub_distrib, next.sum_comp (fun e => N i (src e)), hlog, sub_self, zero_sub]
    simpa only [hs, abs_neg] using (abs_sum_le_sum_abs
      (fun e => N i (src e) - N i (src (next e)) - log (v i (g e))) univ)
  calc
    _ = ∑ i ∈ P, (m i * |log (v i (∏ e, g e))| + m i * log (v i (∏ e, g e))) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _
      rw [mul_left_comm, h, mul_add]
    _ = ∑ i ∈ P, m i * |log (v i (∏ e, g e))| := by rw [sum_add_distrib, hPFall, add_zero]
    _ ≤ ∑ i ∈ P, m i * (∑ e, |N i (src e) - N i (src (next e)) - log (v i (g e))|) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hav i) (hm i hi)
    _ = _ := by simp only [mul_sum, mismatch]; rw [sum_comm]

end Catalogs
end
end Erdos101.HeightContact9
