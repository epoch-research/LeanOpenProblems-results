import Submission.A.Base

noncomputable section
namespace Erdos104.A
open Erdos104 D Cu
variable {v w p q a b c : Pt}

theorem sq_len (v : Pt) : len v ^ 2 = sq v :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem len_nn (v : Pt) : 0 ≤ len v := Real.sqrt_nonneg _

@[simp] theorem len_zero : len 0 = 0 := by simp [len, sq]

theorem len_norm (v : Pt) : ‖v‖ ≤ len v ∧ len v ≤ 2 * ‖v‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hx : |v.1| ≤ len v := by
    rw [← sq_le_sq₀ (abs_nonneg _) (len_nn _), sq_abs, sq_len, sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hy : |v.2| ≤ len v := by
    rw [← sq_le_sq₀ (abs_nonneg _) (len_nn _), sq_abs, sq_len, sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨max_le hx hy, ?_⟩
  have h : 0 ≤ max |v.1| |v.2| := (abs_nonneg _).trans (le_max_left _ _)
  rw [← sq_le_sq₀ (len_nn _) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h), sq_len, sq]
  have h₁ := (sq_le_sq₀ (abs_nonneg _) h).mpr (le_max_left |v.1| |v.2|)
  have h₂ := (sq_le_sq₀ (abs_nonneg _) h).mpr (le_max_right |v.1| |v.2|)
  rw [sq_abs] at h₁ h₂
  nlinarith only [h₁, h₂, sq_nonneg (max |v.1| |v.2|)]

theorem len_eq_zero : len v = 0 ↔ v = 0 := by
  refine ⟨fun h => norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)), ?_⟩
  · exact (len_norm v).1.trans h.le
  · rintro rfl; exact len_zero

theorem len_sub (p q : Pt) : len (p-q) = len (q-p) := by
  unfold len
  congr 1
  simp only [sq, Prod.fst_sub, Prod.snd_sub]
  ring

theorem len_unit (h : eqOne a p) : len (p-a) = 1 := by
  change sq (p-a) = 1 at h
  rw [len, h, Real.sqrt_one]

theorem det_dot (v w : Pt) : dot v w ^2 + det v w ^2 = len v ^2 * len w ^2 := by
  rw [sq_len, sq_len]
  unfold dot det sq
  ring

theorem dot_le (v w : Pt) : |dot v w| ≤ len v * len w := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (len_nn _) (len_nn _)), sq_abs, mul_pow,
      ← det_dot]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem det_le (v w : Pt) : |det v w| ≤ len v * len w := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (len_nn _) (len_nn _)), sq_abs, mul_pow,
      ← det_dot]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem len_add (v w : Pt) : len (v+w) ≤ len v + len w := by
  rw [← sq_le_sq₀ (len_nn _) (add_nonneg (len_nn _) (len_nn _))]
  have h : len (v+w)^2 = len v^2 + len w^2 + 2 * dot v w := by
    simp only [sq_len, sq, dot, Prod.fst_add, Prod.snd_add]
    ring
  rw [h]
  linarith only [(le_abs_self _).trans (dot_le v w)]

theorem tri (v w p : Pt) : len (v-p) ≤ len (v-w) + len (w-p) := by
  simpa only [sub_add_sub_cancel] using len_add (v-w) (w-p)

theorem ang_symm (p a b : Pt) : ang p a b = ang p b a := by
  unfold ang
  rw [show det (p-a) (p-b) = -det (p-b) (p-a) by unfold det; ring, abs_neg]

theorem gap_pos (h : Regular p a b c) : 0 < gap p a b c :=
  lt_min (abs_pos.mpr h.ab) (lt_min (abs_pos.mpr h.bc) (abs_pos.mpr h.ca))

theorem gap_le (h : Regular p a b c) : gap p a b c ≤ 1 := by
  refine (min_le_left _ _).trans ?_
  simpa only [ang, len_unit h.ia, len_unit h.ib, one_mul] using det_le (p-a) (p-b)

theorem ang_prod (ha : eqOne a p) (hb : eqOne b p) :
  2 * ang p a b = len (a-b) * len (a+b-2•p) := by
  have hd : dot (a-b) (a+b-2•p) = 0 := by
    simp only [dot, two_smul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    unfold eqOne at ha hb
    linarith only [ha, hb]
  have ht : det (a-b) (a+b-2•p) = 2 * det (p-a) (p-b) := by
    simp only [det, two_smul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    ring
  unfold ang
  rw [← sq_eq_sq₀ (by positivity) (mul_nonneg (len_nn _) (len_nn _)), mul_pow, sq_abs,
      mul_pow, ← det_dot, hd, ht, mul_pow, zero_pow (by decide : 2 ≠ 0), zero_add]

theorem chord (ha : eqOne a p) (hb : eqOne b p) :
  len (a-b)^2 + len (a+b-2•p)^2 = 4 := by
  simp only [sq_len, sq, two_smul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  unfold eqOne at ha hb
  linarith only [ha, hb]

end Erdos104.A
