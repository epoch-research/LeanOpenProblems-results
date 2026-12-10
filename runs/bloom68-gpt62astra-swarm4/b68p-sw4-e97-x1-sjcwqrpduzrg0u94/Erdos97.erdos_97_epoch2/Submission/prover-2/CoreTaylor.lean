import Submission.CorePoly

/-!
# Certified quadratic estimates for the bar equations

Each edge row involves four scalar slots. The last slot already includes the reflection,
so both axis endpoints and repeated coordinate indices are allowed. The symmetric form below
is obtained *after* using the exact orthogonality of the rotation. Thus approximating its two
trigonometric coefficients only affects bilinear cross terms, not the squares of the slots.
-/

namespace E97Core
noncomputable section

private theorem posK : 0 < (K : ℝ) := by exact_mod_cast K_pos
private theorem posD : 0 < (D : ℝ) := by exact_mod_cast D_pos
private theorem posR : 0 < (R : ℝ) := by exact_mod_cast R_pos

private structure Slots where
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ

private def slots (e : Row) (z : Row → ℝ) : Slots :=
  ⟨z (ix (ei e)), height z (ei e), z (ix (ej e)), (es e : ℝ) * height z (ej e)⟩

/- The exact symmetric row form is a dot product plus two more dot products with signed
permutations of the second vector. Only the latter two carry approximate coefficients. -/
private def dot4 (a b : Slots) : ℝ := a.x * b.x + a.y * b.y + a.u * b.u + a.v * b.v
private def swapC (b : Slots) : Slots := ⟨b.u, b.v, b.x, b.y⟩
private def swapS (b : Slots) : Slots := ⟨-b.v, b.u, b.y, -b.x⟩
private def form (c s : ℝ) (a b : Slots) : ℝ :=
  dot4 a b + c * dot4 a (swapC b) + s * dot4 a (swapS b)

private def theta (e : Row) : ℝ := ((-ek e : ℤ) : ℝ) * angle
private def cm (e : Row) : ℝ := (cI e : ℝ) / (D : ℝ)
private def sm (e : Row) : ℝ := (sI e : ℝ) / (D : ℝ)

private theorem rot_re' (k : ℤ) : (rot k).re = Real.cos ((k : ℝ) * angle) := by
  rw [rot, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem rot_im' (k : ℤ) : (rot k).im = Real.sin ((k : ℝ) * angle) := by
  rw [rot, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]

private theorem rot_sq (k : ℤ) : Complex.normSq (rot k) = 1 := by
  simpa only [Complex.normSq_apply, rot_re', rot_im', pow_two] using
    (Real.cos_sq_add_sin_sq ((k : ℝ) * angle))

private theorem barF_eq (e : Row) (z : Row → ℝ) :
    barF z e = form (Real.cos (theta e)) (Real.sin (theta e)) (slots e z) (slots e z) - 1 := by
  rw [barF, Complex.normSq_add, Complex.normSq_mul, rot_sq, one_mul]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.mul_im, rot_re', rot_im', theta, site, symm, form, dot4, swapC, swapS, slots]
  ring

private theorem x0_x (i : Vertex) : x0 (ix i) = (X i : ℝ) / (K : ℝ) := rfl

private theorem x0_y (i : Vertex) : height x0 i = (Y i : ℝ) / (K : ℝ) := by
  by_cases h : i = 0 <;> simp [height, Y, x0, h]

private theorem fmid_eq (e : Row) :
    fmid e = form (cm e) (sm e) (slots e x0) (slots e x0) - 1 := by
  simp only [fmid, fI, huI, hvI, cm, sm, form, dot4, swapC, swapS, slots, x0_x, x0_y,
    Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_ofNat]
  rcases es_cases e with h | h <;> rw [h] <;> push_cast <;>
    field_simp [posK.ne', posD.ne'] <;> ring

private theorem sum_one_slot (i : Row) (m : ℤ) (d : Row → ℝ) :
    (∑ a : Row, ((if a = i then m else 0 : ℤ) : ℝ) * d a) = (m : ℝ) * d i := by
  simp [Int.cast_ite, ite_mul]

private theorem sum_height_slot (v : Vertex) (m : ℤ) (d : Row → ℝ) :
    (∑ a : Row, ((if v ≠ 0 ∧ a = iy v then m else 0 : ℤ) : ℝ) * d a) =
      (m : ℝ) * height d v := by
  by_cases h : v = 0
  · simp [h, height]
  · simpa only [ne_eq, h, not_false_eq_true, true_and, height, if_false] using
      sum_one_slot (iy v) m d

/-- Evaluate the sparse row on `d` without any assumption that its four indices are distinct. -/
private theorem sum_jmid_eq (e : Row) (d : Row → ℝ) :
    (∑ a, jmid e a * d a) = 2 * form (cm e) (sm e) (slots e x0) (slots e d) := by
  calc
    _ = (∑ a, (jI e a : ℝ) * d a) / ((D : ℝ) * (K : ℝ)) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by unfold jmid; ring
    _ = _ := by
      simp only [jI, Int.cast_add, add_mul, Finset.sum_add_distrib, sum_one_slot, sum_height_slot]
      simp only [cm, sm, form, dot4, swapC, swapS, slots, x0_x, x0_y, huI, hvI, Int.cast_add,
        Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
      field_simp [posK.ne', posD.ne']
      ring

private theorem coeff_close (hc : |Real.cos angle - (C : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ))
    (hs : |Real.sin angle - (S : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ)) (e : Row) :
    |Real.cos (theta e) - cm e| ≤ 2 / (D : ℝ) ∧ |Real.sin (theta e) - sm e| ≤ 2 / (D : ℝ) := by
  rcases ek_cases e with h | h | h
  · simpa [theta, cm, sm, cI, sI, h] using And.intro hc hs
  · simp [theta, cm, sm, cI, sI, h, posD.ne', div_nonneg (by norm_num : (0 : ℝ) ≤ 2) posD.le]
  · constructor
    · simpa [theta, cm, cI, h] using hc
    · simpa only [theta, sm, sI, h, Int.cast_neg, Int.cast_one, neg_one_mul, Real.sin_neg,
        neg_div, neg_sub_neg, abs_sub_comm ((S : ℝ) / D) (Real.sin angle)] using hs

private def within (a : Slots) (m : ℝ) : Prop :=
  |a.x| ≤ m ∧ |a.y| ≤ m ∧ |a.u| ≤ m ∧ |a.v| ≤ m

private theorem slots_bound (e : Row) {z : Row → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hz : ∀ a, |z a| ≤ m) : within (slots e z) m := by
  have hy (i : Vertex) : |height z i| ≤ m := by
    by_cases h : i = 0
    · simpa [height, h] using hm
    · simpa [height, h] using hz (iy i)
  have hsign : |(es e : ℝ)| = 1 := by rcases es_cases e with h | h <;> simp [h]
  simp only [within, slots, abs_mul, hsign, one_mul]
  exact ⟨hz (ix (ei e)), hy (ei e), hz (ix (ej e)), hy (ej e)⟩

private theorem slots_norm (e : Row) {z : Row → ℝ} {m : ℝ} (hm : ‖z‖ ≤ m) :
    within (slots e z) m := by
  apply slots_bound e ((norm_nonneg z).trans hm)
  intro a
  simpa only [Real.norm_eq_abs] using (norm_le_pi_norm z a).trans hm

private theorem slots_unit (hc0 : ∀ r, |centerI r| < K) (e : Row) : within (slots e x0) 1 := by
  apply slots_bound e zero_le_one
  intro r
  rw [x0, abs_div, abs_of_pos posK, div_le_one posK]
  exact_mod_cast (hc0 r).le

private theorem add_bound {a b m n : ℝ} (ha : |a| ≤ m) (hb : |b| ≤ n) : |a + b| ≤ m + n :=
  (abs_add_le _ _).trans (add_le_add ha hb)

private theorem mul_bound {a b m n : ℝ} (ha : |a| ≤ m) (hb : |b| ≤ n) : |a * b| ≤ m * n := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem dot4_bound {a b : Slots} {m n : ℝ} (ha : within a m) (hb : within b n) :
    |dot4 a b| ≤ 4 * m * n := by
  calc
    _ ≤ _ := add_bound (add_bound (add_bound (mul_bound ha.1 hb.1) (mul_bound ha.2.1 hb.2.1))
      (mul_bound ha.2.2.1 hb.2.2.1)) (mul_bound ha.2.2.2 hb.2.2.2)
    _ = _ := by ring

private theorem swapC_bound {b : Slots} {n : ℝ} (h : within b n) : within (swapC b) n :=
  ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

private theorem swapS_bound {b : Slots} {n : ℝ} (h : within b n) : within (swapS b) n :=
  ⟨by simpa [swapS] using h.2.2.2, h.2.2.1, h.2.1, by simpa [swapS] using h.1⟩

private theorem form_bound {a b : Slots} {m n c s : ℝ} (ha : within a m) (hb : within b n)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) : |form c s a b| ≤ 12 * m * n := by
  calc
    _ ≤ _ := add_bound
      (add_bound (dot4_bound ha hb) (mul_bound hc (dot4_bound ha (swapC_bound hb))))
      (mul_bound hs (dot4_bound ha (swapS_bound hb)))
    _ = _ := by ring

private theorem form_err {a b : Slots} {m n c s c' s' t : ℝ} (ha : within a m) (hb : within b n)
    (hc : |c - c'| ≤ t) (hs : |s - s'| ≤ t) : |form c s a b - form c' s' a b| ≤ 8 * t * m * n := by
  rw [show form c s a b - form c' s' a b =
      (c - c') * dot4 a (swapC b) + (s - s') * dot4 a (swapS b) by unfold form; ring]
  calc
    _ ≤ _ := add_bound (mul_bound hc (dot4_bound ha (swapC_bound hb)))
        (mul_bound hs (dot4_bound ha (swapS_bound hb)))
    _ = _ := by ring

/-- Rowwise error of the rounded trigonometric polynomial at the certified center. -/
theorem barF_center_le (hc : |Real.cos angle - (C : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ))
    (hs : |Real.sin angle - (S : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ)) (hc0 : ∀ r, |centerI r| < K)
    (e : Row) : |barF x0 e - fmid e| ≤ 16 / (D : ℝ) := by
  obtain ⟨h₁, h₂⟩ := coeff_close hc hs e
  rw [barF_eq, fmid_eq, sub_sub_sub_cancel_right]
  exact (form_err (slots_unit hc0 e) (slots_unit hc0 e) h₁ h₂).trans_eq (by ring)

private def slotSub (a b : Slots) : Slots := ⟨a.x - b.x, a.y - b.y, a.u - b.u, a.v - b.v⟩

private theorem slots_sub (e : Row) (p q : Row → ℝ) :
    slots e (p - q) = slotSub (slots e p) (slots e q) := by
  have hy (i : Vertex) : height (p - q) i = height p i - height q i := by
    by_cases h : i = 0 <;> simp [height, h]
  simp only [slots, slotSub, hy, Pi.sub_apply, mul_sub]

/-- Two-point polarization around `b`; coefficients are rounded only in the last summand. -/
private theorem quadratic_identity (c s c' s' : ℝ) (p q b : Slots) :
    (form c s p p - 1) - (form c s q q - 1) - 2 * form c' s' b (slotSub p q) =
      form c s (slotSub p b) (slotSub p q) + form c s (slotSub q b) (slotSub p q) +
        2 * (form c s b (slotSub p q) - form c' s' b (slotSub p q)) := by
  dsimp only [form, slotSub, dot4, swapC, swapS]
  ring

/-- Uniform two-point remainder on the certified sup-norm ball. The derivative term is exactly
    the action of the rounded sparse Jacobian, even when slots of a row coincide. -/
theorem barF_remainder (hc : |Real.cos angle - (C : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ))
    (hs : |Real.sin angle - (S : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ)) (hc0 : ∀ r, |centerI r| < K)
    (p q : Row → ℝ) (hp : ‖p - x0‖ ≤ 1 / (R : ℝ)) (hq : ‖q - x0‖ ≤ 1 / (R : ℝ))
    (e : Row) :
    |barF p e - barF q e - (∑ a, jmid e a * (p a - q a))| ≤
      (32 / (D : ℝ) + 32 / (R : ℝ)) * ‖p - q‖ := by
  obtain ⟨h₁, h₂⟩ := coeff_close hc hs e
  let c := Real.cos (theta e)
  let s := Real.sin (theta e)
  have hcos : |c| ≤ 1 := Real.abs_cos_le_one _
  have hsin : |s| ≤ 1 := Real.abs_sin_le_one _
  have hsub := slots_norm e (le_refl ‖p - q‖)
  have h := add_bound (add_bound (form_bound (slots_norm e hp) hsub hcos hsin)
    (form_bound (slots_norm e hq) hsub hcos hsin))
    (mul_bound (by norm_num : |(2 : ℝ)| ≤ 2) (form_err (slots_unit hc0 e) hsub h₁ h₂))
  change |barF p e - barF q e - (∑ a, jmid e a * (p - q) a)| ≤ _
  rw [barF_eq, barF_eq, sum_jmid_eq, slots_sub, quadratic_identity]
  simp only [slots_sub] at h
  calc
    _ ≤ _ := h
    _ = (32 / (D : ℝ) + 24 / (R : ℝ)) * ‖p - q‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add_right (div_le_div_of_nonneg_right (by norm_num : (24 : ℝ) ≤ 32) posR.le) _)
      (norm_nonneg _)

end
end E97Core
