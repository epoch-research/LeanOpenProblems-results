import FormalConjecturesUtil

/-! # Maximal support on a regular orbit from two neighboring inequalities -/
namespace E97Core.RotationCert
open Real

noncomputable def val (x y t : ℝ) : ℝ := x * Real.cos t + y * Real.sin t

private lemma pieces {h u : ℝ} (hh : 0 < h) (hh' : 2*h < Real.pi)
    (hlo : h ≤ u) (hhi : u ≤ Real.pi - h) :
    0 < Real.sin h ∧ 0 < Real.sin u ∧ 0 ≤ Real.sin (u+h) ∧ 0 ≤ Real.sin (u-h) ∧
      0 < Real.sin (u+h) + Real.sin (u-h) := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi hh (show h < Real.pi by linarith)
  have h2 := Real.sin_pos_of_pos_of_lt_pi (show 0 < u by linarith) (show u < Real.pi by linarith)
  have h3 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ u+h by linarith) (show u+h ≤ Real.pi by linarith)
  have h4 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ u-h by linarith) (show u-h ≤ Real.pi by linarith)
  exact ⟨h1,h2,h3,h4,by rw [Real.sin_add, Real.sin_sub]; linarith [mul_pos h2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩ : Real.cos h>0)]⟩

private lemma key (x y h u : ℝ) :
    (x * Real.sin h - y * Real.cos h) * Real.sin (u+h) +
      (x * Real.sin h + y * Real.cos h) * Real.sin (u-h) =
    Real.sin (2*h) * (x * Real.sin u - y * Real.cos u) := by
  rw [Real.sin_add, Real.sin_sub, Real.sin_two_mul]; ring

private lemma valdiff (x y t : ℝ) :
    x - val x y (2*t) = 2 * Real.sin t * (x * Real.sin t - y * Real.cos t) := by
  unfold val
  rw [Real.cos_two_mul_eq_one_sub,Real.sin_two_mul]; ring

private lemma valneg (x y t : ℝ) :
    x - val x y (-(2*t)) = 2 * Real.sin t * (x * Real.sin t + y * Real.cos t) := by
  unfold val; rw [Real.cos_neg, Real.sin_neg, Real.cos_two_mul_eq_one_sub, Real.sin_two_mul]; ring

lemma allAway_le {x y h u : ℝ} (hh : 0 < h) (hh' : 2*h < Real.pi)
    (hlo : h ≤ u) (hhi : u ≤ Real.pi - h)
    (hpos : val x y (2*h) ≤ x) (hneg : val x y (-(2*h)) ≤ x) :
    val x y (2*u) ≤ x := by
  obtain ⟨sh,su,sa,sb,ss⟩ := pieces hh hh' hlo hhi
  have st : 0 < Real.sin (2*h) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hh'
  have h₁ : 0 ≤ x * Real.sin h - y * Real.cos h := (mul_nonneg_iff_of_pos_left (mul_pos (by norm_num : (0:ℝ)<2) sh)).1 (by rw [←valdiff]; linarith)
  have h₂ : 0 ≤ x * Real.sin h + y * Real.cos h := (mul_nonneg_iff_of_pos_left (mul_pos (by norm_num : (0:ℝ)<2) sh)).1 (by rw [←valneg]; linarith)
  have hx := add_nonneg (mul_nonneg h₁ sa) (mul_nonneg h₂ sb)
  rw [key] at hx
  have hy := (mul_nonneg_iff_of_pos_left st).1 hx
  have hz := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) su.le) hy
  rwa [← valdiff, sub_nonneg] at hz

lemma allAway_lt {x y h u : ℝ} (hh : 0 < h) (hh' : 2*h < Real.pi)
    (hlo : h ≤ u) (hhi : u ≤ Real.pi - h)
    (hpos : val x y (2*h) < x) (hneg : val x y (-(2*h)) < x) :
    val x y (2*u) < x := by
  obtain ⟨sh,su,sa,sb,ss⟩ := pieces hh hh' hlo hhi
  have st : 0 < Real.sin (2*h) := Real.sin_pos_of_pos_of_lt_pi (by positivity) hh'
  have h₁ : 0 < x * Real.sin h - y * Real.cos h := (mul_pos_iff_of_pos_left (mul_pos (by norm_num : (0:ℝ)<2) sh)).1 (by rw [←valdiff]; linarith)
  have h₂ : 0 < x * Real.sin h + y * Real.cos h := (mul_pos_iff_of_pos_left (mul_pos (by norm_num : (0:ℝ)<2) sh)).1 (by rw [←valneg]; linarith)
  have hx : 0 < (x * Real.sin h - y * Real.cos h) * Real.sin (u+h) + (x * Real.sin h + y * Real.cos h) * Real.sin (u-h) := by
    by_cases hs : 0 < Real.sin (u+h)
    · exact add_pos_of_pos_of_nonneg (mul_pos h₁ hs) (mul_nonneg h₂.le sb)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h₁.le sa) (mul_pos h₂ (by linarith))
  rw [key] at hx
  have hy := (mul_pos_iff_of_pos_left st).1 hx
  have hz := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) su) hy
  rwa [← valdiff, sub_pos] at hz

noncomputable def rt (h : ℝ) (k : ℤ) : ℂ := Complex.exp (↑(2 * (k : ℝ) * h) * Complex.I)
noncomputable def proj (h : ℝ) (z : ℂ) (k : ℤ) : ℝ := (z * rt h k).re

lemma rt_add (h : ℝ) (a b : ℤ) : rt h (a+b) = rt h a * rt h b := by
  unfold rt; rw [← Complex.exp_add]; push_cast; ring_nf

@[simp] lemma rt_zero (h : ℝ) : rt h 0 = 1 := by simp [rt]
@[simp] lemma proj_zero (h : ℝ) (z : ℂ) : proj h z 0 = z.re := by simp [proj]
lemma proj_add (h : ℝ) (z : ℂ) (a b : ℤ) : proj h z (a+b) = proj h (z*rt h a) b := by
  simp only [proj, rt_add, mul_assoc]
lemma proj_val (h : ℝ) (z : ℂ) (k : ℤ) : proj h z k = val z.re (-z.im) (2*(k:ℝ)*h) := by
  simp only [proj,rt,val,Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    sub_eq_add_neg,neg_mul]

lemma rt_mod {N : ℕ} (hN : 0 < N) (j : ℤ) : rt (π / N) (j % N) = rt (π / N) j := by
  conv_rhs => rw [← Int.emod_add_ediv_mul j N, rt_add]
  suffices rt (π/(N:ℝ)) (j / (N:ℤ) * (N:ℤ)) = 1 by rw [this, mul_one]
  unfold rt
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [show (↑(2 * ((j / (N : ℤ) * (N:ℤ):ℤ):ℝ) * (π / N)) : ℂ) * Complex.I =
        (↑(j/(N:ℤ)) : ℂ) * (2 * (↑π:ℂ) * Complex.I) by push_cast; field_simp [hN0]]
  exact Complex.exp_int_mul_two_pi_mul_I _

private lemma hrange {N : ℕ} (hN : 2 < N) (k : ℤ) (hnz : k % N ≠ 0) :
    0 < π/N ∧ 2*(π/N)<π ∧ π/N ≤ ((k%(N:ℤ):ℤ):ℝ)*(π/N) ∧
      ((k%(N:ℤ):ℤ):ℝ)*(π/N) ≤ π - π/N := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : (2 :ℝ) < N := by exact_mod_cast hN
  have hilo : 0 ≤ k%(N:ℤ) := Int.emod_nonneg _ (by omega)
  have hihi := Int.emod_lt_of_pos k (show (0:ℤ)<N by omega)
  have lo : (1:ℝ) ≤ ((k%(N:ℤ):ℤ):ℝ) := by exact_mod_cast (show 1 ≤ k%(N:ℤ) by omega)
  have hi : ((k%(N:ℤ):ℤ):ℝ) + 1 ≤ N := by exact_mod_cast (show k%(N:ℤ) + 1 ≤ (N:ℤ) by omega)
  have ha : 0 < π / N := div_pos Real.pi_pos hp
  refine ⟨ha, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc,div_lt_iff₀ hp]; nlinarith [mul_pos (sub_pos.mpr hn) Real.pi_pos]
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right lo ha.le
  · have := mul_le_mul_of_nonneg_right hi ha.le; rw [add_mul,one_mul,mul_div_cancel₀ _ hp.ne'] at this; linarith

lemma proj_le_center {N : ℕ} (hN : 2 < N) (z : ℂ) (k : ℤ)
    (hp : proj (π/N) z 1 ≤ z.re) (hm : proj (π/N) z (-1) ≤ z.re) :
    proj (π/N) z k ≤ z.re := by
  rw [proj, ←rt_mod (N := N) (by omega)]; change proj _ _ (k%N) ≤ _
  by_cases hnz : k % (N:ℤ) = 0
  · simp [hnz]
  · obtain ⟨ha,hb,hc,hd⟩ := hrange hN k hnz
    rw [proj_val, mul_assoc]
    simp only [proj_val, Int.cast_one, Int.cast_neg, mul_one, mul_neg, neg_mul] at hp hm
    apply allAway_le ha hb hc hd hp hm

lemma proj_lt_center {N : ℕ} (hN : 2 < N) (z : ℂ) (k : ℤ) (hnz : k % N ≠ 0)
    (hp : proj (π/N) z 1 < z.re) (hm : proj (π/N) z (-1) < z.re) :
    proj (π/N) z k < z.re := by
  rw [proj, ←rt_mod (N:=N) (by omega)]; change proj _ _ (k%N) < _
  obtain ⟨ha,hb,hc,hd⟩ := hrange hN k hnz
  rw [proj_val, mul_assoc]
  simp only [proj_val, Int.cast_one, Int.cast_neg, mul_one, mul_neg, neg_mul] at hp hm
  apply allAway_lt ha hb hc hd hp hm

lemma max_of_neighbors {N : ℕ} (hN : 2 < N) (z : ℂ) (k a : ℤ)
    (hp : proj (π/N) z (a+1) ≤ proj (π/N) z a)
    (hm : proj (π/N) z (a-1) ≤ proj (π/N) z a) : proj (π/N) z k ≤ proj (π/N) z a := by
  rw [sub_eq_add_neg] at hm
  rw [proj_add] at hp hm
  calc proj _ z k = proj _ z (a+(k-a)) := by congr 1; omega
       _ = proj _ (z*rt _ a) (k-a) := proj_add ..
       _ ≤ (z * rt _ a).re := proj_le_center hN _ _ hp hm

lemma max_three {N : ℕ} (hN : 2 < N) (z : ℂ) (k : ℤ)
    (hp : proj (π/N) z 2 ≤ proj (π/N) z 1) (hm : proj (π/N) z (-2) ≤ proj (π/N) z (-1)) :
    proj (π/N) z k ≤ max (proj (π/N) z (-1)) (max (proj (π/N) z 0) (proj (π/N) z 1)) := by
  let f := proj (π/N) z
  change f k ≤ max (f (-1)) (max (f 0) (f 1))
  have h (a : ℤ) (h₁ : f (a+1) ≤ f a) (h₂ : f (a-1) ≤ f a) : f k ≤ f a :=
    max_of_neighbors hN z k a h₁ h₂
  have hl : f (-2) ≤ f (-1) := hm
  have hr : f 2 ≤ f 1 := hp
  have leM1 : f 1 ≤ max (f (-1)) (max (f 0) (f 1)) :=
    le_trans (le_max_right (f 0) (f 1)) (le_max_right (f (-1)) (max (f 0) (f 1)))
  have leM0 : f 0 ≤ max (f (-1)) (max (f 0) (f 1)) :=
    le_trans (le_max_left (f 0) (f 1)) (le_max_right (f (-1)) (max (f 0) (f 1)))
  have leMm : f (-1) ≤ max (f (-1)) (max (f 0) (f 1)) :=
    le_max_left (f (-1)) (max (f 0) (f 1))
  by_cases hv : f 0 ≤ f 1
  · exact le_trans (h 1 (by norm_num1; assumption) (by norm_num1; assumption)) leM1
  · by_cases hw : f 0 ≤ f (-1)
    · exact le_trans (h (-1) (by norm_num1; assumption) (by norm_num1; assumption)) leMm
    · exact le_trans (h 0 (by norm_num1; exact (not_le.mp hv).le) (by norm_num1; exact (not_le.mp hw).le)) leM0

end E97Core.RotationCert
