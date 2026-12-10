import Submission.Geometry.FlowerBasic

/-! # The Moser crossbar between child rims 0 and 2 -/

namespace Erdos508.Geometry.Flower
open Complex

/-- The tested offset is the antipode of the desired new switch direction. -/
noncomputable def offset (u : Circle) := -(moser * u)

/-- The oriented bar from offset `t` on child 0 to `ωt` on child 2. -/
noncomputable def bar (u : Circle) : ℂ := ((hex 2 : ℂ) - 1) * ((u : ℂ) + (offset u : ℂ))

private theorem bar_norm_base : ‖((hex 2 : ℂ) - 1) * (1 - (moser : ℂ))‖ = 1 := by
  have hw : normSq ((hex 2 : ℂ) - 1) = 3 := by
    simp only [normSq_apply, hex_two, sub_re, sub_im, one_re, one_im, sixth_re, sixth_im]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
  have hm : normSq (1 - (moser : ℂ)) = 1/3 := by
    simp only [normSq_apply, sub_re, sub_im, one_re, one_im,
      show (moser : ℂ).re = 5/6 from rfl, show (moser : ℂ).im = Real.sqrt 11/6 from rfl]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (11 : ℝ))]
  rw [Complex.norm_def, Real.sqrt_eq_one, normSq_mul, hw, hm]; norm_num

private theorem bar_det_base :
    (star (-(moser : ℂ)) * (((hex 2 : ℂ) - 1) * (1 - (moser : ℂ)))).im ≠ 0 := by
  have hf : star (-(moser : ℂ)) * (((hex 2 : ℂ) - 1) * (1 - (moser : ℂ))) =
      ((hex 2 : ℂ) - 1) * (1 - star (moser : ℂ)) := by
    rw [star_neg]
    linear_combination ((hex 2 : ℂ) - 1) * star_coe_mul_self moser
  rw [hf]
  simp only [mul_im, hex_two, sub_re, sub_im, one_re, one_im, star_def, conj_re, conj_im,
    sixth_re, sixth_im, show (moser : ℂ).re = 5/6 from rfl,
    show (moser : ℂ).im = Real.sqrt 11/6 from rfl]
  have hlt : Real.sqrt 3 < Real.sqrt 11 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [Real.sqrt_nonneg 11]

/-- The bar has unit length and is transverse at the endpoint on rim 0. -/
theorem moser_bar (x : ℂ) (u : Circle) :
    ‖bar u‖ = 1 ∧ (star (offset u : ℂ) * bar u).im ≠ 0 ∧
    foot x u 0 + (offset u : ℂ) + bar u = foot x u 2 + ((offset u * hex 2 : Circle) : ℂ) := by
  have ho : (offset u : ℂ) = (u : ℂ) * -(moser : ℂ) := by
    simp only [offset, Circle.coe_neg, Circle.coe_mul]; ring
  have hf : bar u = (u : ℂ) * (((hex 2 : ℂ) - 1) * (1 - (moser : ℂ))) := by rw [bar, ho]; ring
  constructor
  · rw [hf, norm_mul, Circle.norm_coe, one_mul, bar_norm_base]
  constructor
  · rw [ho, hf, turn_det]; exact bar_det_base
  · simp only [bar, foot, dir, hex_zero, Circle.coe_mul, mul_one]; ring

/-- A transverse unit bar between identically named readings forces a switch.
In the absence of either bit, the other has a whole arc on the first rim;
its mere closed membership on the second rim then contradicts the shadow. -/
theorem switch_of_matching_bar {C : Cover} (hs : C.Shadows) {x y n : ℂ} {v w : Circle}
    {a b : Fin 5} (hp : C.PairAt a b x) (ha : Hit C x v a → Hit C y w a)
    (hb : Hit C x v b → Hit C y w b) (hn : ‖n‖ = 1) (ht : (star (v : ℂ) * n).im ≠ 0)
    (he : x + (v : ℂ) + n = y + (w : ℂ)) : Hit C x v a ∧ Hit C x v b := by
  have noarc (k : Fin 5) (hh : Hit C y w k) (harc : C.Arc x (v : ℂ) k) : False :=
    hs x v n k harc hn ht (he ▸ hh)
  constructor
  · by_contra h
    exact noarc b (hb ((hp v).resolve_left h)) (arc_of_missing hp.symm h)
  · by_contra h
    exact noarc a (ha ((hp v).resolve_right h)) (arc_of_missing hp h)

end Erdos508.Geometry.Flower
