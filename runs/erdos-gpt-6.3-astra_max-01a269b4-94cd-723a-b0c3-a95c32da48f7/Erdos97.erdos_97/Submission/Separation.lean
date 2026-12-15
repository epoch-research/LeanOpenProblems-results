import Submission.Asymptotics

/-!
# Strict separation estimates for the three layers

Normalize the layer containing the point of support to be the one near `1`,
by factoring out a common power of `w = turn t`. Write `z` for the base of
this point and `z'` for the other base. Use a normal `D z` with `D = 1 + i t + o(t)`.

* Within the layer the support inequality is at scale `t²`, and follows from
  the strictly negative limiting coefficient for different profile weights.
* For a layer below, the relative power of `w` tends to zero.
* For a layer two steps up, `t² w²` tends to `-1`.
* For one step up, the large imaginary part of `w` multiplies a first-order term,
  and here we use that all the weights are in `[0, 1/4)`.
-/

noncomputable section
namespace Erdos97.Construction
open Complex Filter Topology
open scoped ComplexConjugate

variable {a : Index → ℝ} {f g D : Param → ℂ} {x y : ℝ}

/-- Polarization, with the extra tilt term separated from the radial term. -/
lemma chord_formula (t : ℝ) (z z' d : ℂ) :
    (normSq z' - 1) / t^2 - (normSq z - 1) / t^2 - normSq ((z' - z) / (t : ℂ)) +
      2 * (conj (((d - 1) / (t : ℂ)) * z) * ((z' - z) / (t : ℂ))).re =
    2 * (conj (d * z) * (z' - z)).re / t^2 := by
  rw [normSq_div, normSq_ofReal, div_mul_eq_mul_div, map_div₀, conj_ofReal, div_mul_div_comm,
    ← ofReal_mul, div_ofReal_re, ← sq, ← mul_div_assoc, ← sub_div, ← sub_div, ← add_div]
  congr 1
  rw [normSq_sub, sub_mul, one_mul, map_sub, sub_mul, sub_re,
    mul_sub (conj z), sub_re, mul_comm (conj z) z', ← normSq_eq_conj_mul_self, ofReal_re]
  ring

lemma support_same (hf : Shape a f x) (hg : Shape a g y) (hD : Jet a D I)
    (hne : x ≠ y) :
    ∀ᶠ u in paramFilter a, (conj (D u * f u) * (g u - f u)).re < 0 := by
  have hv : Tendsto (fun u => (g u - f u) / (u.1 : ℂ)) (paramFilter a)
      (𝓝 (2 * I * y - 2 * I * x)) := by
    refine (hg.jet.vel.sub hf.jet.vel).congr' (Eventually.of_forall fun u => ?_)
    ring
  have hlen := (continuous_normSq.tendsto _).comp hv
  have htilt := (continuous_conj.tendsto _).comp (hD.vel.mul hf.jet.val)
  have hdot := (continuous_re.tendsto _).comp (htilt.mul hv)
  have h := ((hg.radial.sub hf.radial).sub hlen).add (hdot.const_mul 2)
  have e : -4*y - -4*x - normSq (2 * I * y - 2 * I * x) +
      2 * (conj (I * 1) * (2 * I * y - 2 * I * x)).re = -4 * (y - x)^2 := by
    simp [normSq_apply, mul_im, mul_re]
    ring
  rw [e] at h
  have hn : -4 * (y - x)^2 < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))
  filter_upwards [h.eventually_lt_const hn] with u hu
  simp only [Function.comp_apply, chord_formula] at hu
  exact neg_of_mul_neg_right (neg_of_div_neg_left hu (sq_nonneg _)) zero_le_two

lemma tendsto_turn_inv (a : Index → ℝ) :
    Tendsto (fun u => (turn u.1)⁻¹) (paramFilter a) (𝓝 0) := by
  have h := ((tendsto_t a).ofReal.mul (tendsto_auxB a)).neg
  rw [ofReal_zero, zero_mul, neg_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_zero a] with u hu
  symm
  apply inv_eq_of_mul_eq_one_left
  change -offset u.1 * turn u.1 = 1
  rw [neg_mul, mul_comm, turn_mul_offset hu, neg_neg]

lemma support_down (hf : Shape a f x) (hg : Shape a g y) (hD : Jet a D I)
    (k : ℕ) (hk : k ≠ 0) :
    ∀ᶠ u in paramFilter a,
      (conj (D u * f u) * ((turn u.1)⁻¹ ^ k * g u - f u)).re < 0 := by
  have hw := (tendsto_turn_inv a).pow k
  rw [zero_pow hk] at hw
  have h := (continuous_re.tendsto _).comp <|
    (hD.mul hf.jet).conjugate.val.mul ((hw.mul hg.jet.val).sub hf.jet.val)
  exact h.eventually_lt_const (by norm_num)

lemma scaled_turn_sq {t : ℝ} (ht : t ≠ 0) :
    (↑(t^2) : ℂ) * (turn t)^2 = (↑(t^2) : ℂ) - (auxU t : ℂ) * normal t := by
  rw [← scale_mul ht, ofReal_mul]
  linear_combination - (↑(t^2) : ℂ) * one_sub_turn_sq ht

lemma support_far (hf : Shape a f x) (hg : Shape a g y) (hD : Jet a D I) :
    ∀ᶠ u in paramFilter a, (conj (D u * f u) * ((turn u.1)^2 * g u - f u)).re < 0 := by
  have ht := ((tendsto_t a).pow 2).ofReal
  have hw := ht.sub ((tendsto_auxU a).ofReal.mul (jet_normal a).val)
  have h := (continuous_re.tendsto _).comp <|
    (hD.mul hf.jet).conjugate.val.mul ((hw.mul hg.jet.val).sub (ht.mul hf.jet.val))
  filter_upwards [h.eventually_lt_const (by norm_num : _ < (0 : ℝ)),
    eventually_ne_zero a] with u hu ht'
  simp only [Function.comp_apply] at hu
  rw [← scaled_turn_sq ht', mul_assoc, ← mul_sub, mul_left_comm, re_ofReal_mul] at hu
  exact neg_of_mul_neg_right hu (sq_nonneg _)

lemma next_formula (t : ℝ) (n z z' : ℂ) :
    -(conj n * z').re / 2 - ((conj n * z' - 1) / (t : ℂ)).im - (conj n * z).re =
    (conj n * (turn t * z' - z)).re := by
  rw [mul_sub, sub_re, mul_left_comm (conj n)]
  simp [turn, mul_re]
  ring

lemma support_next (hf : Shape a f x) (hg : Shape a g y) (hD : Jet a D I)
    (hx : x ∈ Set.Ico (0 : ℝ) (1/4)) (hy : y ∈ Set.Ico (0 : ℝ) (1/4)) :
    ∀ᶠ u in paramFilter a, (conj (D u * f u) * (turn u.1 * g u - f u)).re < 0 := by
  have hn := (hD.mul hf.jet).conjugate
  have hz := (continuous_re.tendsto _).comp (hn.mul hf.jet).val
  have hz' := (continuous_re.tendsto _).comp (hn.mul hg.jet).val
  have hi := (continuous_im.tendsto _).comp (hn.mul hg.jet).vel
  have h := ((hz'.neg.div_const 2).sub hi).sub hz
  have he : -(1 : ℂ).re / 2 - (conj (I + 2 * I * x) + 2 * I * y).im - (1 : ℂ).re < 0 := by
    simp [mul_im, mul_re]
    linarith [hx.2, hy.1]
  filter_upwards [h.eventually_lt_const he] with u hu
  rw [← next_formula]
  exact hu

/-- Factoring out the same complex similarity preserves a strict support inequality. -/
lemma support_mul {w n z z' : ℂ} (hw : w ≠ 0) (h : (conj n * (z' - z)).re < 0) :
    (conj (w * n) * (w * z' - w * z)).re < 0 := by
  rw [← mul_sub, map_mul, mul_mul_mul_comm, ← normSq_eq_conj_mul_self, re_ofReal_mul]
  exact mul_neg_of_pos_of_neg (normSq_pos.mpr hw) h

end Erdos97.Construction
