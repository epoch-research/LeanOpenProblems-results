import FormalConjecturesUtil

/-!
# Circle factors for the three-layer construction

Let `w = turn t = -1/2 + i/t`. We use a rational parametrization `factor t x` of
`|w z - 1| = |w - 1|` near `z = 1`. We also need a condition on *pairs* of factors:
for `M = factor t a * factor t (-a + t b)` we want `|1/M - w²|` to be independent of
`a`. The constraint below imposes this condition after normalizing so that at `t = 0`
the equation becomes `1 - a² - b² = 0`.
-/

noncomputable section
namespace Erdos97.Construction
open Complex
open scoped ComplexConjugate

def turn (t : ℝ) : ℂ := -1/2 + I / t

def auxU (t : ℝ) : ℝ := 1 + t^2 / 4

def scale (t : ℝ) : ℝ := auxU t / t^2

def auxB (t : ℝ) : ℂ := ((t : ℂ)/2 + I) / (auxU t : ℂ)

def offset (t : ℝ) : ℂ := (t : ℂ) * auxB t

def normal (t : ℝ) : ℂ := 1 + offset t

def twist (t : ℝ) : ℂ := 1 + 2 * offset t

def factor (t x : ℝ) : ℂ := (1 + I * twist t * t * x) / (1 - I * t * x)

def pairFactor (t a b : ℝ) : ℂ := factor t a * factor t (-a + t*b)

lemma auxU_pos (t : ℝ) : 0 < auxU t := by unfold auxU; positivity
lemma auxU_ne (t : ℝ) : (auxU t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (auxU_pos t).ne'
lemma scale_pos {t : ℝ} (ht : t ≠ 0) : 0 < scale t :=
  div_pos (auxU_pos t) (sq_pos_of_ne_zero ht)

lemma scale_mul {t : ℝ} (ht : t ≠ 0) : scale t * t^2 = auxU t :=
  div_mul_cancel₀ _ (pow_ne_zero 2 ht)

lemma turn_mul_offset {t : ℝ} (ht : t ≠ 0) : turn t * offset t = -1 := by
  have ht' := ofReal_ne_zero.mpr ht
  have h := auxU_ne t
  unfold turn offset auxB
  field_simp
  simp only [auxU, ofReal_add, ofReal_div, ofReal_one, ofReal_pow, ofReal_ofNat]
  ring_nf
  simp [I_sq]
  ring

lemma turn_ne {t : ℝ} (ht : t ≠ 0) : turn t ≠ 0 := by
  intro h
  have e := turn_mul_offset ht
  simp [h] at e

/-- The same normal works for both forward steps and the return step. -/
lemma one_sub_turn_sq {t : ℝ} (ht : t ≠ 0) : 1 - turn t ^ 2 = (scale t : ℂ) * normal t := by
  have ht' := ofReal_ne_zero.mpr ht
  have hu := auxU_ne t
  simp only [turn, scale, normal, offset, auxB, ofReal_div, ofReal_pow]
  field_simp
  simp only [auxU, ofReal_add, ofReal_div, ofReal_one, ofReal_pow, ofReal_ofNat]
  ring_nf
  simp [I_sq]
  ring

lemma scale_offset_re {t : ℝ} (ht : t ≠ 0) : scale t * (offset t).re = 1/2 := by
  simp only [scale, offset, auxB, re_ofReal_mul, div_ofReal_re, add_re,
    div_ofNat_re, ofReal_re, I_re]
  have hu := (auxU_pos t).ne'
  field_simp
  ring

lemma factor_denom (t x : ℝ) : 1 - I * (t : ℂ) * x ≠ 0 := by
  intro e
  have er := congrArg Complex.re e
  simp [Complex.mul_re, Complex.mul_im] at er

lemma norm_forward {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    ‖turn t * factor t x - 1‖ = ‖turn t - 1‖ := by
  have hd := factor_denom t x
  have he : turn t * factor t x - 1 =
      (turn t - 1) * (conj (1 - I * t * x) / (1 - I * t * x)) := by
    simp only [factor, twist, map_sub, map_mul, map_one, conj_I, conj_ofReal]
    field_simp
    linear_combination 2 * I * (t : ℂ) * x * turn_mul_offset ht
  rw [he, norm_mul, norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hd), mul_one]

/- The numerators used to write the return distance without a singularity. -/

def auxX (t a b : ℝ) : ℝ := a * (-a + t*b)

def auxH (t a b : ℝ) : ℂ := I * twist t * b - (twist t)^2 * auxX t a b

def auxV (t a b : ℝ) : ℂ := I * b - 2 * offset t * auxX t a b

def auxP (t a b : ℝ) : ℂ := 1 + (t : ℂ)^2 * auxH t a b

def auxQ (t a b : ℝ) : ℂ := 1 + (t : ℂ)^2 * (-(I*b) - auxX t a b)

def constraint (t a b : ℝ) : ℝ :=
  auxX t a b - auxU t * (auxV t a b * conj (auxH t a b)).re +
  t^2 * normSq (auxV t a b) + normSq (auxP t a b)

lemma auxQ_eq (t a b : ℝ) :
    auxQ t a b = (1 - I * t * a) * (1 - I * t * ((-a+t*b : ℝ) : ℂ)) := by
  simp only [auxQ, auxX, ofReal_mul, ofReal_add, ofReal_neg]
  ring_nf
  simp only [I_sq]
  ring

lemma auxQ_ne (t a b : ℝ) : auxQ t a b ≠ 0 :=
  (auxQ_eq t a b).symm ▸ mul_ne_zero (factor_denom t a) (factor_denom t _)

lemma pairFactor_eq (t a b : ℝ) : pairFactor t a b = auxP t a b / auxQ t a b := by
  unfold pairFactor factor
  rw [div_mul_div_comm, auxQ_eq]
  congr 1
  simp only [auxP, auxH, auxX, ofReal_mul, ofReal_add, ofReal_neg]
  ring_nf
  simp only [I_sq]
  ring

lemma auxQ_sub_auxP (t a b : ℝ) :
    auxQ t a b - auxP t a b = -2 * (t : ℂ)^2 * normal t * auxV t a b := by
  unfold auxQ auxP auxH normal auxV twist
  ring

lemma pair_inv_dist {t a b : ℝ} (ht : t ≠ 0) (hp : auxP t a b ≠ 0) :
    (pairFactor t a b)⁻¹ - (turn t)^2 = normal t *
    (((scale t : ℂ) * auxP t a b - ↑(2*t^2 : ℝ) * auxV t a b) / auxP t a b) := by
  rw [pairFactor_eq, inv_div, div_sub' hp]
  have ht2 := one_sub_turn_sq ht
  simp only [ofReal_mul, ofReal_ofNat, ofReal_pow]
  rw [← mul_div_assoc]
  congr 1
  linear_combination auxQ_sub_auxP t a b + auxP t a b * ht2

lemma scale_re_auxV {t : ℝ} (ht : t ≠ 0) (a b : ℝ) :
    scale t * (auxV t a b).re = -auxX t a b := by
  simp [auxV, mul_re, mul_im]
  linear_combination 2 * auxX t a b * scale_offset_re ht

lemma scale_re_auxV_conj {t : ℝ} (ht : t ≠ 0) (a b : ℝ) :
    scale t * (auxV t a b * conj (auxP t a b)).re =
      -auxX t a b + auxU t * (auxV t a b * conj (auxH t a b)).re := by
  rw [show auxP t a b = 1 + ↑(t^2 : ℝ) * auxH t a b by simp [auxP]]
  simp only [map_add, map_one, map_mul, conj_ofReal, mul_add, mul_one, add_re]
  rw [mul_left_comm (auxV t a b), re_ofReal_mul, scale_re_auxV ht,
    ← mul_assoc, scale_mul ht]

private lemma normSq_aux (s u : ℝ) (P V : ℂ) :
    normSq ((s : ℂ)*P - (u : ℂ)*V) =
      s^2 * normSq P + u^2 * normSq V - 2 * s * u * (V * conj P).re := by
  rw [normSq_sub, normSq_mul, normSq_mul, normSq_ofReal, normSq_ofReal]
  simp only [mul_re, mul_im, conj_re, conj_im, ofReal_im, ofReal_re]
  ring

lemma norm_return_sq {t a b : ℝ} (ht : t ≠ 0) (hp : auxP t a b ≠ 0)
    (hr : constraint t a b = 0) :
    normSq ((pairFactor t a b)⁻¹ - (turn t)^2) =
      normSq (normal t) * ((scale t)^2 - 4*t^2) := by
  rw [pair_inv_dist ht hp, normSq_mul, normSq_div, normSq_aux]
  congr 1
  rw [div_eq_iff (normSq_eq_zero.not.mpr hp)]
  unfold constraint at hr
  linear_combination 4*t^2 * hr - 4*t^2 * scale_re_auxV_conj ht a b

end Erdos97.Construction
