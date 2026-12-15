import Submission.CubicRat
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-! Some explicit group law calculations on `y² = x³ + 9`. -/

namespace Erdos672.Cubic.Nine

open WeierstrassCurve Affine

abbrev E : Affine ℚ := ⟨0,0,0,0,9⟩
abbrev Pt := E.Point

variable {x y u v : ℚ}

theorem cond (x y : ℚ) : E.Nonsingular x y ↔ y^2 = x^3 + 9 := by
  rw [nonsingular_iff, equation_iff]
  simp only [mul_zero, zero_mul, add_zero, sub_zero]
  constructor
  · exact fun h => h.1
  intro h
  refine ⟨h, ?_⟩
  by_cases hy : y = 0
  · subst y
    have : x ≠ 0 := by intro hx; rw [hx] at h; norm_num at h
    left; exact (mul_ne_zero (show (3:ℚ) ≠ 0 by decide) (pow_ne_zero _ this)).symm
  · right; contrapose! hy; linarith

def pt (x y : ℚ) (h : y^2 = x^3 + 9) : Pt := .some x y ((cond x y).mpr h)

theorem pt_cases (P : Pt) : P = 0 ∨ ∃ x y h, P = pt x y h := by
  cases P with
  | zero => exact .inl rfl
  | some x y h => exact .inr ⟨x, y, (cond x y).mp h, rfl⟩

def H : Pt → ℤ
  | .zero => 1
  | .some x _ _ => ht x

@[simp] theorem H_zero : H 0 = 1 := rfl
@[simp] theorem H_pt (h : y^2 = x^3 + 9) : H (pt x y h) = ht x := rfl
@[simp] theorem H_neg (P : Pt) : H (-P) = H P := by cases P <;> rfl

theorem H_pos (P : Pt) : 0 < H P := by
  rcases pt_cases P with h | ⟨x, y, h, rfl⟩
  · rw [h, H_zero]; decide
  · exact ht_pos x

theorem neg_pt (h : y^2 = x^3 + 9) :
    -pt x y h = pt x (-y) (by rw [neg_sq, h]) := by
  unfold pt
  rw [Point.neg_some]
  simp [E, negY]

theorem pt_x {h : y^2 = x^3 + 9} {h' : v^2 = u^3 + 9} :
    x = u ↔ pt x y h = pt u v h' ∨ pt x y h = -pt u v h' := Point.X_eq_iff

private theorem same {x₁ y₁ x₂ y₂ : ℚ} (h₁ : E.Nonsingular x₁ y₁)
    (h₂ : y₂^2 = x₂^3 + 9) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    Point.some _ _ h₁ = pt _ _ h₂ := by subst x₁; subst y₁; rfl

theorem plus (h : y^2 = x^3 + 9) (h' : v^2 = u^3 + 9) (hx : x ≠ u) :
    ∃ X Y : ℚ, ∃ H' : Y^2 = X^3 + 9, pt x y h + pt u v h' = pt X Y H' ∧
      X = ((y-v)/(x-u))^2 - x - u ∧ Y = -((y-v)/(x-u)) * (X-x) - y := by
  unfold pt
  rw [Point.add_of_X_ne hx]
  generalize_proofs hm
  refine ⟨_, _, (cond ..).mp hm, rfl, ?_, ?_⟩
  · simp [slope_of_X_ne hx, addX, E]
  · simp [slope_of_X_ne hx, addY, negY, negAddY, E]; ring

theorem twice (h : y^2 = x^3 + 9) (hy : y ≠ 0) :
    ∃ X Y : ℚ, ∃ H' : Y^2 = X^3 + 9, pt x y h + pt x y h = pt X Y H' ∧
      X = (3*x^2/(2*y))^2 - 2*x ∧ Y = -(3*x^2/(2*y)) * (X-x) - y := by
  have hn : y ≠ E.negY x y := by simp [negY]; contrapose! hy; linarith
  unfold pt
  rw [Point.add_self_of_Y_ne hn]
  generalize_proofs hm
  refine ⟨_, _, (cond ..).mp hm, rfl, ?_, ?_⟩
  · simp [slope_of_Y_ne rfl hn, addX, E, negY]; ring
  · simp [slope_of_Y_ne rfl hn, addY, negY, negAddY, E]; ring

theorem plus_x (h : y^2 = x^3+9) (h' : v^2 = u^3+9) (hx : x ≠ u) :
    ((y-v)/(x-u))^2 - x - u = (u*x^2 + u^2*x + 18 - 2*y*v)/(x-u)^2 := by
  have hn := sub_ne_zero.mpr hx
  field_simp
  linear_combination h + h'

def G : Pt := pt (-2) (-1) (by norm_num)
def T : Pt := pt 0 3 (by norm_num)

theorem double_G : G + G = pt 40 253 (by norm_num) := by
  have hn : (-1:ℚ) ≠ E.negY (-2) (-1) := by norm_num [negY, E]
  unfold G pt
  rw [Point.add_self_of_Y_ne hn]
  apply same <;> norm_num [slope_of_Y_ne rfl hn, addX, addY, negY, negAddY, E]

theorem triple_T : (3:ℕ) • T = 0 := by
  have hT : T + T = -T := by
    have hn : (3:ℚ) ≠ E.negY 0 3 := by norm_num [negY, E]
    unfold T
    rw [neg_pt]
    unfold pt
    rw [Point.add_self_of_Y_ne hn]
    apply same <;> norm_num [slope_of_Y_ne rfl hn, addX, addY, negY, negAddY, E]
  rw [show (3:ℕ) = 2+1 by rfl, add_smul, one_smul, two_smul, hT, neg_add_cancel]

theorem G_add_T : G + T = pt 6 (-15) (by norm_num) := by
  have hn : (-2:ℚ) ≠ 0 := by norm_num
  unfold G T pt
  rw [Point.add_of_X_ne hn]
  apply same <;> norm_num [slope_of_X_ne hn, addX, addY, negY, negAddY, E]

theorem G_sub_T : G - T = pt 3 6 (by norm_num) := by
  have hn : (-2:ℚ) ≠ 0 := by norm_num
  unfold G T
  rw [sub_eq_add_neg, neg_pt]
  unfold pt
  rw [Point.add_of_X_ne hn]
  apply same <;> norm_num [slope_of_X_ne hn, addX, addY, negY, negAddY, E]

/-- Tripling abscissa, split into two degree-three maps. -/
def φ (x : ℚ) := (x^3+36)/x^2
def ψ (t : ℚ) := (t^3-972)/(9*t^2)

set_option maxHeartbeats 1000000 in
theorem triple (h : y^2 = x^3+9) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ Y hY, (3 : ℕ) • pt x y h = pt (ψ (φ x)) Y hY := by
  obtain ⟨s, t, hs, h2, hs', ht⟩ := twice h hy
  let m := 3*x^2/(2*y)
  have hm : m*(2*y) = 3*x^2 := div_mul_cancel₀ _ (by positivity)
  change s = m^2 - 2*x at hs'
  change t = -m*(s-x) - y at ht
  have hx36 : 0 < x^3+36 := by nlinarith [sq_nonneg y]
  have hsx : s-x = -3*x*(x^3+36)/(4*y^2) := by
    rw [hs']; unfold m; field_simp; linear_combination -48*h
  have hne : s ≠ x := sub_ne_zero.mp (by rw [hsx]; exact div_ne_zero (by positivity) (by positivity))
  obtain ⟨u, v, hu, h3, hu', _⟩ := plus hs h hne
  have he : u = ψ (φ x) := by
    have hd := sub_ne_zero.mpr hne
    calc
      u = x + (4*m*y)/(s-x) + (4*y^2)/(s-x)^2 := by
        rw [hu', ht]
        field_simp
        linear_combination - (s-x)^2 * hs'
      _ = x - 8*x*y^2/(x^3+36) + 64*(y^2)^3/(9*x^2*(x^3+36)^2) := by
        rw [hsx, show 4*m*y = 6*x^2 by linarith]
        field_simp; ring
      _ = ψ (φ x) := by rw [h]; unfold ψ φ; field_simp; ring
  clear hu'; subst u
  refine ⟨v, hu, ?_⟩
  rw [show (3:ℕ) = 2+1 by rfl, add_smul, one_smul, two_smul, h2, h3]

/-- The product of the values of `y-r` at the three intersections
of a line with the cubic. -/
theorem line {X Y r : ℚ} (h : y^2 = x^3+9) (h' : v^2 = u^3+9)
    (hx : x ≠ u) (hr : r^2 = 9)
    (hX : X = ((y-v)/(x-u))^2 - x - u) (hY : Y = -((y-v)/(x-u))*(X-x) - y) :
    ∃ b : ℚ, (y-r)*(v-r)*(-Y-r) = b^3 := by
  let m := (y-v)/(x-u)
  let b := y-m*x
  have hm : m*(x-u) = y-v := div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  change X = m^2-x-u at hX
  change Y = -m*(X-x)-y at hY
  have hy : y = m*x+b := by unfold b; ring
  have hv : v = m*u+b := by unfold b; linarith
  have h0 : -Y = m*X+b := by unfold b; linarith
  rw [hy] at h
  rw [hv] at h'
  have he : x*u+(x+u)*X = -2*m*b := by
    rw [hX]; apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination h - h'
  have hf : x*u*X = b^2-9 := by
    linear_combination -h + x * he - x^2 * hX
  refine ⟨b-r, ?_⟩
  rw [hy, hv, h0]
  linear_combination m*(b-r)^2 * hX + m^2*(b-r) * he + m^3 * hf + m^3 * hr

end Erdos672.Cubic.Nine
