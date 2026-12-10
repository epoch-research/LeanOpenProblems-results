import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Exact arithmetic for the fivefold chart

The integer tuple `(a,b,c,d)` denotes `(a+b√33+i(c√3+d√11))/12`.
The unit and determinant tests below are equivalences, not floating-point
filters. In particular an overlap ban will never be deduced just because a
numeric approximation of a determinant looks nonzero.
-/

namespace Erdos508.Fivefold

@[ext] structure Coord where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Inhabited

namespace Coord

private noncomputable abbrev r := Real.sqrt 3
private noncomputable abbrev s := Real.sqrt 11

noncomputable def point (p : Coord) : ℂ :=
  ⟨(p.a + p.b*r*s)/12, (p.c*r + p.d*s)/12⟩

def zero : Coord := ⟨0,0,0,0⟩
def add (p q : Coord) : Coord := ⟨p.a+q.a, p.b+q.b, p.c+q.c, p.d+q.d⟩
def sub (p q : Coord) : Coord := ⟨p.a-q.a, p.b-q.b, p.c-q.c, p.d-q.d⟩
def neg (p : Coord) : Coord := ⟨-p.a,-p.b,-p.c,-p.d⟩

@[simp] theorem point_zero : zero.point = 0 := by apply Complex.ext <;> simp [point, zero]
@[simp] theorem point_add (p q : Coord) : (add p q).point = p.point + q.point := by
  apply Complex.ext <;> simp [point, add] <;> ring
@[simp] theorem point_sub (p q : Coord) : (sub p q).point = p.point - q.point := by
  apply Complex.ext <;> simp [point, sub] <;> ring
@[simp] theorem point_neg (p : Coord) : p.neg.point = -p.point := by
  apply Complex.ext <;> simp [point, neg] <;> ring

private lemma r_sq : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma s_sq : s ^ 2 = 11 := Real.sq_sqrt (by norm_num)
private lemma indep {a b : ℤ} (h : (a : ℝ) + b * (r*s) = 0) : a = 0 ∧ b = 0 := by
  have irr : Irrational (r*s) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  by_cases hb : b = 0
  · simp [hb] at h; exact ⟨h,hb⟩
  · exfalso; apply irr.ne_rational (-a) b
    rw [eq_div_iff (Int.cast_ne_zero.mpr hb), Int.cast_neg]; linarith

/-- Distinct exact addresses are genuinely distinct complex numbers. -/
theorem point_injective : Function.Injective point := by
  intro p q eq
  have h₁ := congrArg Complex.re eq
  have h₂ := congrArg Complex.im eq
  change (_ + _*r*s)/12 = (_ + _*r*s)/12 at h₁
  change (_*r + _*s)/12 = (_*r + _*s)/12 at h₂
  obtain ⟨h₃,h₄⟩ := indep (a := p.a-q.a) (b := p.b-q.b) (by
    push_cast; linear_combination 12 * h₁)
  obtain ⟨h₅,h₆⟩ := indep (a := 3*(p.c-q.c)) (b := p.d-q.d) (by
    push_cast; linear_combination 12 * r * h₂ - ((p.c:ℝ)-q.c) * r_sq)
  ext <;> omega

/-- The two coefficient equations in the squared norm. -/
def UnitTest (p : Coord) : Prop :=
  p.a^2 + 33*p.b^2 + 3*p.c^2 + 11*p.d^2 = 144 ∧ p.a*p.b + p.c*p.d = 0
instance (p : Coord) : Decidable p.UnitTest := inferInstanceAs (Decidable (_ ∧ _))

private lemma norm_formula (p : Coord) : 144 * Complex.normSq p.point =
    ((p.a^2 + 33*p.b^2 + 3*p.c^2 + 11*p.d^2 : ℤ) : ℝ) +
    ((2*(p.a*p.b+p.c*p.d) : ℤ) : ℝ) * (r*s) := by
  simp [point, Complex.normSq_apply]
  ring_nf; rw [r_sq, s_sq]; ring

theorem unit_iff (p : Coord) : ‖p.point‖ = 1 ↔ p.UnitTest := by
  simp only [Complex.norm_def, Real.sqrt_eq_one]
  constructor
  · intro h
    have hh := norm_formula p
    rw [h, mul_one] at hh
    obtain ⟨h₁,h₂⟩ := indep (a := p.a^2 + 33*p.b^2 + 3*p.c^2 + 11*p.d^2 - 144)
      (b := 2*(p.a*p.b+p.c*p.d)) (by push_cast at *; linarith only [hh])
    exact ⟨by omega, by omega⟩
  · rintro ⟨h₁,h₂⟩; have hh := norm_formula p; rw [h₁,h₂] at hh; norm_num at hh; linarith

theorem dist_iff (p q : Coord) : dist p.point q.point = 1 ↔ (p.sub q).UnitTest := by
  rw [dist_eq_norm, ← point_sub, unit_iff]

/-- The coefficients of `√3` and `√11` in 144 times the determinant. -/
def det₁ (p q : Coord) : ℤ := p.a*q.c+11*p.b*q.d-q.a*p.c-11*q.b*p.d
def det₂ (p q : Coord) : ℤ := p.a*q.d+3*p.b*q.c-q.a*p.d-3*q.b*p.c

def Parallel (p q : Coord) : Prop := det₁ p q = 0 ∧ det₂ p q = 0
instance (p q : Coord) : Decidable (Parallel p q) := inferInstanceAs (Decidable (_ ∧ _))

private lemma det_formula (p q : Coord) : 144 * (star p.point * q.point).im =
    (det₁ p q : ℝ)*r + (det₂ p q : ℝ)*s := by
  simp [Complex.mul_im, point, det₁, det₂]
  ring_nf; rw [r_sq, s_sq]; ring

theorem parallel_iff (p q : Coord) : (star p.point * q.point).im = 0 ↔ Parallel p q := by
  have hh := det_formula p q
  constructor
  · intro hz; rw [hz, mul_zero] at hh
    obtain ⟨h₁,h₂⟩ := indep (a := 3 * det₁ p q) (b := det₂ p q) (by
      push_cast; linear_combination -r * hh - (det₁ p q : ℝ) * r_sq)
    exact ⟨by omega, h₂⟩
  · rintro ⟨h₁,h₂⟩; rw [h₁,h₂] at hh; simp only [Int.cast_zero, zero_mul, add_zero] at hh; linarith

end Coord
end Erdos508.Fivefold
