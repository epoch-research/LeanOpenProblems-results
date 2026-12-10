import Submission.Core

/-! # Integer balls with an external scale

`B.Holds s x` means that `x*s` lies within the given integer radius of
its integer center. Products multiply the scales, without rounding. `up`
changes to a finer scale, so `fits` compares balls using integers only. -/

namespace E97.Pos

structure B where
  c : ℤ
  r : ℤ

def B.Holds (a : B) (s x : ℝ) : Prop := |x*s - a.c| ≤ a.r

def B.add (a b : B) : B := ⟨a.c + b.c, a.r + b.r⟩
def B.neg (a : B) : B := ⟨-a.c, a.r⟩
def B.sub (a b : B) : B := a.add b.neg
def B.mul (a b : B) : B := ⟨a.c*b.c, |a.c| * b.r + a.r * |b.c| + a.r*b.r⟩
def B.up (a : B) (n : ℤ) : B := ⟨a.c*n, a.r*n⟩
def B.fits (a b : B) : Bool := decide (|a.c - b.c| + a.r ≤ b.r)

namespace B
variable {a b : B} {s t x y : ℝ}

theorem Holds.add (hx : a.Holds s x) (hy : b.Holds s y) : (a.add b).Holds s (x+y) := by
  simp only [Holds, B.add, Int.cast_add]
  have he : (x+y)*s - (a.c+b.c : ℝ) = (x*s-a.c) + (y*s-b.c) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem Holds.neg (hx : a.Holds s x) : a.neg.Holds s (-x) := by
  simpa only [Holds, B.neg, Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm (a.c : ℝ)] using hx

theorem Holds.sub (hx : a.Holds s x) (hy : b.Holds s y) : (a.sub b).Holds s (x-y) := by
  simpa only [B.sub, sub_eq_add_neg] using hx.add hy.neg

theorem Holds.mul (hx : a.Holds s x) (hy : b.Holds t y) : (a.mul b).Holds (s*t) (x*y) := by
  have ha : 0 ≤ (a.r : ℝ) := (abs_nonneg _).trans hx
  simp only [Holds, B.mul, Int.cast_add, Int.cast_mul, Int.cast_abs]
  have he : (x*y)*(s*t)-(a.c:ℝ)*b.c =
      (a.c:ℝ)*(y*t-b.c) + (x*s-a.c)*b.c + (x*s-a.c)*(y*t-b.c) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (le_refl _)).trans ?_)
  rw [abs_mul, abs_mul, abs_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hx (abs_nonneg _))) (mul_le_mul hx hy (abs_nonneg _) ha)

theorem holds_up {n : ℤ} (hn : 0 < (n : ℝ)) :
    (a.up n).Holds (s*n) x ↔ a.Holds s x := by
  simp only [Holds, B.up, Int.cast_mul]
  rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_pos hn, mul_le_mul_iff_left₀ hn]

theorem Holds.fits (hx : a.Holds s x) (h : a.fits b = true) : b.Holds s x := by
  have hi := of_decide_eq_true h
  have hh : |(a.c:ℝ) - b.c| + a.r ≤ b.r := by exact_mod_cast (hi : |a.c-b.c| + a.r ≤ b.r)
  exact (abs_sub_le (x*s) a.c b.c).trans ((add_le_add hx (le_refl _)).trans ((add_comm _ _).trans_le hh))

end B

structure CB where
  re : B
  im : B

def CB.Holds (b : CB) (s : ℝ) (z : ℂ) : Prop := b.re.Holds s z.re ∧ b.im.Holds s z.im

def CB.add (a b : CB) : CB := ⟨a.re.add b.re, a.im.add b.im⟩
def CB.neg (a : CB) : CB := ⟨a.re.neg, a.im.neg⟩
def CB.sub (a b : CB) : CB := ⟨a.re.sub b.re, a.im.sub b.im⟩
def CB.mul (a b : CB) : CB :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩
def CB.scale (a : B) (b : CB) : CB := ⟨a.mul b.re, a.mul b.im⟩
def CB.up (a : CB) (n : ℤ) : CB := ⟨a.re.up n, a.im.up n⟩
def CB.fits (a b : CB) : Bool := a.re.fits b.re && a.im.fits b.im

namespace CB
variable {a b : CB} {s t : ℝ} {x y : ℂ}
theorem Holds.add (hx : a.Holds s x) (hy : b.Holds s y) : (a.add b).Holds s (x+y) :=
  ⟨hx.1.add hy.1, hx.2.add hy.2⟩
theorem Holds.neg (hx : a.Holds s x) : a.neg.Holds s (-x) := ⟨hx.1.neg, hx.2.neg⟩
theorem Holds.sub (hx : a.Holds s x) (hy : b.Holds s y) : (a.sub b).Holds s (x-y) :=
  ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩
theorem Holds.mul (hx : a.Holds s x) (hy : b.Holds t y) : (a.mul b).Holds (s*t) (x*y) :=
  ⟨(hx.1.mul hy.1).sub (hx.2.mul hy.2), (hx.1.mul hy.2).add (hx.2.mul hy.1)⟩
theorem holds_scale {q : B} {k : ℝ} (hk : q.Holds s k) (hx : b.Holds t x) :
    (CB.scale q b).Holds (s*t) ((k:ℂ)*x) := by
  simpa only [Holds, CB.scale, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] using And.intro (hk.mul hx.1) (hk.mul hx.2)
theorem holds_up {n : ℤ} (hn : 0 < (n : ℝ)) : (a.up n).Holds (s*n) x ↔ a.Holds s x :=
  and_congr (B.holds_up hn) (B.holds_up hn)
theorem Holds.fits (hx : a.Holds s x) (h : a.fits b = true) : b.Holds s x :=
  ⟨hx.1.fits (Bool.and_eq_true_iff.mp h).1, hx.2.fits (Bool.and_eq_true_iff.mp h).2⟩
end CB

structure VB where
  x : CB
  y : CB
  z : CB

def VB.Holds (v : VB) (s : ℝ) (w : Vect) : Prop :=
  v.x.Holds s w.1 ∧ v.y.Holds s w.2.1 ∧ v.z.Holds s w.2.2

def VB.add (a b : VB) : VB := ⟨a.x.add b.x, a.y.add b.y, a.z.add b.z⟩
def VB.smul (u : CB) (a : VB) : VB := ⟨u.mul a.x, u.mul a.y, u.mul a.z⟩
def VB.up (a : VB) (n : ℤ) : VB := ⟨a.x.up n, a.y.up n, a.z.up n⟩
def VB.fits (a b : VB) : Bool := a.x.fits b.x && (a.y.fits b.y && a.z.fits b.z)

namespace VB
variable {a b : VB} {s t : ℝ} {v w : Vect}
theorem Holds.add (hv : a.Holds s v) (hw : b.Holds s w) : (a.add b).Holds s (v+w) :=
  ⟨hv.1.add hw.1, hv.2.1.add hw.2.1, hv.2.2.add hw.2.2⟩
theorem holds_smul {c : ℂ} {u : CB} (hu : u.Holds s c) (hv : a.Holds t v) :
    (VB.smul u a).Holds (s*t) (c • v) := ⟨hu.mul hv.1, hu.mul hv.2.1, hu.mul hv.2.2⟩
theorem holds_up {n : ℤ} (hn : 0 < (n : ℝ)) : (a.up n).Holds (s*n) v ↔ a.Holds s v :=
  and_congr (CB.holds_up hn) (and_congr (CB.holds_up hn) (CB.holds_up hn))
theorem Holds.fits (hv : a.Holds s v) (h : a.fits b = true) : b.Holds s v := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hx, hyz⟩
  exact ⟨hv.1.fits hx, hv.2.1.fits (Bool.and_eq_true_iff.mp hyz).1,
    hv.2.2.fits (Bool.and_eq_true_iff.mp hyz).2⟩
end VB
end E97.Pos
