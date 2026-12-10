import Submission.Coords

/-! Fixed-point interval arithmetic for the coordinate certificate.  The Boolean flag means
that all preceding reciprocal and radical checks have succeeded. An unverified box makes no
claim at all. Square-root witnesses need not come from any particular approximation algorithm:
the checker only uses their endpoint squares. -/

namespace E97Cert.Bnd

def den : ℤ := 2^1664

theorem den_pos : (0:ℤ) < den := by decide +kernel

theorem den_posR : (0:ℝ) < (den:ℝ) := by exact_mod_cast den_pos

structure Box where
  lo : ℤ
  hi : ℤ
  ok : Bool := true
  deriving Inhabited

def span (a width : ℤ) : Box := ⟨a, a + width, true⟩

namespace Box

def fits (b : Box) (x : ℝ) : Prop :=
  b.ok = true → (b.lo : ℝ) ≤ (den : ℝ) * x ∧ (den : ℝ) * x ≤ (b.hi : ℝ)

def num (n : ℕ) : Box := ⟨den*n, den*n, true⟩
def neg (a : Box) : Box := ⟨-a.hi,-a.lo,a.ok⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi,a.ok && b.ok⟩
def sub (a b : Box) : Box := add a (neg b)

def botProd (a b : Box) : ℤ := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
def topProd (a b : Box) : ℤ := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
def ceilDiv (x d : ℤ) : ℤ := -((-x)/d)

def mul (a b : Box) : Box := ⟨botProd a b / den, ceilDiv (topProd a b) den, a.ok && b.ok⟩
def inv (a : Box) : Box := ⟨den*den/a.hi,ceilDiv (den*den) a.lo,a.ok && decide (0 < a.lo)⟩
def div (a b : Box) : Box := mul a (inv b)
def sq (a : Box) : Box := mul a a

def root (r a : Box) : Box := ⟨r.lo,r.hi,
  a.ok && decide (r.lo*r.lo ≤ den*a.lo ∧ den*a.hi ≤ r.hi*r.hi ∧ 0 ≤ r.hi)⟩

/-- At a DAG checkpoint a computed box can be replaced by a literal enclosure, so shared
subexpressions do not have to be reduced again in each downstream comparison. -/
def includes (b a : Box) : Bool := a.ok && decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)

theorem fits_includes {b a : Box} {x : ℝ} (h : includes b a = true) (hx : a.fits x) : b.fits x := by
  simp only [includes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl,hu⟩ := hx h.1
  intro _
  constructor
  · exact (show (b.lo : ℝ) ≤ a.lo by exact_mod_cast h.2.1).trans hl
  · exact hu.trans (by exact_mod_cast h.2.2)

theorem fits_num (n : ℕ) : (num n).fits (n:ℝ) := by
  intro _; simp [num]

theorem fits_neg {a : Box} {x : ℝ} (h : a.fits x) : (neg a).fits (-x) := by
  intro ok; obtain ⟨hl,hu⟩ := h ok
  simpa only [neg, Int.cast_neg, mul_neg, neg_le_neg_iff] using And.intro hu hl

theorem fits_add {a b : Box} {x y : ℝ} (hx : a.fits x) (hy : b.fits y) : (add a b).fits (x+y) := by
  intro ok; change (a.ok && b.ok) = true at ok
  obtain ⟨al,au⟩ := hx (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨bl,bu⟩ := hy (Bool.and_eq_true_iff.mp ok).2
  simpa only [add, Int.cast_add, mul_add] using And.intro (add_le_add al bl) (add_le_add au bu)

theorem fits_sub {a b : Box} {x y : ℝ} (hx : a.fits x) (hy : b.fits y) : (sub a b).fits (x-y) := by
  rw [sub_eq_add_neg]; exact fits_add hx (fits_neg hy)

private theorem lowerLine {l x h t m : ℝ} (hl : l ≤ x) (hu : x ≤ h)
    (H₁ : m ≤ l*t) (H₂ : m ≤ h*t) : m ≤ x*t := by
  rcases le_total 0 t with ht|ht
  · exact H₁.trans (mul_le_mul_of_nonneg_right hl ht)
  · exact H₂.trans (mul_le_mul_of_nonpos_right hu ht)

private theorem upperLine {l x h t m : ℝ} (hl : l ≤ x) (hu : x ≤ h)
    (H₁ : l*t ≤ m) (H₂ : h*t ≤ m) : x*t ≤ m := by
  rcases le_total 0 t with ht|ht
  · exact (mul_le_mul_of_nonneg_right hu ht).trans H₂
  · exact (mul_le_mul_of_nonpos_right hl ht).trans H₁

private theorem lowerProd (a b : Box) {x y : ℝ} (al : a.lo ≤ x) (au : x ≤ a.hi)
    (bl : b.lo ≤ y) (bu : y ≤ b.hi) : (botProd a b : ℝ) ≤ x*y := by
  apply lowerLine al au <;> rw [mul_comm _ y] <;> apply lowerLine bl bu <;>
    rw [mul_comm] <;> exact_mod_cast (by simp [botProd])

private theorem upperProd (a b : Box) {x y : ℝ} (al : a.lo ≤ x) (au : x ≤ a.hi)
    (bl : b.lo ≤ y) (bu : y ≤ b.hi) : x*y ≤ (topProd a b : ℝ) := by
  apply upperLine al au <;> rw [mul_comm _ y] <;> apply upperLine bl bu <;>
    rw [mul_comm] <;> exact_mod_cast (by simp [topProd])

private theorem floor_mul (z d : ℤ) (hd : d ≠ 0) : ((z / d : ℤ) : ℝ) * (d:ℝ) ≤ (z:ℝ) := by
  exact_mod_cast Int.ediv_mul_le z hd

private theorem ceil_mul (z d : ℤ) (hd : d ≠ 0) : (z:ℝ) ≤ ((ceilDiv z d : ℤ) : ℝ) * (d:ℝ) := by
  have h := floor_mul (-z) d hd
  simpa only [ceilDiv, Int.cast_neg, neg_mul, neg_neg] using (neg_le_neg h)

theorem fits_mul {a b : Box} {x y : ℝ} (hx : a.fits x) (hy : b.fits y) : (mul a b).fits (x*y) := by
  intro ok; change (a.ok && b.ok) = true at ok
  obtain ⟨al,au⟩ := hx (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨bl,bu⟩ := hy (Bool.and_eq_true_iff.mp ok).2
  have e : ((den:ℝ)*x)*((den:ℝ)*y) = ((den:ℝ)*(x*y))*(den:ℝ) := by ring
  constructor
  · apply (mul_le_mul_iff_left₀ den_posR).mp
    rw [← e]; exact (floor_mul _ _ den_pos.ne').trans (lowerProd a b al au bl bu)
  · apply (mul_le_mul_iff_left₀ den_posR).mp
    rw [← e]; exact (upperProd a b al au bl bu).trans (ceil_mul _ _ den_pos.ne')

theorem fits_sq {a : Box} {x : ℝ} (h : a.fits x) : (sq a).fits (x^2) := by
  rw [pow_two]; exact fits_mul h h

theorem fits_inv {a : Box} {x : ℝ} (h : a.fits x) : (inv a).fits x⁻¹ := by
  intro ok; simp only [inv, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hl,hu⟩ := h ok.1
  have la : (0:ℝ) < a.lo := by exact_mod_cast ok.2
  have xx := la.trans_le hl
  have ha := xx.trans_le hu
  have nz : a.hi ≠ 0 := by exact_mod_cast ha.ne'
  have e : (den:ℝ)*den/(den*x) = den*x⁻¹ := by
    rw [mul_div_mul_left _ _ den_posR.ne', div_eq_mul_inv]
  constructor
  · calc
      _ ≤ ((den*den:ℤ):ℝ) / a.hi := (le_div_iff₀ ha).mpr (floor_mul _ _ nz)
      _ ≤ (den:ℝ)*den/(den*x) := by
        push_cast; exact div_le_div_of_nonneg_left (mul_self_nonneg _) xx hu
      _ = _ := e
  · calc
      _ = (den:ℝ)*den/(den*x) := e.symm
      _ ≤ ((den*den:ℤ):ℝ) / a.lo := by
        push_cast; exact div_le_div_of_nonneg_left (mul_self_nonneg _) la hl
      _ ≤ _ := (div_le_iff₀ la).mpr (ceil_mul _ _ ok.2.ne')

theorem fits_div {a b : Box} {x y : ℝ} (hx : a.fits x) (hy : b.fits y) : (div a b).fits (x/y) := by
  rw [div_eq_mul_inv]; exact fits_mul hx (fits_inv hy)

theorem fits_root (r : Box) {a : Box} {x : ℝ} (hx : a.fits x) : (root r a).fits (Real.sqrt x) := by
  intro ok; simp only [root, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hl,hu⟩ := hx ok.1
  have lo : (r.lo:ℝ)*r.lo ≤ (den:ℝ)*a.lo := by exact_mod_cast ok.2.1
  have hi : (den:ℝ)*a.hi ≤ (r.hi:ℝ)*r.hi := by exact_mod_cast ok.2.2.1
  have hr : (0:ℝ) ≤ r.hi := by exact_mod_cast ok.2.2.2
  have e : Real.sqrt ((den:ℝ)^2*x) = (den:ℝ)*Real.sqrt x := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq den_posR.le]
  change (r.lo:ℝ) ≤ (den:ℝ)*Real.sqrt x ∧ (den:ℝ)*Real.sqrt x ≤ r.hi
  rw [← e]; constructor
  · apply Real.le_sqrt_of_sq_le
    simpa only [pow_two, mul_assoc] using lo.trans (mul_le_mul_of_nonneg_left hl den_posR.le)
  · apply Real.sqrt_le_iff.mpr ⟨hr,?_⟩
    simpa only [pow_two, mul_assoc] using (mul_le_mul_of_nonneg_left hu den_posR.le).trans hi

end Box

structure Rect where
  re : Box
  im : Box
  deriving Inhabited

namespace Rect

def fits (a : Rect) (z : ℂ) : Prop := a.re.fits z.re ∧ a.im.fits z.im

def one : Rect := ⟨Box.num 1,Box.num 0⟩
def conj (a : Rect) : Rect := ⟨a.re,a.im.neg⟩
def add (a b : Rect) : Rect := ⟨a.re.add b.re,a.im.add b.im⟩
def sub (a b : Rect) : Rect := ⟨a.re.sub b.re,a.im.sub b.im⟩
def mul (a b : Rect) : Rect :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩
def normSq (a : Rect) : Box := a.re.sq.add a.im.sq
def div (a b : Rect) : Rect :=
  let c := a.mul b.conj
  ⟨c.re.div b.normSq, c.im.div b.normSq⟩
def includes (b a : Rect) : Bool := b.re.includes a.re && b.im.includes a.im

theorem fits_includes {a b : Rect} {z : ℂ} (h : includes b a = true) (hz : a.fits z) : b.fits z :=
  ⟨Box.fits_includes (Bool.and_eq_true_iff.mp h).1 hz.1,Box.fits_includes (Bool.and_eq_true_iff.mp h).2 hz.2⟩

theorem fits_one : one.fits 1 := by
  constructor
  · simpa [one] using Box.fits_num 1
  · simpa [one] using Box.fits_num 0

theorem fits_conj {a : Rect} {z : ℂ} (h : a.fits z) : a.conj.fits (star z) :=
  ⟨h.1,Box.fits_neg h.2⟩

theorem fits_add {a b : Rect} {z t : ℂ} (h : a.fits z) (g : b.fits t) : (a.add b).fits (z+t) :=
  ⟨Box.fits_add h.1 g.1, Box.fits_add h.2 g.2⟩

theorem fits_sub {a b : Rect} {z t : ℂ} (h : a.fits z) (g : b.fits t) : (a.sub b).fits (z-t) :=
  ⟨Box.fits_sub h.1 g.1, Box.fits_sub h.2 g.2⟩

theorem fits_mul {a b : Rect} {z t : ℂ} (h : a.fits z) (g : b.fits t) : (a.mul b).fits (z*t) :=
  ⟨Box.fits_sub (Box.fits_mul h.1 g.1) (Box.fits_mul h.2 g.2),
   Box.fits_add (Box.fits_mul h.1 g.2) (Box.fits_mul h.2 g.1)⟩

theorem fits_normSq {a : Rect} {z : ℂ} (h : a.fits z) : a.normSq.fits (Complex.normSq z) :=
  Box.fits_add (Box.fits_mul h.1 h.1) (Box.fits_mul h.2 h.2)

theorem fits_div {a b : Rect} {z t : ℂ} (h : a.fits z) (g : b.fits t) : (a.div b).fits (z/t) := by
  have p := fits_mul h (fits_conj g)
  constructor
  · have e : (z/t).re = (z*star t).re / Complex.normSq t := by
      rw [Complex.div_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [e]; exact Box.fits_div p.1 (fits_normSq g)
  · have e : (z/t).im = (z*star t).im / Complex.normSq t := by
      rw [Complex.div_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [e]; exact Box.fits_div p.2 (fits_normSq g)

end Rect
end E97Cert.Bnd
