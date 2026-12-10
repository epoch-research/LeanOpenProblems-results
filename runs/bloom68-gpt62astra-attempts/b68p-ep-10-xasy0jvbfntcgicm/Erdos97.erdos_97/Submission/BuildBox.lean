import Submission.Frame

/-! Integer enclosures for real arithmetic. The center and error are both integers;
we apply these enclosures to homogeneous polynomials in grid-scaled coordinates. -/

namespace Polygon97.FrameBuild

structure Ball where
  mid : ℤ
  rad : ℤ

def Ball.Holds (b : Ball) (x : ℝ) : Prop := |x - (b.mid : ℝ)| ≤ (b.rad : ℝ)

def Ball.single (z : ℤ) : Ball := ⟨z, 0⟩
instance (n : ℕ) : OfNat Ball n := ⟨Ball.single n⟩
instance : Add Ball := ⟨fun a b => ⟨a.mid + b.mid, a.rad + b.rad⟩⟩
instance : Neg Ball := ⟨fun a => ⟨-a.mid, a.rad⟩⟩
instance : Sub Ball := ⟨fun a b => a + -b⟩
instance : Mul Ball := ⟨fun a b => ⟨a.mid * b.mid,
  |a.mid| * b.rad + |b.mid| * a.rad + a.rad * b.rad⟩⟩

def Ball.lo (a : Ball) := a.mid - a.rad
def Ball.hi (a : Ball) := a.mid + a.rad
def Ball.mag (a : Ball) := |a.mid| + a.rad

theorem Ball.single_holds (n : ℤ) : (single n).Holds (n : ℝ) := by simp [Holds, single]

theorem Ball.add_holds {a b : Ball} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a+b).Holds (x+y) := by
  change |x+y-((a.mid+b.mid : ℤ) : ℝ)| ≤ ((a.rad+b.rad : ℤ) : ℝ)
  push_cast
  rw [show x+y-((a.mid : ℝ)+b.mid) = (x-a.mid)+(y-b.mid) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

theorem Ball.neg_holds {a : Ball} {x : ℝ} (hx : a.Holds x) : (-a).Holds (-x) := by
  change |-x-((-a.mid : ℤ) : ℝ)| ≤ (a.rad : ℝ)
  rw [Int.cast_neg, show -x - -(a.mid : ℝ) = -(x - a.mid) by ring, abs_neg]
  exact hx

theorem Ball.mul_holds {a b : Ball} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a*b).Holds (x*y) := by
  change |x*y-((a.mid*b.mid : ℤ) : ℝ)| ≤
    ((|a.mid| *b.rad+|b.mid| *a.rad+a.rad*b.rad : ℤ) : ℝ)
  push_cast
  rw [show x*y-(a.mid : ℝ)*b.mid = a.mid*(y-b.mid) + b.mid*(x-a.mid) +
    (x-a.mid)*(y-b.mid) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/- A tracked real has computable integer bounds. Taking a `box` projection of any
polynomial in tracked reals only evaluates integer arithmetic. -/
structure Tracked where
  box : Ball
  val : ℝ
  valid : box.Holds val

noncomputable section

def Tracked.int (z : ℤ) : Tracked := ⟨Ball.single z, z, Ball.single_holds _⟩
instance (n : ℕ) : OfNat Tracked n := ⟨⟨OfNat.ofNat n, n, by
  change (Ball.single (n : ℤ)).Holds (n : ℝ)
  simp [Ball.Holds, Ball.single]⟩⟩
instance : Add Tracked := ⟨fun a b => ⟨a.box+b.box, a.val+b.val, a.box.add_holds a.valid b.valid⟩⟩
instance : Neg Tracked := ⟨fun a => ⟨-a.box, -a.val, a.box.neg_holds a.valid⟩⟩
instance : Sub Tracked := ⟨fun a b => ⟨a.box-b.box, a.val-b.val, by
  change (a.box + -b.box).Holds (a.val-b.val)
  simpa only [sub_eq_add_neg] using Ball.add_holds a.valid (Ball.neg_holds b.valid)⟩⟩
instance : Mul Tracked := ⟨fun a b => ⟨a.box*b.box, a.val*b.val, Ball.mul_holds a.valid b.valid⟩⟩

theorem Tracked.bounds (a : Tracked) : (a.box.lo : ℝ) ≤ a.val ∧ a.val ≤ (a.box.hi : ℝ) := by
  have h := abs_le.mp a.valid
  simp only [Ball.lo, Ball.hi, Int.cast_sub, Int.cast_add]
  constructor <;> linarith

theorem Tracked.abs_le_mag (a : Tracked) : |a.val| ≤ (a.box.mag : ℝ) := by
  simp only [Ball.mag, Int.cast_add, Int.cast_abs]
  calc |a.val| = |(a.box.mid : ℝ) + (a.val - a.box.mid)| := by ring_nf
       _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl a.valid)

/-- Check that a quotient falls in a particular output box without integer division. -/
def fits (n w out : Ball) : Bool := decide (0 ≤ out.rad ∧
  (n - w * Ball.single out.mid).mag ≤ w.lo * out.rad)

theorem fit_sound (n w : Tracked) (out : Ball) (hw : 0 < w.val)
    (hc : fits n.box w.box out) : out.Holds (n.val / w.val) := by
  obtain ⟨hr, h⟩ := of_decide_eq_true hc
  let d := n - w * Tracked.int out.mid
  have habs := d.abs_le_mag
  have h' : (d.box.mag : ℝ) ≤ (w.box.lo : ℝ) * (out.rad : ℝ) := by exact_mod_cast h
  have hr' : (0 : ℝ) ≤ out.rad := by exact_mod_cast hr
  change |n.val/w.val - (out.mid : ℝ)| ≤ (out.rad : ℝ)
  rw [div_sub' hw.ne', abs_div, abs_of_pos hw, div_le_iff₀ hw, mul_comm (out.rad : ℝ)]
  exact habs.trans (h'.trans (mul_le_mul_of_nonneg_right w.bounds.1 hr'))

abbrev Vec (α : Type) := α × α

def boxes (a : Vec Tracked) : Vec Ball := (a.1.box, a.2.box)
def vals (a : Vec Tracked) : Pt := (a.1.val, a.2.val)

/-- A point stored in scaled coordinates with certified boxes. -/
structure Cell (b : Vec Ball) where
  raw : Pt
  fst_mem : b.1.Holds raw.1
  snd_mem : b.2.Holds raw.2

def Cell.trk {b : Vec Ball} (c : Cell b) : Vec Tracked :=
  (⟨b.1, c.raw.1, c.fst_mem⟩, ⟨b.2, c.raw.2, c.snd_mem⟩)

def world (s : ℤ) (a : Pt) : Pt := (a.1 / (s : ℝ), a.2 / (s : ℝ))
def Cell.pt {b : Vec Ball} (c : Cell b) (s : ℤ) := world s c.raw

def Cell.int (x y : ℤ) : Cell (Ball.single x, Ball.single y) :=
  ⟨(x,y), Ball.single_holds x, Ball.single_holds y⟩

/-- Compare a whole cell, not just its center, with the required decimal code. -/
def codeCheck (s : ℤ) (a : Vec Ball) (v : ℤ × ℤ) : Bool :=
  let err := fun (b : Ball) (c : ℤ) => (Ball.single (10^20) * b - Ball.single (s*c)).mag
  decide (err a.1 v.1 ≤ 2*s ∧ err a.2 v.2 ≤ 2*s)

private theorem codeCoord (s c : ℤ) (hs : 0 < s) (a : Tracked)
    (hc : (Ball.single (10^20) * a.box - Ball.single (s*c)).mag ≤ 2*s) :
    |(10^20 : ℝ) * (a.val / (s:ℝ)) - (c:ℝ)| ≤ 2 := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  let d := Tracked.int (10^20) * a - Tracked.int (s*c)
  have h : (d.box.mag : ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast hc
  have he : (10^20 : ℝ) * (a.val / (s:ℝ)) - c = d.val / (s:ℝ) := by
    change _ = (((10^20:ℤ):ℝ) * a.val - ((s*c:ℤ):ℝ)) / (s:ℝ)
    push_cast
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hs', div_le_iff₀ hs']
  exact d.abs_le_mag.trans h

theorem code_near (s : ℤ) (hs : 0 < s) {b : Vec Ball} (a : Cell b) (v : ℤ × ℤ)
    (hc : codeCheck s b v) : Near (a.pt s) v := by
  obtain ⟨hx,hy⟩ := of_decide_eq_true hc
  exact ⟨codeCoord s v.1 hs a.trk.1 hx, codeCoord s v.2 hs a.trk.2 hy⟩

end
end Polygon97.FrameBuild
