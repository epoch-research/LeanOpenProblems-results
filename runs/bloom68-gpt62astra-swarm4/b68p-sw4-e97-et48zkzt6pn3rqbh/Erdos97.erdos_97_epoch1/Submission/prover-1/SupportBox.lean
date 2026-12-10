import Submission.Center

/-!
# Rational enclosures of the rotated sites

A `Ball` records a rational center and error. Its arithmetic is sound without
any relation between the input coordinates, so the resulting bounds hold on
the whole box `Enclosed`, not only at the unit-distance solution.
-/

namespace E97Witness.SupportCert

structure Ball where
  q : ℚ
  r : ℚ

namespace Ball

def point (a : ℚ) : Ball := ⟨a, 0⟩
def neg (a : Ball) : Ball := ⟨-a.q, a.r⟩
def add (a b : Ball) : Ball := ⟨a.q + b.q, a.r + b.r⟩
def sub (a b : Ball) : Ball := a.add b.neg
def mul (a b : Ball) : Ball :=
  ⟨a.q * b.q, |a.q| * b.r + a.r * |b.q| + a.r * b.r⟩

def Fits (a : Ball) (x : ℝ) : Prop := |x - (a.q : ℝ)| ≤ (a.r : ℝ)

theorem fits_point (a : ℚ) : (point a).Fits (a : ℝ) := by simp [Fits, point]

variable {a b : Ball} {x y : ℝ}

theorem Fits.neg (ha : a.Fits x) : a.neg.Fits (-x) := by
  simpa only [Fits, Ball.neg, Rat.cast_neg, neg_sub_neg, abs_sub_comm (a.q : ℝ) x] using ha

theorem Fits.add (ha : a.Fits x) (hb : b.Fits y) : (a.add b).Fits (x + y) := by
  simp only [Fits, Ball.add, Rat.cast_add, add_sub_add_comm x y]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem Fits.sub (ha : a.Fits x) (hb : b.Fits y) : (a.sub b).Fits (x - y) := by
  simpa only [Ball.sub, sub_eq_add_neg] using ha.add hb.neg

theorem Fits.mul (ha : a.Fits x) (hb : b.Fits y) : (a.mul b).Fits (x * y) := by
  unfold Fits at ha hb ⊢
  simp only [Ball.mul, Rat.cast_mul, Rat.cast_abs, Rat.cast_add]
  have h₁ := mul_le_mul_of_nonneg_left hb (abs_nonneg (a.q : ℝ))
  have h₂ := mul_le_mul_of_nonneg_right ha (abs_nonneg (b.q : ℝ))
  have h₃ := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  calc
    _ = |(a.q : ℝ) * (y - b.q) + (x - a.q) * b.q + (x - a.q) * (y - b.q)| := by
      congr 1; ring
    _ ≤ |(a.q : ℝ) * (y - b.q)| + |(x - a.q) * b.q| + |(x - a.q) * (y - b.q)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by simpa only [abs_mul] using add_le_add (add_le_add h₁ h₂) h₃

/-- `k` is within one grid unit throughout the scaled ball. -/
abbrev GridTest (b : Ball) (s k : ℤ) : Prop :=
  |(s : ℚ) * b.q - k| + |(s : ℚ)| * b.r ≤ 1

theorem Fits.grid {s k : ℤ} (ha : a.Fits x) (ht : a.GridTest s k) :
    |(s : ℝ) * x - k| ≤ 1 := by
  have ht' : |(s : ℝ) * (a.q : ℝ) - k| + |(s : ℝ)| * a.r ≤ 1 := by
    unfold GridTest at ht
    exact_mod_cast ht
  calc
    _ = |((s : ℝ) * a.q - k) + (s : ℝ) * (x - a.q)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ |(s : ℝ) * (a.q : ℝ) - k| + |(s : ℝ)| * a.r := by
      rw [abs_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) _
    _ ≤ _ := ht'

end Ball

private def arg (i : Fin 49) : Ball := ⟨mid i, rad⟩

private def boxCoeff : ℕ → Ball × Ball
  | 0 => (.point 1, .point 0)
  | 1 => ((arg 29).neg, (arg 30).neg)
  | 2 => ((arg 29).sub (.point (1/2)), ((Ball.point 2).mul (arg 29)).mul (arg 30))
  | 3 => ((arg 29).sub (.point (1/2)), (((Ball.point 2).mul (arg 29)).mul (arg 30)).neg)
  | _ => ((arg 29).neg, arg 30)

private def boxBase : ℕ → Ball × Ball
  | 0 => (arg 0, arg 5)
  | 1 => (arg 1, arg 6)
  | 2 => (arg 2, arg 7)
  | 3 => (arg 3, arg 8)
  | 4 => (arg 4, arg 9)
  | 5 => (arg 0, (arg 5).neg)
  | 6 => (arg 1, (arg 6).neg)
  | 7 => (arg 2, (arg 7).neg)
  | 8 => (arg 3, (arg 8).neg)
  | 9 => (arg 4, (arg 9).neg)
  | 10 => (arg 10, .point 0)
  | 11 => (arg 11, arg 20)
  | 12 => (arg 12, arg 21)
  | 13 => (arg 13, arg 22)
  | 14 => (arg 14, arg 23)
  | 15 => (arg 15, arg 24)
  | 16 => (arg 16, arg 25)
  | 17 => (arg 17, arg 26)
  | 18 => (arg 18, arg 27)
  | 19 => (arg 19, arg 28)
  | 20 => (arg 11, (arg 20).neg)
  | 21 => (arg 12, (arg 21).neg)
  | 22 => (arg 13, (arg 22).neg)
  | 23 => (arg 14, (arg 23).neg)
  | 24 => (arg 15, (arg 24).neg)
  | 25 => (arg 16, (arg 25).neg)
  | 26 => (arg 17, (arg 26).neg)
  | 27 => (arg 18, (arg 27).neg)
  | _ => (arg 19, (arg 28).neg)

private theorem fits_zero : (Ball.point 0).Fits (0 : ℝ) := by simpa using Ball.fits_point 0

private theorem fits_base (z : Vec) (hz : Enclosed z) (k : Fin 29) :
    (boxBase k.val).1.Fits (base z k.val).1 ∧ (boxBase k.val).2.Fits (base z k.val).2 := by
  have coord (i : Fin 49) : (arg i).Fits (z i) := hz i
  fin_cases k <;> constructor <;> first | exact coord _ | exact (coord _).neg | exact fits_zero

private theorem fits_coeff (z : Vec) (hz : Enclosed z) (k : Fin 5) :
    (boxCoeff k.val).1.Fits (coeff z k.val).1 ∧ (boxCoeff k.val).2.Fits (coeff z k.val).2 := by
  have hc : (arg 29).Fits (z 29) := hz 29
  have hs : (arg 30).Fits (z 30) := hz 30
  have h₁ : (Ball.point 1).Fits (1 : ℝ) := by simpa using Ball.fits_point 1
  have h₂ : (Ball.point 2).Fits (2 : ℝ) := by simpa using Ball.fits_point 2
  have hh : (Ball.point (1/2)).Fits ((1:ℝ)/2) := by simpa using Ball.fits_point (1/2)
  have hcs := (h₂.mul hc).mul hs
  fin_cases k
  exacts [⟨h₁, fits_zero⟩, ⟨hc.neg, hs.neg⟩, ⟨hc.sub hh, hcs⟩,
    ⟨hc.sub hh, hcs.neg⟩, ⟨hc.neg, hs⟩]

def boxSite (i : Fin 145) : Ball × Ball :=
  let a := boxCoeff (i.val / 29)
  let p := boxBase (i.val % 29)
  ((a.1.mul p.1).sub (a.2.mul p.2), (a.2.mul p.1).add (a.1.mul p.2))

theorem fits_site (z : Vec) (hz : Enclosed z) (i : Fin 145) :
    (boxSite i).1.Fits (wx z i) ∧ (boxSite i).2.Fits (wy z i) := by
  let k : Fin 5 := ⟨i.val / 29, by have := i.isLt; omega⟩
  let t : Fin 29 := ⟨i.val % 29, Nat.mod_lt _ (by decide)⟩
  obtain ⟨ca, cb⟩ := fits_coeff z hz k
  obtain ⟨px, py⟩ := fits_base z hz t
  exact ⟨(ca.mul px).sub (cb.mul py), (cb.mul px).add (ca.mul py)⟩

end E97Witness.SupportCert
