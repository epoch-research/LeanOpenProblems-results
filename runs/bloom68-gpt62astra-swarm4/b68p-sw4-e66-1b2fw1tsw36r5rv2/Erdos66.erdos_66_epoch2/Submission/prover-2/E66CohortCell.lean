import Submission.E66CohortNative

/-! Realize the fixed-sum and no-repeated-tag hypotheses on a reflected dyadic
carry cell. This is a one-field result, not a claim about a joint layout mass. -/
set_option autoImplicit false
noncomputable section
namespace E66Cohort
open E66DynamicSigns Finset

/-- `hi` selects the wide half of the input; `wrap` selects a base borrow. The
endpoint selector flags are independent. The set of base tags can be clipped. -/
structure Cell (m : ℕ) where
  jh : Bool
  hi : Bool
  wrap : Bool
  j : ZMod m
  leftWide : Bool
  rightWide : Bool

namespace Cell
variable {m : ℕ} (c : Cell m)

def left (t : ZMod m) := tagArg c.leftWide (liftTag c.hi t)
def right (t : ZMod m) := tagArg c.rightWide (liftTag c.jh c.j - liftTag c.hi t)
def sumTags : ℕ := (if c.leftWide && c.hi then m else 0) +
  (if c.rightWide && ((c.jh ^^ c.hi) ^^ c.wrap) then m else 0) + c.j.val + (if c.wrap then m else 0)
def clip (T : Finset (ZMod m)) := T.filter fun t => baseWrap c.j t = c.wrap

theorem sum_eq [NeZero m] {T : Finset (ZMod m)} {t : ZMod m} (ht : t ∈ c.clip T) :
    c.left t+c.right t = c.sumTags := by
  rw [left,right,tagArg_reflected_sum,(mem_filter.mp ht).2,sumTags]

theorem fits [NeZero m] (t : ZMod m) : c.left t < 2*m ∧ c.right t < 2*m := by
  have h (w : Bool) (z : ZMod (2*m)) : tagArg w z < 2*m := by
    cases w
    · change (SignBalance.reduceTag 2 m z).val < _; have := (SignBalance.reduceTag 2 m z).val_lt; omega
    · exact z.val_lt
  exact ⟨h ..,h ..⟩

end Cell
namespace Factory
variable {q : Requests} (F : Factory q) {m : ℕ} [NeZero m] (c : Cell m)

def sumSlope (b l r : ℕ) := ((F.cohort b).B + (F.spec b).Q*l) + ((F.cohort b).B + (F.spec b).Q*r) + c.sumTags

theorem sum_on_cell {b l r : ℕ} (hm : 2*m ≤ (F.spec b).Q) (hl : l < (F.spec b).R) (hr : r < (F.spec b).R)
    {T : Finset (ZMod m)} {t : ZMod m} (ht : t ∈ c.clip T) :
    F.den b l (c.left t) + F.den b r (c.right t) = F.sumSlope c b l r := by
  rw [F.den_exact hl ((c.fits t).1.trans_le hm),F.den_exact hr ((c.fits t).2.trans_le hm),sumSlope]
  have h := c.sum_eq ht; omega

/-- f63 bound for actual projected/reflected tags, with no cell discrepancy,
constant-sum, root choices or injectivity hypothesis for the caller to discharge. -/
theorem bad_cell (side : Bool) {b l r : ℕ} (hm : 2*m ≤ (F.spec b).Q) (hl : l < (F.spec b).R) (hr : r < (F.spec b).R)
    (T : Finset (ZMod m)) (X Y : ZMod (F.prime b)) :
    (by classical exact ((c.clip T).filter (fun t => ¬ F.GoodRow side b l (c.left t) r (c.right t) X Y)).card) ≤
      2*((2*q.exponent (F.birthTag b)).sqrt+1)-1 := by
  apply F.bad_tags side b _ _ _ _ _ (fun t _ => ⟨(c.fits t).1.trans_le hm,(c.fits t).2.trans_le hm⟩)
    (Or.inl (injective_tagArg_liftTag c.leftWide c.hi).injOn) (F.sumSlope c b l r) X Y
  intro i hi; rw [← Nat.cast_add,F.sum_on_cell c hm hl hr hi]

/-- Actual root count on the same cell: the coefficient preceding the two
selected tape signs is *constant on the cell* (even if the rows differ). -/
theorem kernel_cell {b l r : ℕ} (hm : 2*m ≤ (F.spec b).Q) (hl : l < (F.spec b).R) (hr : r < (F.spec b).R)
    {T : Finset (ZMod m)} {t : ZMod m} (ht : t ∈ c.clip T) (X Y : ZMod (F.prime b)) :
    ((E66Parabola.fiber (F.den b l (c.left t) : ZMod (F.prime b)) (F.den b r (c.right t)) X Y).card : ℤ) =
      1 + quadraticChar (ZMod (F.prime b)) (E66Parabola.discr (F.sumSlope c b l r) X Y) *
        sign (F.tape (l,c.left t)) * sign (F.tape (r,c.right t)) := by
  have hc : ringChar (ZMod (F.prime b)) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; have := F.prime_four b; omega
  have h₁ := F.sign_exact hl ((c.fits t).1.trans_le hm)
  have h₂ := F.sign_exact hr ((c.fits t).2.trans_le hm)
  simp only [legendreSym,Int.cast_natCast] at h₁ h₂
  rw [E66Parabola.fiber_card hc (F.den_ne b l _) (F.den_ne b r _) (F.sum_ne b l _ r _),← Nat.cast_add,
    F.sum_on_cell c hm hl hr ht,h₁,h₂]

end Factory
end E66Cohort
