import Submission.Proof.Height

/-!
# Two reciprocal spokes at a single actual site

Coordinates are field elements (not necessarily units). Only the *differences* on
an incident bar are units. `turn` is oriented pin over pin, always at the given site.
This file and the local branch theorems do not require a function field or an involution.
-/

namespace Audit104.FollowLocal
open Audit104.Height
noncomputable section

structure Point (F : Type*) where
  x : F
  y : F

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The chart exchange is on the coordinates, not the place. -/
def Point.swap (p : Point F) : Point F := ⟨p.y, p.x⟩

omit [Field F] in
@[simp] theorem Point.swap_swap (p : Point F) : p.swap.swap = p := rfl

/-- Physical sign convention: pin coordinate minus site coordinate. -/
def spoke (p h : Point F) : F := p.x - h.x

def Bar (p h : Point F) : Prop := spoke p h * (p.y - h.y) = 1

variable {p q r h : Point F}

protected theorem Bar.swap (hp : Bar p h) : Bar p.swap h.swap := by
  simpa only [Bar, spoke, Point.swap, mul_comm (p.y - h.y)] using hp

/-- Not an abstract free choice of a root of a turn equation: this is the actual
spoke unit, whose inverse is the other coordinate difference at the *same* mark. -/
def Bar.unit (hp : Bar p h) : Fˣ := ⟨spoke p h, p.y - h.y, hp, (mul_comm ..).trans hp⟩

theorem Bar.spoke_ne (hp : Bar p h) : spoke p h ≠ 0 := hp.unit.ne_zero

theorem Bar.recip (hp : Bar p h) : p.y - h.y = (spoke p h)⁻¹ := by
  exact (Units.val_inv_eq_inv_val hp.unit)

theorem Bar.diff_eq (hp : Bar p h) (hq : Bar q h) :
    p.y - q.y = -(p.x - q.x) / (spoke p h * spoke q h) := by
  have he : p.y - q.y = (p.y - h.y) - (q.y - h.y) := by ring
  rw [he, hp.recip, hq.recip]
  field_simp [hp.spoke_ne, hq.spoke_ne]
  unfold spoke
  ring

theorem Bar.diff_ne_iff (hp : Bar p h) (hq : Bar q h) : p.y ≠ q.y ↔ p.x ≠ q.x := by
  rw [← sub_ne_zero, hp.diff_eq hq, div_ne_zero_iff]
  simp [hp.spoke_ne, hq.spoke_ne, sub_eq_zero, ne_comm]

variable (P : Place k F)

/-- The exact reciprocal-difference order, also for two quiet pins (there need not
be a big pole at either). Guard the nonzero numerator, not the positions. -/
theorem diff_order (hp : Bar p h) (hq : Bar q h) (hx : p.x ≠ q.x) :
    P.ord (p.y - q.y) = P.ord (p.x - q.x) - P.ord (spoke p h) - P.ord (spoke q h) := by
  rw [hp.diff_eq hq, P.ord_div (neg_ne_zero.mpr (sub_ne_zero.mpr hx))
    (mul_ne_zero hp.spoke_ne hq.spoke_ne), P.ord_neg, P.ord_mul hp.spoke_ne hq.spoke_ne]
  ring

theorem Bar.trace (hp : Bar p h) (hq : Bar q h) :
    (p.x - q.x) * (p.y - q.y) = 2 - spoke p h / spoke q h - spoke q h / spoke p h := by
  rw [hp.diff_eq hq]
  field_simp [hp.spoke_ne, hq.spoke_ne]
  unfold spoke
  ring

/-- Local order of the *oriented direct-axis* turn. -/
def turn (P : Place k F) (p q h : Point F) : ℤ := P.ord (spoke p h / spoke q h)

theorem turn_eq (hp : Bar p h) (hq : Bar q h) :
    turn P p q h = P.ord (spoke p h) - P.ord (spoke q h) := P.ord_div hp.spoke_ne hq.spoke_ne

theorem turn_reverse (hp : Bar p h) (hq : Bar q h) : turn P q p h = -turn P p q h := by
  rw [turn_eq P hp hq, turn_eq P hq hp]; ring

theorem turn_swap (hp : Bar p h) (hq : Bar q h) :
    turn P p.swap q.swap h.swap = -turn P p q h := by
  rw [turn_eq P hp.swap hq.swap, turn_eq P hp hq]
  change P.ord (p.y - h.y) - P.ord (q.y - h.y) = _
  rw [hp.recip, hq.recip, P.ord_inv, P.ord_inv]; ring

theorem chord_pole (hp : Bar p h) (hq : Bar q h) :
    P.pole ((p.x - q.x) * (p.y - q.y)) = (turn P p q h).natAbs := by
  rw [hp.trace hq, turn_eq P hp hq, P.pole_trace_ratio hp.spoke_ne hq.spoke_ne]

/-- If the orders of the two coordinate differences have negative sum, the
ordered spokes are the following two permutations, not just bounded in magnitude. -/
theorem spoke_dichotomy (hp : Bar p h) (hq : Bar q h) (hx : p.x ≠ q.x)
    (hneg : P.ord (p.x - q.x) + P.ord (p.y - q.y) < 0) :
    (P.ord (spoke p h) = P.ord (p.x - q.x) ∧ P.ord (spoke q h) = -P.ord (p.y - q.y)) ∨
    (P.ord (spoke p h) = -P.ord (p.y - q.y) ∧ P.ord (spoke q h) = P.ord (p.x - q.x)) := by
  have hd := diff_order P hp hq hx
  have he : spoke p h - spoke q h = p.x - q.x := by unfold spoke; ring
  have hn : spoke p h ≠ spoke q h := by rwa [← sub_ne_zero, he, sub_ne_zero]
  have hmin := P.min_ord_le_ord_sub hn
  rw [he] at hmin
  have hne : P.ord (spoke p h) ≠ P.ord (spoke q h) := by omega
  have hm := P.ord_sub_eq_min hp.spoke_ne hq.spoke_ne hne
  rw [he] at hm
  rcases le_total (P.ord (spoke p h)) (P.ord (spoke q h)) with ht | ht
  · rw [min_eq_left ht] at hm; exact Or.inl ⟨hm.symm, by omega⟩
  · rw [min_eq_right ht] at hm; exact Or.inr ⟨by omega, hm.symm⟩

/-- Strict pole domination works even when the smaller coordinate is identically zero. -/
theorem pole_sub_of_lt {f g : F} (hlt : P.pole g < P.pole f) : P.pole (f-g) = P.pole f := by
  have ha := P.pole_add_le_max (f-g) g
  rw [sub_add_cancel] at ha
  have hs := P.pole_sub_le_max f g
  omega

theorem ord_of_pole_pos {f : F} (hp : 0 < P.pole f) : P.ord f = -(P.pole f : ℤ) := by
  unfold Place.pole at *; omega

theorem neg_pole_le_ord (f : F) : -(P.pole f : ℤ) ≤ P.ord f := by unfold Place.pole; omega

theorem ord_sub_of_pole_lt {f g : F} (hlt : P.pole g < P.pole f) :
    P.ord (f-g) = -(P.pole f : ℤ) := by
  have hs := pole_sub_of_lt P hlt
  rw [ord_of_pole_pos P (f := f-g) (by omega), hs]

/-- `t` is a nonnegative integer tolerance (use the floor of `βd`). No lower
bound on the signed opposite-axis difference order is assumed. -/
structure Clean (P : Place k F) (t : ℕ) (p q : Point F) : Prop where
  quietX : P.pole q.x ≤ t
  quietY : P.pole q.y ≤ t
  opposite : P.ord (p.y - q.y) ≤ (t : ℤ)

/-- The clean pair at the native pole `d` has orders exactly `{-d,-b}`. -/
theorem clean_spokes {t : ℕ} (hp : Bar p h) (hq : Bar q h) (hc : Clean P t p q)
    (ht : t < P.pole p.x) :
    (P.ord (spoke p h) = -(P.pole p.x : ℤ) ∧ P.ord (spoke q h) = -P.ord (p.y - q.y)) ∨
    (P.ord (spoke p h) = -P.ord (p.y - q.y) ∧ P.ord (spoke q h) = -(P.pole p.x : ℤ)) := by
  have hlt := hc.quietX.trans_lt ht
  have hne : p.x ≠ q.x := fun he ↦ (he ▸ hlt).false
  have hx := ord_sub_of_pole_lt P hlt
  simpa only [hx] using spoke_dichotomy P hp hq hne (by rw [hx]; have := hc.opposite; omega)

/-- The magnitude calibration needed for pricing. A large opposite-axis pole at
`p` determines the signed order *exactly*. -/
theorem opposite_error {t : ℕ} (hc : Clean P t p q) :
    |P.ord (p.y - q.y) + P.pole p.y| ≤ 2 * (t : ℤ) := by
  by_cases ht : t < P.pole p.y
  · rw [ord_sub_of_pole_lt P (hc.quietY.trans_lt ht)]; simp
  · have hl := neg_pole_le_ord P (p.y - q.y)
    have hs := P.pole_sub_le_max p.y q.y
    have := hc.opposite; have := hc.quietY
    rw [abs_le]; omega

end
end Audit104.FollowLocal
