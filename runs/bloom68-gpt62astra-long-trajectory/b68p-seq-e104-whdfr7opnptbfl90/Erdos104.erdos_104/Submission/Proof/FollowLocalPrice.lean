import Submission.Proof.FollowLocal

/-!
# Signed prices in physical orientation

The direct turn is always `ord ((z_p-z_h)/(z_q-z_h))`, even if the local pin
clock uses the other coordinate. A price at `(P,p,h)` uses no partner. The four
edge bounds at the end are intended to be summed on actual oriented edges.
-/

namespace Audit104.FollowLocal
open Audit104.Height
open scoped Classical
noncomputable section
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {p q r h : Point F} (P : Place k F)

inductive Axis | direct | other deriving DecidableEq

def Axis.chart : Axis → Point F → Point F
  | .direct, p => p
  | .other, p => p.swap

theorem Axis.bar (a : Axis) (hp : Bar p h) : Bar (a.chart p) (a.chart h) := by
  cases a; exact hp; exact hp.swap

def depth (P : Place k F) (p : Point F) : ℕ := max (P.pole p.x) (P.pole p.y)
def mass (P : Place k F) (p : Point F) : ℕ := P.pole p.x + P.pole p.y

def native (P : Place k F) (p : Point F) : Axis :=
  if P.pole p.y ≤ P.pole p.x then .direct else .other

theorem native_pole (p : Point F) : P.pole (((native P p).chart p).x) = depth P p := by
  unfold native depth; split <;> simp_all [Axis.chart, Point.swap]; omega

theorem mass_chart (a : Axis) (p : Point F) : mass P (a.chart p) = mass P p := by
  cases a <;> simp [Axis.chart, Point.swap, mass, Nat.add_comm]

theorem depth_chart (a : Axis) (p : Point F) : depth P (a.chart p) = depth P p := by
  cases a <;> simp [Axis.chart, Point.swap, depth, max_comm]

theorem mass_le (p : Point F) : mass P p ≤ 2 * depth P p := by unfold mass depth; omega

/-- Sign in the selected chart. -/
def bitSign (P : Place k F) (p h : Point F) : ℤ := if Follows P p h then 1 else -1

/-- Sign in the original direct axis. In the other chart, inversion reverses
both spoke orders, so the price sign is reversed, *not* the place or the side. -/
def Axis.sign (a : Axis) (P : Place k F) (p h : Point F) : ℤ :=
  match a with
  | .direct => bitSign P p h
  | .other => -bitSign P p.swap h.swap

theorem bitSign_cases (p h : Point F) : bitSign P p h = 1 ∨ bitSign P p h = -1 := by
  unfold bitSign; split <;> simp

theorem Axis.sign_cases (a : Axis) (p h : Point F) : a.sign P p h = 1 ∨ a.sign P p h = -1 := by
  cases a
  · exact bitSign_cases P p h
  · change -bitSign P p.swap h.swap = _ ∨ -bitSign P p.swap h.swap = _
    rcases bitSign_cases P p.swap h.swap with hh | hh <;> rw [hh] <;> decide

theorem clean_turn {t : ℕ} (hp : Bar p h) (hq : Bar q h) (hc : Clean P t p q)
    (ht : t < P.pole p.x) : turn P p q h = bitSign P p h *
      ((P.pole p.x : ℤ) - P.ord (p.y - q.y)) := by
  rw [turn_eq P hp hq]
  rcases clean_split P hp hq hc ht with ⟨hs, hu, hv, _⟩ | ⟨hf, hu, hv, _⟩
  · rw [bitSign, if_neg hs, hu, hv]; ring
  · rw [bitSign, if_pos hf, hu, hv]; ring

/-- Oriented, exact version of the local estimate for *either* choice of axis. -/
theorem axis_turn (a : Axis) {t : ℕ} (hp : Bar p h) (hq : Bar q h)
    (hc : Clean P t (a.chart p) (a.chart q)) (ht : t < P.pole (a.chart p).x) :
    turn P p q h = a.sign P p h * ((P.pole (a.chart p).x : ℤ) -
      P.ord ((a.chart p).y - (a.chart q).y)) := by
  have he := clean_turn P (a.bar hp) (a.bar hq) hc ht
  cases a with
  | direct => exact he
  | other =>
    change turn P p.swap q.swap h.swap = _ at he
    change turn P p q h = -bitSign P p.swap h.swap * _
    simp only [Axis.chart] at he ⊢
    rw [neg_mul, ← he, turn_swap P hp hq, neg_neg]

/-- Both the **sign** and the price approximation, still for the direct physical
turn. The same left-end sign works for every clean partner at this site. -/
theorem axis_price (a : Axis) {t : ℕ} (hp : Bar p h) (hq : Bar q h)
    (hc : Clean P t (a.chart p) (a.chart q)) (ht : t < P.pole (a.chart p).x) :
    (turn P p q h).sign = a.sign P p h ∧
    |turn P p q h - a.sign P p h * mass P p| ≤ 2 * (t : ℤ) := by
  rw [axis_turn P a hp hq hc ht, ← mass_chart P a p]
  have hb := opposite_error P hc
  have hm : 0 < (P.pole (a.chart p).x : ℤ) - P.ord ((a.chart p).y - (a.chart q).y) := by
    have := hc.opposite; omega
  rcases a.sign_cases P p h with hs | hs
  · rw [hs]; simp only [one_mul, Int.sign_eq_one_of_pos hm, true_and, mass, Nat.cast_add]
    rw [abs_le] at hb ⊢; omega
  · rw [hs]; simp only [neg_one_mul, Int.sign_neg, Int.sign_eq_one_of_pos hm, true_and, mass, Nat.cast_add]
    rw [abs_le] at hb ⊢; omega

def NativeClean (P : Place k F) (t : ℕ) (p q : Point F) : Prop :=
  Clean P t ((native P p).chart p) ((native P p).chart q)

def signPH (P : Place k F) (p h : Point F) : ℤ := (native P p).sign P p h

theorem native_price {t : ℕ} (hp : Bar p h) (hq : Bar q h) (hc : NativeClean P t p q)
    (ht : t < depth P p) : (turn P p q h).sign = signPH P p h ∧
    |turn P p q h - signPH P p h * mass P p| ≤ 2 * (t : ℤ) :=
  axis_price P _ hp hq hc (by rwa [native_pole])

/-- Real scale for *both* partners, with no floor-rounding loss. -/
theorem common_price {β : ℝ} (hβ : 0 ≤ β) (hhalf : β < 1/2) (hd : 0 < depth P p)
    (hp : Bar p h) (hq : Bar q h) (hr : Bar r h)
    (cq : NativeClean P ⌊β * (depth P p : ℝ)⌋₊ p q) (cr : NativeClean P ⌊β * (depth P p : ℝ)⌋₊ p r) :
    let estimate := fun j ↦ (turn P p j h).sign = signPH P p h ∧
      |(turn P p j h : ℝ) - (signPH P p h : ℝ) * (mass P p : ℝ)| ≤ 2 * β * (depth P p : ℝ)
    estimate q ∧ estimate r := by
  have hsmall := small_floor hd hβ hhalf
  have aux (j : Point F) (hj : Bar j h) (hc : NativeClean P ⌊β * (depth P p : ℝ)⌋₊ p j) :=
    native_price P hp hj hc (by omega)
  have conv {n : ℤ} (hn : |n| ≤ 2 * (⌊β * (depth P p : ℝ)⌋₊ : ℤ)) :
      |(n : ℝ)| ≤ 2 * β * (depth P p : ℝ) := by
    have hi : |(n : ℝ)| ≤ 2 * (⌊β * (depth P p : ℝ)⌋₊ : ℝ) := by exact_mod_cast hn
    have := Nat.floor_le (mul_nonneg hβ (Nat.cast_nonneg (depth P p))); linarith
  have hq' := aux q hq cq; have hr' := aux r hr cr
  exact ⟨⟨hq'.1, by simpa using conv hq'.2⟩, ⟨hr'.1, by simpa using conv hr'.2⟩⟩

/-- Private price: usability can be decided on the entire pin list, but the
argument does not depend on the partner or the chosen orientation of this edge. -/
def posted (P : Place k F) (usePin : Prop) (p h : Point F) : ℤ :=
  if usePin then signPH P p h * mass P p else 0

theorem posted_abs (U : Prop) (p h : Point F) :
    |posted P U p h| = if U then (mass P p : ℤ) else 0 := by
  by_cases hu : U
  · simp only [posted, if_pos hu, abs_mul, signPH]
    rcases (native P p).sign_cases P p h with hs | hs <;> simp [hs]
  · simp [posted, hu]

theorem clean_depth {t : ℕ} (hc : NativeClean P t p q) : depth P q ≤ t := by
  rw [← depth_chart P (native P p) q]; exact max_le hc.quietX hc.quietY

theorem pole_mul_le (f g : F) : P.pole (f * g) ≤ P.pole f + P.pole g := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  unfold Place.pole; rw [P.ord_mul hf hg]; omega

/-- No cleanliness assumption: a mixed turn always has a pin-pole envelope.
In particular the turn vanishes when both pins have depth zero. -/
theorem turn_bound (hp : Bar p h) (hq : Bar q h) :
    |turn P p q h| ≤ 2 * (max (depth P p) (depth P q) : ℕ) := by
  have hm := pole_mul_le P (p.x - q.x) (p.y - q.y)
  rw [chord_pole P hp hq] at hm
  have hx := P.pole_sub_le_max p.x q.x
  have hy := P.pole_sub_le_max p.y q.y
  rw [← Int.natCast_natAbs]; unfold depth; omega

/-- Residual to sum. Reversing the physical side negates the signed error, not
its absolute value. -/
def residual (P : Place k F) (U V : Prop) (p q h : Point F) : ℤ :=
  |turn P p q h - (posted P U p h - posted P V q h)|

theorem residual_reverse (U V : Prop) (hp : Bar p h) (hq : Bar q h) :
    residual P V U q p h = residual P U V p q h := by
  unfold residual; rw [turn_reverse P hp hq, ← abs_neg (turn P p q h - _)]
  congr 1; ring

theorem residual_clean {U : Prop} (hu : U) (V : Prop) {t : ℕ} (hp : Bar p h) (hq : Bar q h)
    (hc : NativeClean P t p q) (ht : t < depth P p) : residual P U V p q h ≤ 4 * (t : ℤ) := by
  have hk := (native_price P hp hq hc ht).2
  have hm := mass_le P q; have hd := clean_depth P hc
  have ha : |posted P V q h| ≤ (mass P q : ℤ) := by rw [posted_abs]; split <;> omega
  unfold residual; rw [posted, if_pos hu]
  rw [abs_le] at hk ha ⊢; omega

theorem residual_dirty (U V : Prop) (hp : Bar p h) (hq : Bar q h) (hdom : depth P q ≤ depth P p) :
    residual P U V p q h ≤ 6 * (depth P p : ℤ) := by
  have hk := turn_bound P hp hq
  rw [max_eq_left hdom, abs_le] at hk
  have ha (A : Prop) (j : Point F) : |posted P A j h| ≤ 2 * (depth P j : ℤ) := by
    rw [posted_abs]; have := mass_le P j; split <;> omega
  have hl := ha U p; have hr := ha V q
  unfold residual; rw [abs_le] at hl hr ⊢; omega

/-- Unusable larger endpoint: only a nonzero turn costs its envelope; there may
also be a *phantom* price at a usable lesser endpoint, even when the turn is zero. -/
theorem residual_off {U : Prop} (hu : ¬ U) (V : Prop) (hp : Bar p h) (hq : Bar q h)
    (hdom : depth P q ≤ depth P p) : residual P U V p q h ≤
    (if turn P p q h = 0 then 0 else 2 * (depth P p : ℤ)) + (if V then (mass P q : ℤ) else 0) := by
  have hk := turn_bound P hp hq
  rw [max_eq_left hdom] at hk
  have ha := posted_abs P V q h
  unfold residual; rw [posted, if_neg hu, zero_sub, sub_neg_eq_add, ← ha]
  apply (abs_add_le ..).trans
  by_cases hz : turn P p q h = 0 <;> simp_all

end
end Audit104.FollowLocal
