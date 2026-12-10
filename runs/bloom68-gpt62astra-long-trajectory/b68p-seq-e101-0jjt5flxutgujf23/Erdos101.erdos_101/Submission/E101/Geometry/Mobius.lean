import Submission.E101.Geometry.Basic

/-! In the dual picture a fractional-linear speed gauge is just a common
invertible linear change of the station plane. It preserves the full hit set.
The denominator test is on retained wire labels only. -/
namespace E101

open Finset
noncomputable section

/-- `(a*x+b)/(c*x+d)`; no division on the projective line is needed when all
retained labels avoid the pole. -/
structure Gauge where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  nonsing : a*d-b*c ≠ 0

namespace Gauge
variable (G H : Gauge)

def den (x : ℝ) : ℝ := G.c*x+G.d
def act (x : ℝ) : ℝ := (G.a*x+G.b)/G.den x
def off (x h : ℝ) : ℝ := h / G.den x

def place (p : ℝ × ℝ) : ℝ × ℝ :=
  ((G.d*p.1+G.c*p.2)/(G.a*G.d-G.b*G.c), (G.b*p.1+G.a*p.2)/(G.a*G.d-G.b*G.c))

def undo (p : ℝ × ℝ) : ℝ × ℝ := (G.a*p.1-G.c*p.2, G.d*p.2-G.b*p.1)

@[simp] theorem undo_place (p : ℝ × ℝ) : G.undo (G.place p) = p := by
  let det := G.a * G.d - G.b * G.c
  have hn : det ≠ 0 := G.nonsing
  apply Prod.ext
  · change G.a*((G.d*p.1+G.c*p.2)/det)-G.c*((G.b*p.1+G.a*p.2)/det)=p.1
    field_simp [hn]; dsimp [det]; ring
  · change G.d*((G.b*p.1+G.a*p.2)/det)-G.b*((G.d*p.1+G.c*p.2)/det)=p.2
    field_simp [hn]; dsimp [det]; ring

@[simp] theorem place_undo (p : ℝ × ℝ) : G.place (G.undo p) = p := by
  apply Prod.ext
  · apply (div_eq_iff G.nonsing).2
    dsimp [undo]; ring
  · apply (div_eq_iff G.nonsing).2
    dsimp [undo]; ring

theorem place_inj : Function.Injective G.place := Function.LeftInverse.injective G.undo_place

theorem act_sub {x y : ℝ} (hx : G.den x ≠ 0) (hy : G.den y ≠ 0) :
    G.act x - G.act y = (G.a*G.d-G.b*G.c)*(x-y)/(G.den x * G.den y) := by
  dsimp [act]
  field_simp [hx, hy]
  simp only [den]
  ring

theorem act_inj {x y : ℝ} (hx : G.den x ≠ 0) (hy : G.den y ≠ 0)
    (e : G.act x = G.act y) : x = y := by
  have h := (G.act_sub hx hy).symm.trans (sub_eq_zero.mpr e)
  rw [div_eq_zero_iff, mul_eq_zero] at h
  exact sub_eq_zero.mp ((h.resolve_right (mul_ne_zero hx hy)).resolve_left G.nonsing)

theorem hit_iff {x h : ℝ} (hx : G.den x ≠ 0) (p : ℝ × ℝ) :
    G.act x * p.1 + G.off x h = p.2 ↔ x*(G.undo p).1+h=(G.undo p).2 := by
  simp only [act, off, undo]
  field_simp [hx]
  simp only [den]
  constructor <;> intro he <;> linear_combination he

/-- Compose the plane gauges; the two-step pole tests suffice for the composition. -/
def after : Gauge where
  a := G.a*H.a+G.b*H.c
  b := G.a*H.b+G.b*H.d
  c := G.c*H.a+G.d*H.c
  d := G.c*H.b+G.d*H.d
  nonsing := by
    convert mul_ne_zero G.nonsing H.nonsing using 1; ring

theorem after_den {x : ℝ} (h : H.den x ≠ 0) : (G.after H).den x = G.den (H.act x) * H.den x := by
  simp only [den, act, after] at h ⊢
  field_simp [h]; ring

theorem after_act {x : ℝ} (h : H.den x ≠ 0) :
    (G.after H).act x = G.act (H.act x) := by
  change ((G.after H).a*x+(G.after H).b)/(G.after H).den x =
    (G.a*H.act x+G.b)/G.den (H.act x)
  rw [G.after_den H h, div_mul_eq_div_div_swap]
  apply congrArg (· / G.den (H.act x))
  rw [act]
  field_simp [h]
  simp only [after, den]
  ring

/-- Send distinct delimiters `p,z` to zero and infinity. -/
def gap (p z : ℝ) (h : p ≠ z) : Gauge := ⟨1,-p,-1,z, by intro he; apply h; linarith⟩

end Gauge

namespace FourDiagram
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

def gauge (G : Gauge) (hn : ∀ w, G.den (D.vel w) ≠ 0) : FourDiagram W R where
  vel i := G.act (D.vel i)
  off i := G.off (D.vel i) (D.off i)
  pos p := G.place (D.pos p)
  slot := D.slot
  pos_inj := G.place_inj.comp D.pos_inj
  vel_inj := fun _ _ h => D.vel_inj (G.act_inj (hn _) (hn _) h)
  on_wire r j := by rw [G.hit_iff (hn _), G.undo_place]; exact D.on_wire r j
  cap t y := by
    have eq : (fun w => G.act (D.vel w) * t + G.off (D.vel w) (D.off w) = y) =
        (fun w => D.vel w * (G.undo (t,y)).1 + D.off w = (G.undo (t,y)).2) :=
      funext fun w => propext (G.hit_iff (hn w) (t,y))
    simpa only [eq] using D.cap (G.undo (t,y)).1 (G.undo (t,y)).2

end FourDiagram
end
end E101
