import Submission.X.Jet
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

/-! Third family escaping the rescaled slope chart. -/
namespace Pole

abbrev V₀ (f : Touch l) := l.m*f.X + l.b
abbrev t₀ (p : Dots) (f : Touch l) := tangent p f
abbrev v₀ (p : Dots) (f : Touch l) := yAt p f
abbrev b₀ (d : Row l p) (f : Touch l) (i : ℕ) := elev p f i - d.V i
abbrev S (d : Row l p) (f : Touch l) (i : ℕ) := rad2 (d.A i) (b₀ d f i)
abbrev s₀ (d : Row l p) := rad2 d.a₀ (-d.v₀)
abbrev h₀ (d : Row l p) (f : Touch l) := gap p d.A d.V f
abbrev tCos (t : ℝ) := t / cosh t

abbrev chordSlope (p : Dots) (u v : Touch l) (i : ℕ) :=
  (t₀ p v i - t₀ p u i) / (v₀ p v i - v₀ p u i)
abbrev chordOff (p : Dots) (u v : Touch l) (i : ℕ) := t₀ p u i - chordSlope p u v i * v₀ p u i
abbrev projected (p : Dots) (u v f : Touch l) (i : ℕ) :=
  chordOff p u v i + chordSlope p u v i * v₀ p f i

abbrev secant (t T : ℝ) := (T+t)/(cosh T + cosh t)
abbrev coeffD (d : Row l p) (u v f : Touch l) (i : ℕ) :=
  d.A i - secant (t₀ p f i) (projected p u v f i) * S d f i / 2

/-- Implicit residual of a straight chord in the new coordinates. -/
abbrev implicitR (a b t : ℝ) := a*t + b - cosh t * rad2 a b / 2
abbrev along (a v E A B y : ℝ) := implicitR a (warp (E*y) - v) (A+B*y)

/-- Rational parametrization of the hyperbola on the chord `A+B*y`. -/
abbrev para (t : ℝ) := t/(1+cosh t)
abbrev denom (t : ℝ) := 1 - para t ^ 2
abbrev factor (a v : ℝ) := 1 + a * (v+para a) / 2
abbrev coord (A B y : ℝ) := y * denom (A+B*y) / factor A (para (A+B*y))

lemma vel (hp : Correct z p) (f : Touch l) : Tendsto (v₀ p f) z.U (𝓝 (V₀ f)) := (f.position hp).snd_nhds
lemma moving (hd : den a.s l.m = 0) : l.m ≠ 0 := by intro he;simp [den,he] at hd
lemma sep {u v : Touch l} (hd : den a.s l.m = 0) (huv : u.X ≠ v.X) : V₀ u ≠ V₀ v := by
  intro he;exact huv (mul_left_cancel₀ (moving hd) (add_right_cancel he))

lemma off_lim (hp : Correct z p) (d : Row l p) (f : Touch l) : Tendsto (b₀ d f) z.U (𝓝 (-d.v₀)) := by
  simpa only [zero_sub] using (elev_zero hp f).sub d.vert
lemma rad_lim (hp : Correct z p) (d : Row l p) (f : Touch l) : Tendsto (S d f) z.U (𝓝 (s₀ d)) :=
  (d.hor.pow 2).add ((off_lim hp d f).pow 2)
lemma sine_lim (hp : Correct z p) (d : Row l p) (f : Touch l) : Tendsto (h₀ d f) z.U (𝓝 d.a₀) := by
  have h := (d.hor.sub ((tangent_zero hp f).mul (off_lim hp d f))).div (cosh_one hp f) one_ne_zero
  rw [zero_mul,sub_zero,div_one] at h;exact h
lemma nz (d : Row l p) (hd : den a.s l.m = 0) (f : Touch l) : ∀ᶠ i in z.U, h₀ d f i ≠ 0 := by
  filter_upwards [d.sign hd f f] with i hi using left_ne_zero_of_mul (ne_of_gt hi)

lemma slope_zero (hp : Correct z p) {u v : Touch l} (huv : V₀ u ≠ V₀ v) :
    Tendsto (chordSlope p u v) z.U (𝓝 0) := by
  have h := ((tangent_zero hp v).sub (tangent_zero hp u)).div ((vel hp v).sub (vel hp u))
    (sub_ne_zero.mpr huv.symm)
  rw [sub_self,zero_div] at h;exact h
lemma intercept_zero (hp : Correct z p) {u v : Touch l} (huv : V₀ u ≠ V₀ v) :
    Tendsto (chordOff p u v) z.U (𝓝 0) := by
  simpa only [zero_mul,sub_zero] using (tangent_zero hp u).sub ((slope_zero hp huv).mul (vel hp u))
lemma proj_zero (hp : Correct z p) {u v : Touch l} (huv : V₀ u ≠ V₀ v) (f : Touch l) :
    Tendsto (projected p u v f) z.U (𝓝 0) := by
  simpa only [zero_mul,add_zero] using (intercept_zero hp huv).add ((slope_zero hp huv).mul (vel hp f))
lemma sec_zero (hp : Correct z p) {u v : Touch l} (huv : V₀ u ≠ V₀ v) (f : Touch l) :
    Tendsto (fun i => secant (t₀ p f i) (projected p u v f i)) z.U (𝓝 0) := by
  have h := proj_zero hp huv f
  have hc := (cosh_cont.tendsto _).comp h
  rw [cosh_zero] at hc
  have hl := (h.add (tangent_zero hp f)).div (hc.add (cosh_one hp f)) (by norm_num)
  rw [add_zero,zero_div] at hl;exact hl

lemma divided (d : Row l p) (u v f : Touch l) : ∀ᶠ i in z.U,
    along (d.A i) (d.V i) (gapScale z i) (chordOff p u v i) (chordSlope p u v i) (v₀ p f i) =
    (projected p u v f i - t₀ p f i) * coeffD d u v f i := by
  have hx {a b t : ℝ} (he : arcEq a b t) (T : ℝ) :
      implicitR a b T = (T-t) * (a - secant t T * rad2 a b / 2) := by
    have hh : cosh T - cosh t = (T-t) * secant t T := by
      rw [secant,← mul_div_assoc,eq_div_iff (add_pos (coshPos T) (coshPos t)).ne']
      linear_combination coshSq T - coshSq t
    unfold implicitR; unfold arcEq at he
    linear_combination he - rad2 a b / 2 * hh
  exact (d.eq f).mono fun i hi => hx hi _
end Pole
end Erdos104.Flex
