import Mathlib

/-!
# An exact sector-straddling pose of the Moser spindle

The seven sites are a translate and rotation of two unit diamonds whose far
ends are one unit apart. For each site `z`, the two unit summands of `z` lie
in opposite open sign sectors of `Im(p³)`. All estimates below are rational.
-/

namespace HNCat.Moser

noncomputable section

open Complex
open scoped Real

inductive Site
  | hub | p | q | tip | p' | q' | tip'
  deriving DecidableEq

/-- The eleven edges used by the spindle obstruction. -/
inductive Edge : Site → Site → Prop
  | hp : Edge .hub .p | hq : Edge .hub .q | pq : Edge .p .q
  | pt : Edge .p .tip | qt : Edge .q .tip
  | hp' : Edge .hub .p' | hq' : Edge .hub .q' | pq' : Edge .p' .q'
  | pt' : Edge .p' .tip' | qt' : Edge .q' .tip'
  | bridge : Edge .tip .tip'

private def xy (a b : ℚ) : ℂ := ⟨a, b⟩
private def w : ℂ := ⟨((1/2 : ℚ) : ℝ), ((1/2 : ℚ) : ℝ) * √3⟩
private def g : ℂ := ⟨((5/6 : ℚ) : ℝ), ((1/6 : ℚ) : ℝ) * √11⟩
private def offset := xy (-11/8) (1/4)
private def rot := xy (260/269) (-69/269)

private def raw : Site → ℂ
  | .hub => 0 | .p => 1 | .q => w | .tip => 1 + w
  | .p' => g | .q' => g*w | .tip' => g*(1+w)

/-- `−11/8 + I/4 + ((260−69I)/269)t`, for the seven spindle coordinates `t`. -/
def vertex (n : Site) : ℂ := offset + rot * raw n

private theorem norm_facts : normSq rot = 1 ∧ normSq w = 1 ∧ normSq g = 1 ∧
    normSq (1-w) = 1 ∧ normSq (1+w) = 3 ∧ normSq (1-g) = 1/3 := by
  have hu := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hv := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [rot, xy, w, g, normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im] <;> nlinarith only [hu, hv]

/-- All eleven edges really have length one, including the edge between tips. -/
theorem edge_dist {a b : Site} (e : Edge a b) : dist (vertex a) (vertex b) = 1 := by
  obtain ⟨hr, hw, hg, hd, hs, hk⟩ := norm_facts
  rw [dist_eq_norm, vertex, vertex, show offset + rot * raw a - (offset + rot * raw b) =
    rot * (raw a - raw b) by ring, Complex.norm_def, normSq_mul, hr, one_mul]
  suffices normSq (raw a - raw b) = 1 by simp [this]
  cases e <;> dsimp only [raw]
  · simp
  · simp [hw]
  · exact hd
  · rw [show 1 - (1+w) = -w by ring]; simpa using hw
  · rw [show w - (1+w) = -1 by ring]; simp
  · simp [hg]
  · simp [normSq_mul, hg, hw]
  · rw [show g-g*w = g*(1-w) by ring, normSq_mul, hg, hd, one_mul]
  · rw [show g-g*(1+w) = -(g*w) by ring]; simp [normSq_mul, hg, hw]
  · rw [show g*w-g*(1+w) = -g by ring]; simpa using hg
  · rw [show 1+w-g*(1+w) = (1-g)*(1+w) by ring, normSq_mul, hk, hs]; norm_num

/-! A rational midpoint and error enclosure. Only the two rational fields
are evaluated in the finite check; each operation carries its real proof. -/
private structure Est (x : ℝ) where
  mid : ℚ
  err : ℚ
  sound : |x - (mid : ℝ)| ≤ (err : ℝ)

namespace Est

private def rat (a : ℚ) : Est (a : ℝ) := ⟨a, 0, by simp⟩
private def zero : Est 0 := ⟨0, 0, by simp⟩
private def one : Est 1 := ⟨1, 0, by simp⟩
private def four : Est 4 := ⟨4, 0, by norm_num⟩

private def congr {x y : ℝ} (a : Est x) (h : x = y) : Est y :=
  ⟨a.mid, a.err, h ▸ a.sound⟩

private def add {x y : ℝ} (a : Est x) (b : Est y) : Est (x + y) :=
  ⟨a.mid + b.mid, a.err + b.err, by
    push_cast
    rw [show x + y - (a.mid + b.mid) = (x - a.mid) + (y - b.mid) by ring]
    exact (abs_add_le _ _).trans (add_le_add a.sound b.sound)⟩

private def neg {x : ℝ} (a : Est x) : Est (-x) :=
  ⟨-a.mid, a.err, by
    rw [Rat.cast_neg, show -x - -(a.mid : ℝ) = -(x - a.mid) by ring, abs_neg]
    exact a.sound⟩

private def sub {x y : ℝ} (a : Est x) (b : Est y) : Est (x - y) :=
  (a.add b.neg).congr (sub_eq_add_neg _ _).symm

private def mul {x y : ℝ} (a : Est x) (b : Est y) : Est (x*y) :=
  ⟨a.mid*b.mid, a.err*b.err + |a.mid| * b.err + a.err * |b.mid|, by
    push_cast
    have hr : 0 ≤ (a.err : ℝ) := (abs_nonneg _).trans a.sound
    calc
      |x*y - ↑a.mid * ↑b.mid| = |(x-a.mid)*(y-b.mid) + ↑a.mid*(y-b.mid) + (x-a.mid)*↑b.mid| := by congr 1; ring
      _ ≤ _ := abs_add_three _ _ _
      _ ≤ _ := by simp only [abs_mul]; gcongr <;> first | exact a.sound | exact b.sound⟩

private def sq {x : ℝ} (a : Est x) : Est (x^2) := (a.mul a).congr (pow_two x).symm
private def cube {x : ℝ} (a : Est x) : Est (x^3) := (a.sq.mul a).congr (pow_succ x 2).symm

end Est

private structure ZEst (z : ℂ) where
  r : Est z.re
  i : Est z.im

namespace ZEst

private def xy' (a b : ℚ) : ZEst (xy a b) := ⟨Est.rat a, Est.rat b⟩
private def zero : ZEst 0 := ⟨Est.zero, Est.zero⟩
private def one : ZEst 1 := ⟨Est.one, Est.zero⟩
private def add {x y : ℂ} (a : ZEst x) (b : ZEst y) : ZEst (x+y) :=
  ⟨a.r.add b.r, a.i.add b.i⟩
private def mul {x y : ℂ} (a : ZEst x) (b : ZEst y) : ZEst (x*y) :=
  ⟨(a.r.mul b.r).sub (a.i.mul b.i), (a.r.mul b.i).add (a.i.mul b.r)⟩
private def ns {x : ℂ} (a : ZEst x) : Est (normSq x) := (a.r.mul a.r).add (a.i.mul a.i)
private def im3 {x : ℂ} (a : ZEst x) : Est (x^3).im :=
  ((a.mul a).mul a).i.congr (by rw [pow_succ, pow_two])

end ZEst

private def sqrt3Est : Est (√3) := ⟨1732051/1000000, 1/1000000, by
  rw [abs_le]; push_cast
  constructor
  · have h : (1.732050 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  · have h : √3 ≤ (1.732052 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    linarith⟩

private def sqrt11Est : Est (√11) := ⟨3316625/1000000, 1/1000000, by
  rw [abs_le]; push_cast
  constructor
  · have h : (3.316624 : ℝ) ≤ √11 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  · have h : √11 ≤ (3.316626 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    linarith⟩

private def wEst : ZEst w := ⟨Est.rat (1/2), (Est.rat (1/2)).mul sqrt3Est⟩
private def gEst : ZEst g := ⟨Est.rat (5/6), (Est.rat (1/6)).mul sqrt11Est⟩
private def rawEst : (n : Site) → ZEst (raw n)
  | .hub => .zero | .p => .one | .q => wEst | .tip => ZEst.one.add wEst
  | .p' => gEst | .q' => gEst.mul wEst | .tip' => gEst.mul (ZEst.one.add wEst)
private def vertexEst (n : Site) : ZEst (vertex n) :=
  (ZEst.xy' (-11/8) (1/4)).add ((ZEst.xy' (260/269) (-69/269)).mul (rawEst n))

/-- The cleared opposite-sector inequality. -/
def margin (z : ℂ) : ℝ :=
  let s := normSq z
  (4-s)*(s-1)^2*s^3 - 4*(z^3).im^2

private def marginEst {z : ℂ} (a : ZEst z) : Est (margin z) :=
  let s := a.ns
  ((((Est.four).sub s).mul (s.sub (Est.one)).sq).mul s.cube).sub ((Est.four).mul a.im3.sq)

/-- Kernel-checked rational enclosures, including the strict `1/100` margin. -/
theorem certificate (n : Site) :
    0 < normSq (vertex n) ∧ normSq (vertex n) < 4 ∧ 1/100 < margin (vertex n) := by
  let a := (vertexEst n).ns
  let b := marginEst (vertexEst n)
  have check : 0 < a.mid - a.err ∧ a.mid + a.err < 4 ∧ 1/100 < b.mid - b.err := by
    cases n <;> decide +kernel
  obtain ⟨h₁, h₂, h₃⟩ := check
  have h₁' : (0 : ℝ) < a.mid - a.err := by exact_mod_cast h₁
  have h₂' : (a.mid : ℝ) + a.err < 4 := by exact_mod_cast h₂
  have h₃' : (1/100 : ℝ) < b.mid - b.err := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_sub] using
      (Rat.cast_lt (K := ℝ)).mpr h₃
  have ha := abs_le.mp a.sound
  have hb := abs_le.mp b.sound
  exact ⟨by linarith only [h₁', ha.1], by linarith only [h₂', ha.2], by linarith only [h₃', hb.1]⟩

local notation "γ" => circleMap 0 1

private theorem symmetric_sum (a d : ℝ) :
    γ (a-d) + γ (a+d) = γ a * (2 * (Real.cos d : ℂ)) := by
  have add_angle (x y : ℝ) : γ (x+y) = γ x * γ y := by
    simpa using (circleMap_zero_mul 1 1 x y).symm
  rw [sub_eq_add_neg, add_angle, add_angle, ← mul_add]
  congr 1
  apply Complex.ext
  · simp [circleMap_zero_re, Complex.cos_ofReal_re]; ring
  · simp [circleMap_zero_im]

private theorem sin_product (a d : ℝ) :
    Real.sin (a-d) * Real.sin (a+d) = Real.sin a ^ 2 - Real.sin d ^ 2 := by
  rw [Real.sin_sub, Real.sin_add]
  linear_combination Real.sin a ^ 2 * Real.sin_sq_add_cos_sq d -
    Real.sin d ^ 2 * Real.sin_sq_add_cos_sq a

/-- The parents have arguments `arg z ± δ`, where `cos δ = ‖z‖/2`.
The cleared margin certifies `sin²(3δ) > sin²(3 arg z)`. We order the
parents so the first sine is positive and the second is negative. -/
private theorem parents_of_margin {z : ℂ} (h₀ : 0 < normSq z) (h₄ : normSq z < 4)
    (hm : 0 < margin z) :
    ∃ a b : ℝ, γ a + γ b = z ∧ γ a ≠ γ b ∧ γ a ≠ -γ b ∧
      0 < Real.sin (3*a) ∧ Real.sin (3*b) < 0 := by
  let r := ‖z‖
  let α := z.arg
  let d := Real.arccos (r/2)
  have hr₂ : normSq z = r^2 := normSq_eq_norm_sq z
  have hr : 0 < r := by rw [hr₂] at h₀; nlinarith [show 0 ≤ r from norm_nonneg z]
  have hc : Real.cos d = r/2 := Real.cos_arccos (by linarith) (by rw [hr₂] at h₄; nlinarith)
  have hp : circleMap 0 r α = z := by simp [r, α, circleMap]
  have hi : (z^3).im = r^3 * Real.sin (3*α) := by
    calc
      _ = (circleMap 0 r α ^ 3).im := congrArg (fun x : ℂ => (x^3).im) hp.symm
      _ = _ := by simp [circleMap_zero_pow, circleMap_zero_im]
  have hd := Real.sin_sq_add_cos_sq d
  rw [hc] at hd
  have hsin : Real.sin (3*d) = Real.sin d * (r^2-1) := by
    rw [Real.sin_three_mul]
    linear_combination (-4 * Real.sin d) * hd
  have hs : 4 * Real.sin (3*d)^2 = (4-r^2)*(r^2-1)^2 := by
    rw [hsin, mul_pow]
    linear_combination (4*(r^2-1)^2) * hd
  rw [margin, hr₂, hi, ← hs] at hm
  have h : 0 < (4*r^6) * (Real.sin (3*d)^2 - Real.sin (3*α)^2) := by
    convert hm using 1; ring
  have hn : Real.sin (3*(α-d)) * Real.sin (3*(α+d)) < 0 := by
    rw [mul_sub, mul_add, sin_product]
    linarith only [(mul_pos_iff_of_pos_left (by positivity : 0 < 4*r^6)).mp h]
  have sum : γ (α-d) + γ (α+d) = z := by
    rw [symmetric_sum, hc, ← hp]
    simp [circleMap]; ring
  have diff : γ (α-d) ≠ γ (α+d) := by
    intro he
    have cub (t : ℝ) : (γ t ^ 3).im = Real.sin (3*t) := by
      simp [circleMap_zero_pow, circleMap_zero_im]
    have hsin' : Real.sin (3*(α-d)) = Real.sin (3*(α+d)) := by rw [← cub, ← cub, he]
    rw [hsin'] at hn
    exact (mul_self_nonneg _).not_gt hn
  have anti : γ (α-d) ≠ -γ (α+d) := by
    intro he
    rw [he, neg_add_cancel] at sum
    exact (normSq_pos.mp h₀) sum.symm
  rcases mul_neg_iff.mp hn with h | h
  · exact ⟨α-d, α+d, sum, diff, anti, h⟩
  · exact ⟨α+d, α-d, (add_comm _ _).trans sum, diff.symm, fun he => anti (neg_eq_iff_eq_neg.mp he.symm),
      h.2, h.1⟩

/-- Nonparallel unit parents in opposite open cubic sign sectors, in angular form. -/
theorem parents (n : Site) :
    ∃ a b : ℝ, γ a + γ b = vertex n ∧ γ a ≠ γ b ∧ γ a ≠ -γ b ∧
      0 < Real.sin (3*a) ∧ Real.sin (3*b) < 0 :=
  parents_of_margin (certificate n).1 (certificate n).2.1 (lt_trans (by norm_num) (certificate n).2.2)

/-- The same witnesses as complex unit summands, without angle notation. -/
theorem unit_parents (n : Site) : ∃ u v : ℂ,
    u + v = vertex n ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u ≠ v ∧ u ≠ -v ∧ (u^3).im * (v^3).im < 0 := by
  obtain ⟨a, b, hsum, hne, ha, hp, hm⟩ := parents n
  refine ⟨γ a, γ b, hsum, by simp, by simp, hne, ha, ?_⟩
  simpa [circleMap_zero_pow, circleMap_zero_im] using mul_neg_of_pos_of_neg hp hm

end
end HNCat.Moser
