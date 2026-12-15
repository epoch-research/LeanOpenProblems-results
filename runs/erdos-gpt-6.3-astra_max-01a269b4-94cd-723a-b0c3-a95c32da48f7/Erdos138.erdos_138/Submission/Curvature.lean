import Submission.Torus

/-!
# Local curvature of the three-coordinate map

For any dimension `D` we choose rapidly decreasing positive weights `d`. At any fixed input
`x`, an appropriate linear combination of the three coordinates is strongly convex to second
order, uniformly in `x`. In particular, three collinear points in a small cube whose images
are all within `ε` of one another must include a pair within `O(√ε)` of one another.

To see the choice of linear combination, write `e(t) = (cos t, sin t)`. At `x`, subtract from
the height the scalar product of `∑ d i * e(x i)` with the last two coordinates. Expanding
this correction gives a sum over pairs `i,j`. The diagonal terms give the desired positive
curvature. The height cancels, for `i < j`, the part of the off-diagonal curvature that could
be too large in direction `j`. All the remaining errors fit within the diagonal terms.
-/

namespace E138
open Finset Real
noncomputable section

namespace Curvature

/-! ## One-pair estimates -/

lemma cos_quadratic {u : ℝ} (hu : |u| ≤ 1) :
    u ^ 2 / 4 ≤ 1 - cos u ∧ |cos u - 1| ≤ u ^ 2 := by
  have h := abs_le.mp (Real.cos_bound hu)
  have h4 : |u| ^ 4 ≤ u ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_of_le_one (abs_nonneg _) hu (by decide)
  exact ⟨by linarith [sq_nonneg u], abs_le.mpr ⟨by linarith [sq_nonneg u],
    by linarith [sq_nonneg u]⟩⟩

lemma sin_linear {u : ℝ} (hu : |u| ≤ 1) : |sin u - u| ≤ u ^ 2 := by
  calc
    _ ≤ |sin u - (u - u ^ 3 / 6)| + |(u - u ^ 3 / 6) - u| := abs_sub_le _ _ _
    _ ≤ |u| ^ 5 / 100 + |u| ^ 3 / 6 := by
      rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_div, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 6)]
      exact add_le_add_left (Real.sin_bound hu) _
    _ ≤ u ^ 2 := by
      have h5 : |u| ^ 5 ≤ |u| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hu (by decide)
      have h3 : |u| ^ 3 ≤ |u| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hu (by decide)
      rw [← sq_abs u]
      linarith [sq_nonneg |u|]

lemma cos_linear (a : ℝ) {u : ℝ} (hu : |u| ≤ 1) :
    |cos (a + u) - cos a - (-sin a * u)| ≤ 2 * u ^ 2 := by
  rw [cos_add, show cos a * cos u - sin a * sin u - cos a - -sin a * u =
      cos a * (cos u - 1) - sin a * (sin u - u) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul (abs_cos_le_one a) (cos_quadratic hu).2
    (abs_nonneg _) zero_le_one) (mul_le_mul (abs_sin_le_one a) (sin_linear hu)
    (abs_nonneg _) zero_le_one)).trans_eq (by ring)

/-- The height term removes the free `v²` error, leaving only `u²` and `|uv|`. -/
lemma mixed (a v : ℝ) {u : ℝ} (hu : |u| ≤ 1) :
    -(2 * u ^ 2 + |u| * |v|) ≤ cos (a + u - v) - cos (a - v) - -sin a * u := by
  have h₁ := (abs_le.mp (cos_linear (a - v) hu)).1
  rw [add_sub_right_comm a u v]
  have h₂ : |(sin a - sin (a-v)) * u| ≤ |v| * |u| := by
    rw [abs_mul]
    have h := abs_sin_sub_sin_le a (a-v)
    rw [sub_sub_cancel] at h
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  linarith [(abs_le.mp h₂).1]

def energy (w u : ℝ) := w ^ 6 * u ^ 2

lemma energy_nonneg (w u : ℝ) : 0 ≤ energy w u := by unfold energy; positivity

/-- If the ratio between successive weights is at most `r²`, we gain a factor `r`
relative to the sum of the two diagonal energies. -/
lemma mixed_weight {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hba : b ≤ r * a) (u v : ℝ) :
    a ^ 2 * (b ^ 2) ^ 2 * (2 * u ^ 2 + |u| * |v|) ≤
      3 * r * (energy a u + energy b v) := by
  have hba' : b ≤ a := hba.trans (mul_le_of_le_one_left ha hr')
  have h₁ : a ^ 2 * (b ^ 2) ^ 2 * u ^ 2 ≤ r * energy a u := calc
    _ = a ^ 2 * b ^ 3 * b * u ^ 2 := by ring
    _ ≤ a ^ 2 * a ^ 3 * (r * a) * u ^ 2 := by gcongr
    _ = _ := by unfold energy; ring
  have h₂ : a ^ 2 * (b ^ 2) ^ 2 * (|u| * |v|) ≤ r * (energy a u + energy b v) := calc
    _ = a ^ 2 * b ^ 3 * b * (|u| * |v|) := by ring
    _ ≤ a ^ 2 * b ^ 3 * (r * a) * (|u| * |v|) := by gcongr
    _ = r * ((a ^ 3 * |u|) * (b ^ 3 * |v|)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hr
      have hh := two_mul_le_add_sq (a ^ 3 * |u|) (b ^ 3 * |v|)
      rw [mul_pow, mul_pow, sq_abs, sq_abs] at hh
      unfold energy
      linarith [show 0 ≤ a ^ 6 * u ^ 2 by positivity, show 0 ≤ b ^ 6 * v ^ 2 by positivity]
  linarith [mul_nonneg hr (energy_nonneg b v)]

lemma direct_weight {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hba : b ≤ r * a) (u v : ℝ) :
    b ^ 2 * (a ^ 2) ^ 2 * (2 * u ^ 2) ≤ 3 * r * (energy b v + energy a u) := by
  have hba' : b ≤ a := hba.trans (mul_le_of_le_one_left ha hr')
  calc
    _ = b * b * (a ^ 2) ^ 2 * (2 * u ^ 2) := by ring
    _ ≤ a * (r * a) * (a ^ 2) ^ 2 * (2 * u ^ 2) := by gcongr
    _ = 2 * r * energy a u := by unfold energy; ring
    _ ≤ _ := by linarith [mul_nonneg hr (energy_nonneg a u), mul_nonneg hr (energy_nonneg b v)]

/-! ## The diagonal dominates -/

variable {D : ℕ}

/-- The contribution of `(i,j)` to the linear combination of the three outputs at `y`
when the chosen point of support is `x`. -/
def pair (d x y : Fin D → ℝ) (i j : Fin D) : ℝ :=
  d i * d j ^ 2 * ((if i < j then cos (y i - y j) else 0) - cos (x i - y j))

/-- Linear term of `pair d x y i j` about `x`. -/
def tangent (d x y : Fin D → ℝ) (i j : Fin D) : ℝ :=
  d i * d j ^ 2 * (-sin (x i - x j) * (if i < j then y i - x i else y j - x j))

lemma pair_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) {w : Fin D → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i j, i < j → w j ≤ r * w i)
    (x y : Fin D → ℝ) (hy : ∀ i, |y i - x i| ≤ 1) (i j : Fin D) :
    let d := fun t => w t ^ 2
    let E := fun t => energy (w t) (y t - x t)
    (if i = j then E i / 4 else 0) - 3 * r * (E i + E j) ≤
      pair d x y i j - pair d x x i j - tangent d x y i j := by
  dsimp only [pair, tangent]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [if_pos h, if_neg h.ne]
    have he := mixed (x i - x j) (y j - x j) (hy i)
    rw [show x i - x j + (y i - x i) - (y j - x j) = y i - y j by ring,
        show x i - x j - (y j - x j) = x i - y j by ring] at he
    have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ w i ^ 2 * (w j ^ 2) ^ 2 by positivity)
    linarith only [hb, mixed_weight (hw i) (hw j) hr hr' (hw' i j h) (y i - x i) (y j - x j)]
  · simp only [if_true, lt_self_iff_false, if_false, sub_self, sin_zero, cos_zero]
    have hdiag := (cos_quadratic (u := x i - y i) (by rw [abs_sub_comm]; exact hy i)).1
    rw [sub_sq_comm] at hdiag
    have hb := mul_le_mul_of_nonneg_left hdiag (show 0 ≤ w i ^ 6 by positivity)
    have he := mul_nonneg hr (energy_nonneg (w i) (y i - x i))
    unfold energy at *
    linarith only [hb, he]
  · simp only [if_neg h.ne', if_neg h.not_gt]
    have he := (abs_le.mp (cos_linear (x i - x j)
      (u := x j - y j) (by rw [abs_sub_comm]; exact hy j))).2
    rw [show x i - x j + (x j - y j) = x i - y j by ring, sub_sq_comm] at he
    have hb := mul_le_mul_of_nonneg_left he (show 0 ≤ w i ^ 2 * (w j ^ 2) ^ 2 by positivity)
    linarith only [hb, direct_weight (hw j) (hw i) hr hr' (hw' j i h) (y j - x j) (y i - x i)]

lemma diag_sum_bound (E : Fin D → ℝ) (hE : ∀ i, 0 ≤ E i)
    {r : ℝ} (hr : 100 * r * D ≤ 1) :
    (∑ i, E i) / 8 ≤
      ∑ i, ∑ j, ((if i = j then E i / 4 else 0) - 3 * r * (E i + E j)) := by
  have hsum : 0 ≤ ∑ i, E i := sum_nonneg fun i _ => hE i
  have ha := mul_le_mul_of_nonneg_right hr hsum
  simp only [sum_sub_distrib, mul_add, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq, mem_univ, if_true, ← mul_sum, ← sum_div]
  linarith

def score (d x y : Fin D → ℝ) : ℝ := ∑ i, ∑ j, pair d x y i j

def linear (d x y : Fin D → ℝ) : ℝ := ∑ i, ∑ j, tangent d x y i j

lemma score_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hrD : 100 * r * D ≤ 1)
    {w : Fin D → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i j, i < j → w j ≤ r * w i)
    (x y : Fin D → ℝ) (hy : ∀ i, |y i - x i| ≤ 1) :
    let d := fun t => w t ^ 2
    (∑ i, energy (w i) (y i - x i)) / 8 ≤
      score d x y - score d x x - linear d x y := by
  let E := fun i => energy (w i) (y i - x i)
  refine (diag_sum_bound E (fun i => energy_nonneg ..) hrD).trans ?_
  simp only [score, linear, ← sum_sub_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => pair_bound hr hr' hw hw' x y hy i j

/-! ## Combining the output coordinates -/

/-- Unfold the score as a linear combination of the three outputs. -/
lemma score_eq (d x y : Fin D → ℝ) :
    score d x y = torusMap d y 0 - ∑ i, d i * (cos (x i) * torusMap d y 1 +
      sin (x i) * torusMap d y 2) := by
  change _ = height d y - ∑ i, d i * (cos (x i) * (∑ j, d j ^ 2 * cos (y j)) +
      sin (x i) * (∑ j, d j ^ 2 * sin (y j)))
  unfold score height
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold pair
  rw [cos_sub (x i) (y j)]
  ring

lemma score_upper (x y d : Fin D → ℝ) {ε : ℝ}
    (hε : ∀ k, |torusMap d y k - torusMap d x k| ≤ ε) :
    score d x y - score d x x ≤ (1 + 2 * ∑ i, |d i|) * ε := by
  have hterm (a b : ℝ) (ha : |a| ≤ 1) (k : Fin 3) :
      |b * (a * (torusMap d y k - torusMap d x k))| ≤ |b| * ε := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) ha).trans (hε k))
      (abs_nonneg _)
  rw [score_eq, score_eq, sub_sub_sub_comm, ← sum_sub_distrib]
  let f := fun i =>
    d i * (cos (x i) * torusMap d y 1 + sin (x i) * torusMap d y 2) -
    d i * (cos (x i) * torusMap d x 1 + sin (x i) * torusMap d x 2)
  have hu : -(2 * ∑ i, |d i|) * ε ≤ ∑ i, f i := by
    rw [mul_sum, ← sum_neg_distrib, sum_mul]
    apply sum_le_sum
    intro i _
    dsimp only [f]
    linarith only [(abs_le.mp (hterm _ (d i) (abs_cos_le_one (x i)) 1)).1,
      (abs_le.mp (hterm _ (d i) (abs_sin_le_one (x i)) 2)).1]
  change torusMap d y 0 - torusMap d x 0 - ∑ i, f i ≤ _
  linarith only [hu, (abs_le.mp (hε 0)).2]

/-- The first-order terms on opposite sides of `x` have opposite signs. -/
lemma linear_sign (d x y z : Fin D → ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hline : ∀ i, p * (y i - x i) + q * (z i - x i) = 0) :
    0 ≤ linear d x y ∨ 0 ≤ linear d x z := by
  have h : p * linear d x y + q * linear d x z = 0 := by
    simp only [linear, mul_sum, ← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    unfold tangent
    split_ifs with hij
    · linear_combination d i * d j ^ 2 * (-sin (x i - x j)) * hline i
    · linear_combination d i * d j ^ 2 * (-sin (x i - x j)) * hline j
  by_contra! hh
  exact (add_neg (mul_neg_of_pos_of_neg hp hh.1) (mul_neg_of_pos_of_neg hq hh.2)).ne h

end Curvature

/-- If `x` is between `y` and `z` in a small cube and the two images are `ε`-close
(in the sup norm) to the image of `x`, one of `y,z` is `√(Cε)`-close to `x`. -/
def Curved {D : ℕ} (d : Fin D → ℝ) (C : ℝ) : Prop :=
  ∀ (x y z : Fin D → ℝ) (p q ε : ℝ), 0 < p → 0 < q →
    (∀ i, p * (y i - x i) + q * (z i - x i) = 0) →
    (∀ i, |y i - x i| ≤ 1) → (∀ i, |z i - x i| ≤ 1) →
    (∀ k, |torusMap d y k - torusMap d x k| ≤ ε) →
    (∀ k, |torusMap d z k - torusMap d x k| ≤ ε) →
    (∀ i, (y i - x i) ^ 2 ≤ C * ε) ∨ (∀ i, (z i - x i) ^ 2 ≤ C * ε)

open Curvature

/-- Crucially, the number of output coordinates stays three as the dimension grows. -/
theorem exists_curved (D : ℕ) : ∃ (d : Fin D → ℝ) (C : ℝ), 0 < C ∧ Curved d C := by
  let r : ℝ := 1 / (100 * (D + 1 : ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by
    unfold r
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) D]
  have hrD : 100 * r * D ≤ 1 := by
    unfold r
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  let w := fun i : Fin D => r ^ i.val
  have hw : ∀ i, 0 ≤ w i := fun i => pow_nonneg hr.le _
  have hw' (i j : Fin D) (hij : i < j) : w j ≤ r * w i := by
    unfold w
    rw [← pow_succ']
    exact pow_le_pow_of_le_one hr.le hr' hij
  let d := fun i => w i ^ 2
  let C := (8 * (1 + 2 * ∑ i, |d i|)) / (r ^ D) ^ 6
  refine ⟨d, C, by unfold C; positivity, ?_⟩
  intro x y z p q ε hp hq hline hy hz hεy hεz
  have near (u : Fin D → ℝ) (hu : ∀ i, |u i - x i| ≤ 1)
      (hε : ∀ k, |torusMap d u k - torusMap d x k| ≤ ε)
      (hs : 0 ≤ linear d x u) (i : Fin D) : (u i - x i) ^ 2 ≤ C * ε := by
    have lb := score_bound hr.le hr' hrD hw hw' x u hu
    change _ ≤ score d x u - score d x x - linear d x u at lb
    have ub := score_upper x u d hε
    have he : (r ^ D) ^ 6 * (u i - x i) ^ 2 ≤ ∑ j, energy (w j) (u j - x j) := calc
      _ ≤ energy (w i) (u i - x i) := by
        unfold energy
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (pow_le_pow_of_le_one hr.le hr' i.isLt.le) _) (sq_nonneg _)
      _ ≤ _ := single_le_sum (f := fun j => energy (w j) (u j - x j))
        (fun _ _ => energy_nonneg ..) (mem_univ i)
    unfold C
    rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
    linarith only [he, hs, ub, lb]
  exact (linear_sign d x y z hp hq hline).imp (near y hy hεy) (near z hz hεz)

end
end E138
