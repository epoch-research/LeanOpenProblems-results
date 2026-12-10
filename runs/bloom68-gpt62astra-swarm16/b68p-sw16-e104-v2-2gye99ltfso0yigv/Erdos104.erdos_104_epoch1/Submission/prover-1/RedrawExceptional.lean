import Mathlib
import Submission.CoarseLayout
noncomputable section
namespace Erdos104.RedrawExceptional
open CircleRadChart MvPolynomial
def imSq (b' : CP) : ℝ := b'.1.im ^ 2 + b'.2.im ^ 2
theorem quad_inc_sub_eq_one_iff (p b : RP) :
    quad (inc p - inc b) = 1 ↔ (p.1 - b.1) ^ 2 + (p.2 - b.2) ^ 2 = 1 := by
  change ((p.1 : ℂ) - b.1) ^ 2 + ((p.2 : ℂ) - b.2) ^ 2 = 1 ↔ _
  norm_cast
theorem real_circle_of_unit {p : RP} {b' : CP} (h : quad (inc p - b') = 1) :
    (p.1 - b'.1.re) ^ 2 + (p.2 - b'.2.re) ^ 2 = 1 + imSq b' := by
  have hr := congrArg Complex.re h
  simp only [quad, inc, Prod.fst_sub, Prod.snd_sub, sq, Complex.add_re, Complex.mul_re,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub,
    Complex.one_re] at hr
  unfold imSq
  linear_combination hr
private def pinForm {R : Type*} [CommRing R] (vx vy wx wy k : R) : R :=
  let s := vx ^ 2 + vy ^ 2
  let t := wx ^ 2 + wy ^ 2 - k
  (s * wx + t * vx) ^ 2 + (s * wy + t * vy) ^ 2 - 4 * (vx * wy - vy * wx) ^ 2
private theorem pinForm_zero {ux uy vx vy wx wy k : ℝ}
    (ha : ux ^ 2 + uy ^ 2 = 1)
    (hb : (ux + vx) ^ 2 + (uy + vy) ^ 2 = 1)
    (hc : (wx - ux) ^ 2 + (wy - uy) ^ 2 = 1 + k) : pinForm vx vy wx wy k = 0 := by
  have hs : vx ^ 2 + vy ^ 2 = -2 * (ux * vx + uy * vy) := by linear_combination hb - ha
  have ht : wx ^ 2 + wy ^ 2 - k = 2 * (ux * wx + uy * wy) := by linear_combination hc - ha
  unfold pinForm
  rw [hs, ht]
  linear_combination 4 * (vx * wy - vy * wx) ^ 2 * ha
private abbrev Poly := MvPolynomial (Fin 2) ℝ
private def coord (i : Fin 2) (c : ℝ) : Poly := X i - C c
def antipodalPoly (b : RP) (b' : CP) : MvPolynomial (Fin 2) ℝ :=
  pinForm (coord 0 b.1) (coord 1 b.2) (coord 0 b'.1.re) (coord 1 b'.2.re) (C (imSq b'))
private theorem map_pinForm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (vx vy wx wy k : R) :
    f (pinForm vx vy wx wy k) = pinForm (f vx) (f vy) (f wx) (f wy) (f k) := by
  simp [pinForm, _root_.map_ofNat]
private theorem eval_antipodalPoly (b : RP) (b' : CP) (a : RP) :
    eval (Coarse.vec a) (antipodalPoly b b') =
      pinForm (a.1 - b.1) (a.2 - b.2) (a.1 - b'.1.re) (a.2 - b'.2.re) (imSq b') := by
  simp [antipodalPoly, map_pinForm, coord, Coarse.vec]
private theorem coord_degree (i : Fin 2) (z : ℝ) : (coord i z).totalDegree ≤ 1 :=
  (totalDegree_sub_C_le ..).trans_eq (totalDegree_X _)
private theorem prod_degree {p q : Poly} {m n : ℕ} (hp : p.totalDegree ≤ m)
    (hq : q.totalDegree ≤ n) : (p * q).totalDegree ≤ m + n :=
  (totalDegree_mul ..).trans (Nat.add_le_add hp hq)
private theorem sum_sq_degree {p q : Poly} {d : ℕ} (hp : p.totalDegree ≤ d)
    (hq : q.totalDegree ≤ d) : (p ^ 2 + q ^ 2).totalDegree ≤ 2 * d :=
  (totalDegree_add ..).trans (max_le ((totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 hp))
    ((totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 hq)))
private theorem pinForm_degree {x y z w : Poly} (k : ℝ)
    (hx : x.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1)
    (hz : z.totalDegree ≤ 1) (hw : w.totalDegree ≤ 1) :
    (pinForm x y z w (C k)).totalDegree ≤ 6 := by
  have hs : (x ^ 2 + y ^ 2).totalDegree ≤ 2 := sum_sq_degree hx hy
  have ht : (z ^ 2 + w ^ 2 - C k).totalDegree ≤ 2 :=
    (totalDegree_sub_C_le ..).trans (sum_sq_degree hz hw)
  have hdet : (x * w - y * z).totalDegree ≤ 2 :=
    (totalDegree_sub ..).trans (max_le (prod_degree hx hw) (prod_degree hy hz))
  have hfour : (4 : Poly).totalDegree ≤ 0 := (totalDegree_C (4 : ℝ)).le
  refine (totalDegree_sub ..).trans (max_le (sum_sq_degree (d := 3) ?_ ?_) ?_)
  · exact (totalDegree_add ..).trans (max_le (prod_degree hs hz) (prod_degree ht hx))
  · exact (totalDegree_add ..).trans (max_le (prod_degree hs hw) (prod_degree ht hy))
  · exact (prod_degree hfour ((totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 hdet))).trans
      (by decide : 0 + 2 * 2 ≤ 6)
theorem antipodalPoly_totalDegree_le (b : RP) (b' : CP) : (antipodalPoly b b').totalDegree ≤ 6 :=
  pinForm_degree _ (coord_degree ..) (coord_degree ..) (coord_degree ..) (coord_degree ..)
theorem antipodalPoly_axis_coeff (b : RP) (b' : CP) :
    ((antipodalPoly b b').eval₂ Polynomial.C ![Polynomial.X, 0]).coeff 6 = 4 := by
  change ((eval₂Hom Polynomial.C ![Polynomial.X, 0]) (antipodalPoly b b')).coeff 6 = 4
  rw [antipodalPoly, map_pinForm]
  simp only [coord, map_sub, eval₂Hom_X', eval₂Hom_C, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_sub, pinForm]
  compute_degree!
theorem antipodalPoly_ne_zero (b : RP) (b' : CP) : antipodalPoly b b' ≠ 0 := by
  intro h
  have hc := antipodalPoly_axis_coeff b b'
  simp [h] at hc
theorem antipodal_eval_zero {b a q : RP} {b' q' : CP}
    (ha : quad (inc q - inc a) = 1) (hb : quad (inc q - inc b) = 1)
    (hb' : quad (q' - b') = 1) (hanti : q' = inc a + (inc a - inc q)) :
    eval (Coarse.vec a) (antipodalPoly b b') = 0 := by
  have hr : inc (a + (a - q)) = inc a + (inc a - inc q) := by
    apply Prod.ext <;> simp [inc]
  rw [hanti, ← hr] at hb'
  have hc := real_circle_of_unit hb'
  have h₁ := (quad_inc_sub_eq_one_iff q a).mp ha
  have h₂ := (quad_inc_sub_eq_one_iff q b).mp hb
  rw [eval_antipodalPoly]
  apply pinForm_zero h₁
  · linear_combination h₂
  · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hc
    linear_combination hc
private def plus (p : CP) : ℂ := p.1 + p.2 * Complex.I
private def minus (p : CP) : ℂ := p.1 - p.2 * Complex.I
private theorem split_bar (p b : CP) :
    (plus p - plus b) * (minus p - minus b) = quad (p - b) := by
  unfold plus minus quad
  simp only [Prod.fst_sub, Prod.snd_sub]
  calc _ = (p.1 - b.1) ^ 2 - (p.2 - b.2) ^ 2 * Complex.I ^ 2 := by ring
       _ = _ := by rw [Complex.I_sq]; ring
private theorem split_ext {p q : CP} (hp : plus p = plus q) (hm : minus p = minus q) : p = q := by
  unfold plus at hp
  unfold minus at hm
  apply Prod.ext
  · linear_combination (hp + hm) / 2
  · have h : (p.2 - q.2) * Complex.I = 0 := by linear_combination (hp - hm) / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right Complex.I_ne_zero)
private theorem eq_of_plus_eq {p q b : CP} (hp : quad (p - b) = 1) (hq : quad (q - b) = 1)
    (h : plus p = plus q) : p = q := by
  have h₁ := (split_bar p b).trans hp
  have h₂ := (split_bar q b).trans hq
  rw [← h] at h₂
  exact split_ext h (sub_left_inj.mp (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h₁)
    (h₁.trans h₂.symm)))
private theorem sum_two_roots {U V x z : ℂ} (hV : V ≠ 0) (hne : x ≠ z)
    (hx : V * x ^ 2 - U * V * x + U = 0) (hz : V * z ^ 2 - U * V * z + U = 0) :
    x + z = U := by
  have h : (V * (x - z)) * (x + z - U) = 0 := by linear_combination hx - hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero hV (sub_ne_zero.mpr hne)))
theorem common_unit_at_most_two {E : Type*} (S : Finset E) (p : E → CP) {b c : CP}
    (hmoved : c ≠ b) (hp : Set.InjOn p (S : Set E))
    (hb : ∀ e ∈ S, quad (p e - b) = 1) (hc : ∀ e ∈ S, quad (p e - c) = 1) : S.card ≤ 2 := by
  let U := plus c - plus b
  let V := minus c - minus b
  let x (e : E) := plus (p e) - plus b
  let y (e : E) := minus (p e) - minus b
  have root (e : E) (he : e ∈ S) : V * x e ^ 2 - U * V * x e + U = 0 := by
    have h₁ : x e * y e = 1 := (split_bar (p e) b).trans (hb e he)
    have h₂ : (x e - U) * (y e - V) = 1 := by
      simpa only [x, y, U, V, sub_sub_sub_cancel_right] using (split_bar (p e) c).trans (hc e he)
    linear_combination (x e - U) * h₁ - x e * h₂
  have distinct {i j : E} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) : x i ≠ x j :=
    fun h ↦ hne (hp hi hj (eq_of_plus_eq (hb i hi) (hb j hj) (sub_left_inj.mp h)))
  by_contra! hcard
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp hcard
  have hV : V ≠ 0 := by
    intro hv
    have hu : U = 0 := by simpa only [hv, zero_mul, mul_zero, sub_zero, zero_add] using root i hi
    exact hmoved (split_ext (sub_eq_zero.mp hu) (sub_eq_zero.mp hv))
  have h₁ := sum_two_roots hV (distinct hi hj hij) (root i hi) (root j hj)
  have h₂ := sum_two_roots hV (distinct hi hk hik) (root i hi) (root k hk)
  exact distinct hj hk hjk (add_left_cancel (h₁.trans h₂.symm))
theorem inc_injective : Function.Injective inc := by
  intro p q h
  exact Prod.ext (Complex.ofReal_injective (congrArg Prod.fst h))
    (Complex.ofReal_injective (congrArg Prod.snd h))
theorem eq_center_at_most_two {E : Type*} (S : Finset E) (q : E → RP) {b : RP} {b' : CP}
    (hmoved : b' ≠ inc b) (hq : Set.InjOn q (S : Set E))
    (hb : ∀ e ∈ S, quad (inc (q e) - inc b) = 1)
    (hb' : ∀ e ∈ S, quad (inc (q e) - b') = 1) : S.card ≤ 2 :=
  common_unit_at_most_two S (fun e ↦ inc (q e)) hmoved
    (fun _ hi _ hj h ↦ hq hi hj (inc_injective h)) hb hb'
end Erdos104.RedrawExceptional
