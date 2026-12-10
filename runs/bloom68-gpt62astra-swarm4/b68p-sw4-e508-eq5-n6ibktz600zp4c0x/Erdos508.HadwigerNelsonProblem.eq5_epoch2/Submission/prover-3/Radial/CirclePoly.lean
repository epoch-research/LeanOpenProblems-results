import Submission.Radial.Defs
import Submission.Radial.Cube
import Submission.Radial.PolyReal

/-!
# Circle polynomials and the exceptional Boolean mask

For a move `b → c`, the signed change is **target minus source**. Thus `false → true`
is positive and the mask in row/column notation is `Cube.Exceptional c b`.

* `q b c : ℤ[X]` is the squared norm defect in the parameter `1 - re z`. Its
  zero locus **as a polynomial** is exactly the mask (`q_eq_zero_iff`).
* `p b c` is the embedded polynomial `q(t²)`. `norm_evalW_sub_one_of_unit` evaluates
  it at *every* unit pair with real part `1-t²`, and `norm_evalW_sub_one` on the
  explicit infinitesimal arc `r` constructed with `Germ.map Real.sqrt`.
* `ps b c s` is `s + (1+s)p`. `p_admissible`, `ps_admissible`, `p_regular`, and
  `ps_regular` give the inputs to `Radial.polynomial_killing_eq_linear` directly.

The universal quadratic generator satisfies `ω² = 2Xω - 1`. Its norm specializes
both to the squared circle norm and to the split product `W(Z)W(Z⁻¹)` over the
fraction field of `ℤ[Z]`. The latter gives `W * W.reverse = X ^ W.natDegree` for
an identically zero defect. Comparison of degrees makes `W.reverse` constant,
and `W(1) = 1` forces that constant to be one.
-/
noncomputable section
namespace Radial.CirclePoly
open Polynomial

/-! ## The universal integer norm polynomial -/
section Norm

private abbrev Universal := QuadraticAlgebra ℤ[X] (-1) (2 * X)

/-- The squared norm as a polynomial in the real coordinate on the unit circle. -/
def circleNorm (w : ℤ[X]) : ℤ[X] :=
  (w.eval₂ (Int.castRingHom Universal) QuadraticAlgebra.omega).norm

/-- Squared norm minus one as a polynomial in `1 - re z`. -/
def defect (w : ℤ[X]) : ℤ[X] := (circleNorm w).comp (1 - X) - 1

/-- Specialization at a root of the defining quadratic, changing coefficients by `f`. -/
private def atRoot {R S : Type*} [CommRing R] [CommRing S] {a b : R}
    (f : R →+* S) (z : S) (hz : z * z = f a + f b * z) :
    QuadraticAlgebra R a b →+* S where
  toFun v := f v.re + f v.im * z
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' v w := by simp; ring
  map_mul' v w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul]
    linear_combination -f v.im * f w.im * hz

/-- Product formula valid for *any* two roots with product one and sum `2*x`,
including split roots in a field of rational functions. -/
theorem eval₂_circleNorm {S : Type*} [CommRing S] (w : ℤ[X]) (x z z' : S)
    (hprod : z * z' = 1) (hsum : z + z' = 2 * x) :
    (circleNorm w).eval₂ (Int.castRingHom S) x =
      w.eval₂ (Int.castRingHom S) z * w.eval₂ (Int.castRingHom S) z' := by
  let f := eval₂RingHom (Int.castRingHom S) x
  let v := w.eval₂ (Int.castRingHom Universal) (QuadraticAlgebra.omega : Universal)
  have hf : f (2 * X) = 2 * x := by simp [f]
  have at_root (u : S) (hu : u * u = f (-1) + f (2*X) * u) :
      w.eval₂ (Int.castRingHom S) u = f v.re + f v.im * u := by
    let g := atRoot f u hu
    change w.eval₂ _ u = g v
    rw [show g v = w.eval₂ (g.comp (Int.castRingHom Universal)) (g QuadraticAlgebra.omega) from
      hom_eval₂ _ _ _ _, show g.comp (Int.castRingHom Universal) = Int.castRingHom S from
      Subsingleton.elim _ _]
    congr 1
    simp [g, atRoot]
  have hz : z * z = f (-1) + f (2*X) * z := by
    rw [hf, ← hsum]; simp; linear_combination -hprod
  have hz' : z' * z' = f (-1) + f (2*X) * z' := by
    rw [hf, ← hsum]; simp; linear_combination -hprod
  rw [at_root z hz, at_root z' hz']
  change f v.norm = _
  rw [QuadraticAlgebra.norm_def]
  simp only [map_sub, map_add, map_mul, hf, map_neg, map_one]
  linear_combination -f v.im * f v.im * hprod - f v.re * f v.im * hsum

/-- Product formula in the parameter of `defect`. -/
theorem eval₂_defect {S : Type*} [CommRing S] (w : ℤ[X]) (u z z' : S)
    (hprod : z * z' = 1) (hsum : z + z' = 2 * (1-u)) :
    (defect w).eval₂ (Int.castRingHom S) u =
      w.eval₂ (Int.castRingHom S) z * w.eval₂ (Int.castRingHom S) z' - 1 := by
  simp only [defect, eval₂_sub, eval₂_one, eval₂_comp, eval₂_X]
  rw [eval₂_circleNorm w _ z z' hprod hsum]

@[simp] theorem defect_eval_zero (w : ℤ[X]) (hw : w.eval 1 = 1) : (defect w).eval 0 = 0 := by
  have h := eval₂_defect w (0 : ℤ) 1 1 (by norm_num) (by norm_num)
  simpa [eval₂_at_zero, eval₂_at_one, coeff_zero_eq_eval_zero, hw] using h

/-- Reciprocal-root specialization converts constant circle norm into an ordinary
polynomial identity. No assumptions about the roots of the given `w` are needed. -/
private theorem mul_reverse_of_defect_zero (w : ℤ[X]) (hw : defect w = 0) :
    w * w.reverse = X ^ w.natDegree := by
  let K := FractionRing ℤ[X]
  let f := algebraMap ℤ[X] K
  let z := f X
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hz : z ≠ 0 := fun he => X_ne_zero (hf (he.trans f.map_zero.symm))
  let i := Int.castRingHom K
  have ev (p : ℤ[X]) : f p = p.eval₂ i z := by
    simpa only [eval₂_C_X, show f.comp C = i from Subsingleton.elim _ _] using
      hom_eval₂ p C f X
  have hh := eval₂_defect w (1 - (z + z⁻¹)/2) z z⁻¹ (mul_inv_cancel₀ hz) (by ring)
  rw [hw, eval₂_zero, eq_comm, sub_eq_zero] at hh
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have hr := eval₂_reverse_mul_pow i z⁻¹ w
  rw [invOf_eq_inv, inv_inv, inv_pow, ← div_eq_mul_inv,
    div_eq_iff (pow_ne_zero _ hz)] at hr
  apply hf
  rw [map_mul, map_pow, ev w, ev w.reverse, hr, ← mul_assoc, hh, one_mul]

/-- For a polynomial normalized at 1, the only profiles identically zero are
pure powers (including `X^0`). -/
theorem defect_eq_zero_iff (w : ℤ[X]) (hw : w.eval 1 = 1) :
    defect w = 0 ↔ ∃ n : ℕ, w = X ^ n := by
  constructor
  · intro h
    have he := mul_reverse_of_defect_zero w h
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw
    have hd := congrArg natDegree he
    rw [natDegree_mul hw0 (mt reverse_eq_zero.mp hw0), natDegree_X_pow] at hd
    have hc : w.reverse = C (w.reverse.coeff 0) :=
      eq_C_of_natDegree_le_zero (by omega)
    rw [hc] at he
    have h1 := congrArg (eval 1) he
    simp [hw] at h1
    exact ⟨_, by simpa [h1] using he⟩
  · rintro ⟨n, rfl⟩
    have hω : QuadraticAlgebra.norm (QuadraticAlgebra.omega : Universal) = 1 := by
      simp [QuadraticAlgebra.norm_def]
    simp [defect, circleNorm, hω]

end Norm

/-! ## Orientation and the Boolean mask -/
section Mask

variable {m : ℕ} (b c : Fin m → Bool)

/-- Signed coordinate change of the move `b → c`. -/
abbrev h (j : Fin m) : ℤ := Cube.coordDiff c b j

/-- The oriented polynomial `1 - ∑ hⱼ(1-Z^(j+1))`. -/
def W : ℤ[X] := 1 - ∑ j, C (h b c j) * (1 - X ^ (j.val + 1))

@[simp] theorem W_eval_one : (W b c).eval 1 = 1 := by simp [W, eval_finsetSum]

@[simp] theorem W_coeff_succ (i : Fin m) : (W b c).coeff (i.val + 1) = h b c i := by
  classical
  simp only [W, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_one, Nat.succ_ne_zero,
    if_false, coeff_X_pow, Nat.add_right_cancel_iff, Fin.val_inj, zero_sub]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · simp

/-- The Boolean polynomial is a pure power exactly on the exceptional mask. -/
theorem W_pow_iff : (∃ n : ℕ, W b c = X ^ n) ↔ Cube.Exceptional c b := by
  classical
  rw [Cube.exceptional_iff_coordDiff]
  change _ ↔ h b c = 0 ∨ ∃ i, h b c = Pi.single i 1
  constructor
  · rintro ⟨n, hn⟩
    have hc (j : Fin m) : h b c j = if j.val + 1 = n then 1 else 0 := by
      rw [← W_coeff_succ, hn, coeff_X_pow]
    by_cases hex : ∃ i : Fin m, i.val + 1 = n
    · obtain ⟨i, rfl⟩ := hex
      right; refine ⟨i, funext fun j => ?_⟩
      by_cases hij : j = i
      · subst j; simp [hc]
      · simp [hc, Fin.val_inj, hij]
    · left; funext j
      change h b c j = 0
      simpa only [if_neg (fun hj => hex ⟨j, hj⟩)] using hc j
  · rintro (hz | ⟨i, hi⟩)
    · have hz' (j : Fin m) : h b c j = 0 := congrFun hz j
      exact ⟨0, by simp [W, hz']⟩
    · refine ⟨i.val+1, ?_⟩
      rw [W, Finset.sum_eq_single i]
      · simp [show h b c i = 1 by simpa using congrFun hi i]
      · intro j _ hj; simp [show h b c j = 0 by simpa [Pi.single_eq_of_ne hj] using congrFun hi j]
      · simp

end Mask

/-! ## Substitution of the squared parameter -/
section Profile

variable {m : ℕ} (b c : Fin m → Bool)

/-- The integer polynomial in the squared parameter. -/
def q : ℤ[X] := defect (W b c)

@[simp] theorem q_eval_zero : (q b c).eval 0 = 0 := defect_eval_zero _ (W_eval_one b c)

theorem q_eq_zero_iff_pow : q b c = 0 ↔ ∃ n : ℕ, W b c = X ^ n :=
  defect_eq_zero_iff _ (W_eval_one b c)

theorem q_eq_zero_iff : q b c = 0 ↔ Cube.Exceptional c b :=
  (q_eq_zero_iff_pow b c).trans (W_pow_iff b c)

/-- The mask in move notation rather than cube row/column notation. -/
theorem q_eq_zero_iff_change : q b c = 0 ↔ b = c ∨ ∃ i, h b c = Pi.single i 1 := by
  rw [q_eq_zero_iff, Cube.exceptional_iff_coordDiff, Cube.coordDiff_eq_zero_iff, eq_comm (a := c)]

/-- The real polynomial in `t`, before embedding its coefficients in the hyperreals. -/
def realP : ℝ[X] := ((q b c).comp (X^2)).map (Int.castRingHom ℝ)

/-- The squared radius defect `|W(r(t))|² - 1` as a polynomial in `t`. -/
def p : Polynomial ℝ* := (realP b c).map Poly.realCoe

@[simp] theorem realP_eval_zero : (realP b c).eval 0 = 0 := by
  simp [realP, eval_comp]

@[simp] theorem p_eval_zero : (p b c).eval 0 = 0 := by simp [p]

/-- Evaluation commutes with both coefficient embeddings and with the substitution `X²`. -/
theorem p_eval (t : ℝ*) : (p b c).eval t = (q b c).eval₂ (Int.castRingHom ℝ*) (t^2) := by
  rw [p, realP, map_map, eval_map, eval₂_comp, eval₂_X_pow]
  congr 1

theorem realP_eq_zero_iff : realP b c = 0 ↔ Cube.Exceptional c b := by
  rw [realP, Polynomial.map_eq_zero_iff (Int.cast_injective (α := ℝ)), comp_eq_zero_iff]
  simpa using q_eq_zero_iff b c

theorem p_eq_zero_iff : p b c = 0 ↔ Cube.Exceptional c b := by
  rw [p, Polynomial.map_eq_zero_iff Poly.realCoe.injective, realP_eq_zero_iff]

theorem q_natDegree_pos (hne : ¬ Cube.Exceptional c b) : 0 < (q b c).natDegree := by
  by_contra! hz
  apply hne
  apply (q_eq_zero_iff b c).mp
  rw [eq_C_of_natDegree_le_zero hz, coeff_zero_eq_eval_zero, q_eval_zero, C_0]

theorem p_natDegree : (p b c).natDegree = (q b c).natDegree * 2 := by
  rw [p, natDegree_map, realP, natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)),
    natDegree_comp, natDegree_X_pow]

/-- Exact real leading coefficient before embedding (also valid on the mask). -/
theorem p_leadingCoeff : (p b c).leadingCoeff = ((realP b c).leadingCoeff : ℝ*) :=
  leadingCoeff_map _

theorem p_leadingCoeff_real (hne : ¬ Cube.Exceptional c b) :
    ∃ a : ℝ, a ≠ 0 ∧ (p b c).leadingCoeff = (a : ℝ*) :=
  ⟨_, leadingCoeff_ne_zero.mpr (mt (realP_eq_zero_iff b c).mp hne), p_leadingCoeff b c⟩

theorem p_admissible : Admissible (p b c) := Poly.admissible_real _ (realP_eval_zero b c)

/-- Off the mask the unshifted profile meets the two regularity hypotheses of
`Radial.polynomial_killing_eq_linear`. -/
theorem p_regular (hne : ¬ Cube.Exceptional c b) :
    0 < (p b c).natDegree ∧ ∀ z : I, ∃ w : I, (p b c).leadingCoeff * (w : ℝ*) = (z : ℝ*) := by
  refine ⟨?_, Poly.leading_image_real _ (mt (realP_eq_zero_iff b c).mp hne)⟩
  rw [p_natDegree]; exact Nat.mul_pos (q_natDegree_pos b c hne) (by decide)

end Profile

/-! ## Evaluation at unit pairs -/
section Unit

/-- Pairs with the usual complex multiplication, over an arbitrary commutative ring. -/
abbrev Pair (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) 0
abbrev Plane := Pair ℝ*

theorem norm_eq_squares {R : Type*} [CommRing R] (z : Pair R) :
    z.norm = z.re ^ 2 + z.im ^ 2 := by simp [QuadraticAlgebra.norm_def, sq]

/-- Universal specialization to a unit pair. The sign of the imaginary coordinate
is immaterial; no order, square root, or field is needed. -/
theorem norm_eval₂_sub_one {R : Type*} [CommRing R] (w : ℤ[X]) (z : Pair R) (hz : z.norm = 1) :
    (w.eval₂ (Int.castRingHom (Pair R)) z).norm - 1 =
      (defect w).eval₂ (Int.castRingHom R) (1 - z.re) := by
  let a := algebraMap R (Pair R)
  let i := Int.castRingHom (Pair R)
  have hz' : z * star z = 1 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hz, map_one]
  have hs : z + star z = 2 * (1 - a (1 - z.re)) := by
    ext <;> simp [a, two_mul]
  have he : star (w.eval₂ i z) = w.eval₂ i (star z) := by
    simpa only [starRingEnd_apply, show (starRingEnd (Pair R)).comp i = i from Subsingleton.elim _ _]
      using hom_eval₂ w i (starRingEnd (Pair R)) z
  apply QuadraticAlgebra.algebraMap_injective (a := -1) (b := 0)
  change a (_ - 1) = a _
  rw [map_sub, map_one, QuadraticAlgebra.algebraMap_norm_eq_mul_star, he,
    hom_eval₂, show a.comp (Int.castRingHom R) = i from Subsingleton.elim _ _]
  exact (eval₂_defect w _ _ _ hz' hs).symm

/-- Hyperreal square root, applied to representatives as the real square root. -/
def hsqrt (u : ℝ*) : ℝ* := Filter.Germ.map Real.sqrt u

theorem hsqrt_nonneg (u : ℝ*) : 0 ≤ hsqrt u := by
  obtain ⟨f, rfl⟩ := Hyperreal.ofSeq_surjective u
  apply (Hyperreal.ofSeq_le_ofSeq (f := fun _ => 0) (g := fun n => Real.sqrt (f n))).mpr
  exact Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _

theorem sq_hsqrt {u : ℝ*} (hu : 0 ≤ u) : hsqrt u ^ 2 = u := by
  obtain ⟨f, rfl⟩ := Hyperreal.ofSeq_surjective u
  rw [sq]
  change Hyperreal.ofSeq (fun n => Real.sqrt (f n) * Real.sqrt (f n)) = Hyperreal.ofSeq f
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [Hyperreal.ofSeq_le_ofSeq.mp (show Hyperreal.ofSeq (fun _ => 0) ≤ _ from hu)] with n hn
  exact Real.mul_self_sqrt hn

/-- The upper unit point with real part `1-t²`. -/
def r (t : I) : Plane :=
  let x := 1 - (t : ℝ*)^2
  ⟨x, hsqrt (1-x^2)⟩

@[simp] theorem r_re (t : I) : (r t).re = 1 - (t : ℝ*)^2 := rfl
@[simp] theorem r_im (t : I) : (r t).im = hsqrt (1 - (1 - (t : ℝ*)^2)^2) := rfl

theorem r_im_nonneg (t : I) : 0 ≤ (r t).im := hsqrt_nonneg _

@[simp] theorem r_norm (t : I) : (r t).norm = 1 := by
  have ht : |(t : ℝ*)| < 1 := t.property 1 one_pos
  have ht2 := (sq_lt_one_iff_abs_lt_one _).mpr ht
  have hrad : 0 ≤ 1 - (1 - (t : ℝ*)^2)^2 := by
    apply sub_nonneg.mpr
    apply (sq_le_one_iff₀ (sub_nonneg.mpr ht2.le)).mpr
    linarith [sq_nonneg (t : ℝ*)]
  rw [norm_eq_squares, r_re, r_im, sq_hsqrt hrad]; ring

variable {m : ℕ} (b c : Fin m → Bool)

/-- Evaluation of the oriented Boolean polynomial in the hyperreal plane. -/
def evalW (z : Plane) : Plane := (W b c).eval₂ (Int.castRingHom Plane) z

theorem evalW_eq (z : Plane) : evalW b c z = 1 - ∑ j, (h b c j : Plane) * (1 - z^(j.val+1)) := by
  simp only [evalW, W, eval₂_sub, eval₂_one, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  rfl

/-- Per-vertex displacement; `evalW` is an affine difference of two such points. -/
def vertexPoint (z : Plane) : Plane := ∑ j, ((b j).toNat : Plane) * (1 - z^(j.val+1))

theorem evalW_eq_vertices (z : Plane) : evalW b c z = 1 + vertexPoint b z - vertexPoint c z := by
  simp only [evalW_eq, h, Cube.coordDiff, Int.cast_sub, Int.cast_natCast, sub_mul,
    Finset.sum_sub_distrib, vertexPoint]
  abel

/-- For **every** hyperreal parameter and unit point with the specified real coordinate. -/
theorem norm_evalW_sub_one_of_unit (z : Plane) (t : ℝ*) (hz : z.norm = 1) (hx : z.re = 1 - t^2) :
    (evalW b c z).norm - 1 = (p b c).eval t := by
  rw [evalW, norm_eval₂_sub_one _ _ hz, p_eval, hx, sub_sub_cancel]
  rfl

/-- Squared norm minus one on the actual infinitesimal arc. -/
theorem norm_evalW_sub_one (t : I) : (evalW b c (r t)).norm - 1 = (p b c).eval (t : ℝ*) :=
  norm_evalW_sub_one_of_unit b c _ _ (r_norm t) (r_re t)

theorem norm_evalW_sub_one_eq_q (t : I) : (evalW b c (r t)).norm - 1 =
    (q b c).eval₂ (Int.castRingHom ℝ*) ((t : ℝ*)^2) :=
  (norm_evalW_sub_one b c t).trans (p_eval b c _)

end Unit

/-! ## Admissibility and the shifted leading coefficient -/
section Shift

private theorem one_add_bounds (s : I) : (1 : ℝ*) / 2 < 1 + (s : ℝ*) ∧ 1 + (s : ℝ*) < 2 := by
  have hs : |(s : ℝ*)| < (1 : ℝ*)/2 := s.property (1/2) (by norm_num)
  obtain ⟨hn, hp⟩ := abs_lt.mp hs
  constructor <;> linarith

theorem one_add_pos (s : I) : 0 < 1 + (s : ℝ*) := lt_trans (by norm_num) (one_add_bounds s).1

private theorem abs_one_add_le (s : I) : |1 + (s : ℝ*)| ≤ 2 := by
  rw [abs_of_pos (one_add_pos s)]; exact (one_add_bounds s).2.le

/-- Multiplication by a finitely bounded hyperreal preserves infinitesimals. -/
private theorem tiny_mul_bounded {a v : ℝ*} (hv : Tiny v) {B : ℝ} (hB : 0 < B)
    (ha : |a| ≤ (B : ℝ*)) : Tiny (a * v) := by
  intro e he
  rw [abs_mul]
  calc
    |a| * |v| ≤ (B : ℝ*) * |v| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
    _ < (B : ℝ*) * ((e/B : ℝ) : ℝ*) :=
      mul_lt_mul_of_pos_left (hv _ (div_pos he hB)) (Hyperreal.coe_pos.mpr hB)
    _ = (e : ℝ*) := by rw [← Hyperreal.coe_mul, Hyperreal.coe_eq_coe]; field_simp

private theorem tiny_div_one_add {v : ℝ*} (hv : Tiny v) (s : I) : Tiny (v / (1 + (s : ℝ*))) := by
  rw [div_eq_inv_mul]
  apply tiny_mul_bounded hv (B := 2) (by norm_num)
  rw [abs_of_pos (inv_pos.mpr (one_add_pos s)), ← one_div, div_le_iff₀ (one_add_pos s)]
  have hs := (one_add_bounds s).1
  change 1 ≤ 2 * (1 + (s : ℝ*)); linarith

variable {m : ℕ} (b c : Fin m → Bool)

/-- The radius defect after scaling squared radii by `1+s`. -/
def ps (s : I) : Polynomial ℝ* := C (s : ℝ*) + C (1 + (s : ℝ*)) * p b c

@[simp] theorem ps_eval (s : I) (t : ℝ*) :
    (ps b c s).eval t = (s : ℝ*) + (1 + (s : ℝ*)) * (p b c).eval t := by simp [ps]

theorem ps_eq_C_of_mask (s : I) (he : Cube.Exceptional c b) : ps b c s = C (s : ℝ*) := by
  simp [ps, (p_eq_zero_iff b c).mpr he]

theorem ps_admissible (s : I) : Admissible (ps b c s) := by
  obtain ⟨heval, hcoeff⟩ := p_admissible b c
  constructor
  · intro t; rw [ps_eval]
    exact tiny_add s.property (tiny_mul_bounded (heval t) (B := 2) (by norm_num) (abs_one_add_le s))
  · intro k
    obtain ⟨L, hL⟩ := hcoeff k
    have hc : |(C (s : ℝ*)).coeff k| ≤ 1 := by
      by_cases hk : k = 0
      · simpa [hk] using (s.property 1 one_pos).le
      · simp [coeff_C, hk]
    refine ⟨1+2*L, ?_⟩
    rw [ps, coeff_add, coeff_C_mul]
    calc
      _ ≤ |(C (s : ℝ*)).coeff k| + |(1 + (s : ℝ*)) * (p b c).coeff k| := abs_add_le _ _
      _ ≤ 1 + 2 * (L : ℝ*) := add_le_add hc (by
        rw [abs_mul]; exact mul_le_mul (abs_one_add_le s) hL (abs_nonneg _) (by norm_num))
      _ = ((1+2*L : ℝ) : ℝ*) := rfl

theorem ps_natDegree (s : I) : (ps b c s).natDegree = (p b c).natDegree := by
  rw [ps, natDegree_C_add, natDegree_C_mul (one_add_pos s).ne']

theorem ps_leadingCoeff (s : I) (hne : ¬ Cube.Exceptional c b) :
    (ps b c s).leadingCoeff = (1 + (s : ℝ*)) * (p b c).leadingCoeff := by
  have hd := (p_regular b c hne).1
  change (ps b c s).coeff (ps b c s).natDegree = _
  rw [ps_natDegree, ps, coeff_add, coeff_C_mul, coeff_C, if_neg hd.ne', zero_add, coeff_natDegree]

/-- The shifted polynomial meets the same regularity hypotheses as `p`. -/
theorem ps_regular (s : I) (hne : ¬ Cube.Exceptional c b) :
    0 < (ps b c s).natDegree ∧ ∀ z : I, ∃ w : I, (ps b c s).leadingCoeff * (w : ℝ*) = (z : ℝ*) := by
  obtain ⟨hd, him⟩ := p_regular b c hne
  refine ⟨(ps_natDegree b c s).symm ▸ hd, fun z => ?_⟩
  obtain ⟨u, hu⟩ := him z
  refine ⟨⟨(u : ℝ*)/(1+(s : ℝ*)), tiny_div_one_add u.property s⟩, ?_⟩
  rw [ps_leadingCoeff b c s hne, ← hu]
  change _ * ((u : ℝ*) / (1 + (s : ℝ*))) = _
  field_simp [(one_add_pos s).ne']

/-- Every coefficient of an admissible profile, in particular its leading coefficient,
maps the infinitesimals into themselves. -/
theorem mapsTo_tiny_leadingCoeff {P : Polynomial ℝ*} (hp : Admissible P) :
    Set.MapsTo (P.leadingCoeff * ·) {v | Tiny v} {v | Tiny v} := by
  obtain ⟨B, hB⟩ := hp.2 P.natDegree
  intro x hx
  apply tiny_mul_bounded hx (B := |B| + 1) (by positivity)
  calc |P.leadingCoeff| ≤ (B : ℝ*) := hB
       _ ≤ ((|B|+1 : ℝ) : ℝ*) := Hyperreal.coe_le_coe.mpr (by linarith [le_abs_self B])

/-- Exact image, not just the existence of preimages. -/
theorem image_tiny_leadingCoeff {P : Polynomial ℝ*} (hp : Admissible P)
    (honto : ∀ z : I, ∃ w : I, P.leadingCoeff * (w : ℝ*) = (z : ℝ*)) :
    (P.leadingCoeff * ·) '' {v | Tiny v} = {v | Tiny v} := by
  apply Set.Subset.antisymm (mapsTo_tiny_leadingCoeff hp).image_subset
  intro y hy
  obtain ⟨w, hw⟩ := honto ⟨y, hy⟩
  exact ⟨(w : ℝ*), w.property, hw⟩

/-- Exact images of the infinitesimals under the two off-mask leading coefficients. -/
theorem p_leadingCoeff_image (hne : ¬ Cube.Exceptional c b) :
    ((p b c).leadingCoeff * ·) '' {v | Tiny v} = {v | Tiny v} :=
  image_tiny_leadingCoeff (p_admissible b c) (p_regular b c hne).2

theorem ps_leadingCoeff_image (s : I) (hne : ¬ Cube.Exceptional c b) :
    ((ps b c s).leadingCoeff * ·) '' {v | Tiny v} = {v | Tiny v} :=
  image_tiny_leadingCoeff (ps_admissible b c s) (ps_regular b c s hne).2

/-- Scaling squared radii by `1+s` realizes exactly the shifted polynomial. -/
theorem ps_eval_of_unit (s : I) (z : Plane) (t : ℝ*) (hz : z.norm = 1) (hx : z.re = 1-t^2) :
    (ps b c s).eval t = (1 + (s : ℝ*)) * (evalW b c z).norm - 1 := by
  rw [ps_eval, ← norm_evalW_sub_one_of_unit b c z t hz hx]; ring

end Shift

end Radial.CirclePoly
