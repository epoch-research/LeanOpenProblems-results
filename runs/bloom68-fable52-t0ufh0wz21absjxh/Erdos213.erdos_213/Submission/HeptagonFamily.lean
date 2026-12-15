import Submission.Heptagon

/-!
# An infinite family of integral heptagons in general position

This file does **not** settle the conjecture stated in `Submission/Spec.lean` (Erdős problem 213;
both theorems there are still `sorry`).  It contains a machine-checked proof of a result about
the largest known case `n = 7`:

* `Erdos213.exists_heptagon_not_similar`: for every finite collection `F` of subsets of the plane
  there is a set of seven points, no three on a line, no four on a circle, with pairwise
  integral distances, which is not similar to any member of `F`;
* `Erdos213.exists_seq_heptagons`: there is an infinite sequence of pairwise non-similar such
  sets.

## Construction

For a complex number `k` put
`Z(k) = {0, k+1, k-1, 2k+1, -(k+1)(k-1), -(k-1)(2k+1), -(2k+1)(k+1)}`.
All `21` differences of these points are, up to a factor `±1` or `±2`, products of the five
linear forms `k`, `k-1`, `k+1`, `k+2`, `2k+1` (`Zk_sub`).  Hence all mutual distances are rational
as soon as the five moduli `|k|`, `|k-1|`, `|k+1|`, `|k+2|`, `|2k+1|` are rational (`rat_dist_Zk`).
Writing `k = -λ`, this says that the triangle `0, 1, λ` has rational sides and rational medians.
Euler's parametrisation of such triangles (`eA`, `eB`, `eC`, with medians `eN1`, `eN2`, `eN3`)
gives a one-parameter family `kE t`, `t ∈ ℚ`.  At `t = 2/3` (the triangle `68, 85, 87`) one gets
the heptagon of Kreisel and Kurz (diameter `22270`), which is in general position
(`hcolZ_ne`, `hcycZ_ne`, by kernel evaluation of integer determinants); by continuity the same
holds for all `t` close to `2/3` (`eventually_good`).  The ratio of two of the distances equals
`|eA t / eC t|`, which takes each value only finitely often (`finite_bad`); this gives infinitely
many similarity classes.
-/

open EuclideanGeometry Filter Topology Polynomial

namespace Erdos213

-- ### Complex numbers as points of the Euclidean plane

/-- A complex number viewed as a point of the Euclidean plane. -/
noncomputable def toPt (z : ℂ) : ℝ² := !₂[z.re, z.im]

@[simp] lemma toPt_zero (z : ℂ) : toPt z 0 = z.re := by simp [toPt]
@[simp] lemma toPt_one (z : ℂ) : toPt z 1 = z.im := by simp [toPt]

lemma dist_toPt (z w : ℂ) : dist (toPt z) (toPt w) = ‖z - w‖ := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq]
  simp only [toPt_zero, toPt_one, Real.dist_eq, sq_abs, Complex.sub_re, Complex.sub_im]

lemma toPt_injective : Function.Injective toPt := by
  intro z w h
  have h1 := dist_toPt z w
  rw [h, dist_self] at h1
  exact sub_eq_zero.mp (norm_eq_zero.mp h1.symm)

/-- The collinearity determinant of three complex numbers. -/
def colC (z₁ z₂ z₃ : ℂ) : ℝ :=
  (z₂.re - z₁.re) * (z₃.im - z₁.im) - (z₂.im - z₁.im) * (z₃.re - z₁.re)

/-- The concyclicity determinant of four complex numbers. -/
def cycC (z₁ z₂ z₃ z₄ : ℂ) : ℝ :=
  (z₂.re - z₁.re) * ((z₃.im - z₁.im) * ((z₄.re - z₁.re) ^ 2 + (z₄.im - z₁.im) ^ 2)
      - (z₄.im - z₁.im) * ((z₃.re - z₁.re) ^ 2 + (z₃.im - z₁.im) ^ 2))
  - (z₂.im - z₁.im) * ((z₃.re - z₁.re) * ((z₄.re - z₁.re) ^ 2 + (z₄.im - z₁.im) ^ 2)
      - (z₄.re - z₁.re) * ((z₃.re - z₁.re) ^ 2 + (z₃.im - z₁.im) ^ 2))
  + ((z₂.re - z₁.re) ^ 2 + (z₂.im - z₁.im) ^ 2) * ((z₃.re - z₁.re) * (z₄.im - z₁.im)
      - (z₄.re - z₁.re) * (z₃.im - z₁.im))

lemma colC_eq_zero_of_collinear {z₁ z₂ z₃ : ℂ}
    (h : Collinear ℝ ({toPt z₁, toPt z₂, toPt z₃} : Set ℝ²)) : colC z₁ z₂ z₃ = 0 := by
  have h0 := cross_eq_zero_of_collinear h
  simp only [toPt_zero, toPt_one] at h0
  exact h0

lemma cycC_eq_zero_of_cospherical {z₁ z₂ z₃ z₄ : ℂ}
    (h : Cospherical ({toPt z₁, toPt z₂, toPt z₃, toPt z₄} : Set ℝ²)) : cycC z₁ z₂ z₃ z₄ = 0 := by
  have h0 := det_eq_zero_of_cospherical h
  simp only [toPt_zero, toPt_one] at h0
  exact h0

lemma colC_smul (r : ℝ) (z₁ z₂ z₃ : ℂ) :
    colC (r * z₁) (r * z₂) (r * z₃) = r ^ 2 * colC z₁ z₂ z₃ := by
  simp only [colC, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

lemma cycC_smul (r : ℝ) (z₁ z₂ z₃ z₄ : ℂ) :
    cycC (r * z₁) (r * z₂) (r * z₃) (r * z₄) = r ^ 4 * cycC z₁ z₂ z₃ z₄ := by
  simp only [cycC, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring

/-- A finite injective family of complex numbers with non-vanishing collinearity and
concyclicity determinants and integral mutual distances is a configuration as in
Erdős problem 213. -/
lemma good_range {n : ℕ} (Z : Fin n → ℂ) (hinj : Function.Injective Z)
    (hcol : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → colC (Z i) (Z j) (Z l) ≠ 0)
    (hcyc : ∀ i j l m, i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      cycC (Z i) (Z j) (Z l) (Z m) ≠ 0)
    (hdist : ∀ i j, ∃ q : ℤ, ‖Z i - Z j‖ = q) :
    (Set.range (toPt ∘ Z)).Finite ∧ (Set.range (toPt ∘ Z)).ncard = n ∧
    NonTrilinear (Set.range (toPt ∘ Z)) ∧
    (∀ Q : Set ℝ², Q ⊆ Set.range (toPt ∘ Z) ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    ((Set.range (toPt ∘ Z)).Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast) := by
  have hf : Function.Injective (toPt ∘ Z) := toPt_injective.comp hinj
  refine ⟨Set.finite_range _, ?_, ?_, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro x hx y hy z hz hxy hyz hxz hc
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨k, rfl⟩ := hz
    simp only [Function.comp_apply] at hc
    exact hcol i j k (fun h => hxy (by rw [h])) (fun h => hyz (by rw [h]))
      (fun h => hxz (by rw [h])) (colC_eq_zero_of_collinear hc)
  · rintro Q ⟨hQ, hcard⟩ hcos
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hcard
    have ha : a ∈ Set.range (toPt ∘ Z) := hQ (by simp)
    have hb : b ∈ Set.range (toPt ∘ Z) := hQ (by simp)
    have hc : c ∈ Set.range (toPt ∘ Z) := hQ (by simp)
    have hd : d ∈ Set.range (toPt ∘ Z) := hQ (by simp)
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    obtain ⟨k, rfl⟩ := hc
    obtain ⟨l, rfl⟩ := hd
    simp only [Function.comp_apply] at hcos
    exact hcyc i j k l (fun h => hab (by rw [h])) (fun h => hac (by rw [h]))
      (fun h => had (by rw [h])) (fun h => hbc (by rw [h])) (fun h => hbd (by rw [h]))
      (fun h => hcd (by rw [h])) (cycC_eq_zero_of_cospherical hcos)
  · intro x hx y hy _
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    obtain ⟨q, hq⟩ := hdist i j
    exact ⟨q, by simp only [Function.comp_apply]; rw [dist_toPt, hq]⟩

/-- Certificate form of `good_range`: any `n` complex numbers with non-vanishing collinearity and
concyclicity determinants and integral mutual distances witness `Erdos213For n`. -/
lemma erdos213For_of_family {n : ℕ} (Z : Fin n → ℂ) (hinj : Function.Injective Z)
    (hcol : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → colC (Z i) (Z j) (Z l) ≠ 0)
    (hcyc : ∀ i j l m, i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      cycC (Z i) (Z j) (Z l) (Z m) ≠ 0)
    (hdist : ∀ i j, ∃ q : ℤ, ‖Z i - Z j‖ = q) : Erdos213For n :=
  ⟨Set.range (toPt ∘ Z), good_range Z hinj hcol hcyc hdist⟩

/-- A finite family of rationals has a common denominator. -/
lemma exists_scale {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, ∃ z : ℤ, (m : ℚ) * q i = z := by
  classical
  refine ⟨∏ i, (q i).den, Finset.prod_pos (fun i _ => (q i).den_pos), fun i => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  refine ⟨c * (q i).num, ?_⟩
  rw [hc]
  push_cast
  linear_combination (c : ℚ) * Rat.den_mul_eq_num (q i)

-- ### The seven points

/-- The seven points attached to a complex parameter `k`. -/
def Zk (k : ℂ) : Fin 7 → ℂ :=
  ![0, k + 1, k - 1, 2 * k + 1, -((k + 1) * (k - 1)), -((k - 1) * (2 * k + 1)),
    -((2 * k + 1) * (k + 1))]

/-- A monomial in the five linear forms `k`, `k - 1`, `k + 1`, `k + 2`, `2k + 1`. -/
def mono (k : ℂ) (c : ℤ) (e : Fin 5 → ℕ) : ℂ :=
  c * k ^ e 0 * (k - 1) ^ e 1 * (k + 1) ^ e 2 * (k + 2) ^ e 3 * (2 * k + 1) ^ e 4

/-- Integer coefficients of the differences `Zk k i - Zk k j`. -/
def Ec : Fin 7 → Fin 7 → ℤ :=
  ![![0, -1, -1, -1, 1, 1, 1],
    ![1, 0, 2, -1, 1, 2, 2],
    ![1, -2, 0, -1, 1, 2, 2],
    ![1, 1, 1, 0, 1, 1, 1],
    ![-1, -1, -1, -1, 0, 1, 1],
    ![-1, -2, -2, -1, -1, 0, 2],
    ![-1, -2, -2, -1, -1, -2, 0]]

/-- Exponents of the differences `Zk k i - Zk k j`. -/
def Ee : Fin 7 → Fin 7 → Fin 5 → ℕ :=
  ![![![0,0,0,0,0], ![0,0,1,0,0], ![0,1,0,0,0], ![0,0,0,0,1], ![0,1,1,0,0], ![0,1,0,0,1], ![0,0,1,0,1]],
    ![![0,0,1,0,0], ![0,0,0,0,0], ![0,0,0,0,0], ![1,0,0,0,0], ![1,0,1,0,0], ![2,0,0,0,0], ![0,0,2,0,0]],
    ![![0,1,0,0,0], ![0,0,0,0,0], ![0,0,0,0,0], ![0,0,0,1,0], ![0,1,0,1,0], ![0,1,1,0,0], ![1,0,0,1,0]],
    ![![0,0,0,0,1], ![1,0,0,0,0], ![0,0,0,1,0], ![0,0,0,0,0], ![1,0,0,1,0], ![1,0,0,0,1], ![0,0,0,1,1]],
    ![![0,1,1,0,0], ![1,0,1,0,0], ![0,1,0,1,0], ![1,0,0,1,0], ![0,0,0,0,0], ![1,1,0,0,0], ![0,0,1,1,0]],
    ![![0,1,0,0,1], ![2,0,0,0,0], ![0,1,1,0,0], ![1,0,0,0,1], ![1,1,0,0,0], ![0,0,0,0,0], ![0,0,0,0,1]],
    ![![0,0,1,0,1], ![0,0,2,0,0], ![1,0,0,1,0], ![0,0,0,1,1], ![0,0,1,1,0], ![0,0,0,0,1], ![0,0,0,0,0]]]

lemma Zk_sub (k : ℂ) (i j : Fin 7) : Zk k i - Zk k j = mono k (Ec i j) (Ee i j) := by
  fin_cases i <;> fin_cases j <;> simp [Zk, mono, Ec, Ee] <;> ring

lemma norm_mono (k : ℂ) (c : ℤ) (e : Fin 5 → ℕ) :
    ‖mono k c e‖ = |(c : ℝ)| * ‖k‖ ^ e 0 * ‖k - 1‖ ^ e 1 * ‖k + 1‖ ^ e 2 * ‖k + 2‖ ^ e 3
      * ‖2 * k + 1‖ ^ e 4 := by
  simp [mono, norm_pow]

/-- The five moduli `|k|`, `|k - 1|`, `|k + 1|`, `|k + 2|`, `|2k + 1|` are rational. -/
def RatMod (k : ℂ) : Prop :=
  (∃ q : ℚ, ‖k‖ = q) ∧ (∃ q : ℚ, ‖k - 1‖ = q) ∧ (∃ q : ℚ, ‖k + 1‖ = q) ∧
    (∃ q : ℚ, ‖k + 2‖ = q) ∧ (∃ q : ℚ, ‖2 * k + 1‖ = q)

lemma rat_dist_Zk {k : ℂ} (h : RatMod k) (i j : Fin 7) : ∃ q : ℚ, ‖Zk k i - Zk k j‖ = q := by
  obtain ⟨⟨q0, h0⟩, ⟨q1, h1⟩, ⟨q2, h2⟩, ⟨q3, h3⟩, ⟨q4, h4⟩⟩ := h
  refine ⟨|(Ec i j : ℚ)| * q0 ^ Ee i j 0 * q1 ^ Ee i j 1 * q2 ^ Ee i j 2 * q3 ^ Ee i j 3
    * q4 ^ Ee i j 4, ?_⟩
  rw [Zk_sub, norm_mono, h0, h1, h2, h3, h4]
  push_cast
  rfl



-- ### Real coordinates of the seven points

def cX0 : Fin 7 → ℤ := ![0, 1, -1, 1, 1, 1, -1]
def cX1 : Fin 7 → ℤ := ![0, 1, 1, 2, 0, 1, -3]
def cX2 : Fin 7 → ℤ := ![0, 0, 0, 0, 1, 2, 2]
def cY0 : Fin 7 → ℤ := ![0, 1, 1, 2, 0, 1, -3]
def cY1 : Fin 7 → ℤ := ![0, 0, 0, 0, -2, -4, -4]

/-- Real part of `Zk k i` in terms of `x = re k` and `w = (im k)²`. -/
def XR (x w : ℝ) (i : Fin 7) : ℝ := cX0 i + cX1 i * x + cX2 i * (w - x ^ 2)

/-- Imaginary part of `Zk k i`, divided by `im k`, in terms of `x = re k`. -/
def YR (x : ℝ) (i : Fin 7) : ℝ := cY0 i + cY1 i * x

lemma Zk_re (k : ℂ) (i : Fin 7) : (Zk k i).re = XR k.re (k.im ^ 2) i := by
  fin_cases i <;> simp [Zk, XR, cX0, cX1, cX2] <;> ring

lemma Zk_im (k : ℂ) (i : Fin 7) : (Zk k i).im = k.im * YR k.re i := by
  fin_cases i <;> simp [Zk, YR, cY0, cY1] <;> ring

/-- Reduced collinearity determinant. -/
def colR (x w : ℝ) (i j l : Fin 7) : ℝ :=
  (XR x w j - XR x w i) * (YR x l - YR x i) - (YR x j - YR x i) * (XR x w l - XR x w i)

/-- Reduced concyclicity determinant. -/
def cycR (x w : ℝ) (i j l m : Fin 7) : ℝ :=
  (XR x w j - XR x w i) * ((YR x l - YR x i) * ((XR x w m - XR x w i) ^ 2 + w * (YR x m - YR x i) ^ 2)
      - (YR x m - YR x i) * ((XR x w l - XR x w i) ^ 2 + w * (YR x l - YR x i) ^ 2))
  - (YR x j - YR x i) * ((XR x w l - XR x w i) * ((XR x w m - XR x w i) ^ 2 + w * (YR x m - YR x i) ^ 2)
      - (XR x w m - XR x w i) * ((XR x w l - XR x w i) ^ 2 + w * (YR x l - YR x i) ^ 2))
  + ((XR x w j - XR x w i) ^ 2 + w * (YR x j - YR x i) ^ 2) * ((XR x w l - XR x w i) * (YR x m - YR x i)
      - (XR x w m - XR x w i) * (YR x l - YR x i))

lemma colC_Zk (k : ℂ) (i j l : Fin 7) :
    colC (Zk k i) (Zk k j) (Zk k l) = k.im * colR k.re (k.im ^ 2) i j l := by
  simp only [colC, colR, Zk_re, Zk_im]; ring

lemma cycC_Zk (k : ℂ) (i j l m : Fin 7) :
    cycC (Zk k i) (Zk k j) (Zk k l) (Zk k m) = k.im * cycR k.re (k.im ^ 2) i j l m := by
  simp only [cycC, cycR, Zk_re, Zk_im]; ring

lemma continuousAt_colR {f g : ℝ → ℝ} {t₀ : ℝ} (hf : ContinuousAt f t₀) (hg : ContinuousAt g t₀)
    (i j l : Fin 7) : ContinuousAt (fun t => colR (f t) (g t) i j l) t₀ := by
  unfold colR XR YR; fun_prop

lemma continuousAt_cycR {f g : ℝ → ℝ} {t₀ : ℝ} (hf : ContinuousAt f t₀) (hg : ContinuousAt g t₀)
    (i j l m : Fin 7) : ContinuousAt (fun t => cycR (f t) (g t) i j l m) t₀ := by
  unfold cycR XR YR; fun_prop

-- ### The base point `(x₀, w₀) = (-1695/2523, 3203200/2523²)` (the Kreisel–Kurz heptagon)

def kP (i : Fin 7) : ℤ := cX0 i * 6365529 + cX1 i * (-4276485) + cX2 i * 330175
def kQ (i : Fin 7) : ℤ := cY0 i * 2523 + cY1 i * (-1695)

def hcolZ (i j l : Fin 7) : ℤ :=
  (kP j - kP i) * (kQ l - kQ i) - (kQ j - kQ i) * (kP l - kP i)

def hcycZ (i j l m : Fin 7) : ℤ :=
  (kP j - kP i) * ((kQ l - kQ i) * ((kP m - kP i) ^ 2 + 3203200 * (kQ m - kQ i) ^ 2)
      - (kQ m - kQ i) * ((kP l - kP i) ^ 2 + 3203200 * (kQ l - kQ i) ^ 2))
  - (kQ j - kQ i) * ((kP l - kP i) * ((kP m - kP i) ^ 2 + 3203200 * (kQ m - kQ i) ^ 2)
      - (kP m - kP i) * ((kP l - kP i) ^ 2 + 3203200 * (kQ l - kQ i) ^ 2))
  + ((kP j - kP i) ^ 2 + 3203200 * (kQ j - kQ i) ^ 2) * ((kP l - kP i) * (kQ m - kQ i)
      - (kP m - kP i) * (kQ l - kQ i))

lemma hcolZ_ne : ∀ i j l : Fin 7, i ≠ j → j ≠ l → i ≠ l → hcolZ i j l ≠ 0 := by
  decide +kernel

lemma hcycZ_ne : ∀ i j l m : Fin 7, i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
    hcycZ i j l m ≠ 0 := by
  decide +kernel

lemma XR_base (i : Fin 7) : XR (-1695 / 2523) (3203200 / 2523 ^ 2) i = (kP i : ℝ) / 2523 ^ 2 := by
  simp only [XR, kP]; push_cast; ring

lemma YR_base (i : Fin 7) : YR (-1695 / 2523) i = (kQ i : ℝ) / 2523 := by
  simp only [YR, kQ]; push_cast; ring

lemma colR_base (i j l : Fin 7) :
    colR (-1695 / 2523) (3203200 / 2523 ^ 2) i j l = (hcolZ i j l : ℝ) / 2523 ^ 3 := by
  simp only [colR, XR_base, YR_base, hcolZ]; push_cast; ring

lemma cycR_base (i j l m : Fin 7) :
    cycR (-1695 / 2523) (3203200 / 2523 ^ 2) i j l m = (hcycZ i j l m : ℝ) / 2523 ^ 7 := by
  simp only [cycR, XR_base, YR_base, hcycZ]; push_cast; ring

lemma colR_base_ne {i j l : Fin 7} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    colR (-1695 / 2523) (3203200 / 2523 ^ 2) i j l ≠ 0 := by
  rw [colR_base]
  exact div_ne_zero (Int.cast_ne_zero.mpr (hcolZ_ne i j l hij hjl hil)) (by norm_num)

lemma cycR_base_ne {i j l m : Fin 7} (hij : i ≠ j) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l)
    (hjm : j ≠ m) (hlm : l ≠ m) :
    cycR (-1695 / 2523) (3203200 / 2523 ^ 2) i j l m ≠ 0 := by
  rw [cycR_base]
  exact div_ne_zero (Int.cast_ne_zero.mpr (hcycZ_ne i j l m hij hil him hjl hjm hlm)) (by norm_num)



-- ### Euler's parametrisation of triangles with rational sides and medians

section Euler

variable {R : Type*} [CommRing R]

/-- Euler's polynomials: `eA = 2a`, `eB = 4b`, `eC = 4c` for the sides `a, b, c`. -/
def eA (t : R) : R := t * (-9 * t ^ 4 + 10 * t ^ 2 + 3)
def eB (t : R) : R := t * (9 * t ^ 4 + 26 * t ^ 2 + 1) - (9 * t ^ 4 - 6 * t ^ 2 + 1)
def eC (t : R) : R := t * (9 * t ^ 4 + 26 * t ^ 2 + 1) + (9 * t ^ 4 - 6 * t ^ 2 + 1)
/-- Eight times the medians. -/
def eN1 (t : R) : R := 2 * (27 * t ^ 4 + 10 * t ^ 2 - 1)
def eN2 (t : R) : R := 27 * t ^ 5 + 9 * t ^ 4 - 18 * t ^ 3 + 26 * t ^ 2 + 3 * t + 1
def eN3 (t : R) : R := 27 * t ^ 5 - 9 * t ^ 4 - 18 * t ^ 3 - 26 * t ^ 2 + 3 * t - 1

lemma eN1_sq (t : R) : eN1 t ^ 2 = 2 * eB t ^ 2 + 2 * eC t ^ 2 - 4 * eA t ^ 2 := by
  simp only [eN1, eA, eB, eC]; ring

lemma eN2_sq (t : R) : eN2 t ^ 2 = 8 * eA t ^ 2 + 2 * eC t ^ 2 - eB t ^ 2 := by
  simp only [eN2, eA, eB, eC]; ring

lemma eN3_sq (t : R) : eN3 t ^ 2 = 8 * eA t ^ 2 + 2 * eB t ^ 2 - eC t ^ 2 := by
  simp only [eN3, eA, eB, eC]; ring

end Euler

@[push_cast] lemma cast_eA (q : ℚ) : ((eA q : ℚ) : ℝ) = eA (q : ℝ) := by unfold eA; push_cast; ring
@[push_cast] lemma cast_eB (q : ℚ) : ((eB q : ℚ) : ℝ) = eB (q : ℝ) := by unfold eB; push_cast; ring
@[push_cast] lemma cast_eC (q : ℚ) : ((eC q : ℚ) : ℝ) = eC (q : ℝ) := by unfold eC; push_cast; ring
@[push_cast] lemma cast_eN1 (q : ℚ) : ((eN1 q : ℚ) : ℝ) = eN1 (q : ℝ) := by unfold eN1; push_cast; ring
@[push_cast] lemma cast_eN2 (q : ℚ) : ((eN2 q : ℚ) : ℝ) = eN2 (q : ℝ) := by unfold eN2; push_cast; ring
@[push_cast] lemma cast_eN3 (q : ℚ) : ((eN3 q : ℚ) : ℝ) = eN3 (q : ℝ) := by unfold eN3; push_cast; ring

/-- `x`-coordinate of the apex of the triangle with vertices `0`, `1` and sides `b/c`, `a/c`. -/
noncomputable def xE (t : ℝ) : ℝ := (eC t ^ 2 + eB t ^ 2 - 4 * eA t ^ 2) / (2 * eC t ^ 2)

/-- Square of the `y`-coordinate of the apex. -/
noncomputable def wE (t : ℝ) : ℝ := (eB t / eC t) ^ 2 - xE t ^ 2

/-- The parameter `k = -(x + i y)`. -/
noncomputable def kE (t : ℝ) : ℂ := ⟨-xE t, -Real.sqrt (wE t)⟩

lemma kE_re (t : ℝ) : (kE t).re = -xE t := rfl

lemma kE_im_sq {t : ℝ} (h : 0 ≤ wE t) : (kE t).im ^ 2 = wE t := by
  show (-Real.sqrt (wE t)) ^ 2 = wE t
  rw [neg_sq, Real.sq_sqrt h]

lemma norm_of_sq {z : ℂ} {r : ℝ} (h : z.re ^ 2 + z.im ^ 2 = r ^ 2) : ‖z‖ = |r| := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_sq_eq_abs]

lemma norm_lin_kE {t : ℝ} (hw : 0 ≤ wE t) (a b r : ℝ)
    (h : (b - a * xE t) ^ 2 + a ^ 2 * wE t = r ^ 2) : ‖(a : ℂ) * kE t + b‖ = |r| := by
  apply norm_of_sq
  have hre : ((a : ℂ) * kE t + b).re = b - a * xE t := by simp [kE_re]; ring
  have him : ((a : ℂ) * kE t + b).im = a * (kE t).im := by simp
  rw [hre, him, mul_pow, kE_im_sq hw, h]

lemma norm_kE {t : ℝ} (hw : 0 ≤ wE t) : ‖kE t‖ = |eB t / eC t| := by
  have e : kE t = ((1 : ℝ) : ℂ) * kE t + ((0 : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  apply norm_lin_kE hw
  simp only [wE]; ring

lemma norm_kE_sub_one {t : ℝ} (hC : eC t ≠ 0) (hw : 0 ≤ wE t) :
    ‖kE t - 1‖ = |eN1 t / eC t| := by
  have e : kE t - 1 = ((1 : ℝ) : ℂ) * kE t + ((-1 : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  apply norm_lin_kE hw
  rw [div_pow, eN1_sq]
  simp only [wE, xE]
  field_simp
  ring

lemma norm_kE_add_one {t : ℝ} (hC : eC t ≠ 0) (hw : 0 ≤ wE t) :
    ‖kE t + 1‖ = |2 * eA t / eC t| := by
  have e : kE t + 1 = ((1 : ℝ) : ℂ) * kE t + ((1 : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  apply norm_lin_kE hw
  simp only [wE, xE]
  field_simp
  ring

lemma norm_kE_add_two {t : ℝ} (hC : eC t ≠ 0) (hw : 0 ≤ wE t) :
    ‖kE t + 2‖ = |eN2 t / eC t| := by
  have e : kE t + 2 = ((1 : ℝ) : ℂ) * kE t + ((2 : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  apply norm_lin_kE hw
  rw [div_pow, eN2_sq]
  simp only [wE, xE]
  field_simp
  ring

lemma norm_two_kE_add_one {t : ℝ} (hC : eC t ≠ 0) (hw : 0 ≤ wE t) :
    ‖2 * kE t + 1‖ = |eN3 t / eC t| := by
  have e : 2 * kE t + 1 = ((2 : ℝ) : ℂ) * kE t + ((1 : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  apply norm_lin_kE hw
  rw [div_pow, eN3_sq]
  simp only [wE, xE]
  field_simp
  ring

lemma ratMod_kE (q : ℚ) (hC : eC (q : ℝ) ≠ 0) (hw : 0 ≤ wE q) : RatMod (kE q) := by
  refine ⟨⟨|eB q / eC q|, ?_⟩, ⟨|eN1 q / eC q|, ?_⟩, ⟨|2 * eA q / eC q|, ?_⟩,
    ⟨|eN2 q / eC q|, ?_⟩, ⟨|eN3 q / eC q|, ?_⟩⟩
  · rw [norm_kE hw]; push_cast; rfl
  · rw [norm_kE_sub_one hC hw]; push_cast; rfl
  · rw [norm_kE_add_one hC hw]; push_cast; rfl
  · rw [norm_kE_add_two hC hw]; push_cast; rfl
  · rw [norm_two_kE_add_one hC hw]; push_cast; rfl

-- ### General position near `t₀ = 2/3`

@[fun_prop] lemma continuous_eA : Continuous (eA : ℝ → ℝ) := by unfold eA; fun_prop
@[fun_prop] lemma continuous_eB : Continuous (eB : ℝ → ℝ) := by unfold eB; fun_prop
@[fun_prop] lemma continuous_eC : Continuous (eC : ℝ → ℝ) := by unfold eC; fun_prop

lemma eC_base_ne : eC (2 / 3 : ℝ) ≠ 0 := by norm_num [eC]

lemma neg_xE_base : -xE (2 / 3) = -1695 / 2523 := by norm_num [xE, eA, eB, eC]

lemma wE_base : wE (2 / 3) = 3203200 / 2523 ^ 2 := by norm_num [wE, xE, eA, eB, eC]

lemma continuousAt_xE : ContinuousAt xE (2 / 3) := by
  unfold xE
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num [eC])

lemma continuousAt_wE : ContinuousAt wE (2 / 3) := by
  unfold wE
  exact ((continuous_eB.continuousAt.div continuous_eC.continuousAt eC_base_ne).pow 2).sub
    (continuousAt_xE.pow 2)

lemma eventually_good : ∀ᶠ t in 𝓝 (2 / 3 : ℝ), eC t ≠ 0 ∧ 0 < wE t ∧
    (∀ i j l : Fin 7, i ≠ j → j ≠ l → i ≠ l → colR (-xE t) (wE t) i j l ≠ 0) ∧
    (∀ i j l m : Fin 7, i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      cycR (-xE t) (wE t) i j l m ≠ 0) := by
  have h1 : ∀ᶠ t in 𝓝 (2 / 3 : ℝ), eC t ≠ 0 :=
    continuous_eC.continuousAt.eventually_ne eC_base_ne
  have h2 : ∀ᶠ t in 𝓝 (2 / 3 : ℝ), 0 < wE t :=
    continuousAt_const.eventually_lt continuousAt_wE (by rw [wE_base]; norm_num)
  have h3 : ∀ᶠ t in 𝓝 (2 / 3 : ℝ), ∀ i j l : Fin 7, i ≠ j → j ≠ l → i ≠ l →
      colR (-xE t) (wE t) i j l ≠ 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun l => ?_
    by_cases h : i ≠ j ∧ j ≠ l ∧ i ≠ l
    · have hc : ContinuousAt (fun t => colR (-xE t) (wE t) i j l) (2 / 3) :=
        continuousAt_colR continuousAt_xE.neg continuousAt_wE i j l
      have hne : colR (-xE (2 / 3)) (wE (2 / 3)) i j l ≠ 0 := by
        rw [neg_xE_base, wE_base]; exact colR_base_ne h.1 h.2.1 h.2.2
      exact (hc.eventually_ne hne).mono fun t ht _ _ _ => ht
    · exact Eventually.of_forall fun t hij hjl hil => absurd ⟨hij, hjl, hil⟩ h
  have h4 : ∀ᶠ t in 𝓝 (2 / 3 : ℝ), ∀ i j l m : Fin 7, i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      l ≠ m → cycR (-xE t) (wE t) i j l m ≠ 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun l =>
      eventually_all.2 fun m => ?_
    by_cases h : i ≠ j ∧ i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m
    · have hc : ContinuousAt (fun t => cycR (-xE t) (wE t) i j l m) (2 / 3) :=
        continuousAt_cycR continuousAt_xE.neg continuousAt_wE i j l m
      have hne : cycR (-xE (2 / 3)) (wE (2 / 3)) i j l m ≠ 0 := by
        rw [neg_xE_base, wE_base]
        exact cycR_base_ne h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
      exact (hc.eventually_ne hne).mono fun t ht _ _ _ _ _ _ => ht
    · exact Eventually.of_forall fun t h1 h2 h3 h4 h5 h6 => absurd ⟨h1, h2, h3, h4, h5, h6⟩ h
  filter_upwards [h1, h2, h3, h4] with t a b c d using ⟨a, b, c, d⟩



-- ### The heptagon attached to a rational parameter

/-- The defining properties of a seven-point configuration as in Erdős problem 213:
seven points, no three on a line, no four on a circle, pairwise integral distances. -/
def IsIntegralHeptagon (S : Set ℝ²) : Prop :=
  S.Finite ∧ S.ncard = 7 ∧ NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
    (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast)

lemma IsIntegralHeptagon.erdos213For {S : Set ℝ²} (h : IsIntegralHeptagon S) : Erdos213For 7 :=
  ⟨S, h⟩

lemma heptagon_of_param (q : ℚ) (hC : eC (q : ℝ) ≠ 0) (hw : 0 < wE q)
    (hcol : ∀ i j l : Fin 7, i ≠ j → j ≠ l → i ≠ l → colR (-xE q) (wE q) i j l ≠ 0)
    (hcyc : ∀ i j l m : Fin 7, i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      cycR (-xE q) (wE q) i j l m ≠ 0) :
    ∃ S : Set ℝ², IsIntegralHeptagon S ∧
      ∃ p₀ ∈ S, ∃ p₁ ∈ S, ∃ p₂ ∈ S, dist p₀ p₁ / dist p₁ p₂ = |eA (q : ℝ) / eC (q : ℝ)| := by
  have hrat : RatMod (kE q) := ratMod_kE q hC hw.le
  have hy2 : (kE q).im ^ 2 = wE q := kE_im_sq hw.le
  have hy : (kE q).im ≠ 0 := by
    intro h
    rw [h] at hy2
    norm_num at hy2
    linarith
  choose qd hqd using fun p : Fin 7 × Fin 7 => rat_dist_Zk hrat p.1 p.2
  obtain ⟨m, hm, hmz⟩ := exists_scale qd
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hcolZ' : ∀ i j l : Fin 7, i ≠ j → j ≠ l → i ≠ l →
      colC (((m : ℝ) : ℂ) * Zk (kE q) i) (((m : ℝ) : ℂ) * Zk (kE q) j)
        (((m : ℝ) : ℂ) * Zk (kE q) l) ≠ 0 := by
    intro i j l hij hjl hil
    rw [colC_smul, colC_Zk, kE_re, hy2]
    exact mul_ne_zero (pow_ne_zero 2 hm') (mul_ne_zero hy (hcol i j l hij hjl hil))
  have hcycZ' : ∀ i j l n : Fin 7, i ≠ j → i ≠ l → i ≠ n → j ≠ l → j ≠ n → l ≠ n →
      cycC (((m : ℝ) : ℂ) * Zk (kE q) i) (((m : ℝ) : ℂ) * Zk (kE q) j)
        (((m : ℝ) : ℂ) * Zk (kE q) l) (((m : ℝ) : ℂ) * Zk (kE q) n) ≠ 0 := by
    intro i j l n hij hil hin hjl hjn hln
    rw [cycC_smul, cycC_Zk, kE_re, hy2]
    exact mul_ne_zero (pow_ne_zero 4 hm') (mul_ne_zero hy (hcyc i j l n hij hil hin hjl hjn hln))
  have hthird : ∀ i j : Fin 7, ∃ l : Fin 7, l ≠ i ∧ l ≠ j := by decide
  have hinj : Function.Injective (fun i : Fin 7 => ((m : ℝ) : ℂ) * Zk (kE q) i) := by
    intro i j hij
    by_contra hne
    obtain ⟨l, hli, hlj⟩ := hthird i j
    apply hcolZ' i j l hne hlj.symm hli.symm
    simp only at hij
    rw [hij]
    simp [colC]
  have hdist : ∀ i j : Fin 7, ∃ z : ℤ,
      ‖((m : ℝ) : ℂ) * Zk (kE q) i - ((m : ℝ) : ℂ) * Zk (kE q) j‖ = z := by
    intro i j
    obtain ⟨z, hz⟩ := hmz (i, j)
    refine ⟨z, ?_⟩
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg m),
      show ‖Zk (kE q) i - Zk (kE q) j‖ = (qd (i, j) : ℝ) from hqd (i, j)]
    exact_mod_cast hz
  refine ⟨Set.range (toPt ∘ fun i : Fin 7 => ((m : ℝ) : ℂ) * Zk (kE q) i),
    good_range _ hinj hcolZ' hcycZ' hdist, _, ⟨0, rfl⟩, _, ⟨1, rfl⟩, _, ⟨2, rfl⟩, ?_⟩
  simp only [Function.comp_apply]
  rw [dist_toPt, dist_toPt, ← mul_sub, ← mul_sub, norm_mul, norm_mul,
    mul_div_mul_left _ _ (by simpa using hm')]
  have e01 : Zk (kE q) 0 - Zk (kE q) 1 = -(kE q + 1) := by simp [Zk]
  have e12 : Zk (kE q) 1 - Zk (kE q) 2 = 2 := by simp [Zk]; ring
  rw [e01, e12, norm_neg, norm_kE_add_one hC hw.le, Complex.norm_ofNat, mul_div_assoc, abs_mul,
    abs_two, mul_div_cancel_left₀ _ (two_ne_zero)]

-- ### Similarity classes

/-- Two subsets of the plane are similar if some map restricts to a similarity of the first
onto the second. -/
def SimilarSets (S T : Set ℝ²) : Prop :=
  ∃ (f : ℝ² → ℝ²) (r : ℝ), 0 < r ∧ (∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) = r * dist x y) ∧ f '' S = T

lemma SimilarSets.symm {S T : Set ℝ²} (h : SimilarSets S T) : SimilarSets T S := by
  obtain ⟨f, r, hr, hf, rfl⟩ := h
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    have h1 := hf x hx y hy
    rw [hxy, dist_self] at h1
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hr.ne'
    · exact dist_eq_zero.mp h
  refine ⟨Function.invFunOn f S, r⁻¹, inv_pos.mpr hr, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy, hf x hx y hy]
    field_simp
  · ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rw [hinj.leftInvOn_invFunOn hy]; exact hy
    · intro hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hinj.leftInvOn_invFunOn hx⟩

/-- The set of ratios `|ab| / |bc|` of distances in a set: a similarity invariant. -/
def ratios (T : Set ℝ²) : Set ℝ :=
  (fun p : ℝ² × ℝ² × ℝ² => dist p.1 p.2.1 / dist p.2.1 p.2.2) '' (T ×ˢ T ×ˢ T)

lemma ratios_finite {T : Set ℝ²} (hT : T.Finite) : (ratios T).Finite :=
  (hT.prod (hT.prod hT)).image _

lemma ratio_mem_of_similar {S T : Set ℝ²} (h : SimilarSets S T) {p₀ p₁ p₂ : ℝ²}
    (h0 : p₀ ∈ S) (h1 : p₁ ∈ S) (h2 : p₂ ∈ S) : dist p₀ p₁ / dist p₁ p₂ ∈ ratios T := by
  obtain ⟨f, r, hr, hf, rfl⟩ := h
  refine ⟨(f p₀, f p₁, f p₂), ⟨Set.mem_image_of_mem f h0, Set.mem_image_of_mem f h1,
    Set.mem_image_of_mem f h2⟩, ?_⟩
  simp only
  rw [hf _ h0 _ h1, hf _ h1 _ h2, mul_div_mul_left _ _ hr.ne']

/-- For each value `v`, only finitely many parameters `t` have invariant `|eA t / eC t| = v`. -/
lemma finite_bad (v : ℝ) : {t : ℝ | eA t ^ 2 = v ^ 2 * eC t ^ 2}.Finite := by
  have hev : ∀ t : ℝ, (eA (X : ℝ[X]) ^ 2 - C (v ^ 2) * eC (X : ℝ[X]) ^ 2).eval t
      = eA t ^ 2 - v ^ 2 * eC t ^ 2 := by
    intro t; simp [eA, eC]
  have hp : eA (X : ℝ[X]) ^ 2 - C (v ^ 2) * eC (X : ℝ[X]) ^ 2 ≠ 0 := by
    intro h0
    by_cases hv : v = 0
    · have h1 := hev 1
      rw [h0, hv] at h1
      norm_num [eA] at h1
    · have h1 := hev 0
      rw [h0] at h1
      simp [eA, eC] at h1
      exact hv h1
  have hfin : {x : ℝ | (eA (X : ℝ[X]) ^ 2 - C (v ^ 2) * eC (X : ℝ[X]) ^ 2).IsRoot x}.Finite :=
    Set.not_infinite.mp fun hinf => hp (Polynomial.eq_zero_of_infinite_isRoot _ hinf)
  refine hfin.subset fun t ht => ?_
  have ht' : eA t ^ 2 = v ^ 2 * eC t ^ 2 := ht
  show (eA (X : ℝ[X]) ^ 2 - C (v ^ 2) * eC (X : ℝ[X]) ^ 2).IsRoot t
  rw [Polynomial.IsRoot.def, hev]
  linarith

-- ### Infinitely many similarity classes

/-- **Infinitely many integral heptagons in general position.**  For every finite collection `F`
of subsets of the plane there is a set of seven points, no three on a line, no four on a
circle, with pairwise integral distances, which is not similar to any member of `F`. -/
theorem exists_heptagon_not_similar (F : Finset (Set ℝ²)) :
    ∃ S : Set ℝ², IsIntegralHeptagon S ∧ ∀ T ∈ F, ¬ SimilarSets S T := by
  classical
  have hVfin : (⋃ T ∈ {T : Set ℝ² | T ∈ F ∧ T.Finite}, ratios T).Finite :=
    Set.Finite.biUnion (F.finite_toSet.subset fun T hT => hT.1) fun T hT => ratios_finite hT.2
  have hBfin : (⋃ v ∈ (⋃ T ∈ {T : Set ℝ² | T ∈ F ∧ T.Finite}, ratios T),
      {t : ℝ | eA t ^ 2 = v ^ 2 * eC t ^ 2}).Finite :=
    hVfin.biUnion fun v _ => finite_bad v
  obtain ⟨ε, hε, hgood⟩ := Metric.eventually_nhds_iff.mp eventually_good
  obtain ⟨δ, hδ0, hδε⟩ := exists_rat_btwn hε
  have hδ0' : (0 : ℚ) < δ := by exact_mod_cast hδ0
  have hinf : (Set.Ioo (2 / 3 : ℚ) (2 / 3 + δ)).Infinite := Set.Ioo_infinite (by linarith)
  have hinf' : ((fun q : ℚ => (q : ℝ)) '' Set.Ioo (2 / 3 : ℚ) (2 / 3 + δ)).Infinite :=
    hinf.image Rat.cast_injective.injOn
  obtain ⟨t, ⟨q, hq, rfl⟩, htB⟩ := (hinf'.sdiff hBfin).nonempty
  have hdist : dist (q : ℝ) (2 / 3) < ε := by
    rw [Real.dist_eq, abs_lt]
    have h1 : ((2 / 3 : ℚ) : ℝ) < q := by exact_mod_cast hq.1
    have h2 : (q : ℝ) < ((2 / 3 + δ : ℚ) : ℝ) := by exact_mod_cast hq.2
    push_cast at h1 h2
    constructor <;> linarith
  obtain ⟨hC, hw, hcol, hcyc⟩ := hgood hdist
  obtain ⟨S, hS, p₀, h0, p₁, h1, p₂, h2, hratio⟩ := heptagon_of_param q hC hw hcol hcyc
  refine ⟨S, hS, fun T hT hsim => htB ?_⟩
  have hTfin : T.Finite := by
    obtain ⟨f, r, _, _, rfl⟩ := hsim
    exact hS.1.image f
  have hmem := ratio_mem_of_similar hsim h0 h1 h2
  rw [hratio] at hmem
  refine Set.mem_biUnion (Set.mem_biUnion (show T ∈ {T : Set ℝ² | T ∈ F ∧ T.Finite} from
    ⟨hT, hTfin⟩) hmem) ?_
  show eA (q : ℝ) ^ 2 = |eA (q : ℝ) / eC (q : ℝ)| ^ 2 * eC (q : ℝ) ^ 2
  rw [sq_abs]
  field_simp

/-- There is an infinite sequence of pairwise non-similar sets of seven points in the plane,
no three on a line, no four on a circle, with pairwise integral distances. -/
theorem exists_seq_heptagons :
    ∃ S : ℕ → Set ℝ², (∀ n, IsIntegralHeptagon (S n)) ∧
      Pairwise fun m n => ¬ SimilarSets (S m) (S n) := by
  have : Std.Symm (fun S T : Set ℝ² => ¬ SimilarSets S T) := ⟨fun S T h h' => h h'.symm⟩
  obtain ⟨f, hf, hf'⟩ := exists_seq_of_forall_finset_exists' IsIntegralHeptagon
    (fun S T : Set ℝ² => ¬ SimilarSets S T) (fun F _ => by
      obtain ⟨S, hS, h6⟩ := exists_heptagon_not_similar F
      exact ⟨S, hS, fun T hT h => h6 T hT h.symm⟩)
  exact ⟨f, hf, hf'⟩

end Erdos213
