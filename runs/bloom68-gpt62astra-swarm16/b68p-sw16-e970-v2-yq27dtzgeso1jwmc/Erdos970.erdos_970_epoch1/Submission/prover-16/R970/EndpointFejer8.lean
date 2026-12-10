import FormalConjecturesUtil

/-! # A finite Fejér kernel and its translated grid

The square in the kernel gives one Fourier mode for each ordered pair of
indices. Diagonal pairs give the mean; all other pairs have nonzero frequency
of absolute value strictly less than `D`.
-/

namespace Erdos970.Endpoint8

open Finset
open scoped ComplexConjugate

/-- The additive character of period one. -/
noncomputable def E (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ))

/-- The normalized squared geometric sum, of height one at the origin for `D > 0`. -/
noncomputable def Kern (D : ℕ) (t : ℝ) : ℝ :=
  ‖∑ u ∈ range D, (E t) ^ u‖ ^ 2 / (D : ℝ) ^ 2

@[simp] theorem E_zero : E 0 = 1 := by simp [E]

@[simp] theorem norm_E (t : ℝ) : ‖E t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem E_add (t s : ℝ) : E (t + s) = E t * E s := by
  simp only [E, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem conj_E (t : ℝ) : conj (E t) = E (-t) := by
  simp only [E, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    mul_neg, neg_mul, Complex.ofReal_neg]

theorem E_sub (t s : ℝ) : E (t - s) = E t * conj (E s) := by
  rw [sub_eq_add_neg, E_add, conj_E]

theorem E_nat_mul (n : ℕ) (t : ℝ) : E ((n : ℝ) * t) = E t ^ n := by
  simp only [E, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem E_int_mul (k : ℤ) (t : ℝ) : E ((k : ℝ) * t) = E t ^ k := by
  simp only [E, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- The ordered-pair expansion of the kernel. -/
theorem Kern_expansion (D : ℕ) (t : ℝ) :
    Kern D t = (∑ p ∈ range D ×ˢ range D,
      (E ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * t)).re) / (D : ℝ) ^ 2 := by
  have hterm (u j : ℕ) : E t ^ u * conj (E t ^ j) =
      E ((((u : ℤ) - j : ℤ) : ℝ) * t) := by
    rw [← E_nat_mul, ← E_nat_mul, ← E_sub]
    congr 1
    push_cast
    ring
  have h := congrArg Complex.re (Complex.mul_conj (∑ u ∈ range D, E t ^ u))
  simp only [Complex.ofReal_re] at h
  rw [Kern, Complex.sq_norm, ← h, map_sum, sum_mul, sum_product]
  simp only [mul_sum, hterm, Complex.re_sum]

/-- The basic grid phase is a primitive `D`-th root of unity. -/
theorem E_isPrimitiveRoot (D : ℕ) (hD : 0 < D) :
    IsPrimitiveRoot (E (1 / (D : ℝ))) D := by
  convert Complex.isPrimitiveRoot_exp D hD.ne' using 1
  unfold E
  congr 1
  push_cast
  ring

/-- Every nonconstant Fourier mode of order strictly less than `D` sums to zero on the grid. -/
theorem grid_mode_sum (D : ℕ) (hD : 0 < D) (k : ℤ) (hk : k ≠ 0) (hkD : k.natAbs < D) :
    (∑ a ∈ range D, E ((k : ℝ) * ((a : ℝ) / D))) = 0 := by
  let ζ := E (1 / (D : ℝ))
  have hr : IsPrimitiveRoot ζ D := E_isPrimitiveRoot D hD
  have hne : ζ ^ k ≠ 1 := fun h =>
    hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((hr.zpow_eq_one_iff_dvd k).mp h)
      (by simpa using hkD))
  have hp : (ζ ^ k) ^ D = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, hr.zpow_eq_one, one_zpow]
  have he (a : ℕ) : E ((k : ℝ) * ((a : ℝ) / D)) = (ζ ^ k) ^ a := by
    dsimp only [ζ]
    rw [← E_int_mul, ← E_nat_mul]
    congr 1
    ring
  simp only [he, geom_sum_eq hne, hp, sub_self, zero_div]

private theorem shifted_mode_bound {ι : Type*} (I : Finset ι) (w x : ι → ℝ) (k : ℤ) (v ε : ℝ)
    (h : ‖∑ i ∈ I, (w i : ℂ) * E ((k : ℝ) * x i)‖ ≤ ε) :
    |∑ i ∈ I, w i * (E ((k : ℝ) * (x i - v))).re| ≤ ε := by
  have hfactor : (∑ i ∈ I, w i * (E ((k : ℝ) * (x i - v))).re) =
      ((∑ i ∈ I, (w i : ℂ) * E ((k : ℝ) * x i)) * conj (E ((k : ℝ) * v))).re := by
    rw [sum_mul, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sub, E_sub, mul_assoc, Complex.re_ofReal_mul]
  rw [hfactor]
  exact (Complex.abs_re_le_norm _).trans (by
    simpa only [norm_mul, Complex.norm_conj, norm_E, mul_one] using h)

/-- Low nonzero character sums control the error in a translated Fejér average.
No sign restriction on the weights is needed. -/
theorem grid_character {ι : Type*} (I : Finset ι) (w x : ι → ℝ) (D : ℕ) (hD : 0 < D)
    (v ε : ℝ) (hε : 0 ≤ ε)
    (hb : ∀ k : ℤ, k ≠ 0 → k.natAbs < D → ‖∑ i ∈ I, (w i : ℂ) * E ((k : ℝ) * x i)‖ ≤ ε) :
    |(∑ i ∈ I, w i * Kern D (x i - v)) - (∑ i ∈ I, w i) / (D : ℝ)| ≤ ε := by
  let P := range D ×ˢ range D
  let S := ∑ i ∈ I, w i
  let F (p : ℕ × ℕ) := ∑ i ∈ I, w i * (E ((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * (x i - v))).re
  let G (p : ℕ × ℕ) := if p.1 = p.2 then S else 0
  have hF : (∑ i ∈ I, w i * Kern D (x i - v)) = (∑ p ∈ P, F p) / (D : ℝ) ^ 2 := by
    dsimp only [P, F]
    simp_rw [Kern_expansion, ← mul_div_assoc, mul_sum]
    rw [← sum_div, sum_comm]
  have hG : (∑ p ∈ P, G p) / (D : ℝ) ^ 2 = (∑ i ∈ I, w i) / (D : ℝ) := by
    have hsum : (∑ p ∈ P, G p) = (D : ℝ) * S := by
      dsimp only [P, G]
      rw [sum_product]
      calc
        _ = ∑ _u ∈ range D, S := sum_congr rfl fun u hu => by rw [sum_ite_eq, if_pos hu]
        _ = _ := by simp
    rw [hsum]
    dsimp only [S]
    field_simp
  have hpair (p : ℕ × ℕ) (hp : p ∈ P) : |F p - G p| ≤ ε := by
    rcases p with ⟨u, j⟩
    obtain ⟨hu, hj⟩ : u < D ∧ j < D := by simpa [P] using hp
    rcases eq_or_ne u j with rfl | hne
    · simpa [F, G, S] using hε
    · have hk : (u : ℤ) - j ≠ 0 := by omega
      have hkD : ((u : ℤ) - j).natAbs < D := by omega
      simpa only [F, G, if_neg hne, sub_zero] using
        shifted_mode_bound I w x ((u : ℤ) - j) v ε (hb _ hk hkD)
  rw [hF, ← hG, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg (sq_nonneg (D : ℝ)),
    div_le_iff₀ (by positivity : (0 : ℝ) < (D : ℝ) ^ 2)]
  calc
    _ ≤ ∑ p ∈ P, |F p - G p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P, ε := sum_le_sum hpair
    _ = _ := by simp [P, sq]; ring

/-- The `D` grid translates of the normalized kernel form a partition of unity. -/
theorem grid_sum (D : ℕ) (hD : 0 < D) (x : ℝ) :
    (∑ a ∈ range D, Kern D (x - (a : ℝ) / D)) = 1 := by
  have hmode (k : ℤ) (hk : k ≠ 0) (hkD : k.natAbs < D) :
      ‖∑ a ∈ range D, ((1 : ℝ) : ℂ) * E ((k : ℝ) * -((a : ℝ) / D))‖ ≤ (0 : ℝ) := by
    have hz := grid_mode_sum D hD (-k) (neg_ne_zero.mpr hk) (by simpa using hkD)
    have hz' : (∑ a ∈ range D, E ((k : ℝ) * -((a : ℝ) / D))) = 0 := by
      simpa only [Int.cast_neg, neg_mul, mul_neg] using hz
    simp only [Complex.ofReal_one, one_mul, hz', norm_zero, le_refl]
  have h := grid_character (range D) (fun _ => 1) (fun a => -((a : ℝ) / D)) D hD (-x) 0 le_rfl hmode
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  simpa only [neg_sub_neg, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one, div_self hD']
    using sub_eq_zero.mp (abs_nonpos_iff.mp h)

end Erdos970.Endpoint8
