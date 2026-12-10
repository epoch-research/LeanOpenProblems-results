import Submission.E773.AliasNotation13

/-! # Exact finite quadrature for the ambiguity spectrum on the unit circle

Sampling kills every nonconstant character of frequency of absolute value less than the
length of the grid, just as integration does. Apply this to `|W|²`, or to the squared
norm of `W(x) W(x+v)`. The base box alone bounds all the frequencies, with no condition
on the support of the input.
-/

namespace E773.Alias13
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

private theorem sum_grid_fourier {L : ℕ} {k : ℤ} (hk : |k| < (L : ℤ)) :
    (∑ j ∈ Finset.range L, fourier k (gridPt L j)) = if k = 0 then (L : ℂ) else 0 := by
  split_ifs with h
  · subst k
    simp only [fourier_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · let t : T := (((1 : ℝ) / L : ℝ) : T)
    have hL : 0 < L := by have := abs_nonneg k; omega
    have ht : addOrderOf t = L := AddCircle.addOrderOf_period_div hL
    have hn : k • t ≠ 0 := by
      intro hz
      have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz
      rw [ht] at hd
      exact h (Int.eq_zero_of_abs_lt_dvd hd hk)
    have hp : L • (k • t) = 0 := by
      rw [smul_comm L k, ← ht, addOrderOf_nsmul_eq_zero, smul_zero]
    have hg (j : ℕ) : gridPt L j = j • t := by
      simpa [gridPt, t] using AddCircle.natCast_div_mul_eq_nsmul (1 : ℝ) L (1 : ℝ) j
    have he (j : ℕ) : fourier k (gridPt L j) = e (k • t) ^ j := by
      change e (k • gridPt L j) = _
      rw [hg, smul_comm k j, TorsionKernel.e_nsmul]
    simp_rw [he]
    rw [geom_sum_eq (TorsionKernel.e_ne_one hn), ← TorsionKernel.e_nsmul, hp,
      TorsionKernel.e_zero, sub_self, zero_div]

private theorem integral_monomial (k : ℤ) :
    (∫ x : T, fourier k x) = if k = 0 then 1 else 0 := by
  split_ifs with h
  · subst k
    simp_rw [fourier_zero]
    simp [Measure.real, T]
  · exact integral_eq_zero_of_add_right_eq_neg (μ := volume) (fourier_add_half_inv_index h zero_lt_one)

private def poly {ι : Type*} (s : Finset ι) (a : ι → ℂ) (k : ι → ℤ) (x : T) : ℂ :=
  ∑ i ∈ s, a i * fourier (k i) x

private theorem sum_grid_poly {ι : Type*} {L : ℕ} (s : Finset ι) (a : ι → ℂ) (k : ι → ℤ)
    (hk : ∀ i ∈ s, |k i| < (L : ℤ)) :
    (∑ j ∈ Finset.range L, poly s a k (gridPt L j)) =
      (L : ℂ) * ∑ i ∈ s, if k i = 0 then a i else 0 := by
  unfold poly
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum, sum_grid_fourier (hk i hi)]
  split_ifs <;> simp [mul_comm]

private theorem integral_poly {ι : Type*} (s : Finset ι) (a : ι → ℂ) (k : ι → ℤ) :
    (∫ x : T, poly s a k x) = ∑ i ∈ s, if k i = 0 then a i else 0 := by
  unfold poly
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_monomial]
    split_ifs <;> simp
  · intro i _
    exact ((@fourier (1 : ℝ) (k i)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _

private theorem poly_mul {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → ℂ) (b : κ → ℂ)
    (k : ι → ℤ) (l : κ → ℤ) (x : T) :
    poly s a k x * poly t b l x = poly (s ×ˢ t) (fun p => a p.1 * b p.2)
      (fun p => k p.1 + l p.2) x := by
  simp only [poly, Finset.sum_product, Finset.sum_mul_sum, fourier_add]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem conj_poly {ι : Type*} (s : Finset ι) (a : ι → ℂ) (k : ι → ℤ) (x : T) :
    conj (poly s a k x) = poly s (fun i => conj (a i)) (fun i => -(k i)) x := by
  simp only [poly, map_sum, map_mul, fourier_neg]

private theorem poly_sq {ι : Type*} (s : Finset ι) (a : ι → ℂ) (k : ι → ℤ) (x : T) :
    ((‖poly s a k x‖ ^ 2 : ℝ) : ℂ) = poly (s ×ˢ s) (fun p => a p.1 * conj (a p.2))
      (fun p => k p.1 - k p.2) x := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', conj_poly, poly_mul]
  simp only [sub_eq_add_neg]

private theorem poly_shift {ι : Type*} (s : Finset ι) (a : ι → ℂ) (k : ι → ℤ) (x v : T) :
    poly s a k (x + v) = poly s (fun i => a i * fourier (k i) v) k x := by
  unfold poly
  refine Finset.sum_congr rfl fun i _ => ?_
  change a i * e (k i • (x + v)) = a i * e (k i • v) * e (k i • x)
  rw [zsmul_add, TorsionKernel.e_add]
  ring

private theorem quad_poly_sq {ι : Type*} {L : ℕ} (s : Finset ι) (a : ι → ℂ) (k : ι → ℤ)
    (hk : ∀ i ∈ s, ∀ j ∈ s, |k i - k j| < (L : ℤ)) :
    (∑ j ∈ Finset.range L, ‖poly s a k (gridPt L j)‖ ^ 2) =
      (L : ℝ) * ∫ x : T, ‖poly s a k x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, ← integral_complex_ofReal]
  simp_rw [poly_sq]
  rw [integral_poly]
  apply sum_grid_poly
  intro p hp
  exact hk _ (Finset.mem_product.mp hp).1 _ (Finset.mem_product.mp hp).2

private def wCoeff (N : ℕ) (z : RF) (h n : ℤ) : ℂ :=
  ((z (n + h) * z n / (N : ℝ) : ℝ) : ℂ)

private theorem W_as_poly (N : ℕ) (z : RF) (h : ℤ) (x : T) :
    W N z h x = poly (box N) (wCoeff N z h) (fun n => -n) x := by
  simp only [W, poly, wCoeff, Complex.ofReal_div, Complex.ofReal_natCast, Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  change _ * fourier (-n) x / (N : ℂ) = _
  ring

/-- Exact discrete Parseval on the length-`L` grid; there are no aliases for a single square
when `2*N < L`. The statement also holds for Lean's totalized division when `N = 0`. -/
theorem sum_grid_W_sq {N L : ℕ} (hL : 2 * N < L) (z : RF) (h : ℤ) :
    (∑ j ∈ Finset.range L, ‖W N z h (gridPt L j)‖ ^ 2) =
      (L : ℝ) / (N : ℝ) * l2sq N (fun n => z (n + h) * z n) := by
  have hb : ∀ p ∈ box N ×ˢ box N, |(-p.1) - (-p.2)| < (L : ℤ) := by
    intro p hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    simp only [box, Finset.mem_Icc] at hi hj
    exact abs_lt.mpr (by omega)
  have hs : (∑ j ∈ Finset.range L, ‖W N z h (gridPt L j)‖ ^ 2) =
      (L : ℝ) * ∑ n ∈ box N, (z (n + h) * z n / (N : ℝ)) ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    simp_rw [W_as_poly, poly_sq]
    rw [sum_grid_poly _ _ _ hb, Finset.sum_product]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [sub_eq_zero, neg_inj, Finset.sum_ite_eq, if_pos hn, wCoeff, Complex.conj_ofReal,
      sq, Complex.ofReal_mul]
  rw [hs]
  simp only [l2sq, mean, div_pow, ← Finset.sum_div]
  ring

/-- Exact quadrature for a translated pair of squared ambiguity amplitudes. Its frequencies
are differences of sums of two box frequencies, hence have absolute value at most `4*N`. -/
theorem quadW_pair {N L : ℕ} (hL : 4 * N < L) (z : RF) (h : ℤ) (v : T) :
    (∑ j ∈ Finset.range L, ‖W N z h (gridPt L j)‖ ^ 2 * ‖W N z h (gridPt L j + v)‖ ^ 2) =
      (L : ℝ) * ∫ x : T, ‖W N z h x‖ ^ 2 * ‖W N z h (x + v)‖ ^ 2 := by
  let s := box N ×ˢ box N
  let a := fun p : ℤ × ℤ => wCoeff N z h p.1 * (wCoeff N z h p.2 * fourier (-p.2) v)
  let k := fun p : ℤ × ℤ => -p.1 + -p.2
  have hp (x : T) : W N z h x * W N z h (x + v) = poly s a k x := by
    rw [W_as_poly N z h x, W_as_poly N z h (x + v), poly_shift, poly_mul]
  have hk : ∀ p ∈ s, ∀ q ∈ s, |k p - k q| < (L : ℤ) := by
    intro p hp q hq
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp hq
    simp only [box, Finset.mem_Icc] at hi hj hu hw
    dsimp [k]
    exact abs_lt.mpr (by omega)
  simpa only [← hp, norm_mul, mul_pow] using quad_poly_sq s a k hk

end
end E773.Alias13
