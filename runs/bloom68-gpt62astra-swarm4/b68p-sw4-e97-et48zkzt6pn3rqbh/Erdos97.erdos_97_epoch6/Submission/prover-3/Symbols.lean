import Submission.SymbolRoots
import Submission.Closure

/-! # The four closed words and their unit symbols

The certified dyadic bounds and unit norm come from `SymbolRoots`.
The eight-factor polynomial identity follows from the factorization of
the corresponding monic quartic into its four isolated roots. -/

namespace E97
open SymbolCert
noncomputable section
/-- In each word the four upper unit symbols are followed, in order,
by their conjugates. -/
def U (f : Fin 4) : Fin 8 → ℂ :=
  Fin.append (upper f) (fun i => (starRingEnd ℂ) (upper f i))

theorem u_norm (f : Fin 4) (j : Fin 8) : ‖U f j‖ = 1 := by
  have hu (i : Fin 4) : ‖upper f i‖ = 1 := by simp [Complex.norm_def, upper_normSq]
  refine Fin.addCases (m := 4) (n := 4) ?_ ?_ j <;> intro i <;>
    simp only [U, Fin.append_left, Fin.append_right, Complex.norm_conj, hu]

theorem ur_bound (f : Fin 4) (j : Fin 8) : |(U f j).re * 2^600 - (urNum f j : ℝ)| ≤ 1 := by
  refine Fin.addCases (m := 4) (n := 4) ?_ ?_ j <;> intro i
  · simpa only [U, Fin.append_left] using (upper_bounds f i).1
  · simpa only [U, Fin.append_right, Complex.conj_re, (table_mirror f i).1] using
      (upper_bounds f i).1

theorem ui_bound (f : Fin 4) (j : Fin 8) : |(U f j).im * 2^600 - (uiNum f j : ℝ)| ≤ 1 := by
  refine Fin.addCases (m := 4) (n := 4) ?_ ?_ j <;> intro i
  · simpa only [U, Fin.append_left] using (upper_bounds f i).2
  · simpa only [U, Fin.append_right, Complex.conj_im, (table_mirror f i).2,
      Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm (uiNum f (i.castAdd 4) : ℝ)] using (upper_bounds f i).2
open Polynomial

/-- The unscaled root quartic; its fourth coefficient is 1, since the
two fourth-degree terms in the square bracket cancel. -/
private def Qval {K : Type*} [CommRing K] (aa bb q y : K) : K :=
  let A := (y+aa)*(y+bb)
  A^2 - q*((4*A+1)^2-16*A*y^2)

private def qpar (f : Fin 4) : ℝ := ((oddPar f : ℝ)/4)^2 * rho^4

private theorem rho_eq : rho = 1 / (R : ℝ) := by norm_num [rho, eps, R]

private theorem scaled_quart (s r m n : ℝ) (hs : s ≠ 0) (hr : r ≠ 0) :
    Qval (1-1/r) (1-4*(1/r)) ((m/4)^2*(1/r)^4) (-((s*r-n)/(s*r))) =
      quart s r m n / (16*r^4*(s*r)^4) := by
  unfold Qval quart
  dsimp only
  field_simp
  ring

private theorem upper_root (f i : Fin 4) : Qval a b (qpar f) (-(upper f i).re) = 0 := by
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast (show S ≠ 0 by decide +kernel)
  have hr : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by decide +kernel)
  simp only [upper, den, Int.cast_mul, a, b, qpar, rho_eq, scaled_quart _ _ _ _ hs hr,
    (coord_spec f i).2, zero_div]

private def rootY (f i : Fin 4) : ℂ := -((upper f i).re : ℂ)

private theorem rootY_inj (f : Fin 4) : Function.Injective (rootY f) := by
  intro i j he
  have h : (upper f i).re = (upper f j).re := Complex.ofReal_injective (neg_inj.mp he)
  change (den - coord f i) / den = (den - coord f j) / den at h
  apply coord_injective f
  have h' := (div_left_inj' den_pos.ne').mp h
  linarith only [h']

private def Qpoly (f : Fin 4) : ℂ[X] := Qval (C (a : ℂ)) (C (b : ℂ)) (C (qpar f : ℂ)) X

private theorem eval_Qpoly (f : Fin 4) (y : ℂ) :
    (Qpoly f).eval y = Qval (a : ℂ) (b : ℂ) (qpar f : ℂ) y := by
  simp [Qpoly, Qval]

private theorem root_Qpoly (f i : Fin 4) : (Qpoly f).IsRoot (rootY f i) := by
  rw [IsRoot.def, eval_Qpoly]
  dsimp only [Qval, rootY]
  exact_mod_cast (show _ from upper_root f i)

/-- Explicit degree-three tail of `Qpoly` after the cancellation. -/
private def tailQ (aa bb q : ℂ) : ℂ[X] :=
  let L := C (aa+bb)*X + C (aa*bb)
  let A := X^2+L
  (2*X^2+L)*L - C q*(1+8*A+16*A*L)

private theorem Qpoly_eq (f : Fin 4) : Qpoly f = X^4 + tailQ (a : ℂ) (b : ℂ) (qpar f : ℂ) := by
  simp only [Qpoly, Qval, tailQ, map_add, map_mul]
  ring

private theorem factor_quartic (f : Fin 4) : Qpoly f = ∏ i : Fin 4, (X - C (rootY f i)) := by
  have ht : (tailQ (a : ℂ) (b : ℂ) (qpar f : ℂ)).degree < 4 := by
    dsimp only [tailQ]
    compute_degree
    norm_num
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _)
  · rw [Qpoly_eq]; exact monic_X_pow_add ht
  · exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C (rootY_inj f))
      fun i => dvd_iff_isRoot.mpr (root_Qpoly f i)
  · rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin, Qpoly_eq]
    dsimp only [tailQ]
    compute_degree

/-- Exact closure of each eight-symbol word in the cubic quotient. -/
theorem closure (f : Fin 4) : H ∣ (∏ j : Fin 8, (1 + C (U f j) * X)) - 1 := by
  let x (i : Fin 4) : ℂ := (upper f i).re
  have ha (i : Fin 4) : U f (i.castAdd 4) + U f (i.natAdd 4) = 2*x i := by
    simp only [U, Fin.append_left, Fin.append_right, Complex.add_conj, Complex.ofReal_mul,
      Complex.ofReal_ofNat, x]
  have hm (i : Fin 4) : U f (i.castAdd 4) * U f (i.natAdd 4) = 1 := by
    simp only [U, Fin.append_left, Fin.append_right, Complex.mul_conj, upper_normSq,
      Complex.ofReal_one]
  rw [quad_product_eight (U f) x ha hm]
  have hq := factor_quartic f
  simp only [Qpoly, Qval, rootY, map_neg, sub_neg_eq_add] at hq
  simpa only [H, h2, h1, h0, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    quartic_homogenize (a : ℂ) (b : ℂ) (qpar f : ℂ) x hq

end
end E97
