import FormalConjecturesUtil
/-! Elimination of a singular radial Gram coefficient from polynomial squared-radius cancellation. -/
noncomputable section
open scoped InnerProductSpace BigOperators
open Polynomial Chebyshev Finset Set
namespace HN508Radial

def HasChordCancel (f : ℝ → ℝ) : Prop :=
  ∀ (s : Finset (ℕ × ℕ)) (P : ℕ × ℕ → ℝ[X]),
    (∀ i ∈ s, 0 < (P i).natDegree) →
    (∀ i ∈ s, ∀ t ∈ Ioo (-1:ℝ) 1, 0 ≤ (P i).eval t) →
    ∀ ε > (0:ℝ), ∃ t ∈ Ioo (-1:ℝ) 1, ∑ i ∈ s, f (Real.sqrt ((P i).eval t)) < ε

private def cexpI (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
private theorem cnormI (x : ℝ) : ‖cexpI x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
private theorem cexpI_add (x y : ℝ) : cexpI (x+y) = cexpI x * cexpI y := by
  simp [cexpI, add_mul, Complex.exp_add]
private theorem cexpI_re (x : ℝ) : (cexpI x).re = Real.cos x := Complex.exp_ofReal_mul_I_re x

private def cloud (r t : ℝ) (j : ℕ) : ℂ := r * cexpI ((j:ℝ)*Real.arccos t)
private def chord (r : ℝ) (jl : ℕ × ℕ) : ℝ[X] :=
  C (2*r^2) * (1 - T ℝ ((jl.1:ℤ)-jl.2))
private lemma cloud_norm {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (j : ℕ) : ‖cloud r t j‖ = r := by
  simp [cloud, cnormI, Real.norm_eq_abs, abs_of_nonneg hr]
private lemma chord_eval (r : ℝ) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) (j l : ℕ) :
    (chord r (j,l)).eval t = ‖cloud r t j - cloud r t l‖^2 := by
  let a := Real.arccos t
  have he : ((j:ℝ)-l)*a+l*a=j*a := by ring
  have hsplit : cloud r t j - cloud r t l =
      ((r:ℂ) * cexpI (l*a)) * (cexpI (((j:ℝ)-l)*a) - 1) := by
    change (r:ℂ)*cexpI (j*a) - r*cexpI (l*a) = _
    rw [← he, cexpI_add]; ring
  have hcos := T_real_cos a ((j:ℤ)-(l:ℤ))
  rw [show Real.cos a=t from Real.cos_arccos ht.1 ht.2] at hcos
  simp only [Int.cast_sub, Int.cast_natCast] at hcos
  rw [hsplit, norm_mul, norm_mul, cnormI, mul_one, mul_pow,
    Complex.norm_sub_one_sq_eq_of_norm_eq_one (cnormI _), cexpI_re, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  simp only [chord, Polynomial.eval_mul, eval_C, eval_sub, eval_one, hcos]; ring
private lemma chord_deg {r : ℝ} (hr : 0<r) {j l : ℕ} (hne : j ≠ l) :
    0 < (chord r (j,l)).natDegree := by
  have hne' : (j:ℤ)-l ≠ 0 := by omega
  have htr : 0 < (T ℝ ((j:ℤ)-l)).natDegree := by
    simpa only [natDegree_T, Int.natAbs_pos] using hne'
  exact (show (chord r (j,l)).natDegree = (T ℝ ((j:ℤ)-l)).natDegree by
    rw [chord, natDegree_C_mul (by positivity), natDegree_sub_eq_right_of_natDegree_lt]
    rwa [natDegree_one]) ▸ htr

theorem singular_zero_of_chordCancel {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ℂ → H) (f : ℝ → ℝ) (hu : ∀ z w, ⟪u z,u w⟫_ℝ = f ‖z-w‖)
    (hc : HasChordCancel f) {r : ℝ} (hr : 0 < r) : f r = 0 := by
  have h0 : ‖u 0‖^2 = f 0 := by
    rw [← real_inner_self_eq_norm_sq, hu]; simp
  have hp0 : 0 ≤ f 0 := h0 ▸ sq_nonneg _
  have hn (n : ℕ) : ((n:ℝ) * f r)^2 ≤ ((n:ℝ)*f 0+1)*f 0 := by
    let S := (range n) ×ˢ (range n)
    let B := S.filter fun ij => ij.1 ≠ ij.2
    rcases hc B (chord r) (fun i hi => chord_deg hr (mem_filter.mp hi).2)
      (fun i _ t ht => (chord_eval r (Ioo_subset_Icc_self ht) i.1 i.2).symm ▸ sq_nonneg _) 1
      zero_lt_one with ⟨t, ht, hsum⟩
    let v := cloud r t
    have hv (i : ℕ × ℕ) : Real.sqrt ((chord r i).eval t) = ‖v i.1 - v i.2‖ := by
      rw [chord_eval r (Ioo_subset_Icc_self ht), Real.sqrt_sq (norm_nonneg _)]
    simp only [hv] at hsum
    let V := ∑ j ∈ range n, u (v j)
    have hIP : ⟪V,u 0⟫_ℝ = n*f r := by
      simp [V,sum_inner,hu,v,cloud_norm hr.le,nsmul_eq_mul]
    have hVS : ‖V‖^2 = ∑ i ∈ S, f ‖v i.1-v i.2‖ := by
      rw [←real_inner_self_eq_norm_sq]
      change ⟪∑ j ∈ range n, u (v j), ∑ j ∈ range n, u (v j)⟫_ℝ = _
      rw [sum_inner]; simp_rw [inner_sum, hu]
      simp only [S, Finset.sum_product]
    have hdiag : ∑ i ∈ S with ¬(i.1≠i.2), f ‖v i.1-v i.2‖ = n*f 0 := by
      simp only [not_not, sum_filter,S,Finset.sum_product]
      simp
      trans ∑ _ ∈ range n, f 0
      · exact sum_congr rfl (fun i hi => if_pos (mem_range.mp hi))
      · simp
    have hVs : ‖V‖^2 ≤ (n:ℝ)*f 0+1 := by
      rw [hVS, ←sum_filter_add_sum_filter_not S (fun i => i.1≠i.2), hdiag]
      change (∑ i ∈ B, f ‖v i.1-v i.2‖) + _ ≤ _
      linarith
    calc
      ((n:ℝ)*f r)^2 = |⟪V,u 0⟫_ℝ|^2 := by rw [hIP,sq_abs]
      _ ≤ (‖V‖*‖u 0‖)^2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm V _) 2
      _ ≤ ((n:ℝ)*f 0+1)*f 0 := by rw [mul_pow,h0]; gcongr
  by_contra hne
  have hpos : 0 < (f r)^2 := sq_pos_of_ne_zero hne
  obtain ⟨n,hn'⟩ := exists_nat_gt ((f 0 ^ 2 + f 0) / (f r)^2 + 1)
  have h1 : 1 ≤ (n:ℝ) := by
    have : 0 ≤ (f 0 ^ 2 + f 0) / (f r)^2 := by positivity
    linarith
  have hg : (f 0 ^ 2 + f 0) / (f r)^2 < (n:ℝ) := by linarith
  have hbad := mul_lt_mul_of_pos_left (div_lt_iff₀ hpos|>.mp hg) (by linarith : 0 < (n:ℝ))
  have hmore : f 0 ≤ (n:ℝ)*f 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hp0]
  nlinarith [hn n]
end HN508Radial
