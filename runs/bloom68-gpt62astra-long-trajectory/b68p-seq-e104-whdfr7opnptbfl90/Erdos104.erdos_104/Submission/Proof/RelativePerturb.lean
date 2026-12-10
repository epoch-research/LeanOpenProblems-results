import Mathlib

/-!
# Critical approximation over a real coefficient field

If `f` has total degree at most `D`, take `n = 2 * D + 2` and minimize
`n * (t + 1) * f(x) + ∑ i, x i ^ n`. Comparison with a zero of `f` puts the
minimizers in a common compact box. Their critical equations use polynomials
`-pderiv i f` over the original field, of degree strictly less than `n - 1`.
-/

namespace Audit104.QuantTransfer

noncomputable section

open MvPolynomial Filter Set
open scoped BigOperators Topology

section Auxiliary

variable {K ι : Type}

/-- In the monomial expansion each differentiated exponent vector is bounded
by the original one, including when differentiation kills the monomial. -/
private theorem totalDegree_pderiv_le [CommSemiring K] (f : MvPolynomial ι K) (i : ι) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [pderiv_monomial]
  calc
    _ ≤ (m - Finsupp.single i 1).degree := totalDegree_monomial_le _ _
    _ ≤ m.degree := Finsupp.degree_mono tsub_le_self
    _ ≤ f.totalDegree := le_totalDegree hm

variable [Field K] [Algebra K ℝ]

private theorem continuous_aeval_real (p : MvPolynomial ι K) :
    Continuous fun x : ι → ℝ ↦ aeval x p := by
  simpa only [aeval_def, eval_map] using (p.map (algebraMap K ℝ)).continuous_eval

/-- The derivative on a line that varies just coordinate `i`. -/
private theorem hasDerivAt_update [DecidableEq ι] (p : MvPolynomial ι K) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ ↦ aeval (Function.update x i s) p) (aeval x (pderiv i p)) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [aeval_C, pderiv_C, map_zero] using hasDerivAt_const (x i) (algebraMap K ℝ c)
  | add p q hp hq => simpa only [map_add] using! hp.add hq
  | mul_X p j hp =>
    have hX : HasDerivAt (fun s : ℝ ↦ aeval (Function.update x i s) (X j : MvPolynomial ι K))
        (aeval x (pderiv i (X j : MvPolynomial ι K))) (x i) := by
      by_cases h : j = i
      · subst j
        simpa only [aeval_X, Function.update_self, pderiv_X_self, map_one] using
          hasDerivAt_id' (x i)
      · simpa only [aeval_X, Function.update_of_ne h, pderiv_X_of_ne h, map_zero] using
          hasDerivAt_const (x i) (x j)
    simpa only [pderiv_mul, map_add, map_mul, Function.update_eq_self] using! hp.mul hX

variable [Fintype ι]

private def perturbed (f : MvPolynomial ι K) (n t : ℕ) : MvPolynomial ι K :=
  C ((n : K) * ((t : K) + 1)) * f + ∑ j : ι, X j ^ n

private theorem aeval_perturbed (f : MvPolynomial ι K) (n t : ℕ) (x : ι → ℝ) :
    aeval x (perturbed f n t) = (n : ℝ) * ((t : ℝ) + 1) * aeval x f + ∑ j, x j ^ n := by
  simp only [perturbed, map_add, map_mul, map_natCast, map_one, map_sum, map_pow, aeval_X]

private theorem critical_of_min [DecidableEq ι] (f : MvPolynomial ι K) (n t : ℕ) (hn : 0 < n)
    (u : ι → ℝ) (hu : ∀ y : ι → ℝ, aeval u (perturbed f n t) ≤ aeval y (perturbed f n t))
    (i : ι) :
    u i ^ (n - 1) = ((t : ℝ) + 1) * aeval u (-pderiv i f) := by
  let p := perturbed f n t
  have hmin : IsLocalMin (fun s : ℝ ↦ aeval (Function.update u i s) p) (u i) :=
    Eventually.of_forall fun s ↦ by
      simpa only [Function.update_eq_self] using hu (Function.update u i s)
  have hz := hmin.hasDerivAt_eq_zero (hasDerivAt_update p u i)
  have hsum : pderiv i (∑ j : ι, (X j : MvPolynomial ι K) ^ n) =
      (n : MvPolynomial ι K) * X i ^ (n - 1) := by
    rw [map_sum, Finset.sum_eq_single i]
    · rw [pderiv_pow, pderiv_X_self, mul_one]
    · intro j _ hj
      rw [pderiv_pow, pderiv_X_of_ne hj, mul_zero]
    · simp
  have hz' : (n : ℝ) * ((t : ℝ) + 1) * aeval u (pderiv i f) + n * u i ^ (n - 1) = 0 := by
    simpa [p, perturbed, pderiv_C_mul, hsum] using hz
  rw [mul_assoc, ← mul_add] at hz'
  have he := (mul_eq_zero.mp hz').resolve_left (by positivity : (n : ℝ) ≠ 0)
  rw [map_neg, mul_neg, eq_neg_iff_add_eq_zero, add_comm]
  exact he

private def powerBox (c : ℝ) : Set (ι → ℝ) := Icc (fun _ ↦ -(c + 1)) (fun _ ↦ c + 1)

private theorem mem_powerBox {n : ℕ} (hn : Even n) (hn' : 0 < n) {c : ℝ} (x : ι → ℝ)
    (hx : ∑ j, x j ^ n ≤ c) : x ∈ powerBox c := by
  have hnon (j : ι) := hn.pow_nonneg (x j)
  have hc : 0 ≤ c := le_trans (Finset.sum_nonneg fun j _ ↦ hnon j) hx
  have habs (i : ι) : |x i| ≤ c + 1 := by
    rcases le_total |x i| 1 with hi | hi
    · linarith
    · have hpow := le_self_pow₀ hi hn'.ne'
      rw [hn.pow_abs] at hpow
      have hle := (Finset.single_le_sum (fun j _ ↦ hnon j) (Finset.mem_univ i)).trans hx
      linarith
  exact ⟨fun i ↦ (abs_le.mp (habs i)).1, fun i ↦ (abs_le.mp (habs i)).2⟩

private theorem exists_perturbed_min (f : MvPolynomial ι K) (hf : ∀ x : ι → ℝ, 0 ≤ aeval x f)
    (x₀ : ι → ℝ) (hx₀ : aeval x₀ f = 0) (n t : ℕ) (hn : Even n) (hn' : 0 < n) :
    ∃ u ∈ powerBox (∑ j, x₀ j ^ n),
      (∀ y : ι → ℝ, aeval u (perturbed f n t) ≤ aeval y (perturbed f n t)) ∧
      aeval u f ≤ (∑ j, x₀ j ^ n) / ((t : ℝ) + 1) := by
  let c := ∑ j, x₀ j ^ n
  let p := perturbed f n t
  have hp₀ : aeval x₀ p = c := by simp [p, c, aeval_perturbed, hx₀]
  have hbox {y : ι → ℝ} (hy : aeval y p ≤ c) : y ∈ powerBox c := by
    apply mem_powerBox hn hn'
    rw [aeval_perturbed] at hy
    have hnon : 0 ≤ (n : ℝ) * ((t : ℝ) + 1) * aeval y f := mul_nonneg (by positivity) (hf y)
    linarith
  have hK : IsCompact (powerBox (ι := ι) c) := isCompact_Icc
  obtain ⟨u, hu, hmin⟩ :=
    hK.exists_isMinOn ⟨x₀, hbox hp₀.le⟩ (continuous_aeval_real p).continuousOn
  have hcomp := (isMinOn_iff.mp hmin x₀ (hbox hp₀.le)).trans hp₀.le
  refine ⟨u, hu, ?_, ?_⟩
  · intro y
    by_cases hy : aeval y p ≤ c
    · exact isMinOn_iff.mp hmin y (hbox hy)
    · exact hcomp.trans (le_of_not_ge hy)
  · apply (le_div_iff₀ (by positivity : (0 : ℝ) < (t : ℝ) + 1)).mpr
    rw [aeval_perturbed] at hcomp
    have hsum : 0 ≤ ∑ i, u i ^ n := Finset.sum_nonneg fun i _ ↦ hn.pow_nonneg (u i)
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    have hle := mul_le_mul_of_nonneg_right hn₁
      (mul_nonneg (by positivity : 0 ≤ (t : ℝ) + 1) (hf u))
    linarith only [hcomp, hsum, hle]

end Auxiliary

/-- Critical approximants over `K` at the prescribed odd exponent `2 * D + 1`,
with a single convergent subsequence whose limit is a zero of `f`. -/
theorem critical_approx_degree {K ι : Type} [Field K] [Algebra K ℝ] [Fintype ι] [DecidableEq ι]
    (f : MvPolynomial ι K) (D : ℕ) (hD : f.totalDegree ≤ D)
    (hf : ∀ x : ι → ℝ, 0 ≤ MvPolynomial.aeval x f) (x₀ : ι → ℝ)
    (hx₀ : MvPolynomial.aeval x₀ f = 0) :
    ∃ (g : ι → MvPolynomial ι K) (u : ℕ → ι → ℝ) (z : ι → ℝ),
      (∀ i, (g i).totalDegree < 2 * D + 1) ∧
      (∀ t i, u t i ^ (2 * D + 1) = ((t : ℝ) + 1) * MvPolynomial.aeval (u t) (g i)) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (u ∘ φ) Filter.atTop (nhds z)) ∧
      MvPolynomial.aeval z f = 0 := by
  let g (i : ι) := -pderiv i f
  let d := 2 * D + 1
  have hg (i : ι) : (g i).totalDegree < d := by
    dsimp only [g, d]
    rw [totalDegree_neg]
    exact (totalDegree_pderiv_le f i).trans_lt (by omega)
  have heven : Even (d + 1) := ⟨D + 1, by dsimp only [d]; omega⟩
  let c := ∑ j, x₀ j ^ (d + 1)
  choose u hu hmin hbound using fun t : ℕ ↦
    exists_perturbed_min f hf x₀ hx₀ (d + 1) t heven (Nat.succ_pos _)
  have hK : IsCompact (powerBox (ι := ι) c) := isCompact_Icc
  obtain ⟨z, _, φ, hφ, hz⟩ := hK.tendsto_subseq hu
  refine ⟨g, u, z, hg, ?_, ⟨φ, hφ, hz⟩, ?_⟩
  · intro t i
    simpa only [Nat.add_one_sub_one, g] using
      critical_of_min f (d + 1) t (Nat.succ_pos _) (u t) (hmin t) i
  · have hlim : Tendsto (fun t : ℕ ↦ c / ((t : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [← mul_div_assoc, mul_one, mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
    have hzero : Tendsto (fun t ↦ aeval (u t) f) atTop (𝓝 0) :=
      squeeze_zero (fun t ↦ hf (u t)) hbound hlim
    exact tendsto_nhds_unique ((continuous_aeval_real f).continuousAt.tendsto.comp hz)
      (hzero.comp hφ.tendsto_atTop)

end

end Audit104.QuantTransfer
