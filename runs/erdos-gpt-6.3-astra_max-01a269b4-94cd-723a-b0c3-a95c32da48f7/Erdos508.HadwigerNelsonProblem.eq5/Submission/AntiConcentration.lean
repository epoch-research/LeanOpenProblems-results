import Submission.Prediction

/-!
# Anti-concentration along the Gaussian rotation

The binary sums of powers of `rho` are distinct: a collision would exhibit
`rho` as an algebraic integer. This makes the terms in the expansion of a
product of character sums orthogonal.
-/

open MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
namespace HN.Harm

/-- The trace of `rho` is rational but not an integer. -/
private lemma rho_not_integral : ¬ IsIntegral ℤ rho := by
  intro h
  have hc : IsIntegral ℤ (rho : ℂ) := map_isIntegral_int (algebraicClosure ℚ ℂ).val h
  have he : algebraMap ℚ ℂ (6 / 5) = (rho : ℂ) + conj (rho : ℂ) := by
    rw [rho]
    push_cast
    simp [map_ofNat]
    ring
  have hq : IsIntegral ℤ (6 / 5 : ℚ) := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp
    rw [he]
    exact hc.add (map_isIntegral_int (starRingEnd ℂ) hc)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  change (m : ℚ) = 6 / 5 at hm
  have hm' : m * 5 = 6 := by
    exact_mod_cast (eq_div_iff (by norm_num : (5 : ℚ) ≠ 0)).mp hm
  omega

/-- A highest differing digit gives a monic polynomial over `ℤ`. -/
private lemma leading_digit_ne {n : ℕ} {s t : Finset ℕ} (hs : s ⊆ range n) (ht : t ⊆ range n) :
    rho ^ n + (∑ j ∈ s, rho ^ j) ≠ ∑ j ∈ t, rho ^ j := by
  intro he
  apply rho_not_integral
  let p (u : Finset ℕ) := ∑ j ∈ u, (Polynomial.X : Polynomial ℤ) ^ j
  have hd (u : Finset ℕ) (hu : u ⊆ range n) : (p u).degree < n := by
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_)
    intro j hj
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (mem_range.mp (hu hj))
  refine ⟨Polynomial.X ^ n + (p s - p t), Polynomial.monic_X_pow_add
    ((Polynomial.degree_sub_le _ _).trans_lt (max_lt (hd s hs) (hd t ht))), ?_⟩
  rw [← Polynomial.aeval_def]
  simp only [p, map_add, map_sub, map_sum, map_pow, Polynomial.aeval_X]
  rw [← add_sub_assoc, he, sub_self]

private lemma binary_sum_inj {n : ℕ} {s t : Finset ℕ} (hs : s ⊆ range n) (ht : t ⊆ range n)
    (he : (∑ j ∈ s, rho ^ j) = ∑ j ∈ t, rho ^ j) : s = t := by
  induction n generalizing s t with
  | zero => simp_all
  | succ n ih =>
    have hs' := erase_subset_erase n hs
    have ht' := erase_subset_erase n ht
    rw [range_add_one, erase_insert notMem_range_self] at hs' ht'
    by_cases hsn : n ∈ s
    · rw [← add_sum_erase s _ hsn] at he
      by_cases htn : n ∈ t
      · rw [← add_sum_erase t _ htn] at he
        rw [← insert_erase hsn, ih hs' ht' (add_left_cancel he), insert_erase htn]
      · rw [erase_eq_of_notMem htn] at ht'
        exact (leading_digit_ne hs' ht' he).elim
    · rw [erase_eq_of_notMem hsn] at hs'
      by_cases htn : n ∈ t
      · rw [← add_sum_erase t _ htn] at he
        exact (leading_digit_ne ht' hs' he.symm).elim
      · rw [erase_eq_of_notMem htn] at ht'
        exact ih hs' ht' he

private def binaryFreq (z : A) (s : Finset ℕ) : A := z * ∑ j ∈ s, rho ^ j

private def charProd (z : A) (N : ℕ) (χ : X) : ℂ :=
  ∏ j ∈ range N, (1 + ev (z * rho ^ j) χ)

private lemma prod_ev_eq (z : A) (χ : X) (s : Finset ℕ) :
    (∏ j ∈ s, ev (z * rho ^ j) χ) = ev (binaryFreq z s) χ := by
  unfold binaryFreq
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [prod_insert hj, sum_insert hj, mul_add, ev_add, ih]

private lemma charProd_sq (z : A) (N : ℕ) (χ : X) :
    (↑(‖charProd z N χ‖ ^ 2) : ℂ) =
      ∑ s ∈ (range N).powerset, ∑ t ∈ (range N).powerset,
        ev (binaryFreq z s - binaryFreq z t) χ := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', charProd, prod_one_add]
  simp only [prod_ev_eq, map_sum, sum_mul_sum, ev_sub]

/-- Translating by a fixed character preserves the vanishing of the nonzero
Fourier coefficients. Hence only the diagonal terms contribute. -/
private lemma integral_charProd_sq {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → X) (hf : Measurable f)
    (h0 : ∀ a : A, a ≠ 0 → (∫ w, ev a (f w) ∂μ) = 0) (z : A) (hz : z ≠ 0)
    (N : ℕ) (χ : X) :
    (∫ w, ‖charProd z N (f w / χ)‖ ^ 2 ∂μ) = (2 : ℝ) ^ N := by
  have hi (a : A) : Integrable (fun w => ev a (f w / χ)) μ :=
    .of_bound ((continuous_ev a).measurable.comp (hf.div_const χ)).aestronglyMeasurable 1
      (.of_forall fun w => (ev_norm a _).le)
  have hz' (a : A) (ha : a ≠ 0) : (∫ w, ev a (f w / χ) ∂μ) = 0 := by
    simp_rw [ev_div, integral_mul_const, h0 a ha, zero_mul]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [charProd_sq]
  rw [integral_finsetSum]
  · calc
      _ = ∑ _s ∈ (range N).powerset, (1 : ℂ) := by
        refine sum_congr rfl fun s hs => ?_
        rw [integral_finsetSum _ (fun t _ => hi (binaryFreq z s - binaryFreq z t)),
          sum_eq_single_of_mem s hs]
        · simp
        · intro t ht hts
          apply hz'
          intro he
          exact hts (binary_sum_inj (mem_powerset.mp ht) (mem_powerset.mp hs)
            (mul_left_cancel₀ hz (sub_eq_zero.mp he).symm))
      _ = _ := by simp [card_powerset]
  · exact fun s _ => integrable_finsetSum _ fun t _ => hi (binaryFreq z s - binaryFreq z t)

/-- One nearby observation gives a large factor by the parallelogram law. -/
private lemma factor_ge (a : A) (χ ψ : X) (h : dist (ev a χ) (ev a ψ) ≤ 1 / 2) :
    3 ≤ ‖1 + ev a (ψ / χ)‖ ^ 2 := by
  have he : ev a (ψ / χ) = ev a ψ / ev a χ := by
    rw [ev, AddChar.div_apply', Circle.coe_div]
    rfl
  have hv : ev a χ ≠ 0 := Circle.coe_ne_zero _
  have hs : ‖1 - ev a (ψ / χ)‖ ≤ 1 / 2 := by
    rw [he, one_sub_div hv, norm_div, ev_norm, div_one, ← dist_eq_norm_sub]
    exact h
  have hp := parallelogram_law_with_norm ℂ (1 : ℂ) (ev a (ψ / χ))
  rw [norm_one, ev_norm] at hp
  linarith [pow_le_pow_left₀ (norm_nonneg _) hs 2]

private lemma charProd_sq_ge (z : A) (N : ℕ) (χ ψ : X)
    (h : ∀ j : ℕ, j < N → dist (ev (z * rho ^ j) χ) (ev (z * rho ^ j) ψ) ≤ 1 / 2) :
    (3 : ℝ) ^ N ≤ ‖charProd z N (ψ / χ)‖ ^ 2 := by
  rw [charProd, norm_prod, ← prod_pow]
  calc
    _ = ∏ _j ∈ range N, (3 : ℝ) := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) fun j hj =>
      factor_ge _ _ _ (h j (mem_range.mp hj))

/-- Exponential small-ball bound for the first `N` rotated character values. -/
theorem rare_ball {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → X) (hf : Measurable f)
    (h0 : ∀ z : A, z ≠ 0 → (∫ w, ev z (f w) ∂μ) = 0) (z : A) (hz : z ≠ 0)
    (N : ℕ) (B : Set Ω) (hB : MeasurableSet B)
    (hdiam : ∀ x ∈ B, ∀ y ∈ B, ∀ j : ℕ, j < N →
      dist (ev (z * rho ^ j) (f x)) (ev (z * rho ^ j) (f y)) ≤ (1/2 : ℝ)) :
    μ.real B ≤ (2/3 : ℝ) ^ N := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [measureReal_empty]
    positivity
  have hi := integral_charProd_sq μ f hf h0 z hz N (f x)
  have hint : Integrable (fun w => ‖charProd z N (f w / f x)‖ ^ 2) μ :=
    .of_integral_ne_zero (by rw [hi]; positivity)
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc
    _ = ∫ w, B.indicator (fun _ => (3 : ℝ) ^ N) w ∂μ := by
      rw [integral_indicator_const _ hB, smul_eq_mul]
    _ ≤ ∫ w, ‖charProd z N (f w / f x)‖ ^ 2 ∂μ := by
      refine integral_mono ((integrable_const _).indicator hB) hint ?_
      intro y
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        exact charProd_sq_ge z N _ _ (hdiam x hx y hy)
      · rw [Set.indicator_of_notMem hy]
        exact sq_nonneg _
    _ = _ := hi

end HN.Harm
