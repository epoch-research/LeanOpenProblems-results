import FormalConjecturesUtil

/-! Elementary growth estimates for eventually positive integer polynomials. -/

open Filter Polynomial
open scoped Topology

namespace Erdos975.PolynomialGrowth

private theorem real_cast_injective : Function.Injective (Int.castRingHom ℝ) :=
  Int.cast_injective

private theorem real_cast_apply (z : ℤ) : (Int.castRingHom ℝ) z = (z : ℝ) := rfl

private theorem real_map_eval (f : ℤ[X]) (n : ℕ) :
    (f.map (Int.castRingHom ℝ)).eval (n : ℝ) = (Int.castRingHom ℝ) (f.eval (n : ℤ)) :=
  Polynomial.eval_natCast_map (Int.castRingHom ℝ) f n

/-- Eventual positivity forces a positive leading coefficient for a nonconstant polynomial. -/
theorem leadingCoeff_pos_of_eventually_pos (f : ℤ[X]) (hd : 0 < f.natDegree)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ)) : 0 < f.leadingCoeff := by
  let P := f.map (Int.castRingHom ℝ)
  have hdP : 0 < P.natDegree := by
    simpa only [P, natDegree_map_eq_of_injective real_cast_injective] using hd
  by_contra h
  have hneg : P.leadingCoeff ≤ 0 := by
    simp only [P, leadingCoeff_map_of_injective real_cast_injective, real_cast_apply]
    exact_mod_cast le_of_not_gt h
  have ht := (P.tendsto_atBot_of_leadingCoeff_nonpos
    (natDegree_pos_iff_degree_pos.mp hdP) hneg).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  obtain ⟨n, hposn, hnegn⟩ := (hpos.and (ht.eventually_lt_atBot 0)).exists
  have hp : (0 : ℝ) < P.eval (n : ℝ) := by
    rw [real_map_eval]
    simp only [real_cast_apply]
    exact_mod_cast hposn
  exact (not_lt_of_ge hp.le) hnegn

/-- Evaluation divided by its leading power tends to the leading coefficient. -/
theorem eval_div_pow_tendsto (f : ℤ[X]) (hf : f ≠ 0) :
    Tendsto (fun n : ℕ => (Int.castRingHom ℝ) (f.eval (n : ℤ)) /
      (n : ℝ) ^ f.natDegree) atTop (𝓝 (f.leadingCoeff : ℝ)) := by
  let P := f.map (Int.castRingHom ℝ)
  have hP : P ≠ 0 := by
    intro h
    apply hf
    apply Polynomial.map_injective (Int.castRingHom ℝ) real_cast_injective
    simpa only [Polynomial.map_zero] using h
  have hdP : P.natDegree = f.natDegree := natDegree_map_eq_of_injective real_cast_injective f
  have hdeg : P.degree = (X ^ f.natDegree : ℝ[X]).degree := by
    rw [degree_eq_natDegree hP, degree_X_pow, hdP]
  have ht := (P.div_tendsto_atTop_leadingCoeff_div_of_degree_eq
    (X ^ f.natDegree : ℝ[X]) hdeg).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  simpa only [Function.comp_def, P, real_map_eval, eval_pow, eval_X,
    leadingCoeff_X_pow, div_one, leadingCoeff_map_of_injective real_cast_injective,
    real_cast_apply] using ht

/-- In degree at least two, twice the eventual positive value dominates the input square. -/
theorem eventually_sq_le_twice_toNat (f : ℤ[X]) (hd : 2 ≤ f.natDegree)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ)) :
    ∀ᶠ n : ℕ in atTop, n ^ 2 ≤ 2 * (f.eval (n : ℤ)).toNat := by
  have hdpos : 0 < f.natDegree := by omega
  have hf : f ≠ 0 := by intro h; simp [h] at hd
  have hlc := leadingCoeff_pos_of_eventually_pos f hdpos hpos
  have hlcr : (1 : ℝ) ≤ f.leadingCoeff := by exact_mod_cast hlc
  have hb : (1 / 2 : ℝ) < (f.leadingCoeff : ℝ) := by linarith
  have he := (eval_div_pow_tendsto f hf).eventually (lt_mem_nhds hb)
  filter_upwards [hpos, he, eventually_ge_atTop (1 : ℕ)] with n hn hratio hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hpow : (0 : ℝ) < (n : ℝ) ^ f.natDegree := pow_pos hnpos _
  have hval := (lt_div_iff₀ hpow).mp hratio
  have hsq : n ^ 2 ≤ n ^ f.natDegree := Nat.pow_le_pow_right (by omega) hd
  have hcast : (Int.castRingHom ℝ) (f.eval (n : ℤ)) =
      ((f.eval (n : ℤ)).toNat : ℝ) := by
    have hc := congrArg (Int.castRingHom ℝ) (Int.toNat_of_nonneg hn.le)
    simpa only [map_natCast] using hc.symm
  rw [hcast] at hval
  have hsqR : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ f.natDegree := by exact_mod_cast hsq
  have hfinal : (n : ℝ) ^ 2 ≤ 2 * ((f.eval (n : ℤ)).toNat : ℝ) := by linarith
  exact_mod_cast hfinal

/-- A polynomial of degree at most two is bounded above by a constant times `(n+1)^2`. -/
theorem exists_quadratic_bound (f : ℤ[X]) (hd : f.natDegree ≤ 2) :
    ∃ A : ℕ, 0 < A ∧ ∀ n : ℕ, (f.eval (n : ℤ)).toNat ≤ A * (n + 1) ^ 2 := by
  let A := (f.coeff 0).natAbs + (f.coeff 1).natAbs + (f.coeff 2).natAbs + 1
  refine ⟨A, by dsimp [A]; omega, ?_⟩
  intro n
  have he : f.eval (n : ℤ) = f.coeff 0 + f.coeff 1 * n + f.coeff 2 * n ^ 2 := by
    rw [Polynomial.eval_eq_sum_range' (show f.natDegree < 3 by omega)]
    simp [Finset.sum_range_succ]
  have h0 : f.coeff 0 ≤ (f.coeff 0).natAbs := Int.le_natAbs
  have h1 : f.coeff 1 ≤ (f.coeff 1).natAbs := Int.le_natAbs
  have h2 : f.coeff 2 ≤ (f.coeff 2).natAbs := Int.le_natAbs
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hval : f.eval (n : ℤ) ≤ (A * (n + 1) ^ 2 : ℕ) := by
    have hs0 : (1 : ℤ) ≤ ((n : ℤ) + 1) ^ 2 := by nlinarith
    have hs1 : (n : ℤ) ≤ ((n : ℤ) + 1) ^ 2 := by nlinarith
    have hs2 : (n : ℤ) ^ 2 ≤ ((n : ℤ) + 1) ^ 2 := by nlinarith
    have ht0 := mul_le_mul_of_nonneg_left hs0 (Int.natCast_nonneg (f.coeff 0).natAbs)
    have ht1 := (mul_le_mul_of_nonneg_right h1 hn0).trans
      (mul_le_mul_of_nonneg_left hs1 (Int.natCast_nonneg (f.coeff 1).natAbs))
    have ht2 := (mul_le_mul_of_nonneg_right h2 (sq_nonneg (n : ℤ))).trans
      (mul_le_mul_of_nonneg_left hs2 (Int.natCast_nonneg (f.coeff 2).natAbs))
    rw [he]
    simp only [A, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    nlinarith
  exact Int.toNat_le.mpr hval

end Erdos975.PolynomialGrowth
