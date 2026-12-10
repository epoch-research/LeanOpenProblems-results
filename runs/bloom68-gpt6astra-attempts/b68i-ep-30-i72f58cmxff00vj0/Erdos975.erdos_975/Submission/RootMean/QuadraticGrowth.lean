import Submission.RootMean.SmallDivisorMean
import Submission.MiddleReduction

/-!
# Elementary growth bounds for eventually positive integer quadratics

The leading coefficient is a positive integer, hence at least one. Consequently
the value is eventually greater than half the square of the input and less than
a fixed integer multiple of that square. No irreducibility is used here.
-/

set_option autoImplicit false

open Polynomial Filter Finset Asymptotics
open scoped Topology

namespace RootMean975

/-- The quadratic coefficient is the limit of the value divided by `n²`. -/
theorem quadratic_eval_div_sq_tendsto (f : ℤ[X]) (hd : f.natDegree = 2) :
    Tendsto (fun n : ℕ => (↑(f.eval (n : ℤ)) : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (f.leadingCoeff : ℝ)) := by
  let P : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hPdeg : P.natDegree = 2 :=
    (Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)) f).trans hd
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)
  have hdeg : P.degree = (X ^ 2 : ℝ[X]).degree := by
    rw [Polynomial.degree_eq_natDegree hP0, hPdeg]
    simp
  have hlead : P.leadingCoeff = (f.leadingCoeff : ℝ) :=
    Polynomial.leadingCoeff_map_of_injective (Int.cast_injective (α := ℝ)) f
  have heval (n : ℕ) : P.eval (n : ℝ) = (↑(f.eval (n : ℤ)) : ℝ) := by simp [P]
  have ht := (P.div_tendsto_atTop_leadingCoeff_div_of_degree_eq (X ^ 2) hdeg).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, heval, eval_pow, eval_X,
    hlead, leadingCoeff_X_pow, div_one] using ht

/-- Eventual positivity forces a quadratic's integer leading coefficient to
be at least one. In particular, negative linear coefficients cause no exception. -/
theorem quadratic_leadingCoeff_ge_one (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    1 ≤ f.leadingCoeff := by
  have ht := quadratic_eval_div_sq_tendsto f hd
  have hp : ∀ᶠ n : ℕ in atTop, 1 ≤ f.eval (n : ℤ) :=
    (tendsto_natCast_atTop_atTop (R := ℤ)).eventually hpos
  have hnonneg : (0 : ℝ) ≤ (f.leadingCoeff : ℝ) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [hp] with n hn
    exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ f.eval (n : ℤ)))
      (sq_nonneg (n : ℝ))
  have hnonnegZ : 0 ≤ f.leadingCoeff := by exact_mod_cast hnonneg
  have hne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
    (Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree))
  omega

/-- Uniform eventual natural-number bounds needed by the balanced-window
pairing argument, with the problem's precise floor convention. -/
theorem exists_quadratic_value_bounds (f : ℤ[X]) (hd : f.natDegree = 2)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      0 < n ∧ 1 ≤ f.eval (n : ℤ) ∧
      n ^ 2 < 2 * ⌊f.eval (n : ℤ)⌋₊ ∧
      ⌊f.eval (n : ℤ)⌋₊ ≤ n * (C * n) := by
  have ht := quadratic_eval_div_sq_tendsto f hd
  have ha : (1 : ℝ) ≤ (f.leadingCoeff : ℝ) := by
    exact_mod_cast quadratic_leadingCoeff_ge_one f hd hpos
  obtain ⟨C, hC⟩ := exists_nat_gt (f.leadingCoeff : ℝ)
  have hC1 : 1 ≤ C := by exact_mod_cast ha.trans hC.le
  have hlo := Filter.Tendsto.eventually_const_lt (by linarith :
    (1 / 2 : ℝ) < (f.leadingCoeff : ℝ)) ht
  have hup := Filter.Tendsto.eventually_lt_const hC ht
  have hp : ∀ᶠ n : ℕ in atTop, 1 ≤ f.eval (n : ℤ) :=
    (tendsto_natCast_atTop_atTop (R := ℤ)).eventually hpos
  refine ⟨C, hC1, ?_⟩
  filter_upwards [hlo, hup, hp, eventually_gt_atTop (0 : ℕ)] with n hnlo hnup hnpos hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hevalZ : (⌊f.eval (n : ℤ)⌋₊ : ℤ) = f.eval (n : ℤ) := by
    rw [Nat.floor_int]
    exact Int.toNat_of_nonneg (by omega)
  have heval : (⌊f.eval (n : ℤ)⌋₊ : ℝ) = (↑(f.eval (n : ℤ)) : ℝ) := by
    exact_mod_cast hevalZ
  have hl := (lt_div_iff₀ (pow_pos hnR 2)).mp hnlo
  have hu := (div_lt_iff₀ (pow_pos hnR 2)).mp hnup
  refine ⟨hn, hnpos, ?_, ?_⟩
  · have h : (n : ℝ) ^ 2 < 2 * (⌊f.eval (n : ℤ)⌋₊ : ℝ) := by
      rw [heval]
      linarith
    exact_mod_cast h
  · have h : (⌊f.eval (n : ℤ)⌋₊ : ℝ) ≤ (n : ℝ) * ((C : ℝ) * n) := by
      rw [heval]
      nlinarith
    exact_mod_cast h

end RootMean975
