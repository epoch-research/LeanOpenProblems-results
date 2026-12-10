import Submission.PolynomialGrowth

/-!
# Two-sided growth for an eventually positive integer quadratic

The leading coefficient is a positive integer. The ratio to the input square
tends to that coefficient, so eventually `n² ≤ 2*⌊f(n)⌋₊ ≤ 2*U*n²` for a
fixed positive natural `U`. The hypotheses and conclusion are only eventual.
-/

open Filter Polynomial
open scoped Topology

namespace Erdos975

/-- An eventually positive nonconstant integer polynomial has positive leading
coefficient. We retain the eventual hypothesis on integer inputs. -/
lemma quadratic_leadingCoeff_pos (f : Polynomial ℤ) (hdeg : 0 < f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    0 < f.leadingCoeff := by
  let P : Polynomial ℝ := f.map (Int.castRingHom ℝ)
  have hPdeg : 0 < P.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    simpa only [P, natDegree_map_eq_of_injective
      (f := Int.castRingHom ℝ) Int.cast_injective] using hdeg
  have heval (n : ℤ) : P.eval (n : ℝ) = (↑(f.eval n) : ℝ) := by simp [P]
  have hlead : P.leadingCoeff = (f.leadingCoeff : ℝ) :=
    leadingCoeff_map_of_injective Int.cast_injective f
  have hPlead : 0 < P.leadingCoeff := by
    by_contra h
    have hneg : ∀ᶠ n : ℤ in atTop, P.eval (n : ℝ) < 0 :=
      ((P.tendsto_atBot_of_leadingCoeff_nonpos hPdeg (le_of_not_gt h)).comp
        tendsto_intCast_atTop_atTop).eventually_lt_atBot 0
    obtain ⟨n, hn, hnpos⟩ := (hneg.and hpos).exists
    rw [heval] at hn
    have hnpos' : (1 : ℝ) ≤ (↑(f.eval n) : ℝ) := by exact_mod_cast hnpos
    linarith
  rw [hlead] at hPlead
  exact_mod_cast hPlead

/-- A fixed integral upper factor and a universal lower factor suffice for
quadratic hyperbola estimates. No bound is asserted for the initial inputs. -/
theorem quadratic_natFloor_eval_bounds (f : Polynomial ℤ)
    (hdeg : f.natDegree = 2) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ U : ℕ, 1 ≤ U ∧ ∀ᶠ n : ℕ in atTop,
      0 < n ∧ n * n ≤ 2 * ⌊f.eval (n : ℤ)⌋₊ ∧
        ⌊f.eval (n : ℤ)⌋₊ ≤ U * (n * n) := by
  let P : Polynomial ℝ := f.map (Int.castRingHom ℝ)
  have hPdeg : P.natDegree = 2 := by
    simpa only [P, natDegree_map_eq_of_injective
      (f := Int.castRingHom ℝ) Int.cast_injective] using hdeg
  have hPne : P ≠ 0 := by
    intro h
    simp [h] at hPdeg
  have heval (n : ℕ) : P.eval (n : ℝ) = (↑(f.eval (n : ℤ)) : ℝ) := by simp [P]
  have hlead : P.leadingCoeff = (f.leadingCoeff : ℝ) :=
    leadingCoeff_map_of_injective Int.cast_injective f
  have ha : (1 : ℝ) ≤ P.leadingCoeff := by
    rw [hlead]
    have h := quadratic_leadingCoeff_pos f (by omega) hpos
    exact_mod_cast (show (1 : ℤ) ≤ f.leadingCoeff by omega)
  have hlim : Tendsto (fun x : ℝ ↦ P.eval x / x ^ 2) atTop (𝓝 P.leadingCoeff) := by
    have hd : P.degree = (X ^ 2 : Polynomial ℝ).degree := by
      rw [degree_eq_natDegree hPne, hPdeg, degree_X_pow]
    simpa only [eval_pow, eval_X, leadingCoeff_X_pow, div_one] using
      P.div_tendsto_atTop_leadingCoeff_div_of_degree_eq (X ^ 2) hd
  obtain ⟨U, hU⟩ := exists_nat_gt P.leadingCoeff
  have hUpos : 1 ≤ U := by
    have hU0 : (0 : ℝ) < U := by linarith
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hU0)
  refine ⟨U, hUpos, ?_⟩
  have hlo := hlim.eventually_const_lt (show (1 : ℝ) / 2 < P.leadingCoeff by linarith)
  have hhi := hlim.eventually_lt_const hU
  filter_upwards [hlo.natCast_atTop, hhi.natCast_atTop, hpos.natCast_atTop,
    eventually_ge_atTop (1 : ℕ)] with n hnlo hnhi hnpos hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsq : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn0
  have hmz : (⌊f.eval (n : ℤ)⌋₊ : ℤ) = f.eval (n : ℤ) := by
    rw [Nat.floor_int, Int.toNat_of_nonneg (by omega)]
  have hmr : (⌊f.eval (n : ℤ)⌋₊ : ℝ) = P.eval (n : ℝ) := by
    rw [heval]
    exact_mod_cast hmz
  refine ⟨by omega, ?_, ?_⟩
  · have hbound : (n : ℝ) * (n : ℝ) ≤ 2 * (⌊f.eval (n : ℤ)⌋₊ : ℝ) := by
      rw [hmr]
      nlinarith [(lt_div_iff₀ hsq).mp hnlo]
    exact_mod_cast hbound
  · have hbound : (⌊f.eval (n : ℤ)⌋₊ : ℝ) ≤ (U : ℝ) * ((n : ℝ) * (n : ℝ)) := by
      rw [hmr]
      nlinarith [(div_lt_iff₀ hsq).mp hnhi]
    exact_mod_cast hbound

end Erdos975
