import FormalConjecturesUtil

/-!
# Eventual quadratic growth of integer polynomials

An integer polynomial of degree greater than two that is eventually positive
strictly dominates the square function. Taking its natural floor at natural
arguments gives the strict square bound needed for divisor decompositions.
-/

open Filter Polynomial

namespace Erdos975

/-- An eventually positive integer polynomial of degree greater than two
strictly dominates the square function at positive infinity. -/
lemma eventually_mul_self_lt_eval (f : Polynomial ℤ) (hdeg : 2 < f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∀ᶠ n : ℤ in atTop, n * n < f.eval n := by
  let P : Polynomial ℝ := f.map (Int.castRingHom ℝ)
  have hPdeg : 2 < P.natDegree := by
    simpa only [P, natDegree_map_eq_of_injective
      (f := Int.castRingHom ℝ) Int.cast_injective] using hdeg
  have hPdeg_pos : 0 < P.degree :=
    natDegree_pos_iff_degree_pos.mp (by omega)
  have heval (n : ℤ) : P.eval (n : ℝ) = (↑(f.eval n) : ℝ) := by
    simp [P]
  have hPlead : 0 < P.leadingCoeff := by
    by_contra hlead
    have hneg : ∀ᶠ n : ℤ in atTop, P.eval (n : ℝ) < 0 :=
      ((P.tendsto_atBot_of_leadingCoeff_nonpos hPdeg_pos (le_of_not_gt hlead)).comp
        tendsto_intCast_atTop_atTop).eventually_lt_atBot 0
    obtain ⟨n, hn, hnpos⟩ := (hneg.and hpos).exists
    rw [heval] at hn
    have hnpos' : (1 : ℝ) ≤ (↑(f.eval n) : ℝ) := by exact_mod_cast hnpos
    linarith
  have hXdeg : (X ^ 2 : Polynomial ℝ).degree < P.degree := by
    apply degree_lt_degree
    simpa using hPdeg
  have hgrowth : Tendsto (fun x : ℝ ↦ (P - X ^ 2).eval x) atTop atTop := by
    apply tendsto_atTop_of_leadingCoeff_nonneg
    · rw [degree_sub_eq_left_of_degree_lt hXdeg]
      exact hPdeg_pos
    · rw [leadingCoeff_sub_of_degree_lt hXdeg]
      exact hPlead.le
  have hbound : ∀ᶠ n : ℤ in atTop, 0 < (P - X ^ 2).eval (n : ℝ) :=
    (hgrowth.eventually_gt_atTop 0).intCast_atTop
  filter_upwards [hbound] with n hn
  have hn' : (n : ℝ) * (n : ℝ) < (↑(f.eval n) : ℝ) := by
    simpa only [eval_sub, eval_pow, eval_mul, eval_X, heval, pow_two, sub_pos] using hn
  exact_mod_cast hn'

/-- The natural-floor form of eventual quadratic domination, with exactly the
strict square bound used for divisor decompositions. -/
lemma eventually_mul_self_lt_natFloor_eval (f : Polynomial ℤ) (hdeg : 2 < f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∀ᶠ n : ℕ in atTop, n * n < ⌊f.eval (n : ℤ)⌋₊ := by
  filter_upwards [(eventually_mul_self_lt_eval f hdeg hpos).natCast_atTop] with n hn
  simpa only [Nat.floor_int, Int.lt_toNat, Nat.cast_mul] using hn

end Erdos975
