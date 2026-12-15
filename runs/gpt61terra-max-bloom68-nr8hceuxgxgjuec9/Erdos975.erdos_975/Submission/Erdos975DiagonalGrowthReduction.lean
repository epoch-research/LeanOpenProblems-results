import Submission.Erdos975QuadraticTransferGrowth

/-!
# Square domination in higher degree

For an eventually positive integral polynomial of degree at least three,
its value is eventually strictly greater than the square of the input.  The
proof first uses the lower-degree polynomial ratio theorem; it requires no
irreducibility hypothesis and no divisor-sum conjecture.
-/

open Polynomial Filter Topology
namespace Erdos975DiagonalGrowthReduction

open Erdos975QuadraticTransferGrowth

/-- A square is little compared with the polynomial, in the precise ratio
sense.  No sign condition is needed for this limit. -/
theorem square_div_value_tendsto_zero (f : ℤ[X]) (hdeg : 3 ≤ f.natDegree) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)^2 / ((f.eval (n : ℤ) : ℤ) : ℝ))
      atTop (𝓝 0) := by
  let P : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hQne : (X ^ 2 : ℝ[X]) ≠ 0 := by simp
  have hnat : (X ^ 2 : ℝ[X]).natDegree < P.natDegree := by
    dsimp [P]
    rw [Polynomial.natDegree_X_pow,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    omega
  have hdegree : (X ^ 2 : ℝ[X]).degree < P.degree :=
    (Polynomial.natDegree_lt_natDegree_iff hQne).mp hnat
  have heval (n : ℕ) : P.eval (n : ℝ) = ((f.eval (n : ℤ) : ℤ) : ℝ) := by
    dsimp [P]
    have h := Polynomial.eval_map_apply (p := f) (Int.castRingHom ℝ) (n : ℤ)
    change (f.map (Int.castRingHom ℝ)).eval (((n : ℤ) : ℝ)) =
      ((f.eval (n : ℤ) : ℤ) : ℝ) at h
    simpa only [Int.cast_natCast] using h
  have h := (Polynomial.div_tendsto_atTop_zero_of_degree_lt (X ^ 2 : ℝ[X]) P
    hdegree).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Polynomial.eval_pow, Polynomial.eval_X, heval] using h

/-- The natural truncation used by the specification is eventually greater
than the input squared. -/
theorem eventually_square_lt_value (f : ℤ[X]) (hdeg : 3 ≤ f.natDegree)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∀ᶠ n : ℕ in atTop, n * n < value f n := by
  have hratio := square_div_value_tendsto_zero f hdeg
  have hsmall := hratio.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hsmall, hpos.natCast_atTop] with n hn hnpos
  have hi : (0 : ℤ) < f.eval (n : ℤ) := by omega
  have hiR : (0 : ℝ) < ((f.eval (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hi
  have hvalue : (value f n : ℝ) = ((f.eval (n : ℤ) : ℤ) : ℝ) := by
    have hv : ((value f n : ℕ) : ℤ) = f.eval (n : ℤ) :=
      Int.toNat_of_nonneg hi.le
    exact_mod_cast hv
  have hle := (div_le_iff₀ hiR).mp hn
  have hlt : (n : ℝ) * (n : ℝ) < (value f n : ℝ) := by
    rw [hvalue]
    nlinarith
  exact_mod_cast hlt

#print axioms square_div_value_tendsto_zero
#print axioms eventually_square_lt_value

end Erdos975DiagonalGrowthReduction
