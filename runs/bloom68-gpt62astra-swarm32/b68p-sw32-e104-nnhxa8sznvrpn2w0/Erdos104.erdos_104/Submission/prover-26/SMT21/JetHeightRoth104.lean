import Submission.SMT21.WronskianRoth104
import Submission.JetInterp104
import Submission.JetVal104

/-! # A uniform height bound for bivariate evaluation over a function field -/

open TauCeti Polynomial Finset
open scoped Polynomial.Bivariate WithZero

namespace Erdos104.Wronskian

/-- The poles of the scalar coefficients give a common exceptional divisor for `Q`.
The height of any evaluation is bounded using the two coordinate degrees separately. -/
theorem bivar_height {K F : Type*} [Field K] [Field F] [Algebra K F]
    (H : IsFunctionField K F) {Q : F[X][Y]} {r s : ℕ} (h : JetInterp.Bounded Q r s) :
    ∃ L : Divisor K F, 0 ≤ L ∧
      (∀ P ∉ L.support, ∀ i j : ℕ, (Q.coeff i).coeff j ∈ P.integers) ∧
      ∀ x y : F, height0 H (Q.evalEval x y) ≤
        (r : ℤ) * height0 H x + (s : ℤ) * height0 H y + Divisor.degree L := by
  classical
  let C := Q.finite_range_coeff.toFinset.biUnion fun p => p.finite_range_coeff.toFinset
  let L := ∑ c ∈ C, poles0 H c
  have hL : 0 ≤ L := sum_nonneg fun c _ => poles0_nonneg H c
  have hc (i j : ℕ) : poles0 H ((Q.coeff i).coeff j) ≤ L := by
    apply single_le_sum (fun c _ => poles0_nonneg H c)
    exact mem_biUnion.mpr ⟨Q.coeff i, Q.finite_range_coeff.mem_toFinset.mpr ⟨i, rfl⟩,
      (Q.coeff i).finite_range_coeff.mem_toFinset.mpr ⟨j, rfl⟩⟩
  have exp_poles (P : Place K F) (z : F) :
      WithZero.exp (poles0 H z P) = max 1 (P.valuation z) := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hm : Monotone (WithZero.exp (M := ℤ)) := fun _ _ => WithZero.exp_le_exp.mpr
      rw [poles0_apply, hm.map_max, WithZero.exp_zero, P.valuation_eq_exp_neg_ord hz, max_comm]
  have hcoeff (P : Place K F) (i j : ℕ) :
      P.valuation ((Q.coeff i).coeff j) ≤ WithZero.exp (L P) := by
    refine le_trans ?_ (WithZero.exp_le_exp.mpr (hc i j P))
    rw [exp_poles]
    exact le_max_right ..
  refine ⟨L, hL, ?_, ?_⟩
  · intro P hP i j
    exact P.mem_integers_iff.mpr (by
      simpa only [Finsupp.notMem_support_iff.mp hP, WithZero.exp_zero] using hcoeff P i j)
  · intro x y
    let D := L + r • poles0 H x + s • poles0 H y
    have hD : 0 ≤ D := add_nonneg (add_nonneg hL (nsmul_nonneg (poles0_nonneg H x) r))
      (nsmul_nonneg (poles0_nonneg H y) s)
    have hEval : poles0 H (Q.evalEval x y) ≤ D := by
      intro P
      apply WithZero.exp_le_exp.mp
      rw [exp_poles]
      apply max_le
      · exact WithZero.exp_le_exp.mpr (show (0 : ℤ) ≤ D P from hD P)
      · simpa only [D, Finsupp.add_apply, Finsupp.smul_apply, WithZero.exp_add, WithZero.exp_nsmul,
          exp_poles] using JetVal.eval_valuation_le P.valuation (p := Q) x y (hcoeff P) h.1 h.2
    calc
      height0 H (Q.evalEval x y) ≤ Divisor.degree D := Divisor.degree_le_of_le hEval
      _ = _ := by
        simp only [D, Divisor.degree_add, map_nsmul, nsmul_eq_mul, height0]
        exact add_rotate ..

end Erdos104.Wronskian
