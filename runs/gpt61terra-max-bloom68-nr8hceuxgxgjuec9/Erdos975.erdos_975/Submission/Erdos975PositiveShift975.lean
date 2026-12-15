import Submission.Erdos975PolynomialCutoff975
import Submission.Erdos975QuadraticAffineBound

/-!
# Positive-coefficient shift for integral polynomials

An eventually positive nonconstant integral polynomial has positive leading
coefficient.  A sufficiently large natural translation makes all coefficients
nonnegative and all values on natural inputs at least one.  The shift preserves
degree, irreducibility, and the number of roots modulo every modulus.

The weak upper bound does not actually require this reduction: the signed
coefficient bound handles all exceptional values directly.  This module gives
the traditional shift explicitly for future sharp sieve arguments.
-/

open Polynomial Filter Finset
open scoped Topology
namespace Erdos975PositiveShift975

/-- Eventual positivity forces a positive leading coefficient. -/
theorem leadingCoeff_pos_of_eventually_positive (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) : 0 < f.leadingCoeff := by
  let P : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hPdeg : P.natDegree = f.natDegree := by
    exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have hdeg : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hlead : P.leadingCoeff = (f.leadingCoeff : ℝ) := by
    exact Polynomial.leadingCoeff_map_of_injective Int.cast_injective f
  have heval (n : ℕ) : P.eval (n : ℝ) = ((f.eval (n : ℤ) : ℤ) : ℝ) := by
    have h := Polynomial.eval_map_apply (p := f) (Int.castRingHom ℝ) (n : ℤ)
    change (f.map (Int.castRingHom ℝ)).eval (((n : ℤ) : ℝ)) =
      ((f.eval (n : ℤ) : ℤ) : ℝ) at h
    simpa only [Int.cast_natCast] using h
  by_contra h
  have hnonpos : f.leadingCoeff ≤ 0 := by omega
  have hnonposR : P.leadingCoeff ≤ 0 := by rw [hlead]; exact_mod_cast hnonpos
  have hneg : ∀ᶠ n : ℕ in atTop, P.eval (n : ℝ) < 0 :=
    ((P.tendsto_atBot_of_leadingCoeff_nonpos hdeg hnonposR).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_atBot 0
  have hbad := hneg.and hpos.natCast_atTop
  obtain ⟨n, hnneg, hnpos⟩ := hbad.exists
  rw [heval] at hnneg
  have hnposR : (1 : ℝ) ≤ ((f.eval (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hnpos
  linarith

/-- Any integral polynomial with positive leading coefficient is eventually
positive on the natural numbers, including constant polynomials. -/
theorem eventually_eval_pos_of_leadingCoeff_pos (g : ℤ[X]) (hg : 0 < g.leadingCoeff) :
    ∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℤ) := by
  by_cases hd : g.natDegree = 0
  · have hconst : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have he : g.leadingCoeff = g.coeff 0 := by simp [Polynomial.leadingCoeff, hd]
    have hc : 0 < g.coeff 0 := by rw [← he]; exact hg
    apply Filter.Eventually.of_forall
    intro n
    have heval : g.eval (n : ℤ) = g.coeff 0 := by
      calc
        _ = (C (g.coeff 0)).eval (n : ℤ) := congrArg (fun q : ℤ[X] ↦ q.eval (n : ℤ)) hconst
        _ = g.coeff 0 := Polynomial.eval_C
    rw [heval]
    exact hc
  · let P : ℝ[X] := g.map (Int.castRingHom ℝ)
    have hPdeg : P.natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective g
    have hdeg : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    have hlead : 0 ≤ P.leadingCoeff := by
      rw [show P.leadingCoeff = (g.leadingCoeff : ℝ) from
        Polynomial.leadingCoeff_map_of_injective Int.cast_injective g]
      exact_mod_cast hg.le
    have hpositive : ∀ᶠ n : ℕ in atTop, 0 < P.eval (n : ℝ) :=
      ((P.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlead).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 0
    filter_upwards [hpositive] with n hn
    have heval := Polynomial.eval_map_apply (p := g) (Int.castRingHom ℝ) (n : ℤ)
    have heval' : P.eval (n : ℝ) = ((g.eval (n : ℤ) : ℤ) : ℝ) := by
      change (g.map (Int.castRingHom ℝ)).eval (((n : ℤ) : ℝ)) =
        ((g.eval (n : ℤ) : ℤ) : ℝ) at heval
      simpa only [Int.cast_natCast] using heval
    rw [heval'] at hn
    exact_mod_cast hn

/-- Every Hasse derivative of order at most the degree has positive leading
coefficient when the original leading coefficient is positive. -/
theorem hasseDeriv_leadingCoeff_pos (f : ℤ[X]) (hf : 0 < f.leadingCoeff)
    (k : ℕ) (hk : k ≤ f.natDegree) : 0 < ((Polynomial.hasseDeriv k) f).leadingCoeff := by
  have hformula : ((Polynomial.hasseDeriv k) f).leadingCoeff =
      ((f.natDegree.choose k : ℕ) : ℤ) * f.leadingCoeff := by
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_hasseDeriv,
      Polynomial.hasseDeriv_coeff, Nat.sub_add_cancel hk]
    rfl
  rw [hformula]
  have hchoose : (0 : ℤ) < f.natDegree.choose k := by exact_mod_cast Nat.choose_pos hk
  exact mul_pos hchoose hf

/-- A single natural shift gives nonnegative coefficients and positive natural
values simultaneously.  Every coefficient up through the original degree is
in fact strictly positive. -/
theorem exists_nonnegative_coefficient_shift (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hpos : ∀ᶠ z : ℤ in atTop, 1 ≤ f.eval z) :
    ∃ T : ℕ,
      (∀ k : ℕ, 0 ≤ ((Polynomial.taylor (T : ℤ)) f).coeff k) ∧
      (∀ k : ℕ, k ≤ f.natDegree → 0 < ((Polynomial.taylor (T : ℤ)) f).coeff k) ∧
      (∀ n : ℕ, 1 ≤ ((Polynomial.taylor (T : ℤ)) f).eval (n : ℤ)) := by
  have hf := leadingCoeff_pos_of_eventually_positive f hfdeg hpos
  have hevent : ∀ᶠ T : ℕ in atTop, ∀ k ∈ Iic f.natDegree,
      0 < ((Polynomial.hasseDeriv k) f).eval (T : ℤ) := by
    apply (Filter.eventually_all_finset (Iic f.natDegree)).2
    intro k hk
    exact eventually_eval_pos_of_leadingCoeff_pos _
      (hasseDeriv_leadingCoeff_pos f hf k (mem_Iic.mp hk))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hevent.and hpos.natCast_atTop)
  have hTcoeff := (hT T le_rfl).1
  refine ⟨T, ?_, ?_, ?_⟩
  · intro k
    rw [Polynomial.taylor_coeff]
    by_cases hk : k ≤ f.natDegree
    · exact le_of_lt (hTcoeff k (mem_Iic.mpr hk))
    · rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree f k (by omega)]
      simp
  · intro k hk
    rw [Polynomial.taylor_coeff]
    exact hTcoeff k (mem_Iic.mpr hk)
  · intro n
    rw [Polynomial.taylor_eval]
    have h := (hT (n + T) (by omega)).2
    simpa using h

/-- Translation does not change polynomial degree or irreducibility. -/
theorem shift_degree_irreducible (f : ℤ[X]) (T : ℕ) (hirr : Irreducible f) :
    ((Polynomial.taylor (T : ℤ)) f).natDegree = f.natDegree ∧
      Irreducible ((Polynomial.taylor (T : ℤ)) f) := by
  refine ⟨Polynomial.natDegree_taylor f (T : ℤ), ?_⟩
  change Irreducible ((Polynomial.taylorEquiv (T : ℤ)) f)
  exact hirr.map (Polynomial.taylorEquiv (T : ℤ))

/-- Translation permutes all residue classes, so every modulus has the same
number of roots before and after the shift. -/
theorem shift_rootCoeff (f : ℤ[X]) (T q : ℕ) :
    Erdos975SourceAudit.polynomialRootCoeff ((Polynomial.taylor (T : ℤ)) f) q =
      Erdos975SourceAudit.polynomialRootCoeff f q := by
  have h := Erdos975QuadraticAffineBound.affine_rootCoeff_eq_of_coprime f 1 (T : ℤ) q
    (by simp)
  simpa [Erdos975QuadraticAffineBound.affinePrecomp, Polynomial.taylor_apply] using h

#print axioms leadingCoeff_pos_of_eventually_positive
#print axioms eventually_eval_pos_of_leadingCoeff_pos
#print axioms hasseDeriv_leadingCoeff_pos
#print axioms exists_nonnegative_coefficient_shift
#print axioms shift_degree_irreducible
#print axioms shift_rootCoeff

end Erdos975PositiveShift975
