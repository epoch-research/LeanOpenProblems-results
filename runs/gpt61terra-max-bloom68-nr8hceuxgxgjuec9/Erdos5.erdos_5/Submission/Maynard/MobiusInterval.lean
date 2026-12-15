import Submission.Maynard.DualDiagonal

/-!
# Finite Möbius inversion on divisor-vector intervals

The Möbius sum over an interval of divisors of a squarefree integer is a
Kronecker delta, with the expected Möbius factor.  Factoring that identity
coordinatewise gives the exact inversion kernel needed for Maynard's
multidimensional coefficient change.  All sums here are finite and exact.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.MobiusInterval

open Maynard.MultiMass Maynard.CoefficientSupport Maynard.DualDiagonal
open GPY.DivisorHarmonic

/-- The usual Möbius divisor sum, in the real numbers. -/
theorem sum_moebius_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply] using h

/-- The squarefree Möbius sum on an interval of divisors is a delta. -/
theorem sum_moebius_divisor_interval {R r : ℕ}
    (hr : 0 < r) (hrR : r ≤ R) (hsq : Squarefree r) (u : ℕ) :
    (∑ d ∈ Finset.Icc 1 R,
      if u ∣ d ∧ d ∣ r then ((μ d : ℤ) : ℝ) else 0) =
        if u = r then ((μ u : ℤ) : ℝ) else 0 := by
  classical
  by_cases hur : u ∣ r
  · have hu : 0 < u := Nat.pos_of_dvd_of_pos hur hr
    let q := r / u
    have hmul : u * q = r := Nat.mul_div_cancel' hur
    have hq : 0 < q := by
      have : 0 < u * q := by rw [hmul]; exact hr
      exact Nat.pos_of_mul_pos_left this
    have hbij :
        (∑ d ∈ (Finset.Icc 1 R).filter (fun d => u ∣ d ∧ d ∣ r),
          ((μ d : ℤ) : ℝ)) =
          ∑ s ∈ q.divisors, ((μ (u * s) : ℤ) : ℝ) := by
      apply Finset.sum_bij (fun d hd => d / u)
      · intro d hd
        have hd' := (Finset.mem_filter.mp hd).2
        apply Nat.mem_divisors.mpr
        refine ⟨?_, hq.ne'⟩
        exact (Nat.dvd_div_iff_mul_dvd hur).2 (by
          rw [Nat.mul_div_cancel' hd'.1]; exact hd'.2)
      · intro d hd e he hde
        have hd' := (Finset.mem_filter.mp hd).2.1
        have he' := (Finset.mem_filter.mp he).2.1
        calc
          d = u * (d / u) := (Nat.mul_div_cancel' hd').symm
          _ = u * (e / u) := by rw [hde]
          _ = e := Nat.mul_div_cancel' he'
      · intro s hs
        have hs' := (Nat.mem_divisors.mp hs).1
        have hds : u * s ∣ r := by
          rw [← hmul]
          exact Nat.mul_dvd_mul_left u hs'
        refine ⟨u * s, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.dvd_mul_right u s, hds⟩
          · exact Nat.pos_of_dvd_of_pos hds hr
          · exact (Nat.le_of_dvd hr hds).trans hrR
        · exact Nat.mul_div_cancel_left s hu
      · intro d hd
        have hd' := (Finset.mem_filter.mp hd).2.1
        rw [Nat.mul_div_cancel' hd']
    have hfactor : ∀ s ∈ q.divisors,
        ((μ (u * s) : ℤ) : ℝ) = ((μ u : ℤ) : ℝ) * ((μ s : ℤ) : ℝ) := by
      intro s hs
      have hs' := (Nat.mem_divisors.mp hs).1
      have hds : u * s ∣ r := by
        rw [← hmul]
        exact Nat.mul_dvd_mul_left u hs'
      have hc : Nat.Coprime u s := Nat.coprime_of_squarefree_mul
        (Squarefree.squarefree_of_dvd hds hsq)
      exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
    have hqeq : q = 1 ↔ u = r := by
      constructor
      · intro h
        simpa [h] using hmul
      · intro h
        subst u
        exact Nat.div_self hr
    have hfacsum : (∑ s ∈ q.divisors, ((μ (u * s) : ℤ) : ℝ)) =
        ((μ u : ℤ) : ℝ) * (∑ s ∈ q.divisors, ((μ s : ℤ) : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hfactor
    rw [← Finset.sum_filter, hbij, hfacsum, sum_moebius_divisors]
    by_cases h : u = r <;> simp [h, hqeq]
  · have hne : u ≠ r := fun h => hur (h ▸ dvd_rfl)
    rw [if_neg hne]
    apply Finset.sum_eq_zero
    intro d hd
    have hno : ¬ (u ∣ d ∧ d ∣ r) := fun h => hur (h.1.trans h.2)
    simp [hno]

/-- Coordinatewise squarefree Möbius interval kernel: it is supported
exactly on the diagonal of divisor vectors. -/
theorem vector_moebius_interval {k R : ℕ} (u r : Fin k → ℕ)
    (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i ≤ R)
    (hsq : Squarefree (∏ i, r i)) :
    (∑ d ∈ boxTuples k R,
      if VectorDvd u d ∧ VectorDvd d r then vectorMu d else 0) =
        if u = r then vectorMu u else 0 := by
  classical
  have hcoord : ∀ i : Fin k, Squarefree (r i) := by
    intro i
    exact Squarefree.squarefree_of_dvd (Finset.dvd_prod_of_mem r (Finset.mem_univ i)) hsq
  calc
    _ = ∑ d ∈ boxTuples k R, ∏ i : Fin k,
        if u i ∣ d i ∧ d i ∣ r i then ((μ (d i) : ℤ) : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_implies]
      have hiff : (∀ i : Fin k, u i ∣ d i ∧ d i ∣ r i) ↔
          VectorDvd u d ∧ VectorDvd d r := by simp [VectorDvd, forall_and]
      by_cases h : VectorDvd u d ∧ VectorDvd d r
      · rw [if_pos h, if_pos (hiff.mpr h)]
        rfl
      · rw [if_neg h, if_neg (fun z => h (hiff.mp z))]
    _ = ∏ i : Fin k, ∑ d ∈ Finset.Icc 1 R,
        if u i ∣ d ∧ d ∣ r i then ((μ d : ℤ) : ℝ) else 0 := by
      unfold boxTuples
      exact Finset.sum_prod_piFinset (Finset.Icc 1 R)
        (fun i d => if u i ∣ d ∧ d ∣ r i then ((μ d : ℤ) : ℝ) else 0)
    _ = ∏ i : Fin k, if u i = r i then ((μ (u i) : ℤ) : ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro i hi
      exact sum_moebius_divisor_interval (hr i) (hrR i) (hcoord i) (u i)
    _ = _ := by
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_implies]
      have hiff : (∀ i : Fin k, u i = r i) ↔ u = r := funext_iff.symm
      by_cases h : u = r
      · rw [if_pos h, if_pos (hiff.mpr h)]
        rfl
      · rw [if_neg h, if_neg (fun z => h (hiff.mp z))]

#print axioms sum_moebius_divisors
#print axioms sum_moebius_divisor_interval
#print axioms vector_moebius_interval

end Maynard.MobiusInterval
