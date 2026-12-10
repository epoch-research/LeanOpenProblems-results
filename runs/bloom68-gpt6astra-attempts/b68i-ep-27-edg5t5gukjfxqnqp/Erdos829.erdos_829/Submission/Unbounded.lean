import Submission.TangentPositive
import Submission.CubicArithmetic

/-!
# Unbounded numbers of representations as two nonnegative cubes

The elementary tangent recurrence has arbitrarily many distinct positive
rational points. Clearing their common denominators gives arbitrarily many
integer representations on a cube multiple of `9`.

This excludes exponent zero in Erdős problem 829; it neither proves nor
refutes the existence of a strictly positive logarithmic exponent.
-/

open AdditiveCombinatorics Asymptotics Filter

namespace Erdos829.Tangent

private theorem positive_indices_infinite : {n : ℕ | Positive (seqPoint n)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨m, hm, hp⟩ := exists_positive_ge (n + 1)
  exact ⟨m, hp, by omega⟩

private def natScale (D : ℕ) (q : ℚ) : ℕ := q.num.natAbs * (D / q.den)

private theorem natScale_cast {D : ℕ} {q : ℚ} (hq : 0 ≤ q) (hd : q.den ∣ D) :
    (natScale D q : ℚ) = (D : ℚ) * q := by
  unfold natScale
  rw [Nat.cast_mul, Nat.cast_div hd (by exact_mod_cast q.den_ne_zero),
    Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr hq)]
  calc
    (q.num : ℚ) * ((D : ℚ) / q.den) = (D : ℚ) * ((q.num : ℚ) / q.den) := by ring
    _ = (D : ℚ) * q := by rw [Rat.num_div_den]

/-- For every prescribed size there is a positive cube multiple of `9` with
at least that many ordered representations as sums of two nonnegative cubes. -/
theorem exists_cube_multiple_many_representations (M : ℕ) :
    ∃ D : ℕ, 0 < D ∧ M ≤ sumRep Arithmetic.cubeSet (9 * D ^ 3) := by
  classical
  obtain ⟨s, hs, hcard⟩ := positive_indices_infinite.exists_subset_card_eq M
  let m := s.sup id
  let D := (seq m).c.natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr (seq m).c_ne_zero
  let u := fun i => natScale D (seqPoint i).1
  let v := fun i => natScale D (seqPoint i).2
  have hu (i : ℕ) (hi : i ∈ s) : (u i : ℚ) = (D : ℚ) * (seqPoint i).1 := by
    apply natScale_cast (hs hi).1.le
    rw [seqPoint_fst_den]
    exact seq_c_natAbs_dvd (Finset.le_sup (f := id) hi)
  have hv (i : ℕ) (hi : i ∈ s) : (v i : ℚ) = (D : ℚ) * (seqPoint i).2 := by
    apply natScale_cast (hs hi).2.le
    rw [seqPoint_snd_den]
    exact seq_c_natAbs_dvd (Finset.le_sup (f := id) hi)
  have heq (i : ℕ) (hi : i ∈ s) : (u i) ^ 3 + (v i) ^ 3 = 9 * D ^ 3 := by
    have hQ : (u i : ℚ) ^ 3 + (v i : ℚ) ^ 3 = 9 * (D : ℚ) ^ 3 := by
      rw [hu i hi, hv i hi]
      calc
        ((D : ℚ) * (seqPoint i).1) ^ 3 + ((D : ℚ) * (seqPoint i).2) ^ 3 =
            (D : ℚ) ^ 3 * ((seqPoint i).1 ^ 3 + (seqPoint i).2 ^ 3) := by ring
        _ = 9 * (D : ℚ) ^ 3 := by rw [seqPoint_curve]; ring
    exact_mod_cast hQ
  refine ⟨D, hD, ?_⟩
  rw [← hcard, sumRep_def]
  apply Finset.card_le_card_of_injOn (fun i => ((u i) ^ 3, (v i) ^ 3))
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (heq i hi),
      ⟨⟨u i, rfl⟩, ⟨v i, rfl⟩⟩⟩
  · intro i hi j hj hij
    have hc : (u i : ℚ) ^ 3 = (u j : ℚ) ^ 3 := by
      exact_mod_cast congrArg Prod.fst hij
    have hroot := (by decide : Odd 3).pow_inj.mp hc
    rw [hu i hi, hu j hj] at hroot
    apply seqPoint_fst_injective
    exact mul_left_cancel₀ (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0) hroot

private theorem sumRep_le_succ (n : ℕ) : sumRep Arithmetic.cubeSet n ≤ n + 1 := by
  classical
  rw [sumRep_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.Nat.card_antidiagonal n)

/-- The representation count is unbounded on every tail of the natural numbers. -/
theorem exists_large_sumRep (K N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ K < sumRep Arithmetic.cubeSet n := by
  obtain ⟨D, hD, hr⟩ := exists_cube_multiple_many_representations (K + N + 2)
  have hc := sumRep_le_succ (9 * D ^ 3)
  exact ⟨9 * D ^ 3, by omega, by omega⟩

/-- Exponent zero cannot satisfy the conjectured bound.
This is not a negation of the existential conjecture, whose exponent may be positive. -/
theorem not_sumRep_isBigO_log_pow_zero :
    ¬ ((fun n : ℕ => (sumRep Arithmetic.cubeSet n : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log n) ^ (0 : ℕ))) := by
  intro h
  obtain ⟨K, hK, N, hN, hb⟩ := (Arithmetic.bigO_iff_explicit 0).mp h
  simp only [pow_zero, mul_one] at hb
  obtain ⟨k, hk⟩ := exists_nat_gt K
  obtain ⟨n, hn, hr⟩ := exists_large_sumRep k N
  have hr' : (k : ℝ) < (sumRep Arithmetic.cubeSet n : ℝ) := by exact_mod_cast hr
  linarith [hb n hn]

/-- Any exponent witnessing the conjecture must be strictly positive. -/
theorem exponent_pos_of_polylog {C : ℕ}
    (h : (fun n : ℕ => (sumRep Arithmetic.cubeSet n : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log n) ^ C)) : 0 < C := by
  by_contra hC
  have hC : C = 0 := by omega
  subst C
  exact not_sumRep_isBigO_log_pow_zero h

end Erdos829.Tangent
