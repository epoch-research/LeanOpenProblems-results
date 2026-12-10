import Submission.OwnedSpokeSampling

/-!
# A small pool hitting every member of a finite set family

The conclusion is an actual finite subset and uniform cardinality bounds.
A large penalty for every missed set, together with the one-pool expectation
bound, produces an outcome with no misses and a small pool. This is a finite
sampling ingredient for the CFS reservoir construction, not a graph routing
or cycle-decomposition theorem.
-/

open scoped BigOperators

namespace OwnedSpokeSampling

noncomputable section

open scoped Classical in
/-- A family with uniformly large candidate sets has a small common hitting
pool. The threshold is natural, while the common set-size lower bound can be
real. Empty index families and overlapping candidate sets are allowed. -/
theorem exists_small_pool_hits {V α : Type*} [Fintype V] [DecidableEq V]
    (A : Finset α) (N : α → Finset V) (p q : ℝ) (R : ℕ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpn : 0 < p * (Fintype.card V : ℝ))
    (hsize : ∀ i ∈ A, q ≤ ((N i).card : ℝ))
    (hthreshold : 2 * (R : ℝ) ≤ p * q)
    (hfailure : (A.card : ℝ) * Real.exp (-(p * q) / 8) < 1 / 4) :
    ∃ U : Finset V,
      (U.card : ℝ) < 2 * p * (Fintype.card V : ℝ) ∧
        ∀ i ∈ A, R ≤ (N i ∩ U).card := by
  classical
  let z : ℝ := p * (Fintype.card V : ℝ)
  have hz : 0 < z := hpn
  obtain ⟨U, hU⟩ := exists_pool_nat p hp0 hp1 A N R 1 (by norm_num)
    (fun _ => 4 * z) (fun _ _ => by positivity)
    (fun i hi => hthreshold.trans (mul_le_mul_of_nonneg_left (hsize i hi) hp0))
  have hexp (i : α) (hi : i ∈ A) :
      Real.exp (-(p * ((N i).card : ℝ)) / 8) ≤ Real.exp (-(p * q) / 8) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left (hsize i hi) hp0
    linarith
  have hsum : (∑ i ∈ A, 4 * z * Real.exp (-(p * ((N i).card : ℝ)) / 8)) < z := by
    calc
      _ ≤ ∑ _i ∈ A, 4 * z * Real.exp (-(p * q) / 8) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hexp i hi) (by positivity)
      _ = 4 * z * ((A.card : ℝ) * Real.exp (-(p * q) / 8)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ < z := by nlinarith [mul_lt_mul_of_pos_left hfailure hz]
  let B := A.filter (fun i => (N i ∩ U).card < R)
  have hcost : (U.card : ℝ) + ∑ _i ∈ B, 4 * z < 2 * z := by
    change (U.card : ℝ) + (∑ i ∈ A.filter (fun i => (N i ∩ U).card < R), 4 * z) < _
    simp only [one_mul] at hU
    have hn : (Fintype.card V : ℝ) * p = z := mul_comm _ _
    rw [hn] at hU
    linarith
  have hB : B = ∅ := by
    by_contra hb
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hb
    have hsingle : 4 * z ≤ ∑ _j ∈ B, 4 * z :=
      Finset.single_le_sum (f := fun _ : α => (4 : ℝ) * z) (fun _ _ => by positivity) hi
    have hcard : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨U, ?_, ?_⟩
  · simpa only [hB, Finset.sum_empty, add_zero, z, mul_assoc] using hcost
  · intro i hi
    by_contra hn
    have hmem : i ∈ B := Finset.mem_filter.mpr ⟨hi, Nat.lt_of_not_ge hn⟩
    simp [hB] at hmem

end

end OwnedSpokeSampling
