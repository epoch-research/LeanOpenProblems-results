import Submission.GPY.ExponentialKernel

/-!
# A harmonic bound for separated points

If positive distances in `[1/D,1]` are pairwise separated by at least
`1/D`, their reciprocal sum is at most `D(1 + log D)`.  The proof injects the
points into the natural-number bins `floor(D*d)` and uses the elementary
harmonic-number bound.  It is intended for the row-sum step of a large sieve.
-/

open Finset
open scoped BigOperators

namespace GPY.SeparatedHarmonic

/-- Reciprocal-sum bound for a separated family of positive distances. -/
theorem reciprocal_sum_le {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (D : ℕ) (hD : 0 < D)
    (hmin : ∀ i ∈ s, 1 ≤ (D : ℝ) * d i)
    (hmax : ∀ i ∈ s, d i ≤ 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ (D : ℝ) * |d i - d j|) :
    (∑ i ∈ s, 1 / d i) ≤ (D : ℝ) * (1 + Real.log D) := by
  classical
  let bucket : ι → ℕ := fun i => ⌊(D : ℝ) * d i⌋₊
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hdpos : ∀ i ∈ s, 0 < d i := by
    intro i hi
    have h := hmin i hi
    by_contra hnot
    have : d i ≤ 0 := le_of_not_gt hnot
    nlinarith
  have hbpos : ∀ i ∈ s, 1 ≤ bucket i := by
    intro i hi
    apply Nat.le_floor
    simpa using hmin i hi
  have hble : ∀ i ∈ s, bucket i ≤ D := by
    intro i hi
    have hprod : (D : ℝ) * d i ≤ D := by
      nlinarith [hmax i hi]
    have hh := Nat.floor_le_floor hprod
    simpa [bucket] using hh
  have hinj : Set.InjOn bucket s := by
    intro i hi j hj hij
    by_contra hne
    have hdi : 0 ≤ (D : ℝ) * d i := mul_nonneg hDpos.le (hdpos i hi).le
    have hdj : 0 ≤ (D : ℝ) * d j := mul_nonneg hDpos.le (hdpos j hj).le
    have hli : (bucket i : ℝ) ≤ (D : ℝ) * d i := Nat.floor_le hdi
    have hlj : (bucket j : ℝ) ≤ (D : ℝ) * d j := Nat.floor_le hdj
    have hui : (D : ℝ) * d i < (bucket i : ℝ) + 1 := Nat.lt_floor_add_one _
    have huj : (D : ℝ) * d j < (bucket j : ℝ) + 1 := Nat.lt_floor_add_one _
    have habs : |(D : ℝ) * d i - (D : ℝ) * d j| < 1 := by
      apply abs_lt.mpr
      rw [hij] at hli hui
      constructor <;> linarith
    have hsep' := hsep i hi j hj hne
    have heq : (D : ℝ) * |d i - d j| =
        |(D : ℝ) * d i - (D : ℝ) * d j| := by
      calc
        _ = |(D : ℝ) * (d i - d j)| := by
          rw [abs_mul, abs_of_nonneg hDpos.le]
        _ = _ := by rw [mul_sub]
    rw [heq] at hsep'
    linarith
  have hsubset : s.image bucket ⊆ Finset.Icc 1 D := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Icc.mpr ⟨hbpos i hi, hble i hi⟩
  have hpoint : ∀ i ∈ s, 1 / d i ≤ (D : ℝ) / (bucket i : ℝ) := by
    intro i hi
    have hbi : (0 : ℝ) < bucket i := by exact_mod_cast (hbpos i hi)
    have hfloor : (bucket i : ℝ) ≤ (D : ℝ) * d i :=
      Nat.floor_le (mul_nonneg hDpos.le (hdpos i hi).le)
    apply (div_le_div_iff₀ (hdpos i hi) hbi).2
    nlinarith
  have hharm : (∑ m ∈ Finset.Icc 1 D, (D : ℝ) / (m : ℝ)) =
      (D : ℝ) * (harmonic D : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum, div_eq_mul_inv]
  calc
    _ ≤ ∑ i ∈ s, (D : ℝ) / (bucket i : ℝ) := Finset.sum_le_sum hpoint
    _ = ∑ m ∈ s.image bucket, (D : ℝ) / (m : ℝ) := by
      symm
      exact Finset.sum_image hinj
    _ ≤ ∑ m ∈ Finset.Icc 1 D, (D : ℝ) / (m : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
      intro m hm hnot
      positivity
    _ = (D : ℝ) * (harmonic D : ℝ) := hharm
    _ ≤ (D : ℝ) * (1 + Real.log D) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log D) hDpos.le

#print axioms reciprocal_sum_le

end GPY.SeparatedHarmonic
