import Submission.Maynard.WheelProductLimit

/-!
# Wheel-harmonic weight on multiples

The squarefree reciprocal-totient weight on multiples of `d` is bounded by
its weight at `d` times the unrestricted scalar weight sum.  The proof is
an injective quotient reindexing, using exact totient factorization on
squarefree inputs.  This bound is the scalar ingredient for removing
cross-coordinate common factors from independent box samples.
-/

open Finset Set Real Classical
open scoped BigOperators

namespace Maynard.HarmonicMultiples

open Maynard.CollisionBudget Maynard.TotientWeights

/-- The scalar weight of a positive multiple is at most the product of the
weights at the divisor and complementary quotient. -/
theorem harmonicWeight_le_divisor_mul {W d n : ℕ} (hn : 0 < n) (hdn : d ∣ n) :
    harmonicWeight W n ≤ harmonicWeight W d * harmonicWeight W (n / d) := by
  by_cases hs : Squarefree n ∧ Nat.Coprime W n
  · have hdsq : Squarefree d := Squarefree.squarefree_of_dvd hdn hs.1
    have hqdiv : n / d ∣ n := Nat.div_dvd_of_dvd hdn
    have hqsq : Squarefree (n / d) := Squarefree.squarefree_of_dvd hqdiv hs.1
    have hdc : Nat.Coprime W d := Nat.Coprime.of_dvd_right hdn hs.2
    have hqc : Nat.Coprime W (n / d) := Nat.Coprime.of_dvd_right hqdiv hs.2
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hcop : Nat.Coprime d (n / d) := Nat.coprime_of_squarefree_mul (by simpa [hmul] using hs.1)
    have hφ : (n.totient : ℝ) = (d.totient : ℝ) * ((n / d).totient : ℝ) := by
      exact_mod_cast (show n.totient = d.totient * (n / d).totient from by
        calc
          n.totient = (d * (n / d)).totient := congrArg Nat.totient hmul.symm
          _ = _ := Nat.totient_mul hcop)
    change (if Squarefree n ∧ Nat.Coprime W n then 1 / (n.totient : ℝ) else 0) ≤
      (if Squarefree d ∧ Nat.Coprime W d then 1 / (d.totient : ℝ) else 0) *
      (if Squarefree (n / d) ∧ Nat.Coprime W (n / d) then
        1 / ((n / d).totient : ℝ) else 0)
    rw [if_pos hs, if_pos ⟨hdsq, hdc⟩, if_pos ⟨hqsq, hqc⟩, hφ]
    exact le_of_eq (by ring)
  · change (if Squarefree n ∧ Nat.Coprime W n then 1 / (n.totient : ℝ) else 0) ≤ _
    rw [if_neg hs]
    exact mul_nonneg (harmonicWeight_nonneg W d) (harmonicWeight_nonneg W (n / d))

/-- Scalar harmonic sum restricted to multiples of `d`. -/
noncomputable def harmonicMultiples (W R d : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 R, if d ∣ n then harmonicWeight W n else 0

theorem harmonicMultiples_nonneg (W R d : ℕ) : 0 ≤ harmonicMultiples W R d := by
  unfold harmonicMultiples
  apply Finset.sum_nonneg
  intro n hn
  split_ifs <;> simp [harmonicWeight_nonneg]

/-- The sum over multiples of a positive divisor is at most its scalar
weight times the full scalar weight. -/
theorem harmonicMultiples_le {W R d : ℕ} (hd : 0 < d) :
    harmonicMultiples W R d ≤ harmonicWeight W d * harmonicSum W R := by
  let T := (Finset.Icc 1 R).filter (fun n => d ∣ n)
  let Q := T.image (fun n => n / d)
  have hT (n : ℕ) (hn : n ∈ T) : 1 ≤ n ∧ n ≤ R ∧ d ∣ n := by
    have h := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_Icc.mp h.1).1, (Finset.mem_Icc.mp h.1).2, h.2⟩
  have hinj : Set.InjOn (fun n : ℕ => n / d) T := by
    intro a ha b hb hab
    change a / d = b / d at hab
    calc
      a = d * (a / d) := (Nat.mul_div_cancel' (hT a ha).2.2).symm
      _ = d * (b / d) := by rw [hab]
      _ = b := Nat.mul_div_cancel' (hT b hb).2.2
  have hQ : Q ⊆ Finset.Icc 1 R := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
    have hn' := hT n hn
    have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn'.1 hn'.2.2) hd
    exact Finset.mem_Icc.mpr ⟨hqpos, (Nat.div_le_self n d).trans hn'.2.1⟩
  calc
    harmonicMultiples W R d = ∑ n ∈ T, harmonicWeight W n := by
      unfold harmonicMultiples T
      rw [Finset.sum_filter]
    _ ≤ ∑ n ∈ T, harmonicWeight W d * harmonicWeight W (n / d) := by
      apply Finset.sum_le_sum
      intro n hn
      exact harmonicWeight_le_divisor_mul (hT n hn).1 (hT n hn).2.2
    _ = harmonicWeight W d * ∑ q ∈ Q, harmonicWeight W q := by
      rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ harmonicWeight W d * harmonicSum W R := by
      apply mul_le_mul_of_nonneg_left _ (harmonicWeight_nonneg W d)
      unfold harmonicSum
      apply Finset.sum_le_sum_of_subset_of_nonneg hQ
      intro q hq hnot
      exact harmonicWeight_nonneg W q

/-- The square of the scalar harmonic weight is exactly the collision edge
weight, including all zero cases. -/
theorem harmonicWeight_sq_eq_edgeWeight (W d : ℕ) :
    harmonicWeight W d ^ 2 = edgeWeight W d := by
  unfold harmonicWeight edgeWeight
  split_ifs <;> simp [div_pow]

#print axioms harmonicWeight_le_divisor_mul
#print axioms harmonicMultiples_le
#print axioms harmonicWeight_sq_eq_edgeWeight

end Maynard.HarmonicMultiples
