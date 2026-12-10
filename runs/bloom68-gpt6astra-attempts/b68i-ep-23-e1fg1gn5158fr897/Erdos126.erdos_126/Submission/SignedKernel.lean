import Submission.ArithmeticDefs

/-!
# Positive semidefiniteness of the signed prime kernel

The truncated valuation is a finite sum of prime-power divisibility indicators,
including at zero. At each level, the difference between the congruence and
opposite-congruence indicators is half a Gram matrix of signed residue features.
Summing these matrices and multiplying by the nonnegative logarithm of the prime
proves positive semidefiniteness of `primeKernel`.
-/

namespace Erdos126Aux

open scoped BigOperators
open Matrix

@[simp] lemma truncVal_zero (p e : ℕ) : truncVal p e 0 = e := by
  simp [truncVal]

/-- The truncated valuation never exceeds the truncation exponent. -/
lemma truncVal_le (p e n : ℕ) : truncVal p e n ≤ e := by
  unfold truncVal
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- A truncated valuation counts the divisibility levels, also when `n = 0`. -/
lemma truncVal_eq_sum (p e n : ℕ) (hp : p.Prime) :
    truncVal p e n = ∑ k ∈ Finset.range e, if p ^ (k + 1) ∣ n then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [truncVal]
  simp only [truncVal, if_neg hn]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [hp.pow_dvd_iff_le_factorization hn]
    split_ifs <;> omega

/-- The signed feature of a residue: a point mass at `a` minus one at `-a`. -/
noncomputable def signedResidueFeature {q : ℕ} (a r : ZMod q) : ℝ :=
  (if a = r then 1 else 0) - (if -a = r then 1 else 0)

/-- The Gram matrix of signed residue features is twice the signed equality kernel. -/
lemma signedResidueFeature_gram {q : ℕ} [NeZero q] (a b : ZMod q) :
    (∑ r : ZMod q, signedResidueFeature a r * signedResidueFeature b r) =
      2 * ((if a = b then (1 : ℝ) else 0) - (if a = -b then 1 else 0)) := by
  classical
  have hdelta (x y : ZMod q) :
      (∑ r : ZMod q, (if x = r then (1 : ℝ) else 0) *
        (if y = r then 1 else 0)) = (if x = y then 1 else 0) := by
    simp
  simp only [signedResidueFeature, mul_sub, sub_mul, Finset.sum_sub_distrib]
  simp only [hdelta, neg_inj]
  simp only [neg_eq_iff_eq_neg]
  ring

/-- On a finite residue ring, equality minus opposite equality is half a Gram matrix. -/
theorem zmod_signedKernel_posSemidef {ι : Type*} [Fintype ι]
    {q : ℕ} [NeZero q] (a : ι → ZMod q) :
    Matrix.PosSemidef (fun i j => (if a i = a j then (1 : ℝ) else 0) -
      (if a i = -a j then 1 else 0)) := by
  classical
  let F : Matrix ι (ZMod q) ℝ := fun i r => signedResidueFeature (a i) r
  have hmatrix : (fun i j => (if a i = a j then (1 : ℝ) else 0) -
      (if a i = -a j then 1 else 0)) = (1 / 2 : ℝ) • (F * Fᴴ) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_trivial]
    change _ = (1 / 2 : ℝ) * ∑ r : ZMod q,
      signedResidueFeature (a i) r * signedResidueFeature (a j) r
    rw [signedResidueFeature_gram]
    ring
  rw [hmatrix]
  exact (Matrix.posSemidef_self_mul_conjTranspose F).smul (by norm_num)

/-- Divisibility of the natural distance is equality after casting to `ZMod`. -/
lemma dvd_dist_iff_zmod_eq (q a b : ℕ) :
    q ∣ Nat.dist a b ↔ (a : ZMod q) = (b : ZMod q) := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub hab, sub_eq_zero, eq_comm]
  · rw [Nat.dist_eq_sub_of_le_right hba, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub hba, sub_eq_zero]

/-- Divisibility of a sum is opposite equality after casting to `ZMod`. -/
lemma dvd_add_iff_zmod_eq_neg (q a b : ℕ) :
    q ∣ a + b ↔ (a : ZMod q) = -(b : ZMod q) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_eq_zero_iff_eq_neg]

/-- Each positive-modulus signed divisibility kernel is positive semidefinite. -/
theorem signedCongruenceKernel_posSemidef {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (q : ℕ) (hq : 0 < q) :
    Matrix.PosSemidef (fun i j => (if q ∣ Nat.dist (a i) (a j) then (1 : ℝ) else 0) -
      (if q ∣ a i + a j then 1 else 0)) := by
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  simpa only [dvd_dist_iff_zmod_eq, dvd_add_iff_zmod_eq_neg] using
    zmod_signedKernel_posSemidef (fun i => (a i : ZMod q))

/-- The prime kernel is the logarithmically weighted sum of its divisibility levels. -/
lemma primeKernel_eq_sum (p e a b : ℕ) (hp : p.Prime) :
    primeKernel p e a b = Real.log (p : ℝ) *
      ∑ k ∈ Finset.range e,
        ((if p ^ (k + 1) ∣ Nat.dist a b then (1 : ℝ) else 0) -
          (if p ^ (k + 1) ∣ a + b then 1 else 0)) := by
  simp [primeKernel, truncVal_eq_sum p e _ hp, Finset.sum_sub_distrib]

/-- The signed, truncated prime kernel is positive semidefinite on any finite family. -/
theorem primeKernel_posSemidef {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (p e : ℕ) (hp : p.Prime) :
    Matrix.PosSemidef (fun i j => primeKernel p e (a i) (a j)) := by
  classical
  let K (k : ℕ) : Matrix ι ι ℝ := fun i j =>
    (if p ^ (k + 1) ∣ Nat.dist (a i) (a j) then 1 else 0) -
      (if p ^ (k + 1) ∣ a i + a j then 1 else 0)
  have hsum : (∑ k ∈ Finset.range e, K k).PosSemidef :=
    Matrix.posSemidef_sum _ (fun k _ =>
      signedCongruenceKernel_posSemidef a (p ^ (k + 1)) (pow_pos hp.pos _))
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hmatrix : (fun i j => primeKernel p e (a i) (a j)) =
      Real.log (p : ℝ) • ∑ k ∈ Finset.range e, K k := by
    ext i j
    change primeKernel p e (a i) (a j) =
      Real.log (p : ℝ) * (∑ k ∈ Finset.range e, K k) i j
    rw [Matrix.sum_apply]
    exact primeKernel_eq_sum p e (a i) (a j) hp
  rw [hmatrix]
  exact hsum.smul hlog

/-- The prime kernel is symmetric, without needing primality for this identity. -/
lemma primeKernel_symm (p e a b : ℕ) :
    primeKernel p e a b = primeKernel p e b a := by
  simp only [primeKernel, Nat.dist_comm, Nat.add_comm]

/-- The diagonal entry in terms of the valuation of twice the argument. -/
lemma primeKernel_self (p e a : ℕ) :
    primeKernel p e a a = Real.log (p : ℝ) *
      ((e : ℝ) - (truncVal p e (2 * a) : ℝ)) := by
  simp only [primeKernel, Nat.dist_self, truncVal_zero, two_mul]

/-- The diagonal entries of a prime kernel are nonnegative. -/
lemma primeKernel_self_nonneg (p e a : ℕ) (hp : p.Prime) :
    0 ≤ primeKernel p e a a := by
  rw [primeKernel_self]
  apply mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))
  exact sub_nonneg.mpr (by exact_mod_cast truncVal_le p e (2 * a))

/-- The truncation exponent times the logarithm of the prime bounds the diagonal. -/
lemma primeKernel_self_le (p e a : ℕ) (hp : p.Prime) :
    primeKernel p e a a ≤ Real.log (p : ℝ) * (e : ℝ) := by
  rw [primeKernel_self]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _))
    (Real.log_nonneg (by exact_mod_cast hp.one_le))

end Erdos126Aux
