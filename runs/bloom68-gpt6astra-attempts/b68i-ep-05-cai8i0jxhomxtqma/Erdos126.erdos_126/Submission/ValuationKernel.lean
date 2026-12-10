import Submission.ValuationLog
import Submission.SignedEnergy

/-!
# Positive-semidefinite divisibility kernels

A divisibility threshold is an antipodal residue kernel. Its quadratic form is
one half of a sum of squares, including at self-opposite residue classes.
Finite nonnegative sums of these thresholds give the truncated valuation kernel.
-/

namespace SumSupport.Valuation

open scoped BigOperators

lemma dvd_dist_iff_modEq (q a b : ℕ) : q ∣ Nat.dist a b ↔ a ≡ b [MOD q] := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.modEq_iff_dvd' h]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

/-- The difference between equal-residue and opposite-residue indicators. -/
noncomputable def threshold (q a b : ℕ) : ℝ :=
  (if q ∣ Nat.dist a b then 1 else 0) - (if q ∣ a + b then 1 else 0)

lemma threshold_eq_zmod (q a b : ℕ) :
    threshold q a b =
      (if (a : ZMod q) = b then 1 else 0) -
        (if (a : ZMod q) = -(b : ZMod q) then 1 else 0) := by
  have hs : q ∣ a + b ↔ (a : ZMod q) = -(b : ZMod q) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_eq_zero_iff_eq_neg]
  simp only [threshold, dvd_dist_iff_modEq, ← ZMod.natCast_eq_natCast_iff, hs]

section ResidueKernel

variable {G I : Type*} [AddGroup G] [Fintype G] [DecidableEq G] [Fintype I]

private noncomputable def residueVector (u r : G) : ℝ :=
  (if u = r then 1 else 0) - (if -u = r then 1 else 0)

private lemma residue_gram (u v : G) :
    (∑ r : G, residueVector u r * residueVector v r) =
      2 * ((if u = v then (1 : ℝ) else 0) - (if u = -v then 1 else 0)) := by
  classical
  simp only [residueVector, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ite_mul, zero_mul, one_mul]
  simp [neg_eq_iff_eq_neg, eq_comm]
  have hn : (v = -u) ↔ (u = -v) := by
    constructor <;> intro h <;> simpa using (congrArg Neg.neg h).symm
  simp only [hn]
  split_ifs <;> norm_num

lemma residue_kernel_psd (f : I → G) (x : I → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j *
      ((if f i = f j then (1 : ℝ) else 0) - (if f i = -f j then 1 else 0)) := by
  classical
  have hsq (r : G) :
      (∑ i, x i * residueVector (f i) r) ^ 2 =
        ∑ i, ∑ j, x i * x j * (residueVector (f i) r * residueVector (f j) r) := by
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have heq : (∑ r : G, (∑ i, x i * residueVector (f i) r) ^ 2) =
      2 * (∑ i, ∑ j, x i * x j *
        ((if f i = f j then (1 : ℝ) else 0) - (if f i = -f j then 1 else 0))) := by
    calc
      _ = ∑ r : G, ∑ i, ∑ j,
          x i * x j * (residueVector (f i) r * residueVector (f j) r) := by
        simp_rw [hsq]
      _ = ∑ i, ∑ r : G, ∑ j,
          x i * x j * (residueVector (f i) r * residueVector (f j) r) := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ r : G,
          x i * x j * (residueVector (f i) r * residueVector (f j) r) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := by
        simp_rw [← Finset.mul_sum, residue_gram]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hn : 0 ≤ ∑ r : G, (∑ i, x i * residueVector (f i) r) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [heq] at hn
  linarith

end ResidueKernel

lemma threshold_psd {I : Type*} [Fintype I] (q : ℕ) (hq : q ≠ 0)
    (a : I → ℕ) (x : I → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j * threshold q (a i) (a j) := by
  let _ : NeZero q := ⟨hq⟩
  simp_rw [threshold_eq_zmod]
  exact residue_kernel_psd (fun i => (a i : ZMod q)) x

/-- The integer-cutoff prime kernel. -/
noncomputable def kernel (p K a b : ℕ) : ℝ :=
  Real.log (p : ℝ) * (count p K (Nat.dist a b) - count p K (a + b))

lemma kernel_eq_sum (p K a b : ℕ) :
    kernel p K a b =
      Real.log (p : ℝ) * ∑ e ∈ Finset.range K, threshold (p ^ (e + 1)) a b := by
  simp only [kernel, count, ← Finset.sum_sub_distrib, threshold]

lemma kernel_psd {I : Type*} [Fintype I] {p : ℕ} (hp : p.Prime)
    (K : ℕ) (a : I → ℕ) (x : I → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j * kernel p K (a i) (a j) := by
  simp_rw [kernel_eq_sum, Finset.mul_sum]
  have heq : (∑ i, ∑ j, ∑ e ∈ Finset.range K,
      x i * x j * (Real.log (p : ℝ) * threshold (p ^ (e + 1)) (a i) (a j))) =
      ∑ e ∈ Finset.range K, Real.log (p : ℝ) *
        (∑ i, ∑ j, x i * x j * threshold (p ^ (e + 1)) (a i) (a j)) := by
    calc
      _ = ∑ i, ∑ e ∈ Finset.range K, ∑ j,
          x i * x j * (Real.log (p : ℝ) * threshold (p ^ (e + 1)) (a i) (a j)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ e ∈ Finset.range K, ∑ i, ∑ j,
          x i * x j * (Real.log (p : ℝ) * threshold (p ^ (e + 1)) (a i) (a j)) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [heq]
  exact Finset.sum_nonneg (fun e _ => mul_nonneg (Real.log_natCast_nonneg _)
    (threshold_psd _ (pow_ne_zero _ hp.ne_zero) a x))

lemma kernel_diag_nonneg (p K a : ℕ) : 0 ≤ kernel p K a a := by
  simp only [kernel, Nat.dist_self, count_zero]
  exact mul_nonneg (Real.log_natCast_nonneg _) (sub_nonneg.mpr (count_le _ _ _))

lemma kernel_diag_le {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) (a : ℕ) :
    kernel p (Nat.log p N) a a ≤ Real.log (N : ℝ) := by
  calc
    kernel p (Nat.log p N) a a ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) := by
      simp only [kernel, Nat.dist_self, count_zero]
      have := mul_nonneg (Real.log_natCast_nonneg p) (count_nonneg p (Nat.log p N) (a + a))
      nlinarith
    _ ≤ _ := log_cutoff_mul_log_le hp hN

lemma kernel_eq_factorization {p N a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hs : a + b ≤ N) :
    kernel p (Nat.log p N) a b = Real.log (p : ℝ) *
      ((Nat.dist a b).factorization p - ((a + b).factorization p : ℝ)) := by
  have hdist : Nat.dist a b ≤ N := by
    have : Nat.dist a b ≤ a + b := by unfold Nat.dist; omega
    omega
  rw [kernel, count_log_cutoff hp (Nat.dist_pos_of_ne hab).ne' hdist,
    count_log_cutoff hp (by omega) hs]

end SumSupport.Valuation
