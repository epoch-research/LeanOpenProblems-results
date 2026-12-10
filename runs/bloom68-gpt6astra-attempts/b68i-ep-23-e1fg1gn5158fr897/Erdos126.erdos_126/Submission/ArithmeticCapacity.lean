import Submission.ColorBound
import Submission.SignedKernel
import Submission.MatrixCapacity
import Submission.HeightCover
import Submission.Normalization

/-!
# A polynomial bound for the size of a set with smooth pairwise sums

The signed prime-power kernels are positive semidefinite. Their sum has
nonpositive off-diagonal entries, so matrix capacity bounds every row of
primitive pair heights. Primitive height witnesses then bound the cardinality.
-/

namespace Erdos126Aux

open scoped BigOperators

/-- A partial sum of the logarithmic prime factorization is at most the logarithm. -/
lemma sum_factorization_log_le {n : ℕ} (hn : 0 < n) (S : Finset ℕ) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ)) ≤ Real.log (n : ℝ) := by
  calc
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ S ∪ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
    _ = Real.log (n : ℝ) :=
      (log_eq_sum_factorization_of_support hn Finset.subset_union_right).symm

/-- Closed prime support makes the sum of the signed kernels nonpositive
away from the diagonal. -/
lemma sum_primeKernel_nonpos {S : Finset ℕ} {e : ℕ → ℕ} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hsupp : (a + b).primeFactors ⊆ S)
    (hcap : ∀ p ∈ S, (a + b).factorization p ≤ e p) :
    (∑ p ∈ S, primeKernel p (e p) a b) ≤ 0 := by
  have hd : 0 < Nat.dist a b := Nat.dist_pos_of_ne hab
  have hs : 0 < a + b := by omega
  have hlog : Real.log (Nat.dist a b : ℝ) ≤ Real.log ((a + b : ℕ) : ℝ) := by
    apply Real.log_le_log (by exact_mod_cast hd)
    exact_mod_cast (show Nat.dist a b ≤ a + b by unfold Nat.dist; omega)
  calc
    (∑ p ∈ S, primeKernel p (e p) a b) ≤
        ∑ p ∈ S, (((Nat.dist a b).factorization p : ℝ) * Real.log (p : ℝ) -
          ((a + b).factorization p : ℝ) * Real.log (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      simp only [primeKernel, truncVal, if_neg hd.ne', if_neg hs.ne',
        min_eq_right (hcap p hp)]
      have hmin : ((min (e p) ((Nat.dist a b).factorization p) : ℕ) : ℝ) ≤
          ((Nat.dist a b).factorization p : ℝ) := by exact_mod_cast min_le_right _ _
      nlinarith [mul_le_mul_of_nonneg_left hmin (Real.log_natCast_nonneg p)]
    _ = (∑ p ∈ S, ((Nat.dist a b).factorization p : ℝ) * Real.log (p : ℝ)) -
        Real.log ((a + b : ℕ) : ℝ) := by
      rw [Finset.sum_sub_distrib, log_eq_sum_factorization_of_support hs hsupp]
    _ ≤ Real.log (Nat.dist a b : ℝ) - Real.log ((a + b : ℕ) : ℝ) :=
      sub_le_sub_right (sum_factorization_log_le hd S) _
    _ ≤ 0 := sub_nonpos.mpr hlog

/-- The arithmetic row capacity for any caps dominating the exponents in the
pair sums. No primitivity assumption is needed for this estimate. -/
theorem arithmetic_row_capacity {A S : Finset ℕ} (e : ℕ → ℕ)
    (hA : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S)
    (hcap : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ p ∈ S,
      (a + b).factorization p ≤ e p) (a : ℕ) (ha : a ∈ A) :
    (∑ b ∈ A, (pairHeight a b) ^ 2) ≤
      8 * (S.card : ℝ) * (∑ p ∈ S, Real.log (p : ℝ) * (e p : ℝ)) ^ 2 := by
  classical
  let Kp : S → Matrix A A ℝ := fun p i j => primeKernel p (e p) i j
  let W : ℝ := ∑ p ∈ S, Real.log (p : ℝ) * (e p : ℝ)
  have hPSD (p : S) : (Kp p).PosSemidef :=
    primeKernel_posSemidef (fun i : A => (i : ℕ)) p (e p) (hS p p.property)
  have hW : 0 ≤ W := Finset.sum_nonneg fun p _ =>
    mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
  have hoff : ∀ i j : A, i ≠ j → (∑ p : S, Kp p) i j ≤ 0 := by
    intro i j hij
    have hne : (i : ℕ) ≠ j := fun h => hij (Subtype.ext h)
    rw [Matrix.sum_apply]
    change (∑ p : S, primeKernel p (e p) i j) ≤ 0
    rw [Finset.sum_coe_sort S (fun p : ℕ => primeKernel p (e p) i j)]
    exact sum_primeKernel_nonpos (hA i i.property) (hA j j.property) hne
      (hsupp i i.property j j.property hne) (hcap i i.property j j.property hne)
  have hdiag : ∀ i : A, (∑ p : S, Kp p) i i ≤ W := by
    intro i
    rw [Matrix.sum_apply]
    change (∑ p : S, primeKernel p (e p) i i) ≤ W
    rw [Finset.sum_coe_sort S (fun p : ℕ => primeKernel p (e p) i i)]
    exact Finset.sum_le_sum fun p hp => primeKernel_diag_le p (e p) i (hS p hp)
  have hR : ∀ i j : A, 0 ≤ pairHeight i j := by
    intro i j
    exact pairHeight_nonneg (hA i i.property) (hA j j.property)
  have hRle : ∀ i j : A,
      pairHeight i j ≤ 2 * ∑ p : S, max (-Kp p i j) 0 := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [pairHeight_self]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => le_max_right _ _)
    · have hne : (i : ℕ) ≠ j := fun h => hij (Subtype.ext h)
      change pairHeight i j ≤ 2 * ∑ p : S, max (-primeKernel p (e p) i j) 0
      rw [Finset.sum_coe_sort S (fun p : ℕ => max (-primeKernel p (e p) i j) 0)]
      exact pairHeight_le_primeKernel_negPart (hA i i.property) (hA j j.property) hS
        (hsupp i i.property j j.property hne) (hcap i i.property j j.property hne)
  have h := matrix_row_capacity_of_le_negPart Kp
    (fun i j : A => pairHeight i j) hPSD hW hoff hdiag hR hRle ⟨a, ha⟩
  simp only [Fintype.card_coe] at h
  change (∑ b : A, (pairHeight a b) ^ 2) ≤ 8 * (S.card : ℝ) * W ^ 2 at h
  rw [Finset.sum_coe_sort A (fun b : ℕ => (pairHeight a b) ^ 2)] at h
  exact h

/-- The largest exponent of a prime occurring among the distinct pair sums. -/
def sumExponent (A : Finset ℕ) (p : ℕ) : ℕ :=
  A.offDiag.sup (fun q => (q.1 + q.2).factorization p)

lemma factorization_add_le_sumExponent {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (p : ℕ) :
    (a + b).factorization p ≤ sumExponent A p := by
  exact Finset.le_sup (f := fun q : ℕ × ℕ => (q.1 + q.2).factorization p)
    (b := (a, b)) (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)

/-- Each maximal prime-power contribution is bounded by the logarithm of twice
an upper bound for the vertices. -/
lemma sumExponent_mul_log_le {A : Finset ℕ} {H p : ℕ}
    (hA : ∀ a ∈ A, 0 < a) (hmax : ∀ a ∈ A, a ≤ H) (hp : p.Prime) :
    Real.log (p : ℝ) * (sumExponent A p : ℝ) ≤ Real.log ((2 * H : ℕ) : ℝ) := by
  classical
  by_cases hne : A.offDiag.Nonempty
  · obtain ⟨q, hq, heq⟩ := Finset.exists_mem_eq_sup A.offDiag hne
      (fun q => (q.1 + q.2).factorization p)
    have hqa := (Finset.mem_offDiag.mp hq).1
    have hqb := (Finset.mem_offDiag.mp hq).2.1
    have hpos : 0 < q.1 + q.2 := by have := hA q.1 hqa; omega
    have hle : q.1 + q.2 ≤ 2 * H := by
      have := hmax q.1 hqa
      have := hmax q.2 hqb
      omega
    calc
      Real.log (p : ℝ) * (sumExponent A p : ℝ) =
          ((q.1 + q.2).factorization p : ℝ) * Real.log (p : ℝ) := by
        unfold sumExponent
        rw [heq, mul_comm]
      _ ≤ Real.log ((q.1 + q.2 : ℕ) : ℝ) := factorization_mul_log_le_log hp hpos
      _ ≤ Real.log ((2 * H : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
  · have hempty : A.offDiag = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simpa [sumExponent, hempty] using Real.log_natCast_nonneg (2 * H)

/-- The total logarithmic capacity is at most twice the prime count times the
logarithmic height. -/
lemma logCapacity_le {A S : Finset ℕ} {H : ℕ}
    (hA : ∀ a ∈ A, 0 < a) (hmax : ∀ a ∈ A, a ≤ H) (hH : 2 ≤ H)
    (hS : ∀ p ∈ S, p.Prime) :
    (∑ p ∈ S, Real.log (p : ℝ) * (sumExponent A p : ℝ)) ≤
      2 * (S.card : ℝ) * Real.log (H : ℝ) := by
  have hlog : Real.log ((2 * H : ℕ) : ℝ) ≤ 2 * Real.log (H : ℝ) := by
    have hpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
    rw [Nat.cast_mul, Real.log_mul (by norm_num) hpos.ne']
    have hl : Real.log (2 : ℝ) ≤ Real.log (H : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hH)
    norm_num only [Nat.cast_ofNat]
    linarith
  calc
    (∑ p ∈ S, Real.log (p : ℝ) * (sumExponent A p : ℝ)) ≤
        ∑ _p ∈ S, Real.log ((2 * H : ℕ) : ℝ) :=
      Finset.sum_le_sum fun p hp => sumExponent_mul_log_le hA hmax (hS p hp)
    _ = (S.card : ℝ) * Real.log ((2 * H : ℕ) : ℝ) := by simp
    _ ≤ (S.card : ℝ) * (2 * Real.log (H : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ = 2 * (S.card : ℝ) * Real.log (H : ℝ) := by ring

/-- Polynomial cardinality bound for primitive positive sets. -/
theorem primeSumCount_polynomial_bound_primitive (A : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a) (hg : A.gcd id = 1) :
    A.card ≤ 1 + 32 * (primeSumCount A) ^ 3 * (primeSumCount A + 1) ^ 2 := by
  classical
  by_cases hsmall : A.card ≤ 1
  · exact hsmall.trans (Nat.le_add_right 1 _)
  have hcard : 2 ≤ A.card := by omega
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨H, hH, hsup⟩ := Finset.exists_mem_eq_sup A hne id
  have hmax : ∀ a ∈ A, a ≤ H := by
    intro a ha
    have hle : a ≤ A.sup id := Finset.le_sup (f := id) ha
    simpa only [hsup, id_eq] using hle
  have hH2 : 2 ≤ H := by
    by_contra h
    have hbound : A.card ≤ 1 := Finset.card_le_one.mpr (by
      intro a ha b hb
      have := hmax a ha
      have := hmax b hb
      have := hA a ha
      have := hA b hb
      omega)
    omega
  let S : Finset ℕ := (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hsupp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S := by
    intro a ha b hb hab
    exact primeFactors_add_subset_sumProduct ha hb hab
  let W : ℝ := ∑ p ∈ S, Real.log (p : ℝ) * (sumExponent A p : ℝ)
  have hW : 0 ≤ W := Finset.sum_nonneg fun p _ =>
    mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
  have hWle : W ≤ 2 * (S.card : ℝ) * Real.log (H : ℝ) :=
    logCapacity_le hA hmax hH2 hS
  have hrow : ∀ a ∈ A, ∑ b ∈ A, (pairHeight a b) ^ 2 ≤
      8 * (S.card : ℝ) * W ^ 2 := by
    intro a ha
    apply arithmetic_row_capacity (sumExponent A) hA hS hsupp _ a ha
    intro i hi j hj hij p _
    exact factorization_add_le_sumExponent hi hj hij p
  simpa only [S, primeSumCount] using
    card_le_of_height_row_capacity hA hg hH hmax hH2 hS hsupp hW hWle hrow

/-- Uniform polynomial cardinality bound, allowing zero and arbitrary common gcd. -/
theorem primeSumCount_polynomial_bound (A : Finset ℕ) :
    A.card ≤ 2 + 32 * (primeSumCount A) ^ 3 * (primeSumCount A + 1) ^ 2 :=
  card_bound_of_primitive_bound primeSumCount_polynomial_bound_primitive A

end Erdos126Aux
