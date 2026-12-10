import Submission.Kernel

/-!
# A bound for a single prime-power class

Sum the kernels on `B × B`, using weight `log q` at every level of `q` up to
`log_q M`. The two estimates for this sum come from grouping by pairs and by
prime powers, respectively.
-/

namespace Erdos126

noncomputable section

private lemma count_levels {q n M : ℕ} (hq : q.Prime) (hn : 0 < n) (hnM : n ≤ M) :
    (∑ j ∈ Finset.Ioc 0 (Nat.log q M), if q ^ j ∣ n then (1 : ℝ) else 0) =
      (n.factorization q : ℝ) := by
  have hpow : q ^ n.factorization q ∣ n :=
    (hq.pow_dvd_iff_le_factorization hn.ne').2 le_rfl
  have hv := Nat.le_log_of_pow_le hq.one_lt ((Nat.le_of_dvd hn hpow).trans hnM)
  have hf : (Finset.Ioc 0 (Nat.log q M)).filter (fun j => q ^ j ∣ n) =
      Finset.Ioc 0 (n.factorization q) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ioc, hq.pow_dvd_iff_le_factorization hn.ne']
    omega
  rw [Finset.sum_boole, hf]
  simp

private def classEntry (S : Finset ℕ) (M x y : ℕ) : ℝ :=
  ∑ q ∈ S, (∑ j ∈ Finset.Ioc 0 (Nat.log q M), kernel q j x y) * Real.log q

private lemma classEntry_neg {S : Finset ℕ} {M x y : ℕ} (hprime : ∀ q ∈ S, Nat.Prime q)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (hM : normSum x y ≤ M)
    (hsupp : (normSum x y).primeFactors ⊆ S) : classEntry S M x y < 0 := by
  have hd := normDiff_pos hxy
  have hm := normSum_pos (y := y) hx
  have hdm := normDiff_lt_normSum hx hy
  calc
    _ = ∑ q ∈ S, (((normDiff x y).factorization q : ℝ) * Real.log q -
        ((normSum x y).factorization q : ℝ) * Real.log q) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [kernel, Finset.sum_sub_distrib, count_levels (hprime q hq) hd (hdm.le.trans hM),
        count_levels (hprime q hq) hm hM, sub_mul]
    _ ≤ Real.log (normDiff x y) - Real.log (normSum x y) := by
      rw [Finset.sum_sub_distrib, sum_factor_log_eq hm.ne' hsupp]
      exact sub_le_sub_right (sum_factor_log_le hd.ne' S) _
    _ < 0 := sub_neg.mpr (Real.log_lt_log (by exact_mod_cast hd) (by exact_mod_cast hdm))

private lemma classEntry_le {S : Finset ℕ} {M x y : ℕ} (hprime : ∀ q ∈ S, Nat.Prime q)
    (hM : 0 < M) : classEntry S M x y ≤ (S.card : ℝ) * Real.log M := by
  calc
    _ ≤ ∑ _q ∈ S, Real.log M := by
      refine Finset.sum_le_sum fun q hq => ?_
      calc
        _ ≤ (∑ _j ∈ Finset.Ioc 0 (Nat.log q M), (1 : ℝ)) * Real.log q := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg q)
          refine Finset.sum_le_sum fun j _ => ?_
          unfold kernel
          split_ifs <;> norm_num
        _ = Real.log ((q : ℝ) ^ Nat.log q M) := by simp [Real.log_pow]
        _ ≤ Real.log M := Real.log_le_log (pow_pos (by exact_mod_cast (hprime q hq).pos) _)
          (by exact_mod_cast Nat.pow_log_le_self q hM.ne')
    _ = _ := by simp [nsmul_eq_mul]

private def levelWeight (B : Finset ℕ) (q j : ℕ) : ℝ :=
  (∑ x ∈ B, ∑ y ∈ B, kernel q j x y) * Real.log q

private def classWeight (B S : Finset ℕ) (M : ℕ) : ℝ :=
  ∑ q ∈ S, ∑ j ∈ Finset.Ioc 0 (Nat.log q M), levelWeight B q j

/-- Regroup the weighted levels by their ordered pair from `B`. -/
private lemma classWeight_eq (B S : Finset ℕ) (M : ℕ) :
    classWeight B S M = ∑ x ∈ B, ∑ y ∈ B, classEntry S M x y := by
  unfold classWeight levelWeight classEntry
  simp_rw [Finset.sum_mul]
  conv_lhs => arg 2; intro q; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => arg 2; intro q; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma classWeight_le {B S : Finset ℕ} {M : ℕ} (hpos : ∀ x ∈ B, 0 < x)
    (hprime : ∀ q ∈ S, Nat.Prime q) (hM : 0 < M)
    (hdiam : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → normSum x y ≤ M)
    (hsupp : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (normSum x y).primeFactors ⊆ S) :
    classWeight B S M ≤ (B.card : ℝ) * ((S.card : ℝ) * Real.log M) := by
  rw [classWeight_eq]
  calc
    _ ≤ ∑ _x ∈ B, (S.card : ℝ) * Real.log M := by
      refine Finset.sum_le_sum fun x hx => ?_
      calc
        _ ≤ ∑ y ∈ B, if x = y then (S.card : ℝ) * Real.log M else 0 := by
          refine Finset.sum_le_sum fun y hy => ?_
          split_ifs with h
          · exact classEntry_le hprime hM
          · exact (classEntry_neg hprime (hpos x hx) (hpos y hy) h
              (hdiam x hx y hy h) (hsupp x hx y hy h)).le
        _ = _ := by simp [hx]
    _ = _ := by simp [nsmul_eq_mul]

private lemma block_le_classWeight {B S : Finset ℕ} {a p k M : ℕ}
    (hpos : ∀ x ∈ B, 0 < x) (ha : 0 < a)
    (hprime : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S) (hkM : p^k ≤ M)
    (hlevel : ∀ x ∈ B, p^k ∣ normSum a x) :
    (B.card : ℝ) * ((B.card : ℝ) * (↑(k - (2 : ℕ).factorization p) : ℝ) * Real.log p) ≤
      classWeight B S M := by
  let J := Finset.Ioc ((2 : ℕ).factorization p) k
  have hk := Nat.le_log_of_pow_le (hprime p hp).one_lt hkM
  have hsub : J ⊆ Finset.Ioc 0 (Nat.log p M) := by
    intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hj
    exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hl, hu.trans hk⟩
  have hnonneg : ∀ q ∈ S, ∀ j ∈ Finset.Ioc 0 (Nat.log q M), 0 ≤ levelWeight B q j :=
    fun q hq j hj => mul_nonneg (kernel_nonneg B (hprime q hq) (Finset.mem_Ioc.mp hj).1 hpos)
      (Real.log_natCast_nonneg q)
  have hblock (j : ℕ) (hj : j ∈ J) : levelWeight B p j = (B.card : ℝ) * B.card * Real.log p := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hj
    unfold levelWeight
    congr 1
    calc
      _ = ∑ _x ∈ B, ∑ _y ∈ B, (1 : ℝ) := Finset.sum_congr rfl fun x hx =>
        Finset.sum_congr rfl fun y hy =>
          kernel_block (hprime p hp) ha (hpos x hx) (hpos y hy) hl hu (hlevel x hx) (hlevel y hy)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ = ∑ _j ∈ J, (B.card : ℝ) * B.card * Real.log p := by simp [J, nsmul_eq_mul]; ring
    _ = ∑ j ∈ J, levelWeight B p j := Finset.sum_congr rfl fun j hj => (hblock j hj).symm
    _ ≤ ∑ j ∈ Finset.Ioc 0 (Nat.log p M), levelWeight B p j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hnonneg p hp j hj
    _ ≤ classWeight B S M := Finset.single_le_sum (fun q hq => Finset.sum_nonneg (hnonneg q hq)) hp

theorem class_bound (B S : Finset ℕ) {a p k M : ℕ}
    (hpos : ∀ x ∈ B, 0 < x) (ha : 0 < a)
    (hprime : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S)
    (hM : 0 < M) (hkM : p^k ≤ M)
    (hlevel : ∀ x ∈ B, p^k ∣ normSum a x)
    (hdiam : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → normSum x y ≤ M)
    (hsupp : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (normSum x y).primeFactors ⊆ S) :
    (B.card : ℝ) * (↑(k - (2 : ℕ).factorization p) : ℝ) * Real.log p ≤
      (S.card : ℝ) * Real.log M := by
  by_cases hB : B.card = 0
  · simp only [hB, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · have hcard : 0 < (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB
    exact le_of_mul_le_mul_left ((block_le_classWeight hpos ha hprime hp hkM hlevel).trans
      (classWeight_le hpos hprime hM hdiam hsupp)) hcard

end

end Erdos126
