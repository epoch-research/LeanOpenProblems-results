import Submission.LogMatching

/-!
# Arithmetic cancellation kernels and matching

The arithmetic correction to the logarithmic kernel is a sum of nonnegatively
weighted indicator Gram kernels.  Their permutation comparison is an elementary
finite Cauchy--Schwarz inequality; no conditional negative definiteness or
analytic representation of logarithms is used.
-/

noncomputable section

namespace ArithmeticMatching

/-- The logarithms of any selection of prime powers in `n` sum to at most
`log n`.  This also holds at `n = 0`, with the usual junk values. -/
theorem sum_log_mul_padicValNat_le_log (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (n : ℕ) :
    (∑ p ∈ S, Real.log (p : ℝ) * (padicValNat p n : ℝ)) ≤ Real.log (n : ℝ) := by
  classical
  let f : ℕ → ℝ := fun p => (n.factorization p : ℝ) * Real.log (p : ℝ)
  have hzero (p : ℕ) (hp : p ∉ n.primeFactors) : f p = 0 := by
    have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [f, hz]
  calc
    (∑ p ∈ S, Real.log (p : ℝ) * (padicValNat p n : ℝ)) = ∑ p ∈ S, f p := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [f, Nat.factorization_def n (hprime p hp), mul_comm]
    _ ≤ ∑ p ∈ S ∪ n.primeFactors, f p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro p hp hpS
      have hpp := Nat.prime_of_mem_primeFactors ((Finset.mem_union.mp hp).resolve_left hpS)
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hpp.one_le))
    _ = ∑ p ∈ n.primeFactors, f p := by
      symm
      exact Finset.sum_subset Finset.subset_union_right (fun p _ hp => hzero p hp)
    _ = Real.log (n : ℝ) := by
      rw [Real.log_nat_eq_sum_factorization n]
      rfl

/-- Equality in the prime-logarithm bound when every prime factor is included.
No positivity assumption on `n` is needed. -/
theorem sum_log_mul_padicValNat_eq_log (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (n : ℕ) (hsupp : n.primeFactors ⊆ S) :
    (∑ p ∈ S, Real.log (p : ℝ) * (padicValNat p n : ℝ)) = Real.log (n : ℝ) := by
  classical
  rw [Real.log_nat_eq_sum_factorization n, Finsupp.sum, Nat.support_factorization]
  calc
    (∑ p ∈ S, Real.log (p : ℝ) * (padicValNat p n : ℝ)) =
        ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.factorization_def n (hprime p hp), mul_comm]
    _ = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
      symm
      apply Finset.sum_subset hsupp
      intro p _ hp
      have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]

section Baseline

variable {V : Type*} [Fintype V]

/-- The lower permutation comparison satisfied by the arithmetic baseline. -/
def PermutationLowerBound (B : V → V → ℝ) : Prop :=
  ∀ P : V ≃ V, 2 * (∑ i, ∑ j, B i j) ≤
    (Fintype.card V : ℝ) * ((∑ i, B i i) + ∑ i, B i (P i))

namespace PermutationLowerBound

/-- Finite Cauchy--Schwarz applied to `f i + f (P i)`.  In particular, this
works for arbitrary permutations, not just involutions. -/
theorem rank_one (f : V → ℝ) :
    PermutationLowerBound (fun i j => f i * f j) := by
  classical
  intro P
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun _ => (1 : ℝ)) (fun i => f i + f (P i))
  have hP := P.sum_comp f
  have hP2 := P.sum_comp (fun i => f i ^ 2)
  have hexpand : (∑ i, (f i + f (P i)) ^ 2) =
      2 * ((∑ i, f i * f i) + ∑ i, f i * f (P i)) := by
    simp_rw [add_sq, mul_assoc]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hP2]
    simp only [sq]
    ring
  have htotal : (∑ i, ∑ j, f i * f j) = (∑ i, f i) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Finset.sum_add_distrib, hP, hexpand] at hCS
  rw [htotal]
  nlinarith only [hCS]

theorem zero : PermutationLowerBound (fun (_ _ : V) => 0) := by
  intro P
  simp

theorem add {B C : V → V → ℝ}
    (hB : PermutationLowerBound B) (hC : PermutationLowerBound C) :
    PermutationLowerBound (fun i j => B i j + C i j) := by
  intro P
  have hb := hB P
  have hc := hC P
  simp only [Finset.sum_add_distrib]
  nlinarith only [hb, hc]

theorem nonneg_mul {B : V → V → ℝ} (hB : PermutationLowerBound B)
    (c : ℝ) (hc : 0 ≤ c) : PermutationLowerBound (fun i j => c * B i j) := by
  intro P
  have h := mul_le_mul_of_nonneg_left (hB P) hc
  simp only [← Finset.mul_sum]
  nlinarith only [h]

theorem sum {W : Type*} (T : Finset W) (B : W → V → V → ℝ)
    (hB : ∀ k ∈ T, PermutationLowerBound (B k)) :
    PermutationLowerBound (fun i j => ∑ k ∈ T, B k i j) := by
  classical
  revert hB
  induction T using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.sum_empty] using (zero (V := V))
  | @insert k T hk ih =>
      intro hB
      simp only [Finset.sum_insert hk]
      exact (hB k (Finset.mem_insert_self k T)).add
        (ih (fun l hl => hB l (Finset.mem_insert_of_mem hl)))

/-- The elementary indicator-kernel comparison. -/
theorem indicator (q : V → Prop) [DecidablePred q] :
    PermutationLowerBound (fun i j => if q i ∧ q j then 1 else 0) := by
  convert rank_one (fun i => if q i then (1 : ℝ) else 0) using 1
  funext i j
  by_cases hi : q i <;> by_cases hj : q j <;> simp [hi, hj]

/-- In particular, the block kernel of every finset has the comparison. -/
theorem block [DecidableEq V] (B : Finset V) :
    PermutationLowerBound (fun i j => if i ∈ B ∧ j ∈ B then 1 else 0) :=
  indicator (fun i => i ∈ B)

/-- Minimums of natural-valued functions are sums of level-set indicators. -/
theorem min_nat (v : V → ℕ) :
    PermutationLowerBound (fun i j => ((min (v i) (v j) : ℕ) : ℝ)) := by
  classical
  let M := Finset.univ.sup v
  have hM (i : V) : v i ≤ M := Finset.le_sup (Finset.mem_univ i)
  have heq (i j : V) : ((min (v i) (v j) : ℕ) : ℝ) =
      ∑ k ∈ Finset.range M, if k < v i ∧ k < v j then (1 : ℝ) else 0 := by
    have hf : (Finset.range M).filter (fun k => k < v i ∧ k < v j) =
        Finset.range (min (v i) (v j)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h.1 (hM i), h⟩⟩
    rw [← Finset.sum_filter, hf]
    simp
  have h := sum (Finset.range M)
    (fun k i j => if k < v i ∧ k < v j then (1 : ℝ) else 0)
    (fun k _ => indicator (fun i => k < v i))
  simpa only [← heq] using h

/-- Equal-value kernels are sums of the indicators of their fibers. -/
theorem eq {W : Type*} [DecidableEq W] (v : V → W) :
    PermutationLowerBound (fun i j => if v i = v j then 1 else 0) := by
  classical
  let T := Finset.univ.image v
  have heq (i j : V) : (if v i = v j then (1 : ℝ) else 0) =
      ∑ k ∈ T, if v i = k ∧ v j = k then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single_of_mem (v i)
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)]
    · simp [eq_comm]
    · intro k _ hki
      simp [Ne.symm hki]
  have h := sum T (fun k i j => if v i = k ∧ v j = k then (1 : ℝ) else 0)
    (fun k _ => indicator (fun i => v i = k))
  simpa only [← heq] using h

/-- A nonnegative diagonal kernel has the same comparison, including when
there are fewer than two vertices. -/
theorem diagonal [DecidableEq V] (d : V → ℝ) (hd : ∀ i, 0 ≤ d i) :
    PermutationLowerBound (fun i j => if i = j then d i else 0) := by
  classical
  have heq (i j : V) : (if i = j then d i else 0) =
      ∑ k, d k * (if i = k ∧ j = k then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst j
        simp
      · simp [hij, Ne.symm hij]
    · intro k _ hki
      simp [Ne.symm hki]
    · simp
  have h := sum Finset.univ
    (fun k i j => d k * (if i = k ∧ j = k then (1 : ℝ) else 0))
    (fun k _ => (indicator (fun i => i = k)).nonneg_mul (d k) (hd k))
  simpa only [← heq] using h

end PermutationLowerBound

end Baseline

section Cancellation

variable {V : Type*}

/-- The valuation of a vertex at the prime `p`. -/
def v (p : ℕ) (a : V → ℕ) (i : V) : ℕ := padicValNat p (a i)

/-- The cancellation excess, after removing the common valuation and the
unavoidable extra factor of `2` at equal `2`-adic valuations. -/
def E (p : ℕ) (a : V → ℕ) (i j : V) : ℝ :=
  (padicValNat p (a i + a j) : ℝ) - ((min (v p a i) (v p a j) : ℕ) : ℝ) -
    (if p = 2 ∧ v p a i = v p a j then 1 else 0)

/-- The prime-logarithm-weighted cancellation kernel. -/
def cancelKernel (S : Finset ℕ) (a : V → ℕ) (i j : V) : ℝ :=
  ∑ p ∈ S, Real.log (p : ℝ) * E p a i j

lemma padicValNat_two {p : ℕ} (hp : p.Prime) :
    padicValNat p 2 = if p = 2 then 1 else 0 := by
  rw [← Nat.factorization_def 2 hp, Nat.prime_two.factorization]
  simp only [Finsupp.single_apply, eq_comm]

@[simp] theorem E_diag {p : ℕ} (hp : p.Prime) (a : V → ℕ)
    (i : V) (ha : 0 < a i) : E p a i i = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hval : padicValNat p (a i + a i) = (if p = 2 then 1 else 0) + v p a i := by
    rw [← two_mul, padicValNat.mul (by decide) ha.ne', padicValNat_two hp]
    rfl
  simp only [E, hval, min_self]
  by_cases hp2 : p = 2 <;> simp [hp2]

@[simp] theorem cancelKernel_diag (S : Finset ℕ) (a : V → ℕ)
    (ha : ∀ i, 0 < a i) (hprime : ∀ p ∈ S, p.Prime) (i : V) :
    cancelKernel S a i i = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  rw [E_diag (hprime p hp) a i (ha i), mul_zero]

theorem E_symm (p : ℕ) (a : V → ℕ) (i j : V) : E p a i j = E p a j i := by
  simp only [E, Nat.add_comm, min_comm, eq_comm]

theorem cancelKernel_symm (S : Finset ℕ) (a : V → ℕ) (i j : V) :
    cancelKernel S a i j = cancelKernel S a j i := by
  apply Finset.sum_congr rfl
  intro p _
  rw [E_symm p a i j]

/-- The common-valuation and equal-valuation part removed from the kernel. -/
def baseline (S : Finset ℕ) (a : V → ℕ) (i j : V) : ℝ :=
  ∑ p ∈ S, Real.log (p : ℝ) *
    (((min (v p a i) (v p a j) : ℕ) : ℝ) +
      (if p = 2 ∧ v p a i = v p a j then 1 else 0))

/-- The baseline in the form with the `2`-adic summand written separately. -/
theorem baseline_eq_sum_min_add_two (S : Finset ℕ) (a : V → ℕ) (i j : V) :
    baseline S a i j =
      (∑ p ∈ S, Real.log (p : ℝ) * ((min (v p a i) (v p a j) : ℕ) : ℝ)) +
        (if 2 ∈ S then Real.log 2 * (if v 2 a i = v 2 a j then 1 else 0) else 0) := by
  unfold baseline
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  calc
    (∑ p ∈ S, Real.log (p : ℝ) * (if p = 2 ∧ v p a i = v p a j then 1 else 0)) =
        ∑ p ∈ S, if p = 2 then
          Real.log 2 * (if v 2 a i = v 2 a j then 1 else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p = 2
      · subst p
        simp
      · simp [hp]
    _ = _ := by simp

theorem cancelKernel_add_baseline (S : Finset ℕ) (a : V → ℕ) (i j : V) :
    cancelKernel S a i j + baseline S a i j =
      ∑ p ∈ S, Real.log (p : ℝ) * (padicValNat p (a i + a j) : ℝ) := by
  unfold cancelKernel baseline
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold E
  ring

/-- The prime factors missing from `S` on the diagonal.  Here
`log (a i + a i) = log (2 * a i)`. -/
def diagonalDefect (S : Finset ℕ) (a : V → ℕ) (i : V) : ℝ :=
  Real.log ((a i : ℝ) + (a i : ℝ)) -
    ∑ p ∈ S, Real.log (p : ℝ) * (padicValNat p (a i + a i) : ℝ)

theorem diagonalDefect_nonneg (S : Finset ℕ) (a : V → ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (i : V) : 0 ≤ diagonalDefect S a i := by
  apply sub_nonneg.mpr
  simpa only [Nat.cast_add] using sum_log_mul_padicValNat_le_log S hprime (a i + a i)

/-- Off the diagonal the prime factorization is exact; the only remaining
error is the nonnegative diagonal defect. -/
theorem cancelKernel_eq_log_sub_baseline [DecidableEq V]
    (S : Finset ℕ) (a : V → ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S) (i j : V) :
    cancelKernel S a i j = Real.log ((a i : ℝ) + (a j : ℝ)) - baseline S a i j -
      (if i = j then diagonalDefect S a i else 0) := by
  have h := cancelKernel_add_baseline S a i j
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    unfold diagonalDefect
    linarith only [h]
  · rw [if_neg hij, sub_zero]
    have hfactor := sum_log_mul_padicValNat_eq_log S hprime (a i + a j) (hsupp i j hij)
    simp only [Nat.cast_add] at hfactor
    linarith only [h, hfactor]

theorem baseline_permutationLowerBound [Fintype V]
    (S : Finset ℕ) (a : V → ℕ) (hprime : ∀ p ∈ S, p.Prime) :
    PermutationLowerBound (baseline S a) := by
  classical
  apply PermutationLowerBound.sum S
  intro p hp
  have hmin := PermutationLowerBound.min_nat (v p a)
  have heq : PermutationLowerBound
      (fun i j => if p = 2 ∧ v p a i = v p a j then (1 : ℝ) else 0) := by
    by_cases hp2 : p = 2
    · simpa only [hp2, true_and] using PermutationLowerBound.eq (v p a)
    · simpa only [hp2, false_and, if_false] using (PermutationLowerBound.zero (V := V))
  exact (hmin.add heq).nonneg_mul (Real.log (p : ℝ))
    (Real.log_nonneg (by exact_mod_cast (hprime p hp).one_le))

/-- The matching inequality for the cancellation kernel.  It holds for every
permutation, with no involution, injectivity, nonemptiness, or cardinality
assumption. -/
theorem cancelKernel_permutation_sum_le [Fintype V]
    (S : Finset ℕ) (a : V → ℕ) (ha : ∀ i, 0 < a i)
    (hprime : ∀ p ∈ S, p.Prime)
    (hsupp : ∀ i j, i ≠ j → (a i + a j).primeFactors ⊆ S) (P : V ≃ V) :
    (Fintype.card V : ℝ) * (∑ i, cancelKernel S a i (P i)) ≤
      2 * ∑ i, ∑ j, cancelKernel S a i j := by
  classical
  let B : V → V → ℝ := fun i j =>
    baseline S a i j + if i = j then diagonalDefect S a i else 0
  have hB : PermutationLowerBound B :=
    (baseline_permutationLowerBound S a hprime).add
      (PermutationLowerBound.diagonal (diagonalDefect S a)
        (diagonalDefect_nonneg S a hprime))
  have hdecomp (i j : V) :
      Real.log ((a i : ℝ) + (a j : ℝ)) = cancelKernel S a i j + B i j := by
    have h := cancelKernel_eq_log_sub_baseline S a hprime hsupp i j
    dsimp only [B]
    linarith only [h]
  have hlog := LogMatching.permutation_sum_le (fun i => (a i : ℝ))
    (fun i => by exact_mod_cast ha i) P
  have hdiag : (∑ i, Real.log (2 * (a i : ℝ))) = ∑ i, B i i := by
    apply Finset.sum_congr rfl
    intro i _
    have h := hdecomp i i
    rw [cancelKernel_diag S a ha hprime i, zero_add] at h
    simpa only [← two_mul] using h
  have hperm : (∑ i, Real.log ((a i : ℝ) + (a (P i) : ℝ))) =
      (∑ i, cancelKernel S a i (P i)) + ∑ i, B i (P i) := by
    simp only [hdecomp, Finset.sum_add_distrib]
  have htotal : (∑ i, ∑ j, Real.log ((a i : ℝ) + (a j : ℝ))) =
      (∑ i, ∑ j, cancelKernel S a i j) + ∑ i, ∑ j, B i j := by
    simp only [hdecomp, Finset.sum_add_distrib]
  rw [hdiag, hperm, htotal] at hlog
  have hbase := hB P
  nlinarith only [hlog, hbase]

end Cancellation

end ArithmeticMatching
