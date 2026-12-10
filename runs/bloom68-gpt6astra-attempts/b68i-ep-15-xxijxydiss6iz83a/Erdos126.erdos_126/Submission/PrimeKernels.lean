import Submission.PrimeTree
import Submission.PrimeArithmetic

/-!
# The individual prime-adic kernels

At a fixed exact valuation, signed full integers are partitioned by congruence
modulo `p ^ (valuation + depth)`. This is exactly the partition by congruence
of their signed prime-free parts modulo `p ^ depth`. Depths start at one for
odd primes and at two for the prime two. Only mixed-sign classes are retained.
The finite cutoff bounds all pairwise sum and difference valuations, so repeated
supports at different depths are counted with their original multiplicity.
-/

open scoped BigOperators

namespace Erdos126Kernel

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The signed full integer. Factoring out `p ^ valuation` gives the oriented unit. -/
def primeSigned (p n : ℕ) : ℤ :=
  if BasicBounds.primeBit p n then (n : ℤ) else -(n : ℤ)

/-- The partition label at depth `extra p + 1 + t`. -/
def primeLabel (a : ι → ℕ) (p t : ℕ) (i : ι) : ℕ × ℤ :=
  ((a i).factorization p,
    primeSigned p (a i) % (p : ℤ) ^ ((a i).factorization p + PrimeArithmetic.extra p + 1 + t))

/-- A finite cutoff sufficient both for the sum identities and the difference bound. -/
def primeCutoff (a : ι → ℕ) (p : ℕ) : ℕ :=
  Finset.univ.sup fun ij : ι × ι ↦
    max ((a ij.1 + a ij.2).factorization p) ((Nat.dist (a ij.1) (a ij.2)).factorization p)

/-- The unweighted, pure-class-pruned prime kernel. -/
def primeKernel (a : ι → ℕ) (p : ℕ) : ι → ι → ℝ :=
  PrimeTree.kernel (fun i ↦ BasicBounds.primeBit p (a i)) (primeLabel a p) (primeCutoff a p)

omit [Fintype ι] in
lemma primeLabel_nested (a : ι → ℕ) (p : ℕ) (s t : ℕ) (hst : s ≤ t) (i j : ι)
    (h : primeLabel a p t i = primeLabel a p t j) :
    primeLabel a p s i = primeLabel a p s j := by
  have hv := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  dsimp [primeLabel] at hv hr ⊢
  apply Prod.ext hv
  dsimp
  rw [← hv] at hr ⊢
  exact Int.ModEq.of_dvd (pow_dvd_pow (p : ℤ) (by omega)) hr

theorem primeKernel_nonneg (a : ι → ℕ) (p : ℕ) (i j : ι) :
    0 ≤ primeKernel a p i j :=
  PrimeTree.kernel_nonneg _ _ _ _ _

theorem primeKernel_symm (a : ι → ℕ) (p : ℕ) (i j : ι) :
    primeKernel a p i j = primeKernel a p j i :=
  PrimeTree.kernel_symm _ _ _ _ _

theorem primeKernel_psd (a : ι → ℕ) (p : ℕ) (x : ι → ℝ) :
    0 ≤ quad (primeKernel a p) x :=
  PrimeTree.kernel_psd _ _ _ _

theorem primeKernel_diag_control (a : ι → ℕ) (p : ℕ) (i : ι) :
    primeKernel a p i i = 0 ∨ ∃ j,
      BasicBounds.primeBit p (a i) ≠ BasicBounds.primeBit p (a j) ∧
      primeKernel a p i i = primeKernel a p i j :=
  PrimeTree.kernel_diag_control _ _ _ (primeLabel_nested a p) i

/-- Congruence of equal-sign oriented integers is ordinary difference divisibility. -/
lemma primeSigned_modEq_same (p m a b : ℕ)
    (hbit : BasicBounds.primeBit p a = BasicBounds.primeBit p b) :
    primeSigned p a ≡ primeSigned p b [ZMOD (m : ℤ)] ↔ m ∣ Nat.dist a b := by
  simp only [primeSigned, hbit]
  cases BasicBounds.primeBit p b <;>
    simp [ Int.neg_modEq_neg, Int.natCast_modEq_iff, PrimeArithmetic.dvd_dist_iff_modEq]

/-- Congruence of opposite-sign oriented integers is sum divisibility. -/
lemma primeSigned_modEq_opposite (p m a b : ℕ)
    (hbit : BasicBounds.primeBit p a ≠ BasicBounds.primeBit p b) :
    primeSigned p a ≡ primeSigned p b [ZMOD (m : ℤ)] ↔ m ∣ a + b := by
  have hn : (m : ℤ) ∣ (a : ℤ) + b ↔ m ∣ a + b := by
    rw [← Int.natCast_add, Int.natCast_dvd_natCast]
  cases ha : BasicBounds.primeBit p a <;> cases hb : BasicBounds.primeBit p b
  · exact (hbit (ha.trans hb.symm)).elim
  · simp only [primeSigned, ha, hb, Bool.false_eq_true,
      if_false, if_true, Int.modEq_iff_dvd]
    convert hn using 1
    ring_nf
  · simp only [primeSigned, ha, hb, Bool.false_eq_true,
      if_false, if_true, Int.modEq_iff_dvd]
    rw [show -(b : ℤ) - (a : ℤ) = -((a : ℤ) + b) by ring, Int.dvd_neg]
    exact hn
  · exact (hbit (ha.trans hb.symm)).elim

omit [Fintype ι] in
lemma primeLabel_eq_iff (a : ι → ℕ) (p t : ℕ) (i j : ι) :
    primeLabel a p t i = primeLabel a p t j ↔
      (a i).factorization p = (a j).factorization p ∧
      primeSigned p (a i) ≡ primeSigned p (a j)
        [ZMOD (p : ℤ) ^ ((a i).factorization p + PrimeArithmetic.extra p + 1 + t)] := by
  simp only [primeLabel, Prod.mk.injEq, Int.ModEq]
  constructor <;> rintro ⟨hv, hr⟩ <;> refine ⟨hv, ?_⟩ <;> simpa only [hv] using hr

omit [Fintype ι] in
lemma primeLabel_eq_opposite (a : ι → ℕ) (p : ℕ) (hp : p.Prime)
    (ha : ∀ i, 0 < a i) (t : ℕ) (i j : ι)
    (hbit : BasicBounds.primeBit p (a i) ≠ BasicBounds.primeBit p (a j)) :
    primeLabel a p t i = primeLabel a p t j ↔
      (a i).factorization p = (a j).factorization p ∧
      (a i).factorization p + PrimeArithmetic.extra p + 1 + t ≤ (a i + a j).factorization p := by
  rw [primeLabel_eq_iff]
  have hcong := primeSigned_modEq_opposite p
    (p ^ ((a i).factorization p + PrimeArithmetic.extra p + 1 + t)) (a i) (a j) hbit
  rw [Int.natCast_pow] at hcong
  rw [hcong, hp.pow_dvd_iff_le_factorization (by have := ha i; omega : a i + a j ≠ 0)]

omit [Fintype ι] in
lemma primeLabel_eq_same (a : ι → ℕ) (p : ℕ) (hp : p.Prime)
    (t : ℕ) (i j : ι) (hab : a i ≠ a j)
    (hbit : BasicBounds.primeBit p (a i) = BasicBounds.primeBit p (a j)) :
    primeLabel a p t i = primeLabel a p t j ↔
      (a i).factorization p = (a j).factorization p ∧
      (a i).factorization p + PrimeArithmetic.extra p + 1 + t ≤
        (Nat.dist (a i) (a j)).factorization p := by
  rw [primeLabel_eq_iff]
  have hcong := primeSigned_modEq_same p
    (p ^ ((a i).factorization p + PrimeArithmetic.extra p + 1 + t)) (a i) (a j) hbit
  rw [Int.natCast_pow] at hcong
  rw [hcong, hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hab).ne']

lemma primeCutoff_sum_le (a : ι → ℕ) (p : ℕ) (i j : ι) :
    (a i + a j).factorization p ≤ primeCutoff a p := by
  exact Finset.le_sup_of_le (Finset.mem_univ (i, j)) (le_max_left _ _)

lemma primeCutoff_dist_le (a : ι → ℕ) (p : ℕ) (i j : ι) :
    (Nat.dist (a i) (a j)).factorization p ≤ primeCutoff a p := by
  exact Finset.le_sup_of_le (Finset.mem_univ (i, j)) (le_max_right _ _)

lemma primeKernel_eq_zero_of_val_ne (a : ι → ℕ) (p : ℕ) (i j : ι)
    (hv : (a i).factorization p ≠ (a j).factorization p) :
    primeKernel a p i j = 0 := by
  unfold primeKernel PrimeTree.kernel
  apply Finset.sum_eq_zero
  intro t ht
  have hn : primeLabel a p t i ≠ primeLabel a p t j := by
    intro h
    exact hv (congrArg Prod.fst h)
  simp [PrimeTree.level, hn]

lemma sum_depths (N base w : ℕ) (hN : w ≤ N) :
    (∑ t ∈ Finset.range N, if base + 1 + t ≤ w then (1 : ℝ) else 0) =
      ((w - base : ℕ) : ℝ) := by
  rw [Finset.sum_boole]
  have h : (Finset.range N).filter (fun t ↦ base + 1 + t ≤ w) = Finset.range (w - base) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.card_range]

/-- Opposite signs guarantee that every common class is retained. -/
theorem primeKernel_opposite (a : ι → ℕ) (p : ℕ) (hp : p.Prime)
    (ha : ∀ i, 0 < a i) (i j : ι)
    (hbit : BasicBounds.primeBit p (a i) ≠ BasicBounds.primeBit p (a j)) :
    primeKernel a p i j = ((a i + a j).factorization p : ℝ) -
      (PrimeArithmetic.baseline p (a i) (a j) : ℝ) := by
  classical
  by_cases hv : (a i).factorization p = (a j).factorization p
  · have hc : primeKernel a p i j =
        (((a i + a j).factorization p - ((a i).factorization p + PrimeArithmetic.extra p) : ℕ) : ℝ) := by
      calc
        primeKernel a p i j = ∑ t ∈ Finset.range (primeCutoff a p),
            if (a i).factorization p + PrimeArithmetic.extra p + 1 + t ≤
                (a i + a j).factorization p then (1 : ℝ) else 0 := by
          unfold primeKernel PrimeTree.kernel
          apply Finset.sum_congr rfl
          intro t ht
          rw [PrimeTree.level_opposite _ _ i j hbit]
          simp only [primeLabel_eq_opposite a p hp ha t i j hbit, hv, true_and]
        _ = _ := sum_depths _ _ _ (primeCutoff_sum_le a p i j)
    have hbase := PrimeArithmetic.baseline_le_add hp (ha i).ne' (ha j).ne'
    rw [PrimeArithmetic.baseline_of_eq hv] at hbase
    rw [hc, Nat.cast_sub hbase, PrimeArithmetic.baseline_of_eq hv]
  · rw [primeKernel_eq_zero_of_val_ne a p i j hv,
      PrimeArithmetic.baseline_of_ne hv, PrimeArithmetic.add_of_ne hp (ha i).ne' (ha j).ne' hv]
    simp

/-- Pruning pure classes can only decrease a same-sign entry of the kernel. -/
theorem primeKernel_le_same (a : ι → ℕ) (p : ℕ) (hp : p.Prime)
    (ha : ∀ i, 0 < a i) (i j : ι) (hab : a i ≠ a j)
    (hbit : BasicBounds.primeBit p (a i) = BasicBounds.primeBit p (a j)) :
    primeKernel a p i j ≤ ((Nat.dist (a i) (a j)).factorization p : ℝ) -
      (PrimeArithmetic.baseline p (a i) (a j) : ℝ) := by
  classical
  by_cases hv : (a i).factorization p = (a j).factorization p
  · have hc : primeKernel a p i j ≤
        (((Nat.dist (a i) (a j)).factorization p -
          ((a i).factorization p + PrimeArithmetic.extra p) : ℕ) : ℝ) := by
      calc
        primeKernel a p i j ≤ ∑ t ∈ Finset.range (primeCutoff a p),
            if (a i).factorization p + PrimeArithmetic.extra p + 1 + t ≤
                (Nat.dist (a i) (a j)).factorization p then (1 : ℝ) else 0 := by
          unfold primeKernel PrimeTree.kernel
          apply Finset.sum_le_sum
          intro t ht
          calc
            PrimeTree.level _ _ i j ≤
                if primeLabel a p t i = primeLabel a p t j then (1 : ℝ) else 0 :=
              by
                have hh := PrimeTree.level_le
                  (fun k ↦ BasicBounds.primeBit p (a k)) (primeLabel a p t) i j
                by_cases heq : primeLabel a p t i = primeLabel a p t j
                · simpa only [if_pos heq] using hh
                · simpa only [if_neg heq] using hh
            _ = _ := by
              simp only [primeLabel_eq_same a p hp t i j hab hbit, hv, true_and]
        _ = _ := sum_depths _ _ _ (primeCutoff_dist_le a p i j)
    have hbase := PrimeArithmetic.baseline_le_dist hp (ha i).ne' (ha j).ne' hab
    rw [PrimeArithmetic.baseline_of_eq hv] at hbase
    rw [Nat.cast_sub hbase] at hc
    rwa [PrimeArithmetic.baseline_of_eq hv]
  · rw [primeKernel_eq_zero_of_val_ne a p i j hv,
      PrimeArithmetic.baseline_of_ne hv, PrimeArithmetic.dist_of_ne hp (ha i).ne' (ha j).ne' hv]
    simp

lemma sign_conjugate_eq (b c : Bool) (x : ℝ) (h : b = c) :
    sign b * x * sign c = x := by
  subst c
  cases b <;> simp [sign]

lemma sign_conjugate_ne (b c : Bool) (x : ℝ) (h : b ≠ c) :
    sign b * x * sign c = -x := by
  cases b <;> cases c <;> simp_all [sign]

/-- The cancellation identity in terms of the natural-valued baseline. -/
theorem primeKernel_cancellation_baseline (a : ι → ℕ) (p : ℕ)
    (hp : p.Prime) (ha : ∀ i, 0 < a i) (i j : ι) :
    (primeKernel a p i j -
      sign (BasicBounds.primeBit p (a i)) * primeKernel a p i j *
        sign (BasicBounds.primeBit p (a j))) / 2 =
      ((a i + a j).factorization p : ℝ) -
        (PrimeArithmetic.baseline p (a i) (a j) : ℝ) := by
  by_cases hbit : BasicBounds.primeBit p (a i) = BasicBounds.primeBit p (a j)
  · rw [sign_conjugate_eq _ _ _ hbit,
      PrimeArithmetic.add_eq_baseline_of_same_bit hp (ha i).ne' (ha j).ne' hbit]
    ring
  · rw [sign_conjugate_ne _ _ _ hbit, primeKernel_opposite a p hp ha i j hbit]
    ring

/-- The exact local cancellation identity, including diagonal entries. -/
theorem primeKernel_cancellation (a : ι → ℕ) (p : ℕ)
    (hp : p.Prime) (ha : ∀ i, 0 < a i) (i j : ι) :
    (primeKernel a p i j -
      sign (BasicBounds.primeBit p (a i)) * primeKernel a p i j *
        sign (BasicBounds.primeBit p (a j))) / 2 =
    ((a i + a j).factorization p : ℝ) -
      ((min ((a i).factorization p) ((a j).factorization p) : ℕ) : ℝ) -
      (if p = 2 ∧ (a i).factorization p = (a j).factorization p then 1 else 0) := by
  rw [primeKernel_cancellation_baseline a p hp ha i j]
  unfold PrimeArithmetic.baseline
  split_ifs <;> push_cast <;> ring

/-- Off-diagonal signed entries are at most the difference of the difference
and sum valuations. Equality on opposite signs is unaffected by pruning. -/
theorem primeKernel_signed_le (a : ι → ℕ) (p : ℕ)
    (hp : p.Prime) (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (i j : ι) (hij : i ≠ j) :
    sign (BasicBounds.primeBit p (a i)) * primeKernel a p i j *
        sign (BasicBounds.primeBit p (a j)) ≤
      ((Nat.dist (a i) (a j)).factorization p : ℝ) -
        ((a i + a j).factorization p : ℝ) := by
  have hab : a i ≠ a j := fun h ↦ hij (hinj h)
  by_cases hbit : BasicBounds.primeBit p (a i) = BasicBounds.primeBit p (a j)
  · rw [sign_conjugate_eq _ _ _ hbit,
      PrimeArithmetic.add_eq_baseline_of_same_bit hp (ha i).ne' (ha j).ne' hbit]
    exact primeKernel_le_same a p hp ha i j hab hbit
  · rw [sign_conjugate_ne _ _ _ hbit, primeKernel_opposite a p hp ha i j hbit,
      PrimeArithmetic.dist_eq_baseline_of_opposite_bit hp (ha i).ne' (ha j).ne' hbit]
    linarith

end
end Erdos126Kernel
