import Submission.ModularKernel

/-!
# Arithmetic realization of the signed modular kernel

The generic construction in `ModularKernel` is specialized to the primes
occurring in off-diagonal sums of a finite set of positive integers.  A
single finite cutoff suffices for every relevant valuation.
-/

noncomputable section

namespace Erdos126Aux

open scoped BigOperators Classical

namespace ModularOrbit

lemma same_iff_dvd_natAbs (p k : ℕ) (a b : ℤ) :
    Same p k a b ↔ p ^ k ∣ (b - a).natAbs := by
  rw [Same, Int.modEq_iff_dvd, ← Nat.cast_pow, Int.natCast_dvd]

lemma opposite_natCast_iff (p k a b : ℕ) :
    Same p k (a : ℤ) (-(b : ℤ)) ↔ p ^ k ∣ a + b := by
  rw [Same, Int.modEq_iff_dvd]
  have heq : -(b : ℤ) - (a : ℤ) = -((a + b : ℕ) : ℤ) := by push_cast; ring
  rw [heq, Int.dvd_neg, ← Nat.cast_pow, Int.natCast_dvd_natCast]

/-- Counting divisibility levels recovers a finite valuation. -/
lemma sum_pow_dvd (p n K : ℕ) (hp : p ≠ 1) (hn : n ≠ 0)
    (hK : padicValNat p n ≤ K) (w : ℝ) :
    (∑ k ∈ Finset.Icc 1 K, if p ^ k ∣ n then w else 0) = (padicValNat p n : ℝ) * w := by
  simp_rw [Nat.pow_dvd_iff_le_padicValNat hp hn]
  rw [← Finset.sum_filter]
  have hset : (Finset.Icc 1 K).filter (fun k => k ≤ padicValNat p n) =
      Finset.Icc 1 (padicValNat p n) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hset]
  simp

variable {V : Type*}

lemma sumKernel_natCast_eq (f : V → ℕ) (p K : ℕ) (w : ℝ) (u v : V)
    (hp : p ≠ 1) (hn : f u + f v ≠ 0) (hK : padicValNat p (f u + f v) ≤ K) :
    sumKernel (fun u => (f u : ℤ)) p K w u v = (padicValNat p (f u + f v) : ℝ) * w := by
  simp only [sumKernel, opposite_natCast_iff]
  exact sum_pow_dvd p (f u + f v) K hp hn hK w

lemma diffKernel_eq (f : V → ℤ) (p K : ℕ) (w : ℝ) (u v : V)
    (hp : p ≠ 1) (hn : f v - f u ≠ 0)
    (hK : padicValNat p (f v - f u).natAbs ≤ K) :
    diffKernel f p K w u v = (padicValNat p (f v - f u).natAbs : ℝ) * w := by
  simp only [diffKernel, same_iff_dvd_natAbs]
  exact sum_pow_dvd p (f v - f u).natAbs K hp
    (fun h => hn (Int.natAbs_eq_zero.mp h)) hK w

lemma diffKernel_diagonal (f : V → ℤ) (p K : ℕ) (w : ℝ) (u : V) :
    diffKernel f p K w u u = (K : ℝ) * w := by
  simp [diffKernel, same_refl]

lemma fixedKernel_diagonal (f : V → ℤ) (p K : ℕ) (w : ℝ) (u : V) :
    fixedKernel f p K w u u = sumKernel f p K w u u := by
  simp [fixedKernel, sumKernel, same_refl, Fixed]

lemma sumKernel_symm (f : V → ℤ) (p K : ℕ) (w : ℝ) (u v : V) :
    sumKernel f p K w u v = sumKernel f p K w v u := by
  apply Finset.sum_congr rfl
  intro k _
  have h : Same p k (f u) (-f v) ↔ Same p k (f v) (-f u) := by
    constructor <;> intro h <;> simpa [Same] using h.symm.neg
  simp only [h]

lemma fixedKernel_symm (f : V → ℤ) (p K : ℕ) (w : ℝ) (u v : V) :
    fixedKernel f p K w u v = fixedKernel f p K w v u := by
  apply Finset.sum_congr rfl
  intro k _
  have h : (Fixed p k (f u) ∧ Same p k (f u) (f v)) ↔
      (Fixed p k (f v) ∧ Same p k (f v) (f u)) := by
    constructor
    · rintro ⟨hf, hs⟩
      exact ⟨fixed_of_related (Or.inl hs) hf, hs.symm⟩
    · rintro ⟨hf, hs⟩
      exact ⟨fixed_of_related (Or.inl hs) hf, hs.symm⟩
  simp only [h]

end ModularOrbit

/-- The logarithmic part of `n` supported on `S`. -/
def primeLogSum (S : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p

lemma primeLogSum_nonneg (S : Finset ℕ) (n : ℕ) : 0 ≤ primeLogSum S n :=
  Finset.sum_nonneg fun _p _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

lemma primeLogSum_eq_log (S : Finset ℕ) (n : ℕ) (h : n.primeFactors ⊆ S) :
    primeLogSum S n = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization]
  exact (Finsupp.sum_of_support_subset n.factorization h
    (fun p t => (t : ℝ) * Real.log p) (by simp)).symm

lemma primeLogSum_le_log (S : Finset ℕ) (n : ℕ) : primeLogSum S n ≤ Real.log n := by
  calc
    primeLogSum S n ≤ primeLogSum (S ∪ n.primeFactors) n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro p _ _
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    _ = Real.log n := primeLogSum_eq_log _ _ Finset.subset_union_right

/-- The product whose distinct prime factors are being counted. -/
def offDiagSumProduct (A : Finset ℕ) : ℕ := ∏ ab ∈ A.offDiag, (ab.1 + ab.2)

/-- The relevant finite set of primes. -/
def sumPrimes (A : Finset ℕ) : Finset ℕ := (offDiagSumProduct A).primeFactors

/-- This cutoff dominates all required sums and absolute differences. -/
def arithmeticCutoff (A : Finset ℕ) : ℕ := 2 * A.sup id

/-- The fully specified arithmetic signed family. -/
def arithmeticFamily (A : Finset ℕ) : SignedFamily (sumPrimes A) A (ℕ × Finset A) :=
  ModularOrbit.nonfixedFamily (fun a : A => (a.val : ℤ)) (fun p : sumPrimes A => p.val)
    (arithmeticCutoff A) (fun p => Real.log (p.val : ℝ)) (fun p => Real.log_natCast_nonneg p.val)

/-- The fixed-residue positive kernel, summed over the relevant primes. -/
def arithmeticFixedKernel (A : Finset ℕ) (u v : A) : ℝ :=
  ∑ p : sumPrimes A, ModularOrbit.fixedKernel (fun a : A => (a.val : ℤ))
    p.val (arithmeticCutoff A) (Real.log (p.val : ℝ)) u v

lemma sumPrimes_prime (A : Finset ℕ) (p : sumPrimes A) : Nat.Prime p.val :=
  Nat.prime_of_mem_primeFactors p.property

lemma offDiagSumProduct_ne_zero (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) :
    offDiagSumProduct A ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro ab hab
  have ha := hpos ab.1 (Finset.mem_offDiag.mp hab).1
  omega

lemma sum_primeFactors_subset (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (u v : A) (huv : u ≠ v) : (u.val + v.val).primeFactors ⊆ sumPrimes A := by
  apply Nat.primeFactors_mono _ (offDiagSumProduct_ne_zero A hpos)
  exact Finset.dvd_prod_of_mem (a := (u.val, v.val)) (fun ab : ℕ × ℕ => ab.1 + ab.2)
    (Finset.mem_offDiag.mpr ⟨u.property, v.property, fun h => huv (Subtype.ext h)⟩)

lemma sum_le_arithmeticCutoff (A : Finset ℕ) (u v : A) :
    u.val + v.val ≤ arithmeticCutoff A := by
  have hu : u.val ≤ A.sup id := Finset.le_sup (f := id) u.property
  have hv : v.val ≤ A.sup id := Finset.le_sup (f := id) v.property
  unfold arithmeticCutoff
  omega

lemma diff_le_arithmeticCutoff (A : Finset ℕ) (u v : A) :
    ((v.val : ℤ) - (u.val : ℤ)).natAbs ≤ arithmeticCutoff A := by
  calc
    ((v.val : ℤ) - (u.val : ℤ)).natAbs ≤ v.val + u.val := by
      simpa using Int.natAbs_sub_le (v.val : ℤ) (u.val : ℤ)
    _ ≤ arithmeticCutoff A := sum_le_arithmeticCutoff A v u

lemma arithmetic_sumKernel (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (p : sumPrimes A) (u v : A) :
    ModularOrbit.sumKernel (fun a : A => (a.val : ℤ)) p.val (arithmeticCutoff A)
        (Real.log (p.val : ℝ)) u v =
      ((u.val + v.val).factorization p.val : ℝ) * Real.log (p.val : ℝ) := by
  rw [Nat.factorization_def _ (sumPrimes_prime A p)]
  apply ModularOrbit.sumKernel_natCast_eq
  · exact (sumPrimes_prime A p).ne_one
  · have hu := hpos u.val u.property
    omega
  · exact (Nat.padicValNat_le_self _).trans (sum_le_arithmeticCutoff A u v)

lemma arithmetic_diffKernel (A : Finset ℕ) (p : sumPrimes A) (u v : A) (huv : u ≠ v) :
    ModularOrbit.diffKernel (fun a : A => (a.val : ℤ)) p.val (arithmeticCutoff A)
        (Real.log (p.val : ℝ)) u v =
      (((v.val : ℤ) - (u.val : ℤ)).natAbs.factorization p.val : ℝ) * Real.log (p.val : ℝ) := by
  rw [Nat.factorization_def _ (sumPrimes_prime A p)]
  apply ModularOrbit.diffKernel_eq
  · exact (sumPrimes_prime A p).ne_one
  · intro h
    have h' : v.val = u.val := Int.natCast_inj.mp (sub_eq_zero.mp h)
    exact huv (Subtype.ext h'.symm)
  · exact (Nat.padicValNat_le_self _).trans (diff_le_arithmeticCutoff A u v)

lemma sumPrimes_factorization (A : Finset ℕ) (n : ℕ) :
    (∑ p : sumPrimes A, (n.factorization p.val : ℝ) * Real.log (p.val : ℝ)) =
      primeLogSum (sumPrimes A) n :=
  Finset.sum_coe_sort (sumPrimes A) (fun p : ℕ => (n.factorization p : ℝ) * Real.log (p : ℝ))

lemma arithmeticFamily_signed (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (u v : A) (huv : u ≠ v) :
    (arithmeticFamily A).toRawKernel.signed u v =
      primeLogSum (sumPrimes A) ((v.val : ℤ) - (u.val : ℤ)).natAbs -
        Real.log ((u.val + v.val : ℕ) : ℝ) := by
  rw [arithmeticFamily, ModularOrbit.signed_eq]
  simp_rw [arithmetic_diffKernel A _ u v huv, arithmetic_sumKernel A hpos]
  rw [Finset.sum_sub_distrib, sumPrimes_factorization, sumPrimes_factorization]
  rw [primeLogSum_eq_log _ _ (sum_primeFactors_subset A hpos u v huv)]

lemma arithmeticFamily_distance (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (u v : A) :
    (arithmeticFamily A).toRawKernel.distance u v =
      primeLogSum (sumPrimes A) (u.val + v.val) - arithmeticFixedKernel A u v := by
  rw [arithmeticFamily, ModularOrbit.distance_eq]
  simp_rw [arithmetic_sumKernel A hpos]
  rw [Finset.sum_sub_distrib, sumPrimes_factorization]
  rfl

lemma arithmeticFamily_distance_offDiag (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (u v : A) (huv : u ≠ v) :
    (arithmeticFamily A).toRawKernel.distance u v =
      Real.log ((u.val + v.val : ℕ) : ℝ) - arithmeticFixedKernel A u v := by
  rw [arithmeticFamily_distance A hpos,
    primeLogSum_eq_log _ _ (sum_primeFactors_subset A hpos u v huv)]

lemma arithmeticFixedKernel_diagonal (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (u : A) :
    arithmeticFixedKernel A u u = primeLogSum (sumPrimes A) (u.val + u.val) := by
  unfold arithmeticFixedKernel
  simp_rw [ModularOrbit.fixedKernel_diagonal, arithmetic_sumKernel A hpos]
  exact sumPrimes_factorization A (u.val + u.val)

lemma arithmeticFixedKernel_diagonal_le (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (u : A) :
    arithmeticFixedKernel A u u ≤ Real.log (2 * (u.val : ℝ)) := by
  rw [arithmeticFixedKernel_diagonal A hpos]
  simpa only [Nat.cast_add, two_mul] using
    primeLogSum_le_log (sumPrimes A) (u.val + u.val)

/-- The signed kernel has strictly negative off-diagonal entries. -/
lemma arithmeticFamily_signed_neg (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (u v : A) (huv : u ≠ v) : (arithmeticFamily A).toRawKernel.signed u v < 0 := by
  have hneq : (v.val : ℤ) - (u.val : ℤ) ≠ 0 := by
    intro h
    exact huv (Subtype.ext (Int.natCast_inj.mp (sub_eq_zero.mp h)).symm)
  have hdpos : 0 < ((v.val : ℤ) - (u.val : ℤ)).natAbs := Int.natAbs_pos.mpr hneq
  have hlt : ((v.val : ℤ) - (u.val : ℤ)).natAbs < u.val + v.val := by
    have hu := hpos u.val u.property
    have hv := hpos v.val v.property
    have hz : (((v.val : ℤ) - (u.val : ℤ)).natAbs : ℤ) < ((u.val + v.val : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, Nat.cast_add]
      apply abs_lt.mpr
      constructor <;> omega
    exact_mod_cast hz
  rw [arithmeticFamily_signed A hpos u v huv]
  apply sub_neg.mpr
  exact (primeLogSum_le_log _ _).trans_lt
    (Real.log_lt_log (by exact_mod_cast hdpos) (by exact_mod_cast hlt))

lemma positiveKernel_sum {I V : Type*} [Fintype I] [Fintype V]
    (K : I → V → V → ℝ) (hK : ∀ i, PositiveKernel (K i)) :
    PositiveKernel (fun u v => ∑ i, K i u v) := by
  intro x
  have heq : quadratic (fun u v => ∑ i, K i u v) x = ∑ i, quadratic (K i) x := by
    unfold quadratic
    simp only [Finset.mul_sum]
    calc
      (∑ u, ∑ v, ∑ i, x u * x v * K i u v) =
          ∑ u, ∑ i, ∑ v, x u * x v * K i u v := by
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_comm
      _ = ∑ i, ∑ u, ∑ v, x u * x v * K i u v := Finset.sum_comm
  rw [heq]
  exact Finset.sum_nonneg fun i _ => hK i x

/-- A three-point consequence of positivity, valid even when vertices coincide. -/
lemma positiveKernel_three_point {V : Type*} [Fintype V] (P : V → V → ℝ)
    (hP : PositiveKernel P) (hs : ∀ a b, P a b = P b a) (a b v : V) :
    0 ≤ P a a + P b b + 4 * P v v + 2 * P a b - 4 * P a v - 4 * P b v := by
  have h := hP (fun u => (if u = a then 1 else 0) + (if u = b then 1 else 0) -
    2 * (if u = v then 1 else 0))
  simp [quadratic, add_mul, mul_add, sub_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_ite, ite_mul] at h
  rw [hs b a, hs v a, hs v b] at h
  linarith

lemma arithmeticFixedKernel_positive (A : Finset ℕ) :
    PositiveKernel (arithmeticFixedKernel A) := by
  apply positiveKernel_sum
  intro p
  exact ModularOrbit.fixedKernel_positive (fun a : A => (a.val : ℤ))
    (fun p : sumPrimes A => p.val) (arithmeticCutoff A) (fun p => Real.log (p.val : ℝ))
    (fun p => Real.log_natCast_nonneg p.val) p

lemma arithmeticFixedKernel_symm (A : Finset ℕ) (u v : A) :
    arithmeticFixedKernel A u v = arithmeticFixedKernel A v u := by
  apply Finset.sum_congr rfl
  intro p _
  exact ModularOrbit.fixedKernel_symm _ _ _ _ _ _

lemma arithmeticFamily_distance_self (A : Finset ℕ) (u : A) :
    (arithmeticFamily A).toRawKernel.distance u u = 0 := by
  rw [SignedFamily.distance_eq_sum]
  simp

lemma arithmeticFamily_distance_nonneg (A : Finset ℕ) (u v : A) :
    0 ≤ (arithmeticFamily A).toRawKernel.distance u v := by
  rw [SignedFamily.distance_eq_sum]
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact le_rfl
  · exact (arithmeticFamily A).kernel_nonneg p u v

lemma arithmeticFamily_distance_symm (A : Finset ℕ) (u v : A) :
    (arithmeticFamily A).toRawKernel.distance u v =
      (arithmeticFamily A).toRawKernel.distance v u := by
  rw [SignedFamily.distance_eq_sum, SignedFamily.distance_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [SignedFamily.kernel_symm]
  simp only [eq_comm]

/-- The only analytic input needed by the arithmetic construction. -/
lemma arithmeticFamily_triangle_of_log
    (hlog : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      Real.log (2 * a) + Real.log (2 * b) + 4 * Real.log (2 * c) + 2 * Real.log (a + b) ≤
        4 * Real.log (a + c) + 4 * Real.log (b + c))
    (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (a b v : A) :
    (arithmeticFamily A).toRawKernel.distance a b ≤
      2 * ((arithmeticFamily A).toRawKernel.distance a v +
        (arithmeticFamily A).toRawKernel.distance b v) := by
  by_cases hab : a = b
  · subst b
    rw [arithmeticFamily_distance_self]
    linarith [arithmeticFamily_distance_nonneg A a v]
  by_cases hav : a = v
  · subst v
    rw [arithmeticFamily_distance_self, arithmeticFamily_distance_symm A b a]
    linarith [arithmeticFamily_distance_nonneg A a b]
  by_cases hbv : b = v
  · subst v
    rw [arithmeticFamily_distance_self]
    linarith [arithmeticFamily_distance_nonneg A a b]
  rw [arithmeticFamily_distance_offDiag A hpos a b hab,
    arithmeticFamily_distance_offDiag A hpos a v hav,
    arithmeticFamily_distance_offDiag A hpos b v hbv]
  have ha : (0 : ℝ) < a.val := by exact_mod_cast hpos a.val a.property
  have hb : (0 : ℝ) < b.val := by exact_mod_cast hpos b.val b.property
  have hv : (0 : ℝ) < v.val := by exact_mod_cast hpos v.val v.property
  have hL := hlog a.val b.val v.val ha hb hv
  have hP := positiveKernel_three_point (arithmeticFixedKernel A)
    (arithmeticFixedKernel_positive A) (arithmeticFixedKernel_symm A) a b v
  have hPa := arithmeticFixedKernel_diagonal_le A hpos a
  have hPb := arithmeticFixedKernel_diagonal_le A hpos b
  have hPv := arithmeticFixedKernel_diagonal_le A hpos v
  push_cast
  linarith

/-- The arithmetic bound, with the elementary three-point logarithm inequality
as an explicit interface for the analytic file. -/
theorem positive_finset_card_bound_of_log
    (hlog : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      Real.log (2 * a) + Real.log (2 * b) + 4 * Real.log (2 * c) + 2 * Real.log (a + b) ≤
        4 * Real.log (a + c) + 4 * Real.log (b + c))
    (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (hn : 1 < A.card) :
    A.card ≤ 16 * ((∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card) ^ 3 := by
  have h := (arithmeticFamily A).card_le_cube
    (by simpa only [Fintype.card_coe] using hn)
    (arithmeticFamily_signed_neg A hpos) (arithmeticFamily_triangle_of_log hlog A hpos)
  rw [Fintype.card_coe (sumPrimes A), Fintype.card_coe A] at h
  exact h

private lemma arithmetic_log_three_point (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (2 * a) + Real.log (2 * b) + 4 * Real.log (2 * c) + 2 * Real.log (a + b) ≤
      4 * Real.log (a + c) + 4 * Real.log (b + c) := by
  let Y := a * b + c ^ 2
  let Z := c * (a + b)
  let X := (a + c) * (b + c)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hX : X = Y + Z := by dsimp [X, Y, Z]; ring
  have h1 : 4 * Y * Z ≤ X ^ 2 := by rw [hX]; nlinarith [sq_nonneg (Y - Z)]
  have h2 : 4 * a * b * c ^ 2 ≤ Y ^ 2 := by
    dsimp [Y]
    nlinarith [sq_nonneg (a * b - c ^ 2)]
  have hpoly : (2 * a) * (2 * b) * (2 * c) ^ 4 * (a + b) ^ 2 ≤
      (a + c) ^ 4 * (b + c) ^ 4 := by
    calc
      (2 * a) * (2 * b) * (2 * c) ^ 4 * (a + b) ^ 2 =
          (4 * a * b * c ^ 2) * (16 * Z ^ 2) := by dsimp [Z]; ring
      _ ≤ Y ^ 2 * (16 * Z ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (4 * Y * Z) ^ 2 := by ring
      _ ≤ (X ^ 2) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) h1 2
      _ = (a + c) ^ 4 * (b + c) ^ 4 := by dsimp [X]; ring
  have hL : Real.log ((2 * a) * (2 * b) * (2 * c) ^ 4 * (a + b) ^ 2) =
      Real.log (2 * a) + Real.log (2 * b) + 4 * Real.log (2 * c) + 2 * Real.log (a + b) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hR : Real.log ((a + c) ^ 4 * (b + c) ^ 4) =
      4 * Real.log (a + c) + 4 * Real.log (b + c) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  rw [← hL, ← hR]
  exact Real.log_le_log (by positivity) hpoly

/-- The arithmetic distance satisfies the required three-point triangle bound. -/
lemma arithmeticFamily_triangle (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (a b v : A) :
    (arithmeticFamily A).toRawKernel.distance a b ≤
      2 * ((arithmeticFamily A).toRawKernel.distance a v +
        (arithmeticFamily A).toRawKernel.distance b v) :=
  arithmeticFamily_triangle_of_log arithmetic_log_three_point A hpos a b v

/-- A positive finite set is bounded cubically by the number of distinct
prime factors of the product of its off-diagonal pairwise sums. -/
theorem positive_finset_card_bound (A : Finset ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hn : 1 < A.card) :
    A.card ≤ 16 * ((∏ ab ∈ A.offDiag, (ab.1 + ab.2)).primeFactors.card) ^ 3 :=
  positive_finset_card_bound_of_log arithmetic_log_three_point A hpos hn

end Erdos126Aux
