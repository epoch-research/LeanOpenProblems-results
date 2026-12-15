import Submission.Basic

/-!
# The factorial/Vandermonde finish

This file is independent of the earlier product, height, and trimming lemmas.  It
starts with their product-divisibility and logarithmic height estimates as
hypotheses.
-/

namespace Erdos126Support.VandermondeFinish

open Finset

/-- Increasing pairs of indices for a finite ordered list. -/
def indexPairs (r : ℕ) : Finset (Fin r × Fin r) :=
  (Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 < ij.2

lemma delta_eq_indexed (B : Finset ℕ) (r : ℕ) (hB : B.card = r) :
    delta B = ∏ ij ∈ indexPairs r,
      (B.orderEmbOfFin hB ij.2 - B.orderEmbOfFin hB ij.1) := by
  let f := B.orderEmbOfFin hB
  unfold delta
  symm
  apply Finset.prod_bij (fun ij _ => (f ij.1, f ij.2))
  · intro ij hij
    simp only [indexPairs, mem_filter, mem_univ, true_and] at hij
    simp only [orderedPairs, mem_filter, mem_product]
    exact ⟨⟨Finset.orderEmbOfFin_mem B hB ij.1, Finset.orderEmbOfFin_mem B hB ij.2⟩,
      f.strictMono hij⟩
  · intro ij hij kl hkl heq
    have h1 : f ij.1 = f kl.1 := congrArg Prod.fst heq
    have h2 : f ij.2 = f kl.2 := congrArg Prod.snd heq
    exact Prod.ext (f.injective h1) (f.injective h2)
  · intro ab hab
    have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
    have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
    have h1 : ab.1 ∈ Finset.image f Finset.univ := by
      simpa [f] using hmem.1
    have h2 : ab.2 ∈ Finset.image f Finset.univ := by
      simpa [f] using hmem.2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    have hij : i < j := f.lt_iff_lt.mp (by simpa [hi, hj] using hlt)
    refine ⟨(i,j), ?_, ?_⟩
    · simp [indexPairs, hij]
    · exact Prod.ext hi hj
  · intro ij hij
    rfl

lemma delta_pos (A : Finset ℕ) : 0 < delta A := by
  unfold delta
  exact Finset.prod_pos fun ab h => Nat.sub_pos_of_lt (Finset.mem_filter.mp h).2

/-- For any `n` distinct natural numbers, the product of `0!, …, (n-1)!`
divides the increasing Vandermonde product. -/
theorem superFactorial_dvd_delta (A : Finset ℕ) :
    (A.card - 1).superFactorial ∣ delta A := by
  by_cases hzero : A.card = 0
  · have ha : A = ∅ := Finset.card_eq_zero.mp hzero
    simp [ha, delta, orderedPairs]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    let f : Fin (n + 1) → ℕ := A.orderEmbOfFin hn
    have hdet : (Matrix.vandermonde (fun i : Fin (n + 1) => (f i : ℤ))).det =
        (delta A : ℤ) := by
      rw [Matrix.det_vandermonde, delta_eq_indexed A (n + 1) hn]
      push_cast
      have hi : ∀ ij ∈ indexPairs (n + 1), f ij.1 ≤ f ij.2 := by
        intro ij hij
        have := (Finset.mem_filter.mp hij).2
        exact (A.orderEmbOfFin hn).monotone this.le
      have hcast : (∏ ij ∈ indexPairs (n + 1), (↑(f ij.2 - f ij.1) : ℤ)) =
          ∏ ij ∈ indexPairs (n + 1), ((f ij.2 : ℤ) - (f ij.1 : ℤ)) := by
        apply Finset.prod_congr rfl
        intro ij hij
        exact Nat.cast_sub (hi ij hij)
      rw [hcast]
      unfold indexPairs
      rw [Finset.prod_filter, Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro i _
      rw [show Finset.Ioi i = Finset.univ.filter (fun j => i < j) by ext j; simp]
      rw [Finset.prod_filter]
    have hd := Matrix.superFactorial_dvd_vandermonde_det (fun i : Fin (n + 1) => (f i : ℤ))
    rw [hdet] at hd
    have hd' : n.superFactorial ∣ delta A := Int.natCast_dvd_natCast.mp hd
    simpa [hn] using hd'

/- ## Elementary support and product bounds -/

lemma pair_sum_pos {A : Finset ℕ} {ab : ℕ × ℕ} (hab : ab ∈ orderedPairs A) :
    0 < ab.1 + ab.2 := by
  have h := (Finset.mem_filter.mp hab).2
  omega

lemma sumLcm_pos (A : Finset ℕ) : 0 < sumLcm A := by
  apply Nat.pos_of_ne_zero
  unfold sumLcm
  exact Finset.lcm_ne_zero_iff.mpr (fun _ h => (pair_sum_pos h).ne')

lemma delta_le_sumProd (A : Finset ℕ) : delta A ≤ sumProd A := by
  unfold delta sumProd
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun ab _ => by omega)

lemma sumProd_mem_factoredNumbers (S A : Finset ℕ) (hS : SmoothSums S A) :
    sumProd A ∈ Nat.factoredNumbers S := by
  unfold sumProd
  have h1 : (1 : ℕ) ∈ Nat.factoredNumbers S := by
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
    simp
  refine Finset.prod_induction _ (fun n => n ∈ Nat.factoredNumbers S)
    (fun _ _ ha hb => Nat.mul_mem_factoredNumbers ha hb) h1 ?_
  intro ab hab
  have h := Finset.mem_filter.mp hab
  have hmem := Finset.mem_product.mp h.1
  exact hS ab.1 hmem.1 ab.2 hmem.2 (ne_of_lt h.2)

lemma supportPart_pos (S : Finset ℕ) (n : ℕ) : 0 < supportPart S n := by
  unfold supportPart
  apply Finset.prod_pos
  intro p hp
  by_cases h : p = 0
  · subst p
    simp
  · exact pow_pos (Nat.pos_of_ne_zero h) _

lemma supportPart_eq_inter_primeFactors (S : Finset ℕ) (n : ℕ) :
    supportPart S n = ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p := by
  unfold supportPart
  symm
  apply Finset.prod_subset Finset.inter_subset_left
  intro p hp hn
  have hpn : p ∉ n.primeFactors := by
    intro h
    exact hn (Finset.mem_inter.mpr ⟨hp, h⟩)
  have hv : n.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa using hpn
  simp [hv]

lemma supportPart_dvd (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) : supportPart S n ∣ n := by
  calc
    supportPart S n = ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p :=
      supportPart_eq_inter_primeFactors S n
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.prod_dvd_prod_of_subset (S ∩ n.primeFactors) n.primeFactors
        (fun p => p ^ n.factorization p) Finset.inter_subset_right
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

lemma supportPart_eq_self_of_mem_factoredNumbers {S : Finset ℕ} {n : ℕ}
    (hn : n ∈ Nat.factoredNumbers S) : supportPart S n = n := by
  have hsub : n.primeFactors ⊆ S := Nat.primeFactors_subset_of_mem_factoredNumbers hn
  rw [supportPart_eq_inter_primeFactors, Finset.inter_eq_right.mpr hsub,
    ← Nat.prod_primeFactors_pow_factorization (Nat.ne_zero_of_mem_factoredNumbers hn)]

lemma supportPart_mul (S : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    supportPart S (a * b) = supportPart S a * supportPart S b := by
  unfold supportPart
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]

lemma supportPart_pow (S : Finset ℕ) (a k : ℕ) :
    supportPart S (a ^ k) = supportPart S a ^ k := by
  unfold supportPart
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.nsmul_eq_mul, Nat.mul_comm, pow_mul]

lemma supportPart_dvd_supportPart (S : Finset ℕ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ∣ b) : supportPart S a ∣ supportPart S b := by
  unfold supportPart
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  exact pow_dvd_pow p ((Nat.factorization_le_iff_dvd ha hb).mpr hab p)

lemma supportPart_union_of_disjoint (S T : Finset ℕ) (hST : Disjoint S T) (n : ℕ) :
    supportPart S n * supportPart T n = supportPart (S ∪ T) n := by
  unfold supportPart
  exact (Finset.prod_union hST).symm

/-- Every positive integer splits into its `S`-part and the part supported
on the primes occurring outside `S`. -/
lemma supportPart_mul_outside (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    supportPart S n * supportPart (n.primeFactors \ S) n = n := by
  have hd : Disjoint S (n.primeFactors \ S) := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact (Finset.mem_sdiff.mp hp').2 hp
  rw [supportPart_union_of_disjoint S _ hd, supportPart_eq_inter_primeFactors]
  have heq : (S ∪ (n.primeFactors \ S)) ∩ n.primeFactors = n.primeFactors := by
    ext p
    simp only [mem_inter, mem_union, mem_sdiff]
    tauto
  rw [heq, ← Nat.prod_primeFactors_pow_factorization hn]

/-- Complementary primary part comparison, derived only from the two
numeric product comparisons and smoothness. -/
lemma supportPart_disjoint_le_of_dvd_of_le (S T : Finset ℕ)
    {D P M m : ℕ} (hST : Disjoint S T) (hD : 0 < D)
    (hP : P ∈ Nat.factoredNumbers S) (hM : 0 < M)
    (hdiv : P ∣ D * M ^ m) (hle : D ≤ P) :
    supportPart T D ≤ supportPart S M ^ m := by
  have hP0 : P ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hP
  have hDM0 : D * M ^ m ≠ 0 := (mul_pos hD (pow_pos hM m)).ne'
  have hDpart : supportPart S D * supportPart T D ∣ D := by
    rw [supportPart_union_of_disjoint S T hST]
    exact supportPart_dvd _ hD.ne'
  have hAway : supportPart S P ∣ supportPart S D * supportPart S M ^ m := by
    have h := supportPart_dvd_supportPart S hP0 hDM0 hdiv
    rw [supportPart_mul S hD.ne' (pow_ne_zero _ hM.ne'), supportPart_pow] at h
    exact h
  have hposD : 0 < supportPart S D := supportPart_pos _ _
  have hposDM : 0 < supportPart S D * supportPart S M ^ m :=
    mul_pos hposD (pow_pos (supportPart_pos _ _) _)
  apply Nat.le_of_mul_le_mul_left (c := supportPart S D) _ hposD
  calc
    supportPart S D * supportPart T D ≤ D := Nat.le_of_dvd hD hDpart
    _ ≤ P := hle
    _ = supportPart S P := (supportPart_eq_self_of_mem_factoredNumbers hP).symm
    _ ≤ supportPart S D * supportPart S M ^ m := Nat.le_of_dvd hposDM hAway

/-- Each prime-power component of a pair-sum LCM is bounded by `2 * H`. -/
lemma sumLcm_primePower_le_of_bounded (A : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hA : ∀ a ∈ A, a ≤ H) (p : ℕ) :
    p ^ (sumLcm A).factorization p ≤ 2 * H := by
  by_cases hp : p.Prime
  · by_cases hpairs : (orderedPairs A).Nonempty
    · have hf : ∀ ab ∈ orderedPairs A, ab.1 + ab.2 ≠ 0 :=
        fun _ hab => (pair_sum_pos hab).ne'
      have hv : (sumLcm A).factorization p =
          (orderedPairs A).sup (fun ab => (ab.1 + ab.2).factorization p) := by
        exact Finset.factorization_lcm hf p
      obtain ⟨ab, hab, hmax⟩ := Finset.exists_mem_eq_sup
        (orderedPairs A) hpairs (fun ab => (ab.1 + ab.2).factorization p)
      rw [hv, hmax]
      have habs := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
      have hpart : p ^ (ab.1 + ab.2).factorization p ∣ ab.1 + ab.2 :=
        (hp.pow_dvd_iff_le_factorization (hf ab hab)).mpr le_rfl
      calc
        _ ≤ ab.1 + ab.2 := Nat.le_of_dvd (pair_sum_pos hab) hpart
        _ ≤ 2 * H := by have h1 := hA _ habs.1; have h2 := hA _ habs.2; omega
    · have hempty : orderedPairs A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpairs
      have hlcm : sumLcm A = 1 := by simp [sumLcm, hempty]
      rw [hlcm]
      simp only [Nat.factorization_one, Finsupp.zero_apply, pow_zero]
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime (sumLcm A) hp, pow_zero]
    omega

lemma supportPart_sumLcm_le_pow_of_bounded (A T : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hA : ∀ a ∈ A, a ≤ H) :
    supportPart T (sumLcm A) ≤ (2 * H) ^ T.card := by
  unfold supportPart
  calc
    _ ≤ ∏ _p ∈ T, 2 * H :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p _ => sumLcm_primePower_le_of_bounded A H hH hA p)
    _ = _ := Finset.prod_const _

/-- The part of any divisor of the Vandermonde product that is supported
outside `S` is controlled by the height and by the input divisibility. -/
theorem outside_divisor_le_height (S A : Finset ℕ) {V H : ℕ}
    (hV : 0 < V) (hVA : V ∣ delta A) (hS : SmoothSums S A)
    (hdiv : sumProd A ∣ delta A * sumLcm A ^ (A.card / 2))
    (hH : 0 < H) (hA : ∀ a ∈ A, a ≤ H) :
    supportPart (V.primeFactors \ S) V ≤ (2 * H) ^ (S.card * (A.card / 2)) := by
  let T := V.primeFactors \ S
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact (Finset.mem_sdiff.mp hp').2 hp
  calc
    supportPart T V ≤ supportPart T (delta A) :=
      Nat.le_of_dvd (supportPart_pos _ _) (supportPart_dvd_supportPart T hV.ne'
        (delta_pos A).ne' hVA)
    _ ≤ supportPart S (sumLcm A) ^ (A.card / 2) :=
      supportPart_disjoint_le_of_dvd_of_le S T hd (delta_pos A)
        (sumProd_mem_factoredNumbers S A hS) (sumLcm_pos A) hdiv (delta_le_sumProd A)
    _ ≤ ((2 * H) ^ S.card) ^ (A.card / 2) :=
      Nat.pow_le_pow_left (supportPart_sumLcm_le_pow_of_bounded A S H hH hA) _
    _ = (2 * H) ^ (S.card * (A.card / 2)) := by rw [pow_mul]

/- ## Superfactorial estimates -/

lemma superFactorial_pos (n : ℕ) : 0 < n.superFactorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.superFactorial_succ]
    exact mul_pos (Nat.factorial_pos _) ih

lemma prod_range_factorial_eq (n : ℕ) (hn : 0 < n) :
    (∏ j ∈ Finset.range n, j.factorial) = (n - 1).superFactorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one, Nat.prod_range_succ_factorial]

lemma sum_range_cast_succ (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ)) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- A simple lower bound derived from Stirling and `log x ≤ x-1`. -/
lemma log_factorial_lower_by (j n : ℕ) (hj : 0 < j) (hn : 0 < n) :
    (j : ℝ) * Real.log n - n ≤ Real.log (j.factorial : ℝ) := by
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hl1 : 0 ≤ Real.log j := Real.log_nonneg hj1
  have hlpi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have hst := Stirling.le_log_factorial_stirling hj.ne'
  have hlog := Real.log_le_sub_one_of_pos (div_pos hnR hjR)
  rw [Real.log_div hnR.ne' hjR.ne'] at hlog
  have hmult := mul_le_mul_of_nonneg_left hlog hjR.le
  have hmult' : (j : ℝ) * (Real.log n - Real.log j) ≤ n - j := by
    have hc : (j : ℝ) * ((n : ℝ) / j - 1) = n - j := by
      field_simp
    rwa [hc] at hmult
  nlinarith

/-- Lower bound `log(V_n) ≥ N (log n - 2)`, where `N = n(n-1)/2`. -/
theorem log_superFactorial_lower (n : ℕ) (hn : 0 < n) :
    (n : ℝ) * (n - 1) / 2 * (Real.log n - 2) ≤
      Real.log ((n - 1).superFactorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hnR : 0 < m + 1 := Nat.succ_pos m
  have hprod : (m.superFactorial : ℝ) =
      ∏ j ∈ Finset.range m, ((j + 1).factorial : ℝ) := by
    rw [← Nat.prod_range_factorial_succ, Nat.cast_prod]
  have hlog : Real.log (m.superFactorial : ℝ) =
      ∑ j ∈ Finset.range m, Real.log ((j + 1).factorial : ℝ) := by
    rw [hprod, Real.log_prod]
    intro j hj
    exact_mod_cast (Nat.factorial_ne_zero (j + 1))
  have hsum : (∑ j ∈ Finset.range m,
      (((j + 1 : ℕ) : ℝ) * Real.log (m + 1) - (m + 1))) ≤
      ∑ j ∈ Finset.range m, Real.log ((j + 1).factorial : ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    simpa only [Nat.cast_add, Nat.cast_one] using
      log_factorial_lower_by (j + 1) (m + 1) (Nat.succ_pos j) hnR
  have hsumid : (∑ j ∈ Finset.range m,
      (((j + 1 : ℕ) : ℝ) * Real.log (m + 1) - (m + 1))) =
      ((m + 1 : ℕ) : ℝ) * m / 2 * (Real.log (m + 1) - 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_range_cast_succ]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [← hlog, hsumid] at hsum
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right] using hsum

/-- Legendre's factorial-valuation estimate summed over the factorials. -/
theorem superFactorial_factorization_bound (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    ((p : ℝ) - 1) * ((n - 1).superFactorial.factorization p : ℝ) ≤
      (n : ℝ) * (n - 1) / 2 := by
  have hv : (p - 1) * (n - 1).superFactorial.factorization p ≤ n.choose 2 := by
    rw [← prod_range_factorial_eq n hn,
      Nat.factorization_prod_apply (fun j _ => Nat.factorial_ne_zero j), Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range n, j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Nat.sub_one_mul_factorization_factorial hp]
        exact Nat.sub_le _ _
      _ = n.choose 2 := by rw [Finset.sum_range_id, Nat.choose_two_right]
  have hvR : (((p - 1) * (n - 1).superFactorial.factorization p : ℕ) : ℝ) ≤
      (n.choose 2 : ℝ) := by exact_mod_cast hv
  rw [Nat.cast_mul, Nat.cast_sub (Nat.le_of_lt hp.one_lt), Nat.cast_one,
    Nat.cast_choose_two ℝ] at hvR
  exact hvR

lemma log_supportPart (S : Finset ℕ) (n : ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Real.log (supportPart S n : ℝ) =
      ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p := by
  unfold supportPart
  rw [Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact_mod_cast (pow_ne_zero _ (hS p hp).ne_zero)

/-- The `S`-part of the superfactorial has its logarithm bounded by the
weighted prime sum. -/
theorem log_supportPart_superFactorial_le (S : Finset ℕ) (n : ℕ)
    (hn : 0 < n) (hS : ∀ p ∈ S, p.Prime) :
    Real.log (supportPart S (n - 1).superFactorial : ℝ) ≤
      ((n : ℝ) * (n - 1) / 2) *
        ∑ p ∈ S, Real.log p / ((p : ℝ) - 1) := by
  rw [log_supportPart S _ hS, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (hS p hp).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hv := superFactorial_factorization_bound n p hn (hS p hp)
  have hv' : ((n - 1).superFactorial.factorization p : ℝ) ≤
      ((n : ℝ) * (n - 1) / 2) / ((p : ℝ) - 1) := by
    apply (le_div_iff₀ (by linarith : (0 : ℝ) < p - 1)).2
    nlinarith
  calc
    _ ≤ (((n : ℝ) * (n - 1) / 2) / ((p : ℝ) - 1)) * Real.log p :=
      mul_le_mul_of_nonneg_right hv' hlp
    _ = _ := by ring

/- ## A bound for the logarithmically weighted prime sum -/

/-- The first summand in Legendre's formula. -/
lemma div_le_factorization_factorial (k p : ℕ) (hp : p.Prime) :
    k / p ≤ k.factorial.factorization p := by
  have hlog : Nat.log p k < k + 2 := by
    have h := Nat.log_le_self p k
    omega
  rw [Nat.factorization_factorial hp hlog]
  have hmem : 1 ∈ Finset.Ico 1 (k + 2) := by simp
  have h := Finset.single_le_sum
    (s := Finset.Ico 1 (k + 2)) (f := fun i => k / p ^ i)
    (fun _ _ => Nat.zero_le _) hmem
  simpa using h

lemma le_two_mul_div (k p : ℕ) (hp : 0 < p) (hpk : p ≤ k) :
    k ≤ 2 * p * (k / p) := by
  have hq : 1 ≤ k / p := Nat.div_pos hpk hp
  have hrem := Nat.mod_lt k hp
  have hdecomp := Nat.div_add_mod k p
  have hpq : p ≤ p * (k / p) := by
    simpa using Nat.mul_le_mul_left p hq
  nlinarith

/-- Small primes: compare the first terms of Legendre's formula against
`log(k!)`, then use `k! ≤ k^k`. -/
theorem log_weight_small_primes (S : Finset ℕ) (k : ℕ) (hk : 2 ≤ k)
    (hS : ∀ p ∈ S, p.Prime) (hsmall : ∀ p ∈ S, p ≤ k) :
    (∑ p ∈ S, Real.log p / ((p : ℝ) - 1)) ≤ 4 * Real.log k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hpoint (p : ℕ) (hp : p ∈ S) :
      (k : ℝ) * (Real.log p / ((p : ℝ) - 1)) ≤
        4 * ((k.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
    have hprime := hS p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hq0 : (0 : ℝ) ≤ ((k / p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hkqN := le_two_mul_div k p hprime.pos (hsmall p hp)
    have hkq : (k : ℝ) ≤ 2 * p * ((k / p : ℕ) : ℝ) := by exact_mod_cast hkqN
    have hratio : (k : ℝ) / ((p : ℝ) - 1) ≤ 4 * ((k / p : ℕ) : ℝ) := by
      apply (div_le_iff₀ (by linarith : (0 : ℝ) < p - 1)).2
      nlinarith [mul_nonneg hq0 (show (0 : ℝ) ≤ p - 2 by linarith)]
    have hv : ((k / p : ℕ) : ℝ) ≤ (k.factorial.factorization p : ℝ) := by
      exact_mod_cast div_le_factorization_factorial k p hprime
    calc
      _ = ((k : ℝ) / ((p : ℝ) - 1)) * Real.log p := by ring
      _ ≤ (4 * ((k / p : ℕ) : ℝ)) * Real.log p :=
        mul_le_mul_of_nonneg_right hratio hlogp
      _ ≤ (4 * (k.factorial.factorization p : ℝ)) * Real.log p := by gcongr
  have hsum : (k : ℝ) * (∑ p ∈ S, Real.log p / ((p : ℝ) - 1)) ≤
      4 * (∑ p ∈ S, (k.factorial.factorization p : ℝ) * Real.log p) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    simpa only [mul_assoc] using hpoint p hp
  have hpartlog : Real.log (supportPart S k.factorial : ℝ) ≤
      Real.log (k.factorial : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast supportPart_pos S k.factorial
    · exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos k)
        (supportPart_dvd S (Nat.factorial_ne_zero k))
  have hfac : Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log k := by
    calc
      _ ≤ Real.log ((k : ℝ) ^ k) := by
        apply Real.log_le_log
        · exact_mod_cast Nat.factorial_pos k
        · exact_mod_cast Nat.factorial_le_pow k
      _ = _ := Real.log_pow _ _
  rw [← log_supportPart S _ hS] at hsum
  have htotal : (k : ℝ) * (∑ p ∈ S, Real.log p / ((p : ℝ) - 1)) ≤
      4 * ((k : ℝ) * Real.log k) := by linarith
  apply (mul_le_mul_iff_right₀ hkR).mp
  nlinarith

/-- The function `log x / (x - 1)` decreases for `x > 1`. -/
lemma log_div_pred_antitone {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    Real.log y / (y - 1) ≤ Real.log x / (x - 1) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hy1 : 1 < y := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hmult := mul_le_mul_of_nonneg_left hlog hx0.le
  have hdiff : x * (Real.log y - Real.log x) ≤ y - x := by
    have hc : x * (y / x - 1) = y - x := by field_simp
    rwa [hc] at hmult
  have hbase : x - 1 ≤ x * Real.log x := Real.self_sub_one_le_mul_log hx0.le
  have hmul1 := mul_le_mul_of_nonneg_right hbase (show 0 ≤ y - x by linarith)
  have hmul2 := mul_le_mul_of_nonneg_right hdiff (show 0 ≤ x - 1 by linarith)
  apply (div_le_div_iff₀ (by linarith : 0 < y - 1) (by linarith : 0 < x - 1)).2
  apply (mul_le_mul_iff_right₀ hx0).mp
  nlinarith

/-- At most `k` primes larger than `k` contribute at most `2 log k`. -/
theorem log_weight_large_primes (S : Finset ℕ) (k : ℕ) (hk : 2 ≤ k)
    (hcard : S.card ≤ k) (hlarge : ∀ p ∈ S, k ≤ p) :
    (∑ p ∈ S, Real.log p / ((p : ℝ) - 1)) ≤ 2 * Real.log k := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) < k := by linarith
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have hw : 0 ≤ Real.log k / ((k : ℝ) - 1) := div_nonneg hlogk (by linarith)
  have hc : (S.card : ℝ) ≤ k := by exact_mod_cast hcard
  have hratio : (k : ℝ) / ((k : ℝ) - 1) ≤ 2 := by
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < k - 1)).2
    linarith
  calc
    _ ≤ ∑ _p ∈ S, Real.log k / ((k : ℝ) - 1) := by
      apply Finset.sum_le_sum
      intro p hp
      exact log_div_pred_antitone hk1 (by exact_mod_cast hlarge p hp)
    _ = (S.card : ℝ) * (Real.log k / ((k : ℝ) - 1)) := by simp
    _ ≤ (k : ℝ) * (Real.log k / ((k : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_right hc hw
    _ = ((k : ℝ) / ((k : ℝ) - 1)) * Real.log k := by ring
    _ ≤ 2 * Real.log k := mul_le_mul_of_nonneg_right hratio hlogk

/-- For any set of at most `k ≥ 2` primes, the logarithmic weight is at
most `6 log k`. -/
theorem log_weight_primes_le (S : Finset ℕ) (k : ℕ) (hk : 2 ≤ k)
    (hcard : S.card ≤ k) (hS : ∀ p ∈ S, p.Prime) :
    (∑ p ∈ S, Real.log p / ((p : ℝ) - 1)) ≤ 6 * Real.log k := by
  let small := S.filter (fun p => p ≤ k)
  let large := S.filter (fun p => ¬ p ≤ k)
  have hs : (∑ p ∈ small, Real.log p / ((p : ℝ) - 1)) ≤ 4 * Real.log k := by
    apply log_weight_small_primes small k hk
    · intro p hp
      exact hS p (Finset.mem_filter.mp hp).1
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
  have hl : (∑ p ∈ large, Real.log p / ((p : ℝ) - 1)) ≤ 2 * Real.log k := by
    apply log_weight_large_primes large k hk
    · exact (Finset.card_filter_le _ _).trans hcard
    · intro p hp
      exact le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2)
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ k)
    (fun p => Real.log p / ((p : ℝ) - 1))
  change (∑ p ∈ small, _) + (∑ p ∈ large, _) = _ at hsplit
  linarith

/- ## Combining the estimates -/

/-- The central real inequality of the factorial/Vandermonde finish.  It is
independent of the derivation of the product divisibility and height bound. -/
theorem vandermonde_log_inequality (S A : Finset ℕ) (k H : ℕ)
    (hk : 2 ≤ k) (hcardS : S.card ≤ k) (hprime : ∀ p ∈ S, p.Prime)
    (hS : SmoothSums S A)
    (hdiv : sumProd A ∣ delta A * sumLcm A ^ (A.card / 2))
    (hn : 0 < A.card) (hH : 0 < H) (hA : ∀ a ∈ A, a ≤ H) :
    ((A.card : ℝ) * ((A.card : ℝ) - 1) / 2) *
        (Real.log A.card - 2 - 6 * Real.log k) ≤
      (k : ℝ) * ((A.card / 2 : ℕ) : ℝ) * Real.log ((2 * H : ℕ) : ℝ) := by
  let V := (A.card - 1).superFactorial
  let T := V.primeFactors \ S
  let N : ℝ := (A.card : ℝ) * ((A.card : ℝ) - 1) / 2
  have hV : 0 < V := superFactorial_pos _
  have hVdiv : V ∣ delta A := superFactorial_dvd_delta A
  have hN : 0 ≤ N := by
    dsimp [N]
    have hnR : (1 : ℝ) ≤ A.card := by exact_mod_cast hn
    positivity
  have hweight := log_weight_primes_le S k hk hcardS hprime
  have hpart := log_supportPart_superFactorial_le S A.card hn hprime
  change Real.log (supportPart S V : ℝ) ≤
      N * ∑ p ∈ S, Real.log p / ((p : ℝ) - 1) at hpart
  have hpart' : Real.log (supportPart S V : ℝ) ≤ N * (6 * Real.log k) :=
    hpart.trans (mul_le_mul_of_nonneg_left hweight hN)
  have houtN : supportPart T V ≤ (2 * H) ^ (S.card * (A.card / 2)) :=
    outside_divisor_le_height S A hV hVdiv hS hdiv hH hA
  have hlogH : 0 ≤ Real.log ((2 * H : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ 2 * H)
  have houtlog : Real.log (supportPart T V : ℝ) ≤
      (k : ℝ) * ((A.card / 2 : ℕ) : ℝ) * Real.log ((2 * H : ℕ) : ℝ) := by
    have hh : Real.log (supportPart T V : ℝ) ≤
        Real.log (((2 * H) ^ (S.card * (A.card / 2)) : ℕ) : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast supportPart_pos T V
      · exact_mod_cast houtN
    calc
      _ ≤ ((S.card * (A.card / 2) : ℕ) : ℝ) * Real.log ((2 * H : ℕ) : ℝ) := by
        simpa only [Nat.cast_pow, Real.log_pow] using hh
      _ ≤ ((k * (A.card / 2) : ℕ) : ℝ) * Real.log ((2 * H : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hlogH
        exact_mod_cast Nat.mul_le_mul_right (A.card / 2) hcardS
      _ = _ := by push_cast; ring
  have hsplit : Real.log (V : ℝ) =
      Real.log (supportPart S V : ℝ) + Real.log (supportPart T V : ℝ) := by
    have hv' := supportPart_mul_outside S hV.ne'
    change supportPart S V * supportPart T V = V at hv'
    calc
      Real.log (V : ℝ) = Real.log ((supportPart S V * supportPart T V : ℕ) : ℝ) := by
        rw [hv']
      _ = _ := by
        rw [Nat.cast_mul, Real.log_mul]
        · exact_mod_cast (supportPart_pos S V).ne'
        · exact_mod_cast (supportPart_pos T V).ne'
  have hlower := log_superFactorial_lower A.card hn
  change N * (Real.log A.card - 2) ≤ Real.log (V : ℝ) at hlower
  rw [hsplit] at hlower
  change N * (Real.log A.card - 2 - 6 * Real.log k) ≤ _
  nlinarith

/-- A basic numerical comparison used for the constant 34. -/
lemma three_lt_log_thirtyfour : (3 : ℝ) < Real.log 34 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 34)).2
  have hexp : Real.exp 1 ^ 3 < (3 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
  have heq : Real.exp 3 = Real.exp 1 ^ 3 := by
    calc
      Real.exp 3 = Real.exp ((3 : ℝ) * 1) := by rw [mul_one]
      _ = Real.exp 1 ^ 3 := Real.exp_nat_mul 1 3
  rw [heq]
  norm_num at hexp ⊢
  linarith

/-- If the proposed bound fails, the coefficient multiplying the number of
pairs in the logarithmic estimate is strictly larger than one. -/
lemma log_coefficient_gt_one (n k : ℕ) (hk : 2 ≤ k)
    (hn : 34 * k ^ 6 < n) :
    1 < Real.log n - 2 - 6 * Real.log k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hpos : (0 : ℝ) < (34 : ℝ) * (k : ℝ) ^ 6 := by positivity
  have hlt : (34 : ℝ) * (k : ℝ) ^ 6 < n := by exact_mod_cast hn
  have hlog := Real.log_lt_log hpos hlt
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hk0.ne'), Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith [three_lt_log_thirtyfour]

/-- Final real arithmetic, separated from all prime factorization and
Vandermonde arguments. -/
theorem cardinality_bound_from_log_inequality (n k : ℕ) (hk : 2 ≤ k)
    (hheight : ∃ h : ℝ, h < 7 * (k : ℝ) ^ 3 ∧
      ((n : ℝ) * ((n : ℝ) - 1) / 2) *
        (Real.log n - 2 - 6 * Real.log k) ≤
      (k : ℝ) * ((n / 2 : ℕ) : ℝ) * h) :
    n ≤ 34 * k ^ 6 := by
  by_contra hnot
  have hn : 34 * k ^ 6 < n := Nat.lt_of_not_ge hnot
  obtain ⟨h, hh, hineq⟩ := hheight
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hn2 : 2 ≤ n := by
    have hk6 : 0 < k ^ 6 := pow_pos (by omega) _
    nlinarith
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hm : 0 < n / 2 := Nat.div_pos hn2 (by decide)
  have hmR : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hm
  have htwo : ((2 * (n / 2) : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.mul_div_le n 2
  have hm_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    push_cast at htwo
    linarith
  have hNpos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hnpos : (0 : ℝ) < n := by linarith
    have hpredpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  have hcoeff := log_coefficient_gt_one n k hk hn
  have hNlt : (n : ℝ) * ((n : ℝ) - 1) / 2 <
      ((n : ℝ) * ((n : ℝ) - 1) / 2) *
        (Real.log n - 2 - 6 * Real.log k) := by nlinarith
  have hh' : (k : ℝ) * ((n / 2 : ℕ) : ℝ) * h <
      (k : ℝ) * ((n / 2 : ℕ) : ℝ) * (7 * (k : ℝ) ^ 3) :=
    mul_lt_mul_of_pos_left hh (mul_pos hk0 hmR)
  have hpair : ((n / 2 : ℕ) : ℝ) * ((n : ℝ) - 1) ≤
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have := mul_le_mul_of_nonneg_right hm_le (by linarith : (0 : ℝ) ≤ n - 1)
    nlinarith
  have hsmall : (n : ℝ) - 1 < 7 * (k : ℝ) ^ 4 := by
    apply (mul_lt_mul_iff_left₀ hmR).mp
    nlinarith
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith [sq_nonneg ((k : ℝ) ^ 2 - 1)]
  have hk6 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 6 := by
    have hpow : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hp4 : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
    nlinarith [mul_nonneg hp4 (sub_nonneg.mpr hpow)]
  have hnR : (34 : ℝ) * (k : ℝ) ^ 6 < n := by exact_mod_cast hn
  nlinarith

/-- Factorial/Vandermonde finish of the polynomial cardinality estimate.
The parameter `k` is allowed to be any upper bound for the number of primes.
No earlier height or product-comparison theorem is imported. -/
theorem card_le_34_mul_pow_six
    (S A : Finset ℕ) (k : ℕ) (hk : 2 ≤ k) (hcardS : S.card ≤ k)
    (hprime : ∀ p ∈ S, p.Prime) (hpos : Positive A) (hsmooth : SmoothSums S A)
    (hdiv : sumProd A ∣ delta A * sumLcm A ^ (A.card / 2))
    (hheight : Real.log (2 * (height A : ℝ)) < 7 * (k : ℝ) ^ 3) :
    A.card ≤ 34 * k ^ 6 := by
  by_cases hn : 0 < A.card
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp hn
    have hA : ∀ a ∈ A, a ≤ height A := by
      intro a ha
      exact Finset.le_sup (f := id) ha
    have hH : 0 < height A := lt_of_lt_of_le (hpos a ha) (hA a ha)
    have hlog := vandermonde_log_inequality S A k (height A) hk hcardS hprime
      hsmooth hdiv hn hH hA
    apply cardinality_bound_from_log_inequality A.card k hk
    refine ⟨Real.log (2 * (height A : ℝ)), hheight, ?_⟩
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlog
  · have hz : A.card = 0 := by omega
    simp [hz]

/-- The same conclusion with `k = |S|`. -/
theorem card_le_34_mul_card_pow_six
    (S A : Finset ℕ) (hk : 2 ≤ S.card)
    (hprime : ∀ p ∈ S, p.Prime) (hpos : Positive A) (hsmooth : SmoothSums S A)
    (hdiv : sumProd A ∣ delta A * sumLcm A ^ (A.card / 2))
    (hheight : Real.log (2 * (height A : ℝ)) < 7 * (S.card : ℝ) ^ 3) :
    A.card ≤ 34 * S.card ^ 6 :=
  card_le_34_mul_pow_six S A S.card hk le_rfl hprime hpos hsmooth hdiv hheight

end Erdos126Support.VandermondeFinish
