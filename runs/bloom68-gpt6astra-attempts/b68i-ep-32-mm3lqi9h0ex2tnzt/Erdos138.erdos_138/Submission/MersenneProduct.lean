import FormalConjecturesUtil

/-!
# A uniform lower bound on products of distinct-prime Mersenne numbers

The factors for primes 2 and 3 are kept exactly. The remaining reciprocal
powers of two are bounded by the geometric series over odd integers at least
5, whose sum is 1/24. The resulting constant is 161/256.
-/

open scoped BigOperators

namespace Erdos138MersenneProduct

/-- The elementary finite-product estimate, with every factor in `[0,1]`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => (hfs i hi).1
      have hmul := mul_le_mul_of_nonneg_left (ih hfs) (sub_nonneg.mpr hfa.2)
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      nlinarith [mul_nonneg hfa.1 hsum]

/-- The geometric tail over any finite set of odd exponents at least five. -/
theorem odd_tail_sum_le (s : Finset ℕ)
    (hs : ∀ p ∈ s, Odd p ∧ 5 ≤ p) :
    (∑ p ∈ s, (1 / 2 : ℝ) ^ p) ≤ 1 / 24 := by
  let f : ℕ → ℕ := fun p => (p - 5) / 2
  have hrepr : ∀ p ∈ s, p = 2 * f p + 5 := by
    intro p hp
    have hodd := Nat.odd_iff.mp (hs p hp).1
    have hge := (hs p hp).2
    dsimp [f]
    omega
  have hinj : Set.InjOn f (s : Set ℕ) := by
    intro p hp q hq hpq
    have := hrepr p hp
    have := hrepr q hq
    omega
  have hterm : ∀ p ∈ s, (1 / 2 : ℝ) ^ p = (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ f p := by
    intro p hp
    calc
      (1 / 2 : ℝ) ^ p = (1 / 2 : ℝ) ^ (2 * f p + 5) := by rw [← hrepr p hp]
      _ = (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ f p := by rw [pow_add, pow_mul]; norm_num; ring
  have hgeom : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc
    (∑ p ∈ s, (1 / 2 : ℝ) ^ p) =
        ∑ n ∈ s.image f, (1 / 32 : ℝ) * (1 / 4 : ℝ) ^ n := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl hterm
    _ = (1 / 32 : ℝ) * ∑ n ∈ s.image f, (1 / 4 : ℝ) ^ n := by rw [Finset.mul_sum]
    _ ≤ (1 / 32 : ℝ) * ∑' n : ℕ, (1 / 4 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left
        (hgeom.sum_le_tsum (s.image f) (fun _ _ => by positivity)) (by norm_num)
    _ = 1 / 24 := by
      rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]
      norm_num

/-- Every finite set of primes has normalized Mersenne product at least 161/256. -/
theorem normalized_product_lower (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (161 / 256 : ℝ) ≤ ∏ p ∈ s, (1 - (1 / 2 : ℝ) ^ p) := by
  let t := (s.erase 2).erase 3
  have h2 : 2 ∉ t := by simp [t]
  have h3 : 3 ∉ t := by simp [t]
  have ht : ∀ p ∈ t, Odd p ∧ 5 ≤ p := by
    intro p hp
    have hp' : p ≠ 3 ∧ p ≠ 2 ∧ p ∈ s := by simpa [t] using hp
    have hprime := hs p hp'.2.2
    have hodd := hprime.odd_of_ne_two hp'.2.1
    refine ⟨hodd, ?_⟩
    have hmod := Nat.odd_iff.mp hodd
    have hge := hprime.two_le
    omega
  have htail : (23 / 24 : ℝ) ≤ ∏ p ∈ t, (1 - (1 / 2 : ℝ) ^ p) := by
    have hsum := odd_tail_sum_le t ht
    have hprod := one_sub_sum_le_prod t (fun p => (1 / 2 : ℝ) ^ p)
      (fun _ _ => ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩)
    linarith
  have hsub : s ⊆ insert 2 (insert 3 t) := by
    intro p hp
    by_cases hp2 : p = 2
    · simp [hp2]
    by_cases hp3 : p = 3
    · simp [hp3]
    · simp [t, hp, hp2, hp3]
  have hfactor : (∏ p ∈ insert 2 (insert 3 t), (1 - (1 / 2 : ℝ) ^ p)) =
      (3 / 4 : ℝ) * (7 / 8 : ℝ) * ∏ p ∈ t, (1 - (1 / 2 : ℝ) ^ p) := by
    rw [Finset.prod_insert (by simp [h2]), Finset.prod_insert h3]
    norm_num
    ring
  calc
    (161 / 256 : ℝ) = (3 / 4 : ℝ) * (7 / 8 : ℝ) * (23 / 24 : ℝ) := by norm_num
    _ ≤ (3 / 4 : ℝ) * (7 / 8 : ℝ) * ∏ p ∈ t, (1 - (1 / 2 : ℝ) ^ p) :=
      mul_le_mul_of_nonneg_left htail (by norm_num)
    _ = ∏ p ∈ insert 2 (insert 3 t), (1 - (1 / 2 : ℝ) ^ p) := hfactor.symm
    _ ≤ ∏ p ∈ s, (1 - (1 / 2 : ℝ) ^ p) :=
      Finset.prod_le_prod_of_subset_of_le_one hsub
        (fun _ _ => sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
        (fun _ _ _ => sub_le_self _ (by positivity))

/-- Factoring out the powers of two from a finite Mersenne product. -/
theorem mersenne_product_factorization (s : Finset ℕ) :
    (((∏ p ∈ s, (2 ^ p - 1 : ℕ)) : ℕ) : ℝ) =
      (2 : ℝ) ^ (∑ p ∈ s, p) * ∏ p ∈ s, (1 - (1 / 2 : ℝ) ^ p) := by
  have hterm : ∀ p : ℕ, ((2 ^ p - 1 : ℕ) : ℝ) =
      (2 : ℝ) ^ p * (1 - (1 / 2 : ℝ) ^ p) := by
    intro p
    rw [Nat.cast_sub (Nat.one_le_pow p 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, one_div, inv_pow]
    field_simp
  rw [Nat.cast_prod]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- The exact constant used for the uniform van der Waerden lower bound. -/
theorem mersenne_product_lower (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (161 / 256 : ℝ) * (2 : ℝ) ^ (∑ p ∈ s, p) ≤
      (((∏ p ∈ s, (2 ^ p - 1 : ℕ)) : ℕ) : ℝ) := by
  rw [mersenne_product_factorization, mul_comm (161 / 256 : ℝ)]
  exact mul_le_mul_of_nonneg_left (normalized_product_lower s hs) (by positivity)

end Erdos138MersenneProduct
