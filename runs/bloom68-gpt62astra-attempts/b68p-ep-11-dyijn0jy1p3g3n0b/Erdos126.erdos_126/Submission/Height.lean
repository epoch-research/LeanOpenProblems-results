import Submission.Defs

/-!
# Heights of reduced ratios

The reduced numerator and denominator control both the triangle inequality for `ht`
(multiplied ratios) and the size of a finite set of bounded pairwise height.
-/

namespace Erdos126

private theorem ht_eq_sum (a b : ℕ) : ht a b = a / a.gcd b + b / a.gcd b :=
  Nat.add_div_of_dvd_right (Nat.gcd_dvd_left a b)

theorem ht_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < ht a b := by
  rw [ht_eq_sum]
  exact add_pos (Nat.div_gcd_pos_of_pos_left b ha) (Nat.div_gcd_pos_of_pos_right a hb)

theorem dt_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) : 0 < dt a b := by
  have da := Nat.gcd_dvd_left a b
  have db := Nat.gcd_dvd_right a b
  have hd : a.gcd b ∣ Nat.dist a b := dvd_add (Nat.dvd_sub da db) (Nat.dvd_sub db da)
  have hg : 0 < a.gcd b := Nat.pos_of_dvd_of_pos (dvd_add da db) (add_pos ha hb)
  exact Nat.div_pos (Nat.le_of_dvd (Nat.dist_pos_of_ne hne) hd) hg

theorem dt_le_ht (a b : ℕ) : dt a b ≤ ht a b := by
  apply Nat.div_le_div_right
  unfold Nat.dist
  omega

theorem ht_comm (a b : ℕ) : ht a b = ht b a := by
  rw [ht, ht, add_comm a b, Nat.gcd_comm a b]

theorem ht_self {a : ℕ} (ha : 0 < a) : ht a a = 2 := by
  simp [ht_eq_sum, Nat.div_self ha]

theorem ht_dvd_add (a b : ℕ) : ht a b ∣ a + b :=
  Nat.div_dvd_of_dvd (dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))

private theorem ht_mul_right {a b k : ℕ} (hk : 0 < k) : ht (a * k) (b * k) = ht a b := by
  rw [ht, ht, ← add_mul, Nat.gcd_mul_right, Nat.mul_div_mul_right _ _ hk]

theorem ht_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ht a b ≤ ht a c * ht c b := by
  obtain ⟨g, r, s, hg, hrs, har, hcs⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left c ha)
  obtain ⟨h, t, u, hh, htu, hct, hbu⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right c hb)
  have hac : ht a c = r + s := by rw [har, hcs, ht_mul_right hg, ht, hrs.gcd_eq_one, Nat.div_one]
  have hcb : ht c b = t + u := by rw [hct, hbu, ht_mul_right hh, ht, htu.gcd_eq_one, Nat.div_one]
  -- The products r*t and s*u represent a:b, but may still have a common factor.
  calc
    ht a b = ht (a * c) (b * c) := (ht_mul_right hc).symm
    _ = ht ((r * t) * (g * h)) ((s * u) * (g * h)) := by
      congr 1
      · rw [har, hct]; ac_rfl
      · rw [hbu, hcs]; ac_rfl
    _ = ht (r * t) (s * u) := ht_mul_right (Nat.mul_pos hg hh)
    _ ≤ r * t + s * u := Nat.div_le_self _ _
    _ ≤ (r + s) * (t + u) := by simp only [add_mul, mul_add]; omega
    _ = ht a c * ht c b := by rw [hac, hcb]

theorem card_le_of_ht_le (A : Finset ℕ) {K : ℕ} (hA : ∀ a ∈ A, 0 < a)
    (hh : ∀ a ∈ A, ∀ b ∈ A, ht a b ≤ K) : A.card ≤ (K + 1) ^ 2 := by
  obtain rfl | ⟨a, ha⟩ := A.eq_empty_or_nonempty
  · simp
  let f (b : ℕ) := (b / a.gcd b, a / a.gcd b)
  -- From the denominator we recover the gcd, then from the numerator we recover b.
  have hinv : Function.LeftInverse (fun p : ℕ × ℕ => p.1 * (a / p.2)) f := by
    intro b
    change b / a.gcd b * (a / (a / a.gcd b)) = b
    rw [Nat.div_div_self (Nat.gcd_dvd_left a b) (hA a ha).ne',
      Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
  let R := Finset.range (K + 1)
  calc
    A.card ≤ (R ×ˢ R).card := by
      refine Finset.card_le_card_of_injOn f ?_ hinv.injective.injOn
      intro b hb
      have h := hh a ha b hb
      rw [ht_eq_sum] at h
      exact Finset.mk_mem_product
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans h)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans h)))
    _ = (K + 1) ^ 2 := by simp [R, pow_two]

theorem log_fac_eq (S : Finset ℕ) {u : ℕ} (hu : 0 < u) (hs : u.primeFactors ⊆ S) :
    (∑ p ∈ S, (u.factorization p : ℝ) * Real.log p) = Real.log u := by
  rw [Real.log_nat_eq_sum_factorization u]
  refine (Finset.sum_subset hs ?_).symm
  intro p _ hp
  have hzero : u.factorization p = 0 := by
    simpa only [Nat.mem_primeFactors_of_ne_zero hu.ne', not_and_or,
      Nat.factorization_eq_zero_iff, hu.ne', or_false] using hp
  simp [hzero]

theorem log_fac_le (S : Finset ℕ) {u : ℕ} (hu : 0 < u) :
    (∑ p ∈ S, (u.factorization p : ℝ) * Real.log p) ≤ Real.log u := by
  calc
    _ ≤ ∑ p ∈ S ∪ u.primeFactors, (u.factorization p : ℝ) * Real.log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro p _ _
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    _ = Real.log u := log_fac_eq _ hu Finset.subset_union_right

end Erdos126
