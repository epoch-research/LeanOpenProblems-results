import FormalConjecturesUtil

/-!
# A prime with large excess divisibility at a pair sum

For distinct positive `a,b`, shortening `a+b` by `gcd (a+b) (2*a)` removes
at most one extra factor of 2 beyond shortening it by `gcd a b`.
-/

namespace Erdos126

theorem log_eq_support_sum10 {n : ℕ} {S : Finset ℕ} (hs : n.primeFactors ⊆ S) :
    Real.log (n : ℝ) = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  exact Finsupp.sum_of_support_subset _ (Nat.support_factorization n ▸ hs) _ (by simp)

theorem support_sum_le_log10 (n : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  let U := S ∪ n.primeFactors
  rw [log_eq_support_sum10 (S := U) Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    fun p _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

theorem signed_weight_neg10 {a b : ℕ} {S : Finset ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hs : (a+b).primeFactors ⊆ S) :
    ∑ p ∈ S, (((Nat.dist a b).factorization p : ℝ) - ((a+b).factorization p : ℝ)) *
      Real.log p < 0 := by
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← log_eq_support_sum10 hs, sub_neg]
  apply (support_sum_le_log10 _ _).trans_lt
  apply Real.log_lt_log (Nat.cast_pos.mpr (Nat.dist_pos_of_ne hab))
  norm_cast
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]; omega

private theorem large_excess_reduction10 {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) :
    let q := (a+b)/(Nat.gcd (a+b) (2*a))
    2 ≤ q ∧ (a+b)/Nat.gcd a b ≤ q^2 := by
  let s := a+b
  let d := Nat.gcd s (2*a)
  let q := s/d
  change 2 ≤ q ∧ s/Nat.gcd a b ≤ q^2
  have hd : d ∣ s := Nat.gcd_dvd_left _ _
  have hspos : 0 < s := by dsimp [s]; omega
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ hspos
  have hq : q*d=s := Nat.div_mul_cancel hd
  have hd2 : d ∣ 2*a := Nat.gcd_dvd_right _ _
  have hq2 : 2 ≤ q := by
    by_contra! hsmall
    have heq : q=1 := by
      have hpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hspos hd) hdpos
      omega
    have hds : d=s := by simpa [heq] using hq
    have hsd : s ∣ 2*a := hds ▸ hd2
    obtain ⟨k, hk⟩ := hsd
    have hk' : k = 1 := by
      have h1 : 0 < k := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hk; omega
      have h2 : k < 2 := by
        by_contra! hh
        have h3 := Nat.mul_le_mul_left s hh
        dsimp [s] at h3 hk
        omega
      omega
    simp [hk', s] at hk
    omega
  refine ⟨hq2, ?_⟩
  have hdg : d ∣ 2*Nat.gcd a b := by
    have hx := Nat.dvd_gcd (dvd_mul_of_dvd_right hd 2) hd2
    rw [Nat.gcd_mul_left, show Nat.gcd s a=Nat.gcd a b by
      simp [s, Nat.gcd_comm]] at hx
    exact hx
  have hgpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  have hdle : d ≤ 2*Nat.gcd a b := Nat.le_of_dvd (by positivity) hdg
  calc s/Nat.gcd a b ≤ 2*q := Nat.div_le_of_le_mul (by
         rw [← hq]
         nlinarith [Nat.mul_le_mul_left q hdle])
       _ ≤ q^2 := by nlinarith [Nat.mul_le_mul_left q hq2]

theorem large_excess_prime10 {a b : ℕ} {S : Finset ℕ} (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) (hs : (a+b).primeFactors ⊆ S) : ∃ p ∈ S,
      Real.log (((a+b)/Nat.gcd a b : ℕ) : ℝ) ≤
        2 * (S.card : ℝ) * (((((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ)) * Real.log p) := by
  let s := a+b
  let q := s/(Nat.gcd s (2*a))
  let w := fun p : ℕ ↦ (((s.factorization p - (2*a).factorization p : ℕ) : ℝ)) * Real.log p
  have hs0 : s ≠ 0 := by dsimp [s]; omega
  have hg : Nat.gcd s (2*a) ∣ s := Nat.gcd_dvd_left _ _
  have hqq : q ∣ s := Nat.div_dvd_of_dvd hg
  have hqs : q.primeFactors ⊆ S := (Nat.primeFactors_mono hqq hs0).trans hs
  have hq := large_excess_reduction10 ha hb hne
  change 2 ≤ q ∧ s/(Nat.gcd a b) ≤ q^2 at hq
  have hf : ∀ p : ℕ, q.factorization p = s.factorization p-(2*a).factorization p := by
    intro p
    dsimp only [q]
    rw [Nat.factorization_div hg, Nat.factorization_gcd hs0 (by omega),
      Finsupp.tsub_apply, Finsupp.inf_apply]
    change s.factorization p - min _ _ = _
    omega
  have he : Real.log q = ∑ p ∈ S, w p := by
    simpa only [hf, w] using log_eq_support_sum10 hqs
  have hlog : Real.log ((s/(Nat.gcd a b) : ℕ) : ℝ) ≤ 2*Real.log q := by
    have hz : 0 < s/(Nat.gcd a b) := by
      have hgg : Nat.gcd a b ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)
      apply Nat.div_pos (by dsimp [s]; omega) (Nat.gcd_pos_of_pos_left _ ha)
    have hz' := Real.log_le_log (Nat.cast_pos.mpr hz : (0:ℝ) < (s/(Nat.gcd a b) : ℕ))
      (Nat.cast_le.mpr hq.2 : ((s/(Nat.gcd a b) : ℕ) : ℝ) ≤ (q^2 : ℕ))
    simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hz'
  have hSn : S.Nonempty := (Nat.nonempty_primeFactors.mpr (by omega : 1 < q)).mono hqs
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image w hSn
  have hz := S.sum_le_card_nsmul w (w p) hmax
  simp only [nsmul_eq_mul] at hz
  rw [← he] at hz
  use p, hp
  change Real.log ((s/(Nat.gcd a b) : ℕ) : ℝ) ≤ 2 * S.card * w p
  linarith

end Erdos126
