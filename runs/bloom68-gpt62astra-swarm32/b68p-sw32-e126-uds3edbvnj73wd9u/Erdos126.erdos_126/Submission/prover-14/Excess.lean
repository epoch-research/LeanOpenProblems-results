import FormalConjecturesUtil

/-! Arithmetic of a pair of unequal positive integers and its prime divisors. -/
namespace Erdos126

theorem log_eq_sum_on {n : ℕ} {S : Finset ℕ} (hS : n.primeFactors ⊆ S) :
    Real.log n = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  exact Finsupp.sum_of_support_subset _ (Nat.support_factorization n ▸ hS) _ (by simp)

lemma sum_on_le_log (n : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p ≤ Real.log n := by
  rw [log_eq_sum_on (S := S ∪ n.primeFactors) Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))

noncomputable def signedFactor (a b p : ℕ) :=
  (((Nat.dist a b).factorization p : ℝ) - ((a+b).factorization p : ℝ)) * Real.log p

lemma sum_signed_le {a b : ℕ} {S : Finset ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hS : (a+b).primeFactors ⊆ S) : ∑ p ∈ S, signedFactor a b p ≤ 0 := by
  simp_rw [signedFactor, sub_mul]
  rw [Finset.sum_sub_distrib, ← log_eq_sum_on hS, sub_nonpos]
  refine (sum_on_le_log _ _).trans (Real.log_le_log (Nat.cast_pos.mpr (Nat.dist_pos_of_ne hne)) ?_)
  norm_cast
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]; omega

noncomputable def excess (a b p : ℕ) :=
  ((((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ)) * Real.log p

lemma exists_large_excess {a b : ℕ} {S : Finset ℕ} (ha : 0<a) (hb : 0<b) (hn : a≠b)
    (hs : (a+b).primeFactors ⊆ S) : ∃ p ∈ S,
    Real.log (↑((a+b)/(a.gcd b)):ℝ) ≤ 2 * S.card * excess a b p := by
  let z := a+b
  let g := a.gcd b
  let d := (2*a).gcd z
  let q := z/d
  have hz : 0<z := by dsimp [z]; omega
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ ha
  have hd : d ∣ z := Nat.gcd_dvd_right ..
  have hd2 : d ≤ 2*g := by
    apply Nat.le_of_dvd (by omega)
    have := Nat.gcd_dvd_gcd_mul_left_right (2*a) (a+b) 2
    simpa only [Nat.gcd_mul_left, Nat.gcd_self_add_right, g, d, z] using this
  have hdlt : d < z := by have := Nat.gcd_le_left b ha; have := Nat.gcd_le_right a hb; dsimp [z,g] at *; omega
  have hq : q*d = z := Nat.div_mul_cancel hd
  have hqt : 2 ≤ q := by
    by_contra! h
    have := Nat.mul_le_mul_right d (show q ≤ 1 by omega)
    omega
  have hbound : z/g ≤ q^2 := by
    apply Nat.div_le_of_le_mul
    calc z = q*d := hq.symm
         _ ≤ q*(2*g) := Nat.mul_le_mul_left _ hd2
         _ ≤ q^2*g := by nlinarith [Nat.mul_le_mul_left (q*g) hqt]
         _ = g*q^2 := mul_comm ..
  have hs' : q.primeFactors ⊆ S := (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hz.ne').trans hs
  have hfac (p : ℕ) : q.factorization p = z.factorization p - (2*a).factorization p := by
    dsimp [q,d]; rw [Nat.factorization_div hd, Nat.factorization_gcd (by omega) hz.ne',
      Finsupp.tsub_apply, Finsupp.inf_apply]; omega
  have he : Real.log q = ∑ p ∈ S, excess a b p := by simpa only [hfac,excess,z] using log_eq_sum_on hs'
  have hSn : S.Nonempty := (Nat.nonempty_primeFactors.mpr (by omega : 1 < q)).mono hs'
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image (excess a b) hSn
  have hw := S.sum_le_card_nsmul _ _ hmax
  simp only [nsmul_eq_mul, ← he] at hw
  use p,hp
  have hza := Nat.gcd_le_left b ha
  have hzg : 0<z/g := Nat.div_pos (by dsimp [g,z]; omega) hg
  have hl := Real.log_le_log (Nat.cast_pos.mpr hzg) (Nat.cast_le.mpr hbound : ((z/g:ℕ):ℝ) ≤ (q^2:ℕ))
  rw [Nat.cast_pow, Real.log_pow] at hl
  change Real.log (↑(z/g):ℝ) ≤ _
  norm_num at hl
  linarith

end Erdos126
