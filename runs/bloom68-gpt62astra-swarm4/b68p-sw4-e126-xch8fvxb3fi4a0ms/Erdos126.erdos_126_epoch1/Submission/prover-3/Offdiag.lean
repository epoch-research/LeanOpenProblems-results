import Submission.Height
import Submission.Near

/-! # Negativity of off-diagonal signed energies for a smooth sum -/

namespace Erdos126

private lemma sum_init_layers (L n : ℕ) :
    (∑ i ∈ Finset.range L, if i < n then (1:ℝ) else 0) = min L n := by
  have hf : (Finset.range L).filter (fun i => i < n) = Finset.range (min L n) := by
    ext i; simp
  rw [←Finset.sum_filter, hf]
  simp

private lemma raw_layer_le {p a b D : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hbd : ht a b ≤ D) : kernel p (Nat.log p D) a b ≤
      (((max a b - min a b).factorization p : ℕ) : ℝ) - ((a+b).factorization p : ℝ) := by
  let s := a+b
  let d := max a b - min a b
  let e := min (a.factorization p) (b.factorization p)
  have hs : s ≠ 0 := by dsimp [s]; omega
  have hd : d ≠ 0 := by dsimp [d]; omega
  have hgcd : a.gcd b ≠ 0 := (Nat.gcd_pos_of_pos_left _ ha).ne'
  have ht0 : ht a b ≠ 0 := by
    intro h; apply hs; change a+b = 0; rw [← ht_mul_gcd a b, h, zero_mul]
  have hexp : s.factorization p = e + (ht a b).factorization p := by
    dsimp [s, e]
    conv_lhs => rw [← ht_mul_gcd a b, Nat.factorization_mul ht0 hgcd, Finsupp.add_apply,
      Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply]
    exact Nat.add_comm _ _
  have hcap : (ht a b).factorization p ≤ Nat.log p D :=
    Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le _ ht0).trans hbd)
  have hdiff (n : ℕ) : a ≡ b [MOD n] ↔ n ∣ d := by
    rcases le_total a b with h|h
    · simp [d, min_eq_left h, max_eq_right h, Nat.modEq_iff_dvd' h]
    · rw [Nat.ModEq.comm]
      simp [d, min_eq_right h, max_eq_left h, Nat.modEq_iff_dvd' h]
  have h1 : p^e ∣ a := (hp.pow_dvd_iff_le_factorization ha.ne').mpr (min_le_left ..)
  have h2 : p^e ∣ b := (hp.pow_dvd_iff_le_factorization hb.ne').mpr (min_le_right ..)
  have hd' : e ≤ d.factorization p := (hp.pow_dvd_iff_le_factorization hd).mp
    ((hdiff _).mp ((Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr h2).symm))
  change _ ≤ (d.factorization p : ℝ) - (s.factorization p : ℝ)
  by_cases he : a.factorization p = b.factorization p
  · have he' : a.factorization p = e := (min_eq_left he.le).symm
    have hmod (i : ℕ) : (a ≡ b [MOD p^(a.factorization p + (i+1))]) ↔ i < d.factorization p - e := by
      rw [hdiff, hp.pow_dvd_iff_le_factorization hd, he']
      omega
    have hadd (i : ℕ) : (p^(a.factorization p + (i+1)) ∣ a+b) ↔ i < (ht a b).factorization p := by
      change (p^(a.factorization p + (i+1)) ∣ s) ↔ _
      rw [hp.pow_dvd_iff_le_factorization hs, he', hexp]
      omega
    simp only [kernel, level, if_pos he, hmod, hadd, Finset.sum_sub_distrib,
      sum_init_layers]
    have hsum : ((min (Nat.log p D) (d.factorization p - e) + s.factorization p : ℕ) : ℝ) ≤
        ((d.factorization p + min (Nat.log p D) ((ht a b).factorization p) : ℕ) : ℝ) := by
      exact_mod_cast (show min (Nat.log p D) (d.factorization p - e) + s.factorization p ≤
      d.factorization p + min (Nat.log p D) ((ht a b).factorization p) by omega)
    simp only [Nat.cast_add] at hsum
    linarith
  · have hsumle : s.factorization p ≤ e := by
      by_contra! h
      apply he
      refine sameVal_of_near (m := 1) hp ha.ne' hb.ne' (by decide) ?_
      simpa [e, s, add_comm b a] using h
    simp [kernel, level, he]
    exact_mod_cast hsumle.trans hd'

private lemma sumFac_of_sup (S : Finset ℕ) (n : ℕ) (h : n.primeFactors ⊆ S) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization]
  exact (Finsupp.sum_of_support_subset n.factorization (s := S) ((Nat.support_factorization _).symm ▸ h)
    (fun p (t : ℕ) => (t : ℝ) * Real.log p) (by simp)).symm

private lemma sumFac_le_log (S : Finset ℕ) (n : ℕ) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p ≤ Real.log n := calc
  _ ≤ ∑ p ∈ S ∪ n.primeFactors, (n.factorization p : ℝ) * Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => by positivity)
  _ = _ := sumFac_of_sup _ _ Finset.subset_union_right

/-- The energy inequality on each pair follows by comparing the logarithms of
`|a-b|` and `a+b` prime-by-prime. -/
theorem offDiag_le (S : Finset ℕ) {a b D : ℕ} (hS : ∀ p ∈ S, p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hsm : (a+b).primeFactors ⊆ S)
    (hbd : ht a b ≤ D) : ∑ p ∈ S, kernel p (Nat.log p D) a b * Real.log p ≤ 0 := by
  let d := max a b - min a b
  calc
    ∑ p ∈ S, kernel p (Nat.log p D) a b * Real.log p ≤
        ∑ p ∈ S, ((d.factorization p : ℝ) - ((a+b).factorization p : ℝ)) * Real.log p :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (raw_layer_le (hS p hp) ha hb hab hbd)
        (Real.log_natCast_nonneg p)
    _ = (∑ p ∈ S, (d.factorization p : ℝ) * Real.log p) - Real.log (a+b : ℕ) := by
      simp [sub_mul, Finset.sum_sub_distrib, sumFac_of_sup S _ hsm]
    _ ≤ 0 := sub_nonpos.mpr <| (sumFac_le_log _ _).trans <|
      Real.log_le_log (by exact_mod_cast (show 0 < d by dsimp [d]; omega))
        (by exact_mod_cast (show d ≤ a+b by dsimp [d]; omega))

theorem cut_valid (D p : ℕ) (hD : 0 < D) (hp : p.Prime) :
    (Nat.log p D : ℝ) * Real.log p ≤ Real.log D := by
  rw [← Real.log_pow]
  apply Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _)
  exact_mod_cast Nat.pow_log_le_self p hD.ne'

end Erdos126
