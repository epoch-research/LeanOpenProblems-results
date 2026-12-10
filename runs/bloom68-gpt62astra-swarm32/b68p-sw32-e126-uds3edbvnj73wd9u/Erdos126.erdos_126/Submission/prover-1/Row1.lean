import Submission.Height1

/-! # Pointwise logarithmic valuation estimates -/

namespace Erdos126

noncomputable def step1 (z : ℕ × ℕ) (p : ℕ) : ℝ :=
  (((Nat.dist z.1 z.2).factorization p : ℝ) - (z.1+z.2).factorization p) * Real.log p

noncomputable def opp1 (a b p : ℕ) : ℝ :=
  (((a+b).factorization p - (2*a).factorization p : ℕ):ℝ) * Real.log p

theorem facSum1 {S : Finset ℕ} {m : ℕ} (hm : m.primeFactors ⊆ S) :
    (∑ p ∈ S, (m.factorization p : ℝ) * Real.log p) = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization]; symm
  exact Finsupp.sum_of_support_subset _ hm _ (by simp)

theorem step1_nonpos {S : Finset ℕ} {a b : ℕ} (h : a ≠ b) (hs : (a+b).primeFactors ⊆ S) :
    (∑ p ∈ S, step1 (a,b) p) ≤ 0 := by
  have hsum : ∀ n : ℕ, (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := by
    intro n
    rw [← facSum1 (S := S ∪ n.primeFactors) Finset.subset_union_right]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; positivity)
  simp only [step1, sub_mul, Finset.sum_sub_distrib, sub_nonpos, facSum1 hs]
  refine (hsum _).trans (Real.log_le_log ?_ ?_)
  · exact_mod_cast Nat.dist_pos_of_ne h
  · exact_mod_cast (show Nat.dist a b ≤ a+b by unfold Nat.dist; omega)

/-- The logarithmic projective height is bounded by twice the total excess of
the prime powers of `a+b` over those dividing `2*a`. -/
theorem opp1_sum {a b : ℕ} {S : Finset ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hs : (a+b).primeFactors ⊆ S) : height1 a b ≤ 2 * ∑ p ∈ S, opp1 a b p := by
  let z := a+b
  let g := a.gcd b
  let d := z.gcd (2*a)
  let q := z/d
  have hz : 0 < z := by dsimp [z]; omega
  have ht : 0 < 2*a := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hd : d ∣ z := Nat.gcd_dvd_left ..
  have hd' : d ∣ 2*a := Nat.gcd_dvd_right ..
  have hq : q*d = z := Nat.div_mul_cancel hd
  have hdg : d ∣ 2*g := by
    have : d ∣ (2*z).gcd (2*a) := Nat.dvd_gcd (dvd_mul_of_dvd_right hd _) hd'
    simpa [Nat.gcd_mul_left, g, z, Nat.add_comm b a, Nat.gcd_comm] using this
  have hle := Nat.le_of_dvd (by positivity : 0 < 2*g) hdg
  have hmax : d < z := by
    have h₁ : g ≤ a := Nat.gcd_le_left b ha
    have h₂ : g ≤ b := Nat.gcd_le_right a hb
    dsimp [z]; omega
  have hq2 : 2 ≤ q := by
    by_contra! h
    have := Nat.mul_le_mul_right d (show q ≤ 1 by omega)
    omega
  have hleq : max a b ≤ q^2 * g := by
    calc
      _ ≤ z := by dsimp [z]; omega
      _ = q * d := hq.symm
      _ ≤ q * (2*g) := Nat.mul_le_mul_left _ hle
      _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (q*g) hq2]
  have hqr : (max a b : ℕ) / (g : ℝ) ≤ (q:ℝ)^2 := by
    rw [div_le_iff₀ (by exact_mod_cast hg)]; exact_mod_cast hleq
  have hM : 0 < max a b := lt_of_lt_of_le ha (le_max_left ..)
  have hlog := Real.log_le_log (by positivity : 0 < (max a b : ℕ) / (g : ℝ)) hqr
  have hs' : q.primeFactors ⊆ S := (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) hz.ne').trans hs
  rw [Real.log_pow, ← facSum1 hs'] at hlog
  have hh (p : ℕ) : q.factorization p = z.factorization p - (2*a).factorization p := by
    dsimp [q,d]
    rw [Nat.factorization_div hd, Nat.factorization_gcd hz.ne' ht.ne', Finsupp.tsub_apply, Finsupp.inf_apply]
    omega
  simp only [hh,Nat.cast_ofNat] at hlog
  exact hlog

/-- If two vertices each have large opposition weight to a common anchor, then
their mutual signed logarithmic valuations have the corresponding surplus. -/
theorem opp1_trans {p a b c : ℕ} {T : ℝ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hne : b ≠ c)
    (hT : 0 < T) (h₁ : T ≤ opp1 a b p) (h₂ : T ≤ opp1 a c p) : T ≤ step1 (b,c) p := by
  let k := min ((a+b).factorization p) ((a+c).factorization p)
  have h₀ : T ≤ (k - (2*a).factorization p : ℕ) * Real.log p := by
    dsimp only [k]
    rcases le_total ((a+b).factorization p) ((a+c).factorization p) with h|h
    · simpa only [opp1, min_eq_left h] using h₁
    · simpa only [opp1, min_eq_right h] using h₂
  have hk : (2*a).factorization p < k := by
    by_contra! h
    simp only [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul] at h₀
    linarith
  have h₃ : p^k ∣ a+b := (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_left ..)
  have h₄ : p^k ∣ a+c := (hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_right ..)
  have hd : k ≤ (Nat.dist b c).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne').mp
    rcases le_total b c with h|h
    · rw [Nat.dist_eq_sub_of_le h]
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₄ h₃
    · rw [Nat.dist_eq_sub_of_le_right h]
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₃ h₄
  have hs : (b+c).factorization p = (2*a).factorization p := by
    have hsum : p^k ∣ 2*a + (b+c) := by
      simpa only [show 2*a+(b+c)=(a+b)+(a+c) by ring] using dvd_add h₃ h₄
    have hiff (j : ℕ) (hj : j ≤ k) : j ≤ (b+c).factorization p ↔ j ≤ (2*a).factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization (by omega), ← hp.pow_dvd_iff_le_factorization (by omega)]
      have h := (pow_dvd_pow p hj).trans hsum
      exact ⟨fun hi => (Nat.dvd_add_iff_left hi).mpr h, fun hi => (Nat.dvd_add_iff_right hi).mpr h⟩
    have hlo := (hiff _ hk.le).2 le_rfl
    have hhi := (hiff ((2*a).factorization p + 1) hk).not.mpr (Nat.not_succ_le_self _)
    omega
  refine h₀.trans ?_
  simp only [step1,hs,Nat.cast_sub hk.le]
  gcongr

end Erdos126
