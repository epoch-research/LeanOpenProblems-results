import FormalConjecturesUtil

/-! # Local logarithmic estimates for Erdős problem 126 -/

namespace E126

private theorem gcd_add_dist_dvd_two {x y : ℕ} (hxy : x.Coprime y) :
    (x + y).gcd (x.dist y) ∣ 2 := by
  let d := (x + y).gcd (x.dist y)
  have hsum : d ∣ x + y := Nat.gcd_dvd_left _ _
  have hdist : d ∣ x.dist y := Nat.gcd_dvd_right _ _
  have hcop : d.Coprime x :=
    Nat.Coprime.coprime_dvd_left hsum (Nat.coprime_self_add_left.mpr hxy.symm)
  apply hcop.dvd_of_dvd_mul_right (m := 2)
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h] at hdist
    have he : 2 * x = (x + y) - (y - x) := by omega
    rw [he]
    exact Nat.dvd_sub hsum hdist
  · rw [Nat.dist_eq_sub_of_le_right h] at hdist
    have he : 2 * x = (x + y) + (x - y) := by omega
    rw [he]
    exact dvd_add hsum hdist

private theorem reduced_entry_arithmetic {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) :
    let u := (a + b) / (a.gcd b)
    let v := (a.dist b) / (a.gcd b)
    3 ≤ u ∧ 0 < v ∧ v ≤ u ∧ u.gcd v ≤ 2 := by
  obtain ⟨x, y, hc, hax, hby⟩ := Nat.exists_coprime a b
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
  have hsum : a + b = (x + y) * (a.gcd b) :=
    (congrArg₂ Nat.add hax hby).trans (Nat.add_mul _ _ _).symm
  have hdist : a.dist b = x.dist y * (a.gcd b) :=
    (congrArg₂ Nat.dist hax hby).trans (Nat.dist_mul_right _ _ _)
  have hx : x ≠ 0 := fun h => ha.ne' (by simpa [h] using hax)
  have hy : y ≠ 0 := fun h => hb.ne' (by simpa [h] using hby)
  have hxy : x ≠ y := fun h => hne (hax.trans ((congrArg (· * a.gcd b) h).trans hby.symm))
  dsimp only
  rw [hsum, hdist, Nat.mul_div_cancel _ hg, Nat.mul_div_cancel _ hg]
  exact ⟨by omega, Nat.dist_pos_of_ne hxy, by unfold Nat.dist; omega,
    Nat.le_of_dvd (by decide) (gcd_add_dist_dvd_two hc)⟩

private noncomputable def logWeight (n p : ℕ) : ℝ :=
  (n.factorization p : ℝ) * Real.log p

private theorem logWeight_nonneg (n p : ℕ) : 0 ≤ logWeight n p :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

private theorem sum_logWeight_eq (n : ℕ) (S : Finset ℕ) (hs : n.primeFactors ⊆ S) :
    ∑ p ∈ S, logWeight n p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization n]
  exact (Finsupp.sum_of_support_subset n.factorization hs
    (fun p t => (t : ℝ) * Real.log p) (by simp)).symm

private theorem sum_logWeight_le (n : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, logWeight n p ≤ Real.log n := calc
  _ ≤ ∑ p ∈ S ∪ n.primeFactors, logWeight n p :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun p _ _ => logWeight_nonneg n p)
  _ = _ := sum_logWeight_eq _ _ Finset.subset_union_right

/-- The weight lost to cancellation at a prime is at most the weight of the gcd. -/
private theorem logWeight_sub_gcd_le (u v p : ℕ) (hu : u ≠ 0) (hv : v ≠ 0) :
    logWeight u p - logWeight (u.gcd v) p ≤ |logWeight v p - logWeight u p| := by
  have hmin : logWeight (u.gcd v) p = min (logWeight u p) (logWeight v p) := by
    simp only [logWeight, Nat.factorization_gcd hu hv, Finsupp.inf_apply,
      Nat.cast_min, min_mul_of_nonneg _ _ (Real.log_natCast_nonneg p)]
  rcases le_total (logWeight u p) (logWeight v p) with h | h
  · rw [hmin, min_eq_left h, sub_self]
    exact abs_nonneg _
  · rw [hmin, min_eq_right h, abs_sub_comm]
    exact le_abs_self _

/-- Signed and absolute logarithmic entry bounds for a distinct pair. -/
theorem local_entry_bounds (a b M : ℕ) (S : Finset ℕ) (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) (hM : (a + b) / (a.gcd b) ≤ M) (hs : (a + b).primeFactors ⊆ S) :
    let u := (a + b) / (a.gcd b)
    let v := (a.dist b) / (a.gcd b)
    let L := fun p : ℕ => ((v.factorization p : ℝ) - (u.factorization p : ℝ)) * Real.log p
    (-Real.log M ≤ ∑ p ∈ S, L p ∧ (∑ p ∈ S, L p) ≤ 0) ∧
      Real.log u / 4 ≤ ∑ p ∈ S, |L p| := by
  intro u v L
  obtain ⟨hu₃, hv, hvu, hg⟩ : 3 ≤ u ∧ 0 < v ∧ v ≤ u ∧ u.gcd v ≤ 2 :=
    reduced_entry_arithmetic ha hb hne
  have hu : 0 < u := by omega
  have huM : u ≤ M := hM
  have hcov : u.primeFactors ⊆ S := by
    have hd : a.gcd b ∣ a + b := dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    exact (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (by omega)).trans hs
  have hL (p : ℕ) : L p = logWeight v p - logWeight u p := sub_mul ..
  have hsumu := sum_logWeight_eq u S hcov
  constructor
  · simp_rw [hL]
    rw [Finset.sum_sub_distrib, hsumu]
    have hv₀ : 0 ≤ ∑ p ∈ S, logWeight v p := Finset.sum_nonneg fun p _ => logWeight_nonneg v p
    have hv₁ := sum_logWeight_le v S
    have hv₂ : Real.log v ≤ Real.log u :=
      Real.log_le_log (by exact_mod_cast hv) (by exact_mod_cast hvu)
    have hu₂ : Real.log u ≤ Real.log M :=
      Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast huM)
    constructor <;> linarith
  · have habs : ∑ p ∈ S, (logWeight u p - logWeight (u.gcd v) p) ≤ ∑ p ∈ S, |L p| := by
      apply Finset.sum_le_sum
      intro p _
      rw [hL]
      exact logWeight_sub_gcd_le u v p hu.ne' hv.ne'
    rw [Finset.sum_sub_distrib, hsumu] at habs
    have hg₁ := sum_logWeight_le (u.gcd v) S
    have hg₂ : Real.log (u.gcd v) ≤ Real.log 2 :=
      Real.log_le_log (by exact_mod_cast Nat.gcd_pos_of_pos_left v hu) (by exact_mod_cast hg)
    have hnum := Real.log_le_log (by norm_num : 0 < (2 : ℝ) ^ 4) (by norm_num : (2 : ℝ) ^ 4 ≤ 3 ^ 3)
    simp only [Real.log_pow, Nat.cast_ofNat] at hnum
    have hu₂ : Real.log 3 ≤ Real.log u := Real.log_le_log (by norm_num) (by exact_mod_cast hu₃)
    linarith

end E126
