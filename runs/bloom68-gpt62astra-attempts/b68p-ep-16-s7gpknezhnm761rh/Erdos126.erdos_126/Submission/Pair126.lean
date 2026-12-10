import Submission.Base126

/-! Off-diagonal estimates from the prime-power residue rules. -/
namespace Erdos126

/-- Sum a level statistic with the logarithmic prime weights. -/
private noncomputable def levelSum (A S : Finset ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ p ∈ S, Real.log p * ∑ k ∈ levels A, f p k

private theorem levelSum_mono {A S : Finset ℕ} {f g : ℕ → ℕ → ℝ}
    (h : ∀ p ∈ S, ∀ k ∈ levels A, f p k ≤ g p k) : levelSum A S f ≤ levelSum A S g :=
  Finset.sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (h p hp)) (Real.log_natCast_nonneg p)

private theorem levelSum_sub (A S : Finset ℕ) (f g : ℕ → ℕ → ℝ) :
    levelSum A S (fun p k => f p k - g p k) = levelSum A S f - levelSum A S g := by
  simp only [levelSum, Finset.sum_sub_distrib, mul_sub]

private def dvdLevel (n p k : ℕ) : ℝ := if p ^ k ∣ n then 1 else 0

/-- The cutoff loses no divisibility levels for a positive integer up to `2 * A.sup id`. -/
private theorem levelSum_dvd {A S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {n : ℕ}
    (hn : 0 < n) (hbound : n ≤ 2 * A.sup id) :
    levelSum A S (dvdLevel n) = ∑ p ∈ S, Real.log p * (n.factorization p : ℝ) := by
  refine Finset.sum_congr rfl fun p hp => congrArg (Real.log p * ·) ?_
  have hv := (Nat.factorization_lt p hn.ne').le.trans hbound
  have hfilter : (levels A).filter (fun k => p ^ k ∣ n) = Finset.Icc 1 (n.factorization p) := by
    ext k
    simp only [levels, Finset.mem_filter, Finset.mem_Icc, (hS p hp).pow_dvd_iff_le_factorization hn.ne']
    omega
  simp [dvdLevel, hfilter]

private theorem valSum_eq_log {S : Finset ℕ} {n : ℕ} (h : n.primeFactors ⊆ S) :
    ∑ p ∈ S, Real.log p * (n.factorization p : ℝ) = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ h _ (by simp)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem valSum_le_log (S : Finset ℕ) (n : ℕ) :
    ∑ p ∈ S, Real.log p * (n.factorization p : ℝ) ≤ Real.log n := by
  rw [← valSum_eq_log (S := S ∪ n.primeFactors) Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => by positivity

private theorem pair_sum_bound {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    a + b ≤ 2 * A.sup id := by
  rw [two_mul]
  exact Nat.add_le_add (Finset.le_sup (f := id) ha) (Finset.le_sup (f := id) hb)

/-- On a distinct pair the signed kernel is bounded by `log (dist a b) - log (a+b)`. -/
theorem pair_kernel_nonpos (rr : ResidueRules) {A S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hsup : SumSupported A S) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hpa : 0 < a)
    (hpb : 0 < b) (hne : a ≠ b) : ∑ p ∈ S, kernel A p a b ≤ 0 := by
  have hs : 0 < a + b := by omega
  have hd := Nat.dist_pos_of_ne hne
  have hds : a.dist b ≤ a + b := by unfold Nat.dist; omega
  have hbound := pair_sum_bound ha hb
  calc
    ∑ p ∈ S, kernel A p a b =
        levelSum A S (fun p k => sgn p a * sgn p b * shared A (p^k) a b) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [kernel, weight, ← Finset.mul_sum, mul_left_comm (sgn p a * sgn p b)]
    _ ≤ levelSum A S (fun p k => dvdLevel (a.dist b) p k - dvdLevel (a+b) p k) :=
      levelSum_mono fun p hp k hk =>
        rr.signed_le A p k a b (hS p hp) (Finset.mem_Icc.mp hk).1 ha hb hpa hpb hne
    _ ≤ 0 := by
      rw [levelSum_sub, levelSum_dvd hS hd (hds.trans hbound), levelSum_dvd hS hs hbound,
        valSum_eq_log (hsup a ha b hb hne)]
      exact sub_nonpos.mpr ((valSum_le_log S (a.dist b)).trans
        (Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hds)))

/-- A common divisor of the sum and distance divides both doubles. In particular,
for a primitive pair it divides two. -/
private theorem gcd_sum_dist_dvd (a b : ℕ) : (a + b).gcd (a.dist b) ∣ 2 * a.gcd b := by
  have twice {x y d : ℕ} (hs : d ∣ x + y) (hd : d ∣ x.dist y) : d ∣ 2 * x := by
    rcases le_total x y with h | h
    · rw [Nat.dist_eq_sub_of_le h] at hd
      rw [← show x + y - (y - x) = 2 * x by omega]
      exact Nat.dvd_sub hs hd
    · rw [Nat.dist_eq_sub_of_le_right h] at hd
      rw [← show x + y + (x - y) = 2 * x by omega]
      exact Nat.dvd_add hs hd
  have hs := Nat.gcd_dvd_left (a + b) (a.dist b)
  have hd := Nat.gcd_dvd_right (a + b) (a.dist b)
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (twice hs hd) (twice (y := a) (by simpa only [add_comm b a] using hs)
    (by simpa only [Nat.dist_comm b a] using hd))

/-- Clear denominators before comparing the primitive height to the square of the
sum/gcd ratio. The primitive coordinates are positive, so their product bounds their max. -/
private theorem lh_le_log_ratio {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    lh a b ≤ 2 * (Real.log (a + b : ℕ) - Real.log ((a + b).gcd (a.dist b))) := by
  let g := a.gcd b
  let u := a / g
  let v := b / g
  let d := (a + b).gcd (a.dist b)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hu : 0 < u := Nat.div_pos (Nat.gcd_le_left _ ha) hg
  have hv : 0 < v := Nat.div_pos (Nat.gcd_le_right _ hb) hg
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hsum : (u + v) * g = a + b := by
    rw [add_mul]
    exact congrArg₂ (· + ·) (Nat.div_mul_cancel (Nat.gcd_dvd_left a b))
      (Nat.div_mul_cancel (Nat.gcd_dvd_right a b))
  have hdle : d ≤ 2 * g := Nat.le_of_dvd (by omega) (gcd_sum_dist_dvd a b)
  have hmax : ht a b ≤ u * v := max_le (Nat.le_mul_of_pos_right u hv) (Nat.le_mul_of_pos_left v hu)
  have hsq : ht a b * d ^ 2 ≤ (a + b) ^ 2 := calc
    ht a b * d ^ 2 ≤ (u * v) * (2 * g) ^ 2 := Nat.mul_le_mul hmax (Nat.pow_le_pow_left hdle 2)
    _ = (4 * u * v) * g ^ 2 := by ring
    _ ≤ (u + v) ^ 2 * g ^ 2 := Nat.mul_le_mul_right _ (four_mul_le_sq_add u v)
    _ = (a + b) ^ 2 := by rw [← mul_pow, hsum]
  have hht : 0 < ht a b := hu.trans_le (le_max_left u v)
  have hreal : (ht a b : ℝ) * (d : ℝ) ^ 2 ≤ ((a + b : ℕ) : ℝ) ^ 2 := by exact_mod_cast hsq
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog
  change Real.log (ht a b) ≤ 2 * (Real.log (a + b : ℕ) - Real.log d)
  linarith only [hlog]

/-- The unsigned kernel counts at least the levels dividing the sum but not the distance. -/
theorem pair_height_le (rr : ResidueRules) {A S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hsup : SumSupported A S) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hpa : 0 < a)
    (hpb : 0 < b) (hne : a ≠ b) : lh a b ≤ 2 * ∑ p ∈ S, weight A p a b := by
  let d := (a + b).gcd (a.dist b)
  have hs : 0 < a + b := by omega
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hs
  have hsupp := hsup a ha b hb hne
  have hdsupp : d.primeFactors ⊆ S :=
    (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) hs.ne').trans hsupp
  have hbound := pair_sum_bound ha hb
  have hdbound : d ≤ 2 * A.sup id := (Nat.gcd_le_left _ hs).trans hbound
  have hw : levelSum A S (fun p k => dvdLevel (a + b) p k - dvdLevel d p k) ≤
      ∑ p ∈ S, weight A p a b := by
    change _ ≤ levelSum A S (fun p k => shared A (p ^ k) a b)
    apply levelSum_mono
    intro p hp k hk
    have hnn : 0 ≤ shared A (p ^ k) a b := by unfold shared; split <;> norm_num
    by_cases hsum : p ^ k ∣ a + b
    · by_cases hdist : p ^ k ∣ a.dist b
      · simpa [dvdLevel, d, Nat.dvd_gcd_iff, hsum, hdist] using hnn
      · simp [dvdLevel, d, Nat.dvd_gcd_iff, hsum, hdist,
          rr.of_opp A p k a b (hS p hp) (Finset.mem_Icc.mp hk).1 ha hb hpa hpb hne hsum hdist]
    · simpa [dvdLevel, d, Nat.dvd_gcd_iff, hsum] using hnn
  rw [levelSum_sub, levelSum_dvd hS hs hbound, levelSum_dvd hS hd hdbound,
    valSum_eq_log hsupp, valSum_eq_log hdsupp] at hw
  exact (lh_le_log_ratio hpa hpb).trans (mul_le_mul_of_nonneg_left hw (by norm_num))

end Erdos126
