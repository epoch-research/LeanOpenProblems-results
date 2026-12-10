import Submission.HeightDefs

/-! # Height and excess estimates from edge weights -/

namespace E126

/-- Removing `gcd a b` from `a` keeps exactly the positive valuation differences. -/
private theorem log_div_gcd (S : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : a.primeFactors ⊆ S) :
    Real.log ((a / a.gcd b : ℕ) : ℝ) =
      ∑ p ∈ S, ((a.factorization p - b.factorization p : ℕ) : ℝ) * Real.log p := by
  have hd := Nat.gcd_dvd_left a b
  have hS : (a / a.gcd b).factorization.support ⊆ S :=
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) ha).trans hs
  have hval (p : ℕ) : (a / a.gcd b).factorization p = a.factorization p - b.factorization p := by
    rw [Nat.factorization_div hd, Nat.factorization_gcd ha hb, Finsupp.tsub_apply, Finsupp.inf_apply]
    exact (Nat.sub_eq_sub_min _ _).symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hS _ (by simp)]
  simp only [hval]

/-- The weights on a single edge account for at least half its logarithmic height. -/
theorem starLarge (S : Finset ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (hs : (x+y).primeFactors ⊆ S) : ht x y ≤ 2 * ∑ p ∈ S, wt p x y := by
  let g := x.gcd y
  let d := (x + y).gcd (2 * x)
  let F := (x + y) / d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hgx : g ≤ x := Nat.gcd_le_left _ hx
  have hgy : g ≤ y := Nat.gcd_le_right _ hy
  have hds : d ∣ x + y := Nat.gcd_dvd_left _ _
  -- Scaling the first argument by 2 makes the gcd exactly `2 * g`.
  have hd : d ≤ 2 * g := by
    apply Nat.le_of_dvd (by omega)
    simpa only [g, d, Nat.gcd_mul_left, Nat.gcd_self_add_left, Nat.gcd_comm y x] using
      Nat.gcd_dvd_gcd_mul_left_left (x + y) (2 * x) 2
  have hF : 2 ≤ F := by
    apply (Nat.lt_div_iff_mul_lt' hds 1).2
    rw [Nat.mul_one]
    omega
  have hsize : max x y / g ≤ F ^ 2 := calc
    max x y / g ≤ 2 * F := by
      apply Nat.div_le_of_le_mul
      calc
        max x y ≤ x + y := by omega
        _ = F * d := (Nat.div_mul_cancel hds).symm
        _ ≤ F * (2 * g) := Nat.mul_le_mul_left F hd
        _ = g * (2 * F) := by ac_rfl
    _ ≤ _ := by simpa only [sq] using Nat.mul_le_mul_right F hF
  have hpos : 0 < max x y / g := Nat.div_pos (hgx.trans (le_max_left _ _)) hg
  calc
    ht x y ≤ Real.log ((F : ℝ) ^ 2) :=
      Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast hsize)
    _ = 2 * Real.log F := by simp only [Real.log_pow, Nat.cast_ofNat]
    _ = _ := congrArg (2 * ·) (log_div_gcd S (by omega : x + y ≠ 0) (by omega : 2 * x ≠ 0) hs)

/-- Two edges out of `x` with weight at least `u > 0` force a deficit on the opposite edge. -/
theorem localDeficit {p x b c : ℕ} (hp : p.Prime) (hx : 0 < x) (hb : 0 < b) (hc : 0 < c)
    (hbc : b ≠ c) {u : ℝ} (hu : 0 < u) (hb' : u ≤ wt p x b) (hc' : u ≤ wt p x c) :
    excess p b c ≤ -u := by
  let h := (2 * x).factorization p
  let k := min ((x + b).factorization p) ((x + c).factorization p)
  have hweight : u ≤ ((k - h : ℕ) : ℝ) * Real.log p := by
    rcases le_total ((x + b).factorization p) ((x + c).factorization p) with hle | hle
    · simpa only [k, h, min_eq_left hle, wt] using hb'
    · simpa only [k, h, min_eq_right hle, wt] using hc'
  have hk : h < k := by
    by_contra! hle
    exact hu.not_ge (by simpa only [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, zero_mul] using hweight)
  have db : p ^ k ∣ x + b :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr (min_le_left _ _)
  have dc : p ^ k ∣ x + c :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr (min_le_right _ _)
  have hgap : k ≤ (gap b c).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (by unfold gap; omega)).mp
    simpa only [gap, Nat.add_sub_add_left] using dvd_add (Nat.dvd_sub db dc) (Nat.dvd_sub dc db)
  have hboth : p ^ k ∣ 2 * x + (b + c) := by
    rw [show 2 * x + (b + c) = (x + b) + (x + c) by omega]
    exact dvd_add db dc
  -- At every depth up to `k`, divisibility of `b + c` is equivalent to that of `2 * x`.
  have hcancel {j : ℕ} (hj : j ≤ k) : p ^ j ∣ b + c ↔ p ^ j ∣ 2 * x := by
    have hd := (Nat.pow_dvd_pow p hj).trans hboth
    exact ⟨fun hs => (Nat.dvd_add_iff_left hs).mpr hd, fun ht => (Nat.dvd_add_iff_right ht).mpr hd⟩
  have hn : b + c ≠ 0 := by omega
  have hsum : (b + c).factorization p = h := by
    apply le_antisymm
    · by_contra! hlarge
      have hd := (hcancel (j := h + 1) hk).mp ((hp.pow_dvd_iff_le_factorization hn).mpr hlarge)
      exact Nat.pow_succ_factorization_not_dvd (by omega : 2 * x ≠ 0) hp hd
    · exact (hp.pow_dvd_iff_le_factorization hn).mp ((hcancel hk.le).mpr (Nat.ordProj_dvd _ _))
  have hval : ((b + c).factorization p : ℝ) - ((gap b c).factorization p : ℝ) ≤ -((k - h : ℕ) : ℝ) := by
    rw [hsum, Nat.cast_sub hk.le, neg_sub]
    exact sub_le_sub_left (Nat.cast_le.mpr hgap) _
  calc
    excess p b c ≤ -((k - h : ℕ) : ℝ) * Real.log p :=
      mul_le_mul_of_nonneg_right hval (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
    _ ≤ -u := by rw [neg_mul]; exact neg_le_neg hweight

end E126
