import FormalConjecturesUtil

/-! Logarithmic size of a deep opposite residue class. -/

open scoped BigOperators

namespace Erdos126

theorem log_eq_factorSum20 (n : ℕ) (S : Finset ℕ) (hn : n.primeFactors ⊆ S) :
    Real.log (n : ℝ) = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  exact Finset.sum_subset (by simpa using hn) fun p hp hs => by
    rw [Finsupp.notMem_support_iff.mp hs]
    simp

theorem factorSum_le_log20 (n : ℕ) (S : Finset ℕ) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := by
  rw [log_eq_factorSum20 n (S ∪ n.primeFactors) Finset.subset_union_right]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  intros
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

/-- The difference of two distinct positive points is smaller than their sum. -/
theorem dist_sum_strict20 {a b : ℕ} {S : Finset ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hS : (a+b).primeFactors ⊆ S) :
    ∑ p ∈ S, ((Nat.dist a b |>.factorization p : ℝ) - ((a+b).factorization p : ℝ)) * Real.log p < 0 := by
  have hlt : Nat.dist a b < a+b := by unfold Nat.dist; omega
  have hlog := Real.log_lt_log (by exact_mod_cast Nat.dist_pos_of_ne hab : (0:ℝ) < Nat.dist a b)
      (by exact_mod_cast hlt : (Nat.dist a b : ℝ) < (a+b : ℕ))
  rw [log_eq_factorSum20 (a+b) S hS] at hlog
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  linarith [factorSum_le_log20 (Nat.dist a b) S]

private theorem ratio_le_square20 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (a+b)/a.gcd b ≤ ((a+b)/(a+b).gcd (2*a))^2 ∧ 2 ≤ (a+b)/(a+b).gcd (2*a) := by
  let g := a.gcd b
  let z := a+b
  let d := z.gcd (2*a)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hgz : g ∣ z := Nat.dvd_add hga hgb
  have hdz : d ∣ z := Nat.gcd_dvd_left _ _
  have hd2g : d ∣ 2*g := by
    have h := Nat.gcd_dvd_gcd_of_dvd_left (2*a) (Nat.dvd_mul_left z 2)
    dsimp [d, g, z] at h ⊢
    rw [Nat.gcd_mul_left, add_comm a b, Nat.gcd_add_self_left, Nat.gcd_comm b a] at h
    simpa only [add_comm b a] using h
  have hdle := Nat.le_of_dvd (by positivity : 0 < 2*g) hd2g
  have hle : z/g ≤ 2*(z/d) := by
    apply Nat.le_of_mul_le_mul_right _ hg
    calc (z/g)*g = z := Nat.div_mul_cancel hgz
      _ = (z/d)*d := (Nat.div_mul_cancel hdz).symm
      _ ≤ (z/d)*(2*g) := Nat.mul_le_mul_left _ hdle
      _ = 2*(z/d)*g := by ring
  have hdiv : z / g = a/g + b/g := Nat.add_div_of_dvd_left hgb
  have hpa : 0 < a / g := Nat.div_pos (Nat.le_of_dvd ha hga) hg
  have hpb : 0 < b / g := Nat.div_pos (Nat.le_of_dvd hb hgb) hg
  have hne : a/g ≠ b/g := by
    intro h
    apply hab
    rw [← Nat.div_mul_cancel hga, ← Nat.div_mul_cancel hgb, h]
  have hq : 2 ≤ z/d := by omega
  change z/g ≤ (z/d)^2 ∧ 2 ≤ z/d
  exact ⟨hle.trans (by nlinarith [Nat.mul_le_mul_right (z/d) hq]), hq⟩

/-- Some prime contributes a substantial part of the normalized height beyond the
fixed depth of the anchor. -/
theorem largeOpp20 {a b : ℕ} {S : Finset ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hS : (a+b).primeFactors ⊆ S) :
    ∃ p ∈ S, Real.log (((a+b)/a.gcd b : ℕ) : ℝ) ≤
      2 * (S.card : ℝ) * (((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ) * Real.log p := by
  let z := a+b
  let x := z / z.gcd (2*a)
  let q := z / a.gcd b
  have hz : z ≠ 0 := by dsimp [z]; omega
  have hd : z.gcd (2*a) ∣ z := Nat.gcd_dvd_left _ _
  have hxz : x ∣ z := Nat.div_dvd_of_dvd hd
  have hxs : x.primeFactors ⊆ S := (Nat.primeFactors_mono hxz hz).trans hS
  obtain ⟨hqs, hx⟩ := ratio_le_square20 ha hb hab
  change q ≤ x^2 at hqs
  change 2 ≤ x at hx
  have hq : 0 < q := by
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))) (Nat.gcd_pos_of_pos_left _ ha)
  have hl := Real.log_le_log (by exact_mod_cast hq) (show (q : ℝ) ≤ (x : ℝ)^2 by exact_mod_cast hqs)
  rw [Real.log_pow, log_eq_factorSum20 x S hxs] at hl
  have hSn : S.Nonempty := ⟨x.minFac, hxs (Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd x, by omega⟩)⟩
  let F (p : ℕ) : ℝ := (x.factorization p : ℝ) * Real.log p
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image F hSn
  have hlp : (∑ i ∈ S, F i) ≤ (S.card : ℝ)*F p := by
    simpa using S.sum_le_card_nsmul F (F p) hmax
  have hf : x.factorization p = z.factorization p - (2*a).factorization p := by
    simp [x, Nat.factorization_div hd, Nat.factorization_gcd hz (show 2*a ≠ 0 by positivity),
      Finsupp.inf_apply, tsub_min]
  refine ⟨p, hp, ?_⟩
  change Real.log (q : ℝ) ≤ 2 * S.card * ((z.factorization p - (2*a).factorization p : ℕ) : ℝ) * Real.log p
  rw [← hf]
  dsimp [F] at hlp
  push_cast at hl
  linarith

/-- Every local excess is bounded by the logarithm of the reduced pair sum. -/
theorem excess_le_log20 {p a b : ℕ} (ha : 0 < a) (_hb : 0 < b) :
    (((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ)*Real.log p ≤
      Real.log (((a+b)/a.gcd b : ℕ) : ℝ) := by
  let z := a+b
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hgz : g ∣ z := Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have hgz2 : g ∣ 2*a := dvd_trans (Nat.gcd_dvd_left ..) (Nat.dvd_mul_left ..)
  have hle := ((Nat.factorization_le_iff_dvd hg.ne' (show 2*a≠0 by positivity)).mpr hgz2) p
  have hstep : (z.factorization p - (2*a).factorization p) ≤ (z/g).factorization p := by
    rw [Nat.factorization_div hgz, Finsupp.tsub_apply]
    omega
  have hx := factorSum_le_log20 (z/g) {p}
  rw [Finset.sum_singleton] at hx
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hstep) (Real.log_natCast_nonneg p)).trans hx

end Erdos126
