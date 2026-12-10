import Submission.Height

/-! Local prime valuations of the sum and distance of a pair of positive integers. -/

namespace Erdos126

noncomputable def uLoc (p a b : ℕ) : ℝ :=
  (((a+b).factorization p - (a.dist b).factorization p : ℕ) : ℝ) * Real.log p

noncomputable def depth (p : ℕ) (H : ℝ) : ℕ := ⌊2 * H / Real.log p⌋₊

private lemma sum_factor_log_eq {P : Finset ℕ} {n : ℕ} (h : n.primeFactors ⊆ P) :
    (∑ p ∈ P, (n.factorization p : ℝ) * Real.log p) = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization n]
  exact (Finsupp.sum_of_support_subset n.factorization h
    (fun p v => (v : ℝ) * Real.log p) (by simp)).symm

private lemma sum_factor_log_le (P : Finset ℕ) (n : ℕ) :
    (∑ p ∈ P, (n.factorization p : ℝ) * Real.log p) ≤ Real.log n := by
  calc
    _ ≤ ∑ p ∈ P ∪ n.primeFactors, (n.factorization p : ℝ) * Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
    _ = _ := sum_factor_log_eq Finset.subset_union_right

lemma sum_uLoc_eq_uMass {P : Finset ℕ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hs : (a+b).primeFactors ⊆ P) : ∑ p ∈ P, uLoc p a b = uMass a b := by
  have hsum : a+b ≠ 0 := by omega
  have hdist : a.dist b ≠ 0 := fun h => hab (Nat.eq_of_dist_eq_zero h)
  let q := (a+b) / (a+b).gcd (a.dist b)
  have hq : q ∣ a+b := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hfac (p : ℕ) : q.factorization p = (a+b).factorization p - (a.dist b).factorization p := by
    dsimp only [q]
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
      Nat.factorization_gcd hsum hdist]
    exact tsub_min
  calc
    _ = ∑ p ∈ P, (q.factorization p : ℝ) * Real.log p := by
      exact Finset.sum_congr rfl fun p _ => by rw [hfac, uLoc]
    _ = _ := sum_factor_log_eq ((Nat.primeFactors_mono hq hsum).trans hs)

lemma weighted_delta_nonpos {P : Finset ℕ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hs : (a+b).primeFactors ⊆ P) :
    ∑ p ∈ P, (((a.dist b).factorization p : ℝ) - ((a+b).factorization p : ℝ)) * Real.log p ≤ 0 := by
  have hd : 0 < a.dist b := Nat.pos_of_ne_zero (fun h => hab (Nat.eq_of_dist_eq_zero h))
  have hlt : a.dist b < a+b := by unfold Nat.dist; omega
  simp only [sub_mul, Finset.sum_sub_distrib, sum_factor_log_eq hs, sub_nonpos]
  exact (sum_factor_log_le P (a.dist b)).trans
    (Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hlt.le))

lemma local_depths {p a b : ℕ} {H : ℝ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hh : ht a b ≤ H) :
    (a+b).factorization p - min (a.factorization p) (b.factorization p) ≤ depth p H ∧
    (a.dist b).factorization p - min (a.factorization p) (b.factorization p) ≤ depth p H := by
  let g := a.gcd b
  let N := a/g * (b/g)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hx : 0 < a/g := Nat.div_gcd_pos_of_pos_left _ ha
  have hy : 0 < b/g := Nat.div_gcd_pos_of_pos_right _ hb
  have hlog : ht a b = Real.log (N : ℝ) := ht_eq_log_mul ha hb
  have hN : 2 ≤ N := by
    have h := ht_pos ha hb hab
    rw [hlog, Real.log_pos_iff (Nat.cast_nonneg N)] at h
    exact_mod_cast h
  have hsum : (a+b)/g ≤ N^2 := by
    rw [Nat.add_div_of_dvd_right (Nat.gcd_dvd_left a b)]
    calc
      _ ≤ N + N := add_le_add (Nat.le_mul_of_pos_right _ hy) (Nat.le_mul_of_pos_left _ hx)
      _ = 2 * N := (two_mul _).symm
      _ ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hN
  have bound (n : ℕ) (hn : 0 < n) (hgn : g ∣ n) (hle : n ≤ a+b) :
      n.factorization p - min (a.factorization p) (b.factorization p) ≤ depth p H := by
    have hfac : (n/g).factorization p = n.factorization p - min (a.factorization p) (b.factorization p) := by
      rw [Nat.factorization_div hgn, Finsupp.tsub_apply]
      dsimp only [g]
      rw [Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply]
    have hq : 0 < n/g := Nat.div_pos (Nat.le_of_dvd hn hgn) hg
    have hle' : n/g ≤ N^2 := (Nat.div_le_div_right hle).trans hsum
    rw [← hfac, depth]
    apply Nat.le_floor
    apply (le_div_iff₀ (Real.log_pos (by exact_mod_cast hp.one_lt))).2
    calc
      _ ≤ Real.log (n/g : ℕ) := by simpa using sum_factor_log_le {p} (n/g)
      _ ≤ Real.log (↑(N^2) : ℝ) := Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hle')
      _ = 2 * ht a b := by norm_num [hlog, Real.log_pow]
      _ ≤ 2 * H := mul_le_mul_of_nonneg_left hh (by norm_num)
  have hgd := gcd_dvd_gcd_sum_dist a b
  exact ⟨bound _ (by omega) (hgd.trans (Nat.gcd_dvd_left _ _)) le_rfl,
    bound _ (Nat.pos_of_ne_zero (fun h => hab (Nat.eq_of_dist_eq_zero h)))
      (hgd.trans (Nat.gcd_dvd_right _ _)) (by unfold Nat.dist; omega)⟩

end Erdos126
