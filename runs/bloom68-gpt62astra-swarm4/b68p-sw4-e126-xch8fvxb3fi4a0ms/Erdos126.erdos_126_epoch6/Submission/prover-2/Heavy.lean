import Submission.Kernel

/-!
# Heavy primes for sums

A sum far from its gcd has a large valuation excess over `2*x` at some prime.
Two elements heavy at the same prime and center have a correspondingly large
signed valuation kernel.
-/

open Finset

namespace E126Core

noncomputable section

/-- The prime `p` accounts for at least `H / (4*s)` of excess over the center. -/
def heavy (H : ℝ) (s p c y : ℕ) : Prop :=
  H / (4 * (s : ℝ)) ≤ (((c + y).factorization p : ℝ) - ((2 * c).factorization p : ℝ)) * Real.log p

/-- The full logarithm is recovered when the sum includes every prime factor. -/
theorem sum_factor_log_eq (S : Finset ℕ) (m : ℕ) (hs : m.primeFactors ⊆ S) :
    ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization]
  symm
  exact Finsupp.sum_of_support_subset _ hs _ (by simp)

/-- Summing over only some factors cannot exceed the logarithm. -/
theorem sum_factor_log_le (S : Finset ℕ) (m : ℕ) :
    ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p ≤ Real.log m := by
  rw [← sum_factor_log_eq (S ∪ m.primeFactors) m subset_union_right]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun p _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

private lemma gcd_sum_double_dvd (x y : ℕ) : (x + y).gcd (2 * x) ∣ 2 * x.gcd y := by
  have hd : (x + y).gcd (2 * x) ∣ (2 * x).gcd (2 * (y + x)) := by
    apply Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
    rw [add_comm y x]
    exact (Nat.gcd_dvd_left _ _).trans (Nat.dvd_mul_left _ _)
  simpa only [Nat.gcd_mul_left, Nat.gcd_add_self_right] using hd

/-- A far sum admits a heavy prime in any finite set containing all its prime factors. -/
theorem heavy_exists (S : Finset ℕ) (x y : ℕ) (H : ℝ) (hH : 4 * Real.log 2 ≤ H)
    (hx : x ≠ 0) (hy : y ≠ 0) (hsum : (x + y).primeFactors ⊆ S)
    (hfar : H / 2 ≤ Real.log (x + y : ℕ) - Real.log (x.gcd y : ℕ)) :
    ∃ p ∈ S, heavy H S.card p x y := by
  let d := (x + y).gcd (2 * x)
  have hxy : x + y ≠ 0 := by omega
  have h2x : 2 * x ≠ 0 := by omega
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgpos : 0 < x.gcd y := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdle : d ≤ 2 * x.gcd y := Nat.le_of_dvd (by omega) (gcd_sum_double_dvd x y)
  have hlogd : Real.log d ≤ Real.log 2 + Real.log (x.gcd y : ℕ) := calc
    Real.log d ≤ Real.log (2 * x.gcd y : ℕ) :=
      Real.log_le_log (by exact_mod_cast hdpos) (by exact_mod_cast hdle)
    _ = _ := by push_cast; rw [Real.log_mul (by norm_num) (by positivity)]
  have hdS : d.primeFactors ⊆ S := (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) hxy).trans hsum
  -- Subtracting the log of `d` takes the positive part of the excess at each prime.
  have hlower : H / 4 ≤ ∑ p ∈ S,
      (((x + y).factorization p : ℝ) - (d.factorization p : ℝ)) * Real.log p := calc
    H / 4 ≤ Real.log (x + y : ℕ) - Real.log d := by linarith
    _ = _ := by
      rw [← sum_factor_log_eq S _ hsum, ← sum_factor_log_eq S _ hdS, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ ↦ (sub_mul _ _ _).symm
  have hs : S.Nonempty := Finset.Nonempty.mono hsum (Nat.nonempty_primeFactors.mpr (by omega))
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hs
  let t := H / (4 * (S.card : ℝ))
  have ht : 0 < t := div_pos (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) (by positivity)
  by_contra hno
  have hupper : (∑ p ∈ S, (((x + y).factorization p : ℝ) - (d.factorization p : ℝ)) * Real.log p) <
      ∑ _p ∈ S, t := by
    apply sum_lt_sum_of_nonempty hs
    intro p hp
    have hdv : d.factorization p = min ((x + y).factorization p) ((2 * x).factorization p) := by
      rw [Nat.factorization_gcd hxy h2x, Finsupp.inf_apply]
    rcases le_total ((x + y).factorization p) ((2 * x).factorization p) with hv | hv
    · simpa only [hdv, min_eq_left hv, sub_self, zero_mul] using ht
    · rw [hdv, min_eq_right hv]
      exact lt_of_not_ge fun hh ↦ hno ⟨p, hp, hh⟩
  have hconst : (∑ _p ∈ S, t) = H / 4 := by
    rw [sum_const, nsmul_eq_mul]
    dsimp [t]
    field_simp [hcard.ne']
  exact (not_lt_of_ge hlower) (hupper.trans_eq hconst)

/-- Two distinct heavy elements for the same prime and center have large kernel. -/
theorem heavy_co_class (S : Finset ℕ) (p c a b : ℕ) (H : ℝ) (hH : 0 < H)
    (hs : 0 < S.card) (hp : p.Prime) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hne : a ≠ b)
    (h1 : heavy H S.card p c a) (h2 : heavy H S.card p c b) :
    H / (4 * (S.card : ℝ)) ≤ K p a b * Real.log p := by
  let u := (2 * c).factorization p
  let k := min ((c + a).factorization p) ((c + b).factorization p)
  have hk : H / (4 * (S.card : ℝ)) ≤ ((k : ℝ) - u) * Real.log p := by
    rcases min_choice ((c + a).factorization p) ((c + b).factorization p) with h | h
    · simpa only [k, h, u, heavy] using h1
    · simpa only [k, h, u, heavy] using h2
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hpos : 0 < H / (4 * (S.card : ℝ)) := by positivity
  have huk : u < k := by
    exact_mod_cast sub_pos.mp (pos_of_mul_pos_left (hpos.trans_le hk) hlog.le)
  have hca : p ^ k ∣ c + a :=
    (hp.pow_dvd_iff_le_factorization (by omega : c + a ≠ 0)).2 (min_le_left _ _)
  have hcb : p ^ k ∣ c + b :=
    (hp.pow_dvd_iff_le_factorization (by omega : c + b ≠ 0)).2 (min_le_right _ _)
  have hdist : k ≤ (Nat.dist a b).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (mt Nat.eq_of_dist_eq_zero hne)).1
    rw [← Nat.dist_add_add_left c a b, Nat.dist]
    exact Nat.dvd_add (Nat.dvd_sub hca hcb) (Nat.dvd_sub hcb hca)
  -- The two sums add up to `2*c + (a+b)`, divisible by every `p^j` for `j ≤ k`.
  have hdiv (j : ℕ) (hj : j ≤ k) : p ^ j ∣ 2 * c + (a + b) := by
    rw [show 2 * c + (a + b) = (c + a) + (c + b) by omega]
    exact (pow_dvd_pow p hj).trans (Nat.dvd_add hca hcb)
  have h2c : 2 * c ≠ 0 := by omega
  have hab : a + b ≠ 0 := by omega
  have hvab : (a + b).factorization p = u := by
    apply le_antisymm
    · by_contra! h
      have hdab : p ^ (u + 1) ∣ a + b := (hp.pow_dvd_iff_le_factorization hab).2 h
      have hd2c := (Nat.dvd_add_iff_left hdab).2 (hdiv (u + 1) huk)
      have : u + 1 ≤ u := (hp.pow_dvd_iff_le_factorization h2c).1 hd2c
      omega
    · apply (hp.pow_dvd_iff_le_factorization hab).1
      have hd2c : p ^ u ∣ 2 * c := (hp.pow_dvd_iff_le_factorization h2c).2 (le_refl u)
      exact (Nat.dvd_add_iff_right hd2c).2 (hdiv u huk.le)
  rw [K, hvab]
  exact hk.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hdist) _) hlog.le)

end
end E126Core
