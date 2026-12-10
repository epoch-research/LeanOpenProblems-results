import FormalConjecturesUtil

namespace Erdos126Aux

open Finset

lemma log_eq_factorization_sum {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : n.primeFactors ⊆ S) :
    Real.log n = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log p := by
  calc
    Real.log n = Real.log (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) := by
      congr 1
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
    _ = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
      rw [Real.log_prod]
      · simp only [Real.log_pow]
      · intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ = _ := Finset.sum_subset hS (by
      intro p _ hp
      have h : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [h])

lemma gcd_sum_dist_dvd_twice (a b : ℕ) :
    (a+b).gcd (Nat.dist a b) ∣ 2 * a.gcd b := by
  let d := (a+b).gcd (Nat.dist a b)
  have hx : d ∣ a+b := Nat.gcd_dvd_left _ _
  have hy : d ∣ Nat.dist a b := Nat.gcd_dvd_right _ _
  have hsub := Nat.dvd_sub hx hy
  have hadd := dvd_add hx hy
  rw [← Nat.gcd_mul_left]
  change d ∣ _
  apply Nat.dvd_gcd
  · rcases le_total a b with h | h
    · simpa only [show a+b-Nat.dist a b = 2*a by simp [Nat.dist]; omega] using hsub
    · simpa only [show a+b+Nat.dist a b = 2*a by simp [Nat.dist]; omega] using hadd
  · rcases le_total a b with h | h
    · simpa only [show a+b+Nat.dist a b = 2*b by simp [Nat.dist]; omega] using hadd
    · simpa only [show a+b-Nat.dist a b = 2*b by simp [Nat.dist]; omega] using hsub

lemma max_div_gcd_height_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (max a b / a.gcd b : ℕ) / 2 ≤
      Real.log ((a+b) / (a+b).gcd (Nat.dist a b) : ℕ) := by
  let g := a.gcd b
  let d := (a+b).gcd (Nat.dist a b)
  let m := max a b / g
  let c := (a+b)/d
  have hG : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hD : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdvd : d ∣ a+b := Nat.gcd_dvd_left _ _
  have hgdva : g ∣ a := Nat.gcd_dvd_left _ _
  have hgdvb : g ∣ b := Nat.gcd_dvd_right _ _
  have hgdvM : g ∣ max a b := by cases le_total a b with
    | inl h => simpa [max_eq_right h] using hgdvb
    | inr h => simpa [max_eq_left h] using hgdva
  have hD' : d ≤ 2*g := Nat.le_of_dvd (by omega) (gcd_sum_dist_dvd_twice a b)
  have hM : m*g=max a b := Nat.div_mul_cancel hgdvM
  have hC : c*d=a+b := Nat.div_mul_cancel hdvd
  have hga := Nat.le_of_dvd ha hgdva
  have hgb := Nat.le_of_dvd hb hgdvb
  have hmc : (m+1)*g ≤ (2*c)*g := by
    calc
      (m+1)*g = max a b + g := by rw [Nat.add_mul, hM, one_mul]
      _ ≤ a+b := by omega
      _ = c*d := hC.symm
      _ ≤ c*(2*g) := Nat.mul_le_mul_left _ hD'
      _ = (2*c)*g := by ring
  have hmle := Nat.le_of_mul_le_mul_right hmc hG
  have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hgdvM) hG
  have hmle' : (m : ℝ) + 1 ≤ 2 * c := by exact_mod_cast hmle
  have hsquare : (m : ℝ) ≤ (c : ℝ)^2 := by nlinarith [sq_nonneg ((c : ℝ)-1)]
  change Real.log (m : ℝ) / 2 ≤ Real.log (c : ℝ)
  have hlog := Real.log_le_log (by exact_mod_cast hmpos) hsquare
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

lemma log_div_gcd_eq_positive_places {x y : ℕ} {S : Finset ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hS : x.primeFactors ⊆ S) :
    Real.log (x / x.gcd y : ℕ) =
      ∑ p ∈ S, max 0 (((x.factorization p : ℝ) - (y.factorization p : ℝ)) * Real.log p) := by
  let z := x / x.gcd y
  have hdvd := Nat.gcd_dvd_left x y
  have hz : z ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hdvd)
                                    (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx))).ne'
  have hzS : z.primeFactors ⊆ S := (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) hx).trans hS
  rw [log_eq_factorization_sum hz hzS]
  apply Finset.sum_congr rfl
  intro p hp
  change ((x / x.gcd y).factorization p : ℝ) * Real.log p = _
  rw [Nat.factorization_div hdvd, Nat.factorization_gcd hx hy, Finsupp.tsub_apply, Finsupp.inf_apply]
  change ((x.factorization p - min (x.factorization p) (y.factorization p) : ℕ) : ℝ)*_ = _
  rcases le_total (x.factorization p) (y.factorization p) with h | h
  · rw [min_eq_left h, Nat.sub_self, Nat.cast_zero, zero_mul, max_eq_left]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) (Real.log_natCast_nonneg _)
  · rw [min_eq_right h, Nat.cast_sub h, max_eq_right]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (Real.log_natCast_nonneg _)

theorem far_has_positive_place_sum {a b : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hS : (a+b).primeFactors ⊆ S) :
    Real.log (max a b / a.gcd b : ℕ) / 2 ≤
      ∑ p ∈ S, max 0 ((((a+b).factorization p : ℝ) - ((Nat.dist a b).factorization p : ℝ)) * Real.log p) := by
  calc
    _ ≤ Real.log ((a+b) / (a+b).gcd (Nat.dist a b) : ℕ) := max_div_gcd_height_le ha hb
    _ = _ := log_div_gcd_eq_positive_places (by omega) (Nat.dist_pos_of_ne hne).ne' hS

end Erdos126Aux
