import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
A finite decomposition into a short divisor sum and a signed sum over
factorizations with both factors large. All cutoffs are integers.
-/

namespace Erdos972

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The prime indicator, with integer values. -/
def primal (n : ℕ) : ℤ := if n.Prime then 1 else 0

/-- The short divisor sum up to but not including `r`. -/
def short (r n : ℕ) : ℤ := ∑ d ∈ n.divisors with d < r, μ d

/-- A signed contribution from a factorization `u * v`. -/
def cross (r u v : ℕ) : ℤ :=
  if r ≤ u ∧ r ≤ v ∧ u.minFac ≤ v.minFac ∧ u / u.minFac < r then μ u else 0

/-- The sum of the crossing terms for `n`. -/
def balanced (r n : ℕ) : ℤ :=
  ∑ z ∈ n.divisorsAntidiagonal, cross r z.1 z.2

private theorem pair_sum {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (r : ℕ) :
    (∑ u ∈ n.divisors with p ∣ u ∧ u / p < r, μ u) =
      -(∑ d ∈ n.divisors with ¬p ∣ d ∧ d < r, μ d) := by
  rw [← sum_neg_distrib, eq_comm]
  refine sum_bij_ne_zero (fun d _ _ => p * d) ?_ ?_ ?_ ?_
  · intro d hd' _
    obtain ⟨hm, hc, hl⟩ := mem_filter.mp hd'
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(hp.coprime_iff_not_dvd.mpr hc).mul_dvd_of_dvd_of_dvd hd
        (Nat.dvd_of_mem_divisors hm), Nat.ne_zero_of_mem_divisors hm⟩,
      dvd_mul_right _ _, by simpa [Nat.mul_div_cancel_left _ hp.pos] using hl⟩
  · intro d₁ _ _ d₂ _ _ heq
    exact Nat.eq_of_mul_eq_mul_left hp.pos heq
  · intro u hu hμ
    obtain ⟨hm, hpd, hr⟩ := mem_filter.mp hu
    obtain ⟨d, rfl⟩ := hpd
    have hc : ¬p ∣ d := by
      intro hv
      exact hp.ne_one (Nat.isUnit_iff.mp
        ((moebius_ne_zero_iff_squarefree.mp hμ) p (mul_dvd_mul_left p hv)))
    have he : μ (p * d) = -μ d := by
      rw [isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc),
        moebius_apply_prime hp, neg_one_mul]
    refine ⟨d, mem_filter.mpr ⟨?_, hc, ?_⟩, he ▸ hμ, rfl⟩
    · exact Nat.mem_divisors.mpr ⟨(dvd_mul_left d p).trans (Nat.dvd_of_mem_divisors hm),
        Nat.ne_zero_of_mem_divisors hm⟩
    · rwa [Nat.mul_div_cancel_left _ hp.pos] at hr
  · intro d hm _
    have hc := (mem_filter.mp hm).2.1
    rw [isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc),
      moebius_apply_prime hp, neg_one_mul]

private theorem pair_cancel {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (r : ℕ) :
    short r n + (∑ u ∈ n.divisors with r ≤ u ∧ p ∣ u ∧ u / p < r, μ u) = 0 := by
  calc
    _ = (∑ u ∈ n.divisors with p ∣ u ∧ u / p < r, μ u) +
        (∑ d ∈ n.divisors with ¬p ∣ d ∧ d < r, μ d) := by
      simp only [short, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      have := Nat.div_le_self d p
      by_cases h : d < r
      · simp [h, not_le.mpr h, this.trans_lt h]
        split <;> simp_all
      · simp [h, not_lt.mp h]
    _ = 0 := by rw [pair_sum hp hd, neg_add_cancel]

private theorem other_factor_large {n r u : ℕ} (hn : r ^ 3 ≤ n)
    (hnc : ¬n.Prime) (hu : u ∈ n.divisors) (hpu : n.minFac ∣ u)
    (hsmall : u / n.minFac < r) : r ≤ n / u := by
  have hu0 := Nat.pos_of_mem_divisors hu
  have hn0 := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hu)
  have hud := Nat.dvd_of_mem_divisors hu
  rcases le_or_gt r n.minFac with h | h
  · have hne : u ≠ n := by
      rintro rfl
      exact hsmall.not_ge (h.trans (Nat.minFac_le_div hn0 hnc))
    have hlt : u < n := lt_of_le_of_ne (Nat.le_of_dvd hn0 hud) hne
    have hgt : 1 < n / u := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le u)
      rw [one_mul, Nat.div_mul_cancel hud]
      exact hlt
    exact h.trans (Nat.minFac_le_of_dvd hgt (Nat.div_dvd_of_dvd hud))
  · apply (Nat.le_div_iff_mul_le hu0).2
    have h2 : u ≤ r * r := by
      simpa only [Nat.div_mul_cancel hpu] using Nat.mul_le_mul hsmall.le h.le
    calc
      _ ≤ r * (r * r) := Nat.mul_le_mul_left r h2
      _ = r ^ 3 := by simp [pow_succ, Nat.mul_assoc]
      _ ≤ n := hn

private theorem cross_iff {n r u : ℕ} (hr : 2 ≤ r) (hn : r ^ 3 ≤ n)
    (hnc : ¬n.Prime) (hu : u ∈ n.divisors) :
    (r ≤ u ∧ r ≤ n / u ∧ u.minFac ≤ (n / u).minFac ∧ u / u.minFac < r) ↔
      r ≤ u ∧ n.minFac ∣ u ∧ u / n.minFac < r := by
  have h1 : 2 ≤ n := by
    have hr3 := Nat.pow_le_pow_left hr 3
    omega
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hu' := Nat.dvd_of_mem_divisors hu
  have hprod : u * (n / u) = n := Nat.mul_div_cancel' hu'
  have hmin (hl : r ≤ u) : n.minFac ≤ u.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show u ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd u).trans hu')
  constructor
  · rintro ⟨hl, _, hm, hs⟩
    have hdiv : n.minFac ∣ u * (n / u) := hprod.symm ▸ (Nat.minFac_dvd n)
    have he : u.minFac = n.minFac := by
      apply le_antisymm _ (hmin hl)
      rcases hp.dvd_mul.mp hdiv with h | h
      · exact Nat.minFac_le_of_dvd hp.two_le h
      · exact hm.trans (Nat.minFac_le_of_dvd hp.two_le h)
    rw [← he]
    exact ⟨hl, Nat.minFac_dvd _, hs⟩
  · rintro ⟨hl, hm, hs⟩
    have hv := other_factor_large hn hnc hu hm hs
    have he := le_antisymm (Nat.minFac_le_of_dvd hp.two_le hm) (hmin hl)
    rw [he]
    exact ⟨hl, hv, Nat.minFac_le_of_dvd
      (Nat.minFac_prime (show n / u ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd hu')), hs⟩

/-- At a cutoff with `r³ ≤ n`, the residual of the short divisor sum
is exactly a signed sum over products `n = u * v` with `u,v ≥ r`. -/
theorem primal_eq_short_add_balanced {n r : ℕ} (hr : 2 ≤ r) (hn : r ^ 3 ≤ n) :
    primal n = short r n + balanced r n := by
  have hrn : r ≤ n := (Nat.le_self_pow (by decide : 3 ≠ 0) r).trans hn
  have hone : 1 < r := hr
  rw [primal, balanced, Nat.sum_divisorsAntidiagonal]
  split
  next hp =>
    rw [short, hp.divisors]
    simp [sum_filter, cross, hone, hrn, hrn.not_gt, hp.ne_one.symm, hone.not_ge,
      Nat.div_self hp.pos]
  next hnc =>
    rw [eq_comm]
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    convert pair_cancel hp (Nat.minFac_dvd n) r using 2
    rw [sum_filter]
    refine sum_congr rfl fun d hd => ?_
    simp only [cross, cross_iff hr hn hnc hd]

/-- Sum over a finite set of argument pairs `(n, f n)`. -/
def correlation (S : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ → ℤ) : ℤ :=
  ∑ n ∈ S, a n * b (f n)

/-- The only term not containing a short divisor sum has both arguments
factored. The cutoffs on the two sides need not be the same. -/
theorem prime_correlation {S : Finset ℕ} {f : ℕ → ℕ} {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hS : ∀ n ∈ S, r ^ 3 ≤ n ∧ s ^ 3 ≤ f n) :
    correlation S f primal primal =
      correlation S f (balanced r) (balanced s) + correlation S f (short r) primal +
      correlation S f primal (short s) - correlation S f (short r) (short s) := by
  simp only [correlation, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hu, hv⟩ := hS n hn
  rw [primal_eq_short_add_balanced hr hu, primal_eq_short_add_balanced hs hv]
  simp only [add_mul, mul_add]
  omega

theorem exists_pair_of_estimate {S : Finset ℕ} {f : ℕ → ℕ} {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hS : ∀ n ∈ S, r ^ 3 ≤ n ∧ s ^ 3 ≤ f n)
    (h : |correlation S f (short r) primal| + |correlation S f primal (short s)| +
      |correlation S f (short r) (short s)| < correlation S f (balanced r) (balanced s)) :
    ∃ n ∈ S, n.Prime ∧ (f n).Prime := by
  by_contra! hnone
  have hz : correlation S f primal primal = 0 := by
    refine sum_eq_zero fun n hn => ?_
    by_cases hp : n.Prime
    · simp [primal, hp, hnone n hn hp]
    · simp [primal, hp]
  rw [prime_correlation hr hs hS] at hz
  have ha := neg_le_abs (correlation S f (short r) primal)
  have hb := neg_le_abs (correlation S f primal (short s))
  have hc := le_abs_self (correlation S f (short r) (short s))
  omega

/-- An exact sufficient condition for infinitely many prime pairs. -/
theorem infinite_of_estimates {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n)
    (h : ∀ b : ℕ, ∃ r : ℕ, 2 ≤ r ∧ ∃ S : Finset ℕ,
      (∀ n ∈ S, b < n ∧ r ^ 3 ≤ n) ∧
      |correlation S f (short r) primal| + |correlation S f primal (short r)| +
      |correlation S f (short r) (short r)| < correlation S f (balanced r) (balanced r)) :
    {n | n.Prime ∧ (f n).Prime}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro b
  obtain ⟨r, hr, S, hS, he⟩ := h b
  obtain ⟨n, hn, hp⟩ := exists_pair_of_estimate hr hr (fun i hi =>
    ⟨(hS i hi).2, (hS i hi).2.trans (hf i)⟩) he
  exact ⟨n, hp, (hS n hn).1⟩

end Erdos972
