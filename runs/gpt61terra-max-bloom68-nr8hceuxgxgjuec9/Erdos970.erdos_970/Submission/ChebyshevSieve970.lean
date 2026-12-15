import Submission.GeneralSieve970
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chebyshev-based subexponential bounds for the Jacobsthal function

The reciprocal mass of primes above a cutoff is bounded using Abel summation
and Mathlib's Chebyshev prime-counting estimate. Combining this with the
checked partial sieve gives uniform bounds for all exponents above
`exp (-1 / log 4)`. These results are independent of the conjectural targets.
-/

open Finset Filter MeasureTheory
open scoped BigOperators
open Erdos970 Erdos970Audit Erdos970Kanold Erdos970Subexp Erdos970GeneralSieve

namespace Erdos970ChebyshevSieve

noncomputable def primeIndicator (p : ℕ) : ℝ := if p.Prime then 1 else 0

lemma sum_indicator (n : ℕ) :
    ∑ p ∈ Icc 0 n, primeIndicator p = (n.primeCounting : ℝ) := by
  classical
  simp only [primeIndicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Nat.primesLE_eq_filter_Icc_zero, Nat.primesLE_card_eq_primeCounting]

-- The exact Abel summation identity, between two positive natural cutoffs.
lemma prime_reciprocal_abel (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹) =
      (b.primeCounting : ℝ) / b - (a.primeCounting : ℝ) / a +
        ∫ t in (a : ℝ)..b, (t ^ 2)⁻¹ * ((Nat.primeCounting ⌊t⌋₊ : ℕ) : ℝ) := by
  classical
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hdiff : ∀ t ∈ Set.Icc (a : ℝ) b, DifferentiableAt ℝ (fun x : ℝ ↦ x⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    fun_prop
  have hint : IntegrableOn (deriv (fun x : ℝ ↦ x⁻¹)) (Set.Icc (a : ℝ) b) := by
    simp only [deriv_inv']
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    fun_prop
  have h := sum_mul_eq_sub_sub_integral_mul' primeIndicator hab hdiff hint
  simp only [deriv_inv', sum_indicator] at h
  rw [← intervalIntegral.integral_of_le habR] at h
  rw [show (fun t : ℝ ↦ -(t ^ 2)⁻¹ * (↑(Nat.primeCounting ⌊t⌋₊) : ℝ)) =
      fun t : ℝ ↦ -((t ^ 2)⁻¹ * (↑(Nat.primeCounting ⌊t⌋₊) : ℝ)) by ext t; ring,
    intervalIntegral.integral_neg] at h
  have hsum : (∑ p ∈ Ioc a b, (p : ℝ)⁻¹ * primeIndicator p) =
      ∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹ := by
    simp [primeIndicator, ← Finset.sum_filter]
  rw [hsum] at h
  convert h using 1; ring

/-- The prime-counting estimate implies an interval reciprocal estimate. -/
theorem prime_reciprocal_bound (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (C : ℝ) (_hC : 0 ≤ C)
    (hcount : ∀ t ∈ Set.Icc (a : ℝ) b,
      (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ C * t / Real.log t) :
    (∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹) ≤
      C / Real.log b + C * (Real.log (Real.log b) - Real.log (Real.log a)) := by
  have haR : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hderiv : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Icc (a : ℝ) b) := by
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    fun_prop
  have hi : IntervalIntegrable (fun t : ℝ ↦ (t ^ 2)⁻¹ *
      (Nat.primeCounting ⌊t⌋₊ : ℝ)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le habR]
    have hh := integrableOn_mul_sum_Icc primeIndicator (m := 0)
      (show (0 : ℝ) ≤ a by positivity) hderiv
    simpa only [sum_indicator] using hh
  have hj : IntervalIntegrable (fun t : ℝ ↦ C * (t⁻¹ / Real.log t)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le habR]
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : 1 < t := by linarith [ht.1]
    have htlog : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
    fun_prop
  have hint : (∫ t in (a : ℝ)..b, (t ^ 2)⁻¹ * (Nat.primeCounting ⌊t⌋₊ : ℝ)) ≤
      ∫ t in (a : ℝ)..b, C * (t⁻¹ / Real.log t) := by
    apply intervalIntegral.integral_mono_on habR hi hj
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 1 < t := by linarith [ht.1]
    have htlog : 0 < Real.log t := Real.log_pos ht1
    calc
      (t ^ 2)⁻¹ * (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤
          (t ^ 2)⁻¹ * (C * t / Real.log t) :=
        mul_le_mul_of_nonneg_left (hcount t ht) (by positivity)
      _ = C * (t⁻¹ / Real.log t) := by
        field_simp
  rw [intervalIntegral.integral_const_mul, integral_inv_div_log haR hbR] at hint
  have hendpoint := hcount b ⟨habR, le_rfl⟩
  simp only [Nat.floor_natCast] at hendpoint
  have hbpos : (0 : ℝ) < b := by linarith
  have hlogpos : 0 < Real.log b := Real.log_pos hbR
  have hpoint : (b.primeCounting : ℝ) / b ≤ C / Real.log b := by
    apply (div_le_iff₀ hbpos).mpr
    calc
      (b.primeCounting : ℝ) ≤ C * b / Real.log b := hendpoint
      _ = (C / Real.log b) * b := by ring
  have hnonneg : 0 ≤ (a.primeCounting : ℝ) / a := by positivity
  have heq := prime_reciprocal_abel a b ha hab
  linarith

/-- Prime-reciprocal mass, with a simple cardinality bound for primes above `b`. -/
theorem arbitrary_tail_cheb (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (k a b : ℕ)
    (hcard : R.card ≤ k) (ha : 2 ≤ a) (hab : a ≤ b)
    (hlarge : ∀ p ∈ R, a < p) (C : ℝ) (hC : 0 ≤ C)
    (hcount : ∀ t ∈ Set.Icc (a : ℝ) b,
      (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ C * t / Real.log t) :
    (∑ p ∈ R, (p : ℝ)⁻¹) ≤
      C / Real.log b + C * (Real.log (Real.log b) - Real.log (Real.log a)) +
        (k : ℝ) / b := by
  classical
  let S := R.filter (fun p ↦ p ≤ b)
  let T := R.filter (fun p ↦ ¬ p ≤ b)
  have hsub : S ⊆ (Ioc a b).filter Nat.Prime := by
    intro p hp
    have hpR := (Finset.mem_filter.mp hp).1
    have hpb := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlarge p hpR, hpb⟩, hR p hpR⟩
  have hS : (∑ p ∈ S, (p : ℝ)⁻¹) ≤
      ∑ p ∈ (Ioc a b).filter Nat.Prime, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro p hp hnot; positivity)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hpoint (p : ℕ) (hp : p ∈ T) : (p : ℝ)⁻¹ ≤ (b : ℝ)⁻¹ := by
    have hpR : p ∈ R := (Finset.mem_filter.mp hp).1
    have hpb := (Finset.mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hR p hpR).pos
    have hpge : (b : ℝ) ≤ p := by exact_mod_cast (show b ≤ p by omega)
    exact (inv_le_inv₀ hp0 hbpos).mpr hpge
  have hTsum := Finset.sum_le_card_nsmul T (fun p : ℕ ↦ (p : ℝ)⁻¹) (b : ℝ)⁻¹ hpoint
  simp only [nsmul_eq_mul] at hTsum
  have hTcard : (T.card : ℝ) ≤ k := by
    exact_mod_cast ((Finset.card_filter_le R _).trans hcard)
  have hT : (∑ p ∈ T, (p : ℝ)⁻¹) ≤ (k : ℝ) / b := by
    calc
      _ ≤ (T.card : ℝ) * (b : ℝ)⁻¹ := hTsum
      _ ≤ (k : ℝ) * (b : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hTcard (by positivity)
      _ = _ := (div_eq_mul_inv _ _).symm
  have hdecomp := Finset.sum_filter_add_sum_filter_not R (fun p ↦ p ≤ b)
    (fun p : ℕ ↦ (p : ℝ)⁻¹)
  change (∑ p ∈ S, (p : ℝ)⁻¹) + (∑ p ∈ T, (p : ℝ)⁻¹) = _ at hdecomp
  have hmedium := prime_reciprocal_bound a b ha hab C hC hcount
  linarith

set_option maxHeartbeats 2000000 in
/-- Chebyshev's upper estimate gives a fixed reciprocal gap at a much smaller
cutoff than the elementary binomial estimate. -/
theorem cheb_eventual_gap (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcrit : Real.log 4 * Real.log (1 / α) < 1) :
    ∃ B M : ℕ, 0 < B ∧ 2 ≤ M ∧ ∀ k : ℕ, M ≤ Nat.log 2 k →
      ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime) → R.card ≤ k →
        (∀ p ∈ R, cutoffReal α k < p) →
          (1 : ℚ) ≤ (B : ℚ) * (1 - ∑ p ∈ R, (p : ℚ)⁻¹) := by
  let L : ℝ := Real.log 4
  let u : ℝ := Real.log (1 / α)
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hu0 : 0 ≤ u := by
    dsimp [u]
    apply Real.log_nonneg
    exact (le_div_iff₀ hα).mpr (by linarith)
  have hLu : L * u < 1 := hcrit
  let δ : ℝ := 1 - L * u
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let ε : ℝ := δ / (2 * (u + 1))
  have hε : 0 < ε := div_pos hδ (by linarith)
  have hεeq : ε * (u + 1) = δ / 2 := by
    dsimp [ε]
    field_simp
  let C : ℝ := L + ε
  have hC : 0 < C := by dsimp [C]; linarith
  have hCu : C * u < 1 := by
    dsimp [C, δ] at *
    nlinarith
  have hCheb : ∀ᶠ t : ℝ in atTop,
      (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ C * t / Real.log t := by
    simpa [C, L] using Chebyshev.eventually_primeCounting_le hε
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hCheb
  obtain ⟨N0, hN0⟩ := exists_nat_gt X
  have hinvpos : (0 : ℝ) < 1 / α := one_div_pos.mpr hα
  have hinvexp : 1 / α < Real.exp (1 / C) := by
    apply (Real.log_lt_iff_lt_exp hinvpos).mp
    apply (lt_div_iff₀ hC).mpr
    simpa [u, mul_comm] using hCu
  let r : ℝ := (1 / α + Real.exp (1 / C)) / 2
  have hrlo : 1 / α < r := by dsimp [r]; linarith
  have hrhi : r < Real.exp (1 / C) := by dsimp [r]; linarith
  have hrpos : 0 < r := lt_trans hinvpos hrlo
  have hCr : C * Real.log r < 1 := by
    have h := (Real.log_lt_iff_lt_exp hrpos).mpr hrhi
    have hh := (lt_div_iff₀ hC).mp h
    nlinarith
  let η : ℝ := 1 - C * Real.log r
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨B, hB⟩ := exists_nat_gt (3 / η)
  have hBposR : (0 : ℝ) < B := lt_trans (div_pos (by norm_num) hη) hB
  have hBpos : 0 < B := by exact_mod_cast hBposR
  have hgap : (3 : ℝ) / B < η := by
    have hB' : (3 : ℝ) < B * η := (div_lt_iff₀ hη).mp hB
    exact (div_lt_iff₀ hBposR).mpr (by nlinarith)
  let z : ℝ := r * α - 1
  have hz : 0 < z := by
    have h := (div_lt_iff₀ hα).mp hrlo
    dsimp [z]
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M1, hM1⟩ := exists_nat_gt (((B : ℝ) + 1 + r) / z)
  obtain ⟨M2, hM2⟩ := exists_nat_gt (((N0 : ℝ) + 2) / α)
  obtain ⟨M3, hM3⟩ := exists_nat_gt (((B : ℝ) * C) / Real.log 2)
  let M := max 2 (max M1 (max M2 M3))
  have hM : 2 ≤ M := le_max_left _ _
  refine ⟨B, M, hBpos, hM, ?_⟩
  intro k hk R hR hcard hlo
  let n := Nat.log 2 k
  let m := ⌊α * (n : ℝ)⌋₊
  let N := n + B + 1
  let a : ℕ := 2 ^ m
  let b : ℕ := 2 ^ N
  have hM1n : M1 ≤ n := by dsimp [M, n] at *; omega
  have hM2n : M2 ≤ n := by dsimp [M, n] at *; omega
  have hM3n : M3 ≤ n := by dsimp [M, n] at *; omega
  have hn1 : (M1 : ℝ) ≤ n := by exact_mod_cast hM1n
  have hn2 : (M2 : ℝ) ≤ n := by exact_mod_cast hM2n
  have hn3 : (M3 : ℝ) ≤ n := by exact_mod_cast hM3n
  have hlarge : (B : ℝ) + 1 + r < z * n := by
    have h := (div_lt_iff₀ hz).mp hM1
    have hh := mul_le_mul_of_nonneg_left hn1 (le_of_lt hz)
    linarith
  have hfloorlarge : (N0 : ℝ) + 2 < α * n := by
    have h := (div_lt_iff₀ hα).mp hM2
    have hh := mul_le_mul_of_nonneg_left hn2 (le_of_lt hα)
    linarith
  have hendpoint : (B : ℝ) * C < Real.log 2 * n := by
    have h := (div_lt_iff₀ hlog2).mp hM3
    have hh := mul_le_mul_of_nonneg_left hn3 (le_of_lt hlog2)
    linarith
  have hm : N0 + 2 ≤ m := by
    apply (Nat.le_floor_iff (show 0 ≤ α * (n : ℝ) by positivity)).mpr
    push_cast
    linarith
  have hmpos : 0 < m := by omega
  have hmle : m ≤ n := by
    have hfloor : (m : ℝ) ≤ α * n := Nat.floor_le (by positivity)
    have hh := mul_le_mul_of_nonneg_right hα1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hmR : (m : ℝ) ≤ n := by nlinarith
    exact_mod_cast hmR
  have hmN : m ≤ N := by dsimp [N]; omega
  have ha : 2 ≤ a := by
    dsimp [a]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m by omega)
    simpa using this
  have hab : a ≤ b := by exact Nat.pow_le_pow_right (by decide) hmN
  have haX : X ≤ (a : ℝ) := by
    have hN0m : N0 ≤ m := by omega
    have hma : m ≤ a := by
      dsimp [a]
      exact Nat.lt_two_pow_self.le
    have hN0a : (N0 : ℝ) ≤ a := by exact_mod_cast hN0m.trans hma
    linarith
  have hcount : ∀ t ∈ Set.Icc (a : ℝ) b,
      (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ C * t / Real.log t := by
    intro t ht
    exact hX t (le_trans haX ht.1)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hNR : (0 : ℝ) < N := by
    have : 0 < N := by dsimp [N]; omega
    exact_mod_cast this
  have hfloor : α * n < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hscaled := mul_le_mul_of_nonneg_left hfloor.le hrpos.le
  have hNle : (N : ℝ) ≤ r * m := by
    have hNCast : (N : ℝ) = (n : ℝ) + B + 1 := by simp [N]
    rw [hNCast]
    dsimp [z] at hlarge
    nlinarith
  have hratio : (N : ℝ) / m ≤ r := (div_le_iff₀ hmR).mpr hNle
  have haR : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hlogA : Real.log (a : ℝ) = (m : ℝ) * Real.log 2 := by
    dsimp [a]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogB : Real.log (b : ℝ) = (N : ℝ) * Real.log 2 := by
    dsimp [b]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogratio : Real.log (Real.log b) - Real.log (Real.log a) ≤ Real.log r := by
    rw [← Real.log_div (ne_of_gt (Real.log_pos hbR)) (ne_of_gt (Real.log_pos haR))]
    have hEq : Real.log (b : ℝ) / Real.log a = (N : ℝ) / m := by
      rw [hlogA, hlogB]
      field_simp
    rw [hEq]
    exact Real.log_le_log (div_pos hNR hmR) hratio
  have hBlogb : (B : ℝ) * C ≤ Real.log b := by
    rw [hlogB]
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by dsimp [N]; omega)
    have hh := mul_le_mul_of_nonneg_right hnN hlog2.le
    calc
      (B : ℝ) * C ≤ Real.log 2 * n := hendpoint.le
      _ = (n : ℝ) * Real.log 2 := by ring
      _ ≤ (N : ℝ) * Real.log 2 := hh
  have hCdiv : C / Real.log b ≤ 1 / (B : ℝ) := by
    apply (div_le_div_iff₀ (Real.log_pos hbR) hBposR).mpr
    simpa only [one_mul, mul_comm] using hBlogb
  have hkpow : k ≤ 2 ^ (n + 1) := by
    simpa [n] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have hpowEq : b = 2 ^ B * 2 ^ (n + 1) := by
    dsimp [b, N]
    rw [show n + B + 1 = (n + 1) + B by omega, pow_add]
    ring
  have hlargeNat : B * k ≤ b := by
    calc
      B * k ≤ 2 ^ B * k := Nat.mul_le_mul_right k Nat.lt_two_pow_self.le
      _ ≤ 2 ^ B * 2 ^ (n + 1) := Nat.mul_le_mul_left _ hkpow
      _ = b := hpowEq.symm
  have hlargeR : (B : ℝ) * k ≤ b := by exact_mod_cast hlargeNat
  have hbpos : (0 : ℝ) < b := by linarith
  have hbig : (k : ℝ) / b ≤ 1 / (B : ℝ) := by
    apply (div_le_div_iff₀ hbpos hBposR).mpr
    nlinarith
  have htail := arbitrary_tail_cheb R hR k a b hcard ha hab
    (by simpa [a, m, n, cutoffReal] using hlo) C hC.le hcount
  have hlogbound := mul_le_mul_of_nonneg_left hlogratio hC.le
  have hq : ((∑ p ∈ R, (p : ℚ)⁻¹ : ℚ) : ℝ) = ∑ p ∈ R, (p : ℝ)⁻¹ := by
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hrec : (1 : ℝ) / B ≤ 1 - ((∑ p ∈ R, (p : ℚ)⁻¹ : ℚ) : ℝ) := by
    rw [hq]
    dsimp [η] at hgap
    have hgap' : (1 : ℝ) / B + 1 / B + 1 / B < 1 - C * Real.log r := by
      convert hgap using 1; ring
    linarith
  have hreal : (1 : ℝ) ≤ (B : ℝ) *
      (1 - ((∑ p ∈ R, (p : ℚ)⁻¹ : ℚ) : ℝ)) := by
    have h := (div_le_iff₀ hBposR).mp hrec
    nlinarith
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_one, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast] using hreal

/-- For every exponent satisfying Chebyshev's logarithmic criterion, the
partial sieve yields a global bound with the core-size polynomial factor. -/
theorem uniform_power_core (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcrit : Real.log 4 * Real.log (1 / α) < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤
        C * (k + 1) * (⌈(k : ℝ) ^ α⌉₊ + 1) *
          2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2) := by
  obtain ⟨B, M, hBpos, hM, htail⟩ := cheb_eventual_gap α hα hα1 hcrit
  apply uniformize_sieve_bound B (2 ^ M) (fun k ↦ ⌈(k : ℝ) ^ α⌉₊)
  intro k hk
  have hklog : M ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
  have hkpos : 0 < k := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hk
  have hsieve := isBound_of_tail B k (cutoffReal α k) (htail k hklog)
  have hfun : jacobsthalFunction k ≤ sieveLength B k (cutoffReal α k) :=
    Nat.sInf_le hsieve
  have ht : cutoffReal α k ≤ ⌈(k : ℝ) ^ α⌉₊ :=
    Nat.cast_le.mp ((cutoffReal_le_rpow α hα.le k hkpos).trans (Nat.le_ceil _))
  calc
    jacobsthalFunction k ≤ sieveLength B k (cutoffReal α k) := hfun
    _ ≤ B * (k + 1) * (⌈(k : ℝ) ^ α⌉₊ + 1) *
        2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2) := by
      unfold sieveLength
      gcongr
      norm_num

/-- A slightly weaker but simpler polynomial factor. -/
theorem uniform_power_bound (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcrit : Real.log 4 * Real.log (1 / α) < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤
        C * (k + 1) ^ 2 * 2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2) := by
  obtain ⟨C, hC, hbound⟩ := uniform_power_core α hα hα1 hcrit
  refine ⟨C, hC, ?_⟩
  intro k
  calc
    jacobsthalFunction k ≤ C * (k + 1) * (⌈(k : ℝ) ^ α⌉₊ + 1) *
        2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2) := hbound k
    _ ≤ C * (k + 1) * (k + 1) * 2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2) := by
      gcongr
      exact ceil_rpow_le_self α hα hα1 k
    _ = C * (k + 1) ^ 2 * 2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2) := by ring

/-- Any positive power controls the logarithm, with a uniform constant. -/
lemma log_add_one_le_rpow (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (k : ℕ) (hk : 0 < k) :
    Real.log ((k : ℝ) + 1) ≤ (2 / α) * (k : ℝ) ^ α := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hpow2 : (2 : ℝ) ^ α ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hα1
    simpa using h
  have hkpow0 : 0 ≤ (k : ℝ) ^ α := by positivity
  have hpow : ((k : ℝ) + 1) ^ α ≤ 2 * (k : ℝ) ^ α := by
    calc
      ((k : ℝ) + 1) ^ α ≤ (2 * (k : ℝ)) ^ α :=
        Real.rpow_le_rpow (by positivity) (by linarith) hα.le
      _ = (2 : ℝ) ^ α * (k : ℝ) ^ α := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (k : ℝ) ^ α := mul_le_mul_of_nonneg_right hpow2 hkpow0
  have hlog := Real.log_le_rpow_div (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity) hα
  calc
    Real.log ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ α / α := hlog
    _ ≤ (2 * (k : ℝ) ^ α) / α := div_le_div_of_nonneg_right hpow hα.le
    _ = (2 / α) * (k : ℝ) ^ α := by ring

/-- Absorb the polynomial factor of a uniform power-sieve bound into the
exponential, without changing its power exponent. -/
theorem exp_of_uniform_power (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hbound : ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤
        C * (k + 1) ^ 2 * 2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2)) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ Real.exp (A * (k : ℝ) ^ α) := by
  obtain ⟨C, hC, hbound⟩ := hbound
  refine ⟨(C : ℝ) + 4 / α + 4, by positivity, ?_⟩
  intro k hk
  let X : ℝ := (k : ℝ) ^ α
  let q : ℕ := ⌈X⌉₊
  let e : ℕ := q / 3 + 2
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hX : (1 : ℝ) ≤ X := Real.one_le_rpow hk1 (by linarith)
  have hX0 : 0 ≤ X := by linarith
  have hlog := log_add_one_le_rpow α hα hα1 k hk
  change Real.log ((k : ℝ) + 1) ≤ (2 / α) * X at hlog
  have hpoly : ((k : ℝ) + 1) ^ 2 ≤ Real.exp ((4 / α) * X) := by
    calc
      ((k : ℝ) + 1) ^ 2 = Real.exp (2 * Real.log ((k : ℝ) + 1)) := by
        have hh := Real.exp_nat_mul (Real.log ((k : ℝ) + 1)) 2
        rw [Real.exp_log (show (0 : ℝ) < (k : ℝ) + 1 by positivity)] at hh
        norm_num only [Nat.cast_ofNat] at hh
        exact hh.symm
      _ ≤ Real.exp ((4 / α) * X) := Real.exp_le_exp.mpr (by
        have heq : (4 / α) * X = 2 * ((2 / α) * X) := by ring
        linarith)
  have hq : (q : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX0).le
  have he : (e : ℝ) ≤ 4 * X := by
    have heNat : e ≤ q + 2 := Nat.add_le_add_right (Nat.div_le_self q 3) 2
    have heReal : (e : ℝ) ≤ (q : ℝ) + 2 := by exact_mod_cast heNat
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hpow : (2 : ℝ) ^ e ≤ Real.exp (4 * X) := by
    calc
      (2 : ℝ) ^ e = Real.exp ((e : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (4 * X) := Real.exp_le_exp.mpr (by
        have hmul := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
        linarith)
  have hCX : (C : ℝ) ≤ (C : ℝ) * X := by
    nlinarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ (C : ℝ))]
  have hconst : (C : ℝ) ≤ Real.exp ((C : ℝ) * X) := by
    calc
      (C : ℝ) ≤ Real.exp (C : ℝ) := by linarith [Real.add_one_le_exp (C : ℝ)]
      _ ≤ Real.exp ((C : ℝ) * X) := Real.exp_le_exp.mpr hCX
  have hreal : (jacobsthalFunction k : ℝ) ≤
      (C : ℝ) * ((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ e := by
    have hh := hbound k
    change jacobsthalFunction k ≤ C * (k + 1) ^ 2 * 2 ^ e at hh
    exact_mod_cast hh
  calc
    (jacobsthalFunction k : ℝ) ≤
        (C : ℝ) * ((k : ℝ) + 1) ^ 2 * (2 : ℝ) ^ e := hreal
    _ ≤ Real.exp ((C : ℝ) * X) * Real.exp ((4 / α) * X) * Real.exp (4 * X) := by gcongr
    _ = Real.exp (((C : ℝ) + 4 / α + 4) * X) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring


/-- An explicit rational upper bound for the logarithm at the chosen cutoff. -/
lemma log_ratio_4861 : Real.log ((10000 : ℝ) / 4861) ≤ (721344 : ℝ) / 1000000 := by
  have h := Real.log_div_le_sum_range_add
    (x := (5139 : ℝ) / 14861) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma log_four_bound : Real.log 4 ≤ (1386295 : ℝ) / 1000000 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    have hh := Real.log_pow (2 : ℝ) 2
    norm_num at hh
    linarith
  rw [h]
  linarith [Real.log_two_lt_d9]

/-- This rational exponent is just above the Chebyshev limit. -/
lemma crit_4861 :
    Real.log 4 * Real.log (1 / ((4861 : ℝ) / 10000)) < 1 := by
  have hprod : Real.log 4 * Real.log ((10000 : ℝ) / 4861) ≤
      ((1386295 : ℝ) / 1000000) * ((721344 : ℝ) / 1000000) :=
    mul_le_mul log_four_bound log_ratio_4861 (Real.log_nonneg (by norm_num)) (by norm_num)
  have heq : (1 : ℝ) / ((4861 : ℝ) / 10000) = 10000 / 4861 := by norm_num
  rw [heq]
  linarith

/-- Exponential form of the logarithmic criterion. -/
lemma log_condition_of_exp_lt (α : ℝ) (h : Real.exp (-(1 / Real.log 4)) < α) :
    0 < α ∧ Real.log 4 * Real.log (1 / α) < 1 := by
  have hL : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hα : 0 < α := lt_trans (Real.exp_pos _) h
  have hinv : 1 / α < Real.exp (1 / Real.log 4) := by
    have hh := one_div_lt_one_div_of_lt (Real.exp_pos (-(1 / Real.log 4))) h
    simpa only [one_div, Real.exp_neg, inv_inv] using hh
  have hlog := (Real.log_lt_iff_lt_exp (one_div_pos.mpr hα)).mpr hinv
  have hprod := mul_lt_mul_of_pos_left hlog hL
  have hcancel : Real.log 4 * (1 / Real.log 4) = 1 := by field_simp
  exact ⟨hα, by linarith⟩

/-- An explicit polynomial-times-exponential bound with exponent `0.4861`. -/
theorem uniform_4861 :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤ C * (k + 1) ^ 2 *
        2 ^ (⌈(k : ℝ) ^ ((4861 : ℝ) / 10000)⌉₊ / 3 + 2) :=
  uniform_power_bound _ (by norm_num) (by norm_num) crit_4861

/-- Same result under the equivalent, easily read threshold `exp(-1 / log 4)`. -/
theorem uniform_power_above_threshold (α : ℝ)
    (hα : Real.exp (-(1 / Real.log 4)) < α) (hα1 : α ≤ 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤ C * (k + 1) ^ 2 *
        2 ^ (⌈(k : ℝ) ^ α⌉₊ / 3 + 2) := by
  have hc := log_condition_of_exp_lt α hα
  exact uniform_power_bound α hc.1 hα1 hc.2

/-- A uniform `exp(O(k^α))` bound for any positive exponent satisfying
Chebyshev's logarithmic criterion. -/
theorem uniform_exp_bound (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcrit : Real.log 4 * Real.log (1 / α) < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ Real.exp (A * (k : ℝ) ^ α) :=
  exp_of_uniform_power α hα hα1 (uniform_power_bound α hα hα1 hcrit)

/-- The admissible range is `exp(-1 / log 4) < α ≤ 1`; in particular all
exponents in that range below one give genuine subexponential progress. -/
theorem uniform_exp_above_threshold (α : ℝ)
    (hα : Real.exp (-(1 / Real.log 4)) < α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤ Real.exp (A * (k : ℝ) ^ α) := by
  have hc := log_condition_of_exp_lt α hα
  exact uniform_exp_bound α hc.1 hα1 hc.2

/-- A concrete fixed-exponent subexponential bound, with `α = 0.4861 < 1/2`. -/
theorem exp_4861 :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, 0 < k →
      (jacobsthalFunction k : ℝ) ≤
        Real.exp (A * (k : ℝ) ^ ((4861 : ℝ) / 10000)) :=
  uniform_exp_bound _ (by norm_num) (by norm_num) crit_4861

/-- The sharpened bound retains the smaller core-size polynomial factor. -/
theorem uniform_4861_core :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ,
      jacobsthalFunction k ≤ C * (k + 1) *
        (⌈(k : ℝ) ^ ((4861 : ℝ) / 10000)⌉₊ + 1) *
        2 ^ (⌈(k : ℝ) ^ ((4861 : ℝ) / 10000)⌉₊ / 3 + 2) :=
  uniform_power_core _ (by norm_num) (by norm_num) crit_4861

#print axioms prime_reciprocal_abel
#print axioms prime_reciprocal_bound
#print axioms arbitrary_tail_cheb
#print axioms cheb_eventual_gap
#print axioms uniform_power_core
#print axioms uniform_power_bound
#print axioms exp_of_uniform_power
#print axioms log_condition_of_exp_lt
#print axioms crit_4861
#print axioms uniform_power_above_threshold
#print axioms uniform_exp_bound
#print axioms uniform_exp_above_threshold
#print axioms uniform_4861
#print axioms exp_4861
#print axioms uniform_4861_core
end Erdos970ChebyshevSieve
