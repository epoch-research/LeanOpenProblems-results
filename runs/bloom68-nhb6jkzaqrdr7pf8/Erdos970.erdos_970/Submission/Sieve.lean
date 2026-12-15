import FormalConjecturesUtil
import Submission.Basic
import Submission.Buchstab
import Submission.Mertens

/-!
# Sieve Lower Bound and Reduction for Erdős Problem 970

This module proves:
1. The pointwise inequality reducing coprimality with an arbitrary `n` (`n.primeFactors.card ≤ k`)
   to `oddCoprimeInd x z` minus a prime tail sum over `n.primeFactors.filter (· > z)`.
2. The interval sum lower bound combining `oddCoprimeInd` with `abs_sum_oddSieveTerm_sub_le`
   on the prime tail.
3. The Buchstab depth-3 decomposition and asymptotic positivity for large `k`.
-/

namespace Erdos970

open scoped BigOperators

/-- If `Odd x` and `¬ x.Coprime n` (`0 < n`), then there is an odd prime factor `p ∈ n.primeFactors`
dividing `x`. -/
lemma exists_odd_primeFactor_dvd_of_not_coprime {x n : ℕ} (hx : Odd x) (hn : 0 < n)
    (hncop : ¬ x.Coprime n) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ∣ x := by
  rw [Nat.Coprime] at hncop
  obtain ⟨p, hp_prime, hp_dvd_gcd⟩ := Nat.exists_prime_and_dvd hncop
  have hpx : p ∣ x := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left x n)
  have hpn : p ∣ n := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right x n)
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpn, hn.ne'⟩
  have hp_ne_two : p ≠ 2 := by
    rintro rfl
    obtain ⟨m, rfl⟩ := hx
    omega
  exact ⟨p, hp_mem, hp_ne_two, hpx⟩

/-- Pointwise reduction from arbitrary `n` to `oddCoprimeInd x z` minus the prime tail `p > z`:
for every odd `x` and `z₀ ≤ z`,
`1_{x.Coprime n} ≥ oddCoprimeInd x z - ∑_{p ∈ n.primeFactors, p > z} oddSieveTerm p z₀ x`. -/
theorem coprime_ind_ge_oddCoprimeInd_sub {x n z z₀ : ℕ} (hx : Odd x) (hn : 0 < n)
    (hle : z₀ ≤ z) :
    oddCoprimeInd x z -
      ∑ p ∈ n.primeFactors.filter (fun p => z < p), oddSieveTerm p z₀ x ≤
      (if x.Coprime n then (1 : ℝ) else 0) := by
  by_cases hcop : x.Coprime n
  · rw [if_pos hcop]
    have h1 : oddCoprimeInd x z ≤ 1 := oddCoprimeInd_le_one x z
    have h2 : 0 ≤ ∑ p ∈ n.primeFactors.filter (fun p => z < p), oddSieveTerm p z₀ x :=
      Finset.sum_nonneg (fun p _ => oddSieveTerm_nonneg p z₀ x)
    linarith
  · rw [if_neg hcop]
    by_cases hzx : x.Coprime (oddPrimorial z)
    · have hind : oddCoprimeInd x z = 1 := by
        unfold oddCoprimeInd
        rw [if_pos hzx]
      rw [hind]
      obtain ⟨p, hp_mem, hp_ne_two, hpx⟩ := exists_odd_primeFactor_dvd_of_not_coprime hx hn hcop
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_gt_z : z < p := by
        by_contra! hp_le_z
        have hp_gt_two : 2 < p := by
          have := hp_prime.two_le
          omega
        have hp_mem_up : p ∈ oddPrimesUpTo z := mem_oddPrimesUpTo.mpr ⟨hp_gt_two, hp_le_z, hp_prime⟩
        exact (coprime_oddPrimorial_iff.mp hzx) p hp_mem_up hpx
      have hp_filter : p ∈ n.primeFactors.filter (fun q => z < q) :=
        Finset.mem_filter.mpr ⟨hp_mem, hp_gt_z⟩
      have hdiv_cop : (x / p).Coprime (oddPrimorial z₀) := by
        rw [coprime_oddPrimorial_iff]
        intro q hq hq_dvd
        have hq_up_z : q ∈ oddPrimesUpTo z := by
          rw [mem_oddPrimesUpTo] at hq ⊢
          exact ⟨hq.1, le_trans hq.2.1 hle, hq.2.2⟩
        have hq_dvd_x : q ∣ x := dvd_trans hq_dvd (Nat.div_dvd_of_dvd hpx)
        exact (coprime_oddPrimorial_iff.mp hzx) q hq_up_z hq_dvd_x
      have hterm_eq_one : oddSieveTerm p z₀ x = 1 := by
        unfold oddSieveTerm oddCoprimeInd
        rw [if_pos hpx, if_pos hdiv_cop]
      have hsum_ge_one : 1 ≤ ∑ q ∈ n.primeFactors.filter (fun q => z < q), oddSieveTerm q z₀ x := by
        rw [← hterm_eq_one]
        exact Finset.single_le_sum (fun q _ => oddSieveTerm_nonneg q z₀ x) hp_filter
      linarith
    · have hind : oddCoprimeInd x z = 0 := by
        unfold oddCoprimeInd
        rw [if_neg hzx]
      rw [hind]
      have h2 : 0 ≤ ∑ p ∈ n.primeFactors.filter (fun p => z < p), oddSieveTerm p z₀ x :=
        Finset.sum_nonneg (fun p _ => oddSieveTerm_nonneg p z₀ x)
      linarith

/-- Summed over `b ∈ Finset.range H`, the prime tail `p ∈ n.primeFactors` with `p > z` is bounded
by `k * (H * oddEulerProd z₀ / z + 2 ^ (z₀ - 2))`. -/
theorem sum_prime_tail_le {n k x₀ H z z₀ : ℕ} (hk : n.primeFactors.card ≤ k)
    (hz₀ : 2 ≤ z₀) (hle : z₀ ≤ z) :
    ∑ p ∈ n.primeFactors.filter (fun p => z < p),
      ∑ b ∈ Finset.range H, oddSieveTerm p z₀ (x₀ + 2 * b) ≤
      (k : ℝ) * ((H : ℝ) * oddEulerProd z₀ / (z : ℝ) + (2 : ℝ) ^ (z₀ - 2)) := by
  have hterm_bound : ∀ p ∈ n.primeFactors.filter (fun p => z < p),
      ∑ b ∈ Finset.range H, oddSieveTerm p z₀ (x₀ + 2 * b) ≤
        (H : ℝ) * oddEulerProd z₀ / (z : ℝ) + (2 : ℝ) ^ (z₀ - 2) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have hp_gt_z : z < p := hp.2
    have hp_gt_two : 2 < p := by omega
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
    have habs := abs_sum_oddSieveTerm_sub_le (x₀ := x₀) (H := H) hp_odd z₀ hz₀
    have hle1 : ∑ b ∈ Finset.range H, oddSieveTerm p z₀ (x₀ + 2 * b) ≤
        (H : ℝ) * oddEulerProd z₀ / (p : ℝ) + (2 : ℝ) ^ (z₀ - 2) := by
      have hmul : ((H : ℝ) / (p : ℝ)) * oddEulerProd z₀ = (H : ℝ) * oddEulerProd z₀ / (p : ℝ) := by
        ring
      linarith [(abs_le.mp habs).2]
    have hz_pos : (0 : ℝ) < (z : ℝ) := by
      have : 0 < z := by omega
      exact_mod_cast this
    have hp_ge_z : (z : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hp_gt_z
    have hnum_nonneg : 0 ≤ (H : ℝ) * oddEulerProd z₀ :=
      mul_nonneg (Nat.cast_nonneg H) (le_of_lt (oddEulerProd_pos z₀))
    have hdiv_le : (H : ℝ) * oddEulerProd z₀ / (p : ℝ) ≤
        (H : ℝ) * oddEulerProd z₀ / (z : ℝ) :=
      div_le_div_of_nonneg_left hnum_nonneg hz_pos hp_ge_z
    linarith
  calc ∑ p ∈ n.primeFactors.filter (fun p => z < p),
        ∑ b ∈ Finset.range H, oddSieveTerm p z₀ (x₀ + 2 * b)
    _ ≤ ∑ _p ∈ n.primeFactors.filter (fun p => z < p),
        ((H : ℝ) * oddEulerProd z₀ / (z : ℝ) + (2 : ℝ) ^ (z₀ - 2)) :=
      Finset.sum_le_sum hterm_bound
    _ = ((n.primeFactors.filter (fun p => z < p)).card : ℝ) *
        ((H : ℝ) * oddEulerProd z₀ / (z : ℝ) + (2 : ℝ) ^ (z₀ - 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * ((H : ℝ) * oddEulerProd z₀ / (z : ℝ) + (2 : ℝ) ^ (z₀ - 2)) := by
      have hcard : (n.primeFactors.filter (fun p => z < p)).card ≤ k :=
        le_trans (Finset.card_filter_le _ _) hk
      have hcard_real : ((n.primeFactors.filter (fun p => z < p)).card : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast hcard
      have hrhs_nonneg : 0 ≤ (H : ℝ) * oddEulerProd z₀ / (z : ℝ) + (2 : ℝ) ^ (z₀ - 2) := by
        have h1 : 0 ≤ (H : ℝ) * oddEulerProd z₀ / (z : ℝ) :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg H) (le_of_lt (oddEulerProd_pos z₀))) (Nat.cast_nonneg z)
        positivity
      exact mul_le_mul_of_nonneg_right hcard_real hrhs_nonneg

/-- If the sum of `oddCoprimeInd (x₀ + 2 * b) z` over `b ∈ Finset.range H` exceeds the prime tail
bound `k * (H * oddEulerProd z₀ / z + 2 ^ (z₀ - 2))`, then there exists `b ∈ Finset.range H` such
that `(x₀ + 2 * b).Coprime n`. -/
theorem exists_coprime_of_sum_oddCoprimeInd_gt {n k x₀ H z z₀ : ℕ}
    (hn : 0 < n) (hk : n.primeFactors.card ≤ k) (hx₀ : Odd x₀)
    (hz₀ : 2 ≤ z₀) (hle : z₀ ≤ z)
    (hgt : (k : ℝ) * ((H : ℝ) * oddEulerProd z₀ / (z : ℝ) + (2 : ℝ) ^ (z₀ - 2)) <
      ∑ b ∈ Finset.range H, oddCoprimeInd (x₀ + 2 * b) z) :
    ∃ b ∈ Finset.range H, (x₀ + 2 * b).Coprime n := by
  by_contra! hnone
  have hsum_zero : ∑ b ∈ Finset.range H, (if (x₀ + 2 * b).Coprime n then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg (hnone b hb)]
  have hpoint : ∀ b ∈ Finset.range H,
      oddCoprimeInd (x₀ + 2 * b) z -
        ∑ p ∈ n.primeFactors.filter (fun p => z < p), oddSieveTerm p z₀ (x₀ + 2 * b) ≤
        (if (x₀ + 2 * b).Coprime n then (1 : ℝ) else 0) := by
    intro b _
    have hx_odd : Odd (x₀ + 2 * b) := by
      obtain ⟨m, rfl⟩ := hx₀
      exact ⟨m + b, by ring⟩
    exact coprime_ind_ge_oddCoprimeInd_sub hx_odd hn hle
  have hsum_le := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, hsum_zero, Finset.sum_comm] at hsum_le
  have htail := sum_prime_tail_le (x₀ := x₀) (H := H) hk hz₀ hle
  linarith

/-- Depth-1 Buchstab lower step: for `2 ≤ Z₀ ≤ z` and `z₁ p₁ ≤ p₁ - 1`,
`oddSieveTerm 1 z x ≥ oddSieveTerm 1 Z₀ x - ∑_{p₁ ∈ (Z₀, z]} oddSieveTerm p₁ (z₁ p₁) x`. -/
theorem oddSieveTerm_depth1_lower {x Z₀ z : ℕ} (hZ₀ : 2 ≤ Z₀) (hle : Z₀ ≤ z)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, 2 ≤ z₁ p₁)
    (hz₁_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, z₁ p₁ ≤ p₁ - 1) :
    oddSieveTerm 1 Z₀ x - ∑ p₁ ∈ oddPrimesIn Z₀ z, oddSieveTerm p₁ (z₁ p₁) x ≤
      oddSieveTerm 1 z x := by
  have hstep := oddSieveTerm_upper_step (d := 1) (x := x) (by omega) hZ₀ hle z₁ hz₁_low hz₁_high
  have h1 : ∀ p₁ ∈ oddPrimesIn Z₀ z, oddSieveTerm (1 * p₁) (z₁ p₁) x = oddSieveTerm p₁ (z₁ p₁) x := by
    intro p₁ _; rw [one_mul]
  rw [Finset.sum_congr rfl h1] at hstep
  linarith

/-- Depth-2 Buchstab lower bound: for `2 ≤ Z₀ ≤ z` and `Z₀ ≤ z₁ p₁ ≤ p₁ - 1`,
`oddSieveTerm 1 z x ≥ oddSieveTerm 1 Z₀ x - ∑_{p₁} oddSieveTerm p₁ Z₀ x + ∑_{p₁, p₂} oddSieveTerm (p₁ * p₂) (p₂ - 1) x`. -/
theorem oddSieveTerm_depth2_lower {x Z₀ z : ℕ} (hZ₀ : 2 ≤ Z₀) (hle : Z₀ ≤ z)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, Z₀ ≤ z₁ p₁)
    (hz₁_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, z₁ p₁ ≤ p₁ - 1) :
    oddSieveTerm 1 Z₀ x -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, oddSieveTerm p₁ Z₀ x +
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), oddSieveTerm (p₁ * p₂) (p₂ - 1) x ≤
      oddSieveTerm 1 z x := by
  have h1 := oddSieveTerm_depth1_lower (x := x) hZ₀ hle z₁
    (fun p₁ hp₁ => le_trans hZ₀ (hz₁_low p₁ hp₁)) hz₁_high
  have htele : ∀ p₁ ∈ oddPrimesIn Z₀ z,
      oddSieveTerm p₁ (z₁ p₁) x =
        oddSieveTerm p₁ Z₀ x - ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), oddSieveTerm (p₁ * p₂) (p₂ - 1) x := by
    intro p₁ hp₁
    have hp₁_pos : 0 < p₁ := (mem_oddPrimesIn.mp hp₁).2.2.1.pos
    have h := oddSieveTerm_telescoping (x := x) hp₁_pos hZ₀ (hz₁_low p₁ hp₁)
    linarith
  rw [Finset.sum_congr rfl htele, Finset.sum_sub_distrib] at h1
  linarith

/-- Depth-3 Buchstab lower bound: for `2 ≤ Z₀ ≤ z`, `Z₀ ≤ z₁ p₁ ≤ p₁ - 1`, and
`2 ≤ z₃ p₁ p₂ p₃ ≤ p₃ - 1`, expanding each depth-2 node `(p₁, p₂)` over `p₃ ∈ (Z₀, p₂ - 1]` gives
a valid pointwise lower bound for `oddSieveTerm 1 z x`. -/
theorem oddSieveTerm_depth3_lower {x Z₀ z : ℕ} (hZ₀ : 2 ≤ Z₀) (hle : Z₀ ≤ z)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, Z₀ ≤ z₁ p₁)
    (hz₁_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, z₁ p₁ ≤ p₁ - 1)
    (z₃ : ℕ → ℕ → ℕ → ℕ)
    (hz₃_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∀ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), 2 ≤ z₃ p₁ p₂ p₃)
    (hz₃_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∀ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), z₃ p₁ p₂ p₃ ≤ p₃ - 1) :
    oddSieveTerm 1 Z₀ x -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, oddSieveTerm p₁ Z₀ x +
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), oddSieveTerm (p₁ * p₂) Z₀ x -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), oddSieveTerm (p₁ * p₂ * p₃) (z₃ p₁ p₂ p₃) x ≤
      oddSieveTerm 1 z x := by
  have h2 := oddSieveTerm_depth2_lower (x := x) hZ₀ hle z₁ hz₁_low hz₁_high
  have hstep2 : ∀ p₁ ∈ oddPrimesIn Z₀ z,
      ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), oddSieveTerm (p₁ * p₂) Z₀ x -
        ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
          oddSieveTerm (p₁ * p₂ * p₃) (z₃ p₁ p₂ p₃) x ≤
      ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), oddSieveTerm (p₁ * p₂) (p₂ - 1) x := by
    intro p₁ hp₁
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p₂ hp₂
    have hp₁_pos : 0 < p₁ := (mem_oddPrimesIn.mp hp₁).2.2.1.pos
    have hp₂_gt : Z₀ < p₂ := (mem_oddPrimesIn.mp hp₂).1
    have hp₂_pos : 0 < p₂ := by omega
    have hp₁p₂_pos : 0 < p₁ * p₂ := mul_pos hp₁_pos hp₂_pos
    have hZ₀_le_p₂ : Z₀ ≤ p₂ - 1 := by omega
    have hup := oddSieveTerm_upper_step (d := p₁ * p₂) (x := x) hp₁p₂_pos hZ₀ hZ₀_le_p₂
      (z₃ p₁ p₂) (hz₃_low p₁ hp₁ p₂ hp₂) (hz₃_high p₁ hp₁ p₂ hp₂)
    linarith
  have hsum_step2 := Finset.sum_le_sum hstep2
  rw [Finset.sum_sub_distrib] at hsum_step2
  linarith

/-- Exact Depth-3 Discrete Deficit Identity:
By `sum_oddEulerProd_div_eq_sub`, the alternating Euler-product main term of the Depth-3 Buchstab
expansion telescopes identically to `oddEulerProd z - def₁ - def₃`. -/
theorem oddEulerProd_depth3_deficit_identity {Z₀ z : ℕ} (hZ₀ : 2 ≤ Z₀) (hle : Z₀ ≤ z)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, Z₀ ≤ z₁ p₁)
    (z₃ : ℕ → ℕ → ℕ → ℕ) :
    oddEulerProd Z₀ -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, oddEulerProd Z₀ / (p₁ : ℝ) +
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddEulerProd Z₀ / ((p₁ * p₂ : ℕ) : ℝ) -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
          oddEulerProd (z₃ p₁ p₂ p₃) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) =
    oddEulerProd z -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
          (oddEulerProd (z₃ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) := by
  have htele0 : oddEulerProd Z₀ - oddEulerProd z =
      ∑ p₁ ∈ oddPrimesIn Z₀ z, oddEulerProd (p₁ - 1) / (p₁ : ℝ) :=
    (sum_oddEulerProd_div_eq_sub hZ₀ hle).symm
  have htele1 : ∀ p₁ ∈ oddPrimesIn Z₀ z,
      ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), oddEulerProd (p₂ - 1) / ((p₁ * p₂ : ℕ) : ℝ) =
        (oddEulerProd Z₀ - oddEulerProd (z₁ p₁)) / (p₁ : ℝ) := by
    intro p₁ hp₁
    have h := sum_oddEulerProd_div_eq_sub hZ₀ (hz₁_low p₁ hp₁)
    have hrew : ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddEulerProd (p₂ - 1) / ((p₁ * p₂ : ℕ) : ℝ) =
          (1 / (p₁ : ℝ)) * (oddEulerProd (p₂ - 1) / (p₂ : ℝ)) := by
      intro p₂ _
      push_cast
      ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, h]
    ring
  have htele2 : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), oddEulerProd (p₃ - 1) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) =
        (oddEulerProd Z₀ - oddEulerProd (p₂ - 1)) / ((p₁ * p₂ : ℕ) : ℝ) := by
    intro p₁ _ p₂ hp₂
    have hp₂_gt : Z₀ < p₂ := (mem_oddPrimesIn.mp hp₂).1
    have hZ₀_le_p₂ : Z₀ ≤ p₂ - 1 := by omega
    have h := sum_oddEulerProd_div_eq_sub hZ₀ hZ₀_le_p₂
    have hrew : ∀ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
        oddEulerProd (p₃ - 1) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) =
          (1 / ((p₁ * p₂ : ℕ) : ℝ)) * (oddEulerProd (p₃ - 1) / (p₃ : ℝ)) := by
      intro p₃ _
      push_cast
      ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, h]
    ring
  have hsplit3 : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
        oddEulerProd (z₃ p₁ p₂ p₃) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) =
      (oddEulerProd Z₀ - oddEulerProd (p₂ - 1)) / ((p₁ * p₂ : ℕ) : ℝ) +
        ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
          (oddEulerProd (z₃ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) := by
    intro p₁ hp₁ p₂ hp₂
    rw [← htele2 p₁ hp₁ p₂ hp₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p₃ _ => ?_)
    ring
  have hsum3 : ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
        oddEulerProd (z₃ p₁ p₂ p₃) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) =
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        (oddEulerProd Z₀ - oddEulerProd (p₂ - 1)) / ((p₁ * p₂ : ℕ) : ℝ) +
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
          (oddEulerProd (z₃ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p₁ hp₁ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p₂ hp₂ => hsplit3 p₁ hp₁ p₂ hp₂)
  have hcomb2 : ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddEulerProd Z₀ / ((p₁ * p₂ : ℕ) : ℝ) -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        (oddEulerProd Z₀ - oddEulerProd (p₂ - 1)) / ((p₁ * p₂ : ℕ) : ℝ) =
      ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd Z₀ - oddEulerProd (z₁ p₁)) / (p₁ : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p₁ hp₁ => ?_)
    rw [← htele1 p₁ hp₁, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p₂ _ => ?_)
    ring
  have hcomb1 : oddEulerProd Z₀ -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, oddEulerProd Z₀ / (p₁ : ℝ) +
      ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd Z₀ - oddEulerProd (z₁ p₁)) / (p₁ : ℝ) =
      oddEulerProd z -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) := by
    have hdiff : ∑ p₁ ∈ oddPrimesIn Z₀ z, oddEulerProd Z₀ / (p₁ : ℝ) -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd Z₀ - oddEulerProd (z₁ p₁)) / (p₁ : ℝ) =
        ∑ p₁ ∈ oddPrimesIn Z₀ z, oddEulerProd (p₁ - 1) / (p₁ : ℝ) +
          ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p₁ _ => ?_)
      ring
    linarith [htele0, hdiff]
  linarith [hsum3, hcomb2, hcomb1]

/-- Interval lower bound for `∑_{b < H} oddCoprimeInd (x₀ + 2 * b) z` via the Depth-3 Buchstab
expansion and `oddEulerProd_depth3_deficit_identity`. -/
theorem sum_oddCoprimeInd_depth3_lower {x₀ H Z₀ z : ℕ} (hZ₀ : 2 ≤ Z₀) (hle : Z₀ ≤ z)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, Z₀ ≤ z₁ p₁)
    (hz₁_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, z₁ p₁ ≤ p₁ - 1)
    (z₃ : ℕ → ℕ → ℕ → ℕ)
    (hz₃_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∀ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), 2 ≤ z₃ p₁ p₂ p₃)
    (hz₃_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∀ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), z₃ p₁ p₂ p₃ ≤ p₃ - 1) :
    (H : ℝ) *
      (oddEulerProd z -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
            (oddEulerProd (z₃ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) -
      ((2 : ℝ) ^ (Z₀ - 2) +
        ∑ _p₁ ∈ oddPrimesIn Z₀ z, (2 : ℝ) ^ (Z₀ - 2) +
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ _p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), (2 : ℝ) ^ (Z₀ - 2) +
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), (2 : ℝ) ^ (z₃ p₁ p₂ p₃ - 2)) ≤
      ∑ b ∈ Finset.range H, oddCoprimeInd (x₀ + 2 * b) z := by
  have hpoint : ∀ b ∈ Finset.range H,
      oddSieveTerm 1 Z₀ (x₀ + 2 * b) -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, oddSieveTerm p₁ Z₀ (x₀ + 2 * b) +
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          oddSieveTerm (p₁ * p₂) Z₀ (x₀ + 2 * b) -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
            oddSieveTerm (p₁ * p₂ * p₃) (z₃ p₁ p₂ p₃) (x₀ + 2 * b) ≤
        oddCoprimeInd (x₀ + 2 * b) z := by
    intro b _
    have h := oddSieveTerm_depth3_lower (x := x₀ + 2 * b) hZ₀ hle z₁ hz₁_low hz₁_high z₃ hz₃_low hz₃_high
    have h1 : oddSieveTerm 1 z (x₀ + 2 * b) = oddCoprimeInd (x₀ + 2 * b) z := by
      unfold oddSieveTerm
      simp
    rwa [h1] at h
  have hsum_point := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_point
  -- Bound Depth 0
  have hrem0 : (H : ℝ) * oddEulerProd Z₀ - (2 : ℝ) ^ (Z₀ - 2) ≤
      ∑ b ∈ Finset.range H, oddSieveTerm 1 Z₀ (x₀ + 2 * b) := by
    have habs := abs_sum_oddSieveTerm_sub_le (d := 1) (H := H) (x₀ := x₀) odd_one Z₀ hZ₀
    have h1 : ((H : ℝ) / (1 : ℝ)) * oddEulerProd Z₀ = (H : ℝ) * oddEulerProd Z₀ := by ring
    linarith [(abs_le.mp habs).1]
  -- Bound Depth 1
  have hrem1 : ∑ b ∈ Finset.range H, ∑ p₁ ∈ oddPrimesIn Z₀ z, oddSieveTerm p₁ Z₀ (x₀ + 2 * b) ≤
      (H : ℝ) * (∑ p₁ ∈ oddPrimesIn Z₀ z, oddEulerProd Z₀ / (p₁ : ℝ)) +
        ∑ _p₁ ∈ oddPrimesIn Z₀ z, (2 : ℝ) ^ (Z₀ - 2) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p₁ hp₁
    have hp₁_mem := mem_oddPrimesIn.mp hp₁
    have hp₁_odd : Odd p₁ := hp₁_mem.2.2.1.odd_of_ne_two hp₁_mem.2.2.2
    have habs := abs_sum_oddSieveTerm_sub_le (d := p₁) (H := H) (x₀ := x₀) hp₁_odd Z₀ hZ₀
    have h1 : ((H : ℝ) / (p₁ : ℝ)) * oddEulerProd Z₀ = (H : ℝ) * (oddEulerProd Z₀ / (p₁ : ℝ)) := by ring
    linarith [(abs_le.mp habs).2]
  -- Bound Depth 2
  have hrem2 : (H : ℝ) * (∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddEulerProd Z₀ / ((p₁ * p₂ : ℕ) : ℝ)) -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ _p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), (2 : ℝ) ^ (Z₀ - 2) ≤
      ∑ b ∈ Finset.range H, ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddSieveTerm (p₁ * p₂) Z₀ (x₀ + 2 * b) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p₁ hp₁
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p₂ hp₂
    have hp₁_mem := mem_oddPrimesIn.mp hp₁
    have hp₂_mem := mem_oddPrimesIn.mp hp₂
    have hp₁_odd : Odd p₁ := hp₁_mem.2.2.1.odd_of_ne_two hp₁_mem.2.2.2
    have hp₂_odd : Odd p₂ := hp₂_mem.2.2.1.odd_of_ne_two hp₂_mem.2.2.2
    have habs := abs_sum_oddSieveTerm_sub_le (d := p₁ * p₂) (H := H) (x₀ := x₀) (hp₁_odd.mul hp₂_odd) Z₀ hZ₀
    have h1 : ((H : ℝ) / ((p₁ * p₂ : ℕ) : ℝ)) * oddEulerProd Z₀ =
        (H : ℝ) * (oddEulerProd Z₀ / ((p₁ * p₂ : ℕ) : ℝ)) := by ring
    linarith [(abs_le.mp habs).1]
  -- Bound Depth 3
  have hrem3 : ∑ b ∈ Finset.range H, ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), oddSieveTerm (p₁ * p₂ * p₃) (z₃ p₁ p₂ p₃) (x₀ + 2 * b) ≤
      (H : ℝ) * (∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
          oddEulerProd (z₃ p₁ p₂ p₃) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) +
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), (2 : ℝ) ^ (z₃ p₁ p₂ p₃ - 2) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p₁ hp₁
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p₂ hp₂
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p₃ hp₃
    have hp₁_mem := mem_oddPrimesIn.mp hp₁
    have hp₂_mem := mem_oddPrimesIn.mp hp₂
    have hp₃_mem := mem_oddPrimesIn.mp hp₃
    have hp₁_odd : Odd p₁ := hp₁_mem.2.2.1.odd_of_ne_two hp₁_mem.2.2.2
    have hp₂_odd : Odd p₂ := hp₂_mem.2.2.1.odd_of_ne_two hp₂_mem.2.2.2
    have hp₃_odd : Odd p₃ := hp₃_mem.2.2.1.odd_of_ne_two hp₃_mem.2.2.2
    have habs := abs_sum_oddSieveTerm_sub_le (d := p₁ * p₂ * p₃) (H := H) (x₀ := x₀)
      ((hp₁_odd.mul hp₂_odd).mul hp₃_odd) (z₃ p₁ p₂ p₃) (hz₃_low p₁ hp₁ p₂ hp₂ p₃ hp₃)
    have h1 : ((H : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) * oddEulerProd (z₃ p₁ p₂ p₃) =
        (H : ℝ) * (oddEulerProd (z₃ p₁ p₂ p₃) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) := by ring
    linarith [(abs_le.mp habs).2]
  have hdef := oddEulerProd_depth3_deficit_identity hZ₀ hle z₁ hz₁_low z₃
  have hdef_H : (H : ℝ) *
      (oddEulerProd Z₀ -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, oddEulerProd Z₀ / (p₁ : ℝ) +
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          oddEulerProd Z₀ / ((p₁ * p₂ : ℕ) : ℝ) -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
            oddEulerProd (z₃ p₁ p₂ p₃) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) =
      (H : ℝ) *
      (oddEulerProd z -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
            (oddEulerProd (z₃ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) := by
    rw [hdef]
  linarith

/-- Cardinality bound `(oddPrimesIn a b).card ≤ b`. -/
lemma card_oddPrimesIn_le (a b : ℕ) : (oddPrimesIn a b).card ≤ b := by
  unfold oddPrimesIn
  calc ((Finset.Ioc a b).filter (fun p => p.Prime ∧ p ≠ 2)).card
      ≤ (Finset.Ioc a b).card := Finset.card_filter_le _ _
    _ = b - a := Nat.card_Ioc a b
    _ ≤ b := Nat.sub_le b a

/-- Every Depth-3 node `(p₁, p₂, p₃)` with `p₁ ≤ z`, `p₁ * (z₁ p₁) ^ 3 ≤ D`, `p₂ ≤ z₁ p₁`, and
`p₃ ≤ p₂ - 1` satisfies `(p₁ * p₂ * p₃) ^ 3 ≤ z * D ^ 2`. -/
theorem depth3_node_cube_le {Z₀ z D p₁ p₂ p₃ : ℕ} {z₁ : ℕ → ℕ}
    (hp₁ : p₁ ∈ oddPrimesIn Z₀ z)
    (hD : p₁ * (z₁ p₁) ^ 3 ≤ D)
    (hp₂ : p₂ ∈ oddPrimesIn Z₀ (z₁ p₁))
    (hp₃ : p₃ ∈ oddPrimesIn Z₀ (p₂ - 1)) :
    (p₁ * p₂ * p₃) ^ 3 ≤ z * D ^ 2 := by
  have hp₁_le : p₁ ≤ z := (mem_oddPrimesIn.mp hp₁).2.1
  have hp₂_le : p₂ ≤ z₁ p₁ := (mem_oddPrimesIn.mp hp₂).2.1
  have hp₃_le : p₃ ≤ p₂ - 1 := (mem_oddPrimesIn.mp hp₃).2.1
  have hp₃_le_p₂ : p₃ ≤ p₂ := by omega
  have hp₁p₂_cube : p₁ * p₂ ^ 3 ≤ D := by
    calc p₁ * p₂ ^ 3
        ≤ p₁ * (z₁ p₁) ^ 3 := Nat.mul_le_mul_left p₁ (Nat.pow_le_pow_left hp₂_le 3)
      _ ≤ D := hD
  exact tree_cubic_step_bound hp₁_le hp₁p₂_cube hp₃_le_p₂

/-- Combined Depth-3 Buchstab positivity criterion for `∃ b ∈ Finset.range H, (x₀ + 2 * b).Coprime n`:
if the Depth-3 main term `H * (oddEulerProd z - def₁ - def₃)` strictly exceeds the prime tail
`k * (H * oddEulerProd Z₀ / z + 2 ^ (Z₀ - 2))` plus the Depth-3 remainder, then every progression
`x₀ + 2 * b` (`b < H`, `Odd x₀`) contains an element coprime to `n`, and therefore every integer
interval `[a, a + 2 * H + 1)` contains an element coprime to `n`. -/
theorem exists_coprime_int_of_depth3_main_term_gt {n k H Z₀ z : ℕ}
    (hn : 0 < n) (hk : n.primeFactors.card ≤ k)
    (hZ₀ : 2 ≤ Z₀) (hle : Z₀ ≤ z)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, Z₀ ≤ z₁ p₁)
    (hz₁_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, z₁ p₁ ≤ p₁ - 1)
    (z₃ : ℕ → ℕ → ℕ → ℕ)
    (hz₃_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∀ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), 2 ≤ z₃ p₁ p₂ p₃)
    (hz₃_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∀ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), z₃ p₁ p₂ p₃ ≤ p₃ - 1)
    (hmain :
      (k : ℝ) * ((H : ℝ) * oddEulerProd Z₀ / (z : ℝ) + (2 : ℝ) ^ (Z₀ - 2)) +
      ((2 : ℝ) ^ (Z₀ - 2) +
        ∑ _p₁ ∈ oddPrimesIn Z₀ z, (2 : ℝ) ^ (Z₀ - 2) +
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ _p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), (2 : ℝ) ^ (Z₀ - 2) +
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), (2 : ℝ) ^ (z₃ p₁ p₂ p₃ - 2)) <
      (H : ℝ) *
        (oddEulerProd z -
          ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) -
          ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
            ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
              (oddEulerProd (z₃ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) / ((p₁ * p₂ * p₃ : ℕ) : ℝ))) :
    ∀ a : ℤ, ∃ i : ℕ, i < 2 * H + 1 ∧ (a + i).natAbs.Coprime n := by
  apply exists_coprime_int_of_odd_nat hn
  intro x₀ hx₀
  apply exists_coprime_of_sum_oddCoprimeInd_gt hn hk hx₀ hZ₀ hle
  have hlow := sum_oddCoprimeInd_depth3_lower (x₀ := x₀) (H := H)
    hZ₀ hle z₁ hz₁_low hz₁_high z₃ hz₃_low hz₃_high
  linarith

/-- For each `p₁`, the number of Depth-3 pairs `(p₂, p₃)` with `p₂ ∈ oddPrimesIn Z₀ (z₁ p₁)` and
`p₃ ∈ oddPrimesIn Z₀ (p₂ - 1)` is bounded by `((z₁ p₁) ^ 2 : ℝ)`. -/
lemma sum_depth3_pairs_le_sq (Z₀ : ℕ) (z₁ : ℕ → ℕ) (p₁ : ℕ) :
    ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), ∑ _p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), (1 : ℝ) ≤
      ((z₁ p₁ : ℝ) ^ 2) := by
  have hinner : ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∑ _p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), (1 : ℝ) ≤ (z₁ p₁ : ℝ) := by
    intro p₂ hp₂
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hp₂_le : p₂ ≤ z₁ p₁ := (mem_oddPrimesIn.mp hp₂).2.1
    have hcard : (oddPrimesIn Z₀ (p₂ - 1)).card ≤ z₁ p₁ :=
      le_trans (card_oddPrimesIn_le Z₀ (p₂ - 1)) (by omega)
    exact_mod_cast hcard
  calc ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), ∑ _p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), (1 : ℝ)
      ≤ ∑ _p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), (z₁ p₁ : ℝ) := Finset.sum_le_sum hinner
    _ = ((oddPrimesIn Z₀ (z₁ p₁)).card : ℝ) * (z₁ p₁ : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (z₁ p₁ : ℝ) * (z₁ p₁ : ℝ) := by
      have hcard : ((oddPrimesIn Z₀ (z₁ p₁)).card : ℝ) ≤ (z₁ p₁ : ℝ) := by
        exact_mod_cast card_oddPrimesIn_le Z₀ (z₁ p₁)
      exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)
    _ = (z₁ p₁ : ℝ) ^ 2 := by ring

/-- Explicit remainder bound for the Depth-3 Buchstab expansion when `z₃ p₁ p₂ p₃ ≤ Z_max`. -/
theorem depth3_remainder_le {Z₀ z Z_max : ℕ} (z₁ : ℕ → ℕ) (z₃ : ℕ → ℕ → ℕ → ℕ)
    (hz₃_max : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∀ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), z₃ p₁ p₂ p₃ ≤ Z_max) :
    (2 : ℝ) ^ (Z₀ - 2) +
      ∑ _p₁ ∈ oddPrimesIn Z₀ z, (2 : ℝ) ^ (Z₀ - 2) +
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ _p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), (2 : ℝ) ^ (Z₀ - 2) +
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), (2 : ℝ) ^ (z₃ p₁ p₂ p₃ - 2) ≤
    (1 + (z : ℝ) + ∑ p₁ ∈ oddPrimesIn Z₀ z, (z₁ p₁ : ℝ)) * (2 : ℝ) ^ (Z₀ - 2) +
      (∑ p₁ ∈ oddPrimesIn Z₀ z, (z₁ p₁ : ℝ) ^ 2) * (2 : ℝ) ^ (Z_max - 2) := by
  have h1 : ∑ _p₁ ∈ oddPrimesIn Z₀ z, (2 : ℝ) ^ (Z₀ - 2) ≤ (z : ℝ) * (2 : ℝ) ^ (Z₀ - 2) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((oddPrimesIn Z₀ z).card : ℝ) ≤ (z : ℝ) := by
      exact_mod_cast card_oddPrimesIn_le Z₀ z
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have h2 : ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ _p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), (2 : ℝ) ^ (Z₀ - 2) ≤
      (∑ p₁ ∈ oddPrimesIn Z₀ z, (z₁ p₁ : ℝ)) * (2 : ℝ) ^ (Z₀ - 2) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p₁ _
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((oddPrimesIn Z₀ (z₁ p₁)).card : ℝ) ≤ (z₁ p₁ : ℝ) := by
      exact_mod_cast card_oddPrimesIn_le Z₀ (z₁ p₁)
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have h3 : ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), (2 : ℝ) ^ (z₃ p₁ p₂ p₃ - 2) ≤
      (∑ p₁ ∈ oddPrimesIn Z₀ z, (z₁ p₁ : ℝ) ^ 2) * (2 : ℝ) ^ (Z_max - 2) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p₁ hp₁
    have hpow : ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), (2 : ℝ) ^ (z₃ p₁ p₂ p₃ - 2) ≤
        ∑ _p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), (1 : ℝ) * (2 : ℝ) ^ (Z_max - 2) := by
      intro p₂ hp₂
      apply Finset.sum_le_sum
      intro p₃ hp₃
      rw [one_mul]
      have hle_max : z₃ p₁ p₂ p₃ - 2 ≤ Z_max - 2 :=
        Nat.sub_le_sub_right (hz₃_max p₁ hp₁ p₂ hp₂ p₃ hp₃) 2
      exact pow_le_pow_right₀ (by norm_num) hle_max
    calc ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), (2 : ℝ) ^ (z₃ p₁ p₂ p₃ - 2)
        ≤ ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), ∑ _p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
            (1 : ℝ) * (2 : ℝ) ^ (Z_max - 2) := Finset.sum_le_sum hpow
      _ = (∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), ∑ _p₃ ∈ oddPrimesIn Z₀ (p₂ - 1), (1 : ℝ)) *
            (2 : ℝ) ^ (Z_max - 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun p₂ _ => ?_)
          rw [Finset.sum_mul]
      _ ≤ ((z₁ p₁ : ℝ) ^ 2) * (2 : ℝ) ^ (Z_max - 2) :=
          mul_le_mul_of_nonneg_right (sum_depth3_pairs_le_sq Z₀ z₁ p₁) (by positivity)
  linarith

/-- Bridge from the Depth-3 Buchstab positivity condition for `k ≥ K₀` to the unconditional
quadratic Jacobsthal bound for all `k > 0`. -/
theorem exists_quad_bound_of_depth3_sieve (K₀ C₁ : ℕ) (hK₀ : 1 ≤ K₀)
    (Z₀ z : ℕ → ℕ) (z₁ : ℕ → ℕ → ℕ) (z₃ : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hZ₀ : ∀ k, K₀ ≤ k → 2 ≤ Z₀ k)
    (hle : ∀ k, K₀ ≤ k → Z₀ k ≤ z k)
    (hz₁_low : ∀ k, K₀ ≤ k → ∀ p₁ ∈ oddPrimesIn (Z₀ k) (z k), Z₀ k ≤ z₁ k p₁)
    (hz₁_high : ∀ k, K₀ ≤ k → ∀ p₁ ∈ oddPrimesIn (Z₀ k) (z k), z₁ k p₁ ≤ p₁ - 1)
    (hz₃_low : ∀ k, K₀ ≤ k → ∀ p₁ ∈ oddPrimesIn (Z₀ k) (z k),
      ∀ p₂ ∈ oddPrimesIn (Z₀ k) (z₁ k p₁), ∀ p₃ ∈ oddPrimesIn (Z₀ k) (p₂ - 1),
        2 ≤ z₃ k p₁ p₂ p₃)
    (hz₃_high : ∀ k, K₀ ≤ k → ∀ p₁ ∈ oddPrimesIn (Z₀ k) (z k),
      ∀ p₂ ∈ oddPrimesIn (Z₀ k) (z₁ k p₁), ∀ p₃ ∈ oddPrimesIn (Z₀ k) (p₂ - 1),
        z₃ k p₁ p₂ p₃ ≤ p₃ - 1)
    (hmain : ∀ k, K₀ ≤ k →
      (k : ℝ) * (((C₁ * k ^ 2 : ℕ) : ℝ) * oddEulerProd (Z₀ k) / (z k : ℝ) + (2 : ℝ) ^ (Z₀ k - 2)) +
      ((2 : ℝ) ^ (Z₀ k - 2) +
        ∑ _p₁ ∈ oddPrimesIn (Z₀ k) (z k), (2 : ℝ) ^ (Z₀ k - 2) +
        ∑ p₁ ∈ oddPrimesIn (Z₀ k) (z k), ∑ _p₂ ∈ oddPrimesIn (Z₀ k) (z₁ k p₁), (2 : ℝ) ^ (Z₀ k - 2) +
        ∑ p₁ ∈ oddPrimesIn (Z₀ k) (z k), ∑ p₂ ∈ oddPrimesIn (Z₀ k) (z₁ k p₁),
          ∑ p₃ ∈ oddPrimesIn (Z₀ k) (p₂ - 1), (2 : ℝ) ^ (z₃ k p₁ p₂ p₃ - 2)) <
      ((C₁ * k ^ 2 : ℕ) : ℝ) *
        (oddEulerProd (z k) -
          ∑ p₁ ∈ oddPrimesIn (Z₀ k) (z k), (oddEulerProd (z₁ k p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) -
          ∑ p₁ ∈ oddPrimesIn (Z₀ k) (z k), ∑ p₂ ∈ oddPrimesIn (Z₀ k) (z₁ k p₁),
            ∑ p₃ ∈ oddPrimesIn (Z₀ k) (p₂ - 1),
              (oddEulerProd (z₃ k p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) / ((p₁ * p₂ * p₃ : ℕ) : ℝ))) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      ∃ m : ℕ, m ≤ C * k ^ 2 ∧ ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
        ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n := by
  apply exists_quad_bound_of_large_k K₀ (2 * C₁ + 1)
  intro k hk n hn hcard a
  obtain ⟨i, hi_lt, hcop⟩ := exists_coprime_int_of_depth3_main_term_gt (H := C₁ * k ^ 2)
    hn hcard (hZ₀ k hk) (hle k hk) (z₁ k) (hz₁_low k hk) (hz₁_high k hk)
    (z₃ k) (hz₃_low k hk) (hz₃_high k hk) (hmain k hk) a
  have hk2 : 1 ≤ k ^ 2 := by
    have hk1 : 1 ≤ k := le_trans hK₀ hk
    nlinarith
  refine ⟨i, ?_, hcop⟩
  calc i < 2 * (C₁ * k ^ 2) + 1 := hi_lt
    _ ≤ 2 * C₁ * k ^ 2 + k ^ 2 := by linarith
    _ = (2 * C₁ + 1) * k ^ 2 := by ring

/-- Support of Selberg's sieve of level `R`: divisors of `oddPrimorial R` in `[1, R]`. -/
def selbergSupport (R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter (fun e => e ∣ oddPrimorial R)

lemma one_mem_selbergSupport {R : ℕ} (hR : 1 ≤ R) : 1 ∈ selbergSupport R := by
  simp [selbergSupport, hR]

/-- Pointwise Selberg upper-bound sieve inequality:
for any `R ≥ 1` and any real weights `lam : ℕ → ℝ` with `lam 1 = 1`,
`oddCoprimeInd w R ≤ (∑ e ∈ selbergSupport R, if e ∣ w then lam e else 0) ^ 2`. -/
theorem oddCoprimeInd_le_selberg_sq {w R : ℕ} (hR : 1 ≤ R)
    (lam : ℕ → ℝ) (hlam1 : lam 1 = 1) :
    oddCoprimeInd w R ≤
      (∑ e ∈ selbergSupport R, if e ∣ w then lam e else 0) ^ 2 := by
  unfold oddCoprimeInd
  split_ifs with hcop
  · have hsum : (∑ e ∈ selbergSupport R, if e ∣ w then lam e else 0) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp [hlam1]
      · intro e he he1
        rw [selbergSupport, Finset.mem_filter, Finset.mem_Icc] at he
        have hnot_dvd : ¬(e ∣ w) := by
          intro hew
          have he_dvd_gcd : e ∣ w.gcd (oddPrimorial R) := Nat.dvd_gcd hew he.2
          rw [hcop.gcd_eq_one] at he_dvd_gcd
          exact he1 (Nat.eq_one_of_dvd_one he_dvd_gcd)
        rw [if_neg hnot_dvd]
      · intro hnot
        exact absurd (one_mem_selbergSupport hR) hnot
    rw [hsum]
    norm_num
  · exact sq_nonneg _

/-- Active Depth-3 Collapse lower bound: collapsing all inactive Depth-3 children
`p₃ ∈ oddPrimesIn Z₀ (z₂ p₁ p₂)` into `oddSieveTerm (p₁ * p₂) (z₂ p₁ p₂) x` leaves only active
Depth-3 nodes `p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1)`. -/
theorem oddSieveTerm_depth3_active_lower {x Z₀ z : ℕ} (hZ₀ : 2 ≤ Z₀) (hle : Z₀ ≤ z)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, Z₀ ≤ z₁ p₁)
    (hz₁_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, z₁ p₁ ≤ p₁ - 1)
    (z₂ : ℕ → ℕ → ℕ)
    (hz₂_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), 2 ≤ z₂ p₁ p₂)
    (hz₂_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), z₂ p₁ p₂ ≤ p₂ - 1)
    (z₃ : ℕ → ℕ → ℕ → ℕ)
    (hz₃_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∀ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1), 2 ≤ z₃ p₁ p₂ p₃)
    (hz₃_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∀ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1), z₃ p₁ p₂ p₃ ≤ p₃ - 1) :
    oddSieveTerm 1 Z₀ x -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, oddSieveTerm p₁ Z₀ x +
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddSieveTerm (p₁ * p₂) (z₂ p₁ p₂) x -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
          oddSieveTerm (p₁ * p₂ * p₃) (z₃ p₁ p₂ p₃) x ≤
      oddSieveTerm 1 z x := by
  have h2 := oddSieveTerm_depth2_lower (x := x) hZ₀ hle z₁ hz₁_low hz₁_high
  have hstep2 : ∀ p₁ ∈ oddPrimesIn Z₀ z,
      ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), oddSieveTerm (p₁ * p₂) (z₂ p₁ p₂) x -
        ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
          oddSieveTerm (p₁ * p₂ * p₃) (z₃ p₁ p₂ p₃) x ≤
      ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), oddSieveTerm (p₁ * p₂) (p₂ - 1) x := by
    intro p₁ hp₁
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p₂ hp₂
    have hp₁_pos : 0 < p₁ := (mem_oddPrimesIn.mp hp₁).2.2.1.pos
    have hp₂_gt : Z₀ < p₂ := (mem_oddPrimesIn.mp hp₂).1
    have hp₁p₂_pos : 0 < p₁ * p₂ := mul_pos hp₁_pos (by omega)
    have hup := oddSieveTerm_upper_step (d := p₁ * p₂) (x := x) hp₁p₂_pos
      (hz₂_low p₁ hp₁ p₂ hp₂) (hz₂_high p₁ hp₁ p₂ hp₂)
      (z₃ p₁ p₂) (hz₃_low p₁ hp₁ p₂ hp₂) (hz₃_high p₁ hp₁ p₂ hp₂)
    linarith
  have hsum_step2 := Finset.sum_le_sum hstep2
  rw [Finset.sum_sub_distrib] at hsum_step2
  linarith

/-- Exact Active Depth-3 Discrete Deficit Identity:
When inactive Depth-3 children `p₃ ∈ oddPrimesIn Z₀ (z₂ p₁ p₂)` are collapsed into Depth 2,
the alternating Euler-product main term telescopes identically to `oddEulerProd z - def₁ - def₃_active`. -/
theorem oddEulerProd_depth3_active_deficit_identity {Z₀ z : ℕ} (hZ₀ : 2 ≤ Z₀) (hle : Z₀ ≤ z)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, Z₀ ≤ z₁ p₁)
    (z₂ : ℕ → ℕ → ℕ)
    (hz₂_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), 2 ≤ z₂ p₁ p₂)
    (hz₂_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), z₂ p₁ p₂ ≤ p₂ - 1)
    (z₃ : ℕ → ℕ → ℕ → ℕ) :
    oddEulerProd Z₀ -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, oddEulerProd Z₀ / (p₁ : ℝ) +
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddEulerProd (z₂ p₁ p₂) / ((p₁ * p₂ : ℕ) : ℝ) -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
          oddEulerProd (z₃ p₁ p₂ p₃) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) =
    oddEulerProd z -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
          (oddEulerProd (z₃ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) := by
  have htele0 : oddEulerProd Z₀ - oddEulerProd z =
      ∑ p₁ ∈ oddPrimesIn Z₀ z, oddEulerProd (p₁ - 1) / (p₁ : ℝ) :=
    (sum_oddEulerProd_div_eq_sub hZ₀ hle).symm
  have htele1 : ∀ p₁ ∈ oddPrimesIn Z₀ z,
      ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), oddEulerProd (p₂ - 1) / ((p₁ * p₂ : ℕ) : ℝ) =
        (oddEulerProd Z₀ - oddEulerProd (z₁ p₁)) / (p₁ : ℝ) := by
    intro p₁ hp₁
    have h := sum_oddEulerProd_div_eq_sub hZ₀ (hz₁_low p₁ hp₁)
    have hrew : ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddEulerProd (p₂ - 1) / ((p₁ * p₂ : ℕ) : ℝ) =
          (1 / (p₁ : ℝ)) * (oddEulerProd (p₂ - 1) / (p₂ : ℝ)) := by
      intro p₂ _; push_cast; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, h]
    ring
  have htele2 : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
        oddEulerProd (p₃ - 1) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) =
        (oddEulerProd (z₂ p₁ p₂) - oddEulerProd (p₂ - 1)) / ((p₁ * p₂ : ℕ) : ℝ) := by
    intro p₁ hp₁ p₂ hp₂
    have h := sum_oddEulerProd_div_eq_sub (hz₂_low p₁ hp₁ p₂ hp₂) (hz₂_high p₁ hp₁ p₂ hp₂)
    have hrew : ∀ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
        oddEulerProd (p₃ - 1) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) =
          (1 / ((p₁ * p₂ : ℕ) : ℝ)) * (oddEulerProd (p₃ - 1) / (p₃ : ℝ)) := by
      intro p₃ _; push_cast; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, h]
    ring
  have hsplit3 : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
        oddEulerProd (z₃ p₁ p₂ p₃) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) =
      (oddEulerProd (z₂ p₁ p₂) - oddEulerProd (p₂ - 1)) / ((p₁ * p₂ : ℕ) : ℝ) +
        ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
          (oddEulerProd (z₃ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) := by
    intro p₁ hp₁ p₂ hp₂
    rw [← htele2 p₁ hp₁ p₂ hp₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p₃ _ => ?_)
    ring
  have hsum3 : ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
        oddEulerProd (z₃ p₁ p₂ p₃) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) =
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        (oddEulerProd (z₂ p₁ p₂) - oddEulerProd (p₂ - 1)) / ((p₁ * p₂ : ℕ) : ℝ) +
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
          (oddEulerProd (z₃ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p₁ hp₁ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p₂ hp₂ => hsplit3 p₁ hp₁ p₂ hp₂)
  have hcomb2 : ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddEulerProd (z₂ p₁ p₂) / ((p₁ * p₂ : ℕ) : ℝ) -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        (oddEulerProd (z₂ p₁ p₂) - oddEulerProd (p₂ - 1)) / ((p₁ * p₂ : ℕ) : ℝ) =
      ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd Z₀ - oddEulerProd (z₁ p₁)) / (p₁ : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p₁ hp₁ => ?_)
    rw [← htele1 p₁ hp₁, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p₂ _ => ?_)
    ring
  have hcomb1 : oddEulerProd Z₀ -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, oddEulerProd Z₀ / (p₁ : ℝ) +
      ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd Z₀ - oddEulerProd (z₁ p₁)) / (p₁ : ℝ) =
      oddEulerProd z -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) := by
    have hdiff : ∑ p₁ ∈ oddPrimesIn Z₀ z, oddEulerProd Z₀ / (p₁ : ℝ) -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd Z₀ - oddEulerProd (z₁ p₁)) / (p₁ : ℝ) =
        ∑ p₁ ∈ oddPrimesIn Z₀ z, oddEulerProd (p₁ - 1) / (p₁ : ℝ) +
          ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p₁ _ => ?_)
      ring
    linarith [htele0, hdiff]
  linarith [hsum3, hcomb2, hcomb1]

/-- Interval lower bound for `∑_{b < H} oddCoprimeInd (x₀ + 2 * b) z` via the Active Depth-3
Collapse and `oddEulerProd_depth3_active_deficit_identity`. -/
theorem sum_oddCoprimeInd_depth3_active_lower {x₀ H Z₀ z : ℕ} (hZ₀ : 2 ≤ Z₀) (hle : Z₀ ≤ z)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, Z₀ ≤ z₁ p₁)
    (hz₁_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, z₁ p₁ ≤ p₁ - 1)
    (z₂ : ℕ → ℕ → ℕ)
    (hz₂_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), 2 ≤ z₂ p₁ p₂)
    (hz₂_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), z₂ p₁ p₂ ≤ p₂ - 1)
    (z₃ : ℕ → ℕ → ℕ → ℕ)
    (hz₃_low : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∀ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1), 2 ≤ z₃ p₁ p₂ p₃)
    (hz₃_high : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
      ∀ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1), z₃ p₁ p₂ p₃ ≤ p₃ - 1) :
    (H : ℝ) *
      (oddEulerProd z -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
            (oddEulerProd (z₃ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) -
      ((2 : ℝ) ^ (Z₀ - 2) +
        ∑ _p₁ ∈ oddPrimesIn Z₀ z, (2 : ℝ) ^ (Z₀ - 2) +
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), (2 : ℝ) ^ (z₂ p₁ p₂ - 2) +
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1), (2 : ℝ) ^ (z₃ p₁ p₂ p₃ - 2)) ≤
      ∑ b ∈ Finset.range H, oddCoprimeInd (x₀ + 2 * b) z := by
  have hpoint : ∀ b ∈ Finset.range H,
      oddSieveTerm 1 Z₀ (x₀ + 2 * b) -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, oddSieveTerm p₁ Z₀ (x₀ + 2 * b) +
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          oddSieveTerm (p₁ * p₂) (z₂ p₁ p₂) (x₀ + 2 * b) -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
            oddSieveTerm (p₁ * p₂ * p₃) (z₃ p₁ p₂ p₃) (x₀ + 2 * b) ≤
        oddCoprimeInd (x₀ + 2 * b) z := by
    intro b _
    have h := oddSieveTerm_depth3_active_lower (x := x₀ + 2 * b)
      hZ₀ hle z₁ hz₁_low hz₁_high z₂ hz₂_low hz₂_high z₃ hz₃_low hz₃_high
    have h1 : oddSieveTerm 1 z (x₀ + 2 * b) = oddCoprimeInd (x₀ + 2 * b) z := by
      unfold oddSieveTerm; simp
    rwa [h1] at h
  have hsum_point := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_point
  have hrem0 : (H : ℝ) * oddEulerProd Z₀ - (2 : ℝ) ^ (Z₀ - 2) ≤
      ∑ b ∈ Finset.range H, oddSieveTerm 1 Z₀ (x₀ + 2 * b) := by
    have habs := abs_sum_oddSieveTerm_sub_le (d := 1) (H := H) (x₀ := x₀) odd_one Z₀ hZ₀
    have h1 : ((H : ℝ) / (1 : ℝ)) * oddEulerProd Z₀ = (H : ℝ) * oddEulerProd Z₀ := by ring
    linarith [(abs_le.mp habs).1]
  have hrem1 : ∑ b ∈ Finset.range H, ∑ p₁ ∈ oddPrimesIn Z₀ z, oddSieveTerm p₁ Z₀ (x₀ + 2 * b) ≤
      (H : ℝ) * (∑ p₁ ∈ oddPrimesIn Z₀ z, oddEulerProd Z₀ / (p₁ : ℝ)) +
        ∑ _p₁ ∈ oddPrimesIn Z₀ z, (2 : ℝ) ^ (Z₀ - 2) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p₁ hp₁
    have hp₁_mem := mem_oddPrimesIn.mp hp₁
    have hp₁_odd : Odd p₁ := hp₁_mem.2.2.1.odd_of_ne_two hp₁_mem.2.2.2
    have habs := abs_sum_oddSieveTerm_sub_le (d := p₁) (H := H) (x₀ := x₀) hp₁_odd Z₀ hZ₀
    have h1 : ((H : ℝ) / (p₁ : ℝ)) * oddEulerProd Z₀ = (H : ℝ) * (oddEulerProd Z₀ / (p₁ : ℝ)) := by ring
    linarith [(abs_le.mp habs).2]
  have hrem2 : (H : ℝ) * (∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddEulerProd (z₂ p₁ p₂) / ((p₁ * p₂ : ℕ) : ℝ)) -
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), (2 : ℝ) ^ (z₂ p₁ p₂ - 2) ≤
      ∑ b ∈ Finset.range H, ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddSieveTerm (p₁ * p₂) (z₂ p₁ p₂) (x₀ + 2 * b) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p₁ hp₁
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p₂ hp₂
    have hp₁_mem := mem_oddPrimesIn.mp hp₁
    have hp₂_mem := mem_oddPrimesIn.mp hp₂
    have hp₁_odd : Odd p₁ := hp₁_mem.2.2.1.odd_of_ne_two hp₁_mem.2.2.2
    have hp₂_odd : Odd p₂ := hp₂_mem.2.2.1.odd_of_ne_two hp₂_mem.2.2.2
    have habs := abs_sum_oddSieveTerm_sub_le (d := p₁ * p₂) (H := H) (x₀ := x₀)
      (hp₁_odd.mul hp₂_odd) (z₂ p₁ p₂) (hz₂_low p₁ hp₁ p₂ hp₂)
    have h1 : ((H : ℝ) / ((p₁ * p₂ : ℕ) : ℝ)) * oddEulerProd (z₂ p₁ p₂) =
        (H : ℝ) * (oddEulerProd (z₂ p₁ p₂) / ((p₁ * p₂ : ℕ) : ℝ)) := by ring
    linarith [(abs_le.mp habs).1]
  have hrem3 : ∑ b ∈ Finset.range H, ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
          oddSieveTerm (p₁ * p₂ * p₃) (z₃ p₁ p₂ p₃) (x₀ + 2 * b) ≤
      (H : ℝ) * (∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
          oddEulerProd (z₃ p₁ p₂ p₃) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) +
      ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1), (2 : ℝ) ^ (z₃ p₁ p₂ p₃ - 2) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p₁ hp₁
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p₂ hp₂
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p₃ hp₃
    have hp₁_mem := mem_oddPrimesIn.mp hp₁
    have hp₂_mem := mem_oddPrimesIn.mp hp₂
    have hp₃_mem := mem_oddPrimesIn.mp hp₃
    have hp₁_odd : Odd p₁ := hp₁_mem.2.2.1.odd_of_ne_two hp₁_mem.2.2.2
    have hp₂_odd : Odd p₂ := hp₂_mem.2.2.1.odd_of_ne_two hp₂_mem.2.2.2
    have hp₃_odd : Odd p₃ := hp₃_mem.2.2.1.odd_of_ne_two hp₃_mem.2.2.2
    have habs := abs_sum_oddSieveTerm_sub_le (d := p₁ * p₂ * p₃) (H := H) (x₀ := x₀)
      ((hp₁_odd.mul hp₂_odd).mul hp₃_odd) (z₃ p₁ p₂ p₃) (hz₃_low p₁ hp₁ p₂ hp₂ p₃ hp₃)
    have h1 : ((H : ℝ) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) * oddEulerProd (z₃ p₁ p₂ p₃) =
        (H : ℝ) * (oddEulerProd (z₃ p₁ p₂ p₃) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) := by ring
    linarith [(abs_le.mp habs).2]
  have hdef := oddEulerProd_depth3_active_deficit_identity hZ₀ hle z₁ hz₁_low z₂ hz₂_low hz₂_high z₃
  have hdef_H : (H : ℝ) *
      (oddEulerProd Z₀ -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, oddEulerProd Z₀ / (p₁ : ℝ) +
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          oddEulerProd (z₂ p₁ p₂) / ((p₁ * p₂ : ℕ) : ℝ) -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
            oddEulerProd (z₃ p₁ p₂ p₃) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) =
      (H : ℝ) *
      (oddEulerProd z -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) -
        ∑ p₁ ∈ oddPrimesIn Z₀ z, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          ∑ p₃ ∈ oddPrimesIn (z₂ p₁ p₂) (p₂ - 1),
            (oddEulerProd (z₃ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) / ((p₁ * p₂ * p₃ : ℕ) : ℝ)) := by
    rw [hdef]
  linarith

/-- Piecewise-constant Depth-1 cutoff: `p₁ - 1` for `p₁ ≤ P₀` and `min (p₁ - 1) Q₀` for `p₁ > P₀`. -/
def piecewiseZ1 (P₀ Q₀ p₁ : ℕ) : ℕ :=
  if p₁ ≤ P₀ then p₁ - 1 else min (p₁ - 1) Q₀

/-- Piecewise-constant Depth-3 cutoff: `min (p₃ - 1) R₀`. -/
def piecewiseZ3 (R₀ _p₁ _p₂ p₃ : ℕ) : ℕ :=
  min (p₃ - 1) R₀

lemma piecewiseZ1_low {Z₀ P₀ Q₀ z p₁ : ℕ} (hZ₀_Q₀ : Z₀ ≤ Q₀)
    (hp₁ : p₁ ∈ oddPrimesIn Z₀ z) :
    Z₀ ≤ piecewiseZ1 P₀ Q₀ p₁ := by
  have hp₁_gt : Z₀ < p₁ := (mem_oddPrimesIn.mp hp₁).1
  unfold piecewiseZ1
  split_ifs
  · omega
  · exact le_min (by omega) hZ₀_Q₀

lemma piecewiseZ1_high (P₀ Q₀ p₁ : ℕ) :
    piecewiseZ1 P₀ Q₀ p₁ ≤ p₁ - 1 := by
  unfold piecewiseZ1
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma piecewiseZ1_le_P₀ {P₀ Q₀ p₁ : ℕ} (hQ₀_P₀ : Q₀ ≤ P₀) :
    piecewiseZ1 P₀ Q₀ p₁ ≤ P₀ := by
  unfold piecewiseZ1
  split_ifs with h
  · omega
  · exact le_trans (min_le_right _ _) hQ₀_P₀

lemma oddPrimesIn_mono_right {a b c : ℕ} (hbc : b ≤ c) :
    oddPrimesIn a b ⊆ oddPrimesIn a c := by
  intro p hp
  rw [mem_oddPrimesIn] at hp ⊢
  exact ⟨hp.1, le_trans hp.2.1 hbc, hp.2.2⟩

/-- Exact closed-form upper bound on the Depth-3 deficit for `piecewiseZ1 P₀ Q₀` and `piecewiseZ3 R₀`
(with zero Abel summation and zero multidimensional calculus):
`def₃ ≤ (V(R₀) - V(P₀)) * log (V(R₀) / V(z)) * (log (V(R₀) / V(P₀))) ^ 2`. -/
theorem piecewise_def3_le {Z₀ R₀ Q₀ P₀ z : ℕ}
    (hZ₀ : 2 ≤ Z₀) (hZR : Z₀ ≤ R₀) (hRQ : R₀ ≤ Q₀) (hQP : Q₀ ≤ P₀) (hPz : P₀ ≤ z) :
    ∑ p₁ ∈ oddPrimesIn Z₀ z,
      ∑ p₂ ∈ oddPrimesIn Z₀ (piecewiseZ1 P₀ Q₀ p₁),
        ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
          (oddEulerProd (piecewiseZ3 R₀ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) /
            ((p₁ * p₂ * p₃ : ℕ) : ℝ) ≤
    (oddEulerProd R₀ - oddEulerProd P₀) *
      Real.log (oddEulerProd R₀ / oddEulerProd z) *
      (Real.log (oddEulerProd R₀ / oddEulerProd P₀)) ^ 2 := by
  have hR2 : 2 ≤ R₀ := le_trans hZ₀ hZR
  have hRP : R₀ ≤ P₀ := le_trans hRQ hQP
  have hRz : R₀ ≤ z := le_trans hRP hPz
  have hVRP_nonneg : 0 ≤ oddEulerProd R₀ - oddEulerProd P₀ := by
    have := oddEulerProd_antitone hR2 hRP
    linarith
  set S_RP : ℝ := ∑ q ∈ oddPrimesIn R₀ P₀, (1 / (q : ℝ))
  have hS_RP_nonneg : 0 ≤ S_RP :=
    Finset.sum_nonneg (fun q _ => div_nonneg zero_le_one (Nat.cast_nonneg q))
  have hS_RP_le : S_RP ≤ Real.log (oddEulerProd R₀ / oddEulerProd P₀) :=
    sum_inv_oddPrimesIn_le_log_div hR2 hRP
  -- Step 1: Bound the inner p₃ sum for each p₁, p₂
  have hstep3 : ∀ p₁ ∈ oddPrimesIn Z₀ z, ∀ p₂ ∈ oddPrimesIn Z₀ (piecewiseZ1 P₀ Q₀ p₁),
      ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
        (oddEulerProd (piecewiseZ3 R₀ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) /
          ((p₁ * p₂ * p₃ : ℕ) : ℝ) ≤
      if R₀ < p₂ then
        (oddEulerProd R₀ - oddEulerProd P₀) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) * S_RP
      else 0 := by
    intro p₁ _ p₂ hp₂
    have hp₂_le_P₀ : p₂ ≤ P₀ :=
      le_trans (mem_oddPrimesIn.mp hp₂).2.1 (piecewiseZ1_le_P₀ hQP)
    split_ifs with hR_lt_p₂
    · have hZR' : Z₀ ≤ R₀ := hZR
      have hR_le_p₂m1 : R₀ ≤ p₂ - 1 := by omega
      rw [oddPrimesIn_union hZR' hR_le_p₂m1,
        Finset.sum_union (disjoint_oddPrimesIn Z₀ R₀ (p₂ - 1))]
      have hzero3 : ∑ p₃ ∈ oddPrimesIn Z₀ R₀,
          (oddEulerProd (piecewiseZ3 R₀ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) /
            ((p₁ * p₂ * p₃ : ℕ) : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro p₃ hp₃
        have hp₃_le : p₃ ≤ R₀ := (mem_oddPrimesIn.mp hp₃).2.1
        have hmin : piecewiseZ3 R₀ p₁ p₂ p₃ = p₃ - 1 := min_eq_left (by omega)
        simp [hmin]
      rw [hzero3, zero_add]
      have hterm3 : ∀ p₃ ∈ oddPrimesIn R₀ (p₂ - 1),
          (oddEulerProd (piecewiseZ3 R₀ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) /
            ((p₁ * p₂ * p₃ : ℕ) : ℝ) ≤
          ((oddEulerProd R₀ - oddEulerProd P₀) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ))) *
            (1 / (p₃ : ℝ)) := by
        intro p₃ hp₃
        have hp₃_mem := mem_oddPrimesIn.mp hp₃
        have hp₃_gt : R₀ < p₃ := hp₃_mem.1
        have hp₃_le : p₃ ≤ p₂ - 1 := hp₃_mem.2.1
        have hp₃m1_le_P₀ : p₃ - 1 ≤ P₀ := by omega
        have hp₃m1_ge_2 : 2 ≤ p₃ - 1 := by omega
        have hVP : oddEulerProd P₀ ≤ oddEulerProd (p₃ - 1) :=
          oddEulerProd_antitone hp₃m1_ge_2 hp₃m1_le_P₀
        have hVR : oddEulerProd (piecewiseZ3 R₀ p₁ p₂ p₃) = oddEulerProd R₀ := by
          have hmin : piecewiseZ3 R₀ p₁ p₂ p₃ = R₀ := min_eq_right (by omega)
          rw [hmin]
        have hnum : oddEulerProd (piecewiseZ3 R₀ p₁ p₂ p₃) - oddEulerProd (p₃ - 1) ≤
            oddEulerProd R₀ - oddEulerProd P₀ := by linarith
        have hdiv_eq : (oddEulerProd R₀ - oddEulerProd P₀) / ((p₁ * p₂ * p₃ : ℕ) : ℝ) =
            ((oddEulerProd R₀ - oddEulerProd P₀) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ))) *
              (1 / (p₃ : ℝ)) := by
          push_cast; ring
        rw [← hdiv_eq]
        exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
      calc ∑ p₃ ∈ oddPrimesIn R₀ (p₂ - 1),
            (oddEulerProd (piecewiseZ3 R₀ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) /
              ((p₁ * p₂ * p₃ : ℕ) : ℝ)
          ≤ ∑ p₃ ∈ oddPrimesIn R₀ (p₂ - 1),
              ((oddEulerProd R₀ - oddEulerProd P₀) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ))) *
                (1 / (p₃ : ℝ)) := Finset.sum_le_sum hterm3
        _ ≤ ∑ p₃ ∈ oddPrimesIn R₀ P₀,
              ((oddEulerProd R₀ - oddEulerProd P₀) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ))) *
                (1 / (p₃ : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
              (oddPrimesIn_mono_right (by omega : p₂ - 1 ≤ P₀))
            intro p₃ _ _
            positivity
        _ = (oddEulerProd R₀ - oddEulerProd P₀) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) * S_RP := by
            rw [← Finset.mul_sum]
    · have hzero3 : ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
          (oddEulerProd (piecewiseZ3 R₀ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) /
            ((p₁ * p₂ * p₃ : ℕ) : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro p₃ hp₃
        have hp₃_le : p₃ ≤ p₂ - 1 := (mem_oddPrimesIn.mp hp₃).2.1
        have hmin : piecewiseZ3 R₀ p₁ p₂ p₃ = p₃ - 1 := min_eq_left (by omega)
        simp [hmin]
      linarith
  -- Step 2: Bound the p₂ sum for each p₁
  have hstep2 : ∀ p₁ ∈ oddPrimesIn Z₀ z,
      ∑ p₂ ∈ oddPrimesIn Z₀ (piecewiseZ1 P₀ Q₀ p₁),
        ∑ p₃ ∈ oddPrimesIn Z₀ (p₂ - 1),
          (oddEulerProd (piecewiseZ3 R₀ p₁ p₂ p₃) - oddEulerProd (p₃ - 1)) /
            ((p₁ * p₂ * p₃ : ℕ) : ℝ) ≤
      if R₀ < p₁ then
        ((oddEulerProd R₀ - oddEulerProd P₀) * S_RP ^ 2) * (1 / (p₁ : ℝ))
      else 0 := by
    intro p₁ hp₁
    have hsum2 := Finset.sum_le_sum (hstep3 p₁ hp₁)
    split_ifs with hR_lt_p₁
    · by_cases hR_le_z1 : R₀ ≤ piecewiseZ1 P₀ Q₀ p₁
      · have hsum2_rhs :
            ∑ p₂ ∈ oddPrimesIn Z₀ (piecewiseZ1 P₀ Q₀ p₁),
              (if R₀ < p₂ then
                (oddEulerProd R₀ - oddEulerProd P₀) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) * S_RP
              else 0) =
            ∑ p₂ ∈ oddPrimesIn R₀ (piecewiseZ1 P₀ Q₀ p₁),
              ((oddEulerProd R₀ - oddEulerProd P₀) * (1 / (p₁ : ℝ)) * S_RP) * (1 / (p₂ : ℝ)) := by
          rw [oddPrimesIn_union hZR hR_le_z1,
            Finset.sum_union (disjoint_oddPrimesIn Z₀ R₀ (piecewiseZ1 P₀ Q₀ p₁))]
          have hzero2 : ∑ p₂ ∈ oddPrimesIn Z₀ R₀,
              (if R₀ < p₂ then
                (oddEulerProd R₀ - oddEulerProd P₀) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) * S_RP
              else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro p₂ hp₂
            have hp₂_le : p₂ ≤ R₀ := (mem_oddPrimesIn.mp hp₂).2.1
            have : ¬(R₀ < p₂) := by omega
            simp [this]
          rw [hzero2, zero_add]
          apply Finset.sum_congr rfl
          intro p₂ hp₂
          have hp₂_gt : R₀ < p₂ := (mem_oddPrimesIn.mp hp₂).1
          rw [if_pos hp₂_gt]
          ring
        rw [hsum2_rhs] at hsum2
        have hsub2 : ∑ p₂ ∈ oddPrimesIn R₀ (piecewiseZ1 P₀ Q₀ p₁),
              ((oddEulerProd R₀ - oddEulerProd P₀) * (1 / (p₁ : ℝ)) * S_RP) * (1 / (p₂ : ℝ)) ≤
            ∑ p₂ ∈ oddPrimesIn R₀ P₀,
              ((oddEulerProd R₀ - oddEulerProd P₀) * (1 / (p₁ : ℝ)) * S_RP) * (1 / (p₂ : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
            (oddPrimesIn_mono_right (piecewiseZ1_le_P₀ hQP))
          intro p₂ _ _
          positivity
        rw [← Finset.mul_sum, ← Finset.mul_sum] at hsub2
        rw [← Finset.mul_sum] at hsum2
        have hring2 : ((oddEulerProd R₀ - oddEulerProd P₀) * (1 / (p₁ : ℝ)) * S_RP) * S_RP =
            ((oddEulerProd R₀ - oddEulerProd P₀) * S_RP ^ 2) * (1 / (p₁ : ℝ)) := by ring
        linarith
      · have hzero2 : ∑ p₂ ∈ oddPrimesIn Z₀ (piecewiseZ1 P₀ Q₀ p₁),
            (if R₀ < p₂ then
              (oddEulerProd R₀ - oddEulerProd P₀) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) * S_RP
            else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro p₂ hp₂
          have hp₂_le : p₂ ≤ piecewiseZ1 P₀ Q₀ p₁ := (mem_oddPrimesIn.mp hp₂).2.1
          have : ¬(R₀ < p₂) := by omega
          simp [this]
        have hnonneg_rhs : 0 ≤ ((oddEulerProd R₀ - oddEulerProd P₀) * S_RP ^ 2) * (1 / (p₁ : ℝ)) := by
          positivity
        linarith
    · have hzero2 : ∑ p₂ ∈ oddPrimesIn Z₀ (piecewiseZ1 P₀ Q₀ p₁),
          (if R₀ < p₂ then
            (oddEulerProd R₀ - oddEulerProd P₀) * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) * S_RP
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro p₂ hp₂
        have hp₂_le : p₂ ≤ piecewiseZ1 P₀ Q₀ p₁ := (mem_oddPrimesIn.mp hp₂).2.1
        have hz1_le : piecewiseZ1 P₀ Q₀ p₁ ≤ p₁ - 1 := piecewiseZ1_high P₀ Q₀ p₁
        have : ¬(R₀ < p₂) := by omega
        simp [this]
      linarith
  -- Step 3: Sum over p₁ ∈ oddPrimesIn Z₀ z
  have hsum1 := Finset.sum_le_sum hstep2
  have hsum1_rhs :
      ∑ p₁ ∈ oddPrimesIn Z₀ z,
        (if R₀ < p₁ then
          ((oddEulerProd R₀ - oddEulerProd P₀) * S_RP ^ 2) * (1 / (p₁ : ℝ))
        else 0) =
      ((oddEulerProd R₀ - oddEulerProd P₀) * S_RP ^ 2) *
        (∑ p₁ ∈ oddPrimesIn R₀ z, (1 / (p₁ : ℝ))) := by
    rw [oddPrimesIn_union hZR hRz, Finset.sum_union (disjoint_oddPrimesIn Z₀ R₀ z)]
    have hzero1 : ∑ p₁ ∈ oddPrimesIn Z₀ R₀,
        (if R₀ < p₁ then
          ((oddEulerProd R₀ - oddEulerProd P₀) * S_RP ^ 2) * (1 / (p₁ : ℝ))
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p₁ hp₁
      have hp₁_le : p₁ ≤ R₀ := (mem_oddPrimesIn.mp hp₁).2.1
      have : ¬(R₀ < p₁) := by omega
      simp [this]
    rw [hzero1, zero_add]
    have hpos1 : ∀ p₁ ∈ oddPrimesIn R₀ z,
        (if R₀ < p₁ then
          ((oddEulerProd R₀ - oddEulerProd P₀) * S_RP ^ 2) * (1 / (p₁ : ℝ))
        else 0) =
        ((oddEulerProd R₀ - oddEulerProd P₀) * S_RP ^ 2) * (1 / (p₁ : ℝ)) := by
      intro p₁ hp₁
      rw [if_pos (mem_oddPrimesIn.mp hp₁).1]
    rw [Finset.sum_congr rfl hpos1, ← Finset.mul_sum]
  rw [hsum1_rhs] at hsum1
  have hS_Rz_nonneg : 0 ≤ ∑ p₁ ∈ oddPrimesIn R₀ z, (1 / (p₁ : ℝ)) :=
    Finset.sum_nonneg (fun p₁ _ => div_nonneg zero_le_one (Nat.cast_nonneg p₁))
  have hS_Rz_le : ∑ p₁ ∈ oddPrimesIn R₀ z, (1 / (p₁ : ℝ)) ≤
      Real.log (oddEulerProd R₀ / oddEulerProd z) :=
    sum_inv_oddPrimesIn_le_log_div hR2 hRz
  have hS_RP_sq_le : S_RP ^ 2 ≤ (Real.log (oddEulerProd R₀ / oddEulerProd P₀)) ^ 2 :=
    pow_le_pow_left₀ hS_RP_nonneg hS_RP_le 2
  have hlog_Rz_nonneg : 0 ≤ Real.log (oddEulerProd R₀ / oddEulerProd z) :=
    le_trans hS_Rz_nonneg hS_Rz_le
  have hprod_le : ((oddEulerProd R₀ - oddEulerProd P₀) * S_RP ^ 2) *
      (∑ p₁ ∈ oddPrimesIn R₀ z, (1 / (p₁ : ℝ))) ≤
      (oddEulerProd R₀ - oddEulerProd P₀) *
        Real.log (oddEulerProd R₀ / oddEulerProd z) *
        (Real.log (oddEulerProd R₀ / oddEulerProd P₀)) ^ 2 := by
    calc ((oddEulerProd R₀ - oddEulerProd P₀) * S_RP ^ 2) *
          (∑ p₁ ∈ oddPrimesIn R₀ z, (1 / (p₁ : ℝ)))
        ≤ ((oddEulerProd R₀ - oddEulerProd P₀) * S_RP ^ 2) *
            Real.log (oddEulerProd R₀ / oddEulerProd z) :=
          mul_le_mul_of_nonneg_left hS_Rz_le (by positivity)
      _ = ((oddEulerProd R₀ - oddEulerProd P₀) * Real.log (oddEulerProd R₀ / oddEulerProd z)) *
            S_RP ^ 2 := by ring
      _ ≤ ((oddEulerProd R₀ - oddEulerProd P₀) * Real.log (oddEulerProd R₀ / oddEulerProd z)) *
            (Real.log (oddEulerProd R₀ / oddEulerProd P₀)) ^ 2 :=
          mul_le_mul_of_nonneg_left hS_RP_sq_le (by positivity)
      _ = (oddEulerProd R₀ - oddEulerProd P₀) *
            Real.log (oddEulerProd R₀ / oddEulerProd z) *
            (Real.log (oddEulerProd R₀ / oddEulerProd P₀)) ^ 2 := by ring
  linarith

/-- Exact closed-form upper bound on the Depth-1 deficit for `piecewiseZ1 P₀ Q₀`
(with zero Abel summation):
`∑_{p₁ ∈ (Z₀, z]} (V(z₁ p₁) - V(p₁ - 1)) / p₁ ≤ V(Q₀) * log (V(P₀) / V(z)) - (V(P₀) - V(z))`. -/
theorem piecewise_def1_le {Z₀ Q₀ P₀ z : ℕ}
    (hZ₀ : 2 ≤ Z₀) (hZQ : Z₀ ≤ Q₀) (hQP : Q₀ ≤ P₀) (hPz : P₀ ≤ z) :
    ∑ p₁ ∈ oddPrimesIn Z₀ z,
      (oddEulerProd (piecewiseZ1 P₀ Q₀ p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) ≤
    oddEulerProd Q₀ * Real.log (oddEulerProd P₀ / oddEulerProd z) -
      (oddEulerProd P₀ - oddEulerProd z) := by
  have hZP : Z₀ ≤ P₀ := le_trans hZQ hQP
  have hP2 : 2 ≤ P₀ := le_trans hZ₀ hZP
  rw [oddPrimesIn_union hZP hPz, Finset.sum_union (disjoint_oddPrimesIn Z₀ P₀ z)]
  have hzero : ∑ p₁ ∈ oddPrimesIn Z₀ P₀,
      (oddEulerProd (piecewiseZ1 P₀ Q₀ p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro p₁ hp₁
    have hp₁_le : p₁ ≤ P₀ := (mem_oddPrimesIn.mp hp₁).2.1
    simp [piecewiseZ1, if_pos hp₁_le]
  rw [hzero, zero_add]
  have hconst : ∀ p₁ ∈ oddPrimesIn P₀ z,
      (oddEulerProd (piecewiseZ1 P₀ Q₀ p₁) - oddEulerProd (p₁ - 1)) / (p₁ : ℝ) =
        oddEulerProd Q₀ * (1 / (p₁ : ℝ)) - oddEulerProd (p₁ - 1) / (p₁ : ℝ) := by
    intro p₁ hp₁
    have hp₁_gt : P₀ < p₁ := (mem_oddPrimesIn.mp hp₁).1
    have hnot_le : ¬(p₁ ≤ P₀) := by omega
    have hmin_eq : min (p₁ - 1) Q₀ = Q₀ := min_eq_right (by omega)
    simp only [piecewiseZ1, if_neg hnot_le, hmin_eq]
    ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have htele := sum_oddEulerProd_div_eq_sub hP2 hPz
  have hlog := sum_inv_oddPrimesIn_le_log_div hP2 hPz
  have hVQ_pos : 0 ≤ oddEulerProd Q₀ := le_of_lt (oddEulerProd_pos Q₀)
  have hmul := mul_le_mul_of_nonneg_left hlog hVQ_pos
  linarith

/-- The sieve excess `E(d, w) = H * (oddEulerProd w / d) - ∑_{b < H} oddSieveTerm d w (x₀ + 2 * b)`
at divisor `d` and prime cutoff `w`. -/
noncomputable def sieveExcess (H x₀ d w : ℕ) : ℝ :=
  (H : ℝ) * (oddEulerProd w / (d : ℝ)) -
    ∑ b ∈ Finset.range H, oddSieveTerm d w (x₀ + 2 * b)

/-- Pointwise 2-step Buchstab lower bound at general divisor `d` and cutoff `w`:
`oddSieveTerm d w x ≥ oddSieveTerm d Z₀ x - ∑_{p₁} oddSieveTerm (d * p₁) Z₀ x + ∑_{p₁, p₂} oddSieveTerm (d * p₁ * p₂) (p₂ - 1) x`. -/
theorem oddSieveTerm_two_step_lower {d x Z₀ w : ℕ} (hd : 0 < d) (hZ₀ : 2 ≤ Z₀) (hle : Z₀ ≤ w)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p₁ ∈ oddPrimesIn Z₀ w, Z₀ ≤ z₁ p₁)
    (hz₁_high : ∀ p₁ ∈ oddPrimesIn Z₀ w, z₁ p₁ ≤ p₁ - 1) :
    oddSieveTerm d Z₀ x -
      ∑ p₁ ∈ oddPrimesIn Z₀ w, oddSieveTerm (d * p₁) Z₀ x +
      ∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddSieveTerm (d * p₁ * p₂) (p₂ - 1) x ≤
      oddSieveTerm d w x := by
  have h1 := oddSieveTerm_upper_step (d := d) (x := x) hd hZ₀ hle z₁
    (fun p₁ hp₁ => le_trans hZ₀ (hz₁_low p₁ hp₁)) hz₁_high
  have htele : ∀ p₁ ∈ oddPrimesIn Z₀ w,
      oddSieveTerm (d * p₁) (z₁ p₁) x =
        oddSieveTerm (d * p₁) Z₀ x -
          ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), oddSieveTerm (d * p₁ * p₂) (p₂ - 1) x := by
    intro p₁ hp₁
    have hp₁_pos : 0 < p₁ := (mem_oddPrimesIn.mp hp₁).2.2.1.pos
    have hdp₁_pos : 0 < d * p₁ := mul_pos hd hp₁_pos
    have h := oddSieveTerm_telescoping (d := d * p₁) (x := x) hdp₁_pos hZ₀ (hz₁_low p₁ hp₁)
    linarith
  rw [Finset.sum_congr rfl htele, Finset.sum_sub_distrib] at h1
  linarith

/-- Exact 2-step Euler-product deficit identity at general divisor `d` and cutoff `w`. -/
theorem oddEulerProd_two_step_deficit_identity {d Z₀ w : ℕ} (hZ₀ : 2 ≤ Z₀) (hle : Z₀ ≤ w)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p₁ ∈ oddPrimesIn Z₀ w, Z₀ ≤ z₁ p₁) :
    oddEulerProd w / (d : ℝ) -
      (oddEulerProd Z₀ / (d : ℝ) -
        ∑ p₁ ∈ oddPrimesIn Z₀ w, oddEulerProd Z₀ / ((d * p₁ : ℕ) : ℝ) +
        ∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          oddEulerProd (p₂ - 1) / ((d * p₁ * p₂ : ℕ) : ℝ)) =
    ∑ p₁ ∈ oddPrimesIn Z₀ w,
      (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / ((d * p₁ : ℕ) : ℝ) := by
  have htele0 : oddEulerProd Z₀ / (d : ℝ) - oddEulerProd w / (d : ℝ) =
      ∑ p₁ ∈ oddPrimesIn Z₀ w, oddEulerProd (p₁ - 1) / ((d * p₁ : ℕ) : ℝ) := by
    have h := (sum_oddEulerProd_div_eq_sub hZ₀ hle).symm
    have hrew : ∀ p₁ ∈ oddPrimesIn Z₀ w,
        oddEulerProd (p₁ - 1) / ((d * p₁ : ℕ) : ℝ) =
          (1 / (d : ℝ)) * (oddEulerProd (p₁ - 1) / (p₁ : ℝ)) := by
      intro p₁ _; push_cast; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, ← h]
    ring
  have htele1 : ∀ p₁ ∈ oddPrimesIn Z₀ w,
      ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁), oddEulerProd (p₂ - 1) / ((d * p₁ * p₂ : ℕ) : ℝ) =
        (oddEulerProd Z₀ - oddEulerProd (z₁ p₁)) / ((d * p₁ : ℕ) : ℝ) := by
    intro p₁ hp₁
    have h := sum_oddEulerProd_div_eq_sub hZ₀ (hz₁_low p₁ hp₁)
    have hrew : ∀ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddEulerProd (p₂ - 1) / ((d * p₁ * p₂ : ℕ) : ℝ) =
          (1 / ((d * p₁ : ℕ) : ℝ)) * (oddEulerProd (p₂ - 1) / (p₂ : ℝ)) := by
      intro p₂ _; push_cast; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, h]
    ring
  rw [Finset.sum_congr rfl htele1]
  have hcomb : ∀ p₁ ∈ oddPrimesIn Z₀ w,
      (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / ((d * p₁ : ℕ) : ℝ) =
        oddEulerProd Z₀ / ((d * p₁ : ℕ) : ℝ) -
          (oddEulerProd Z₀ - oddEulerProd (z₁ p₁)) / ((d * p₁ : ℕ) : ℝ) -
          oddEulerProd (p₁ - 1) / ((d * p₁ : ℕ) : ℝ) := by
    intro p₁ _; ring
  rw [Finset.sum_congr rfl hcomb, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← htele0]
  ring

/-- Recursive 2-step Buchstab excess bound at general odd divisor `d` and cutoff `w`:
`sieveExcess H x₀ d w` is bounded by the 1-step Euler-product deficit at `z₁`, plus
`(1 + (oddPrimesIn Z₀ w).card) * 2 ^ (Z₀ - 2)`, plus the sum of `sieveExcess H x₀ (d * p₁ * p₂) (p₂ - 1)`
over `p₁ ∈ oddPrimesIn Z₀ w` and `p₂ ∈ oddPrimesIn Z₀ (z₁ p₁)`. -/
theorem sieveExcess_two_step_le {H x₀ d Z₀ w : ℕ} (hd_odd : Odd d)
    (hZ₀ : 2 ≤ Z₀) (hle : Z₀ ≤ w)
    (z₁ : ℕ → ℕ) (hz₁_low : ∀ p₁ ∈ oddPrimesIn Z₀ w, Z₀ ≤ z₁ p₁)
    (hz₁_high : ∀ p₁ ∈ oddPrimesIn Z₀ w, z₁ p₁ ≤ p₁ - 1) :
    sieveExcess H x₀ d w ≤
      (H : ℝ) * ∑ p₁ ∈ oddPrimesIn Z₀ w,
        (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / ((d * p₁ : ℕ) : ℝ) +
      ((2 : ℝ) ^ (Z₀ - 2) + ∑ _p₁ ∈ oddPrimesIn Z₀ w, (2 : ℝ) ^ (Z₀ - 2)) +
      ∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        sieveExcess H x₀ (d * p₁ * p₂) (p₂ - 1) := by
  have hd_pos : 0 < d := hd_odd.pos
  have hpoint : ∀ b ∈ Finset.range H,
      oddSieveTerm d Z₀ (x₀ + 2 * b) -
        ∑ p₁ ∈ oddPrimesIn Z₀ w, oddSieveTerm (d * p₁) Z₀ (x₀ + 2 * b) +
        ∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          oddSieveTerm (d * p₁ * p₂) (p₂ - 1) (x₀ + 2 * b) ≤
        oddSieveTerm d w (x₀ + 2 * b) := by
    intro b _
    exact oddSieveTerm_two_step_lower hd_pos hZ₀ hle z₁ hz₁_low hz₁_high
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have h0 : (H : ℝ) * (oddEulerProd Z₀ / (d : ℝ)) - (2 : ℝ) ^ (Z₀ - 2) ≤
      ∑ b ∈ Finset.range H, oddSieveTerm d Z₀ (x₀ + 2 * b) := by
    have habs := abs_sum_oddSieveTerm_sub_le (d := d) (H := H) (x₀ := x₀) hd_odd Z₀ hZ₀
    have h1 : ((H : ℝ) / (d : ℝ)) * oddEulerProd Z₀ = (H : ℝ) * (oddEulerProd Z₀ / (d : ℝ)) := by ring
    linarith [(abs_le.mp habs).1]
  have h1 : ∑ b ∈ Finset.range H, ∑ p₁ ∈ oddPrimesIn Z₀ w, oddSieveTerm (d * p₁) Z₀ (x₀ + 2 * b) ≤
      (H : ℝ) * ∑ p₁ ∈ oddPrimesIn Z₀ w, (oddEulerProd Z₀ / ((d * p₁ : ℕ) : ℝ)) +
        ∑ _p₁ ∈ oddPrimesIn Z₀ w, (2 : ℝ) ^ (Z₀ - 2) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p₁ hp₁
    have hp₁_mem := mem_oddPrimesIn.mp hp₁
    have hp₁_odd : Odd p₁ := hp₁_mem.2.2.1.odd_of_ne_two hp₁_mem.2.2.2
    have habs := abs_sum_oddSieveTerm_sub_le (d := d * p₁) (H := H) (x₀ := x₀)
      (hd_odd.mul hp₁_odd) Z₀ hZ₀
    have hmul : ((H : ℝ) / ((d * p₁ : ℕ) : ℝ)) * oddEulerProd Z₀ =
        (H : ℝ) * (oddEulerProd Z₀ / ((d * p₁ : ℕ) : ℝ)) := by ring
    linarith [(abs_le.mp habs).2]
  have hrec : ∑ b ∈ Finset.range H, ∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddSieveTerm (d * p₁ * p₂) (p₂ - 1) (x₀ + 2 * b) =
      (H : ℝ) * (∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        oddEulerProd (p₂ - 1) / ((d * p₁ * p₂ : ℕ) : ℝ)) -
      ∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
        sieveExcess H x₀ (d * p₁ * p₂) (p₂ - 1) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p₁ _
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p₂ _
    unfold sieveExcess
    ring
  have hdef := oddEulerProd_two_step_deficit_identity (d := d) hZ₀ hle z₁ hz₁_low
  have hdef_H : (H : ℝ) * (oddEulerProd w / (d : ℝ)) -
      ((H : ℝ) * (oddEulerProd Z₀ / (d : ℝ)) -
        (H : ℝ) * ∑ p₁ ∈ oddPrimesIn Z₀ w, oddEulerProd Z₀ / ((d * p₁ : ℕ) : ℝ) +
        (H : ℝ) * ∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z₁ p₁),
          oddEulerProd (p₂ - 1) / ((d * p₁ * p₂ : ℕ) : ℝ)) =
      (H : ℝ) * ∑ p₁ ∈ oddPrimesIn Z₀ w,
        (oddEulerProd (z₁ p₁) - oddEulerProd (p₁ - 1)) / ((d * p₁ : ℕ) : ℝ) := by
    rw [← hdef]
    ring
  have hgoal : sieveExcess H x₀ d w =
      (H : ℝ) * (oddEulerProd w / (d : ℝ)) -
        ∑ b ∈ Finset.range H, oddSieveTerm d w (x₀ + 2 * b) := rfl
  linarith

/-- Key multiplicative identity for the $b$-th power divisor-bounded Buchstab cascade:
`(d * p₂ * p₃) ^ b = d ^ (b - 2) * (d * p₂ ^ b) * (d * p₃ ^ b)` for `2 ≤ b`. -/
theorem cascade_node_pow_eq (d p₂ p₃ b : ℕ) (hb : 2 ≤ b) :
    (d * p₂ * p₃) ^ b = d ^ (b - 2) * (d * p₂ ^ b) * (d * p₃ ^ b) := by
  have hb_eq : b - 2 + 2 = b := Nat.sub_add_cancel hb
  calc (d * p₂ * p₃) ^ b
      = d ^ b * p₂ ^ b * p₃ ^ b := by ring
    _ = d ^ (b - 2 + 2) * p₂ ^ b * p₃ ^ b := by rw [hb_eq]
    _ = (d ^ (b - 2) * d ^ 2) * p₂ ^ b * p₃ ^ b := by rw [pow_add]
    _ = d ^ (b - 2) * (d * p₂ ^ b) * (d * p₃ ^ b) := by ring

/-- Consequence of `cascade_node_pow_eq`: if `d * p₂ ^ b ≤ M` and `d * p₃ ^ b ≤ M` (for `2 ≤ b`),
then `(d * p₂ * p₃) ^ b ≤ d ^ (b - 2) * M ^ 2`. -/
theorem cascade_node_pow_le {d p₂ p₃ b M : ℕ} (hb : 2 ≤ b)
    (hp₂ : d * p₂ ^ b ≤ M) (hp₃ : d * p₃ ^ b ≤ M) :
    (d * p₂ * p₃) ^ b ≤ d ^ (b - 2) * M ^ 2 := by
  rw [cascade_node_pow_eq d p₂ p₃ b hb]
  calc d ^ (b - 2) * (d * p₂ ^ b) * (d * p₃ ^ b)
      ≤ d ^ (b - 2) * M * M := by
        apply Nat.mul_le_mul _ hp₃
        exact Nat.mul_le_mul_left (d ^ (b - 2)) hp₂
    _ = d ^ (b - 2) * M ^ 2 := by ring

/-- Arbitrary-depth recursive Buchstab Euler-product deficit over the 2-step cascade tree
determined by `z_cut : ℕ → ℕ → ℕ`. When `z_cut d p₁ = Z₀`, `oddPrimesIn Z₀ (z_cut d p₁) = ∅`
terminates the branch automatically. -/
noncomputable def treeDeficit (Z₀ : ℕ) (z_cut : ℕ → ℕ → ℕ) (d w : ℕ) : ℝ :=
  if _h : w = 0 then 0
  else
    ∑ p₁ ∈ oddPrimesIn Z₀ w,
      (oddEulerProd (z_cut d p₁) - oddEulerProd (p₁ - 1)) / ((d * p₁ : ℕ) : ℝ) +
    ∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z_cut d p₁),
      treeDeficit Z₀ z_cut (d * p₁ * p₂) (min (p₂ - 1) (w - 1))
termination_by w
decreasing_by omega

/-- Arbitrary-depth recursive remainder node count over the 2-step cascade tree
determined by `z_cut : ℕ → ℕ → ℕ`. -/
def treeRemCount (Z₀ : ℕ) (z_cut : ℕ → ℕ → ℕ) (d w : ℕ) : ℕ :=
  if _h : w = 0 then 0
  else
    1 + (oddPrimesIn Z₀ w).card +
    ∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z_cut d p₁),
      treeRemCount Z₀ z_cut (d * p₁ * p₂) (min (p₂ - 1) (w - 1))
termination_by w
decreasing_by omega

/-- Arbitrary-depth Buchstab excess bound by strong induction on the cutoff `w : ℕ`:
for any cutoff family `z_cut : ℕ → ℕ → ℕ` satisfying `Z₀ ≤ z_cut d p₁ ≤ p₁ - 1`,
`sieveExcess H x₀ d w ≤ H * treeDeficit Z₀ z_cut d w + treeRemCount Z₀ z_cut d w * 2 ^ (Z₀ - 2)`. -/
theorem sieveExcess_le_treeDeficit_add_treeRemCount {H x₀ Z₀ : ℕ} (hZ₀ : 2 ≤ Z₀)
    (z_cut : ℕ → ℕ → ℕ)
    (hz_low : ∀ d w p₁, p₁ ∈ oddPrimesIn Z₀ w → Z₀ ≤ z_cut d p₁)
    (hz_high : ∀ d w p₁, p₁ ∈ oddPrimesIn Z₀ w → z_cut d p₁ ≤ p₁ - 1) :
    ∀ w d : ℕ, Odd d → Z₀ ≤ w →
      sieveExcess H x₀ d w ≤
        (H : ℝ) * treeDeficit Z₀ z_cut d w +
        (treeRemCount Z₀ z_cut d w : ℝ) * (2 : ℝ) ^ (Z₀ - 2) := by
  intro w
  induction' w using Nat.strong_induction_on with w ih
  intro d hd_odd hle
  have hw_ne : w ≠ 0 := by omega
  have hstep := sieveExcess_two_step_le (H := H) (x₀ := x₀) hd_odd hZ₀ hle (z_cut d)
    (fun p₁ hp₁ => hz_low d w p₁ hp₁) (fun p₁ hp₁ => hz_high d w p₁ hp₁)
  have hrec : ∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z_cut d p₁),
        sieveExcess H x₀ (d * p₁ * p₂) (p₂ - 1) ≤
      ∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z_cut d p₁),
        ((H : ℝ) * treeDeficit Z₀ z_cut (d * p₁ * p₂) (min (p₂ - 1) (w - 1)) +
          (treeRemCount Z₀ z_cut (d * p₁ * p₂) (min (p₂ - 1) (w - 1)) : ℝ) *
            (2 : ℝ) ^ (Z₀ - 2)) := by
    apply Finset.sum_le_sum
    intro p₁ hp₁
    apply Finset.sum_le_sum
    intro p₂ hp₂
    have hp₁_mem := mem_oddPrimesIn.mp hp₁
    have hp₂_mem := mem_oddPrimesIn.mp hp₂
    have hp₁_odd : Odd p₁ := hp₁_mem.2.2.1.odd_of_ne_two hp₁_mem.2.2.2
    have hp₂_odd : Odd p₂ := hp₂_mem.2.2.1.odd_of_ne_two hp₂_mem.2.2.2
    have hp₂_le_z : p₂ ≤ z_cut d p₁ := hp₂_mem.2.1
    have hz_le_p₁ : z_cut d p₁ ≤ p₁ - 1 := hz_high d w p₁ hp₁
    have hp₁_le_w : p₁ ≤ w := hp₁_mem.2.1
    have hp₂_lt_w : p₂ - 1 < w := by omega
    have hmin_eq : min (p₂ - 1) (w - 1) = p₂ - 1 := min_eq_left (by omega)
    rw [hmin_eq]
    have hp₂_gt_Z₀ : Z₀ < p₂ := hp₂_mem.1
    exact ih (p₂ - 1) hp₂_lt_w (d * p₁ * p₂) ((hd_odd.mul hp₁_odd).mul hp₂_odd) (by omega)
  have hdef_eq : treeDeficit Z₀ z_cut d w =
      ∑ p₁ ∈ oddPrimesIn Z₀ w,
        (oddEulerProd (z_cut d p₁) - oddEulerProd (p₁ - 1)) / ((d * p₁ : ℕ) : ℝ) +
      ∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z_cut d p₁),
        treeDeficit Z₀ z_cut (d * p₁ * p₂) (min (p₂ - 1) (w - 1)) := by
    rw [treeDeficit, dif_neg hw_ne]
  have hrem_eq : (treeRemCount Z₀ z_cut d w : ℝ) =
      1 + ((oddPrimesIn Z₀ w).card : ℝ) +
      ∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z_cut d p₁),
        (treeRemCount Z₀ z_cut (d * p₁ * p₂) (min (p₂ - 1) (w - 1)) : ℝ) := by
    conv_lhs => rw [treeRemCount, dif_neg hw_ne]
    push_cast
    ring
  have hcard_pow : (2 : ℝ) ^ (Z₀ - 2) + ∑ _p₁ ∈ oddPrimesIn Z₀ w, (2 : ℝ) ^ (Z₀ - 2) =
      (1 + ((oddPrimesIn Z₀ w).card : ℝ)) * (2 : ℝ) ^ (Z₀ - 2) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hrec_split : ∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z_cut d p₁),
        ((H : ℝ) * treeDeficit Z₀ z_cut (d * p₁ * p₂) (min (p₂ - 1) (w - 1)) +
          (treeRemCount Z₀ z_cut (d * p₁ * p₂) (min (p₂ - 1) (w - 1)) : ℝ) *
            (2 : ℝ) ^ (Z₀ - 2)) =
      (H : ℝ) * (∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z_cut d p₁),
        treeDeficit Z₀ z_cut (d * p₁ * p₂) (min (p₂ - 1) (w - 1))) +
      (∑ p₁ ∈ oddPrimesIn Z₀ w, ∑ p₂ ∈ oddPrimesIn Z₀ (z_cut d p₁),
        (treeRemCount Z₀ z_cut (d * p₁ * p₂) (min (p₂ - 1) (w - 1)) : ℝ)) *
        (2 : ℝ) ^ (Z₀ - 2) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hdef_eq, hrem_eq]
  linarith

end Erdos970
