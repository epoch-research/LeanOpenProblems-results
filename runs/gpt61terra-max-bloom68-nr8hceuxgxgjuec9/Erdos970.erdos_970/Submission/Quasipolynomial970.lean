import Submission.QuasiMertens970

/-!
# Quasipolynomial Jacobsthal bound

An odd Bonferroni truncation of order `O(log log k)` gives an actual interval
bound of length `exp(O(log k log log k))`.  The proof uses the Mertens and
sieve lemmas but not either sorry-backed conjectural declaration.
-/

open Finset
open scoped BigOperators
open Erdos970 Erdos970Audit

namespace Erdos970Quasi

/-- A dyadic logarithm of the first dyadic logarithm. -/
def logHeight (k : ℕ) : ℕ := Nat.log 2 (logScale k) + 1

/-- Odd truncation order, a fixed multiple of the double logarithm. -/
def sieveOrder (B k : ℕ) : ℕ := 2 * (B * logHeight k) + 1

/-- The explicit length arising from the weighted Bonferroni sieve. -/
def quasipolyLength (B k : ℕ) : ℕ :=
  2 * (logScale k)^B * ((sieveOrder B k + 1) * (k+1)^(sieveOrder B k) + 1)

lemma logHeight_pos (k : ℕ) : 0 < logHeight k := by simp [logHeight]

lemma sieveOrder_odd (B k : ℕ) : Odd (sieveOrder B k) := by
  exact odd_two_mul_add_one (B * logHeight k)

/-- The dyadic order chosen above makes the geometric remainder at most half
the reciprocal weighted product. -/
lemma sieveOrder_power (B k : ℕ) :
    2 * ((logScale k : ℝ)^B)^2 ≤ (2 : ℝ)^(sieveOrder B k + 1) := by
  have hscale : logScale k ≤ 2 ^ logHeight k := by
    simpa [logHeight] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (logScale k)).le
  have hM : (logScale k)^B ≤ 2^(B * logHeight k) := by
    calc
      _ ≤ (2 ^ logHeight k)^B := Nat.pow_le_pow_left hscale B
      _ = 2^(logHeight k * B) := (pow_mul 2 (logHeight k) B).symm
      _ = 2^(B * logHeight k) := by rw [Nat.mul_comm]
  have hMR : (logScale k : ℝ)^B ≤ (2 : ℝ)^(B * logHeight k) := by exact_mod_cast hM
  have hMR0 : 0 ≤ (logScale k : ℝ)^B := by positivity
  have hsq : ((logScale k : ℝ)^B)^2 ≤ ((2 : ℝ)^(B * logHeight k))^2 := by gcongr
  have heq : (2 : ℝ)^(sieveOrder B k + 1) =
      4 * ((2 : ℝ)^(B * logHeight k))^2 := by
    have hidx : sieveOrder B k + 1 = (B * logHeight k)*2 + 2 := by
      simp only [sieveOrder]
      omega
    rw [hidx, pow_add, pow_mul]
    norm_num
    ring
  rw [heq]
  nlinarith [sq_nonneg ((2 : ℝ)^(B * logHeight k))]

/-- Uniformly for all `k`, this explicit quasipolynomial length works for
all signed intervals and all moduli with at most `k` distinct prime factors. -/
theorem exists_quasipoly_interval :
    ∃ B : ℕ, 0 < B ∧ ∀ k : ℕ, IsJacobsthalBound k (quasipolyLength B k) := by
  obtain ⟨B, hB, hprod⟩ := weightedProduct_mertens
  refine ⟨B, hB, ?_⟩
  intro k
  have hM : 0 < (logScale k)^B := pow_pos (by have := logScale_ge_two k; omega) _
  apply isBound_of_weight k (sieveOrder B k) ((logScale k)^B) (sieveOrder_odd B k) hM
  · intro P hP hcard
    simpa only [Nat.cast_pow] using hprod k P hP hcard
  · simpa only [Nat.cast_pow] using sieveOrder_power B k

/-- A bound on the specified Jacobsthal function, not just on an auxiliary
sieve quantity. -/
theorem exists_quasipoly_natural :
    ∃ B : ℕ, 0 < B ∧ ∀ k : ℕ, jacobsthalFunction k ≤ quasipolyLength B k := by
  obtain ⟨B, hB, hbound⟩ := exists_quasipoly_interval
  exact ⟨B, hB, fun k ↦ Nat.sInf_le (hbound k)⟩

/-- The concrete length has a simple power form. -/
lemma quasipolyLength_le_power (B k : ℕ) (hk : 0 < k) :
    quasipolyLength B k ≤ (k+1)^((6*B+4) * logHeight k) := by
  let b := k+1
  let q := sieveOrder B k
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hbpos : 0 < b := by omega
  have hb1 : 1 ≤ b^q := by have : 0 < b^q := pow_pos hbpos _; omega
  have hv : logScale k ≤ b^2 := by
    have hlog := Nat.log_lt_self 2 (show k+2 ≠ 0 by omega)
    dsimp [logScale, b]
    nlinarith
  have hM : (logScale k)^B ≤ b^(2*B) := by
    calc
      _ ≤ (b^2)^B := Nat.pow_le_pow_left hv B
      _ = b^(2*B) := (pow_mul b 2 B).symm
  have hq : q + 1 ≤ b^q := by
    have h2 : q+1 ≤ (2 : ℕ)^q := Nat.lt_two_pow_self
    exact h2.trans (Nat.pow_le_pow_left hb q)
  have hcost : (q+1) * b^q + 1 ≤ b^(2*q+1) := by
    calc
      _ ≤ b^q * b^q + b^q * b^q := by nlinarith
      _ = 2 * (b^q * b^q) := by ring
      _ ≤ b * (b^q * b^q) := Nat.mul_le_mul_right _ hb
      _ = b^(2*q+1) := by
        rw [show 2*q+1 = q*2+1 by omega, pow_add, pow_mul]
        simp only [pow_two, pow_one]
        ring
  have hheight : 1 ≤ logHeight k := logHeight_pos k
  have hexp : 2*B + (2*q+1) + 1 ≤ (6*B+4) * logHeight k := by
    dsimp [q, sieveOrder]
    have hm := Nat.mul_le_mul_left B hheight
    nlinarith
  calc
    quasipolyLength B k = 2 * (logScale k)^B * ((q+1) * b^q + 1) := rfl
    _ ≤ b * b^(2*B) * b^(2*q+1) := by gcongr
    _ = b^(2*B + (2*q+1) + 1) := by
      rw [pow_add, pow_add]
      simp only [pow_one]
      ring
    _ ≤ b^((6*B+4) * logHeight k) := Nat.pow_le_pow_right hbpos hexp

lemma log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
  norm_num at h
  linarith

/-- The natural dyadic height is bounded by a constant times
`log (log(k+1)+2)`, uniformly for every positive `k`. -/
lemma logHeight_le (k : ℕ) (hk : 0 < k) :
    (logHeight k : ℝ) ≤ 8 * Real.log (Real.log ((k : ℝ)+1) + 2) := by
  let L : ℝ := Real.log ((k : ℝ)+1)
  let H : ℝ := Real.log (L+2)
  let n : ℕ := Nat.log 2 (k+2)
  let m : ℕ := Nat.log 2 (logScale k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hL : Real.log 2 ≤ L := by
    apply Real.log_le_log (by norm_num)
    linarith
  have hL0 : 0 ≤ L := by linarith [log_two_ge_half]
  have hH : Real.log 2 ≤ H := by
    apply Real.log_le_log (by norm_num)
    linarith
  have hHhalf : (1 : ℝ)/2 ≤ H := le_trans log_two_ge_half hH
  have hbb : (k : ℝ)+2 ≤ ((k : ℝ)+1)^2 := by nlinarith
  have hlogbb : Real.log ((k : ℝ)+2) ≤ 2 * L := by
    have hh := Real.log_le_log (show (0 : ℝ) < (k : ℝ)+2 by positivity) hbb
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  have hnpow : (2 : ℝ)^n ≤ (k : ℝ)+2 := by
    have h := Nat.pow_log_le_self 2 (show k+2 ≠ 0 by omega)
    change (2 : ℕ)^n ≤ k+2 at h
    exact_mod_cast h
  have hnlog : (n : ℝ) * Real.log 2 ≤ Real.log ((k : ℝ)+2) := by
    have hh := Real.log_le_log (show (0 : ℝ) < (2 : ℝ)^n by positivity) hnpow
    simpa only [Real.log_pow] using hh
  have hn : (n : ℝ) ≤ 4 * L := by
    have hh := mul_le_mul_of_nonneg_left log_two_ge_half (show (0 : ℝ) ≤ n by positivity)
    nlinarith
  have hv : (logScale k : ℝ) ≤ 4 * (L+2) := by
    change ((n+2 : ℕ) : ℝ) ≤ 4 * (L+2)
    push_cast
    linarith
  have hv0 : (0 : ℝ) < logScale k := by
    exact_mod_cast (show 0 < logScale k by have := logScale_ge_two k; omega)
  have hvlog : Real.log (logScale k : ℝ) ≤ 3 * H := by
    have hh := Real.log_le_log hv0 hv
    have hmul : Real.log (4 * (L+2)) = Real.log 4 + H := by
      rw [Real.log_mul (by norm_num) (by linarith : L+2 ≠ 0)]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have hh4 := Real.log_pow 2 2
      norm_num at hh4
      exact hh4
    rw [hmul, hlog4] at hh
    linarith
  have hmpow : (2 : ℝ)^m ≤ (logScale k : ℝ) := by
    have h := Nat.pow_log_le_self 2 (show logScale k ≠ 0 by
      have := logScale_ge_two k; omega)
    change (2 : ℕ)^m ≤ logScale k at h
    exact_mod_cast h
  have hmlog : (m : ℝ) * Real.log 2 ≤ Real.log (logScale k : ℝ) := by
    have hh := Real.log_le_log (show (0 : ℝ) < (2 : ℝ)^m by positivity) hmpow
    simpa only [Real.log_pow] using hh
  have hm : (m : ℝ) ≤ 6 * H := by
    have hh := mul_le_mul_of_nonneg_left log_two_ge_half (show (0 : ℝ) ≤ m by positivity)
    nlinarith
  change ((m+1 : ℕ) : ℝ) ≤ 8 * H
  push_cast
  linarith

/-- A uniform `k^{O(log log k)}` upper bound, including `k=0`. -/
theorem quasipolynomial_exp_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ,
      (jacobsthalFunction k : ℝ) ≤
        Real.exp (A * Real.log ((k : ℝ)+1) *
          Real.log (Real.log ((k : ℝ)+1) + 2)) := by
  obtain ⟨B, hB, hbound⟩ := exists_quasipoly_natural
  let C : ℕ := 6*B+4
  let A : ℝ := 8 * (C : ℝ)
  have hC : 0 < C := by dsimp [C]; omega
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro k
  by_cases hk : k = 0
  · subst k
    simp [Erdos970Audit.function_zero]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hnat : jacobsthalFunction k ≤ (k+1)^(C * logHeight k) := by
      exact (hbound k).trans (quasipolyLength_le_power B k hkpos)
    have hreal : (jacobsthalFunction k : ℝ) ≤
        ((k : ℝ)+1)^(C * logHeight k) := by exact_mod_cast hnat
    let L : ℝ := Real.log ((k : ℝ)+1)
    let H : ℝ := Real.log (L+2)
    have hL : 0 ≤ L := Real.log_nonneg (by
      have : (0 : ℝ) ≤ k := by positivity
      linarith)
    have hH : 0 ≤ H := by
      apply Real.log_nonneg
      linarith
    have hheight : (logHeight k : ℝ) ≤ 8 * H := logHeight_le k hkpos
    have hlog : ((k : ℝ)+1)^(C * logHeight k) =
        Real.exp (((C * logHeight k : ℕ) : ℝ) * L) := by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < (k : ℝ)+1)]
    have harg : (((C * logHeight k : ℕ) : ℝ) * L) ≤ A * L * H := by
      push_cast
      dsimp [A]
      nlinarith [mul_nonneg (sub_nonneg.mpr hheight)
        (show (0 : ℝ) ≤ (C : ℝ) * L by positivity)]
    calc
      (jacobsthalFunction k : ℝ) ≤ ((k : ℝ)+1)^(C * logHeight k) := hreal
      _ = Real.exp (((C * logHeight k : ℕ) : ℝ) * L) := hlog
      _ ≤ Real.exp (A * Real.log ((k : ℝ)+1) *
          Real.log (Real.log ((k : ℝ)+1) + 2)) := Real.exp_le_exp.mpr harg

/-- The ceiling of the same exponential is itself an interval bound. -/
theorem quasipolynomial_exp_interval :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ,
      IsJacobsthalBound k
        ⌈Real.exp (A * Real.log ((k : ℝ)+1) *
          Real.log (Real.log ((k : ℝ)+1) + 2))⌉₊ := by
  obtain ⟨A, hA, hbound⟩ := quasipolynomial_exp_bound
  refine ⟨A, hA, ?_⟩
  intro k
  apply (bound_iff_function_le _ _).mpr
  have h : (jacobsthalFunction k : ℝ) ≤
      (⌈Real.exp (A * Real.log ((k : ℝ)+1) *
        Real.log (Real.log ((k : ℝ)+1) + 2))⌉₊ : ℝ) :=
    (hbound k).trans (Nat.le_ceil _)
  exact_mod_cast h

end Erdos970Quasi
