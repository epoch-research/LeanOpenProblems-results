import Submission.MultiscaleBins970

/-!
# A third-iterated-logarithm Jacobsthal bound

A multiscale sieve applies an even Bonferroni upper polynomial to each of
`O(log log k)` prime bins, and corrects by one layer per bin.  Each bin has
bounded reciprocal mass, so `O(log log log k)` terms per block suffice.
-/

open Finset
open scoped BigOperators
open Erdos970 Erdos970Audit Erdos970Quasi

namespace Erdos970Multiscale

/-- Number of prime blocks, including the small-prime and final tail blocks. -/
def blockCount (k : ℕ) : ℕ := binDepth k + 2

/-- Dyadic logarithm of the number of blocks. -/
def blockHeight (k : ℕ) : ℕ := Nat.log 2 (blockCount k + 1) + 1

/-- Odd truncation order; the subsequent even order is `q+1`. -/
def multiOrder (E k : ℕ) : ℕ := 2 * (E + blockHeight k) + 1

/-- Explicit uniform interval length from the multiblock sieve. -/
def multiLength (E k : ℕ) : ℕ :=
  2 * (2*E)^(blockCount k) *
    ((blockCount k+1) * 2^(11*baseLog k*(multiOrder E k+1)) + 1)

lemma blockCount_pos (k : ℕ) : 0 < blockCount k := by simp [blockCount]
lemma blockHeight_pos (k : ℕ) : 0 < blockHeight k := by simp [blockHeight]
lemma multiOrder_odd (E k : ℕ) : Odd (multiOrder E k) :=
  odd_two_mul_add_one (E + blockHeight k)

/-- The selected order absorbs the sum of the even-layer errors. -/
lemma multiOrder_power (E k : ℕ) :
    4 * (blockCount k+1) * E^2 ≤ 2^(multiOrder E k+1) := by
  let m := blockCount k
  let t := blockHeight k
  have hE : E ≤ 2^E := Nat.lt_two_pow_self.le
  have hm : m+1 ≤ 2^t := by
    simpa [m, t, blockHeight] using
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (blockCount k+1)).le
  have ht : 1 ≤ 2^t := Nat.two_pow_pos _
  have hmsq : m+1 ≤ (2^t)^2 := by nlinarith
  have hEsq : E^2 ≤ (2^E)^2 := Nat.pow_le_pow_left hE 2
  have heq : 2^(multiOrder E k+1) = 4 * (2^t)^2 * (2^E)^2 := by
    have hidx : multiOrder E k+1 = 2 + (t*2) + (E*2) := by
      dsimp [multiOrder, t]
      omega
    rw [hidx, pow_add, pow_add, pow_mul, pow_mul]
    norm_num
  rw [heq]
  gcongr

/-- One fixed constant gives an actual multiscale interval bound for every
index and every signed start. -/
theorem exists_multiscale_interval :
    ∃ E : ℕ, 0 < E ∧ ∀ k : ℕ, IsJacobsthalBound k (multiLength E k) := by
  obtain ⟨E, hE, hweight⟩ := primeBlock_weighted_uniform
  refine ⟨E, hE, ?_⟩
  intro k
  let m := blockCount k
  let q := multiOrder E k
  let H := 2^(11*baseLog k*(q+1))
  have hpow : 4 * (m+1) * E^2 ≤ 2^(q+1) := multiOrder_power E k
  apply isBound_of_multiblock k m E q H hE (multiOrder_odd E k) hpow
  intro P hP hcard
  refine ⟨primeBlock (binDepth k) P, primeBlock_prime _ _ hP,
    primeBlock_disjoint _ _, primeBlock_cover _ _, ?_, ?_⟩
  · intro i
    exact hweight k P hP hcard i
  · exact primeBlock_choices_le k P hP hcard (q+1)

/-- The corresponding bound for the specified Jacobsthal function. -/
theorem exists_multiscale_function :
    ∃ E : ℕ, 0 < E ∧ ∀ k : ℕ, jacobsthalFunction k ≤ multiLength E k := by
  obtain ⟨E, hE, hbound⟩ := exists_multiscale_interval
  exact ⟨E, hE, fun k ↦ Nat.sInf_le (hbound k)⟩

/-- All polynomial factors and subset counts are absorbed into a single
dyadic power. -/
lemma multiLength_le_power (E k : ℕ) :
    multiLength E k ≤ 2^(16 * baseLog k * (multiOrder E k+1)) := by
  let m := blockCount k
  let n := baseLog k
  let r := multiOrder E k+1
  let H := 2^(11*n*r)
  have hn : 0 < n := baseLog_pos k
  have hm : m ≤ 4*n := binDepth_add_two_le k
  have hh : 0 < blockHeight k := blockHeight_pos k
  have hr : E+2 ≤ r := by dsimp [r, multiOrder]; omega
  have hr2 : 2 ≤ r := by omega
  have hnr : 2 ≤ n*r := by nlinarith
  have hEpow : 2*E ≤ 2^(E+1) := by
    have h : E ≤ 2^E := Nat.lt_two_pow_self.le
    rw [pow_succ]
    nlinarith
  have hmPow : m+2 ≤ 2^(m+1) := Nat.lt_two_pow_self
  have hH : 1 ≤ H := Nat.two_pow_pos _
  have hT : (m+1)*H+1 ≤ 2^(m+1+11*n*r) := by
    calc
      _ ≤ (m+2)*H := by nlinarith
      _ ≤ 2^(m+1)*H := Nat.mul_le_mul_right H hmPow
      _ = 2^(m+1+11*n*r) := by
        dsimp [H]
        exact (pow_add (2 : ℕ) (m+1) (11*n*r)).symm
  have hexp : (E+2)*m + 11*n*r + 2 ≤ 16*n*r := by
    have hprod : (E+2)*m ≤ r * (4*n) := Nat.mul_le_mul hr hm
    nlinarith
  calc
    multiLength E k = 2 * (2*E)^m * ((m+1)*H+1) := rfl
    _ ≤ 2 * (2^(E+1))^m * 2^(m+1+11*n*r) := by gcongr
    _ = 2^((E+2)*m + 11*n*r + 2) := by
      calc
        _ = (2 : ℕ)^1 * 2^((E+1)*m) * 2^(m+1+11*n*r) := by rw [pow_mul]; simp
        _ = 2^(1 + (E+1)*m + (m+1+11*n*r)) := by rw [← pow_add, ← pow_add]
        _ = _ := by congr 1; ring
    _ ≤ 2^(16*n*r) := Nat.pow_le_pow_right (by decide) hexp

/-- The dyadic base logarithm is at most a fixed multiple of `log(k+1)`. -/
lemma baseLog_le_six_log (k : ℕ) (hk : 0 < k) :
    (baseLog k : ℝ) ≤ 6 * Real.log ((k : ℝ)+1) := by
  let L : ℝ := Real.log ((k : ℝ)+1)
  let n := Nat.log 2 (k+2)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hLhalf : (1 : ℝ)/2 ≤ L := le_trans log_two_ge_half hL
  have hbb : (k : ℝ)+2 ≤ ((k : ℝ)+1)^2 := by nlinarith
  have hlogbb : Real.log ((k : ℝ)+2) ≤ 2 * L := by
    have hh := Real.log_le_log (show (0 : ℝ) < (k : ℝ)+2 by positivity) hbb
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  have hnpow : (2 : ℝ)^n ≤ (k : ℝ)+2 := by
    have hh := Nat.pow_log_le_self 2 (show k+2 ≠ 0 by omega)
    change (2 : ℕ)^n ≤ k+2 at hh
    exact_mod_cast hh
  have hnlog : (n : ℝ) * Real.log 2 ≤ Real.log ((k : ℝ)+2) := by
    have hh := Real.log_le_log (show (0 : ℝ) < (2 : ℝ)^n by positivity) hnpow
    simpa only [Real.log_pow] using hh
  have hn : (n : ℝ) ≤ 4 * L := by
    have hh := mul_le_mul_of_nonneg_left log_two_ge_half (show (0 : ℝ) ≤ n by positivity)
    nlinarith
  change ((n+1 : ℕ) : ℝ) ≤ 6 * L
  push_cast
  linarith

set_option maxHeartbeats 2000000 in
/-- The logarithm of the number of bins grows only as a third iterated
logarithm of `k`. -/
lemma blockHeight_le_ten (k : ℕ) (hk : 0 < k) :
    (blockHeight k : ℝ) ≤ 10 *
      Real.log (Real.log (Real.log ((k : ℝ)+1) + 2) + 2) := by
  let L : ℝ := Real.log ((k : ℝ)+1)
  let H : ℝ := Real.log (L+2)
  let J : ℝ := Real.log (H+2)
  let n := baseLog k
  let m := Nat.log 2 n
  let t := Nat.log 2 (blockCount k+1)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hL0 : 0 ≤ L := by linarith [log_two_ge_half]
  have hH : Real.log 2 ≤ H := Real.log_le_log (by norm_num) (by linarith)
  have hH0 : 0 ≤ H := by linarith [log_two_ge_half]
  have hJ : Real.log 2 ≤ J := Real.log_le_log (by norm_num) (by linarith)
  have hJhalf : (1 : ℝ)/2 ≤ J := le_trans log_two_ge_half hJ
  have hn : (n : ℝ) ≤ 6 * L := baseLog_le_six_log k hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast baseLog_pos k
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have hh := Real.log_pow 2 3
    norm_num at hh
    exact hh
  have hlog6 : Real.log 6 ≤ 3 * Real.log 2 := by
    have hh := Real.log_le_log (show (0 : ℝ) < 6 by norm_num) (show (6 : ℝ) ≤ 8 by norm_num)
    rw [hlog8] at hh
    exact hh
  have hlogn : Real.log (n : ℝ) ≤ 4 * H := by
    have hbound : (n : ℝ) ≤ 6 * (L+2) := by linarith
    have hh := Real.log_le_log hn0 hbound
    rw [Real.log_mul (by norm_num) (by linarith : L+2 ≠ 0)] at hh
    linarith
  have hmpow : (2 : ℝ)^m ≤ (n : ℝ) := by
    have hh := Nat.pow_log_le_self 2 (ne_of_gt (baseLog_pos k))
    change (2 : ℕ)^m ≤ n at hh
    exact_mod_cast hh
  have hmlog : (m : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hh := Real.log_le_log (show (0 : ℝ) < (2 : ℝ)^m by positivity) hmpow
    simpa only [Real.log_pow] using hh
  have hm : (m : ℝ) ≤ 8 * H := by
    have hh := mul_le_mul_of_nonneg_left log_two_ge_half (show (0 : ℝ) ≤ m by positivity)
    nlinarith
  have hblock : ((blockCount k+1 : ℕ) : ℝ) ≤ 8 * (H+2) := by
    change ((m+1+2+1 : ℕ) : ℝ) ≤ 8 * (H+2)
    push_cast
    linarith
  have hblock0 : (0 : ℝ) < ((blockCount k+1 : ℕ) : ℝ) := by positivity
  have hlogblock : Real.log ((blockCount k+1 : ℕ) : ℝ) ≤ 4 * J := by
    have hh := Real.log_le_log hblock0 hblock
    rw [Real.log_mul (by norm_num) (by linarith : H+2 ≠ 0), hlog8] at hh
    linarith
  have htpow : (2 : ℝ)^t ≤ ((blockCount k+1 : ℕ) : ℝ) := by
    have hh := Nat.pow_log_le_self 2 (show blockCount k+1 ≠ 0 by omega)
    change (2 : ℕ)^t ≤ blockCount k+1 at hh
    exact_mod_cast hh
  have htlog : (t : ℝ) * Real.log 2 ≤ Real.log ((blockCount k+1 : ℕ) : ℝ) := by
    have hh := Real.log_le_log (show (0 : ℝ) < (2 : ℝ)^t by positivity) htpow
    simpa only [Real.log_pow] using hh
  have ht : (t : ℝ) ≤ 8 * J := by
    have hh := mul_le_mul_of_nonneg_left log_two_ge_half (show (0 : ℝ) ≤ t by positivity)
    nlinarith
  change ((t+1 : ℕ) : ℝ) ≤ 10 * J
  push_cast
  linarith

set_option maxHeartbeats 2000000 in
/-- **Third-iterated-logarithm bound.**  There is a constant `A > 0` such
that `h(k) ≤ exp(A log(k+1) log(log(log(k+1)+2)+2))` for every `k`. -/
theorem multiscale_exp_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ,
      (jacobsthalFunction k : ℝ) ≤
        Real.exp (A * Real.log ((k : ℝ)+1) *
          Real.log (Real.log (Real.log ((k : ℝ)+1) + 2) + 2)) := by
  obtain ⟨E, hE, hbound⟩ := exists_multiscale_function
  let A : ℝ := 96 * (4*(E : ℝ)+24)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro k
  by_cases hk : k = 0
  · subst k
    simp [Erdos970Audit.function_zero]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    let L : ℝ := Real.log ((k : ℝ)+1)
    let H : ℝ := Real.log (L+2)
    let J : ℝ := Real.log (H+2)
    let n : ℕ := baseLog k
    let r : ℕ := multiOrder E k+1
    have hL0 : 0 ≤ L := Real.log_nonneg (by
      have : (0 : ℝ) ≤ k := by positivity
      linarith)
    have hH0 : 0 ≤ H := Real.log_nonneg (by linarith)
    have hJ : Real.log 2 ≤ J := Real.log_le_log (by norm_num) (by linarith)
    have hJhalf : (1 : ℝ)/2 ≤ J := le_trans log_two_ge_half hJ
    have hJ0 : 0 ≤ J := by linarith
    have hn : (n : ℝ) ≤ 6 * L := baseLog_le_six_log k hkpos
    have hheight : (blockHeight k : ℝ) ≤ 10 * J := blockHeight_le_ten k hkpos
    have hr : (r : ℝ) ≤ (4*(E : ℝ)+24) * J := by
      change ((2 * (E + blockHeight k) + 1 + 1 : ℕ) : ℝ) ≤ _
      push_cast
      have hh : 0 ≤ (2*(E : ℝ)+2) * (2*J-1) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
    have hnat : jacobsthalFunction k ≤ 2^(16*n*r) :=
      (hbound k).trans (multiLength_le_power E k)
    have hreal : (jacobsthalFunction k : ℝ) ≤ (2 : ℝ)^(16*n*r) := by
      exact_mod_cast hnat
    have hlog2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hL6 : (0 : ℝ) ≤ 6*L := mul_nonneg (by norm_num) hL0
    have hmul : (n : ℝ) * (r : ℝ) ≤ (6*L) * ((4*(E : ℝ)+24)*J) :=
      mul_le_mul hn hr hr0 hL6
    have hlogmul := mul_le_mul_of_nonneg_left hlog2
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hn0) hr0)
    have hmul16 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 16 by norm_num)
    have harg : (((16*n*r : ℕ) : ℝ) * Real.log 2) ≤ A * L * J := by
      push_cast
      calc
        16 * (n : ℝ) * (r : ℝ) * Real.log 2 ≤ 16 * (n : ℝ) * (r : ℝ) := by
          simpa only [mul_one] using hlogmul
        _ = 16 * ((n : ℝ) * (r : ℝ)) := by ring
        _ ≤ 16 * ((6*L) * ((4*(E : ℝ)+24)*J)) := hmul16
        _ = A * L * J := by dsimp [A]; ring
    calc
      (jacobsthalFunction k : ℝ) ≤ (2 : ℝ)^(16*n*r) := hreal
      _ = Real.exp (((16*n*r : ℕ) : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ Real.exp (A * Real.log ((k : ℝ)+1) *
          Real.log (Real.log (Real.log ((k : ℝ)+1) + 2) + 2)) :=
        Real.exp_le_exp.mpr harg

/-- The ceiling of the third-iterated-logarithm expression is itself an
interval bound, uniformly over all signed starts. -/
theorem multiscale_exp_interval :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ,
      IsJacobsthalBound k
        ⌈Real.exp (A * Real.log ((k : ℝ)+1) *
          Real.log (Real.log (Real.log ((k : ℝ)+1) + 2) + 2))⌉₊ := by
  obtain ⟨A, hA, hbound⟩ := multiscale_exp_bound
  refine ⟨A, hA, ?_⟩
  intro k
  apply (bound_iff_function_le _ _).mpr
  have h : (jacobsthalFunction k : ℝ) ≤
      (⌈Real.exp (A * Real.log ((k : ℝ)+1) *
        Real.log (Real.log (Real.log ((k : ℝ)+1) + 2) + 2))⌉₊ : ℝ) :=
    (hbound k).trans (Nat.le_ceil _)
  exact_mod_cast h

end Erdos970Multiscale
