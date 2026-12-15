import Submission.PositiveGap.Counting
import Submission.PositiveGap.ThetaPNT

/-!
# Prime supply and finite telescoping on dyadic intervals

The prime-number theorem is available in the local corpus independently of
any prime-gap conjecture.  We use only its Chebyshev-theta consequence.
-/

open Filter Real Finset
open scoped Topology BigOperators
set_option maxHeartbeats 10000000

namespace PositiveGap.Primes

open PositiveGap.Counting GPY.Bridge GPY.MomentComponents GPY.ScaleBounds

/-- Candidate indices for which both consecutive primes lie after the left
window boundary and at most the dyadic right endpoint. -/
noncomputable def candidates (X H : ℕ) : Finset ℕ :=
  Finset.Ico (Nat.primeCounting (X + H)) (Nat.primeCounting (2 * X) - 1)

/-- Prime values in the corresponding interval. -/
noncomputable def intervalPrimes (X H : ℕ) : Finset ℕ :=
  Nat.primesLE (2 * X) \ Nat.primesLE (X + H)

/-- Every candidate really indexes consecutive primes inside the interval. -/
theorem candidates_bounds {X H i : ℕ} (hi : i ∈ candidates X H) :
    X + H < Nat.nth Nat.Prime i ∧ Nat.nth Nat.Prime (i + 1) ≤ 2 * X := by
  have hii := Finset.mem_Ico.mp hi
  have hl : Nat.count Nat.Prime (X + H + 1) ≤ i := by
    simpa [Nat.primeCounting, Nat.primeCounting'] using hii.1
  have hnth := (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).1 hl
  change X + H + 1 ≤ Nat.nth Nat.Prime i at hnth
  have hright : i + 1 < Nat.count Nat.Prime (2 * X + 1) := by
    change i + 1 < Nat.primeCounting (2 * X)
    omega
  have hnth2 := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).1 hright
  change Nat.nth Nat.Prime (i + 1) < 2 * X + 1 at hnth2
  omega

/-- The interval contains at most one more prime than candidate gaps. -/
theorem intervalPrimes_card_le_candidates_add_one {X H : ℕ} (hH : H ≤ X) :
    (intervalPrimes X H).card ≤ (candidates X H).card + 1 := by
  have hsubset : Nat.primesLE (X + H) ⊆ Nat.primesLE (2 * X) :=
    Nat.primesLE_mono (by omega)
  have hcard := Finset.card_sdiff_add_card (Nat.primesLE (2 * X)) (Nat.primesLE (X + H))
  rw [Finset.union_eq_left.mpr hsubset, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting] at hcard
  simp only [intervalPrimes] at ⊢
  simp only [candidates, Nat.card_Ico]
  omega

/-- The total logarithmic weight of primes in the interval is controlled by
its cardinality. -/
theorem theta_sub_le_interval_card (X H : ℕ) (hH : H ≤ X) (hX : 0 < X) :
    Chebyshev.theta (2 * (X : ℝ)) - Chebyshev.theta ((X + H : ℕ) : ℝ) ≤
      ((intervalPrimes X H).card : ℝ) * Real.log (2 * (X : ℝ)) := by
  classical
  let A := Nat.primesLE (X + H)
  let B := Nat.primesLE (2 * X)
  have hsub : A ⊆ B := Nat.primesLE_mono (by omega)
  have heq : Chebyshev.theta (2 * (X : ℝ)) - Chebyshev.theta ((X + H : ℕ) : ℝ) =
      ∑ p ∈ B \ A, Real.log (p : ℝ) := by
    have hs := Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hsub
    have hB : Chebyshev.theta (2 * (X : ℝ)) = ∑ p ∈ B, Real.log (p : ℝ) := by
      simpa only [B, Nat.cast_mul, Nat.cast_ofNat] using Chebyshev.theta_eq_sum_primesLE_log (2 * X)
    have hA : Chebyshev.theta ((X + H : ℕ) : ℝ) = ∑ p ∈ A, Real.log (p : ℝ) := by
      simpa only [A] using Chebyshev.theta_eq_sum_primesLE_log (X + H)
    rw [hB, hA]
    linarith
  rw [heq]
  calc
    _ ≤ ∑ _p ∈ B \ A, Real.log (2 * (X : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpB := (Finset.mem_sdiff.mp hp).1
      have hprime : p.Prime := Nat.prime_of_mem_primesLE hpB
      have hp2 : p ≤ 2 * X := Nat.le_of_mem_primesLE hpB
      apply Real.log_le_log
      · exact_mod_cast hprime.pos
      · exact_mod_cast hp2
    _ = _ := by simp [intervalPrimes, A, B]

/-- Chebyshev's theta form of PNT, obtained from the independently verified
local prime-distribution development. -/
theorem theta_ratio :
    Tendsto (fun X : ℕ => Chebyshev.theta (X : ℝ) / (X : ℝ)) atTop (𝓝 1) :=
  PositiveGap.ThetaPNT.theta_ratio

/-- A logarithmic window is eventually at most `X/128`. -/
theorem eventually_window_le_fraction (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ X : ℕ in atTop, 128 * window eta X ≤ X := by
  have hsmall := (Real.isLittleO_log_id_atTop.const_mul_left eta).bound (show (0 : ℝ) < 1 / 128 by norm_num)
  have hsmallN := tendsto_natCast_atTop_atTop.eventually hsmall
  filter_upwards [hsmallN, eventually_ge_atTop 2] with X hs hX
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  have hx : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
  have hA : 0 ≤ eta * Real.log (X : ℝ) := mul_nonneg heta.le hlog
  simp only [Real.norm_eq_abs, abs_of_nonneg hA, abs_of_nonneg hx, id_eq] at hs
  have hf : (window eta X : ℝ) ≤ eta * Real.log (X : ℝ) := Nat.floor_le hA
  have hh : (128 : ℝ) * (window eta X : ℝ) ≤ X := by linarith
  exact_mod_cast hh

/-- The interval has at least `3X/(4 log X)` candidate gaps eventually. -/
theorem eventually_many_candidates (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ X : ℕ in atTop,
      (3 / 4 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
        ((candidates X (window eta X)).card : ℝ) := by
  let H : ℕ → ℕ := window eta
  let Y : ℕ → ℕ := fun X => X + H X
  let Z : ℕ → ℕ := fun X => 2 * X
  have hYT : Tendsto Y atTop atTop :=
    tendsto_atTop_mono (fun X => by dsimp [Y]; omega) tendsto_id
  have hZT : Tendsto Z atTop atTop :=
    tendsto_atTop_mono (fun X => by dsimp [Z]; omega) tendsto_id
  have hthetaLo := (theta_ratio.comp hZT).eventually (Ioi_mem_nhds
    (show (63 / 64 : ℝ) < 1 by norm_num))
  have hthetaHi := (theta_ratio.comp hYT).eventually (Iio_mem_nhds
    (show (1 : ℝ) < 65 / 64 by norm_num))
  have hlogT : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglarge := hlogT.eventually_ge_atTop (8 * Real.log 2)
  have hsmall := (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 36 by norm_num))
  have hsmallN := tendsto_natCast_atTop_atTop.eventually hsmall
  filter_upwards [eventually_window_le_fraction eta heta, hthetaLo, hthetaHi,
      hloglarge, hsmallN, eventually_ge_atTop 2]
    with X hH hLo hHi hloglarge hsmall hX
  let L : ℝ := Real.log (X : ℝ)
  let x : ℝ := X
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < X by omega)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hHle : H X ≤ X := by dsimp [H] at *; omega
  have hHreal : (128 : ℝ) * ((H X : ℕ) : ℝ) ≤ x := by
    change (128 : ℝ) * (window eta X : ℝ) ≤ (X : ℝ)
    exact_mod_cast hH
  have hypos : (0 : ℝ) < (Y X : ℝ) := by dsimp [Y]; positivity
  have hzpos : (0 : ℝ) < (Z X : ℝ) := by dsimp [Z]; positivity
  have hLo' := (lt_div_iff₀ hzpos).1 hLo
  have hHi' := (div_lt_iff₀ hypos).1 hHi
  have htheta : (7 / 8 : ℝ) * x ≤
      Chebyshev.theta (2 * (X : ℝ)) - Chebyshev.theta ((X + H X : ℕ) : ℝ) := by
    dsimp [Y, Z] at hLo' hHi'
    push_cast at hLo' hHi'
    dsimp [x] at hHreal ⊢
    push_cast
    nlinarith
  have hlog2X : Real.log (2 * (X : ℝ)) ≤ (9 / 8 : ℝ) * L := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hx)]
    dsimp [L] at *
    linarith
  have hC := theta_sub_le_interval_card X (H X) hHle (by omega)
  let P : ℝ := (intervalPrimes X (H X)).card
  let Q : ℝ := (candidates X (H X)).card
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hθupper : (7 / 8 : ℝ) * x ≤ P * ((9 / 8 : ℝ) * L) := by
    calc
      _ ≤ Chebyshev.theta (2 * (X : ℝ)) - Chebyshev.theta ((X + H X : ℕ) : ℝ) := htheta
      _ ≤ P * Real.log (2 * (X : ℝ)) := hC
      _ ≤ P * ((9 / 8 : ℝ) * L) := mul_le_mul_of_nonneg_left hlog2X hP0
  have hcard : P ≤ Q + 1 := by
    dsimp [P, Q]
    exact_mod_cast intervalPrimes_card_le_candidates_add_one hHle
  have hlogsmall : L ≤ (1 / 36 : ℝ) * x := by
    dsimp [L, x]
    simp only [Real.norm_eq_abs, id_eq] at hsmall
    rw [abs_of_nonneg (Real.log_natCast_nonneg X), abs_of_nonneg (Nat.cast_nonneg X)] at hsmall
    exact hsmall
  have htarget : (3 / 4 : ℝ) * x ≤ Q * L := by
    have hPL : P * L ≤ (Q + 1) * L := mul_le_mul_of_nonneg_right hcard hL.le
    nlinarith
  change (3 / 4 : ℝ) * x / L ≤ Q
  exact (div_le_iff₀ hL).2 htarget

/-- The real-valued gap equals the difference of consecutive prime values. -/
theorem primeGap_cast (i : ℕ) : (primeGap i : ℝ) =
    (Nat.nth Nat.Prime (i + 1) : ℝ) - Nat.nth Nat.Prime i := by
  have hinc := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show i < i + 1 by omega)
  simp only [primeGap, Nat.cast_sub hinc.le]

/-- The sum of all candidate gaps is at most the length of the dyadic
interval. -/
theorem sum_candidate_gaps_le (X H : ℕ) (hX : 0 < X)
    (hne : (candidates X H).Nonempty) :
    (∑ i ∈ candidates X H, (primeGap i : ℝ)) ≤ (X : ℝ) := by
  let A := Nat.primeCounting (X + H)
  let B := Nat.primeCounting (2 * X) - 1
  have hAB : A ≤ B := by
    obtain ⟨i, hi⟩ := hne
    have hi' := Finset.mem_Ico.mp hi
    dsimp [A, B] at *
    omega
  have hBpos : B < Nat.primeCounting (2 * X) := by
    obtain ⟨i, hi⟩ := hne
    have hi' := Finset.mem_Ico.mp hi
    dsimp [B] at *
    omega
  have hA_count : Nat.count Nat.Prime (X + H + 1) ≤ A := by
    simp [A, Nat.primeCounting, Nat.primeCounting']
  have hA_prime : X + H < Nat.nth Nat.Prime A := by
    have hnth := (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).1 hA_count
    change X + H + 1 ≤ Nat.nth Nat.Prime A at hnth
    omega
  have hB_prime : Nat.nth Nat.Prime B ≤ 2 * X := by
    have hcount : B < Nat.count Nat.Prime (2 * X + 1) := by
      simpa [Nat.primeCounting, Nat.primeCounting'] using hBpos
    have hnth := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).1 hcount
    change Nat.nth Nat.Prime B < 2 * X + 1 at hnth
    omega
  have hsum : (∑ i ∈ candidates X H, (primeGap i : ℝ)) =
      (Nat.nth Nat.Prime B : ℝ) - (Nat.nth Nat.Prime A : ℝ) := by
    change (∑ i ∈ Finset.Ico A B, (primeGap i : ℝ)) = _
    simp_rw [primeGap_cast]
    exact Finset.sum_Ico_sub (fun i => (Nat.nth Nat.Prime i : ℝ)) hAB
  rw [hsum]
  have hA' : (X : ℝ) ≤ Nat.nth Nat.Prime A := by exact_mod_cast (show X ≤ Nat.nth Nat.Prime A by omega)
  have hB' : (Nat.nth Nat.Prime B : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hB_prime
  linarith

#print axioms theta_ratio
#print axioms candidates_bounds
#print axioms eventually_many_candidates
#print axioms sum_candidate_gaps_le
end PositiveGap.Primes
