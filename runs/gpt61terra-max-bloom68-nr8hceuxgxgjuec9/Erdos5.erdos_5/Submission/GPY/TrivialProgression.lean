import Submission.GPY.Progressions
import Submission.GPY.TotientHarmonic

/-!
# A uniform elementary bound for progression discrepancies

For `0 < q ≤ X` and `h ≤ X`, the prime-log sum over a single residue class
in `(X+h,2X+h]` is at most `(X/q+1) log(3X)`.  Together with the elementary
bound `q/φ(q) ≤ (1+log q)^2`, this supplies a concrete trivial bound for the
squared-error Cauchy step.  It is not a substitute for the average-error
Bombieri–Vinogradov theorem.
-/

open Finset
open scoped BigOperators

namespace GPY.TrivialProgression

open GPY.Progressions GPY.TotientHarmonic

/-- Every full period of a fixed reduced residue count contains one element. -/
theorem residue_full_period_card (start q a : ℕ) (hq : 0 < q) (ha : a < q) :
    ((Finset.Ico start (start + q)).filter (fun n => n % q = a)).card = 1 := by
  have hp : Function.Periodic (fun n : ℕ => n % q = a) q := by
    intro n
    simp
  rw [Nat.filter_Ico_card_eq_of_periodic start q _ hp]
  simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, hq.ne', Nat.div_self hq] using
    Nat.count_modEq_card q hq a

/-- A residue class occurs at most `floor(len/q)+1` times in any interval of
length `len`. -/
theorem residue_interval_card_le (start len q a : ℕ) (hq : 0 < q) (ha : a < q) :
    ((Finset.Ico start (start + len)).filter (fun n => n % q = a)).card ≤ len / q + 1 := by
  classical
  conv_lhs => rw [← Nat.mod_add_div len q]
  induction len / q with
  | zero =>
    rw [← residue_full_period_card start q a hq ha]
    simp only [add_zero, mul_zero, zero_add]
    gcongr
    exact (Nat.mod_lt len hq).le
  | succ i ih =>
    simp only [Nat.mul_succ]
    simp_rw [← add_assoc] at ih ⊢
    calc
      #{n ∈ Finset.Ico start (start + len % q + q * i + q) | n % q = a}
          ≤ #{n ∈ Finset.Ico start (start + len % q + q * i) ∪
            Finset.Ico (start + len % q + q * i) (start + len % q + q * i + q) |
              n % q = a} := by
        gcongr
        exact Finset.Ico_subset_Ico_union_Ico
      _ ≤ #{n ∈ Finset.Ico start (start + len % q + q * i) | n % q = a} + 1 := by
        rw [Finset.filter_union, ← residue_full_period_card (start + len % q + q * i) q a hq ha]
        exact Finset.card_union_le _ _
      _ ≤ _ := by omega

/-- The same count for the GPY dyadic interval `(X,2X]`. -/
theorem residue_dyadic_card_le (X q a : ℕ) (hq : 0 < q) (ha : a < q) :
    ((Finset.Ioc X (2 * X)).filter (fun n => n % q = a)).card ≤ X / q + 1 := by
  have heq : Finset.Ioc X (2 * X) = Finset.Ico (X + 1) ((X + 1) + X) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [heq]
  exact residue_interval_card_le (X + 1) X q a hq ha

/-- The prime-log function is nonnegative. -/
theorem theta_nonneg (m : ℕ) : 0 ≤ Detector.theta m := by
  classical
  unfold Detector.theta
  split_ifs
  · exact Real.log_natCast_nonneg m
  · rfl

/-- Uniform upper bound for an individual prime logarithm in the window. -/
theorem theta_le_log_threeX {X n h : ℕ} (_hX : 1 ≤ X) (hn : n ≤ 2 * X) (hh : h ≤ X) :
    Detector.theta (n + h) ≤ Real.log (3 * (X : ℝ)) := by
  classical
  have hlog : 0 ≤ Real.log (3 * (X : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (3 * X)
  unfold Detector.theta
  split_ifs with hp
  · apply Real.log_le_log
    · exact_mod_cast hp.pos
    · have hle : n + h ≤ 3 * X := by omega
      exact_mod_cast hle
  · exact hlog

/-- A dyadic progression sum is bounded by the number of residue positions
times the maximal prime logarithm. -/
theorem primeProgression_le (X q a h : ℕ) (hX : 1 ≤ X) (hq : 0 < q)
    (ha : a < q) (hh : h ≤ X) :
    0 ≤ primeProgression X q a h ∧
      primeProgression X q a h ≤ ((X / q + 1 : ℕ) : ℝ) * Real.log (3 * (X : ℝ)) := by
  classical
  let A := (Finset.Ioc X (2 * X)).filter (fun n => n % q = a)
  have heq : primeProgression X q a h = ∑ n ∈ A, Detector.theta (n + h) := by
    simp [primeProgression, A, Finset.sum_filter]
  have hcount : (A.card : ℝ) ≤ ((X / q + 1 : ℕ) : ℝ) := by
    exact_mod_cast residue_dyadic_card_le X q a hq ha
  have hlog : 0 ≤ Real.log (3 * (X : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (3 * X)
  constructor
  · rw [heq]
    exact Finset.sum_nonneg (fun _ _ => theta_nonneg _)
  · rw [heq]
    calc
      _ ≤ ∑ _n ∈ A, Real.log (3 * (X : ℝ)) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
        exact theta_le_log_threeX hX hn'.2 hh
      _ = (A.card : ℝ) * Real.log (3 * (X : ℝ)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount hlog

/-- A concrete uniform trivial bound for all shifted dyadic progression
errors, valid even without a coprimality assumption on the residue. -/
theorem progressionError_trivial (X q a h : ℕ) (hX : 1 ≤ X)
    (hq : 0 < q) (hqX : q ≤ X) (ha : a < q) (hh : h ≤ X) :
    (q : ℝ) * |progressionError X q a h| ≤
      2 * (X : ℝ) * Real.log (3 * (X : ℝ)) +
        (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 := by
  have hP := primeProgression_le X q a h hX hq ha hh
  have hmain : 0 ≤ (X : ℝ) / (q.totient : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlog : 0 ≤ Real.log (3 * (X : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (3 * X)
  have hcount : q * (X / q + 1) ≤ 2 * X := by
    have hd := Nat.mul_div_le X q
    nlinarith
  have hcountR : (q : ℝ) * ((X / q + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
    exact_mod_cast hcount
  have hPbound : (q : ℝ) * primeProgression X q a h ≤
      2 * (X : ℝ) * Real.log (3 * (X : ℝ)) := by
    calc
      _ ≤ (q : ℝ) * (((X / q + 1 : ℕ) : ℝ) * Real.log (3 * (X : ℝ))) :=
        mul_le_mul_of_nonneg_left hP.2 (Nat.cast_nonneg q)
      _ = ((q : ℝ) * ((X / q + 1 : ℕ) : ℝ)) * Real.log (3 * (X : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcountR hlog
  have hlogq : Real.log (q : ℝ) ≤ Real.log (X : ℝ) := by
    apply Real.log_le_log (by exact_mod_cast hq)
    exact_mod_cast hqX
  have hratio : (q : ℝ) / (q.totient : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 := by
    apply (totient_ratio_le_log_sq q hq).trans
    apply pow_le_pow_left₀
    · linarith [Real.log_natCast_nonneg q]
    · linarith
  have hmainbound : (q : ℝ) * ((X : ℝ) / (q.totient : ℝ)) ≤
      (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 2 := by
    calc
      _ = (X : ℝ) * ((q : ℝ) / (q.totient : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg X)
  have habs : |progressionError X q a h| ≤
      primeProgression X q a h + (X : ℝ) / (q.totient : ℝ) := by
    unfold progressionError
    simpa [abs_of_nonneg hP.1, abs_of_nonneg hmain] using
      (abs_sub (primeProgression X q a h) ((X : ℝ) / (q.totient : ℝ)))
  have habsq := mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  nlinarith

#print axioms residue_full_period_card
#print axioms residue_interval_card_le
#print axioms residue_dyadic_card_le
#print axioms theta_nonneg
#print axioms theta_le_log_threeX
#print axioms primeProgression_le
#print axioms progressionError_trivial

end GPY.TrivialProgression
