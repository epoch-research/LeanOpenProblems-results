import Submission.UpperRatio
import Submission.Exponential

/-!
# A positive-density result for large consecutive Ramsey ratios

This is an unconditional **partial** result toward Erdős problem 812.  It
shows that a positive fraction of the indices in sufficiently long initial
intervals have `R(k+1) / R(k) > 5/4`.  It does not show a lower bound for
*every* sufficiently large consecutive ratio.

The proof uses only integer arithmetic.  If `4 * b ≤ 5 * a` then
`b^3 ≤ 2 * a^3`, since `5^3 < 2 * 4^3`.  The global upper ratio gives
`b^3 ≤ 2^22 * a^3`.  Telescoping these cubed inequalities and comparing
with the exponential lower bound makes the number of exceptions quantitative.
-/

open Combinatorics

namespace RatioDensityRamsey

/-- Indices in `[a, a+m)` on which `4 * f(k+1) > 5 * f(k)`.  When `f(k)`
is positive, this is equivalent to the successive ratio exceeding `5/4`. -/
def goodIndices (f : ℕ → ℕ) (a m : ℕ) : Finset ℕ :=
  (Finset.Ico a (a + m)).filter (fun k => 5 * f k < 4 * f (k + 1))

private lemma goodIndices_succ (f : ℕ → ℕ) (a m : ℕ) :
    goodIndices f a (m + 1) =
      if 5 * f (a + m) < 4 * f ((a + m) + 1) then
        insert (a + m) (goodIndices f a m)
      else goodIndices f a m := by
  unfold goodIndices
  rw [show a + (m + 1) = (a + m) + 1 by omega,
    Nat.Ico_succ_right_eq_insert_Ico (by omega), Finset.filter_insert]

private lemma endpoint_not_mem (f : ℕ → ℕ) (a m : ℕ) :
    a + m ∉ goodIndices f a m := by
  simp only [goodIndices, Finset.mem_filter, Finset.mem_Ico]
  omega

/-- Cubing turns a ratio at most `5/4` into an integer factor at most `2`. -/
private lemma cube_of_bad_step (a b : ℕ) (h : 4 * b ≤ 5 * a) :
    b ^ 3 ≤ 2 * a ^ 3 := by
  have hp := Nat.pow_le_pow_left h 3
  have hp' : 64 * b ^ 3 ≤ 125 * a ^ 3 := by
    simpa only [mul_pow, Nat.reducePow] using hp
  omega

/-- Cubing a ratio at most `130` gives a factor at most `2^22`. -/
private lemma cube_of_upper_step (a b : ℕ) (h : b ≤ 130 * a) :
    b ^ 3 ≤ 2 ^ 22 * a ^ 3 := by
  calc
    b ^ 3 ≤ (130 * a) ^ 3 := Nat.pow_le_pow_left h 3
    _ = 130 ^ 3 * a ^ 3 := by rw [mul_pow]
    _ ≤ 2 ^ 22 * a ^ 3 := Nat.mul_le_mul_right _ (by norm_num)

/-- A discrete telescoping lemma.  A bad step costs one binary exponent,
while a good step costs at most 22. -/
theorem cube_telescope (f : ℕ → ℕ) (a : ℕ)
    (hupper : ∀ k, a ≤ k → f (k + 1) ≤ 130 * f k) (m : ℕ) :
    f (a + m) ^ 3 ≤
      f a ^ 3 * 2 ^ (m + 21 * (goodIndices f a m).card) := by
  induction m with
  | zero => simp [goodIndices]
  | succ m ih =>
    have hup := hupper (a + m) (by omega)
    by_cases hgood : 5 * f (a + m) < 4 * f ((a + m) + 1)
    · have hcard : (goodIndices f a (m + 1)).card =
          (goodIndices f a m).card + 1 := by
        rw [goodIndices_succ, if_pos hgood,
          Finset.card_insert_of_notMem (endpoint_not_mem f a m)]
      have hstep := cube_of_upper_step (f (a + m)) (f ((a + m) + 1)) hup
      have hexp : (m + 1) + 21 * ((goodIndices f a m).card + 1) =
          (m + 21 * (goodIndices f a m).card) + 22 := by omega
      calc
        f (a + (m + 1)) ^ 3 = f ((a + m) + 1) ^ 3 := by rw [Nat.add_assoc]
        _ ≤ 2 ^ 22 * f (a + m) ^ 3 := hstep
        _ ≤ 2 ^ 22 * (f a ^ 3 * 2 ^ (m + 21 * (goodIndices f a m).card)) :=
          Nat.mul_le_mul_left _ ih
        _ = f a ^ 3 * 2 ^ ((m + 1) + 21 * (goodIndices f a (m + 1)).card) := by
          rw [hcard, hexp, pow_add]
          ring
    · have hcard : (goodIndices f a (m + 1)).card =
          (goodIndices f a m).card := by
        rw [goodIndices_succ, if_neg hgood]
      have hbad : 4 * f ((a + m) + 1) ≤ 5 * f (a + m) := by omega
      have hstep := cube_of_bad_step (f (a + m)) (f ((a + m) + 1)) hbad
      have hexp : (m + 1) + 21 * (goodIndices f a m).card =
          (m + 21 * (goodIndices f a m).card) + 1 := by omega
      calc
        f (a + (m + 1)) ^ 3 = f ((a + m) + 1) ^ 3 := by rw [Nat.add_assoc]
        _ ≤ 2 * f (a + m) ^ 3 := hstep
        _ ≤ 2 * (f a ^ 3 * 2 ^ (m + 21 * (goodIndices f a m).card)) :=
          Nat.mul_le_mul_left _ ih
        _ = f a ^ 3 * 2 ^ ((m + 1) + 21 * (goodIndices f a (m + 1)).card) := by
          rw [hcard, hexp, pow_succ]
          ring

local notation "R" => hypergraphRamsey 2

/-- For all `m`, the number of indices `k ∈ [192,192+m)` with
`4 * R(k+1) > 5 * R(k)` is at least `(m-1729)/42` (with natural subtraction).
The displayed affine form avoids rounding. -/
theorem five_fourths_affine_lower (m : ℕ) :
    m ≤ 1729 + 42 * (goodIndices R 192 m).card := by
  let s := (goodIndices R 192 m).card
  have htel : R (192 + m) ^ 3 ≤ R 192 ^ 3 * 2 ^ (m + 21 * s) := by
    exact cube_telescope R 192 (fun k hk => Erdos812UpperRatio.upper_ratio_explicit k hk) m
  have hbase : R 192 ^ 3 ≤ (2 : ℕ) ^ 1152 := by
    calc
      R 192 ^ 3 ≤ ((4 : ℕ) ^ 192) ^ 3 :=
        Nat.pow_le_pow_left (hypergraphRamsey_two_le_four_pow 192) 3
      _ = (2 : ℕ) ^ 1152 := by
        have hfour : (4 : ℕ) ^ 192 = 2 ^ (2 * 192) := by rw [pow_mul]; norm_num
        rw [hfour, ← pow_mul]
  have hupper : R (192 + m) ^ 3 ≤ (2 : ℕ) ^ (1152 + m + 21 * s) := by
    calc
      R (192 + m) ^ 3 ≤ R 192 ^ 3 * 2 ^ (m + 21 * s) := htel
      _ ≤ 2 ^ 1152 * 2 ^ (m + 21 * s) := Nat.mul_le_mul_right _ hbase
      _ = 2 ^ (1152 + m + 21 * s) := by rw [← pow_add, Nat.add_assoc]
  have hlower : (2 : ℕ) ^ (3 * ((192 + m) / 2)) < R (192 + m) ^ 3 := by
    have hl := ExponentialRamsey.two_pow_half_lt_ramsey (192 + m) (by omega)
    have hc := Nat.pow_lt_pow_left hl (by decide : 3 ≠ 0)
    simpa only [← pow_mul, Nat.mul_comm] using hc
  have hexp : 3 * ((192 + m) / 2) < 1152 + m + 21 * s :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlower.trans_le hupper)
  dsimp [s] at hexp
  omega

/-- In each sufficiently long interval `[192,192+m)`, the number of indices
with growth greater than `5/4` is at least `m/100`, in the precise sense
`m ≤ 100 * count`.  The explicit length threshold is `3000`. -/
theorem five_fourths_density_explicit (m : ℕ) (hm : 3000 ≤ m) :
    m ≤ 100 * (goodIndices R 192 m).card := by
  have h := five_fourths_affine_lower m
  omega

/-- The same quantitative result written as a bound on the integer quotient. -/
theorem five_fourths_density_div (m : ℕ) (hm : 3000 ≤ m) :
    m / 100 ≤ (goodIndices R 192 m).card := by
  have h := five_fourths_density_explicit m hm
  omega

/-- The same set of indices, expressed using real quotients. -/
noncomputable def ratioGoodIndices (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 192 (192 + m)).filter (fun k =>
    (5 : ℝ) / 4 < (R (k + 1) : ℝ) / (R k : ℝ))

/-- Membership spells out the interval and strict real-ratio inequality. -/
theorem mem_ratioGoodIndices (m k : ℕ) :
    k ∈ ratioGoodIndices m ↔
      192 ≤ k ∧ k < 192 + m ∧ (5 : ℝ) / 4 < (R (k + 1) : ℝ) / (R k : ℝ) := by
  classical
  simp [ratioGoodIndices, Finset.mem_Ico, and_assoc]

/-- At the relevant indices the denominator is positive, so the integer
comparison really is the stated strict ratio inequality. -/
theorem five_fourths_ratio_iff (k : ℕ) (hk : 192 ≤ k) :
    (5 : ℝ) / 4 < (R (k + 1) : ℝ) / (R k : ℝ) ↔ 5 * R k < 4 * R (k + 1) := by
  have hnat : 0 < R k :=
    (show 0 < 2 ^ (k / 2) by positivity).trans
      (ExponentialRamsey.two_pow_half_lt_ramsey k (by omega))
  have hpos : (0 : ℝ) < (R k : ℝ) := by exact_mod_cast hnat
  rw [lt_div_iff₀ hpos]
  constructor
  · intro h
    have hreal : (5 : ℝ) * (R k : ℝ) < 4 * (R (k + 1) : ℝ) := by linarith
    exact_mod_cast hreal
  · intro h
    have hreal : (5 : ℝ) * (R k : ℝ) < 4 * (R (k + 1) : ℝ) := by exact_mod_cast h
    linarith

/-- The real-quotient and integer-comparison versions count the same indices. -/
theorem ratioGoodIndices_eq_goodIndices (m : ℕ) :
    ratioGoodIndices m = goodIndices R 192 m := by
  classical
  unfold ratioGoodIndices goodIndices
  apply Finset.filter_congr
  intro k hk
  exact five_fourths_ratio_iff k (Finset.mem_Ico.mp hk).1

/-- Explicit positive-density theorem in the real quotient formulation. -/
theorem five_fourths_ratio_density_explicit (m : ℕ) (hm : 3000 ≤ m) :
    m ≤ 100 * (ratioGoodIndices m).card := by
  rw [ratioGoodIndices_eq_goodIndices]
  exact five_fourths_density_explicit m hm

/-- Equivalently, the cardinality is at least the real number `m/100`. -/
theorem five_fourths_ratio_density_real (m : ℕ) (hm : 3000 ≤ m) :
    (m : ℝ) / 100 ≤ ((ratioGoodIndices m).card : ℝ) := by
  have h : (m : ℝ) ≤ 100 * ((ratioGoodIndices m).card : ℝ) := by
    exact_mod_cast five_fourths_ratio_density_explicit m hm
  linarith

/-- The positive-density assertion holds for all sufficiently large `m`. -/
theorem five_fourths_ratio_density_eventually :
    ∀ᶠ m : ℕ in Filter.atTop, m ≤ 100 * (ratioGoodIndices m).card :=
  Filter.eventually_atTop.mpr ⟨3000, five_fourths_ratio_density_explicit⟩

/-- The explicit integer version with the interval and filter displayed. -/
theorem five_fourths_density_in_Ico (m : ℕ) (hm : 3000 ≤ m) :
    m ≤ 100 * ((Finset.Ico 192 (192 + m)).filter (fun k =>
      5 * R k < 4 * R (k + 1))).card := by
  simpa only [goodIndices] using five_fourths_density_explicit m hm

open Classical in
/-- The explicit real-ratio version with the interval and filter displayed. -/
theorem five_fourths_ratio_density_in_Ico (m : ℕ) (hm : 3000 ≤ m) :
    (m : ℝ) / 100 ≤ (((Finset.Ico 192 (192 + m)).filter (fun k =>
      (5 : ℝ) / 4 < (R (k + 1) : ℝ) / (R k : ℝ))).card : ℝ) := by
  simpa only [ratioGoodIndices] using five_fourths_ratio_density_real m hm

open Classical in
/-- A literal `sufficiently large m` version of the real-ratio result. -/
theorem five_fourths_ratio_density_in_Ico_eventually :
    ∀ᶠ m : ℕ in Filter.atTop,
      (m : ℝ) / 100 ≤ (((Finset.Ico 192 (192 + m)).filter (fun k =>
        (5 : ℝ) / 4 < (R (k + 1) : ℝ) / (R k : ℝ))).card : ℝ) :=
  Filter.eventually_atTop.mpr ⟨3000, five_fourths_ratio_density_in_Ico⟩

end RatioDensityRamsey

#print axioms RatioDensityRamsey.cube_telescope
#print axioms RatioDensityRamsey.five_fourths_affine_lower
#print axioms RatioDensityRamsey.five_fourths_density_explicit
#print axioms RatioDensityRamsey.five_fourths_density_div
#print axioms RatioDensityRamsey.mem_ratioGoodIndices
#print axioms RatioDensityRamsey.five_fourths_ratio_iff
#print axioms RatioDensityRamsey.ratioGoodIndices_eq_goodIndices
#print axioms RatioDensityRamsey.five_fourths_ratio_density_explicit
#print axioms RatioDensityRamsey.five_fourths_ratio_density_real
#print axioms RatioDensityRamsey.five_fourths_ratio_density_eventually
#print axioms RatioDensityRamsey.five_fourths_density_in_Ico
#print axioms RatioDensityRamsey.five_fourths_ratio_density_in_Ico
#print axioms RatioDensityRamsey.five_fourths_ratio_density_in_Ico_eventually
