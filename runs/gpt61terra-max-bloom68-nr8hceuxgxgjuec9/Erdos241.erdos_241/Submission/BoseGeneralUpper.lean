import Submission.BoseCounting

/-!
# An explicit upper bound for every positive exponent

Counting all multisets gives the standard elementary upper constant
`(r! r)^(1/r)` for the normalized extremal function.  This is independent of
the Bose–Chowla construction and works for every `r ≥ 1`.
-/

open Filter Finset Topology

namespace BoseGeneralUpper

/-- Sharpened elementary polynomial bound (including `N = 0`). -/
theorem f_power_bound {r : ℕ} (hr : 0 < r) (N : ℕ) :
    (Erdos241.f N r : ℝ)^r ≤ (r.factorial : ℝ) * (r : ℝ) * (N : ℝ) := by
  let k := Erdos241.f N r
  have hs : (k + r - 1 + 1 - r : ℕ) = k := by omega
  have hlow := (Nat.pow_le_choose (α := ℝ) r (k + r - 1))
  rw [hs] at hlow
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hmul : (k : ℝ)^r ≤ ((k + r - 1).choose r : ℝ) * (r.factorial : ℝ) := by
    have h := (div_le_iff₀ hfac).mp hlow
    simpa only [Nat.cast_pow] using h
  have hhighNat : (k+r-1).choose r ≤ r*N := by
    have h := BoseCounting.f_choose_bound_tight N r
    dsimp only [k]
    omega
  have hhigh : ((k+r-1).choose r : ℝ) ≤ (r : ℝ) * (N : ℝ) := by
    exact_mod_cast hhighNat
  dsimp only [k] at hmul hhigh
  have hnonneg : (0 : ℝ) ≤ r.factorial := by positivity
  nlinarith

/-- Constant given by the elementary unordered-sum count. -/
noncomputable def upperConstant (r : ℕ) : ℝ :=
  ((r.factorial : ℝ) * (r : ℝ))^((1 : ℝ) / (r : ℝ))

lemma upperConstant_nonneg (r : ℕ) : 0 ≤ upperConstant r := by
  apply Real.rpow_nonneg
  positivity

lemma upperConstant_pow {r : ℕ} (hr : 0 < r) :
    (upperConstant r)^r = (r.factorial : ℝ) * (r : ℝ) := by
  simpa only [upperConstant, one_div] using
    (Real.rpow_inv_natCast_pow (x := (r.factorial : ℝ) * (r : ℝ))
      (by positivity) (by omega : r ≠ 0))

/-- The normalized ratio is uniformly bounded by the natural counting constant. -/
theorem ratio_le_upperConstant {r N : ℕ} (hr : 0 < r) (hN : 0 < N) :
    (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N ≤ upperConstant r := by
  have hs : 0 < BoseAsymptotic.scale r N := BoseAsymptotic.scale_pos hN
  have hp : (Erdos241.f N r : ℝ)^r ≤
      (upperConstant r * BoseAsymptotic.scale r N)^r := by
    calc
      _ ≤ (r.factorial : ℝ) * (r : ℝ) * (N : ℝ) := f_power_bound hr N
      _ = (upperConstant r * BoseAsymptotic.scale r N)^r := by
        rw [mul_pow, upperConstant_pow hr, BoseAsymptotic.scale_pow r N (by omega)]
  have hroot : (Erdos241.f N r : ℝ) ≤ upperConstant r * BoseAsymptotic.scale r N :=
    (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (upperConstant_nonneg r) hs.le)
      (by omega : r ≠ 0)).mp hp
  exact (div_le_iff₀ hs).2 hroot

/-- The real upper limit is bounded by the same constant. -/
theorem limsup_ratio_le_upperConstant {r : ℕ} (hr : 0 < r) :
    Filter.limsup (fun N : ℕ =>
      (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop ≤ upperConstant r := by
  have hco : IsCoboundedUnder (· ≤ ·) atTop (fun N : ℕ =>
      (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) := by
    apply IsCoboundedUnder.of_frequently_ge (a := (0 : ℝ))
    apply (Filter.Eventually.of_forall ?_).frequently
    intro N
    apply div_nonneg (by positivity)
    exact Real.rpow_nonneg (by positivity) _
  apply Filter.limsup_le_of_le hco
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact ratio_le_upperConstant hr (by omega)

#print axioms f_power_bound
#print axioms ratio_le_upperConstant
#print axioms limsup_ratio_le_upperConstant

end BoseGeneralUpper
