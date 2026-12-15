import Mathlib

/-!
# Logarithmic comparison for the Erdős large-power cutoff

The exact threshold from the Tao/Elsholtz proof eventually dominates every
fixed power of `1 + log N`.  We also record the corresponding elementary
fact that every such polylogarithm is eventually at most `N`.  These lemmas
make it possible to use a smaller, simpler threshold in the finite sieve
without losing any of the originally specified exceptional inputs.
-/

open Filter Asymptotics
open scoped Topology
namespace Erdos975PowerThreshold975

/-- The real threshold in the source proof.  We will use it only eventually,
where the denominator is positive. -/
noncomputable def sourcePowerThreshold (N : ℕ) : ℝ :=
  (N : ℝ) ^ (1 / (8 * (Real.log (Real.log (N : ℝ))) ^ 2))

/-- Every fixed power of `1 + log x` is eventually at most `x`. -/
theorem polylog_pow_eventually_le_id (B : ℕ) :
    ∀ᶠ x : ℝ in atTop, (1 + Real.log x) ^ B ≤ x := by
  have ho : ∀ᶠ x : ℝ in atTop,
      ((2 ^ B : ℕ) : ℝ) * ‖Real.log x ^ B‖ ≤ ‖x‖ :=
    (Asymptotics.isLittleO_iff_nat_mul_le'.mp
      (Real.isLittleO_pow_log_id_atTop (n := B))) (2 ^ B)
  have hl : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [ho, hl, eventually_ge_atTop (2 : ℝ)] with x ho hxlog hx
  have hx0 : 0 ≤ x := by linarith
  have hlog0 : 0 ≤ Real.log x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog0 _),
    Real.norm_eq_abs, abs_of_nonneg hx0] at ho
  have hL : 1 + Real.log x ≤ 2 * Real.log x := by linarith
  calc
    (1 + Real.log x) ^ B ≤ (2 * Real.log x) ^ B :=
      pow_le_pow_left₀ (by positivity) hL B
    _ = ((2 ^ B : ℕ) : ℝ) * Real.log x ^ B := by simp [mul_pow]
    _ ≤ x := ho

/-- Natural-input version, including every rounding convention explicitly. -/
theorem polylog_pow_eventually_le_nat (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, (1 + Real.log (N : ℝ)) ^ B ≤ (N : ℝ) :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (polylog_pow_eventually_le_id B)

/-- The exact source threshold eventually dominates every prescribed
polylogarithm.  In particular, this includes the cutoff needed for any
specified power saving of `log N`. -/
theorem source_threshold_dominates_polylog (B : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (1 + Real.log (N : ℝ)) ^ B ≤ sourcePowerThreshold N := by
  let t : ℕ → ℝ := fun N ↦ Real.log (N : ℝ)
  let u : ℕ → ℝ := fun N ↦ Real.log (t N)
  have ht : Tendsto t atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto u atTop atTop := Real.tendsto_log_atTop.comp ht
  have hc : ∀ᶠ x : ℝ in atTop,
      ((16 * B : ℕ) : ℝ) * ‖Real.log x ^ 3‖ ≤ ‖x‖ :=
    (Asymptotics.isLittleO_iff_nat_mul_le'.mp
      (Real.isLittleO_pow_log_id_atTop (n := 3))) (16 * B)
  have hc' := ht.eventually hc
  filter_upwards [hc', ht.eventually (eventually_ge_atTop (2 : ℝ)),
    hu.eventually (eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop (2 : ℕ)]
    with N hcN htN huN hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ht0 : 0 ≤ t N := by linarith
  have hu0 : 0 ≤ u N := by linarith
  have hcubic : 16 * (B : ℝ) * (u N) ^ 3 ≤ t N := by
    change ((16 * B : ℕ) : ℝ) * ‖(u N) ^ 3‖ ≤ ‖t N‖ at hcN
    simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu0 _),
      abs_of_nonneg ht0, Nat.cast_mul, Nat.cast_ofNat] at hcN
    exact hcN
  have htlarge : 1 + t N ≤ (t N) ^ 2 := by nlinarith
  have hlogL : Real.log (1 + t N) ≤ 2 * u N := by
    have h := Real.log_le_log (show 0 < 1 + t N by linarith) htlarge
    rw [Real.log_pow] at h
    simpa only [Nat.cast_ofNat, u] using h
  have hden : 0 < 8 * (u N) ^ 2 := by positivity
  have hmul : (B : ℝ) * Real.log (1 + t N) * (8 * (u N) ^ 2) ≤ t N := by
    calc
      _ ≤ ((B : ℝ) * (2 * u N)) * (8 * (u N) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hlogL (by positivity)
      _ = 16 * (B : ℝ) * (u N) ^ 3 := by ring
      _ ≤ t N := hcubic
  change (1 + t N) ^ B ≤ (N : ℝ) ^ (1 / (8 * (u N) ^ 2))
  apply Real.le_rpow_of_log_le hNpos
  rw [Real.log_pow]
  calc
    (B : ℝ) * Real.log (1 + t N) ≤ t N / (8 * (u N) ^ 2) :=
      (le_div_iff₀ hden).mpr hmul
    _ = (1 / (8 * (u N) ^ 2)) * Real.log (N : ℝ) := by dsimp [t]; ring

#print axioms polylog_pow_eventually_le_id
#print axioms polylog_pow_eventually_le_nat
#print axioms source_threshold_dominates_polylog

end Erdos975PowerThreshold975
