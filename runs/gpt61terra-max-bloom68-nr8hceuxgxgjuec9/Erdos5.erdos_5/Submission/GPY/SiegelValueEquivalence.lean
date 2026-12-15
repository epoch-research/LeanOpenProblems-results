import Submission.GPY.RealValueReduction

/-!
# Strength of the polylogarithmic value condition

The apparently specialized polylogarithmic `L(1,χ)` lower bound used by the
slow contour is in fact equivalent to the arbitrary-exponent Siegel lower
bound: its quantifier over *all* conductor-range exponents is essential.
This file proves their equivalence; `GPY.SiegelRealValue` separately proves
the Siegel proposition unconditionally.
-/

open Real Filter Finset
open scoped Topology
set_option maxHeartbeats 8000000
namespace GPY.SiegelValueEquivalence
open GPY.RealValueReduction GPY.ScaleBounds GPY.PrimitiveCharacter

/-- One may choose an integer with logarithmic size between an arbitrary
positive scale and that scale plus a fixed threshold. -/
theorem exists_logScale_sandwich (a : ℝ) (ha : 1 ≤ a) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ a ≤ logScale N ∧
      logScale (N + 1) ≤ a + (N₀ : ℝ) + 4 := by
  let t : ℝ := a + (N₀ : ℝ) + 1
  let N : ℕ := ⌈Real.exp t⌉₊
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hexp : 0 < Real.exp t := Real.exp_pos t
  have hceil : Real.exp t ≤ (N : ℝ) := Nat.le_ceil _
  have hceilup : (N : ℝ) < Real.exp t + 1 := Nat.ceil_lt_add_one hexp.le
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hexp hceil
  have hN₀real : (N₀ : ℝ) ≤ N := by
    have h := Real.add_one_le_exp t
    dsimp [t] at h
    have hN₀nonneg : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    linarith
  have hN₀ : N₀ ≤ N := by exact_mod_cast hN₀real
  have hloglo : t ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log hexp hceil
    simpa only [Real.log_exp] using h
  have heone : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hNup : ((N + 1 : ℕ) : ℝ) ≤ 3 * Real.exp t := by
    push_cast
    linarith
  have hlogup : Real.log (((N + 1 : ℕ)) : ℝ) ≤ t + 2 := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ)) hNup
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hexp.ne', Real.log_exp] at h
    have hthree := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  refine ⟨N, hN₀, ?_, ?_⟩
  · dsimp [logScale, t] at *
    have hN₀nonneg : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    linarith
  · dsimp [logScale, t] at *
    linarith

/-- The polylogarithmic value input implies the usual arbitrary-exponent
Siegel bound.  This is a logical reduction; the input is proved separately. -/
theorem siegel_of_polylogRealLValue (hpoly : PolylogRealLValue) : SiegelRealLValue := by
  intro eps heps
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / (8 * eps))
  have h8eps : 0 < 8 * eps := by positivity
  have hDpower : 1 ≤ (8 * eps) * (D : ℝ) := by
    have h := (div_lt_iff₀ h8eps).mp hD
    nlinarith
  obtain ⟨c, hc, hevent⟩ := hpoly D
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hevent
  let K : ℝ := ((N₀ : ℝ) + 5) ^ (1 / 8 : ℝ)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨c / K, by positivity, ?_⟩
  intro q hq0 hq χ hprimitive hsq
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqpos : (0 : ℝ) < q := by linarith
  let a : ℝ := (q : ℝ) ^ (8 * eps)
  have ha : 1 ≤ a := Real.one_le_rpow hqone (by positivity)
  obtain ⟨N, hNge, hscale, hscaleup⟩ := exists_logScale_sandwich a ha N₀
  have hscale0 : 0 ≤ logScale N := by have := logScale_ge_one N; linarith
  have hqpow : (q : ℝ) ≤ a ^ D := by
    calc
      (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (q : ℝ) ^ ((8 * eps) * (D : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hqone hDpower
      _ = a ^ D := by dsimp [a]; rw [Real.rpow_mul hqpos.le, Real.rpow_natCast]
  have hqscale : (q : ℝ) ≤ logScale N ^ D :=
    hqpow.trans (pow_le_pow_left₀ (by linarith : 0 ≤ a) hscale D)
  have hqrange : q ∈ Finset.Icc 2 ⌊logScale N ^ D⌋₊ :=
    Finset.mem_Icc.mpr ⟨hq, Nat.le_floor hqscale⟩
  have hχmem : χ ∈ primitiveSet q := (mem_primitiveSet χ).2 hprimitive
  have hvalue := hN₀ N hNge q hqrange χ hχmem hsq
  have hN₀nonneg : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have hscaleup' : logScale (N + 1) ≤ ((N₀ : ℝ) + 5) * a := by
    nlinarith [mul_nonneg hN₀nonneg (show 0 ≤ a - 1 by linarith)]
  have hQ : 0 < logScale (N + 1) := by have := logScale_ge_one (N + 1); linarith
  have hpower : logScale (N + 1) ^ (1 / 8 : ℝ) ≤ K * (q : ℝ) ^ eps := by
    calc
      _ ≤ (((N₀ : ℝ) + 5) * a) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow hQ.le hscaleup' (by norm_num)
      _ = K * (q : ℝ) ^ eps := by
        dsimp [K, a]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hqpos.le]
        congr 1
        ring
  have hQpow : 0 < logScale (N + 1) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hQ _
  calc
    _ = c / (K * (q : ℝ) ^ eps) := by ring
    _ ≤ c / logScale (N + 1) ^ (1 / 8 : ℝ) :=
      div_le_div_of_nonneg_left hc.le hQpow hpower
    _ ≤ ‖DirichletCharacter.LFunction χ 1‖ := hvalue

/-- The remaining value proposition is logically equivalent to Siegel's
arbitrary-exponent lower bound.  Its proof is supplied separately. -/
theorem polylog_iff_siegel : PolylogRealLValue ↔ SiegelRealLValue :=
  ⟨siegel_of_polylogRealLValue, polylogRealLValue_of_siegel⟩

#print axioms exists_logScale_sandwich
#print axioms siegel_of_polylogRealLValue
#print axioms polylog_iff_siegel
end GPY.SiegelValueEquivalence
