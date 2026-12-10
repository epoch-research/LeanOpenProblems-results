import Submission.PrimeDistribution.Primes
import Submission.Extremal
import Mathlib.Topology.Instances.EReal.Lemmas

/-! The eventual Bose–Chowla lower bound. No asymptotic upper bound is asserted. -/

open Filter
open scoped Topology

namespace Erdos241.PrimeDistribution

/-- For every positive error, the Bose–Chowla coefficient is attained eventually,
not just at a frequent set of prime-power indices. -/
theorem eventually_one_sub_mul_root_le_maxCard (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (Erdos241.Extremal.maxCard N : ℝ) := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_exists_prime_near ε hε)] with N hN
  obtain ⟨p, hp, hlo, hhi⟩ := hN
  have hcube : (p : ℝ)^3 ≤ N := by
    calc
      _ ≤ ((N : ℝ)^((1 : ℝ)/3))^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 3
      _ = N := by
        rw [one_div]
        exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) (by decide : (3 : ℕ) ≠ 0)
  have hpN : p^3 ≤ N := by exact_mod_cast hcube
  have hm : p ≤ Erdos241.Extremal.maxCard N :=
    (Erdos241.Extremal.prime_pow_le_maxCard_cube p hp.isPrimePow).trans
      (Erdos241.Extremal.maxCard_mono hpN)
  exact hlo.trans (by exact_mod_cast hm)

/-- The full `liminf ≥ 1` lower assertion in epsilon/eventual form. -/
theorem eventually_one_sub_le_ratio (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      1 - ε ≤ (Erdos241.Extremal.maxCard N : ℝ) / (N : ℝ)^((1 : ℝ)/3) := by
  filter_upwards [eventually_one_sub_mul_root_le_maxCard ε hε,
    eventually_ge_atTop (1 : ℕ)] with N hN hNpos
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hpos _)).mpr hN

/-- A literal `liminf ≥ 1` statement in the extended reals. The codomain avoids
requiring any upper bound merely to express the lower result. -/
theorem one_le_liminf_ratio :
    (1 : EReal) ≤ Filter.liminf
      (fun N : ℕ => (((Erdos241.Extremal.maxCard N : ℝ) / (N : ℝ)^((1 : ℝ)/3) : ℝ) : EReal)) atTop := by
  apply (Filter.le_liminf_iff').mpr
  intro y hy
  obtain ⟨r, hyr, hr⟩ := EReal.exists_between_coe_real hy
  have hr1 : r < 1 := by exact_mod_cast hr
  filter_upwards [eventually_one_sub_le_ratio (1-r) (sub_pos.mpr hr1)] with N hN
  apply hyr.le.trans
  have h : r ≤ (Erdos241.Extremal.maxCard N : ℝ) / (N : ℝ)^((1 : ℝ)/3) := by linarith
  exact_mod_cast h

end Erdos241.PrimeDistribution
