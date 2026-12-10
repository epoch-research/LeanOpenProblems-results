import Submission.Proof.Diag10
import Submission.Proof.BinKernel1

/-! # The shifted lower bound for the prime band in the actual middle kernel -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Diag10
open Finset Filter SelMass1 KernelCoeff1 Third10

/-- Canonical band, for every real cutoff in the power range. -/
theorem G_band {e ε:ℝ} (he : 0<e) (hε : 0<ε) :
    ∀ᶠ W:ℕ in atTop, ∀ R : ℕ, (W:ℝ)^e ≤ Real.log R →
      Real.log R + (1-ε)*Real.log W ≤ G (R.primesLE \ W.primesLE) R / fullV W := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (moduli_lower he hε)] with W hW
  intro R hR
  let P := R.primesLE \ W.primesLE
  have hp : ∀ p∈P,p.Prime := fun _ h ↦ (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  have hall (p : ℕ) (h : p∈R.primesLE) (hh : (W:ℝ) < p) : p∈P :=
    mem_sdiff.mpr ⟨h,fun h' ↦ (Nat.not_le_of_gt (by exact_mod_cast hh)) (Nat.mem_primesLE.mp h').1⟩
  have hs : (basis P R).image modulus ⊆ moduli P R := by rfl
  rw [le_div_iff₀ (fullV_pos _),BinKernel1.G_nat _ _ hp]
  simpa only [Nat.floor_natCast,one_div] using hW R P _ hR hall hs

/-- Actual f357 grid. The lower end of its interval for `log R` is already sufficient. -/
theorem G_grid {ε:ℝ} (hε : 0<ε) (N:ℕ) (hN:0<N) : ∀ᶠ b:ℕ in atTop,
    let W := b^(1000*N)
    ∀ R:ℕ, 2*(b:ℝ)^2 ≤ Real.log R →
      Real.log R+(1-ε)*Real.log W ≤ G (R.primesLE \ W.primesLE) R / fullV W := by
  let L := 1000*N
  have hL : 0<L := Nat.mul_pos (by norm_num) hN
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  filter_upwards [(tendsto_pow_atTop hL.ne').eventually (G_band (one_div_pos.mpr hL') hε),
    eventually_ge_atTop (1:ℕ)] with b h hb
  intro W R hR
  apply h R
  rw [Nat.cast_pow, ←Real.rpow_natCast, ←Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hL'.ne',Real.rpow_one]
  have h' : (1:ℝ)≤b := by exact_mod_cast hb
  nlinarith

#print axioms G_band
#print axioms G_grid
end Erdos970.Diag10
