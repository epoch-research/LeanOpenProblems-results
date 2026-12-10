import Submission.Proof.Group127Volume
import Submission.Proof.Group127Identity

/-! # Weighted prefactor bound (6)

The only price for the fixed defect is its reciprocal mass. This is one
for the sentinel, at most `2ε` in the forced run, and at worst `1+log N`
even with an unrestricted bank (only realized defects can occur). -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 Real
noncomputable section

/-- Explicit finite estimate. `E` bounds the two upper log exponents. For
complete dyads or any of their masks, take `E=max (2*M) (α*B)`. -/
theorem budget : ∃ C > (0:ℝ), ∀ (F : Family) (N H : ℕ) (E : ℝ), F.cap ≤ N → 1 ≤ log N →
    (H:ℝ) ≤ F.W^4 → 0 ≤ E → (∀ q ∈ F.Q, (q:ℝ) ≤ (log N)^E) → (∀ s ∈ F.S, (s:ℝ) ≤ (log N)^E) →
    ∑ g ∈ groups F H, prefactor F g ≤ C * 2^(F.r+1) * F.X^2 * F.W^6 * (log N)^4 * recip (poles F) *
      ((1+E/log 2)*(1+log (log N)))^(F.r+1) := by
  obtain ⟨C,hC,cf⟩ := Family.fixedCoeff_log_bound
  refine ⟨8*C,by positivity,?_⟩
  intro F N H E cn hL cut hE hq hs
  let L := log N; let V := (boxes F).card; let A := C*L^3*2^(F.r+1); let Z := F.X*F.W
  have l : 0≤L := zero_le_one.trans hL
  have wp : 0 ≤ F.W := zero_le_one.trans F.hW
  have aa : 0≤A := by dsimp [A]; positivity
  have zz : 0≤Z := mul_nonneg F.X_nonneg wp
  have mass : 0 ≤ recip (poles F) := sum_nonneg (fun _ _ => by positivity)
  have point {g : Key F.r} (hg : g ∈ groups F H) : |scalar F g| ≤ A := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg; obtain ⟨_,ha,he,_,_⟩ := (mem_atoms F).mp hx
    rw [scalar,abs_mul,abs_of_nonneg (show 0 ≤ (2:ℝ)^(F.r+1) by positivity)]
    exact mul_le_mul_of_nonneg_right (cf F N cn hL _ ha _ _ he) (by positivity)
  have cp : (F.cap:ℝ) ≤ 2*Z := F.cap_le.trans_eq (by dsimp [Z]; ring)
  have lp : 1+log N ≤ 2*L := by dsimp [L]; linarith only [hL]
  have up := volume_sum F cn hL H
  have vol : ∑ g ∈ groups F H, (g.1.vol:ℝ) ≤ (V:ℝ) * (2*Z) * (2*F.W^4) * (Z*(2*L)) * recip (poles F) := by
    apply up.trans; dsimp only [V,Z,L]; gcongr
  calc _ ≤ ∑ g ∈ groups F H, A*g.1.vol := sum_le_sum fun g hg => mul_le_mul_of_nonneg_right (point hg) (Nat.cast_nonneg _)
       _ = A*∑ g ∈ groups F H, (g.1.vol:ℝ) := (mul_sum ..).symm
       _ ≤ A*((V:ℝ)*(2*Z)*(2*F.W^4)*(Z*(2*L))*recip (poles F)) := mul_le_mul_of_nonneg_left vol aa
       _ = (8*C)*2^(F.r+1)*F.X^2*F.W^6*(log N)^4*recip (poles F)*V := by dsimp only [A,Z,L]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (boxes_price F hL hE hq hs) (by positivity)

/-- Uniform even with no thinning hypothesis on the defect bank. No owner
count, no maximal divisor function, and no polynomial price per slot. -/
theorem budget_uniform : ∃ C > (0:ℝ), ∀ (F : Family) (N H : ℕ) (E : ℝ), F.cap ≤ N → 1 ≤ log N →
    (H:ℝ) ≤ F.W^4 → 0 ≤ E → (∀ q ∈ F.Q, (q:ℝ) ≤ (log N)^E) → (∀ s ∈ F.S, (s:ℝ) ≤ (log N)^E) →
    ∑ g ∈ groups F H, prefactor F g ≤ C * 2^(F.r+1) * F.X^2 * F.W^6 * (log N)^5 *
      ((1+E/log 2)*(1+log (log N)))^(F.r+1) := by
  obtain ⟨C,hC,up⟩ := budget
  refine ⟨2*C,by positivity,?_⟩; intro F N H E cn hL hh hE hq hs
  apply (up F N H E cn hL hh hE hq hs).trans
  have l := zero_le_one.trans hL; have w := zero_le_one.trans F.hW
  have lg := log_nonneg hL; have b : 0 ≤ 1+E/log 2 := by positivity
  have h := (pole_mass F cn).trans (show 1+log N ≤ 2*log N by linarith only [hL])
  calc _ ≤ C*2^(F.r+1)*F.X^2*F.W^6*(log N)^4*(2*log N)*((1+E/log 2)*(1+log (log N)))^(F.r+1) := by gcongr
       _ = _ := by ring

end
end Erdos970.Research.Group127
