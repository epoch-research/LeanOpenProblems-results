import Submission.Proof.BufferDefs
import Submission.Proof.BufferRootMeasure
import Submission.Proof.BufferRootPairs

/-! # The buffered even root at `z = √X exp(-H)`

Measure log heights from `a = log z`. On the pair box the coordinate of the
product is centered at `2H`, not at the edge of the positive quadrant.
The log-prime test thus has mass `2H + O_j(1)`. Replacing the two log factors
by the common upper bound `L/2+2H` costs `O(H²/L)` in secondary units.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real Parity Tower
noncomputable section

namespace Root

/-- No contributing pair above the physical cutoff is lost by restricting
both coordinates to the finite log box used in `log_pair_estimate`. -/
theorem root_pair_band {j p q : ℕ} {L h : ℝ} (hh : 0 < h) (hp : p.Prime) (hq : q.Prime)
    (hpz : exp (L/2-radius j h) < (p:ℝ)) (hqz : exp (L/2-radius j h) < (q:ℝ))
    (hne : spline j h (log p + log q - L) ≠ 0) :
    p ∈ logBand (L/2-radius j h) (3*radius j h) ∧ q ∈ logBand (L/2-radius j h) (3*radius j h) := by
  have h₁ := (lt_log_iff_exp_lt (Nat.cast_pos.mpr hp.pos)).mpr hpz
  have h₂ := (lt_log_iff_exp_lt (Nat.cast_pos.mpr hq.pos)).mpr hqz
  have hs := (support_spline j hh (show log p + log q - L ∈ Function.support (spline j h) from hne)).2
  exact ⟨mem_logBand.mpr ⟨hp,h₁,by linarith only [hs,h₂]⟩,
    mem_logBand.mpr ⟨hq,h₂,by linarith only [hs,h₁]⟩⟩

/-- Reciprocal pair mass before absorbing the variation in the two log factors. -/
theorem reciprocal_pair_lower (j : ℕ) {L h : ℝ} (hh : 1 ≤ h) (hcut : 2*radius j h ≤ L) :
    let H := radius j h
    let S := logBand (L/2-H) (3*H)
    2*H - pairError j ≤ (L/2+2*H)^2 *
      ∑ p ∈ S ×ˢ S, spline j h (log p.1 + log p.2 - L) / ((p.1:ℝ)*p.2) := by
  let H := radius j h
  let a := L/2-H
  let S := logBand a (3*H)
  have hh' := zero_lt_one.trans_le hh
  have hH : 0 ≤ H := by dsimp [H,radius]; positivity
  have ha : 0 ≤ a := by dsimp only [a,H]; linarith only [hcut]
  have et := (abs_le.mp (log_pair_estimate j ha hh)).1
  change -pairError j ≤ (∑ p ∈ S ×ˢ S, (log p.1/p.1)*(log p.2/p.2)*
    spline j h (log p.1 + log p.2 - (2*a+2*H))) - 2*H at et
  rw [show 2*a+2*H = L by dsimp [a]; ring] at et
  have hD : 0 ≤ L/2+2*H := by dsimp only [a] at ha; linarith only [hH,ha]
  have htop {p : ℕ} (hp : p ∈ S) : log p ≤ L/2+2*H :=
    (mem_logBand.mp hp).2.2.trans_eq (by dsimp [a]; ring)
  calc
    2*H - pairError j ≤ ∑ p ∈ S ×ˢ S, (log p.1/p.1)*(log p.2/p.2)*
        spline j h (log p.1 + log p.2 - L) := by linarith only [et]
    _ ≤ _ := by
      rw [mul_sum]; refine sum_le_sum fun p hp => ?_
      obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
      have hb := mul_le_mul (htop hp₁) (htop hp₂) (log_natCast_nonneg _) hD
      rw [div_mul_div_comm, sq]
      convert mul_le_mul_of_nonneg_right hb (div_nonneg (spline_nonneg j hh' (log p.1+log p.2-L))
        (mul_nonneg p.1.cast_nonneg p.2.cast_nonneg)) using 1; ring

/-- Undoing the two log factors costs a constant once `H² ≤ L` and `H ≤ L`.
This multiplication argument does not assume that the lower bound is positive. -/
private theorem absorb_logs {H L E R : ℝ} (hH : 0 ≤ H) (hE : 0 ≤ E) (hL : 0 < L)
    (h₁ : H ≤ L) (h₂ : H^2 ≤ L) (hm : 2*H-E ≤ (L/2+2*H)^2 * R) :
    8*H-(4*E+192) ≤ L^2*R := by
  have hD : 0 < (L/2+2*H)^2 := by positivity
  have hDlo : L^2/4 ≤ (L/2+2*H)^2 := by nlinarith only [mul_nonneg hL.le hH, sq_nonneg H]
  have hc := mul_le_mul_of_nonneg_left hDlo (by positivity : 0 ≤ 4*E+192)
  have h₃ := mul_le_mul h₁ h₂ (sq_nonneg H) hL.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ hL.le
  calc
    _ ≤ L^2*(2*H-E)/(L/2+2*H)^2 := (le_div_iff₀ hD).mpr (by nlinarith only [hc,h₃,h₄])
    _ ≤ _ := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mpr (hm.trans_eq (mul_comm ..))) (sq_nonneg L)

end Root

/-- A single positive constant, fixed before the width or the root scale. -/
def rootConst (j : ℕ) : ℝ := 4*Root.pairError j + 192

theorem rootConst_pos (j : ℕ) : 0 < rootConst j := by
  unfold rootConst; have := Root.pairError_nonneg j; positivity

theorem root_cut_eq_sqrt (j : ℕ) (h : ℝ) {X : ℝ} (hX : 0 < X) :
    exp (log X/2-radius j h) = sqrt X * exp (-radius j h) := by
  rw [sub_eq_add_neg, exp_add, ← log_sqrt hX.le, exp_log (sqrt_pos.mpr hX)]

/-- Finite buffered-root bound, also valid at degree zero. No upper bound on
`log X` (in particular none in terms of `h^(j+1)`) is needed. -/
theorem root_sifted_lower (j : ℕ) {X h : ℝ} (hX : 0 < X) (hh : 1 ≤ h)
    (hscale : (1+radius j h)^2 ≤ log X) :
    (8*radius j h - rootConst j) * secondaryUnit X ≤
      sifted j 1 h X (Nat.primesLE ⌊exp (log X/2-radius j h)⌋₊) := by
  let H := radius j h
  let L := log X
  let a := L/2-H
  let S := Root.logBand a (3*H)
  let R := ∑ p ∈ S ×ˢ S, spline j h (log p.1 + log p.2 - L) / ((p.1:ℝ)*p.2)
  have hh' := zero_lt_one.trans_le hh
  have hH : 0 ≤ H := by dsimp [H,radius]; positivity
  change (1+H)^2 ≤ L at hscale
  have hL : 0 < L := by nlinarith only [hscale,hH,sq_nonneg H]
  have hcut : 2*H ≤ L := by nlinarith only [hscale,sq_nonneg H]
  have hm : 2*H - Root.pairError j ≤ (L/2+2*H)^2 * R := Root.reciprocal_pair_lower j hh hcut
  have hr := Root.absorb_logs hH (Root.pairError_nonneg j) hL (by linarith only [hcut,hH])
    (by nlinarith only [hscale,hH]) hm
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ exp a < (p:ℝ) := by
    obtain ⟨hp,hlo,_⟩ := Root.mem_logBand.mp hp
    exact ⟨hp,(lt_log_iff_exp_lt (Nat.cast_pos.mpr hp.pos)).mp hlo⟩
  calc
    _ ≤ L^2 * R * secondaryUnit X := mul_le_mul_of_nonneg_right hr (div_nonneg hX.le (sq_nonneg L))
    _ = X * R := by change L^2 * R * (X/L^2) = _; field_simp [hL.ne']
    _ ≤ _ := ordered_semiprimes_le_sifted j hh' hX S hS

/-- Fixed-degree interface with an explicit `≫_j (1+h)^2` schedule.
The same `C` works for all widths and all positive `X` satisfying it. -/
theorem even_root_lower (j : ℕ) (hj : 1 ≤ j) : ∃ C > (0:ℝ), ∀ {X h : ℝ},
    0 < X → 1 ≤ h → (((j+1:ℕ):ℝ)/2)^2*(1+h)^2 ≤ log X →
    (8*radius j h-C)*secondaryUnit X ≤ sifted j 1 h X (Nat.primesLE ⌊exp (log X/2-radius j h)⌋₊) := by
  refine ⟨rootConst j, rootConst_pos j, fun {X h} hX hh hs => root_sifted_lower j hX hh ?_⟩
  have hc : (2:ℝ) ≤ (j+1:ℕ) := by exact_mod_cast (by omega : 2 ≤ j+1)
  have hl : 1+radius j h ≤ ((j+1:ℕ):ℝ)/2*(1+h) := by unfold radius; linarith only [hc]
  rw [← mul_pow] at hs
  exact (pow_le_pow_left₀ (by unfold radius; positivity : 0 ≤ 1+radius j h) hl 2).trans hs

end
end Erdos970.Research.Brun.Edge.Buffer
