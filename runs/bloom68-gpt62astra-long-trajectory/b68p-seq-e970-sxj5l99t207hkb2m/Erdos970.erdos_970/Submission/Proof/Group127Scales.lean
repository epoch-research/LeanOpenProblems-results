import Submission.Proof.Group127Supply
import Submission.Proof.Group127Grid

/-! # Numeric scale interfaces for extraction, mesh and common modulus

All thresholds may depend on the fixed exponents, but not the masks,
rows, owners, or chosen key. The O-constant in `eventual_budget` itself
is independent of the exponents of the prime banks. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 ClassSmooth126 Real Filter
open scoped Topology
noncomputable section

theorem eventual_budget : ∃ C > (0:ℝ), ∀ (r : ℕ) {E : ℝ}, 0≤E → ∀ᶠ L : ℝ in atTop,
    ∀ (F : Family) (N H : ℕ), F.r=r → log N=L → F.cap ≤ N → (H:ℝ) ≤ F.W^4 →
    (∀ q ∈ F.Q, (q:ℝ) ≤ L^E) → (∀ s ∈ F.S, (s:ℝ) ≤ L^E) →
    ∑ g ∈ groups F H, prefactor F g ≤ C*2^(r+1)*F.X^2*F.W^6*L^6*(1+log L)^(r+1) := by
  obtain ⟨C,hC,bud⟩ := budget_uniform
  refine ⟨C,hC,?_⟩; intro r E hE
  filter_upwards [eventually_ge_atTop ((1+E/log 2)^(r+1)),eventually_ge_atTop (1:ℝ)] with L big hl
  intro F N H hr eq cap cut qu su; subst L
  have h := bud F N H E cap hl cut hE qu su
  conv at h => rhs; rw [hr,mul_pow]
  have lg := log_nonneg hl; have Lp := zero_le_one.trans hl; have wp := zero_le_one.trans F.hW
  apply h.trans; calc _ ≤ C*2^(r+1)*F.X^2*F.W^6*(log N)^5*((log N)*(1+log (log N))^(r+1)) := by gcongr
                      _ = _ := by ring

/-- In the selected group the dyadic *base* is itself ≥ L^M for a
complete target dyad; the optional defect does not enter `gridError`. -/
theorem grid_error_scaled (k : ℕ) {A β M : ℝ} (hb : 0≤β) (gap : 4*A+β<M) : ∀ᶠ L : ℝ in atTop,
    ∀ (N H J Q : ℕ) (h : ℤ), 0<N → (H:ℝ) ≤ (L^A)^4 → h.natAbs ≤ H → L^M ≤ (Q:ℝ) →
      L^(2*β+20) ≤ (J:ℝ) → gridError N (radius N L) k J h Q ≤ L^(-β) := by
  have lim := common_margin k hb gap
  filter_upwards [lim.eventually_le_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (1:ℝ)] with L small hl
  intro N H J Q h npos cut hh hq mesh
  have lp := zero_lt_one.trans_le hl
  have dt := rpow_pos_of_pos lp (-β)
  have hp : |(h:ℝ)| ≤ L^(4*A) := by
    rw [← Int.cast_abs,← Nat.cast_natAbs]
    apply (Nat.cast_le.mpr hh).trans (cut.trans_eq ?_); rw [← rpow_natCast (L^A) 4,← rpow_mul lp.le]; congr 1; push_cast; ring
  have pi8 : 2*π ≤ 8 := by linarith only [pi_lt_four]
  apply le_trans _ ((div_le_one dt).mp small)
  apply add_le_add
  · exact div_le_div₀ (by positivity) (mul_le_mul pi8 hp (abs_nonneg _) (by norm_num)) (rpow_pos_of_pos lp _) hq
  · apply div_le_div₀ (by positivity) _ (rpow_pos_of_pos lp _) mesh
    linarith only [radius_width_ratio k npos hl]

/-- (8) in original owner units, with the scheduled log exponents. -/
theorem eventual_modulus {A M : ℝ} (gap : 2*A<M) : ∀ᶠ L : ℝ in atTop,
    ∀ (F : Family) (N H : ℕ) (P : ℝ) (g : Key F.r), 0<P → F.X = sqrt (N/P) → F.W = L^A →
    g ∈ groups F H → L^M ≤ (g.Q:ℝ) → (g.m:ℝ)*P ≤ N := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr gap)).eventually_ge_atTop 2,eventually_gt_atTop (0:ℝ)] with L big hl
  intro F N H P g pp scale w hg low
  apply modulus_owner F pp scale hg
  calc 2*F.W^2 = 2*L^(2*A) := by rw [w,← rpow_natCast (L^A) 2,← rpow_mul hl.le]; congr 2; push_cast; ring
       _ ≤ L^(M-2*A)*L^(2*A) := mul_le_mul_of_nonneg_right big (rpow_nonneg hl.le _)
       _ ≤ _ := by rwa [← rpow_add hl,sub_add_cancel]

/-- The precise eight-box input of `retained_scale` eventually holds;
this uses the *proved* discard fraction, not a new asymptotic error axiom. -/
theorem eventual_raw_slack {A α : ℝ} (ha : 10≤A) (sep : 3*A+4 ≤ α) : ∀ᶠ L : ℝ in atTop,
    1 ≤ log L/2 - fraction 8 L (L^A) (L^α) := by
  filter_upwards [(fraction_limit ha sep).eventually_le_const (by norm_num : (0:ℝ)<1),tendsto_log_atTop.eventually_ge_atTop 4] with L h l
  linarith only [h,l]

end
end Erdos970.Research.Group127
