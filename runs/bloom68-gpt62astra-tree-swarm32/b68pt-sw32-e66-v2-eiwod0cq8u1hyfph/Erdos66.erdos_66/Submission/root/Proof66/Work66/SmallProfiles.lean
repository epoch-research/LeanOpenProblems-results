import Submission.Proof66.Work66.AppliedScales
import Submission.Proof66.Work66.ProfileEntropy

/-! The compressed physical root-code cardinality has sublinear logarithm. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66
open Filter Finset Real PhysicalBudget
open scoped Topology
noncomputable section

def Layout.codeSpace (L : Layout) (i j : ℕ) : ℕ :=
  ((2*L.N (j+1))/L.M i+1)*L.D j*
    ∏ s ∈ L.active i ∩ L.active j,
      (L.slot s).S^2*(2*(1+4*(L.slot s).C^2)^2)^(4*L.J j)

namespace Scheduled
variable {cost : ℕ → ℕ} {G : Grid cost} {L : Layout}

private theorem table_entropy (h : Scheduled G L) (b : SlotBudget G L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop,
      log (L.D j) + 2*Sbits L j + (4*(L.J j:ℝ))*(8*((L.active j).card:ℝ)+4*Cbits L j) ≤ δ*L.t j := by
  have hp := h.colorBudget b.color b.guard (K:=0) (le_refl _)
  have hsm := hp.2.1.eventually_lt_const (by positivity : 0 < δ/100)
  have hsm' := hp.2.2.eventually_lt_const (by positivity : 0 < δ/100)
  filter_upwards [hsm,hsm',L.T_tendsto.eventually_gt_atTop 0,G.r_tendsto.eventually_ge_atTop 1] with j hj hj' hT hr
  rw [div_lt_iff₀ hT] at hj hj'
  have hpS : (1:ℝ) ≤ (L.slot j).S := by exact_mod_cast (L.slot j).hS.le
  have hB : (1:ℝ) ≤ G.B j := by exact_mod_cast G.B_pos j
  have hD : 0 ≤ log (L.D j : ℝ) := log_nonneg (by exact_mod_cast L.M_pos _)
  have hC : 0 ≤ Cbits L j := sum_nonneg (fun s _ ↦ log_nonneg (by exact_mod_cast (L.slot s).hC))
  have hS : 0 ≤ Sbits L j := sum_nonneg (fun s _ ↦ log_nonneg (by exact_mod_cast (L.slot s).hS.le))
  have hc : 0 ≤ (L.J j:ℝ)*Cbits L j := mul_nonneg (by positivity) hC
  have hk : 0 ≤ (G.k j:ℝ) * (L.J j:ℝ) := by positivity
  have hJ : (2:ℝ) ≤ L.J j := by
    rw [h.tags_eq,Grid.tags]; exact_mod_cast (Nat.pow_le_pow_right (n:=2) (by decide) hr)
  have hS' : (2:ℝ) ≤ (L.slot j).S := by exact_mod_cast (L.slot j).hS
  have hsJ : 1 ≤ log ((L.slot j).S : ℝ) + log (L.J j : ℝ) := by
    linarith [log_le_log (by norm_num : (0:ℝ)<2) hJ, log_le_log (by norm_num : (0:ℝ)<2) hS',Real.log_two_gt_d9]
  have hg := mul_le_mul_of_nonneg_left hsJ hk
  have ha := mul_le_mul_of_nonneg_left hB (by linarith only [hD,hC,hS] : 0 ≤ log (L.D j : ℝ)/2 + Cbits L j + Sbits L j)
  simp only [zero_mul,add_zero] at hj
  rw [h.active_count,show L.t j = L.T j from rfl]
  nlinarith only [hj,hj',hc,hg,ha,hD,hC,hS,mul_pos hδ hT]

/-- The exact finite cardinal-expression for record codes at any nearby pair of stages. -/
theorem small_codeSpace (h : Scheduled G L) (b : SlotBudget G L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ i ∈ Layout.nearIdx j, (L.codeSpace i j : ℝ) ≤ exp (δ * L.t j) := by
  filter_upwards [h.table_entropy b (half_pos hδ),h.target_cell_entropy (half_pos hδ)] with j hj hq i hi
  have hc := Erdos66.profile_code_card_le (L.active i ∩ L.active j) (L.active j)
    Finset.inter_subset_right (fun s ↦ (L.slot s).S) (fun s ↦ (L.slot s).C)
    (fun s _ ↦ (L.slot s).hS.le) (fun s _ ↦ (L.slot s).hC) (L.J j)
  let Q := ((2*L.N (j+1))/L.M i)+1
  let E := 2*Sbits L j+(4*(L.J j:ℝ))*(8*((L.active j).card:ℝ)+4*Cbits L j)
  have hd : (0:ℝ)<L.D j := by exact_mod_cast L.M_pos _
  have hQ : (0:ℝ)<Q := by dsimp [Q]; positivity
  calc
    (L.codeSpace i j:ℝ) ≤ (Q:ℝ)*L.D j*exp E := by
      simp only [Layout.codeSpace,Nat.cast_mul]
      apply mul_le_mul_of_nonneg_left hc (by positivity)
    _ = exp (log (Q:ℝ) + log (L.D j : ℝ) + E) := by rw [exp_add (log (Q:ℝ) + log (L.D j:ℝ)) E, exp_add (log (Q:ℝ)) (log (L.D j:ℝ)), exp_log hQ,exp_log hd]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have := hq i hi
      change log (Q:ℝ) ≤ _ at this
      dsimp only [E]
      linarith only [this,hj]

end Scheduled
end
end E66
