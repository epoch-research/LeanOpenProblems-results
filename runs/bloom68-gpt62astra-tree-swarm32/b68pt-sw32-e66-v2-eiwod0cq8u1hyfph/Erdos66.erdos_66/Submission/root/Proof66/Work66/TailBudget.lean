import Submission.Proof66.Work66.SlotCaps

/-! Tail inequalities written directly in layout coordinates. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66
open Filter Finset Real
open scoped Topology Asymptotics

namespace Scheduled
variable {cost : ℕ→ℕ} {G : Grid cost} {L : Layout}

theorem tail_numerics (h : Scheduled G L) :
    Tendsto (fun j ↦ (8:ℝ)^(j-L.bot j+1)) atTop atTop ∧
    (fun j ↦ (2:ℝ)^(j-L.bot j)) =o[atTop] (fun j ↦ (8:ℝ)^(j-L.bot j+1)) ∧
    (∀ᶠ j in atTop, (8:ℝ)^(j-L.bot j+1) ≤ (1/2)*(L.t j)^(3/5:ℝ)) ∧
    (fun j ↦ (2:ℝ)^(j-L.bot j)*((j-L.bot j+5:ℕ):ℝ)) =o[atTop] (fun j ↦ (L.t j)^(3/5:ℝ)) := by
  simp only [h.bot_eq,G.index_sub_bottom]
  have ht : ∀ᶠ (j:ℕ) in atTop, (j:ℝ) ≤ L.t j := Eventually.of_forall L.index_le_T
  exact ⟨G.ell_tendsto,G.two_pow_k_isLittleO_ell,G.ell_le_half_pow (by norm_num) ht,
    G.pow_mul_width_isLittleO_pow (by norm_num) ht⟩

end Scheduled

namespace Master
variable (m : Master)

/-- Any subset of relevant slots may be used in the physical exceptional-label cost. -/
theorem bad_label_budget (c E : ℝ) (hc:0<c) : ∀ᶠ j in atTop, ∀ W ⊆ m.L.active j,
    c*(2:ℝ)^(j-m.L.bot j)*(∑ s ∈ W, irregBound m.G s : ℕ)/(m.L.J j:ℝ) ≤
      exp (-E*(8:ℝ)^(j-m.L.bot j+1)) := by
  filter_upwards [m.exceptional_budget c E hc] with j hj W hW
  rw [m.scheduled.bot_eq,m.G.index_sub_bottom]
  apply le_trans _ hj.1
  have hs : m.L.active j ⊆ m.G.nearWindow j := by
    intro u hu
    have hv := Finset.mem_Ico.mp hu
    rw [m.scheduled.bot_eq] at hv
    change j - m.G.k j ≤ u ∧ u<j at hv
    apply Finset.mem_Icc.mpr
    omega
  have hsum : (∑ s ∈ W, irregBound m.G s) ≤ ∑ s ∈ m.G.nearWindow j, irregBound m.G s :=
    Finset.sum_le_sum_of_subset (hW.trans hs)
  gcongr

/-- In particular the concrete numerical coefficient of the nominal bad mass is available. -/
theorem standard_exceptional : ∀ᶠ j in atTop, ∀ i,
    (12 * (10:ℝ)^7)*(2:ℝ)^(j-m.L.bot j)*(∑ s ∈ m.L.active i ∩ m.L.active j, irregBound m.G s : ℕ)/(m.L.J j:ℝ) ≤
      exp (-2*(8:ℝ)^(j-m.L.bot j+1)) := by
  filter_upwards [m.bad_label_budget (12*(10:ℝ)^7) 2 (by norm_num)] with j hj i using hj _ inter_subset_right

end Master
end E66
