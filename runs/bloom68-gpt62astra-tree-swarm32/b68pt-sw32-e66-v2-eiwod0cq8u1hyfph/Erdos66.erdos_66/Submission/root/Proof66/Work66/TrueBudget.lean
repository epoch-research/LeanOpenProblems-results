import Submission.Proof66.Work66.PhysicalBudget
import Submission.Proof66.Work66.ProfileBounds
import Submission.Proof66.Work66.Stats

/-! State multiplicities, cell feasibility and slot budgets of the selected layout. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66
open Filter Finset Real
open scoped Topology

structure SlotBudget {cost : ℕ → ℕ} (G : Grid cost) (L : Layout) : Prop where
  color : ∀ s, log (L.slot s).C ≤ 10 * log (L.slot s).p / (2:ℝ)^(G.r s + G.r s/2) + cost (G.r s+3)
  guard : ∀ s, log (L.slot s).S ≤ (cost (G.r s+3):ℝ)
  tag_le_guard : ∀ s, L.J s ≤ (L.slot s).S

namespace Layout

theorem state_count (L : Layout) (i : ℕ) : Fintype.card (L.State i) =
    L.D i * (∏ s ∈ L.active i, (L.slot s).S^2) * (∏ s ∈ L.active i, (L.slot s).C) := by
  classical
  simp only [State, Slot.Obs, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,← pow_two]
  rw [Finset.prod_coe_sort (L.active i) (fun s ↦ (L.slot s).S^2 * (L.slot s).C),Finset.prod_mul_distrib]
  ring

theorem cell_start_le {L : Layout} {i a : ℕ} (ha : L.N i ≤ a) : L.N i ≤ L.cell i a * L.M i := by
  obtain ⟨u,hu⟩ := L.N_dvd_cell (le_refl i)
  rw [hu] at ha ⊢
  exact (Nat.mul_comm ..).trans_le (Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (L.M_pos i)).mpr (by simpa only [Nat.mul_comm u] using ha)))

end Layout

namespace Scheduled
variable {cost : ℕ → ℕ} {G : Grid cost} {L : Layout}

/-- Each genuine cell can assign exactly the prescribed mass to every possible full state. -/
theorem cellMass_exp (h : Scheduled G L) (b : SlotBudget G L) :
    ∀ᶠ i in atTop, ∀ a : ℕ, L.N i ≤ a*L.M i →
      0 ≤ L.cellMass Erdos66Profile.w i a ∧
      L.cellMass Erdos66Profile.w i a * (Fintype.card (L.State i) : ℝ) ≤ exp (-(L.t i/(4*(G.B i:ℝ)))) := by
  obtain ⟨I,hI⟩ := eventually_atTop.mp Erdos66Profile.w_le_gaussian
  filter_upwards [h.piBounds b.color b.guard (by norm_num : (0:ℝ)<2),eventually_ge_atTop I] with i hi hiI a ha
  let n := a * L.M i
  have hIn : I ≤ n := hiI.trans ((L.self_le_N i).trans ha)
  refine ⟨mul_nonneg (Erdos66Profile.w_nonneg _) (Nat.cast_nonneg _),?_⟩
  rw [L.state_count i, Layout.cellMass, show L.t i = L.T i from rfl]
  convert hi n _ ha (hI n hIn) using 1 <;> push_cast <;> ring

theorem cellMass_feasible (h : Scheduled G L) (b : SlotBudget G L) :
    ∀ᶠ i in atTop, ∀ a : ℕ, L.N i ≤ a*L.M i →
      0 ≤ L.cellMass Erdos66Profile.w i a ∧
      L.cellMass Erdos66Profile.w i a * (Fintype.card (L.State i) : ℝ) ≤ 1 := by
  filter_upwards [h.cellMass_exp b] with i hi a ha
  exact ⟨(hi a ha).1,(hi a ha).2.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (L.T_nonneg i) (by positivity))))⟩

theorem true_cellMass_feasible (h : Scheduled G L) (b : SlotBudget G L) :
    ∀ᶠ i in atTop, ∀ a : ℕ, L.InStage i a →
      0 ≤ L.cellMass Erdos66Profile.w i (L.cell i a) ∧
      L.cellMass Erdos66Profile.w i (L.cell i a) * (Fintype.card (L.State i) : ℝ) ≤ 1 := by
  filter_upwards [h.cellMass_feasible b] with i hi a ha using hi _ (Layout.cell_start_le ha.1)

end Scheduled
end E66
