import Submission.Proof66.Work66.CategoricalLimit
import Submission.Proof66.Work66.ColMass
import Submission.Proof66.Work66.Partition
import Submission.Proof66.Work66.ProfileCode
/-! Instantiation of the sampling criterion with the exact cell counts and target codes. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Filter Finset
open scoped Topology
namespace E66.Layout
variable (L : Layout)
theorem capsOK_of_geometry (hbot : Monotone L.bot) (hbtop : Tendsto L.bot atTop atTop)
    (hdiv : ∀ᶠ j in atTop, ∀i≤j+20, L.J i ∣ L.D j)
    (hcap : ∀ᶠ j in atTop, ∀i∈L.farIdx j, Cells.upperRootBound L i j)
    (hw : ∀ᶠ j in atTop, (16:ℝ)^(L.active j).card ≤ L.t j)
    (ht : ∀ᶠ j in atTop, ∀n∈L.targets j, Real.log n ≤ 2*L.t j)
    (ha : ∀ᶠ j in atTop, ∀i∈L.farIdx j,(L.t j)^(0.8:ℝ) ≤ Real.log (L.D i)) : L.CapsOK := by
  classical
  have self : ∀ᶠ j in atTop, ∀i∈L.farIdx j, L.J i ∣ L.D i := by
    obtain ⟨a,h⟩ := eventually_atTop.mp hdiv
    filter_upwards [hbtop.eventually_ge_atTop (a+4)] with j hj i hi
    have := (mem_Ico.mp hi).1
    exact h i (by omega) i (by omega)
  constructor
  · filter_upwards [hdiv,self] with j hj hf i hi n h g u v
    obtain ⟨il,ir⟩ := mem_Ico.mp hi
    have hb := L.bot_le j
    have hit : i∈L.farIdx j := mem_Ico.mpr ⟨by omega,ir⟩
    apply Cells.kernel_le_one L (by omega) (hf _ hit) (hj _ (by omega))
      ((filter_subset ..).trans (filter_subset ..))
    exact fun q hq => (mem_filter.mp hq).2
  · filter_upwards [hdiv,self,hcap] with j hj hf hc i hi n T hT h g u v
    have ir := (mem_Ico.mp hi).2
    refine (Cells.kernel_le_pow L (by omega) (hf _ hi) (hj _ (by omega)) hT (hc _ hi) h g u v).trans ?_
    apply Nat.pow_le_pow_right (by decide : 0<2)
    simpa [active] using card_le_card (inter_subset_right : L.active i ∩ L.active j ⊆ L.active j)
  · simpa only [ctail,ColCap, Cells.rightSlice, show (3/5:ℝ)=(0.6:ℝ) by norm_num] using
      Cells.eventually_colMass_le_exp L hbot hdiv hcap hw ht ha
end E66.Layout
