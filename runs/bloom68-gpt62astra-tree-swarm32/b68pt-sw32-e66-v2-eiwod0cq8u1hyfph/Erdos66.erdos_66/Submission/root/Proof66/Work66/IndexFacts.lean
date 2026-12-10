import Submission.Proof66.Work66.Stage
/-! Passing eventual facts on stages through the finite index windows. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Filter Finset
namespace E66.Layout
variable (L : Layout)
@[simp] theorem mem_nearIdx {i j:ℕ} : i ∈ nearIdx j ↔ i ≤ j ∧ j ≤ i + 4 := by
  simp only [nearIdx,mem_Ico]; omega
@[simp] theorem mem_farIdx {i j:ℕ} : i ∈ L.farIdx j ↔ i ≤ j ∧ L.bot j ≤ i + 4 := by
  simp only [farIdx,mem_Ico]; omega

theorem nearIdx_sub_farIdx (j : ℕ) : nearIdx j ⊆ L.farIdx j := by
  intro i hi
  have H := mem_nearIdx.mp hi
  exact (L.mem_farIdx).2 ⟨H.1,(L.bot_le _).trans H.2⟩

theorem eventually_near_indices {p : ℕ → Prop} (hp : ∀ᶠ i in atTop,p i) :
    ∀ᶠ j in atTop, ∀ i  ∈  nearIdx j, p i := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop (b+4)] with j hj i hi
  obtain ⟨_,h⟩ := mem_nearIdx.mp hi
  exact hb i (by omega)

theorem eventually_far_indices (hb : Tendsto L.bot atTop atTop) {p:ℕ → Prop} (hp:∀ᶠ i in atTop,p i) :
    ∀ᶠ j in atTop, ∀ i  ∈  L.farIdx j, p i := by
  obtain ⟨b,h⟩ := eventually_atTop.mp hp
  filter_upwards [hb.eventually (eventually_ge_atTop (b+4))] with j hj i hi
  obtain ⟨_,hf⟩ := (L.mem_farIdx).mp hi
  exact h i (by omega)

theorem overlap_near (hk : ∀ᶠ j in atTop, 4 ≤ j - L.bot j) : ∀ᶠ j in atTop,∀ i  ∈  nearIdx j,L.bot j ≤ i := by
  filter_upwards [hk] with j hj i hi
  obtain ⟨_,h⟩ := mem_nearIdx.mp hi
  omega
end E66.Layout
