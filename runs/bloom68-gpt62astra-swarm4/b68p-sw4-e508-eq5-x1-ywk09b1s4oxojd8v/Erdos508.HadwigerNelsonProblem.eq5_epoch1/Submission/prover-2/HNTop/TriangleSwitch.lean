import Mathlib

/-! # Endpoint of an alternating binary trace

A closed trace is taken before restriction to the parameter line. No finiteness,
local finiteness or isolation of the switches of the trace is assumed.
-/

namespace HNTop.Triangle
open Set Filter
open scoped Topology

/-- Two closed sets cover the line; a germ of one excludes its label one step in
either direction. This is a purely one-dimensional consequence of transversality. -/
structure Trace (σ : ℝ) where
  T : Bool → Set ℝ
  closed : ∀ i, IsClosed (T i)
  covers : ∀ i t, t ∉ T (!i) → t ∈ T i
  forward : ∀ i t, (∀ᶠ u in 𝓝 t, u ∈ T i) → t + σ ∉ T i
  backward : ∀ i t, (∀ᶠ u in 𝓝 t, u ∈ T i) → t - σ ∉ T i

namespace Trace
variable {σ : ℝ} (B : Trace σ)

def pure (i : Bool) : Set ℝ := (B.T (!i))ᶜ

theorem pure_open (i : Bool) : IsOpen (B.pure i) := (B.closed _).isOpen_compl

theorem pure_mem {i : Bool} {t : ℝ} (h : t ∈ B.pure i) : t ∈ B.T i := B.covers i t h

theorem pure_germ {i : Bool} {t : ℝ} (h : t ∈ B.pure i) : ∀ᶠ u in 𝓝 t, u ∈ B.T i := by
  filter_upwards [(B.pure_open i).mem_nhds h] with u hu using B.pure_mem hu

theorem pure_forward {i : Bool} {t : ℝ} (h : t ∈ B.pure i) : t + σ ∈ B.pure (!i) := by
  simpa [pure] using B.forward _ _ (B.pure_germ h)

theorem pure_backward {i : Bool} {t : ℝ} (h : t ∈ B.pure i) : t - σ ∈ B.pure (!i) := by
  simpa [pure] using B.backward _ _ (B.pure_germ h)

/-- There are no spurious opposite-color boundary labels on a whole germ.
A forward exclusion followed by a backward exclusion proves this even if the
actual planar opens never meet the circle. -/
theorem pure_of_germ {i : Bool} {t : ℝ} (hg : ∀ᶠ u in 𝓝 t, u ∈ B.T i) : t ∈ B.pure i := by
  have h : t+σ ∈ B.pure (!i) := by simpa [pure] using B.forward _ _ hg
  simpa [pure] using B.backward _ _ (B.pure_germ h)

theorem freq_opp_of_not_pure {i : Bool} {t : ℝ} (h : t ∉ B.pure i) :
    ∃ᶠ u in 𝓝 t, u ∈ B.pure (!i) := by
  simpa [Filter.Frequently, pure] using mt (B.pure_of_germ (i := i) (t := t)) h

/-- An endpoint approached on its left through a single bit. No special behavior
on its right, beyond the forced opposite-color samples, is required. -/
structure Gap (s : ℝ) (i : Bool) : Prop where
  both : ∀ j, s ∈ B.T j
  left : ∃ H > 0, ∀ h, 0 < h → h < H → s-h ∈ B.pure i

theorem Gap.flipFwd {s : ℝ} {i : Bool} (G : B.Gap s i) : B.Gap (s+σ) (!i) := by
  constructor
  · intro j; by_contra hj
    have h : s+σ ∈ B.pure (!j) := by simpa [pure] using hj
    have h' := B.pure_backward h
    simp [pure, G.both] at h'
  · obtain ⟨H,hH,h⟩ := G.left
    exact ⟨H, hH, fun k k0 kH ↦ by simpa only [add_sub_right_comm] using B.pure_forward (h k k0 kH)⟩

theorem Gap.flipBack {s : ℝ} {i : Bool} (G : B.Gap s i) : B.Gap (s-σ) (!i) := by
  constructor
  · intro j; by_contra hj
    have h : s-σ ∈ B.pure (!j) := by simpa [pure] using hj
    have h' := B.pure_forward h
    simp [pure, G.both] at h'
  · obtain ⟨H,hH,h⟩ := G.left
    exact ⟨H,hH, fun k k0 kH ↦ by simpa only [sub_right_comm] using B.pure_backward (h k k0 kH)⟩

theorem Gap.freq_opp {s : ℝ} {i : Bool} (G : B.Gap s i) : ∃ᶠ u in 𝓝 s, u ∈ B.pure (!i) :=
  B.freq_opp_of_not_pure fun h ↦ h (G.both _)

theorem exists_gap (hσ : 0 < σ) : ∃ s i, B.Gap s i := by
  classical
  have hex : ∃ i t, t ∈ B.pure i := by
    by_contra! hn
    have hf (t : ℝ) : t ∈ B.T false := by simpa [pure] using hn true t
    exact B.forward false 0 (.of_forall hf) (hf _)
  obtain ⟨i,t,hti⟩ := hex
  let K := Icc t (t+σ) ∩ (B.pure i)ᶜ
  have hk : IsCompact K := isCompact_Icc.inter_right ((B.pure_open i).isClosed_compl)
  have hne : K.Nonempty := ⟨t+σ, ⟨by linarith, le_rfl⟩,
    fun h ↦ (B.pure_forward hti : t+σ ∈ B.pure (!i)) (by simpa using B.pure_mem h)⟩
  obtain ⟨s, hsm, hsmin⟩ := hk.exists_isLeast hne
  have ht : t < s := lt_of_le_of_ne hsm.1.1 fun he ↦ hsm.2 (he ▸ hti)
  have hleft : Ioo t s ⊆ B.pure i := by
    intro k hk
    by_contra h
    exact hk.2.not_ge (hsmin ⟨⟨hk.1.le, hk.2.le.trans hsm.1.2⟩, h⟩)
  have hmem : s ∈ B.T i := by
    have hc : closure (Ioo t s) ⊆ B.T i := (B.closed i).closure_subset_iff.mpr (fun _ h ↦ B.pure_mem (hleft h))
    exact hc (by rw [closure_Ioo ht.ne]; exact ⟨ht.le, le_rfl⟩)
  have hn : s ∈ B.T (!i) := by simpa [pure] using hsm.2
  refine ⟨s, i, ⟨fun j ↦ ?_, s-t, sub_pos.mpr ht, fun h h0 h1 ↦ hleft ⟨by linarith, by linarith⟩⟩⟩
  cases i <;> cases j <;> first | exact hn | exact hmem

end Trace
#print axioms Trace.exists_gap
end HNTop.Triangle
