import Submission.Regular.Basic

/-! # Selecting a spatial coloring from feasible masks

Give priority to positive masks other than the distinguished name. If none are
available, that name has mass one wherever the masks sum to one.
-/

namespace Erdos508.Regular
open MeasureTheory Set Filter

private theorem select_mask {F : Masks} (hF : UnitMasks F) (a : Name) :
    ∃ c : Coloring, Measurable c ∧ ∀ᵐ x : ℂ, 0 < F (c x) x ∧ bit c a x ≤ F a x := by
  classical
  let A (x : ℂ) := Finset.univ.filter (fun j : Name => j ≠ a ∧ 0 < F j x)
  have mem_A (x : ℂ) (j : Name) : j ∈ A x ↔ j ≠ a ∧ 0 < F j x := by simp [A]
  have mA : Measurable A := by
    apply measurable_finset_iff.2
    intro j
    simp only [mem_A]
    exact measurable_const.and (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hF.meas j)))
  let pick (s : Finset Name) := if h : s.Nonempty then s.min' h else a
  let c : Coloring := pick ∘ A
  refine ⟨c, (measurable_of_countable pick).comp mA, ?_⟩
  filter_upwards [hF.total] with x htotal
  by_cases hs : (A x).Nonempty
  · have hmem : c x ∈ A x := by
      simpa only [c, Function.comp_apply, pick, dif_pos hs] using (A x).min'_mem hs
    obtain ⟨hne, hpos⟩ := (mem_A x (c x)).1 hmem
    exact ⟨hpos, by simpa only [bit, if_neg hne] using (hF.bounds a x).1⟩
  · have hcx : c x = a := dif_neg hs
    have hzero (j : Name) (hne : j ≠ a) : F j x = 0 :=
      le_antisymm (le_of_not_gt fun hj => hs ⟨j, (mem_A x j).2 ⟨hne, hj⟩⟩) (hF.bounds j x).1
    have ha : F a x = 1 := (Fintype.sum_eq_single a hzero).symm.trans htotal
    simp [bit, hcx, ha]

/-- An area-a.e. assertion holds at the other endpoint of a typical edge, even
though the single-step law need not be absolutely continuous with respect to area. -/
private theorem ae_shift_endpoint (R : Rim) {P : ℂ → Prop} (h : ∀ᵐ x : ℂ, P x) :
    ∀ᵐ x : ℂ, ∀ᵐ d ∂ R.law, P (x + d) := by
  have hroot : ∀ᵐ p ∂ (volume : Measure ℂ).prod R.law, P p.1 :=
    Measure.quasiMeasurePreserving_fst.ae h
  exact Measure.ae_ae_of_ae_prod ((measurePreserving_add_prod volume R.law).quasiMeasurePreserving.ae hroot)

/-- Round a feasible family to a spatial coloring without increasing the mask
of the distinguished name (up to area-null sets). -/
theorem Feasible.exists_spatial_bit_le {R : Rim} {V : Bans} {F : Masks} (hF : Feasible R V F)
    (a : Name) : ∃ c : Coloring, Spatial R V c ∧ bit c a ≤ᵐ[volume] F a := by
  obtain ⟨c, mc, hsel⟩ := select_mask hF.toUnitMasks a
  have hpos : ∀ᵐ x : ℂ, 0 < F (c x) x := hsel.mono fun _ h => h.1
  refine ⟨c, ⟨mc, ?_, ?_⟩, hsel.mono fun _ h => h.2⟩
  · filter_upwards [hpos, ae_shift_endpoint R hpos, ae_all_iff.2 hF.proper] with x hx hshift hz
    filter_upwards [hshift, hz (c x)] with d hd hzero
    intro he
    rw [← he] at hd
    exact (mul_pos hx hd).ne' hzero
  · filter_upwards [hpos, ae_all_iff.2 hF.allowed] with x hx hallowed
    exact fun hb => hx.ne' (hallowed (c x) hb)

end Erdos508.Regular
