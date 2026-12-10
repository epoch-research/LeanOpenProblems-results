import Mathlib
import Submission.HNMask9PoseAC

/-! # One-sided gap alternatives for two disjoint open sets on the line -/

open Set

namespace HNRibbon

/-- Either `M` starts immediately to the right of zero, or arbitrarily near zero it
has a right-hand interval whose left endpoint is approached by `P` from the left.
No separate density assumption on `P ∪ M` is needed. -/
theorem gap_alternatives {P M : Set ℝ} {R : ℝ}
    (hP : IsOpen P) (hM : IsOpen M) (hd : Disjoint P M) (hR : 0 < R)
    (hleft : Ioo (-R) 0 ⊆ P) (hzero : (0 : ℝ) ∈ closure M)
    (hboundary : ∀ x ∈ Ioo 0 R, x ∉ P ∪ M → x ∈ closure P ∩ closure M) :
    (∃ S > (0 : ℝ), Ioo 0 S ⊆ M) ∨
      ∀ δ > (0 : ℝ), ∃ s ∈ Ioo 0 (min δ R), ∃ e > (0 : ℝ),
        Ioo s (s + e) ⊆ M ∧ s ∈ closure (P ∩ Iio s) := by
  by_cases himmediate : ∃ S > (0 : ℝ), Ioo 0 S ⊆ M
  · exact Or.inl himmediate
  right
  intro δ hδ
  have hneg : -R < 0 := neg_lt_zero.mpr hR
  have hzeroP : (0 : ℝ) ∈ closure P := by
    apply closure_mono hleft
    rw [closure_Ioo hneg.ne]
    exact right_mem_Icc.mpr hneg.le
  have hzeroM : (0 : ℝ) ∉ M := disjoint_left.mp (hd.closure_left hM) hzeroP
  obtain ⟨m, hm, hmM⟩ := mem_closure_iff.mp hzero (Ioo (-R) (min δ R)) isOpen_Ioo
    ⟨hneg, lt_min hδ hR⟩
  have hmpos : 0 < m := by
    rcases lt_trichotomy m 0 with hmneg | rfl | hmpos
    · exact (disjoint_left.mp hd (hleft ⟨hm.1, hmneg⟩) hmM).elim
    · exact (hzeroM hmM).elim
    · exact hmpos
  -- The last point outside M in [0,m] exists and is strictly before m.
  have hc : IsCompact (Icc 0 m \ M) := isCompact_Icc.diff hM
  obtain ⟨s, hs, hmax⟩ := hc.exists_isGreatest ⟨0, ⟨le_rfl, hmpos.le⟩, hzeroM⟩
  have hsm : s < m := lt_of_le_of_ne hs.1.2 (by rintro rfl; exact hs.2 hmM)
  have hgap : Ioo s m ⊆ M := by
    intro x hx
    by_contra hxM
    exact hx.1.not_ge (hmax ⟨⟨hs.1.1.trans hx.1.le, hx.2.le⟩, hxM⟩)
  have hspos : 0 < s := lt_of_le_of_ne hs.1.1 (by
    rintro rfl
    exact himmediate ⟨m, hmpos, hgap⟩)
  have hsmall : s < min δ R := hsm.trans hm.2
  have hsclM : s ∈ closure M := by
    apply closure_mono hgap
    rw [closure_Ioo hsm.ne]
    exact left_mem_Icc.mpr hsm.le
  have hsP : s ∉ P := fun h => disjoint_left.mp (hd.closure_right hP) h hsclM
  have hsclP : s ∈ closure P :=
    (hboundary s ⟨hspos, hsmall.trans_le (min_le_right _ _)⟩ (fun h => Or.elim h hsP hs.2)).1
  -- Localize below m: any P-point there must be strictly to the left of s.
  have hlocal : P ∩ Iio m ⊆ P ∩ Iio s := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    change y < s
    apply lt_of_not_ge
    intro hsy
    rcases eq_or_lt_of_le hsy with rfl | hlt
    · exact hsP hy.1
    · exact disjoint_left.mp hd hy.1 (hgap ⟨hlt, hy.2⟩)
  refine ⟨s, ⟨hspos, hsmall⟩, m - s, sub_pos.mpr hsm, ?_, ?_⟩
  · rwa [show s + (m - s) = m by ring]
  · exact closure_mono hlocal (isOpen_Iio.closure_inter ⟨hsclP, hsm⟩)

end HNRibbon
