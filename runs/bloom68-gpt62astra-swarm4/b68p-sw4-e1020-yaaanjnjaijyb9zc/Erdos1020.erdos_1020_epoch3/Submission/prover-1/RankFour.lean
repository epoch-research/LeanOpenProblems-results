import Submission.Rows4
import Submission.Local4
import Submission.RankFourFinite
import Submission.RankReduction

/-! # The rank-four two-layer and family bounds for every matching size `k ≥ 3` -/

namespace Erdos1020
open Finset

namespace Rows4

-- These comparisons inspect four blocks on nineteen labels, not families of edges.
private theorem block_eq_panel (j : Fin 4) : block j = FrameLabels.Four.block j := by
  revert j; decide +kernel

private theorem first_eq_panel (j : Fin 4) :
    arm j 0 = insert (FrameLabels.Four.arm j) FrameLabels.Four.hole := by
  revert j; decide +kernel

private theorem extra_eq_panel : arm 3 1 = insert 13 FrameLabels.Four.hole := by decide +kernel

/-- The two widths count the same block support, with `Disjoint` written in opposite orders. -/
theorem width_eq_local4 (e : Edge) : width e = Local4.width e := by
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j _
  rw [block_eq_panel]
  exact not_congr disjoint_comm

/-- In particular this identifies the short layer at 3 and the full layer at 4. -/
theorem widthLayer_eq_local4 (k : ℕ) : widthLayer k = Local4.widthLayer k := by
  apply Finset.filter_congr
  intro e _
  rw [width_eq_local4]

private theorem withinShifted_of_within {F : Local4.Fam} (h : Local4.Shifts F Local4.Within) :
    WithinShifted F := by
  intro e he j a b hab hb ha
  apply h e he _ hb _ ha
  change a.val < b.val at hab
  change 4*j.val + b.val < 16 ∧ 4*j.val + a.val < 4*j.val + b.val ∧
    (4*j.val + a.val) / 4 = (4*j.val + b.val) / 4
  omega

end Rows4

namespace Local4

/-- The certified 1112 row bound gives the leading inequality on the actual panel. -/
theorem leading_of_panel1112 {A R : Fam} (p : FrameLabels.Four.Panel A R)
    (extra : insert 13 FrameLabels.Four.hole ∈ R) : Leading A R := by
  have h := ofPanel p
  apply (leading_iff_widthLayer h).mpr
  rw [← Rows4.widthLayer_eq_local4 3, ← Rows4.widthLayer_eq_local4 4]
  exact Rows4.frame1112 A R (Rows4.withinShifted_of_within h.withinShort)
    (Rows4.withinShifted_of_within h.withinFull) h.shadow
    (fun j ↦ (Rows4.block_eq_panel j) ▸ h.hasBlock j)
    (fun j ↦ (Rows4.first_eq_panel j) ▸ h.hasArm j) (Rows4.extra_eq_panel ▸ extra)
    (fun M hm hc hd ↦ p.noMatching ⟨M, hm, hc, hd⟩)

end Local4

namespace LayerReduction

/-- Use the finite certificate for `k ≤ 30`, and the panel bound for `s = k-1 ≥ 30`. -/
theorem twoLayer_four {k : ℕ} (hk : 3 ≤ k) : TwoLayer 4 k := by
  cases k with
  | zero => omega
  | succ s =>
    by_cases hs : 30 ≤ s
    · apply FrameLabels.Four.twoLayer_1112 s (by omega)
      intro A R p extra
      exact Local4.panel_local p s (.inr ⟨Local4.leading_of_panel1112 p extra, hs⟩)
    · exact twoLayer_four_of_finite hk (by omega)

end LayerReduction

namespace RankReduction

/-- An arbitrary `k`-matching-free family of quadruples satisfies the clique/star bound. -/
theorem upper_four {n k : ℕ} (hk : 3 ≤ k) (hn : 4*k-1 ≤ n) {F : Finset (Finset (Fin n))}
    (hu : (F : Set (Finset (Fin n))).Sized 4) (hno : ¬ Shifts.HasMatching F k) :
    F.card ≤ max ((4*k-1).choose 4) (Interpolate.B n (k-1) 4) :=
  upper_of_twoLayer (by omega) (by decide) (LayerReduction.twoLayer_four hk) hn hu hno

end RankReduction
end Erdos1020
