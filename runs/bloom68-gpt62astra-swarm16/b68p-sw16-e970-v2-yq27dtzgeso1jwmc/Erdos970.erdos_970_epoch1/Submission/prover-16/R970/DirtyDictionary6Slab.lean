import Submission.R970.DirtyDictionary6
import Submission.R970.MeshDict15Slab

/-! # A single paid dictionary for every original f326 row cell

The only packing theorem used is p15's `eventually_slab_dict`: no union over
boxes, modes, dyads, or phases. The prime phase is fixed before `D` is selected;
`Paid.count` allows arbitrary integer row representatives *after* that choice.
-/

namespace Erdos970.DirtyDictionary6
open Filter Real Forced12 MarkedBox12

theorem eventually_slab (Cg C A c δ : ℝ) (hA : 0 < A) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ phase : ℕ → ℤ, ∃ D : Finset ℚ,
      (D.card : ℝ) ≤ (log H)^(Cg+4*C+6) ∧
      (∀ x ∈ D, (x.num.natAbs : ℝ) ≤ (H : ℝ)^3 ∧ (x.den : ℝ) ≤ (H : ℝ)^3) ∧
      Paid H D A c δ ∧
      ∀ {s : ℕ} {Q : ℝ} {B : Config}, Slab12.Dims B s H Cg Q →
      ∀ {a j t : List ℕ} (sh : Shape B.s B.η B.lo B.hi a j t) {rho : ℝ}, (log H)^(-C) ≤ rho →
        Pair14.dictionary ((H : ℝ)^3) (cell B.η sh.rowKey15) phase (rho^2/8) ⊆ D := by
  filter_upwards [MeshDict15.eventually_slab_dict Cg C,
    eventually_paid (Cg+4*C+6) A c δ hA hc hδ] with H dict pay phase
  obtain ⟨D, card, height, covers⟩ := dict phase
  exact ⟨D, card, height, pay D card height, covers⟩

end Erdos970.DirtyDictionary6
