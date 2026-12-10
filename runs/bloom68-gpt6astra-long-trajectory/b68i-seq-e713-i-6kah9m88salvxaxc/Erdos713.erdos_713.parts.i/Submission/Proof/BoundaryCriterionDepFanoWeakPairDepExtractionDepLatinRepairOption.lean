import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairLabels

/-!
# Partial-map input with no values supplied at holes

The `Option` API demonstrates explicitly that arbitrary total values outside
the domain are not an extra assumption in the partial-Latin theorem.
-/
noncomputable section
namespace LatinRepair
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

/-- A partial table, given directly by optional entries, with the two guarded
Latin injectivity conditions and no completion data. -/
structure OptionPartialLatin (R C S : Type*) where
  cell : R → C → Option S
  row_injective : ∀ r c d v, cell r c = some v → cell r d = some v → c = d
  col_injective : ∀ r s c v, cell r c = some v → cell s c = some v → r = s

namespace OptionPartialLatin
variable {R C S : Type*} (L : OptionPartialLatin R C S)

/-- The number of `none` cells. -/
def H [Fintype R] [Fintype C] : ℕ := count (fun p : R × C => L.cell p.1 p.2 = none)

/-- Precisely the fully defined ordered configuration in the question. -/
def Bad (r s : R) (c d : C) : Prop :=
  ∃ u v w, L.cell r c = some u ∧ L.cell s d = some u ∧
    L.cell r d = some v ∧ L.cell s c = some w ∧ v ≠ w

def B [Fintype R] [Fintype C] : ℕ := count (fun p : R × (R × (C × C)) =>
  L.Bad p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- Supply an arbitrary ignored value at holes. This is not the permutation
completion; that is proved separately in `PartialLatin.rowCompletion_exists`. -/
def toLabeled [Nonempty S] : LabeledPartialLatin R C S where
  dom r c := L.cell r c ≠ none
  val r c := (L.cell r c).getD (Classical.choice inferInstance)
  row_injective := by
    intro r c d hc hd hval
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hc
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hd
    have hvw : v = w := by simpa only [hv, hw, Option.getD_some] using hval
    subst w
    exact L.row_injective r c d v hv hw
  col_injective := by
    intro r s c hr hs hval
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hr
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hs
    have hvw : v = w := by simpa only [hv, hw, Option.getD_some] using hval
    subst w
    exact L.col_injective r s c v hv hw

lemma toLabeled_H [Fintype R] [Fintype C] [Nonempty S] : L.toLabeled.H = L.H := by
  simp only [LabeledPartialLatin.H, toLabeled, H, not_ne_iff]

lemma toLabeled_bad [Nonempty S] (r s : R) (c d : C) :
    L.toLabeled.Bad r s c d ↔ L.Bad r s c d := by
  cases hrc : L.cell r c <;> cases hsd : L.cell s d <;>
    cases hrd : L.cell r d <;> cases hsc : L.cell s c <;>
      simp [LabeledPartialLatin.Bad, toLabeled, Bad, hrc, hsd, hrd, hsc, eq_comm]

lemma toLabeled_B [Fintype R] [Fintype C] [Nonempty S] : L.toLabeled.B = L.B := by
  unfold LabeledPartialLatin.B B
  congr 1
  funext p
  exact propext (L.toLabeled_bad p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- The fully upstream theorem for a genuine partial map on three equal-size
label sets. Both count conventions are given directly in terms of `cell`. -/
theorem exists_power_two_in_interval [Fintype R] [Fintype C] [Fintype S] [Nonempty R]
    (hRC : Fintype.card R = Fintype.card C) (hRS : Fintype.card R = Fintype.card S)
    {eps delta : ℝ}
    (hH : (L.H : ℝ) ≤ eps * (Fintype.card R : ℝ) ^ 2)
    (hB : (L.B : ℝ) ≤ delta * (Fintype.card R : ℝ) ^ 3)
    (hsmall : eps + delta ≤ 1 / 490000) :
    ∃ k : ℕ, (1 - 7 * Real.sqrt (eps + delta)) * Fintype.card R ≤ ((2 ^ k : ℕ) : ℝ) ∧
      ((2 ^ k : ℕ) : ℝ) ≤ Fintype.card R / (1 - 10 * (7 * Real.sqrt (eps + delta))) := by
  let : Nonempty S := Fintype.card_pos_iff.mp (hRS ▸ Fintype.card_pos (α := R))
  apply L.toLabeled.exists_power_two_in_interval hRC hRS
  · simpa only [L.toLabeled_H] using hH
  · simpa only [L.toLabeled_B] using hB
  · exact hsmall

end OptionPartialLatin
end LatinRepair
