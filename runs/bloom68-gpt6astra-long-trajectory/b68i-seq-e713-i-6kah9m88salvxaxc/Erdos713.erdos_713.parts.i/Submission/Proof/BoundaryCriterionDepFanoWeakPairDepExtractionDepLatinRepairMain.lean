import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairNormalization

/-!
# Quantitative Boolean order theorem for partial Latin squares

The public theorem assumes only a positive finite label set, guarded row and
column injectivity, the absolute hole and bad-quadruple counts, and the stated
smallness bound. Nonnegativity of the two error parameters is derived from
those counts. Zero error is included, with no limiting argument.
-/
noncomputable section
namespace LatinRepair
open LatinRepairCore
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {X : Type*} [Fintype X] [Nonempty X]

namespace Normalization
variable {L : PartialLatin X} {eps delta : ℝ} (N : Normalization L eps delta)

/-- The exact public repair interface from the copied, verified R15 core.
Every field is supplied by upstream normalization or the scalar estimates. -/
def repairInput (heps : 0 ≤ eps) (hdelta : 0 ≤ delta)
    (hsmall : eps + delta ≤ 1 / 490000) : RepairInput X where
  T := N.T
  e := N.e
  w := N.w
  a := latinRadius eps delta
  eta := latinEta eps delta
  eps := eps
  a_nonneg := (latin_parameter_bounds heps hdelta hsmall).1
  a_small := (latin_parameter_bounds heps hdelta hsmall).2.1
  weight_nonneg := N.weight_nonneg
  weight_le_one := N.weight_le_one
  identity_row := N.identity_row
  identity_weight := N.identity_weight.trans (latin_parameter_bounds heps hdelta hsmall).2.2.2.2
  separation := N.separation
  mean_weight := N.mean_weight
  mean_assoc := N.mean_assoc
  budget := (latin_parameter_bounds heps hdelta hsmall).2.2.1

lemma repair_squareBound (heps : 0 ≤ eps) (hdelta : 0 ≤ delta)
    (hsmall : eps + delta ≤ 1 / 490000) :
    (N.repairInput heps hdelta hsmall).SquareBound :=
  N.mean_square.trans (latin_parameter_bounds heps hdelta hsmall).2.2.2.1

/-- The Boolean group is constructed, not assumed among the normalization data. -/
def booleanModel (heps : 0 ≤ eps) (hdelta : 0 ≤ delta)
    (hsmall : eps + delta ≤ 1 / 490000) :
    BooleanModel N.T (latinRadius eps delta) (latinEta eps delta) :=
  (N.repairInput heps hdelta hsmall).booleanModel (N.repair_squareBound heps hdelta hsmall)

end Normalization

namespace PartialLatin
variable (L : PartialLatin X)

/-- Positive order and the two count bounds force the error parameters to be
nonnegative; the public theorem need not assume this separately. -/
lemma parameters_nonneg {eps delta : ℝ}
    (hH : (L.H : ℝ) ≤ eps * (Fintype.card X : ℝ) ^ 2)
    (hB : (L.B : ℝ) ≤ delta * (Fintype.card X : ℝ) ^ 3) : 0 ≤ eps ∧ 0 ≤ delta := by
  have hq := card_pos_real (X := X)
  exact ⟨nonneg_of_mul_nonneg_left ((Nat.cast_nonneg L.H).trans hH) (pow_pos hq 2),
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg L.B).trans hB) (pow_pos hq 3)⟩

/-- **Uniform quantitative Boolean-Latin order theorem.** The original partial
square is not assumed to have any Latin completion. There is no order minimum
beyond nonemptiness, and the radius may be zero. -/
theorem exists_power_two_in_interval {eps delta : ℝ}
    (hH : (L.H : ℝ) ≤ eps * (Fintype.card X : ℝ) ^ 2)
    (hB : (L.B : ℝ) ≤ delta * (Fintype.card X : ℝ) ^ 3)
    (hsmall : eps + delta ≤ 1 / 490000) :
    ∃ k : ℕ, (1 - 7 * Real.sqrt (eps + delta)) * Fintype.card X ≤ ((2 ^ k : ℕ) : ℝ) ∧
      ((2 ^ k : ℕ) : ℝ) ≤ Fintype.card X / (1 - 10 * (7 * Real.sqrt (eps + delta))) := by
  obtain ⟨heps, hdelta⟩ := L.parameters_nonneg hH hB
  have ht : delta + 5 * eps < 1 := by linarith
  obtain ⟨N⟩ := L.normalization_exists heps hdelta hH hB ht
  exact (N.repairInput heps hdelta hsmall).exists_power_two_in_interval
    (N.repair_squareBound heps hdelta hsmall)

/-- The stronger finite Boolean-group output, with the core's injection,
cardinality bounds, and quantitative multiplication-error bound. -/
theorem exists_boolean_model {eps delta : ℝ}
    (hH : (L.H : ℝ) ≤ eps * (Fintype.card X : ℝ) ^ 2)
    (hB : (L.B : ℝ) ≤ delta * (Fintype.card X : ℝ) ^ 3)
    (hsmall : eps + delta ≤ 1 / 490000) :
    ∃ N : Normalization L eps delta,
      Nonempty (BooleanModel N.T (latinRadius eps delta) (latinEta eps delta)) := by
  obtain ⟨heps, hdelta⟩ := L.parameters_nonneg hH hB
  have ht : delta + 5 * eps < 1 := by linarith
  obtain ⟨N⟩ := L.normalization_exists heps hdelta hH hB ht
  exact ⟨N, ⟨N.booleanModel heps hdelta hsmall⟩⟩

/-- Exact zero-defect order, including the one-element square. -/
theorem card_power_two_of_zero (hH : L.H = 0) (hB : L.B = 0) :
    ∃ k : ℕ, Fintype.card X = 2 ^ k := by
  have hh : (L.H : ℝ) ≤ (0 : ℝ) * (Fintype.card X : ℝ) ^ 2 := by simp [hH]
  have hb : (L.B : ℝ) ≤ (0 : ℝ) * (Fintype.card X : ℝ) ^ 3 := by simp [hB]
  obtain ⟨k, hl, hu⟩ := L.exists_power_two_in_interval hh hb (by norm_num)
  simp only [add_zero, Real.sqrt_zero, mul_zero, sub_zero, one_mul, div_one] at hl hu
  exact ⟨k, by exact_mod_cast le_antisymm hl hu⟩

end PartialLatin

omit [Nonempty X] in
/-- An alternative public entry with an explicit positive-cardinality hypothesis
instead of a `Nonempty` instance. -/
theorem partial_latin_order_of_card_pos (L : PartialLatin X) (hq : 0 < Fintype.card X)
    {eps delta : ℝ}
    (hH : (L.H : ℝ) ≤ eps * (Fintype.card X : ℝ) ^ 2)
    (hB : (L.B : ℝ) ≤ delta * (Fintype.card X : ℝ) ^ 3)
    (hsmall : eps + delta ≤ 1 / 490000) :
    ∃ k : ℕ, (1 - 7 * Real.sqrt (eps + delta)) * Fintype.card X ≤ ((2 ^ k : ℕ) : ℝ) ∧
      ((2 ^ k : ℕ) : ℝ) ≤ Fintype.card X / (1 - 10 * (7 * Real.sqrt (eps + delta))) := by
  let : Nonempty X := Fintype.card_pos_iff.mp hq
  exact L.exists_power_two_in_interval hH hB hsmall

/-- Why the positive-order hypothesis cannot be dropped: no power of two fits
an interval whose upper endpoint is zero, regardless of its radius. -/
lemma no_zero_order_interval (a : ℝ) :
    ¬ ∃ k : ℕ, (1 - a) * (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ∧
      ((2 ^ k : ℕ) : ℝ) ≤ (0 : ℝ) / (1 - 10 * a) := by
  rintro ⟨k, _, hu⟩
  have hp : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  simp only [zero_div] at hu
  linarith

end LatinRepair
