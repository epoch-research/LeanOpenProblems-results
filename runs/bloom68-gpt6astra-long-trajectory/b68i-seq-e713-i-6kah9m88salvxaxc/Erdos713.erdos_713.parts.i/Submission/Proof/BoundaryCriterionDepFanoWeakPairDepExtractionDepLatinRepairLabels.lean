import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairMain

/-!
# Three independently labeled finite sets

This transport removes the notational choice that row, column, and symbol
labels are copies of one type. Only equality of their finite cardinalities is
needed, and only the row set is explicitly required to be nonempty.
-/
noncomputable section
namespace LatinRepair
open LatinRepairCore
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

lemma count_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (P : B → Prop) :
    count (fun x => P (e x)) = count P := by
  unfold count
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquivOfSubtype (p := P))

/-- A partial Latin square on independently named row, column, and symbol sets.
The total values at holes are arbitrary and are never constrained. -/
structure LabeledPartialLatin (R C S : Type*) where
  dom : R → C → Prop
  val : R → C → S
  row_injective : ∀ r c d, dom r c → dom r d → val r c = val r d → c = d
  col_injective : ∀ r s c, dom r c → dom s c → val r c = val s c → r = s

namespace LabeledPartialLatin
variable {R C S X : Type*} (L : LabeledPartialLatin R C S)

def H [Fintype R] [Fintype C] : ℕ := count (fun p : R × C => ¬ L.dom p.1 p.2)

def Bad (r s : R) (c d : C) : Prop :=
  L.dom r c ∧ L.dom s d ∧ L.dom r d ∧ L.dom s c ∧
    L.val r c = L.val s d ∧ L.val r d ≠ L.val s c

def B [Fintype R] [Fintype C] : ℕ := count (fun p : R × (R × (C × C)) =>
  L.Bad p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- Independent relabeling of the three parts; no mathematical completion. -/
def toPartialLatin (er : X ≃ R) (ec : X ≃ C) (es : X ≃ S) : PartialLatin X where
  dom r c := L.dom (er r) (ec c)
  val r c := es.symm (L.val (er r) (ec c))
  row_injective := by
    intro r c d hc hd heq
    exact ec.injective (L.row_injective _ _ _ hc hd (es.symm.injective heq))
  col_injective := by
    intro r s c hr hs heq
    exact er.injective (L.col_injective _ _ _ hr hs (es.symm.injective heq))

lemma toPartialLatin_H [Fintype R] [Fintype C] [Fintype X]
    (er : X ≃ R) (ec : X ≃ C) (es : X ≃ S) :
    (L.toPartialLatin er ec es).H = L.H := by
  exact count_equiv (Equiv.prodCongr er ec) (fun p => ¬ L.dom p.1 p.2)

lemma toPartialLatin_B [Fintype R] [Fintype C] [Fintype X]
    (er : X ≃ R) (ec : X ≃ C) (es : X ≃ S) :
    (L.toPartialLatin er ec es).B = L.B := by
  have h := count_equiv (Equiv.prodCongr er (Equiv.prodCongr er (Equiv.prodCongr ec ec)))
    (fun p => L.Bad p.1 p.2.1 p.2.2.1 p.2.2.2)
  simpa only [PartialLatin.B, PartialLatin.Bad, toPartialLatin, B, Bad,
    Equiv.prodCongr_apply, Prod.map, ne_eq, es.symm.injective.eq_iff] using h

/-- The order theorem for arbitrary three-part labels. Equal cardinality is the
only identification assumption; `q = |R| > 0` has no quantitative minimum. -/
theorem exists_power_two_in_interval [Fintype R] [Fintype C] [Fintype S] [Nonempty R]
    (hRC : Fintype.card R = Fintype.card C) (hRS : Fintype.card R = Fintype.card S)
    {eps delta : ℝ}
    (hH : (L.H : ℝ) ≤ eps * (Fintype.card R : ℝ) ^ 2)
    (hB : (L.B : ℝ) ≤ delta * (Fintype.card R : ℝ) ^ 3)
    (hsmall : eps + delta ≤ 1 / 490000) :
    ∃ k : ℕ, (1 - 7 * Real.sqrt (eps + delta)) * Fintype.card R ≤ ((2 ^ k : ℕ) : ℝ) ∧
      ((2 ^ k : ℕ) : ℝ) ≤ Fintype.card R / (1 - 10 * (7 * Real.sqrt (eps + delta))) := by
  let ec := Fintype.equivOfCardEq hRC
  let es := Fintype.equivOfCardEq hRS
  apply (L.toPartialLatin (Equiv.refl R) ec es).exists_power_two_in_interval
  · simpa only [L.toPartialLatin_H] using hH
  · simpa only [L.toPartialLatin_B] using hB
  · exact hsmall

end LabeledPartialLatin
end LatinRepair
