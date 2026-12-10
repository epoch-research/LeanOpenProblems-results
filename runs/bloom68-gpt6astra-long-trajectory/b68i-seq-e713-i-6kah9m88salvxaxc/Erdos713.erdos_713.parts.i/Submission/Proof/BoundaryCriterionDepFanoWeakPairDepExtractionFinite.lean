import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionBadRectangles
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionCellCounts

/-!
# Checked finite graph-to-Latin interface

This is the completed finite stage, not Theorem W. `holeDeficit` is an actual
finite count of failed weak-pair cells, and `frameCount` an actual frame count.
No chart, extraction theorem, or small-error conclusion is hypothesized.
The analytic bounds on these graph counts from density and Xi are separate
remaining obligations toward W.
-/
noncomputable section
namespace FanoExtraction
open BinaryPolarity LatinRepair
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

/-- All ordered good frames, with exactly the local codegree-one tests. -/
def frameCount : ℕ := Fintype.card (Frame G)

/-- Padding holes plus undefined real cells, computed directly from the graph.
`H_eq_deficit` proves this equals the number of holes in every labelled chart. -/
def holeDeficit (m : ℕ) : ℕ := ∑ F : Frame G, (m ^ 2 - F.definedCells)

def collisionBudget (_G : SimpleGraph V) (D : ℕ) : ℕ := 32 * Fintype.card V ^ 3 + 2 * Fintype.card V ^ 3 * D

/-- Error bound for the W convention, which includes missing cross entries. -/
def frameError (D m : ℕ) : ℝ :=
  ((3 * m * holeDeficit G m + collisionBudget G D : ℕ) : ℝ) /
    ((frameCount G : ℝ) * (m : ℝ) ^ 3)

lemma frameError_nonneg (D m : ℕ) : 0 ≤ frameError G D m := by
  unfold frameError
  positivity

lemma sum_H_eq_deficit {m : ℕ} (E : ∀ F : Frame G, F.Labeling m) :
    (∑ F : Frame G, (E F).table.H) = holeDeficit G m := by
  apply Finset.sum_congr rfl
  intro F _
  exact (E F).H_eq_deficit

lemma exists_weight_le_sum {I : Type*} [Fintype I] (hI : 0 < Fintype.card I) (f : I → ℕ) :
    ∃ i, Fintype.card I * f i ≤ ∑ j, f j := by
  let : Nonempty I := Fintype.card_pos_iff.mp hI
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨i,?_⟩
  simpa only [Finset.card_univ, smul_eq_mul] using
    Finset.card_nsmul_le_sum Finset.univ f (f i) hi

/-- Joint averaging: the SAME frame has the hole and bad-rectangle bound.
This is a finite inequality without real division, valid even at zero error. -/
theorem exists_good_weight {D m : ℕ} (E : ∀ F : Frame G, F.Labeling m)
    (hdeg : ∀ v, G.degree v ≤ D) (hfree : H2.Free G) (hT : 0 < frameCount G) :
    ∃ F : Frame G, frameCount G * (m * (E F).table.H + Optional.allBadCount (E F).table) ≤
      3 * m * holeDeficit G m + collisionBudget G D := by
  have hb := sum_allBad_le G E hdeg hfree
  rw [sum_H_eq_deficit G E] at hb
  obtain ⟨F,hF⟩ := exists_weight_le_sum hT
    (fun F : Frame G => m * (E F).table.H + Optional.allBadCount (E F).table)
  refine ⟨F,hF.trans ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_H_eq_deficit G E]
  change _ ≤ 3 * m * holeDeficit G m + _
  dsimp only [collisionBudget]
  nlinarith

/-- An actual chart of integer order m, constructed from the maximum degree
bound, with exact hole count and the global finite error bound. -/
theorem finite_extraction {D m : ℕ} (hdeg : ∀ v, G.degree v ≤ D) (hDm : D ≤ m)
    (hfree : H2.Free G) (hT : 0 < frameCount G) :
    ∃ F : Frame G, ∃ L : OptionPartialLatin (Fin m) (Fin m) (Fin m),
      L = (F.labelsOfDegree (fun v => (hdeg v).trans hDm)).table ∧
      L.H = m ^ 2 - F.definedCells ∧
      frameCount G * (m * L.H + Optional.allBadCount L) ≤
        3 * m * holeDeficit G m + collisionBudget G D := by
  let E (F : Frame G) := F.labelsOfDegree (fun v => (hdeg v).trans hDm)
  obtain ⟨F,hF⟩ := exists_good_weight G E hdeg hfree hT
  exact ⟨F,(E F).table,rfl,(E F).H_eq_deficit,hF⟩

/-- Normalization of the exact finite weighted bound. -/
lemma normalized_weight {m : ℕ} (hm : 0 < m) (hT : 0 < frameCount G)
    {D h b : ℕ}
    (hw : frameCount G * (m * h + b) ≤ 3 * m * holeDeficit G m + collisionBudget G D) :
    (h : ℝ) / (m : ℝ)^2 + (b : ℝ) / (m : ℝ)^3 ≤ frameError G D m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hT' : (0 : ℝ) < frameCount G := by exact_mod_cast hT
  unfold frameError
  apply (le_div_iff₀ (mul_pos hT' (pow_pos hm' 3))).mpr
  have he : ((h : ℝ) / (m : ℝ)^2 + (b : ℝ) / (m : ℝ)^3) *
      ((frameCount G : ℝ) * (m : ℝ)^3) = (frameCount G : ℝ) * ((m : ℝ)*h+b) := by
    field_simp [ne_of_gt hm']
  rw [he]
  exact_mod_cast hw

/-- Completed finite graph-to-Latin theorem, in exactly W's bad-count convention.
It does not yet substitute density/Xi estimates for the two actual graph counts. -/
theorem finite_graph_to_latin {D m : ℕ} (hdeg : ∀ v, G.degree v ≤ D) (hDm : D ≤ m)
    (hm : 0 < m) (hfree : H2.Free G) (hT : 0 < frameCount G) :
    ∃ L : OptionPartialLatin (Fin m) (Fin m) (Fin m),
      (L.H : ℝ) / (m : ℝ)^2 + (Optional.allBadCount L : ℝ) / (m : ℝ)^3 ≤ frameError G D m := by
  obtain ⟨_,L,_,_,hw⟩ := finite_extraction G hdeg hDm hfree hT
  exact ⟨L,normalized_weight G hm hT hw⟩

end FanoExtraction
