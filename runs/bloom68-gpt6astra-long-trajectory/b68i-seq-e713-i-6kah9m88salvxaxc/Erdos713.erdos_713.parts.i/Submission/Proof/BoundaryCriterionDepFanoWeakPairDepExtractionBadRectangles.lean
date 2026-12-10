import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionRealization
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionPadding
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionCollisions

/-!
# Finite all-frame bad-rectangle count

The injection retains the frame as well as the ordered rectangle. Thus there
is no hidden frame multiplicity in the ordinary projection-collision charge.
-/
noncomputable section
namespace FanoExtraction
open BinaryPolarity LatinRepair
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} (G : SimpleGraph V)

@[ext] lemma FrameData.ext {a b : FrameData V} (he : a.ell = b.ell)
    (hu : a.u = b.u) (hv : a.v = b.v) (hw : a.w = b.w) : a = b := by
  cases a; cases b
  cases he; cases hu; cases hv; cases hw
  rfl

abbrev BadConfigurations := Σ F : Frame G,
  {q : Optional.Quad V V // F.table.Bad q.1 q.2.1 q.2.2.1 q.2.2.2}

/-- A chosen realization, whose recoverability was proved in the preceding module. -/
def badConfigurationMap (z : BadConfigurations G) : RegularLift G :=
  Classical.choose (exists_regular_from_bad z.2.property)

def recoveredData (f : RegularLift G) : FrameData V × Optional.Quad V V :=
  (⟨f.val 7,f.val 0,f.val 1,f.val 3⟩,f.val 8,f.val 10,f.val 9,f.val 11)

lemma recovered_badConfiguration (z : BadConfigurations G) :
    recoveredData G (badConfigurationMap G z) = (z.1.val,z.2.val) := by
  obtain ⟨hu,hv,hw,he,hr,hr',hc,hc'⟩ := Classical.choose_spec (exists_regular_from_bad z.2.property)
  apply Prod.ext
  · exact FrameData.ext he hu hv hw
  · exact Prod.ext hr (Prod.ext hr' (Prod.ext hc hc'))

/-- Forgetting only proposition-valued fields is injective. -/
lemma badConfiguration_forget_injective : Function.Injective
    (fun z : BadConfigurations G => (z.1.val,z.2.val)) := by
  rintro ⟨⟨F,hF⟩,⟨q,hq⟩⟩ ⟨⟨F',hF'⟩,⟨q',hq'⟩⟩ he
  have hf : F = F' := congrArg Prod.fst he
  have hq : q = q' := congrArg Prod.snd he
  cases hf; cases hq
  rfl

lemma badConfigurationMap_injective : Function.Injective (badConfigurationMap G) := by
  intro z z' he
  apply badConfiguration_forget_injective G
  change (z.1.val,z.2.val) = (z'.1.val,z'.2.val)
  rw [← recovered_badConfiguration G z, ← recovered_badConfiguration G z', he]

lemma sum_B_eq_configurations [Fintype V] :
    (∑ F : Frame G, F.table.B) = Fintype.card (BadConfigurations G) := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro F _
  unfold OptionPartialLatin.B count
  exact (Fintype.card_subtype _).symm

/-- The total over all good frames, not merely a per-frame bound. -/
theorem sum_raw_B_le [Fintype V] {D : ℕ} (hdeg : ∀ v, G.degree v ≤ D)
    (hfree : H2.Free G) :
    (∑ F : Frame G, F.table.B) ≤ 32 * Fintype.card V ^ 3 + 2 * Fintype.card V ^ 3 * D := by
  rw [sum_B_eq_configurations]
  exact (Fintype.card_le_of_injective (badConfigurationMap G)
    (badConfigurationMap_injective G)).trans (regular_lifts_bound_of_free G hdeg hfree)

/-- The padding embeddings can be chosen arbitrarily: no count is lost to
coordinatization, and no rectangle can gain an extra frame preimage. -/
theorem sum_padded_B_le [Fintype V] {D m : ℕ} (E : ∀ F : Frame G, F.Labeling m)
    (hdeg : ∀ v, G.degree v ≤ D) (hfree : H2.Free G) :
    (∑ F : Frame G, (E F).table.B) ≤ 32 * Fintype.card V ^ 3 + 2 * Fintype.card V ^ 3 * D :=
  (Finset.sum_le_sum (fun F _ => (E F).B_le)).trans (sum_raw_B_le G hdeg hfree)

/-- The same count convention as W, including undefined cross-cells. -/
theorem sum_allBad_le [Fintype V] {D m : ℕ} (E : ∀ F : Frame G, F.Labeling m)
    (hdeg : ∀ v, G.degree v ≤ D) (hfree : H2.Free G) :
    (∑ F : Frame G, Optional.allBadCount (E F).table) ≤
      2 * m * (∑ F : Frame G, (E F).table.H) +
        (32 * Fintype.card V ^ 3 + 2 * Fintype.card V ^ 3 * D) := by
  calc
    _ ≤ ∑ F : Frame G, ((E F).table.B + 2 * m * (E F).table.H) := by
      apply Finset.sum_le_sum
      intro F _
      simpa only [Fintype.card_fin] using Optional.allBadCount_le (E F).table
    _ = (∑ F : Frame G, (E F).table.B) + 2 * m * (∑ F : Frame G, (E F).table.H) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      have h := sum_padded_B_le G E hdeg hfree
      omega

end FanoExtraction
