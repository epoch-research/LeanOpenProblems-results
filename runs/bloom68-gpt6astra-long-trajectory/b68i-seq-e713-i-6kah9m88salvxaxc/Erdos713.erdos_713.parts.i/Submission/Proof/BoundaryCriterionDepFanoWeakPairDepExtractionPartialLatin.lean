import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairOption
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionBasic

/-!
# Partial maps built from functional Latin relations

The optional table is constructed by choice from the specified cell relation.
It is not supplied as an assumption, and the displayed equivalence is exact.
-/
noncomputable section
namespace FanoExtraction
open LatinRepair
attribute [local instance] Classical.propDecidable

variable {R C S : Type*}

/-- A relation with the three elementary uniqueness properties gives an honest
partial Latin map; there are no entries where the relation has no witness. -/
def ofRelation (P : R → C → S → Prop)
    (_hfun : ∀ r c s t, P r c s → P r c t → s = t)
    (hrow : ∀ r c d s, P r c s → P r d s → c = d)
    (hcol : ∀ r t c s, P r c s → P t c s → r = t) :
    OptionPartialLatin R C S where
  cell r c := if h : ∃ s, P r c s then some (Classical.choose h) else none
  row_injective := by
    intro r c d s hc hd
    split_ifs at hc with h₁
    · split_ifs at hd with h₂
      · have e₁ := Option.some.inj hc
        have e₂ := Option.some.inj hd
        exact hrow r c d s (e₁ ▸ Classical.choose_spec h₁) (e₂ ▸ Classical.choose_spec h₂)
  col_injective := by
    intro r t c s hr ht
    split_ifs at hr with h₁
    · split_ifs at ht with h₂
      · have e₁ := Option.some.inj hr
        have e₂ := Option.some.inj ht
        exact hcol r t c s (e₁ ▸ Classical.choose_spec h₁) (e₂ ▸ Classical.choose_spec h₂)

lemma ofRelation_some (P : R → C → S → Prop)
    (hfun : ∀ r c s t, P r c s → P r c t → s = t)
    (hrow : ∀ r c d s, P r c s → P r d s → c = d)
    (hcol : ∀ r t c s, P r c s → P t c s → r = t) (r c s) :
    (ofRelation P hfun hrow hcol).cell r c = some s ↔ P r c s := by
  dsimp [ofRelation]
  split_ifs with h
  · constructor
    · intro he
      exact Option.some.inj he ▸ Classical.choose_spec h
    · intro hp
      exact congrArg some (hfun r c _ s (Classical.choose_spec h) hp)
  · constructor
    · intro he; contradiction
    · intro hp; exact (h ⟨s,hp⟩).elim

lemma ofRelation_none (P : R → C → S → Prop)
    (hfun : ∀ r c s t, P r c s → P r c t → s = t)
    (hrow : ∀ r c d s, P r c s → P r d s → c = d)
    (hcol : ∀ r t c s, P r c s → P t c s → r = t) (r c) :
    (ofRelation P hfun hrow hcol).cell r c = none ↔ ¬ ∃ s, P r c s := by
  dsimp [ofRelation]
  split_ifs with h <;> simp [h]

end FanoExtraction
