import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionPartialLatin

/-!
# Ordered bad rectangles with missing cross entries

LatinRepair's public B counts the fully defined case. This module proves the
exact additional hole charge, for arbitrary genuine optional partial maps.
-/
noncomputable section
namespace FanoExtraction
open LatinRepair
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

lemma count_mono {A : Type*} [Fintype A] {P Q : A → Prop}
    (h : ∀ a, P a → Q a) : count P ≤ count Q := by
  unfold count
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact h a ha

lemma count_or_le {A : Type*} [Fintype A] (P Q : A → Prop) :
    count (fun a => P a ∨ Q a) ≤ count P + count Q := by
  unfold count
  apply le_trans (b := (Finset.univ.filter P ∪ Finset.univ.filter Q).card)
  · apply le_of_eq
    apply congrArg Finset.card
    ext a
    simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and]
  · exact Finset.card_union_le _ _

namespace Optional
variable {R C S : Type*} (L : OptionPartialLatin R C S)

abbrev Quad (R C : Type*) := R × (R × (C × C))

/-- The user's count: distinct rows/columns, defined equal diagonal, and no
defined equal pair of cross entries. -/
def AllBad (r r' : R) (c c' : C) : Prop :=
  r ≠ r' ∧ c ≠ c' ∧ ∃ u, L.cell r c = some u ∧ L.cell r' c' = some u ∧
    ¬ ∃ v, L.cell r c' = some v ∧ L.cell r' c = some v

def allBadCount [Fintype R] [Fintype C] : ℕ :=
  count (fun q : Quad R C => AllBad L q.1 q.2.1 q.2.2.1 q.2.2.2)

def CrossHole₁ (q : Quad R C) : Prop :=
  ∃ u, L.cell q.1 q.2.2.1 = some u ∧ L.cell q.2.1 q.2.2.2 = some u ∧
    L.cell q.1 q.2.2.2 = none

def CrossHole₂ (q : Quad R C) : Prop :=
  ∃ u, L.cell q.1 q.2.2.1 = some u ∧ L.cell q.2.1 q.2.2.2 = some u ∧
    L.cell q.2.1 q.2.2.1 = none

lemma bad_distinct {r r' : R} {c c' : C} (h : L.Bad r r' c c') : r ≠ r' ∧ c ≠ c' := by
  obtain ⟨u,v,w,ha,hz,hb,hc,hvw⟩ := h
  constructor
  · intro he; subst r'
    have hv : v = u := Option.some.inj (hb.symm.trans hz)
    have hw : w = u := Option.some.inj (hc.symm.trans ha)
    exact hvw (hv.trans hw.symm)
  · intro he; subst c'
    have hv : v = u := Option.some.inj (hb.symm.trans ha)
    have hw : w = u := Option.some.inj (hc.symm.trans hz)
    exact hvw (hv.trans hw.symm)

lemma bad_allBad {r r' : R} {c c' : C} (h : L.Bad r r' c c') : AllBad L r r' c c' := by
  have hd := bad_distinct L h
  obtain ⟨u,v,w,ha,hz,hb,hc,hvw⟩ := h
  refine ⟨hd.1,hd.2,u,ha,hz,?_⟩
  rintro ⟨t,ht,ht'⟩
  exact hvw ((Option.some.inj (hb.symm.trans ht)).trans (Option.some.inj (ht'.symm.trans hc)))

lemma allBad_covered (q : Quad R C) (h : AllBad L q.1 q.2.1 q.2.2.1 q.2.2.2) :
    L.Bad q.1 q.2.1 q.2.2.1 q.2.2.2 ∨ CrossHole₁ L q ∨ CrossHole₂ L q := by
  obtain ⟨_,_,u,ha,hz,hn⟩ := h
  cases hb : L.cell q.1 q.2.2.2 with
  | none => exact Or.inr (Or.inl ⟨u,ha,hz,hb⟩)
  | some v =>
    cases hc : L.cell q.2.1 q.2.2.1 with
    | none => exact Or.inr (Or.inr ⟨u,ha,hz,hc⟩)
    | some w =>
      exact Or.inl ⟨u,v,w,ha,hz,hb,hc,fun he => hn ⟨v,hb,he ▸ hc⟩⟩

lemma crossHole₁_le [Fintype R] [Fintype C] [Fintype S] :
    count (CrossHole₁ L) ≤ L.H * Fintype.card S := by
  let Holes := {p : R × C // L.cell p.1 p.2 = none}
  let enc : {q // CrossHole₁ L q} → Holes × S := fun q =>
    (⟨(q.val.1,q.val.2.2.2),(Classical.choose_spec q.property).2.2⟩,
      Classical.choose q.property)
  have hi : Function.Injective enc := by
    intro q z he
    have hr : q.val.1 = z.val.1 := congrArg (fun x : Holes × S => x.1.val.1) he
    have hd : q.val.2.2.2 = z.val.2.2.2 := congrArg (fun x : Holes × S => x.1.val.2) he
    have hs : Classical.choose q.property = Classical.choose z.property := congrArg Prod.snd he
    have hq := Classical.choose_spec q.property
    have hz := Classical.choose_spec z.property
    have hc : q.val.2.2.1 = z.val.2.2.1 :=
      L.row_injective z.val.1 _ _ (Classical.choose z.property)
        ((congrArg (fun r => L.cell r q.val.2.2.1) hr).symm.trans
          (hq.1.trans (congrArg some hs))) hz.1
    have ht : q.val.2.1 = z.val.2.1 :=
      L.col_injective _ _ z.val.2.2.2 (Classical.choose z.property)
        ((congrArg (L.cell q.val.2.1) hd).symm.trans
          (hq.2.1.trans (congrArg some hs))) hz.2.1
    exact Subtype.ext (Prod.ext hr (Prod.ext ht (Prod.ext hc hd)))
  have hh : Fintype.card Holes = L.H := by
    unfold Holes OptionPartialLatin.H count
    exact @Fintype.card_subtype _ _ _ _ (fun _ => Classical.propDecidable _)
  unfold count
  rw [← Fintype.card_subtype]
  simpa only [Fintype.card_prod, hh] using Fintype.card_le_of_injective enc hi

lemma crossHole₂_le [Fintype R] [Fintype C] [Fintype S] :
    count (CrossHole₂ L) ≤ L.H * Fintype.card S := by
  let Holes := {p : R × C // L.cell p.1 p.2 = none}
  let enc : {q // CrossHole₂ L q} → Holes × S := fun q =>
    (⟨(q.val.2.1,q.val.2.2.1),(Classical.choose_spec q.property).2.2⟩,
      Classical.choose q.property)
  have hi : Function.Injective enc := by
    intro q z he
    have ht : q.val.2.1 = z.val.2.1 := congrArg (fun x : Holes × S => x.1.val.1) he
    have hc : q.val.2.2.1 = z.val.2.2.1 := congrArg (fun x : Holes × S => x.1.val.2) he
    have hs : Classical.choose q.property = Classical.choose z.property := congrArg Prod.snd he
    have hq := Classical.choose_spec q.property
    have hz := Classical.choose_spec z.property
    have hr : q.val.1 = z.val.1 :=
      L.col_injective _ _ z.val.2.2.1 (Classical.choose z.property)
        ((congrArg (L.cell q.val.1) hc).symm.trans
          (hq.1.trans (congrArg some hs))) hz.1
    have hd : q.val.2.2.2 = z.val.2.2.2 :=
      L.row_injective z.val.2.1 _ _ (Classical.choose z.property)
        ((congrArg (fun r => L.cell r q.val.2.2.2) ht).symm.trans
          (hq.2.1.trans (congrArg some hs))) hz.2.1
    exact Subtype.ext (Prod.ext hr (Prod.ext ht (Prod.ext hc hd)))
  have hh : Fintype.card Holes = L.H := by
    unfold Holes OptionPartialLatin.H count
    exact @Fintype.card_subtype _ _ _ _ (fun _ => Classical.propDecidable _)
  unfold count
  rw [← Fintype.card_subtype]
  simpa only [Fintype.card_prod, hh] using Fintype.card_le_of_injective enc hi

/-- This is an actual finite cardinal bound, valid also when some label types
are empty. A hole has at most one equal-diagonal rectangle for each symbol. -/
theorem allBadCount_le [Fintype R] [Fintype C] [Fintype S] :
    allBadCount L ≤ L.B + 2 * Fintype.card S * L.H := by
  have hcov := count_mono (allBad_covered L)
  have h₁ := count_or_le (fun q : Quad R C => L.Bad q.1 q.2.1 q.2.2.1 q.2.2.2)
    (fun q => CrossHole₁ L q ∨ CrossHole₂ L q)
  have h₂ := count_or_le (CrossHole₁ L) (CrossHole₂ L)
  have h₃ := crossHole₁_le L
  have h₄ := crossHole₂_le L
  change allBadCount L ≤ _ at hcov
  change _ ≤ L.B + _ at h₁
  nlinarith

lemma B_le_allBadCount [Fintype R] [Fintype C] : L.B ≤ allBadCount L :=
  count_mono (fun _ h => bad_allBad L h)

end Optional
end FanoExtraction
