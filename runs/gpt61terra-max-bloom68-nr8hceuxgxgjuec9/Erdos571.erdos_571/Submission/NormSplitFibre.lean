import Submission.NormThree

/-!
# Algebraic split-coordinate certificate for a quadratic norm fibre

After extending the base field to an algebraic closure, a quadratic norm
splits into two independent linear factors.  This file checks the algebraic
part of the three-common-neighbor argument with those factors represented by
independent variables.  The finite-field norm graph and the link to its two
conjugate factors are treated in `NormThree.lean`; no algebraic-geometry
library is assumed here.
-/

open Finset

namespace E571NormSplitFibre

variable {K : Type*} [Field K]

/-- Normalize two product equations by the first one, without relating the two
    split variables by a field automorphism. -/
lemma split_to_product (A₁ Aᵢ B₁ Bᵢ u v c₁ cᵢ w : K)
    (ha : Aᵢ ≠ A₁) (hb : Bᵢ ≠ B₁) (hc : c₁ ≠ 0) (hw : w ≠ 0)
    (h₁ : (u + A₁) * (v + B₁) = c₁ * w)
    (hᵢ : (u + Aᵢ) * (v + Bᵢ) = cᵢ * w) :
    ((u + A₁)⁻¹ + (Aᵢ - A₁)⁻¹) *
      ((v + B₁)⁻¹ + (Bᵢ - B₁)⁻¹) =
      cᵢ / (c₁ * ((Aᵢ - A₁) * (Bᵢ - B₁))) := by
  have hda : Aᵢ - A₁ ≠ 0 := sub_ne_zero.mpr ha
  have hdb : Bᵢ - B₁ ≠ 0 := sub_ne_zero.mpr hb
  have hu : u + A₁ ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h₁
    exact (mul_ne_zero hc hw) h₁.symm
  have hv : v + B₁ ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h₁
    exact (mul_ne_zero hc hw) h₁.symm
  field_simp [hda, hdb, hu, hv, hc]
  linear_combination c₁ * hᵢ - cᵢ * h₁


/-- Three split quadratic-norm incidence equations have at most two solutions.
    The roots have distinct first and second split coordinates, the first
    root scale is nonzero, and the variable scale is nonzero. -/
theorem split_fibre_at_most_two
    (A₁ A₂ A₃ B₁ B₂ B₃ c₁ c₂ c₃ : K)
    (ha₁₂ : A₁ ≠ A₂) (ha₁₃ : A₁ ≠ A₃) (ha₂₃ : A₂ ≠ A₃)
    (hb₁₂ : B₁ ≠ B₂) (hb₁₃ : B₁ ≠ B₃) (hb₂₃ : B₂ ≠ B₃)
    (hc : c₁ ≠ 0) (S : Finset (K × K × K))
    (hscale : ∀ v ∈ S, v.2.2 ≠ 0)
    (hS : ∀ v ∈ S,
      (v.1 + A₁) * (v.2.1 + B₁) = c₁ * v.2.2 ∧
      (v.1 + A₂) * (v.2.1 + B₂) = c₂ * v.2.2 ∧
      (v.1 + A₃) * (v.2.1 + B₃) = c₃ * v.2.2) : S.card ≤ 2 := by
  classical
  let z (v : K × K × K) : K × K := ((v.1 + A₁)⁻¹, (v.2.1 + B₁)⁻¹)
  have hinj : Set.InjOn z (S : Set (K × K × K)) := by
    intro v hv w hw he
    have hproj₁ : (v.1 + A₁)⁻¹ = (w.1 + A₁)⁻¹ := congrArg Prod.fst he
    have hproj₂ : (v.2.1 + B₁)⁻¹ = (w.2.1 + B₁)⁻¹ := congrArg Prod.snd he
    have hu : v.1 = w.1 := add_right_cancel (inv_injective hproj₁)
    have hv' : v.2.1 = w.2.1 := add_right_cancel (inv_injective hproj₂)
    have hvw : v.2.2 = w.2.2 := by
      apply mul_left_cancel₀ hc
      calc
        c₁ * v.2.2 = (v.1 + A₁) * (v.2.1 + B₁) := ((hS v hv).1).symm
        _ = (w.1 + A₁) * (w.2.1 + B₁) := by rw [hu, hv']
        _ = c₁ * w.2.2 := (hS w hw).1
    exact Prod.ext hu (Prod.ext hv' hvw)
  have hA : (A₂-A₁)⁻¹ ≠ (A₃-A₁)⁻¹ := by
    intro he
    exact ha₂₃ (sub_left_injective (inv_injective he))
  have hB : (B₂-B₁)⁻¹ ≠ (B₃-B₁)⁻¹ := by
    intro he
    exact hb₂₃ (sub_left_injective (inv_injective he))
  have htranslated (u : K × K) (hu : u ∈ S.image z) :
      (u.1+(A₂-A₁)⁻¹)*(u.2+(B₂-B₁)⁻¹) = c₂/(c₁*((A₂-A₁)*(B₂-B₁))) ∧
      (u.1+(A₃-A₁)⁻¹)*(u.2+(B₃-B₁)⁻¹) = c₃/(c₁*((A₃-A₁)*(B₃-B₁))) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    constructor
    · exact split_to_product A₁ A₂ B₁ B₂ v.1 v.2.1 c₁ c₂ v.2.2
        ha₁₂.symm hb₁₂.symm hc (hscale v hv) (hS v hv).1 (hS v hv).2.1
    · exact split_to_product A₁ A₃ B₁ B₃ v.1 v.2.1 c₁ c₃ v.2.2
        ha₁₃.symm hb₁₃.symm hc (hscale v hv) (hS v hv).1 (hS v hv).2.2
  have hcard := E571NormCore.two_translated_products
    (A₂-A₁)⁻¹ (A₃-A₁)⁻¹ (B₂-B₁)⁻¹ (B₃-B₁)⁻¹
    (c₂/(c₁*((A₂-A₁)*(B₂-B₁)))) (c₃/(c₁*((A₃-A₁)*(B₃-B₁))))
    hA hB (S.image z) htranslated
  rwa [card_image_of_injOn hinj] at hcard


/-- Split-coordinate norm fibre bound for any field automorphism.  The three
    root pairs are distinct, but the two split variables remain independent. -/
theorem split_norm_fibre_at_most_two (σ : K ≃+* K)
    (r₁ r₂ r₃ : K × K) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hc : r₁.2 ≠ 0) (S : Finset (K × K × K))
    (hscale : ∀ v ∈ S, v.2.2 ≠ 0)
    (hS : ∀ v ∈ S,
      (v.1+r₁.1)*(v.2.1+σ r₁.1) = r₁.2*v.2.2 ∧
      (v.1+r₂.1)*(v.2.1+σ r₂.1) = r₂.2*v.2.2 ∧
      (v.1+r₃.1)*(v.2.1+σ r₃.1) = r₃.2*v.2.2) : S.card ≤ 2 := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨v₀,hv₀⟩ := hs
    have first_ne (u w : K × K) (huw : u ≠ w)
        (hu : (v₀.1+u.1)*(v₀.2.1+σ u.1)=u.2*v₀.2.2)
        (hw : (v₀.1+w.1)*(v₀.2.1+σ w.1)=w.2*v₀.2.2) : u.1 ≠ w.1 := by
      intro heq
      have hmul : u.2*v₀.2.2=w.2*v₀.2.2 := by rw [← hu, ← hw, heq]
      exact huw (Prod.ext heq (mul_right_cancel₀ (hscale v₀ hv₀) hmul))
    have h12a : r₁.1 ≠ r₂.1 := first_ne r₁ r₂ h12 (hS v₀ hv₀).1 (hS v₀ hv₀).2.1
    have h13a : r₁.1 ≠ r₃.1 := first_ne r₁ r₃ h13 (hS v₀ hv₀).1 (hS v₀ hv₀).2.2
    have h23a : r₂.1 ≠ r₃.1 := first_ne r₂ r₃ h23 (hS v₀ hv₀).2.1 (hS v₀ hv₀).2.2
    exact split_fibre_at_most_two r₁.1 r₂.1 r₃.1 (σ r₁.1) (σ r₂.1) (σ r₃.1)
      r₁.2 r₂.2 r₃.2 h12a h13a h23a (σ.injective.ne h12a)
      (σ.injective.ne h13a) (σ.injective.ne h23a) hc S hscale hS
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [hzero]

#print axioms E571NormSplitFibre.split_fibre_at_most_two
#print axioms E571NormSplitFibre.split_norm_fibre_at_most_two

end E571NormSplitFibre
