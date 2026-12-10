import Mathlib

namespace Apex571.Thinning
open Finset Function
open scoped Classical

/-- Color coding for a finite family of injectively labelled tuples. There is a single
coloring which realizes the prescribed tuple of colors on at least a `|C|⁻ᵏ` fraction
of the family, where `k = |I|`. -/
theorem color_code {A I W C : Type*} [Fintype I] [Fintype W] [Fintype C] [Nonempty C]
    (P : Finset A) (f : A → I → W) (hf : ∀ a ∈ P, Injective (f a)) (role : I → C) :
    ∃ c : W → C, P.card ≤ Fintype.card C ^ Fintype.card I *
      (P.filter (fun a => ∀ i, c (f a i) = role i)).card := by
  classical
  let U : Finset (W → C) := univ
  let D : Finset (I → C) := univ
  let keep (c : W → C) := P.filter (fun a => ∀ i, c (f a i) = role i)
  let r (a : A) (dc : (I → C) × (W → C)) := ∀ i, dc.2 (f a i) = role i
  have hu : U.Nonempty := univ_nonempty
  obtain ⟨c, _, hmax⟩ := U.exists_max_image (fun c => (keep c).card) hu
  have above : ∀ a ∈ P, U.card ≤ ((D ×ˢ U).bipartiteAbove r a).card := by
    intro a ha
    -- Record the original colors on the tuple, prescribe the role colors there, and
    -- retain the arbitrary coloring on the complement. Together these recover the input.
    apply card_le_card_of_injOn (fun d : W → C => (d ∘ f a, Function.extend (f a) role d))
    · intro d _
      exact (mem_bipartiteAbove r).mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        (hf a ha).extend_apply role d⟩
    · intro d _ e _ he
      funext w
      by_cases hw : ∃ i, f a i = w
      · obtain ⟨i, rfl⟩ := hw
        exact congrFun (congrArg Prod.fst he) i
      · have h : Function.extend (f a) role d w = Function.extend (f a) role e w :=
          congrFun (congrArg Prod.snd he) w
        simpa only [extend_apply' role _ w hw] using h
  have below : ∀ dc ∈ D ×ˢ U, (P.bipartiteBelow r dc).card ≤ (keep c).card :=
    fun dc hdc => hmax dc.2 (mem_product.mp hdc).2
  have h : U.card * P.card ≤ U.card * (D.card * (keep c).card) := calc
    _ = P.card * U.card := Nat.mul_comm ..
    _ ≤ (D ×ˢ U).card * (keep c).card := card_mul_le_card_mul r above below
    _ = _ := by rw [card_product]; ac_rfl
  refine ⟨c, ?_⟩
  simpa [D, keep] using Nat.le_of_mul_le_mul_left h (card_pos.mpr hu)

end Apex571.Thinning
