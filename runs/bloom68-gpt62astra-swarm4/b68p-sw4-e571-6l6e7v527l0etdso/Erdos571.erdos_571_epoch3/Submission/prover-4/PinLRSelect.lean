import Mathlib

/-! Color coding, largest-fiber selection, and conflict thinning for the two-pin route argument. -/

open Finset Function

namespace Erdos571.TwoPin.LightRoutesAux

/-- Some coloring gives all slots their designated colors on at least a `|I|^(-|I|)`
fraction of the tuples. Correct an arbitrary coloring along a tuple; its original values
can be recovered from the corrected coloring and a single `I → I` profile. -/
theorem choose_color {I V : Type*} [Fintype I] [Nonempty I] [Fintype V]
    (P : Finset (I → V)) (hinj : ∀ p ∈ P, Injective p) :
    ∃ (c : V → I) (A : Finset (I → V)), A ⊆ P ∧
      (∀ p ∈ A, ∀ i, c (p i) = i) ∧ P.card ≤ (Fintype.card I ^ Fintype.card I) * A.card := by
  classical
  let colors : Finset (V → I) := univ
  let profiles : Finset (I → I) := univ
  let D := colors ×ˢ P
  let keep (c : V → I) := P.filter fun p => ∀ i, c (p i) = i
  let fix (a : (V → I) × (I → V)) : V → I := extend a.2 id a.1
  obtain ⟨best, hbest⟩ := Finite.exists_max (fun c => (keep c).card)
  have hfiber (c : V → I) : (D.filter fun a => fix a = c).card ≤
      (keep c).card * profiles.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun a : (V → I) × (I → V) => (a.2, a.1 ∘ a.2))
    · rintro ⟨c₀, p⟩ ha
      obtain ⟨hD, he⟩ := mem_filter.mp ha
      have hp := (mem_product.mp hD).2
      refine mem_product.mpr ⟨mem_filter.mpr ⟨hp, ?_⟩, mem_univ _⟩
      intro i
      rw [← he]
      exact (hinj p hp).extend_apply id c₀ i
    · rintro ⟨c₁, p⟩ ha ⟨c₂, q⟩ hb he
      have hpq : p = q := congrArg Prod.fst he
      subst q
      refine Prod.ext (funext fun v => ?_) rfl
      by_cases hv : ∃ i, p i = v
      · obtain ⟨i, rfl⟩ := hv
        exact congrFun (congrArg Prod.snd he) i
      · have he' := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
        simpa only [fix, extend_apply' id _ v hv] using congrFun he' v
  have h := card_le_mul_card_image_of_maps_to (s := D) (t := colors) (f := fix)
    (fun _ _ => mem_univ _) ((keep best).card * profiles.card) (fun c _ =>
      (hfiber c).trans (Nat.mul_le_mul_right _ (hbest c)))
  rw [show D.card = colors.card * P.card from card_product ..,
    Nat.mul_comm _ colors.card] at h
  have hc : 0 < colors.card := card_pos.mpr univ_nonempty
  have h' := Nat.le_of_mul_le_mul_left h hc
  exact ⟨best, keep best, filter_subset .., fun _ hp => (mem_filter.mp hp).2,
    by simpa only [profiles, card_univ, Fintype.card_fun, Nat.mul_comm] using h'⟩

/-- Pigeonhole in multiplicative form, with no rounding loss. -/
theorem choose_fiber {α γ : Type*} [Fintype γ] [Nonempty γ] (A : Finset α) (f : α → γ) :
    ∃ (z : γ) (Q : Finset α), Q ⊆ A ∧ (∀ a ∈ Q, f a = z) ∧ A.card ≤ Fintype.card γ * Q.card := by
  classical
  obtain ⟨z, hz⟩ := Finite.exists_max (fun z => (A.filter fun a => f a = z).card)
  have h := card_le_mul_card_image_of_maps_to (s := A) (t := univ) (f := f)
    (fun _ _ => mem_univ _) _ (fun b _ => hz b)
  exact ⟨z, A.filter fun a => f a = z, filter_subset .., fun _ ha => (mem_filter.mp ha).2,
    by simpa only [card_univ, Nat.mul_comm] using h⟩

open scoped Classical in
/-- A maximum independent subfamily covers the original family by its closed conflict
neighborhoods. This multiplicative version also preserves nonemptiness for small inputs. -/
theorem thin {α : Type*} (A : Finset α) {R : α → α → Prop}
    (hsym : ∀ ⦃a b⦄, R a b → R b a) {k : ℕ} (hdeg : ∀ a ∈ A, (A.filter (R a)).card ≤ k) :
    ∃ U ⊆ A, A.card ≤ U.card * (k+1) ∧ (U : Set α).Pairwise (fun a b => ¬ R a b) := by
  classical
  let good := A.powerset.filter fun (u : Finset α) => (u : Set α).Pairwise (fun a b => ¬ R a b)
  have h₀ : (∅ : Finset α) ∈ good := by simp [good]
  obtain ⟨U, hU, hmax⟩ := good.exists_max_image card ⟨_, h₀⟩
  obtain ⟨hsub, hsep⟩ := mem_filter.mp hU
  have hUA := mem_powerset.mp hsub
  let N (a : α) := insert a (A.filter (R a))
  have cover : A ⊆ U.biUnion N := by
    intro a ha
    by_contra hout
    have hno : ∀ b ∈ U, a ∉ N b := fun b hb hab => hout (mem_biUnion.mpr ⟨b, hb, hab⟩)
    have haU : a ∉ U := fun hb => hno a hb (mem_insert_self ..)
    have hba : ∀ b ∈ U, ¬ R b a := fun b hb h =>
      hno b hb (mem_insert_of_mem (mem_filter.mpr ⟨ha, h⟩))
    have hins : insert a U ∈ good := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha hUA), ?_⟩
      rw [coe_insert, Set.pairwise_insert]
      exact ⟨hsep, fun b hb _ => ⟨fun h => hba b hb (hsym h), hba b hb⟩⟩
    have h := hmax _ hins
    rw [card_insert_of_notMem haU] at h
    omega
  refine ⟨U, hUA, (card_le_card cover).trans ?_, hsep⟩
  exact card_biUnion_le_card_mul U N _ (fun a ha =>
    (card_insert_le ..).trans (Nat.add_le_add_right (hdeg _ (hUA ha)) 1))

end Erdos571.TwoPin.LightRoutesAux
