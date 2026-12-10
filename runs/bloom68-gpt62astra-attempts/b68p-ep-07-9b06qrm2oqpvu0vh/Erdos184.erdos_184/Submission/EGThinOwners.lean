import Submission.EGBase

/-! # Capped ownership without list-size uniformity

If a set of hubs violates capacitated Hall, delete it and *every* path touching
it. The deleted paths cost less than one per `K` deleted hubs. Consequently a
nonempty subsystem survives, with **no loss at either end of any survivor**.
-/

namespace EG.Thin
open Finset Function
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

/-- All hubs used by the surviving objects have owners among those objects.
Use `owner` only on `C`; its values elsewhere are arbitrary. -/
theorem capped_owners (P : Finset I) (B : Finset V) (L : I → Finset V) (K : ℕ)
    (hprice : B.card < K*P.card) (hL : ∀ p ∈ P, L p ⊆ B) :
    ∃ Q ⊆ P, ∃ C ⊆ B, ∃ owner : V → I, Q.Nonempty ∧ (∀ p ∈ Q, L p ⊆ C) ∧
      (∀ h ∈ C, owner h ∈ Q ∧ h ∈ L (owner h)) ∧ ∀ p, (C.filter fun h ↦ owner h = p).card ≤ K := by
  classical
  let touch := fun h ↦ P.filter (fun p ↦ h ∈ L p)
  by_cases good : ∀ T ⊆ B, T.card ≤ K*(T.biUnion touch).card
  · have hP : P.Nonempty := by by_contra! he; simp [he] at hprice
    obtain ⟨p₀,hp₀⟩ := hP
    let slots := fun h : ↥B ↦ (touch h.val) ×ˢ range K
    have hall (S : Finset ↥B) : S.card ≤ (S.biUnion slots).card := by
      let T := S.image Subtype.val
      have hT : T ⊆ B := by intro h hh; obtain ⟨b,_,rfl⟩ := mem_image.mp hh; exact b.property
      have he : S.biUnion slots = (T.biUnion touch) ×ˢ range K := by ext ⟨a,k⟩; simp [slots, T]; aesop
      rw [he, card_product, card_range, mul_comm, ← card_image_of_injective S Subtype.val_injective]
      exact good T hT
    obtain ⟨f,hf,hfs⟩ := (all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
    let owner := fun h ↦ if z : h ∈ B then (f ⟨h,z⟩).1 else p₀
    refine ⟨P, Subset.rfl, B, Subset.rfl, owner, ⟨p₀,hp₀⟩, hL, ?_, ?_⟩
    · intro h hh; simpa [owner, hh] using mem_filter.mp (mem_product.mp (hfs ⟨h,hh⟩)).1
    · intro p; rw [← card_range K]; apply card_le_card_of_injOn (fun h ↦ if z : h ∈ B then (f ⟨h,z⟩).2 else 0)
      · intro h hh; obtain ⟨hh,_⟩ := mem_filter.mp hh; simpa [hh] using (mem_product.mp (hfs ⟨h,hh⟩)).2
      · intro a ha b hb heq; obtain ⟨ha,hap⟩ := mem_filter.mp ha; obtain ⟨hb,hbp⟩ := mem_filter.mp hb
        simp only [ha,hb,dif_pos,owner] at heq hap hbp
        exact congrArg Subtype.val (hf (Prod.ext (hap.trans hbp.symm) heq))
  · push Not at good
    obtain ⟨T,hTB,ht⟩ := good
    let R := T.biUnion touch
    have hRP : R ⊆ P := biUnion_subset.mpr (fun _ _ ↦ filter_subset ..)
    have hcT := card_sdiff_add_card_eq_card hTB
    have hcR := card_sdiff_add_card_eq_card hRP
    have hprice' : (B\T).card < K*(P\R).card := by
      change K*R.card < T.card at ht
      rw [← hcR, Nat.mul_add] at hprice; omega
    have hL' (p : I) (hp : p ∈ P\R) : L p ⊆ B\T := by
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      exact fun h hh ↦ mem_sdiff.mpr ⟨hL p hp hh, fun ht ↦ hn (mem_biUnion.mpr ⟨h,ht,mem_filter.mpr ⟨hp,hh⟩⟩)⟩
    obtain ⟨Q,hQ,C,hC,rest⟩ := capped_owners (P\R) (B\T) L K hprice' hL'
    exact ⟨Q,hQ.trans sdiff_subset,C,hC.trans sdiff_subset,rest⟩
termination_by B.card
decreasing_by omega

omit [DecidableEq V] in
/-- Capacity times the size of the owner image bounds the original number of hubs. -/
theorem image_capacity (owner : V → I) (C : Finset V) (K : ℕ)
    (cap : ∀ p, (C.filter fun h ↦ owner h = p).card ≤ K) {T : Finset V} (hT : T ⊆ C) :
    T.card ≤ K*(T.image owner).card := calc
  _ = ∑ p ∈ T.image owner, (T.filter fun h ↦ owner h = p).card :=
    card_eq_sum_card_fiberwise (fun _ hh ↦ mem_image_of_mem owner hh)
  _ ≤ ∑ _ ∈ T.image owner, K := sum_le_sum fun p _ ↦ (card_le_card (filter_subset_filter _ hT)).trans (cap p)
  _ = _ := by simp [mul_comm]

end EG.Thin
