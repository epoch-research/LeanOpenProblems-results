import FormalConjecturesUtil

/-!
# Markers for the Erdős 97 construction

The local LYM inequality gives Hall's condition for matching four copies of every
16-set to distinct members of the lower shadow.
-/

namespace Erdos97.Construction

open Finset

/-- Match four copies of each 16-set to distinct 15-sets, marking each matched
set by the element deleted from its partner. -/
theorem marker_exists :
    ∃ F : Finset (Fin 19) → Fin 19,
      (∀ U : Finset (Fin 19), U.card = 15 → F U ∉ U) ∧
      ∀ W : Finset (Fin 19), W.card = 16 →
        ∃ k : Fin 4 → Fin 19, Function.Injective k ∧
          ∀ l, k l ∈ W ∧ F (W.erase (k l)) = k l := by
  let I := {W : Finset (Fin 19) // W.card = 16} × Fin 4
  let N (i : I) := i.1.val.image i.1.val.erase
  have hall (S : Finset I) : S.card ≤ (S.biUnion N).card := by
    let A := S.image fun i => i.1.val
    have hA : (A : Set (Finset (Fin 19))).Sized 16 := by
      intro W hW
      obtain ⟨i, _, rfl⟩ := mem_image.mp hW
      exact i.1.property
    -- Local LYM double-counts deletions: 16 per set, at most 4 per neighbor.
    calc
      S.card ≤ (A ×ˢ (univ : Finset (Fin 4))).card := by
        refine card_le_card_of_injOn (Prod.map Subtype.val id) ?_
          (Subtype.val_injective.prodMap Function.injective_id).injOn
        intro i hi
        exact mem_product.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
      _ = A.card * 4 := by rw [card_product, card_univ, Fintype.card_fin]
      _ ≤ A.shadow.card := by
        have h := card_mul_le_card_shadow_mul hA
        rw [Fintype.card_fin] at h
        omega
      _ = (S.biUnion N).card := by
        simp only [A, shadow, sup_image, sup_eq_biUnion, Function.comp_def, N]
  obtain ⟨m, hm, hmN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have deleted (i : I) : ∃ a ∈ i.1.val, i.1.val.erase a = m i := mem_image.mp (hmN i)
  choose k hk he using deleted
  -- Extend the markers off the matching by choosing any element outside each 15-set.
  have outside (U : Finset (Fin 19)) (hU : U.card = 15) : ∃ a, a ∉ U := by
    have hlt : U.card < (univ : Finset (Fin 19)).card := by
      rw [hU, card_univ, Fintype.card_fin]
      norm_num
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hlt
    exact ⟨a, ha⟩
  choose! g hg using outside
  refine ⟨Function.extend m k g, ?_, ?_⟩
  · intro U hU
    by_cases h : ∃ i, m i = U
    · obtain ⟨i, rfl⟩ := h
      rw [hm.extend_apply, ← he i]
      exact notMem_erase _ _
    · rw [Function.extend_apply' _ _ _ h]
      exact hg U hU
  · intro W hW
    let i (l : Fin 4) : I := (⟨W, hW⟩, l)
    refine ⟨fun l => k (i l), ?_, ?_⟩
    · intro l l' h
      have heq : m (i l) = m (i l') := by
        rw [← he (i l), ← he (i l')]
        exact congrArg W.erase h
      exact congrArg Prod.snd (hm heq)
    · intro l
      refine ⟨hk (i l), ?_⟩
      rw [he (i l), hm.extend_apply]

end Erdos97.Construction
