import Submission.Interfaces

/-!
# Color coding and bounded-fiber thinning

A positional coloring separates different levels simultaneously. Within a level,
keeping one representative of each fiber costs at most its multiplicity. Iterating
this last operation suffices since there are only a fixed number of levels.
-/

namespace E571.LightLayoutAux

open Finset Function

/-- Count the incidences of simple tuples with colorings agreeing with their positions.
Overwriting the colors of a tuple and remembering their old values is lossless. -/
theorem color_code {α W I : Type} [Fintype W] [Fintype I] [Nonempty I] (P : Finset α)
    (p : α → I → W) (hinj : ∀ a ∈ P, Injective (p a)) :
    ∃ (c : W → I) (S : Finset α), S ⊆ P ∧ P.card ≤ (Fintype.card I)^(Fintype.card I) * S.card ∧
      ∀ a ∈ S, ∀ i, c (p a i) = i := by
  classical
  let Y : Finset (W → I) := univ
  let R (a : α) (c : W → I) := ∀ i, c (p a i) = i
  let M := (Fintype.card I)^(Fintype.card I)
  have hY : Y.Nonempty := univ_nonempty
  have above (a) (ha : a ∈ P) : Y.card ≤ M * (Y.bipartiteAbove R a).card := by
    let A := Y.bipartiteAbove R a
    let g (c : W → I) : (I → I) × ↥A := (c ∘ p a,
      ⟨extend (p a) id c, mem_filter.mpr ⟨mem_univ _, (hinj a ha).extend_apply id c⟩⟩)
    have hg : Injective g := by
      intro c d h
      funext w
      by_cases hw : ∃ i, p a i = w
      · obtain ⟨i, rfl⟩ := hw
        exact congrFun (congrArg Prod.fst h) i
      · have he := congrFun (congrArg (fun z : (I → I) × ↥A => z.2.val) h) w
        simpa only [g, extend_apply' _ _ _ hw] using he
    simpa only [Y, M, A, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe] using
      Fintype.card_le_of_injective g hg
  obtain ⟨c, _, hc⟩ := exists_max_image Y (fun c => (P.bipartiteBelow R c).card) hY
  let S := P.bipartiteBelow R c
  refine ⟨c, S, filter_subset .., ?_, fun a ha => (mem_filter.mp ha).2⟩
  apply Nat.le_of_mul_le_mul_right (c := Y.card) _ (card_pos.mpr hY)
  calc
    P.card * Y.card = ∑ _a ∈ P, Y.card := by simp
    _ ≤ ∑ a ∈ P, M * (Y.bipartiteAbove R a).card := sum_le_sum above
    _ = M * ∑ c ∈ Y, (P.bipartiteBelow R c).card := by
      rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ M * ∑ _c ∈ Y, S.card := Nat.mul_le_mul_left _ (sum_le_sum hc)
    _ = M * S.card * Y.card := by rw [sum_const, Nat.nsmul_eq_mul]; ac_rfl

open scoped Classical in
/-- Keep exactly one representative over each value of `f`. -/
theorem thin_one {α β : Type} (S : Finset α) (f : α → β) {B : ℕ}
    (hf : ∀ v, (S.filter (fun a => f a = v)).card ≤ B) :
    ∃ T ⊆ S, S.card ≤ B * T.card ∧ Set.InjOn f T := by
  classical
  have hs : Set.SurjOn f (↑S) (↑(S.image f)) := by rw [coe_image]; exact Set.surjOn_image ..
  obtain ⟨T, hT, hinj, him⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  refine ⟨T, hT, ?_, hinj⟩
  have h := card_le_mul_card_image S B (fun v _ => hf v)
  rwa [← him, card_image_of_injOn hinj] at h

open scoped Classical in
/-- Thin successively for the coordinates in `J`. Previously achieved injectivity
persists under restriction. -/
theorem thin_many {α β I : Type} (S : Finset α) (f : I → α → β) {B : ℕ}
    (hf : ∀ i v, (S.filter (fun a => f i a = v)).card ≤ B) (J : Finset I) :
    ∃ T ⊆ S, S.card ≤ B^J.card * T.card ∧ ∀ i ∈ J, Set.InjOn (f i) T := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨S, Subset.rfl, by simp, by simp⟩
  | insert i J hi ih =>
    obtain ⟨T, hT, hc, hJ⟩ := ih
    obtain ⟨T', hT', hc', hinj⟩ := thin_one T (f i) (B := B) (fun v =>
      (card_le_card (filter_subset_filter _ hT)).trans (hf i v))
    refine ⟨T', hT'.trans hT, ?_, ?_⟩
    · rw [card_insert_of_notMem hi, pow_succ, mul_assoc]
      exact hc.trans (Nat.mul_le_mul_left _ hc')
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hinj
      · exact (hJ j hj).mono hT'

end E571.LightLayoutAux
