import Submission.HubBasic

/-! Finite palette averaging for injective ordered paths. -/
namespace Hub.Light
open Finset Function

open scoped Classical in
/-- For any prescribed palette word on `n` positions, a single vertex coloring
retains at least a `1 / |K|^n` fraction, in multiplicative integer form. -/
theorem select_colors {V K : Type} [Fintype V] [Fintype K] [Nonempty K] {n : ℕ}
    (P : Finset (Fin n → V)) (hinj : ∀ p ∈ P, Injective p) (word : Fin n → K) :
    ∃ c : V → K, P.card ≤ (Fintype.card K)^n * (P.filter fun p => ∀ i, c (p i) = word i).card := by
  classical
  let C := (univ : Finset (V → K))
  let r (p : Fin n → V) (c : V → K) := ∀ i, c (p i) = word i
  let B := (Fintype.card K)^n
  -- Overwrite the colors on a path, recording their old values. This encodes
  -- every coloring as a good coloring together with one `n`-tuple of colors.
  have above (p) (hp : p ∈ P) : C.card ≤ (C.bipartiteAbove r p).card * B := by
    let send (c : V → K) := (extend p word c, c ∘ p)
    let target := (C.bipartiteAbove r p) ×ˢ (univ : Finset (Fin n → K))
    have hit : Set.MapsTo send (C : Set _) (target : Set _) := by
      intro c _
      exact mem_product.mpr ⟨(mem_bipartiteAbove r).mpr ⟨mem_univ _, (hinj p hp).extend_apply word c⟩,
        mem_univ _⟩
    have hi : Injective send := by
      intro c d he
      funext v
      by_cases hv : ∃ i, p i = v
      · obtain ⟨i, rfl⟩ := hv
        exact congrFun (congrArg Prod.snd he) i
      · have hh := congrFun (congrArg Prod.fst he) v
        simpa only [send, extend_apply' _ _ _ hv] using hh
    simpa only [target, card_product, card_univ, Fintype.card_pi_const, B] using
      card_le_card_of_injOn send hit hi.injOn
  obtain ⟨c, _, hmax⟩ := C.exists_max_image (fun c => (P.bipartiteBelow r c).card) univ_nonempty
  refine ⟨c, ?_⟩
  change P.card ≤ B * (P.bipartiteBelow r c).card
  apply Nat.le_of_mul_le_mul_right (c := C.card) _ (card_pos.mpr univ_nonempty)
  calc P.card * C.card ≤ ∑ p ∈ P, (C.bipartiteAbove r p).card * B := P.card_nsmul_le_sum _ _ above
    _ = (∑ d ∈ C, (P.bipartiteBelow r d).card) * B := by
      rw [← sum_mul, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r]
    _ ≤ (C.card * (P.bipartiteBelow r c).card) * B :=
      Nat.mul_le_mul_right _ (C.sum_le_card_nsmul _ _ hmax)
    _ = _ := by ring

end Hub.Light
