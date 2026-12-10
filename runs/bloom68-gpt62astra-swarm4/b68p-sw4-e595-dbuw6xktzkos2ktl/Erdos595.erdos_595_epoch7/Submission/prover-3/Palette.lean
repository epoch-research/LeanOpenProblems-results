import FormalConjecturesUtil

/-!
# Closing color matches with palettes

Recording the palettes of all incoming arcs at each index forces two consecutive
arcs to have the same palette. A color shared by those arcs gives the final match.
-/

namespace Erdos595.Mask

/-- A collision between incoming palettes closes two consecutive color matches. -/
theorem close_palettes {I M : Type*} [LinearOrder I]
    (big : ∀ f : I → Set (Set ℕ), ¬ Function.Injective f)
    (R : I → M → M → Prop) (d : I → I → M → M → Set M → ℕ)
    (P : I → I → Set M) (z : M)
    (hit : ∀ i j, i < j → ∃ q ∈ P i j, ∃ U : Set M,
      U.Pairwise (R i) ∧ q ∈ U ∧ z ∈ U ∧ R i q z ∧
      ∀ h, h < i → ∀ p ∈ P h i,
        R h p q ∧ R h p z ∧ d h i p q U = d h i p z U) :
    ∃ h i j : I, h < i ∧ i < j ∧ ∃ (p q z : M) (U V : Set M),
      R h p q ∧ R h p z ∧ R i q z ∧ U.Pairwise (R i) ∧ V.Pairwise (R j) ∧
      q ∈ U ∧ z ∈ U ∧ z ∈ V ∧ d h i p q U = d h i p z U ∧
      d h i p z U = d i j q z V := by
  classical
  choose q hq U hpair hqU hzU hqz hmatch using hit
  -- Color each arc by all terminal colors on its chosen line from earlier indices.
  let C (i j : I) (hij : i < j) : Set ℕ :=
    {n | ∃ h, h < i ∧ ∃ p ∈ P h i, d h i p z (U i j hij) = n}
  let L (j : I) : Set (Set ℕ) := {s | ∃ i, ∃ hij : i < j, C i j hij = s}
  obtain ⟨j, k, hjk, hL⟩ : ∃ j k : I, j < k ∧ L j = L k := by
    obtain ⟨a, b, heq, hab⟩ := Function.not_injective_iff.mp (big L)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, heq⟩
    · exact ⟨b, a, h, heq.symm⟩
  -- The color on j → k is thus also the color on some i → j.
  have hin : C j k hjk ∈ L j := by
    rw [hL]
    exact ⟨j, hjk, rfl⟩
  obtain ⟨i, hij, hC⟩ := hin
  -- Pull the particular color produced by q on the second line back to the first.
  have hn : d i j (q i j hij) z (U j k hjk) ∈ C i j hij := by
    rw [hC]
    exact ⟨i, hij, q i j hij, hq i j hij, rfl⟩
  obtain ⟨h, hhi, p, hp, heq⟩ := hn
  obtain ⟨hpq, hpz, he⟩ := hmatch i j hij h hhi p hp
  exact ⟨h, i, j, hhi, hij, p, q i j hij, z, U i j hij, U j k hjk,
    hpq, hpz, hqz i j hij, hpair i j hij, hpair j k hjk,
    hqU i j hij, hzU i j hij, hzU j k hjk, he, heq⟩

end Erdos595.Mask
