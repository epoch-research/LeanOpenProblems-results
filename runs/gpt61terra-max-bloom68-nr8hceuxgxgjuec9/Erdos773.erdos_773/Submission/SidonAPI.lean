import Submission.Alteration
import Mathlib

/-!
# Reusable interfaces to finite Sidon maxima and random alteration

These are convenience lemmas, not a proof of the Erdős 773 conjecture.
-/

namespace Erdos773API

section Max
variable {α : Type*} [AddCommMonoid α] [DecidableEq α]

/-- A concrete Sidon subset gives a lower bound on the extremal cardinal. -/
theorem card_le_maxSidonSubsetCard {A B : Finset α} (hBA : B ⊆ A)
    (hB : IsSidon (B : Set α)) : B.card ≤ Finset.maxSidonSubsetCard A := by
  unfold Finset.maxSidonSubsetCard
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBA, hB⟩

/-- The supremum is attained, since the empty set is a Sidon subset. -/
theorem exists_maxSidonSubsetCard (A : Finset α) :
    ∃ B : Finset α, B ⊆ A ∧ IsSidon (B : Set α) ∧
      B.card = Finset.maxSidonSubsetCard A := by
  classical
  let P := A.powerset.filter fun B : Finset α => IsSidon (B : Set α)
  have he : (∅ : Finset α) ∈ P := by simp [P, IsSidon]
  obtain ⟨B, hBP, hmax⟩ := Finset.exists_mem_eq_sup P ⟨∅, he⟩ Finset.card
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hBP).1
  have hsid := (Finset.mem_filter.mp hBP).2
  refine ⟨B, hsub, hsid, ?_⟩
  exact hmax.symm

theorem maxSidonSubsetCard_mono {A B : Finset α} (hAB : A ⊆ B) :
    Finset.maxSidonSubsetCard A ≤ Finset.maxSidonSubsetCard B := by
  obtain ⟨C, hCA, hsid, hmax⟩ := exists_maxSidonSubsetCard A
  rw [← hmax]
  exact card_le_maxSidonSubsetCard (hCA.trans hAB) hsid

theorem maxSidonSubsetCard_le_card (A : Finset α) :
    Finset.maxSidonSubsetCard A ≤ A.card := by
  obtain ⟨B, hBA, _, hmax⟩ := exists_maxSidonSubsetCard A
  rw [← hmax]
  exact Finset.card_le_card hBA

end Max

section Alteration

variable {α : Type*} [Fintype α] [DecidableEq α]
open Erdos773Alteration

/-- Generic Sidon extraction from the exact mixed-uniform collision counts.
    The sampling probability is `1/D`, and both 3- and 4-collisions are counted. -/
theorem maxSidonSubsetCard_ge_alteration (S : Finset ℕ) (v : α → ℕ)
    (hv : Function.Injective v) (hS : ∀ a, v a ∈ S)
    (D : ℕ) (hD : 0 < D) :
    (Fintype.card α : ℚ) / D - (collision3 v).card * (1 / (D : ℚ)) ^ 3 -
      (collision4 v).card * (1 / (D : ℚ)) ^ 4 ≤
        (Finset.maxSidonSubsetCard S : ℚ) := by
  obtain ⟨I, h3, h4, hscore⟩ := alteration_three_four D hD (collision3 v) (collision4 v)
    (collision3_uniform v) (collision4_uniform v)
  have hsid := avoiding_collisions_sidon v I h3 h4
  have hsub : I.image v ⊆ S := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact hS a
  have hmax := card_le_maxSidonSubsetCard hsub hsid
  have hcard : (I.image v).card = I.card := Finset.card_image_of_injective I hv
  rw [hcard] at hmax
  exact hscore.trans (by exact_mod_cast hmax)

end Alteration

section WeakBridge

open Filter Erdos773Alteration Erdos773Diagonal

/-- A concrete four-distinct-free subset lower-bounds the weak extremal cardinal. -/
theorem card_le_maxFourDistinctFreeCard {A B : Finset ℕ} (hBA : B ⊆ A)
    (hB : FourDistinctFree (B : Set ℕ)) : B.card ≤ maxFourDistinctFreeCard A := by
  classical
  unfold maxFourDistinctFreeCard
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBA, hB⟩

/-- A precise remaining subproblem implying the full Erdős-773 assertion.
    Only four-distinct collision supports need be excluded. The large-independent-set
    hypothesis is the unsolved arithmetic input; it is not proved in this file. -/
theorem erdos773_of_large_four_free
    (hweak : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      ∃ I : Finset (Fin N),
        (∀ e ∈ collision4 (squareVal N), ¬ e ⊆ I) ∧
        (N : ℝ) ^ (1 - δ) ≤ I.card) :
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
  apply Erdos773Diagonal.erdos773_iff_fourDistinctFree.mpr
  intro δ hδ
  filter_upwards [hweak δ hδ] with N hN
  obtain ⟨I, hI, hcard⟩ := hN
  let U : Finset ℕ := I.image (squareVal N)
  have hfree : FourDistinctFree (U : Set ℕ) :=
    avoiding_collision4_fourDistinctFree (squareVal N) I hI
  have hsub : U ⊆ Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact squareVal_mem N i
  have hUcard : U.card = I.card := Finset.card_image_of_injective I (squareVal_injective N)
  have hmax := card_le_maxFourDistinctFreeCard hsub hfree
  rw [hUcard] at hmax
  exact hcard.trans (by exact_mod_cast hmax)

/-- The full target is equivalent to near-linear independent sets of the four-collision
    hypergraph on `Fin N`. This also gives a sound route for a disproof via `.mp`/`.mpr`,
    provided the corresponding arithmetic statement is established independently. -/
theorem erdos773_iff_large_four_free :
    (∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ)) ↔
    (∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      ∃ I : Finset (Fin N),
        (∀ e ∈ collision4 (squareVal N), ¬ e ⊆ I) ∧
        (N : ℝ) ^ (1 - δ) ≤ I.card) := by
  constructor
  · intro h δ hδ
    filter_upwards [h δ hδ] with N hN
    let S := Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)
    obtain ⟨A, hAS, hAsid, hmax⟩ := exists_maxSidonSubsetCard S
    let I : Finset (Fin N) := Finset.univ.filter fun i => squareVal N i ∈ A
    have himage : I.image (squareVal N) = A := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hi).2
      · intro hx
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (hAS hx)
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        let i : Fin N := ⟨n - 1, by omega⟩
        have hi : squareVal N i = n ^ 2 := by
          dsimp [squareVal, i]
          congr 1
          omega
        apply Finset.mem_image.mpr
        refine ⟨i, ?_, hi⟩
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, hi.symm ▸ hx⟩
    have hcard : I.card = A.card := by
      have hc := Finset.card_image_of_injective I (squareVal_injective N)
      rw [himage] at hc
      exact hc.symm
    have hIsid : IsSidon ((I.image (squareVal N) : Finset ℕ) : Set ℕ) := by
      rw [himage]
      exact hAsid
    have hI4 := (sidon_avoids_collisions (squareVal N) (squareVal_injective N) I hIsid).2
    refine ⟨I, hI4, ?_⟩
    rw [hcard, hmax]
    exact hN
  · exact erdos773_of_large_four_free

end WeakBridge

end Erdos773API
