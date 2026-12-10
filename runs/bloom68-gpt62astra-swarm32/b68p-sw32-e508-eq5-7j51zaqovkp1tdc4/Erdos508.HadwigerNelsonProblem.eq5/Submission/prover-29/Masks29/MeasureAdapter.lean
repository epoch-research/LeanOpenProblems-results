import Submission.Masks29.Category
import Submission.Masks29.Regular

/-! # Assembling the maximal-mask regularization interface -/

open Set Filter MeasureTheory Function

namespace Reg29

/-- Conull sites satisfying all local mask tests are dense, without requiring the set to
be measurable or its complement to be closed. -/
private theorem dense_of_ae {s : Set ℂ} (h : ∀ᵐ x : ℂ, x ∈ s) : Dense s := by
  refine dense_iff_inter_open.mpr fun W hW hnW => ?_
  have hf : ∃ᵐ x : ℂ, x ∈ W := frequently_ae_mem_iff.mpr (hW.measure_ne_zero volume hnW)
  obtain ⟨x,hx,hxs⟩ := (hf.and_eventually h).exists
  exact ⟨x,hx,hxs⟩

/-- Upper semicontinuous representatives of the shell masses can be fed directly into the
regularization theorem. Crucially `hzero` only refers to the *selected* original `c x`, and
sum/half bounds and no open saturation are all tested a.e. No exceptional arcs or regular
representatives of joins need to be coordinated. -/
theorem regular_of_masks {X : Set ℂ} (hX : ∀ᵐ x : ℂ, x ∈ X) (c : ℂ → Fin 5)
    (hc : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y)
    (h : Fin 5 → ℂ → ℝ) (usc : ∀ i, UpperSemicontinuous (h i))
    (hzero : ∀ᵐ x : ℂ, h (c x) x = 0) (hm : ∀ᵐ x : ℂ, 1 ≤ ∑ i, h i x)
    (hh : ∀ i, ∀ᵐ x : ℂ, h i x ≤ 1/2)
    (hn : ∀ (i : Fin 5) (W : Set ℂ), IsOpen W → W.Nonempty →
      ¬ ∀ᵐ x : ℂ, x ∈ W → h i x = 1/2) :
    ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧ Pairwise (Disjoint on O) ∧
      ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1 := by
  let F (i : Fin 5) := closure {x : ℂ | h i x = 0}
  have ha : ∀ᵐ x : ℂ, 1 ≤ ∑ i, h i x ∧ ∀ i, h i x ≤ 1/2 :=
    hm.and (Filter.eventually_all.mpr hh)
  have h2 := category_masks F (fun _ => isClosed_closure) h usc (fun _ => interior_subset)
    (dense_of_ae ha) (by
      intro i W hW hnW hsat
      apply hn i W hW hnW
      filter_upwards [hh i] with x hle hx
      exact le_antisymm hle (hsat x hx))
  exact regular_cover F (fun _ => isClosed_closure) h2 (X := X ∩ {x | h (c x) x = 0})
    (hX.and hzero) c (fun x hx y hy => hc x hx.1 y hy.1) (fun x hx => subset_closure hx.2)

/-- Adapter using a.e. equality of masks with the unregularized shell mass. -/
theorem regular_of_ae_masks {X : Set ℂ} (hX : ∀ᵐ x : ℂ, x ∈ X) (c : ℂ → Fin 5)
    (hc : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y)
    (g h : Fin 5 → ℂ → ℝ) (usc : ∀ i, UpperSemicontinuous (h i))
    (hgh : ∀ i, g i =ᵐ[volume] h i)
    (hzero : ∀ᵐ x : ℂ, g (c x) x = 0) (hm : ∀ᵐ x : ℂ, 1 ≤ ∑ i, g i x)
    (hh : ∀ i, ∀ᵐ x : ℂ, g i x ≤ 1/2)
    (hn : ∀ (i : Fin 5) (W : Set ℂ), IsOpen W → W.Nonempty →
      ¬ ∀ᵐ x : ℂ, x ∈ W → g i x = 1/2) :
    ∃ O : Fin 5 → Set ℂ, (∀ i, IsOpen (O i)) ∧ Dense (⋃ i, O i) ∧ Pairwise (Disjoint on O) ∧
      ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1 := by
  have hall : ∀ᵐ x : ℂ, ∀ i, g i x = h i x := Filter.eventually_all.mpr hgh
  apply regular_of_masks hX c hc h usc
  · filter_upwards [hall, hzero] with x heq hz
    rwa [← heq]
  · filter_upwards [hall, hm] with x heq hm
    simpa [← heq] using hm
  · intro i
    filter_upwards [hall, hh i] with x heq hle
    rwa [← heq]
  · intro i W hW hnW he
    apply hn i W hW hnW
    filter_upwards [hall, he] with x heq hhalf hmem
    rw [heq, hhalf hmem]

end Reg29
#print axioms Reg29.regular_of_ae_masks
