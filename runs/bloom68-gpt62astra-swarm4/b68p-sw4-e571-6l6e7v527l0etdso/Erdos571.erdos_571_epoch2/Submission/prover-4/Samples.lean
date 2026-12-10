import Submission.Parametric

open MvPolynomial
open scoped BigOperators

namespace Erdos571.Lower

/-- A large finite set of options supplies distinct values for the remaining
variables. -/
theorem specialize_distinct {F S J : Type} [Field F] [Fintype S] [Finite J]
    (P : MvPolynomial (S ⊕ J) F) (hP : P ≠ 0) :
    ∃ n d : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra F K], n < Fintype.card K →
      ∃ c : J → K, ∀ (T : Finset K), d < T.card →
        ∃ x : S ↪ K, (∀ i, x i ∈ T) ∧ aeval (Sum.elim (⇑x) c) P ≠ 0 := by
  classical
  let B (ij : S × S) : MvPolynomial (S ⊕ J) F :=
    if ij.1 = ij.2 then 1 else X (.inl ij.1) - X (.inl ij.2)
  have hB (ij : S × S) : B ij ≠ 0 := by
    by_cases h : ij.1 = ij.2
    · simp [B,h,sub_eq_zero]
    · simp [B,h,sub_eq_zero]
  obtain ⟨n,d,h⟩ := specialize_grid (P * ∏ i, B i) (mul_ne_zero hP (Finset.prod_ne_zero_iff.mpr
    (fun i _ ↦ hB i)))
  refine ⟨n,d,?_⟩
  intro K _ _ _ hn
  obtain ⟨c,hc⟩ := h K hn
  refine ⟨c,?_⟩
  intro T hd
  obtain ⟨x,hx,hP'⟩ := hc (fun _ => T) (fun _ => hd)
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hP'
  refine ⟨⟨x,?_⟩, hx, hP'.1⟩
  intro i j hij
  by_contra hne
  exact hP'.2 (i,j) (Finset.mem_univ _) (by simp [B,hne,hij])

/-- Among sufficiently many different labeled vectors some coordinate must take
many different values. The boolean label encodes the two parts of a graph. -/
theorem wide_coordinate {T I K : Type} [Fintype T] [Fintype I] [Fintype K]
    [DecidableEq K] (v : T ↪ Bool × (I → K)) (d : ℕ)
    (hd : 2 * d ^ Fintype.card I < Fintype.card T) :
    ∃ i : I, d < (Finset.univ.image (fun t ↦ (v t).2 i)).card := by
  classical
  by_contra! h
  let D (i : I) := Finset.univ.image (fun t ↦ (v t).2 i)
  let z (t : T) : Bool × ((i : I) → ↥(D i)) :=
    ((v t).1, fun i ↦ ⟨(v t).2 i, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩)
  have hz : Function.Injective z := by
    intro t u htu
    apply v.injective
    refine Prod.ext ?_ ?_
    · change (z t).1 = (z u).1
      exact congrArg Prod.fst htu
    funext i; exact congrArg (fun p ↦ (p.2 i : K)) htu
  apply hd.not_ge
  calc
    _ ≤ Fintype.card (Bool × ((i : I) → ↥(D i))) := Fintype.card_le_of_injective _ hz
    _ = 2 * ∏ i, (D i).card := by simp
    _ ≤ 2 * ∏ _ : I, d := by gcongr with i; exact h i
    _ = _ := by simp

end Erdos571.Lower
