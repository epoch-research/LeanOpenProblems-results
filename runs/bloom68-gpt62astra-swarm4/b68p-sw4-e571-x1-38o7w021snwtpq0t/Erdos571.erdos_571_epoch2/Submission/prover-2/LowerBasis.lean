import Mathlib

namespace Erdos571.Aux

open Finset Function Matrix
open scoped BigOperators Matrix

/-- A rectangular family of monomials (with repetitions), large enough for interpolation. -/
abbrev Feat (I X : Type*) := I → Option X

def obs {K X : Type*} [One K] (x : X → K) : Option X → K
  | none => 1
  | some t => x t

noncomputable def features {I X K : Type*} [Fintype I] [CommMonoid K]
    (x : X → K) (m : Feat I X) : K := ∏ i, obs x (m i)

lemma exists_sep {X K : Type*} [Fintype X] [Field K] {x y : X → K} (hxy : x ≠ y) :
    ∃ w : Option X → K, (∑ t, obs x t * w t) = 1 ∧ (∑ t, obs y t * w t) = 0 := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, x u ≠ y u := by by_contra! h; exact hxy (funext h)
  let d := x u - y u
  have hd : d ≠ 0 := sub_ne_zero.mpr hu
  use fun o => Option.elim o (-(y u) / d) (fun s => if s = u then 1 / d else 0)
  constructor <;> rw [Fintype.sum_option] <;> simp only [obs, Option.elim_some, Option.elim_none,
    one_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  · field_simp [hd, d]; ring
  · ring

lemma exists_const {X K : Type*} [Fintype X] [Field K] :
    ∃ w : Option X → K, ∀ x : X → K, (∑ t, obs x t * w t) = 1 := by
  classical
  refine ⟨fun t => Option.elim t 1 (fun _ => 0), fun x => ?_⟩
  rw [Fintype.sum_option]
  simp [obs]

variable {I X E K : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] [Fintype X] [Field K]

/-- Interpolation at any separated points, by multiplying separating affine factors. -/
lemma features_unitInterpolation (y : E → X → K) (hy : Injective y) (g : E ↪ I) (e : E) :
    ∃ c : Feat I X → K, ∀ f : E, (∑ m, features (y f) m * c m) = if f = e then 1 else 0 := by
  classical
  have wex (i : I) : ∃ w : Option X → K,
      (∑ t, obs (y e) t * w t) = 1 ∧
      (∀ f ≠ e, g f = i → (∑ t, obs (y f) t * w t) = 0) := by
    by_cases hi : ∃ f ≠ e, g f = i
    · obtain ⟨f, hfe, rfl⟩ := hi
      obtain ⟨w, H₁, H₂⟩ := exists_sep (hy.ne hfe.symm)
      exact ⟨w, H₁, fun f' _ h => g.injective h ▸ H₂⟩
    · obtain ⟨w, hw⟩ := exists_const (X := X) (K := K)
      exact ⟨w, hw _, fun f hf h => (hi ⟨_, hf, h⟩).elim⟩
  choose w hw0 hw1 using wex
  refine ⟨fun m => ∏ i, w i (m i), fun f => ?_⟩
  simp_rw [features, ← Finset.prod_mul_distrib]
  have hr := Fintype.prod_sum (fun (i : I) (j : Option X) => obs (y f) j * w i j)
  rw [← hr]
  split_ifs with h
  · subst f; exact prod_eq_one <| fun i _ => hw0 i
  · exact prod_eq_zero (mem_univ (g f)) (hw1 _ _ h rfl)

noncomputable def eMat (I : Type*) [Fintype I] (y : E → X → K) : Matrix E (Feat I X) K :=
  of (fun e => features (y e))

lemma features_surj (y : E → X → K) (hy : Injective y) (g : E ↪ I) :
    Surjective (eMat I y).mulVecLin := by
  classical
  choose w hw using features_unitInterpolation y hy g
  intro v
  use ∑ e, v e • w e
  funext f
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply]
  have H (e : E) : ((eMat I y) *ᵥ w e) f = if f = e then 1 else 0 := hw _ _
  simp [H]

/-- A surjective rectangular matrix has a family of pivot columns. -/
lemma exists_pivot {M : Type*} [Fintype M] {D : Matrix E M K}
    (hsurj : Surjective D.mulVecLin) : ∃ g : E ↪ M, (D.submatrix id g).det ≠ 0 := by
  classical
  have H := LinearMap.range_eq_top.mpr hsurj
  rw [Matrix.range_mulVecLin] at H
  obtain ⟨κ, f, hf, hs, hi⟩ := exists_linearIndependent' K D.col
  rw [H] at hs
  let := Fintype.ofInjective f hf
  let b := Module.Basis.mk hi hs.ge
  have he : Fintype.card E = Fintype.card κ := by
    simpa [Module.finrank_pi] using Module.finrank_eq_card_basis b
  let e := Fintype.equivOfCardEq he
  let g : E ↪ M := e.toEmbedding.trans ⟨f, hf⟩
  refine ⟨g, ?_⟩
  exact isUnit_iff_ne_zero.mp <| (Matrix.isUnit_iff_isUnit_det _).mp <|
    Matrix.linearIndependent_cols_iff_isUnit.mp (hi.comp e e.injective)

end Erdos571.Aux
