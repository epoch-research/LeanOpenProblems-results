import Mathlib

/-! Algebraic independence on two distinct generic cuts of an affine pencil. -/

open Set IntermediateField

namespace Erdos104.Pencil

variable {k U : Type*} [Field k] [Field U] [Algebra k U]

lemma mem_cl_iff {s : Set U} {z : U} :
    z ∈ (AlgebraicIndependent.matroid k U).closure s ↔ IsAlgebraic (adjoin k s) z := by
  rw [AlgebraicIndependent.matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  rfl

/-- An independent finite tuple birationally (even algebraically) recoverable from as many
new coordinates forces the latter to remain independent. -/
theorem replace_tuple {ι : Type*} [Finite ι] {x y : ι → U} (hx : AlgebraicIndependent k x)
    (h : ∀ i, IsAlgebraic (adjoin k (range y)) (x i)) : AlgebraicIndependent k y := by
  let M := AlgebraicIndependent.matroid k U
  have hu : M.Indep (range x) := AlgebraicIndependent.matroid_indep_iff.mpr hx.to_subtype_range
  have hxy : range x ⊆ M.closure (range y) := by
    rintro _ ⟨i,rfl⟩; exact mem_cl_iff.mpr (h i)
  have hc : ENat.card ι ≤ M.eRk (range y) := calc
    _ ≤ (range x).encard := hx.injective.encard_range
    _ = _ := hu.eRk_eq_encard.symm
    _ ≤ _ := M.eRk_mono hxy
    _ = _ := M.eRk_closure_eq _
  have hle : (range y).encard ≤ ENat.card ι := by
    rw [← image_univ, ← encard_univ]; exact encard_image_le ..
  have hv := (M.indep_iff_eRk_eq_encard_of_finite (finite_range y)).mpr
    ((M.eRk_le_encard _).antisymm (hle.trans hc))
  have hy : ENat.card ι ≤ (range y).encard := hc.trans (M.eRk_le_encard _)
  have hy' : Nat.card ι ≤ (range y).ncard := by
    exact_mod_cast (show (Nat.card ι : ℕ∞) ≤ ((range y).ncard : ℕ∞) by
      simpa only [ENat.card_eq_coe_natCard, Set.coe_ncard_eq_encard] using hy)
  have hz := (Set.rangeFactorization_surjective (f := y)).bijective_of_nat_card_le hy'
  exact .of_subtype_range ((Subtype.val_injective).comp hz.1)
    (AlgebraicIndependent.matroid_indep_iff.mp hv)

lemma replace_tuple_of_mem {ι : Type*} [Finite ι] {x y : ι → U} (hx : AlgebraicIndependent k x)
    (h : ∀ i, x i ∈ adjoin k (range y)) : AlgebraicIndependent k y :=
  replace_tuple hx (fun i ↦ isAlgebraic_algebraMap (A := U) (⟨_, h i⟩ : adjoin k (range y)))

/-- Two independent endpoint bases have no common transcendental scalar in their algebraic closures. -/
theorem algebraic_common_of_sumElim {ι κ : Type*} {x : ι → U} {y : κ → U}
    (h : AlgebraicIndependent k (Sum.elim x y)) {a : U}
    (h1 : IsAlgebraic (adjoin k (range x)) a) (h2 : IsAlgebraic (adjoin k (range y)) a) :
    IsAlgebraic k a := by
  let M := AlgebraicIndependent.matroid k U
  have hI : M.Indep (range x ∪ range y) := AlgebraicIndependent.matroid_indep_iff.mpr <| by
    rw [← Sum.elim_range]; exact h.to_subtype_range
  have he : range x ∩ range y = ∅ := Set.eq_empty_iff_forall_notMem.mpr <| by
    rintro _ ⟨⟨i,rfl⟩,⟨j,hj⟩⟩
    have hc := (h.injective (show Sum.elim x y (.inr j) = Sum.elim x y (.inl i) from hj))
    cases hc
  have ha : a ∈ M.closure (range x ∩ range y) := by
    rw [hI.closure_inter_eq_inter_closure]; exact ⟨mem_cl_iff.mpr h1, mem_cl_iff.mpr h2⟩
  rw [he] at ha
  have hb := (mem_cl_iff (k := k)).mp ha
  rw [adjoin_empty] at hb
  exact hb.restrictScalars k

lemma algebraic_map_of_basis {F : Type*} [Field F] [Algebra k F] {ι : Type*} {x : ι → F}
    (hx : IsTranscendenceBasis k x) (σ : F →ₐ[k] U) (a : F) :
    IsAlgebraic (adjoin k (range (σ ∘ x))) (σ a) := by
  by_contra hn
  have hind := ((hx.1.map' σ.injective).option_iff_transcendental (σ a)).mpr
    (IntermediateField.transcendental_adjoin_iff.mp hn)
  have hind' : AlgebraicIndependent k (σ ∘ (fun o : Option ι ↦ o.elim a x)) := by
    convert! hind using 1
    funext o
    cases o <;> rfl
  have htr := (hx.1.option_iff_transcendental a).mp (hind'.of_comp σ)
  exact htr (hx.isAlgebraic.1 a)

end Erdos104.Pencil
