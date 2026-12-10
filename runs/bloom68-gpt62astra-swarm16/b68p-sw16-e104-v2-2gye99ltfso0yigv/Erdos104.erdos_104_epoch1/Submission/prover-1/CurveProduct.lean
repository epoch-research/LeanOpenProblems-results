import Mathlib

/-! # Placing a product of two function fields

If the tensor product is a domain, a placement in which the two curve parameters have
algebraically independent images embeds the entire tensor product, hence its fraction field.
No separability or finiteness assumption is needed on either algebraic extension.
-/

set_option autoImplicit false

open scoped IntermediateField TensorProduct

namespace Erdos104.CurveProduct

variable {k A B L : Type*} [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B]

/-- The image of a curve field is algebraic over any subalgebra containing its parameter. -/
private theorem isAlgebraic_image {T : Type*} [CommRing T] [Nontrivial T] [Algebra k T]
    {a : A} [Algebra.IsAlgebraic k⟮a⟯ A] (i : A →ₐ[k] T) (P : Subalgebra k T)
    (ha : i a ∈ P) (u : A) : IsAlgebraic P (i u) := by
  let R := Algebra.adjoin k ({a} : Set A)
  have hR : R ≤ P.comap i := Algebra.adjoin_le (Set.singleton_subset_iff.mpr ha)
  let j : R →ₐ[k] P := (i.comp R.val).codRestrict P (fun x ↦ hR x.property)
  have hj : Function.Injective j := fun x y h ↦ Subtype.ext (i.injective (congrArg Subtype.val h))
  have hu : IsAlgebraic R u := IntermediateField.isAlgebraic_adjoin_iff.mp
    (Algebra.IsAlgebraic.isAlgebraic (R := k⟮a⟯) u)
  exact hu.ringHom_of_comp_eq j i hj rfl

/-- An algebraic domain over `k[v]` embeds under any map preserving the independence of `v`. -/
private theorem injective_of_independent_images {ι T : Type*} [CommRing T] [IsDomain T]
    [Algebra k T] [CommRing L] [Algebra k L] (v : ι → T) (φ : T →ₐ[k] L)
    [Algebra.IsAlgebraic (Algebra.adjoin k (Set.range v)) T]
    (hv : AlgebraicIndependent k (φ ∘ v)) : Function.Injective φ := by
  let P := Algebra.adjoin k (Set.range v)
  let _ : Algebra T L := φ.toAlgebra
  change Function.Injective (algebraMap T L)
  apply Algebra.IsAlgebraic.injective_tower_top (R := P) (A := L) T
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  change φ x = φ y at hxy
  apply Subtype.ext
  simp only [P, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hx hy
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply] at hxy
  exact congrArg (MvPolynomial.aeval v) (hv hxy)

open Algebra.TensorProduct

variable [IsDomain (A ⊗[k] B)] {a : A} {b : B}
variable [Algebra.IsAlgebraic k⟮a⟯ A] [Algebra.IsAlgebraic k⟮b⟯ B]

/-- Independent images of the chosen parameters suffice for a faithful placement of a
product of two curve fields. The domain hypothesis is on the tensor *before* placement. -/
theorem productMap_injective [CommRing L] [Algebra k L] (f : A →ₐ[k] L) (g : B →ₐ[k] L)
    (h : AlgebraicIndependent k ![f a, g b]) : Function.Injective (productMap f g) := by
  let v : Fin 2 → A ⊗[k] B := ![a ⊗ₜ[k] 1, 1 ⊗ₜ[k] b]
  let P := Algebra.adjoin k (Set.range v)
  have hl : (includeLeft : A →ₐ[k] A ⊗[k] B) a ∈ P := Algebra.subset_adjoin ⟨0, rfl⟩
  have hr : (includeRight : B →ₐ[k] A ⊗[k] B) b ∈ P := Algebra.subset_adjoin ⟨1, rfl⟩
  have : Algebra.IsAlgebraic P (A ⊗[k] B) := ⟨fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => exact isAlgebraic_zero
    | tmul x y =>
      simpa using (isAlgebraic_image includeLeft P hl x).mul (isAlgebraic_image includeRight P hr y)
    | add x y hx hy => exact hx.add hy⟩
  apply injective_of_independent_images v
  have he : productMap f g ∘ v = ![f a, g b] := by
    funext j; fin_cases j <;> simp [v]
  exact he ▸ h

variable [Field L] [Algebra k L]

/-- The placement induced on the fraction field of the tensor product. -/
noncomputable def lift (f : A →ₐ[k] L) (g : B →ₐ[k] L) (h : AlgebraicIndependent k ![f a, g b]) :
    FractionRing (A ⊗[k] B) →ₐ[k] L :=
  IsFractionRing.liftAlgHom (productMap_injective f g h)

@[simp] theorem lift_algebraMap (f : A →ₐ[k] L) (g : B →ₐ[k] L)
    (h : AlgebraicIndependent k ![f a, g b]) (t : A ⊗[k] B) :
    lift f g h (algebraMap (A ⊗[k] B) (FractionRing (A ⊗[k] B)) t) = productMap f g t :=
  IsFractionRing.lift_algebraMap (productMap_injective f g h) t

@[simp] theorem lift_left (f : A →ₐ[k] L) (g : B →ₐ[k] L)
    (h : AlgebraicIndependent k ![f a, g b]) (x : A) :
    lift f g h (algebraMap (A ⊗[k] B) (FractionRing (A ⊗[k] B)) (x ⊗ₜ[k] 1)) = f x := by simp

@[simp] theorem lift_right (f : A →ₐ[k] L) (g : B →ₐ[k] L)
    (h : AlgebraicIndependent k ![f a, g b]) (y : B) :
    lift f g h (algebraMap (A ⊗[k] B) (FractionRing (A ⊗[k] B)) (1 ⊗ₜ[k] y)) = g y := by simp

end Erdos104.CurveProduct
