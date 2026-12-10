import Submission.UniformHeight
import Submission.ProductWitness
import Submission.RectangleTensor

/-! # Absolute finite threshold for high accurately gauged paired chords

Combines the actual tensor-product square criterion, external rectangle, height cut, and
marked density descent. Neither a derivation nor an ultrafilter or field-law oracle remains
in the finite statement `finite_threshold`.
-/
open Filter MvPolynomial
open scoped TensorProduct
namespace Erdos104.LiteralHeight
open RectangleTensor ExactCarrier
attribute [local instance] RectangleTensor.germAlgebra
universe u

variable {L E : Type u} [Field L] {I J : Type*} (V : Ultrafilter E)
  (u : E → I) (v : E → J) (a : Fin 5 → I → L) (b : Fin 5 → J → L)

private theorem read_quad (c : Fin 4 → L)
    (h : quad (algebraMap L (recordField V u a) ∘ c) (coord V u a 0) (coord V u a 1) = 0) :
    ∀ᶠ e in (V : Filter E), quad c (a 0 (u e)) (a 1 (u e)) = 0 := by
  let φ := (recordField V u a).val
  have ce (t : L) : algebraMap L (Germ (V : Filter E) L) t = Germ.ofFun (fun _ ↦ t) := by
    change Germ.ofFun (fun _ ↦ t*1) = _
    simp
  have h1 := congrArg φ h
  rw [map_zero,quad,map_add,map_add,map_add,map_mul,map_mul,map_mul,map_mul] at h1
  simp only [Function.comp_apply,AlgHom.commutes,ce] at h1
  exact Germ.coe_eq.mp (show Germ.ofFun (l := (V : Filter E)) _ = Germ.ofFun (0 : E → L) from h1)

variable [IsAlgClosed L] [CharZero L]

/-- The complete product-field result in the direct finite-height interface. -/
theorem carrier : HasLaw L where
  common V u v a b ha hb he hn := by
    let : Algebra.EssFiniteType L (recordField V v b) :=
      IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
    let := ProductLaw.product_domain L (recordField V u a) (recordField V v b)
    let dl (i : Fin 5) : MvPolynomial (Fin 5 ⊕ Fin 5) L := .X (.inl i) - .X (.inr i)
    let H := dl 0 * dl 1
    let vel := dl 2 * dl 1 + dl 0 * dl 3
    have hq := generic_square V u v a b (H*(H-4)) vel (dl 4) (fun i j ↦ by
      have hh := he i j
      dsimp [equation] at hh
      simp [H,vel,dl]
      linear_combination -hh) (by simpa [dl,sub_ne_zero] using hn)
    have hd : generic V u v a b (H*(H-4)) = ProductLaw.Disc (k:=L) (coord V u a 0)
        (coord V u a 1) (coord V v b 0) (coord V v b 1) := by
      simp [generic,records,ProductLaw.Disc,H,dl]
    rw [hd] at hq
    obtain ⟨c,hc,hA,hB⟩ := ProductLaw.witness (k:=L) _ _ _ _
      (coord_transcendental V u a 0 (ha 0 (by simp))) (coord_transcendental V u a 1 (ha 1 (by simp)))
      (coord_transcendental V v b 0 (hb 0 (by simp))) (coord_transcendental V v b 1 (hb 1 (by simp))) hq
    exact ⟨c,hc,(read_quad V u a c hA).and (read_quad V v b c hB)⟩

/-- Uniform over all finite charts and all characteristic-zero fields of a given universe.
The cutoff depends only on the target pair density and the high-chord height ratio (for
any fixed ordered height codomain). -/
theorem finite_threshold {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (d b : ℕ) (hd : 0 < d) : ∃ m : ℕ, 0 < m ∧ ∀ s : UniformHeight.Chart.{u} G,
        UniformHeight.Ready s d b m → UniformHeight.Target s m :=
  UniformHeight.uniform d b hd (fun _ _ _ _ ↦ carrier)

end Erdos104.LiteralHeight
