import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integral coordinates for the column lattice

Use Smith normal form to put coordinate-wise divisibility conditions on the
lattice. We will later use the corresponding divisors in a mixed radix system.
-/

open Matrix Module Submodule

namespace Erdos1

variable {I : Type} [Fintype I]

/-- In a suitable integral basis the column lattice is diagonal. The absolute
product of the diagonal coefficients is the absolute determinant. -/
lemma coordinates [DecidableEq I] (A : Matrix I I ℤ) (hA : A.det ≠ 0) :
    ∃ (U : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (a : I → ℤ), (∀ i, a i ≠ 0) ∧
      (∏ i, |a i|) = |A.det| ∧ ∀ y, ∃ x, A *ᵥ x = U (a * y) := by
  let f := Matrix.toLin' A
  have hf : Function.Injective f := mulVec_injective_of_det_ne_zero hA
  let L := LinearMap.range f
  have h : finrank ℤ L = finrank ℤ (I → ℤ) := LinearMap.finrank_range_of_inj hf
  let b := Pi.basisFun ℤ I
  let B := smithNormalFormTopBasis b h
  let a := smithNormalFormCoeffs b h
  refine ⟨B.equivFun.symm, a, smithNormalFormCoeffs_ne_zero b h, ?_, ?_⟩
  · have e : A.det.natAbs = Nat.card ((I → ℤ) ⧸ L) := by
      rw [← LinearMap.det_toLin']
      exact L.natAbs_det_equiv (LinearEquiv.ofInjective f hf)
    rw [Nat.card_congr (quotientEquivPiZMod L b h).toEquiv, Nat.card_pi] at e
    simp only [Nat.card_zmod] at e
    have e' := congrArg (Nat.cast : ℕ → ℤ) e
    rw [Nat.cast_prod] at e'
    simp only [Int.natCast_natAbs] at e'
    exact e'.symm
  · intro y
    suffices B.equivFun.symm (a * y) ∈ L by
      exact LinearMap.mem_range.mp this
    rw [Basis.equivFun_symm_apply]
    apply L.sum_mem
    intro i _
    rw [Pi.mul_apply, mul_comm, mul_smul]
    apply L.smul_mem
    have he : (smithNormalFormBotBasis b h i : I → ℤ) = a i • B i :=
      smithNormalFormBotBasis_def b h i
    rw [← he]
    exact (smithNormalFormBotBasis b h i).property

/-- A convenient (deliberately crude) bound on a linear map in sup norm. -/
def mass (M : Matrix I I ℤ) : ℤ := ∑ i, ∑ j, |M i j|

lemma mass_nonneg (M : Matrix I I ℤ) : 0 ≤ mass M := by
  unfold mass
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma mulVec_bound (M : Matrix I I ℤ) {x : I → ℤ} {k : ℤ} (hk : 0 ≤ k)
    (hx : ∀ i, |x i| ≤ k) (i : I) : |(M *ᵥ x) i| ≤ mass M * k := by
  calc
    _ ≤ ∑ j, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M i j| * k := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ ≤ mass M * k := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hk
      exact Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma dot_bound {w x : I → ℤ} {k : ℤ} (hw : ∀ i, |w i| ≤ 1)
    (hx : ∀ i, |x i| ≤ k) : |w ⬝ᵥ x| ≤ Fintype.card I * k := by
  calc
    _ ≤ ∑ i, |w i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : I, k := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw i)).trans (hx i)
    _ = _ := by simp

end Erdos1
