import Submission.Proof.SpanWallSpace
import Mathlib.RingTheory.Polynomial.DegreeLT
/-! # Basis times powers of the given rational-function clock -/

namespace Audit104.SpanWall
noncomputable section
open Audit104.Height LocalDeriv Module Polynomial IntermediateField
open scoped Classical
variable {k K F : Type*} [Field k] [Field F] [Algebra k F]

private theorem pow_li [Field K] [Algebra k K] {t : K} (ht : Transcendental k t) (n : ℕ) :
    LinearIndependent k (fun j : Fin n ↦ t ^ j.val) := by
  let f := (aeval t : k[X] →ₐ[k] K).toLinearMap.comp (degreeLT k n).subtype
  have hf : Function.Injective f := (transcendental_iff_injective.mp ht).comp Subtype.val_injective
  have h := (degreeLT.basis k n).linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
  simpa [Function.comp_def, f, degreeLT.basis_val] using h

private theorem tower_li [Field K] [Algebra k K] [Algebra K F] [IsScalarTower k K F]
    {I J : Type*} [Fintype I] [Fintype J] {u : I → F} {v : J → K}
    (hu : LinearIndependent K u) (hv : LinearIndependent k v) :
    LinearIndependent k (fun ij : I × J ↦ v ij.2 • u ij.1) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc ij
  rw [Fintype.sum_prod_type] at hc
  simp_rw [← smul_assoc, ← Finset.sum_smul] at hc
  exact Fintype.linearIndependent_iff.mp hv _ (Fintype.linearIndependent_iff.mp hu _ hc ij.1) ij.2

variable (k F) [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F]

/-- The height uses the same (unnormalized) degree as the dimension of the given extension. -/
theorem height_clock : height k (clock k F) = finrank (RatFunc k) F := by
  rw [height_eq_finrank k (clock_transcendental k F)]
  let f := IsScalarTower.toAlgHom k (RatFunc k) F
  have he : k⟮clock k F⟯ = f.fieldRange := by
    rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [he]
  exact (Algebra.finrank_eq_of_equiv_equiv f.equivFieldRange.toRingEquiv (RingEquiv.refl F) rfl).symm

variable {k F} {ι : Type*} [Fintype ι]

/-- An automatic common pole divisor for any finite basis list. A supplied smaller
`A` can be used in every interpolation theorem. -/
def basisDiv (b : Basis ι (RatFunc k) F) : Div k F := Finset.univ.sup (fun i ↦ poleDiv k (b i))

theorem mem_L_basisDiv (b : Basis ι (RatFunc k) F) (i : ι) : b i ∈ L (basisDiv b) :=
  (show poleDiv k (b i) ≤ basisDiv b from Finset.le_sup (f := fun i ↦ poleDiv k (b i))
    (Finset.mem_univ i))

/-- Coefficient pole divisor when allowing clock powers through `l`. -/
def coeffDiv (A : Div k F) (l : ℕ) : Div k F := A + l • poleDiv k (clock k F)

@[simp] theorem degree_coeffDiv (A : Div k F) (l : ℕ) :
    (coeffDiv A l).degree = A.degree + l * finrank (RatFunc k) F := by
  simp [coeffDiv, map_nsmul, height_clock]

/-- The actual `bᵢ Tʲ` are linearly independent over `k` *in* the pole-bounded space. -/
theorem finrank_L_coeffDiv_ge (b : Basis ι (RatFunc k) F) {A : Div k F}
    (hb : ∀ i, b i ∈ L A) (l : ℕ) :
    finrank (RatFunc k) F * (l + 1) ≤ finrank k (L (coeffDiv A l)) := by
  let v (ij : ι × Fin (l+1)) := (RatFunc.X (K := k) ^ ij.2.val) • b ij.1
  have hv (ij) : v ij ∈ L (coeffDiv A l) := by
    intro P
    have he : v ij = clock k F ^ ij.2.val * b ij.1 := by simp [v, Algebra.smul_def, clock]
    rw [he]
    apply (pole_mul_le P _ _).trans
    rw [pole_pow]
    change _ ≤ A P + l * P.pole (clock k F)
    have hj : ij.2.val ≤ l := Nat.le_of_lt_succ ij.2.isLt
    exact (add_le_add (Nat.mul_le_mul_right _ hj) (hb ij.1 P)).trans_eq (add_comm ..)
  let w (ij) : L (coeffDiv A l) := ⟨v ij, hv ij⟩
  have hvli := tower_li b.linearIndependent (pow_li (k := k) RatFunc.transcendental_X (l+1))
  have hli : LinearIndependent k w := LinearIndependent.of_comp (L (coeffDiv A l)).subtype hvli
  simpa only [Fintype.card_prod, Fintype.card_fin, finrank_eq_card_basis b] using
    hli.fintype_card_le_finrank

end
end Audit104.SpanWall
