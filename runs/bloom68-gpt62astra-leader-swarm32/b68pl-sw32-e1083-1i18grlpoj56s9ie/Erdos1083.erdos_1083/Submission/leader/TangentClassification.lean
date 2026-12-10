import Submission.TangentJacobian
import Submission.TangentSlices

/-! # Classification of projected stationary pieces of dimension at least `d` -/

noncomputable section
namespace Erdos1083.TangentClassification

open Set Matrix DifferentialRank TangentJacobian TangentSlices WittPivot
open scoped Matrix

variable {k W E L : Type*} [Field k] [Field W] [Field E] [Field L]
  [Algebra k W] [Algebra k E] [Algebra W L] [Algebra E L] [Algebra k L]
  [IsScalarTower k W L] [IsScalarTower k E L] [CharZero k] [CharZero E]

private theorem pullback {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b W) (v w : b → W) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_transpose_mulVec]

/-- On a stationary component with `j≥d` intrinsic coordinates at the generic point,
if the visible `b−Ua` lies in a field of transcendence degree less than `d`, then:
* the intrinsic dimension is exactly `d`;
* the visible transcendence degree is at least `d−1`;
* the intrinsic generic point satisfies the equations of a constant affine
null `d`-plane; its plane parameters are a transcendence basis over `k`.

`CollisionTest` follows immediately from the no-small-center theorem in the
common mixed field. No choice of a smooth real point of the component is needed. -/
theorem exceptional_plane [IsAlgClosed k] {j d : ℕ} (hd : 2 ≤ d) (hjd : d ≤ j)
    {z : Fin j → W} (hz : IsTranscendenceBasis k z)
    (hm : IsTranscendenceBasis E (algebraMap W L ∘ z))
    (U : Matrix (Fin d) (Fin d) E) (hU : CollisionTest W (U.map (algebraMap E L)))
    (x y : Fin d → W) [Algebra.IsAlgebraic (Algebra.adjoin k (range x ∪ range y)) W]
    (T : IntermediateField E L) (hT : ∀ i, visible (L := L) U x y i ∈ T)
    (hl : Algebra.trdeg E T < d) :
    j = d ∧ ((d-1 : ℕ) : Cardinal) ≤ Algebra.trdeg E T ∧
    ∃ P : Plane k (Fin d), P.Rel x y ∧ IsTranscendenceBasis k (P.p x y) := by
  let M := jac hz x
  let N := jac hz y
  let U' := U.map (algebraMap E L)
  have hc : LinearIndependent L (fromRows (M.map (algebraMap W L)) (N.map (algebraMap W L))).col :=
    joint_cols hz hm x y
  have hr := jac_rank_le_trdeg hm _ T hT
  rw [jac_visible hz] at hr
  change ((projection U' M N).rank : Cardinal) ≤ Algebra.trdeg E T at hr
  have hlt : (projection U' M N).rank < d := by exact_mod_cast hr.trans_lt hl
  have : CharZero W := Algebra.charZero_of_charZero k W
  have he := gram_of_defect hd hjd hU hc hlt
  have heq := (le_of_gram hc he).antisymm hjd
  refine ⟨heq, le_trans (by exact_mod_cast pred_le (by omega : 0 < d) (by omega : d-1 ≤ j) hU hc) hr, ?_⟩
  have hp (D D' : Derivation k W W) : ∑ i, D (x i) * D' (x i) = ∑ i, D (y i) * D' (y i) := by
    change (D ∘ x) ⬝ᵥ (D' ∘ x) = (D ∘ y) ⬝ᵥ (D' ∘ y)
    rw [← jac_mulVec D hz, ← jac_mulVec D' hz, ← jac_mulVec D hz y, ← jac_mulVec D' hz y]
    exact (pullback M _ _).trans (he ▸ (pullback N _ _).symm)
  subst j
  exact exists_plane hz hp

end Erdos1083.TangentClassification
