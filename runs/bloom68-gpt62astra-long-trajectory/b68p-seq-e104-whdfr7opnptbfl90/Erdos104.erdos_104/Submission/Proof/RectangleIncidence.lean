import Submission.Proof.RectangleIncidenceAlgebra
import Submission.Proof.RectangleIncidenceFiber

/-! # Rank four for every generic successful scalar rectangle

The geometric interface is nonexistence of a separated Kähler relation at
one genuine generic corner, in its two-clock algebraic closure. Real finite
pair fibers and a finite existential sign presentation supply everything else.
-/
namespace Audit104.RectangleIncidence
set_option maxHeartbeats 800000
noncomputable section
open IntermediateField Set

private theorem acl_base {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k L] [Algebra K L] [Algebra k K] [IsScalarTower k K L] {s : Set L} {z : L}
    (h : z ∈ acl k s) : z ∈ acl K s := by
  have hle : adjoin k s ≤ (adjoin K s).restrictScalars k := adjoin_le_iff.mpr (subset_adjoin K _)
  exact mem_acl.mpr ((mem_acl.mp h).ringHom_of_comp_eq (IntermediateField.inclusion hle).toRingHom (RingHom.id L)
    (IntermediateField.inclusion hle).injective rfl)

variable {k ι : Type} [Field k] [Algebra k ℝ] [Algebra k ℂ] [IsScalarTower k ℝ ℂ] [Fintype ι]

/-- Pass from a projected real sign presentation to the characteristic-zero
corner data. The complex fiber of the presenting equations may be infinite. -/
theorem Presentation.complex_corner {S : ℝ → ℝ → ℝ → Prop} (P : Presentation k ι S)
    (hf : FinitePairs S) (K : IntermediateField k ℂ) {x y z : ℝ} (hs : S x y z) :
    Corner K (x : ℂ) (y : ℂ) (z : ℂ) := by
  let f := IsScalarTower.toAlgHom k ℝ ℂ
  have up {a b c : ℝ} (h : c ∈ acl k {a,b}) : (c : ℂ) ∈ acl K {(a : ℂ),(b : ℂ)} := by
    apply acl_base (k := k)
    change f c ∈ acl k {f a,f b}
    simpa only [image_insert_eq,image_singleton] using (map_mem_acl_iff f {a,b} c).mpr h
  have h := P.corner hf hs
  exact ⟨up h.out,up h.left,up h.right⟩

/-- Scalar-relation endpoint for §3. `k` contains the actual real coefficients;
`K` may for instance be its relative algebraic closure in `ℂ`. The inputs
are required independent over `k`, *not* over a field containing the lists.
Only the success of the four independently selected readings is required. -/
theorem Presentation.rank_four {S : ℝ → ℝ → ℝ → Prop} (P : Presentation k ι S)
    (hf : FinitePairs S) (K : IntermediateField k ℂ) [Algebra.IsAlgebraic k K]
    {x y : Fin 2 → ℝ} {z : Fin 2 → Fin 2 → ℝ} (hi : AlgebraicIndependent k (inputs x y))
    (hs : ∀ i j, S (x i) (y j) (z i j))
    (hn : ¬ LocalSeparated K (x 0 : ℂ) (y 0 : ℂ) (z 0 0 : ℂ)) :
    AlgebraicIndependent k (outputs z) := by
  let f := IsScalarTower.toAlgHom k ℝ ℂ
  let X (i : Fin 2) : ℂ := x i
  let Y (i : Fin 2) : ℂ := y i
  let Z (i j : Fin 2) : ℂ := z i j
  have ix : inputs X Y = f ∘ inputs x y := by funext i; cases i with
    | inl j => fin_cases j <;> rfl
    | inr j => fin_cases j <;> rfl
  have ic : AlgebraicIndependent k (inputs X Y) := ix ▸ hi.map' (f := f) f.injective
  have hiK : AlgebraicIndependent K (inputs X Y) := ic.extendScalars K
  have h : AlgebraicIndependent K (outputs Z) := RectangleIncidence.rank_four (x := X) (y := Y) (z := Z) hiK
    (fun i j ↦ P.complex_corner hf K (hs i j)) hn
  have iz : outputs Z = f ∘ outputs z := by funext i; cases i <;> rfl
  rw [iz] at h
  exact AlgebraicIndependent.of_comp f (h.restrictScalars (algebraMap k K).injective)

end
end Audit104.RectangleIncidence
