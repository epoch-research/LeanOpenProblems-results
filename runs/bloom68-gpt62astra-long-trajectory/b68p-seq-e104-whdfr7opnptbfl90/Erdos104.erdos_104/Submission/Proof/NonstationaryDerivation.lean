import Submission.Proof.LocalDerivParameter
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.CharZero.Infinite

/-! # A single rational derivation detecting a finite family of transcendentals

To detect one element, keep it in a transcendence basis and put the *other*
basis elements into the constant field. Over that field use the separable
one-parameter extension theorem. Then avoid all the evaluation kernels at once.
-/

namespace Audit104.Nonstationary
noncomputable section
open IntermediateField Set

variable {K : Type*} [Field K] [CharZero K]

theorem exists_derivation_one {k : Type*} [Field k] [Algebra k K] {x : K} (hx : Transcendental k x) :
    ∃ D : Derivation k K K, D x = 1 := by
  classical
  have hi : AlgebraicIndepOn k id ({x} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨x, by simp⟩ : ({x} : Set K))).mpr hx
  obtain ⟨s,hsub,hs⟩ := exists_isTranscendenceBasis_superset hi
  let b := s \ {x}
  have he : insert x b = s := by dsimp only [b]; rw [insert_sdiff_singleton, insert_eq_of_mem (hsub (mem_singleton x))]
  have hxb : x ∉ b := by simp [b]
  have hb : AlgebraicIndepOn k id (insert x b) := he ▸ hs.1
  let B := adjoin k b
  have htr : Transcendental B x := by
    intro ha
    have h := ((AlgebraicIndepOn.insert_iff hxb).mp hb).2
    rw [Set.image_id] at h
    exact h (IntermediateField.isAlgebraic_adjoin_iff.mp ha)
  have hfull : B⟮x⟯.restrictScalars k = adjoin k (range ((↑) : s → K)) := by
    calc
      _ = adjoin k (b ∪ {x}) := adjoin_adjoin_left k b {x}
      _ = _ := by rw [union_singleton, he, Subtype.range_coe]
  have : Algebra.IsAlgebraic B⟮x⟯ K := by
    change Algebra.IsAlgebraic (B⟮x⟯.restrictScalars k) K
    rw [hfull]; exact hs.isAlgebraic_field
  obtain ⟨d,hd⟩ := (LocalDeriv.eval_bijective_of_isSeparable htr).surjective 1
  exact ⟨d.restrictScalars k, hd⟩

/-- No independence between the *different* elements is required, nor any
prescribed sign for the resulting evaluations. -/
theorem exists_derivation_nonzero {ι : Type*} [Finite ι] (x : ι → K)
    (hx : ∀ i, Transcendental ℚ (x i)) : ∃ D : Derivation ℚ K K, ∀ i, D (x i) ≠ 0 := by
  let ev (i : ι) : Module.Dual K (Derivation ℚ K K) :=
    { toFun := fun d ↦ d (x i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  apply Module.Dual.exists_forall_ne_zero_of_forall_exists ev
  intro i
  obtain ⟨d,hd⟩ := exists_derivation_one (hx i)
  exact ⟨d, hd.trans_ne one_ne_zero⟩

end
end Audit104.Nonstationary
