import Submission.Proof.MatchedSliceConstants
import Submission.Proof.NonstationaryReflect

/-! Adapter for the actual Cartesian jet of `Nonstationary.RealJet`. In the
real-derived case the minus-slot velocity is the conjugate plus velocity;
an unrestricted complex ℚ-derivation need not commute with conjugation. -/
namespace Audit104.MatchedSlice
noncomputable section
open Nonstationary
open scoped ComplexConjugate Audit104.MatchedSlice

theorem exists_complex_velocity (D : Derivation ℚ ℝ ℝ) :
    ∃ δ : Derivation ℚ ℂ ℂ, ∀ z, δ z = complexVelocity D z := by
  obtain ⟨δ,h⟩ := JetDeform.extend_field (L := ℂ) D
  have hI : δ Complex.I = 0 := JetDeform.kills_algebraic_constants Gaussian δ
    (⟨Complex.I,IntermediateField.mem_adjoin_simple_self _ _⟩ : Gaussian)
  refine ⟨δ,fun z ↦ ?_⟩
  have hh (t : ℝ) : δ (t : ℂ) = (D t : ℂ) := h t
  calc δ z = δ ((z.re : ℂ) + (z.im : ℂ)*Complex.I) := congrArg δ (Complex.re_add_im z).symm
       _ = ((D z.re : ℝ) : ℂ) + ((D z.im : ℝ) : ℂ)*Complex.I := by
           rw [map_add,δ.leibniz,hI,smul_zero,zero_add,smul_eq_mul,mul_comm Complex.I,hh,hh]
       _ = complexVelocity D z := Complex.re_add_im (complexVelocity D z)

theorem complexVelocity_conj (D : Derivation ℚ ℝ ℝ) (z : ℂ) :
    complexVelocity D (conj z) = conj (complexVelocity D z) := by
  apply Complex.ext <;> simp [complexVelocity]

end
end Audit104.MatchedSlice
