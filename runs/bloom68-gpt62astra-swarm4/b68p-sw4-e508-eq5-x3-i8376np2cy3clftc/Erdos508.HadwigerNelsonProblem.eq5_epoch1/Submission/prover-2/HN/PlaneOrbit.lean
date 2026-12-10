import Submission.HN.Orbit
import Submission.HN.ParentsIRS

/-! # The three-sample rotations in number fields inside the actual algebraic plane -/
namespace HNFormal
open HNAudit Set ComplexConjugate
noncomputable section

/-- Complex embedding of a number field inside the specified algebraic plane. -/
def complexEmb (E : IntermediateField ℚ A) : E →+* ℂ :=
  A.val.toRingHom.comp E.val.toRingHom

/-- Actual complex conjugation preserves the relative algebraic closure. -/
def planeConj (b : A) : A :=
  ⟨conj (b:ℂ), (map_mem_algebraicClosure_iff (Complex.conjAe.restrictScalars ℚ).toAlgHom).mpr b.property⟩

/-- The point `i` in the algebraic plane. -/
def planeI : A := ⟨Complex.I, mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (n := 2) (by decide)
    (mem_algebraicClosure_iff.mp (show Complex.I^2 ∈ A by simp)))⟩

/-- It suffices to work one prescribed finite set at a time; no exhaustion and no
measurable choice of number fields is required. -/
theorem finite_field_containing (s : Finset A) :
    ∃ E : IntermediateField ℚ A, FiniteDimensional ℚ E ∧ (s : Set A) ⊆ E := by
  have hA : Algebra.IsAlgebraic ℚ A := algebraicClosure.isAlgebraic ℚ ℂ
  exact ⟨IntermediateField.adjoin ℚ (s : Set A),
    IntermediateField.finiteDimensional_adjoin (fun x _ => (hA.isAlgebraic x).isIntegral),
    IntermediateField.subset_adjoin _ _⟩

/-- A family of norm-one elements that detects whether a rational subspace is stable
under multiplication by a specified nonreal `b`, in any algebraic field embedded in `ℂ`
containing its conjugate. -/
theorem nonreal_rotation_family {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (e : F →+* ℂ) (a b : F) (ha : e a = conj (e b)) (hb : (e b).im ≠ 0) :
    ∃ u : ℕ → F, (∀ n, ‖e (u n)‖ = 1) ∧
      ∀ S : Submodule ℚ F, (range fun n => pull (u n) S).Finite → b ∈ multiplierField S := by
  have hden (n : ℕ) : e (b+n) ≠ 0 := by
    intro h
    apply hb
    simpa using congrArg Complex.im h
  have hcon (n : ℕ) : e (a+n) = conj (e (b+n)) := by simp [ha]
  have hnum (n : ℕ) : e (a+n) ≠ 0 := by
    rw [hcon n]
    exact fun h => hden n ((starRingEnd ℂ).injective (h.trans (map_zero _).symm))
  have hab : a ≠ b := by
    rintro rfl
    exact hb (Complex.conj_eq_iff_im.mp ha.symm)
  refine ⟨fun n => (a+n)/(b+n), fun n => ?_, fun S => multiplier_of_finite_range S a b hab ?_ ?_⟩
  · rw [map_div₀, norm_div, hcon n, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (hden n))]
  · intro n h; exact hnum n (h ▸ e.map_zero)
  · intro n h; exact hden n (h ▸ e.map_zero)

end
end HNFormal
