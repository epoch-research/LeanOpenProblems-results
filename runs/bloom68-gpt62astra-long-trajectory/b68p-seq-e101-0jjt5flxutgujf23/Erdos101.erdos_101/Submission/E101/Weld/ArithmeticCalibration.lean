import Submission.E101.Weld.ArithmeticRounding
import Submission.E101.Weld.ArithmeticHeight

/-! # Calibration in the finite set of exceptional and infinite places

The returned finite menu and correction function precede all crops. The
input bound concerns the *intrinsic* log comparison, not the log (or the
height) of the coefficient, nor either absolute wire reading. -/
namespace E101.Weld.Arithmetic
open NumberField Finset
open scoped Classical NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (S : Finset (Prime K))

theorem calibration (M : ℝ) : ∃ menu : Finset K, 0 ∉ menu ∧ ∃ correct : LogSpace S → UnitGroup S,
    ∀ (X Y : LogSpace S) (a : UnitGroup S), ‖logs S (a.val : K) + Y - X‖ ≤ M →
      ((a * correct X / correct Y).val : K) ∈ menu := by
  obtain ⟨r,A,C,hA,_,bound⟩ := round_hom (unitLog S)
  refine ⟨logMenu S (A*M+2*C),fun h => nonzero_of_mem_logMenu S h rfl,fun X => (r X).toMul,?_⟩
  intro X Y a h
  apply mem_logMenu
  exact (bound X Y (Additive.ofMul a)).trans (add_le_add (mul_le_mul_of_nonneg_left h hA) le_rfl)

/-- Log comparisons are invariant under independent wire multipliers.
The two readings are unrestricted elements of the finite real vector space. -/
theorem intrinsic_rescale (a s t : Kˣ) (X Y : LogSpace S) :
    logs S ((a*s/t : Kˣ) : K) + (Y + logs S (t : K)) - (X + logs S (s : K)) = logs S (a:K) + Y - X := by
  have inv : logs S (t⁻¹ : Kˣ).val = -logs S (t : K) := by
    rw [Units.val_inv_eq_inv_val]; funext w; change Real.log (abv S w ((t : K)⁻¹)) = -Real.log (abv S w (t : K)); rw [map_inv₀,Real.log_inv]
  rw [div_eq_mul_inv,Units.val_mul,logs_mul S (a*s).ne_zero (t⁻¹).ne_zero,Units.val_mul,logs_mul S a.ne_zero s.ne_zero,inv]; abel

end
end E101.Weld.Arithmetic
