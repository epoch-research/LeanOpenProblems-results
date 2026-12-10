import Submission.MacroBatch

/-! # Discrete quotient form of injectivity on a strided torus grid word -/
namespace E138

open Erdos138.MacroBatch

/-- If the signed grid step (after removal of a whole number of turns) has size
one to two cells, all cells encountered in this short block are distinct. -/
theorem grid_injective {D Q T a d R u : ℕ} (hQ : 2*D+5 ≤ Q) (_hR : 0 < R)
    (hu : ∃ z:ℤ, 1 ≤ (Q:ℝ)*|(u:ℝ)*((T:ℝ)*d/R) - (z:ℝ)| ∧
                  (Q:ℝ)*|(u:ℝ)*((T:ℝ)*d/R) - (z:ℝ)| ≤ 2) :
    Function.Injective (fun j : Fin D => ((Q*T*(a + (j.val*u)*d)) / R) % Q) := by
  obtain ⟨z,hlo,hhi⟩ := hu
  let A := (T:ℝ)*a/R
  let B := (u:ℝ)*((T:ℝ)*d/R)
  have hq : 0 ≤ (Q:ℝ) := by positivity
  have hinj := injective_gridCell (show 2*D ≤ Q by omega) A B z
    (by simpa only [abs_mul,abs_of_nonneg hq] using! hlo)
    (by simpa only [abs_mul,abs_of_nonneg hq] using! hhi)
  have he (j : Fin D) : gridCell Q (A + (j.val : ℝ)*B) =
      Int.ofNat (((Q*T*(a+(j.val*u)*d)) / R) % Q) := by
    dsimp only [gridCell, A, B]
    rw [show (Q:ℝ)*(T*a/R + j.val*(u*((T:ℝ)*d/R))) =
        ((Q*T*(a+j.val*u*d) : ℕ):ℝ) / R by push_cast; ring]
    rw [Int.floor_div_natCast, Int.floor_natCast]
    norm_cast
  intro i j h
  apply hinj
  simpa only [he] using! congrArg Int.ofNat h

end E138
