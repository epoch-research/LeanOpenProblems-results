import Submission.PerturbationArithmetic
import Submission.PerturbationLimits

/-!
# Small integer normals with no short kernel vectors

The only arithmetic input beyond separation and a positive lower determinant
is the full integer-kernel lifting property of a fixed affine perturbation.
The conclusion uses the exact exponent needed by binary encoding: with
`n + 1` coordinates and radix length `r`, the coefficients are strictly smaller
than `c * 2^(n*r + 1)`.
-/

namespace ErdosFlow

open Matrix
open scoped BigOperators

/-- Generic perturbation theorem.  Full kernel generation is a hypothesis, not
an inference from primitivity of the normal.  No sign hypothesis on the
perturbed normal is needed, since the bound is on its absolute coordinates.

The assumptions `0 < n` and `0 < c` are unnecessary for this stronger interface:
positivity of `c` follows from the displayed determinant ratio. -/
theorem exists_short_kernel_normal {n : ℕ}
    (C F : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (hsep : Separated C) (hcol : ∀ j, ∑ i, C i j = 0)
    (hdet : 0 < ((lowerBlock C).det : ℝ))
    (himage : ∀ t : ℤ, ∀ v : Fin (n + 1) → ℤ,
      (∑ i, normal (perturb C F t) i * v i) = 0 →
        ∃ z : Fin n → ℤ, (perturb C F t).mulVec z = v)
    (c : ℝ) (hc : ((lowerBlock C).det : ℝ) / (2 : ℝ) ^ (n + 1) < c) :
    ∃ (r : ℕ) (a : Fin (n + 1) → ℤ),
      0 < r ∧
      (∀ v : Fin (n + 1) → ℤ, (∑ i, a i * v i) = 0 →
        (∀ i, |v i| < (2 : ℤ) ^ r) → v = 0) ∧
      (∀ i, ((a i).natAbs : ℝ) < c * (2 : ℝ) ^ (n * r + 1)) := by
  have hdetZ : 0 < (lowerBlock C).det := by exact_mod_cast hdet
  obtain ⟨L, _, hLsep⟩ := exists_separating_perturbation_offset C F hsep hdetZ
  obtain ⟨k, hk⟩ := (eventually_normal_perturb_lt C F L hcol hdetZ.le c hc).exists
  refine ⟨k + 1, normal (perturb C F ((2 : ℤ) ^ k + L)), Nat.succ_pos k, ?_, hk⟩
  intro v hv hshort
  obtain ⟨z, hz⟩ := himage ((2 : ℤ) ^ k + L) v hv
  have hz0 : z = 0 := hLsep k z (by
    intro i
    rw [hz]
    exact hshort i)
  rw [← hz, hz0, Matrix.mulVec_zero]

/-- The same conclusion in normalized-ratio form. -/
theorem exists_short_kernel_normal_ratio {n : ℕ}
    (C F : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (hsep : Separated C) (hcol : ∀ j, ∑ i, C i j = 0)
    (hdet : 0 < ((lowerBlock C).det : ℝ))
    (himage : ∀ t : ℤ, ∀ v : Fin (n + 1) → ℤ,
      (∑ i, normal (perturb C F t) i * v i) = 0 →
        ∃ z : Fin n → ℤ, (perturb C F t).mulVec z = v)
    (c : ℝ) (hc : ((lowerBlock C).det : ℝ) / (2 : ℝ) ^ (n + 1) < c) :
    ∃ (r : ℕ) (a : Fin (n + 1) → ℤ),
      0 < r ∧
      (∀ v : Fin (n + 1) → ℤ, (∑ i, a i * v i) = 0 →
        (∀ i, |v i| < (2 : ℤ) ^ r) → v = 0) ∧
      (∀ i, ((a i).natAbs : ℝ) / (2 : ℝ) ^ (n * r + 1) < c) := by
  obtain ⟨r, a, hr, hker, ha⟩ := exists_short_kernel_normal C F hsep hcol hdet himage c hc
  refine ⟨r, a, hr, hker, fun i => ?_⟩
  exact (div_lt_iff₀ (pow_pos (show (0 : ℝ) < 2 by norm_num) _)).mpr (ha i)

end ErdosFlow
