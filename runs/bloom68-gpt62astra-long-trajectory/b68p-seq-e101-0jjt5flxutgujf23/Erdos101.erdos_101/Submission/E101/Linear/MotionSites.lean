import Submission.E101.Linear.MotionBasic
import Submission.E101.Field.CriticalSites

/-! # Sparse Jacobian rows for arbitrary parent wire sets -/

namespace E101.Motion

open Matrix Finset

noncomputable section

variable {σ ι : Type*}

/-- Omit one role, using the actual signed triple weights in the lab columns
`(offset, velocity)`. The parent can have infinitely many wires. -/
def siteRow (label : Fin 4 → ι) (v : Fin 4 → ℝ) (t : ℝ) (o : Fin 4) : Sparse (ι × Fin 2) :=
  ∑ j, Gram.tripleWeights v o j • (coord (label j, 0) + t • coord (label j, 1))

theorem pairing_siteRow (w : ι × Fin 2 → ℝ) (label : Fin 4 → ι) (v : Fin 4 → ℝ) (t : ℝ)
    (o : Fin 4) : pairing w (siteRow label v t o) =
    (Gram.tripleWeights v *ᵥ fun j => w (label j,0) + t * w (label j,1)) o := by
  simp [siteRow, mulVec, dotProduct, mul_add]

/-- Four scalar tests per marked site in a common lab, including for infinite tables. -/
def siteRows (L : σ → Fin 4 ↪ ι) (v : ι → ℝ) (t : σ → ℝ) : System (σ × Fin 4) (ι × Fin 2) :=
  fun so => siteRow (L so.1) (v ∘ L so.1) (t so.1) so.2

/-- With distinct base velocities the sparse equations are *exactly* the full
compatibility predicate used by the critical-reading and period API. -/
theorem mem_full_siteRows_iff (L : σ → Fin 4 ↪ ι) (v : ι → ℝ) (t : σ → ℝ)
    (hv : ∀ s, v (L s 0) ≠ v (L s 1)) (w : ι × Fin 2 → ℝ) :
    w ∈ full (siteRows L v t) ↔ Critical.ProfileCompatible L v t w := by
  rw [mem_full_iff]
  constructor
  · intro h s
    apply (Gram.tripleWeights_kernel_iff _ _ (hv s)).mp
    funext o; exact (pairing_siteRow ..).symm.trans (h (s,o))
  · rintro h ⟨s,o⟩
    exact (pairing_siteRow ..).trans (congrFun ((Gram.tripleWeights_kernel_iff _ _ (hv s)).mpr (h s)) o)

/-- No nondegeneracy condition is needed to identify the action of the two
Jacobians in a finite wire lab, including on profiles that do not solve it. -/
theorem pairing_siteRows_eq_mulVec [Fintype ι] (L : σ → Fin 4 ↪ ι) (v : ι → ℝ) (t : σ → ℝ)
    (w : ι × Fin 2 → ℝ) (s : σ) (o : Fin 4) :
    pairing w (siteRows L v t (s,o)) = (Gram.fourJacobian L v t *ᵥ w) (s,o) :=
  (pairing_siteRow ..).trans (Gram.fourJacobian_mulVec ..).symm

end

end E101.Motion
