import Submission.E101.Field.CriticalPeriod
import Submission.E101.Linear.GramSites

/-!
# Critical readings of time/offset incidence profiles

Slots `0,1` are the offset and velocity. At a site `yₛ = hᵢ + vᵢ tₛ`,
differentiating gives `D hᵢ + tₛ D vᵢ = D yₛ - vᵢ D tₛ`. The right-hand side
is affine in the four velocities, *with the same coefficients at this site*.
Neither observed times nor heights are treated as rational constants. On
finite wire tables this is the kernel tested by `E101.Gram.fourJacobian`.
-/

namespace E101.Critical

open MvPolynomial

noncomputable section

variable {ι σ : Type*}

/-- Lab tuple in the column order of `Gram.fourJacobian`. -/
def labCoords (h v : ι → ℝ) (ij : ι × Fin 2) : ℝ := ![h ij.1, v ij.1] ij.2

/-- All extendible profiles of this parent (arbitrarily many wires and sites).
The two site coefficients need not be stationary or chosen canonically. -/
def ProfileCompatible (L : σ → Fin 4 ↪ ι) (v : ι → ℝ) (t : σ → ℝ)
    (w : ι × Fin 2 → ℝ) : Prop := ∀ s, ∃ b a : ℝ, ∀ j,
  w (L s j,0) + t s * w (L s j,1) = b + a * v (L s j)

variable (L : σ → Fin 4 ↪ ι) (h v : ι → ℝ) (t y : σ → ℝ)
variable (hinc : ∀ s j, y s = h (L s j) + v (L s j) * t s)
include hinc

/-- A single derivation gives one simultaneous motion on the entire lab. -/
theorem derivation_profileCompatible (D : Derivation ℚ ℝ ℝ) :
    ProfileCompatible L v t (D ∘ labCoords h v) := by
  intro s
  refine ⟨D (y s), -D (t s), fun j => ?_⟩
  have he := congrArg D (hinc s j)
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at he
  change D (h (L s j)) + t s * D (v (L s j)) = D (y s) + -D (t s) * v (L s j)
  rw [he]
  ring

/-- A regular reading in the lab slots, stationary on all extendible motions. -/
theorem isAlgebraic_of_profile_critical (p q : MvPolynomial (ι × Fin 2) ℚ)
    (hq : aeval (labCoords h v) q ≠ 0)
    (hs : ∀ w, ProfileCompatible L v t w → quotientRow (labCoords h v) w p q = 0) :
    IsAlgebraic ℚ (aeval (labCoords h v) p / aeval (labCoords h v) q) := by
  apply (isAlgebraic_iff_forall_derivation_eq_zero _).mpr
  intro D
  rw [derivation_quotient D _ _ _ hq]
  exact hs _ (derivation_profileCompatible L h v t y hinc D)

/-- Finite-wire interface using the *actual* labelled time/offset Jacobian.
Only the two base velocities at each site must be distinct for the Gram
kernel/interpolation equivalence. There is no rank or density assumption. -/
theorem isAlgebraic_of_fourJacobian_critical [Fintype ι] (hv : ∀ s, v (L s 0) ≠ v (L s 1))
    (p q : MvPolynomial (ι × Fin 2) ℚ) (hq : aeval (labCoords h v) q ≠ 0)
    (hs : ∀ w ∈ LinearMap.ker (Gram.fourJacobian L v t).mulVecLin,
      quotientRow (labCoords h v) w p q = 0) :
    IsAlgebraic ℚ (aeval (labCoords h v) p / aeval (labCoords h v) q) :=
  isAlgebraic_of_profile_critical L h v t y hinc p q hq fun w hw =>
    hs w ((Gram.mem_ker_fourJacobian_iff L v t w hv).mpr hw)

/-- The model-audit closed-product step: the walk is finite, the parent need
not be. Its wire potential may depend on the tested parent motion. -/
theorem isAlgebraic_period_of_profile_potential {n : ℕ} (c : ComparisonCycle ι n)
    (hr : c.Regular v) (hs : ∀ w, ProfileCompatible L v t w →
      c.HasWirePotential v (fun i => w (i,1))) : IsAlgebraic ℚ (c.period v) :=
  c.isAlgebraic_period_of_derivation_potential hr fun D =>
    hs _ (derivation_profileCompatible L h v t y hinc D)

end

end E101.Critical
