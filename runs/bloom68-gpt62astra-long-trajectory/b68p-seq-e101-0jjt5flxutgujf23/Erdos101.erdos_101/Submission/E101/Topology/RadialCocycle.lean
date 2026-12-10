import Submission.E101.Topology.RadialTransport
import Submission.E101.Linear.BundleTransport

/-! # Radial fibers for strict Borel matrix cocycles

No topology on the microscopic base, and the laws are pointwise in the
root and seed. Measurability of individual **matrix entries** suffices.
-/
namespace E101.Radial
open Stationary Scenery MeasureTheory
noncomputable section
variable {Ω V : Type*} [MeasurableSpace Ω] [AddAction Site Ω]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A scenery transport on the compactum, not just on its finite stratum. -/
def linearCocycle (T : Site → Ω → V ≃ₗ[ℝ] V)
    (hm : ∀ g v, Measurable fun ω => T g ω v)
    (h0 : ∀ ω v, T 0 ω v = v)
    (ha : ∀ g p ω v, T (g+p) ω v = T g (p +ᵥ ω) (T p ω v)) : Scenery.Cocycle Ω (Fiber V) where
  transport g ω := transport (T g ω)
  meas g x := ((measurable_const.add (hm g x.val).norm).inv.smul (hm g x.val)).subtype_mk
  zero ω x := by
    rw [show T 0 ω = .refl ℝ V from LinearEquiv.ext (h0 ω), transport_refl]
  add g p ω x := by
    rw [show T (g+p) ω = (T p ω).trans (T g (p +ᵥ ω)) from LinearEquiv.ext (ha g p ω), transport_trans]

/-- Finite-rank constructor checking only the scalar coefficients of each column. -/
def matrixCocycle {r : ℕ} (T : Site → Ω → Bundle.Vec r ≃ₗ[ℝ] Bundle.Vec r)
    (hm : ∀ g i j, Measurable fun ω => T g ω (Pi.single j 1) i)
    (h0 : ∀ ω v, T 0 ω v = v)
    (ha : ∀ g p ω v, T (g+p) ω v = T g (p +ᵥ ω) (T p ω v)) : Scenery.Cocycle Ω (Fiber (Bundle.Vec r)) :=
  linearCocycle T (fun g v => measurable_pi_lambda _ fun i => by
    have he (ω : Ω) : T g ω v i = ∑ j, v j * T g ω (Pi.single j 1) i := by
      have h := congrArg (fun c => T g ω c i) ((Pi.basisFun ℝ (Fin r)).sum_repr v)
      simpa [Pi.basisFun_apply, Finset.sum_apply] using h.symm
    simp_rw [he]; exact Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (hm g i j)) h0 ha

/-- In particular the actual rebasing cocycle of a profile frame admits frozen
radial seeds, with no artificial scale or radius cutoff. -/
def _root_.E101.Bundle.ProfileFrame.radialCocycle {r : ℕ} (F : Bundle.ProfileFrame Ω r) :
    Scenery.Cocycle Ω (Fiber (Bundle.Vec r)) :=
  matrixCocycle F.T (fun g i j => F.measurable_T g (Pi.single j 1) i) F.zero F.add

end
end E101.Radial
