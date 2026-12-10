import Submission.E101.Stationary.SceneryWindow
import Submission.E101.Stationary.StableMap

/-! # Strict microscopic transport of one frozen seed -/
namespace E101.Stationary.Scenery
open MeasureTheory Filter TopologicalSpace Function
noncomputable section
variable {X K : Type*} [MeasurableSpace X] [AddAction Site X] [TopologicalSpace K]

/-- The identities are pointwise, not identities of versions modulo a
scale- or seed-dependent null set. No topology on the microscopic base. -/
structure Cocycle (X K : Type*) [MeasurableSpace X] [AddAction Site X] [TopologicalSpace K] [MeasurableSpace K] where
  transport : Site → X → C(K,K)
  meas : ∀ g c, Measurable fun x => transport g x c
  zero : ∀ x c, transport 0 x c = c
  add : ∀ g p x c, transport (g+p) x c = transport g (p +ᵥ x) (transport p x c)

variable [MeasurableSpace K] (T : Cocycle X K)

def Cocycle.shift (g : Site) := skewMap (fun x : X => g +ᵥ x) (T.transport g)

def Cocycle.frozen (x : X) (c : K) (p : Site) : X × K := (p +ᵥ x, T.transport p x c)

theorem Cocycle.shift_frozen (x : X) (c : K) (g p : Site) : T.shift g (T.frozen x c p) = T.frozen x c (g+p) := by
  exact Prod.ext (add_vadd g p x).symm (T.add g p x c).symm

@[simp] theorem Cocycle.frozen_zero (x : X) (c : K) : T.frozen x c 0 = (x,c) := Prod.ext (zero_vadd _ _) (T.zero x c)

theorem Cocycle.measurable_shift [MeasurableConstVAdd Site X] [CompactSpace K] [MetrizableSpace K] [BorelSpace K]
    (g : Site) : Measurable (T.shift g) := measurable_skewMap (measurable_const_vadd g) (T.meas g)

end
end E101.Stationary.Scenery
