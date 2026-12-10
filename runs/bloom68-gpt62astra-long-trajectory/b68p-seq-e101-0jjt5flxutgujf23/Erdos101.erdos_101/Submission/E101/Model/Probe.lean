import Submission.E101.Model.PairCoupling
import Submission.E101.Process.Marked
import Submission.E101.Linear.Bundle
import Submission.E101.Topology.RadialCocycle

/-! # Simultaneous probes of all actual two-wire intersections

Append to the moving coefficient one compact array of scalar pairs. At its
finite source the array is filled from one frozen motion by evaluating both
wires at the exact time of their crossing. At any origin change the readings
move by *reindexing*: they are not evaluations at the new origin. Appending
this compact fiber avoids any continuity claim at a blind scalar projection.
-/
namespace E101.Model
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Radial
noncomputable section
abbrev PairTags := (Flag × Flag) → JetSample.Scalar × JetSample.Scalar
abbrev Probed (r : ℕ) := Fiber (Coeff r) × PairTags

def tagShift (g : Cell) (a : PairTags) : PairTags := fun ij => a (Code.moveFlag g ij.1,Code.moveFlag g ij.2)

@[fun_prop] theorem continuous_tagShift (g : Cell) : Continuous (tagShift g) :=
  continuous_pi fun ij => continuous_apply (Code.moveFlag g ij.1,Code.moveFlag g ij.2)

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {r b : ℕ}

def probedCocycle (F : ProfileFrame Ω r) : Cocycle Ω (Probed r) where
  transport g z := ⟨fun a => (F.radialCocycle.transport g z a.1,tagShift g a.2),
    ((F.radialCocycle.transport g z).continuous.comp continuous_fst).prodMk ((continuous_tagShift g).comp continuous_snd)⟩
  zero z a := Prod.ext (F.radialCocycle.zero z a.1) (funext fun ij => by simp [tagShift])
  add g h z a := Prod.ext (F.radialCocycle.add g h z a.1) (funext fun ij => by
    change tagShift (g+h) a.2 ij = tagShift g (tagShift h a.2) ij
    simp only [tagShift,Code.moveFlag_add])
  meas g a := (F.radialCocycle.meas g a.1).prodMk measurable_const

/-- Linear reading in the *local* profile coordinates. -/
def atTimeRead (F : ProfileFrame Ω r) (z : Ω) (i : Flag) (t : ℝ) : Coeff r →ₗ[ℝ] ℝ :=
  ((LinearMap.proj (R := ℝ) (i,0)).comp (F.synth z)) + t • ((LinearMap.proj (R := ℝ) (i,1)).comp (F.synth z))

@[simp] theorem atTimeRead_apply (F : ProfileFrame Ω r) (z : Ω) (i : Flag) (t : ℝ) (c : Coeff r) :
    atTimeRead F z i t c = F.atTime z c i t := rfl

variable {μ : Measure Ω} {X : Ω → Code} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]

/-- A compact presentation of the constant part of the polynomial gauge.
The domain is a fixed coefficient chart (the same for all four roles).
Both finite data and the possibly blind boundary are compared. -/
structure ConstantChart (M : StaticMarks μ X A) (φ : ∀ k, A k → Coeff b) (F : ProfileFrame Ω r) where
  put : Ω → C(Fiber (Coeff b),Fiber (Coeff r))
  meas : ∀ c, Measurable fun z => put z c
  take : Ω → Fiber (Coeff r) → Fiber (Coeff b)
  mTake : Measurable (Function.uncurry take)
  leftInv : ∀ᵐ z ∂μ, Function.LeftInverse (take z) (put z)
  reads : ∀ᵐ z ∂μ, ∀ (i : Flag), (X z).live i.1 = true → ∀ (t : ℝ) (c : Fiber (Coeff b)) (y : JetSample.Scalar),
    Reads (atTimeRead F z i t) (put z c) y ↔ Reads (linearRead (φ i.2 (M.mark z i.1 i.2))) c y
  finite_height : ∀ᵐ z ∂μ, ∀ c, 0 < height (put z c) ↔ 0 < height c

/-- Tested only on the coefficient marginal of the enlarged scenery law;
no independence of the auxiliary pair readings is being assumed. -/
def HasConstantMarginal {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b} {F : ProfileFrame Ω r}
    (C : ConstantChart M φ F) (κ : Kernel Plane (Ω × Probed r)) (K : Kernel Plane (Fiber (Coeff b))) : Prop :=
  ∀ᵐ q ∂volume, (κ q).map (fun u => (u.1,u.2.1)) = (μ.prod (K q)).map (fun t => (t.1,C.put t.1 t.2))

end
end E101.Model
