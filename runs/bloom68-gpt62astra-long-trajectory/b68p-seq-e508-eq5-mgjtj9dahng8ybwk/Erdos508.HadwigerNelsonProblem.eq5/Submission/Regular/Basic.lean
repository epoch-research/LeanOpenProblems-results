import FormalConjecturesUtil

/-! # Spatial partitions and a two-step smoothing kernel on the unit circle

Only zero incidence in product measure and area-almost-everywhere list constraints
are imposed on a spatial partition. Open masks constructed from such partitions
will satisfy exact, pointwise unit-distance exclusions.
-/
namespace Erdos508.Regular
open MeasureTheory Set Filter Topology

abbrev Name := Fin 5
abbrev Bans := Name → Set ℂ
abbrev Coloring := ℂ → Name
abbrev Masks := Name → ℂ → ℝ

/-- A symmetric unit-step probability with full circular support and an area-absolutely-
continuous two-step displacement. -/
structure Rim where
  law : Measure ℂ
  prob : IsProbabilityMeasure law
  neg : Measure.map (fun z : ℂ => -z) law = law
  unit_ae : ∀ᵐ z ∂law, ‖z‖ = 1
  support_unit : ∀ z : ℂ, ‖z‖ = 1 → ∀ U ∈ 𝓝 z, law U ≠ 0
  two_ac : (Measure.map (fun p : ℂ × ℂ => p.1 + p.2) (law.prod law)) ≪ volume

attribute [instance] Rim.prob

/-- Circular average. -/
noncomputable def Rim.avg (R : Rim) (f : ℂ → ℝ) (x : ℂ) : ℝ := ∫ d, f (x+d) ∂ R.law

def bit (c : Coloring) (i : Name) (x : ℂ) : ℝ := if c x = i then 1 else 0

/-- Locally tested mean number of monochromatic unit steps, counted by starting point. -/
noncomputable def Rim.err (R : Rim) (c : Coloring) (N : ℕ) : ℝ :=
  ∫ x in Metric.closedBall (0:ℂ) (N+1:ℝ), ∫ d, (if c x = c (x+d) then (1:ℝ) else 0) ∂ R.law

/-- A Borel labeling, proper in incidence measure and respecting bans a.e. -/
structure Spatial (R : Rim) (V : Bans) (c : Coloring) : Prop where
  meas : Measurable c
  proper : ∀ᵐ x : ℂ, ∀ᵐ d ∂ R.law, c x ≠ c (x+d)
  allowed : ∀ᵐ x : ℂ, x ∉ V (c x)

/-- The weak limit of site indicators, before using incidences. -/
structure UnitMasks (F : Masks) : Prop where
  meas : ∀ i, Measurable (F i)
  bounds : ∀ i x, F i x ∈ Icc (0:ℝ) 1
  total : ∀ᵐ x : ℂ, ∑ i : Name, F i x = 1

/-- Local constraints at the weak limit. -/
structure Feasible (R : Rim) (V : Bans) (F : Masks) : Prop extends UnitMasks F where
  allowed : ∀ i, ∀ᵐ x : ℂ, x ∈ V i → F i x = 0
  proper : ∀ i, ∀ᵐ x : ℂ, ∀ᵐ d ∂ R.law, F i x * F i (x+d) = 0

/-- Weak-star convergence of the five bounded spatial masks. -/
def Weak (f : ℕ → Masks) (F : Masks) : Prop := ∀ i (g : ℂ → ℝ), Integrable g →
  Tendsto (fun n => ∫ x : ℂ, g x * f n i x) atTop (𝓝 (∫ x : ℂ, g x * F i x))

noncomputable def cost (w : ℂ → ℝ) (c : Coloring) (a : Name) : ℝ :=
  ∫ x : ℂ, w x * bit c a x

structure Minimizes (R : Rim) (V : Bans) (w : ℂ → ℝ) (a : Name) (c : Coloring) : Prop
    extends Spatial R V c where
  least : ∀ b : Coloring, Spatial R V b → cost w c a ≤ cost w b a

end Erdos508.Regular
