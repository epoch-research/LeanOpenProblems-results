import Submission.HNRadial.InvariantMean

/-!
# The stationary law of an arbitrary plane coloration

`HNStates k` consists of **all** functions `ℂ → Fin k`. Its topology is the product
of the finite discrete color spaces. Its measurable space is the **Borel** σ-algebra
of this compact Hausdorff topology, not the canonical `MeasurableSpace.pi`.

In `StateLaw`, `push a s` acts on a state by precomposition with `x ↦ s + rho a * x`.
Each fixed motion is a homeomorphism; no joint measurability in the motion parameters
is used or asserted. `T`, `R` and `C0` denote translations, rotations and the color
at the origin. Precomposition reverses motion composition: in particular
`T x ∘ R a = R a ∘ T (rho a * x)`.

The regular Borel probability `law c` represents the positive linear functional
`orbitFunctional c`; `measurePreserving_push` is stationarity for each fixed motion.
For an ordinary proper coloration, `ae_C0_ne_T` gives unit separation almost surely
for **each fixed displacement**: the null set may depend on the displacement.
`exists_stationary_law_of_colorable` specializes the construction to the unit-distance graph.
No measurable coloration of the plane is asserted.
-/

noncomputable section

/-- The full space of `k`-color configurations, with the product topology and its Borel σ-algebra. -/
def HNStates (k : ℕ) := ℂ → Fin k

namespace HNStates

instance (k : ℕ) : TopologicalSpace (HNStates k) :=
  inferInstanceAs (TopologicalSpace (ℂ → Fin k))
instance (k : ℕ) : CompactSpace (HNStates k) := inferInstanceAs (CompactSpace (ℂ → Fin k))
instance (k : ℕ) : T2Space (HNStates k) := inferInstanceAs (T2Space (ℂ → Fin k))
instance (k : ℕ) : MeasurableSpace (HNStates k) := borel (HNStates k)
instance (k : ℕ) : BorelSpace (HNStates k) := ⟨rfl⟩

/-- Regard any ordinary coloration as a point of the state space. -/
def ofColoring {k : ℕ} (c : ℂ → Fin k) : HNStates k := c

@[simp] theorem ofColoring_apply {k : ℕ} (c : ℂ → Fin k) (x : ℂ) : ofColoring c x = c x := rfl

end HNStates

namespace StateLaw

open EuclideanMean MeasureTheory
open scoped CompactlySupported

variable {k : ℕ}

/-- A fixed orientation-preserving motion, as a permutation of the sites. -/
private def siteEquiv (a : ℝ) (s : ℂ) : ℂ ≃ ℂ :=
  (Equiv.mulLeft₀ (rho a) (Complex.exp_ne_zero _)).trans (Equiv.addLeft s)

/-- Pull a state back along a fixed Euclidean motion. This is continuous in the state,
not necessarily in the parameters. -/
def push (a : ℝ) (s : ℂ) : HNStates k ≃ₜ HNStates k :=
  (Homeomorph.piCongrLeft (Y := fun _ : ℂ => Fin k) (siteEquiv a s)).symm

@[simp] theorem push_apply (a : ℝ) (s : ℂ) (ω : HNStates k) (x : ℂ) :
    push a s ω x = ω (act a s x) := rfl

/-- The *inner* push here is the *outer* motion of the sites. -/
theorem push_push (b : ℝ) (t : ℂ) (a : ℝ) (s : ℂ) (ω : HNStates k) :
    push b t (push a s ω) = push (a + b) (act a s t) ω := by
  funext x; simp only [push_apply, act_act]

/-- Translation of states by pullback along `y ↦ x + y`. -/
def T (x : ℂ) : HNStates k ≃ₜ HNStates k := push 0 x

/-- Rotation of states by pullback along `y ↦ rho a * y`. -/
def R (a : ℝ) : HNStates k ≃ₜ HNStates k := push a 0

@[simp] theorem T_apply (x : ℂ) (ω : HNStates k) (y : ℂ) : T x ω y = ω (x + y) := by
  simp [T, act, rho]

@[simp] theorem R_apply (a : ℝ) (ω : HNStates k) (y : ℂ) : R a ω y = ω (rho a * y) := by
  simp [R, act]

@[simp] theorem T_zero (ω : HNStates k) : T 0 ω = ω := by funext y; simp
@[simp] theorem R_zero (ω : HNStates k) : R 0 ω = ω := by funext y; simp [rho]

theorem T_add (x y : ℂ) (ω : HNStates k) : T (x + y) ω = T x (T y ω) := by
  funext z; simp [add_comm x y, add_assoc]

theorem R_add (a b : ℝ) (ω : HNStates k) : R (a + b) ω = R a (R b ω) := by
  funext z; simp only [R_apply, rho_add, mul_left_comm, mul_assoc]

/-- Commuting a translation from outside to inside a rotation changes its
displacement from `x` to `rho a * x`. -/
theorem T_comp_R (x : ℂ) (a : ℝ) :
    (T (k := k) x) ∘ R a = (R a) ∘ T (rho a * x) := by
  funext ω y; simp [Function.comp_apply, mul_add]

/-- In the opposite order the displacement rotates by the **negative** angle. -/
theorem R_comp_T (a : ℝ) (x : ℂ) :
    (R (k := k) a) ∘ T x = (T (rho (-a) * x)) ∘ R a := by
  have h : rho a * rho (-a) = 1 := by rw [← rho_add]; simp [rho]
  simpa only [← mul_assoc, h, one_mul] using (T_comp_R (k := k) (rho (-a) * x) a).symm

/-- The coordinate readout at a prescribed site is continuous. -/
theorem continuous_eval (x : ℂ) : Continuous (fun ω : HNStates k => ω x) :=
  continuous_apply x

/-- Color at the origin. Measurability here is in the state, not in a spatial variable. -/
def C0 (ω : HNStates k) : Fin k := ω 0

@[fun_prop] theorem continuous_C0 : Continuous (C0 (k := k)) := continuous_eval 0
@[fun_prop] theorem measurable_C0 : Measurable (C0 (k := k)) := continuous_C0.measurable

@[simp] theorem C0_T (x : ℂ) (ω : HNStates k) : C0 (T x ω) = ω x := by simp [C0]
@[simp] theorem C0_R (a : ℝ) (ω : HNStates k) : C0 (R a ω) = C0 ω := by simp [C0]

variable (c : ℂ → Fin k)

/-- Boundedness comes from the compact state space, not from any regularity of the orbit map. -/
private theorem orbitBound (g : C_c(HNStates k, ℝ)) :
    MBound (fun a s => g (push a s (HNStates.ofColoring c))) := by
  obtain ⟨B, hB⟩ := (isCompact_range (continuous_abs.comp g.continuous)).bddAbove
  exact ⟨B, fun a s => hB (Set.mem_range_self (push a s (HNStates.ofColoring c)))⟩

/-- Positive linear functional obtained by averaging every continuous test on the orbit
of the original, possibly nonmeasurable, coloration. -/
def orbitFunctional : C_c(HNStates k, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun g => motions (fun a s => g (push a s (HNStates.ofColoring c)))
      map_add' := fun g h => motions_add (orbitBound c g) (orbitBound c h)
      map_smul' := fun r g => motions_mul r (orbitBound c g) }
    (fun g hg => motions_nonneg (orbitBound c g) (fun a s => hg (push a s (HNStates.ofColoring c))))

@[simp] theorem orbitFunctional_apply (g : C_c(HNStates k, ℝ)) :
    orbitFunctional c g = motions (fun a s => g (push a s (HNStates.ofColoring c))) := rfl

/-- Pulling a test back by a fixed motion composes the averaged motion on the **right**. -/
theorem orbitFunctional_comp_push (b : ℝ) (t : ℂ) (g : C_c(HNStates k, ℝ)) :
    orbitFunctional c (g.comp (push b t).toCocompactMap) = orbitFunctional c g := by
  change motions (fun a s => g (push b t (push a s (HNStates.ofColoring c)))) = _
  simp_rw [push_push]
  exact motions_right (orbitBound c g) b t

/-- The regular Borel law on states that represents the motion average. Its construction
does not push forward a measure on motion parameters. -/
def law : Measure (HNStates k) := RealRMK.rieszMeasure (orbitFunctional c)

instance law_regular : (law c).Regular := RealRMK.regular_rieszMeasure _

/-- Real RMK integration against `law c` recovers the orbit functional. -/
theorem integral_law (g : C_c(HNStates k, ℝ)) :
    ∫ ω, g ω ∂law c = orbitFunctional c g := RealRMK.integral_rieszMeasure _ _

instance law_isProbabilityMeasure : IsProbabilityMeasure (law c) := by
  let g : C_c(HNStates k, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
  have h : ∫ _ : HNStates k, (1 : ℝ) ∂law c = 1 := (integral_law c g).trans (motions_const 1)
  apply isProbabilityMeasure_iff_real.mpr
  simpa only [integral_const, smul_eq_mul, mul_one] using h

/-- Stationarity on the **whole Borel σ-algebra**, by RMK uniqueness for regular
measures. This does not assume that the finite-coordinate cylinders generate the Borel sets. -/
theorem measurePreserving_push (b : ℝ) (t : ℂ) :
    MeasurePreserving (push b t) (law c) (law c) := by
  refine ⟨(push b t).continuous.measurable, ?_⟩
  let _ : ((law c).map (push b t)).Regular := Measure.Regular.map (push b t)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  refine ((push b t).isClosedEmbedding.integral_map (μ := law c) (g : HNStates k → ℝ)).trans ?_
  change ∫ ω, (g.comp (push b t).toCocompactMap) ω ∂law c = _
  rw [integral_law, integral_law, orbitFunctional_comp_push]

theorem measurePreserving_T (x : ℂ) : MeasurePreserving (T x) (law c) (law c) :=
  measurePreserving_push c 0 x

theorem measurePreserving_R (a : ℝ) : MeasurePreserving (R a) (law c) (law c) :=
  measurePreserving_push c a 0

/-- The continuous zero-one test for agreement of the colors at two sites. -/
def agreeTest (x y : ℂ) : C_c(HNStates k, ℝ) where
  toFun ω := if ω x = ω y then 1 else 0
  continuous_toFun := by
    have h : Continuous (fun p : Fin k × Fin k => if p.1 = p.2 then (1 : ℝ) else 0) :=
      continuous_of_discreteTopology
    exact h.comp ((continuous_eval x).prodMk (continuous_eval y))
  hasCompactSupport' := HasCompactSupport.of_compactSpace _

@[simp] theorem agreeTest_apply (x y : ℂ) (ω : HNStates k) :
    agreeTest x y ω = if ω x = ω y then 1 else 0 := rfl

/-- The Borel law realizes the pair-agreement statistic of `EuclideanMean`. -/
theorem law_real_agree (x y : ℂ) :
    (law c).real {ω | ω x = ω y} = equalProb c x y := by
  let E := {ω : HNStates k | ω x = ω y}
  have hE : MeasurableSet E := (isClosed_eq (continuous_eval x) (continuous_eval y)).measurableSet
  have hind : E.indicator (1 : HNStates k → ℝ) = agreeTest x y := by
    funext ω; by_cases h : ω x = ω y <;> simp [E, h]
  calc
    (law c).real E = ∫ ω, E.indicator 1 ω ∂law c := (integral_indicator_one hE).symm
    _ = ∫ ω, agreeTest x y ω ∂law c := by rw [hind]
    _ = equalProb c x y := integral_law c (agreeTest x y)

/-- For each specified unit edge, the agreement cylinder is null for a proper input. -/
theorem ae_ne_of_dist_eq_one (proper : ∀ x y, dist x y = 1 → c x ≠ c y)
    {x y : ℂ} (hxy : dist x y = 1) : ∀ᵐ ω ∂law c, ω x ≠ ω y := by
  rw [ae_iff]
  simpa only [not_not] using (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    ((law_real_agree c x y).trans (equalProb_unit proper hxy))

/-- The measurable readout differs from its translate almost surely for every fixed
unit displacement. The exceptional set is allowed to depend on `d`. -/
theorem ae_C0_ne_T (proper : ∀ x y, dist x y = 1 → c x ≠ c y)
    {d : ℂ} (hd : ‖d‖ = 1) : ∀ᵐ ω ∂law c, C0 ω ≠ C0 (T d ω) := by
  simpa only [C0, T_apply, add_zero] using
    ae_ne_of_dist_eq_one c proper (x := 0) (y := d) (by simpa using hd)

/-- From ordinary graph colorability to a stationary Borel system with a measurable
color readout. This says nothing about joint measurability in the plane variable. -/
theorem exists_stationary_law_of_colorable
    (h : (SimpleGraph.UnitDistancePlaneGraph Set.univ).Colorable k) :
    ∃ μ : Measure (HNStates k), IsProbabilityMeasure μ ∧ μ.Regular ∧
      (∀ (a : ℝ) (s : ℂ), MeasurePreserving (push a s) μ μ) ∧
      ∀ d : ℂ, ‖d‖ = 1 → ∀ᵐ ω ∂μ, C0 ω ≠ C0 (T d ω) := by
  obtain ⟨c, hc⟩ := proper_from_colorable h
  exact ⟨law c, inferInstance, inferInstance, measurePreserving_push c, fun _ => ae_C0_ne_T c hc⟩

#print axioms push_push
#print axioms T_comp_R
#print axioms R_comp_T
#print axioms measurable_C0
#print axioms orbitFunctional
#print axioms law_isProbabilityMeasure
#print axioms measurePreserving_push
#print axioms law_real_agree
#print axioms ae_C0_ne_T
#print axioms exists_stationary_law_of_colorable

end StateLaw
