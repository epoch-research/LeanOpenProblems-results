import Submission.HN.RegularizeMean
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# A locally finite invariant lift retaining closed constraints

A dense discrete motion group acts on a compact pattern space by homeomorphisms
and on the ordinary frame group by right translations. We lift a regular
right-invariant frame measure to the product, with the lift carried by the
closure of a prescribed diagonal orbit. No measurability in the ordinary
frame variable is assumed of the original pattern or its orbit map.
-/

namespace HN.Regularize

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal
open CompactlySupported CompactlySupportedContinuousMap BoundedFunctions

noncomputable section

variable {X Y Γ : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A frame test can be pulled back to the product because the pattern space is compact. -/
def framePull [CompactSpace X] [LocallyCompactSpace Y] [T2Space Y] :
    C_c(Y, ℝ) →ₗ[ℝ] C_c(X × Y, ℝ) :=
  compLinearMap ⟨⟨Prod.snd, continuous_snd⟩,
    (isProperMap_iff_tendsto_cocompact.mp isProperMap_snd_of_compactSpace).2⟩

@[simp] theorem framePull_apply [CompactSpace X] [LocallyCompactSpace Y] [T2Space Y]
    (f : C_c(Y, ℝ)) (z : X × Y) : framePull f z = f z.2 := rfl

private theorem exists_test_majorant [LocallyCompactSpace Y] [T2Space Y]
    (f : C_c(X × Y, ℝ)) : ∃ b : C_c(Y, ℝ), ∀ z, |f z| ≤ b z.2 := by
  obtain ⟨b, hb₁, hb₂, -, hb₀⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (f.hasCompactSupport.image continuous_snd) isOpen_univ (subset_univ _)
  let N := ‖f.toBoundedContinuousFunction‖
  let g : C_c(Y, ℝ) := ⟨b, hb₂⟩
  refine ⟨N • g, fun z => ?_⟩
  change |f z| ≤ N * b z.2
  by_cases hz : z ∈ tsupport f
  · have hb : b z.2 = 1 := hb₁ ⟨z, hz, rfl⟩
    rw [hb, mul_one]
    exact f.toBoundedContinuousFunction.norm_coe_le_norm z
  · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]
    exact mul_nonneg (norm_nonneg _) (hb₀ _).1

section PositiveLift

variable [CompactSpace X] [LocallyCompactSpace Y] [T2Space Y]
variable [MeasurableSpace Y] [BorelSpace Y]

/-- Extend integration of frame tests to a real functional positive on any test
nonnegative on a prescribed orbit graph. Only the density of the frame projection
is used here. This is an ordered Riesz extension, before imposing invariance. -/
theorem exists_positiveFrameLift (o : Γ → X × Y) (hd : DenseRange (Prod.snd ∘ o)) [Nonempty X]
    (m : Measure Y) [IsFiniteMeasureOnCompacts m] :
    ∃ L : C_c(X × Y, ℝ) →ₗ[ℝ] ℝ,
      (∀ b : C_c(Y, ℝ), L (framePull b) = ∫ y, b y ∂m) ∧
      (∀ f, (∀ h, 0 ≤ f (o h)) → 0 ≤ L f) := by
  let s : PointedCone ℝ (C_c(X × Y, ℝ)) :=
    { carrier := {f | ∀ h, 0 ≤ f (o h)}
      zero_mem' := fun _ => le_rfl
      add_mem' := fun hf hg h => add_nonneg (hf h) (hg h)
      smul_mem' := fun ⟨_, hr⟩ _ hf h => mul_nonneg hr (hf h) }
  have hj : Injective (framePull (X := X) (Y := Y)) := by
    obtain ⟨x⟩ := ‹Nonempty X›
    intro b c hbc
    ext y
    exact DFunLike.congr_fun hbc (x, y)
  refine exists_positive_extension s framePull hj (integralPositiveLinearMap m).toLinearMap
    (fun b hb => ?_) (fun f => ?_)
  · have hn (y : Y) : 0 ≤ b y :=
      hd.induction_on y (isClosed_le continuous_const b.continuous) hb
    exact integral_nonneg hn
  · obtain ⟨b, hb⟩ := exists_test_majorant f
    exact ⟨b, fun h => by
      change 0 ≤ b (o h).2 + f (o h)
      linarith [neg_abs_le (f (o h)), hb (o h)]⟩

end PositiveLift

variable [Group Γ] [Group Y] [IsTopologicalGroup Y]

/-- Right motion on the compact pattern and the ordinary frame simultaneously.
The left action `ρ` on patterns gives the right action by using `h⁻¹`. -/
def frameShift (ρ : Γ →* (X ≃ₜ X)) (ι : Γ →* Y) (h : Γ) : X × Y ≃ₜ X × Y :=
  (ρ h⁻¹).prodCongr (Homeomorph.mulRight (ι h))

@[simp] theorem frameShift_apply (ρ : Γ →* (X ≃ₜ X)) (ι : Γ →* Y) (h : Γ) (z : X × Y) :
    frameShift ρ ι h z = (ρ h⁻¹ z.1, z.2 * ι h) := rfl

theorem frameShift_mul (ρ : Γ →* (X ≃ₜ X)) (ι : Γ →* Y) (h k : Γ) (z : X × Y) :
    frameShift ρ ι (h * k) z = frameShift ρ ι k (frameShift ρ ι h z) := by
  simp [mul_inv_rev, Homeomorph.mul_apply, mul_assoc]

/-- The graph of the discrete orbit of the starting pattern with its actual frame. -/
def orbitGraph (ρ : Γ →* (X ≃ₜ X)) (ι : Γ →* Y) (x₀ : X) (h : Γ) : X × Y :=
  frameShift ρ ι h (x₀, 1)

@[simp] theorem orbitGraph_snd (ρ : Γ →* (X ≃ₜ X)) (ι : Γ →* Y) (x₀ : X) (h : Γ) :
    (orbitGraph ρ ι x₀ h).2 = ι h := one_mul _

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- The invariant lift, including its marginal and the a.e. closed orbit constraint. -/
structure InvariantLift (ρ : Γ →* (X ≃ₜ X)) (ι : Γ →* Y) (x₀ : X) (m : Measure Y) where
  measure : Measure (X × Y)
  regular : measure.Regular
  sigmaFinite : SigmaFinite measure
  marginal : measure.map Prod.snd = m
  invariant : ∀ h : Γ, measure.map (frameShift ρ ι h) = measure
  carried : ∀ᵐ z ∂measure, z ∈ closure (range (orbitGraph ρ ι x₀))

section Construction

variable [T2Space X] [CompactSpace X] [LocallyCompactSpace Y] [T2Space Y]
variable [BorelSpace X] [BorelSpace Y] [SecondCountableTopology Y]

/-- A regular right-invariant frame measure admits a sigma-finite invariant lift,
with no ordinary measurability required of the discrete action. -/
theorem exists_invariantLift [PseudoMetrizableSpace Y]
    (ρ : Γ →* (X ≃ₜ X)) (ι : Γ →* Y) (hd : DenseRange ι) (x₀ : X)
    (m : Measure Y) [m.Regular] [m.IsMulRightInvariant] (M : RightMean Γ) :
    Nonempty (InvariantLift ρ ι x₀ m) := by
  let o := orbitGraph ρ ι x₀
  let r := frameShift ρ ι
  let : Nonempty X := ⟨x₀⟩
  have ho : DenseRange (Prod.snd ∘ o) := by simpa [o, Function.comp_def] using hd
  have horbit (g h : Γ) : r h (o g) = o (g * h) := (frameShift_mul ρ ι g h (x₀, 1)).symm
  obtain ⟨L, hL, hLpos⟩ := exists_positiveFrameLift o ho m
  let R (h : Γ) : C_c(X × Y, ℝ) →ₗ[ℝ] C_c(X × Y, ℝ) :=
    compLinearMap (r h).toCocompactMap
  let S (h : Γ) : C_c(Y, ℝ) →ₗ[ℝ] C_c(Y, ℝ) :=
    compLinearMap (Homeomorph.mulRight (ι h)).toCocompactMap
  have hR (h : Γ) (f : C_c(X × Y, ℝ)) (z : X × Y) : R h f z = f (r h z) := rfl
  have hframe (h : Γ) (b : C_c(Y, ℝ)) : R h (framePull b) = framePull (S h b) := by
    ext z; rfl
  have hLint (h : Γ) (b : C_c(Y, ℝ)) : L (R h (framePull b)) = ∫ y, b y ∂m := by
    rw [hframe, hL]
    exact integral_mul_right_eq_self b (ι h)
  have hbdd (f : C_c(X × Y, ℝ)) : ∃ B : ℝ, ∀ h, |L (R h f)| ≤ B := by
    obtain ⟨b, hb⟩ := exists_test_majorant f
    refine ⟨∫ y, b y ∂m, fun h => abs_le.mpr ⟨?_, ?_⟩⟩
    · have hn := hLpos (R h (framePull b) + R h f) fun k => by
        change 0 ≤ b (r h (o k)).2 + f (r h (o k))
        linarith [neg_abs_le (f (r h (o k))), hb (r h (o k))]
      rw [map_add, hLint] at hn
      linarith
    · have hn := hLpos (R h (framePull b) - R h f) fun k => by
        change 0 ≤ b (r h (o k)).2 - f (r h (o k))
        exact sub_nonneg.mpr ((le_abs_self _).trans (hb _))
      rwa [map_sub, hLint, sub_nonneg] at hn
  let A : C_c(X × Y, ℝ) →ₗ[ℝ] BoundedFunctions Γ :=
    { toFun := fun f => ⟨fun h => L (R h f), hbdd f⟩
      map_add' := fun f g => BoundedFunctions.ext fun h => by
        change L (R h (f + g)) = L (R h f) + L (R h g)
        rw [map_add, map_add]
      map_smul' := fun c f => BoundedFunctions.ext fun h => by
        change L (R h (c • f)) = c • L (R h f)
        rw [map_smul, map_smul] }
  let Λ := M.toLinearMap.comp A
  have hΛpos (f : C_c(X × Y, ℝ)) (hf : ∀ h, 0 ≤ f (o h)) : 0 ≤ Λ f :=
    M.nonneg (A f) fun h => hLpos (R h f) fun k => by
      rw [hR, horbit]
      exact hf (k * h)
  have hΛzero (f : C_c(X × Y, ℝ)) (hf : ∀ h, f (o h) = 0) : Λ f = 0 := by
    have hp := hΛpos f (fun h => (hf h).ge)
    have hn := hΛpos (-f) (fun h => by simp [hf])
    rw [map_neg] at hn
    linarith
  have hΛframe (b : C_c(Y, ℝ)) : Λ (framePull b) = ∫ y, b y ∂m := by
    have h : A (framePull b) = BoundedFunctions.const (∫ y, b y ∂m) :=
      BoundedFunctions.ext fun h => hLint h b
    change M.toLinearMap (A (framePull b)) = _
    rw [h, M.map_const]
  have hΛinv (h : Γ) (f : C_c(X × Y, ℝ)) : Λ (R h f) = Λ f := by
    have hA : A (R h f) = precomp (· * h) (A f) := by
      apply BoundedFunctions.ext
      intro k
      change L (R k (R h f)) = L (R (k * h) f)
      congr 1
      ext z
      simp only [hR, frameShift_mul, r]
    exact (congrArg M.toLinearMap hA).trans (M.invariant h (A f))
  let P : C_c(X × Y, ℝ) →ₚ[ℝ] ℝ :=
    ⟨Λ, fun f g hfg => by
      have hn := hΛpos (g - f) (fun h => sub_nonneg.mpr (hfg (o h)))
      rwa [map_sub, sub_nonneg] at hn⟩
  let ν := RealRMK.rieszMeasure P
  have hν (f : C_c(X × Y, ℝ)) : ∫ z, f z ∂ν = Λ f := RealRMK.integral_rieszMeasure P f
  have : ν.Regular := RealRMK.regular_rieszMeasure P
  have : IsFiniteMeasureOnCompacts (ν.map Prod.snd) := ⟨fun _ hK => by
    rw [Measure.map_apply measurable_snd hK.measurableSet]
    exact (isProperMap_snd_of_compactSpace.isCompact_preimage hK).measure_lt_top⟩
  refine ⟨⟨ν, inferInstance, inferInstance, ?_, ?_, ?_⟩⟩
  · apply Measure.ext_of_integral_eq_on_compactlySupported
    intro b
    rw [integral_map (f := fun y => b y) measurable_snd.aemeasurable
      b.continuous.measurable.aestronglyMeasurable]
    exact (hν (framePull b)).trans (hΛframe b)
  · intro h
    have : (ν.map (r h)).Regular := Measure.Regular.map (r h)
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    change (∫ z, f z ∂ν.map (r h)) = _
    rw [integral_map (f := fun z => f z) (r h).continuous.measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
    exact (hν (R h f)).trans ((hΛinv h f).trans (hν f).symm)
  · let U : Set (X × Y) := (closure (range o))ᶜ
    have hU : IsOpen U := isClosed_closure.isOpen_compl
    suffices hnull : ν U = 0 by exact hnull
    rw [hU.measure_eq_iSup_isCompact ν]
    refine le_antisymm (iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_) zero_le
    obtain ⟨f, hfK, hf, hfU, hf01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
    let b : C_c(X × Y, ℝ) := ⟨f, hf⟩
    have hb0 : Λ b = 0 := hΛzero b fun h =>
      image_eq_zero_of_notMem_tsupport (fun hs => (hfU hs) (subset_closure (mem_range_self h)))
    have hbK : ν K ≤ ENNReal.ofReal (Λ b) :=
      RealRMK.rieszMeasure_le_of_eq_one P (fun z => (hf01 z).1) hK hfK
    simpa [hb0] using hbK

end Construction

namespace InvariantLift

variable {ρ : Γ →* (X ≃ₜ X)} {ι : Γ →* Y} {x₀ : X} {m : Measure Y}
variable (L : InvariantLift ρ ι x₀ m)

/-- The frame projection is measure-preserving, including in the infinite-measure case. -/
theorem measurePreserving_snd : MeasurePreserving Prod.snd L.measure m :=
  ⟨measurable_snd, L.marginal⟩

/-- Localizing to a frame band costs exactly its marginal mass. -/
theorem measure_preimage_snd {s : Set Y} (hs : MeasurableSet s) :
    L.measure (Prod.snd ⁻¹' s) = m s := by
  rw [← Measure.map_apply measurable_snd hs, L.marginal]

/-- A nonzero frame marginal gives a nonzero invariant lift. -/
theorem measure_ne_zero (hm : m ≠ 0) : L.measure ≠ 0 := by
  intro h
  apply hm
  rw [← L.marginal, h, Measure.map_zero]

/-- The algebraic or other discrete motions are measure-preserving on the lift. -/
theorem measurePreserving_shift [BorelSpace X] [BorelSpace Y] [SecondCountableTopologyEither X Y]
    (h : Γ) : MeasurePreserving (frameShift ρ ι h) L.measure L.measure :=
  ⟨(frameShift ρ ι h).continuous.measurable, L.invariant h⟩

end InvariantLift

/-- Every closed constraint containing the prescribed graph holds simultaneously a.e.
For example, take the intersection of all closed color-list constraints. -/
theorem InvariantLift.ae_closed {ρ : Γ →* (X ≃ₜ X)} {ι : Γ →* Y} {x₀ : X} {m : Measure Y}
    (L : InvariantLift ρ ι x₀ m) {F : Set (X × Y)} (hF : IsClosed F)
    (h : ∀ g, orbitGraph ρ ι x₀ g ∈ F) : ∀ᵐ z ∂L.measure, z ∈ F :=
  L.carried.mono fun _ hz => closure_minimal (range_subset_iff.2 h) hF hz

/-- If the frame marginal is a probability, so is the invariant lift. -/
theorem InvariantLift.isProbabilityMeasure {ρ : Γ →* (X ≃ₜ X)} {ι : Γ →* Y}
    {x₀ : X} {m : Measure Y} (L : InvariantLift ρ ι x₀ m) [IsProbabilityMeasure m] :
    IsProbabilityMeasure L.measure := by
  constructor
  have h := congrArg (fun ν : Measure Y => ν univ) L.marginal
  simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using h

end

end HN.Regularize
