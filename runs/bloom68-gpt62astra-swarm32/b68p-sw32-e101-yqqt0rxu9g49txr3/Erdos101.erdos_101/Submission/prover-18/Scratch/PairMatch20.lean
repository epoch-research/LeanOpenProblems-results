import Submission.Scratch.PairTransfer20
import Submission.Scratch.NamedPairLaw20
/-!
# Local-to-macro match, including an identified local counted measure
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Erdos101.PairAperture
open SitePalm PairCross FrozenPair
variable {Ω H A B U V : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [TopologicalSpace H] [BorelSpace H]
  [CompactSpace H] [PseudoMetrizableSpace H] [SecondCountableTopology H] [Nonempty H]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace V]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace U] [TopologicalSpace V]
  [PseudoMetrizableSpace A] [PseudoMetrizableSpace B] [PseudoMetrizableSpace U] [PseudoMetrizableSpace V]
  [SecondCountableTopology A] [SecondCountableTopology B] [SecondCountableTopology U] [SecondCountableTopology V]
  [BorelSpace A] [BorelSpace B] [BorelSpace U] [BorelSpace V] [Nonempty A] [Nonempty B] [Nonempty U] [Nonempty V]
  {P : Measure Ω} {m : C(A,ℝ)} {k : C(B,ℝ)} {b : Base P m k} {M : ℝ} {r : ℕ → ℝ} {D : Set Plane}
structure Screen (H : Type*) [MeasurableSpace H] [TopologicalSpace H] [BorelSpace H] [CompactSpace H]
    (I : Input U V b M r D) (sep : ∀ a b, m a ≠ k b) where
  v : ℕ → Ω → H
  measurable_v : ∀ n, Measurable (v n)
  τ : FiniteMeasure H
  limit : Tendsto (fun n ↦ (I.Q n).map (v n)) atTop (𝓝 τ)
  left : C(H,FiniteMeasure ((A × ℝ) × U))
  right : C(H,FiniteMeasure ((B × ℝ) × V))
  eq_left : ∀ n, ∀ᵐ ω ∂(I.Q n : Measure Ω), left (v n ω) = (I.left n ω).retained.scaled (r n) (lineWeight (r n))
  eq_right : ∀ n, ∀ᵐ ω ∂(I.Q n : Measure Ω), right (v n ω) = (I.right n ω).retained.scaled (r n) (lineWeight (r n))
  null_boundary : (joint τ (crossings left right m k sep)).toMeasure (aperture (frontier D)) = 0
variable [SFinite P] {I : Input U V b M r D} {sep : ∀ a b, m a ≠ k b} (S : Screen H I sep)
abbrev Screen.target := boxLaw D (joint S.τ (crossings S.left S.right m k sep))
abbrev Screen.eval (n : ℕ) (f : (H × (Plane × Tag A B U V)) → ℝ≥0∞) :=
  mean (I.Q n) D (fun ω x ↦ live (I.left n ω) (I.right n ω) x (fun u ↦ f (S.v n ω,x,u)))
theorem tendsto_live_rosters (hr : Tendsto r atTop atTop) (hD : MeasurableSet D) (hi : D ⊆ diamond M)
    (hp : volume D ≠ 0) (hfin : volume D ≠ ∞) (g : (H × (Plane × Tag A B U V)) →ᵇ ℝ≥0) :
    Tendsto (fun n ↦ S.eval n (fun z ↦ g z)) atTop (𝓝 (∫⁻ z, g z ∂S.target)) := by
  obtain ⟨C,hC⟩ := g.isBounded_range.bddAbove
  exact tendsto_live_of_kept I m.continuous.measurable k.continuous.measurable sep hr hD hi hp hfin
    (C := C) (fun n ω x u ↦ g (S.v n ω,x,u)) (fun _ _ _ _ ↦ ENNReal.coe_le_coe.mpr (hC (mem_range_self _)))
    (FrozenPair.tendsto_visible_rosters I.Q S.measurable_v (fun n ω ↦ (I.left n ω).retained)
      (fun n ω ↦ (I.right n ω).retained) S.limit hr S.left S.right m k sep S.eq_left S.eq_right hD hp hfin S.null_boundary g)
theorem identified (hr : Tendsto r atTop atTop) (hD : MeasurableSet D) (hi : D ⊆ diamond M)
    (hp : volume D ≠ 0) (hfin : volume D ≠ ∞) (Λ : FiniteMeasure (H × (Plane × Tag A B U V)))
    (stable : ∀ g : (H × (Plane × Tag A B U V)) →ᵇ ℝ≥0,
      Tendsto (fun n ↦ S.eval n (fun z ↦ g z)) atTop (𝓝 (∫⁻ z, g z ∂Λ))) : Λ = S.target :=
  FiniteMeasure.ext_of_forall_lintegral_eq fun g ↦ tendsto_nhds_unique (stable g) (tendsto_live_rosters S hr hD hi hp hfin g)
theorem identified_actual (hr : Tendsto r atTop atTop) (hD : MeasurableSet D) (hi : D ⊆ diamond M)
    (hp : volume D ≠ 0) (hfin : volume D ≠ ∞) {Z : Type*} [MeasurableSpace Z] (p : Measure Z)
    {h : Z → H} {x : Z → Plane} (hh : Measurable h) (hx : Measurable x) {l : Z → Names A U} {j : Z → Names B V}
    (hl : BorelNames l) (hj : BorelNames j)
    (stable : ∀ g : (H × (Plane × Tag A B U V)) →ᵇ ℝ≥0, Tendsto (fun n ↦ S.eval n (fun z ↦ g z)) atTop
      (𝓝 (∫⁻ z, localRead (l z) (j z) m k (fun u ↦ (g (h z,x z,u) : ℝ≥0∞)) ∂p))) :
    actual p h x l j m k = (S.target : Measure _) := by
  let a := actual p h x l j m k
  have he (g : (H × (Plane × Tag A B U V)) →ᵇ ℝ≥0) : Tendsto (fun n ↦ S.eval n (fun z ↦ g z)) atTop (𝓝 (∫⁻ z, g z ∂a)) := by
    rw [lintegral_actual p hh hx hl hj m.continuous.measurable k.continuous.measurable g.continuous.measurable.coe_nnreal_ennreal]; exact stable g
  have hmass := tendsto_nhds_unique (he 1) (tendsto_live_rosters S hr hD hi hp hfin 1)
  have htot : a univ = S.target.toMeasure univ := by simpa using hmass
  have : IsFiniteMeasure a := ⟨htot ▸ measure_lt_top _ _⟩
  exact congrArg FiniteMeasure.toMeasure (identified S hr hD hi hp hfin ⟨a,inferInstance⟩ he)
omit [PseudoMetrizableSpace H] [SecondCountableTopology H] [Nonempty H] [SFinite P] in
theorem unnormalize {Λ : Measure (H × (Plane × Tag A B U V))} (hp : volume D ≠ 0) (hfin : volume D ≠ ∞)
    (h : Λ = (S.target : Measure _)) : volume D • Λ =
      (joint S.τ (crossings S.left S.right m k sep)).toMeasure.restrict (aperture D) := by
  rw [h,Screen.target,boxLaw_toMeasure hp hfin,smul_smul,ENNReal.mul_inv_cancel hp hfin,one_smul]
end Erdos101.PairAperture
