import Submission.MinimalQuotient24
import Submission.SeminormFiber24

/-! Application of extension-minimality to rational kernels, also after any
measurable rechart. Zero kernels are not assumed for boundary seminorms. -/

noncomputable section
set_option maxHeartbeats 1200000
namespace E101Kernel24
open E101Minimal24 E101QuotChart24 E101Fiber24 E101MaxFlat24 Set Function MeasureTheory Filter
open scoped MatrixGroups E101Minimal24
variable {K ι X G : Type*} [Field K] [Countable K] [Fintype ι] [DecidableEq ι] [MeasurableSpace X] {d : ℕ}

/-- This is exactly the last field of `exists_minimal_quotient`. Stationarity
of quotient flat data on any other extension can be tested by pushforward. -/
def NoFlat (T : G → X → X) (M : G → X → PGL(ι,K)) (μ : Measure X) (d : ℕ) : Prop :=
    ∀ (ξ : Measure ((X × Flat K ι d) × Submodule K (Fin d → K))) [IsProbabilityMeasure ξ],
      ξ.map (fun z => z.1.1) = μ → (∀ g, MeasurePreserving (testStep T M d g) ξ ξ) →
      ∀ᵐ z ∂ξ, z.2 = ⊥ ∨ z.2 = ⊤

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
  {μ : Measure X} {T : G → X → X} {M : G → X → PGL(ι,K)} {S : G → Y → Y} {loc : Y → X × Flat K ι d}

/-- Descent of any named quotient flat to the test space, from arbitrary
stationary extensions in any chart. The base need not be a product nor Polish. -/
theorem extension_flat (hN : NoFlat T M μ d) (hT : ∀ g, Measurable (T g)) (hM : ∀ g, Measurable (M g))
    (hS : ∀ g, MeasurePreserving (S g) ν ν) (hl : Measurable loc) (hμ : ν.map (fun y => (loc y).1) = μ)
    (hpos : ∀ g, loc ∘ S g =ᵐ[ν] qStep T M d g ∘ loc)
    {F : Y → Submodule K (Fin d → K)} (hF : Measurable F) (hcov : ∀ g, ∀ᵐ y ∂ν, F (S g y) = quotientChange M g (loc y) • F y) :
    ∀ᵐ y ∂ν, F y = ⊥ ∨ F y = ⊤ := by
  let f (y : Y) := (loc y, F y)
  have hf : Measurable f := hl.prodMk hF
  have : IsProbabilityMeasure (ν.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hmap : (ν.map f).map (fun z => z.1.1) = μ :=
    (Measure.map_map (g := fun z : (X × Flat K ι d) × Submodule K (Fin d → K) => z.1.1) (measurable_fst.comp measurable_fst) hf).trans hμ
  have hstat (g : G) : MeasurePreserving (testStep T M d g) (ν.map f) (ν.map f) := by
    apply push_preserving (hS g) hf (testStep_measurable T M d g (hT g) (hM g))
    filter_upwards [hpos g, hcov g] with y hy hz
    exact Prod.ext hy.symm hz.symm
  exact (show MeasurePreserving f ν (ν.map f) from ⟨hf,rfl⟩).quasiMeasurePreserving.ae (hN _ hmap hstat)

omit [Countable K] in
lemma ker_action {I : Type*} [Fintype I] [DecidableEq I] {a : AbsoluteValue K ℝ}
    (g : PGL(I,K)) (N : Fiber a I) : ker (projectiveAction g N) = g • ker N := by
  obtain ⟨L,rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  exact ker_move (linear L) N

/-- After any Borel change of projective frame on the quotient base, any
covariant pack of seminorms on any stationary extension has no rational kernel
at any place almost surely. The new chart is typically the finite-S synchronized
chart; it is *not* required that chart already coincided with `proj W`. -/
theorem pack_positive {P : Type*} [Countable P] (a : P → AbsoluteValue K ℝ)
    (hN : NoFlat T M μ d) (hT : ∀ g, Measurable (T g)) (hM : ∀ g, Measurable (M g))
    (hS : ∀ g, MeasurePreserving (S g) ν ν) (hl : Measurable loc) (hμ : ν.map (fun y => (loc y).1) = μ)
    (hpos : ∀ g, loc ∘ S g =ᵐ[ν] qStep T M d g ∘ loc)
    (frame : Y → PGL(d,K)) (hfr : Measurable frame)
    (N : Y → NormPack a (Fin d)) (hmark : Measurable N)
    (hc : ∀ g, ∀ᵐ y ∂ν, N (S g y) = packAction a (frame (S g y) * quotientChange M g (loc y) * (frame y)⁻¹) (N y)) :
    ∀ᵐ y ∂ν, ∀ p v, v ≠ 0 → 0 < (N y p).val v := by
  refine ae_all_iff.mpr fun p => ?_
  let flat (y : Y) := (frame y)⁻¹ • ker (N y p)
  have hf₁ : Measurable (fun y => (frame y)⁻¹) := (measurable_of_countable (fun g : PGL(d,K) => g⁻¹)).comp hfr
  have hf₂ : Measurable (fun y => ker (N y p)) := ker_measurable.comp ((measurable_pi_apply p).comp hmark)
  have hf : Measurable flat := (measurable_of_countable (fun z : PGL(d,K) × Submodule K (Fin d → K) => z.1 • z.2)).comp (hf₁.prodMk hf₂)
  have hfc (g : G) : ∀ᵐ y ∂ν, flat (S g y) = quotientChange M g (loc y) • flat y := by
    filter_upwards [hc g] with y hy
    unfold flat; rw [hy]
    change _ • ker (projectiveAction _ (N y p)) = _
    rw [ker_action, mul_smul, mul_smul, inv_smul_smul]
  filter_upwards [extension_flat hN hT hM hS hl hμ hpos hf hfc] with y hy
  have hn : flat y ≠ ⊤ := mt (map_top_iff _ _).mp (ker_ne_top _)
  have hb := hy.resolve_right hn
  apply (ker_eq_bot_iff _).mp
  have hbot (g : PGL(d,K)) : g • (⊥ : Submodule K (Fin d → K)) = ⊥ := by
    obtain ⟨L,rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g; rw [mk_smul_flat, Submodule.map_bot]
  apply smul_left_cancel (frame y)⁻¹
  simpa only [hbot] using hb

#print axioms extension_flat
#print axioms pack_positive
end E101Kernel24
