import FormalConjecturesUtil

/-! Finite-dimensional identifiability for conditional flex coefficients. -/
namespace Erdos101.FlexCollapse

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ProbabilityTheory

variable {ι α β Ω : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]

/-- Essential span, stated in the elementary dual form. -/
def AESpans (μ : Measure α) (G : α → ι → ℝ) : Prop :=
  ∀ c : ι → ℝ, (∀ᵐ a ∂μ, ∑ i, G a i * c i = 0) → c = 0

/-- A bilinear form zero on almost every sampled pair of detecting rows vanishes.
The detecting families and sampling measures may differ. -/
theorem bilinear_zero {μ : Measure α} {ν : Measure β} [SFinite ν]
    {A : α → ι → ℝ} {B : β → ι → ℝ} (hA : AESpans μ A) (hB : AESpans ν B)
    (M : ι → ι → ℝ)
    (h : ∀ᵐ z ∂μ.prod ν, ∑ i, ∑ j, A z.1 i * (B z.2 j * M i j) = 0) :
    ∀ i j, M i j = 0 := by
  have h' := Measure.ae_ae_of_ae_prod h
  have hB' : ∀ᵐ a ∂μ, (fun j => ∑ i, A a i * M i j) = 0 := by
    filter_upwards [h'] with a ha
    apply hB
    filter_upwards [ha] with b hb
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa only [mul_left_comm] using hb
  intro i j
  have hj : (fun k => M k j) = 0 := by
    apply hA
    filter_upwards [hB'] with a ha
    exact congrFun ha j
  exact congrFun hj i

def score (u : ι → ℝ) (C : Ω → ι → ℝ) (ω : Ω) : ℝ := ∑ i, u i * C ω i

theorem score_memLp {P : Measure Ω} {C : Ω → ι → ℝ}
    (hC : ∀ i, MemLp (fun ω => C ω i) 2 P) (u : ι → ℝ) : MemLp (score u C) 2 P :=
  memLp_finsetSum Finset.univ (fun i _ => (hC i).const_mul (u i))

theorem covariance_score {P : Measure Ω} [IsFiniteMeasure P] {C : Ω → ι → ℝ}
    (hC : ∀ i, MemLp (fun ω => C ω i) 2 P) (u v : ι → ℝ) :
    cov[score u C, score v C; P] =
      ∑ i, ∑ j, u i * (v j * cov[fun ω => C ω i, fun ω => C ω j; P]) := by
  unfold score
  rw [covariance_fun_sum_fun_sum (fun i => (hC i).const_mul (u i))
    (fun j => (hC j).const_mul (v j))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]

/-- At a fixed macroscopic site: pair independence of two spanning families
of projections of the *same* random vector leaves no variance. -/
theorem ae_eq_mean_of_indep_scores {μ : Measure α} {ν : Measure β} [SFinite ν]
    {A : α → ι → ℝ} {B : β → ι → ℝ} (hA : AESpans μ A) (hB : AESpans ν B)
    {P : Measure Ω} [IsProbabilityMeasure P] {C : Ω → ι → ℝ}
    (hC : ∀ i, MemLp (fun ω => C ω i) 2 P)
    (hind : ∀ᵐ z ∂μ.prod ν, IndepFun (score (A z.1) C) (score (B z.2) C) P) :
    ∀ᵐ ω ∂P, C ω = fun i => ∫ ξ, C ξ i ∂P := by
  have hcov := bilinear_zero hA hB (fun i j => cov[fun ω => C ω i,fun ω => C ω j;P]) (by
    filter_upwards [hind] with z hz
    rw [← covariance_score hC]
    exact hz.covariance_eq_zero (score_memLp hC _) (score_memLp hC _))
  apply Filter.Eventually.mono ((ae_all_iff).2 (fun i =>
    ae_eq_integral_of_variance_eq_zero (hC i) (by rw [← covariance_self]; exact hcov i i; exact (hC i).aemeasurable)))
  intro ω hω
  exact funext hω

/-- Law-level input: the pair marginal of the coefficient projections is exactly
its product, as in a transverse two-track crossing disintegration. -/
theorem ae_eq_mean_of_score_laws {μ : Measure α} {ν : Measure β} [SFinite ν]
    {A : α → ι → ℝ} {B : β → ι → ℝ} (hA : AESpans μ A) (hB : AESpans ν B)
    {P : Measure Ω} [IsProbabilityMeasure P] {C : Ω → ι → ℝ}
    (hC : ∀ i, MemLp (fun ω => C ω i) 2 P)
    (hp : ∀ᵐ z ∂μ.prod ν,
      P.map (fun ω => (score (A z.1) C ω, score (B z.2) C ω)) =
        (P.map (score (A z.1) C)).prod (P.map (score (B z.2) C))) :
    ∀ᵐ ω ∂P, C ω = fun i => ∫ ξ, C ξ i ∂P := by
  apply ae_eq_mean_of_indep_scores hA hB hC
  filter_upwards [hp] with z hz
  exact (indepFun_iff_map_prod_eq_prod_map_map (score_memLp hC _).aemeasurable
    (score_memLp hC _).aemeasurable).2 hz

/-- Two distinct abscissae with point-mass projected laws identify both coordinates. -/
theorem ae_pair_of_two {P : Measure Ω} {U V : Ω → ℝ} {t t' c c' : ℝ}
    (htt : t' ≠ t) (h : ∀ᵐ ω ∂P, t * U ω + V ω = c)
    (h' : ∀ᵐ ω ∂P, t' * U ω + V ω = c') :
    ∀ᵐ ω ∂P, (U ω, V ω) = ((c'-c)/(t'-t), c-t*((c'-c)/(t'-t))) := by
  filter_upwards [h,h'] with ω h₁ h₂
  have hu : U ω = (c'-c)/(t'-t) := (eq_div_iff (sub_ne_zero.2 htt)).2 (by linarith)
  exact Prod.ext hu (by dsimp; rw [← hu]; linarith)

/-- A family of deterministic projections over *any* nonzero atomless abscissa law
makes the underlying probability law a Dirac mass. -/
theorem dirac_of_ae_projections {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} (τ : Measure ℝ) [NeZero τ] [NullSingletonClass τ]
    (h : ∀ᵐ t ∂τ, ∃ c : ℝ, ∀ᵐ ω ∂P, t * U ω + V ω = c) :
    ∃ q : ℝ × ℝ, P.map (fun ω => (U ω, V ω)) = Measure.dirac q := by
  obtain ⟨t,c,hc⟩ := h.exists
  obtain ⟨s,hs,c',hc'⟩ := ((τ.ae_ne t).and h).exists
  refine ⟨((c' - c) / (s - t), c - t * ((c' - c) / (s - t))), ?_⟩
  rw [Measure.map_congr (ae_pair_of_two hs hc hc'), Measure.map_const]
  simp

section Kernels

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]

/-- The law of a jointly measurable score `f(z,ω)` when the independent coefficient
sample is drawn from `P`, for every fixed type `z`. -/
noncomputable def scoreLaw (P : Measure Ω) [SFinite P] (f : Z × Ω → Y)
    (hf : Measurable f) : Kernel Z Y where
  toFun z := P.map (fun ω => f (z,ω))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ (fun S hS => ?_)
    have hm (z : Z) : Measurable (fun ω => f (z, ω)) := hf.comp measurable_prodMk_left
    simp_rw [Measure.map_apply (hm _) hS]
    exact measurable_measure_prodMk_left (hf hS)

instance {P : Measure Ω} [IsProbabilityMeasure P] {f : Z × Ω → Y} (hf : Measurable f) :
    IsMarkovKernel (scoreLaw P f hf) :=
  ⟨fun z => Measure.isProbabilityMeasure_map
    (show AEMeasurable (fun ω => f (z,ω)) P from (hf.comp measurable_prodMk_left).aemeasurable)⟩

theorem compProd_scoreLaw (Λ : Measure Z) [SFinite Λ] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Z × Ω → Y) (hf : Measurable f) :
    Λ ⊗ₘ (scoreLaw P f hf) = (Λ.prod P).map (fun z => (z.1, f z)) := by
  ext S hS
  rw [Measure.compProd_apply hS, Measure.map_apply (measurable_fst.prodMk hf) hS,
    Measure.prod_apply ((measurable_fst.prodMk hf) hS)]
  apply lintegral_congr
  intro z
  change P.map (fun ω => f (z,ω)) (Prod.mk z ⁻¹' S) = _
  have hfz : Measurable (fun ω => f (z,ω)) := hf.comp measurable_prodMk_left
  rw [Measure.map_apply hfz (measurable_prodMk_left hS)]
  rfl

/-- Pair projection determinism starting with the *joint*, weighted exceptional-type law,
without postulating pair independences on individual probability-zero fibers. `Λ`
can include e.g. the strictly positive angle determinant of two slope slots. -/
theorem ae_eq_mean_of_compProd {μ : Measure α} {ν : Measure β} [SFinite ν]
    {A : α → ι → ℝ} {B : β → ι → ℝ} (hA : AESpans μ A) (hB : AESpans ν B)
    {P : Measure Ω} [IsProbabilityMeasure P] {C : Ω → ι → ℝ}
    (hC : ∀ i, MemLp (fun ω => C ω i) 2 P)
    {Λ : Measure (α × β)} [IsFiniteMeasure Λ] (hΛ : μ.prod ν ≪ Λ)
    {K L : Kernel (α × β) ℝ} [IsMarkovKernel K] [IsMarkovKernel L]
    (hF : Measurable (fun z : (α × β) × Ω =>
      (score (A z.1.1) C z.2, score (B z.1.2) C z.2)))
    (hj : (Λ.prod P).map (fun z => (z.1,score (A z.1.1) C z.2,score (B z.1.2) C z.2)) =
      Λ ⊗ₘ (K ×ₖ L)) :
    ∀ᵐ ω ∂P, C ω = fun i => ∫ ξ, C ξ i ∂P := by
  let F (z : (α × β) × Ω) := (score (A z.1.1) C z.2,score (B z.1.2) C z.2)
  have hkl := hΛ.ae_le <| Kernel.ae_eq_of_compProd_eq ((compProd_scoreLaw Λ P F hF).trans hj)
  apply ae_eq_mean_of_score_laws hA hB hC
  filter_upwards [hkl] with z hz
  change P.map (fun ω => F (z,ω)) = (K ×ₖ L) z at hz
  rw [Kernel.prod_apply] at hz
  have hm : Measurable (fun ω => F (z,ω)) := hF.comp measurable_prodMk_left
  have hfst := congrArg (Measure.map Prod.fst) hz
  have hsnd := congrArg (Measure.map Prod.snd) hz
  simp only [Measure.map_map measurable_fst hm, Measure.map_fst_prod,
    Measure.map_map measurable_snd hm, Measure.map_snd_prod, measure_univ, one_smul] at hfst hsnd
  rw [← hfst, ← hsnd] at hz
  exact hz

end Kernels

section OpenPatch

/-- The coordinate change from (intercept,time) to (time,height) at fixed slope. -/
theorem shear_preserves (m : ℝ) : MeasurePreserving
    (fun st : ℝ × ℝ => (st.2,m * st.2 + st.1))
    ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  exact ((MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun (t s : ℝ) => m*t + s) (by unfold Function.uncurry; fun_prop)
    (Eventually.of_forall fun t => map_add_left_eq_self volume (m*t))).comp Measure.measurePreserving_swap

/-- For a fixed line type, data at a.e. planar macro-site can be disintegrated along
`t ↦ (t, m*t+s)`. Any open patch meeting the line, even away from its intercept,
gives enough abscissae to pin down the two random scalar components jointly. -/
theorem dirac_on_open_patch (m : ℝ) {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (P : ℝ → Measure (ℝ × ℝ)) [∀ s, IsProbabilityMeasure (P s)]
    (h : ∀ᵐ x ∂(volume : Measure ℝ).prod volume, x ∈ D →
      ∃ c : ℝ, ∀ᵐ w ∂P (x.2 - m * x.1), x.1 * w.1 + w.2 = c) :
    ∀ᵐ s ∂volume, (∃ t, (t,m*t+s) ∈ D) → ∃ q, P s = Measure.dirac q := by
  have hs := (shear_preserves m).quasiMeasurePreserving.ae h
  have hf : ∀ᵐ s ∂volume, ∀ᵐ t ∂volume, (t,m*t+s) ∈ D →
      ∃ c : ℝ, ∀ᵐ w ∂P s, t * w.1 + w.2 = c := by
    simpa using Measure.ae_ae_of_ae_prod hs
  filter_upwards [hf] with s hst
  intro hnon
  let J := {t : ℝ | (t, m*t+s) ∈ D}
  have hJ : IsOpen J := hD.preimage (f := fun t : ℝ => (t,m*t+s)) (by fun_prop)
  have : NeZero ((volume : Measure ℝ).restrict J) := by
    exact ⟨fun he => hJ.measure_ne_zero volume hnon ((Measure.restrict_eq_zero.1 he))⟩
  have ht : ∀ᵐ t ∂volume.restrict J, ∃ c : ℝ, ∀ᵐ w ∂P s, t * w.1 + w.2 = c :=
    (ae_restrict_iff' hJ.measurableSet).2 hst
  obtain ⟨q,hq⟩ := dirac_of_ae_projections (U := Prod.fst) (V := Prod.snd) (volume.restrict J) ht
  exact ⟨q, by simpa using hq⟩

/-- Kernel-valued version: extract the *measurable* profile of the two components
as their barycentre. No measurable choice of the constants `c` on lines is needed. -/
theorem measurable_profiles {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (m : A → ℝ) {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (P : Kernel (A × ℝ) (ℝ × ℝ)) [IsMarkovKernel P]
    (h : ∀ᵐ a ∂μ, ∀ᵐ x ∂(volume : Measure ℝ).prod volume, x ∈ D →
      ∃ c : ℝ, ∀ᵐ w ∂P (a,x.2 - m a * x.1), x.1 * w.1 + w.2 = c) :
    ∃ profile : A × ℝ → ℝ × ℝ, Measurable profile ∧
      ∀ᵐ a ∂μ, ∀ᵐ s ∂volume, (∃ t, (t,m a*t+s) ∈ D) →
        P (a,s) = Measure.dirac (profile (a,s)) := by
  refine ⟨fun z => ∫ w, w ∂P z, stronglyMeasurable_id.integral_kernel.measurable, ?_⟩
  filter_upwards [h] with a ha
  filter_upwards [dirac_on_open_patch (m a) hD (fun s => P (a,s)) ha] with s hs
  intro ht
  obtain ⟨q,hq⟩ := hs ht
  rw [hq, integral_dirac]

end OpenPatch

section Events

variable {E σ : Type*} [MeasurableSpace E] [MeasurableSpace σ] {ρ : Measure E}
    {G : σ → ι → ℝ} {m : σ → ℝ} {slots : Fin 4 → E → σ}

/-- Coordinate-by-coordinate interpolation on each marked quartet. -/
def EventFlexes (ρ : Measure E) (slots : Fin 4 → E → σ) (m : σ → ℝ) (G : σ → ι → ℝ) : Prop :=
  ∀ᵐ e ∂ρ, ∀ k, ∃ p q : ℝ, ∀ s, G (slots s e) k = p + q * m (slots s e)

/-- Once all four slot rows together detect every coefficient, any two distinct
sibling slopes suffice. This does not require independence of sibling marks. -/
theorem aeSpans_two (hflex : EventFlexes ρ slots m G)
    (hfull : ∀ c : ι → ℝ, (∀ᵐ e ∂ρ, ∀ s, ∑ k, G (slots s e) k * c k = 0) → c = 0)
    (i j : Fin 4) (hi : AEMeasurable (slots i) ρ) (hj : AEMeasurable (slots j) ρ)
    (hij : ∀ᵐ e ∂ρ, m (slots i e) ≠ m (slots j e)) :
    AESpans (ρ.map (slots i) + ρ.map (slots j)) G := by
  intro c h
  obtain ⟨h₁,h₂⟩ := ae_add_measure_iff.1 h
  apply hfull
  filter_upwards [hflex,hij,ae_of_ae_map hi h₁,ae_of_ae_map hj h₂] with e he hm he₁ he₂
  choose a b hab using he
  have hval (s) : ∑ k, G (slots s e) k * c k =
      (∑ k, a k * c k) + (∑ k, b k * c k) * m (slots s e) := by
    simp only [hab, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hval] at he₁ he₂
  have hb : (∑ k, b k * c k) = 0 := by
    have hmul : (∑ k, b k * c k) * (m (slots i e) - m (slots j e)) = 0 := by linarith
    exact (mul_eq_zero.1 hmul).resolve_right (sub_ne_zero.2 hm)
  intro s
  rw [hval,hb,zero_mul,add_zero]
  simpa [hb] using he₁

end Events

#print axioms ae_eq_mean_of_score_laws
#print axioms dirac_of_ae_projections
#print axioms aeSpans_two
#print axioms measurable_profiles
#print axioms ae_eq_mean_of_compProd

end Erdos101.FlexCollapse
