import Mathlib

/-!
# Local compactness of circle averaging on real L²

We use the plane `ℂ` as a *real* measure space. Localization is on the input:
zero outside a fixed compact window, with the output still measured in the full
plane L² norm. The adjoint form restricts the output instead; neither result
asserts compactness of the full-plane translation-invariant operator.

Main results in namespace `CircleCompact15`:

* `unitCircle_ae`: the bounded operator is mathlib’s radius-one `Real.circleAverage` a.e.
* `compact_unitCircle_from_window`, `compact_unitCircle_into_window`,
  `compact_unitCircle_cutoff`, `compact_unitCircleOn`: input, output, multiplier,
  and finite-domain forms of localized compactness.
* `inner_average_eq_zero_iff_of_rep`, `unitCircleOn_pairing_tendsto`: the a.e.
  unit-edge constraint and weak-limit continuity of the local collision energy.

The generic part (`compact_local_of_energy`, `compact_local_of_selfAdjoint_sq`,
`compact_average_local`) uses L¹ approximation, compactness of translated L²
kernels over a compact window, and a Gram estimate. The last section discharges
the concrete two-step AC hypothesis by a two-angle Jacobian calculation.
-/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace

namespace CircleCompact15

section Compact

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A compact controlling operator yields compactness of `A` via a quadratic
estimate. In particular it suffices that `A* A` is compact. -/
theorem compact_of_gram_bound (A : E →L[ℝ] F) (S : E →L[ℝ] G)
    (hS : IsCompactOperator S) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖A x‖ ^ 2 ≤ C * ‖x‖ * ‖S x‖) : IsCompactOperator A := by
  classical
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall A.toLinearMap zero_lt_one).2
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let δ := ε ^ 2 / (2*C + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s, hs, hfin, hnet⟩ := exists_finite_cover_balls_of_isCompact_closure
    (hS.isCompact_closure_image_closedBall 1) hδ
  choose v hv hv' using fun y : s => hs y.2
  refine ⟨Set.range (fun y : s => A (v y)), ?_, ?_⟩
  · let _ := hfin.fintype; exact finite_range _
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hnet (mem_image_of_mem _ hx))
  let i : s := ⟨y, hy⟩
  refine mem_iUnion₂.mpr ⟨_, ⟨i, rfl⟩, ?_⟩
  change dist (A x) (A (v i)) < ε
  rw [dist_eq_norm, ← map_sub]
  have h1 : ‖x - v i‖ ≤ 2 := (norm_sub_le ..).trans (by
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    have hv₁ : ‖v i‖ ≤ 1 := by simpa using hv i
    linarith)
  have h2 : ‖S (x - v i)‖ < δ := by
    have hi : S (v i) = y := hv' i
    rw [map_sub, ← dist_eq_norm, hi]; exact hxy
  have h3 : ‖A (x-v i)‖ ^ 2 ≤ (2*C) * δ := (h _).trans (by
    rw [mul_comm 2 C]; gcongr)
  have h4 : (2*C+1) * δ = ε^2 := by dsimp [δ]; field_simp
  nlinarith [norm_nonneg (A (x-v i))]

/-- Norm limits of compact approximants, in epsilon form. -/
theorem compact_of_approx (A : E →L[ℝ] F)
    (h : ∀ ε > (0 : ℝ), ∃ S : E →L[ℝ] F, IsCompactOperator S ∧ ‖A-S‖ ≤ ε) :
    IsCompactOperator A := by
  have hc : IsClosed {S : E →L[ℝ] F | IsCompactOperator S} :=
    isClosed_setOfPred_isCompactOperator
  apply hc.closure_subset
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨S, hS, hAS⟩ := h _ (half_pos hε)
  exact ⟨S, hS, by rw [dist_eq_norm]; exact hAS.trans_lt (half_lt_self hε)⟩

end Compact

section Kernel

variable {X E H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 500000 in
/-- If `A f` is an integral of vectors from a fixed totally bounded family
against scalar coefficients of uniformly bounded L¹ norm, then `A` is compact.
No smoothness of the coefficients is required. -/
theorem compact_of_vector_kernel (A : E →L[ℝ] H) (v : X → H) (w : E → X → ℝ)
    (B : Set X) (hv : TotallyBounded (v '' B))
    (hwB : ∀ f, ∀ᵐ x ∂μ, x ∉ B → w f x = 0)
    (hi : ∀ f, Integrable (w f) μ) (hvi : ∀ f, Integrable (fun x => w f x • v x) μ)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ f, ∫ x, ‖w f x‖ ∂μ ≤ C * ‖f‖)
    (hA : ∀ f, A f = ∫ x, w f x • v x ∂μ) : IsCompactOperator A := by
  classical
  apply compact_of_approx
  intro ε hε
  let δ := ε / (C + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨s, hfin, hnet⟩ := Metric.totallyBounded_iff.mp hv δ hδ
  let V := Submodule.span ℝ s
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hfin
  let P := V.starProjection
  let R := ContinuousLinearMap.id ℝ H - P
  have hR (x) (hx : x ∈ B) : ‖R (v x)‖ ≤ δ := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hnet (mem_image_of_mem _ hx))
    change ‖v x - V.starProjection (v x)‖ ≤ δ
    rw [Submodule.starProjection_minimal]
    have hy' : ‖v x - y‖ ≤ δ := by simpa [dist_eq_norm] using (mem_ball.mp hxy).le
    exact (ciInf_le ⟨0, by simp [lowerBounds]⟩ (⟨y, Submodule.subset_span hy⟩ : V)).trans hy'
  have hP : IsCompactOperator P :=
    (isCompactOperator_of_locallyCompactSpace_dom V.orthogonalProjectionOnto).clm_comp V.subtypeL
  refine ⟨P.comp A, hP.comp_clm A, ?_⟩
  apply (A - P.comp A).opNorm_le_bound hε.le
  intro f
  change ‖R (A f)‖ ≤ ε * ‖f‖
  rw [hA, ← R.integral_comp_comm (hvi f)]
  calc
    _ ≤ ∫ x, ‖w f x‖ * δ ∂μ := by
      apply norm_integral_le_of_norm_le ((hi f).norm.mul_const δ)
      filter_upwards [hwB f] with x hx
      rw [map_smul, norm_smul]
      by_cases hxb : x ∈ B
      · exact mul_le_mul_of_nonneg_left (hR x hxb) (norm_nonneg _)
      · simp [hx hxb]
    _ = (∫ x, ‖w f x‖ ∂μ) * δ := integral_mul_const _ _
    _ ≤ (C * ‖f‖) * δ := by gcongr; exact hw f
    _ ≤ ε * ‖f‖ := by
      have hδ' : (C+1)*δ = ε := by dsimp [δ]; field_simp
      rw [mul_right_comm]; gcongr; linarith

end Kernel

/-- The real Hilbert space on the plane, with planar Lebesgue measure. -/
abbrev PlaneL2 := Lp ℝ 2 (volume : Measure ℂ)

/-- Translation by `u` in convolution convention: `f(x-u)`. -/
def translate (u : ℂ) : PlaneL2 →ₗᵢ[ℝ] PlaneL2 :=
  Lp.compMeasurePreservingₗᵢ ℝ ((-u) + ·) (measurePreserving_add_left volume (-u))

theorem translate_ae (u : ℂ) (f : PlaneL2) :
    ⇑(translate u f) =ᵐ[volume] fun x => f (-u + x) := Lp.coeFn_compMeasurePreserving f _

theorem continuous_translate (f : PlaneL2) : Continuous (fun u => translate u f) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  change Continuous (fun u : ℂ => DomAddAct.mk (-u) +ᵥ f)
  exact (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const

theorem translate_translate (u v : ℂ) (f : PlaneL2) :
    translate u (translate v f) = translate (u+v) f := by
  change DomAddAct.mk (-u) +ᵥ DomAddAct.mk (-v) +ᵥ f = DomAddAct.mk (-(u+v)) +ᵥ f
  rw [← add_vadd, neg_add_rev, DomAddAct.mk_add]

@[simp] theorem translate_zero (f : PlaneL2) : translate 0 f = f := by
  change DomAddAct.mk (-(0:ℂ)) +ᵥ f = f
  simp

/-- Convolution by an L¹ density (a Bochner integral in L², hence independent
of representatives of the L² input). -/
private theorem kernel_integrable {k : ℂ → ℝ} (hk : Integrable k) (f : PlaneL2) :
    Integrable (fun u => k u • translate u f) :=
  hk.smul_bdd ‖f‖ (continuous_translate f).aestronglyMeasurable
    (ae_of_all _ fun u => (translate u).norm_map f |>.le)

def convolution (k : ℂ → ℝ) (hk : Integrable k) : PlaneL2 →L[ℝ] PlaneL2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ u, k u • translate u f
      map_add' := fun f g => by
        simp only [map_add, smul_add, integral_add (kernel_integrable hk f) (kernel_integrable hk g)]
      map_smul' := fun c f => by
        simp only [map_smul, RingHom.id_apply, smul_comm (k _) c, integral_smul] }
    (∫ u, ‖k u‖) fun f => by
      simpa [norm_smul, integral_mul_const] using
        (norm_integral_le_integral_norm (fun u => k u • translate u f))

@[simp] theorem convolution_apply (k : ℂ → ℝ) (hk : Integrable k) (f : PlaneL2) :
    convolution k hk f = ∫ u, k u • translate u f := rfl

/-- Young's L¹-to-operator-norm bound, in difference form. -/
theorem norm_convolution_sub_le {k l : ℂ → ℝ} (hk : Integrable k) (hl : Integrable l) :
    ‖convolution k hk - convolution l hl‖ ≤ ∫ u, ‖k u - l u‖ := by
  apply (convolution k hk - convolution l hl).opNorm_le_bound (integral_nonneg fun _ => norm_nonneg _)
  intro f
  simp only [sub_apply, convolution_apply, ← integral_sub (kernel_integrable hk f)
    (kernel_integrable hl f), ← sub_smul]
  simpa [norm_smul, integral_mul_const] using
    (norm_integral_le_integral_norm (fun u => (k u-l u) • translate u f))

private theorem inner_translate {b f : PlaneL2} {b₀ : ℂ → ℝ} (hb : ⇑b =ᵐ[volume] b₀) (u : ℂ) :
    ⟪b, translate u f⟫ = ∫ y, f y * b₀ (u + y) := by
  calc
    _ = ∫ x, f (-u+x) * b₀ x := by
      rw [L2.inner_def]; apply integral_congr_ae
      filter_upwards [translate_ae u f, hb] with x hx hx'
      simp [hx, hx', RCLike.inner_apply]
    _ = _ := by simpa using
      (integral_add_left_eq_self (μ := volume) (fun x => f (-u+x) * b₀ x) u).symm

/-- Fubini exchanges the scalar weights and the translated vectors for inputs
in L¹ ∩ L². The integrals below take their values in plane L². -/
theorem convolution_comm (k f : PlaneL2) (hk : Integrable (⇑k)) (hf : Integrable (⇑f)) :
    convolution k hk f = convolution f hf k := by
  apply (Lp.boundedContinuousFunction_dense ℝ (volume : Measure ℂ) (p := 2) (by norm_num)).eq_of_inner_left ℝ
  intro b hb
  obtain ⟨b₀, hb₀⟩ := Lp.mem_boundedContinuousFunction_iff.mp hb
  have hb' : ⇑b =ᵐ[volume] (b₀ : ℂ → ℝ) := by
    change ⇑(b.1) =ᵐ[volume] _
    rw [← hb₀]; exact b₀.toContinuousMap.coeFn_toAEEqFun _
  have calcInner (k f : PlaneL2) (hk : Integrable (⇑k)) :
      ⟪convolution k hk f, b⟫ = ∫ u, ∫ y, b₀ (u+y) * (k u * f y) := by
    rw [real_inner_comm, convolution_apply, ← integral_inner (kernel_integrable hk f)]
    apply integral_congr_ae; filter_upwards with u
    rw [real_inner_smul_right, inner_translate hb', ← integral_const_mul]
    apply integral_congr_ae; filter_upwards with y; ring
  have hint : Integrable (fun p : ℂ × ℂ => b₀ (p.1+p.2) * (k p.1 * f p.2)) (volume.prod volume) :=
    (hk.mul_prod hf).bdd_mul (by fun_prop) (ae_of_all _ fun p => b₀.norm_coe_le_norm _)
  rw [calcInner k f hk, calcInner f k hf, integral_integral_swap (f := fun u y => b₀ (u+y) * (k u * f y)) hint]
  apply integral_congr_ae; filter_upwards with y
  apply integral_congr_ae; filter_upwards with u
  rw [add_comm u y, mul_comm (k u) (f y)]

/-- `SupportedIn B f` concerns an a.e. class, not the pointwise support of an
arbitrarily chosen representative. -/
def SupportedIn (B : Set ℂ) (f : PlaneL2) : Prop := ∀ᵐ x ∂volume, x ∉ B → f x = 0

private theorem supported_indicator {B : Set ℂ} {f : PlaneL2} (hf : SupportedIn B f) :
    B.indicator (⇑f) =ᵐ[volume] ⇑f := by
  filter_upwards [hf] with x hx
  by_cases h : x ∈ B <;> simp [h, hx]

theorem SupportedIn.integrable {B : Set ℂ} (hB : IsCompact B) {f : PlaneL2}
    (hf : SupportedIn B f) : Integrable (⇑f) :=
  ((integrable_indicator_iff hB.measurableSet).mpr
    (integrableOn_Lp_of_measure_ne_top f (by norm_num) hB.measure_lt_top.ne)).congr (supported_indicator hf)

private theorem supported_L1_bound {B : Set ℂ} (hB : IsCompact B) {f : PlaneL2}
    (hf : SupportedIn B f) :
    (∫ x, ‖f x‖) ≤ ‖indicatorConstLp (μ := volume) 2 hB.measurableSet hB.measure_lt_top.ne (1 : ℝ)‖ * ‖f‖ := by
  let g : PlaneL2 := (Lp.memLp f).norm.toLp (fun x => ‖f x‖)
  have hg : ⇑g =ᵐ[volume] fun x => ‖f x‖ := MemLp.coeFn_toLp _
  have hi : B.indicator (⇑g) =ᵐ[volume] fun x => ‖f x‖ := by
    filter_upwards [hf, hg] with x hx hx'
    by_cases h : x ∈ B <;> simp [h, hx', hx]
  have hgn : ‖g‖ = ‖f‖ := by rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  rw [← integral_congr_ae hi, integral_indicator hB.measurableSet,
    ← L2.inner_indicatorConstLp_one hB.measurableSet hB.measure_lt_top.ne, ← hgn]
  exact real_inner_le_norm _ _

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- L¹ convolution is compact after *input* localization. `J` can be a window
multiplier, or the inclusion of a subspace of supported inputs. No compactness
of the translation orbit of the L² unit ball is assumed. -/
theorem compact_convolution_local {B : Set ℂ} (hB : IsCompact B) (J : E →L[ℝ] PlaneL2)
    (hJ : ∀ f, SupportedIn B (J f)) (k : ℂ → ℝ) (hk : Integrable k) :
    IsCompactOperator ((convolution k hk).comp J) := by
  apply compact_of_approx
  intro ε hε
  let η := ε / (‖J‖ + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨l, hlc, herr, hl, hli⟩ := hk.exists_hasCompactSupport_integral_sub_le hη
  let v : PlaneL2 := (hl.memLp_of_hasCompactSupport (p := 2) hlc).toLp l
  have hv : ⇑v =ᵐ[volume] l := MemLp.coeFn_toLp _
  have hvi : Integrable (⇑v) := hli.congr hv.symm
  have hcomm (f : E) : convolution l hli (J f) = ∫ x, (J f) x • translate x v := by
    have heq : convolution l hli (J f) = convolution v hvi (J f) := by
      simp only [convolution_apply]; apply integral_congr_ae
      filter_upwards [hv] with x hx; rw [hx]
    exact heq.trans (convolution_comm v (J f) hvi ((hJ f).integrable hB))
  refine ⟨(convolution l hli).comp J, ?_, ?_⟩
  · apply compact_of_vector_kernel _ (fun x => translate x v) (fun f x => J f x) B
      (hB.image (continuous_translate v)).totallyBounded hJ (fun f => (hJ f).integrable hB)
      (fun f => kernel_integrable ((hJ f).integrable hB) v) (C :=
      ‖indicatorConstLp (μ := volume) 2 hB.measurableSet hB.measure_lt_top.ne (1 : ℝ)‖ * ‖J‖) (by positivity) _ hcomm
    intro f
    rw [mul_assoc]
    exact (supported_L1_bound hB (hJ f)).trans (mul_le_mul_of_nonneg_left (J.le_opNorm _) (norm_nonneg _))
  · rw [← ContinuousLinearMap.sub_comp]
    calc
      _ ≤ ‖convolution k hk - convolution l hli‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le ..
      _ ≤ η * ‖J‖ := by gcongr; exact (norm_convolution_sub_le hk hli).trans herr
      _ ≤ ε := by
        have : η * (‖J‖+1) = ε := by dsimp [η]; field_simp
        linarith

/-- Local compactness from the matrix-coefficient identity for `T* T`.
This applies in particular to self-adjoint circle averaging with `T² = k ∗`. -/
theorem compact_local_of_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {B : Set ℂ} (hB : IsCompact B) (J : E →L[ℝ] PlaneL2)
    (hJ : ∀ f, SupportedIn B (J f)) (T : PlaneL2 →L[ℝ] H) (k : ℂ → ℝ) (hk : Integrable k)
    (h : ∀ f : PlaneL2, ‖T f‖ ^ 2 = ⟪f, convolution k hk f⟫) :
    IsCompactOperator (T.comp J) := by
  apply compact_of_gram_bound _ _ (compact_convolution_local hB J hJ k hk) (norm_nonneg J)
  intro f
  change ‖T (J f)‖ ^ 2 ≤ ‖J‖ * ‖f‖ * ‖convolution k hk (J f)‖
  rw [h]
  exact (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right (J.le_opNorm f) (norm_nonneg _))

end Local

section Average

private theorem translate_integrable (σ : Measure ℂ) [IsFiniteMeasure σ] (f : PlaneL2) :
    Integrable (fun u => translate u f) σ :=
  Integrable.of_bound (continuous_translate f).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun u => ((translate u).norm_map _).le)

/-- The averaging operator of a finite displacement law. In particular, with
the normalized unit-circle law this is the unit-circle average on real L². -/
def average (σ : Measure ℂ) [IsFiniteMeasure σ] : PlaneL2 →L[ℝ] PlaneL2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ u, translate u f ∂σ
      map_add' := fun f g => by
        simp only [map_add, integral_add (translate_integrable σ f) (translate_integrable σ g)]
      map_smul' := fun c f => by simp only [map_smul, integral_smul, RingHom.id_apply] }
    (σ.real univ) fun f => by
      simpa [mul_comm] using norm_integral_le_of_norm_le_const (μ := σ)
        (f := fun u => translate u f) (ae_of_all _ fun u => ((translate u).norm_map f).le)

@[simp] theorem average_apply (σ : Measure ℂ) [IsFiniteMeasure σ] (f : PlaneL2) :
    average σ f = ∫ u, translate u f ∂σ := rfl

/-- Pointwise test-function formula, for use with indicator functions and
coloring energies. It does not evaluate an L² class at any prescribed point. -/
theorem inner_average (σ : Measure ℂ) [IsFiniteMeasure σ] (g f : PlaneL2) :
    ⟪g, average σ f⟫ = ∫ u, ∫ x, f x * g (u+x) ∂volume ∂σ := by
  rw [average_apply, ← integral_inner (translate_integrable σ f)]
  exact integral_congr_ae (ae_of_all _ fun u => inner_translate EventuallyEq.rfl u)

private theorem setIntegral_norm_le {s : Set ℂ} (hs : MeasurableSet s) (hμ : volume s ≠ ∞) (f : PlaneL2) :
    ∫ x in s, ‖f x‖ ≤ ‖indicatorConstLp (μ := volume) 2 hs hμ (1 : ℝ)‖ * ‖f‖ := by
  let g : PlaneL2 := (Lp.memLp f).norm.toLp (fun x => ‖f x‖)
  have hg : ⇑g =ᵐ[volume] (fun x => ‖f x‖) := MemLp.coeFn_toLp _
  have hgn : ‖g‖ = ‖f‖ := by rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]
  rw [← integral_congr_ae (ae_restrict_of_ae hg), ← L2.inner_indicatorConstLp_one hs hμ, ← hgn]
  exact real_inner_le_norm _ _

/-- Identification of the Bochner average with pointwise averaging a.e.
The displacement integral need not describe the value at *every* center. -/
theorem average_ae (σ : Measure ℂ) [IsFiniteMeasure σ] (f : PlaneL2) :
    ⇑(average σ f) =ᵐ[volume] fun x => ∫ u, f (-u+x) ∂σ := by
  let F : ℂ × ℂ → ℝ := fun p => f (-p.1+p.2)
  have hm : StronglyMeasurable F := (Lp.stronglyMeasurable f).comp_measurable (by fun_prop)
  have hint (s : Set ℂ) (hs : MeasurableSet s) (hμ : volume s < ∞) :
      Integrable F (σ.prod (volume.restrict s)) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun u => (integrableOn_Lp_of_measure_ne_top (translate u f) (by norm_num) hμ.ne).congr
      (ae_restrict_of_ae (translate_ae u f))), ?_⟩
    apply Integrable.of_bound hm.norm.integral_prod_right'.aestronglyMeasurable
      (‖indicatorConstLp (μ := volume) 2 hs hμ.ne (1 : ℝ)‖ * ‖f‖)
    filter_upwards with u
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have heq : (fun x => ‖translate u f x‖) =ᵐ[volume.restrict s] (fun x => ‖F (u,x)‖) :=
      ae_restrict_of_ae ((translate_ae u f).fun_comp norm)
    rw [← integral_congr_ae heq]
    simpa using setIntegral_norm_le hs hμ.ne (translate u f)
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hμ => integrableOn_Lp_of_measure_ne_top _ (by norm_num) hμ.ne)
    (fun s hs hμ => (hint s hs hμ).integral_prod_right)
  intro s hs hμ
  rw [← L2.inner_indicatorConstLp_one hs hμ.ne, average_apply, ← integral_inner (translate_integrable σ f),
    ← integral_integral_swap (f := fun u x => F (u,x)) (hint s hs hμ)]
  apply integral_congr_ae; filter_upwards with u
  rw [L2.inner_indicatorConstLp_one]; exact integral_congr_ae (ae_restrict_of_ae (translate_ae u f))

/-- Zero collision energy is the geometric a.e. avoidance constraint. `G,F`
can be *any Borel representatives* of `g,f`, so the caller need not convert
pointwise coloring data to the canonical representatives of L² classes. -/
theorem inner_average_eq_zero_iff_of_rep (σ : Measure ℂ) [IsFiniteMeasure σ]
    (g f : PlaneL2) {G F : ℂ → ℝ} (hmG : Measurable G) (hmF : Measurable F)
    (heG : ⇑g =ᵐ[volume] G) (heF : ⇑f =ᵐ[volume] F)
    (hG : ∀ᵐ x ∂volume, 0 ≤ G x) (hF : ∀ᵐ x ∂volume, 0 ≤ F x) :
    ⟪g, average σ f⟫ = 0 ↔ ∀ᵐ x ∂volume, ∀ᵐ u ∂σ, G x * F (x-u) = 0 := by
  let q (u : ℂ) := ⟪g, translate u f⟫
  have hen (u : ℂ) : (fun x => ⟪g x, translate u f x⟫) =ᵐ[volume] (fun x => G x * F (x-u)) := by
    filter_upwards [heG, translate_ae u f, (measurePreserving_add_left volume (-u)).quasiMeasurePreserving.ae_eq_comp heF]
      with x hx hy hz
    change f (-u+x) = F (-u+x) at hz
    simp [hx, hy, hz, sub_eq_add_neg, add_comm x (-u), RCLike.inner_apply, mul_comm]
  have hnon (u : ℂ) : ∀ᵐ x ∂volume, 0 ≤ G x * F (x-u) := by
    filter_upwards [hG, (measurePreserving_add_left volume (-u)).quasiMeasurePreserving.tendsto_ae.eventually hF]
      with x hx hy
    exact mul_nonneg hx (by simpa [sub_eq_add_neg, add_comm] using hy)
  have hqn (u : ℂ) : 0 ≤ q u := by
    dsimp only [q]; rw [L2.inner_def, integral_congr_ae (hen u)]; exact integral_nonneg_of_ae (hnon u)
  have hq : Integrable q σ := Integrable.of_bound
    (continuous_const.inner (𝕜 := ℝ) (f := fun _ => g) (continuous_translate f)).aestronglyMeasurable
    (‖g‖ * ‖f‖) (ae_of_all _ fun u => by simpa [q] using norm_inner_le_norm (𝕜 := ℝ) g (translate u f))
  have he (u : ℂ) : q u = 0 ↔ ∀ᵐ x ∂volume, G x * F (x-u) = 0 := by
    dsimp only [q]; rw [L2.inner_def, integral_congr_ae (hen u)]
    exact integral_eq_zero_iff_of_nonneg_ae (hnon u) ((L2.integrable_inner (𝕜 := ℝ) g _).congr (hen u))
  calc
    _ ↔ (∫ u, q u ∂σ) = 0 := by rw [average_apply, ← integral_inner (translate_integrable σ f)]
    _ ↔ ∀ᵐ u ∂σ, q u = 0 := integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hqn) hq
    _ ↔ ∀ᵐ u ∂σ, ∀ᵐ x ∂volume, G x * F (x-u) = 0 := eventually_congr (ae_of_all _ he)
    _ ↔ _ := Measure.ae_ae_comm (measurableSet_eq_fun (hmG.comp measurable_snd |>.mul
      (hmF.comp (measurable_snd.sub measurable_fst))) measurable_const)

theorem inner_average_eq_zero_iff (σ : Measure ℂ) [IsFiniteMeasure σ] (g f : PlaneL2)
    (hg : ∀ᵐ x ∂volume, 0 ≤ g x) (hf : ∀ᵐ x ∂volume, 0 ≤ f x) :
    ⟪g, average σ f⟫ = 0 ↔ ∀ᵐ x ∂volume, ∀ᵐ u ∂σ, g x * f (x-u) = 0 :=
  inner_average_eq_zero_iff_of_rep σ g f (Lp.stronglyMeasurable g).measurable (Lp.stronglyMeasurable f).measurable
    EventuallyEq.rfl EventuallyEq.rfl hg hf

/-- The law of the displacement in the Gram operator (second minus first).
This version works for nonsymmetric measures too. -/
def differenceLaw (σ : Measure ℂ) : Measure ℂ := (σ.prod σ).map (fun p => p.2 - p.1)

instance (σ : Measure ℂ) [IsFiniteMeasure σ] : IsFiniteMeasure (differenceLaw σ) :=
  Measure.isFiniteMeasure_map _ _

theorem inner_translate_translate (u v : ℂ) (g f : PlaneL2) :
    ⟪translate u g, translate v f⟫ = ⟪g, translate (v-u) f⟫ := by
  rw [← (translate (-u)).inner_map_map (translate u g) (translate v f)]
  simp [translate_translate, sub_eq_add_neg, add_comm v (-u)]

/-- Exact `T* T` identity for finite measure averages (polarized). -/
theorem gram_average (σ : Measure ℂ) [IsFiniteMeasure σ] (g f : PlaneL2) :
    ⟪average σ g, average σ f⟫ = ⟪g, average (differenceLaw σ) f⟫ := by
  let q : ℂ → ℝ := fun w => ⟪g, translate w f⟫
  have hq : Continuous q := continuous_const.inner (continuous_translate f)
  have hp : Integrable (fun p : ℂ × ℂ => q (p.2 - p.1)) (σ.prod σ) :=
    Integrable.of_bound (hq.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable (‖g‖*‖f‖)
      (ae_of_all _ fun p => by simpa [q] using norm_inner_le_norm (𝕜 := ℝ) g (translate (p.2-p.1) f))
  calc
    _ = ∫ u, ⟪translate u g, average σ f⟫ ∂σ := by
      rw [real_inner_comm, average_apply σ g, ← integral_inner (translate_integrable σ g)]
      exact integral_congr_ae (ae_of_all _ fun _ => real_inner_comm ..)
    _ = ∫ u, ∫ v, q (v-u) ∂σ ∂σ := by
      apply integral_congr_ae; filter_upwards with u
      rw [average_apply, ← integral_inner (translate_integrable σ f)]
      exact integral_congr_ae (ae_of_all _ fun v => inner_translate_translate u v g f)
    _ = ∫ w, q w ∂differenceLaw σ := by
      rw [differenceLaw, integral_map (by fun_prop) hq.aestronglyMeasurable, integral_prod _ hp]
    _ = _ := integral_inner (translate_integrable _ f) g

/-- An absolutely continuous finite displacement law really is convolution by
an L¹ density. No formula for its Radon–Nikodym derivative is needed. -/
theorem average_eq_convolution_of_ac (ν : Measure ℂ) [IsFiniteMeasure ν] (hac : ν ≪ volume) :
    average ν = convolution (fun x => (ν.rnDeriv volume x).toReal) Measure.integrable_toReal_rnDeriv := by
  ext1 f; exact (integral_rnDeriv_smul hac).symm

/-- Measure-level interface to circle geometry: the sole analytic input is
absolute continuity of the two-step difference law, not an operator estimate. -/
theorem compact_average_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Measure ℂ) [IsFiniteMeasure σ] (hac : differenceLaw σ ≪ volume)
    {B : Set ℂ} (hB : IsCompact B) (J : E →L[ℝ] PlaneL2) (hJ : ∀ f, SupportedIn B (J f)) :
    IsCompactOperator ((average σ).comp J) := by
  apply compact_local_of_energy hB J hJ _ _ (Measure.integrable_toReal_rnDeriv (μ := differenceLaw σ) (ν := volume))
  intro f
  rw [← real_inner_self_eq_norm_sq, gram_average, ← average_eq_convolution_of_ac _ hac]

/-- An alternative adapter for an already defined self-adjoint operator whose
square has been identified as convolution. -/
theorem compact_local_of_selfAdjoint_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set ℂ} (hB : IsCompact B) (J : E →L[ℝ] PlaneL2) (hJ : ∀ f, SupportedIn B (J f))
    (T : PlaneL2 →L[ℝ] PlaneL2) (hT : IsSelfAdjoint T) (k : ℂ → ℝ) (hk : Integrable k)
    (hSq : T.comp T = convolution k hk) : IsCompactOperator (T.comp J) := by
  apply compact_local_of_energy hB J hJ T k hk
  intro f
  rw [← hSq, ← real_inner_self_eq_norm_sq]
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT) f (T f)

end Average

/-- The real L² space with measure restricted to a window. -/
abbrev WindowL2 (B : Set ℂ) := Lp ℝ 2 (volume.restrict B)

private def extendFun {B : Set ℂ} (hB : MeasurableSet B) (f : WindowL2 B) : PlaneL2 :=
  ((memLp_indicator_iff_restrict hB).mpr (Lp.memLp f)).toLp (B.indicator (⇑f))

private theorem extendFun_ae {B : Set ℂ} (hB : MeasurableSet B) (f : WindowL2 B) :
    ⇑(extendFun hB f) =ᵐ[volume] B.indicator (⇑f) := MemLp.coeFn_toLp _

/-- The zero-extension map from a window to the full plane is isometric,
not compact in general. The *composition* with the circle average is compact. -/
def extendZero {B : Set ℂ} (hB : MeasurableSet B) : WindowL2 B →ₗᵢ[ℝ] PlaneL2 where
  toFun := extendFun hB
  map_add' f g := by
    apply Lp.ext
    refine (extendFun_ae hB _).trans (((ae_eq_restrict_iff_indicator_ae_eq hB).mp (Lp.coeFn_add f g)).trans ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [extendFun_ae hB f, extendFun_ae hB g] with x hx hy
    by_cases hxB : x ∈ B <;> simp [hxB, hx, hy]
  map_smul' c f := by
    apply Lp.ext
    refine (extendFun_ae hB _).trans (((ae_eq_restrict_iff_indicator_ae_eq hB).mp (Lp.coeFn_smul c f)).trans ?_)
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [extendFun_ae hB f] with x hx
    by_cases hxB : x ∈ B <;> simp [hxB, hx]
  norm_map' f := by
    change ‖extendFun hB f‖ = ‖f‖
    rw [extendFun, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hB, Lp.norm_def]

theorem extendZero_ae {B : Set ℂ} (hB : MeasurableSet B) (f : WindowL2 B) :
    ⇑(extendZero hB f) =ᵐ[volume] B.indicator (⇑f) := extendFun_ae hB f

theorem extendZero_supported {B : Set ℂ} (hB : MeasurableSet B) (f : WindowL2 B) :
    SupportedIn B (extendZero hB f) := by
  filter_upwards [extendZero_ae hB f] with x hx h; simp [hx, h]

/-- Bounded restriction, *without* extending back by zero. -/
def restrictTo (B : Set ℂ) : PlaneL2 →L[ℝ] WindowL2 B :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa using! (Measure.restrict_le_self (μ := volume) (s := B)))

theorem restrictTo_ae (B : Set ℂ) (f : PlaneL2) :
    ⇑(restrictTo B f) =ᵐ[volume.restrict B] ⇑f := Lp.coeFn_LpToLpOfMeasureLeSMul ..

/-- Multiplication by `1_B` as an endomorphism of full-plane L². -/
def cutoff {B : Set ℂ} (hB : MeasurableSet B) : PlaneL2 →L[ℝ] PlaneL2 :=
  (extendZero hB).toContinuousLinearMap.comp (restrictTo B)

theorem cutoff_ae {B : Set ℂ} (hB : MeasurableSet B) (f : PlaneL2) :
    ⇑(cutoff hB f) =ᵐ[volume] B.indicator (⇑f) :=
  (extendZero_ae hB _).trans ((ae_eq_restrict_iff_indicator_ae_eq hB).mp (restrictTo_ae B f))

theorem cutoff_supported {B : Set ℂ} (hB : MeasurableSet B) (f : PlaneL2) : SupportedIn B (cutoff hB f) :=
  extendZero_supported hB (restrictTo B f)

/-- Countably many full-plane operators used to impose closed constraints on
a weakly compact order interval. Only the *input* needs to be cut off. -/
def averageTest (σ : Measure ℂ) [IsFiniteMeasure σ] (m : ℕ) : PlaneL2 →L[ℝ] PlaneL2 :=
  (average σ).comp (cutoff (B := closedBall 0 (m : ℝ)) isClosed_closedBall.measurableSet)

theorem compact_averageTest (σ : Measure ℂ) [IsFiniteMeasure σ] (hac : differenceLaw σ ≪ volume) (m : ℕ) :
    IsCompactOperator (averageTest σ m) :=
  compact_average_local σ hac (isCompact_closedBall 0 (m : ℝ)) _ (cutoff_supported _)

/-- A nonnegative `b` has zero collision at almost every basepoint and direction
iff it has zero pairing against every local test operator. No global compactness
or tail estimate on the unit ball is needed. -/
theorem averageTest_detect (σ : Measure ℂ) [IsFiniteMeasure σ] (b : PlaneL2) (hb : 0 ≤ b) :
    (∀ m, ⟪b, averageTest σ m b⟫ = 0) ↔ ∀ᵐ x ∂volume, ∀ᵐ u ∂σ, b x * b (x-u) = 0 := by
  let B (m : ℕ) := closedBall (0 : ℂ) (m : ℝ)
  have hm (m) : MeasurableSet (B m) := isClosed_closedBall.measurableSet
  have hb' := (Lp.coeFn_nonneg b).mpr hb
  have h (m : ℕ) : ⟪b, averageTest σ m b⟫ = 0 ↔
      ∀ᵐ x ∂volume, ∀ᵐ u ∂σ, b x * (B m).indicator (⇑b) (x-u) = 0 := by
    apply inner_average_eq_zero_iff_of_rep σ b (cutoff (hm m) b)
      (Lp.stronglyMeasurable b).measurable ((Lp.stronglyMeasurable b).measurable.indicator (hm m))
      EventuallyEq.rfl (cutoff_ae _ _) hb'
    filter_upwards [hb'] with x hx
    by_cases hxm : x ∈ B m <;> simp [hxm, show 0 ≤ b x from hx]
  simp_rw [h]
  constructor
  · intro hAll
    filter_upwards [ae_all_iff.mpr hAll] with x hx
    filter_upwards [ae_all_iff.mpr hx] with u hu
    obtain ⟨m, hle⟩ := exists_nat_ge ‖x-u‖
    have hmem : x-u ∈ B m := by simpa [B, mem_closedBall] using hle
    simpa [hmem] using hu m
  · intro hAll m
    filter_upwards [hAll] with x hx
    filter_upwards [hx] with u hu
    by_cases hxu : x-u ∈ B m <;> simp [hxu, hu]

/-- Compactness from the window space, into full-plane L². -/
theorem compact_average_from_window (σ : Measure ℂ) [IsFiniteMeasure σ] (hac : differenceLaw σ ≪ volume)
    {B : Set ℂ} (hB : IsCompact B) :
    IsCompactOperator ((average σ).comp (extendZero hB.measurableSet).toContinuousLinearMap) :=
  compact_average_local σ hac hB _ (extendZero_supported _)

/-- Restriction and zero extension are adjoints. -/
theorem inner_extendZero {B : Set ℂ} (hB : MeasurableSet B) (g : WindowL2 B) (f : PlaneL2) :
    ⟪extendZero hB g, f⟫ = ⟪g, restrictTo B f⟫ := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, B.indicator (fun x => ⟪g x, f x⟫) x := by
      apply integral_congr_ae
      filter_upwards [extendZero_ae hB g] with x hx
      by_cases hxB : x ∈ B <;> simp [hx, hxB]
    _ = _ := by
      rw [integral_indicator hB]; apply integral_congr_ae
      filter_upwards [restrictTo_ae B f] with x hx; rw [hx]

theorem adjoint_extendZero {B : Set ℂ} (hB : MeasurableSet B) :
    (extendZero hB).toContinuousLinearMap.adjoint = restrictTo B := by
  ext1 f; apply ext_inner_left ℝ; intro g
  rw [ContinuousLinearMap.adjoint_inner_right]; exact inner_extendZero hB g f

/-- The average for a reflection-invariant law is self-adjoint. -/
theorem isSelfAdjoint_average (σ : Measure ℂ) [IsFiniteMeasure σ] (hs : σ.map Neg.neg = σ) :
    IsSelfAdjoint (average σ) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  let q : ℂ → ℝ := fun u => ⟪f, translate u g⟫
  have hq : Continuous q := continuous_const.inner (continuous_translate g)
  change ⟪average σ f, g⟫ = ⟪f, average σ g⟫
  calc
    _ = ∫ u, q (-u) ∂σ := by
      rw [real_inner_comm, average_apply, ← integral_inner (translate_integrable σ f)]
      apply integral_congr_ae; filter_upwards with u
      rw [real_inner_comm]; simpa [q] using inner_translate_translate u 0 f g
    _ = ∫ u, q u ∂σ.map Neg.neg := (integral_map (by fun_prop) hq.aestronglyMeasurable).symm
    _ = _ := by rw [hs]; exact integral_inner (translate_integrable σ g) f

/-- Compactness of the adjoint via the same Gram estimate. -/
theorem compact_adjoint {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) (hA : IsCompactOperator A) : IsCompactOperator A.adjoint := by
  apply compact_of_gram_bound A.adjoint (A.comp A.adjoint) (hA.comp_clm _) zero_le_one
  intro f
  rw [one_mul, ← real_inner_self_eq_norm_sq, A.adjoint_inner_left]; exact real_inner_le_norm ..

/-- Compactness with the *output* restricted to a compact window, now on
arbitrary full-plane inputs. -/
theorem compact_average_into_window (σ : Measure ℂ) [IsFiniteMeasure σ] (hac : differenceLaw σ ≪ volume)
    (hs : σ.map Neg.neg = σ) {B : Set ℂ} (hB : IsCompact B) :
    IsCompactOperator ((restrictTo B).comp (average σ)) := by
  have h := compact_adjoint _ (compact_average_from_window σ hac hB)
  rwa [ContinuousLinearMap.adjoint_comp, adjoint_extendZero, (isSelfAdjoint_average σ hs).adjoint_eq] at h

open scoped Pointwise in
/-- A.e. support propagates by at most the compact set of displacements. -/
theorem supported_average (σ : Measure ℂ) [IsFiniteMeasure σ] {B K : Set ℂ}
    (hB : IsCompact B) (hK : IsCompact K) (hσ : ∀ᵐ u ∂σ, u ∈ K) {f : PlaneL2}
    (hf : SupportedIn B f) : SupportedIn (K + B) (average σ f) := by
  let S := K + B
  have hm : MeasurableSet S := (hK.add hB).measurableSet
  have hzero (g : PlaneL2) : SupportedIn S g ↔ restrictTo Sᶜ g = 0 := by
    change (∀ᵐ x ∂volume, x ∈ Sᶜ → g x = 0) ↔ _
    rw [← ae_restrict_iff' hm.compl]
    constructor
    · intro h
      exact Lp.ext (((restrictTo_ae Sᶜ g).trans h).trans (Lp.coeFn_zero ℝ 2 _).symm)
    · intro h
      exact (restrictTo_ae Sᶜ g).symm.trans (h ▸ Lp.coeFn_zero ℝ 2 _)
  apply (hzero _).mpr
  rw [average_apply, ← (restrictTo Sᶜ).integral_comp_comm (translate_integrable σ f)]
  apply integral_eq_zero_of_ae
  filter_upwards [hσ] with u hu
  apply (hzero _).mp
  have htrans := (measurePreserving_add_left volume (-u)).quasiMeasurePreserving.tendsto_ae.eventually hf
  filter_upwards [translate_ae u f, htrans] with x hx hx' hnot
  rw [hx]; apply hx'; intro hin; apply hnot
  simpa [S] using Set.add_mem_add hu hin

section WeakLimits

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {l : Filter ι}

/-- Test-vector form of weak convergence. It works with sequences, subnets,
or a filter implementing a minimization argument. -/
def WeaklyTo {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : ι → V) (l : Filter ι) (a : V) :
    Prop := ∀ z : V, Tendsto (fun i => ⟪z, x i⟫) l (𝓝 ⟪z, a⟫)

/-- Bounded weak convergence becomes norm convergence under a compact operator. -/
theorem strong_of_compact (A : E →L[ℝ] F) (hA : IsCompactOperator A)
    {x : ι → E} {a : E} {R : ℝ} (hb : ∀ᶠ i in l, ‖x i‖ ≤ R) (hw : WeaklyTo x l a) :
    Tendsto (fun i => A (x i)) l (𝓝 (A a)) := by
  obtain ⟨K, hK, hcov⟩ := hA.image_closedBall_subset_compact R
  apply hK.tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [hb] with i hi
    exact hcov (mem_image_of_mem _ (by simpa using hi))
  intro y _ hy
  apply ext_inner_left ℝ; intro w
  have hc : Continuous (fun v : F => ⟪w,v⟫) := continuous_const.inner continuous_id
  have ht : Tendsto (fun i => ⟪w, A (x i)⟫) l (𝓝 ⟪w, A a⟫) := by
    simpa only [A.adjoint_inner_left] using hw (A.adjoint w)
  exact eq_of_nhds_neBot (((MapClusterPt.continuousAt_comp hc.continuousAt hy).clusterPt.mono ht).neBot)

/-- In particular all mixed-color pairings pass to bounded weak limits when
the operator has been localized. The two weakly convergent families may differ. -/
theorem pairing_of_compact (A : E →L[ℝ] F) (hA : IsCompactOperator A)
    {x : ι → E} {a : E} {y : ι → F} {b : F} {R S : ℝ}
    (hx : ∀ᶠ i in l, ‖x i‖ ≤ R) (hy : ∀ᶠ i in l, ‖y i‖ ≤ S)
    (hxw : WeaklyTo x l a) (hyw : WeaklyTo y l b) :
    Tendsto (fun i => ⟪y i, A (x i)⟫) l (𝓝 ⟪b, A a⟫) := by
  have ht := strong_of_compact A hA hx hxw
  have ht' : Tendsto (fun i => A (x i) - A a) l (𝓝 0) := by simpa using ht.sub_const (A a)
  have hdiff : Tendsto (fun i => ⟪y i, A (x i)-A a⟫) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun i => S * ‖A (x i)-A a‖)
    · filter_upwards [hy] with i hi
      exact (norm_inner_le_norm (𝕜 := ℝ) ..).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    · simpa using ht'.norm.const_mul S
  have hfixed : Tendsto (fun i => ⟪y i, A a⟫) l (𝓝 ⟪b, A a⟫) := by
    simpa only [real_inner_comm (A a)] using hyw (A a)
  simpa [inner_sub_right] using hdiff.add hfixed

end WeakLimits

/- The two-angle absolute continuity input

This is the independent circle-AC argument of the CircleAC component,
restated in a separate namespace so this file is standalone.
The Jacobian of the two-angle sum map is `r*s*sin(t₂-t₁)`; its zero set
is null. In particular the argument does not assume the circle measure has
a planar density (it does not).
-/

namespace Angular
open MeasureTheory.Measure
open scoped Real Matrix

private theorem quasiMeasurePreserving_of_ae_det_ne_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} (hf : ContDiff ℝ 1 f)
    (hr : ∀ᵐ x ∂μ, (fderiv ℝ f x).det ≠ 0) : QuasiMeasurePreserving f μ μ := by
  classical
  refine ⟨hf.continuous.measurable, .mk fun s hs hs0 => ?_⟩
  rw [map_apply hf.continuous.measurable hs]
  let R : Set E := {x | (fderiv ℝ f x).det ≠ 0}
  let S := (f ⁻¹' s) ∩ R
  have hR : IsOpen R := isOpen_ne_fun
    (ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv one_ne_zero)) continuous_const
  have hS : MeasurableSet S := (hs.preimage hf.continuous.measurable).inter hR.measurableSet
  have heq : f ⁻¹' s =ᵐ[μ] S := by
    filter_upwards [hr] with x hx
    apply propext
    change x ∈ f ⁻¹' s ↔ x ∈ f ⁻¹' s ∧ (fderiv ℝ f x).det ≠ 0
    simp [hx]
  rw [measure_congr heq]
  apply measure_null_of_locally_null S
  intro x hx
  let e := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hx.2
  have he : HasStrictFDerivAt f (e : E →L[ℝ] E) x := by
    simpa [e] using hf.contDiffAt (x:=x) |>.hasStrictFDerivAt one_ne_zero
  let φ := he.toOpenPartialHomeomorph f
  let U := S ∩ φ.source
  have hU : MeasurableSet U := hS.inter φ.open_source.measurableSet
  refine ⟨U, Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (φ.open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source)), ?_⟩
  have hj := lintegral_abs_det_fderiv_le_addHaar_image μ hU
    (fun z _ => ((hf.differentiable one_ne_zero z).hasFDerivAt).hasFDerivWithinAt)
    (φ.injOn.mono (inter_subset_right (s := S)))
  have him : μ (f '' U) = 0 := measure_mono_null (by rintro _ ⟨y, hy, rfl⟩; exact hy.1.1) hs0
  have hint : (∫⁻ y in U, ENNReal.ofReal |(fderiv ℝ f y).det| ∂μ) = 0 := nonpos_iff_eq_zero.mp (hj.trans_eq him)
  have hm : Measurable (fun y : E => ENNReal.ofReal |(fderiv ℝ f y).det|) :=
    ENNReal.continuous_ofReal.measurable.comp
      (ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv one_ne_zero)).abs.measurable
  have hd := (ae_restrict_iff' hU).1 ((lintegral_eq_zero_iff hm).mp hint)
  have hpU : ∀ᵐ y ∂μ, y ∉ U := by
    filter_upwards [hd] with y hy hyU
    have hp := ENNReal.ofReal_pos.mpr (abs_pos.mpr hyU.1.2)
    exact hp.ne' (hy hyU)
  simpa [ae_iff] using hpU

private def circlePair (r s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (r * Real.cos p.1 + s * Real.cos p.2, r * Real.sin p.1 + s * Real.sin p.2)

private lemma hasFDerivAt_circlePair (r s : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (circlePair r s) (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
      !![r*(-Real.sin p.1), s*(-Real.sin p.2); r*Real.cos p.1, s*Real.cos p.2]).toContinuousLinearMap p := by
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! HasFDerivAt.prodMk (𝕜 := ℝ)
    (((Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hasFDerivAt_fst).const_smul r |>.add
      (((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hasFDerivAt_snd).const_smul s))
    (((Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hasFDerivAt_fst).const_smul r |>.add
      (((Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hasFDerivAt_snd).const_smul s)) using 2 <;>
    simp [smul_smul, neg_smul _ (ContinuousLinearMap.fst ℝ ℝ ℝ), neg_smul _ (ContinuousLinearMap.snd ℝ ℝ ℝ)]

private lemma det_circlePair (r s : ℝ) (p : ℝ × ℝ) :
    (fderiv ℝ (circlePair r s) p).det = r * s * Real.sin (p.2 - p.1) := by
  rw [(hasFDerivAt_circlePair r s p).fderiv, LinearMap.det_toContinuousLinearMap,
    LinearMap.det_toLin, Matrix.det_fin_two_of, Real.sin_sub]
  ring

private lemma ae_sin_sub_ne_zero : ∀ᵐ p : ℝ × ℝ, Real.sin (p.2 - p.1) ≠ 0 := by
  rw [volume_eq_prod]
  refine (ae_prod_iff_ae_ae (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet).2
    (ae_of_all _ fun x => ?_)
  have hz : {y : ℝ | Real.sin (y-x) = 0}.Countable := by
    apply (Set.countable_range (fun n : ℤ => x + n * Real.pi)).mono
    intro y hy
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hy
    exact ⟨n, by linarith⟩
  exact ae_iff.mpr (by simpa using hz.measure_zero volume)

private lemma quasiMeasurePreserving_circlePair {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    QuasiMeasurePreserving (circlePair r s) volume volume := by
  apply quasiMeasurePreserving_of_ae_det_ne_zero _ (by fun_prop [circlePair])
  filter_upwards [ae_sin_sub_ne_zero] with p hp
  simpa only [det_circlePair] using mul_ne_zero (mul_ne_zero hr hs) hp

private lemma quasiMeasurePreserving_angleSum {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ => circleMap 0 r p.1 + circleMap 0 s p.2) volume volume := by
  convert! Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.comp
    (quasiMeasurePreserving_circlePair hr hs) using 1
  funext p; apply Complex.ext <;>
    simp [circleMap, circlePair, Complex.exp_mul_I, ←Complex.ofReal_cos, ←Complex.ofReal_sin]

/-- Normalized Lebesgue measure on one turn of the angle. -/
def angleMeasure : Measure ℝ := (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))

instance : IsProbabilityMeasure angleMeasure := by
  rw [isProbabilityMeasure_iff, angleMeasure, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr Real.two_pi_pos) ENNReal.ofReal_ne_top

/-- The uniform circle probability law, centered at zero. -/
def circleLaw (r : ℝ) : Measure ℂ := angleMeasure.map (circleMap 0 r)

instance (r : ℝ) : IsProbabilityMeasure (circleLaw r) :=
  Measure.isProbabilityMeasure_map (continuous_circleMap 0 r).measurable.aemeasurable

private lemma angleMeasure_ac : angleMeasure ≪ volume :=
  (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _

theorem differenceLaw_ac {r : ℝ} (hr : r ≠ 0) : differenceLaw (circleLaw r) ≪ volume := by
  rw [differenceLaw, circleLaw, map_prod_map _ _ (continuous_circleMap ..).measurable (continuous_circleMap ..).measurable,
    map_map (by fun_prop) (by fun_prop)]
  convert! ((quasiMeasurePreserving_angleSum (neg_ne_zero.mpr hr) hr).mono_left
    (angleMeasure_ac.prod angleMeasure_ac)).absolutelyContinuous using 4
  simp [circleMap, sub_eq_add_neg, add_comm]

lemma ae_norm_circleLaw (r : ℝ) : ∀ᵐ x ∂circleLaw r, ‖x‖ = |r| := by
  apply (ae_map_iff (continuous_circleMap ..).measurable.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  exact ae_of_all _ (norm_circleMap_zero r)

lemma integral_circleLaw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℝ) {f : ℂ → F} (hf : AEStronglyMeasurable f (circleLaw r)) :
    (∫ x, f x ∂circleLaw r) = Real.circleAverage f 0 r := by
  rw [circleLaw, integral_map (continuous_circleMap ..).measurable.aemeasurable hf,
    angleMeasure, integral_smul_measure, Real.circleAverage, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le]

private lemma circleLaw_neg (r : ℝ) : circleLaw (-r) = circleLaw r := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_circleLaw _ f.continuous.aestronglyMeasurable,
    integral_circleLaw _ f.continuous.aestronglyMeasurable, Real.circleAverage_neg_radius]

lemma map_neg_circleLaw (r : ℝ) : (circleLaw r).map Neg.neg = circleLaw r := by
  conv_rhs => rw [← circleLaw_neg r]
  rw [circleLaw, map_map measurable_neg (continuous_circleMap ..).measurable, circleLaw]
  congr 1; funext t; simp [circleMap]

end Angular

/-- The actual normalized plane unit-circle average acting on **real** L². -/
def unitCircle : PlaneL2 →L[ℝ] PlaneL2 := average (Angular.circleLaw 1)

/-- Identification with mathlib's scalar `Real.circleAverage`, up to planar a.e. equality. -/
theorem unitCircle_ae (f : PlaneL2) :
    ⇑(unitCircle f) =ᵐ[volume] fun x => Real.circleAverage (⇑f) x 1 := by
  refine (average_ae _ f).trans (ae_of_all _ fun x => ?_)
  let g : ℂ → ℝ := fun u => f (u+x)
  have hg : StronglyMeasurable g := (Lp.stronglyMeasurable f).comp_measurable (by fun_prop)
  calc
    _ = ∫ u, g u ∂(Angular.circleLaw 1).map Neg.neg := (integral_map (by fun_prop) hg.aestronglyMeasurable).symm
    _ = Real.circleAverage g 0 1 := by rw [Angular.map_neg_circleLaw, Angular.integral_circleLaw _ hg.aestronglyMeasurable]
    _ = _ := Real.circleAverage_map_add_const

theorem unitCircle_selfAdjoint : IsSelfAdjoint unitCircle :=
  isSelfAdjoint_average _ (Angular.map_neg_circleLaw 1)

/-- The square of the self-adjoint unit-circle operator really is a convolution
with a nonnegative, compactly supported L¹ kernel. Its explicit singular density
is not needed. -/
theorem unitCircle_square_kernel : ∃ (k : ℂ → ℝ) (hk : Integrable k),
    (∀ x, 0 ≤ k x) ∧ HasCompactSupport k ∧ unitCircle.comp unitCircle = convolution k hk := by
  let ν := differenceLaw (Angular.circleLaw 1)
  let D := closedBall (0 : ℂ) 2
  have hD : MeasurableSet D := isClosed_closedBall.measurableSet
  have hac : ν ≪ volume := Angular.differenceLaw_ac one_ne_zero
  have hfull : ∀ᵐ y ∂ν, y ∈ D := by
    apply (ae_map_iff (by fun_prop) hD).mpr
    apply (Measure.ae_prod_iff_ae_ae (hD.preimage (measurable_snd.sub measurable_fst))).mpr
    filter_upwards [Angular.ae_norm_circleLaw 1] with u hu
    filter_upwards [Angular.ae_norm_circleLaw 1] with v hv
    change v-u ∈ closedBall 0 2
    simpa [mem_closedBall] using (norm_sub_le v u).trans (by norm_num [hv, hu] : ‖v‖ + ‖u‖ ≤ 2)
  let k := D.indicator (fun x => (ν.rnDeriv volume x).toReal)
  have hki : Integrable k := Measure.integrable_toReal_rnDeriv.indicator hD
  refine ⟨k, hki, fun x => by by_cases hx : x ∈ D <;> simp [k, hx],
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) Set.support_indicator_subset, ?_⟩
  have he := ν.rnDeriv_restrict volume hD
  rw [Measure.restrict_eq_self_of_ae_mem hfull] at he
  have hkk : (fun x => (ν.rnDeriv volume x).toReal) =ᵐ[volume] k := by
    filter_upwards [he] with x hx
    by_cases h : x ∈ D
    · simp [k, h]
    · simp [k, h, show ν.rnDeriv volume x = 0 by simpa [h] using hx]
  ext1 f
  calc
    _ = average ν f := by
      apply ext_inner_left ℝ; intro g
      rw [← gram_average]; exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp unitCircle_selfAdjoint) g _).symm
    _ = _ := by
      rw [average_eq_convolution_of_ac ν hac]; simp only [convolution_apply]
      apply integral_congr_ae; filter_upwards [hkk] with x hx; rw [hx]

open scoped Pointwise in
/-- Finite propagation: the output enlarges a compact support by at most one. -/
theorem unitCircle_supported {B : Set ℂ} (hB : IsCompact B) {f : PlaneL2} (hf : SupportedIn B f) :
    SupportedIn (closedBall 0 1 + B) (unitCircle f) := by
  apply supported_average _ hB (isCompact_closedBall _ _) _ hf
  filter_upwards [Angular.ae_norm_circleLaw 1] with u hu
  simpa [mem_closedBall] using (show ‖u‖ ≤ 1 by simpa using hu.le)

/-- Compactness on any compactly supported input window, with values in the
**full** plane L² space. `J` is an arbitrary bounded localization map. -/
theorem compact_unitCircle_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set ℂ} (hB : IsCompact B) (J : E →L[ℝ] PlaneL2) (hJ : ∀ f, SupportedIn B (J f)) :
    IsCompactOperator (unitCircle.comp J) :=
  compact_average_local _ (Angular.differenceLaw_ac one_ne_zero) hB J hJ

/-- Main input-localized form: zero-extend `L²(B)`, then average on unit circles. -/
theorem compact_unitCircle_from_window {B : Set ℂ} (hB : IsCompact B) :
    IsCompactOperator (unitCircle.comp (extendZero hB.measurableSet).toContinuousLinearMap) :=
  compact_unitCircle_local hB _ (extendZero_supported _)

/-- Full-plane cutoff API, also valid for open bounded windows, not just compact ones. -/
theorem compact_unitCircle_cutoff {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    IsCompactOperator (unitCircle.comp (cutoff hB)) := by
  apply compact_unitCircle_local hb.isCompact_closure
  intro f
  filter_upwards [cutoff_supported hB f] with x hx hnot
  exact hx (fun h => hnot (subset_closure h))

/-- Main output-localized form: average unrestricted L² inputs, then restrict to `B`. -/
theorem compact_unitCircle_into_window {B : Set ℂ} (hB : IsCompact B) :
    IsCompactOperator ((restrictTo B).comp unitCircle) :=
  compact_average_into_window _ (Angular.differenceLaw_ac one_ne_zero) (Angular.map_neg_circleLaw 1) hB

/-- The circle averaging endomorphism of a finite window (zero exterior values). -/
def unitCircleOn {B : Set ℂ} (hB : MeasurableSet B) : WindowL2 B →L[ℝ] WindowL2 B :=
  (restrictTo B).comp (unitCircle.comp (extendZero hB).toContinuousLinearMap)

theorem compact_unitCircleOn {B : Set ℂ} (hB : IsCompact B) : IsCompactOperator (unitCircleOn hB.measurableSet) :=
  (compact_unitCircle_from_window hB).clm_comp (restrictTo B)

/-- The concrete compact tests for same-color collisions on the entire plane. -/
abbrev unitCircleTest := averageTest (Angular.circleLaw 1)

theorem compact_unitCircleTest (m : ℕ) : IsCompactOperator (unitCircleTest m) :=
  compact_averageTest _ (Angular.differenceLaw_ac one_ne_zero) m

theorem unitCircleTest_detect (b : PlaneL2) (hb : 0 ≤ b) :
    (∀ m, ⟪b, unitCircleTest m b⟫ = 0) ↔ ∀ᵐ x ∂volume, ∀ᵐ u ∂Angular.circleLaw 1, b x * b (x-u) = 0 :=
  averageTest_detect _ b hb

/-- The local mixed energy is continuous along bounded weak limits; used, for
example, to pass a zero same-color edge energy to a relaxed minimizer. -/
theorem unitCircleOn_pairing_tendsto {ι : Type*} {l : Filter ι} {B : Set ℂ} (hB : IsCompact B)
    {f g : ι → WindowL2 B} {a b : WindowL2 B} {R S : ℝ}
    (hf : ∀ᶠ i in l, ‖f i‖ ≤ R) (hg : ∀ᶠ i in l, ‖g i‖ ≤ S)
    (hfa : WeaklyTo f l a) (hgb : WeaklyTo g l b) :
    Tendsto (fun i => ⟪g i, unitCircleOn hB.measurableSet (f i)⟫) l (𝓝 ⟪b, unitCircleOn hB.measurableSet a⟫) :=
  pairing_of_compact _ (compact_unitCircleOn hB) hf hg hfa hgb

end CircleCompact15
