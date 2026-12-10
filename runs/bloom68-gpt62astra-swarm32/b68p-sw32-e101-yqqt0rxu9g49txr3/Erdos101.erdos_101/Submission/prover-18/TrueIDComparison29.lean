import Submission.ObsPort29
import Submission.Scratch.LatticeTagPipeline10

/-! A consumer of the original f875 comparison on the actual root / two-name observable.
The common coefficient kernel does not depend on the chosen pair of lanes or on a version of
any conditional counted law. The only macro comparison input is the final four arguments of
f483, in their production order. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal ProbabilityTheory
namespace Erdos101.TrueIDComparison29
open ObsPort29 LatticeTagRate PairCross

variable {Ω H X A B V ι : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
  [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace V] [Fintype ι]
variable {E : ObsPort29.Id → Set Ω} (hE : ∀ i, MeasurableSet (E i))
variable (a : Ω → ℕ → A) (b : Ω → ℕ → B) (ha : ∀ i, Measurable (a · i)) (hb : ∀ i, Measurable (b · i))
variable (μ : Measure (Root29 Ω H X V)) [IsFiniteMeasure μ] (T : Set H)
variable {y : X → Pt} (hy : Measurable y) {ξ : Root29 Ω H X V → ι → ℝ} (hξ : Measurable ξ)

include ha hb in
/-- The mass required by f875 is the sum of all the ordinary hit probabilities, not the
probability of their union. `StablePair20.mean_unitCount` has this exact right hand side. -/
theorem intensity_mass (P : Measure Ω) [SFinite P] :
    Λ hE a b P univ = ∑' i, P (E i) := by
  classical
  rw [IdOccurrences29.intensity_univ hE P (measurable_α a b ha hb)]
  change (∫⁻ ω, ∑' i, (E i).indicator (1 : Ω → ℝ≥0∞) ω ∂P) = _
  rw [lintegral_tsum (fun i => (measurable_one.indicator (hE i)).aemeasurable)]
  exact tsum_congr fun i => lintegral_indicator_one (hE i)

/-- The conditional law of the ordinary coefficient, on the *uncounted*, success-restricted
extension. Even a zero gate is allowed. Neither an ID nor a mark is in the conditioning map. -/
abbrev coeffKernel (y : X → Pt) (ξ : Root29 Ω H X V → ι → ℝ) :=
  condDistrib ξ (p y) (ν μ T)

include hξ in
theorem disintegrate (τ : Measure H) (s : Measure Pt)
    (hpass : (ν μ T).map (p y) = τ.prod s) :
    (ν μ T).map (state y ξ) = (τ.prod s) ⊗ₘ coeffKernel μ T y ξ := by
  rw [← hpass]
  exact (compProd_map_condDistrib hξ.aemeasurable).symm

include hy hξ in
/-- An original-root bound (or just its restriction to accepted roots) supplies exactly the
coordinate moments of the SAME kernel, without a prior per-site L² hypothesis. -/
theorem coeff_ok (τ : Measure H) [IsFiniteMeasure τ] (s : Measure Pt) [IsFiniteMeasure s]
    (hpass : (ν μ T).map (p y) = τ.prod s) {M : ι → ℝ}
    (hbound : ∀ᵐ z ∂ν μ T, ∀ i, |ξ z i| ≤ M i) :
    ∀ᵐ w ∂τ.prod s, IsProbabilityMeasure (coeffKernel μ T y ξ w) ∧
      ∀ i, MemLp (fun c => c i) 2 (coeffKernel μ T y ξ w) := by
  have h2 := fiber_memLp_of_bound (measurable_p hy) hξ (disintegrate μ T hξ τ s hpass)
    (v := id) measurable_pi_apply hbound
  exact h2.mono fun w hw => ⟨inferInstance,hw⟩

/-- Velocity score at the decoded horizontal macroscopic coordinate. -/
def affine (u v : V → ℝ) (z : Pt × V) := z.1.1 * u z.2 + v z.2

@[fun_prop] lemma measurable_affine {u v : V → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (affine u v) := measurable_fst.fst.mul (hu.comp measurable_snd) |>.add (hv.comp measurable_snd)

variable (u v : V → ℝ) (hu : Measurable u) (hv : Measurable v)
variable (gA : A → ι → ℝ) (gB : B → ι → ℝ) (hgA : Measurable gA) (hgB : Measurable gB)

/-- The caller proves these two ordinary scalar fits on hits. `i.1,i.2` index the original
velocity array, not a deduplicated tag list. The same ξ at the same root enters both sums. -/
def FitsOnIDs : Prop := ∀ i : ObsPort29.Id, ∀ᵐ z ∂ν μ T, z.1 ∈ E i →
  (y z.2.2.1).1 * u (z.2.2.2 i.1) + v (z.2.2.2 i.1) = ∑ n, gA (a z.1 i.1) n * ξ z n ∧
  (y z.2.2.1).1 * u (z.2.2.2 i.2) + v (z.2.2.2 i.2) = ∑ n, gB (b z.1 i.2) n * ξ z n

include ha hb hu hv hy hξ hgA hgB in
theorem counted_fit (hf : FitsOnIDs (E:=E) a b μ T (y:=y) (ξ:=ξ) u v gA gB) :
    ∀ᵐ z ∂ν μ T ⊗ₘ J hE,
      (affine u v ((p y z.1).2,(raw z).1),affine u v ((p y z.1).2,(raw z).2)) =
      pairScore gA gB id (t a b z,ξ z.1) := by
  have hp : Measurable (fun z : Root29 Ω H X V × ObsPort29.Id => (p y z.1).2) :=
    (measurable_p hy).snd.comp measurable_fst
  have hr := measurable_raw (Ω:=Ω) (H:=H) (X:=X) (V:=V)
  have hl := measurable_affine hu hv
  have hF := measurable_pairScore (fun i => (measurable_pi_apply i).comp hgA)
    (fun i => (measurable_pi_apply i).comp hgB) (v:=id) measurable_pi_apply
  apply IdOccurrences29.source_ae hE measurable_fst _ (measurableSet_eq_fun
    ((hl.comp (hp.prodMk hr.fst)).prodMk (hl.comp (hp.prodMk hr.snd)))
    (hF.comp ((measurable_t a b ha hb).prodMk (hξ.comp measurable_fst))))
  intro i
  filter_upwards [hf i] with z hz hi using Prod.ext (hz hi).1 (hz hi).2

variable [StandardBorelSpace ((A × B) × V × V)] [Nonempty ((A × B) × V × V)]
variable [CountableOrCountablyGenerated (H × Pt) ((A × B) × ℝ × ℝ)]

include ha hb hu hv hy hξ hgA hgB in
/-- True occurrence IDs → shared score law at the same spectator and site. `hcloud` is the
unnormalized clipped joint on the original selector sum, `hj` is the unrestricted ordinary
*joint* base/passive/coefficient product. No premise is a disintegrated pair-law equality. -/
theorem shared_of_trueIDs (P₀ : Measure Ω) [IsProbabilityMeasure P₀] (hT : MeasurableSet T)
    (hmean : (∑' i, P₀ (E i)) ≠ ∞)
    (hj : μ.map (fun z => (z.1,state y ξ z)) = P₀.prod (μ.map (state y ξ)))
    (τ : Measure H) [IsFiniteMeasure τ] (s : Measure Pt) [IsFiniteMeasure s]
    (hpass : (ν μ T).map (p y) = τ.prod s)
    (hf : FitsOnIDs (E:=E) a b μ T (y:=y) (ξ:=ξ) u v gA gB)
    (P : H → Measure A) (Q : H → Measure B) [∀ h, SFinite (P h)] [∀ h, SFinite (Q h)]
    {m : A → ℝ} {k : B → ℝ} (hm : Measurable m) (hk : Measurable k) [∀ h, SFinite (jacLaw (P h) (Q h) m k)]
    (left : H → Kernel (A × ℝ) V) (right : H → Kernel (B × ℝ) V)
    [∀ h, IsMarkovKernel (left h)] [∀ h, IsMarkovKernel (right h)]
    {area : ℝ≥0∞} {d : Measure Pt} [IsFiniteMeasure d] (hs : area • s = d) (hac : s ≪ d)
    (cloud : Measure (H × Pt × (A × B) × V × V)) (hcloud : area • actual (E:=E) a b μ T (y:=y) = cloud)
    (macroCompare : ∀ (L : Kernel H (Pt × (A × B) × V × V)) [IsFiniteKernel L],
      τ ⊗ₘ L = cloud → ∀ (K : H → Kernel Pt ((A × B) × V × V)) [∀ h, IsFiniteKernel (K h)],
      (∀ᵐ h ∂τ, d ⊗ₘ K h = L h) → ∀ᵐ h ∂τ, ∀ᵐ x ∂d,
        K h x = crossKernel (P h) (Q h) m k hm hk (left h) (right h) x) :
    ∀ᵐ h ∂τ, ∀ᵐ x ∂s, Λ hE a b P₀ = jacLaw (P h) (Q h) m k ∧
      ((jacLaw (P h) (Q h) m k).prod (coeffKernel μ T y ξ (h,x))).map (fun z => (z.1,pairScore gA gB id z)) =
      (crossKernel (P h) (Q h) m k hm hk (left h) (right h) x).map
        (Prod.map id (Prod.map (fun w => x.1 * u w + v w) (fun w => x.1 * u w + v w))) := by
  have : IsFiniteMeasure (Λ hE a b P₀) := ⟨by rw [intensity_mass hE a b ha hb P₀]; exact hmean.lt_top⟩
  exact shared_of_macro_comparison (measurable_p hy) hξ (measurable_t a b ha hb) measurable_raw P Q hm hk
    (hstate hE a b ha hb μ P₀ T hT hy hξ hj) (disintegrate μ T hξ τ s hpass)
    (measurable_pairScore (fun i => (measurable_pi_apply i).comp hgA)
      (fun i => (measurable_pi_apply i).comp hgB) (v:=id) measurable_pi_apply)
    (measurable_affine hu hv) (measurable_affine hu hv)
    (counted_fit hE a b ha hb μ T hy hξ u v hu hv gA gB hgA hgB hf)
    left right hs hac cloud
    ((congrArg (area • ·) (counted_assoc hE a b ha hb μ T hy)).trans hcloud) macroCompare

end Erdos101.TrueIDComparison29
