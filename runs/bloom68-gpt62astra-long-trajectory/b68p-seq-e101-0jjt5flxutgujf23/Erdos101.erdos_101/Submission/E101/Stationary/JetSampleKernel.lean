import Submission.E101.Stationary.JetSampleGeometry
import Submission.E101.Stationary.JetSampleRead

/-! # Evaluation kernels and the null exceptional time on every offset line

In `(τ,H)` coordinates, condition on `H,a` **before** varying time. The jet
law on this line does not depend on `τ`. Using the static Jacobian identity
has already integrated out the other probability kernel. Thus the a.e. result
below does not assume that a jet sampled at a crossing is independent of `q`.
-/
namespace E101.Stationary.JetSample
open E101.Radial MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {X A B : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B] {v : A → ℝ} {w : B → ℝ}

private theorem measurableSet_goodDraw (F : Kernel X Jet) [IsSFiniteKernel F] {t : X → ℝ} (ht : Measurable t) :
    MeasurableSet {x | ∀ᵐ j ∂F x, Good (t x) j} := by
  have hg : MeasurableSet {p : X × Jet | Good (t p.1) p.2} := ((ht.comp measurable_fst).prodMk measurable_snd) measurableSet_good
  simp only [ae_iff]; exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := F) hg.compl) measurable_const

def siteOffset (v : A → ℝ) (x : CrossPlane × A) : ℝ × A := (offsetAt (v x.2) x.1,x.2)

@[fun_prop] theorem measurable_siteOffset (hv : Measurable v) : Measurable (siteOffset v) := by
  unfold siteOffset offsetAt; fun_prop

omit [MeasurableSpace A] in
@[simp] theorem siteOffset_on_line (v : A → ℝ) (a : A) (τ H : ℝ) : siteOffset v ((τ,H+v a*τ),a) = (H,a) := by
  simp [siteOffset, offsetAt]

/-- Fixing even the code (not just for a.e. code), bad times have zero
area-weighted kernel probability. The shear has determinant one. -/
theorem ae_good_plane (L : Kernel (ℝ × A) Jet) [IsSFiniteKernel L] (a : A) (c : ℝ) :
    ∀ᵐ q : CrossPlane, ∀ᵐ j ∂L (offsetAt c q,a), Good q.1 j := by
  let F : Kernel CrossPlane Jet := L.comap (fun p : CrossPlane => (p.2,a)) (by fun_prop)
  have hm := measurableSet_goodDraw F measurable_fst
  have h : ∀ᵐ p ∂(volume : Measure ℝ).prod volume, ∀ᵐ j ∂F p, Good p.1 j := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    exact (Measure.ae_ae_comm hm).mpr (ae_of_all _ fun H => ae_good_line (L (H,a)))
  have shear := (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun t y : ℝ => y - c*t)
    (by fun_prop) (ae_of_all _ fun t => (measurePreserving_sub_right volume (c*t)).map_eq)
  exact shear.quasiMeasurePreserving.ae h

theorem ae_good_site (hv : Measurable v) (ρ : Measure A) [SFinite ρ] (L : Kernel (ℝ × A) Jet) [IsSFiniteKernel L] :
    ∀ᵐ q : CrossPlane, ∀ᵐ a ∂ρ, ∀ᵐ j ∂L (siteOffset v (q,a)), Good q.1 j :=
  (Measure.ae_ae_comm (measurableSet_goodDraw (L.comap _ (measurable_siteOffset hv)) measurable_fst.fst)).mpr
    (ae_of_all _ fun a => ae_good_plane L a (v a))

@[fun_prop] theorem measurable_eval_at (τ : ℝ) : Measurable (eval τ) := measurable_eval.comp measurable_prodMk_left

/-- Each evaluation is a kernel on the actual `(q,a)`, not on an independent
clock. Its finite atom budget can be read back on `(H,a)` alone. -/
def scalarAt (hv : Measurable v) (L : Kernel (ℝ × A) Jet) : Kernel (CrossPlane × A) Scalar :=
  (Kernel.id ×ₖ (L.comap _ (measurable_siteOffset hv))).map (fun p => eval p.1.1.1 p.2)

instance (hv : Measurable v) (L : Kernel (ℝ × A) Jet) [IsMarkovKernel L] : IsMarkovKernel (scalarAt hv L) :=
  Kernel.IsMarkovKernel.map _ (measurable_eval.comp (measurable_fst.fst.fst.prodMk measurable_snd))

theorem scalarAt_apply (hv : Measurable v) (L : Kernel (ℝ × A) Jet) [IsMarkovKernel L] (x : CrossPlane × A) :
    scalarAt hv L x = (L (siteOffset v x)).map (eval x.1.1) := by
  ext s hs
  have hm : Measurable (fun p : (CrossPlane × A) × Jet => eval p.1.1.1 p.2) := measurable_eval.comp (measurable_fst.fst.fst.prodMk measurable_snd)
  rw [scalarAt, Kernel.map_apply' _ hm _ hs,
    Kernel.id_prod_apply' _ _ (hm hs),
    Measure.map_apply (measurable_eval_at _) hs]; rfl

def finitePart {V : Type*} [NormedAddCommGroup V] : Set (Fiber V) := {j | 0 < height j}

theorem measurableSet_finitePart {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] :
    MeasurableSet (finitePart (V := V)) := (isOpen_lt continuous_const continuous_height).measurableSet

/-- `p_i(H,a)`, with values in `[0,1]` for a Markov kernel. -/
def finiteMass (L : Kernel (ℝ × A) Jet) (x : ℝ × A) : ℝ≥0∞ := L x finitePart

@[fun_prop] theorem measurable_finiteMass (L : Kernel (ℝ × A) Jet) : Measurable (finiteMass L) :=
  L.measurable_coe measurableSet_finitePart

theorem finiteMass_le_one (L : Kernel (ℝ × A) Jet) [IsMarkovKernel L] (x : ℝ × A) :
    finiteMass L x ≤ 1 := prob_le_one

private theorem scalarAt_finite_of_good (hv : Measurable v) (L : Kernel (ℝ × A) Jet) [IsMarkovKernel L] (x : CrossPlane × A)
    (hg : ∀ᵐ j ∂L (siteOffset v x), Good x.1.1 j) : scalarAt hv L x finitePart = finiteMass L (siteOffset v x) := by
  rw [scalarAt_apply, Measure.map_apply (measurable_eval_at _) measurableSet_finitePart]
  exact measure_congr (hg.mono fun j hj => propext (finite_eval_iff x.1.1 j hj))

/-- The finite probability is constant for a.e. time on **each fixed line**
for the chosen version of `L`; it is not a function of the partner role. -/
theorem ae_scalarAt_finite_on_line (hv : Measurable v) (L : Kernel (ℝ × A) Jet) [IsMarkovKernel L] (H : ℝ) (a : A) :
    ∀ᵐ τ : ℝ, scalarAt hv L ((τ,H + v a*τ),a) finitePart = finiteMass L (H,a) := by
  filter_upwards [ae_good_line (L (H,a))] with τ hτ
  simpa only [siteOffset_on_line] using scalarAt_finite_of_good hv L ((τ,H+v a*τ),a) (by simpa only [siteOffset_on_line] using hτ)

theorem ae_scalarAt_finite (hv : Measurable v) (ρ : Measure A) [SFinite ρ] (L : Kernel (ℝ × A) Jet) [IsMarkovKernel L] :
    ∀ᵐ q : CrossPlane, ∀ᵐ a ∂ρ, scalarAt hv L (q,a) finitePart = finiteMass L (siteOffset v (q,a)) := by
  filter_upwards [ae_good_site hv ρ L] with q hq
  filter_upwards [hq] with a ha
  exact scalarAt_finite_of_good hv L (q,a) ha

def leftSite (x : MarkedCross A B) := (x.1,x.2.1)
def rightSite (x : MarkedCross A B) := (x.1,x.2.2)

theorem measurable_leftSite : Measurable (leftSite (A := A) (B := B)) := measurable_fst.prodMk measurable_snd.fst
theorem measurable_rightSite : Measurable (rightSite (A := A) (B := B)) := measurable_fst.prodMk measurable_snd.snd

/-- The conditional **product** of the two scalar laws (compare `scalarKernel_apply`). -/
def scalarKernel (hv : Measurable v) (hw : Measurable w) (L : Kernel (ℝ × A) Jet) (N : Kernel (ℝ × B) Jet) : Kernel (MarkedCross A B) (Scalar × Scalar) :=
  ((scalarAt hv L).comap leftSite measurable_leftSite) ×ₖ
    ((scalarAt hw N).comap rightSite measurable_rightSite)

instance (hv : Measurable v) (hw : Measurable w) (L : Kernel (ℝ × A) Jet) (N : Kernel (ℝ × B) Jet)
    [IsMarkovKernel L] [IsMarkovKernel N] : IsMarkovKernel (scalarKernel hv hw L N) := by
  unfold scalarKernel; infer_instance

theorem scalarKernel_apply (hv : Measurable v) (hw : Measurable w) (L : Kernel (ℝ × A) Jet) (N : Kernel (ℝ × B) Jet)
    [IsMarkovKernel L] [IsMarkovKernel N] (x : MarkedCross A B) : scalarKernel hv hw L N x =
      (scalarAt hv L (leftSite x)).prod (scalarAt hw N (rightSite x)) := Kernel.prod_apply ..

/-- The joint finite event after cancellation: two linewise finite masses, not
one common random choice of finite/escaping behavior. -/
theorem ae_scalarKernel_finite (hv : Measurable v) (hw : Measurable w) (ρ : Measure A) (σ : Measure B) [SFinite ρ] [SFinite σ]
    (L : Kernel (ℝ × A) Jet) (N : Kernel (ℝ × B) Jet) [IsMarkovKernel L] [IsMarkovKernel N] :
    ∀ᵐ q : CrossPlane, ∀ᵐ ab ∂ρ.prod σ, scalarKernel hv hw L N (q,ab) (finitePart ×ˢ finitePart) =
      finiteMass L (siteOffset v (q,ab.1)) * finiteMass N (siteOffset w (q,ab.2)) := by
  filter_upwards [ae_scalarAt_finite hv ρ L, ae_scalarAt_finite hw σ N] with q hl hr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ρ) (ν := σ)).ae hl,
    (Measure.quasiMeasurePreserving_snd (μ := ρ) (ν := σ)).ae hr] with ab hl' hr'
  rw [scalarKernel_apply, Measure.prod_prod]; exact congrArg₂ (· * ·) hl' hr'

def readPair (p : Observation A B Jet Jet) : Observation A B Scalar Scalar :=
  (p.1, eval p.1.1.1 p.2.1, eval p.1.1.1 p.2.2)

private theorem measurable_eval_comp {t : X → ℝ} {c : X → Jet} (ht : Measurable t) (hc : Measurable c) :
    Measurable (fun x => eval (t x) (c x)) := measurable_eval.comp (ht.prodMk hc)

@[fun_prop] theorem measurable_readPair : Measurable (readPair (A := A) (B := B)) := by
  unfold readPair
  apply Measurable.prodMk measurable_fst; apply Measurable.prodMk
  · exact measurable_eval_comp measurable_fst.fst.fst measurable_snd.fst
  · exact measurable_eval_comp measurable_fst.fst.fst measurable_snd.snd

theorem map_readPair (hv : Measurable v) (hw : Measurable w) (L : Kernel (ℝ × A) Jet) (N : Kernel (ℝ × B) Jet)
    [IsMarkovKernel L] [IsMarkovKernel N] (μ : Measure (MarkedCross A B)) [SFinite μ] :
    (μ ⊗ₘ coeffKernel hv hw L N).map readPair = μ ⊗ₘ scalarKernel hv hw L N := by
  apply Measure.ext_of_lintegral; intro f hf
  rw [lintegral_map hf measurable_readPair, Measure.lintegral_compProd (show Measurable (fun p => f (readPair p)) from hf.comp measurable_readPair),
    Measure.lintegral_compProd hf]; apply lintegral_congr; intro x
  rw [scalarKernel_apply, scalarAt_apply, scalarAt_apply, Measure.map_prod_map _ _ (measurable_eval_at _) (measurable_eval_at _),
    lintegral_map (show Measurable (fun b => f (x,b)) from hf.comp measurable_prodMk_left) ((measurable_eval_at _).prodMap (measurable_eval_at _)), coeffKernel_apply]; rfl

/-- Both good-time tests, now under the actual Jacobian-weighted coefficient law. -/
theorem ae_good_pair (hv : Measurable v) (hw : Measurable w) (ρ : Measure A) (σ : Measure B) [SFinite ρ] [SFinite σ]
    (L : Kernel (ℝ × A) Jet) (N : Kernel (ℝ × B) Jet) [IsMarkovKernel L] [IsMarkovKernel N] :
    ∀ᵐ p ∂baseLaw v w ρ σ ⊗ₘ coeffKernel hv hw L N, Good p.1.1.1 p.2.1 ∧ Good p.1.1.1 p.2.2 := by
  have ml := measurableSet_goodDraw (L.comap _ (measurable_siteOffset hv)) measurable_fst.fst
  have mr := measurableSet_goodDraw (N.comap _ (measurable_siteOffset hw)) measurable_fst.fst
  have hA : ∀ᵐ x ∂(volume : Measure CrossPlane).prod (ρ.prod σ),
      (∀ᵐ j ∂L (siteOffset v (leftSite x)), Good x.1.1 j) ∧ (∀ᵐ j ∂N (siteOffset w (rightSite x)), Good x.1.1 j) := by
    apply (Measure.ae_prod_iff_ae_ae (((measurable_fst.prodMk measurable_snd.fst) ml).inter ((measurable_fst.prodMk measurable_snd.snd) mr))).mpr
    filter_upwards [ae_good_site hv ρ L, ae_good_site hw σ N] with q hq hq'
    exact (Measure.quasiMeasurePreserving_fst.ae hq).and (Measure.quasiMeasurePreserving_snd.ae hq')
  have ac : baseLaw v w ρ σ ≪ (volume : Measure CrossPlane).prod (ρ.prod σ) :=
    Measure.AbsolutelyContinuous.rfl.prod (withDensity_absolutelyContinuous _ _)
  apply Measure.ae_compProd_of_ae_ae (((measurable_fst.fst.fst.prodMk measurable_snd.fst) measurableSet_good).inter
    ((measurable_fst.fst.fst.prodMk measurable_snd.snd) measurableSet_good))
  filter_upwards [ac.ae_le hA] with x hx
  rw [coeffKernel_apply]; exact (Measure.quasiMeasurePreserving_fst.ae hx.1).and (Measure.quasiMeasurePreserving_snd.ae hx.2)

end
end E101.Stationary.JetSample
