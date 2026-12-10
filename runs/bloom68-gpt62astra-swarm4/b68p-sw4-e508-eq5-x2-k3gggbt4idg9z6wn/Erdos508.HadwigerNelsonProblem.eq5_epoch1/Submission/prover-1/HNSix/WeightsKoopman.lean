import Submission.HNSix.BridgeSpec

/-! The Koopman operators act by pullback of real `L²` functions of a proper
coloring. Only the individual plane symmetries are assumed measure preserving. -/
noncomputable section
namespace HNSix.Weights
open MeasureTheory Filter
open ProperColoring

variable {μ : Measure ProperColoring}

private theorem comp_eq {a b : ProperColoring → ProperColoring}
    (ha : MeasurePreserving a μ μ) (hb : MeasurePreserving b μ μ)
    (h : ∀ ω, a ω = b ω) (v : ColorL2 μ) :
    Lp.compMeasurePreserving a ha v = Lp.compMeasurePreserving b hb v := by
  cases funext h
  rfl

/-- Pullback along a symmetry of the law, as a surjective linear isometry. -/
def pull (e : ProperColoring ≃ₜ ProperColoring) (he : MeasurePreserving e μ μ) :
    ColorL2 μ ≃ₗᵢ[ℝ] ColorL2 μ :=
  let hi : MeasurePreserving e.symm μ μ := MeasurePreserving.symm e.toMeasurableEquiv he
  { Lp.compMeasurePreservingₗ ℝ e he with
    invFun := Lp.compMeasurePreserving e.symm hi
    left_inv := fun v => by
      change Lp.compMeasurePreserving e.symm hi (Lp.compMeasurePreserving e he v) = v
      rw [← Lp.compMeasurePreserving_comp_apply]
      exact (comp_eq _ (MeasurePreserving.id μ) e.apply_symm_apply v).trans
        (Lp.compMeasurePreserving_id_apply v)
    right_inv := fun v => by
      change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving e.symm hi v) = v
      rw [← Lp.compMeasurePreserving_comp_apply]
      exact (comp_eq _ (MeasurePreserving.id μ) e.symm_apply_apply v).trans
        (Lp.compMeasurePreserving_id_apply v)
    norm_map' := fun v => Lp.norm_compMeasurePreserving v he }

theorem pull_ae {e : ProperColoring ≃ₜ ProperColoring} (he : MeasurePreserving e μ μ)
    {v : ColorL2 μ} {g : ProperColoring → ℝ} (hv : ⇑v =ᵐ[μ] g) :
    ⇑(pull e he v) =ᵐ[μ] g ∘ e :=
  (Lp.coeFn_compMeasurePreserving v he).trans (he.quasiMeasurePreserving.ae_eq hv)

variable (ht : ∀ a : ℂ, MeasurePreserving (ProperColoring.translate a) μ μ)

/-- Representation on all of real `L²`, with no orbit continuity assumption. -/
def rep : TrRep ℂ (ColorL2 μ) where
  U a := pull (ProperColoring.translate a) (ht a)
  zero v := by
    change Lp.compMeasurePreserving _ _ v = v
    refine (comp_eq _ (MeasurePreserving.id μ) (fun ω => ?_) v).trans
      (Lp.compMeasurePreserving_id_apply v)
    apply Subtype.ext; funext z; simp
  add a b v := by
    change Lp.compMeasurePreserving _ _ v = Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)
    rw [← Lp.compMeasurePreserving_comp_apply]
    apply comp_eq; intro ω; apply Subtype.ext; funext z
    simp [add_assoc, add_comm a b]

/-- Rotations normalize translations on `L²`. -/
theorem rotate_translate {u : ℂ} {hu : ‖u‖ = 1} (hr : MeasurePreserving (rotate u hu) μ μ)
    (z : ℂ) (v : ColorL2 μ) :
    pull (rotate u hu) hr ((rep ht).U z v) = (rep ht).U (u*z) (pull (rotate u hu) hr v) := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v) =
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  apply comp_eq; intro ω; apply Subtype.ext; funext p
  simp [mul_add]

theorem translate_nonneg (z : ℂ) {v : ColorL2 μ} (hv : ∀ᵐ ω ∂μ, 0 ≤ v ω) :
    ∀ᵐ ω ∂μ, 0 ≤ (rep ht).U z v ω := by
  filter_upwards [Lp.coeFn_compMeasurePreserving v (ht z), (ht z).quasiMeasurePreserving.ae hv]
    with ω h h' using h.ge.trans' h'

theorem translate_negPart (z : ℂ) (v : ColorL2 μ) :
    (rep ht).U z (Lp.negPart v) = Lp.negPart ((rep ht).U z v) := by
  apply Lp.ext
  filter_upwards [pull_ae (ht z) (Lp.coeFn_negPart_eq_max v),
    Lp.coeFn_negPart_eq_max ((rep ht).U z v), Lp.coeFn_compMeasurePreserving v (ht z)] with ω h h' h''
  change _ = max (-v (ProperColoring.translate z ω)) 0 at h
  change (rep ht).U z v ω = _ at h''
  rw [h',h'']; exact h

variable [IsProbabilityMeasure μ]

private theorem colorEvent_meas (i : Hue) : MeasurableSet {ω : ProperColoring | ω.val 0 = i} :=
  (measurable_eval 0) (measurableSet_singleton i)

def colorVec (i : Hue) : ColorL2 μ :=
  indicatorConstLp 2 (s := {ω : ProperColoring | ω.val 0 = i})
    (colorEvent_meas i) (measure_ne_top _ _) (1 : ℝ)

theorem colorVec_ae (i : Hue) :
    ⇑(colorVec (μ := μ) i) =ᵐ[μ] fun ω => if ω.val 0 = i then 1 else 0 := by
  refine (indicatorConstLp_coeFn (p := 2) (hs := colorEvent_meas i) (hμs := measure_ne_top μ _)
    (c := (1 : ℝ))).mono fun ω h => ?_
  simpa [Set.indicator_apply, colorVec] using h

theorem translate_colorVec_ae (z : ℂ) (i : Hue) :
    ⇑((rep ht).U z (colorVec i)) =ᵐ[μ] fun ω => if ω.val z = i then 1 else 0 := by
  simpa [rep, Function.comp_def] using pull_ae (ht z) (colorVec_ae i)

theorem rotate_colorVec {u : ℂ} {hu : ‖u‖ = 1} (hr : MeasurePreserving (rotate u hu) μ μ)
    (i : Hue) : pull (rotate u hu) hr (colorVec i) = colorVec i := by
  apply Lp.ext
  apply EventuallyEq.trans _ (colorVec_ae i).symm
  simpa [Function.comp_def] using pull_ae hr (colorVec_ae i)

theorem sum_colorVec : (∑ i, colorVec (μ := μ) i) = Lp.const 2 μ (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (colorVec (μ := μ)),
    eventually_all.mpr (colorVec_ae (μ := μ)), Lp.coeFn_const 2 μ (1 : ℝ)] with ω h h' hc
  rw [h,hc]; simp [h']

theorem translate_one (z : ℂ) : (rep ht).U z (Lp.const 2 μ (1 : ℝ)) = Lp.const 2 μ (1 : ℝ) := by
  apply Lp.ext
  exact (pull_ae (ht z) (Lp.coeFn_const 2 μ (1 : ℝ))).trans (Lp.coeFn_const 2 μ (1 : ℝ)).symm

/-- The original color indicators at unit distance have disjoint support. -/
theorem colorVec_orth (i : Hue) (x y : ℂ) (hxy : dist x y = 1) :
    inner ℝ ((rep ht).U x (colorVec i)) ((rep ht).U y (colorVec i)) = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [translate_colorVec_ae ht x i, translate_colorVec_ae ht y i] with ω hx hy
  have hn := ω.property x y hxy
  by_cases hi : ω.val x = i
  · have hj : ω.val y ≠ i := fun h => hn (hi.trans h.symm)
    simp [hy,hj]
  · simp [hx,hi]

end HNSix.Weights
