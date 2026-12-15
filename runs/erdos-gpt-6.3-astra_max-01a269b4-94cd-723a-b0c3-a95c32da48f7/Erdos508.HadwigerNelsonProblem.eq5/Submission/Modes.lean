import Submission.Means

/-!
# Isometries on the spectral Hilbert space

We use complex-valued functions but view them as a real Hilbert space,
so all convex combinations and inner products will transfer directly to
real-valued color indicators. No continuity in `z` is assumed here.
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace HN.Harm

abbrev H (μ : Measure X) := Lp ℂ 2 μ

variable {μ : Measure X}

private lemma mul_mem (z : A) (v : H μ) : MemLp (fun χ => ev z χ * v χ) 2 μ := by
  apply (Lp.memLp v).mono ((continuous_ev z).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
  exact .of_forall fun χ => by rw [Pi.mul_apply,norm_mul,ev_norm,one_mul]

private def mulEval (z : A) (v : H μ) : H μ := (mul_mem z v).toLp _

private lemma mulEval_ae (z : A) (v : H μ) :
    (mulEval z v : X → ℂ) =ᵐ[μ] fun χ => ev z χ * v χ := (mul_mem z v).coeFn_toLp

/-- The representation of translations by modulation, defined even at
frequencies where the representation may be discontinuous. -/
def modulate (z : A) : H μ →ₗᵢ[ℝ] H μ where
  toFun := mulEval z
  map_add' v w := by
    apply Lp.ext
    filter_upwards [mulEval_ae z (v+w),Lp.coeFn_add v w,
      Lp.coeFn_add (mulEval z v) (mulEval z w),mulEval_ae z v,mulEval_ae z w]
      with χ h₀ h₁ h₂ h₃ h₄
    simp only [h₀,h₁,h₂,Pi.add_apply,h₃,h₄,mul_add]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [mulEval_ae z (c • v),Lp.coeFn_smul c v,
      Lp.coeFn_smul c (mulEval z v),mulEval_ae z v] with χ h₀ h₁ h₂ h₃
    simp only [h₀,h₁,RingHom.id_apply,h₂,Pi.smul_apply,h₃,mul_smul_comm]
  norm_map' v := by
    have he : ∀ᵐ χ ∂μ, ‖mulEval z v χ‖ = ‖v χ‖ := by
      filter_upwards [mulEval_ae z v] with χ hχ
      rw [hχ,norm_mul,ev_norm,one_mul]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

lemma modulate_ae (z : A) (v : H μ) :
    (modulate z v : X → ℂ) =ᵐ[μ] fun χ => ev z χ * v χ := mulEval_ae z v

@[simp] lemma modulate_zero (v : H μ) : modulate 0 v = v := by
  apply Lp.ext
  filter_upwards [modulate_ae 0 v] with χ h
  rw [h,ev_zero,one_mul]

lemma modulate_add (z w : A) (v : H μ) : modulate (z+w) v = modulate z (modulate w v) := by
  apply Lp.ext
  filter_upwards [modulate_ae (z+w) v,modulate_ae z (modulate w v),modulate_ae w v] with χ h g e
  rw [h,g,e,ev_add,mul_assoc]

lemma modulate_dist (z w : A) (v : H μ) :
    dist (modulate z v) (modulate w v) = dist (modulate (z-w) v) v := by
  conv_lhs => lhs; rw [← add_sub_cancel w z,modulate_add]
  exact (modulate w).isometry.dist_eq _ _

variable [IsFiniteMeasure μ]

/-- Basic character evaluation considered as an element of `L²`. -/
def mode (μ : Measure X) [IsFiniteMeasure μ] (z : A) : H μ :=
  (MemLp.of_bound (continuous_ev z).aestronglyMeasurable 1
    (.of_forall fun χ => (ev_norm z χ).le) (p := 2) (μ := μ)).toLp _

lemma mode_ae (μ : Measure X) [IsFiniteMeasure μ] (z : A) :
    (mode μ z : X → ℂ) =ᵐ[μ] ev z := MemLp.coeFn_toLp _

lemma modulate_mode (μ : Measure X) [IsFiniteMeasure μ] (z w : A) :
    modulate z (mode μ w) = mode μ (z+w) := by
  apply Lp.ext
  filter_upwards [modulate_ae z (mode μ w),mode_ae μ w,mode_ae μ (z+w)] with χ h g e
  rw [h,g,e,ev_add]

lemma modulate_avg (μ : Measure X) [IsFiniteMeasure μ] (z : A) (m : Mix) :
    modulate z (m.avg (mode μ)) = m.avg (fun t => mode μ (z+t)) := by
  simp only [Mix.avg,map_sum,map_smul,modulate_mode]

lemma rotate_mode (hr : Radial μ) {u : A} (hu : ‖u‖ = 1) (z : A) :
    Lp.compMeasurePreservingₗᵢ ℝ _ (hr u hu) (mode μ z) = mode μ (u*z) := by
  apply Lp.ext
  have he := Lp.coeFn_compMeasurePreserving (mode μ z) (hr u hu)
  exact (he.trans ((hr u hu).quasiMeasurePreserving.ae_eq (mode_ae μ z))).trans
    (mode_ae μ (u*z)).symm

lemma inner_mode (z w : A) : ⟪mode μ z,mode μ w⟫ = (∫ χ, ev (w-z) χ ∂μ).re := by
  rw [L2.inner_def]
  change _ = RCLike.re (∫ χ, ev (w-z) χ ∂μ)
  rw [← integral_re (integrable_ev _ μ)]
  refine integral_congr_ae ?_
  filter_upwards [mode_ae μ z,mode_ae μ w] with χ h g
  rw [h,g,real_inner_eq_re_inner ℂ,RCLike.inner_apply,ev_sub]

end HN.Harm
