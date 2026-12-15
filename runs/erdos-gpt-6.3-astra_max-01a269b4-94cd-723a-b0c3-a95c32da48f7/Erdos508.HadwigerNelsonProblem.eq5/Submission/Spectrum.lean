import Submission.Window
import Submission.WindowsGrowth

/-!
# Spectral representation of a coloring model

The finite-window measures realize increasingly accurate approximations
to the two-point correlations. Pass to a measure on the full character
space by compactness. The character evaluations span a separating star
algebra, so the representing measure is unique and inherits radiality.
-/

open MeasureTheory Set Filter Topology BoundedContinuousFunction
noncomputable section
namespace HN.Harm

private def coeff (z : A) : X →ᵇ ℂ := .mkOfCompact ⟨ev z, continuous_ev z⟩

private def polys : StarSubalgebra ℂ (X →ᵇ ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range coeff)
  star_mem' := by
    change Algebra.adjoin ℂ (range coeff) ≤ star (Algebra.adjoin ℂ (range coeff))
    apply Algebra.adjoin_le
    rintro _ ⟨z,rfl⟩
    refine Algebra.subset_adjoin ⟨-z,?_⟩
    ext1 χ
    exact ev_neg z χ

private lemma polys_span : polys.toSubalgebra.toSubmodule = Submodule.span ℂ (range coeff) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans (fun _ => Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_)
    Submodule.subset_span
  · ext1 χ
    exact ev_zero χ
  · rintro _ _ _ _ ⟨z,rfl⟩ ⟨w,rfl⟩
    refine ⟨z+w,?_⟩
    ext1 χ
    exact ev_add z w χ

private lemma polys_sep : (polys.map (toContinuousMapStarₐ ℂ)).SeparatesPoints := by
  intro χ ψ hne
  have : ∃ z : A, ev z χ ≠ ev z ψ := by
    by_contra! h
    exact hne (AddChar.ext _ _ fun z => Subtype.ext (h z))
  obtain ⟨z,hz⟩ := this
  have hm : coeff z ∈ polys := Algebra.subset_adjoin (mem_range_self z)
  exact ⟨_,⟨_,StarSubalgebra.mem_map.mpr ⟨coeff z,hm,rfl⟩,rfl⟩,hz⟩

private lemma ev_ext {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z, (∫ χ, ev z χ ∂μ) = ∫ χ, ev z χ ∂ν) : μ = ν := by
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish polys_sep
  intro g hg
  change g ∈ polys.toSubalgebra.toSubmodule at hg
  rw [polys_span] at hg
  induction hg using Submodule.span_induction with
  | mem g hg => obtain ⟨z,rfl⟩ := hg; exact h z
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [BoundedContinuousFunction.add_apply,integral_add (x.integrable μ) (y.integrable μ),hx,hy,
      integral_add (x.integrable ν) (y.integrable ν)]
  | smul a x _ hx => simp only [BoundedContinuousFunction.smul_apply,integral_smul,hx]

private lemma continuous_coeff (z : A) :
    Continuous (fun μ : ProbabilityMeasure X => ∫ χ, ev z χ ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro μ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id (x := 𝓝 μ)) (coeff z)

variable {σ : Measure Config} [IsProbabilityMeasure σ] {f : A → ℝ}

private lemma finite_fit (h : Model σ f) (S : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : ProbabilityMeasure X, ∀ z ∈ S, ‖(∫ χ, ev z χ ∂μ) - (f z : ℂ)‖ ≤ ε := by
  obtain ⟨P,hP,hfit⟩ := large_window S hε
  obtain ⟨μ,hμ,hint⟩ := window_spectrum h P hP
  refine ⟨⟨μ,hμ⟩,fun z hz => ?_⟩
  change ‖(∫ χ, ev z χ ∂μ) - (f z : ℂ)‖ ≤ ε
  rw [hint, ← Complex.ofReal_sub,Complex.norm_real,← sub_one_mul,norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (h.bound z)).trans ?_
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (overlap_le P hP z))]
  linarith [hfit z hz]

/-- Radial spectral representation on the dual of the discrete additive group. -/
theorem Model.spectrum (h : Model σ f) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ Radial μ ∧
      ∀ z, (∫ χ, ev z χ ∂μ) = (f z : ℂ) := by
  let C (i : A × ℕ) : Set (ProbabilityMeasure X) :=
    {μ | ‖(∫ χ, ev i.1 χ ∂μ) - (f i.1 : ℂ)‖ ≤ 1 / (i.2 + 1 : ℝ)}
  have hc : ∀ i, IsClosed (C i) := fun i =>
    isClosed_le ((continuous_coeff i.1).sub continuous_const).norm continuous_const
  have hf (T : Finset (A × ℕ)) : (univ ∩ ⋂ i ∈ T, C i).Nonempty := by
    obtain ⟨μ,hμ⟩ := finite_fit h (T.image Prod.fst)
      (show 0 < 1 / ((T.sup Prod.snd : ℕ) + 1 : ℝ) by positivity)
    refine ⟨μ,mem_univ _,mem_iInter₂.mpr fun i hi => ?_⟩
    have hle : (i.2 : ℝ) ≤ ↑(T.sup Prod.snd) := Nat.cast_le.mpr (Finset.le_sup (f := Prod.snd) hi)
    exact (hμ i.1 (Finset.mem_image_of_mem _ hi)).trans
      (one_div_le_one_div_of_le (by positivity) (add_le_add hle le_rfl))
  obtain ⟨μ,-,hμ⟩ := isCompact_univ.inter_iInter_nonempty C hc hf
  have he (z : A) : (∫ χ, ev z χ ∂μ) = (f z : ℂ) := by
    by_contra hn
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    exact hn.not_ge (mem_iInter.mp hμ (z,n))
  refine ⟨μ,μ.property,?_,he⟩
  intro u hu
  have hm := (continuous_act u).measurable
  refine ⟨hm,ev_ext fun z => ?_⟩
  rw [integral_map hm.aemeasurable (continuous_ev z).aestronglyMeasurable,he]
  simp only [ev_act,he,h.radial u hu]

end HN.Harm
