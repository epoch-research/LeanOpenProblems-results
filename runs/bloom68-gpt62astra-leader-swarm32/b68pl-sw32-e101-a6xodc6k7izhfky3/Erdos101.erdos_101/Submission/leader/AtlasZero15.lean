import Submission.AtlasGood15
import Submission.ModelObserve30
import Submission.SceneActual1

/-! # Exclusion on the stationary number-field model

The connected-chart atlas and the measured adelic observation use the same four
occurrences at each hot site.  The same samplewise catalogue of true rows supplies
both the genuine mixed-subspace bound and the final normalized-character test.
No stationarity of its ephemeral row labels or parameters is needed. -/
namespace Erdos101.AtlasZero15
open Filter MeasureTheory AtlasRoot15 SquareErgodic15 IntrinsicObserve30 ModelObserve30
open scoped NumberField Classical
noncomputable section
universe a u v
variable {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Field K]
variable {d : ℕ} {L : Ω → Type*} (C : SpatialPath15.Model Ω K (Fin 4) L d)

theorem row_nonzero (hb : ∀ᵐ ω ∂μ, HotWorld C ω → RowBook.{a} C ω) :
    ∀ᵐ ω ∂μ, ∀ z, C.hot ω z → ∀ i, vector C ω z i ≠ 0 := by
  filter_upwards [hb] with ω hb z hz i
  obtain ⟨U,_⟩ := hb ⟨z,hz⟩
  exact U.nz z i hz

/-- Literal true-row counts of the frequency catalogue on the same symmetric square;
if a world is empty the mixed count vanishes without choosing any catalogue. -/
theorem row_mixed [Infinite K] (σ : K →+* ℝ) (hb : ∀ᵐ ω ∂μ, HotWorld C ω → RowBook.{a} C ω) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 < t → ∀ᶠ r in atTop, ∀ S : Submodule K (Fin d → K), S ≠ ⊤ →
      (((C.web ω).mixedSet (C.q ω) S (C.patch ω r)).card : ℝ) ≤ t*(r:ℝ)^2 := by
  filter_upwards [hb] with ω hb t ht
  by_cases H : HotWorld C ω
  · obtain ⟨U,hC⟩ := hb H
    obtain ⟨l,hl⟩ := exists_nat_gt (1/t)
    have hl' : 0 < (l:ℝ) := (div_pos zero_lt_one ht).trans hl
    have hlt : 1 < (l:ℝ)*t := (div_lt_iff₀ ht).mp hl
    have hM := U.B.uniform_mixed DirectionEnd1.verifiedSpatial σ (C.patch ω) hC l (by exact_mod_cast hl')
    filter_upwards [hM] with r hr S _
    have hS : (C.web ω).mixedSet (C.q ω) S (C.patch ω r) = (C.patch ω r).filter (U.B.Mixed S) := by
      ext e; simp only [SpanPath15.Web.mixedSet, Finset.mem_filter, SpanPath15.Web.mixed, SpanPath15.Web.hit,
        MixedScene1.Web.Mixed,U.row_eq]; rfl
    rw [hS]
    have hm : (l:ℝ)*((C.patch ω r).filter (U.B.Mixed S)).card ≤ (r:ℝ)^2 := by exact_mod_cast (hr S).le
    apply (mul_le_mul_iff_right₀ hl').mp
    have ht' := mul_le_mul_of_nonneg_right hlt.le (sq_nonneg (r:ℝ))
    exact hm.trans (by simpa only [one_mul,mul_assoc] using ht')
  · exact .of_forall fun r S _ ↦ by
      have he : C.patch ω r = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e _ ↦ H ⟨e,e.2⟩
      simp only [he, SpanPath15.Web.mixedSet,Finset.filter_empty,Finset.card_empty,Nat.cast_zero]
      positivity

variable [NumberField K] [MeasurableSpace K] [MeasurableSingletonClass K] [NeZero d]

/-- With the disk atlas already evaluated (e.g. using an occurrence-chart producer),
only the two true pathwise outputs are needed: the sparse catalogue and the retained
ordinal web.  The fallback on the vacant world is internal to the observation proof. -/
theorem zero_of_ready [IsFiniteMeasure μ] (A : ZAction μ) (σ : K →+* ℝ)
    (hh : ∀ z, Measurable (C.hot · z)) (hq : ∀ z i, Measurable (fun ω ↦ vector C ω z i))
    (ht : ∀ g, ∀ᵐ ω ∂μ, Nonempty (Rechart C g ω (A.run g ω)))
    (hb : ∀ᵐ ω ∂μ, HotWorld C ω → RowBook.{a} C ω)
    (hw : ∀ᵐ ω ∂μ, HotWorld C ω → Nonempty (AtlasGood15.Realization.{u,v} (C.hot ω) (AtlasDisk15.rays C ω)))
    (hr : ∀ᵐ ω ∂μ, HotWorld C ω → ∀ W : ℝ → Finset AtlasDisk15.Z, AtlasDisk15.Disks W →
      ∀ b > (1:ℝ), AtlasDisk15.Inputs C (𝓞 K) ω W b) : μ {ω | C.hot ω 0} = 0 :=
  zero_model C A σ DirectionEnd1.verifiedSpatial hh hq ht hb
    (AtlasGood15.good_of_ready C (𝓞 K) hr (row_nonzero C hb) hw)

/-- End-to-end at a relatively stationary connected, full-span number-field chart.
Only the true geometric web and catalogue and the chart's directly measurable action
and rank tests remain; there is no frequency, cofinite-place, `Gap`, shape or S-unit
input to this theorem. -/
theorem zero_of_connected [IsProbabilityMeasure μ] (A : ZAction μ) (σ : K →+* ℝ)
    (hm : C.MeasTests) (hq : ∀ z i, Measurable (fun ω ↦ vector C ω z i))
    (ht : ∀ g, ∀ᵐ ω ∂μ, Nonempty (Rechart C g ω (A.run g ω)))
    (hc : ∀ g, ∀ᵐ ω ∂μ, C.Covariant g ω (A.run g ω))
    (hg : ∀ᵐ ω ∂μ, ∀ x y, Relation.ReflTransGen (C.web ω).linked x y)
    (hs : ∀ᵐ ω ∂μ, Submodule.span K {s | ∃ e : C.Live ω, ∃ i, C.q ω ((C.web ω).row e i) = s} = ⊤)
    (hb : ∀ᵐ ω ∂μ, HotWorld C ω → RowBook.{a} C ω)
    (hw : ∀ᵐ ω ∂μ, HotWorld C ω → Nonempty (AtlasGood15.Realization.{u,v} (C.hot ω) (AtlasDisk15.rays C ω))) :
    μ {ω | C.hot ω 0} = 0 := by
  let : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have hp := C.position A hm hc hg hs (row_mixed C σ hb)
  exact zero_of_ready C A σ hm.hot hq ht hb hw (AtlasDisk15.ready C (𝓞 K) A hm.hot hq ht (row_nonzero C hb) hp)

end
end Erdos101.AtlasZero15
