import Submission.E101.Process.CoreMoment

/-! # Counting even the parent lines which cross the square between witnesses

For the oversize test count every used parent name whose *whole line* meets
the closed physical square. This can be larger than `whole`, which only counts
names actually witnessed on the crop's live tiles. Both counts are dominated
by the stationary vertical bin slab; its finiteness is proved before `toReal`.
-/
namespace E101.Process.Core
open MeasureTheory Finset Filter
open scoped Classical ENNReal
noncomputable section

/-- A closed-square line intersection is an exact scalar Borel predicate. -/
theorem meets_iff {R : ℝ} (hR : 0 ≤ R) (o v : ℝ) :
    (∃ t : ℝ, |t| ≤ R ∧ |o+v*t| ≤ R) ↔ |o| ≤ R + |v| * R := by
  constructor
  · rintro ⟨t,ht,hy⟩
    calc |o| = |(o+v*t)-v*t| := by rw [add_sub_cancel_right]
         _ ≤ |o+v*t| + |v*t| := abs_sub ..
         _ ≤ _ := by rw [abs_mul]; gcongr
  · intro h
    by_cases ho : |o| ≤ R
    · exact ⟨0,by simpa using hR,by simpa using ho⟩
    have hv : v ≠ 0 := by rintro rfl; exact ho (by simpa using h)
    have y (b : ℝ) : o+v*((b-o)/v) = b := by field_simp; ring
    by_cases s : 0 ≤ o
    · rw [abs_of_nonneg s] at h ho
      refine ⟨(R-o)/v,?_,by rw [y,abs_of_nonneg hR]⟩
      rw [abs_div,div_le_iff₀ (abs_pos.mpr hv),abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge ho)),mul_comm]
      linarith
    · rw [abs_of_neg (lt_of_not_ge s)] at h ho
      refine ⟨(-R-o)/v,?_,by rw [y,abs_neg,abs_of_nonneg hR]⟩
      rw [abs_div,div_le_iff₀ (abs_pos.mpr hv),abs_of_nonneg (by linarith : 0 ≤ -R-o),mul_comm]
      linarith

/-- Counts distinct *used names in the entire parent*, not flags or sites in the box. -/
def crossingCount (n : ℕ) (x : Code) : ℝ≥0∞ := wireSum x fun i =>
  if |x.off i| ≤ n + |x.vel i| * n then 1 else 0

theorem crossingCount_eq (n : ℕ) (x : Code) : crossingCount n x = wireSum x (fun i =>
    if ∃ t : ℝ, |t| ≤ n ∧ |x.off i + x.vel i*t| ≤ n then 1 else 0) := by
  simp only [meets_iff n.cast_nonneg,crossingCount]

@[fun_prop] theorem measurable_crossingCount (n : ℕ) : Measurable (crossingCount n) := by
  apply measurable_wireSum measurable_id; intro i
  exact Measurable.ite (measurableSet_le (Code.measurable_off i).abs
    (measurable_const.add ((Code.measurable_vel i).abs.mul measurable_const))) measurable_const measurable_const

/-- The whole lines of all crop witnesses really do intersect the physical square. -/
theorem whole_le_crossingCount {n : ℕ} {x : Code} (h : NameLaw x) :
    ((whole n x).card : ℝ≥0∞) ≤ crossingCount n x := by
  rw [crossingCount_eq,wireSum_eq_tsum]
  apply le_trans _ (ENNReal.sum_le_tsum (whole n x))
  calc _ = ∑ _ ∈ whole n x, (1 : ℝ≥0∞) := by simp
       _ ≤ _ := by
         apply sum_le_sum; intro i hi
         obtain ⟨p,hp,he⟩ := mem_names.mp hi
         obtain ⟨hs,j,rfl⟩ := mem_table.mp he
         have hl : x.live (p,j).1 = true := (mem_liveRows.mp hp).2
         obtain ⟨_,_,hv,ho⟩ := h.same_data (h.same_repOf hl)
         obtain ⟨ht,hy⟩ := pos_bounds x hs
         have hit : ∃ t : ℝ, |t| ≤ n ∧ |x.off (p,j) + x.vel (p,j)*t| ≤ n :=
           ⟨_,ht,by simpa only [Code.off,sub_add_cancel] using hy⟩
         simp only [if_pos (h.isRep_repOf hl),← hv,← ho,if_pos hit,le_rfl]

def slab (n : ℕ) (x : Code) : ℝ≥0∞ := ∑ k ∈ bins n, bin k x

theorem crossingCount_le_slab (n : ℕ) (x : Code) : crossingCount n x ≤ slab n x := by
  change _ ≤ ∑ k ∈ Finset.Ico (-2*(n : ℤ)) (2*(n : ℤ)+1), unitStrip x k (fun _ => 1)
  rw [← wireStrip_Ico_eq_sum_unitStrip,wireStrip,crossingCount]
  apply wireSum_mono; intro i
  split_ifs with h inside inside
  · rfl
  · exfalso; apply inside; push_cast
    have bound := h.trans (add_le_add_right (mul_le_mul_of_nonneg_right (speed_bound x i) n.cast_nonneg) _)
    obtain ⟨lo,hi⟩ := abs_le.mp bound; constructor <;> linarith
  all_goals exact bot_le

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
    (D : IsDrawing μ gap X)
include D

theorem slab_finite (n : ℕ) : ∀ᵐ z ∂μ, slab n (X z) < ∞ := by
  filter_upwards [ae_all_iff.mpr fun k => (bin_moment D k).1] with z hz
  exact ENNReal.sum_lt_top.mpr fun i _ => hz i

private theorem real_slab (n : ℕ) : (fun z => (slab n (X z)).toReal) =ᵐ[μ]
    fun z => ∑ k ∈ bins n, (bin k (X z)).toReal := by
  filter_upwards [ae_all_iff.mpr fun k => (bin_moment D k).1] with z hz
  exact ENNReal.toReal_sum fun k _ => (hz k).ne

theorem integrable_slab (n : ℕ) : Integrable (fun z => (slab n (X z)).toReal) μ :=
  (integrable_finsetSum (bins n) (fun k _ => (bin_moment D k).2)).congr (real_slab D n).symm

theorem crossingCount_finite (n : ℕ) : ∀ᵐ z ∂μ, crossingCount n (X z) < ∞ :=
  (slab_finite D n).mono fun z hz => (crossingCount_le_slab n (X z)).trans_lt hz

theorem integrable_crossingCount (n : ℕ) : Integrable (fun z => (crossingCount n (X z)).toReal) μ := by
  apply (integrable_slab D n).mono' (((measurable_crossingCount n).comp D.measurable).ennreal_toReal.aestronglyMeasurable)
  filter_upwards [slab_finite D n] with z hz
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hz.ne (crossingCount_le_slab n (X z))

variable [MeasurableConstVAdd Cell Ω]

theorem integral_slab (n : ℕ) : (∫ z, (slab n (X z)).toReal ∂μ) =
    (4*(n : ℝ)+1) * ∫ z, (bin 0 (X z)).toReal ∂μ := (integral_congr_ae (real_slab D n)).trans (integral_bins D n)

theorem integral_crossingCount (n : ℕ) : (∫ z, (crossingCount n (X z)).toReal ∂μ) ≤
    (4*(n : ℝ)+1) * ∫ z, (bin 0 (X z)).toReal ∂μ := by
  rw [← integral_slab D]
  exact integral_mono_ae (integrable_crossingCount D n) (integrable_slab D n)
    ((slab_finite D n).mono fun z hz => ENNReal.toReal_mono hz.ne (crossingCount_le_slab n (X z)))

/-- A linear first moment even for the strengthened pre-peel oversize gate. -/
theorem exists_crossing_budget : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    (∫ z, (crossingCount n (X z)).toReal ∂μ) ≤ K*n := by
  let u := ∫ z, (bin 0 (X z)).toReal ∂μ
  have hu : 0 ≤ u := integral_nonneg fun _ => ENNReal.toReal_nonneg
  refine ⟨5*u+1,by positivity,fun n hn => (integral_crossingCount D n).trans ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  change (4*(n : ℝ)+1)*u ≤ _; nlinarith [mul_nonneg (sub_nonneg.mpr hn') hu]

end
end E101.Process.Core
