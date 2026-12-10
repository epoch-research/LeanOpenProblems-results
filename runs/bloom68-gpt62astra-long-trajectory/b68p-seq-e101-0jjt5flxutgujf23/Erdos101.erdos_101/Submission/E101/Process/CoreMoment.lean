import Submission.E101.Process.CoreWindow

/-! # First moments in a spatial square

All four witnesses at every live row are counted by their distinct whole
parent names. Their intercepts lie in `[-2n,2n]`. Partition its cover
`[-2n,2n+1)` into integer unit bins; vertical stationarity makes the means
identical, not the samples. No uniform bound on the supplied strip moments
as a function of radius and no ergodic theorem are used.
-/
namespace E101.Process.Core
open MeasureTheory Finset Filter
open scoped Classical ENNReal
noncomputable section

def bins (n : ℕ) := Finset.Ico (-2*(n : ℤ)) (2*(n : ℤ)+1)
@[simp] theorem bins_card (n : ℕ) : (bins n).card = 4*n+1 := by rw [bins,Int.card_Ico]; omega

def bin (k : ℤ) (x : Code) := unitStrip x k (fun _ => 1)

@[fun_prop] theorem measurable_bin (k : ℤ) : Measurable (bin k) :=
  measurable_unitStrip measurable_id _ fun _ => measurable_const

/-- Before averaging: each whole name contributes one in exactly one bin,
regardless of the number or positions of its witness flags in the crop. -/
theorem whole_le_bins {n : ℕ} {x : Code} (h : NameLaw x) :
    ((whole n x).card : ℝ≥0∞) ≤ ∑ k ∈ bins n, bin k x := by
  let a : ℤ := -2*(n : ℤ); let b : ℤ := 2*(n : ℤ)+1
  change _ ≤ ∑ k ∈ Finset.Ico a b, unitStrip x k (fun _ => 1)
  rw [← wireStrip_Ico_eq_sum_unitStrip,wireStrip,wireSum_eq_tsum]
  apply le_trans _ (ENNReal.sum_le_tsum (whole n x))
  have each (i : Flag) (hi : i ∈ whole n x) : isRep x i ∧ x.off i ∈ Set.Ico (a : ℝ) (b : ℝ) := by
    obtain ⟨p,hp,he⟩ := mem_names.mp hi
    obtain ⟨hs,j,rfl⟩ := mem_table.mp he
    have hl : x.live (p,j).1 = true := (mem_liveRows.mp hp).2
    refine ⟨h.isRep_repOf hl,?_⟩
    rw [← (h.same_data (h.same_repOf hl)).2.2.2]
    obtain ⟨lo,hi'⟩ := abs_le.mp (off_bound x hs j)
    dsimp [a,b]; push_cast; constructor <;> linarith
  calc _ = ∑ _ ∈ whole n x, (1 : ℝ≥0∞) := by simp
       _ ≤ _ := sum_le_sum fun i hi => by simp [(each i hi).1,(each i hi).2]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_card [IsFiniteMeasure μ] {α : Type*} [Countable α] {S : Ω → Finset α}
    (hS : Measurable S) {m : ℕ} (hm : ∀ z, (S z).card ≤ m) : Integrable (fun z => ((S z).card : ℝ)) μ := by
  apply (integrable_const (m : ℝ)).mono'
    ((measurable_of_countable (f := fun s : Finset α => (s.card : ℝ))).comp hS).aestronglyMeasurable
  exact .of_forall fun z => by simpa only [Function.comp_apply,Real.norm_natCast] using (Nat.cast_le (α := ℝ)).mpr (hm z)

variable [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {gap : ℝ} {X : Ω → Code}
    (D : IsDrawing μ gap X)
include D

theorem integral_shift (g : Cell) (F : Code → ℝ) :
    (∫ z, F (Code.shift g (X z)) ∂μ) = ∫ z, F (X z) ∂μ := by
  let _ := (Stationary.pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  exact (integral_congr_ae ((D.equivariant g).mono fun _ he => congrArg F he.symm)).trans
    ((measurePreserving_vadd g μ).integral_comp (MeasurableEquiv.vadd g).measurableEmbedding (fun z => F (X z)))

omit [MeasurableConstVAdd Cell Ω] in
theorem bin_moment (k : ℤ) : (∀ᵐ z ∂μ, bin k (X z) < ∞) ∧ Integrable (fun z => (bin k (X z)).toReal) μ :=
  unitStrip_firstMoment D.measurable k (fun _ => measurable_const) (.of_forall fun _ _ => le_rfl)
    ENNReal.one_lt_top (D.moment _)

theorem integral_bin (k : ℤ) : (∫ z, (bin k (X z)).toReal ∂μ) = ∫ z, (bin 0 (X z)).toReal ∂μ := by
  rw [← integral_shift D (0,k) (fun x => (bin 0 x).toReal)]
  apply integral_congr_ae; filter_upwards [D.valid] with z hz
  have eq := unitStrip_shift_vertical hz.nameLaw k 0 (u := fun _ => 1) (w := fun _ => 1) (fun _ => rfl)
  simpa only [zero_add,bin] using congrArg ENNReal.toReal eq.symm

/-- The mean of the *entire* covering slab (also counting unused-in-crop
names) is exactly `(4n+1)` times the unit-bin mean. -/
theorem integral_bins (n : ℕ) :
    (∫ z, ∑ k ∈ bins n, (bin k (X z)).toReal ∂μ) = (4*(n : ℝ)+1) * ∫ z, (bin 0 (X z)).toReal ∂μ := by
  rw [integral_finsetSum _ (fun k _ => (bin_moment D k).2)]
  simp only [integral_bin D,sum_const,nsmul_eq_mul,bins_card]; push_cast; rfl

theorem integral_whole [IsFiniteMeasure μ] (n : ℕ) :
    (∫ z, ((whole n (X z)).card : ℝ) ∂μ) ≤ (4*(n : ℝ)+1) * ∫ z, (bin 0 (X z)).toReal ∂μ := by
  rw [← integral_bins D]
  apply integral_mono_ae (integrable_card ((measurable_whole n).comp D.measurable) (fun z => whole_card_le n (X z)))
    (integrable_finsetSum _ fun k _ => (bin_moment D k).2)
  filter_upwards [D.valid,ae_all_iff.mpr (fun k => (bin_moment D k).1)] with z hz hf
  have fin (k : ℤ) (_ : k ∈ bins n) := (hf k).ne
  simpa only [Function.comp_apply,ENNReal.toReal_natCast,ENNReal.toReal_sum fin] using
    ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr (fun k _ => hf k)).ne (whole_le_bins (n := n) hz.nameLaw)

/-- A single finite positive linear budget valid at every positive radius. -/
theorem exists_name_budget [IsFiniteMeasure μ] : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    (∫ z, ((whole n (X z)).card : ℝ) ∂μ) ≤ K*n := by
  let u := ∫ z, (bin 0 (X z)).toReal ∂μ
  have hu : 0 ≤ u := integral_nonneg fun _ => ENNReal.toReal_nonneg
  refine ⟨5*u+1,by positivity,fun n hn => (integral_whole D n).trans ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  change (4*(n : ℝ)+1)*u ≤ _; nlinarith [mul_nonneg (sub_nonneg.mpr hn') hu]

/-- One bit per tile is the packing bound. By stationarity its mean is the
root activity at *every* cell; independence of live bits is not needed. -/
theorem integral_liveRows [IsFiniteMeasure μ] (n : ℕ) :
    (∫ z, ((liveRows n (X z)).card : ℝ) ∂μ) = (4*(n : ℝ)^2) * ∫ z, liveAtZero (X z) ∂μ := by
  let f (p : Cell) (x : Code) := liveAtZero (Code.shift p x)
  have he (z : Ω) : ((liveRows n (X z)).card : ℝ) = ∑ p ∈ square n, f p (X z) := by
    simp [f,liveAtZero,liveRows]
  have hi (p : Cell) : Integrable (fun z => f p (X z)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      ((continuous_liveAtZero.measurable.comp (Code.measurable_shift p)).comp D.measurable).aestronglyMeasurable
    exact .of_forall fun z => by by_cases h : (X z).live p = true <;> simp [liveAtZero,h]
  simp_rw [he]; rw [integral_finsetSum _ (fun p _ => hi p)]
  simp only [f,integral_shift D,sum_const,nsmul_eq_mul,card_square]; push_cast; ring

end
end E101.Process.Core
