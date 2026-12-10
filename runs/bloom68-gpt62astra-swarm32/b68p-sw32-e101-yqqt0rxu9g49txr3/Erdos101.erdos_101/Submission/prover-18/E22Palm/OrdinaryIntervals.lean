import Submission.E22Palm.OrdinaryCore
import Submission.E22Palm.ShiftInterval

/-!
# Dilated and real-translated event counts in the named ordinary model

The integer rate produced by `OrdinaryModel.exists_high_rate_model` controls real-scale
slabs of distinct actual incident event IDs. It transfers through partial-name bijections
and arbitrary real chart translations, including the rephasing of a lattice suspension.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology Classical

namespace Erdos101.Ordinary29
open LinePalm
variable {Ω : Type*} [MeasurableSpace Ω]

namespace Layout

/-- Clock readout at a rooted line and candidate event; only the event determines the value. -/
def rawTime (L : Layout Ω) (z : (Ω × ℕ) × ℕ) : ℝ := (L.pos z.1.1 z.2).1

/-- One count per active incident event, independent of its listing or any inactive names. -/
def rawWeight (L : Layout Ω) (z : (Ω × ℕ) × ℕ) : ℝ≥0∞ :=
  if z.2 ∈ L.event z.1.1 ∧ ∃ s, z.1.2 = L.edge z.1.1 z.2 s then 1 else 0

theorem intervalCount_hits (L : Layout Ω) (ω : Ω) (i : ℕ) (a b : ℝ) :
    intervalCount L.rawTime L.rawWeight a b (ω,i) = Measure.count (L.hits ω i a b) := by
  have hm : MeasurableSet (L.hits ω i a b) := (to_countable _).measurableSet
  rw [← lintegral_indicator_one hm,lintegral_count]
  apply tsum_congr
  intro e
  simp only [rawTime, rawWeight, indicator_apply, hits,mem_ofPred_eq, Pi.one_apply]
  split_ifs <;> tauto

theorem toReal_intervalCount_hits (L : Layout Ω) (ω : Ω) (i : ℕ) (a b : ℝ) :
    (intervalCount L.rawTime L.rawWeight a b (ω,i)).toReal = ((L.hits ω i a b).ncard : ℝ) := by
  rw [intervalCount_hits]
  by_cases hf : (L.hits ω i a b).Finite
  · rw [Measure.count_apply_finite _ hf, ncard_eq_toFinset_card _ hf, ENNReal.toReal_natCast]
  · rw [Measure.count_apply_eq_top.mpr hf, Set.Infinite.ncard hf]; simp

/-- Includes finiteness even when the line is not a member of an ordinary pmp process. -/
theorem highRate_iff_raw (L : Layout Ω) (c : ℝ) (ω : Ω) (i : ℕ) :
    L.HighRate c ω i ↔ ∃ r : ℝ, c ≤ r ∧ HasWindowRate L.rawTime L.rawWeight (ω,i) r := by
  have eqv (d : ℤ) : cellCount L.rawTime L.rawWeight d (ω,i) ≠ ∞ ↔ (L.hits ω i d (d+1)).Finite := by
    rw [← intervalCount_cell,intervalCount_hits,← lt_top_iff_ne_top,Measure.count_apply_lt_top]
  simp only [HighRate,HasWindowRate,eqv,toReal_intervalCount_hits]
  aesop

/-- Actual names on ANY real window `[a*R+s,b*R+q)`, not rounded bins. A single `r`
works simultaneously for all endpoint choices on this sample and this line. -/
theorem HighRate.affine {L : Layout Ω} {c : ℝ} {ω : Ω} {i : ℕ} (h : L.HighRate c ω i) :
    (∀ a b : ℝ, (L.hits ω i a b).Finite) ∧ ∃ r : ℝ, c ≤ r ∧ ∀ a b s q : ℝ, a < b →
    Tendsto (fun R : ℝ => ((L.hits ω i (a*R+s) (b*R+q)).ncard : ℝ) / R) atTop (𝓝 (r*(b-a))) := by
  obtain ⟨r,hr,h⟩ := (L.highRate_iff_raw ..).mp h
  refine ⟨fun a b => ?_, r,hr,fun a b s q hab => ?_⟩
  · apply Measure.count_apply_lt_top.mp
    rw [← L.intervalCount_hits]; exact lt_top_iff_ne_top.mpr (intervalCount_ne_top h.1 a b)
  · simpa only [toReal_intervalCount_hits] using intervalCount_affine h a b s q hab

/-- Positive-rate line has at least a fixed fraction of its macroscopic nominal mass on
each temporal slab eventually. No uniformity over lines or sample-dependent threshold. -/
theorem HighRate.eventually_window {L : Layout Ω} {c : ℝ} {ω : Ω} {i : ℕ} (h : L.HighRate c ω i)
    {a b q : ℝ} (hab : a < b) (hq : q < c*(b-a)) (s t : ℝ) :
    ∀ᶠ R : ℝ in atTop, q * R ≤ ((L.hits ω i (a*R+s) (b*R+t)).ncard : ℝ) := by
  obtain ⟨r,hr,ha⟩ := h.affine.2
  have hq' := hq.trans_le (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hab.le))
  filter_upwards [(ha a b s t hab).eventually_const_lt hq',eventually_gt_atTop (0 : ℝ)] with R hR hpos
  exact (le_div_iff₀ hpos).mp hR.le

/-- Requested `ae_finite_reps_of_Ico` consumer: same half-open count, same named range test.
Dropping the initial cell and its boundary atoms is not required. -/
theorem HighRate.eventually_Ico {L : Layout Ω} {c c' : ℝ} {ω : Ω} {i : ℕ}
    (h : L.HighRate c ω i) (hc : c' < c) :
    ∀ᶠ n : ℕ in atTop, c' * n ≤ (({e : ℕ | e ∈ L.event ω ∧ i ∈ range (L.edge ω e) ∧
      (L.pos ω e).1 ∈ Ico 0 (n : ℝ)} : Set ℕ).ncard : ℝ) := by
  obtain ⟨r,hr,hp,-⟩ := h.2
  filter_upwards [hp.eventually_const_lt (hc.trans_le hr),eventually_gt_atTop 0] with n hn hp
  have eq : L.hits ω i 0 n = {e : ℕ | e ∈ L.event ω ∧ i ∈ range (L.edge ω e) ∧
      (L.pos ω e).1 ∈ Ico 0 (n : ℝ)} := by
    ext e; simp only [hits,mem_ofPred_eq,mem_range]; constructor <;> rintro ⟨he,h₁,h₂⟩
    · obtain ⟨k,hk⟩ := h₂; exact ⟨he,⟨k,hk.symm⟩,h₁⟩
    · obtain ⟨k,hk⟩ := h₁; exact ⟨he,h₂,⟨k,hk.symm⟩⟩
  rw [← eq]; exact (le_div_iff₀ (Nat.cast_pos.mpr hp)).mp hn.le

/-- Exact change of chart of an ordinary high rate. The new event permutation may be
arbitrary away from the active event roster, with no time law on inactive names. -/
theorem HighRate.rebase {Y : Type*} [MeasurableSpace Y] {L : Layout Ω} {L' : Layout Y}
    {ω : Ω} {y : Y} {i j : ℕ} (iE : ℕ ≃ ℕ) (s : ℝ)
    (he : ∀ e, iE e ∈ L'.event y ↔ e ∈ L.event ω)
    (hp : ∀ e ∈ L.event ω, (L'.pos y (iE e)).1 = (L.pos ω e).1-s)
    (hs : ∀ e ∈ L.event ω, (∃ u, j = L'.edge y (iE e) u) ↔ (∃ u, i = L.edge ω e u))
    {c : ℝ} (h : L.HighRate c ω i) : L'.HighRate c y j := by
  obtain ⟨r,hr,h⟩ := (L.highRate_iff_raw ..).mp h
  apply (L'.highRate_iff_raw ..).mpr
  refine ⟨r,hr,h.relabel (ω,i) (y,j) iE s (fun e hn => ?_) (fun e => ?_)⟩
  · by_cases hE : e ∈ L.event ω
    · exact hp e hE
    · simp [rawWeight,hE] at hn
  · by_cases hE : e ∈ L.event ω <;> simp [rawWeight,he,hE,hs e]

end Layout

namespace OrdinaryModel
variable [StandardBorelSpace Ω] [AddAction Site Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (O : OrdinaryModel lattice μ) (K : O.frame.Thinning O.frame.unitMarks)

/-- Immediately consumable rate hypothesis of `OrdinaryModel.ae_finite_reps_of_Ico` in f631.
Works before any ergodic decomposition or choice of a connected component. -/
theorem ae_eventually_Ico : ∀ i : ℕ, ∀ᵐ ω ∂μ, i ∈ (O.thinned K).layout.line ω → ∀ᶠ n : ℕ in atTop,
    K.c / 2 * n ≤ (({e : ℕ | e ∈ (O.thinned K).layout.event ω ∧
      i ∈ range ((O.thinned K).layout.edge ω e) ∧ ((O.thinned K).layout.pos ω e).1 ∈ Ico 0 (n : ℝ)} : Set ℕ).ncard : ℝ) := by
  intro i
  exact (O.thinned_rates K).mono fun ω h hi => (h i hi).eventually_Ico (by linarith [K.pos])

end OrdinaryModel
end Erdos101.Ordinary29
