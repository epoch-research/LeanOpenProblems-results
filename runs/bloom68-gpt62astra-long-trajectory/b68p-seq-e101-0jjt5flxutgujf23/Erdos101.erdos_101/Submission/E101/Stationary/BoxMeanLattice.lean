import Mathlib
import Submission.E101.Stationary.BoxMeanRect
import Submission.E101.Stationary.ErgComponentZ2

/-!
# Lattice boxes, deterministic translates and rational windows

For the additive action of `ℤ × ℤ`, `latticeBoxMean f s w d` observes `f`
on all sites of `s + [0,w) × [0,d)`. Both signed coordinates of the start
are arbitrary. Rationally scaled rectangles use **ceilings** at both ends,
so that the sites are exactly the integer sites of the half-open real box,
also at negative coordinates and integral endpoints.
-/

namespace E101.Stationary

open MeasureTheory Function Filter Finset
open scoped Topology

section Window

/-- First integer not below the dilated rational coordinate `n * a`. -/
def scaledStart (a : ℚ) (n : ℕ) : ℤ := ⌈(n : ℚ) * a⌉

/-- Number of integers in `[n*a, n*b)`. -/
def scaledSide (a b : ℚ) (n : ℕ) : ℕ := (scaledStart b n - scaledStart a n).toNat

theorem mem_scaledSide_iff {a b : ℚ} (hab : a ≤ b) (n : ℕ) (z : ℤ) :
    z ∈ Set.Ico (scaledStart a n) (scaledStart a n + (scaledSide a b n : ℤ)) ↔
      (n : ℚ) * a ≤ z ∧ (z : ℚ) < n * b := by
  have hle : scaledStart a n ≤ scaledStart b n := Int.ceil_mono (mul_le_mul_of_nonneg_left hab n.cast_nonneg)
  rw [scaledSide, Int.toNat_of_nonneg (sub_nonneg.mpr hle), add_sub_cancel]
  exact and_congr Int.ceil_le Int.lt_ceil

theorem tendsto_scaledSide {a b : ℚ} (hab : a < b) : Tendsto (scaledSide a b) atTop atTop := by
  have hg : Tendsto (fun n : ℕ => (n : ℚ) * (b - a)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hab)
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [(tendsto_atTop.1 hg) ((K : ℚ) + 1)] with n hn
  have hq : (K : ℚ) ≤ (scaledStart b n : ℚ) - (scaledStart a n : ℚ) := by
    unfold scaledStart
    nlinarith [Int.le_ceil ((n : ℚ) * b), Int.ceil_lt_add_one ((n : ℚ) * a)]
  have hz : (K : ℤ) ≤ scaledStart b n - scaledStart a n := by exact_mod_cast hq
  unfold scaledSide
  omega

end Window

section Lattice

variable {X ι : Type*} [AddAction (ℤ × ℤ) X]

local notation "tx" => (((1, 0) : ℤ × ℤ) +ᵥ · : X → X)
local notation "ty" => (((0, 1) : ℤ × ℤ) +ᵥ · : X → X)

/-- Average after shifting to `s`, along the two positive axes. -/
noncomputable def latticeBoxMean (f : X → ℝ) (s : ℤ × ℤ) (w d : ℕ) (x : X) : ℝ :=
  boxMean tx ty f w d (s +ᵥ x)

theorem latticeBoxMean_eq_sum (f : X → ℝ) (s : ℤ × ℤ) (w d : ℕ) (x : X) :
    latticeBoxMean f s w d x = ((w : ℝ) * d)⁻¹ *
      ∑ i ∈ range w, ∑ j ∈ range d, f ((s + ((i : ℤ), (j : ℤ))) +ᵥ x) := by
  rw [latticeBoxMean, boxMean_eq_sum]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg f ?_
  simp only [vadd_iterate_apply, ← add_vadd]
  congr 1
  ext <;> simp [add_comm]

private theorem commute_axes : Function.Commute tx ty := by
  intro x
  simp only [← add_vadd, add_comm ((1, 0) : ℤ × ℤ)]

/-- Average over the integer points of `[n*a,n*b) × [n*c,n*d)`. -/
noncomputable def rationalBoxMean (f : X → ℝ) (a b c d : ℚ) (n : ℕ) : X → ℝ :=
  latticeBoxMean f (scaledStart a n, scaledStart c n) (scaledSide a b n) (scaledSide c d n)

variable [MeasurableSpace X] [MeasurableConstVAdd (ℤ × ℤ) X] {μ : Measure X} {f : X → ℝ}

theorem measurable_latticeBoxMean (hf : Measurable f) (s : ℤ × ℤ) (w d : ℕ) :
    Measurable (latticeBoxMean f s w d) :=
  (measurable_boxMean (measurable_const_vadd _) (measurable_const_vadd _) hf w d).comp (measurable_const_vadd s)

theorem PairInvariant.integrable_latticeBoxMean (h : PairInvariant tx ty μ) (hf : Integrable f μ)
    (s : ℤ × ℤ) (w d : ℕ) : Integrable (latticeBoxMean f s w d) μ := by
  let _ := (pairInvariant_iff_z2 μ).mp h
  exact (measurePreserving_vadd s μ).integrable_comp_of_integrable (h.integrable_boxMean hf w d)

/-- The error is *equal*, not merely bounded, for every deterministic translate. -/
theorem PairInvariant.latticeBoxMean_error_eq (h : PairInvariant tx ty μ) (hf : Integrable f μ)
    (s : ℤ × ℤ) (w d : ℕ) (c : ℝ) :
    (∫ x, |latticeBoxMean f s w d x - c| ∂μ) = ∫ x, |boxMean tx ty f w d x - c| ∂μ := by
  let _ := (pairInvariant_iff_z2 μ).mp h
  exact h.integral_abs_boxMean_translate hf (measurePreserving_vadd s μ) w d c

variable [IsProbabilityMeasure μ] {l : Filter ι} {width height : ι → ℕ}

/-- L¹ observation theorem for moving lattice boxes. The starts may move
faster than linearly; only the two side lengths must tend to infinity. -/
theorem PairErgodic.tendsto_latticeBoxMean (h : PairErgodic tx ty μ) (hf : Integrable f μ)
    (s : ι → ℤ × ℤ) (hw : Tendsto width l atTop) (hd : Tendsto height l atTop) :
    Tendsto (fun i => ∫ x, |latticeBoxMean f (s i) (width i) (height i) x - (∫ z, f z ∂μ)| ∂μ) l (𝓝 0) := by
  simp_rw [h.toPairInvariant.latticeBoxMean_error_eq hf]
  exact h.tendsto_boxMean commute_axes hf hw hd

open scoped ENNReal in
/-- Interface for extended nonnegative counts with finite first moment, as
obtained from stationary component selection. No pointwise upper bound. -/
theorem PairErgodic.tendsto_latticeBoxMean_count (h : PairErgodic tx ty μ) {C : X → ℝ≥0∞}
    (hm : AEMeasurable C μ) (hfin : (∫⁻ x, C x ∂μ) < ∞) (s : ι → ℤ × ℤ)
    (hw : Tendsto width l atTop) (hd : Tendsto height l atTop) :
    Tendsto (fun i => ∫ x, |latticeBoxMean (fun z => (C z).toReal) (s i) (width i) (height i) x -
      (∫⁻ z, C z ∂μ).toReal| ∂μ) l (𝓝 0) := by
  simpa only [integral_toReal hm (ae_lt_top' hm hfin.ne)] using
    h.tendsto_latticeBoxMean (integrable_toReal_of_lintegral_ne_top hm hfin.ne) s hw hd

/-- Uniform quantifier order: the side-length threshold works for *all*
deterministic starts simultaneously (not a supremum of errors inside the integral). -/
theorem PairErgodic.eventually_latticeBoxMean_all_starts (h : PairErgodic tx ty μ) (hf : Integrable f μ)
    (hw : Tendsto width l atTop) (hd : Tendsto height l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ s : ℤ × ℤ, (∫ x, |latticeBoxMean f s (width i) (height i) x - (∫ z, f z ∂μ)| ∂μ) < ε := by
  filter_upwards [(h.tendsto_boxMean commute_axes hf hw hd).eventually_lt_const hε] with i hi s
  rwa [h.toPairInvariant.latticeBoxMean_error_eq hf]

/-- The centered square `[-n,n]²`, of side `2*n+1`. -/
theorem PairErgodic.tendsto_centeredBoxMean (h : PairErgodic tx ty μ) (hf : Integrable f μ) :
    Tendsto (fun n : ℕ => ∫ x, |latticeBoxMean f (-(n : ℤ), -(n : ℤ)) (2*n+1) (2*n+1) x - (∫ z, f z ∂μ)| ∂μ)
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  exact h.tendsto_latticeBoxMean hf _ hn hn

/-- No side-length or rounding side conditions are left to the caller. -/
theorem PairErgodic.tendsto_rationalBoxMean (h : PairErgodic tx ty μ) (hf : Integrable f μ)
    {a b c d : ℚ} (hab : a < b) (hcd : c < d) :
    Tendsto (fun n => ∫ x, |rationalBoxMean f a b c d n x - (∫ z, f z ∂μ)| ∂μ) atTop (𝓝 0) :=
  h.tendsto_latticeBoxMean hf _ (tendsto_scaledSide hab) (tendsto_scaledSide hcd)

end Lattice

/-- Unbundled action interface, e.g. for `E101.Process.Code.shift`. There is
no need to declare a global action instance or to prove measure preservation
for negative translates separately. The output uses the given `shift` itself. -/
theorem PairErgodic.tendsto_shiftBoxMean {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {shift : ℤ × ℤ → X → X}
    (h : PairErgodic (shift (1, 0)) (shift (0, 1)) μ)
    (hzero : ∀ x, shift 0 x = x) (hadd : ∀ g k x, shift (g+k) x = shift g (shift k x))
    (hm : ∀ g, Measurable (shift g)) {f : X → ℝ} (hf : Integrable f μ) {l : Filter ι}
    (s : ι → ℤ × ℤ) {w d : ι → ℕ} (hw : Tendsto w l atTop) (hd : Tendsto d l atTop) :
    Tendsto (fun i => ∫ x, |((w i : ℝ) * d i)⁻¹ *
      (∑ k ∈ range (w i), ∑ j ∈ range (d i), f (shift (s i + ((k : ℤ), (j : ℤ))) x)) - (∫ z, f z ∂μ)| ∂μ) l (𝓝 0) := by
  let _ : AddAction (ℤ × ℤ) X := { vadd := shift, zero_vadd := hzero, add_vadd := hadd }
  let _ : MeasurableConstVAdd (ℤ × ℤ) X := ⟨hm⟩
  have eval (g : ℤ × ℤ) (x : X) : g +ᵥ x = shift g x := rfl
  simpa only [latticeBoxMean_eq_sum, eval] using h.tendsto_latticeBoxMean hf s hw hd

end E101.Stationary
