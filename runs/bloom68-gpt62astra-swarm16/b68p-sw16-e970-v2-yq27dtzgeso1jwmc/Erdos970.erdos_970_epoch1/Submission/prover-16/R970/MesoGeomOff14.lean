import Submission.R970.MesoGeomBridge14
import Submission.R970.Dirty14

/-!
# A clean prefix controls all biased off-terminal columns

The bias amp is defined only at actual terminal primes (`P : ↥S`): one need
not extend an endpoint construction or its primality proofs to unrelated
naturals. A single source selector and a single exception set work across all
modes, even if their row cells, bias thresholds and match densities differ.
-/
namespace Erdos970.MesoGeom14.Off
open Finset Real Filter GeomBudget14
open scoped Classical
noncomputable section

/-- Either all terminals are off, or the physical product test for one source
is used. For `phase P = (a P : ℤ)`, the latter is `GraphConsumer.offSet S B a`. -/
def offSet (S : Finset ℕ) (phase : ℕ → ℤ) : Option ℚ → Finset ℕ
  | none => S
  | some B => S.filter fun P ↦ ¬ SourceLift14.Fits B P (phase P)

/-- Actual large endpoint columns. With a weak bias threshold here, the
nonexceptional conclusion is strict. -/
def biased (S : Finset ℕ) (A : ↥S → ℂ) (δ : ℝ) : Finset ℕ :=
  S.filter fun P ↦ ∃ h : P ∈ S, δ ≤ ‖A ⟨P,h⟩‖

@[simp] theorem mem_biased {S : Finset ℕ} {A : ↥S → ℂ} {δ : ℝ} {P : ℕ} (hp : P ∈ S) :
    P ∈ biased S A δ ↔ δ ≤ ‖A ⟨P,hp⟩‖ := by simp [biased, hp]

section
variable {ι : Type*} (modes : Finset ι) (S : Finset ℕ) (phase : ℕ → ℤ) (H : ℝ) (m : ℕ) (rm : ℤ)
  (R : ι → Finset ℕ) (rho δ : ι → ℝ) (A : ι → ↥S → ℂ)

/-- One union, independent of the selected source, over only the specified modes. -/
def exceptions : Finset ℕ := modes.biUnion fun i ↦ noSource H (rho i) (biased S (A i) (δ i)) (R i) phase m rm

/-- No double charging of the modes: the left factor in `hscaled` is exactly
that in `Sample.paid_of_draws`. -/
theorem exceptions_le {C N Z : ℝ} (b : Budget H C N) (hZ : H ^ (9/25 : ℝ) ≤ Z)
    (hscaled : ∀ i ∈ modes, (modes.card : ℝ) * (noSource H (rho i) (biased S (A i) (δ i)) (R i) phase m rm).card
      ≤ Z * H ^ (-1/12500 : ℝ)) :
    ((exceptions modes S phase H m rm R rho δ A).card : ℝ) ≤ Z * H ^ (-1/12500 : ℝ) :=
  b.mode_union_of_scaled_le modes _ hZ hscaled

/-- The selector may be obtained either from a clean-prefix theorem or a
separate arithmetic construction. No assumption of existence of a source:
`q=none` forces small bias on *all* nonexceptional terminals. -/
theorem small_off (D : Finset ℚ) (q : Option ℚ)
    (hD : ∀ i ∈ modes, Pair14.dictionary (H ^ 3) (R i) phase (beta (rho i)) ⊆ D)
    (hsel : ∀ B ∈ D, Dirty14.Economical H m rm B → q = some B)
    {P : ℕ} (hp : P ∈ S) (hoff : P ∈ offSet S phase q)
    (he : P ∉ exceptions modes S phase H m rm R rho δ A) :
    ∀ i ∈ modes, ‖A i ⟨P,hp⟩‖ < δ i := by
  intro i hi
  by_contra! hbig
  have hI : P ∈ biased S (A i) (δ i) := (mem_biased hp).mpr hbig
  have hn : P ∉ noSource H (rho i) (biased S (A i) (δ i)) (R i) phase m rm :=
    fun h ↦ he (mem_biUnion.mpr ⟨i,hi,h⟩)
  have hfit : ∃ B ∈ Pair14.dictionary (H ^ 3) (R i) phase (beta (rho i)),
      Pair14.Fit B P (phase P) ∧ Dirty14.Economical H m rm B := by
    by_contra hh; exact hn (mem_filter.mpr ⟨hI,hh⟩)
  obtain ⟨B,hB,hpB,hec⟩ := hfit
  rw [hsel B (hD i hi hB) hec] at hoff
  exact (mem_filter.mp hoff).2 hpB.2

/-- On a surviving `m`, use the actual physical canonical selector. `row m`
is global (not a different representative per mode). -/
theorem clean_off (M : Finset ℕ) (D : Finset ℚ) (row : ℕ → ℤ) (hm : m ∈ M)
    (hc : m ∉ Dirty14.dirtyPrefixes H M D row)
    (hD : ∀ i ∈ modes, Pair14.dictionary (H ^ 3) (R i) phase (beta (rho i)) ⊆ D)
    {P : ℕ} (hp : P ∈ S) (hoff : P ∈ offSet S phase (Dirty14.source? H D row m))
    (he : P ∉ exceptions modes S phase H m (row m) R rho δ A) :
    ∀ i ∈ modes, ‖A i ⟨P,hp⟩‖ < δ i :=
  small_off modes S phase H m (row m) R rho δ A D _ hD
    (fun _ hB hec ↦ (Dirty14.source?_eq_some_iff hm hc).mpr ⟨hB,hec⟩) hp hoff he
end

/-- Uniformly absorb the geometric exceptional cap into an arbitrarily small
fraction of p8's closed terminal population. The threshold depends on ε,
not the box, modes or labels; `1 < Z ≤ H` suffices. -/
theorem eventually_relative {ε : ℝ} (he : 0 < ε) : ∀ᶠ H : ℝ in atTop,
    ∀ Z N : ℝ, 1 < Z → Z ≤ H → Z / (4 * log Z) ≤ N → Z * H ^ (-1/12500 : ℝ) ≤ ε * N := by
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/12500)).bound
    (show 0 < ε / 4 by positivity)
  filter_upwards [hl, eventually_gt_atTop (1 : ℝ)] with H h hH
  intro Z N hZ hZH hn
  have hh : 0 < H := zero_lt_one.trans hH
  have hz : 0 < Z := zero_lt_one.trans hZ
  have hlog : 0 < log Z := log_pos hZ
  have hb : log H ≤ ε / 4 * H ^ (1/12500 : ℝ) := by
    simpa only [Real.norm_of_nonneg (log_nonneg hH.le), Real.norm_of_nonneg (rpow_nonneg hh.le _)] using h
  have hc := (log_le_log hz hZH).trans hb
  have hpos : 0 < H ^ (1/12500 : ℝ) := rpow_pos_of_pos hh _
  calc
    _ = Z / H ^ (1/12500 : ℝ) := by rw [show (-1/12500 : ℝ) = -(1/12500 : ℝ) by ring, rpow_neg hh.le, div_eq_mul_inv Z]
    _ ≤ ε * (Z / (4 * log Z)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hpos (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hc hz.le]
    _ ≤ ε * N := mul_le_mul_of_nonneg_left hn he.le

end
end Erdos970.MesoGeom14.Off
