import Submission.Cells
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension of potential exceptions to Erdős 972

The exponent in `cells_uniform` is absolute. Applying the cell estimate
to the slopes with a fixed bound on the last successful prime gives a
finite Hausdorff measure in dimension `1 - 1/L`. A countable union then
gives a dimension bound strictly below one even on the whole half-line.
-/
noncomputable section
namespace Erdos972.Spectral.Circle
open Finset Real Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology

variable {A B L : ℕ} {C : ℝ}

private lemma area (hA : 2 ≤ A) (hL : 2 ≤ L) {m n : ℕ}
    (h : n * A^m ≤ A^(L*m)) :
    (n:ℝ≥0∞) * (ENNReal.ofReal ((A^(L*m):ℕ):ℝ)⁻¹) ^ (1 - 1/(L:ℝ)) ≤ 1 := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast show 1 ≤ L by omega
  have hd : 0 ≤ 1 - 1/(L:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hl |>.trans (by norm_num))
  have hx : 0 < ((A^(L*m):ℕ):ℝ) := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_rpow hx.le,← div_eq_mul_inv,div_le_one (by positivity),rpow_sub hx,rpow_one]
  have he : (((A^(L*m):ℕ):ℝ) ^ (1/(L:ℝ))) = (A:ℝ)^m := by
    rw [Nat.cast_pow,← rpow_natCast_mul (by positivity),Nat.cast_mul,
      show (L:ℝ)*m*(1/L) = (m:ℝ) by field_simp,rpow_natCast]
  rw [he,le_div_iff₀ (by positivity)]
  exact_mod_cast h

private def cover (B X : ℕ) (C : ℝ) (i : ↥(cells B X C)) : Set ℝ :=
  Set.Icc ((i.val:ℝ)/X) ((i.val:ℝ)/X + (X:ℝ)⁻¹)

private lemma diam_cover (B X : ℕ) (C : ℝ) (i : ↥(cells B X C)) :
    Metric.ediam (cover B X C i) = ENNReal.ofReal (X:ℝ)⁻¹ := by
  rw [cover,ediam_Icc,add_sub_cancel_left]

private def fixed (C : ℝ) (N : ℕ) := {x ∈ Set.Icc 0 C | bad N x}

private lemma fixed_dim (hA : 2 ≤ A) (hL : 2 ≤ L) (N : ℕ)
    (h : ∀ᶠ m : ℕ in atTop, #(cells B (A^(L*m)) C) * A^m ≤ A^(L*m))
    (d : ℝ≥0) (hd : (d:ℝ) = 1-1/(L:ℝ)) : dimH (fixed C N) ≤ d := by
  let X := fun m : ℕ => A^(L*m)
  have hX (m) : 0 < X m := by unfold X; positivity
  have ht : Tendsto X atTop atTop := by
    have ha : 1 < A^L := one_lt_pow₀ (by omega) (by omega)
    simpa only [X,pow_mul] using tendsto_pow_atTop_atTop_of_one_lt ha
  let r := fun m => ENNReal.ofReal (X m:ℝ)⁻¹
  have hr : Tendsto r atTop (𝓝 0) := by
    have hr' : Tendsto (fun m => (X m:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr'
  have hh : μH[(d:ℝ)] (fixed C N) ≤ 1 := by
    refine le_trans (hausdorffMeasure_le_liminf_sum (d:ℝ) (fixed C N) r hr
      (ι := fun m => ↥(cells B (X m) C)) (fun m => cover B (X m) C)
      (.of_forall fun _ i => (diam_cover ..).le) ?_) ?_
    · filter_upwards [ht.eventually (eventually_ge_atTop N)] with m hm
      intro x hx
      obtain ⟨hxc,hb⟩ := hx
      have hm₀ : miss B (X m) x := by
        intro p hp
        exact hb p (hm.trans (mem_band.mp hp).1.1) (mem_band.mp hp).2
      have hx₀ : 0 < (X m:ℝ) := by exact_mod_cast hX m
      refine Set.mem_iUnion.mpr ⟨⟨_,mem_cells hxc hm₀⟩,?_⟩
      change x ∈ Set.Icc (↑⌊X m * x⌋₊ / (X m:ℝ)) (↑⌊X m * x⌋₊ / (X m:ℝ) + (X m:ℝ)⁻¹)
      constructor
      · rw [div_le_iff₀ hx₀,mul_comm x]
        exact Nat.floor_le (mul_nonneg hx₀.le hxc.1)
      rw [← one_div,← add_div,le_div_iff₀ hx₀,mul_comm x]
      exact (Nat.lt_floor_add_one _).le
    · apply liminf_le_of_frequently_le'
      apply Eventually.frequently
      filter_upwards [h] with m hm
      simp only [diam_cover,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,hd]
      exact area hA hL hm
  exact dimH_le_of_hausdorffMeasure_ne_top (lt_of_le_of_lt hh ENNReal.one_lt_top).ne

/-- The whole set of exceptional slopes, even without the irrationality
condition, has Hausdorff dimension strictly less than one. -/
theorem dimension_lt_one :
    dimH {α : ℝ | 1 < α ∧ {p : ℕ | p.Prime ∧ Nat.Prime ⌊α*p⌋₊}.Finite} < 1 := by
  obtain ⟨L,hL,h⟩ := cells_uniform
  have hl : (1:ℝ) ≤ L := by exact_mod_cast show 1 ≤ L by omega
  let d : ℝ≥0 := ⟨1 - 1/(L:ℝ),sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hl |>.trans (by norm_num))⟩
  have hd : (d:ℝ≥0∞) < 1 := ENNReal.coe_lt_one_iff.mpr (NNReal.coe_lt_one.mp (by
    change 1 - 1/(L:ℝ) < 1
    exact sub_lt_self _ (by positivity)))
  let s := ⋃ k : ℕ, ⋃ N : ℕ, fixed k N
  have h₀ : dimH s ≤ d := by
    unfold s
    rw [dimH_iUnion]
    refine iSup_le fun k => ?_
    obtain ⟨A,B,hA,_,he⟩ := h k (Nat.cast_nonneg _)
    rw [dimH_iUnion]
    exact iSup_le fun N => fixed_dim hA hL N he d rfl
  have h₁ : dimH (exp '' s) ≤ dimH s :=
    (contDiff_exp (n:=1)).contDiffOn.dimH_image_le convex_univ (Set.subset_univ s)
  refine lt_of_le_of_lt (dimH_mono (t:=exp '' s) ?_) (lt_of_le_of_lt (h₁.trans h₀) hd)
  rintro α ⟨ha,hf⟩
  have ha' := zero_lt_one.trans ha
  obtain ⟨N,hN⟩ := hf.bddAbove
  obtain ⟨k,hk⟩ := exists_nat_gt (log α)
  refine ⟨log α,Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨N+1,⟨log_nonneg ha.le,hk.le⟩,?_⟩⟩,exp_log ha'⟩
  intro p hp hp' hq
  rw [exp_log ha'] at hq
  exact (Nat.not_le_of_lt hp) (hN (show p ∈ {p : ℕ | p.Prime ∧ Nat.Prime ⌊α*p⌋₊} from ⟨hp',hq⟩))

end Erdos972.Spectral.Circle
