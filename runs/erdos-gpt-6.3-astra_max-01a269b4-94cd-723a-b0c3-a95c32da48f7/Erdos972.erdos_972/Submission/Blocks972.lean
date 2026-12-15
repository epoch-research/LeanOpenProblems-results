import Submission.Dimension
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Almost every log slope has prime pairs in every sufficiently late geometric block. -/
noncomputable section
namespace Erdos972.Spectral.Circle
open Finset Real Filter MeasureTheory
open scoped ENNReal

theorem all_late_blocks {C : ℝ} (hc : 0 ≤ C) :
    ∃ R B : ℕ, 2 ≤ R ∧ 1 ≤ B ∧ ∀ᵐ x : ℝ, x ∈ Set.Icc 0 C →
      ∀ᶠ m : ℕ in atTop, ∃ p ∈ Icc (R^m) (B*R^m), p.Prime ∧ Nat.Prime ⌊exp x*p⌋₊ := by
  obtain ⟨A,L,B,ha,hl,hb,h⟩ := cells_bound hc
  let R := A^L
  have hr : 2 ≤ R := ha.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < A) (by omega : 1 ≤ L))
  let S := fun m : ℕ => cells B (R^m) C
  let F := fun m : ℕ => ⋃ i ∈ S m, Set.Icc ((i:ℝ)/↑(R^m:ℕ)) (((i:ℝ)+1)/↑(R^m:ℕ))
  have bound (m : ℕ) : volume (F m) ≤ ENNReal.ofReal ((#(S m):ℝ) / ↑(R^m:ℕ)) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have he (i : ℕ) : volume (Set.Icc ((i:ℝ)/↑(R^m:ℕ)) (((i:ℝ)+1)/↑(R^m:ℕ))) =
        ENNReal.ofReal (1/↑(R^m:ℕ)) := by
      rw [Real.volume_Icc,← sub_div,add_sub_cancel_left]
    simp_rw [he]
    rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    simp [div_eq_mul_inv]
  have hs : Summable (fun m : ℕ => (#(S m):ℝ) / ↑(R^m:ℕ)) := by
    have ht : (1:ℝ) < A := by exact_mod_cast ha
    refine Summable.of_norm_bounded_eventually
      (summable_geometric_of_lt_one (by positivity : (0:ℝ) ≤ (A:ℝ)⁻¹) (inv_lt_one_of_one_lt₀ ht)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h] with m hm
    rw [pow_mul] at hm
    rw [Real.norm_of_nonneg (by positivity),inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hm
  have hm : (∑' m, volume (F m)) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum bound) (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
      exact ENNReal.ofReal_lt_top))
  refine ⟨R,B,hr,hb,?_⟩
  filter_upwards [ae_eventually_notMem hm] with x hx
  intro hx'
  filter_upwards [hx] with m hm
  by_contra he
  have h₀ : miss B (R^m) x := fun p hp hq => he ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2,hq⟩
  apply hm
  refine Set.mem_iUnion₂.mpr ⟨_,mem_cells hx' h₀,?_⟩
  constructor
  · rw [div_le_iff₀ (by positivity),mul_comm x]
    exact Nat.floor_le (mul_nonneg (by positivity) hx'.1)
  rw [le_div_iff₀ (by positivity),mul_comm x]
  exact (Nat.lt_floor_add_one _).le
end Erdos972.Spectral.Circle
