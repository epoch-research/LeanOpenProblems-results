import Submission.Proof.Square

/-! # Ordering marks and partitioning their abscissas into slabs -/

open scoped EuclideanGeometry

namespace Audit104.Times

/-- Enumerate the marks by nondecreasing first coordinate, retaining ties. -/
theorem sorted (H : Finset ℝ²) : ∃ e : Fin H.card ≃ H, Monotone fun t => (e t : ℝ²) 0 := by
  let e := H.equivFin.symm
  let x (t : Fin H.card) := (e t : ℝ²) 0
  exact ⟨(Tuple.sort x).trans e, Tuple.monotone_sort x⟩

/-- Divide a half-open unit interval into `L` ordered slabs of width `1 / L`. -/
theorem slabs {T L : ℕ} (hL : 0 < L) (x : Fin T → ℝ) (lo : ℝ) (hm : Monotone x)
    (hx : ∀ t, x t ∈ Set.Ico lo (lo + 1)) :
    ∃ sl : Fin T → Fin L, Monotone sl ∧ ∀ t s, sl t = sl s → |x t - x s| ≤ 1 / (L : ℝ) := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  let y (t : Fin T) := (x t - lo) * (L : ℝ)
  have hy (t) : 0 ≤ y t := mul_nonneg (sub_nonneg.mpr (hx t).1) hL'.le
  have hi (t) : ⌊y t⌋₊ < L := (Nat.floor_lt (hy t)).mpr
    (mul_lt_of_lt_one_left hL' (sub_lt_iff_lt_add'.mpr (hx t).2))
  let sl (t : Fin T) : Fin L := ⟨⌊y t⌋₊, hi t⟩
  refine ⟨sl, ?_, ?_⟩
  · intro t s hts
    exact Fin.mk_le_mk.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (hm hts) lo) hL'.le))
  · intro t s he
    have hf : ⌊y t⌋₊ = ⌊y s⌋₊ := congrArg Fin.val he
    obtain ⟨hlt, hut⟩ := (Nat.floor_eq_iff (hy t)).mp hf
    have hls := Nat.floor_le (hy s)
    have hus := Nat.lt_floor_add_one (y s)
    dsimp only [y] at hlt hut hls hus
    rw [abs_sub_le_iff, le_div_iff₀ hL', le_div_iff₀ hL']
    exact ⟨by linarith only [hut, hls], by linarith only [hus, hlt]⟩

/-- Bound Euclidean distance by the sum of the two coordinate displacements. -/
theorem dist_le_coords (a b : ℝ²) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq]
  apply (Real.sqrt_le_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).mpr
  nlinarith only [mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

end Audit104.Times
