import Submission.WorldGrid

/-! # Normalization of a joint world grid

The two operand masks contribute their window scales, while the paired radices
contribute exactly one full period. The normalization is independent of the target
and of the `Good` witnesses. Only slots active on both sides contribute error.
-/

namespace Erdos66.WorldGrid.Span
open Finset SyncedCarry WorldDigits
noncomputable section

variable {G : World} (B : Span G)

/-- Defect of a paired slot, extended by zero on the blank slots. -/
def slotError (err : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ∈ Ico B.l B.h then
    Prepared.defect (G.D j) (err j) (active G B.i j) (active G B.k j) (G.p (j / 2))
  else 0

/-- Certification for every index, including the padded blank slots. -/
theorem prep_certified (n : ℕ) {err rare : ℕ → ℝ}
    (good : ∀ j ∈ Ico B.l B.h, (G.D j).Good (err j) (rare j)) (j : ℕ) :
    Prepared.Certified (B.prep n good j) (B.slotError err j) := by
  by_cases hj : j ∈ Ico B.l B.h
  · simpa only [prep, slotError, dif_pos hj, if_pos hj] using
      Prepared.certified_layer (good j hj) (active G B.i j) (active G B.k j) _
        (G.radix.digit_lt n j)
  · simp only [prep, slotError, dif_neg hj, if_neg hj]
    exact Prepared.certified_blank _

/-- The two mask factors divided by the low and high radices. This scalar can be
used unchanged when a slot transfer is marked instead of unmarked. -/
def slotNorm (j : ℕ) : ℝ :=
  (Prepared.mass (G.D j) (active G B.i j) : ℝ) * Prepared.mass (G.D j) (active G B.k j) /
    (((scalar G).base j : ℝ) * (upper G B.l B.h).base j)

/-- Preparing the counts does not change the target-independent scalar. -/
@[simp] theorem prep_norm (n : ℕ) {err rare : ℕ → ℝ}
    (good : ∀ j ∈ Ico B.l B.h, (G.D j).Good (err j) (rare j)) (j : ℕ) :
    (B.prep n good j).norm = B.slotNorm j := by
  by_cases hj : j ∈ Ico B.l B.h
  · simp only [prep, dif_pos hj, Prepared.layer_norm, slotNorm, scalar, upper, if_pos hj,
      Nat.cast_pow]
  · have hi : j ∉ G.activeSlots B.i := fun h ↦ hj (B.incL h)
    have hk : j ∉ G.activeSlots B.k := fun h ↦ hj (B.incR h)
    simp only [prep, dif_neg hj, Prepared.blank_norm, slotNorm, scalar, upper, if_neg hj]
    simp [Prepared.mass, active, hi, hk]

/-- At a common slot (in particular one marked for a heavy count), the two mask
factors cancel the entire high radix; only the scalar radix remains. -/
theorem slotNorm_common {j : ℕ} (hj : j ∈ G.activeSlots B.i ∩ G.activeSlots B.k) :
    B.slotNorm j = 1 / (G.p (j / 2) : ℝ) := by
  obtain ⟨hi, hk⟩ := mem_inter.mp hj
  have hp : (G.p j : ℝ) ^ 2 ≠ 0 := by exact_mod_cast (G.radix.pos j).ne'
  simp only [slotNorm, Prepared.mass, active, decide_eq_true_eq, if_pos hi, if_pos hk,
    scalar, upper, if_pos (B.incL hi), Nat.cast_pow]
  simpa only [sq, one_mul] using mul_div_mul_right (1 : ℝ) (G.p (j / 2) : ℝ) hp

private theorem prod_radices :
    (∏ j ∈ Ico 0 (2 * B.l), (scalar G).base j) *
      (∏ j ∈ Ico 0 (2 * B.l), (upper G B.l B.h).base j) = G.P B.h := by
  obtain ⟨hl, hh⟩ := B.sizes 0
  rw [← hl] at hh
  simpa only [Cell.lowSize, Cell.highSize, cells, word, List.map_map, Function.comp_def,
    fun j ↦ (B.slot_radices 0 j).1, fun j ↦ (B.slot_radices 0 j).2] using! hh

private theorem joint_subset : Ico B.l B.h ⊆ Ico 0 (2 * B.l) :=
  Ico_subset_Ico (Nat.zero_le _) B.close

/-- Exact normalization before choosing any transfer matrices or target digits. -/
@[simp] theorem prod_slotNorm :
    ((List.range' 0 (2 * B.l)).map B.slotNorm).prod =
      (G.scale B.i : ℝ) * G.scale B.k / G.P B.h := by
  have hm (a : ℕ) (ha : G.activeSlots a ⊆ Ico B.l B.h) :
      (∏ j ∈ Ico 0 (2 * B.l), Prepared.mass (G.D j) (active G a j)) = G.scale a := by
    simp only [Prepared.mass, active, decide_eq_true_eq, prod_ite_mem,
      inter_eq_right.mpr (ha.trans B.joint_subset), World.scale, World.p]
  change (∏ j ∈ Ico 0 (2 * B.l), B.slotNorm j) = _
  simp only [slotNorm, prod_div_distrib, prod_mul_distrib, ← Nat.cast_prod,
    hm B.i B.incL, hm B.k B.incR, ← Nat.cast_mul, B.prod_radices]

/-- Exact product of the scalars in the prepared period certificate. -/
theorem prod_prep_norm (n : ℕ) {err rare : ℕ → ℝ}
    (good : ∀ j ∈ Ico B.l B.h, (G.D j).Good (err j) (rare j)) :
    ((List.range' 0 (2 * B.l)).map (fun j ↦ (B.prep n good j).norm)).prod =
      (G.scale B.i : ℝ) * G.scale B.k / G.P B.h := by
  simpa only [prep_norm] using B.prod_slotNorm

/-- Exposing a marked index as a single slot between a prefix and a suffix leaves
exactly the original list, so both the product and the sum can be used unchanged. -/
theorem indices_split {j : ℕ} (hj : j < 2 * B.l) :
    List.range' 0 j ++ j :: List.range' (j + 1) (2 * B.l - (j + 1)) =
      List.range' 0 (2 * B.l) := by
  have hlen : j + (2 * B.l - (j + 1) + 1) = 2 * B.l := by omega
  simpa only [Nat.one_mul, Nat.zero_add, List.range'_succ, hlen] using
    (List.range'_append (s := 0) (m := j) (n := 2 * B.l - (j + 1) + 1) (step := 1))

/-- The normalization in prefix/marked-slot/suffix form. Marking the count does not
change any of the scalar factors. -/
theorem prod_prep_norm_split (n : ℕ) {err rare : ℕ → ℝ}
    (good : ∀ j ∈ Ico B.l B.h, (G.D j).Good (err j) (rare j)) {j : ℕ} (hj : j < 2 * B.l) :
    ((List.range' 0 j ++ j :: List.range' (j + 1) (2 * B.l - (j + 1))).map
      (fun a ↦ (B.prep n good a).norm)).prod = (G.scale B.i : ℝ) * G.scale B.k / G.P B.h := by
  rw [B.indices_split hj, B.prod_prep_norm n good]

/-- Absolute relative error for the full period, when the total defect is at most one. -/
theorem period_error (n : ℕ) {err rare : ℕ → ℝ}
    (good : ∀ j ∈ Ico B.l B.h, (G.D j).Good (err j) (rare j))
    (hs : ((List.range' 0 (2 * B.l)).map (B.slotError err)).sum ≤ 1) :
    |(G.scale B.i : ℝ) * G.scale B.k * (Cell.circle (B.cells n) : ℝ) / G.P B.h - 1| ≤
      2 * ((List.range' 0 (2 * B.l)).map (B.slotError err)).sum := by
  have h := Prepared.period_error (List.range' 0 (2 * B.l)) (B.prep n good) (B.slotError err)
    (fun j _ ↦ B.prep_certified n good j) hs
  simpa only [B.prod_prep_norm n good, prep_d, cells, word, div_mul_eq_mul_div] using h

/-- Pointwise defect as an indicator of the intersection of the active windows. -/
theorem slotError_eq (err : ℕ → ℝ) (j : ℕ) :
    B.slotError err j = if j ∈ G.activeSlots B.i ∩ G.activeSlots B.k then
      err j + 32 * ((G.D j).t : ℝ) / G.p (j / 2) else 0 := by
  by_cases hj : j ∈ Ico B.l B.h
  · simp only [slotError, if_pos hj, Prepared.defect, active, Bool.and_eq_true,
      decide_eq_true_eq, mem_inter]
  · have h : j ∉ G.activeSlots B.i ∩ G.activeSlots B.k := fun h ↦ hj (B.incL (mem_inter.mp h).1)
    simp only [slotError, if_neg hj, if_neg h]

/-- All blank and seam slots drop out of the total defect, without an inequality. -/
theorem sum_slotError (err : ℕ → ℝ) :
    ((List.range' 0 (2 * B.l)).map (B.slotError err)).sum =
      ∑ j ∈ G.activeSlots B.i ∩ G.activeSlots B.k,
        (err j + 32 * ((G.D j).t : ℝ) / G.p (j / 2)) := by
  change (∑ j ∈ Ico 0 (2 * B.l), B.slotError err j) = _
  have h : G.activeSlots B.i ∩ G.activeSlots B.k ⊆ Ico 0 (2 * B.l) :=
    inter_subset_left.trans (B.incL.trans B.joint_subset)
  simp only [B.slotError_eq, sum_ite_mem, inter_eq_right.mpr h]

/-- A uniform bound on the common slots pays only for their number. -/
theorem sum_slotError_le (err : ℕ → ℝ) (E : ℝ)
    (hE : ∀ j ∈ G.activeSlots B.i ∩ G.activeSlots B.k,
      err j + 32 * ((G.D j).t : ℝ) / G.p (j / 2) ≤ E) :
    ((List.range' 0 (2 * B.l)).map (B.slotError err)).sum ≤
      ((G.activeSlots B.i ∩ G.activeSlots B.k).card : ℝ) * E := by
  rw [B.sum_slotError]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hE

end
end Erdos66.WorldGrid.Span
