import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
# Comparison vectors of a finite family of affine graphs

For `N` real affine functions of `y`, record the three-way comparison of `x` with
all their values at `y`. The resulting vectors fit in a library of size
`(2*N + 1)^2`, with no restrictions on the two real parameters or the lines.
-/

namespace Erdos138.Torus

open Finset

/-- To record a real number against a finite set of levels, it suffices to remember
that it lies below all levels, or remember a highest level below or equal to it
and whether it equals this level. The index need not be unique. -/
private abbrev Cursor (ι : Type*) := Option (ι × Bool)

private def cursorRead {ι : Type*} (c : Cursor ι) (row : ι → ι → Ordering) (j : ι) : Ordering :=
  match c with
  | none => .lt
  | some (i, true) => row i j
  | some (i, false) => if row i j = .lt then .lt else .gt

private theorem exists_cursor {ι : Type*} [Fintype ι] (f : ι → ℝ) (x : ℝ) :
    ∃ c : Cursor ι, ∀ j, cursorRead c (fun i j ↦ compare (f i) (f j)) j = compare x (f j) := by
  classical
  let S := univ.filter fun i ↦ f i ≤ x
  have hm (i : ι) : i ∈ S ↔ f i ≤ x := by simp [S]
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi, hmax⟩ := S.exists_max_image f hS
    rcases (hm i).mp hi |>.lt_or_eq with hlt | heq
    · refine ⟨some (i, false), fun j ↦ ?_⟩
      dsimp only [cursorRead]
      split_ifs with hij
      · apply (compare_lt_iff_lt.mpr _).symm
        exact lt_of_not_ge fun hj ↦ (compare_lt_iff_lt.mp hij).not_ge (hmax j ((hm j).mpr hj))
      · exact (compare_gt_iff_gt.mpr ((compare_ge_iff_ge.mp hij).trans_lt hlt)).symm
    · exact ⟨some (i, true), fun j ↦ by simp only [cursorRead, heq]⟩
  · refine ⟨none, fun j ↦ (compare_lt_iff_lt.mpr ?_).symm⟩
    exact lt_of_not_ge fun hj ↦ hS ⟨j, (hm j).mpr hj⟩

private theorem compare_congr {a b x y : ℝ} (hlt : a < b ↔ x < y) (heq : a = b ↔ x = y) :
    compare a b = compare x y := by
  simp only [LinearOrder.compare_eq_compareOfLessAndEq, compareOfLessAndEq, hlt, heq]

private theorem compare_affine_pos {a b c d v : ℝ} (h : d < b) :
    compare (a + b*v) (c + d*v) = compare v ((c-a)/(b-d)) := by
  apply compare_congr
  · rw [lt_div_iff₀ (sub_pos.mpr h)]
    constructor <;> intro h' <;> linarith only [h']
  · rw [eq_div_iff (sub_ne_zero.mpr h.ne')]
    constructor <;> intro h' <;> linarith only [h']

/-- The dummy value in the parallel case is harmless: `orderAt` then ignores
its last argument. The split keeps every genuine crossing denominator positive. -/
private noncomputable def crossing (a b c d : ℝ) : ℝ :=
  if d < b then (c-a)/(b-d) else (a-c)/(d-b)

private noncomputable def orderAt (a b c d : ℝ) (o : Ordering) : Ordering :=
  if d < b then o else if b < d then o.swap else compare a c

private theorem orderAt_spec (a b c d v : ℝ) :
    orderAt a b c d (compare v (crossing a b c d)) = compare (a+b*v) (c+d*v) := by
  rcases lt_trichotomy d b with h | h | h
  · simpa only [orderAt, crossing, if_pos h] using (compare_affine_pos h).symm
  · subst b
    simp only [orderAt, lt_irrefl, if_false]
    exact compare_congr (by simp) (by simp)
  · simp only [orderAt, crossing, if_neg h.not_gt, if_pos h, ← compare_affine_pos h]
    exact (Std.OrientedCmp.eq_swap (cmp := @compare ℝ _)).symm

/-- A row of affine comparisons is specified by two one-dimensional cursors:
first select the anchor line, then locate the slope parameter relative to the
crossings of this one line with the other lines. -/
private noncomputable def affineRead {ι : Type*} (a b : ι → ℝ) (c : Cursor ι × Cursor ι)
    (j : ι) : Ordering :=
  cursorRead c.1 (fun i l ↦
    let levels := fun r ↦ crossing (a i) (b i) (a r) (b r)
    orderAt (a i) (b i) (a l) (b l)
      (cursorRead c.2 (fun r s ↦ compare (levels r) (levels s)) l)) j

/-- Full sign vectors of `N` real affine graphs have quadratic complexity, even
on the lines or at their intersections, and with repeats or parallel lines. -/
theorem affine_comparison_library {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∃ L : Finset (ι → Ordering), L.card ≤ (2 * Fintype.card ι + 1)^2 ∧
      ∀ x y : ℝ, (fun j ↦ compare x (a j + b j*y)) ∈ L := by
  classical
  refine ⟨univ.image (affineRead a b), ?_, fun x y ↦ ?_⟩
  · apply card_image_le.trans_eq
    simp [Cursor, Fintype.card_prod, sq, mul_comm]
  · obtain ⟨c, hc⟩ := exists_cursor (fun i ↦ a i + b i*y) x
    cases c with
    | none => exact mem_image.mpr ⟨(none, none), mem_univ _, funext hc⟩
    | some p =>
      obtain ⟨i, atLevel⟩ := p
      let f := fun l ↦ crossing (a i) (b i) (a l) (b l)
      obtain ⟨d, hd⟩ := exists_cursor f y
      refine mem_image.mpr ⟨(some (i, atLevel), d), mem_univ _, funext fun j ↦ ?_⟩
      have hrow (l : ι) : orderAt (a i) (b i) (a l) (b l)
          (cursorRead d (fun r s ↦ compare (f r) (f s)) l) = compare (a i+b i*y) (a l+b l*y) :=
        (congrArg _ (hd l)).trans (orderAt_spec ..)
      cases atLevel with
      | true => exact (hrow j).trans (hc j)
      | false =>
        exact (congrArg (fun o : Ordering ↦ if o = .lt then Ordering.lt else Ordering.gt)
          (hrow j)).trans (hc j)

end Erdos138.Torus
