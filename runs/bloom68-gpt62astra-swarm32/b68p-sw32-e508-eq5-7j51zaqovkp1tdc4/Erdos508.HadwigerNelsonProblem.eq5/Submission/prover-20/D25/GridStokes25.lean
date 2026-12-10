import FormalConjecturesUtil

/-!
# Stokes' formula on a square mesh

`H i j` and `V i j` are the values on the eastward and northward edges out
of `(i,j)`. Cell and outer boundaries are oriented counterclockwise.

For a cell mask `W`, `mask_stokes` computes the signed sum on its boundary;
`compact_mask_stokes` sets that sum to zero when the boundary edge values vanish.
The mask is clipped to the mesh, so its values outside the square are irrelevant.
-/

namespace GS25

open Finset
open scoped BigOperators

variable {A : Type*} [AddCommGroup A]

/-- Counterclockwise circulation around the cell with lower-left corner `(i,j)`. -/
def curl (H V : ℕ → ℕ → A) (i j : ℕ) : A :=
  H i j + V (i + 1) j - H i (j + 1) - V i j

/-- Counterclockwise circulation around the outer boundary of the `n × n` mesh. -/
def boundary (n : ℕ) (H V : ℕ → ℕ → A) : A :=
  (∑ i ∈ range n, (H i 0 - H i n)) + ∑ j ∈ range n, (V n j - V 0 j)

private theorem curl_split (H V : ℕ → ℕ → A) (i j : ℕ) :
    curl H V i j = (H i j - H i (j + 1)) + (V (i + 1) j - V i j) := by
  unfold curl
  abel

/-- Summing all the cell circulations leaves just the outer boundary. -/
theorem square_stokes (n : ℕ) (H V : ℕ → ℕ → A) :
    (∑ i ∈ range n, ∑ j ∈ range n, curl H V i j) = boundary n H V := by
  simp only [curl_split, sum_add_distrib, boundary]
  congr 1
  · exact sum_congr rfl fun i _ ↦ sum_range_sub' (H i) n
  · rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_range_sub (fun i ↦ V i j) n

/-- Membership in the mask, extended by `False` outside the square. -/
abbrev selected (n : ℕ) (W : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  i < n ∧ j < n ∧ W i j

/-- Exactly one incident cell (above or below) is selected. At `j = 0` there
is no cell below the edge; the positivity guard prevents a spurious neighbor. -/
def hBoundaryEdge (n : ℕ) (W : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  ¬ (selected n W i j ↔ 0 < j ∧ selected n W i (j - 1))

/-- Exactly one incident cell (left or right) is selected. At `i = 0` there
is no cell to the left of the edge. -/
def vBoundaryEdge (n : ℕ) (W : ℕ → ℕ → Prop) (i j : ℕ) : Prop :=
  ¬ ((0 < i ∧ selected n W (i - 1) j) ↔ selected n W i j)

section Mask

variable (n : ℕ) (W : ℕ → ℕ → Prop) [DecidableRel W]

/-- Oriented horizontal coefficient: indicator above minus indicator below. -/
def hCoeff (i j : ℕ) : ℤ :=
  (if selected n W i j then 1 else 0) - (if 0 < j ∧ selected n W i (j - 1) then 1 else 0)

/-- Oriented vertical coefficient: indicator on the left minus indicator on the right. -/
def vCoeff (i j : ℕ) : ℤ :=
  (if 0 < i ∧ selected n W (i - 1) j then 1 else 0) - (if selected n W i j then 1 else 0)

-- Reindex a single masked row or column. The current-cell sum has a zero
-- term at `n`; the previous-cell sum has a zero term at `0`.
private theorem sum_mask_line {n : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hn : ¬ P n) (f : ℕ → A) :
    (∑ k ∈ range n, (if P k then (1 : ℤ) else 0) • (f k - f (k + 1))) =
      ∑ k ∈ range (n + 1),
        ((if P k then (1 : ℤ) else 0) - (if 0 < k ∧ P (k - 1) then 1 else 0)) • f k := by
  simp only [smul_sub, sub_smul, sum_sub_distrib]
  rw [sum_range_succ (fun k ↦ (if P k then (1 : ℤ) else 0) • f k),
    sum_range_succ' (fun k ↦ (if 0 < k ∧ P (k - 1) then (1 : ℤ) else 0) • f k)]
  simp [hn]

variable (H V : ℕ → ℕ → A)

/-- Stokes' formula for any mask, with signed integer coefficients on all grid edges. -/
theorem mask_stokes :
    (∑ i ∈ range n, ∑ j ∈ range n, if W i j then curl H V i j else 0) =
      (∑ i ∈ range n, ∑ j ∈ range (n + 1), hCoeff n W i j • H i j) +
       ∑ j ∈ range n, ∑ i ∈ range (n + 1), vCoeff n W i j • V i j := by
  let w (i j : ℕ) : ℤ := if selected n W i j then 1 else 0
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range n, w i j •
          ((H i j - H i (j + 1)) + (V (i + 1) j - V i j)) := by
      refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
      by_cases h : W i j <;> simp [w, selected, mem_range.mp hi, mem_range.mp hj, h, curl_split]
    _ = _ := by
      simp only [smul_add, sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun i _ ↦ ?_
        exact sum_mask_line (n := n) (selected n W i) (by simp [selected]) (H i)
      · rw [sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        simpa only [neg_sub_neg, smul_neg, ← neg_smul, neg_sub, w, vCoeff] using
          sum_mask_line (n := n) (fun i ↦ selected n W i j) (by simp [selected]) (fun i ↦ -V i j)

private theorem coeff_smul_eq_zero {p q : Prop} [Decidable p] [Decidable q]
    (x : A) (hx : ¬ (p ↔ q) → x = 0) :
    ((if p then (1 : ℤ) else 0) - (if q then 1 else 0)) • x = 0 := by
  by_cases h : p ↔ q
  · simp [h]
  · simp [hx h]

variable (hH : ∀ i < n, ∀ j ≤ n, hBoundaryEdge n W i j → H i j = 0)
    (hV : ∀ i ≤ n, ∀ j < n, vBoundaryEdge n W i j → V i j = 0)
include hH hV

/-- Compact mask Stokes: if edge values vanish wherever cell membership changes,
the total circulation of the selected cells is zero. No condition is imposed on
edges whose two incident cells have the same membership. -/
theorem compact_mask_stokes :
    (∑ i ∈ range n, ∑ j ∈ range n, if W i j then curl H V i j else 0) = 0 := by
  rw [mask_stokes]
  calc
    _ = (0 : A) + 0 := by
      congr 1
      · exact sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦
          coeff_smul_eq_zero (H i j) (hH i (mem_range.mp hi) j (mem_range_succ_iff.mp hj))
      · exact sum_eq_zero fun j hj ↦ sum_eq_zero fun i hi ↦
          coeff_smul_eq_zero (V i j) (hV i (mem_range_succ_iff.mp hi) j (mem_range.mp hj))
    _ = 0 := add_zero _

/-- Under the same edge condition, the unselected cells account for the whole outer boundary. -/
theorem unselected_stokes :
    (∑ i ∈ range n, ∑ j ∈ range n, if W i j then 0 else curl H V i j) = boundary n H V := by
  calc
    _ = (∑ i ∈ range n, ∑ j ∈ range n, if W i j then curl H V i j else 0) +
         ∑ i ∈ range n, ∑ j ∈ range n, if W i j then 0 else curl H V i j := by
      rw [compact_mask_stokes n W H V hH hV, zero_add]
    _ = _ := by
      rw [← square_stokes n H V, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases h : W i j <;> simp [h]

end Mask

#print axioms square_stokes
#print axioms mask_stokes
#print axioms compact_mask_stokes
#print axioms unselected_stokes

end GS25
