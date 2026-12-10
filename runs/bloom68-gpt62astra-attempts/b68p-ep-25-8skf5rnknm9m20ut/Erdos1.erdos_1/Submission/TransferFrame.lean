import Submission.LatticeDefs

/-! Integral frames in the coordinates `(x₀, …, x_{d-1}, ∑ xᵢ)`. -/

namespace Erdos1.Construction.Transfer

open Matrix

abbrev Sq (d : ℕ) (R : Type*) := Matrix (Fin d) (Fin d) R

variable {d : ℕ} {R : Type*} [CommRing R]

/-- Pass to the sum coordinate in the last row. -/
def chart (d : ℕ) (R : Type*) [CommRing R] : Sq (d+1) R := of fun i j =>
  Fin.snoc (α := fun _ => R) (fun r => (1 : Sq (d+1) R) r.castSucc j) 1 i

/-- Inverse change of coordinates. -/
def unchart (d : ℕ) (R : Type*) [CommRing R] : Sq (d+1) R := of fun i j =>
  Fin.snoc (α := fun _ => R) (fun r => (1 : Sq (d+1) R) r.castSucc j)
    (Fin.snoc (α := fun _ => R) (fun _ : Fin d => (-1 : R)) 1 j) i

@[simp] theorem chart_top (i : Fin d) (j : Fin (d+1)) :
    chart d R i.castSucc j = (1 : Sq (d+1) R) i.castSucc j := by simp [chart]

@[simp] theorem chart_last (j : Fin (d+1)) : chart d R (Fin.last d) j = 1 := by simp [chart]

@[simp] theorem unchart_top (i : Fin d) (j : Fin (d+1)) :
    unchart d R i.castSucc j = (1 : Sq (d+1) R) i.castSucc j := by simp [unchart]

@[simp] theorem unchart_last_top (i : Fin d) : unchart d R (Fin.last d) i.castSucc = -1 := by
  simp [unchart]

@[simp] theorem unchart_last_last : unchart d R (Fin.last d) (Fin.last d) = 1 := by simp [unchart]

@[simp] theorem chart_mulVec_top (x : Fin (d+1) → R) (i : Fin d) :
    (chart d R *ᵥ x) i.castSucc = x i.castSucc := by
  simp [mulVec, dotProduct, one_apply]

@[simp] theorem chart_mulVec_last (x : Fin (d+1) → R) :
    (chart d R *ᵥ x) (Fin.last d) = ∑ j, x j := by simp [mulVec, dotProduct]

@[simp] theorem unchart_mulVec_top (y : Fin (d+1) → R) (i : Fin d) :
    (unchart d R *ᵥ y) i.castSucc = y i.castSucc := by
  simp [mulVec, dotProduct, one_apply]

@[simp] theorem unchart_mulVec_last (y : Fin (d+1) → R) :
    (unchart d R *ᵥ y) (Fin.last d) = y (Fin.last d) - ∑ i : Fin d, y i.castSucc := by
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc, sub_eq_add_neg, add_comm]

@[simp] theorem unchart_chart (x : Fin (d+1) → R) :
    unchart d R *ᵥ (chart d R *ᵥ x) = x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Fin.sum_univ_castSucc x]
  · simp

/-- Embed `A` with one zero column prepended and one zero row appended. -/
def stair (A : Sq d R) : Sq (d+1) R := of fun i =>
  Fin.cons 0 (fun j => Fin.snoc (α := fun _ => R) (fun r => A r j) 0 i)

@[simp] theorem stair_zero (A : Sq d R) (i : Fin (d+1)) : stair A i 0 = 0 := by simp [stair]

@[simp] theorem stair_top_succ (A : Sq d R) (i j : Fin d) :
    stair A i.castSucc j.succ = A i j := by simp [stair]

@[simp] theorem stair_last_succ (A : Sq d R) (j : Fin d) :
    stair A (Fin.last d) j.succ = 0 := by simp [stair]

/-- The trailing columns of this matrix are the perturbed lattice; its first
column is a unit pivot. -/
def frame (A : Sq d R) : Sq (d+1) R := 1 + stair A

theorem det_frame (A : Sq d R) (hu : ∀ i j, j < i → A i j = 0) : (frame A).det = 1 := by
  have hzero (i j : Fin (d+1)) (h : j ≤ i) : stair A i j = 0 := by
    induction j using Fin.cases with
    | zero => simp
    | succ j =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simpa using hu i j (Fin.succ_le_castSucc_iff.mp h)
  have htri : (frame A).IsUpperTriangular := by
    intro i j hj
    change j < i at hj
    simp [frame, one_apply, hj.ne', hzero i j hj.le]
  rw [det_of_isUpperTriangular htri]
  simp [frame, hzero _ _ le_rfl]

/-- The trailing columns, back in the original coordinates. -/
def columns (M : Sq (d+1) R) : Matrix (Fin (d+1)) (Fin d) R :=
  (unchart d R * M).submatrix id Fin.succ

/-- Pull the zeroth adjugate row back to the original coordinates. -/
def weights (M : Sq (d+1) R) : Fin (d+1) → R := (M.adjugate * chart d R) 0

/-- Unimodularity gives an *integral* parametrization, not just a description
of the real hyperplane orthogonal to the weights. -/
theorem kernel_param (M : Sq (d+1) ℤ) (hm : M.det = 1) (x : Fin (d+1) → ℤ)
    (hx : ∑ i, x i * weights M i = 0) : ∃ z : Fin d → ℤ, x = columns M *ᵥ z := by
  let w := (M.adjugate * chart d ℤ) *ᵥ x
  have hw : w 0 = 0 := by simpa only [w, mulVec, dotProduct, weights, mul_comm] using hx
  have hMw : M *ᵥ w = chart d ℤ *ᵥ x := by
    rw [show w = _ from rfl, mulVec_mulVec, ← Matrix.mul_assoc, mul_adjugate, hm, one_smul,
      one_mul]
  refine ⟨fun j => w j.succ, ?_⟩
  calc
    x = unchart d ℤ *ᵥ (M *ᵥ w) := by rw [hMw, unchart_chart]
    _ = (unchart d ℤ * M) *ᵥ w := mulVec_mulVec ..
    _ = _ := by
      funext i
      simp [mulVec, dotProduct, Fin.sum_univ_succ, columns, hw]

/-- The limiting columns have the original chart in their first `d` rows and
minus the column sums in their last row. -/
@[simp] theorem columns_stair_mulVec_top (T : Sq d R) (v : Fin d → R) (i : Fin d) :
    (columns (stair T) *ᵥ v) i.castSucc = (T *ᵥ v) i := by
  simp [columns, mulVec, dotProduct, mul_apply, one_apply]

@[simp] theorem columns_stair_mulVec_last (T : Sq d R) (v : Fin d → R) :
    (columns (stair T) *ᵥ v) (Fin.last d) = -∑ i, (T *ᵥ v) i := by
  simp [columns, mulVec, dotProduct, mul_apply, Fin.sum_univ_castSucc, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem stair_smul (r : R) (T : Sq d R) : stair (r • T) = r • stair T := by
  ext i j
  induction j using Fin.cases with
  | zero => simp
  | succ j => induction i using Fin.lastCases <;> simp

theorem columns_smul (r : R) (M : Sq (d+1) R) : columns (r • M) = r • columns M := by
  unfold columns
  rw [Matrix.mul_smul, Matrix.submatrix_smul]
  rfl

theorem weights_smul (r : R) (M : Sq (d+1) R) (i : Fin (d+1)) :
    weights (r • M) i = r ^ d * weights M i := by
  simp [weights, adjugate_smul]

variable {S : Type*} [CommRing S]

theorem map_chart (f : R →+* S) : f.mapMatrix (chart d R) = chart d S := by
  ext i j
  change f (chart d R i j) = _
  induction i using Fin.lastCases <;> simp [one_apply, apply_ite f]

theorem map_unchart (f : R →+* S) : f.mapMatrix (unchart d R) = unchart d S := by
  ext i j
  change f (unchart d R i j) = _
  induction i using Fin.lastCases with
  | cast i => simp [one_apply, apply_ite f]
  | last => induction j using Fin.lastCases <;> simp

theorem map_stair (f : R →+* S) (A : Sq d R) : f.mapMatrix (stair A) = stair (f.mapMatrix A) := by
  ext i j
  change f (stair A i j) = _
  induction j using Fin.cases with
  | zero => simp
  | succ j => induction i using Fin.lastCases <;> simp [RingHom.mapMatrix_apply]

theorem map_columns (f : R →+* S) (M : Sq (d+1) R) :
    (columns M).map f = columns (f.mapMatrix M) := by
  unfold columns
  rw [← submatrix_map]
  change (f.mapMatrix (unchart d R * M)).submatrix _ _ = _
  rw [map_mul, map_unchart]

theorem map_weights (f : R →+* S) (M : Sq (d+1) R) (i : Fin (d+1)) :
    f (weights M i) = weights (f.mapMatrix M) i := by
  change f.mapMatrix (M.adjugate * chart d R) 0 i = _
  rw [map_mul, f.map_adjugate, map_chart]
  rfl

/-- In the limiting frame, replacing column zero by a chart coordinate vector
leaves a single `1` on the last row. Its minor is exactly `T`. -/
theorem weights_stair (T : Sq d R) (i : Fin (d+1)) :
    weights (stair T) i = (-1 : R)^d * T.det := by
  let y := fun r => chart d R r i
  let N := (stair T).updateCol 0 y
  have he : weights (stair T) i = N.det := by
    change ((stair T).adjugate *ᵥ y) 0 = _
    rw [← cramer_eq_adjugate_mulVec]
    rfl
  have hminor : N.submatrix (Fin.last d).succAbove (0 : Fin (d+1)).succAbove = T := by
    ext r j
    simp [N, submatrix_apply, updateCol_ne]
  rw [he, det_succ_row N (Fin.last d), Fin.sum_univ_succ, hminor]
  simp [N, y, updateCol_ne]

end Erdos1.Construction.Transfer
