import Submission.HN.RegularizeMean
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Order.Field.Subfield

/-!
# Scalar interval averages for discrete orbit maps

The argument takes a positive normalized functional on *all* bounded functions.
Only the restriction to the ordinary unit interval matters. The estimate on
translated inputs is a boundary estimate, not a continuity assumption on the input.
-/

open Set

namespace HN.Regularize.BoundedFunctions

variable {X : Type*}

@[simp] theorem ofBound_apply (f : X → ℝ) (B : ℝ) (h : ∀ t, |f t| ≤ B) (t : X) :
    (ofBound f B h).1 t = f t := rfl

/-- Evaluation as a linear map. The input is not required to be measurable. -/
def pointEval (t : X) : BoundedFunctions X →ₗ[ℝ] ℝ where
  toFun f := f.1 t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → BoundedFunctions X) (t : X) :
    (∑ i ∈ s, f i).1 t = ∑ i ∈ s, (f i).1 t := map_sum (pointEval t) f s

/-- Pointwise square. -/
def sq (f : BoundedFunctions X) : BoundedFunctions X :=
  ⟨fun t => f.1 t ^ 2, by
    obtain ⟨B, hB⟩ := f.2
    refine ⟨B ^ 2, fun t => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (abs_le.mp (hB t)).1 (abs_le.mp (hB t)).2⟩

@[simp] theorem sq_apply (f : BoundedFunctions X) (t : X) :
    f.sq.1 t = f.1 t ^ 2 := rfl

/-- Extend a bounded function on a subset by zero. -/
noncomputable def zeroExtend (S : Set X) : BoundedFunctions S →ₗ[ℝ] BoundedFunctions X := by
  classical
  let F (f : BoundedFunctions S) : BoundedFunctions X :=
    ⟨fun t => if h : t ∈ S then f.1 ⟨t, h⟩ else 0, by
      obtain ⟨B, hB⟩ := f.2
      refine ⟨max B 0, fun t => ?_⟩
      by_cases ht : t ∈ S
      · simpa only [dif_pos ht] using (hB ⟨t, ht⟩).trans (le_max_left B 0)
      · simp [ht]⟩
  exact
    { toFun := F
      map_add' f g := ext fun t => by
        change (if h : t ∈ S then (f.1 ⟨t, h⟩ + g.1 ⟨t, h⟩) else 0) =
          (if h : t ∈ S then f.1 ⟨t, h⟩ else 0) + (if h : t ∈ S then g.1 ⟨t, h⟩ else 0)
        split_ifs <;> simp
      map_smul' c f := ext fun t => by
        change (if h : t ∈ S then c * f.1 ⟨t, h⟩ else 0) =
          c * (if h : t ∈ S then f.1 ⟨t, h⟩ else 0)
        split_ifs <;> simp }

@[simp] theorem zeroExtend_apply_mem (S : Set X) (f : BoundedFunctions S) {t : X} (h : t ∈ S) :
    (zeroExtend S f).1 t = f.1 ⟨t, h⟩ := by
  classical
  simp [zeroExtend, h]

end HN.Regularize.BoundedFunctions

namespace HN.Orbit

open HN.Regularize
open BoundedFunctions

/-- A positive normalized local average with the unit interval translation boundary bound.
`E` has its ordinary topology as a subfield of the reals; the inputs need not be measurable. -/
structure IntervalAverage (E : Subfield ℝ) where
  toLinearMap : BoundedFunctions E →ₗ[ℝ] ℝ
  nonneg : ∀ f, (∀ t ∈ Icc (0 : E) 1, 0 ≤ f.1 t) → 0 ≤ toLinearMap f
  normalized : toLinearMap (const 1) = 1
  abs_shift_sub_le (s : E) (f : BoundedFunctions E) (B : ℝ) (hB : ∀ t, |f.1 t| ≤ B) :
    |toLinearMap (precomp (· + s) f) - toLinearMap f| ≤ 2 * |(s : ℝ)| * B

namespace IntervalAverage

variable {E : Subfield ℝ} (M : IntervalAverage E)

@[simp] theorem map_const (c : ℝ) : M.toLinearMap (const c) = c := by
  have h : (const c : BoundedFunctions E) = c • const 1 := by
    apply BoundedFunctions.ext
    intro t
    change c = c * 1
    simp
  rw [h, map_smul, M.normalized, smul_eq_mul, mul_one]

/-- Monotonicity only tests points on the interval. -/
theorem mono {f g : BoundedFunctions E} (h : ∀ t ∈ Icc (0 : E) 1, f.1 t ≤ g.1 t) :
    M.toLinearMap f ≤ M.toLinearMap g := by
  have hh := M.nonneg (g - f) (fun t ht => sub_nonneg.mpr (h t ht))
  rwa [map_sub, sub_nonneg] at hh

/-- The functional is supported on the interval, in the sense of dependence on the restriction. -/
theorem congr {f g : BoundedFunctions E} (h : ∀ t ∈ Icc (0 : E) 1, f.1 t = g.1 t) :
    M.toLinearMap f = M.toLinearMap g :=
  le_antisymm (M.mono fun t ht => (h t ht).le) (M.mono fun t ht => (h t ht).ge)

theorem abs_le_of_bound {f : BoundedFunctions E} {B : ℝ}
    (h : ∀ t ∈ Icc (0 : E) 1, |f.1 t| ≤ B) : |M.toLinearMap f| ≤ B := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · simpa only [map_const] using M.mono (f := const (-B)) (g := f) fun t ht =>
      (abs_le.mp (h t ht)).1
  · simpa only [map_const] using M.mono (f := f) (g := const B) fun t ht =>
      (abs_le.mp (h t ht)).2

/-- Scalar Jensen inequality (equivalently, Cauchy–Schwarz against the constant `1`). -/
theorem sq_le (f : BoundedFunctions E) : (M.toLinearMap f)^2 ≤ M.toLinearMap f.sq := by
  let c := M.toLinearMap f
  have h := M.nonneg (f.sq - (2 * c) • f + const (c ^ 2)) fun t _ => by
    change 0 ≤ f.sq.1 t - (2 * c) * f.1 t + c ^ 2
    rw [sq_apply]
    nlinarith [sq_nonneg (f.1 t - c)]
  rw [map_add, map_sub, map_smul, map_const, smul_eq_mul] at h
  change 0 ≤ M.toLinearMap f.sq - (2 * c) * c + c^2 at h
  change c^2 ≤ M.toLinearMap f.sq
  nlinarith

/-- An average for inputs defined only on the closed unit interval. -/
noncomputable def onInterval : BoundedFunctions (Icc (0 : E) 1) →ₗ[ℝ] ℝ :=
  M.toLinearMap.comp (zeroExtend (Icc (0 : E) 1))

theorem onInterval_nonneg (f : BoundedFunctions (Icc (0 : E) 1))
    (h : ∀ t, 0 ≤ f.1 t) : 0 ≤ M.onInterval f :=
  M.nonneg _ (fun t ht => by simpa only [zeroExtend_apply_mem _ _ ht] using h ⟨t, ht⟩)

theorem onInterval_mono {f g : BoundedFunctions (Icc (0 : E) 1)}
    (h : ∀ t, f.1 t ≤ g.1 t) : M.onInterval f ≤ M.onInterval g :=
  M.mono (fun t ht => by simpa only [zeroExtend_apply_mem _ _ ht] using h ⟨t, ht⟩)

@[simp] theorem onInterval_const (c : ℝ) : M.onInterval (const c) = c := by
  change M.toLinearMap (zeroExtend _ (const c)) = c
  rw [M.congr (g := const c) (fun t ht => zeroExtend_apply_mem _ _ ht), M.map_const]

theorem onInterval_precomp (f : BoundedFunctions E) :
    M.onInterval (precomp (Subtype.val : Icc (0 : E) 1 → E) f) = M.toLinearMap f := by
  apply M.congr
  intro t ht
  rw [zeroExtend_apply_mem _ _ ht]
  rfl

theorem onInterval_sq_le (f : BoundedFunctions (Icc (0 : E) 1)) :
    (M.onInterval f)^2 ≤ M.onInterval f.sq := by
  refine (M.sq_le (zeroExtend _ f)).trans_eq ?_
  apply M.congr
  intro t ht
  simp only [sq_apply, zeroExtend_apply_mem _ _ ht]

end IntervalAverage
end HN.Orbit
