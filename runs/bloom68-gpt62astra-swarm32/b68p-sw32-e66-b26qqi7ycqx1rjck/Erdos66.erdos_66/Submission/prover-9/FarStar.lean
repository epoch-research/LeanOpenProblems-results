import Submission.Chernoff
import Submission.TailHelper

/-! # Weighted upper tails for independent events and graph stars

`weighted_indicator_tail_le` applies the mean-sensitive Chernoff bound at a prescribed tilt.
`active_row_tail_le` and `active_col_tail_le` use only indicators on the opposite side;
their `_of_fiber` variants take the mean bound in edge-filter form.
-/

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

namespace Erdos66.FarStar

section Indicator

variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open scoped Classical in
/-- Chernoff bound at any nonnegative tilt. Only the coefficients on `J` need
be bounded. The threshold is tested in `ℕ` while the cap and mean bound are real. -/
theorem weighted_indicator_tail_le {A : I → Set Ω} (hind : iIndepSet A μ)
    (hA : ∀ i, MeasurableSet (A i)) (J : Finset I) (f : I → ℕ) (D : ℕ)
    {W Mbound t : ℝ} (hW : 0 < W) (ht : 0 ≤ t) (hw : ∀ j ∈ J, (f j : ℝ) ≤ W)
    (hmean : (∑ j ∈ J, (f j : ℝ) * μ.real (A j)) ≤ Mbound) :
    μ.real {ω | D < ∑ j ∈ J, if ω ∈ A j then f j else 0} ≤
      Real.exp (-t * D + (Real.exp (t * W) - 1) / W * Mbound) := by
  classical
  let X (j : I) := (A j).indicator (fun _ => (f j : ℝ))
  have hXm (j) : Measurable (X j) := measurable_const.indicator (hA j)
  have hX (j) (hj : j ∈ J) : ∀ᵐ ω ∂μ, X j ω ∈ Set.Icc 0 W := by
    filter_upwards with ω
    by_cases h : ω ∈ A j <;> simp [X, h, Set.mem_Icc, hw j hj, hW.le]
  have hI : iIndepFun X μ := by
    have hi := (hind.iIndepFun_indicator (β := ℝ)).comp (fun j x => (f j : ℝ) * x) (by fun_prop)
    simpa only [X, Function.comp_def, ← Set.indicator_const_mul, mul_one] using hi
  have hmean' : (∑ j ∈ J, ∫ ω, X j ω ∂μ) ≤ Mbound := by
    simpa only [X, integral_indicator_const _ (hA _), smul_eq_mul, mul_comm] using hmean
  have hsum (ω : Ω) : (↑(∑ j ∈ J, if ω ∈ A j then f j else 0) : ℝ) = ∑ j ∈ J, X j ω := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : ω ∈ A j <;> simp [X, h]
  have hChernoff := Erdos66.sparse_chernoff_upper J hW hXm hX hI ht (D : ℝ)
  refine (measureReal_mono (s₂ := {ω | (D : ℝ) ≤ ∑ j ∈ J, X j ω}) ?_).trans (hChernoff.trans ?_)
  · intro ω h
    change (D : ℝ) ≤ ∑ j ∈ J, X j ω
    rw [← hsum]
    exact_mod_cast Nat.le_of_lt h
  · apply Real.exp_le_exp.mpr
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmean'
      (div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht hW.le))) hW.le))

open scoped Classical in
/-- The same estimate with cap hypotheses stated in `ℕ`. -/
theorem weighted_indicator_tail_le_natCap {A : I → Set Ω} (hind : iIndepSet A μ)
    (hA : ∀ i, MeasurableSet (A i)) (J : Finset I) (f : I → ℕ) (D : ℕ)
    {W : ℕ} {Mbound t : ℝ} (hW : 0 < W) (ht : 0 ≤ t) (hw : ∀ j ∈ J, f j ≤ W)
    (hmean : (∑ j ∈ J, (f j : ℝ) * μ.real (A j)) ≤ Mbound) :
    μ.real {ω | D < ∑ j ∈ J, if ω ∈ A j then f j else 0} ≤
      Real.exp (-t * D + (Real.exp (t * W) - 1) / W * Mbound) :=
  weighted_indicator_tail_le hind hA J f D (Nat.cast_pos.mpr hW) ht
    (fun j hj => Nat.cast_le.mpr (hw j hj)) hmean

end Indicator

section Graph

open Erdos66.Tail

variable {U V Ω : Type*} [DecidableEq U] [DecidableEq V]

/-- The labels of the neighbors of `u`, not all columns incident to the graph. -/
def rowNeighbors (E : Finset (U × V)) (u : U) : Finset V :=
  (E.filter fun e => e.1 = u).image Prod.snd

/-- The labels of the neighbors of `v`, not all rows incident to the graph. -/
def colNeighbors (E : Finset (U × V)) (v : V) : Finset U :=
  (E.filter fun e => e.2 = v).image Prod.fst

@[simp] theorem mem_rowNeighbors {E : Finset (U × V)} {u : U} {v : V} :
    v ∈ rowNeighbors E u ↔ (u, v) ∈ E := by
  simp [rowNeighbors, Prod.exists, and_assoc]

@[simp] theorem mem_colNeighbors {E : Finset (U × V)} {u : U} {v : V} :
    u ∈ colNeighbors E v ↔ (u, v) ∈ E := by
  simp [colNeighbors, Prod.exists, and_assoc]

/-- Projecting a single row loses neither an edge nor its multiplicity/weight. -/
theorem sum_rowNeighbors {R : Type*} [AddCommMonoid R] (E : Finset (U × V)) (u : U)
    (g : U × V → R) : (∑ v ∈ rowNeighbors E u, g (u, v)) = ∑ e ∈ E with e.1 = u, g e := by
  rw [rowNeighbors, sum_image]
  · refine sum_congr rfl fun e he => ?_
    exact congrArg g (Prod.ext (mem_filter.mp he).2.symm rfl)
  · intro a ha b hb hab
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab

/-- The analogous projection identity for a single column. -/
theorem sum_colNeighbors {R : Type*} [AddCommMonoid R] (E : Finset (U × V)) (v : V)
    (g : U × V → R) : (∑ u ∈ colNeighbors E v, g (u, v)) = ∑ e ∈ E with e.2 = v, g e := by
  rw [colNeighbors, sum_image]
  · refine sum_congr rfl fun e he => ?_
    exact congrArg g (Prod.ext rfl (mem_filter.mp he).2.symm)
  · intro a ha b hb hab
    exact Prod.ext hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

variable {A : U ⊕ V → Set Ω}

open scoped Classical in
/-- On an active row center, sum just the active columns; on an inactive center,
the active star is empty. No probability hypotheses enter this identity. -/
theorem active_row_sum_eq (A : U ⊕ V → Set Ω) (E : Finset (U × V)) (w : U × V → ℕ)
    (u : U) (ω : Ω) :
    (∑ e ∈ activeEdges A E ω with e.1 = u, w e) = if ω ∈ A (.inl u) then
      (∑ v ∈ rowNeighbors E u, if ω ∈ A (.inr v) then w (u, v) else 0) else 0 := by
  classical
  rw [activeEdges, filter_comm, sum_filter, ← sum_rowNeighbors]
  by_cases h : ω ∈ A (.inl u) <;> simp [h]

open scoped Classical in
/-- Column version of `active_row_sum_eq`. -/
theorem active_col_sum_eq (A : U ⊕ V → Set Ω) (E : Finset (U × V)) (w : U × V → ℕ)
    (v : V) (ω : Ω) :
    (∑ e ∈ activeEdges A E ω with e.2 = v, w e) = if ω ∈ A (.inr v) then
      (∑ u ∈ colNeighbors E v, if ω ∈ A (.inl u) then w (u, v) else 0) else 0 := by
  classical
  rw [activeEdges, filter_comm, sum_filter, ← sum_colNeighbors]
  by_cases h : ω ∈ A (.inr v) <;> simp [h]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Drop the center test and apply the independent-event bound on the opposite
side. In particular this does not assert that the incident edges are independent. -/
theorem active_row_tail_le (hind : iIndepSet A μ) (hA : ∀ i, MeasurableSet (A i))
    (E : Finset (U × V)) (w : U × V → ℕ) (u : U) (D : ℕ) {W Mbound t : ℝ}
    (hW : 0 < W) (ht : 0 ≤ t) (hw : ∀ v ∈ rowNeighbors E u, (w (u, v) : ℝ) ≤ W)
    (hmean : (∑ v ∈ rowNeighbors E u, (w (u, v) : ℝ) * μ.real (A (.inr v))) ≤ Mbound) :
    μ.real {ω | D < ∑ e ∈ activeEdges A E ω with e.1 = u, w e} ≤
      Real.exp (-t * D + (Real.exp (t * W) - 1) / W * Mbound) := by
  have h := weighted_indicator_tail_le (hind.precomp (g := Sum.inr) Sum.inr_injective)
    (fun v => hA (.inr v)) (rowNeighbors E u) (fun v => w (u, v)) D hW ht hw hmean
  refine (measureReal_mono ?_).trans h
  intro ω hω
  change D < ∑ e ∈ activeEdges A E ω with e.1 = u, w e at hω
  rw [active_row_sum_eq] at hω
  split at hω
  · exact hω
  · exact (Nat.not_lt_zero _ hω).elim

/-- Independent opposing-row estimate for an active column. -/
theorem active_col_tail_le (hind : iIndepSet A μ) (hA : ∀ i, MeasurableSet (A i))
    (E : Finset (U × V)) (w : U × V → ℕ) (v : V) (D : ℕ) {W Mbound t : ℝ}
    (hW : 0 < W) (ht : 0 ≤ t) (hw : ∀ u ∈ colNeighbors E v, (w (u, v) : ℝ) ≤ W)
    (hmean : (∑ u ∈ colNeighbors E v, (w (u, v) : ℝ) * μ.real (A (.inl u))) ≤ Mbound) :
    μ.real {ω | D < ∑ e ∈ activeEdges A E ω with e.2 = v, w e} ≤
      Real.exp (-t * D + (Real.exp (t * W) - 1) / W * Mbound) := by
  have h := weighted_indicator_tail_le (hind.precomp (g := Sum.inl) Sum.inl_injective)
    (fun u => hA (.inl u)) (colNeighbors E v) (fun u => w (u, v)) D hW ht hw hmean
  refine (measureReal_mono ?_).trans h
  intro ω hω
  change D < ∑ e ∈ activeEdges A E ω with e.2 = v, w e at hω
  rw [active_col_sum_eq] at hω
  split at hω
  · exact hω
  · exact (Nat.not_lt_zero _ hω).elim

/-- Row wrapper for a global cap on `E` and a mean computed on the edge filter. -/
theorem active_row_tail_le_of_fiber (hind : iIndepSet A μ) (hA : ∀ i, MeasurableSet (A i))
    (E : Finset (U × V)) (w : U × V → ℕ) (u : U) (D : ℕ) {W Mbound t : ℝ}
    (hW : 0 < W) (ht : 0 ≤ t) (hw : ∀ e ∈ E, (w e : ℝ) ≤ W)
    (hmean : (∑ e ∈ E with e.1 = u, (w e : ℝ) * μ.real (A (.inr e.2))) ≤ Mbound) :
    μ.real {ω | D < ∑ e ∈ activeEdges A E ω with e.1 = u, w e} ≤
      Real.exp (-t * D + (Real.exp (t * W) - 1) / W * Mbound) :=
  active_row_tail_le hind hA E w u D hW ht (fun v hv => hw (u, v) (mem_rowNeighbors.mp hv))
    ((sum_rowNeighbors E u (fun e => (w e : ℝ) * μ.real (A (.inr e.2)))).le.trans hmean)

/-- Column wrapper for a global cap on `E` and a mean computed on the edge filter. -/
theorem active_col_tail_le_of_fiber (hind : iIndepSet A μ) (hA : ∀ i, MeasurableSet (A i))
    (E : Finset (U × V)) (w : U × V → ℕ) (v : V) (D : ℕ) {W Mbound t : ℝ}
    (hW : 0 < W) (ht : 0 ≤ t) (hw : ∀ e ∈ E, (w e : ℝ) ≤ W)
    (hmean : (∑ e ∈ E with e.2 = v, (w e : ℝ) * μ.real (A (.inl e.1))) ≤ Mbound) :
    μ.real {ω | D < ∑ e ∈ activeEdges A E ω with e.2 = v, w e} ≤
      Real.exp (-t * D + (Real.exp (t * W) - 1) / W * Mbound) :=
  active_col_tail_le hind hA E w v D hW ht (fun u hu => hw (u, v) (mem_colNeighbors.mp hu))
    ((sum_colNeighbors E v (fun e => (w e : ℝ) * μ.real (A (.inl e.1)))).le.trans hmean)

end Graph

end Erdos66.FarStar
