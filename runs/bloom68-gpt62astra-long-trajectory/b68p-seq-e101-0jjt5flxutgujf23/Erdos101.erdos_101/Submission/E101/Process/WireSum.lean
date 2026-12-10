import Submission.E101.Process.WireShift

/-! # Nonnegative weighted sampling of used names

`wireSum` sums over names, not incidences. Weights can read arbitrary marks
on the selected flags. Measurability is stated over a variable base `Ω` with
a measurable code map, so it applies on marked extensions and to iterated
sums. No summability, probability, stationarity, or validity is implicit.
-/

namespace E101.Process
open scoped ENNReal
noncomputable section

namespace Code
@[fun_prop] theorem measurable_vel (i : Flag) : Measurable (fun x : Code ↦ x.vel i) := by
  unfold vel; fun_prop

@[fun_prop] theorem measurable_off (i : Flag) : Measurable (fun x : Code ↦ x.off i) := by
  unfold off vel pos loc; fun_prop

@[fun_prop] theorem measurable_shift (g : Cell) : Measurable (shift g) := by unfold shift; fun_prop
end Code

/-- Extended total mass of a marking, one summand per emitted flag. -/
def wireSum (x : Code) (w : Flag → ℝ≥0∞) : ℝ≥0∞ := ∑' i : Rep x, w i

theorem wireSum_eq_tsum (x : Code) (w : Flag → ℝ≥0∞) :
    wireSum x w = ∑' i : Flag, if isRep x i then w i else 0 := by
  calc wireSum x w = ∑' i, {j | isRep x j}.indicator w i := tsum_subtype _ _
       _ = _ := tsum_congr fun i ↦ by by_cases hi : isRep x i <;> simp [hi]

theorem wireSum_eq_tsum_enum (x : Code) (w : Flag → ℝ≥0∞) :
    wireSum x w = ∑' n, (repEnum x n).elim (fun _ ↦ 0) w := by
  rw [wireSum_eq_tsum, ← flagRank.symm.tsum_eq (fun i ↦ if isRep x i then w i else 0)]
  apply tsum_congr; intro n; unfold repEnum; split_ifs <;> rfl

@[fun_prop] theorem measurable_wireSum {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Code}
    (hX : Measurable X) {w : Ω → Flag → ℝ≥0∞} (hw : ∀ i, Measurable fun z ↦ w z i) :
    Measurable fun z ↦ wireSum (X z) (w z) := by
  simp only [wireSum_eq_tsum]
  exact .tsum fun i ↦ Measurable.ite ((measurableSet_isRep i).preimage hX) (hw i) measurable_const

theorem wireSum_congr {x : Code} {w v : Flag → ℝ≥0∞} (hw : ∀ i : Rep x, w i = v i) :
    wireSum x w = wireSum x v := tsum_congr hw

theorem wireSum_mono {x : Code} {w v : Flag → ℝ≥0∞} (hw : ∀ i : Rep x, w i ≤ v i) :
    wireSum x w ≤ wireSum x v := ENNReal.tsum_le_tsum hw

theorem wireSum_const_mul (x : Code) (C : ℝ≥0∞) (w : Flag → ℝ≥0∞) :
    wireSum x (fun i ↦ C * w i) = C * wireSum x w := ENNReal.tsum_mul_left

theorem wireSum_tsum {ι : Type*} (x : Code) (w : ι → Flag → ℝ≥0∞) :
    wireSum x (fun i ↦ ∑' a, w a i) = ∑' a, wireSum x (w a) := ENNReal.tsum_comm

theorem wireSum_finsetSum {ι : Type*} (x : Code) (s : Finset ι) (w : ι → Flag → ℝ≥0∞) :
    wireSum x (fun i ↦ ∑ a ∈ s, w a i) = ∑ a ∈ s, wireSum x (w a) :=
  Summable.tsum_finsetSum (f := fun a (i : Rep x) ↦ w a i) fun _ _ ↦ ENNReal.summable

variable {x : Code}

/-- Unconditional reindexing of an arbitrary new-lab marking. -/
theorem wireSum_shift_reindex (h : NameLaw x) (g : Cell) (u : Flag → ℝ≥0∞) :
    wireSum (Code.shift g x) u = ∑' j : Rep x, u ((h.shiftRepEquiv g).symm j) :=
  ((h.shiftRepEquiv g).symm.tsum_eq (fun i : Rep (Code.shift g x) ↦ u i)).symm

/-- Transport using equality of weights on matched representatives only. There
is no condition on skipped flags, and both sides may be infinite. -/
theorem wireSum_shift (h : NameLaw x) (g : Cell) {u w : Flag → ℝ≥0∞}
    (hw : ∀ i : Rep (Code.shift g x), u i = w (h.shiftRepEquiv g i)) :
    wireSum (Code.shift g x) u = wireSum x w :=
  (tsum_congr hw).trans ((h.shiftRepEquiv g).tsum_eq (fun j : Rep x ↦ w j))

theorem wireSum_shift_pullback (h : NameLaw x) (g : Cell) (w : Flag → ℝ≥0∞) :
    wireSum (Code.shift g x) (fun i ↦ w (repOf x (Code.moveFlag g i))) = wireSum x w :=
  wireSum_shift h g fun _ ↦ rfl

/-- Velocity is unchanged; heights are sheared by `v*g₁ - g₂`. -/
theorem wireSum_shift_metric (h : NameLaw x) (g : Cell) (w : ℝ → ℝ → ℝ≥0∞) :
    wireSum (Code.shift g x) (fun i ↦ w ((Code.shift g x).vel i) ((Code.shift g x).off i)) =
      wireSum x (fun j ↦ w (x.vel j) (x.off j + x.vel j * (g.1 : ℝ) - (g.2 : ℝ))) :=
  wireSum_shift h g fun i ↦ by rw [h.shiftRepEquiv_off, h.shiftRepEquiv_vel]

end
end E101.Process
