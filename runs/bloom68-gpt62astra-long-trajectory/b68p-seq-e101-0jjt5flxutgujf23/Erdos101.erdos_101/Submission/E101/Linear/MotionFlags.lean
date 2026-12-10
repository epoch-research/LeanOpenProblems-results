import Submission.E101.Linear.MotionMeasurable
import Submission.E101.Linear.MotionSites
import Submission.E101.Process.Code

/-! # A fixed countable presentation over the compact code

Use the two lab slots of every flag as evaluation slots. Equality bits impose
equalities of *both* coordinates; comparisons of velocities/offsets are not
used to identify wires. Unused flags are pinned to zero to avoid dummy motions.
-/

namespace E101.Motion

open E101.Process Matrix Finset

noncomputable section

abbrev FlagSlot := Flag × Fin 2
abbrev FlagRow := (Cell × Role) ⊕ ((Flag × Flag) × Fin 2) ⊕ FlagSlot

/-- A zero row disables a test. This makes sense even before restricting the
code law to its good locus. -/
def flagRows (x : Code) : System FlagRow FlagSlot
  | .inl (p, o) => if x.live p then
      siteRow (Prod.mk p) (fun j => x.vel (p,j)) (x.pos p).1 o else 0
  | .inr (.inl ((i,j),c)) => if x.same i j then coord (i,c) - coord (j,c) else 0
  | .inr (.inr (i,c)) => if x.live i.1 then 0 else coord (i,c)

/-- The flag tests express the physical profile condition at all live sites,
plus name consistency and zero padding, not just compatibility at tested sites. -/
theorem mem_full_flagRows_iff (x : Code) (w : FlagSlot → ℝ)
    (hv : ∀ p, x.live p = true → x.vel (p,0) ≠ x.vel (p,1)) : w ∈ full (flagRows x) ↔
    (∀ p, x.live p = true → ∃ b a : ℝ, ∀ j : Role,
      w ((p,j),0) + (x.pos p).1 * w ((p,j),1) = b + a * x.vel (p,j)) ∧
    (∀ i j, x.same i j = true → ∀ c, w (i,c) = w (j,c)) ∧
    ∀ i, x.live i.1 = false → ∀ c, w (i,c) = 0 := by
  rw [mem_full_iff]
  constructor
  · intro h
    refine ⟨fun p hp => (Gram.tripleWeights_kernel_iff _ _ (hv p hp)).mp ?_,
      fun i j hij c => ?_, fun i hi c => ?_⟩
    · funext o; simpa [flagRows, hp, pairing_siteRow] using h (.inl (p,o))
    · simpa [flagRows, hij, sub_eq_zero] using h (.inr (.inl ((i,j),c)))
    · simpa [flagRows, hi] using h (.inr (.inr (i,c)))
  · rintro ⟨hs, hn, hz⟩ (⟨p,o⟩ | (⟨⟨i,j⟩,c⟩ | ⟨i,c⟩))
    · cases hp : x.live p with
      | false => simp [flagRows, hp]
      | true => simpa [flagRows, hp, pairing_siteRow] using
          congrFun ((Gram.tripleWeights_kernel_iff _ _ (hv p hp)).mpr (hs p hp)) o
    · cases h : x.same i j with
      | false => simp [flagRows, h]
      | true => simp [flagRows, h, hn i j h c]
    · cases h : x.live i.1 with
      | false => simp [flagRows, h, hz i h c]
      | true => simp [flagRows, h]

private theorem measurable_weight (p : Cell) (o j : Role) :
    Measurable fun x : Code => Gram.tripleWeights (fun k => x.vel (p,k)) o j := by
  fin_cases o <;> fin_cases j <;> simp [Gram.tripleWeights, Code.vel] <;> fun_prop

/-- All coefficients of the fixed presentation are measurable on the full code. -/
theorem measurable_flagRows : MeasurableRows flagRows := by
  rintro (⟨p,o⟩ | (⟨⟨i,j⟩,c⟩ | ⟨i,c⟩)) k
  · have h : MeasurableSet {x : Code | x.live p = true} := by
      apply Measurable.setOf; unfold Code.live; fun_prop
    simp only [flagRows, apply_ite (fun f : Sparse FlagSlot => f k)]
    apply Measurable.ite h _ measurable_const
    simp only [siteRow, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
    have ht : Measurable fun x : Code => (x.pos p).1 := by unfold Code.pos Code.loc; fun_prop
    exact Finset.measurable_fun_sum _ fun j _ => (measurable_weight p o j).mul
      (measurable_const.add (ht.mul measurable_const))
  · have h : MeasurableSet {x : Code | x.same i j = true} := by
      apply Measurable.setOf; unfold Code.same; fun_prop
    simp only [flagRows, apply_ite (fun f : Sparse FlagSlot => f k)]
    exact Measurable.ite h measurable_const measurable_const
  · have h : MeasurableSet {x : Code | x.live i.1 = true} := by
      apply Measurable.setOf; unfold Code.live; fun_prop
    simp only [flagRows, apply_ite (fun f : Sparse FlagSlot => f k)]
    exact Measurable.ite h measurable_const measurable_const

/-- Borel base test for a specified finite list of witness slots. -/
theorem measurable_flagRestrictionRank {T : Type*} [Finite T] (slots : T → FlagSlot) :
    Measurable fun x : Code => restrictionRank (flagRows x) slots :=
  measurable_restrictionRank flagRows measurable_flagRows slots

end

end E101.Motion
