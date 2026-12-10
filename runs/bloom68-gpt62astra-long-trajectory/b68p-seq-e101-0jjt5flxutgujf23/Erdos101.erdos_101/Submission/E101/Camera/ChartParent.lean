import Submission.E101.Field.Periods

/-! # Transport the padded retained table in the *parent* path gauge

We index by occurrences so that changing labs just permutes the slots. Every
live reading goes through `repOf` in the unmasked parent, not the first
representative of the output. Off the retained rows the reading is zero.
-/
namespace E101.Camera
open Process Periods Periods.CodeGraph Periods.Crop Stationary MeasureTheory Module Submodule Function
noncomputable section

abbrev output (z : Base) := z.1.mask z.2

def raw (z : Base) (i : Flag) : Col := if (output z).live i.1 then read z.1 i else 0

theorem measurable_raw (i : Flag) : Measurable fun z => raw z i := by
  unfold raw; apply Measurable.ite _ ((measurable_read i).comp measurable_fst) measurable_const
  exact (((Code.continuous_live _).measurable.comp Code.measurable_mask).eq_const true).setOf

theorem raw_live {z : Base} {i : Flag} (hi : (output z).live i.1 = true) : raw z i = read z.1 i := if_pos hi

def usedAt {z : Base} (i : Flag) (hi : (output z).live i.1 = true) : Used z :=
  ⟨_,⟨i.1,(Code.mask_live_iff.mp hi).2,(Code.mask_live_iff.mp hi).1⟩,i.2,rfl⟩

theorem raw_span (k : Subfield ℝ) (z : Base) : NameSpan k (raw z) = NameSpan k (usedCol z) := by
  apply le_antisymm <;> apply span_le.mpr
  · rintro _ ⟨i,rfl⟩; by_cases hi : (output z).live i.1 = true
    · exact raw_live hi ▸ subset_span ⟨usedAt i hi,rfl⟩
    · simp only [raw,if_neg hi]; exact zero_mem _
  · rintro _ ⟨⟨i,p,a,rfl⟩,rfl⟩
    exact subset_span ⟨(p.val,a), raw_live (Code.mask_live_iff.mpr ⟨p.property.2,p.property.1⟩)⟩

abbrev shearAt (g : Cell) := shear (g.1 : ℝ) (g.2 : ℝ)

theorem shearAt_zero (v : Col) : shearAt 0 v = v := by funext i; fin_cases i <;> simp [shearAt,shear]

theorem shearAt_add (g h : Cell) (v : Col) : shearAt (g+h) v = shearAt g (shearAt h v) := by
  funext i; fin_cases i <;> simp [shearAt,shear]; ring

/-- Only an empty table allows a non-live comparison anchor. -/
def Anchor (z : Base) (a : Flag) : Prop := (∃ i : Flag, (output z).live i.1 = true) → (output z).live a.1 = true

theorem measurable_anchor (a : Flag) : Measurable fun z => Anchor z a := by
  have ml (i : Flag) : Measurable fun z : Base => (output z).live i.1 = true :=
    (((Code.continuous_live i.1).measurable.comp Code.measurable_mask).eq_const true)
  exact (Measurable.exists ml).imp (ml a)

/-- The ambient map used for one step is the shear times *one* real factor.
Every remaining rescaling belongs to the public field. The anchor is an
occurrence in the new lab; in an empty table any fallback works. -/
theorem parent_step {k : Subfield ℝ} {gap : ℝ} {z : Base} {r : ℕ}
    (V : Valid gap z.1) (hg : 0 < gap) (hc : ClosedIn k (edges (parent z.1)) z.1.vel)
    (g : Cell) (hr : Ranked k r (reroot g z)) :
    ∃ a : Flag, Anchor (reroot g z) a ∧
      let p := parent z.1; let j := repOf (Code.shift g z.1) a
      ∀ i, ∃ c : kˣ, raw (reroot g z) i = (c : k) • transport (K := k) V hg g (z := p) j (raw z (Code.moveFlag g i)) := by
  classical
  let y := reroot g z
  by_cases hon : ∃ a : Flag, (output y).live a.1 = true
  · obtain ⟨a,ha⟩ := hon; refine ⟨a,fun _ => ha,fun i => ?_⟩
    by_cases hi : (output y).live i.1 = true
    · have e := transport_column (z := parent z.1) V hg hc g (hr.component (usedAt a ha) (usedAt i hi))
      obtain ⟨c,he⟩ := e
      have li := (Code.mask_live_iff.mp hi).2
      have idx := old_label V.nameLaw g i.1 i.2 li
      change read y.1 i = (c : k) • transport (K := k) (z := parent z.1) V hg g (repOf y.1 a)
        (C (parent z.1) (old g z.1 (label (Code.shift g z.1) i.1 i.2))) at he
      rw [idx] at he
      exact ⟨c,by rw [raw_live hi,raw_live (z := z) (i := Code.moveFlag g i) hi]; exact he⟩
    · exact ⟨1,by simp [raw,show ¬ (output (reroot g z)).live i.1 = true from hi,
                       show ¬ (output z).live (Code.moveFlag g i).1 = true from hi]⟩
  · refine ⟨(0,0),fun h => (hon h).elim,fun i => ⟨1,?_⟩⟩
    have hi : ¬ (output y).live i.1 = true := fun h => hon ⟨i,h⟩
    simp [raw,show ¬ (output (reroot g z)).live i.1 = true from hi,
                 show ¬ (output z).live (Code.moveFlag g i).1 = true from hi]

/-- Move all the public generators, including padding. The permutation of
occurrences is surjective although the two labs' least representatives differ. -/
theorem step_span {k : Subfield ℝ} {x y : Flag → Col} {g : Cell} {T : Col ≃ₗ[k] Col}
    (step : ∀ i, ∃ c : kˣ, y i = (c : k) • T (x (Code.moveFlag g i))) :
    (NameSpan k x).map T.toLinearMap = NameSpan k y := by
  choose c hc using step
  have onto : Surjective (Code.moveFlag g) := fun i => ⟨Code.moveFlag (-g) i,by simp [← Code.moveFlag_add]⟩
  rw [NameSpan, Submodule.map_span, ← Set.range_comp]
  change span k (Set.range (T ∘ x)) = span k (Set.range y)
  rw [show y = _ from funext hc,span_rescale]
  exact congrArg (span k) (onto.range_comp (T ∘ x)).symm

end
end E101.Camera
