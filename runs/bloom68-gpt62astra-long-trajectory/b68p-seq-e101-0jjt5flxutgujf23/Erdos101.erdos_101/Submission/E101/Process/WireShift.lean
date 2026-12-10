import Submission.E101.Process.WireRep

/-! # Reindexing first representatives when the origin moves

Moving the selected flag need not give a selected flag. Move it to the other
lab *and select again*. The inverse performs the same operation in the
opposite lab. Only name bits enter the reindexing.
-/

namespace E101.Process.NameLaw
open Code
variable {x : Code} (h : NameLaw x)
include h

theorem shift (g : Cell) : NameLaw (Code.shift g x) where
  refl_iff i := h.refl_iff (moveFlag g i)
  symm i j := h.symm (moveFlag g i) (moveFlag g j)
  trans {i j k} := h.trans (i := moveFlag g i) (j := moveFlag g j) (k := moveFlag g k)
  same_data {i j} e := by
    obtain ⟨hi, hj, hv, ho⟩ := h.same_data (i := moveFlag g i) (j := moveFlag g j) e
    exact ⟨hi, hj, hv, by simp only [shift_off, hv, ho]⟩

omit h in
private theorem live_back (g : Cell) {j : Flag} (hj : x.live j.1 = true) :
    (Code.shift g x).live (moveFlag (-g) j).1 = true := by simpa [moveFlag] using hj

/-- New lab to old lab. Neither first flag has to lie in any prescribed finite box. -/
noncomputable def shiftRepEquiv (g : Cell) : Rep (Code.shift g x) ≃ Rep x := by
  let f (i : Rep (Code.shift g x)) : Rep x :=
    ⟨_, h.isRep_repOf (i := moveFlag g i) i.property.1⟩
  let b (j : Rep x) : Rep (Code.shift g x) :=
    ⟨_, (h.shift g).isRep_repOf (i := moveFlag (-g) j) (live_back g j.property.1)⟩
  have hf (i : Rep (Code.shift g x)) : x.same (moveFlag g i) (f i) = true := h.same_repOf i.property.1
  have hb (j : Rep x) : x.same j (moveFlag g (b j)) = true := by
    have e : (Code.shift g x).same (moveFlag (-g) j) (b j) = true :=
      (h.shift g).same_repOf (live_back g j.property.1)
    simpa only [shift_same, ← moveFlag_add, neg_add_cancel, moveFlag_zero] using e
  exact ⟨f, b, fun i ↦ Subtype.ext <| (h.shift g).eq_of_isRep_same (b (f i)).property i.property
      (h.same_rev (h.trans (hf i) (hb (f i)))),
    fun j ↦ Subtype.ext <| h.eq_of_isRep_same (f (b j)).property j.property
      (h.same_rev (h.trans (hb j) (hf (b j))))⟩

theorem shiftRepEquiv_apply (g : Cell) (i : Rep (Code.shift g x)) :
    (h.shiftRepEquiv g i : Flag) = repOf x (moveFlag g i) := rfl

theorem shiftRepEquiv_symm_apply (g : Cell) (j : Rep x) :
    ((h.shiftRepEquiv g).symm j : Flag) = repOf (Code.shift g x) (moveFlag (-g) j) := rfl

theorem shiftRepEquiv_same (g : Cell) (i : Rep (Code.shift g x)) :
    x.same (moveFlag g i) (h.shiftRepEquiv g i) = true := h.same_repOf i.property.1

theorem shiftRepEquiv_eq_iff_same (g : Cell) (i : Rep (Code.shift g x)) (j : Rep x) :
    h.shiftRepEquiv g i = j ↔ x.same (moveFlag g i) j = true := by
  refine ⟨fun e ↦ e ▸ h.shiftRepEquiv_same g i, fun bit ↦ ?_⟩
  exact Subtype.ext (h.eq_of_isRep_same (h.shiftRepEquiv g i).property j.property
    (h.trans (h.same_rev (h.shiftRepEquiv_same g i)) bit))

theorem shiftRepEquiv_vel (g : Cell) (i : Rep (Code.shift g x)) :
    (Code.shift g x).vel i = x.vel (h.shiftRepEquiv g i) :=
  (h.same_data (h.shiftRepEquiv_same g i)).2.2.1

theorem shiftRepEquiv_off (g : Cell) (i : Rep (Code.shift g x)) :
    (Code.shift g x).off i = x.off (h.shiftRepEquiv g i) + x.vel (h.shiftRepEquiv g i) * (g.1 : ℝ) - (g.2 : ℝ) := by
  obtain ⟨_, _, hv, ho⟩ := h.same_data (h.shiftRepEquiv_same g i)
  rw [shift_off, hv, ho]

/-- Canonicalizing before a move is redundant. This also gives composition of
reindexings without dependent casts between iterated shifts. -/
theorem repOf_moveFlag_repOf (g : Cell) {i : Flag} (hi : (Code.shift g x).live i.1 = true) :
    repOf x (moveFlag g (repOf (Code.shift g x) i)) = repOf x (moveFlag g i) :=
  (h.repOf_eq_of_same (i := moveFlag g i) (j := moveFlag g _) ((h.shift g).same_repOf hi)).symm

theorem shiftRepEquiv_zero {i : Flag} (hr : isRep (Code.shift 0 x) i) :
    (h.shiftRepEquiv 0 ⟨i, hr⟩ : Flag) = i := by
  rw [shiftRepEquiv_apply, moveFlag_zero]; exact h.repOf_of_isRep (by simpa only [shift_zero] using hr)

/-- The reindexings compose in the same order as the two changes of lab. -/
theorem shiftRepEquiv_add (g k : Cell) {i : Flag} (hr : isRep (Code.shift (g+k) x) i) :
    h.shiftRepEquiv (g+k) ⟨i, hr⟩ = h.shiftRepEquiv k ((h.shift k).shiftRepEquiv g
        ⟨i, Code.shift_add x g k ▸ hr⟩) := by
  apply Subtype.ext; simp only [shiftRepEquiv_apply, moveFlag_add]
  refine (h.repOf_moveFlag_repOf k (i := moveFlag g i) ?_).symm
  change (Code.shift g (Code.shift k x)).live i.1 = true
  exact Code.shift_add x g k ▸ hr.1

end E101.Process.NameLaw
