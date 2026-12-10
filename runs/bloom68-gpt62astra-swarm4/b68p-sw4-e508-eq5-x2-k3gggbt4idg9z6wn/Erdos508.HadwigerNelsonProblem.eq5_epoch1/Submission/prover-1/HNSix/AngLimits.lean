import Submission.HNSix.AngStrips

/-! # Limit words at the strip seams

A *single* row occurs arbitrarily close from the specified strip: the
union of the closures of the row cells is a finite closed cover. No
regularity or markedness of the seam point is needed. The resulting
limit words at a common seam are cross-compatible; the period seam
shifts the slots by one.
-/
namespace HNSix.Angular
open Set Words
namespace Coloring
variable (C : Coloring)

/-- Slotwise necessary condition on a simultaneous limit word. -/
def Limit (x : ℝ) (w : Word) : Prop := ∀ j, pos x j ∈ closure (C.carrier (w j))

theorem isClosed_limit (w : Word) : IsClosed {x | C.Limit x w} := by
  have he : {x | C.Limit x w} = ⋂ j : Slot, (fun x => pos x j) ⁻¹' closure (C.carrier (w j)) :=
    by ext x; simp [Limit]
  rw [he]
  exact isClosed_iInter fun j => isClosed_closure.preimage (continuous_add_const (j.val : ℝ))

/-- The actual regular occurrences of a word on a specified open strip. -/
def cell (l r : ℝ) (w : Word) : Set ℝ := (Ioo l r ∩ C.regular) ∩ {x | C.Actual x w}

theorem accumulating_row {T : Strip} {l r : ℝ} (hok : C.StripOK T l r) (hlr : l < r)
    {x : ℝ} (hx : x ∈ Icc l r) : ∃ i, x ∈ closure (C.cell l r (table T i)) := by
  apply mem_iUnion.mp
  apply C.extend_Icc hlr (isClosed_iUnion_of_finite fun (i : Fin 6) =>
    (isClosed_closure : IsClosed (closure (C.cell l r (table T i))))) _ hx
  intro z hz hr
  obtain ⟨i,hi⟩ := C.actual_row hok hz hr
  exact mem_iUnion.mpr ⟨i, subset_closure ⟨⟨hz,hr⟩,hi⟩⟩

theorem limit_row {T : Strip} {l r : ℝ} (hok : C.StripOK T l r) (hlr : l < r)
    {x : ℝ} (hx : x ∈ Icc l r) : ∃ i, C.Limit x (table T i) := by
  obtain ⟨i, hi⟩ := C.accumulating_row hok hlr hx
  refine ⟨i, closure_minimal ?_ (C.isClosed_limit (table T i)) hi⟩
  intro z hz j
  exact subset_closure (hz.2 j)

theorem limit_plus {x : ℝ} {w : Word} (hw : C.Limit x w) (j k : Slot) :
    pos x j + (k.val : ℝ) ∈ closure (C.carrier (w (j+k))) :=
  (slot_add_mem _ (C.closure_period _) x j k).mp (hw (j+k))

theorem limit_shift {x : ℝ} {w : Word} (hw : C.Limit x w) : C.Limit (x+1) (shift w) := by
  intro j
  change (x+1) + (j.val : ℝ) ∈ closure (C.carrier (w (j+1)))
  rw [add_right_comm]
  simpa [pos] using C.limit_plus hw j 1

/-- Cross-compatibility uses only closure exclusions for P,D. In
    particular no cross-seam E/E exclusion is asserted. -/
theorem compatible {x : ℝ} {v w : Word} (hv : C.Limit x v) (hw : C.Limit x w) : Compatible v w := by
  have adj {a b : Word} (ha : C.Limit x a) (hb : C.Limit x b) (j : Slot)
      (hm : a j ≠ .E) : a j ≠ b (j+1) := by
    intro he
    apply C.adjClosed _ hm (pos x j) (ha j)
    rw [he]
    simpa using C.limit_plus hb j 1
  have opp {a b : Word} (ha : C.Limit x a) (hb : C.Limit x b) (j : Slot)
      (hp : a j = .P) : b (j+3) ≠ .D := by
    intro hd
    apply C.anti (pos x j)
    · simpa only [hp, carrier] using ha j
    · simpa [hd, carrier] using C.limit_plus hb j 3
  intro j
  exact ⟨adj hv hw j, adj hw hv j, opp hv hw j, opp hw hv j⟩

/-- The locked closures force the repeated pairs of any two limit
    assignments on the same strip to agree, including at endpoints. -/
theorem core_eq {T : Strip} {l r : ℝ} (hok : C.StripOK T l r) (hlr : l < r)
    {a b : ℝ} (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) {p q : Fin 6}
    (hp : C.Limit a (table T p)) (hq : C.Limit b (table T q)) :
    CoreEq T (table T p) (table T q) := by
  have eq_at (j : Slot) (hj : j = first T ∨ j = first T + 3) : table T p j = table T q j := by
    have hn : primary T ≠ .E := by cases T <;> decide
    rcases C.strip_lock hok hlr j hj with leftSlot | rightSlot
    · have force {z : ℝ} {k : Fin 6} (hz : z ∈ Icc l r) (hw : C.Limit z (table T k)) :
          table T k j = primary T := by
        rcases repeated T k j hj with h | h
        · exact h.1
        · exfalso; apply C.adjClosed _ hn _ (leftSlot z hz)
          simpa [h.2] using C.limit_plus hw j 1
      exact (force ha hp).trans (force hb hq).symm
    · have force {z : ℝ} {k : Fin 6} (hz : z ∈ Icc l r) (hw : C.Limit z (table T k)) :
          table T k j = .E := by
        rcases repeated T k j hj with h | h
        · exact (C.adjClosed _ hn _ (h.1 ▸ hw j) (rightSlot z hz)).elim
        · exact h.1
      exact (force ha hp).trans (force hb hq).symm
  exact ⟨eq_at _ (Or.inl rfl), eq_at _ (Or.inr rfl)⟩

theorem endpoints {T : Strip} {l r : ℝ} (hok : C.StripOK T l r) (hlr : l < r) :
    ∃ p q : Fin 6, C.Limit l (table T p) ∧ C.Limit r (table T q) ∧ CoreEq T (table T p) (table T q) := by
  have hl : l ∈ Icc l r := left_mem_Icc.mpr hlr.le
  have hr : r ∈ Icc l r := right_mem_Icc.mpr hlr.le
  obtain ⟨p,hp⟩ := C.limit_row hok hlr hl
  obtain ⟨q,hq⟩ := C.limit_row hok hlr hr
  exact ⟨p,q,hp,hq,C.core_eq hok hlr hl hr hp hq⟩

end Coloring
end HNSix.Angular
