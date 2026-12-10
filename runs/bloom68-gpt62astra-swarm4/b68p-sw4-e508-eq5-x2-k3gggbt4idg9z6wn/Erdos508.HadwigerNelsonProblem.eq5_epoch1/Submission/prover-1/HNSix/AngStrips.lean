import Submission.HNSix.AngData

/-! # Classification on the two open strips

For `a = 1+s`, the complement has length `2-s`. An angular start `x`
lies in `(u,u+s)` or `(u+s,u+1)`. We do not use any separation rule on
the seam itself. A regular start gives an actual word, hence a row of
its strip table. The repeated pairs are locked by connectedness.
-/
namespace HNSix.Angular
open Set Words

/-- Angle at slot `j` when slot zero has angle `x`. -/
def pos (x : ℝ) (j : Slot) : ℝ := x + (j.val : ℝ)

/-- Transfer a membership across the wrap in a cyclic slot addition. -/
theorem slot_add_mem (S : Set ℝ) (per : ∀ x : ℝ, x+6 ∈ S ↔ x ∈ S)
    (x : ℝ) (j k : Slot) : pos x (j+k) ∈ S ↔ pos x j + (k.val : ℝ) ∈ S := by
  unfold pos
  rw [Fin.val_add_eq_ite]
  split_ifs with h
  · rw [Nat.cast_sub h, Nat.cast_add]
    convert (per (x + ((j.val : ℝ) + k.val - 6))).symm using 2 <;> push_cast <;> ring
  · rw [Nat.cast_add, add_assoc]

namespace Coloring
variable (C : Coloring)

/-- Being carried by the actual open marks, not just their closures. -/
def Actual (x : ℝ) (w : Word) : Prop := ∀ j, pos x j ∈ C.carrier (w j)

theorem actual_plus {x : ℝ} {w : Word} (hw : C.Actual x w) (j k : Slot) :
    pos x j + (k.val : ℝ) ∈ C.carrier (w (j+k)) :=
  (slot_add_mem _ (C.carrier_period _) x j k).mp (hw (j+k))

theorem actual_proper {x : ℝ} {w : Word} (hw : C.Actual x w) (j : Slot) : w j ≠ w (j+1) := by
  intro he
  apply C.adjActual (w j) (pos x j) (hw j)
  rw [he]
  simpa using C.actual_plus hw j 1

/-- Rule out the other primary letter in each unit-interior slot. -/
def other : Mark → Mark | .P => .D | .D => .P | .E => .E

def StripOK (T : Strip) (l r : ℝ) : Prop := ∀ x ∈ Ioo l r, ∀ j : Slot,
  pos x j ∉ C.carrier (other (band T j))

/-- Geometric band confinement gives the two unit-interior type words. -/
theorem strip_types {u s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hsep : Separated C u (1+s)) : C.StripOK .A u (u+s) ∧ C.StripOK .B (u+s) (u+1) := by
  constructor <;> intro x ⟨hx, hx'⟩ j <;> fin_cases j
  all_goals first
    | (apply hsep.1 0; constructor <;> norm_num [pos] <;> linarith)
    | (apply hsep.1 1; constructor <;> norm_num [pos] <;> linarith)
    | (apply hsep.2 0; constructor <;> norm_num [pos] <;> linarith)
    | (apply hsep.2 1; constructor <;> norm_num [pos] <;> linarith)

private theorem band_primary : ∀ T j, band T j ≠ .E := by decide

private theorem allowed_of_ne_other {m b : Mark} (hb : b ≠ .E) (h : m ≠ other b) : m = b ∨ m = .E := by
  cases b <;> cases m <;> simp_all [other]

/-- Joint regularity yields one actual table row at every regular start
    inside the strip, without any uniqueness assumption on marks. -/
theorem actual_row {T : Strip} {l r : ℝ} (hok : C.StripOK T l r)
    {x : ℝ} (hx : x ∈ Ioo l r) (hr : x ∈ C.regular) : ∃ i, C.Actual x (table T i) := by
  have hm : ∀ j : Slot, ∃ m, pos x j ∈ C.carrier m := by
    intro j
    apply (C.marks_iff _).mp
    simpa only [pos, Int.cast_natCast] using C.regular_at hr (j.val : ℤ)
  choose w hw using hm
  have hv : Valid T w := by
    refine ⟨?_, C.actual_proper hw⟩
    intro j
    apply allowed_of_ne_other (band_primary T j)
    intro he
    exact hok x hx j (he ▸ hw j)
  obtain ⟨i, hi⟩ := classify T w hv
  exact ⟨i, hi ▸ hw⟩

/-- At either repeated pair one and the same slot is in the primary
    closure throughout the closed start interval, including both seams. -/
theorem strip_lock {T : Strip} {l r : ℝ} (hok : C.StripOK T l r) (hlr : l < r)
    (j : Slot) (hj : j = first T ∨ j = first T + 3) :
    (∀ x ∈ Icc l r, pos x j ∈ closure (C.carrier (primary T))) ∨
    (∀ x ∈ Icc l r, pos x j + 1 ∈ closure (C.carrier (primary T))) := by
  apply C.lock_pair hlr (j.val : ℝ) (primary T) (by cases T <;> decide)
  intro x hx hr
  obtain ⟨i, hi⟩ := C.actual_row hok hx hr
  rcases repeated T i j hj with h | h
  · left; rw [← h.1]; exact hi j
  · right; rw [← h.2]; simpa [pos] using C.actual_plus hi j 1

end Coloring
end HNSix.Angular
