import Submission.E101.Geometry.Basic
import Submission.E101.Extract.CuspCrop

/-!
# Two cusp ports on a real fourfold diagram

A role permutation just identifies the two *pairs*, independently at each
row. The bank constructor sorts each pair by its own chart slope. Both bank
alphabets enumerate the same physical wires, including wires never used on
the selected rows; coefficients outside the bank's speed test are set to zero.
-/

namespace E101.FourDiagram

open CuspSmall CuspInfo
open scoped Classical
noncomputable section

variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- In the row-dependent order `f`, slots `0,1` are small and `2,3` are big.
There are no requirements on unselected rows or on the other wire speeds. -/
def CuspRoles (A : Finset R) (T : ℝ) (f : R → Equiv.Perm (Fin 4)) : Prop :=
  ∀ r ∈ A,
    |D.vel (D.slot r (f r 0))| ≤ 1 / T ∧ |D.vel (D.slot r (f r 1))| ≤ 1 / T ∧
    T ≤ |D.vel (D.slot r (f r 2))| ∧ T ≤ |D.vel (D.slot r (f r 3))|

private def horiz (i : Bool) : Fin 4 := if i then 1 else 0
private def vert (i : Bool) : Fin 4 := if i then 3 else 2

/-- Boolean index of the low (`false`) or high (`true`) slope. -/
private def orient (m : Bool → ℝ) (i : Bool) : Bool := if m false < m true then i else !i

private theorem orient_ne (m : Bool → ℝ) : orient m false ≠ orient m true := by
  unfold orient; split <;> decide

private theorem orient_lt (m : Bool → ℝ) (hn : m false ≠ m true) :
    m (orient m false) < m (orient m true) := by
  by_cases h : m false < m true
  · simpa only [orient, if_pos h] using h
  · simpa only [orient, if_neg h, Bool.not_false, Bool.not_true] using lt_of_le_of_ne (le_of_not_gt h) hn.symm

private def readSlot (j : Bool → Fin 4) (m : W → ℝ) (i : Bool) (r : R) : Fin 4 :=
  j (orient (fun b => m (D.slot r (j b))) i)

private def portBank (j : Bool → Fin 4) (ok : W → Prop) (m c : W → ℝ) : Bank R ℝ (Fintype.card W) where
  name i r := Fintype.equivFin W (D.slot r (D.readSlot j m i r))
  slope l := let w := (Fintype.equivFin W).symm l; if ok w then m w else 0
  offset l := let w := (Fintype.equivFin W).symm l; if ok w then c w else 0

private theorem portBank_fits {j : Bool → Fin 4} {ok : W → Prop} {m c : W → ℝ}
    {A : Finset R} {t z : R → ℝ} {width : ℝ} (hw : 0 ≤ width) (bound : ∀ w, ok w → |m w| ≤ width)
    (hj : j false ≠ j true) (hm : Function.Injective m)
    (hit : ∀ r ∈ A, ∀ b, let w := D.slot r (j b); ok w ∧ z r = c w + m w * t r) :
    (D.portBank j ok m c).Fits A t z width := by
  refine ⟨hw, ?_, ?_, ?_⟩
  · intro l
    let w := (Fintype.equivFin W).symm l
    change |if ok w then m w else 0| ≤ width
    by_cases h : ok w
    · simpa only [if_pos h] using bound w h
    · simpa only [if_neg h, abs_zero] using hw
  · intro r hr i
    obtain ⟨ok', eq⟩ := hit r hr (orient (fun b => m (D.slot r (j b))) i)
    simpa only [Bank.eval, portBank, Equiv.symm_apply_apply, readSlot, if_pos ok'] using eq
  · intro r hr
    let key b := m (D.slot r (j b))
    have use (i : Bool) : ok (D.slot r (D.readSlot j m i r)) := (hit r hr (orient key i)).1
    simp only [portBank, Equiv.symm_apply_apply, if_pos (use false), if_pos (use true)]
    exact orient_lt key (hm.ne ((D.slot r).injective.ne hj))

/-- Sharing two tagged readings suffices even when the slot indices vary by row. -/
private theorem taggedPair_inj (a b : R → Fin 4) (hne : ∀ r, a r ≠ b r) :
    Function.Injective (joint (fun r => Fintype.equivFin W (D.slot r (a r)))
      (fun r => Fintype.equivFin W (D.slot r (b r)))) := by
  intro p q he
  exact D.eq_of_two (hne p) ((Fintype.equivFin W).injective (congrArg Prod.fst he))
    ((Fintype.equivFin W).injective (congrArg Prod.snd he))

private theorem portBank_inj (j : Bool → Fin 4) (hj : Function.Injective j) (ok : W → Prop) (m c : W → ℝ) :
    let B := D.portBank j ok m c
    Function.Injective (joint (B.name false) (B.name true)) :=
  D.taggedPair_inj (D.readSlot j m false) (D.readSlot j m true) fun _ => hj.ne (orient_ne _)

/-- The geometric two-bank board. Only the slot order changes: its point at
`r` is `D.pos r`, including for the inverse equations `x = -h/v + (1/v)*y`. -/
def cuspBoard (A : Finset R) {T : ℝ} (hT : 1 < T) (f : R → Equiv.Perm (Fin 4))
    (roles : D.CuspRoles A T f) : Board R ℝ (Fintype.card W) := by
  let E := D.permute f
  let small (w : W) := |E.vel w| ≤ 1 / T
  let big (w : W) := T ≤ |E.vel w|
  let invVel (w : W) := 1 / E.vel w
  let invOff (w : W) := -E.off w / E.vel w
  have hs (r : R) (hr : r ∈ A) (i : Bool) : small (E.slot r (horiz i)) := by
    cases i with
    | false => exact (roles r hr).1
    | true => exact (roles r hr).2.1
  have hb (r : R) (hr : r ∈ A) (i : Bool) : big (E.slot r (vert i)) := by
    cases i with
    | false => exact (roles r hr).2.2.1
    | true => exact (roles r hr).2.2.2
  have hpos : 0 < T := zero_lt_one.trans hT
  have disjoint : ∀ i k, horiz i ≠ vert k := by decide
  refine {
    rows := A, x := fun r => (D.pos r).1, y := fun r => (D.pos r).2
    H := E.portBank horiz small E.vel E.off, V := E.portBank vert big invVel invOff
    u := 1 / T, v := 1 / T
    horizontal := ?_, vertical := ?_, points := D.pos_inj.injOn
    injH := (E.portBank_inj horiz (by decide) small E.vel E.off).injOn
    injV := (E.portBank_inj vert (by decide) big invVel invOff).injOn
    cross := fun i k => (E.taggedPair_inj (E.readSlot horiz E.vel i) (E.readSlot vert invVel k)
      (fun _ => disjoint _ _)).injOn }
  · apply E.portBank_fits (one_div_pos.mpr hpos).le (fun _ h => h) (by decide) E.vel_inj
    intro r hr b
    exact ⟨hs r hr b, (E.on_wire r (horiz b)).symm.trans (add_comm ..)⟩
  · have inj : Function.Injective invVel := by
      intro w w' eq
      exact E.vel_inj (inv_inj.mp (by simpa only [invVel, one_div] using eq))
    have bound (w : W) (hw : big w) : |invVel w| ≤ 1 / T :=
      (abs_one_div _).le.trans (one_div_le_one_div_of_le hpos hw)
    apply E.portBank_fits (one_div_pos.mpr hpos).le bound (by decide) inj
    intro r hr b
    let w := E.slot r (vert b)
    have hw : T ≤ |E.vel w| := hb r hr b
    have hn : E.vel w ≠ 0 := abs_pos.mp (hpos.trans_le hw)
    have hit : E.vel w * (E.pos r).1 + E.off w = (E.pos r).2 := E.on_wire r (vert b)
    refine ⟨hw, ?_⟩
    change (E.pos r).1 = -E.off w / E.vel w + (1 / E.vel w) * (E.pos r).2
    rw [← hit]; field_simp [hn]; ring

variable (A : Finset R) {T : ℝ} (hT : 1 < T) (f : R → Equiv.Perm (Fin 4)) (roles : D.CuspRoles A T f)

@[simp] theorem cuspBoard_rows : (D.cuspBoard A hT f roles).rows = A := rfl

@[simp] theorem cuspBoard_point (r : R) :
    let B := D.cuspBoard A hT f roles
    (B.x r, B.y r) = D.pos r := rfl

/-- Read back both coefficients of any physical label, used or not. -/
theorem cuspBoard_horizontal_coeffs (w : W) :
    let H := (D.cuspBoard A hT f roles).H
    let l := Fintype.equivFin W w
    (H.slope l, H.offset l) = if |D.vel w| ≤ 1 / T then (D.vel w, D.off w) else (0, 0) := by
  by_cases h : |D.vel w| ≤ 1 / T <;> simp only [cuspBoard, portBank, permute, Equiv.symm_apply_apply, h, ↓reduceIte]

theorem cuspBoard_vertical_coeffs (w : W) :
    let V := (D.cuspBoard A hT f roles).V
    let l := Fintype.equivFin W w
    (V.slope l, V.offset l) = if T ≤ |D.vel w| then (1 / D.vel w, -D.off w / D.vel w) else (0, 0) := by
  by_cases h : T ≤ |D.vel w| <;> simp [cuspBoard, portBank, permute, h]

/-- Both readings have the original diagram as their counting chart, with a
single physical labelling shared by both banks. -/
theorem cuspBoard_usesSlots :
    let B := D.cuspBoard A hT f roles
    B.H.UsesSlots D A (Fintype.equivFin W) ∧ B.V.UsesSlots D A (Fintype.equivFin W) := by
  let E := D.permute f
  constructor <;> intro r _ i
  · exact ⟨f r (E.readSlot horiz E.vel i r), rfl⟩
  · exact ⟨f r (E.readSlot vert (fun w => 1 / E.vel w) i r), rfl⟩

end
end E101.FourDiagram
