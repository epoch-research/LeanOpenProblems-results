import Submission.E101.Process.Code

/-! # Closed local laws for named wires

A flag at an empty cell has no name. The shield is weak (`1 ≤ |residual|`),
so equality on its boundary is allowed. A global concurrency cap is **not**
one of these laws: it belongs to the approximating finite diagrams.
-/

namespace E101.Process

namespace Code

/-- Signed vertical error when a wire read at `i` is tested at cell `p`. -/
def residual (x : Code) (p : Cell) (i : Flag) : ℝ :=
  (x.pos p).2 - x.vel i * (x.pos p).1 - x.off i

@[simp] theorem residual_self (x : Code) (i : Flag) : x.residual i.1 i = 0 :=
  sub_self _

@[simp] theorem shift_residual (x : Code) (g p : Cell) (i : Flag) :
    (shift g x).residual p i = x.residual (g + p) (moveFlag g i) := by
  simp only [residual, shift_pos, shift_vel, shift_off, Prod.snd_sub, Prod.fst_sub]
  ring

end Code

/-- Pointwise validity in the current lab coordinates. These laws are meaningful
for any code, without choosing a source or a probability law. -/
structure Valid (gap : ℝ) (x : Code) : Prop where
  refl_iff (i : Flag) : x.same i i = true ↔ x.live i.1 = true
  symm (i j : Flag) : x.same i j = x.same j i
  trans {i j k : Flag} (hij : x.same i j = true) (hjk : x.same j k = true) : x.same i k = true
  same_data {i j : Flag} (h : x.same i j = true) :
    x.live i.1 = true ∧ x.live j.1 = true ∧ x.vel i = x.vel j ∧ x.off i = x.off j
  same_at_live (p : Cell) (hp : x.live p = true) (k l : Role) : x.same (p,k) (p,l) = true ↔ k = l
  cross_vel {i j : Flag} (hi : x.live i.1 = true) (hj : x.live j.1 = true) (ord : i.2 < j.2) :
    x.vel i + gap ≤ x.vel j
  separated {p q : Cell} (hp : x.live p = true) (hq : x.live q = true) (ne : p ≠ q) :
    1 ≤ dist (x.pos p) (x.pos q)
  nonwitness {p : Cell} {i : Flag} (hp : x.live p = true) (hi : x.live i.1 = true)
    (other : ∀ k : Role, x.same (p,k) i = false) :
    1 ≤ |(x.pos p).2 - x.vel i * (x.pos p).1 - x.off i|

namespace Valid
variable {gap : ℝ} {x : Code} (h : Valid gap x)
include h

/-- A common origin change translates sites and shears intercepts; it preserves
wire equality and the signed residual, not the individual intercepts. -/
theorem shift (g : Cell) : Valid gap (Code.shift g x) where
  refl_iff i := h.refl_iff (Code.moveFlag g i)
  symm i j := h.symm (Code.moveFlag g i) (Code.moveFlag g j)
  trans {i j k} := h.trans (i := Code.moveFlag g i) (j := Code.moveFlag g j) (k := Code.moveFlag g k)
  same_data {i j} hij := by
    obtain ⟨hi, hj, hv, ho⟩ := h.same_data (i := Code.moveFlag g i) (j := Code.moveFlag g j) hij
    exact ⟨hi, hj, hv, by simp only [Code.shift_off, hv, ho]⟩
  same_at_live p hp k l := h.same_at_live (g + p) hp k l
  cross_vel {i j} := h.cross_vel (i := Code.moveFlag g i) (j := Code.moveFlag g j)
  separated {p q} hp hq ne := by
    rw [Code.shift_pos, Code.shift_pos, dist_sub_right]
    exact h.separated hp hq (fun e ↦ ne (add_left_cancel e))
  nonwitness {p i} hp hi other := by
    change 1 ≤ |(Code.shift g x).residual p i|
    rw [Code.shift_residual]
    exact h.nonwitness (p := g + p) (i := Code.moveFlag g i) hp hi other

theorem role_of_vel_eq (hg : 0 < gap) {i j : Flag} (hi : x.live i.1 = true)
    (hj : x.live j.1 = true) (hv : x.vel i = x.vel j) : i.2 = j.2 := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with ord | ord
  · linarith only [h.cross_vel hi hj ord, hv, hg]
  · linarith only [h.cross_vel hj hi ord, hv, hg]

theorem role_of_same (hg : 0 < gap) {i j : Flag} (hij : x.same i j = true) : i.2 = j.2 := by
  obtain ⟨hi, hj, hv, _⟩ := h.same_data hij
  exact h.role_of_vel_eq hg hi hj hv

/-- Inside the open shield strip the wire must have a slot at this live site. -/
theorem exists_same_of_residual_lt (p : Cell) (i : Flag) (hp : x.live p = true)
    (hi : x.live i.1 = true) (hlt : |x.residual p i| < 1) : ∃ k : Role, x.same (p,k) i = true := by
  by_contra hn
  exact hlt.not_ge (h.nonwitness hp hi fun k ↦ Bool.eq_false_iff.mpr fun hk ↦ hn ⟨k,hk⟩)

/-- At live flags, the full pair `(velocity, intercept)` identifies the name
provided the ports have positive gap. Equality of velocities *alone* need not. -/
theorem same_iff_vel_off (hg : 0 < gap) {i j : Flag} (hi : x.live i.1 = true)
    (hj : x.live j.1 = true) : x.same i j = true ↔ x.vel i = x.vel j ∧ x.off i = x.off j := by
  refine ⟨fun hij ↦ (h.same_data hij).2.2, ?_⟩
  rintro ⟨hv, ho⟩
  have hz : x.residual i.1 j = 0 := by
    simpa only [Code.residual, ← hv, ← ho] using x.residual_self i
  obtain ⟨k, hk⟩ := h.exists_same_of_residual_lt i.1 j hi hj (by simp [hz])
  have ek : k = i.2 := (h.role_of_same hg hk).trans (h.role_of_vel_eq hg hi hj hv).symm
  simpa only [ek] using hk

theorem data_ne_of_same_false (hg : 0 < gap) {i j : Flag} (hi : x.live i.1 = true)
    (hj : x.live j.1 = true) (hne : x.same i j = false) :
    (x.vel i, x.off i) ≠ (x.vel j, x.off j) := by
  intro e
  exact Bool.eq_false_iff.mp hne ((h.same_iff_vel_off hg hi hj).2 (Prod.ext_iff.mp e))

end Valid

@[simp] theorem valid_shift_iff (gap : ℝ) (g : Cell) (x : Code) :
    Valid gap (Code.shift g x) ↔ Valid gap x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.shift g⟩
  simpa only [← Code.shift_add, neg_add_cancel, Code.shift_zero] using h.shift (-g)

end E101.Process
