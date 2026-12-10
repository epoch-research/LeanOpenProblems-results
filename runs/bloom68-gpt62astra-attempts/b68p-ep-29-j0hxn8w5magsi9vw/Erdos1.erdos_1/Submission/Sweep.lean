import Submission.FlowModel
import Submission.SweepBarrier

/-!
# A program with a single high exit

Node `0` splits between entry and failure. Slot `j` has node index `j+1`,
including the cap `J = capSlot m`. Thus success is `k = J+2` and failure is
`k+1`. Before the cap, the left child stays on the triangle wave. The right
child takes the opposite spatial step, either to the high exit or to an
interior slot, unless the low barrier or the time cutoff causes failure.
At the cap the wave is at `m`, and its left edge goes to success at `m+1`.
-/
namespace SplitFlow
namespace Sweep

/-- Assign a value to the root, each slot, and the two terminals. Indices
past failure are irrelevant and receive the failure value. -/
private def nodeValue {α : Type*} (J : ℕ) (start : α) (slot : ℕ → α) (win lose : α) : ℕ → α
  | 0 => start
  | j+1 => if j ≤ J then slot j else if j = J+1 then win else lose

section
variable {α : Type*} {J : ℕ} {start win lose : α} {slot : ℕ → α}

@[simp] private theorem nodeValue_zero : nodeValue J start slot win lose 0 = start := rfl

@[simp] private theorem nodeValue_slot {j : ℕ} (hj : j ≤ J) :
    nodeValue J start slot win lose (j+1) = slot j := if_pos hj

@[simp] private theorem nodeValue_end : nodeValue J start slot win lose (J+2) = win := by
  simp [nodeValue]

@[simp] private theorem nodeValue_fail : nodeValue J start slot win lose (J+3) = lose := by
  simp [nodeValue]

end

/-- Right-child index. In particular, the cap does not take the ordinary
high-exit edge: success there is the *left* child, so the right child fails. -/
def right (m J : ℕ) : ℕ → ℕ
  | 0 => J+3
  | j+1 => if j < J then
      if phase m j = 0 then J+2
      else if phase m j = 2*m then J+3
      else if j+jump m ≤ J then j+jump m+1 else J+3
    else J+3

def probability (m : ℕ) (hm : 0 < m) (J : ℕ) : ℕ → ℚ :=
  nodeValue J (rootHit m hm J) (hit m hm J) 1 0

def position (m J : ℕ) : ℕ → ℤ := nodeValue J 0 (x m) ((m:ℤ)+1) 0

private theorem right_bounds {m J : ℕ} (hm : 0 < m) (i : ℕ) (hi : i < J+2) :
    i+2 ≤ right m J i ∧ right m J i ≤ J+3 := by
  cases i with
  | zero => simp [right]
  | succ j =>
    have hjump : 2 ≤ jump m := by unfold jump; omega
    simp only [right]
    split_ifs <;> omega

/-- The two children have exactly the values averaged by `hit`. At slot `J`
this is the boundary value `1/2`, the average of the two terminals. -/
private theorem probability_step {m J : ℕ} (hm : 0 < m) (i : ℕ) (hi : i < J+2) :
    2 * probability m hm J i = probability m hm J (i+1) + probability m hm J (right m J i) := by
  cases i with
  | zero => simp [probability, right, rootHit]; ring
  | succ j =>
    by_cases hj : j < J
    · have hn : j+1 ≤ J := hj
      simp only [probability, nodeValue_slot hj.le, nodeValue_slot hn, right, if_pos hj]
      rw [hit, dif_pos hj]
      split_ifs <;> simp_all only [nodeValue_slot, nodeValue_end, nodeValue_fail] <;> ring
    · have he : j = J := by omega
      subst j
      change 2 * probability m hm J (J+1) =
        probability m hm J (J+2) + probability m hm J (right m J (J+1))
      simp only [probability, nodeValue_slot le_rfl, nodeValue_end, right, if_neg hj, nodeValue_fail]
      rw [hit, dif_neg hj]; norm_num

private theorem probability_bounds {m J : ℕ} (hm : 0 < m) (i : ℕ) :
    0 ≤ probability m hm J i ∧ probability m hm J i ≤ 1 := by
  cases i with
  | zero =>
    have hb := hit_bounds hm J 0
    change 0 ≤ hit m hm J 0 / 2 ∧ hit m hm J 0 / 2 ≤ 1
    constructor <;> linarith [hb.1, hb.2]
  | succ j =>
    by_cases hj : j ≤ J
    · simpa only [probability, nodeValue_slot hj] using hit_bounds hm J j
    · simp only [probability, nodeValue, if_neg hj]
      split_ifs <;> norm_num

/-- Entry has step zero, ordinary left steps are `dir`, and the final left
step goes from `m` to `m+1`. Only this last case needs `hcap`. -/
private theorem left_bound {m J : ℕ} (hm : 0 < m) (hcap : x m J = m) (i : ℕ) (hi : i < J+2) :
    |position m J (i+1) - position m J i| ≤ 1 := by
  cases i with
  | zero => simp [position, x_start hm]
  | succ j =>
    by_cases hj : j < J
    · have hn : j+1 ≤ J := hj
      simp only [position, nodeValue_slot hn, nodeValue_slot hj.le, x_left hm j, add_sub_cancel_left]
      rcases dir_cases m j with hd | hd <;> simp [hd]
    · have he : j = J := by omega
      subst j
      change |position m J (J+2) - position m J (J+1)| ≤ 1
      simp [position, hcap]

/-- The nonfailure hypothesis excludes the root, the cap, low exits and
jumps beyond `J`. A high exit has position `m+1`; at an interior jump,
`x_right` gives the reflected position one phase behind the current slot. -/
private theorem position_right {m J : ℕ} (hm : 0 < m) (i : ℕ) (hr : right m J i ≠ J+3) :
    position m J (right m J i) = position m J i - (position m J (i+1) - position m J i) := by
  cases i with
  | zero => exact (hr rfl).elim
  | succ j =>
    by_cases hj : j < J
    · have hn : j+1 ≤ J := hj
      simp only [right, if_pos hj] at hr ⊢
      simp only [position, nodeValue_slot hn, nodeValue_slot hj.le, x_left hm j, add_sub_cancel_left]
      by_cases hi : phase m j = 0
      · rw [if_pos hi, nodeValue_end]
        exact (right_high hm hi).symm
      · rw [if_neg hi] at hr ⊢
        by_cases lo : phase m j = 2*m
        · exact (hr (if_pos lo)).elim
        · rw [if_neg lo] at hr ⊢
          by_cases has : j+jump m ≤ J
          · rw [if_pos has, nodeValue_slot has]
            exact x_right hm hi lo
          · exact (hr (if_neg has)).elim
    · exact (hr (by simp [right, hj])).elim

/-- The explicit high-exit program for `g = m+1`. The cap is a whole
number of periods after the first visit to `m`, as required by `x_cap`. -/
def program (m : ℕ) (hm : 0 < m) : Program (m+1) where
  k := capSlot m + 2
  pos := by omega
  R := right m (capSlot m)
  skip := fun i hi => (right_bounds hm i hi).1
  right_le := fun i hi => (right_bounds hm i hi).2
  p := probability m hm (capSlot m)
  p_end := nodeValue_end
  p_fail := nodeValue_fail
  p_step := probability_step hm
  p_bounds := fun i _ => probability_bounds hm i
  p_lo := upper_only hm
  p_hi := root_upper hm (capSlot m)
  x := position m (capSlot m)
  x_start := rfl
  x_end := by simp [position]
  step_bound := left_bound hm (x_cap hm (2*(m+1)^2))
  step_right := fun i _ => position_right hm i

end Sweep

/-- Choose `m = g-1` so the unique success terminal is at height `g`. -/
theorem existsProgram (g : ℕ) (hg : 2 ≤ g) : Nonempty (Program g) := by
  have hm : 0 < g-1 := by omega
  have he : g-1+1 = g := by omega
  exact ⟨he ▸ Sweep.program (g-1) hm⟩

end SplitFlow
