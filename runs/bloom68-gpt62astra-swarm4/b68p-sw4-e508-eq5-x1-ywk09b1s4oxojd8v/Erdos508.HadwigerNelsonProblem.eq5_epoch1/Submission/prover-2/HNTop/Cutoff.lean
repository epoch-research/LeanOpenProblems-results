import Submission.HNTop.SectorsOrder
import Submission.SAT.Geometry

/-! # A common open rotation window for the two SAT patches

Modulo a half turn the slots have offsets `q * (π/3) + k * h`, in the
order `4*q+k` (`0 ≤ q < 3`, `0 ≤ k < 4`). We move a little to the **right**
of the left cut. A slot initially on the right cut is then *outside*. This
also works if the short sector is empty. The physical angles are not taken
modulo π when evaluating a palette; the reduction is only for arc membership.
-/

namespace HNTop.Cutoff
open Set Sectors

/-- Index in the projective list, not in the 24-element physical ring. -/
def slot (t : Fin 2) (s : Fin 3) (j : Fin 6) : ℕ := 4*(j.val%3) + (t.val+s.val)

/-- The lifted physical angle of a ring point at common rotation `θ`. -/
noncomputable def angle (θ : ℝ) (t : Fin 2) (s : Fin 3) (j : Fin 6) : ℝ :=
  θ + ((j.val : ℝ) * (Real.pi/3) + ((t.val+s.val : ℕ) : ℝ) * SAT.hAngle)

/-- Increasing list of offsets (one projective period occupies indices 0 through 11). -/
noncomputable def offset (n : ℕ) : ℝ :=
  ((n/4 : ℕ) : ℝ) * (Real.pi/3) + ((n%4 : ℕ) : ℝ) * SAT.hAngle

/-- The gap between successive blocks is `π/3 - 3h > 0`. -/
theorem offset_strictMono : StrictMono offset := by
  have hb := SAT.hAngle_bounds
  have hp := Real.pi_pos
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hk : n%4 = 3
  · have hq : (n+1)/4 = n/4+1 := by omega
    have hr : (n+1)%4 = 0 := by omega
    simp only [offset, hk, hq, hr, Nat.cast_zero, Nat.cast_ofNat, Nat.cast_add_one,
      zero_mul, add_zero, add_mul, one_mul]
    linarith [hb.2]
  · have hq : (n+1)/4 = n/4 := by omega
    have hr : (n+1)%4 = n%4+1 := by omega
    simp only [offset, hq, hr, Nat.cast_add_one, add_mul, one_mul]
    linarith [hb.1]

private theorem six_past : Real.pi/2 < offset 6 := by
  norm_num [offset]; linarith [SAT.hAngle_bounds.1]

private theorem last_before : offset 11 < Real.pi := by
  norm_num [offset]; linarith [SAT.hAngle_bounds.2]

private theorem slot_le (t : Fin 2) (s : Fin 3) (j : Fin 6) : slot t s j ≤ 11 := by
  unfold slot; omega

private theorem lift_angle (θ : ℝ) (t : Fin 2) (s : Fin 3) (j : Fin 6) :
    ∃ i : ℤ, angle θ t s j + i * Real.pi = θ + offset (slot t s j) := by
  have hq : slot t s j / 4 = j.val%3 := by unfold slot; omega
  have hr : slot t s j % 4 = t.val+s.val := by unfold slot; omega
  simp only [angle, offset, hq, hr]
  refine ⟨-((j.val/3 : ℕ) : ℤ), ?_⟩
  have hj : j.val%3 + 3 * (j.val/3) = j.val := Nat.mod_add_div ..
  have hj' : ((j.val%3 : ℕ) : ℝ) + 3 * ((j.val/3 : ℕ) : ℝ) = (j.val : ℝ) := by
    exact_mod_cast hj
  simp only [Int.cast_neg, Int.cast_natCast]
  linear_combination -(Real.pi/3) * hj'

/-- A single cutoff `m ≤ 6` and a nonempty right-hand window work for **all**
copies, slots and angles in the window. Neither endpoint counts as interior. -/
theorem exists_window (l L : ℝ) (hL : L ≤ Real.pi/2) :
    ∃ (m : Fin 7) (ε : ℝ), 0 < ε ∧ ∀ θ ∈ Ioo l (l+ε), ∀ t s j,
      (slot t s j < m.val → InOpenArc l (l+L) (angle θ t s j)) ∧
      (m.val ≤ slot t s j → InOpenArc (l+L) (l+Real.pi) (angle θ t s j)) := by
  classical
  have hex : ∃ n : ℕ, L ≤ offset n := ⟨6, hL.trans six_past.le⟩
  let m := Nat.find hex
  have hm : m ≤ 6 := Nat.find_min' hex (hL.trans six_past.le)
  have hmL : L ≤ offset m := Nat.find_spec hex
  -- Protect the last strictly interior slot (if there is one).
  have gap : ∃ d : ℝ, 0 < d ∧ ∀ n < m, offset n + d ≤ L := by
    by_cases hz : m = 0
    · exact ⟨1, zero_lt_one, fun n hn ↦ by omega⟩
    · have hpred : m-1 < m := by omega
      have hlt : offset (m-1) < L := lt_of_not_ge (Nat.find_min hex hpred)
      refine ⟨L-offset (m-1), sub_pos.mpr hlt, fun n hn ↦ ?_⟩
      linarith only [offset_strictMono.monotone (show n ≤ m-1 by omega)]
  obtain ⟨d,hd,hgap⟩ := gap
  let ε := min d (Real.pi-offset 11)
  refine ⟨⟨m, by omega⟩, ε, lt_min hd (sub_pos.mpr last_before), ?_⟩
  intro θ hθ t s j
  obtain ⟨i, hi⟩ := lift_angle θ t s j
  have hleft : l < θ := hθ.1
  have hright : θ < l+ε := hθ.2
  have hd' : ε ≤ d := min_le_left ..
  have hπ : ε ≤ Real.pi-offset 11 := min_le_right ..
  have h0 : 0 ≤ offset (slot t s j) := by
    simpa [offset] using offset_strictMono.monotone (Nat.zero_le (slot t s j))
  constructor
  · intro hin; refine ⟨i, ?_⟩; rw [hi]
    exact ⟨by linarith, by linarith only [hright, hd', hgap _ hin]⟩
  · intro hout; refine ⟨i, ?_⟩; rw [hi]
    exact ⟨by linarith only [hleft, hmL, offset_strictMono.monotone hout],
      by linarith only [hright, hπ, offset_strictMono.monotone (slot_le t s j)]⟩

end HNTop.Cutoff
