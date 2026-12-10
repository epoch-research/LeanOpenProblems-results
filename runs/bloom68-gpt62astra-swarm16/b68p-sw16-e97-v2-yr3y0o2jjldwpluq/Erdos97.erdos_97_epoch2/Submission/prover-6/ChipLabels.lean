import Submission.ChipsHeights

/-! Signed heights and coordinate gaps for the two middle layers of `Fin 13`. -/

namespace ChipLabels

abbrev L := {s : Finset (Fin 13) // s.card = 7}
abbrev R := {s : Finset (Fin 13) // s.card = 6}
abbrev C := L ⊕ R

noncomputable section

def X : C → ℝ
  | .inl s => E97Heights.X s.val
  | .inr q => E97Heights.X q.val

def H : C → ℝ
  | .inl s => E97Heights.H s.val
  | .inr q => -E97Heights.H q.val

def cap : C → Bool
  | .inl _ => false
  | .inr _ => true

theorem H_injective : Function.Injective H := by
  have sep (s : L) (q : R) : H (.inl s) ≠ H (.inr q) := by
    have hs : 0 < E97Heights.H s.val :=
      E97Heights.H_pos (Finset.card_pos.mp (by rw [s.property]; decide))
    have hq : 0 < E97Heights.H q.val :=
      E97Heights.H_pos (Finset.card_pos.mp (by rw [q.property]; decide))
    exact (lt_trans (neg_lt_zero.mpr hq) hs).ne'
  rintro (s | q) (t | u) h
  · exact congrArg Sum.inl (Subtype.ext (E97Heights.H_injective h))
  · exact (sep s u h).elim
  · exact (sep t q h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (E97Heights.H_injective (neg_inj.mp h)))

theorem margin (i j : C) (hc : cap i = cap j) (hh : H i ≠ H j) :
    0 < H i - H j + 2 * (X j - X i)^2 := by
  rcases i with s | q <;> rcases j with t | u
  · have ht : t.val ≠ s.val := fun e => hh (congrArg E97Heights.H e.symm)
    change 0 < E97Heights.H s.val - E97Heights.H t.val +
      2 * (E97Heights.X t.val - E97Heights.X s.val)^2
    linarith only [(abs_lt.mp (E97Heights.gap ht)).2]
  · cases hc
  · cases hc
  · have hu : u.val ≠ q.val := fun e => hh (congrArg (fun v => -E97Heights.H v) e.symm)
    change 0 < -E97Heights.H q.val - -E97Heights.H u.val +
      2 * (E97Heights.X u.val - E97Heights.X q.val)^2
    linarith only [(abs_lt.mp (E97Heights.gap hu)).1]

/-- Deleting digit `k` gives exactly its decimal place value as edge displacement. -/
theorem edgeX {s : L} {q : R} {k : Fin 13} (hk : k ∈ s.val) (hq : q.val = s.val.erase k) :
    X (.inl s) - X (.inr q) = (10 : ℝ)^k.val := by
  simpa only [X, hq] using E97Heights.X_erase hk

/-- The signed heights on a deletion edge add to the square of that place value. -/
theorem edgeSq {s : L} {q : R} {k : Fin 13} (hk : k ∈ s.val) (hq : q.val = s.val.erase k) :
    H (.inl s) + H (.inr q) = ((10 : ℝ)^k.val)^2 := by
  simpa only [H, hq, sub_eq_add_neg] using E97Heights.H_erase hk

end
end ChipLabels
