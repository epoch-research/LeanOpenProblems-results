import Submission.Protocol

/-! # Counting winning rows

For a fixed role, the tape recording precisely its wins is active at every win.
On that tape the winning codes are pairwise distinct, and all their nonempty
entries come from a single pool. The pool in turn uses only predecessor wins.
-/

namespace Erdos595.Protocol
open Cardinal Set

variable {I R B : Type} [LinearOrder I]

private theorem pool_bound (F : Frame I R) (p : Play I R B) (v : R)
    (ih : ∀ w, F.pref w v → # {j // (p j).winner = some w} ≤ 𝔠) :
    #(pool F p v) ≤ 𝔠 := by
  let wins (w : {w // F.pref w v}) : Set I := {j | (p j).winner = some w.val}
  have sub : pool F p v ⊆ ⋃ w, wins w := by
    rintro i ⟨_, w, hw, hwv⟩
    exact mem_iUnion_of_mem ⟨w, hwv⟩ hw
  calc
    #(pool F p v) ≤ #(⋃ w, wins w) := mk_le_mk_of_subset sub
    _ ≤ # {w // F.pref w v} * ⨆ w, #(wins w) := mk_iUnion_le wins
    _ ≤ 𝔠 * 𝔠 := mul_le_mul' (F.smallPred v) (ciSup_le' fun w => ih w w.property)
    _ = 𝔠 := continuum_mul_self

/-- Restrict the result of a pick without changing which index was chosen. -/
private theorem pick_lifts {α : Type} {s a : Set α} (hs : s ⊆ a) :
    ∃ o : Option a, o.map Subtype.val = pick s := by
  unfold pick
  split
  next h => exact ⟨some ⟨h.choose, hs h.choose_spec⟩, rfl⟩
  next => exact ⟨none, rfl⟩

private theorem wins_le_codes (F : Frame I R) (c : Paint I R B) (p : Play I R B)
    (h : Follows F c p) (v : R) :
    # {j // (p j).winner = some v} ≤ #(ℕ → Option (pool F p v)) := by
  classical
  let t : Set I := {i | (p i).winner = some v}
  let row (i : t) := code F c p i (p i).rep v t
  have fresh (i j : t) (hji : j.val < i.val) : row i ≠ row j := by
    have hn := h.novel i v i.property
    have active : Active F p i v t := ⟨hn.1, hn.2.1, i.property, fun _ _ _ => Iff.rfl⟩
    exact hn.2.2 t active j hji j.property
  have fits (i : t) (n : ℕ) : ∃ o : Option (pool F p v), o.map Subtype.val = row i n := by
    apply pick_lifts
    exact fun j hj => hj.2.1
  choose enc henc using fits
  apply mk_le_of_injective (f := enc)
  intro i j he
  have eqrow : row i = row j := by
    funext n
    rw [← henc i n, ← henc j n, he]
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · exact (fresh j i hij eqrow.symm).elim
  · exact Subtype.ext hij
  · exact (fresh i j hji eqrow).elim

/-- Each role wins at most continuum many rounds of a play following the protocol. -/
theorem win_bound (F : Frame I R) (c : Paint I R B) (p : Play I R B) (h : Follows F c p)
    (v : R) : # {j // (p j).winner = some v} ≤ 𝔠 := by
  induction v using F.wf.induction with
  | h v ih =>
    have hp := pool_bound F p v ih
    calc
      _ ≤ #(ℕ → Option (pool F p v)) := wins_le_codes F c p h v
      _ = (#(pool F p v) + 1) ^ ℵ₀ := by simp
      _ ≤ (𝔠 + 1) ^ ℵ₀ := power_le_power_right (add_le_add_left hp 1)
      _ = 𝔠 := by rw [add_one_eq aleph0_le_continuum, continuum_power_aleph0]

end Erdos595.Protocol
