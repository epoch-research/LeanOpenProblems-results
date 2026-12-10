import Submission.StreamCore

/-! # Key and acceptance invariance on a shared block of digits -/

namespace Erdos66.Stream

open Finset

private theorem place_step (B : ℕ → ℕ) (j : ℕ) :
    place B (j + 1) = place B j * B j :=
  prod_range_succ B j

/-- Equal low digits determine equal remainders at the cut. -/
private theorem mod_place_eq_of_digits {B : ℕ → ℕ} {k x y : ℕ}
    (h : ∀ j < k, atDigit B x j = atDigit B y j) : x % place B k = y % place B k := by
  induction k with
  | zero => simp [place, Nat.mod_one]
  | succ k ih =>
    have hlow := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have hd := h k (Nat.lt_succ_self k)
    unfold atDigit at hd
    simp only [place_step, Nat.mod_mul, hlow, hd]

/-- An equal raw suffix at `U` gives equal raw suffixes at every higher cut. -/
private theorem div_place_eq_of_le {B : ℕ → ℕ} {U k x y : ℕ}
    (h : U ≤ k) (eq : x / place B U = y / place B U) : x / place B k = y / place B k := by
  induction h with
  | refl => exact eq
  | step _ ih => simp only [place_step, ← Nat.div_div_eq_div_mul, ih]

/-- Acceptance enforces every mask on a subinterval of the active band. -/
theorem Configuration.shared_mask_of_accept (C : Configuration) {i L U x : ℕ}
    (hL : C.lo i ≤ L) (hU : U ≤ C.hi i) (hx : C.accept i x) :
    ∀ j ∈ Ico L U, atDigit C.B x j ∈ C.S j := by
  intro j hj
  obtain ⟨hl, hu⟩ := mem_Ico.mp hj
  exact hx.2 j (mem_Ico.mpr ⟨hL.trans hl, lt_of_lt_of_le hu hU⟩)

/-- On a shared block `[L,U)` inside the active band, only the colors enter the key.
If both numbers pass the shared masks, the remaining acceptance tests agree too. -/
theorem Configuration.key_eq_and_accept_iff_of_shared (C : Configuration)
    (hB : ∀ j, 0 < C.B j) {i L U x y : ℕ}
    (hL : C.lo i ≤ L) (_hLU : L ≤ U) (hU : U ≤ C.hi i) (hhi : C.hi i ≤ i)
    (hquot : x / place C.B U = y / place C.B U)
    (hlow : ∀ j < L, atDigit C.B x j = atDigit C.B y j)
    (hcolor : ∀ j ∈ Ico L U, C.color j (atDigit C.B x j) = C.color j (atDigit C.B y j))
    (hxMask : ∀ j ∈ Ico L U, atDigit C.B x j ∈ C.S j)
    (hyMask : ∀ j ∈ Ico L U, atDigit C.B y j ∈ C.S j) :
    C.key i x = C.key i y ∧ (C.accept i x ↔ C.accept i y) := by
  have quot (j : ℕ) (hj : U ≤ j) : x / place C.B j = y / place C.B j :=
    div_place_eq_of_le hj hquot
  have outside (j : ℕ) (hj : j ∉ Ico L U) : atDigit C.B x j = atDigit C.B y j := by
    by_cases h : j < L
    · exact hlow j h
    · simp only [mem_Ico] at hj
      exact congrArg (fun n => n % C.B j) (quot j (by omega))
  have hue (j : ℕ) : C.color j (atDigit C.B x j) = C.color j (atDigit C.B y j) := by
    by_cases hj : j ∈ Ico L U
    · exact hcolor j hj
    · rw [outside j hj]
  constructor
  · apply Key.ext
    · rfl
    · exact mod_place_eq_of_digits fun j hj => hlow j (lt_of_lt_of_le hj hL)
    · exact quot _ hU
    · exact List.map_congr_left fun a _ => hue (C.lo i + a)
  · have hp (j : ℕ) : 0 < place C.B j := prod_pos fun k _ => hB k
    have hUi : U ≤ i := hU.trans hhi
    -- Both boundaries of the cell are place values at or above the shared cut.
    have hcell : x ∈ C.cell i ↔ y ∈ C.cell i := by
      simp only [Configuration.cell, mem_Ico, ← Nat.one_le_div_iff (hp i),
        ← Nat.div_eq_zero_iff_lt (hp (i + 1)), quot i hUi, quot (i + 1) (hUi.trans (Nat.le_succ i))]
    have mask (j : ℕ) : atDigit C.B x j ∈ C.S j ↔ atDigit C.B y j ∈ C.S j := by
      by_cases hj : j ∈ Ico L U
      · exact iff_of_true (hxMask j hj) (hyMask j hj)
      · rw [outside j hj]
    exact and_congr hcell (forall_congr' fun j => forall_congr' fun _ => mask j)

end Erdos66.Stream
