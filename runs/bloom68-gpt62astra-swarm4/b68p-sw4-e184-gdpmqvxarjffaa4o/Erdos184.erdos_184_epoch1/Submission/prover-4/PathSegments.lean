import Submission.PathIF

/-! # Segments between successive cuts of a finite permutation -/

namespace EG184
universe u

open Equiv

/-- If two run positions coincide, cancelling the shorter offset either identifies the
starts or puts one cut strictly inside the other run. -/
private theorem segStart_eq_of_le {E : Type u} {f : Perm E} {cut : Finset E}
    {len : cut → ℕ} (hnocut : ∀ b j, 0 < j → j < len b → (f ^ j) (b : E) ∉ cut)
    {b c : cut} {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) (hj : j ≤ len c)
    (he : (f ^ i) (b : E) = (f ^ j) (c : E)) : b = c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add, Perm.mul_apply] at he
  have hk := (f ^ i).injective he
  cases k with
  | zero => exact Subtype.ext hk
  | succ k => exact False.elim (hnocut c (k + 1) (Nat.succ_pos _) (by omega) (hk ▸ b.property))

/-- A permutation for which every orbit hits `cut` splits into runs from each cut
(exclusive) to its first subsequent cut (inclusive). -/
theorem exists_segs {E : Type u} [Fintype E] (f : Equiv.Perm E) (cut : Finset E)
    (hhit : ∀ e : E, ∃ j : ℕ, (f ^ j) e ∈ cut) : Nonempty (Segs f cut) := by
  classical
  have hit (b : cut) : ∃ j : ℕ, 0 < j ∧ (f ^ j) (b : E) ∈ cut := by
    obtain ⟨j, hj⟩ := hhit (f b)
    exact ⟨j + 1, Nat.succ_pos _, by simpa only [pow_succ, Perm.mul_apply] using hj⟩
  let len (b : cut) : ℕ := Nat.find (hit b)
  have spec (b : cut) : 0 < len b ∧ (f ^ len b) (b : E) ∈ cut := Nat.find_spec (hit b)
  have nocut (b : cut) (j : ℕ) (hj : 0 < j) (hlt : j < len b) :
      (f ^ j) (b : E) ∉ cut := fun h => Nat.find_min (hit b) hlt ⟨hj, h⟩
  have uniqueStart {b c : cut} {i j : ℕ} (hi : 0 < i) (hil : i ≤ len b)
      (hj : 0 < j) (hjl : j ≤ len c) (he : (f ^ i) (b : E) = (f ^ j) (c : E)) : b = c := by
    rcases le_total i j with hij | hji
    · exact segStart_eq_of_le nocut hi hij hjl he
    · exact (segStart_eq_of_le nocut hj hji hil he.symm).symm
  let jump (b : cut) : cut := ⟨(f ^ len b) (b : E), (spec b).2⟩
  have inj : Function.Injective jump := by
    intro b c h
    exact uniqueStart (spec b).1 le_rfl (spec c).1 le_rfl (congrArg Subtype.val h)
  let nextCut : cut ≃ cut := Equiv.ofBijective jump inj.bijective_of_finite
  let Covered (e : E) : Prop := ∃ (b : cut) (j : ℕ), 0 < j ∧ j ≤ len b ∧ (f ^ j) (b : E) = e
  -- Every cut is the end of a run, and coverage passes to predecessors.
  have coveredCut (c : cut) : Covered c := by
    obtain ⟨b, rfl⟩ := nextCut.surjective c
    exact ⟨b, len b, (spec b).1, le_rfl, rfl⟩
  have back (e : E) : Covered (f e) → Covered e := by
    rintro ⟨b, _ | k, hp, hl, he⟩
    · omega
    · rw [pow_succ', Perm.mul_apply] at he
      have h := f.injective he
      cases k with
      | zero => exact h ▸ coveredCut b
      | succ k => exact ⟨b, k + 1, Nat.succ_pos _, by omega, h⟩
  have covered (e : E) : Covered e := by
    obtain ⟨j, hj⟩ := hhit e
    induction j generalizing e with
    | zero => exact coveredCut ⟨e, hj⟩
    | succ j ih =>
      apply back
      apply ih (f e)
      rwa [pow_succ, Perm.mul_apply] at hj
  refine ⟨{ len := len, nextCut := nextCut, pos := fun b => (spec b).1,
            finish := fun _ => rfl, nocut := nocut, cover := ?_ }⟩
  intro e
  obtain ⟨b, hb⟩ := covered e
  refine ⟨b, hb, ?_⟩
  rintro c ⟨j, hj, hjl, he⟩
  obtain ⟨i, hi, hil, he'⟩ := hb
  exact uniqueStart hj hjl hi hil (he.trans he'.symm)

end EG184
