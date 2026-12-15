import Submission.Rotor.Heights

/-!
# Deterministic contraction of the rational height scan

The linear profile between the two virtual boundaries is harmonic. Errors
relative to it are averaged with zero boundary errors. Each excursion first
improves the bottom register and then propagates that improvement upwards.
-/

namespace ErdosRotor
namespace Heights

private def reference {s : ℕ} (i : Level s) : ℚ :=
  ((i.val : ℚ) + 1) / (2 * (s : ℚ) + 2)

private lemma below_reference {s : ℕ} (i : Level s) :
    below reference i = (i.val : ℚ) / (2 * (s : ℚ) + 2) := by
  by_cases hi : 0 < i.val
  · simp only [below, dif_pos hi, reference,
      Nat.cast_sub (Nat.succ_le_of_lt hi), Nat.cast_one, sub_add_cancel]
  · have hz : i.val = 0 := by omega
    simp [below, hz]

private lemma above_reference {s : ℕ} (i : Level s) :
    above reference i = ((i.val : ℚ) + 2) / (2 * (s : ℚ) + 2) := by
  by_cases hi : i.val + 1 < 2*s+1
  · simp [above, hi, reference]
    ring
  · have ht : i.val = 2*s := by have := i.isLt; omega
    simp [above, ht, show 2 * (s : ℚ) + 2 ≠ 0 by positivity]

private lemma reference_harmonic {s : ℕ} (i : Level s) :
    reference i = (1/2 : ℚ) * (below reference i + above reference i) := by
  rw [below_reference, above_reference, reference]
  ring

private lemma reference_bounds {s : ℕ} (i : Level s) :
    0 ≤ reference i ∧ reference i ≤ 1 := by
  unfold reference
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  have hi : (i.val : ℚ) ≤ 2 * (s : ℚ) := by
    exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  linarith

private lemma reference_mid (s : ℕ) : reference (mid s) = (1/2 : ℚ) := by
  change ((s : ℚ) + 1) / (2 * (s : ℚ) + 2) = 1/2
  apply (div_eq_iff (show 2 * (s : ℚ) + 2 ≠ 0 by positivity)).mpr
  ring

private def error {s : ℕ} (u : State s ℚ) (i : Level s) : ℚ := reference i - u i

/-- The virtual upper register has error zero (although its value is one). -/
private def upperError {s : ℕ} (e : State s ℚ) (i : Level s) : ℚ :=
  if hi : i.val+1 < 2*s+1 then e ⟨i.val+1, hi⟩ else 0

private lemma below_error {s : ℕ} (u : State s ℚ) (i : Level s) :
    below (error u) i = below reference i - below u i := by
  by_cases hi : 0 < i.val <;> simp [below, hi, error]

private lemma upperError_eq_sub {s : ℕ} (u : State s ℚ) (i : Level s) :
    upperError (error u) i = above reference i - above u i := by
  by_cases hi : i.val+1 < 2*s+1 <;> simp [upperError, above, hi, error]

private lemma error_update_here {s : ℕ} (u : State s ℚ) (i : Level s) :
    error (update (1/2 : ℚ) i u) i =
      (1/2 : ℚ) * (below (error u) i + upperError (error u) i) := by
  change reference i - update (1/2 : ℚ) i u i = _
  simp [update, below_error, upperError_eq_sub, reference_harmonic i]
  ring

private lemma error_update_other {s : ℕ} (u : State s ℚ) {i j : Level s} (h : j ≠ i) :
    error (update (1/2 : ℚ) i u) j = error u j := by
  simp [error, update, h]

private def ErrorBound {s : ℕ} (E : ℚ) (u : State s ℚ) : Prop :=
  ∀ i, 0 ≤ error u i ∧ error u i ≤ E

private lemma ErrorBound.nonneg {s : ℕ} {E : ℚ} {u : State s ℚ} (hu : ErrorBound E u) :
    0 ≤ E := (hu 0).1.trans (hu 0).2

private lemma below_error_bounds {s : ℕ} {E : ℚ} {u : State s ℚ}
    (hu : ErrorBound E u) (i : Level s) :
    0 ≤ below (error u) i ∧ below (error u) i ≤ E := by
  by_cases hi : 0 < i.val
  · simpa [below, hi] using hu ⟨i.val-1, by have := i.isLt; omega⟩
  · simp [below, hi, hu.nonneg]

private lemma upperError_bounds {s : ℕ} {E : ℚ} {u : State s ℚ}
    (hu : ErrorBound E u) (i : Level s) :
    0 ≤ upperError (error u) i ∧ upperError (error u) i ≤ E := by
  by_cases hi : i.val+1 < 2*s+1
  · simpa [upperError, hi] using hu ⟨i.val+1, hi⟩
  · simp [upperError, hi, hu.nonneg]

private lemma update_error_bound {s : ℕ} {E : ℚ} {u : State s ℚ}
    (hu : ErrorBound E u) (i : Level s) : ErrorBound E (update (1/2 : ℚ) i u) := by
  intro j
  by_cases h : j = i
  · subst j
    rw [error_update_here]
    have hl := below_error_bounds hu i
    have hr := upperError_bounds hu i
    exact ⟨by linarith only [hl.1, hr.1], by linarith only [hl.2, hr.2]⟩
  · rw [error_update_other u h]
    exact hu j

private lemma scan_error_bound {s : ℕ} {E : ℚ} {u : State s ℚ}
    (w : List (Level s)) (hu : ErrorBound E u) : ErrorBound E (scan (1/2 : ℚ) w u) := by
  induction w generalizing u with
  | nil => exact hu
  | cons i w ih => exact ih (update_error_bound hu i)

/-- After reaching level `k - 1` from the bottom, the improvement is `2⁻ᵏ * E`. -/
private def cap (E : ℚ) (k : ℕ) : ℚ := (1 - (1/2 : ℚ)^k) * E

private lemma cap_mono {E : ℚ} (hE : 0 ≤ E) {k l : ℕ} (hkl : k ≤ l) :
    cap E k ≤ cap E l := by
  apply mul_le_mul_of_nonneg_right _ hE
  apply sub_le_sub_left
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkl

private lemma error_update_improve {s : ℕ} {E : ℚ} {u : State s ℚ}
    (hu : ErrorBound E u) (i : Level s) (k : ℕ) (hl : below (error u) i ≤ cap E k) :
    error (update (1/2 : ℚ) i u) i ≤ cap E (k+1) := by
  rw [error_update_here]
  have hr := (upperError_bounds hu i).2
  calc
    _ ≤ (1/2 : ℚ) * (cap E k + E) := by linarith only [hl, hr]
    _ = cap E (k+1) := by rw [cap, cap, pow_succ]; ring

private lemma down_ends_at_zero {s : ℕ} (hs : 0 < s) :
    ∃ w, down s = w ++ [0] := by
  apply List.getLast?_eq_some_iff.mp
  rw [down, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
  congr 1
  apply Fin.ext
  simp
  omega

private lemma scan_down_bottom {s : ℕ} (hs : 0 < s) {E : ℚ} {u : State s ℚ}
    (hu : ErrorBound E u) : error (scan (1/2 : ℚ) (down s) u) 0 ≤ cap E 1 := by
  obtain ⟨w, hw⟩ := down_ends_at_zero hs
  rw [hw, scan_append]
  exact error_update_improve (scan_error_bound w hu) 0 0 (by simp [below, cap])

private lemma up_take_succ {s k : ℕ} (hk : k < 2*s) :
    (up s).take (k+1) = (up s).take k ++ [⟨k+1, by omega⟩] := by
  have hk' : k < (up s).length := by simpa [up] using hk
  rw [List.take_succ_eq_append_getElem hk']
  simp [up]

/-- An ascending prefix through level `k` has improved every level up to `k`. -/
private lemma scan_up_prefix {s k : ℕ} (hk : k ≤ 2*s) {E : ℚ} {u : State s ℚ}
    (hu : ErrorBound E u) (hzero : error u 0 ≤ cap E 1) :
    let v := scan (1/2 : ℚ) ((up s).take k) u
    ErrorBound E v ∧ ∀ i : Level s, i.val ≤ k → error v i ≤ cap E (i.val+1) := by
  dsimp only
  induction k with
  | zero =>
    refine ⟨hu, ?_⟩
    intro i hi
    have h : i = 0 := Fin.ext (by simpa using hi)
    subst i
    exact hzero
  | succ k ih =>
    have hk' : k < 2*s := by omega
    rw [up_take_succ hk', scan_append]
    let v := scan (1/2 : ℚ) ((up s).take k) u
    let i : Level s := ⟨k+1, by omega⟩
    change ErrorBound E (update (1/2 : ℚ) i v) ∧
      ∀ j : Level s, j.val ≤ k+1 → error (update (1/2 : ℚ) i v) j ≤ cap E (j.val+1)
    have hprev := ih (by omega)
    refine ⟨update_error_bound hprev.1 i, ?_⟩
    intro j hj
    by_cases hji : j = i
    · subst j
      apply error_update_improve hprev.1 i (k+1)
      simpa [below, i] using hprev.2 (⟨k, by omega⟩ : Level s) le_rfl
    · rw [error_update_other v hji]
      apply hprev.2
      have hne : j.val ≠ k+1 := fun h => hji (Fin.ext h)
      omega

private def contractionFactor (s : ℕ) : ℚ := 1 - (1/2 : ℚ)^(2*s+1)

private lemma excursion_contract {s : ℕ} (hs : 0 < s) {E : ℚ} {u : State s ℚ}
    (hu : ErrorBound E u) :
    ErrorBound (contractionFactor s * E) (scan (1/2 : ℚ) (excursion s) u) := by
  rw [excursion, scan_append]
  have h := scan_up_prefix (le_rfl : 2*s ≤ 2*s)
    (scan_error_bound (down s) hu) (scan_down_bottom hs hu)
  dsimp only at h
  rw [List.take_of_length_le (by simp [up])] at h
  intro i
  have hi : i.val ≤ 2*s := Nat.le_of_lt_succ i.isLt
  exact ⟨(h.1 i).1, (h.2 i hi).trans (cap_mono hu.nonneg (Nat.succ_le_succ hi))⟩

private lemma iterated_error_bound (s t : ℕ) (hs : 0 < s) :
    ErrorBound (contractionFactor s ^ t)
      ((scan (1/2 : ℚ) (excursion s))^[t] (update (1/2 : ℚ) (top s) (fun _ => 0))) := by
  induction t with
  | zero =>
    rw [pow_zero, Function.iterate_zero_apply]
    exact update_error_bound (fun i => by simpa [error] using reference_bounds i) (top s)
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    exact excursion_contract hs ih

private lemma root_error_bound (s t : ℕ) (hs : 0 < s) :
    0 ≤ (1/2 : ℚ) - rootValue (1/2 : ℚ) s t ∧
    (1/2 : ℚ) - rootValue (1/2 : ℚ) s t ≤ contractionFactor s ^ t := by
  rw [rootValue_iterate]
  simpa only [error, reference_mid] using
    scan_error_bound (tail s) (iterated_error_bound s t hs) (mid s)

/-- The root register never exceeds its harmonic reference value. -/
theorem rootValue_le_half (s t : ℕ) (hs : 0 < s) : rootValue (1/2 : ℚ) s t ≤ 1/2 :=
  sub_nonneg.mp (root_error_bound s t hs).1

/-- Sufficiently many excursions bring the root register to at least `1/4`. -/
theorem eventual_rootValue_ge_quarter (s : ℕ) (hs : 0 < s) :
    ∃ T : ℕ, ∀ t ≥ T, (1/4 : ℚ) ≤ rootValue (1/2 : ℚ) s t := by
  have hnonneg : 0 ≤ contractionFactor s :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hlt : contractionFactor s < 1 := sub_lt_self _ (by positivity)
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℚ) < 1/4) hlt
  refine ⟨T, fun t ht => ?_⟩
  have hpow := pow_le_pow_of_le_one hnonneg hlt.le ht
  have h := (root_error_bound s t hs).2.trans (hpow.trans hT.le)
  linarith only [h]

end Heights
end ErdosRotor
