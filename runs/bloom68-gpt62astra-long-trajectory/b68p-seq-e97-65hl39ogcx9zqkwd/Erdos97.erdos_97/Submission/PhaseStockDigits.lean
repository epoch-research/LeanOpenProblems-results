import Submission.PhaseStockState

/-! Leading digits of an occurrence. The leading register of one flagged difference
is the single digit of the endpoint *opposite* the owner. -/

namespace Erdos97.Counter.PhaseStock

private theorem digit_le_one (l : Label) (j : I) : digit l j ≤ 1 := by
  cases l <;> simp only [digit] <;> split <;> decide

private theorem sum_digit (l : Label) : ∑ j, digit l j * z j = S l := by
  cases l with
  | inl i => simp [digit, S, ite_mul]
  | inr e =>
    have h (j : I) : digit (.inr e) j = digit (.inl (lo e)) j + digit (.inl (hi e)) j := by
      have hn : lo e ≠ hi e := ne_of_lt e.property
      by_cases hj : j = lo e
      · simp [digit, hj, hn]
      · simp [digit, hj]
    simp_rw [h, add_mul]
    rw [Finset.sum_add_distrib]
    simp [digit, S, ite_mul]

private def mark (e : Edge) : Slot → I → ℕ
  | some (t, true), j => digit (.inl (endpoint e (!t))) j
  | _, _ => 0

private def lead (e : Edge) : Slot → ℕ
  | some (t, true) => z (endpoint e (!t))
  | _ => 0

private theorem mark_le_one (e : Edge) (v : Slot) (j : I) : mark e v j ≤ 1 := by
  rcases v with _ | ⟨t, b⟩
  · exact Nat.zero_le _
  · cases b
    · exact Nat.zero_le _
    · exact digit_le_one (.inl (endpoint e (!t))) j

private theorem sum_mark (e : Edge) (v : Slot) : ∑ j, mark e v j * z j = lead e v := by
  rcases v with _ | ⟨t, b⟩
  · simp [mark, lead]
  · cases b
    · simp [mark, lead]
    · exact sum_digit (.inl (endpoint e (!t)))

/-- Active-label digit plus twice the number of flagged edges pointing to `j`. -/
private def coeff (l : Label) (a : Board) (j : I) : ℕ :=
  digit l j + 2 * ∑ e, mark e (a e) j

private theorem coeff_spec (l : Label) (a : Board) (j : I) :
    coeff l a j ≤ 57 ∧ coeff l a j % 2 = digit l j := by
  have h : ∑ e, mark e (a e) j ≤ 28 := calc
    _ ≤ ∑ _e : Edge, 1 := Finset.sum_le_sum fun e _ => mark_le_one e (a e) j
    _ = 28 := by simp [card_edge]
  have hd := digit_le_one l j
  unfold coeff
  omega

private theorem sum_coeff (l : Label) (a : Board) :
    ∑ j, coeff l a j * z j = S l + 2 * ∑ e, lead e (a e) := by
  calc
    _ = ∑ j, digit l j * z j + 2 * (∑ j, ∑ e, mark e (a e) j * z j) := by
      simp only [coeff, add_mul, mul_assoc, Finset.sum_mul, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by
      rw [sum_digit, Finset.sum_comm (f := fun j e => mark e (a e) j * z j)]
      simp_rw [sum_mark]

private theorem err_pos : 0 < err := by unfold err; positivity

/-- An edge term sees at most the errors of two seed angles. -/
private theorem tilt_error (s : Seed) (e : Edge) (v : Slot) :
    |tilt s e v / u - (lead e v : ℝ)| ≤ 2 * err := by
  have herr : 0 ≤ 2 * err := by linarith only [err_pos]
  rcases v with _ | ⟨t, b⟩
  · simpa [tilt, lead] using herr
  · cases b
    · simpa [tilt, lead] using herr
    · have hS : (z (endpoint e (!t)) : ℝ) = S (.inr e) - (S (.inl (endpoint e t)) : ℝ) := by
        cases t <;> simp [endpoint, S]
      calc
        _ = |(s.ang (.inr e) / u - S (.inr e)) -
            (s.ang (.inl (endpoint e t)) / u - S (.inl (endpoint e t)))| := by
          simp only [tilt, lead, hS, sub_div]
          congr 1
          ring
        _ ≤ |s.ang (.inr e) / u - S (.inr e)| +
            |s.ang (.inl (endpoint e t)) / u - S (.inl (endpoint e t))| := abs_sub _ _
        _ ≤ _ := by linarith only [s.ang_est (.inr e), s.ang_est (.inl (endpoint e t))]

/-- All boards have digits, without using their degree constraints. -/
theorem occ_hasDigits (s : Seed) (l : Label) (a : Board) : HasDigits (occ s l a) := by
  refine ⟨coeff l a, coeff_spec l a, ?_⟩
  let dev (e : Edge) := tilt s e (a e) / u - (lead e (a e) : ℝ)
  have hsum : |∑ e, dev e| ≤ 28 * (2 * err) := calc
    _ ≤ ∑ e, |dev e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : Edge, 2 * err := Finset.sum_le_sum fun e _ => tilt_error s e (a e)
    _ = _ := by simp [card_edge]
  have hdiff : (occ s l a).2 / u - (↑(∑ j, coeff l a j * z j) : ℝ) =
      (s.ang l / u - S l) + 2 * ∑ e, dev e := by
    rw [sum_coeff]
    simp only [occ, dev, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
      Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  rw [hdiff]
  calc
    _ ≤ |s.ang l / u - S l| + |2 * ∑ e, dev e| := abs_add_le _ _
    _ < _ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [s.ang_est l, hsum, err_pos]

end Erdos97.Counter.PhaseStock
