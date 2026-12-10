import Submission.Basic

/-! # Cutting wide rows into nonempty subrows

Each row costs at most one partially filled chunk in addition to its full
chunks. The estimates are stated without rounded division, for later summing.
-/

namespace EG.Batches

variable {α : Type*}

private theorem chunk_row (k : ℕ) (hk : 0 < k) (r : List α) :
    ∃ cs : List (List α), cs.flatten = r ∧
      (∀ c ∈ cs, c ≠ [] ∧ c.length ≤ k ∧ c.Sublist r) ∧ cs.length * k ≤ r.length + k := by
  by_cases he : r = []
  · subst r; exact ⟨[], by simp, by simp, by simp⟩
  by_cases hs : r.length ≤ k
  · refine ⟨[r], by simp, ?_, by simp⟩
    simpa using And.intro he (And.intro hs (List.Sublist.refl r))
  obtain ⟨cs, hc, hrows, hlen⟩ := chunk_row k hk (r.drop k)
  have ht : (r.take k).length = k := by simp [Nat.min_eq_left (by omega : k ≤ r.length)]
  refine ⟨r.take k :: cs, by rw [List.flatten_cons, hc, List.take_append_drop], ?_, ?_⟩
  · intro c hm
    rcases List.mem_cons.mp hm with rfl | hh
    · exact ⟨fun h => by rw [h, List.length_nil] at ht; omega, ht.le, List.take_sublist ..⟩
    · obtain ⟨hne, hle, hsub⟩ := hrows c hh
      exact ⟨hne, hle, hsub.trans (List.drop_sublist ..)⟩
  · simp only [List.length_cons, Nat.add_mul, Nat.one_mul, List.length_drop] at *
    omega
termination_by r.length
decreasing_by simp; omega

/-- Cut every row into sublists of size at most `k`. This preserves even the
*order* of the flattened list. The count allows one rounding loss per input row. -/
theorem chunk_rows (k : ℕ) (hk : 0 < k) (rs : List (List α)) :
    ∃ cs : List (List α), cs.flatten = rs.flatten ∧
      (∀ c ∈ cs, c ≠ [] ∧ c.length ≤ k ∧ ∃ r ∈ rs, c.Sublist r) ∧
      cs.length * k ≤ rs.flatten.length + rs.length * k := by
  induction rs with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons r rs ih =>
    obtain ⟨xs, hx, hrows, hxc⟩ := chunk_row k hk r
    obtain ⟨ys, hy, hrest, hyc⟩ := ih
    refine ⟨xs ++ ys, by rw [List.flatten_append, hx, hy, List.flatten_cons], ?_, ?_⟩
    · intro c hm
      rcases List.mem_append.mp hm with hh | hh
      · obtain ⟨hne, hle, hsub⟩ := hrows c hh
        exact ⟨hne, hle, r, .head _, hsub⟩
      · obtain ⟨hne, hle, s, hs, hsub⟩ := hrest c hh
        exact ⟨hne, hle, s, .tail _ hs, hsub⟩
    · simp only [List.length_append, List.length_cons, List.flatten_cons, Nat.add_mul, Nat.one_mul]
      omega

end EG.Batches
