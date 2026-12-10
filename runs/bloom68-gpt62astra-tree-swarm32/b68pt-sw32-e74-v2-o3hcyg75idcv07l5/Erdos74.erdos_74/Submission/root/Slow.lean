import Submission.Core

/-!
# Inverting the finite witness bounds

Whatever the size cutoffs `b k` are, we can choose a divergent budget that is at
most `k` on every size up to `b k`.
-/

open Filter

namespace E74

theorem exists_slow (b : ℕ → ℕ) : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ n k, n ≤ b k → f n ≤ k := by
  classical
  let B (k : ℕ) := max k (b k)
  have ex (n : ℕ) : ∃ k, n ≤ B k := ⟨n, le_max_left ..⟩
  refine ⟨fun n => Nat.find (ex n), tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro k
    refine ⟨(Finset.range k).sup B + 1, ?_⟩
    intro n hn
    by_contra! h
    have hb := Finset.le_sup (f := B) (Finset.mem_range.mpr h)
    have hs := Nat.find_spec (ex n)
    omega
  · intro n k hn
    exact Nat.find_min' (ex n) (hn.trans (le_max_right ..))

end E74
