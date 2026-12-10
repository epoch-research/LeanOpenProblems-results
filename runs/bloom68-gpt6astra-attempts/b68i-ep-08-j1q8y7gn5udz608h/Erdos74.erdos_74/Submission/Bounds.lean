import Submission.Radius

/-!
# Numerical bounds and a divergent counterexample function

`witnessBound` absorbs the bounded-radius witness size at every positive index.
`counterFunction n` is the least `k` such that `n ≤ witnessBound (k + 1)`.
It tends to infinity, but is strictly below `k` on sizes at most `witnessBound k`
when `k` is positive.
-/

namespace Erdos74Finite

/-- A generous recursive bound for finite cut witnesses. -/
def witnessBound : ℕ → ℕ
  | 0 => 2
  | k + 1 => witnessBound k +
      radiusBound (2 * (k + 1)) (witnessBound k + 4 * (k + 1)) (k + 1) + 1

@[simp] theorem witnessBound_zero : witnessBound 0 = 2 := rfl

theorem witnessBound_succ (k : ℕ) :
    witnessBound (k + 1) = witnessBound k +
      radiusBound (2 * (k + 1)) (witnessBound k + 4 * (k + 1)) (k + 1) + 1 := rfl

theorem witnessBound_strictMono : StrictMono witnessBound := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [witnessBound_succ]
  omega

theorem witnessBound_mono : Monotone witnessBound :=
  witnessBound_strictMono.monotone

theorem witnessBound_two_le (k : ℕ) : 2 ≤ witnessBound k := by
  simpa only [witnessBound_zero] using witnessBound_mono (Nat.zero_le k)

theorem le_witnessBound (k : ℕ) : k ≤ witnessBound k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (witnessBound_strictMono (Nat.lt_succ_self k)))

/-- The recursive bound absorbs precisely the radius bound needed at level `k`. -/
theorem radiusBound_le_witnessBound {k : ℕ} (hk : 1 ≤ k) :
    radiusBound (2 * k) (witnessBound (k - 1) + 4 * k) k ≤ witnessBound k := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [witnessBound_succ]
    omega

/-- The least-index definition is total; choosing the index `n` suffices. -/
theorem exists_le_witnessBound (n : ℕ) : ∃ k, n ≤ witnessBound (k + 1) :=
  ⟨n, (Nat.le_succ n).trans (le_witnessBound (n + 1))⟩

/-- The least index `k` whose next witness bound reaches the size `n`. -/
def counterFunction (n : ℕ) : ℕ := Nat.find (exists_le_witnessBound n)

theorem counterFunction_spec (n : ℕ) :
    n ≤ witnessBound (counterFunction n + 1) :=
  Nat.find_spec (exists_le_witnessBound n)

theorem counterFunction_le {n k : ℕ} (hn : n ≤ witnessBound (k + 1)) :
    counterFunction n ≤ k :=
  Nat.find_min' (exists_le_witnessBound n) hn

/-- Sizes below the level-`k` bound receive a cut budget strictly smaller than `k`. -/
theorem counterFunction_lt {n k : ℕ} (hk : 1 ≤ k) (hn : n ≤ witnessBound k) :
    counterFunction n < k := by
  have hn' : n ≤ witnessBound (k - 1 + 1) := by
    simpa only [Nat.sub_add_cancel hk] using hn
  have hf := counterFunction_le hn'
  omega

theorem counterFunction_mono : Monotone counterFunction := by
  intro m n hmn
  exact counterFunction_le (hmn.trans (counterFunction_spec n))

/-- Although it grows very slowly, the counterexample function tends to infinity. -/
theorem counterFunction_tendsto :
    Filter.Tendsto counterFunction Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro k
  refine ⟨witnessBound k + 1, ?_⟩
  intro n hn
  by_contra! h
  have hbound := (counterFunction_spec n).trans
    (witnessBound_mono (Nat.succ_le_of_lt h))
  omega

end Erdos74Finite
