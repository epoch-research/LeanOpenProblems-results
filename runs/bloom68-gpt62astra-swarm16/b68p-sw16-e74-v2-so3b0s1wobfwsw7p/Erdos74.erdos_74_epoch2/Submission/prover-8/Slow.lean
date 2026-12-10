import FormalConjecturesUtil

namespace E74
open Filter

/-- Pick a divergent profile which is at most `k` on *every* finite test for the
budget `k`, simultaneously for all budgets. -/
theorem exists_slow (B : ℕ → ℕ) : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ k n : ℕ, n ≤ B k → f n ≤ k := by
  classical
  have ex (n : ℕ) : ∃ k : ℕ, n ≤ B k + k := ⟨n, Nat.le_add_left n (B n)⟩
  let f (n : ℕ) := Nat.find (ex n)
  refine ⟨f, tendsto_atTop.2 ?_, fun k n hn ↦ Nat.find_min' (ex n) (by omega : n ≤ B k + k)⟩
  intro b
  let M := (Finset.range b).sup (fun i ↦ B i + i)
  filter_upwards [eventually_ge_atTop (M + 1)] with n hn
  by_contra! h
  have hs : n ≤ B (f n) + f n := Nat.find_spec (ex n)
  have hm : B (f n) + f n ≤ M := Finset.le_sup (f := fun i ↦ B i + i) (Finset.mem_range.mpr h)
  omega
end E74
