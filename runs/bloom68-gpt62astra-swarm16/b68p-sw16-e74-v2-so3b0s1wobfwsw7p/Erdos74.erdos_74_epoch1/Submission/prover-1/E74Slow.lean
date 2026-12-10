import FormalConjecturesUtil

/-! # Slowly diverging functions with prescribed thresholds -/

open Filter

namespace Erdos74

/-- A divergent function bounded above by prescribed levels on an arbitrary sequence of
finite initial intervals. No monotonicity or growth hypotheses on the intervals are needed. -/
theorem exists_slowly_diverging (N : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ N i → f n ≤ i := by
  classical
  have hex (n : ℕ) : ∃ i, n ≤ i + N i := ⟨n, Nat.le_add_right _ _⟩
  let f (n : ℕ) := Nat.find (hex n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro b
    refine ⟨(Finset.range b).sup (fun i => i + N i) + 1, ?_⟩
    intro n hn
    by_contra! h
    have hmem : f n ∈ Finset.range b := Finset.mem_range.mpr h
    have hs := Finset.le_sup (f := fun i => i + N i) hmem
    have hle : n ≤ f n + N (f n) := Nat.find_spec (hex n)
    omega
  · intro i n hn
    exact Nat.find_min' (hex n) (le_trans hn (Nat.le_add_left _ _))

end Erdos74
