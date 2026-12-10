import FormalConjecturesUtil
/-! ## A slow unbounded counterexample function from a sequence of size bounds -/
namespace E74
theorem exists_slow_seq (B : ℕ → ℕ) : ∃ f : ℕ → ℕ,
    Filter.Tendsto f Filter.atTop Filter.atTop ∧ ∀ k n, n ≤ B k → f n ≤ k := by
  let b (k : ℕ) := k + B k
  have h (n : ℕ) : ∃ k, n ≤ b k := ⟨n, Nat.le_add_right ..⟩
  let f (n : ℕ) := Nat.find (h n)
  refine ⟨f, Filter.tendsto_atTop_atTop.2 ?_, ?_⟩
  · intro k
    refine ⟨(Finset.range k).sup b + 1, ?_⟩
    intro n hn
    by_contra! hlt
    have h₁ : n ≤ b (f n) := Nat.find_spec (h n)
    have h₂ : b (f n) ≤ (Finset.range k).sup b :=
      Finset.le_sup (Finset.mem_range.2 hlt)
    omega
  · intro k n hn
    exact Nat.find_min' (h n) (hn.trans <| Nat.le_add_left ..)
end E74
