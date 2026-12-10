import FormalConjecturesUtil

/-! # A diverging budget below prescribed finite thresholds -/

open Filter
namespace Erdos74

theorem slow_budget (B : ℕ → ℕ) (d : ℕ) (hd : 0 < d) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ r n, n ≤ B r → f n ≤ r / d := by
  classical
  have ex (n : ℕ) : ∃ k : ℕ, n ≤ k + B k := ⟨n, Nat.le_add_right ..⟩
  let q (n : ℕ) := Nat.find (ex n)
  have hq (n) : n ≤ q n + B (q n) := Nat.find_spec (ex n)
  refine ⟨fun n => q n / d, ?_, ?_⟩
  · rw [tendsto_atTop]
    intro b
    let T := (Finset.range (b * d)).sup (fun k => k + B k)
    filter_upwards [eventually_ge_atTop (T + 1)] with n hn
    apply (Nat.le_div_iff_mul_le hd).2
    by_contra! hsmall
    have hmem : q n ∈ Finset.range (b * d) := Finset.mem_range.2 hsmall
    have hle : q n + B (q n) ≤ T := Finset.le_sup (f := fun k => k + B k) hmem
    have := hq n
    omega
  · intro r n hn
    have h : q n ≤ r := Nat.find_min' (ex n) (show n ≤ r + B r by omega)
    exact Nat.div_le_div_right h

end Erdos74
