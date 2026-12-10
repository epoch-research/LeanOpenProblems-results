import Submission.Interface

/-! # Arithmetic lemmas for branching program blocks -/

namespace E1

/-- Integer potentials on the two terminal states (n and n+1) and internal states.
The primary paths give a distinct 2-adic valuation to every non-root interior value. -/
structure System {H : ℕ} (G : Graph H) where
  D : ℕ
  pos : 0 < D
  gain : 8 * D ≤ 7 * 2^(G.n+1)
  c : ℕ → ℤ
  root_ne : c 0 ≠ 0
  reject : c G.n = -c 0
  accept : c (G.n+1) = 0
  size : ∀ i ≤ G.n + 1, |c i| ≤ (D : ℤ)
  defect : ∀ i < G.n, 2*c i - c (i+1) - c (G.alt i) = if i = 0 then (D : ℤ) else 0
  root_dvd : ∀ i < G.n, (2 : ℤ)^i ∣ c 0
  level : ∀ i < G.n, 0 < i → ∃ z : ℤ, Odd z ∧ c i = (2 : ℤ)^(i-1)*z

end E1
