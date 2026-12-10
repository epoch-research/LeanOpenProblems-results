import Submission.Lower.Grid
import Submission.Lower.Safe
import Submission.Lower.Scale

/-! # Lower bound for powers of a rooted graph

Fix a template with `a` nonroots and `b = s + a` distinct edges;
assume every edge has at least one nonroot endpoint. For every sufficiently
large number `L` of copies glued on the roots and disjoint elsewhere, its
extremal number is `Ω(n^(2-a/b))`.
-/
namespace RootPow571

/-- Bukh–Conlon type lower bound for a single disjoint rooted power. -/
theorem power_lower_bound {r a s : ℕ} (ha : 0 < a) (l u : Fin (s+a) → Old r a)
    (hv : Valid l u) : ∃ L₀, ∀ L ≥ L₀, Lower l u L := by
  obtain ⟨L₀, N, h⟩ := exists_safe gridPrinciple ha l u hv
  exact ⟨L₀, fun L hL => lower_of_safe ha l u (h L hL)⟩

end RootPow571
