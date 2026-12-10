import Submission.FlagPolynomial
import Submission.FlagEscapeAdapter
import Submission.FlagComplexAllOrders

/-! # Uniform count bounds on free hosts for one guarded flag graph

Both conclusions are at the original host order. The parameter of the forbidden
ordinary graph and the directed-mass constant are fixed *before* the host is
chosen. Applying the bound to a spanning subgraph recomputes both counts there.
-/

namespace FlagEscape
open Filter SimpleGraph FlagGraph713

/-- Explicit parameter: `k = 2^D - 2` works for every fixed `D ≥ 10^9`.
The proof does not evaluate `2^D` or enumerate the forbidden graph. -/
theorem counts32_of_depth (D : ℕ) (hD : 1000000000 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (H (2^D - 2)).Free G → FlagTrim.Counts G 32 := by
  apply fin_counts_of_complex
  apply FlagComplex.eventually_counts_H _ Fin
  filter_upwards [FlagPolynomial.eventually_contained_of_large_depth.{0} D hD] with n hn
  exact hn (Fintype.card_fin n)

/-- The constant is explicitly `32` per directed mass, simultaneously for both
moments. The exceptional initial interval of orders is uniform in the host. -/
theorem counts32 : ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), (H k).Free G → FlagTrim.Counts G 32 := by
  obtain ⟨k, h⟩ := FlagPolynomial.exists_eventually_counts_fin
  exact ⟨k, fin_counts_of_complex h⟩

/-- Flag escape, in the trimming module's native count convention. -/
theorem Counts : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), (H k).Free G → FlagTrim.Counts G C := by
  obtain ⟨k, h⟩ := counts32
  exact ⟨k, 32, by norm_num, h⟩

/-- The hereditary version used before degree and partner-list trimming. -/
theorem hereditary_counts32 : ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), (H k).Free G → ∀ B ≤ G, FlagTrim.Counts B 32 := by
  obtain ⟨k, h⟩ := counts32
  exact ⟨k, hereditary_of_counts k 32 h⟩

/-- If all host orders (including zero) are needed, absorb the exceptional
finite interval into the common constant. This version does not claim that
`32` suffices on that interval. -/
theorem counts_all_orders.{u} : ∃ (k : ℕ) (c : ℝ), 0 ≤ c ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), (H k).Free G → FlagTrim.Counts G c := by
  obtain ⟨k, he⟩ := FlagPolynomial.exists_eventually_contained.{u}
  obtain ⟨c, hc, h⟩ := FlagComplex.exists_counts_all_orders_of_embedding (H k) he
  exact ⟨k, c, hc, fun G hf => (counts_iff_trim G c).1 (h G hf)⟩

end FlagEscape
