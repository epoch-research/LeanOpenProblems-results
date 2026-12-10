import Submission.Lower.FiniteField
import Submission.Lower.Growth

/-!
# Balanced rooted bipartite lower bounds

Every admissible balanced rooted bipartite graph has a positive clean power
threshold for which the extremal number is eventually bounded below by a
positive constant times `n^(2-a/b)`. The same constant and order threshold work
for every larger power. The endpoint `a = b` is part of the theorem.

All inputs are the actual finite rooted graph, its bipartition, balancedness,
and admissibility. Generic finiteness, uniform geometric bounds, finite-field
point counting, and the all-orders growth estimate are proved dependencies,
not assumptions of the result.
-/

noncomputable section

namespace Submission.Lower

open Erdos571.Rooted SimpleGraph

/-- Admissibility supplies the exact no-isolated-vertices hypothesis needed
for safe padding. -/
theorem no_isolated_of_admissible (F : Graph) (h : F.Admissible) :
    ∀ v, ∃ u, F.toSimpleGraph.Adj v u := by
  let : Nontrivial F.Vertex := ⟨⟨Sum.inl (Classical.choice h.roots_nonempty),
    Sum.inr (Classical.choice h.nonroots_nonempty), by simp⟩⟩
  exact h.connected.preconnected.exists_adj_of_nontrivial

/-- The natural exponent in the finite-field edge count gives the desired
real exponent, without an epsilon loss. -/
theorem count_exponent_eq (F : Graph) (hb : 0 < F.b) (hab : F.a ≤ 2 * F.b) :
    ((2 * F.b - F.a : ℕ) : ℝ) / F.b = 2 - (F.a : ℝ) / F.b := by
  have hb0 : (F.b : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  rw [Nat.cast_sub hab, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

/-- The rational rooted density convention agrees with the count exponent. -/
theorem density_exponent_eq (F : Graph) :
    2 - (F.density : ℝ)⁻¹ = 2 - (F.a : ℝ) / F.b := by
  simp [Graph.density]

/-- **Uniform all-powers lower bound.** One positive constant and one order
threshold work for every clean power at or above a fixed positive threshold. -/
theorem rooted_power_lower_bound_all (F : Graph) (color : F.Bicoloring)
    (hbal : F.Balanced) (hadm : F.Admissible) :
    ∃ t : ℕ, 0 < t ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ s : ℕ, t ≤ s → ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) ^ (2 - (F.a : ℝ) / F.b) ≤
          (extremalNumber n (F.power s).toSimpleGraph : ℝ) := by
  classical
  obtain ⟨t, ht, k₀, _, hgraphs⟩ := FiniteField.exists_geometric_graphs F color hbal hadm
  have ha := F.a_pos hadm.nonroots_nonempty
  have hab := F.nonroots_le_edges hadm.connected hadm.roots_nonempty
  have hb : 0 < F.b := lt_of_lt_of_le ha hab
  refine ⟨t, ht, Growth.lowerConstant F.b (2 * F.b - F.a),
    Growth.lowerConstant_pos _ _, Growth.order F.b k₀, ?_⟩
  intro s hs
  have hspos : 0 < s := lt_of_lt_of_le ht hs
  have hno := no_isolated_of_admissible (F.power s) (F.power_admissible s hadm hspos)
  have hgeo : ∀ k : ℕ, k₀ ≤ k → ∀ n : ℕ, Growth.order F.b k ≤ n →
      ((2 ^ k : ℕ) : ℝ) ^ (2 * F.b - F.a) / 2 ≤
        (extremalNumber n (F.power s).toSimpleGraph : ℝ) := by
    intro k hk n hn
    obtain ⟨G, _, hfree, he⟩ := hgraphs k hk
    have hpad := Growth.card_edges_le_extremal_of_le hno (hfree s hs)
      (show Fintype.card (Fin (2 * (2 ^ k) ^ F.b)) ≤ n by simpa [Growth.order] using hn)
    exact he.trans (by exact_mod_cast hpad)
  intro n hn
  have h := Growth.lower_bound_from_geometric hb
    (fun n => (extremalNumber n (F.power s).toSimpleGraph : ℝ)) hgeo n hn
  simpa only [count_exponent_eq F hb (by omega)] using h

/-- The requested existential-power formulation. -/
theorem rooted_power_lower_bound (F : Graph) (color : F.Bicoloring)
    (hbal : F.Balanced) (hadm : F.Admissible) :
    ∃ t : ℕ, 0 < t ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) ^ (2 - (F.a : ℝ) / F.b) ≤
          (extremalNumber n (F.power t).toSimpleGraph : ℝ) := by
  obtain ⟨t, ht, c, hc, N, h⟩ := rooted_power_lower_bound_all F color hbal hadm
  exact ⟨t, ht, c, hc, N, h t le_rfl⟩

/-- Density-form integration API, uniform in all sufficiently large powers. -/
theorem rooted_power_lower_bound_density_all (F : Graph) (color : F.Bicoloring)
    (hbal : F.Balanced) (hadm : F.Admissible) :
    ∃ t : ℕ, 0 < t ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ s : ℕ, t ≤ s → ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) ^ (2 - (F.density : ℝ)⁻¹) ≤
          (extremalNumber n (F.power s).toSimpleGraph : ℝ) := by
  simpa only [density_exponent_eq] using rooted_power_lower_bound_all F color hbal hadm

/-- Density-form version with one positive clean power. -/
theorem rooted_power_lower_bound_density (F : Graph) (color : F.Bicoloring)
    (hbal : F.Balanced) (hadm : F.Admissible) :
    ∃ t : ℕ, 0 < t ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) ^ (2 - (F.density : ℝ)⁻¹) ≤
          (extremalNumber n (F.power t).toSimpleGraph : ℝ) := by
  simpa only [density_exponent_eq] using rooted_power_lower_bound F color hbal hadm

end Submission.Lower
