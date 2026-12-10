import Submission.EGCore
import Submission.EGCost
import Submission.EGBridgeDecomp
import Submission.EGBridgeLocal
import Submission.EGOracles

/-!
# Graph adapter for the Erdős–Gallai specification

`admits_iff_exists_decomposition` gives the literal graph statement;
`admits_iff_specDecomp` gives the version with a predicate definitionally equal
to the one in the entry module. The restriction and rescaling below allow a
uniform theorem on finite graphs to discharge the edge-language `DenseBound`.
None of these results assume that the conjectured linear bound holds.
-/

namespace Erdos184.EG

open SimpleGraph
universe u

open scoped Classical in
/-- Apply a graph theorem on each support subtype, using `W = T^101`.
Only the support is required to be finite. -/
theorem denseBound_of_subtype_cost (V : Type u) {C W₀ : ℕ}
    (hd : ∀ W ≥ W₀, ∀ (S : Finset V) (G : SimpleGraph S), S.card ≤ W ^ 100 →
      GraphExpands G (W ^ 95) → cost G.edgeFinset ≤ C * S.card) :
    DenseBound V C (max 2 W₀) := by
  intro T hT S E hl hs hsize hstrong
  have ht : 2 ≤ T := (le_max_left ..).trans hT
  have hW : W₀ ≤ T ^ 101 := ((le_max_right ..).trans hT).trans (Nat.le_pow (by decide))
  have hn : S.card ≤ (T ^ 101) ^ 100 := calc
    S.card ≤ 2 * T ^ 10020 := hsize
    _ ≤ T ^ 80 * T ^ 10020 := Nat.mul_le_mul_right _ (ht.trans (Nat.le_pow (by decide)))
    _ = (T ^ 101) ^ 100 := by rw [← pow_add, ← pow_mul]
  have he : GraphExpands (localGraph S E hl) ((T ^ 101) ^ 95) := by
    rw [← pow_mul, show 101 * 95 = 9595 by decide]
    apply (strong_iff_graphExpands_localGraph hl _).mp
    exact hstrong
  exact (cost_localGraph hl hs).ge.trans (hd _ hW S _ hn he)

/-- The graph input can also be supplied directly as a specification witness on each subtype. -/
theorem denseBound_of_subtype_specDecomp (V : Type u) {C W₀ : ℕ}
    (hd : ∀ W ≥ W₀, ∀ (S : Finset V) (G : SimpleGraph S), S.card ≤ W ^ 100 →
      GraphExpands G (W ^ 95) → SpecDecomp G (C * S.card)) :
    DenseBound V C (max 2 W₀) := by
  classical
  apply denseBound_of_subtype_cost V
  intro W hW S G hn he
  exact (cost_le_iff_specDecomp G _).mpr (hd W hW S G hn he)

open scoped Classical in
/-- Uniform graph-cost version. The `GraphExpands` hypothesis has the same body as
`EGRoute.Expands`, so the latter can be used without importing routing into this module. -/
theorem denseBound_of_uniform_cost (V : Type u) {C W₀ : ℕ}
    (hd : ∀ W ≥ W₀, ∀ {U : Type u} [Fintype U] (G : SimpleGraph U), Fintype.card U ≤ W ^ 100 →
      GraphExpands G (W ^ 95) → cost G.edgeFinset ≤ C * Fintype.card U) :
    DenseBound V C (max 2 W₀) := by
  apply denseBound_of_subtype_cost V
  intro W hW S G hn he
  have hc := hd W hW G (by simpa only [Fintype.card_coe] using hn) he
  simpa only [Fintype.card_coe] using hc

open scoped Classical in
/-- Uniform specification-decomposition version: a graph-family witness suffices for `DenseBound`. -/
theorem denseBound_of_uniform_specDecomp (V : Type u) {C W₀ : ℕ}
    (hd : ∀ W ≥ W₀, ∀ {U : Type u} [Fintype U] (G : SimpleGraph U), Fintype.card U ≤ W ^ 100 →
      GraphExpands G (W ^ 95) → SpecDecomp G (C * Fintype.card U)) :
    DenseBound V C (max 2 W₀) := by
  apply denseBound_of_uniform_cost V
  intro W hW U _ G hn he
  exact (cost_le_iff_specDecomp G _).mpr (hd W hW G hn he)

open Filter Asymptotics in
open scoped Classical in
/-- The last step of the original specification, conditional only on the uniform natural-number
cost estimate: take `f n = C*n`, and realize the admissible budget as a graph decomposition. -/
theorem spec_of_uniform_linear_cost {C : ℕ}
    (h : ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U),
      cost G.edgeFinset ≤ C * Fintype.card U) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U),
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, GraphPiece H.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card U) := by
  refine ⟨fun n ↦ (C : ℝ) * n, (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).const_mul_left _, ?_⟩
  intro U _ _ G
  obtain ⟨D, hD, hd, hk⟩ := (admits_iff_specDecomp G _).mp (admits_iff_cost_le.mpr (h G))
  refine ⟨D, hD, hd, ?_⟩
  change (D.card : ℝ) ≤ (C : ℝ) * (Fintype.card U : ℝ)
  exact_mod_cast hk

end Erdos184.EG
