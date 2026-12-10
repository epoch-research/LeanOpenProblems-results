import Submission.EdgeSamplingLower
import Submission.EdgeSamplingSparse

/-! # Edge reservoirs with hereditary linear decomposition cost

Sample a single label on each edge. The lower-tail tests and the hereditary
sparsity test have separate failure budgets on this same probability space.
The sparse-cost constant is chosen before the scale, graph, and certificates.
-/

namespace EG184.Local

open MeasureTheory SparseCost EdgeSampling

/-- Positive probability for *both* properties of the same edge labeling. -/
theorem EdgeSampling.prob_rich_sparse_ge {t : ℕ} [NeZero t] {A S : Finset ℕ} {E : Edges}
    {C : Classes t A S E} {D : Stocks t A S E C} {col : ℕ → Hue} (ht : 1000 ≤ t)
    (hhi : A.card ≤ 2*t^1000) (hl : Loopless E) (hc : ColorsOK C D col) :
    3/5 ≤ (law t E).real {ω | Rich D col ω ∧
      PowerSparse (1/2000) 10000 A (Finset.univ.biUnion (part ω))} := by
  let B := {ω : Draw t E | ¬Rich D col ω}
  let V := {ω : Draw t E | ¬PowerSparse (1/2000) 10000 A (Finset.univ.biUnion (part ω))}
  have hB : (law t E).real B ≤ 1/5 := prob_not_rich ht hhi hl hc
  have hV : (law t E).real V ≤ 1/5 := prob_not_sparse (by omega) A hhi E
  have hcompl : (B ∪ V)ᶜ = {ω | Rich D col ω ∧
      PowerSparse (1/2000) 10000 A (Finset.univ.biUnion (part ω))} := by ext; simp [B, V]
  have hu := measureReal_union_le (μ := law t E) (B ∪ V) (B ∪ V)ᶜ
  rw [Set.union_compl_self, probReal_univ, hcompl] at hu
  linarith only [hu, measureReal_union_le (μ := law t E) B V, hB, hV]

/-- Reservoir form retaining the power-sparsity certificate. Only the upper
size bound and looplessness are needed at this stage. -/
theorem exists_sparse_reservoir {t : ℕ} {A S : Finset ℕ} {E : Edges} {C : Classes t A S E}
    {D : Stocks t A S E C} {col : ℕ → Hue} (ht : 1000 ≤ t) (hhi : A.card ≤ 2*t^1000)
    (hl : Loopless E) (hc : ColorsOK C D col) :
    ∃ R : Reservoir C D col, PowerSparse (1/2000) 10000 A (Finset.univ.biUnion R.R) := by
  let _ : NeZero t := ⟨by omega⟩
  have hg := EdgeSampling.prob_rich_sparse_ge ht hhi hl hc
  obtain ⟨ω, hr, hs⟩ := nonempty_of_measureReal_ne_zero
    ((lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/5) hg).ne')
  exact ⟨{
    R := part ω
    sub := fun _ => select_sub ω _
    disj := fun h => part_disjoint ω h
    common := fun x hx y hy hxy l => le_of_not_gt (hr.1 x hx y hy hxy l)
    stock := fun {i j} hij l => le_of_not_gt (hr.2 i j hij l)
  }, hs⟩

/-- **Edge reservoir existence.** Every subgraph of the union (not just a
single hue or an induced subgraph) has cost bounded by the same `K * |A|`.
The threshold can be taken to be `1000`. -/
theorem exists_reservoir :
    ∃ K N : ℕ, ∀ t ≥ N, ∀ (A S : Finset ℕ) (E : Edges),
      t^1000 ≤ A.card → A.card ≤ 2*t^1000 → Supported A E → Loopless E →
      ∀ (C : Classes t A S E) (D : Stocks t A S E C) (col : ℕ → Hue), ColorsOK C D col →
        ∃ R : Reservoir C D col, ∀ F ⊆ Finset.univ.biUnion R.R, cost F ≤ K*A.card := by
  obtain ⟨K, hK⟩ := cost_le_of_powerSparse (1/2000) (by norm_num) (by norm_num) 10000
  refine ⟨K, 1000, ?_⟩
  intro t ht A S E _ hhi hsup hl C D col hc
  obtain ⟨R, hsparse⟩ := exists_sparse_reservoir ht hhi hl hc
  have hhost : Finset.univ.biUnion R.R ⊆ E := Finset.biUnion_subset.mpr fun l _ => R.sub l
  refine ⟨R, fun F hF => ?_⟩
  exact hK A F (Supported.mono hsup Finset.Subset.rfl (hF.trans hhost))
    (Loopless.mono hl (hF.trans hhost)) (hsparse.mono Finset.Subset.rfl hF)

end EG184.Local
