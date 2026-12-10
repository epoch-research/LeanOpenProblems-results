import Submission.TestTail7
import Submission.StageRates7
import Submission.RollStage5

/-! # End-to-end stage graph inputs

The PackGeom components concern only the actual finite graphs.  Their
product-marginal means are separately bounded, and then all tests in the
final assembly's `GraphTail5` object have the specified probabilities. -/

namespace Erdos66.Roll.Stage7
open Real Budget7 Finset Filter

noncomputable abbrev GoodG (M : Model) (v n i j : ℕ) :=
  M.PackGeom24 i j (M.goodPairs n i j) M.rate 1 (exp (-(marginLog M v/16)))
    (exp (-(marginLog M v/16))) (8*marginLog M v)

noncomputable abbrev RawG (M : Model) (v d i j : ℕ) (E : Finset (ℕ×ℕ)) :=
  M.PackGeom24 i j E M.rate (edgeCap d) (exp (-(scale M v/(128*(d:ℝ)))))
    (exp (-(scale M v/(128*(d:ℝ))))) (2*scale M v)

/-- Actual geometric estimates tested alongside positive-edge root caps. -/
structure Graphs (M : Model) (v d : ℕ) : Prop where
  good : ∀ n ∈ Ico (M.N v) (M.N (v+1)), ∀ i ∈ Icc (v-1) v, ∀ j ∈ Icc (v-1) v, GoodG M v n i j
  bad : ∀ n ∈ Ico (M.N v) (M.N (v+1)), ∀ i ∈ Icc (v-1) v, ∀ j ∈ Icc (v-1) v,
    RawG M v d i j (M.badPairs n i j)
  mid : ∀ n ∈ Ico (M.N v) (M.N (v+1)), ∀ rs ∈ M.midFamily v d,
    RawG M v d rs.1 rs.2 (M.pairs n rs.1 rs.2 (M.midKeep n v rs.2))

/-- One aggregate of scalar mean bounds; no assumptions on mask realization. -/
structure Means (M : Model) (v d : ℕ) : Prop where
  good : ∀ n ∈ Ico (M.N v) (M.N (v+1)), ∀ i ∈ Icc (v-1) v, ∀ j ∈ Icc (v-1) v,
    M.expect24 i j (M.goodPairs n i j) M.rate ≤ 4*scale M v
  bad : ∀ n ∈ Ico (M.N v) (M.N (v+1)), ∀ i ∈ Icc (v-1) v, ∀ j ∈ Icc (v-1) v,
    M.expect24 i j (M.badPairs n i j) M.rate ≤ need d * scale M v
  mid : ∀ n ∈ Ico (M.N v) (M.N (v+1)), ∀ rs ∈ M.midFamily v d,
    M.expect24 rs.1 rs.2 (M.pairs n rs.1 rs.2 (M.midKeep n v rs.2)) M.rate ≤ 1

private lemma adj_mem {v : ℕ} (hv : 0<v) (u : Bool) : adj (v-1) u ∈ Icc (v-1) v := by
  cases u <;> simp [adj] <;> omega

/-- The deterministic inputs imply the ACTUAL three finite-horizon probability
estimates (signed near good, positive near bad, positive midremote) needed by
`Model.stageSolve5`.  There are no probability hypotheses in this lemma. -/
theorem actual_tails {M : Model} {d v : ℕ} (A : Coeff M d v) (hv : 0<v) (G : Graphs M v d)
    (S : Means M v d) : M.GraphTail5 v d (precision d*Real.log (M.N v))
      (precision d*Real.log (M.N v)/countCap d) (8*Real.exp (-(((16:ℝ)+1)*Real.log (M.L v))))
      (4*Real.exp (-(4*Real.log (M.N v)))) := by
  constructor
  · intro B n hn hnB uv
    let i := adj (v-1) uv.1
    let j := adj (v-1) uv.2
    have hi : i ∈ Icc (v-1) v := adj_mem hv _
    have hj : j ∈ Icc (v-1) v := adj_mem hv _
    have hl : ∀ e ∈ M.goodPairs n i j, i=j → ¬M.loop i e.1 e.2 := by
      intro e he hij h
      obtain ⟨_,_,_,_,_,_,_,hh,_⟩ := M.mem_pairs_iff.mp he
      exact hh ⟨hij,h⟩
    have h := A.good_tail hnB (show M.goodPairs n i j ⊆ _ from Subset.rfl)
      hl M.rate_valid (G.good n hn i hi j hj) (S.good n hn i hi j hj)
    simpa only [Model.prob5,Model.goodHit5,Model.pairMean,Model.expect24,i,j,scale,marginLog,show (16:ℝ)+1=17 by norm_num] using h
  · intro B n hn hnB uv
    let i := adj (v-1) uv.1
    let j := adj (v-1) uv.2
    have hi : i ∈ Icc (v-1) v := adj_mem hv _
    have hj : j ∈ Icc (v-1) v := adj_mem hv _
    have hl : ∀ e ∈ M.badPairs n i j, i=j → ¬M.loop i e.1 e.2 := by
      intro e he hij h
      obtain ⟨_,_,_,_,_,_,_,hh,_⟩ := M.mem_pairs_iff.mp he
      exact hh ⟨hij,h⟩
    exact A.raw_tail hnB (show M.badPairs n i j ⊆ _ from Subset.rfl)
      hl M.rate_valid (G.bad n hn i hi j hj) (S.bad n hn i hi j hj)
  · intro B n hn hnB rs hrs
    have hm := (M.mem_midFamily (v:=v) (d:=d) (r:=rs.1) (s:=rs.2)).mp hrs
    have hne : rs.1 ≠ rs.2 := by rcases hm.2.1 with h|h <;> omega
    exact A.raw_tail hnB (le_refl (M.pairs n rs.1 rs.2 (M.midKeep n v rs.2)))
      (fun _ _ he => (hne he).elim) M.rate_valid (G.mid n hn rs hrs) ((S.mid n hn rs hrs).trans A.weakMean)

/-- The graph-family and budget inputs together in the exact grouping of
`Model.stageSolve5`, with entropy constant 16 and no startup exceptions. -/
def Out (M : Model) (D : ℕ → ℕ) : Prop :=
  (∀ᶠ v in atTop, M.GraphTail5 v (D v) (precision (D v)*log (M.N v))
    (precision (D v)*log (M.N v)/countCap (D v)) (8*exp (-(((16:ℝ)+1)*log (M.L v))))
    (4*exp (-(4*log (M.N v))))) ∧
  Summable fun v => 4*exp (16*log (M.L v))*(8*exp (-(((16:ℝ)+1)*log (M.L v))))+
    ((M.N (v+1)-M.N v:ℕ):ℝ)*(countCap (D v)*(4*exp (-(4*log (M.N v)))))

theorem of_graphs_means {M : Model} {D J : ℕ → ℕ} (R : Schedule20.Rates M)
    (hw : D =ᶠ[atTop] Schedule20.width M) (hs : M.meets D J scalarTest)
    (hg : ∀ᶠ v in atTop, Graphs M v (D v))
    (hm : ∀ᶠ v in atTop, Means M v (D v)) : Out M D := by
  obtain ⟨hc,hb⟩ := coeff_budget_of_rates R hw hs
  constructor
  · filter_upwards [eventually_gt_atTop 0,hc,hg,hm] with v hv hv' hg hm
    exact actual_tails hv' hv hg hm
  · change Summable (fun v => budget M D v) at hb
    simpa only [budget,scale,marginLog,mul_assoc,show (16:ℝ)+1=17 by norm_num] using hb

end Erdos66.Roll.Stage7
