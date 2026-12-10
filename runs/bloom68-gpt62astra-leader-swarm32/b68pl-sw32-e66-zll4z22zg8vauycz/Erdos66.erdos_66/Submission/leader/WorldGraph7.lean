import Submission.GraphStage7
import Submission.RollWorld9
import Submission.RollGeom24
import Submission.Mass12

/-! # Joint graph-tail and summability condition on one rolling world

This combines the geometric contracts and deterministic mean estimates for a
single model, with a common slowdown test for its probability exponents. -/

namespace Erdos66.Roll.Stage7
open Real Budget7 Filter Finset

theorem graphs_of_geometry {M : Model} {v d : ℕ} (h : M.geomStage24 v d) : Graphs M v d := by
  constructor
  · intro n hn i hi j hj
    have hx := h.nearGood (mem_Ico.mp hn).2 hi hj
      (show M.goodPairs n i j ⊆ M.pairs n i j _ from Subset.rfl)
      (by intro e he; obtain ⟨_,_,_,_,_,_,_,_,hg⟩ := M.mem_pairs_iff.mp he; exact hg)
    simpa only [GoodG,Model.goodGeom24,neg_div,marginLog] using hx
  · intro n hn i hi j hj
    exact h.nearAny (mem_Ico.mp hn).2 hi hj (show M.badPairs n i j ⊆ M.pairs n i j _ from Subset.rfl)
  · intro n hn rs hrs
    exact h.mid (mem_Ico.mp hn).2 hrs (le_refl (M.pairs n rs.1 rs.2 (M.midKeep n v rs.2)))

/-- A large deviation for old partners needs only this eventual absolute
bound, not any asymptotic equivalent for the mean. -/
def MidLaw (M : Model) (D : ℕ → ℕ) : Prop :=
  ∀ᶠ v in atTop, ∀ n ∈ Ico (M.N v) (M.N (v+1)), ∀ rs ∈ M.midFamily v (D v),
    M.expect24 rs.1 rs.2 (M.pairs n rs.1 rs.2 (M.midKeep n v rs.2)) M.rate ≤ 1

theorem means_of_stage {M : Model} {D : ℕ → ℕ} (hnear : Near12.Stage M D need) (hmid : MidLaw M D) :
    ∀ᶠ v in atTop, Means M v (D v) := by
  filter_upwards [hnear,hmid] with v h hm
  constructor
  · intro n hn i hi j hj; exact (h n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2).good i hi j hj
  · intro n hn i hi j hj; exact (h n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2).bad i hi j hj
  · exact hm

/-- Per-world conclusion with geometry, near expectations and the very weak
absolute midremote mean bound. -/
theorem world_graph7 {C : ℕ} {pmin : ℕ → ℕ} (w : World9 C pmin) (hs : w.sat scalarTest)
    (hgeom : ∀ᶠ v in atTop, w.M.geomStage24 v (w.G.width v))
    (hnear : Near12.Stage w.M w.G.width need) (hmid : MidLaw w.M w.G.width) :
    Out w.M w.G.width := of_graphs_means w.rates w.layout.eq_width.symm hs
      (hgeom.mono (fun _ => graphs_of_geometry)) (means_of_stage hnear hmid)

/-- Keep one world throughout all demands. The scalar test is part of the
realized conjunction, not an independent choice of a second set of radices. -/
theorem enforceable_graph7 {C : ℕ} {pmin : ℕ → ℕ}
    (hgeom : Enforceable World9.sat (fun w : World9 C pmin => ∀ᶠ v in atTop, w.M.geomStage24 v (w.G.width v)))
    (hnear : Enforceable World9.sat (fun w : World9 C pmin => Near12.Stage w.M w.G.width need))
    (hmid : Enforceable World9.sat (fun w : World9 C pmin => MidLaw w.M w.G.width)) :
    Enforceable World9.sat (fun w : World9 C pmin => Out w.M w.G.width) := by
  have hsc : Enforceable World9.sat (fun w : World9 C pmin => w.sat scalarTest) :=
    ⟨scalarTest,scalarTest_admissible,fun _ hs => hs⟩
  have mono := fun (w : World9 C pmin) (P Q : Test) => @World9.sat_mono C pmin w P Q
  exact (Enforceable.and mono hsc (Enforceable.and mono hgeom (Enforceable.and mono hnear hmid))).map
    fun w h => world_graph7 w h.1 h.2.1 h.2.2.1 h.2.2.2

end Erdos66.Roll.Stage7
