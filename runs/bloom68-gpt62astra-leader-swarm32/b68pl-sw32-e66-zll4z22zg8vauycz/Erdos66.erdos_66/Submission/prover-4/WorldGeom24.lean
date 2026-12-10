import Submission.RollGeom24
import Submission.WorldBrick2
import Submission.WorldVertices13
import Submission.RollWorldStar22

/-! # Actual graph geometry on one rolling world

The same two stage demands that bound vertex tags and hostile incoming-star costs also
imply all the deterministic graph bounds used in every good, bad, and remote probability
test. No extra hypothesis on the entropy, expectation, finite mask horizon, or the choice
of an orientation is used here. -/
namespace Erdos66.Roll.World9
open Filter Finset Real

variable {C : ℕ} {pmin : ℕ → ℕ} (w : World9 C pmin)

private theorem pack_of_below {t s : ℕ} {E : Finset (ℕ × ℕ)} {z D W : ℝ}
    (hw : ∀ i j, (w.M.edges t s E i j : ℝ) ≤ W)
    (hz : Star22.Below w.M t s E z) (hD : ((w.M.src24 t E).card : ℝ) ≤ exp D) :
    w.M.PackGeom24 t s E w.M.rate W z z D :=
  ⟨hw, fun i _ => hz.1 i _, fun j _ => hz.2 j _, hD⟩

/-- Eventual geometry on the actual prime wall, simultaneously for all tested subsets
at the current target scale. Includes all small-to-large remote and both near orders. -/
theorem geometry24 (hStar : w.sat (Star22.stageGood Star22.routeCap))
    (hTag : w.sat (Budget30.stageGood C)) :
    ∀ᶠ v : ℕ in atTop, w.M.geomStage24 v (w.G.width v) := by
  classical
  filter_upwards [w.star_stage22 hStar hTag, w.vertex_entropy13 hTag] with v hstar hvert
  have hraw {n r s : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ × ℕ)}
      (hn : n < w.M.N (v+1)) (hr : r ≤ v) (hE : E ⊆ w.M.pairs n r s keep)
      (sheet : Star22.Sheet w.M n r s (w.G.width v) (exp (-(log (w.M.N v)/(128*(w.G.width v:ℝ)))))) :
      w.M.rawGeom24 v (w.G.width v) r s E := by
    have hW := w.brickAny2_real (Or.inl hr) hE
    refine w.pack_of_below hW (sheet keep E hE hW) (hvert.2 n hn r E ?_)
    exact hE.trans (filter_subset _ _)
  constructor
  · intro n r s keep E hn hr hs hE hgood
    have hr' := mem_Icc.mp hr
    have hs' := mem_Icc.mp hs
    have sheet := (hstar n hn).1 r s (by omega) hr'.2 (by omega) hs'.2
    refine w.pack_of_below (w.brickGood2_real hE hgood)
      (sheet keep E hE (w.brickAny2_real (Or.inl hr'.2) hE)) ?_
    exact hvert.1 r hr'.2 (by omega) n s keep E hE
  · intro n r s keep E hn hr hs hE
    have hr' := mem_Icc.mp hr
    have hs' := mem_Icc.mp hs
    exact hraw hn hr'.2 hE (hstar.rawNear w.rates.mono hn (by omega) hr'.2 (by omega) hs'.2)
  · intro n r s keep E hn hrs hE
    rcases w.M.mem_midFamily.mp hrs with ⟨⟨_, hro⟩, hso, hreach⟩
    exact hraw hn (by omega) hE ((hstar n hn).2 r s ⟨by omega, by omega, by omega, hreach⟩)

/-- Supply the entire graph geometry package by a single admissible demand. -/
theorem geometry_enforceable24 (C : ℕ) (pmin : ℕ → ℕ) :
    Enforceable World9.sat (fun w : World9 C pmin =>
      ∀ᶠ v : ℕ in atTop, w.M.geomStage24 v (w.G.width v)) := by
  refine ⟨_, Test.admissible_and (Star22.stageGood_slow Star22.routeCap)
      (Budget30.stageGood_admissible C), fun w h => ?_⟩
  exact w.geometry24 (Model.meets_mono h (fun _ _ _ h' => h'.1)) (Model.meets_mono h (fun _ _ _ h' => h'.2))

end Erdos66.Roll.World9
