import Submission.ApexHeavyLaw
import Submission.HeavyAnchor
import Submission.HeavyDRC
import Submission.HeavyTerminals

/-! # Heavy path exclusion for the two-apex subdivision

A large heavy family has a dense relation of rich endpoints around its
second vertex.  A constant number of rows in that relation share a large
column set.  This allows placement of a complete two-apex subdivision,
which contains the desired two-apex subdivision of the bipartite graph.
-/

namespace Erdos571.Heavy

open ApexPaths SimpleGraph Finset

/-- The quantitative heavy path exclusion needed for good subpath cleaning. -/
theorem apex_heavyLaw {W : Type} [Finite W] (B : SimpleGraph W) (c : W → Bool)
    (hc : ∀ {v w}, B.Adj v w → c v ≠ c w) (j K : ℕ) (hK : 1 ≤ K) :
    HeavyLaw (apexGraph B c j) j K := by
  classical
  intro h hh hhj C F
  let s := Nat.card W
  let m := j / h
  let r := j % h
  have hm : 0 < m := Nat.div_pos hhj (by omega)
  have hr : r < h := Nat.mod_lt _ (by omega)
  have hj : m*h+r = j := Nat.div_add_mod' j h
  let M := gluePool s s m r
  -- Choose the rectangle and its loss before fixing the richness threshold.
  obtain ⟨A,D₁,hA,drc⟩ := rich_biclique.{0,0} K (K^(h-1)) (C*F) h M (by omega)
  obtain ⟨R,D₂,force⟩ := force_rich_rectangle s s m h r K A hm hh hr hK hA
  refine ⟨R, D₁+D₂, ?_⟩
  intro V _ G _ d hd hdeg hfree P hv hrich ht
  by_contra! hlarge
  obtain ⟨v,X,Y,hadj,hX,hY,hrel⟩ := anchored G hh hdeg P hv hrich ht hlarge
  obtain ⟨X₀,hX₀,hM,Y',_,hcol,rect⟩ := drc (by omega : D₁ ≤ d) X Y
    (Rich G h R) hX hY hrel
  have hcomplete := force G d (by omega) hdeg v X₀ Y' (fun x hx => hadj x (hX₀ hx))
    hM.ge hcol rect
  rw [hj] at hcomplete
  exact hfree ((apexGraph_isContained_completeBipartiteGraph_natCard B c hc j).trans hcomplete)

end Erdos571.Heavy
