import FormalConjecturesUtil
import Submission.Backup.Main

/-!
# Erdős Problem 595

*References:*
- [erdosproblems.com/595](https://www.erdosproblems.com/595)
- [Er87] Erdős, Paul, Problems and results on set systems and hypergraphs. Extremal problems
  for finite sets (Visegrád, 1991), Bolyai Soc. Math. Stud. (1994), 217-227.
- [Fo70] Folkman, Jon, Graphs with monochromatic complete subgraphs in every edge coloring.
  SIAM J. Appl. Math. (1970), 19:340-345.
- [NeRo75] Nešetřil, Jaroslav and Rödl, Vojtěch, Type theory of partition problems of graphs.
  Recent advances in graph theory (Proc. Second Czechoslovak Sympos., Prague, 1974),
  Academia, Prague (1975), 405-412.
-/

open SimpleGraph Set

namespace Erdos595

def IsCountableUnionOfTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i

/-
## Main open problem
-/

/--
**Erdős Problem 595 (\$250)**: Is there an infinite graph $G$ which contains no $K_4$ and is
not the union of countably many triangle-free graphs?

A problem of Erdős and Hajnal [Er87].
-/
theorem erdos_595 : 
    ∃ (V : Type*) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬IsCountableUnionOfTriangleFree G := by
  classical
  obtain ⟨W, hW, G, h4, hbad⟩ := Erdos595.Backup.counterexample
  let _ := hW
  let j : W ↪ ULift W := Equiv.ulift.symm.toEmbedding
  refine ⟨ULift W, inferInstance, G.map j, SimpleGraph.cliqueFree_map_iff.mpr h4, ?_⟩
  rintro ⟨F,hF,hcov⟩
  apply hbad
  refine ⟨fun i => (F i).comap j, fun i => (hF i).comap ?_, ?_⟩
  · exact (SimpleGraph.Embedding.comap j (F i)).isContained
  · ext x y
    have hm : (G.map j).Adj (j x) (j y) ↔ G.Adj x y := by simp
    rw [hcov,iSup_adj] at hm
    simpa [iSup_adj] using hm.symm

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
