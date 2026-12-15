import FormalConjecturesUtil
import Submission.Palettes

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
  obtain ⟨V, hV, G, h4, hRamsey⟩ := ramsey_graph
  refine ⟨ULift V, inferInstance, G.comap ULift.down, ?_, ?_⟩
  · exact h4.comap (isContained_iff_exists_le_comap.mpr ⟨Equiv.ulift.toEmbedding, le_rfl⟩)
  rintro ⟨H, htri, hcover⟩
  -- On each edge, choose an index of a graph containing it.
  have pick (a b : V) (hab : G.Adj a b) : ∃ n, (H n).Adj (ULift.up a) (ULift.up b) := by
    apply iSup_adj.mp
    rw [← hcover]
    exact hab
  choose! c hc using pick
  apply hRamsey c
  intro z x y hzx hzy hxy e₁ e₂
  have a := hc z x hzx
  have b := hc z y hzy
  have d := hc x y hxy
  rw [e₁] at a
  rw [← e₂] at d
  exact htri (c z y) _ (is3Clique_triple_iff.mpr ⟨a, b, d⟩)

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
