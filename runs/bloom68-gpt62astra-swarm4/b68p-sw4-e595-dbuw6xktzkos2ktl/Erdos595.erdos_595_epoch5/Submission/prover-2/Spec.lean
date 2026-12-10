import FormalConjecturesUtil
import Submission.Finish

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
  obtain ⟨V, hV, G, hfree, harr⟩ := EZ595.finish
  let lift : V ↪ ULift V := Equiv.ulift.symm.toEmbedding
  refine ⟨ULift V, inferInstance, G.map lift, SimpleGraph.cliqueFree_map_iff.mpr hfree, ?_⟩
  rintro ⟨H, ht, hs⟩
  let c (z : Sym2 V) := if h : ∃ n, z.map lift ∈ (H n).edgeSet then h.choose else 0
  have hc (x y : V) (hxy : G.Adj x y) : (H (c s(x,y))).Adj (lift x) (lift y) := by
    have h' : (G.map lift).Adj (lift x) (lift y) := SimpleGraph.map_adj_apply.mpr hxy
    rw [hs, SimpleGraph.iSup_adj] at h'
    have h : ∃ n, (s(x,y) : Sym2 V).map lift ∈ (H n).edgeSet := h'
    change (s(x,y) : Sym2 V).map lift ∈ (H (c s(x,y))).edgeSet
    simpa only [c, dif_pos h] using h.choose_spec
  obtain ⟨x,y,z,h1,h2,h3,e1,e2⟩ := harr c
  exact ht (c s(x,y)) _ (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨hc _ _ h1, e1 ▸ hc _ _ h2, e2 ▸ hc _ _ h3⟩)

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
