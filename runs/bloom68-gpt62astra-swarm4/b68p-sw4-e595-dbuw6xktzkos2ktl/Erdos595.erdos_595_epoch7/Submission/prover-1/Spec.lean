import FormalConjecturesUtil
import Submission.Comb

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
  obtain ⟨V, hV, G, h4, arrow⟩ := Comb.exists_graph
  refine ⟨V, hV, G, h4, ?_⟩
  rintro ⟨H, hfree, hsup⟩
  let c (a b : V) : ℕ := if h : ∃ n, (H n).Adj a b then h.choose else 0
  have hc {a b : V} (hab : G.Adj a b) : (H (c a b)).Adj a b := by
    have h : ∃ n, (H n).Adj a b := SimpleGraph.iSup_adj.mp (hsup ▸ hab)
    simpa only [c, dif_pos h] using h.choose_spec
  obtain ⟨a, b, z, hab, haz, hbz, he, he'⟩ := arrow c
  exact hfree (c a z) {a, b, z} (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨he ▸ hc hab, hc haz, he' ▸ hc hbz⟩)

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
