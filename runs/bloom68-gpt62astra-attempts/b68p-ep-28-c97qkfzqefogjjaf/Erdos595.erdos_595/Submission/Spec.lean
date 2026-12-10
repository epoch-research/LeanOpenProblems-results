import FormalConjecturesUtil
import Submission.Comb
import Submission.Star
import Submission.Arrow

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
  obtain ⟨I, lo, wf, T, hT⟩ := Erdos595Proof.exists_starBase Erdos595Proof.hasCombs
  obtain ⟨V, hV, G, hG, arrow⟩ := Erdos595Proof.graph_of_star Erdos595Proof.hasCombs T hT
  refine ⟨V, hV, G, hG, ?_⟩
  rintro ⟨H, hfree, hcover⟩
  have covered {x y : V} (e : G.Adj x y) : ∃ i, (H i).Adj x y := by
    rwa [hcover, iSup_adj] at e
  let c (x y : V) := if e : G.Adj x y then Nat.find (covered e) else 0
  have hc {x y : V} (e : G.Adj x y) : (H (c x y)).Adj x y := by
    simpa only [c, dif_pos e] using Nat.find_spec (covered e)
  obtain ⟨x, y, z, hxy, hxz, hyz, e₁, e₂⟩ := arrow c
  exact hfree (c x y) {x, y, z} (is3Clique_triple_iff.mpr
    ⟨hc hxy, e₁ ▸ hc hxz, e₂ ▸ hc hyz⟩)

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
