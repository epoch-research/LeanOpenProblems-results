import FormalConjecturesUtil
import Submission.Host
import Submission.Replay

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
  obtain ⟨V, hV, G, h4, ext⟩ := Mask595.exists_host Mask595.budget Mask595.budget_inf
  let e : V ↪ ULift V := Equiv.ulift.symm.toEmbedding
  refine ⟨ULift V, inferInstance, G.map e, cliqueFree_map_iff.mpr h4, ?_⟩
  rintro ⟨H, hH, hsup⟩
  have covers {x y : V} (hxy : G.Adj x y) : ∃ n, (H n).Adj (e x) (e y) := by
    have h : (G.map e).Adj (e x) (e y) := map_adj_apply.mpr hxy
    rwa [hsup, iSup_adj] at h
  let c (x y : V) : ℕ := if h : G.Adj x y then (covers h).choose else 0
  have hc {x y : V} (h : G.Adj x y) : (H (c x y)).Adj (e x) (e y) := by
    simpa only [c, dif_pos h] using (covers h).choose_spec
  obtain ⟨b,y,t,hby,hbt,hyt,h₁,h₂⟩ := Mask595.monochrome G ext c
  apply hH (c b t) {e b, e y, e t}
  exact is3Clique_triple_iff.mpr ⟨h₁ ▸ hc hby, hc hbt, h₂.symm ▸ hc hyt⟩

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
