import FormalConjecturesUtil
import Submission.Witness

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
  obtain ⟨V,G,h₄,ha⟩ := Construction.witness
  refine ⟨V, Construction.inf_of_arrow ha, G, h₄, ?_⟩
  rintro ⟨H,hH,he⟩
  let c (a b : V) := sInf {i : ℕ | (H i).Adj a b}
  have hc (a b : V) (hab : G.Adj a b) : (H (c a b)).Adj a b := by
    apply Nat.sInf_mem (s := {i : ℕ | (H i).Adj a b})
    rw [he] at hab
    exact iSup_adj.mp hab
  obtain ⟨x,y,z,hxy,hxz,hyz,h₁,h₂⟩ := ha c
  refine hH (c x y) {x, y, z} (is3Clique_triple_iff.mpr ⟨hc _ _ hxy, ?_, ?_⟩)
  · rw [h₁]; exact hc _ _ hxz
  · rw [h₂]; exact hc _ _ hyz

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
