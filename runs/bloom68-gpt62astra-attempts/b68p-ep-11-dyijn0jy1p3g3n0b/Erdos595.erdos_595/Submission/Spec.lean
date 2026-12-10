import FormalConjecturesUtil
import Submission.Board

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
  have : Infinite E595.Vertex := by
    apply not_finite_iff_infinite.mp
    intro hfin
    obtain ⟨f,hf⟩ := Countable.exists_injective_nat E595.Vertex
    obtain ⟨x,y,_,hxy,_,_,_,he⟩ := E595.board_arrow (fun x _ => f x)
    exact hxy.lt.ne (congrArg (fun v : E595.Vertex => v.state.1) (hf he))
  refine ⟨ULift E595.Vertex, inferInstance, E595.board.comap ULift.down, ?_, ?_⟩
  · exact CliqueFree.comap (SimpleGraph.Embedding.comap Equiv.ulift.toEmbedding E595.board).isContained
      E595.board_free
  · rintro ⟨H,hH,heq⟩
    let c (x y : E595.Vertex) :=
      if h : ∃ n, (H n).Adj (ULift.up x) (ULift.up y) then h.choose else 0
    have hc {x y : E595.Vertex} (h : E595.Jump x y) :
        (H (c x y)).Adj (ULift.up x) (ULift.up y) := by
      have hg : (E595.board.comap ULift.down).Adj (ULift.up x) (ULift.up y) := Or.inl h
      rw [heq, iSup_adj] at hg
      simpa only [c,dif_pos hg] using hg.choose_spec
    obtain ⟨x,y,z,xy,xz,yz,e₁,e₂⟩ := E595.board_arrow c
    have h₀ := hc xy
    have h₁ := hc xz
    have h₂ := hc yz
    rw [← e₁] at h₁
    rw [← e₂, ← e₁] at h₂
    exact (is3Clique_triple_iff.mpr ⟨h₀,h₁,h₂⟩).not_cliqueFree (hH _)

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
