import FormalConjecturesUtil
import Submission.Reservoir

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
  obtain ⟨A, hA, K, hK, unavoidable⟩ := Erdos595Construction.witness
  refine ⟨ULift A, inferInstance, K.comap ULift.down, ?_, ?_⟩
  · exact hK.comap (SimpleGraph.Embedding.comap Equiv.ulift.toEmbedding K).isContained
  · rintro ⟨H, free, cover⟩
    let c (x y : A) : ℕ := sInf {i : ℕ | (H i).Adj (ULift.up x) (ULift.up y)}
    have picked {x y : A} (hxy : K.Adj x y) : (H (c x y)).Adj (ULift.up x) (ULift.up y) := by
      apply Nat.sInf_mem (s := {i : ℕ | (H i).Adj (ULift.up x) (ULift.up y)})
      have h : (K.comap ULift.down).Adj (ULift.up x) (ULift.up y) := hxy
      rw [cover] at h
      exact iSup_adj.mp h
    apply unavoidable c
    intro x y z hxy hxz hyz e₁ e₂
    exact free (c x y) _ (is3Clique_triple_iff.mpr
      ⟨picked hxy, e₁ ▸ picked hxz, (e₁.trans e₂) ▸ picked hyz⟩)

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
