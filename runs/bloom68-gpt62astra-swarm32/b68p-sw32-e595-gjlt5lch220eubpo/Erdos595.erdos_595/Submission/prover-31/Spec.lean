import FormalConjecturesUtil
import Submission.Construction31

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
  obtain ⟨W, H, h₄, arrow⟩ := Branching.constructSmall
  haveI : Infinite W := by
    by_contra hn
    haveI : Finite W := Finite.of_not_infinite hn
    obtain ⟨j, hj⟩ := Countable.exists_injective_nat W
    obtain ⟨a, b, c, _, _, hbc, he, _⟩ := arrow (fun _ y ↦ j y)
    exact hbc.ne (hj he)
  refine ⟨ULift W, inferInstance, H.comap ULift.down, ?_, ?_⟩
  · exact h₄.comap (SimpleGraph.Iso.comap Equiv.ulift H).isContained
  · rintro ⟨S, hS, hsup⟩
    let d (x y : W) := sInf {i : ℕ | (S i).Adj (.up x) (.up y)}
    have happ (x y : W) (hxy : H.Adj x y) : (S (d x y)).Adj (.up x) (.up y) := by
      apply Nat.sInf_mem (s := {i : ℕ | (S i).Adj (.up x) (.up y)})
      have hxy' : (⨆ i, S i).Adj (.up x) (.up y) := by rw [← hsup]; exact hxy
      exact iSup_adj.mp hxy'
    obtain ⟨a,b,c,hab,hac,hbc,e₁,e₂⟩ := arrow d
    apply hS (d a b) { .up a, .up b, .up c }
    apply is3Clique_triple_iff.mpr
    exact ⟨happ _ _ hab, e₁.symm ▸ happ _ _ hac, e₂.symm ▸ happ _ _ hbc⟩

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
