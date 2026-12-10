import FormalConjecturesUtil
import Submission.Cascade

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
  obtain ⟨V,G,hfour,hRamsey⟩ := Cascade.solution
  have hinf : Infinite V := by
    by_contra h
    letI : Finite V := not_infinite_iff_finite.mp h
    letI : Fintype V := Fintype.ofFinite V
    let e := Fintype.equivFin V
    obtain ⟨x,y,z,hxy,_,_,_,he⟩ := hRamsey (fun x _ ↦ (e x).val)
    exact hxy.ne (e.injective (Fin.ext he))
  refine ⟨V,hinf,G,hfour,?_⟩
  rintro ⟨H,hfree,hu⟩
  let c (x y : V) := sInf {i : ℕ | (H i).Adj x y}
  have edge {x y : V} (h : G.Adj x y) : (H (c x y)).Adj x y := by
    rw [hu] at h
    exact Nat.sInf_mem (iSup_adj.mp h)
  obtain ⟨x,y,z,hxy,hxz,hyz,h₁,h₂⟩ := hRamsey c
  apply hfree (c x y) {x,y,z}
  exact is3Clique_triple_iff.mpr ⟨edge hxy,h₁ ▸ edge hxz,h₂ ▸ edge hyz⟩

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
