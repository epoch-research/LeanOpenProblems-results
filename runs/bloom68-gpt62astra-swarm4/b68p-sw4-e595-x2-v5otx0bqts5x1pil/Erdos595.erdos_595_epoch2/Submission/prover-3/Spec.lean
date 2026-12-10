import FormalConjecturesUtil
import Submission.CapFinal
import Submission.GroundCone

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
  obtain ⟨X, ord, wf, D, hD⟩ := Solution.groundCone
  obtain ⟨V, G, h₄, hbad⟩ := Solution.capFinal D hD
  refine ⟨V, ?_, G, h₄, hbad⟩
  -- A finite graph is covered by the stars centered at its (numbered) vertices.
  by_contra hn
  have : Finite V := not_infinite_iff_finite.mp hn
  letI := Encodable.ofCountable V
  let k : V → ℕ := Encodable.encode
  have hk : Function.Injective k := Encodable.encode_injective
  let H (n : ℕ) : SimpleGraph V := {
    Adj := fun x y ↦ G.Adj x y ∧ (k x = n ∨ k y = n)
    symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h ↦ h.1.ne rfl⟩ }
  apply hbad
  refine ⟨H, ?_, ?_⟩
  · intro n s hs
    obtain ⟨x,y,z,exy,exz,eyz,_⟩ := is3Clique_iff.mp hs
    have nxy := hk.ne exy.1.ne
    have nxz := hk.ne exz.1.ne
    have nyz := hk.ne eyz.1.ne
    have pxy := exy.2; have pxz := exz.2; have pyz := eyz.2
    grind
  · ext x y
    rw [iSup_adj]
    exact ⟨fun h ↦ ⟨k x, h, Or.inl rfl⟩, fun ⟨_,h⟩ ↦ h.1⟩

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
