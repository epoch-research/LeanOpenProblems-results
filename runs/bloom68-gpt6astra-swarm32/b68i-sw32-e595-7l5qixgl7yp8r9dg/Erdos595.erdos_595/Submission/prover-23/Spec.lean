import FormalConjecturesUtil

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

lemma countableUnion_iff_edgeLabeling {V : Type*} (G : SimpleGraph V) :
    IsCountableUnionOfTriangleFree G ↔
      ∃ C : G.EdgeLabeling ℕ, ∀ n, (C.labelGraph n).CliqueFree 3 := by
  classical
  constructor
  · rintro ⟨H, hH, hG⟩
    have he (e : G.edgeSet) : ∃ n, e.val ∈ (H n).edgeSet := by
      rcases e with ⟨e, h⟩
      rw [hG, SimpleGraph.edgeSet_iSup] at h
      simpa only [Set.mem_iUnion] using h
    let C : G.EdgeLabeling ℕ := fun e => Nat.find (he e)
    refine ⟨C, fun n => (SimpleGraph.CliqueFree.anti ?_ (hH n))⟩
    intro x y hxy
    obtain ⟨hxy, hc⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj x y).mp hxy
    have hh := Nat.find_spec (he ⟨s(x, y), hxy⟩)
    change (H (C ⟨s(x, y), hxy⟩)).Adj x y at hh
    rwa [hc] at hh
  · rintro ⟨C, hC⟩
    exact ⟨C.labelGraph, hC, C.iSup_labelGraph.symm⟩

lemma cliqueFree_three_iff {V : Type*} (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ ∀ x y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z := by
  classical
  constructor
  · intro h x y z hxy hxz hyz
    exact h {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  · intro h s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact h x y z hxy hxz hyz

lemma countableUnion_iff_no_monochromatic_triangle {V : Type*} (G : SimpleGraph V) :
    IsCountableUnionOfTriangleFree G ↔
      ∃ C : G.EdgeLabeling ℕ, ∀ x y z (hxy : G.Adj x y) (hxz : G.Adj x z)
        (hyz : G.Adj y z),
        ¬ (C.get x y hxy = C.get x z hxz ∧ C.get x y hxy = C.get y z hyz) := by
  rw [countableUnion_iff_edgeLabeling]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro x y z hxy hxz hyz hc
    apply (cliqueFree_three_iff _).mp (hC (C.get x y hxy)) x y z
    · exact (SimpleGraph.EdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩
    · exact (SimpleGraph.EdgeLabeling.labelGraph_adj x z).mpr ⟨hxz, hc.1.symm⟩
    · exact (SimpleGraph.EdgeLabeling.labelGraph_adj y z).mpr ⟨hyz, hc.2.symm⟩
  · rintro ⟨C, hC⟩
    refine ⟨C, fun n => (cliqueFree_three_iff _).mpr ?_⟩
    intro x y z hxy hxz hyz
    obtain ⟨hxy, cxy⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj x y).mp hxy
    obtain ⟨hxz, cxz⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj x z).mp hxz
    obtain ⟨hyz, cyz⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj y z).mp hyz
    exact hC x y z hxy hxz hyz ⟨cxy.trans cxz.symm, cxy.trans cyz.symm⟩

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
  sorry

/-
## Variants and partial results
-/

end Erdos595

theorem Erdos595.erdos_595.disproof : ¬ (type_of% @Erdos595.erdos_595) := sorry
