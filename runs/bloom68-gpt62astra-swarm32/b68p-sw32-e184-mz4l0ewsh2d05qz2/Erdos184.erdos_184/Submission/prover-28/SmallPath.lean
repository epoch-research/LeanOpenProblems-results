import Submission.SmallPathCore
import Submission.EvenReduce
import Submission.WindingInit

/-! # Bounded-endpoint path families in finite graphs -/
namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical

private lemma winding_inj {U : Type*} [Fintype U] (K : SimpleGraph U)
    (hK : ∀ u, Even (K.degree u)) (rank : U → U → ℕ) (hr : ∀ u, Function.Injective (rank u)) :
    ∃ (a b : K.edgeSet → U) (σ : Equiv.Perm K.edgeSet), (∀ e : K.edgeSet, s(a e,b e) = e.1) ∧
      (∀ e, b e = a (σ e)) ∧ Set.InjOn b {e | rank (b e) (b (σ e)) ≤ rank (b e) (a e)} := by
  classical
  obtain ⟨a,b,σ,he,hlink,hloc⟩ := winding_init_local K hK rank hr
  refine ⟨a,b,σ,he,hlink,?_⟩
  intro i hbi j hbj hij
  apply card_le_one.mp (hloc (b i))
  · exact mem_filter.mpr ⟨mem_univ _,rfl,hbi⟩
  · exact mem_filter.mpr ⟨mem_univ _,hij.symm,hij ▸ hbj⟩

/-- Except for at most `2 * n` edges, the edge set is partitioned into at most
`2 * n` nonrepeating paths such that each vertex is an endpoint at most four times. -/
theorem exists_small_path_family {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ (k : ℕ) (a b : Fin k → V) (p : ∀ i, G.Walk (a i) (b i)),
      k ≤ 2 * Fintype.card V ∧ (∀ i, (p i).IsPath) ∧
      (∀ v, (univ.filter (fun i ↦ a i = v)).card + (univ.filter (fun i ↦ b i = v)).card ≤ 4) ∧
      Pairwise (fun i j ↦ Disjoint (p i).edgeSet (p j).edgeSet) ∧
      (G.edgeSet \ ⋃ i, (p i).edgeSet).ncard ≤ 2 * Fintype.card V := by
  classical
  apply PathAux.paths_of_winding G
  · intro L
    obtain ⟨B,hB,hc,hv⟩ := exists_even_deletion L
    refine ⟨B,fun e he ↦ ?_,hc,fun v ↦ by convert hv v using 2⟩
    simpa only [mem_edgeFinset] using hB he
  · intro K hK rank hi
    exact winding_inj K hK rank hi

end Erdos184Aux
