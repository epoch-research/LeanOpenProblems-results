import FormalConjecturesUtil

/-! Reduction of cycle decomposition to the case of an even-degree graph. -/
namespace Erdos184Aux
open SimpleGraph Finset
open scoped Classical

/-- A sum of binary vectors admits an unweighted representation by at most the dimension
many of its summands. -/
lemma sparse_binary_sum {E V : Type*} [Fintype V] (A : Finset E) (d : E → V → ZMod 2) :
    ∃ B ⊆ A, B.card ≤ Fintype.card V ∧ (∑ i ∈ B, d i) = ∑ i ∈ A, d i := by
  classical
  let sp := Submodule.span (ZMod 2) (d '' (A : Set E))
  have hmem : ∑ i ∈ A, d i ∈ sp := Submodule.sum_mem _ fun i hi ↦
    Submodule.subset_span (Set.mem_image_of_mem d hi)
  obtain ⟨c, hc, hs, heq⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp hmem
  have hreps : ∀ x : c.support, ∃ i ∈ A, d i = x := fun x ↦ hs x.2
  choose p hp hdp using hreps
  let fp : c.support ↪ E := ⟨p, fun {x y} h ↦ Subtype.ext ((hdp x).symm.trans ((congrArg d h).trans (hdp y)))⟩
  refine ⟨univ.map fp, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hi
    exact hp x
  · simpa [Module.finrank_fintype_fun_eq_card] using (hc.trans sp.finrank_le)
  · rw [Finset.sum_map, ← heq]
    change (∑ i : c.support, d (p i)) = _
    simp_rw [hdp]
    trans ∑ x ∈ c.support, x
    · exact Finset.sum_coe_sort _ id
    apply Finset.sum_congr rfl
    intro x hx
    have hn := Finsupp.mem_support_iff.mp hx
    have hchar : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
    simp [hchar _ hn]

/-- One can account for all degree parities with at most n edges. -/
lemma exists_even_deletion {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ B ⊆ G.edgeFinset, B.card ≤ Fintype.card V ∧ ∀ v, Even ((G.deleteEdges B).degree v) := by
  classical
  let d : Sym2 V → V → ZMod 2 := fun e v ↦ if v ∈ e then 1 else 0
  obtain ⟨B, hB, hc, he⟩ := sparse_binary_sum G.edgeFinset d
  refine ⟨B, hB, hc, fun v ↦ ZMod.natCast_eq_zero_iff_even.1 ?_⟩
  have hN : ∑ e ∈ (G.deleteEdges B).edgeFinset, d e = 0 := by
    rw [SimpleGraph.edgeFinset_deleteEdges, Finset.sum_sdiff_eq_sub hB, he, sub_self]
  have hev := congrFun hN v
  simpa only [Finset.sum_apply, d, Finset.sum_boole, ← SimpleGraph.incidenceFinset_eq_filter,
    SimpleGraph.card_incidenceFinset_eq_degree, Pi.zero_apply] using hev

end Erdos184Aux
