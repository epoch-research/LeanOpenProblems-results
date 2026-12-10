import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic

/-! An unquantified structural reduction for Erdős 184: all but a forest of
at most `n-1` edges form an even graph. This does not bound its cycle count. -/

namespace E184Research
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

def EvenDegrees (G : SimpleGraph V) : Prop := ∀ v, Even (G.neighborSet v).ncard

theorem forest_size {F : SimpleGraph V} [Fintype F.edgeSet] (h : F.IsAcyclic) :
    F.edgeFinset.card ≤ Fintype.card V - 1 := by
  classical
  cases isEmpty_or_nonempty V with
  | inl he => simp [Subsingleton.elim F ⊥]
  | inr hn =>
    obtain ⟨T, hFT, _, hT⟩ := (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
      (H := F) le_top h
    have hle := Finset.card_le_card (SimpleGraph.edgeFinset_mono hFT)
    have hcard := hT.card_edgeFinset
    omega

theorem even_sup {H K : SimpleGraph V} (hd : Disjoint H K)
    (hH : EvenDegrees H) (hK : EvenDegrees K) : EvenDegrees (H ⊔ K) := by
  intro v
  rw [neighborSet_sup, Set.ncard_union_eq (disjoint_neighborSet.mpr hd v)]
  exact (hH v).add (hK v)

omit [Fintype V] in
theorem even_cycle {H : SimpleGraph V} {u : V} (p : H.Walk u u) (hp : p.IsCycle) :
    EvenDegrees p.toSubgraph.spanningCoe := by
  intro v
  change Even (p.toSubgraph.neighborSet v).ncard
  by_cases hv : v ∈ p.support
  · rw [hp.ncard_neighborSet_toSubgraph_eq_two hv]; decide
  · have hz : p.toSubgraph.neighborSet v = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun w hw ↦ hv (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hw)))
    simp [hz]

/-- Maximize the even subgraph; a cycle in its complement would strictly enlarge it. -/
theorem even_core (G : SimpleGraph V) :
    ∃ K ≤ G, EvenDegrees K ∧ (G \ K).IsAcyclic ∧
      (G \ K).edgeFinset.card ≤ Fintype.card V - 1 := by
  classical
  let P := fun K : SimpleGraph V ↦ K ≤ G ∧ EvenDegrees K
  have hbot : P ⊥ := ⟨bot_le, fun v ↦ by simp⟩
  obtain ⟨K, _, hmax⟩ := Finite.exists_le_maximal hbot
  obtain ⟨hKG, he⟩ : P K := hmax.prop
  suffices ha : (G \ K).IsAcyclic from ⟨K, hKG, he, ha, forest_size ha⟩
  intro u p hp
  let C := p.toSubgraph.spanningCoe
  have hC : C ≤ G \ K := p.toSubgraph.spanningCoe_le
  have hd : Disjoint K C := (disjoint_sdiff_self_right : Disjoint K (G \ K)).mono_right hC
  have hm : P (K ⊔ C) := ⟨sup_le hKG (hC.trans sdiff_le), even_sup hd he (even_cycle p hp)⟩
  have hCK : C ≤ K := le_sup_right.trans (hmax.le_of_ge hm le_sup_left)
  have hzero : C = ⊥ := le_bot_iff.mp (le_inf hCK le_rfl |>.trans hd.le_bot)
  have hadj : C.Adj u p.snd := p.toSubgraph_adj_snd hp.not_nil
  rwa [hzero] at hadj

end E184Research
