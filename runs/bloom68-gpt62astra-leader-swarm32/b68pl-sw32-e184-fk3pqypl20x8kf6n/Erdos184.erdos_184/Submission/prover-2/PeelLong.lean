import FormalConjecturesUtil
import Submission.CycleSetDecomp

/-! # Trimming all cycles longer than a prescribed cutoff -/

namespace Erdos184.Peel
open SimpleGraph Finset
open scoped Classical

private theorem edgeCount_of_cycle {V : Type*} [DecidableEq V] {G : SimpleGraph V} (c : Cycle G) :
    c.walk.edges.toFinset.card = c.walk.length :=
  (List.toFinset_card_of_nodup c.isCycle.isTrail.edges_nodup).trans c.walk.length_edges

set_option maxHeartbeats 600000 in
/-- All long cycles can be trimmed at a cost of at most the edge count divided by `t+1`. -/
theorem peelLong {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v (w : H.Walk v v), w.IsCycle → w.length ≤ t) ∧
      ∃ D : Finset (G \ H).Subgraph, (∀ S ∈ D, S.coe.Connected ∧ S.coe.IsRegularOfDegree 2) ∧
        IsDecomposition (G \ H) D ∧ D.card * (t+1) ≤ G.edgeFinset.card := by
  classical
  let Good (s : Finset (Sym2 V)) := ∃ c : Cycle G, t < c.walk.length ∧ c.walk.edges.toFinset = s
  let Valid (A : Finset (Finset (Sym2 V))) := (∀ s ∈ A, Good s) ∧
    (A : Set (Finset (Sym2 V))).PairwiseDisjoint id
  let valid := univ.filter Valid
  have hne : valid.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [Valid]⟩⟩
  obtain ⟨A, hA, hmax⟩ := valid.exists_max_image Finset.card hne
  obtain ⟨hgood, hdisj⟩ := (mem_filter.mp hA).2
  let U := A.biUnion id
  have hU : U ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨s, hs, hmem⟩ := mem_biUnion.mp he
    obtain ⟨c, _, rfl⟩ := hgood s hs
    exact mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp hmem))
  let H := G.deleteEdges (U : Set (Sym2 V))
  have hHG : H ≤ G := G.deleteEdges_le _
  have hEU : (G \ H).edgeSet = (U : Set (Sym2 V)) := by
    have h' : (U : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he ↦ mem_edgeFinset.mp (hU he)
    rw [edgeSet_sdiff]
    simp only [H, edgeSet_deleteEdges, Set.sdiff_sdiff_right_self]
    exact Set.inter_eq_right.mpr h'
  refine ⟨H, hHG, ?_, ?_⟩
  · intro v w hw
    by_contra! hl
    let s := w.edges.toFinset
    have hsG : Good s := by
      refine ⟨⟨v, w.mapLe hHG, hw.mapLe _⟩, ?_, ?_⟩
      · simpa using hl
      · simp [s]
    have hsNonempty : s.Nonempty := by
      apply Finset.card_pos.mp
      have hh : s.card = w.length := edgeCount_of_cycle ⟨v,w,hw⟩
      omega
    have hsDisj : Disjoint s U := by
      rw [Finset.disjoint_left]
      intro e he
      have hh := w.edges_subset_edgeSet (List.mem_toFinset.mp he)
      rw [show H.edgeSet = G.edgeSet \ (U : Set _) from edgeSet_deleteEdges _] at hh
      exact hh.2
    have hsSub {z} (hz : z ∈ A) : z ⊆ U := subset_biUnion_of_mem id hz
    have hsA : s ∉ A := by
      intro h
      obtain ⟨e, he⟩ := hsNonempty
      exact disjoint_left.mp hsDisj he (hsSub h he)
    have hVA : Valid (insert s A) := by
      refine ⟨fun z hz ↦ ?_, ?_⟩
      · rcases mem_insert.mp hz with rfl|hz
        · exact hsG
        · exact hgood z hz
      · rw [coe_insert]
        exact hdisj.insert_of_notMem hsA fun z hz ↦ hsDisj.mono_right (hsSub hz)
    have := hmax (insert s A) (mem_filter.mpr ⟨mem_univ _, hVA⟩)
    simp [card_insert_of_notMem hsA] at this
  · have hAcard : A.card*(t+1) ≤ G.edgeFinset.card := by
      calc
        A.card*(t+1) = ∑ _s ∈ A, (t+1) := by simp
        _ ≤ ∑ s ∈ A, s.card := sum_le_sum fun s hs ↦ by
          obtain ⟨c, hl, rfl⟩ := hgood s hs
          rw [edgeCount_of_cycle c]
          exact hl
        _ = U.card := (card_biUnion hdisj).symm
        _ ≤ _ := card_le_card hU
    choose c _ hce using hgood
    let lift (i : A) := c i.val i.prop
    have hL (i : A) : (lift i).walk.edgeSet = (i.val : Set (Sym2 V)) := by
      ext e
      change e ∈ (lift i).walk.edges ↔ e ∈ i.val
      rw [← hce i.val i.prop, List.mem_toFinset]
    have hsub (i : A) : ∀ e ∈ (lift i).walk.edges, e ∈ (G \ H).edgeSet := by
      intro e he
      rw [hEU]
      have hmem : e ∈ (lift i).walk.edgeSet := he
      rw [hL] at hmem
      exact subset_biUnion_of_mem id i.prop hmem
    let c' (i : A) : Cycle (G \ H) := ⟨(lift i).base, (lift i).walk.transfer _ (hsub i),
      (lift i).isCycle.transfer _⟩
    have hCE (i : A) : (c' i).walk.edgeSet = (i.val : Set (Sym2 V)) := by simpa only [c',Walk.edgeSet_transfer] using hL i
    obtain ⟨D, hD₁,hD₂,hD₃⟩ := Erdos184.Tools.decomposition_of_cycleFamily c' (by
      intro i j hij
      rw [hCE, hCE]
      exact Finset.disjoint_coe.mpr (hdisj i.prop j.prop (fun h ↦ hij <| Subtype.ext h))) (by
      rw [hEU]; ext e
      constructor
      · intro he
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
        rw [hCE] at hi
        exact mem_biUnion.mpr ⟨i.val, i.prop, hi⟩
      · intro he
        obtain ⟨s, hs, he⟩ := mem_biUnion.mp he
        exact Set.mem_iUnion.mpr ⟨(⟨s, hs⟩ : A), by rw [hCE]; exact he⟩)
    refine ⟨D, fun S hS ↦ ⟨(hD₁ S hS).1, ?_⟩, hD₂, le_trans (Nat.mul_le_mul_right _ ?_) hAcard⟩
    · convert! (hD₁ S hS).2 using 1
    · simpa only [Fintype.card_coe] using hD₃

end Erdos184.Peel
