import Submission.RoughClose
import Submission.Assembly

/-! Iterating the closer with at most one block per input path. The ledger
keeps only edges of previous connectors, so it stays small even when the
paths themselves cover a quadratic number of edges. -/

open SimpleGraph Finset
namespace Weighted184.Rough
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s d L m : ℕ}
variable {D : CutPartition G s} {U : Finset V} {a b : Fin m → V}

private def bodies (p : ∀ i, (mainGraph D U).Walk (a i) (b i)) (S : Finset (Fin m)) : Set (Sym2 V) :=
  ⋃ i ∈ S, (p i).toSubgraph.edgeSet

private lemma bodies_sub (p : ∀ i, (mainGraph D U).Walk (a i) (b i)) (S : Finset (Fin m)) :
    bodies p S ⊆ (mainGraph D U).edgeSet := Set.iUnion₂_subset fun i _ => (p i).toSubgraph.edgeSet_subset

open Classical in
private theorem partial_pack (serve : Service D U d L) (hd : 0 < d) (hc : 2*(m*L) ≤ d*d)
    (p : ∀ i, (mainGraph D U).Walk (a i) (b i)) (hp : ∀ i, (p i).IsPath)
    (hdis : ∀ i j, i ≠ j → Disjoint (p i).toSubgraph.edgeSet (p j).toSubgraph.edgeSet) (S : Finset (Fin m)) :
    ∃ (P : Blocks V) (B : SimpleGraph V) (E : Finset (Sym2 V)), Packing G P ∧ P.card ≤ S.card ∧
      B ≤ touching G U ∧ B.edgeFinset.card ≤ S.card*L ∧ E.card ≤ S.card*(2*d+1) ∧
      used P ⊆ bodies p S ∪ B.edgeSet ∧ bodies p S ⊆ used P ∪ ↑E := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨∅,⊥,∅,by simp [Packing],by simp,bot_le,by simp [empty_edges],by simp,by simp [used],by simp [bodies]⟩
  | @insert i S hi ih =>
    obtain ⟨P,B,E,hP,hcard,hB,hBc,hEc,hpaid,hcov⟩ := ih
    have hSm : S.card ≤ m := by simpa using S.card_le_univ
    obtain ⟨Q,J,F,hQ,hQc,hJ,hJB,hJc,hFc,ht,hcover⟩ := close_one serve hd B
      ((Nat.mul_le_mul_left _ (hBc.trans (Nat.mul_le_mul_right _ hSm))).trans hc) (p i) (hp i)
    have hMb := main_touch_disjoint D U
    have hMR := Set.disjoint_left.mp hMb
    have hdPQ : Disjoint (used P) (used Q) := by
      apply Set.disjoint_left.mpr
      intro e heP heQ
      rcases hpaid heP with heM | heB
      · rcases ht heQ with hpi | heJ
        · obtain ⟨j,hj,hej⟩ := Set.mem_iUnion₂.mp heM
          exact Set.disjoint_left.mp (hdis i j (fun h => hi (h ▸ hj))) hpi hej
        · exact hMR (bodies_sub p S heM) (edgeSet_mono hJ heJ)
      · rcases ht heQ with hpi | heJ
        · exact hMR ((p i).toSubgraph.edgeSet_subset hpi) (edgeSet_mono hB heB)
        · exact Set.disjoint_left.mp hJB heJ heB
    have hei : bodies p (insert i S) = (p i).toSubgraph.edgeSet ∪ bodies p S := by simp [bodies]
    refine ⟨P ∪ Q,B ⊔ J,E ∪ F,assembly_packing_union hP hQ hdPQ,?_,sup_le hB hJ,?_,?_,?_,?_⟩
    · rw [card_insert_of_notMem hi]
      exact (card_union_le ..).trans (Nat.add_le_add hcard hQc)
    · have hs (h : Fintype (B ⊔ J).edgeSet) : @SimpleGraph.edgeFinset V (B ⊔ J) h = B.edgeFinset ∪ J.edgeFinset := by
        ext e; simp only [mem_union,mem_edgeFinset,edgeSet_sup,Set.mem_union]
      rw [card_insert_of_notMem hi, Nat.succ_mul,hs]
      exact (card_union_le ..).trans (Nat.add_le_add hBc hJc)
    · rw [card_insert_of_notMem hi, Nat.succ_mul]
      exact (card_union_le ..).trans (Nat.add_le_add hEc hFc)
    · rw [assembly_used_union,hei,edgeSet_sup]
      intro e he
      rcases he with he|he
      · exact (hpaid he).imp Or.inr Or.inl
      · exact (ht he).imp Or.inl Or.inr
    · rw [assembly_used_union,hei,coe_union]
      intro e he
      rcases he with he|he
      · exact (hcover he).imp Or.inr Or.inr
      · exact (hcov he).imp Or.inl Or.inl

open Classical in
/-- Combine the unchanged closed blocks with the cycles obtained from the
open paths. Only `m (2d+1)` of the main edges may remain. -/
theorem pack_main (serve : Service D U d L) (hd : 0 < d) (hc : 2*(m*L) ≤ d*d)
    (P : Blocks V) (p : ∀ i, (mainGraph D U).Walk (a i) (b i)) (hP : Packing (mainGraph D U) P)
    (hp : ∀ i, (p i).IsPath) (hf : ∀ i, Disjoint (p i).toSubgraph.edgeSet (used P))
    (hdis : ∀ i j, i ≠ j → Disjoint (p i).toSubgraph.edgeSet (p j).toSubgraph.edgeSet)
    (hcov : ∀ e ∈ (mainGraph D U).edgeSet, e ∈ used P ∨ ∃ i, e ∈ (p i).toSubgraph.edgeSet) :
    ∃ (Q : Blocks V) (E : Finset (Sym2 V)), Packing G Q ∧ Q.card ≤ P.card + m ∧ E.card ≤ m*(2*d+1) ∧
      (mainGraph D U).edgeSet ⊆ used Q ∪ ↑E := by
  classical
  obtain ⟨Q,B,E,hQ,hQc,hB,_,hEc,hpart,hcover⟩ := partial_pack serve hd hc p hp hdis univ
  have hdPQ : Disjoint (used P) (used Q) := by
    apply Set.disjoint_left.mpr
    intro e he heQ
    rcases hpart heQ with h|h
    · obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp h
      exact Set.disjoint_left.mp (hf i) hi he
    · exact Set.disjoint_left.mp (main_touch_disjoint D U) (used_sub hP he) (edgeSet_mono hB h)
  refine ⟨P ∪ Q,E,assembly_packing_union (assembly_packing_mono (main_le D U) hP) hQ hdPQ,
    (card_union_le ..).trans (Nat.add_le_add_left (by simpa using hQc) _),by simpa using hEc,?_⟩
  rw [assembly_used_union]
  intro e he
  rcases hcov e he with h | ⟨i,hi⟩
  · exact Or.inl (Or.inl h)
  · exact (hcover (Set.mem_iUnion₂.mpr ⟨i,mem_univ _,hi⟩)).imp_left Or.inr

end Weighted184.Rough
