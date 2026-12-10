import Submission.JobDefs
import Submission.Router184Forbidden

/-! # Disjoint per-pool edge accounts for job realization -/

namespace EG184.Routing.Realization

open RouterConstruction (mem_used_adj)

variable {V I : Type*} [Fintype I]

abbrev Family (I V : Type*) := I → Col → Finset (Sym2 V)

def total (F : Family I V) : Multiset (Sym2 V) := ∑ i, ∑ c, (F i c).val

/-- Only degrees *outside* a pool's routing label have to be kept small.
The size bound does not need a factor for the number of cores: a job has
at most one request in any given pool. -/
structure Ledger (H : Family I V) (lab : V → Label) (s : ℕ) (J : Multiset (Job I V))
    (F : Family I V) : Prop where
  sub : ∀ i c, F i c ⊆ H i c
  size : ∀ i c, (F i c).card ≤ J.card * s^130
  load : open scoped Classical in ∀ i c v, lab v ≠ (c,true) → (adj (F i c) v).card ≤ (bills J).count v

variable {H F G : Family I V} {lab : V → Label} {s : ℕ} {J K : Multiset (Job I V)}

theorem Ledger.empty : Ledger H lab s 0 (fun _ _ ↦ ∅) := by
  classical
  constructor <;> simp [adj, bills]

/-- The union must be disjoint *within* each cell. Separation between
cells is needed only when finally collecting their edges. -/
def merge (F G : Family I V) (hd : ∀ i c, Disjoint (F i c) (G i c)) : Family I V :=
  fun i c ↦ (F i c).disjUnion (G i c) (hd i c)

theorem total_merge (hd : ∀ i c, Disjoint (F i c) (G i c)) :
    total (merge F G hd) = total F + total G := by
  simp only [total, merge, Finset.disjUnion_val, Finset.sum_add_distrib]

omit [Fintype I] in
private theorem degree_merge_le (hd : ∀ i c, Disjoint (F i c) (G i c)) (i : I) (c : Col) (v : V) :
    (adj (merge F G hd i c) v).card ≤ (adj (F i c) v).card + (adj (G i c) v).card := by
  classical
  apply le_trans _ (Finset.card_union_le ..)
  apply Finset.card_le_card
  intro w hw
  obtain ⟨he, hn⟩ := mem_used_adj.mp hw
  rcases Finset.mem_disjUnion.mp he with h | h
  · exact Finset.mem_union_left _ (mem_used_adj.mpr ⟨h, hn⟩)
  · exact Finset.mem_union_right _ (mem_used_adj.mpr ⟨h, hn⟩)

theorem Ledger.add (hF : Ledger H lab s J F) (hG : Ledger H lab s K G)
    (hd : ∀ i c, Disjoint (F i c) (G i c)) : Ledger H lab s (J + K) (merge F G hd) := by
  classical
  constructor
  · intro i c e he
    exact (Finset.mem_disjUnion.mp he).elim (fun heF ↦ hF.sub i c heF) (fun heG ↦ hG.sub i c heG)
  · intro i c
    simpa only [merge, Finset.card_disjUnion, Multiset.card_add, Nat.add_mul] using
      Nat.add_le_add (hF.size i c) (hG.size i c)
  · intro i c v hv
    apply (degree_merge_le hd i c v).trans
    simpa only [bills, Multiset.add_bind, Multiset.count_add] using
      Nat.add_le_add (hF.load i c v hv) (hG.load i c v hv)

/-- The sum of the cells is itself a finset's value: different cells are
subsets of disjoint pools, so collecting them does not deduplicate any edge. -/
theorem Ledger.collect {C : I → Finset V} {E : Finset (Sym2 V)} (h : Ledger H lab s J F)
    (hp : Pools E C H s) : ∃ A : Finset (Sym2 V), A ⊆ poolEdges H ∧ A.val = total F := by
  classical
  let f (k : I × Col) := F k.1 k.2
  have hd : (↑(Finset.univ : Finset (I × Col)) : Set _).PairwiseDisjoint f := by
    intro k _ l _ hkl
    exact (hp.disjoint k.1 l.1 k.2 l.2 hkl).mono (h.sub ..) (h.sub ..)
  refine ⟨Finset.univ.disjiUnion f hd, ?_, ?_⟩
  · intro e he
    obtain ⟨⟨i,c⟩, _, hm⟩ := Finset.mem_disjiUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_univ _, h.sub i c hm⟩⟩
  · change (∑ k : I × Col, (f k).val) = total F
    exact Fintype.sum_prod_type _

end EG184.Routing.Realization
