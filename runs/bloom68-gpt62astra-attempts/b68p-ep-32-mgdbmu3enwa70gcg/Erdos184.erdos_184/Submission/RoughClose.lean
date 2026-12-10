import Submission.RoughReserve
import Submission.RoughTrim

/-! The greedy closure step. Charge only the connector (not the body of
the path) to the damaged-edge graph. -/

open SimpleGraph Finset
namespace Weighted184.Rough
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {s d L : ℕ}

open Classical in
/-- Main (non-reserve, non-crossing) edges. -/
def mainGraph (D : CutPartition G s) (U : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ U ∧ y ∉ U ∧ D.partition.part x = D.partition.part y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem main_le (D : CutPartition G s) (U : Finset V) : mainGraph D U ≤ G := fun _ _ h => h.1

theorem main_touch_disjoint (D : CutPartition G s) (U : Finset V) :
    Disjoint (mainGraph D U).edgeSet (touching G U).edgeSet := by
  apply Set.disjoint_left.mpr
  intro e
  induction e using Sym2.ind with
  | h x y =>
    intro he hf
    have ha : (mainGraph D U).Adj x y := he
    have hb : (touching G U).Adj x y := hf
    exact hb.2.elim ha.2.1 ha.2.2.1

open Classical in
private theorem supported {D : CutPartition G s} {U : Finset V} {x y : V} (p : (mainGraph D U).Walk x y)
    (hx : x ∉ U) : ∀ z ∈ p.support, z ∉ U ∧ D.partition.part x = D.partition.part z := by
  induction p with
  | nil => simpa using hx
  | cons ha p ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨hx,rfl⟩
    · obtain ⟨hw,he⟩ := ih ha.2.2.1 _ hz
      exact ⟨hw,ha.2.2.2.trans he⟩

private theorem start_outside {D : CutPartition G s} {U : Finset V} {x y : V} (p : (mainGraph D U).Walk x y)
    (hl : 0 < p.length) : x ∉ U := by
  cases p with
  | nil => simp at hl
  | cons ha _ => exact ha.2.1

open Classical in
private theorem damaged (B : SimpleGraph V) (hd : 0 < d) (hc : 2*B.edgeFinset.card ≤ d*d) :
    ∃ Z : Finset V, Z.card ≤ d ∧ ∀ z ∉ Z, B.degree z ≤ d := by
  classical
  let Z := univ.filter fun z => d < B.degree z
  have hb : Z.card * d ≤ d*d := calc
    _ = ∑ _ ∈ Z, d := by simp
    _ ≤ ∑ z ∈ Z, B.degree z := sum_le_sum fun z hz => le_of_lt (mem_filter.mp hz).2
    _ ≤ ∑ z : V, B.degree z := sum_le_sum_of_subset (subset_univ _)
    _ = 2*B.edgeFinset.card := B.sum_degrees_eq_twice_card_edges
    _ ≤ _ := hc
  exact ⟨Z, Nat.le_of_mul_le_mul_right hb hd, fun z hz => le_of_not_gt fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

/-- Works with the ambient classical finite-edge instance as well as the
special empty-edge instance for `⊥`. -/
theorem empty_edges {W : Type*} (h : Fintype (⊥ : SimpleGraph W).edgeSet) :
    @SimpleGraph.edgeFinset W ⊥ h = ∅ := by
  ext e; rw [mem_edgeFinset,edgeSet_bot]; simp

open Classical in
/-- Process one body. `J` is its small connector charge and `E` the ends
left uncovered. For a short path no block or connector is needed. -/
theorem close_one {D : CutPartition G s} {U : Finset V} (serve : Service D U d L) (hd : 0 < d)
    (B : SimpleGraph V) (hc : 2*B.edgeFinset.card ≤ d*d) {a b : V}
    (p : (mainGraph D U).Walk a b) (hp : p.IsPath) :
    ∃ (Q : Blocks V) (J : SimpleGraph V) (E : Finset (Sym2 V)), Packing G Q ∧ Q.card ≤ 1 ∧
      J ≤ touching G U ∧ Disjoint J.edgeSet B.edgeSet ∧ J.edgeFinset.card ≤ L ∧ E.card ≤ 2*d+1 ∧
      used Q ⊆ p.toSubgraph.edgeSet ∪ J.edgeSet ∧ p.toSubgraph.edgeSet ⊆ used Q ∪ ↑E := by
  classical
  obtain ⟨Z,hZ,hdeg⟩ := damaged B hd hc
  by_cases hl : p.length ≤ 2*Z.card+1
  · refine ⟨∅,⊥,p.edges.toFinset,by simp [Packing],by simp,bot_le,by simp [edgeSet_bot],by rw [empty_edges]; simp,?_,by simp [used],?_⟩
    · have h := p.edges.toFinset_card_le.trans_eq p.length_edges; omega
    · intro e he; rw [Walk.edgeSet_toSubgraph] at he; exact Or.inr (List.mem_toFinset.mpr he)
  obtain ⟨x,y,w,hx,hy,hwsub,hw,hlen,hloss⟩ := trim p hp Z (lt_of_not_ge hl)
  have hs := supported w (start_outside w (by omega))
  have hxy := (hs y w.end_mem_support).2
  have hne : x ≠ y := fun h => (show w.length ≠ 0 by omega) ((hw.nil_iff_eq.mpr h).length_eq_zero)
  have hC : 2 ≤ (D.partition.part x).card := one_lt_card.mpr ⟨x,D.partition.mem_part (mem_univ _),y,
    hxy.symm ▸ D.partition.mem_part (mem_univ _),hne⟩
  obtain ⟨q,hq,hqlen,hqs,hfr⟩ := serve B Z hZ hdeg hxy hC hx hy
  let F := w.toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet
  have atom : Atom G F := close_atom w q hw hq (main_le D U) (touching_le G U) hlen (by
    intro z hz hzq
    rcases hqs z hzq with h | h | h
    · exact False.elim ((hs z hz).1 h)
    · exact Or.inr h
    · exact Or.inl h)
  let J := q.toSubgraph.spanningCoe
  have hJ : J.edgeSet = q.toSubgraph.edgeSet := Subgraph.edgeSet_spanningCoe _
  have hJF : J.edgeFinset = q.edges.toFinset := by
    ext e; rw [mem_edgeFinset,hJ,Walk.edgeSet_toSubgraph,List.mem_toFinset]; rfl
  let E := p.edges.toFinset \ w.edges.toFinset
  have hQ : used ({F} : Blocks V) = F := by simp [used]
  have hwp : w.toSubgraph.edgeSet ⊆ p.toSubgraph.edgeSet := by
    simp only [Walk.edgeSet_toSubgraph]; exact hwsub.edges_subset
  refine ⟨{F},J,E,⟨by simpa using atom, by simp⟩,by simp,q.toSubgraph.spanningCoe_le,hJ ▸ hfr,?_,?_,?_,?_⟩
  · rw [hJF]; exact (q.edges.toFinset_card_le.trans_eq q.length_edges).trans hqlen
  · change (p.edges.toFinset \ w.edges.toFinset).card ≤ _
    rw [subpath_loss hwsub hp hw]; omega
  · rw [hQ,hJ]; exact Set.union_subset_union_left _ hwp
  · rw [hQ]; intro e he
    by_cases h : e ∈ w.toSubgraph.edgeSet
    · exact Or.inl (Or.inl h)
    · simp only [Walk.edgeSet_toSubgraph,Walk.mem_edgeSet] at he h
      exact Or.inr (mem_sdiff.mpr ⟨List.mem_toFinset.mpr he, fun hew => h (List.mem_toFinset.mp hew)⟩)

end Weighted184.Rough
