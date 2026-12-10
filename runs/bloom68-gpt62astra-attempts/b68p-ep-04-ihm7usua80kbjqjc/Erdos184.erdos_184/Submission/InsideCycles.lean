import Submission.Itinerary

/-! Closing a family of simple requests by loop-erased return walks. -/

namespace EG.InsideConstruction
open SimpleGraph Finset

/-- In opposite orientations, deleting the first vertex of each support
removes a different common endpoint. Thus the appended support is simple
apart from its closure; edge-disjointness makes the append a trail. -/
private theorem cycle_of_paths {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} {q : G.Walk b a} (hp : p.IsPath) (hq : q.IsPath) (hne : a ≠ b)
    (meet : ∀ v ∈ p.support, v ∈ q.support → v = a ∨ v = b)
    (hd : p.edges.Disjoint q.edges) : (p.append q).IsCycle := by
  have noStart {x y : V} {w : G.Walk x y} (hw : w.IsPath) : x ∉ w.support.tail := by
    have h : (x :: w.support.tail).Nodup := by
      simpa only [Walk.cons_tail_support] using hw.support_nodup
    exact (List.nodup_cons.mp h).1
  rw [Walk.isCycle_def, Walk.isTrail_append, Walk.tail_support_append, List.nodup_append']
  refine ⟨⟨hp.isTrail, hq.isTrail, hd⟩, ?_, hp.support_nodup.tail, hq.support_nodup.tail, ?_⟩
  · intro h
    exact hne (Walk.nil_append_iff.mp (Walk.eq_nil_iff_nil.mp h)).1.eq
  · apply List.disjoint_left.mpr
    intro v hvp hvq
    rcases meet v (List.mem_of_mem_tail hvp) (List.mem_of_mem_tail hvq) with rfl | rfl
    · exact noStart hp hvp
    · exact noStart hq hvq

open scoped Classical in
/-- Take the disjoint union of one-atom packs over a finite index set. -/
private theorem pack_atoms {V I : Type*} (E : I → Finset (Sym2 V))
    (atom : ∀ i, Pack (E i) 1) (disj : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (t : Finset I) : Pack (t.biUnion E) t.card := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [biUnion_empty, card_empty] using (Pack.empty (V := V))
  | @insert i t hi ih =>
    rw [biUnion_insert, card_insert_of_notMem hi, Nat.add_comm]
    exact Pack.union (atom i) ih ((disjoint_biUnion_right ..).mpr fun j hj =>
      disj i j (by rintro rfl; exact hi hj))

open scoped Classical in
/-- Each request contributes one cycle. Within `A` their union uses exactly
request edges, even though the original returns need not be simple. -/
theorem closeRequests {V I : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V}
    {W S : Finset V} {k : ℕ} {R : Routers G W S k} {B : Bridges R}
    (P : Requests B I) (Q : Returns G B.A P.a P.b)
    (path : ∀ i, (P.walk i).IsPath) (ends : ∀ i, P.a i ≠ P.b i) :
    ∃ C : Finset (Sym2 V), Pack C (Fintype.card I) ∧ C ⊆ G.edgeFinset ∧
      ∀ e ∈ inside G B.A, e ∈ C ↔ ∃ i, e ∈ (P.walk i).edges.toFinset := by
  classical
  let q (i : I) := (Q.walk i).bypass.reverse
  let X (i : I) := (P.walk i).edges.toFinset
  let Y (i : I) := (q i).edges.toFinset
  have subY (i : I) : Y i ⊆ (Q.walk i).edges.toFinset := by
    intro e he
    apply List.mem_toFinset.mpr
    apply (Q.walk i).edges_bypass_subset_edges
    simpa only [Y, q, List.mem_toFinset, Walk.edges_reverse, List.mem_reverse] using he
  have away (i : I) : Disjoint (inside G B.A) (Y i) := by
    apply Finset.disjoint_left.mpr
    intro e he hy
    obtain ⟨v, hv, hout⟩ := Q.notAA i e (List.mem_toFinset.mp (subY i hy))
    exact hout ((mem_filter.mp he).2 v hv)
  have cross (i j : I) : Disjoint (X i) (Y j) :=
    (away j).mono_left ((P.sub i).trans sdiff_subset)
  let E (i : I) := X i ∪ Y i
  have atom (i : I) : Pack (E i) 1 := by
    have hc : ((P.walk i).append (q i)).IsCycle := by
      apply cycle_of_paths (path i) (Q.walk i).bypass_isPath.reverse (ends i)
      · intro v hp hq
        apply Q.outside i v _ (P.stays i v hp)
        apply (Q.walk i).support_bypass_subset_support
        simpa only [q, Walk.support_reverse, List.mem_reverse] using hq
      · apply List.disjoint_left.mpr
        intro e hp hq
        exact Finset.disjoint_left.mp (cross i i)
          (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hq)
    simpa only [E, X, Y, Walk.edges_append, List.toFinset_append] using Pack.cycle hc
  have disj (i j : I) (h : i ≠ j) : Disjoint (E i) (E j) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨P.disj i j h, cross i j⟩,
      disjoint_union_right.mpr ⟨(cross j i).symm, (Q.disj i j h).mono (subY i) (subY j)⟩⟩
  have inG {a b : V} (w : G.Walk a b) : w.edges.toFinset ⊆ G.edgeFinset :=
    fun _ h => mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp h))
  refine ⟨univ.biUnion E, ?_, ?_, ?_⟩
  · simpa only [card_univ] using pack_atoms E atom disj univ
  · exact biUnion_subset.mpr fun i _ => union_subset (inG (P.walk i)) (inG (q i))
  · intro e he
    constructor
    · intro hC
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hC
      rcases mem_union.mp hi with hx | hy
      · exact ⟨i, hx⟩
      · exact (Finset.disjoint_left.mp (away i) he hy).elim
    · rintro ⟨i, hi⟩
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_union_left _ hi⟩

end EG.InsideConstruction
