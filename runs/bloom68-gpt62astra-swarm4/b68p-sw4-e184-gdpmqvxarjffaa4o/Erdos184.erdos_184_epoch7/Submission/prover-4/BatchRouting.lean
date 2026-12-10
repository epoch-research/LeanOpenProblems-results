import Submission.LegAux
import Submission.LowRouter

/-! # Sequential routing of the low-edge batches -/

open SimpleGraph Finset Erdos184.Core

namespace EG.Low

universe u v w

/-- Fill a finite list of dependent requests, permitting the choice for a fresh
request to avoid all previously consumed resources. -/
private theorem select_sequential {ι : Type*} {E : Type*} {β : ι → Type*} [DecidableEq E]
    (P : ∀ i, β i → Prop) (resources : ∀ i, β i → Finset E) (init : ∀ i, β i)
    (s : Finset ι)
    (new : ∀ (T : Finset ι), T ⊆ s → ∀ (f : ∀ j, β j), (∀ i ∈ T, P i (f i)) →
      ∀ i ∈ s, i ∉ T → ∃ a, P i a ∧ Disjoint (resources i a) (T.biUnion (fun j ↦ resources j (f j)))) :
    ∃ f : ∀ i, β i, (∀ i ∈ s, P i (f i)) ∧
      (s : Set ι).PairwiseDisjoint (fun i ↦ resources i (f i)) := by
  classical
  suffices bulk : ∀ t : Finset ι, t ⊆ s → ∃ f : ∀ i, β i, (∀ i ∈ t, P i (f i)) ∧
      (t : Set ι).PairwiseDisjoint (fun i ↦ resources i (f i)) from bulk s Subset.rfl
  intro t; induction t using Finset.induction_on with
  | empty => intro _; exact ⟨init, by simp, by simp⟩
  | @insert i t hi ih =>
    intro hts
    have htt := (Finset.insert_subset_iff.mp hts).2
    obtain ⟨f,hf,hd⟩ := ih htt
    obtain ⟨a,ha,had⟩ := new t htt f hf i (hts (mem_insert_self ..)) hi
    let g := Function.update f i a
    have hgf {j : ι} (hj : j ∈ t) : g j=f j := Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
    have hgi : g i=a := Function.update_self ..
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · rwa [hgi]
      · rw [hgf h]; exact hf j h
    · intro j hj l hl hne
      change j ∈ insert i t at hj
      change l ∈ insert i t at hl
      change Disjoint (resources j (g j)) (resources l (g l))
      rcases mem_insert.mp hj with rfl | hjin <;> rcases mem_insert.mp hl with rfl | hlin
      · exact (hne rfl).elim
      · rw [hgi,hgf hlin]; exact had.mono_right (subset_biUnion_of_mem (fun j ↦ resources j (f j)) hlin)
      · rw [hgf hjin,hgi]; exact (had.mono_right (subset_biUnion_of_mem (fun j ↦ resources j (f j)) hjin)).symm
      · rw [hgf hjin,hgf hlin]; exact hd hjin hlin hne

variable {V : Type u} {κ : Type v} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {S L R : Finset V} {tag : V → κ} {r : ℕ}

/-- Useful guarantees for a full routed batch. -/
structure Batch.Ready (b : Batch V) (G : SimpleGraph V) (R : Finset V) (r : ℕ)
    (p : b.Routes G) : Prop where
  path : ∀ i, (p i).IsPath
  length_le : ∀ i, (p i).length ≤ 3*r^44
  interiors : ∀ i x, x ∈ (p i).support.tail.dropLast → x ∈ R
  nodirect : ∀ i, s((b.leg i).c, (b.leg (b.next i)).a) ∉ (p i).edges
  disjoint : Pairwise (fun i j ↦ Disjoint (p i).support.tail.dropLast.toFinset (p j).support.tail.dropLast.toFinset)

private theorem route_batch (hA : Available G S R tag r) {b : Batch V} (hv : b.Valid G S L tag)
    (hcount : b.count ≤ r^886) (U : Finset (Sym2 V))
    (hU : U.card ≤ 4 * Fintype.card V * r^846 * r^44)
    (hdegree : ∀ x ∈ S, (usedNeighbors R U x).card ≤ 3*r^904) :
    ∃ p : b.Routes G, b.Ready G R r p ∧ Disjoint (b.auxEdges p) U := by
  let β (i : Fin b.count) := G.Walk (b.leg i).c (b.leg (b.next i)).a
  let good (i : Fin b.count) (p : β i) := p.IsPath ∧ p.length ≤ 3*r^44 ∧
    (∀ x ∈ p.support.tail.dropLast, x ∈ R) ∧ Disjoint p.edges.toFinset (insert s((b.leg i).c,(b.leg (b.next i)).a) U)
  let use (i : Fin b.count) (p : β i) := p.support.tail.dropLast.toFinset
  have choose_one (i : Fin b.count) (W : Finset V) (hW : W.card ≤ 4*r^886*r^44) :
      ∃ p : β i, good i p ∧ Disjoint (use i p) W := by
    have hc := (hv.1 i).2.2.1
    have ha := (hv.1 (b.next i)).1
    obtain ⟨p,hp,hlen,hint,hd⟩ := hA _ hc _ ha (hv.2.2 i) (hv.c_ne_a i (b.next i)) U W hU hW
      (hdegree _ hc) (hdegree _ ha)
    refine ⟨p,⟨hp,hlen,fun x hx ↦ (mem_sdiff.mp (hint x hx)).1,hd⟩,?_⟩
    exact Finset.disjoint_left.mpr fun {x} hx ↦ (mem_sdiff.mp (hint _ (List.mem_toFinset.mp hx))).2
  have initial : ∀ i, Nonempty (β i) := fun i ↦ ⟨(choose_one i ∅ (by simp)).choose⟩
  obtain ⟨p,hp,hdis⟩ := select_sequential good use (fun i ↦ (initial i).some) univ (by
    intro T _ f hf i _ _
    apply choose_one
    have h := card_biUnion_le_card_mul T (fun j ↦ use j (f j)) (3*r^44) (by
      intro j hj
      apply (List.toFinset_card_le _).trans
      simp only [List.length_dropLast, List.length_tail, Walk.length_support]
      have := (hf j hj).2.1; omega)
    have hc : T.card ≤ b.count := (card_le_univ _).trans_eq (Fintype.card_fin _)
    calc
      _ ≤ T.card * (3*r^44) := h
      _ ≤ r^886 * (3*r^44) := Nat.mul_le_mul_right _ (hc.trans hcount)
      _ ≤ 4*r^886*r^44 := by nlinarith only [Nat.zero_le (r^886*r^44)])
  have h i := hp i (mem_univ i)
  refine ⟨p,⟨fun i ↦ (h i).1,fun i ↦ (h i).2.1,fun i ↦ (h i).2.2.1,?_,?_⟩,?_⟩
  · intro i he
    exact Finset.disjoint_left.mp (h i).2.2.2 (List.mem_toFinset.mpr he) (mem_insert_self ..)
  · exact fun {i j} hne ↦ hdis (mem_univ i) (mem_univ j) hne
  · apply Finset.disjoint_left.mpr
    intro e he heU
    obtain ⟨i,hi⟩ := Batch.mem_auxEdges.mp he
    exact Finset.disjoint_left.mp (h i).2.2.2 (List.mem_toFinset.mpr hi) (mem_insert_of_mem heU)

/-- Route a whole low leg plan, spending auxiliary edges only once across batches. -/
theorem route_batches {n : ℕ} (bs : Fin n → Batch V) (hA : Available G S R tag r)
    (hSR : Disjoint S R) (hv : ∀ t, (bs t).Valid G S L tag)
    (hcount : ∀ t, (bs t).count ≤ r^886)
    (htotal : ∑ t, (bs t).count ≤ Fintype.card V * r^846)
    (hload : ∀ x ∈ S, ∑ t, ((bs t).endIndices x).card ≤ r^904) :
    ∃ p : ∀ t, (bs t).Routes G,
      (∀ t, (bs t).Ready G R r (p t)) ∧ Pairwise (fun i j ↦ Disjoint ((bs i).auxEdges (p i)) ((bs j).auxEdges (p j))) := by
  have ini (t : Fin n) : Nonempty ((bs t).Routes G) :=
    ⟨(route_batch hA (hv t) (hcount t) ∅ (by simp) (by intro x _; simp [usedNeighbors])).choose⟩
  obtain ⟨p,hp,hdis⟩ := select_sequential (fun t p ↦ (bs t).Ready G R r p)
    (fun t p ↦ (bs t).auxEdges p) (fun t ↦ (ini t).some) univ (by
    intro T _ f hf i _ _
    apply route_batch hA (hv i) (hcount i)
    · have h := Batch.card_accum_aux_le T bs f ∅ (fun t ht ↦ (hf t ht).length_le)
      rw [empty_union, card_empty, zero_add] at h
      have ht : ∑ t ∈ T, (bs t).count ≤ Fintype.card V * r^846 :=
        (sum_le_univ_sum_of_nonneg (s := T) (fun t ↦ Nat.zero_le ((bs t).count))).trans htotal
      calc
        _ ≤ _ := h
        _ ≤ (Fintype.card V * r^846) * (3*r^44) := Nat.mul_le_mul_right _ ht
        _ ≤ 4 * Fintype.card V * r^846 * r^44 := by nlinarith only [Nat.zero_le (Fintype.card V*r^846*r^44)]
    · intro x hx
      have h := Batch.neighbors_accum_aux_le T bs f R ∅ (fun t _ ↦ hv t) hSR
        (fun t ht ↦ (hf t ht).path) (fun t ht ↦ (hf t ht).interiors) hx
      rw [empty_union] at h
      simp at h
      have hT : (∑ t ∈ T, ((bs t).endIndices x).card) ≤ r^904 :=
        (sum_le_univ_sum_of_nonneg (s := T) (fun t ↦ Nat.zero_le _)).trans (hload x hx)
      rw [usedNeighbors_eq_filter]
      simp only [mem_biUnion, Batch.mem_auxEdges]
      exact (h.trans hT).trans (show r^904 ≤ 3*r^904 by omega))
  exact ⟨p,fun t ↦ hp t (mem_univ t), fun {i j} hne ↦ hdis (mem_univ i) (mem_univ j) hne⟩

end EG.Low
