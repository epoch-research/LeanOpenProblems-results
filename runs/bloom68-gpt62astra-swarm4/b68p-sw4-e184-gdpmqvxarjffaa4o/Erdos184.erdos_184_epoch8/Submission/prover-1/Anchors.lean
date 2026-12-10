import Submission.RichDefs

/-!
# Allocating entry edges to fragment endpoints

Each endpoint *occurrence* chooses an outlet. Choices must differ at a common source
(to preserve edge multiplicities) and at opposite ends of a fragment (to give two
routing terminals). No disjointness between the full outlet sets is needed.
-/

namespace EG.Rich
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]
variable {S U B : Finset V} {E : Finset (Sym2 V)} {G : SimpleGraph V}
  {P : Finpartition S} {r load : ℕ}

/-- Two routing terminals per fragment, with exact joint budgets for entry edges
and terminal occurrences. All lists are in fragment-index order. -/
structure Anchors (w : FragsOn U E) (Q : Ports G P B r load) where
  a : Fin w.frags.length → V
  b : Fin w.frags.length → V
  a_mem : ∀ i, a i ∈ Q.outlets w.frags[i].src
  b_mem : ∀ i, b i ∈ Q.outlets w.frags[i].dst
  ne : ∀ i, a i ≠ b i
  edges_le : (↑((List.finRange w.frags.length).flatMap fun i ↦
    [s(w.frags[i].src, a i), s(w.frags[i].dst, b i)]) : Multiset (Sym2 V)) ≤ Q.edges.val
  count_le : ∀ v, ((List.finRange w.frags.length).flatMap fun i ↦ [a i, b i]).count v ≤ load

/- Choosing distinct outlets on conflicting occurrences. -/

/-- Greedy list choice: when inserting `k`, forbid the choices of its already processed
neighbors. `initial` gives a total function even when the list or the vertex type is empty. -/
private theorem greedyOn {ι : Type*} [DecidableEq ι] (initial : ι → V)
    (options : ι → Finset V) (near : ι → Finset ι)
    (hsymm : ∀ i j, j ∈ near i → i ∈ near j)
    (hroom : ∀ i, (near i).card < (options i).card) (D : List ι) (hD : D.Nodup) :
    ∃ f : ι → V, (∀ i ∈ D, f i ∈ options i) ∧
      ∀ i ∈ D, ∀ j ∈ D, j ∈ near i → i ≠ j → f i ≠ f j := by
  induction D with
  | nil => exact ⟨initial, by simp, by simp⟩
  | cons k D ih =>
    obtain ⟨hk, hD⟩ := List.nodup_cons.mp hD
    obtain ⟨f, hmem, hsep⟩ := ih hD
    let past := (near k).filter (· ∈ D)
    have hcard : (past.image f).card < (options k).card :=
      (card_image_le.trans (card_filter_le _ _)).trans_lt (hroom k)
    obtain ⟨y, hy, hnew⟩ := exists_mem_notMem_of_card_lt_card hcard
    let g := Function.update f k y
    have gk : g k = y := Function.update_self ..
    have gold (j : ι) (hj : j ∈ D) : g j = f j :=
      Function.update_of_ne (fun h : j = k ↦ hk (h ▸ hj)) y f
    have fresh (j : ι) (hj : j ∈ D) (hnear : j ∈ near k) : g k ≠ g j := by
      rw [gk, gold j hj]
      exact fun h ↦ hnew (h ▸ mem_image_of_mem f (mem_filter.mpr ⟨hnear, hj⟩))
    refine ⟨g, ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · rwa [gk]
      · rw [gold i hi]; exact hmem i hi
    · intro i hi j hj hnear hij
      rcases List.mem_cons.mp hi with rfl | hiD
      · rcases List.mem_cons.mp hj with rfl | hjD
        · exact (hij rfl).elim
        · exact fresh j hjD hnear
      · rcases List.mem_cons.mp hj with rfl | hjD
        · exact (fresh i hiD (hsymm _ _ hnear)).symm
        · rw [gold i hiD, gold j hjD]; exact hsep i hiD j hjD hnear hij

/-- A `false` slot is a source stub; a `true` slot is a destination stub. -/
private def slots (n : ℕ) : List (Fin n × Bool) := List.finRange n ×ˢ [false, true]

private theorem nodup_slots (n : ℕ) : (slots n).Nodup :=
  (List.nodup_finRange n).product (by simp)

private theorem mem_slots {n : ℕ} (q : Fin n × Bool) : q ∈ slots n := by
  rcases q with ⟨i, b⟩
  cases b <;> simp [slots, List.mem_finRange]

private theorem map_slots {n : ℕ} {α : Type*} (f : Fin n × Bool → α) :
    (slots n).map f = (List.finRange n).flatMap fun i ↦ [f (i, false), f (i, true)] :=
  List.map_flatMap

/-- Counting a mapped slot list counts the entire fiber, since the list enumerates
all slots exactly once. Used for both the stub bound and the anchor bound. -/
private theorem card_slot_fiber {n : ℕ} (f : Fin n × Bool → V) (v : V) :
    (univ.filter fun q ↦ f q = v).card = ((slots n).map f).count v := by
  have hall : (slots n).toFinset = univ := eq_univ_of_forall fun q ↦ List.mem_toFinset.mpr (mem_slots q)
  rw [← hall, (nodup_slots n).card_eq_countP, List.count_eq_countP, List.countP_map]
  simp only [Function.comp_def, beq_eq_decide]

/-- The conflicts of a slot consist of the fiber of its source (size at most two,
including itself) and its mate. Thus four outlets always suffice. -/
private theorem chooseSlots {n : ℕ} (x : Fin n × Bool → V) (outlets : V → Finset V)
    (hfour : ∀ q, 4 ≤ (outlets (x q)).card) (hstubs : ∀ v, ((slots n).map x).count v ≤ 2) :
    ∃ c : Fin n × Bool → V, (∀ q, c q ∈ outlets (x q)) ∧
      (∀ i, c (i, false) ≠ c (i, true)) ∧
      ∀ ⦃i j⦄, x i = x j → c i = c j → i = j := by
  let mate (q : Fin n × Bool) := (q.1, !q.2)
  let near (q : Fin n × Bool) := insert (mate q) (univ.filter fun j ↦ x j = x q)
  have hsymm (i j : Fin n × Bool) (h : j ∈ near i) : i ∈ near j := by
    rcases mem_insert.mp h with rfl | h
    · exact mem_insert.mpr (.inl (by simp [mate]))
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.symm⟩)
  have hroom (i : Fin n × Bool) : (near i).card < (outlets (x i)).card := by
    have h := (card_slot_fiber x (x i)).le.trans (hstubs (x i))
    exact (card_insert_le _ _).trans_lt (by have := hfour i; omega)
  obtain ⟨c, hc, hsep⟩ := greedyOn x (fun i ↦ outlets (x i)) near hsymm hroom (slots n) (nodup_slots n)
  have sep {i j : Fin n × Bool} (hnear : j ∈ near i) (hij : i ≠ j) : c i ≠ c j :=
    hsep i (mem_slots i) j (mem_slots j) hnear hij
  refine ⟨c, fun q ↦ hc q (mem_slots q), fun i ↦ sep (mem_insert_self ..) (by simp), ?_⟩
  intro i j hx hc'
  by_contra hij
  exact sep (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hx.symm⟩)) hij hc'

omit [DecidableEq V] in
/-- An entry edge is oriented unambiguously by its end outside the pool. -/
private theorem injective_entries {ι : Type*} (x c : ι → V) (hout : ∀ i, x i ∉ B)
    (hin : ∀ i, c i ∈ B) (hfresh : ∀ ⦃i j⦄, x i = x j → c i = c j → i = j) :
    Function.Injective (fun i ↦ s(x i, c i)) := by
  intro i j h
  rcases Sym2.eq_iff.mp h with ⟨hx, hc⟩ | ⟨h, _⟩
  · exact hfresh hx hc
  · exact (hout i (h ▸ hin j)).elim

/-- Allocate two distinct anchors to every fragment. The only multiplicity assumption
on fragment endpoints is `w.stub_le`; distinct fragments may share endpoints and anchors. -/
theorem allocateAnchors (Q : Ports G P B r load) (hWr : 4 ≤ r) (hU : U ⊆ S \ B)
    (w : FragsOn U E) : Nonempty (Anchors w Q) := by
  let p (i : Fin w.frags.length) := w.frags[i]
  let x (q : Fin w.frags.length × Bool) := bif q.2 then (p q.1).dst else (p q.1).src
  have hx (q : Fin w.frags.length × Bool) : x q ∈ S \ B := by
    rcases q with ⟨i, b⟩
    apply hU
    apply w.onVertices (p i) (List.get_mem _ _)
    cases b <;> simp [x, Frag.seq]
  have hxlist : (slots w.frags.length).map x = w.frags.flatMap Frag.stubs := by
    rw [map_slots]
    exact (List.flatMap_map w.frags.get Frag.stubs _).symm.trans
      (congrArg (List.flatMap Frag.stubs) (List.map_get_finRange w.frags))
  obtain ⟨c, hc, hpair, hfresh⟩ := chooseSlots x Q.outlets
    (fun i ↦ hWr.trans_eq (Q.card_eq _ (hx i)).symm)
    (fun v ↦ by rw [hxlist]; exact w.stub_le v)
  let edge (q : Fin w.frags.length × Bool) := s(x q, c q)
  have he : Function.Injective edge := injective_entries x c
    (fun i ↦ (mem_sdiff.mp (hx i)).2)
    (fun i ↦ (mem_inter.mp (Q.enters _ (hx i) _ (hc i)).1).2) hfresh
  refine ⟨⟨fun i ↦ c (i, false), fun i ↦ c (i, true), fun i ↦ hc (i, false),
    fun i ↦ hc (i, true), hpair, ?_, ?_⟩⟩
  · change (↑((List.finRange _).flatMap fun i ↦ [edge (i, false), edge (i, true)]) :
        Multiset (Sym2 V)) ≤ Q.edges.val
    rw [← map_slots edge]
    apply (Multiset.le_iff_subset (Multiset.coe_nodup.mpr ((nodup_slots _).map he))).mpr
    intro e hmem
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hmem)
    exact mem_biUnion.mpr ⟨x q, hx q, mem_image_of_mem (fun v ↦ s(x q, v)) (hc q)⟩
  · intro v
    rw [← map_slots c, ← card_slot_fiber]
    -- Slots colored `v` inject into its contributing sources, by freshness at each source.
    refine (card_le_card_of_injOn x ?_ ?_).trans (Q.load_le v)
    · intro i hi
      exact mem_filter.mpr ⟨hx i, (mem_filter.mp hi).2 ▸ hc i⟩
    · intro i hi j hj hij
      exact hfresh hij ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

variable {w : FragsOn U E} {Q : Ports G P B r load}

/-- The concatenated list of unordered entry edges is simple, before any deduplication. -/
theorem Anchors.edges_nodup (A : Anchors w Q) :
    ((List.finRange w.frags.length).flatMap fun i ↦
      [s(w.frags[i].src, A.a i), s(w.frags[i].dst, A.b i)]).Nodup :=
  Multiset.coe_nodup.mp (Multiset.nodup_of_le A.edges_le Q.edges.nodup)

/-- The same load budget for routing from the destination anchor back to the source anchor. -/
theorem Anchors.count_le_swap (A : Anchors w Q) (v : V) :
    ((List.finRange w.frags.length).flatMap fun i ↦ [A.b i, A.a i]).count v ≤ load := by
  have h := List.Perm.flatMap_left (List.finRange w.frags.length)
    (f := fun i ↦ [A.b i, A.a i]) (g := fun i ↦ [A.a i, A.b i])
    (fun i _ ↦ List.Perm.swap (A.a i) (A.b i) [])
  exact (h.count_eq v).le.trans (A.count_le v)

end EG.Rich
