import Submission.LegTypes

/-!
# Closing a routed batch of legs

Starting at `cᵢ`, traverse route `i`, then the *next* leg. The list of vertices
added by this walk (its support without the starting vertex) is precisely the
interior of route `i` followed by the three vertices of the next leg. These
lists are nodup and pairwise disjoint, even for a batch of one leg.
-/

open SimpleGraph Finset

namespace EG.Low.Batch

universe u v
variable {V : Type u} {K : Type v} {G : SimpleGraph V} {S L R : Finset V}
  {tag : V → K} {b : Batch V}

/-- The routes needed to close this particular cyclic batch in `G`. -/
abbrev Routes (b : Batch V) (G : SimpleGraph V) :=
  ∀ i : Fin b.count, G.Walk (b.leg i).c (b.leg (b.next i)).a

/-- Edges spent on the routes, excluding the legs themselves from the definition. -/
def auxEdges [DecidableEq V] (b : Batch V) (p : b.Routes G) : Finset (Sym2 V) :=
  univ.biUnion (fun i ↦ (p i).edges.toFinset)

@[simp] theorem mem_auxEdges [DecidableEq V] {p : b.Routes G} {e : Sym2 V} :
    e ∈ b.auxEdges p ↔ ∃ i, e ∈ (p i).edges := by simp [auxEdges]

theorem next_injective (b : Batch V) : Function.Injective b.next := by
  intro i j h
  have h' : i.val + 1 ≡ j.val + 1 [MOD b.count] := congrArg Fin.val h
  apply Fin.ext
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using
    Nat.ModEq.add_right_cancel' 1 h'

theorem next_surjective (b : Batch V) : Function.Surjective b.next :=
  Finite.surjective_of_injective b.next_injective

theorem Valid.eq_of_mem_foot (h : b.Valid G S L tag) {i j : Fin b.count} {x : V}
    (hi : x ∈ (b.leg i).foot) (hj : x ∈ (b.leg j).foot) : i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (h.2.1 hne) hi hj

/-- No route is trivial, including the return route when `count = 1`. -/
theorem Valid.c_ne_a (h : b.Valid G S L tag) (i j : Fin b.count) :
    (b.leg i).c ≠ (b.leg j).a := by
  intro he
  have hij : i = j := h.eq_of_mem_foot (x := (b.leg i).c)
    (by simp [Leg.foot]) (by simp [he, Leg.foot])
  subst j
  exact (h.1 i).2.2.2.1 he.symm

theorem Valid.notMem_foot_of_mem_R (h : b.Valid G S L tag) (hSR : Disjoint S R)
    (hLR : Disjoint L R) {x : V} (hx : x ∈ R) (i : Fin b.count) : x ∉ (b.leg i).foot := by
  obtain ⟨ha, hb, hc, _⟩ := h.1 i
  simp only [Leg.foot, mem_insert, mem_singleton]
  rintro (rfl | rfl | rfl)
  · exact Finset.disjoint_left.mp hSR ha hx
  · exact Finset.disjoint_left.mp hLR hb hx
  · exact Finset.disjoint_left.mp hSR hc hx

/-- Split the tail of a nontrivial route into its interior and its last vertex. -/
theorem interior_append_end {x y : V} (p : G.Walk x y) (hne : x ≠ y) :
    p.support.tail.dropLast ++ [y] = p.support.tail := by
  have ht : p.support.tail ≠ [] := List.ne_nil_of_mem (p.end_mem_tail_support_of_ne hne)
  simpa only [List.getLast_tail, Walk.getLast_support] using List.dropLast_append_getLast ht

private def chain {v : ℕ → V} (q : ∀ k, G.Walk (v k) (v (k + 1))) :
    ∀ k, G.Walk (v 0) (v k)
  | 0 => .nil
  | k + 1 => (chain q k).append (q k)

private theorem tail_chain {v : ℕ → V} (q : ∀ k, G.Walk (v k) (v (k + 1))) (k : ℕ) :
    (chain q k).support.tail = (List.range k).flatMap (fun t ↦ (q t).support.tail) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chain, Walk.tail_support_append, List.range_succ, ih]

private theorem edges_chain {v : ℕ → V} (q : ∀ k, G.Walk (v k) (v (k + 1))) (k : ℕ) :
    (chain q k).edges = (List.range k).flatMap (fun t ↦ (q t).edges) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chain, List.range_succ, ih]

private theorem length_chain {v : ℕ → V} (q : ∀ k, G.Walk (v k) (v (k + 1)))
    (hq : ∀ k, 3 ≤ (q k).length) {k : ℕ} (hk : 0 < k) : 3 ≤ (chain q k).length := by
  cases k with
  | zero => omega
  | succ k => simpa only [chain, Walk.length_append] using
      (hq k).trans (Nat.le_add_left (q k).length (chain q k).length)

/-- Concatenate the successive pieces, keeping each joining vertex only once
in the support tail. The modulo indexing is only used to close the last joint. -/
private theorem close_ring (b : Batch V) (v : Fin b.count → V)
    (q : ∀ i, G.Walk (v i) (v (b.next i))) (hn : ∀ i, (q i).support.tail.Nodup)
    (hd : Pairwise fun i j ↦ (q i).support.tail.Disjoint (q j).support.tail)
    (h₃ : ∀ i, 3 ≤ (q i).length) :
    ∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ ∀ e, e ∈ w.edges ↔ ∃ i, e ∈ (q i).edges := by
  let I (k : ℕ) : Fin b.count := ⟨k % b.count, Nat.mod_lt _ b.pos⟩
  have Is (k) : b.next (I k) = I (k + 1) := Fin.ext (Nat.mod_add_mod ..)
  have Ic : I b.count = I 0 := Fin.ext (by simp [I])
  let r (k : ℕ) : G.Walk (v (I k)) (v (I (k + 1))) := (q (I k)).copy rfl (congrArg v (Is k))
  let w := (chain r b.count).copy rfl (congrArg v Ic)
  have hlen : 3 ≤ w.length := by
    rw [Walk.length_copy]
    exact length_chain r (fun k ↦ by simpa only [r, Walk.length_copy] using h₃ (I k)) b.pos
  have htail : w.support.tail.Nodup := by
    rw [Walk.support_copy, tail_chain, List.nodup_flatMap]
    refine ⟨fun k _ ↦ by simpa only [r, Walk.support_copy] using hn (I k), ?_⟩
    apply List.nodup_range.imp_of_mem
    intro k t hk ht hkt
    change (r k).support.tail.Disjoint (r t).support.tail
    simp only [r, Walk.support_copy]
    apply hd (i := I k) (j := I t)
    intro eq
    exact hkt (by simpa only [I, Nat.mod_eq_of_lt (List.mem_range.mp hk),
      Nat.mod_eq_of_lt (List.mem_range.mp ht)] using congrArg Fin.val eq)
  refine ⟨_, w, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen⟩, ?_⟩
  · apply Walk.IsPath.mk'
    rw [Walk.support_tail_of_not_nil]
    · exact htail
    · intro h
      have := Walk.length_eq_zero_iff.mpr h
      omega
  · intro e
    simp only [w, Walk.edges_copy, edges_chain, List.mem_flatMap, List.mem_range, r]
    constructor
    · rintro ⟨k, _, he⟩
      exact ⟨I k, he⟩
    · rintro ⟨i, he⟩
      have hi : I i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      exact ⟨i.val, i.isLt, hi.symm ▸ he⟩

section Decidable
variable [DecidableEq V]

/-- Routing every `c` to the next `a` closes the batch into a single simple
cycle in the original graph, with exactly the specified real and route edges. -/
theorem Valid.exists_routed_cycle (h : b.Valid G S L tag) (hSR : Disjoint S R)
    (hLR : Disjoint L R) (p : b.Routes G) (hp : ∀ i, (p i).IsPath)
    (hR : ∀ i x, x ∈ (p i).support.tail.dropLast → x ∈ R)
    (hd : Pairwise fun i j ↦ Disjoint (p i).support.tail.dropLast.toFinset
      (p j).support.tail.dropLast.toFinset) :
    ∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ w.edges.toFinset = b.edges ∪ b.auxEdges p := by
  let j := b.next
  let q (i : Fin b.count) : G.Walk (b.leg i).c (b.leg (j i)).c :=
    ((p i).concat (h.1 (j i)).2.2.2.2.1).concat (h.1 (j i)).2.2.2.2.2
  let verts (t : Fin b.count) := [(b.leg t).a, (b.leg t).b, (b.leg t).c]
  have hv (t x) : x ∈ verts t ↔ x ∈ (b.leg t).foot := by simp [verts, Leg.foot]
  have tail (i) : (q i).support.tail = (p i).support.tail.dropLast ++ verts (j i) := by
    simp only [q, Walk.support_concat, List.append_assoc, List.singleton_append]
    rw [List.tail_append_of_ne_nil (p i).support_ne_nil]
    nth_rw 1 [← interior_append_end (p i) (h.c_ne_a i (j i))]
    simp only [List.append_assoc, List.singleton_append, verts, j]
  have hn (i) : (q i).support.tail.Nodup := by
    rw [tail]
    apply List.Nodup.append ((hp i).support_nodup.tail.sublist (List.dropLast_sublist _))
    · obtain ⟨_, _, _, hac, hab, hbc⟩ := h.1 (j i)
      simp [verts, hac, hab.ne, hbc.ne]
    · exact List.disjoint_left.mpr fun _ hx hy ↦
        h.notMem_foot_of_mem_R hSR hLR (hR i _ hx) _ ((hv _ _).mp hy)
  have hdis : Pairwise fun i t ↦ (q i).support.tail.Disjoint (q t).support.tail := by
    intro i t hit
    simp only [tail, List.disjoint_left, List.mem_append]
    intro x hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Finset.disjoint_left.mp (hd hit) (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
    · exact h.notMem_foot_of_mem_R hSR hLR (hR i _ hx) _ ((hv _ _).mp hy)
    · exact h.notMem_foot_of_mem_R hSR hLR (hR t _ hy) _ ((hv _ _).mp hx)
    · exact hit (b.next_injective (h.eq_of_mem_foot ((hv _ _).mp hx) ((hv _ _).mp hy)))
  have h₃ (i) : 3 ≤ (q i).length := by
    have hl : (p i).length ≠ 0 := fun hz ↦ Walk.not_nil_of_ne (h.c_ne_a i (j i))
      (Walk.length_eq_zero_iff.mp hz)
    simp only [q, Walk.length_concat]
    omega
  obtain ⟨x, w, hw, he⟩ := close_ring b (fun i ↦ (b.leg i).c) q hn hdis h₃
  have hq (e i) : e ∈ (q i).edges ↔ e ∈ (p i).edges ∨ e ∈ (b.leg (j i)).edges := by
    simp [q, j, Leg.edges]
  refine ⟨x, w, hw, ?_⟩
  ext e
  simp only [List.mem_toFinset, he, hq, mem_union, edges, mem_biUnion, mem_univ, true_and,
    mem_auxEdges]
  constructor
  · rintro ⟨i, hi | hi⟩
    · exact Or.inr ⟨i, hi⟩
    · exact Or.inl ⟨j i, hi⟩
  · rintro (⟨t, ht⟩ | ⟨i, hi⟩)
    · obtain ⟨i, rfl⟩ := b.next_surjective t
      exact ⟨i, Or.inr ht⟩
    · exact ⟨i, Or.inl hi⟩

/-- A routed batch is a good packet, and no edge outside `G` is used. -/
theorem Valid.goodPacket_routes (h : b.Valid G S L tag) (hSR : Disjoint S R)
    (hLR : Disjoint L R) (p : b.Routes G) (hp : ∀ i, (p i).IsPath)
    (hR : ∀ i x, x ∈ (p i).support.tail.dropLast → x ∈ R)
    (hd : Pairwise fun i j ↦ Disjoint (p i).support.tail.dropLast.toFinset
      (p j).support.tail.dropLast.toFinset) :
    EG.GoodPacket (b.edges ∪ b.auxEdges p) ∧
      (↑(b.edges ∪ b.auxEdges p) : Set (Sym2 V)) ⊆ G.edgeSet := by
  obtain ⟨x, w, hw, he⟩ := h.exists_routed_cycle hSR hLR p hp hR hd
  refine ⟨Or.inr ⟨x, w.mapLe le_top, hw.mapLe _, ?_⟩, ?_⟩
  · rw [Walk.edges_mapLe_eq_edges, ← he]
    ext e
    simp only [List.mem_toFinset]
  · rw [← he]
    exact fun _ hh ↦ w.edges_subset_edgeSet (List.mem_toFinset.mp hh)

end Decidable
end EG.Low.Batch
