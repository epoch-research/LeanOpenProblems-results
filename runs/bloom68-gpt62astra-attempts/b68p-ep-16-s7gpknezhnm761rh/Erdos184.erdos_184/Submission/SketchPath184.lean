import Submission.Network184

/-! Lift a simple path of mentioning keys to a thread. Its sources and
its destinations are separately repetition-free, as are its undirected
edges (and therefore the keys chosen to represent those edges). -/
namespace EG184.Sketching
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u} {K : Finset (Key V)} {a b : Node V}

private theorem exists_lift (d : (keyGraph K).Dart) :
    ∃ h : Hop V, h.key ∈ K ∧ h.src = d.fst ∧ h.dst = d.snd := by
  obtain ⟨k, hk, h | h⟩ := d.adj.2
  · exact ⟨⟨k, false⟩, hk, h.1.symm, h.2.symm⟩
  · exact ⟨⟨k, true⟩, hk, h.2.symm, h.1.symm⟩

private noncomputable def lift (d : (keyGraph K).Dart) : Hop V := (exists_lift d).choose
private theorem lift_mem (d : (keyGraph K).Dart) : (lift d).key ∈ K := (exists_lift d).choose_spec.1
private theorem lift_src (d : (keyGraph K).Dart) : (lift d).src = d.fst := (exists_lift d).choose_spec.2.1
private theorem lift_dst (d : (keyGraph K).Dart) : (lift d).dst = d.snd := (exists_lift d).choose_spec.2.2

private def keyEdge (k : Key V) : Sym2 (Node V) := s(.inl k.1, k.2)

private theorem keyEdge_hop (h : Hop V) : keyEdge h.key = s(h.src, h.dst) := by
  obtain ⟨k, back⟩ := h
  cases back
  · rfl
  · exact Sym2.eq_swap

private theorem lift_edge (d : (keyGraph K).Dart) : keyEdge (lift d).key = d.edge := by
  rw [keyEdge_hop, lift_src, lift_dst]; rfl

private theorem lift_thread (w : (keyGraph K).Walk a b) : Thread a b (w.darts.map lift) := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, Thread, lift_src, lift_dst]
    exact ⟨trivial, ih⟩

/-- The information retained from the simple path, expressed on the actual hop list. -/
structure Traced (K : Finset (Key V)) (a b : Node V) (r : List (Hop V)) : Prop where
  chain : Thread a b r
  mem : ∀ h ∈ r, h.key ∈ K
  keys : (r.map Hop.key).Nodup
  srcs : (r.map Hop.src).Nodup
  dsts : (r.map Hop.dst).Nodup

/-- Each edge gets a key from this very graph; a key in the opposite
orientation is used backwards, not replaced by a potentially unknown key. -/
theorem exists_traced (conn : (keyGraph K).Reachable a b) : ∃ r, Traced K a b r := by
  apply conn.elim_path
  rintro ⟨w, hw⟩
  refine ⟨w.darts.map lift, lift_thread w, ?_, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hh
    exact lift_mem d
  · apply List.Nodup.of_map keyEdge
    simp only [List.map_map, Function.comp_def, lift_edge]
    exact hw.edges_nodup
  · simp only [List.map_map, Function.comp_def, lift_src, SimpleGraph.Walk.map_fst_darts]
    exact hw.support_nodup.sublist (List.dropLast_sublist _)
  · simp only [List.map_map, Function.comp_def, lift_dst, SimpleGraph.Walk.map_snd_darts]
    exact hw.support_nodup.tail

private theorem fiber_le_one {α β : Type*} [DecidableEq β] {r : List α} (f : α → β) (nd : (r.map f).Nodup)
    (x : β) : (Finset.univ.filter fun i : Fin r.length => f (r.get i) = x).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have he := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  apply Fin.ext
  apply (nd.getElem_inj_iff (i := i.val) (j := j.val) (hi := by simp)
    (hj := by simp)).mp
  simpa only [List.getElem_map, List.get_eq_getElem] using he

variable {r : List (Hop V)}

/-- A particular key contributes at most once, and only if mentioned. -/
theorem Traced.key_bound (R : Traced K a b r) (k : Key V) :
    (Finset.univ.filter fun i : Fin r.length => (r.get i).key = k).card ≤
      if k ∈ K then 1 else 0 := by
  by_cases hk : k ∈ K
  · simpa only [if_pos hk] using fiber_le_one _ R.keys k
  · have no (i : Fin r.length) : (r.get i).key ≠ k := fun h => hk (h ▸ R.mem _ (r.get_mem i))
    simp [hk]
    intro i; simpa only [List.get_eq_getElem] using no i

private theorem incident_iff (h : Hop V) (c : Finset V) :
    (h.key.1 = c ∨ h.key.2 = .inl c) ↔ (h.src = .inl c ∨ h.dst = .inl c) := by
  obtain ⟨k, back⟩ := h
  cases back <;> simp [Hop.src, Hop.dst, or_comm]

/-- One possible departure and one possible arrival at the ordinary node. -/
theorem Traced.incidents (R : Traced K a b r) (c : Finset V) :
    (Finset.univ.filter fun i : Fin r.length => (r.get i).key.1 = c ∨ (r.get i).key.2 = .inl c).card ≤ 2 := by
  rw [Finset.filter_congr (fun i _ => incident_iff (r.get i) c), Finset.filter_or]
  exact (Finset.card_union_le _ _).trans <|
    Nat.add_le_add (fiber_le_one _ R.srcs (.inl c)) (fiber_le_one _ R.dsts (.inl c))

/-- Charge each hop to its key's left (always ordinary) endpoint. This
also covers ordinary-to-ordinary hops; strict alternation is not needed. -/
theorem Traced.length_le (R : Traced K a b r) (C : Finset (Finset V))
    (hc : ∀ k ∈ K, k.1 ∈ C) : r.length ≤ 2*C.card := by
  let left (i : Fin r.length) := (r.get i).key.1
  have hm : Set.MapsTo left (Finset.univ : Finset (Fin r.length)) C :=
    fun i _ => hc _ (R.mem _ (r.get_mem i))
  calc
    r.length = (Finset.univ : Finset (Fin r.length)).card := by simp
    _ = ∑ c ∈ C, (Finset.univ.filter fun i => left i = c).card := Finset.card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _c ∈ C, 2 := by
      apply Finset.sum_le_sum; intro c _
      apply le_trans _ (R.incidents c)
      exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => Or.inl h)
    _ = 2*C.card := by simp [Nat.mul_comm]

end EG184.Sketching
