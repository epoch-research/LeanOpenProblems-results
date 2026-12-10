import Submission.CompressIndexed

/-!
# Scheduling the pulled links

A link reserves space and endpoint load only in its marked bank.  Cores may
share vertices; membership in a core alone does not give an endpoint budget.
The global list of routed arcs is accounted for as a *multiset* sum of the
per-bank edge sets, so the schedule does not presume disjointness of the banks.
-/

namespace Erdos184.Local
open Finset

section Ledger
variable {V I : Type*}

/-- Requests still charged to bank `i`, including their multiplicities. -/
private def byOwner [DecidableEq I] (i : I) (todo : List (Arc V I)) :=
  todo.filter (fun a => a.mark == some i)

private def incidences [DecidableEq V] (l : List (Arc V I)) (v : V) :=
  (l.map Arc.src).count v + (l.map Arc.dst).count v

private theorem retire_head [DecidableEq V] (a : Arc V I) (l : List (Arc V I)) (v : V) :
    (if v = a.src ∨ v = a.dst then 1 else 0) + incidences l v ≤ incidences (a :: l) v := by
  simp only [incidences, List.map_cons, List.count_cons, beq_iff_eq]
  split_ifs <;> grind

/-- Outside the owner set the filtered incidence count is zero, even if the
vertex has arbitrarily many requests marked for other banks. -/
private theorem owner_incidences_le [DecidableEq V] [DecidableEq I]
    {E : Edges V} {S : Finset V} {W : I → Finset V} {f : V → V}
    {p0 : Packing (E.image (Sym2.map f))} (q : PulledPacking E S W f p0)
    {todo : List (Arc V I)} (h : todo.Subperm q.links) (i : I) {D : ℕ}
    (good : ∀ v ∈ W i, (neighbors E S v).card ≤ D) (v : V) :
    incidences (byOwner i todo) v ≤ D := by
  have filt : (byOwner i todo).Sublist todo := List.filter_sublist
  have sub := filt.subperm.trans h
  by_cases hv : v ∈ W i
  · exact (q.subrequests_le sub v).trans (good v hv)
  · have ends (a : Arc V I) (ha : a ∈ byOwner i todo) : a.src ∈ W i ∧ a.dst ∈ W i := by
      have hm : a.mark = some i := beq_iff_eq.mp (List.mem_filter.mp ha).2
      have valid := q.virtual_valid (sub.subset ha) hm
      exact ⟨valid.2.1, valid.2.2.1⟩
    have zero (g : Arc V I → V) (hg : ∀ a ∈ byOwner i todo, g a ∈ W i) :
        ((byOwner i todo).map g).count v = 0 := by
      apply List.count_eq_zero_of_not_mem
      intro hm
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact hv (hg a ha)
    simp [incidences, zero Arc.src (fun a ha => (ends a ha).1),
      zero Arc.dst (fun a ha => (ends a ha).2)]

/-- Adding a fresh path to one bank adds exactly its edge multiset to the
ledger, without deduplicating edges across distinct banks. -/
private theorem sum_route_update [Fintype I] [DecidableEq I] [DecidableEq V]
    (J : I → Edges V) (i : I) (p : List (Arc V I))
    (dj : Disjoint (J i) (routeEdges p)) (nd : (p.map Arc.edge).Nodup) :
    (∑ j, (Function.update J i (J i ∪ routeEdges p) j).val) =
      (p.map Arc.edge : Multiset _) + ∑ j, (J j).val := by
  classical
  obtain rfl := Subsingleton.elim ‹DecidableEq V› (Classical.decEq V)
  have hu : (J i ∪ routeEdges p).val = (J i).val + (p.map Arc.edge : Multiset _) := by
    rw [← disjUnion_eq_union _ _ dj, disjUnion_val, routeEdges, List.toFinset_val, nd.dedup]
  change (∑ j, (Finset.val ∘ Function.update J i (J i ∪ routeEdges p)) j) = _
  rw [Function.comp_update, sum_update_of_mem (mem_univ i), hu,
    sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i) (fun j => (J j).val)]
  ac_rfl

/-- Reserve a path length for each outstanding link of a bank, and one unit
of endpoint load for each of its outstanding endpoint occurrences. -/
private structure ScheduleInv [Fintype I] [DecidableEq V] [DecidableEq I]
    (b : I → Bank V) (links : List (Arc V I)) (L ℓ D : ℕ)
    (todo used : List (Arc V I)) (J : I → Edges V) : Prop where
  remaining : todo.Subperm links
  sub : ∀ i, J i ⊆ (b i).edges
  real : ∀ a ∈ used, a.mark = none
  exact_used : (used.map Arc.edge : Multiset _) = ∑ i, (J i).val
  reserve : ∀ i, (J i).card + (byOwner i todo).length * ℓ ≤ (b i).verts.card * D * ℓ
  load : ∀ i v, v ∈ (b i).verts →
    (neighbors (J i) (b i).verts v).card + incidences (byOwner i todo) v ≤ L + 2 + D

private theorem pulledRouter [Fintype I] [DecidableEq V] [DecidableEq I]
    {E : Edges V} {S : Finset V} {W : I → Finset V} {b : I → Bank V} {f : V → V}
    {p0 : Packing (E.image (Sym2.map f))} (q : PulledPacking E S W f p0)
    {T : ℕ} (ht : 1024 ≤ T) (sub : ∀ i, W i ⊆ (b i).verts)
    (good : ∀ i v, v ∈ W i → (neighbors E S v).card ≤ T^8)
    (size : ∀ i, (b i).verts.card ≤ T^10020)
    (ex : ∀ i, Expands (b i).edges (b i).verts (T^9990)) :
    ProtectedRouter (T^9800) (T^35) (ScheduleInv b q.links (T^9800) (T^35) (T^8)) := by
  classical
  obtain rfl := Subsingleton.elim ‹DecidableEq V› (Classical.decEq V)
  intro a todo used J h F hF hx hy
  have ha : a ∈ q.links := h.remaining.subset List.mem_cons_self
  obtain ⟨i, hm, hxy, hxs, hys, _⟩ := q.owned a ha
  have tail : todo.Subperm q.links := List.subperm_cons_self.trans h.remaining
  have hit : byOwner i (a :: todo) = a :: byOwner i todo := by simp [byOwner, hm]
  have miss (j : I) (hne : j ≠ i) : byOwner j (a :: todo) = byOwner j todo := by
    simp [byOwner, hm, Ne.symm hne]
  obtain ⟨p, hp⟩ := routeBankPath (I := I) ht (le_refl (T^8)) (size i) (ex i)
    ((Nat.le_add_right ..).trans (h.reserve i))
    (fun v hv => (Nat.le_add_right ..).trans (h.load i v hv))
    (sub i hxs) (sub i hys) hxy hF hx hy
  refine ⟨p, Function.update J i (J i ∪ routeEdges p), hp.nonempty, hp.chain, hp.simple,
    hp.length_le, hp.avoid, tail, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
      exact union_subset (h.sub i) (hp.edge_subset.trans sdiff_subset)
    · rw [Function.update_of_ne hji]
      exact h.sub j
  · intro c hc
    exact (List.mem_append.mp hc).elim (hp.real c) (h.real c)
  · rw [List.map_append, ← Multiset.coe_add, h.exact_used,
      sum_route_update J i p hp.disjoint_used hp.edges_nodup]
  · intro j
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
      apply hp.update_card_reserve
      simpa only [hit, List.length_cons] using h.reserve i
    · simpa only [Function.update_of_ne hji, miss j hji] using h.reserve j
  · intro j
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
      apply hp.update_degree_budget (h.load i)
      · intro v _
        rw [hit]
        exact retire_head a (byOwner i todo) v
      · exact fun v _ => owner_incidences_le q tail i (good i) v
    · simpa only [Function.update_of_ne hji, miss j hji] using h.load j

end Ledger

set_option exponentiation.threshold 10020 in
/-- Route every link of a pulled packing inside its marked bank. The resulting
circuits partition the actual path tokens and the unchanged real tokens. -/
theorem schedulePulled {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    {E : Edges V} {S : Finset V} {W : I → Finset V} {b : I → Bank V} {f : V → V}
    {p0 : Packing (E.image (Sym2.map f))} (q : PulledPacking E S W f p0)
    {T : ℕ} (ht : 1024 ≤ T) (sub : ∀ i, W i ⊆ (b i).verts)
    (good : ∀ i v, v ∈ W i → (neighbors E S v).card ≤ T^8)
    (size : ∀ i, (b i).verts.card ≤ T^10020)
    (ex : ∀ i, Expands (b i).edges (b i).verts (T^9990)) :
    Nonempty (RoutedBatch b q.real q.circuits.length E.card (T^9800) (T^35) (T^8)) := by
  classical
  have start : ScheduleInv b q.links (T^9800) (T^35) (T^8) q.links [] (fun _ => ∅) := by
    refine ⟨.refl _, fun _ => empty_subset _, by simp, by simp, ?_, ?_⟩
    · intro i
      have count := (q.bank_count i (good i)).trans (Nat.mul_le_mul_right _ (card_le_card (sub i)))
      simpa only [card_empty, Nat.zero_add, byOwner] using Nat.mul_le_mul_right (T^35) count
    · intro i v _
      have bound := owner_incidences_le q (.refl _) i (good i) v
      simpa [neighbors] using bound.trans (Nat.le_add_left _ (T^9800 + 2))
  obtain ⟨used, J, out, finish, hc, hp, _, hn⟩ := scheduleProtected
    (Nat.pow_pos (show 0 < T by omega)) (pulledRouter q ht sub good size ex) start q.isCircuit q.split_perm
  have extra := protectedOverhead_le (L := T^9800) (ℓ := T^35) q.real_length_le q.links_le
  exact ⟨{ J := J, sub := finish.sub,
           degree := fun i v hv => (Nat.le_add_right ..).trans (finish.load i v hv),
           used := used, used_real := finish.real, exact_used := finish.exact_used,
           out := out, circuits := hc, perm := hp,
           count := hn.trans (Nat.add_le_add_left extra q.circuits.length) }⟩

end Erdos184.Local
