import Submission.RouterAPI

/-! # Accounting for fresh connector paths

A budget reserves space for all the remaining requests, both in total edges
and in incidences on `W`. Spends compose in the order the oracle is called.
-/

namespace EG.Route.Closing

variable {V : Type*} [DecidableEq V]

structure Budget (W : Finset V) (E H : ES V) (m d k : ℕ) (xs : List V) : Prop where
  sub : H ⊆ E
  size : H.card + k ≤ m
  load : ∀ v ∈ W, deg H v + xs.count v ≤ d

structure Spent (W : Finset V) (E H Q : ES V) (k : ℕ) (xs : List V) : Prop where
  sub : Q ⊆ E \ H
  outside : Disjoint Q (inside E W)
  size : Q.card ≤ k
  load : ∀ v ∈ W, deg Q v ≤ xs.count v

variable {W R A : Finset V} {E H Q T : ES V} {m d k l t : ℕ} {xs ys : List V}

private theorem union_load (H Q : ES V) (v : V) : deg (H ∪ Q) v ≤ deg H v + deg Q v := by
  simpa only [deg, Finset.filter_union] using Finset.card_union_le (H.filter (v ∈ ·)) (Q.filter (v ∈ ·))

theorem Budget.first (h : Budget W E H m d (k + l) (xs ++ ys)) : Budget W E H m d k xs := by
  refine ⟨h.sub, by have := h.size; omega, fun v hv => ?_⟩
  have := h.load v hv
  rw [List.count_append] at this
  omega

theorem Budget.advance (h : Budget W E H m d (k + l) (xs ++ ys)) (s : Spent W E H Q k xs) :
    Budget W E (H ∪ Q) m d l ys := by
  refine ⟨Finset.union_subset h.sub (s.sub.trans Finset.sdiff_subset), ?_, fun v hv => ?_⟩
  · have := h.size
    have := s.size
    have := Finset.card_union_le H Q
    omega
  · have := h.load v hv
    rw [List.count_append] at this
    have := s.load v hv
    have := union_load H Q v
    omega

theorem Spent.empty (W : Finset V) (E H : ES V) : Spent W E H ∅ 0 [] :=
  ⟨by simp, by simp, by simp, by simp [deg]⟩

theorem Spent.append (s : Spent W E H Q k xs) (r : Spent W E (H ∪ Q) T l ys) :
    Spent W E H (Q ∪ T) (k + l) (xs ++ ys) := by
  refine ⟨Finset.union_subset s.sub (r.sub.trans (Finset.sdiff_subset_sdiff_right E Finset.subset_union_left)),
    Finset.disjoint_union_left.mpr ⟨s.outside, r.outside⟩,
    (Finset.card_union_le ..).trans (Nat.add_le_add s.size r.size), fun v hv => ?_⟩
  rw [List.count_append]
  exact (union_load ..).trans (Nat.add_le_add (s.load v hv) (r.load v hv))

/-- Edges of the link from `a` to `b` with internal sites `s`. -/
def joinEdges (a b : V) (s : List V) : ES V := (links (a :: (s ++ [b]))).toFinset

omit [DecidableEq V] in
private theorem length_links (a : V) (s : List V) : (links (a :: s)).length = s.length := by
  induction s generalizing a with
  | nil => rfl
  | cons c s ih => exact congrArg Nat.succ (ih c)

private theorem singleton_load (a b v : V) : deg {s(a,b)} v ≤ [a,b].count v := by
  by_cases ha : a = v <;> by_cases hb : b = v <;>
    simp_all [deg, Finset.filter_singleton, Sym2.mem_iff, eq_comm]

private theorem join_load (a b v : V) (s : List V) (h : v ∉ s) :
    deg (joinEdges a b s) v ≤ [a,b].count v := by
  induction s generalizing a with
  | nil => simpa [joinEdges, links] using singleton_load a b v
  | cons c s ih =>
    have hc : c ≠ v := fun he => h (by simp [he])
    have he : joinEdges a b (c :: s) = {s(a,c)} ∪ joinEdges c b s := by simp [joinEdges, links]
    rw [he]
    calc
      _ ≤ [a,c].count v + [c,b].count v := (union_load ..).trans
        (Nat.add_le_add (singleton_load ..) (ih c (fun hm => h (.tail _ hm))))
      _ = _ := by by_cases ha : a = v <;> simp [ha, hc, Nat.add_comm]

omit [DecidableEq V] in
private theorem touches_site (a b c : V) (s : List V) {e : Sym2 V}
    (h : e ∈ links (a :: ((c :: s) ++ [b]))) : ∃ v ∈ c :: s, v ∈ e := by
  induction s generalizing a c with
  | nil =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨c, .head _, Sym2.mem_mk_right ..⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨c, .head _, Sym2.mem_mk_left ..⟩
  | cons c' s ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨c, .head _, Sym2.mem_mk_right ..⟩
    · obtain ⟨v, hv, he⟩ := ih c c' h
      exact ⟨v, .tail _ hv, he⟩

/-- A nonempty reserve interior keeps every edge outside `inside E W`, and
only the two terminal incidences can contribute to the load on `W`. -/
theorem spent_join {a b : V} {s : List V} (hWR : Disjoint W R) (hne : s ≠ [])
    (hs : ∀ v ∈ s, v ∈ R \ A) (ht : s.length + 1 ≤ t) (he : joinEdges a b s ⊆ E \ H) :
    Spent W E H (joinEdges a b s) t [a,b] := by
  refine ⟨he, Finset.disjoint_left.mpr ?_, ?_, fun v hv => join_load _ _ _ _ ?_⟩
  · intro e hm hi
    obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨v, hv, hve⟩ := touches_site a b c l (List.mem_toFinset.mp hm)
    exact Finset.disjoint_left.mp hWR ((Finset.mem_filter.mp hi).2 (Sym2.mem_toFinset.mpr hve))
      (Finset.mem_sdiff.mp (hs v hv)).1
  · refine (List.toFinset_card_le _).trans ?_
    simpa only [length_links, List.length_append, List.length_singleton] using ht
  · intro hin
    exact Finset.disjoint_left.mp hWR hv (Finset.mem_sdiff.mp (hs _ hin)).1

end EG.Route.Closing
