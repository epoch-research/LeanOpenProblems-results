import Submission.JobDefs
import Submission.Pack184Channels
import Submission.Router184Forbidden

/-! # The edge and terminal costs of a single routed word -/

namespace EG184.Routing.Realization

open RouterConstruction (mem_used_adj)

variable {V I : Type*}

theorem edges_nodup {p : List V} (hn : p.Nodup) : (edges p).Nodup := by
  classical
  induction p with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    cases l with
    | nil => exact List.nodup_nil
    | cons b t =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
      refine List.nodup_cons.mpr ⟨fun he ↦ ha ?_, ih ht⟩
      exact mem_word_of_mem_footprint (p := b :: t) (List.mem_toFinset.mpr he) (Sym2.mem_mk_left a b)

/-- In particular, taking the footprint of a selected path loses no multiplicities. -/
theorem footprint_val {p : List V} (hn : p.Nodup) : (footprint p).val = wordEdges p := by
  classical
  rw [footprint, List.toFinset_val, List.dedup_eq_self.mpr (edges_nodup hn)]

theorem footprint_card_le (p : List V) : (footprint p).card ≤ p.length := by
  classical
  apply (List.toFinset_card_le (edges p)).trans
  induction p with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp [edges]
    | cons b l => exact Nat.succ_le_succ ih

private theorem edges_snoc (l : List V) (a b : V) :
    edges (l ++ [a,b]) = edges (l ++ [a]) ++ [s(a,b)] := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases l with
    | nil => rfl
    | cons d t => exact congrArg (s(c,d) :: ·) ih

private theorem edges_reverse (p : List V) : edges p.reverse = (edges p).reverse := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b t =>
      change edges (a :: b :: t).reverse = (s(a,b) :: edges (b :: t)).reverse
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, edges_snoc] at ih ⊢
      rw [ih, Sym2.eq_swap (a := b) (b := a)]

private theorem head_degree_le {p : List V} {x : V} (hn : p.Nodup) (hh : p.head? = some x) :
    (adj (footprint p) x).card ≤ 1 := by
  classical
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hh
  cases l with
  | nil => simp [footprint, edges, adj]
  | cons b t =>
    have sub : adj (footprint (x :: b :: t)) x ⊆ {b} := by
      intro w hw
      have he := List.mem_toFinset.mp (mem_used_adj.mp hw).1
      rcases List.mem_cons.mp he with h | ht
      · exact Finset.mem_singleton.mpr (Sym2.congr_right.mp h)
      · exact False.elim <| (List.nodup_cons.mp hn).1 <| mem_word_of_mem_footprint
          (p := b :: t) (List.mem_toFinset.mpr ht) (Sym2.mem_mk_left x w)
    simpa using Finset.card_le_card sub

private theorem last_degree_le {p : List V} {y : V} (hn : p.Nodup) (hl : p.getLast? = some y) :
    (adj (footprint p) y).card ≤ 1 := by
  classical
  have h := head_degree_le (List.nodup_reverse.mpr hn) (List.head?_reverse.trans hl)
  simpa only [footprint, edges_reverse, List.toFinset_reverse] using h

open scoped Classical in
/-- A vertex outside the routing label is either absent or an endpoint.
Even at an endpoint it costs at most one neighbor, by simplicity. -/
theorem degree_le_request {C : I → Finset V} {lab : V → Label} {i : I} {c : Col}
    {x y v : V} {p : List V} (h : Local C lab c i x y p) (hv : lab v ≠ (c,true)) :
    (adj (footprint p) v).card ≤ (({x} + {y} : Multiset V)).count v := by
  by_cases hx : v = x
  · subst v
    exact (head_degree_le h.1.1 h.1.2.1).trans (by simp)
  by_cases hy : v = y
  · subst v
    exact (last_degree_le h.1.1 h.1.2.2).trans (by
      simp only [Multiset.count_add, Multiset.count_singleton_self]
      omega)
  have hempty : adj (footprint p) v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact hv (h.2.2 v (mem_word_of_mem_footprint (mem_used_adj.mp hw).1 (Sym2.mem_mk_left v w)) hx hy)
  simp [hempty]

end EG184.Routing.Realization
