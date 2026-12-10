import Submission.SCDefs

/-! # Alternating perfect matchings on an even cycle -/

namespace EG.SC

variable {V : Type*} [DecidableEq V]

/-- Pair off consecutive entries, leaving out the last entry if the length is odd. -/
private def altPairs : List V → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | a :: b :: t => insert s(a,b) (altPairs t)

private theorem endpoint_of_mem_altPairs {l : List V} {e : Sym2 V} {x : V}
    (he : e ∈ altPairs l) (hx : x ∈ e) : x ∈ l := by
  induction l using List.twoStepInduction with
  | nil => simp [altPairs] at he
  | singleton a => simp [altPairs] at he
  | cons_cons a b t ih _ =>
    rcases Finset.mem_insert.mp he with rfl | ht
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih ht))

private theorem altPairs_on {l : List V} (hn : l.Nodup) (he : Even l.length) :
    On l.toFinset (altPairs l) := by
  induction l using List.twoStepInduction with
  | nil => exact ⟨by simp [altPairs], by simp [altPairs]⟩
  | singleton a => simp at he
  | cons_cons a b t ih _ =>
    have ht : Even t.length := by simpa only [List.length_cons, Nat.even_add_one, not_not] using he
    have htail := ih hn.tail.tail ht
    constructor
    · simp [altPairs, Finset.biUnion_insert, Sym2.toFinset_mk_eq, htail.cover]
    · rw [altPairs, Finset.coe_insert]
      apply htail.separate.insert
      intro e he _
      apply Finset.disjoint_left.mpr
      intro x hx hxe
      have hxt : x ∈ t := endpoint_of_mem_altPairs he (Sym2.mem_toFinset.mp hxe)
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx) with rfl | rfl
      · exact hn.notMem (List.mem_cons_of_mem _ hxt)
      · exact hn.tail.notMem hxt

private theorem altPairs_append_singleton {l : List V} (he : Even l.length) (a : V) :
    altPairs (l ++ [a]) = altPairs l := by
  induction l using List.twoStepInduction with
  | nil => rfl
  | singleton x => simp at he
  | cons_cons x y t ih _ =>
    have ht : Even t.length := by simpa only [List.length_cons, Nat.even_add_one, not_not] using he
    change insert s(x,y) (altPairs (t ++ [a])) = insert s(x,y) (altPairs t)
    rw [ih ht]

/-- Starting to pair at positions zero and one accounts for all consecutive edges. -/
private theorem pathEdges_eq_altPairs (l : List V) :
    pathEdges l = altPairs l ∪ altPairs l.tail := by
  induction l with
  | nil => simp [pathEdges, altPairs]
  | cons a l ih =>
    cases l with
    | nil => simp [pathEdges, altPairs]
    | cons b t =>
      change insert s(a,b) (pathEdges (b :: t)) = insert s(a,b) (altPairs t) ∪ altPairs (b :: t)
      rw [ih, Finset.insert_union, Finset.union_comm (altPairs (b :: t))]
      rfl

private theorem path_altPairs_disjoint {l : List V} (hn : l.Nodup) :
    Disjoint (altPairs l) (altPairs l.tail) := by
  induction l with
  | nil => simp [altPairs]
  | cons a l ih =>
    cases l with
    | nil => simp [altPairs]
    | cons b t =>
      apply Finset.disjoint_insert_left.mpr
      exact ⟨fun h ↦ hn.notMem (endpoint_of_mem_altPairs h (Sym2.mem_mk_left a b)),
        (ih hn.tail).symm⟩

/-- Closing the walk repeats `a`, but not its successor `b`. On the shifted
    matching `b` is paired with `c`, so the initial edge cannot occur there. -/
private theorem closed_altPairs_disjoint (a b c : V) (t : List V) (hn : (a :: b :: c :: t).Nodup) :
    Disjoint (altPairs ((a :: b :: c :: t) ++ [a])) (altPairs ((b :: c :: t) ++ [a])) := by
  have hr : (b :: c :: (t ++ [a])).Nodup := (List.perm_append_singleton a (b :: c :: t)).symm.nodup hn
  apply Finset.disjoint_insert_left.mpr
  refine ⟨?_, (path_altPairs_disjoint hr).symm⟩
  intro h
  rcases Finset.mem_insert.mp h with hab | hrest
  · have ha : a ∈ s(b,c) := hab ▸ Sym2.mem_mk_left a b
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;> simp at hn
  · exact hr.notMem (List.mem_cons_of_mem c (endpoint_of_mem_altPairs hrest (Sym2.mem_mk_right a b)))

private theorem pathEdges_cons_card_le (a : V) (t : List V) :
    (pathEdges (a :: t)).card ≤ t.length := by
  induction t generalizing a with
  | nil => simp [pathEdges]
  | cons b t ih => exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih b))

/-- Any even set of at least four vertices admits a cyclic ordering whose two
    alternating edge classes are disjoint perfect matchings on the set. -/
theorem match_template (U : Finset V) (hu : 4 ≤ U.card) (he : Even U.card) :
    ∃ (l : List V) (M N : Finset (Sym2 V)), l.toFinset = U ∧ l.Nodup ∧ 4 ≤ l.length ∧
      cycEdges l = M ∪ N ∧ Disjoint M N ∧ On U M ∧ On U N ∧ M.card ≤ U.card ∧
      (cycEdges l).card ≤ U.card := by
  obtain ⟨l, hn, hU⟩ := U.exists_list_nodup_eq
  have hlen : l.length = U.card := by rw [← hU, List.toFinset_card_of_nodup hn]
  have hfour : 4 ≤ l.length := hlen ▸ hu
  have heven : Even l.length := hlen ▸ he
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp at hfour
  · simp at hfour
  · simp at hfour
  let l := a :: b :: c :: t
  let r := (b :: c :: t) ++ [a]
  have hperm : r.Perm l := List.perm_append_singleton a (b :: c :: t)
  have hrU : r.toFinset = U := (List.toFinset_eq_of_perm r l hperm).trans hU
  have hadd : altPairs (l ++ [a]) = altPairs l := altPairs_append_singleton heven a
  have hcycle : cycEdges l = altPairs l ∪ altPairs r := by
    rw [← hadd]
    exact pathEdges_eq_altPairs (l ++ [a])
  have hcard : (cycEdges l).card ≤ U.card :=
    (pathEdges_cons_card_le a r).trans_eq (hperm.length_eq.trans hlen)
  refine ⟨l, altPairs l, altPairs r, hU, hn, hfour, hcycle, ?_, ?_, ?_, ?_, hcard⟩
  · rw [← hadd]
    exact closed_altPairs_disjoint a b c t hn
  · rw [← hU]
    exact altPairs_on hn heven
  · rw [← hrU]
    exact altPairs_on (hperm.symm.nodup hn) (by rw [hperm.length_eq]; exact heven)
  · rw [hcycle] at hcard
    exact (Finset.card_le_card Finset.subset_union_left).trans hcard

end EG.SC
