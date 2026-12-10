import Submission.JourneyDefs

/-! # Cutting and closing edge words at specified vertices -/

namespace EG184.Routing.JourneySeal

variable {V : Type*}

private theorem edges_cut (l : List V) (a : V) (r : List V) :
    edges (l ++ a :: r) = edges (l ++ [a]) ++ edges (a :: r) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases l with
    | nil => rfl
    | cons c l => exact congrArg (s(b,c) :: ·) ih

/-- Split at a shared endpoint, counting each consecutive pair on exactly one side. -/
theorem wordEdges_cut (l : List V) (a : V) (r : List V) :
    wordEdges (l ++ a :: r) = wordEdges (l ++ [a]) + wordEdges (a :: r) :=
  congrArg (fun e : List (Sym2 V) ↦ (e : Multiset (Sym2 V))) (edges_cut l a r)

/-- Inserting vertices between two nonempty words adds exactly the connector word. -/
theorem wordEdges_connect {p q : List V} {a b : V} (hp : p.getLast? = some a)
    (hq : q.head? = some b) (m : List V) :
    wordEdges (p ++ m ++ q) = wordEdges p + wordEdges (a :: (m ++ [b])) + wordEdges q := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hp
  obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp hq
  rw [wordEdges_cut, List.append_assoc (l ++ [a]) m [b], List.append_assoc l [a],
    List.singleton_append, wordEdges_cut l a]

/-- Package two oppositely directed simple paths meeting only at their terminals.
The degenerate polygon of two edges is kept as two pieces, not as a cycle. -/
theorem close_words {p q : List V} (hp : path p) (hn : q.Nodup)
    (hh : q.head? = p.getLast?) (hl : q.getLast? = p.head?)
    (hover : ∀ z ∈ q, z ∈ p → some z = q.head? ∨ some z = q.getLast?) :
    ∃ D : Multiset (List V), wordSum D = wordEdges p + wordEdges q ∧
      (∀ v ∈ D, good v) ∧ D.card ≤ 2 := by
  obtain ⟨hd, hlen⟩ := hp
  cases p with
  | nil => simp at hlen
  | cons a p =>
    rcases p.eq_nil_or_concat' with rfl | ⟨s, b, rfl⟩
    · simp at hlen
    have hb : (a :: (s ++ [b])).getLast? = some b := List.getLast?_concat (l := a :: s)
    obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp (hh.trans hb)
    rcases tail.eq_nil_or_concat' with rfl | ⟨t, c, rfl⟩
    · have he : b = a := Option.some.inj hl
      exact ((List.nodup_cons.mp hd).1 (by simp [he])).elim
    have hc : c = a := Option.some.inj ((List.getLast?_concat (l := b :: t) (a := c)).symm.trans hl)
    subst c
    let P := a :: (s ++ [b])
    let Q := b :: (t ++ [a])
    have ht : t.Nodup := (List.nodup_cons.mp hn).2.of_append_left
    have hsep : List.Disjoint P t := by
      intro z hz hzt
      have hzq : z ∈ Q := List.mem_cons_of_mem _ (List.mem_append_left _ hzt)
      rcases hover z hzq hz with h | h
      · have he : z = b := Option.some.inj h
        exact (List.nodup_cons.mp hn).1 (he ▸ List.mem_append_left _ hzt)
      · have he : z = a := Option.some.inj (h.trans (List.getLast?_concat (l := b :: t) (a := a)))
        exact (List.disjoint_of_nodup_append (List.nodup_cons.mp hn).2) hzt (by simp [he])
    have hsimple : (a :: (s ++ b :: t)).Nodup := by
      simpa only [P, List.cons_append, List.append_assoc, List.nil_append] using
        (List.nodup_append'.mpr ⟨hd, ht, hsep⟩ : (P ++ t).Nodup)
    by_cases hlong : 2 ≤ (s ++ b :: t).length
    · let v := a :: ((s ++ b :: t) ++ [a])
      have hcycle : cycle v := ⟨a, s ++ b :: t, rfl, hsimple, hlong⟩
      refine ⟨{v}, ?_, fun _ hm ↦ Multiset.mem_singleton.mp hm ▸ Or.inr hcycle, by simp⟩
      rw [wordSum, Multiset.singleton_bind]
      simpa only [v, List.cons_append, List.append_assoc] using wordEdges_cut (a :: s) b (t ++ [a])
    · have hslen : s.length = 0 := by simp only [List.length_append, List.length_cons] at hlong; omega
      have htlen : t.length = 0 := by simp only [List.length_append, List.length_cons] at hlong; omega
      obtain rfl := List.length_eq_zero_iff.mp hslen
      obtain rfl := List.length_eq_zero_iff.mp htlen
      refine ⟨{[a,b]} + {[b,a]}, ?_, ?_, by simp⟩
      · simp [wordSum]
      · intro v hv
        rcases Multiset.mem_add.mp hv with h | h <;> obtain rfl := Multiset.mem_singleton.mp h <;>
          exact Or.inl rfl

end EG184.Routing.JourneySeal
