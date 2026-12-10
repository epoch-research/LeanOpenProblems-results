import Submission.Basic

/-! # From a `Part` certificate to a list of simple path traces

The conversion is multiplicity-sensitive: the concatenation of the `links`
lists is a permutation of the original finset's `toList`. In particular,
converting a cycle finset back to a word does not silently discard duplicates.
-/

namespace EG.Batches

variable {V : Type*}

/-- The only graph decomposition input used by the batch lemma. -/
abbrev BipartiteSolver (V : Type*) [DecidableEq V] :=
  ∀ (U : Finset V) (E : ES V), Good U E → cuts U E → Part E (2 * U.card)

/-- A path trace with at least one edge, on the prescribed vertices. Its
edge list is `links p`; the partition theorem certifies those edges globally. -/
structure PathOn (U : Finset V) (p : List V) : Prop where
  nodup : p.Nodup
  length_ge : 2 ≤ p.length
  supported : ∀ x ∈ p, x ∈ U

theorem PathOn.mono {A U : Finset V} {p : List V} (hp : PathOn A p) (hAU : A ⊆ U) :
    PathOn U p := ⟨hp.nodup, hp.length_ge, fun x hx => hAU (hp.supported x hx)⟩

/-- Listing a disjoint union by listing each summand. -/
theorem append_toList_perm {α : Type*} [DecidableEq α] {A B : Finset α} (h : Disjoint A B) :
    (A.toList ++ B.toList).Perm (A ∪ B).toList := by
  have hd : A.toList.Disjoint B.toList := fun _ ha hb =>
    Finset.disjoint_left.mp h (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
  exact (List.perm_ext_iff_of_nodup ((A.nodup_toList).append B.nodup_toList hd)
    (Finset.nodup_toList _)).mpr (by simp)

private theorem vertex_of_link : ∀ (p : List V) {e : Sym2 V} {x : V},
    e ∈ links p → x ∈ e → x ∈ p
  | [], _, _, he, _ => by cases he
  | [_], _, _, he, _ => by cases he
  | a :: b :: r, e, x, he, hx => by
    rcases List.mem_cons.mp he with rfl | ht
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (vertex_of_link (b :: r) ht hx)

private theorem nodup_links : ∀ p : List V, p.Nodup → (links p).Nodup
  | [], _ => by simp [links]
  | [_], _ => by simp [links]
  | a :: b :: r, hn => by
    obtain ⟨ha, hbr⟩ := List.nodup_cons.mp hn
    exact List.nodup_cons.mpr
      ⟨fun h => ha (vertex_of_link _ h (Sym2.mem_mk_left ..)), nodup_links _ hbr⟩

/-- Root at `a`, take the edge `ab` and the complementary path `b,...,a`.
The fact that there is a third vertex `c` matters for edge distinctness. -/
private theorem split_ring (a b c : V) (r : List V) (hn : (a :: b :: c :: r).Nodup) :
    ∃ ps : List (List V), ps.length = 2 ∧
      (∀ p ∈ ps, p.Nodup ∧ 2 ≤ p.length) ∧
      ps.flatMap links = ring (a :: b :: c :: r) ∧ (ring (a :: b :: c :: r)).Nodup := by
  let p := (b :: c :: r) ++ [a]
  obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hn
  have hab : a ≠ b := fun h => ha (by simp [h])
  have hac : a ≠ c := fun h => ha (by simp [h])
  have hp : p.Nodup := hrest.append (by simp) (List.disjoint_singleton.mpr ha)
  refine ⟨[[a,b],p], rfl, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [hab]
    · obtain rfl := List.mem_singleton.mp ht
      exact ⟨hp, by simp [p]⟩
  · simp [ring, links, p]
  · change (s(a,b) :: links p).Nodup
    refine List.nodup_cons.mpr ⟨?_, nodup_links _ hp⟩
    intro h
    change s(a,b) ∈ s(b,c) :: links ((c :: r) ++ [a]) at h
    rcases List.mem_cons.mp h with heq | hm
    · exact (Sym2.eq_iff.mp heq).elim (fun hh => hab hh.1) (fun hh => hac hh.1)
    · exact (List.nodup_cons.mp hp).1 (vertex_of_link _ hm (Sym2.mem_mk_right ..))

variable [DecidableEq V]

private theorem raw_paths {E : ES V} {k : ℕ} (h : Part E k) :
    ∃ ps : List (List V), ps.length ≤ 2*k ∧ (∀ p ∈ ps, p.Nodup ∧ 2 ≤ p.length) ∧
      (ps.flatMap links).Perm E.toList := by
  induction h with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | edge a b hab => exact ⟨[[a,b]], by simp, by simp [hab], by simp [links]⟩
  | cycle w hn hl =>
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> try simp at hl
    obtain ⟨ps, hc, hpaths, heq, hnod⟩ := split_ring a b c r hn
    exact ⟨ps, by omega, hpaths, heq ▸ (List.toFinset_toList hnod).symm⟩
  | union hd _ _ ih₁ ih₂ =>
    obtain ⟨p, hp, hv, he⟩ := ih₁
    obtain ⟨q, hq, hw, hf⟩ := ih₂
    refine ⟨p ++ q, by simp only [List.length_append]; omega, ?_, ?_⟩
    · intro t ht
      exact (List.mem_append.mp ht).elim (hv t) (hw t)
    · rw [List.flatMap_append]; exact (he.append hf).trans (append_toList_perm hd)
  | weaken _ hk ih =>
    obtain ⟨p, hp, hv, he⟩ := ih
    exact ⟨p, by omega, hv, he⟩

omit [DecidableEq V] in
private theorem support_from_head {U : Finset V} {E : ES V} (hG : Good U E) (a : V)
    (l : List V) (ha : a ∈ U) (he : ∀ e ∈ links (a :: l), e ∈ E) :
    ∀ x ∈ a :: l, x ∈ U := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons b l ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact ha
    · exact ih b (hG a b (he _ (.head _))).2.2 (fun e h => he e (.tail _ h)) x ht

/-- A `k`-piece certificate gives at most `2*k` paths. Every trace is a
supported nonempty simple path, and the traces partition `E` with multiplicity. -/
theorem paths_of_part {U : Finset V} {E : ES V} {k : ℕ} (hG : Good U E) (h : Part E k) :
    ∃ ps : List (List V), ps.length ≤ 2*k ∧ (∀ p ∈ ps, PathOn U p) ∧
      (ps.flatMap links).Perm E.toList := by
  obtain ⟨ps, hc, hp, he⟩ := raw_paths h
  refine ⟨ps, hc, ?_, he⟩
  intro p hm
  obtain ⟨hn, hl⟩ := hp p hm
  have hs (e) (h : e ∈ links p) : e ∈ E :=
    Finset.mem_toList.mp (he.subset (List.mem_flatMap.mpr ⟨p, hm, h⟩))
  refine ⟨hn, hl, ?_⟩
  rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> try simp at hl
  exact support_from_head hG a (b :: t) (hG a b (hs _ (.head _))).2.1 hs

end EG.Batches
