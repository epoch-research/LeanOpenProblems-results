import Submission.EG.PathPrepWords

/-! # Initial paths and endpoint counts

Start with one singleton word at every vertex and one two-vertex word for
every edge. The load at a vertex is then its degree plus two. -/

namespace EG.PathPrep

private theorem edge_eq_pair {u w a b : ℕ} (hab : a < b) :
    edge u w = (a,b) ↔ (u = a ∧ w = b) ∨ (u = b ∧ w = a) := by
  rcases le_total u w with h | h
  · simp only [edge, min_eq_left h, max_eq_right h, Prod.mk.injEq]; omega
  · simp only [edge, min_eq_right h, max_eq_left h, Prod.mk.injEq]; omega

private theorem degree_insert {W : Finset ℕ} {R : Edges} {a b : ℕ} (ha : a ∈ W) (hb : b ∈ W)
    (hab : a < b) (hn : (a,b) ∉ R) (v : ℕ) :
    (nbr W (insert (a,b) R) v).card = (nbr W R v).card +
      (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  have ab : edge a b = (a,b) := (edge_eq_pair hab).mpr (.inl ⟨rfl,rfl⟩)
  have ba : edge b a = (a,b) := (edge_comm b a).trans ab
  by_cases hva : v = a
  · subst v
    have he : nbr W (insert (a,b) R) a = insert b (nbr W R a) := by
      ext w; simp only [nbr, Finset.mem_filter, Finset.mem_insert, edge_eq_pair hab]; grind
    have hnot : b ∉ nbr W R a := fun h => hn (ab ▸ (Finset.mem_filter.mp h).2)
    simp [he, hab.ne, Finset.card_insert_of_notMem hnot]
  by_cases hvb : v = b
  · subst v
    have he : nbr W (insert (a,b) R) b = insert a (nbr W R b) := by
      ext w; simp only [nbr, Finset.mem_filter, Finset.mem_insert, edge_eq_pair hab]; grind
    have hnot : a ∉ nbr W R b := fun h => hn (ba ▸ (Finset.mem_filter.mp h).2)
    simp [he, hva, Finset.card_insert_of_notMem hnot]
  have he : nbr W (insert (a,b) R) v = nbr W R v := by
    ext w; simp [nbr, edge_eq_pair hab, hva, hvb]
  simp [he, hva, hvb]

private theorem initial_ends (l : List ℕ) :
    bag ends (l.map fun v => [v]) = (l : Multiset ℕ) + (l : Multiset ℕ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change ({a} + {a}) + bag ends (l.map fun v => [v]) =
      (a ::ₘ (l : Multiset ℕ)) + (a ::ₘ (l : Multiset ℕ))
    rw [ih, ← Multiset.singleton_add]; ac_rfl

theorem initial {W : Finset ℕ} {E : Edges} (h : On W E) :
    ∃ P, (∀ l ∈ P, Valid W l) ∧ bag links P = E.val ∧ ∀ v ∈ W, load P v = (nbr W E v).card + 2 := by
  induction E using Finset.induction_on with
  | empty =>
    let P := W.toList.map fun v => [v]
    have he : bag ends P = W.val + W.val := by simpa [P] using initial_ends W.toList
    refine ⟨P, ?_, by simp [P, bag, List.map_map, Function.comp_def, links], ?_⟩
    · intro l hl; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
      simpa [Valid] using (Finset.mem_toList.mp hv)
    · intro v hv; simp [load, he, Multiset.count_eq_one_of_mem W.nodup hv, nbr]
  | insert e E hn ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb,hab⟩ := h (a,b) (Finset.mem_insert_self ..)
    obtain ⟨P,hv,he,hc⟩ := ih fun e he => h e (Finset.mem_insert_of_mem he)
    have hv' : Valid W [a,b] := by simp [Valid, Finset.insert_subset_iff, hab.ne, ha, hb]
    refine ⟨[a,b] :: P, by simpa using And.intro hv' hv, ?_, ?_⟩
    · simp [links, he, Finset.insert_val_of_notMem hn, edge, min_eq_left hab.le, max_eq_right hab.le]
    · intro v hw
      change ({a} + {b} + bag ends P).count v = _
      simp only [Multiset.count_add, Multiset.count_singleton, degree_insert ha hb hab hn]
      have := hc v hw; unfold load at this; omega

/-- Count all endpoint occurrences, grouping first by vertex and then by path. -/
theorem sum_load {W : Finset ℕ} {P : List (List ℕ)} (h : ∀ l ∈ P, Valid W l) :
    ∑ v ∈ W, load P v = 2 * P.length := by
  have hw (v) (hv : v ∈ bag ends P) : v ∈ W := by
    obtain ⟨l,hl,he⟩ := mem_bag.mp hv
    have hv := h l hl
    rw [ends_ne_nil hv.2.1] at he
    rcases Multiset.mem_add.mp he with he | he
    · exact hv.2.2 (List.mem_toFinset.mpr ((Multiset.mem_singleton.mp he).symm ▸ List.head_mem hv.2.1))
    · exact hv.2.2 (List.mem_toFinset.mpr ((Multiset.mem_singleton.mp he).symm ▸ List.getLast_mem hv.2.1))
  change (∑ v ∈ W, (bag ends P).count v) = _
  rw [Multiset.sum_count_eq_card hw]
  induction P with
  | nil => rfl
  | cons l P ih =>
    have hl := h l List.mem_cons_self
    have hv := fun w (hw : w ∈ P) => h w (List.mem_cons_of_mem _ hw)
    have hw' : ∀ v ∈ bag ends P, v ∈ W := fun v hm => hw v (Multiset.mem_add.mpr (.inr hm))
    simp only [bag_cons, Multiset.card_add, ends_ne_nil hl.2.1, Multiset.card_singleton,
      List.length_cons, ih hv hw']; omega

end EG.PathPrep
