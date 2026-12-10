import Submission.PathState

/-! # Scheduling head transfers along an edge-simple trail

Peel off a longest trail, build the path family on the remaining edges, then reinstall
its edges in order. At any prefix the only net change in the head loads is the transfer
of one head from the trail's start to the current vertex.
-/

namespace E184

/-- A trail is represented by its starting vertex and the subsequent vertices. -/
private def TrailIn (e : Edges) (z : ℕ) (l : List ℕ) : Prop :=
  (wordEdges (z :: l)).Nodup ∧ pedges (z :: l) ⊆ e

private def trailEnd : ℕ → List ℕ → ℕ
  | z, [] => z
  | _, x :: l => trailEnd x l

private theorem wordEdges_snoc (z : ℕ) (l : List ℕ) (a : ℕ) :
    wordEdges (z :: (l ++ [a])) = wordEdges (z :: l) ++ [s(trailEnd z l, a)] := by
  induction l generalizing z with
  | nil => simp [trailEnd]
  | cons x l ih => simp [ih, trailEnd]

private theorem pedges_snoc (z : ℕ) (l : List ℕ) (a : ℕ) :
    pedges (z :: (l ++ [a])) = insert s(trailEnd z l, a) (pedges (z :: l)) := by
  simp [pedges, wordEdges_snoc]

private theorem wordEdges_len (z : ℕ) (l : List ℕ) :
    (wordEdges (z :: l)).length = l.length := by
  induction l generalizing z with
  | nil => rfl
  | cons x l ih => simp [ih]

private theorem trail_length_le {e : Edges} {z : ℕ} {l : List ℕ} (h : TrailIn e z l) :
    l.length ≤ e.card := by
  calc l.length = (wordEdges (z :: l)).length := (wordEdges_len z l).symm
    _ = (pedges (z :: l)).card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ e.card := Finset.card_le_card h.2

/-- Both ends of a longest nontrivial trail are isolated after deleting the trail. -/
private theorem longest_trail {e : Edges} (he : e.Nonempty) :
    ∃ z x l, TrailIn e z (x :: l) ∧
      (∀ a, s(z,a) ∉ e \ pedges (z :: x :: l)) ∧
      (∀ a, s(trailEnd z (x :: l),a) ∉ e \ pedges (z :: x :: l)) := by
  classical
  obtain ⟨u, w, huw⟩ := Sym2.exists.mp he
  let P (n : ℕ) := ∃ z l, TrailIn e z l ∧ l.length = n
  have h₁ : P 1 := ⟨u, [w], by simp [TrailIn, huw], rfl⟩
  have hone : 1 ≤ e.card := Finset.card_pos.mpr he
  obtain ⟨z, l, ht, hlen⟩ := Nat.findGreatest_spec hone h₁
  have hmax (z' : ℕ) (l' : List ℕ) (ht' : TrailIn e z' l') : l'.length ≤ l.length := by
    rw [hlen]
    exact Nat.le_findGreatest (trail_length_le ht') ⟨z', l', ht', rfl⟩
  have hleft (a : ℕ) : s(z,a) ∉ e \ pedges (z :: l) := by
    intro ha
    obtain ⟨hae, hat⟩ := Finset.mem_sdiff.mp ha
    have hflip : s(a,z) = s(z,a) := Sym2.eq_swap
    have ht' : TrailIn e a (z :: l) := by
      constructor
      · rw [wordEdges_cons_cons, hflip]
        exact List.Nodup.cons (by simpa [pedges] using hat) ht.1
      · rw [pedges_cons_cons, hflip]
        exact Finset.insert_subset_iff.mpr ⟨hae, ht.2⟩
    have := hmax a (z :: l) ht'
    simp at this
  have hright (a : ℕ) : s(trailEnd z l,a) ∉ e \ pedges (z :: l) := by
    intro ha
    obtain ⟨hae, hat⟩ := Finset.mem_sdiff.mp ha
    have ht' : TrailIn e z (l ++ [a]) := by
      constructor
      · rw [wordEdges_snoc, List.nodup_append_comm]
        exact List.Nodup.cons (by simpa [pedges] using hat) ht.1
      · rw [pedges_snoc]
        exact Finset.insert_subset_iff.mpr ⟨hae, ht.2⟩
    have := hmax z (l ++ [a]) ht'
    simp at this
  cases l with
  | nil =>
    have hpos := Nat.le_findGreatest hone h₁
    simp at hlen
    omega
  | cons x l => exact ⟨z, x, l, ht, hleft, hright⟩

private theorem last_incident (z x : ℕ) (l : List ℕ) :
    ∃ a, s(trailEnd z (x :: l),a) ∈ pedges (z :: x :: l) := by
  induction l generalizing z x with
  | nil =>
    refine ⟨z, ?_⟩
    simp [trailEnd, Sym2.eq_swap (a := x) (b := z)]
  | cons y l ih =>
    obtain ⟨a, ha⟩ := ih x y
    exact ⟨a, by rw [pedges_cons_cons]; exact Finset.mem_insert_of_mem ha⟩

/-- The net head transfer from `r` to `z`, including the case `r = z`. -/
private def HeadShift (base ps : List (List ℕ)) (r z : ℕ) : Prop :=
  ∀ a, hload ps a + (if r = a then 1 else 0) =
    hload base a + (if z = a then 1 else 0)

private theorem shifted_pos {base ps : List (List ℕ)} {r z a : ℕ}
    (hs : HeadShift base ps r z) (hr : hload base r = 2) (ha : 0 < hload base a) :
    0 < hload ps a := by
  have h := hs a
  by_cases heq : r = a
  · subst a
    simp [hr] at h
    omega
  · simp only [if_neg heq] at h
    omega

private theorem shifted_le_three {base ps : List (List ℕ)} {r z a : ℕ}
    (hs : HeadShift base ps r z) (hz : hload base z = 2) (ha : hload base a ≤ 3) :
    hload ps a ≤ 3 := by
  have h := hs a
  by_cases heq : z = a
  · subst a
    simp [hz] at h
    omega
  · simp only [if_neg heq] at h
    omega

/-- `g` consists of the original residual graph and all edges already traversed.
The untraversed suffix has no edge in `g` and no repeated edge. -/
private theorem follow_trail (mv : PathMove) {v : Nodes} {e : Edges} (hg : IsGraph v e)
    {base : List (List ℕ)} {r : ℕ} (hpos : ∀ a ∈ v, 0 < hload base a)
    (hr : hload base r = 2) {z : ℕ} {l : List ℕ} {g : Edges} {ps : List (List ℕ)}
    (hf : PathFam v g ps) (hnd : (wordEdges (z :: l)).Nodup)
    (hu : g ∪ pedges (z :: l) = e) (hd : Disjoint g (pedges (z :: l)))
    (hs : HeadShift base ps r z) :
    ∃ qs, PathFam v e qs ∧ qs.length = ps.length ∧
      (∀ a, tload qs a = tload ps a) ∧ HeadShift base qs r (trailEnd z l) := by
  induction l generalizing z g ps with
  | nil =>
    simp only [pedges_singleton, Finset.union_empty] at hu
    exact ⟨ps, hu ▸ hf, rfl, fun _ => rfl, hs⟩
  | cons x l ih =>
    have hflip : s(z,x) = s(x,z) := Sym2.eq_swap
    rw [pedges_cons_cons, hflip] at hu hd
    rw [wordEdges_cons_cons, hflip, List.nodup_cons] at hnd
    have he : s(x,z) ∈ e := by
      rw [← hu]
      exact Finset.mem_union_right _ (Finset.mem_insert_self ..)
    have hsub : g ⊆ e := by rw [← hu]; exact Finset.subset_union_left
    have hxz := hg he
    have hnew : s(x,z) ∉ g := fun h => Finset.disjoint_left.mp hd h (Finset.mem_insert_self ..)
    have hready : ∀ u, u = z ∨ s(x,u) ∈ g → 0 < hload ps u := by
      intro u hu'
      apply shifted_pos hs hr (hpos u ?_)
      rcases hu' with rfl | hneigh
      · exact hxz.2.1
      · exact (hg (hsub hneigh)).2.1
    obtain ⟨ps', hf', hlen, hm, ht⟩ := mv hf hxz.1 hxz.2.2 hnew hready
    have hs' : HeadShift base ps' r x := by
      intro a
      have h₁ := hs a
      have h₂ := hm a
      omega
    have hu' : insert s(x,z) g ∪ pedges (x :: l) = e := by
      simpa only [Finset.insert_union, Finset.union_insert] using hu
    have hd' : Disjoint (insert s(x,z) g) (pedges (x :: l)) :=
      Finset.disjoint_insert_left.mpr ⟨by simpa [pedges] using hnd.1,
        hd.mono_right (Finset.subset_insert ..)⟩
    obtain ⟨qs, hq, hlen', ht', hs''⟩ := ih hf' hnd.2 hu' hd' hs'
    exact ⟨qs, hq, hlen'.trans hlen, fun a => (ht' a).trans (ht a), hs''⟩

private theorem singleton_tiles (vs : List ℕ) :
    Tiles ((vs.map (fun x => [x])).map pedges) ∅ := by
  induction vs with
  | nil => exact ⟨.nil, rfl⟩
  | cons x vs ih =>
    constructor
    · simpa [List.pairwise_cons] using ih.1
    · simpa using ih.2

private theorem singleton_loads (vs : List ℕ) (a : ℕ) :
    hload (vs.map (fun x => [x])) a = vs.count a ∧
    tload (vs.map (fun x => [x])) a = vs.count a := by
  induction vs with
  | nil => simp
  | cons x vs ih => simp [ih.1, ih.2, List.count_cons, beq_iff_eq]

private theorem bundle_empty (v : Nodes) : PathBundle v ∅ := by
  classical
  let vs := v.toList ++ v.toList
  let ps := vs.map (fun x => [x])
  have hcount (a : ℕ) (ha : a ∈ v) : vs.count a = 2 := by
    have h₁ := List.count_eq_one_of_mem v.nodup_toList (Finset.mem_toList.mpr ha)
    simp [vs, h₁]
  have loads (a : ℕ) (ha : a ∈ v) : hload ps a = 2 ∧ tload ps a = 2 := by
    simpa only [ps, hcount a ha] using singleton_loads vs a
  have hf : PathFam v ∅ ps := by
    refine ⟨singleton_tiles vs, ?_⟩
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    simpa [vs] using hx
  refine ⟨ps, hf, by simp [ps, vs, two_mul], ?_, fun a ha => (loads a ha).2, ?_⟩
  · intro a ha
    rw [(loads a ha).1]
    decide
  · exact fun a ha _ => (loads a ha).1

/-- Any head-transfer operation as in `PathMove` suffices for the path bundle. -/
theorem pathBundle_of_move (mv : PathMove) {v : Nodes} {e : Edges} (hg : IsGraph v e) :
    PathBundle v e := by
  classical
  induction e using Finset.strongInductionOn with
  | _ e ih =>
    rcases e.eq_empty_or_nonempty with rfl | he
    · exact bundle_empty v
    obtain ⟨r, x, l, htr, hir, hifin⟩ := longest_trail he
    let t := pedges (r :: x :: l)
    let g := e \ t
    have hfirst : s(r,x) ∈ t := by simp [t]
    have hfirstE := htr.2 hfirst
    obtain ⟨w, hlast⟩ := last_incident r x l
    have hlastE := htr.2 hlast
    have hg' : IsGraph v g := by
      intro a b h
      exact hg (Finset.sdiff_subset h)
    have hlt : g ⊂ e := Finset.sdiff_ssubset htr.2 ⟨_, hfirst⟩
    obtain ⟨ps, hf, hlen, hbounds, ht, hiso⟩ := ih g hlt hg'
    have hr := hiso r (hg hfirstE).1 hir
    have hfin := hiso _ (hg hlastE).1 hifin
    have hpos (a : ℕ) (ha : a ∈ v) : 0 < hload ps a := (hbounds a ha).1
    obtain ⟨qs, hq, hlen', ht', hs⟩ := follow_trail mv hg hpos hr hf htr.1
      (Finset.sdiff_union_of_subset htr.2) disjoint_sdiff_self_left (fun _ => rfl)
    refine ⟨qs, hq, hlen'.trans hlen, ?_, fun a ha => (ht' a).trans (ht a ha), ?_⟩
    · intro a ha
      exact ⟨shifted_pos hs hr (hpos a ha), shifted_le_three hs hfin (hbounds a ha).2⟩
    · intro a ha hi
      have har : r ≠ a := by rintro rfl; exact hi x hfirstE
      have haf : trailEnd r (x :: l) ≠ a := fun h => hi w (h ▸ hlastE)
      have h₂ := hiso a ha (fun u hu => hi u (Finset.sdiff_subset hu))
      simpa [har, haf, h₂] using hs a

end E184
