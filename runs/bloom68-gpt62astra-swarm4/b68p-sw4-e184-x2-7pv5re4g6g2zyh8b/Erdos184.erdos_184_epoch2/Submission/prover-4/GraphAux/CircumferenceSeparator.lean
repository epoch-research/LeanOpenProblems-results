import FormalConjecturesUtil

/-!
# A balanced separator from a bound on cycle lengths

Grow a path into a connected set containing more than half the vertices. Each step
removes the current tip from this set and moves into a new giant, if one remains.
Read the path from the current tip backwards, so that a step is a `Walk.cons`.
-/

open SimpleGraph

namespace E184Aux

namespace CircumferenceSeparator

variable {V : Type*} {G : SimpleGraph V}

/-- If a connected vertex set straddles a cut, one of its edges crosses the cut. -/
private lemma crossing {s t : Finset V} (hs : (G.induce (s : Set V)).Preconnected)
    {u v : V} (hus : u ∈ s) (hvs : v ∈ s) (hut : u ∈ t) (hvt : v ∉ t) :
    ∃ x ∈ s, x ∈ t ∧ ∃ y ∈ s, y ∉ t ∧ G.Adj x y := by
  obtain ⟨w⟩ := hs ⟨u, hus⟩ ⟨v, hvs⟩
  obtain ⟨d, -, hx, hy⟩ := w.exists_boundary_dart {a | a.val ∈ t} hut hvt
  exact ⟨d.fst.val, d.fst.property, hx, d.snd.val, d.snd.property, hy, d.adj⟩

/-- Project a path in the induced graph back to a path whose vertices stay in `s`. -/
private lemma path_within {s : Finset V} (hc : (G.induce (s : Set V)).Connected)
    {u v : V} (hu : u ∈ s) (hv : v ∈ s) :
    ∃ r : G.Walk u v, r.IsPath ∧ ∀ z ∈ r.support, z ∈ s := by
  let f : G.induce (s : Set V) ↪g G := SimpleGraph.Embedding.induce _
  obtain ⟨b, hb⟩ := hc.exists_isPath ⟨u, hu⟩ ⟨v, hv⟩
  refine ⟨b.map f.toHom, hb.map f.injective, ?_⟩
  intro z hz
  have hz' : z ∈ b.support.map f.toHom := by rw [← Walk.support_map]; exact hz
  obtain ⟨z', -, rfl⟩ := List.mem_map.mp hz'
  exact z'.property

variable [Fintype V]

/-- There is a connected set in the pool `A` with strictly more than half of *all* vertices. -/
private def HasGiant (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∃ s : Finset V, s ⊆ A ∧ (G.induce (s : Set V)).Connected ∧ Fintype.card V < 2 * s.card

/-- A largest connected set in `A` is closed under taking neighbors in `A`. -/
private lemma choose_giant {A : Finset V} (h : HasGiant G A) :
    ∃ s : Finset V, s ⊆ A ∧ (G.induce (s : Set V)).Connected ∧ Fintype.card V < 2 * s.card ∧
      ∀ ⦃x y⦄, x ∈ s → y ∈ A → G.Adj x y → y ∈ s := by
  classical
  let C := A.powerset.filter (fun s : Finset V => (G.induce (s : Set V)).Connected)
  have hC (s : Finset V) : s ∈ C ↔ s ⊆ A ∧ (G.induce (s : Set V)).Connected := by simp [C]
  obtain ⟨b, hbA, hbc, hbig⟩ := h
  have hb := (hC b).2 ⟨hbA, hbc⟩
  obtain ⟨s, hs, hmax⟩ := C.exists_max_image Finset.card ⟨b, hb⟩
  obtain ⟨hsA, hsc⟩ := (hC s).1 hs
  refine ⟨s, hsA, hsc, lt_of_lt_of_le hbig (Nat.mul_le_mul_left _ (hmax b hb)), ?_⟩
  intro x y hx hy hxy
  by_contra hys
  have hc : (G.induce ((({y} : Set V) ∪ (s : Set V)))).Connected :=
    connected_induce_union Preconnected.of_subsingleton hsc.preconnected (Set.mem_singleton y) hx hxy.symm
  have hins : insert y s ∈ C := by
    refine (hC (insert y s)).2 ⟨Finset.insert_subset hy hsA, ?_⟩
    rw [Finset.coe_insert, ← Set.singleton_union]
    exact hc
  simpa [Finset.card_insert_of_notMem hys] using hmax (insert y s) hins

/-- `w` runs from the current tip `p` back to the root. Only the tip is inside `s`,
while all the outside neighbors of `s` are on `w`. -/
private structure SearchAt (G : SimpleGraph V) (s : Finset V) {p a : V}
    (w : G.Walk p a) : Prop where
  connected : (G.induce (s : Set V)).Connected
  large : Fintype.card V < 2 * s.card
  tip : p ∈ s
  path : w.IsPath
  tail_out : ∀ ⦃v⦄, v ∈ w.support.tail → v ∉ s
  boundary : ∀ ⦃x y⦄, x ∈ s → y ∉ s → G.Adj x y → y ∈ w.support

variable [DecidableEq V]

/-- Keep the giant on one side of the path. The new giant is a subset of `s.erase p`,
so the recursion is strictly decreasing even when the path starts in a disconnected graph. -/
private theorem search {s : Finset V} {p a : V} {w : G.Walk p a} (h : SearchAt G s w) :
    ∃ (t : Finset V) (q : V) (w' : G.Walk q a), SearchAt G t w' ∧ ¬ HasGiant G (t.erase q) := by
  by_cases hmore : HasGiant G (s.erase p)
  · obtain ⟨t, ht, htc, hbig, hclose⟩ := choose_giant hmore
    have hts : t ⊆ s := ht.trans (Finset.erase_subset _ _)
    have hpt : p ∉ t := fun hp => Finset.notMem_erase p s (ht hp)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    -- An edge leaving `t` inside `s` must go to `p`.
    obtain ⟨q, -, hqt, y, hys, hyt, hqy⟩ := crossing h.connected.preconnected (hts hu) h.tip hu hpt
    have hyp : y = p := by
      by_contra hy
      exact hyt (hclose hqt (Finset.mem_erase.mpr ⟨hy, hys⟩) hqy)
    subst y
    have hout : ∀ ⦃v⦄, v ∈ w.support → v ∉ t := by
      intro v hv
      rcases w.mem_support_iff.mp hv with rfl | hv
      · exact hpt
      · exact fun hvt => h.tail_out hv (hts hvt)
    have h' : SearchAt G t (.cons hqy w) := by
      refine ⟨htc, hbig, hqt, h.path.cons (fun hv => hout hv hqt), ?_, ?_⟩
      · simpa only [Walk.support_cons, List.tail_cons] using hout
      · intro x y hxt hyt hxy
        apply w.support_subset_support_cons hqy
        by_cases hy : y = p
        · exact hy ▸ w.start_mem_support
        by_cases hys : y ∈ s
        · exact (hyt (hclose hxt (Finset.mem_erase.mpr ⟨hy, hys⟩) hxy)).elim
        · exact h.boundary (hts hxt) hys hxy
    exact search h'
  · exact ⟨s, p, w, h, hmore⟩
termination_by s.card
decreasing_by exact (Finset.card_le_card ht).trans_lt (Finset.card_erase_lt_of_mem h.tip)

/-- Start in a largest connected set of the whole graph; before the first step the
path is just its chosen tip and the set has no exterior neighbors. -/
private theorem find_stop (h : HasGiant G Finset.univ) :
    ∃ (s : Finset V) (p a : V) (w : G.Walk p a), SearchAt G s w ∧ ¬ HasGiant G (s.erase p) := by
  obtain ⟨s, -, hsc, hbig, hclosed⟩ := choose_giant h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hstart : SearchAt G s (.nil : G.Walk p p) := by
    refine ⟨hsc, hbig, hp, Walk.IsPath.nil, by simp, ?_⟩
    intro x y hx hy hxy
    exact (hy (hclosed hx (Finset.mem_univ y) hxy)).elim
  obtain ⟨t, q, w, hw⟩ := search hstart
  exact ⟨t, q, p, w, hw⟩

/-- An exterior neighbor at index greater than `L` closes a long cycle: go out along
the path to that neighbor, take the edge into `s`, then return to the tip inside `s`. -/
private lemma boundary_index {s : Finset V} {p a : V} {w : G.Walk p a}
    (h : SearchAt G s w) {L : ℕ} (hL : 1 ≤ L)
    (hcycles : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≤ L)
    {x y : V} (hx : x ∈ s) (hy : y ∉ s) (hxy : G.Adj x y) :
    w.support.idxOf y ≤ L := by
  by_contra! hlong
  have hmem := h.boundary hx hy hxy
  let q := w.takeUntil y hmem
  have hlen : L < q.length := by simpa only [q, Walk.length_takeUntil] using hlong
  obtain ⟨r, hr, hrS⟩ := path_within h.connected hx h.tip
  let back := Walk.cons hxy.symm r
  have hb : back.IsPath := hr.cons (fun hys => hy (hrS y hys))
  have hsub : q.support.tail ⊆ w.support.tail := by
    simpa only [q, List.drop_one] using ((w.support_takeUntil_prefix_support hmem).drop 1).subset
  have hd : q.support.tail.Disjoint back.support.tail := by
    refine List.disjoint_left.mpr fun z hz hzb => ?_
    exact h.tail_out (hsub hz) (hrS z (by simpa only [back, Walk.support_cons, List.tail_cons] using hzb))
  have hq : q.IsPath := h.path.takeUntil hmem
  have hc := hq.isCycle_append hb hd (Or.inl (hL.trans_lt hlen))
  have hle := hcycles _ _ hc
  rw [Walk.length_append] at hle
  omega

end CircumferenceSeparator

open CircumferenceSeparator

/-- Connected-set form of the balanced separator: every connected induced vertex set
disjoint from the separator has at most half the vertices of the original graph. -/
theorem exists_balanced_separator_connected_sets {V : Type*} [Fintype V] (G : SimpleGraph V)
    {L : ℕ} (hL : 1 ≤ L) (hcycles : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≤ L) :
    ∃ R : Finset V, R.card ≤ L + 1 ∧ ∀ U : Finset V, Disjoint U R →
      (G.induce (U : Set V)).Connected → 2 * U.card ≤ Fintype.card V := by
  classical
  by_cases hg : HasGiant G Finset.univ
  · obtain ⟨s, p, a, w, h, hstop⟩ := find_stop hg
    let R := (Finset.range (L + 1)).image w.getVert
    have hpR : p ∈ R := by
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), w.getVert_zero⟩
    have hbd {x y : V} (hx : x ∈ s) (hy : y ∉ s) (hxy : G.Adj x y) : y ∈ R := by
      refine Finset.mem_image.mpr ⟨w.support.idxOf y, Finset.mem_range.mpr ?_,
        w.getVert_support_idxOf (h.boundary hx hy hxy)⟩
      exact Nat.lt_succ_of_le (boundary_index h hL hcycles hx hy hxy)
    refine ⟨R, (Finset.card_image_le).trans (Finset.card_range _).le, ?_⟩
    intro U hUR hUc
    by_cases hdis : Disjoint U s
    · -- The entire set lies outside the old giant.
      have hsub : U ⊆ sᶜ := fun v hv => Finset.mem_compl.mpr (Finset.disjoint_left.mp hdis hv)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_compl] at hcard
      have hbig := h.large
      omega
    -- `U` meets the giant and cannot cross its boundary without meeting `R`.
    obtain ⟨x, hxu, hxs⟩ := Finset.not_disjoint_iff.mp hdis
    have hUs : U ⊆ s := by
      intro y hyu
      by_contra hys
      obtain ⟨v, -, hvs, z, hzu, hzs, hvz⟩ := crossing hUc.preconnected hxu hyu hxs hys
      exact Finset.disjoint_left.mp hUR hzu (hbd hvs hzs hvz)
    have hpU : p ∉ U := fun hp => Finset.disjoint_left.mp hUR hp hpR
    exact not_lt.mp (fun hbig => hstop ⟨U, Finset.subset_erase.mpr ⟨hUs, hpU⟩, hUc, hbig⟩)
  · refine ⟨∅, by simp, fun U _ hUc => not_lt.mp fun hbig => ?_⟩
    exact hg ⟨U, Finset.subset_univ _, hUc, hbig⟩

/-- **Balanced separator for bounded circumference.** If all simple cycles have length at most
`L ≥ 1`, one can remove at most `L + 1` vertices so that every remaining connected component
has at most half as many vertices as the original graph. -/
theorem exists_balanced_separator_of_cycle_length_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {L : ℕ} (hL : 1 ≤ L) (hcycles : ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≤ L) :
    ∃ R : Finset V, R.card ≤ L + 1 ∧
      ∀ C : (G.induce (R : Set V)ᶜ).ConnectedComponent, 2 * C.supp.ncard ≤ Fintype.card V := by
  classical
  obtain ⟨R, hsize, hbal⟩ := exists_balanced_separator_connected_sets G hL hcycles
  refine ⟨R, hsize, fun C => ?_⟩
  -- Regard the support of the component as a set in the *original* vertex type.
  let s : Set V := Subtype.val '' C.supp
  have hc : (G.induce s).Connected := by
    let f : C.toSimpleGraph →g G.induce s :=
      { toFun := fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
        map_rel' := fun h => h }
    apply C.connected_toSimpleGraph.map f
    rintro ⟨_, ⟨z, hz, rfl⟩⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hdis : Disjoint s.toFinset R := by
    refine Finset.disjoint_left.mpr fun y hy => ?_
    obtain ⟨z, -, rfl⟩ := Set.mem_toFinset.mp hy
    exact z.property
  have h := hbal s.toFinset hdis (by rw [Set.coe_toFinset]; exact hc)
  have hcard : s.ncard = C.supp.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  rwa [← Set.ncard_eq_toFinset_card', hcard] at h

end E184Aux
