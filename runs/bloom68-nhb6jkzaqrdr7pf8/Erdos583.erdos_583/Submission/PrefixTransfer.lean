import Submission.StarDecomp

/-!
# Two-Path Prefix Transfer and Permutation Invariance

This file proves permutation invariance of `IsPathListDecomp` and `decompEndCount`,
two-path replacement helpers, absorbing `prefixTransfer` (`absorb_missing_edge_of_internal_endpoint`),
non-absorbing `prefixTransfer` (`nonabsorbing_prefixTransfer`), and disjoint shared-endpoint merging
(`absorb_missing_edge_of_disjoint_merge`).
-/

open SimpleGraph

namespace Erdos583

universe u

variable {V : Type u}

/- ### Section 1: Permutation Invariance of `decompEdges`, `IsPathListDecomp`, and `decompEndCount` -/

lemma decompEdges_perm [DecidableEq V] {D1 D2 : List (List V)} (h : D1.Perm D2) :
    decompEdges D1 = decompEdges D2 := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp [decompEdges_cons, ih]
  | swap p q l =>
    simp [decompEdges_cons, ← Finset.union_assoc, Finset.union_comm (pathEdges p) (pathEdges q)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma IsPathListDecomp.perm [DecidableEq V] {G : SimpleGraph V} {D1 D2 : List (List V)}
    (hD : IsPathListDecomp G D1) (h : D1.Perm D2) :
    IsPathListDecomp G D2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hD.ne_nil p (h.mem_iff.mpr hp)
  · intro p hp
    exact hD.nodup p (h.mem_iff.mpr hp)
  · exact (h.pairwise_iff (fun hdisj ↦ hdisj.symm)).mp hD.pairwise_disjoint
  · rw [← decompEdges_perm h, hD.coe_decompEdges]

lemma decompEndCount_perm [DecidableEq V] {D1 D2 : List (List V)} (h : D1.Perm D2) (z : V) :
    decompEndCount D1 z = decompEndCount D2 z :=
  (h.map (fun p ↦ endCount p z)).sum_eq

/- ### Section 2: Two-Path Replacement Helpers on `p :: q :: D_rest` -/

/-- Replacing the first two paths `p, q` in `p :: q :: D` with `p', q'` when
`pathEdges p' ∪ pathEdges q' = insert e (pathEdges p ∪ pathEdges q)` and `Disjoint (pathEdges p') (pathEdges q')`. -/
lemma IsPathListDecomp.extend_two_front [DecidableEq V] {G G' : SimpleGraph V}
    {D : List (List V)} {p q p' q' : List V} {e : Sym2 V}
    (hD : IsPathListDecomp G' (p :: q :: D))
    (hp'_ne : p' ≠ []) (hq'_ne : q' ≠ [])
    (hp'_nodup : p'.Nodup) (hq'_nodup : q'.Nodup)
    (hdisj_pq' : Disjoint (pathEdges p') (pathEdges q'))
    (hedges_pq' : pathEdges p' ∪ pathEdges q' = insert e (pathEdges p ∪ pathEdges q))
    (he_not_mem : e ∉ G'.edgeSet)
    (hG_edges : G.edgeSet = insert e G'.edgeSet) :
    IsPathListDecomp G (p' :: q' :: D) := by
  have hpw := hD.pairwise_disjoint
  rw [List.pairwise_cons, List.pairwise_cons] at hpw
  rcases hpw with ⟨hp_rest, hq_rest, hpw_D⟩
  have h_union_disj : ∀ r ∈ D, Disjoint (pathEdges p' ∪ pathEdges q') (pathEdges r) := by
    intro r hr
    rw [hedges_pq', Finset.disjoint_insert_left, Finset.disjoint_union_left]
    have he_not_r : e ∉ pathEdges r := fun her ↦
      he_not_mem (hD.pathEdges_subset (by simp [hr]) her)
    exact ⟨he_not_r, hp_rest r (List.mem_cons_of_mem q hr), hq_rest r hr⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr1
    · exact hp'_ne
    · rcases List.mem_cons.mp hr1 with rfl | hr2
      · exact hq'_ne
      · exact hD.ne_nil r (by simp [hr2])
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr1
    · exact hp'_nodup
    · rcases List.mem_cons.mp hr1 with rfl | hr2
      · exact hq'_nodup
      · exact hD.nodup r (by simp [hr2])
  · rw [List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, hpw_D⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hdisj_pq'
      · exact Disjoint.mono_left Finset.subset_union_left (h_union_disj r hr')
    · intro r hr
      exact Disjoint.mono_left Finset.subset_union_right (h_union_disj r hr)
  · have hdecomp : decompEdges (p' :: q' :: D) = insert e (decompEdges (p :: q :: D)) := by
      simp only [decompEdges_cons, ← Finset.union_assoc, hedges_pq', Finset.insert_union]
    rw [hdecomp, Finset.coe_insert, hD.coe_decompEdges, hG_edges]

/-- Replacing the first two paths `p, q` in `p :: q :: D` with `p', q'` when
`pathEdges p' ∪ pathEdges q' = pathEdges p ∪ pathEdges q` and `Disjoint (pathEdges p') (pathEdges q')`. -/
lemma IsPathListDecomp.reconfig_two_front [DecidableEq V] {G' : SimpleGraph V}
    {D : List (List V)} {p q p' q' : List V}
    (hD : IsPathListDecomp G' (p :: q :: D))
    (hp'_ne : p' ≠ []) (hq'_ne : q' ≠ [])
    (hp'_nodup : p'.Nodup) (hq'_nodup : q'.Nodup)
    (hdisj_pq' : Disjoint (pathEdges p') (pathEdges q'))
    (hedges_pq' : pathEdges p' ∪ pathEdges q' = pathEdges p ∪ pathEdges q) :
    IsPathListDecomp G' (p' :: q' :: D) := by
  have hpw := hD.pairwise_disjoint
  rw [List.pairwise_cons, List.pairwise_cons] at hpw
  rcases hpw with ⟨hp_rest, hq_rest, hpw_D⟩
  have h_union_disj : ∀ r ∈ D, Disjoint (pathEdges p' ∪ pathEdges q') (pathEdges r) := by
    intro r hr
    rw [hedges_pq', Finset.disjoint_union_left]
    exact ⟨hp_rest r (List.mem_cons_of_mem q hr), hq_rest r hr⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr1
    · exact hp'_ne
    · rcases List.mem_cons.mp hr1 with rfl | hr2
      · exact hq'_ne
      · exact hD.ne_nil r (by simp [hr2])
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr1
    · exact hp'_nodup
    · rcases List.mem_cons.mp hr1 with rfl | hr2
      · exact hq'_nodup
      · exact hD.nodup r (by simp [hr2])
  · rw [List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, hpw_D⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hdisj_pq'
      · exact Disjoint.mono_left Finset.subset_union_left (h_union_disj r hr')
    · intro r hr
      exact Disjoint.mono_left Finset.subset_union_right (h_union_disj r hr)
  · have hdecomp : decompEdges (p' :: q' :: D) = decompEdges (p :: q :: D) := by
      simp only [decompEdges_cons, ← Finset.union_assoc, hedges_pq']
    rw [hdecomp, hD.coe_decompEdges]

/- ### Section 3: Path Edge Disjointness and Endpoint Identities for `prefixTransfer` -/

lemma not_self_mem_pathEdges [DecidableEq V] :
    ∀ {p : List V} (_hnodup : p.Nodup) (x : V), s(x, x) ∉ pathEdges p
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | u :: v :: rest, hnodup, x => by
    rw [pathEdges_cons_cons, Finset.mem_insert, Sym2.eq_iff, not_or]
    have hnodup_cons := List.nodup_cons.mp hnodup
    have huv : u ≠ v := fun h ↦ hnodup_cons.1 (by simp [h])
    refine ⟨?_, not_self_mem_pathEdges hnodup_cons.2 x⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact huv rfl

lemma disjoint_pathEdges_split_nodup [DecidableEq V] {q1 : List V} {b : V} {q2 : List V}
    (hnodup : (q1 ++ b :: q2).Nodup) :
    Disjoint (pathEdges (q1 ++ [b])) (pathEdges (b :: q2)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨hx1, hy1⟩ := fst_snd_mem_of_mem_pathEdges he1
    obtain ⟨hx2, hy2⟩ := fst_snd_mem_of_mem_pathEdges he2
    have h1 : q1 ++ b :: q2 = q1 ++ (b :: q2) := rfl
    rw [List.nodup_append] at hnodup
    rcases hnodup with ⟨_, hnodup2, hdisj⟩
    have hmem_b : ∀ z, z ∈ q1 ++ [b] → z ∈ b :: q2 → z = b := by
      intro z hz1 hz2
      rw [List.mem_append, List.mem_singleton] at hz1
      rcases hz1 with hzq1 | rfl
      · exact absurd rfl (hdisj z hzq1 z hz2)
      · rfl
    have hxb : x = b := hmem_b x hx1 hx2
    have hyb : y = b := hmem_b y hy1 hy2
    subst hxb hyb
    exact not_self_mem_pathEdges hnodup2 _ he2

lemma endCount_prefixTransfer_absorb [DecidableEq V]
    (r_p q1 : List V) (a b : V) (q2 : List V) (z : V) :
    endCount (q1 ++ b :: r_p) z + endCount (a :: b :: q2) z + (if b = z then 1 else 0) =
      endCount (b :: r_p) z + endCount (q1 ++ b :: q2) z + (if a = z then 1 else 0) := by
  have hne_p' : q1 ++ b :: r_p ≠ [] := by simp
  have hne_q' : a :: b :: q2 ≠ [] := List.cons_ne_nil _ _
  have hne_p : b :: r_p ≠ [] := List.cons_ne_nil _ _
  have hne_q : q1 ++ b :: q2 ≠ [] := by simp
  have hhead_p' : (q1 ++ b :: r_p).head hne_p' = (q1 ++ b :: q2).head hne_q := by
    cases q1 <;> rfl
  have hlast_p' : (q1 ++ b :: r_p).getLast hne_p' = (b :: r_p).getLast hne_p := by
    simp
  have hlast_q' : (a :: b :: q2).getLast hne_q' = (q1 ++ b :: q2).getLast hne_q := by
    have h1 : (a :: b :: q2).getLast hne_q' = (b :: q2).getLast (List.cons_ne_nil b q2) :=
      List.getLast_cons (List.cons_ne_nil b q2)
    have h2 : (q1 ++ b :: q2).getLast hne_q = (b :: q2).getLast (List.cons_ne_nil b q2) := by
      simp
    exact h1.trans h2.symm
  unfold endCount
  rw [dif_pos hne_p', dif_pos hne_q', dif_pos hne_p, dif_pos hne_q,
    hhead_p', hlast_p', List.head_cons, hlast_q', List.head_cons]
  omega

lemma endCount_prefixTransfer_nonabsorb [DecidableEq V]
    (r_p q1 : List V) (b : V) (q2 : List V) (z : V) :
    endCount (q1 ++ b :: r_p) z + endCount (b :: q2) z =
      endCount (b :: r_p) z + endCount (q1 ++ b :: q2) z := by
  have hne_p' : q1 ++ b :: r_p ≠ [] := by simp
  have hne_q'' : b :: q2 ≠ [] := List.cons_ne_nil _ _
  have hne_p : b :: r_p ≠ [] := List.cons_ne_nil _ _
  have hne_q : q1 ++ b :: q2 ≠ [] := by simp
  have hhead_p' : (q1 ++ b :: r_p).head hne_p' = (q1 ++ b :: q2).head hne_q := by
    cases q1 <;> rfl
  have hlast_p' : (q1 ++ b :: r_p).getLast hne_p' = (b :: r_p).getLast hne_p := by
    simp
  have hlast_q : (q1 ++ b :: q2).getLast hne_q = (b :: q2).getLast hne_q'' := by
    simp
  unfold endCount
  rw [dif_pos hne_p', dif_pos hne_q'', dif_pos hne_p, dif_pos hne_q,
    hhead_p', hlast_p', hlast_q, List.head_cons, List.head_cons]
  omega

/- ### Section 4: Main Two-Path Prefix Transfer Theorems -/

/-- Absorbing Prefix Transfer (`absorb_missing_edge_of_internal_endpoint`):
Given `D` decomposing `G \ {s(a, b)}` (`G.Adj a b`) containing `p = b :: r_p` and
`q = q1 ++ b :: q2` at distinct positions in `D` (`D.Perm (p :: q :: D_rest)`), if `q1.Disjoint p`
and `a ∉ b :: q2`, then replacing `p, q` with `p' = q1 ++ b :: r_p` and `q' = a :: b :: q2`
yields a decomposition `D'` of `G` of the same length, shifting one endpoint from `b` to `a`. -/
theorem absorb_missing_edge_of_internal_endpoint [DecidableEq V] {G : SimpleGraph V}
    {D D_rest : List (List V)} {a b : V} {r_p q1 q2 : List V}
    (hD : IsPathListDecomp (G.deleteEdges {s(a, b)}) D)
    (hperm : D.Perm ((b :: r_p) :: (q1 ++ b :: q2) :: D_rest))
    (hab : G.Adj a b)
    (hdisj_q1 : q1.Disjoint (b :: r_p))
    (ha_not : a ∉ b :: q2) :
    ∃ D' : List (List V),
      IsPathListDecomp G D' ∧
      D'.length = D.length ∧
      (∀ z, decompEndCount D' z + (if b = z then 1 else 0) =
        decompEndCount D z + (if a = z then 1 else 0)) := by
  have hD0 : IsPathListDecomp (G.deleteEdges {s(a, b)}) ((b :: r_p) :: (q1 ++ b :: q2) :: D_rest) :=
    hD.perm hperm
  let p := b :: r_p
  let q := q1 ++ b :: q2
  let p' := q1 ++ b :: r_p
  let q' := a :: b :: q2
  have hp_nodup : p.Nodup := hD0.nodup p (by simp [p])
  have hq_nodup : q.Nodup := hD0.nodup q (by simp [q])
  have hp'_ne : p' ≠ [] := by simp [p']
  have hq'_ne : q' ≠ [] := List.cons_ne_nil _ _
  have hq1_nodup : q1.Nodup := (List.nodup_append.mp hq_nodup).1
  have hbq2_nodup : (b :: q2).Nodup := (List.nodup_append.mp hq_nodup).2.1
  have hp'_nodup : p'.Nodup := hq1_nodup.append hp_nodup hdisj_q1
  have hq'_nodup : q'.Nodup := List.nodup_cons.mpr ⟨ha_not, hbq2_nodup⟩
  have hp_disj_q : Disjoint (pathEdges p) (pathEdges q) :=
    (List.pairwise_cons.mp hD0.pairwise_disjoint).1 q (by simp [q])
  have hq_edges : pathEdges q = pathEdges (q1 ++ [b]) ∪ pathEdges (b :: q2) :=
    pathEdges_append_cons q1 b q2
  have hp'_edges : pathEdges p' = pathEdges (q1 ++ [b]) ∪ pathEdges p :=
    pathEdges_append_cons q1 b r_p
  have hq'_edges : pathEdges q' = insert s(a, b) (pathEdges (b :: q2)) := rfl
  have he_not_mem : s(a, b) ∉ (G.deleteEdges {s(a, b)}).edgeSet := by
    simp [edgeSet_deleteEdges]
  have he_not_p' : s(a, b) ∉ pathEdges p' := by
    rw [hp'_edges, Finset.mem_union, not_or]
    have hq1b_sub : pathEdges (q1 ++ [b]) ⊆ pathEdges q := by
      rw [hq_edges]
      exact Finset.subset_union_left
    exact ⟨fun h ↦ he_not_mem (hD0.pathEdges_subset (by simp [q]) (hq1b_sub h)),
      fun h ↦ he_not_mem (hD0.pathEdges_subset (by simp [p]) h)⟩
  have hdisj_pq' : Disjoint (pathEdges p') (pathEdges q') := by
    rw [hq'_edges, Finset.disjoint_insert_right]
    refine ⟨he_not_p', ?_⟩
    rw [hp'_edges, Finset.disjoint_union_left]
    refine ⟨disjoint_pathEdges_split_nodup hq_nodup, ?_⟩
    exact Disjoint.mono_right (by rw [hq_edges]; exact Finset.subset_union_right) hp_disj_q
  have hedges_pq' : pathEdges p' ∪ pathEdges q' = insert s(a, b) (pathEdges p ∪ pathEdges q) := by
    ext e
    simp only [hp'_edges, hq'_edges, hq_edges, Finset.mem_union, Finset.mem_insert]
    tauto
  have hG_edges : G.edgeSet = insert s(a, b) (G.deleteEdges {s(a, b)}).edgeSet := by
    ext e
    simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    have hab_mem : s(a, b) ∈ G.edgeSet := by simpa [mem_edgeSet] using hab
    by_cases h : e = s(a, b) <;> subst_vars <;> tauto
  have hD' := hD0.extend_two_front hp'_ne hq'_ne hp'_nodup hq'_nodup hdisj_pq' hedges_pq'
    he_not_mem hG_edges
  refine ⟨p' :: q' :: D_rest, hD', ?_, fun z ↦ ?_⟩
  · have hlen := hperm.length_eq
    simp [hlen]
  · have hperm_end := decompEndCount_perm hperm z
    have hc := endCount_prefixTransfer_absorb r_p q1 a b q2 z
    simp only [decompEndCount_cons, p', q'] at hperm_end ⊢
    omega

/-- Non-Absorbing Prefix Transfer (`nonabsorbing_prefixTransfer`):
Given `D` decomposing `G'` containing `p = b :: r_p` and `q = q1 ++ b :: q2` at distinct positions
(`D.Perm (p :: q :: D_rest)`), if `q1.Disjoint p`, then replacing `p, q` with
`p' = q1 ++ b :: r_p` and `q'' = b :: q2` preserves `IsPathListDecomp G'`, length, and all endpoint counts. -/
theorem nonabsorbing_prefixTransfer [DecidableEq V] {G' : SimpleGraph V}
    {D D_rest : List (List V)} {b : V} {r_p q1 q2 : List V}
    (hD : IsPathListDecomp G' D)
    (hperm : D.Perm ((b :: r_p) :: (q1 ++ b :: q2) :: D_rest))
    (hdisj_q1 : q1.Disjoint (b :: r_p)) :
    IsPathListDecomp G' ((q1 ++ b :: r_p) :: (b :: q2) :: D_rest) ∧
    ((q1 ++ b :: r_p) :: (b :: q2) :: D_rest).length = D.length ∧
    (∀ z, decompEndCount ((q1 ++ b :: r_p) :: (b :: q2) :: D_rest) z = decompEndCount D z) := by
  have hD0 : IsPathListDecomp G' ((b :: r_p) :: (q1 ++ b :: q2) :: D_rest) := hD.perm hperm
  let p := b :: r_p
  let q := q1 ++ b :: q2
  let p' := q1 ++ b :: r_p
  let q'' := b :: q2
  have hp_nodup : p.Nodup := hD0.nodup p (by simp [p])
  have hq_nodup : q.Nodup := hD0.nodup q (by simp [q])
  have hp'_ne : p' ≠ [] := by simp [p']
  have hq''_ne : q'' ≠ [] := List.cons_ne_nil _ _
  have hq1_nodup : q1.Nodup := (List.nodup_append.mp hq_nodup).1
  have hbq2_nodup : (b :: q2).Nodup := (List.nodup_append.mp hq_nodup).2.1
  have hp'_nodup : p'.Nodup := hq1_nodup.append hp_nodup hdisj_q1
  have hp_disj_q : Disjoint (pathEdges p) (pathEdges q) :=
    (List.pairwise_cons.mp hD0.pairwise_disjoint).1 q (by simp [q])
  have hq_edges : pathEdges q = pathEdges (q1 ++ [b]) ∪ pathEdges (b :: q2) :=
    pathEdges_append_cons q1 b q2
  have hp'_edges : pathEdges p' = pathEdges (q1 ++ [b]) ∪ pathEdges p :=
    pathEdges_append_cons q1 b r_p
  have hdisj_pq'' : Disjoint (pathEdges p') (pathEdges q'') := by
    rw [hp'_edges, Finset.disjoint_union_left]
    refine ⟨disjoint_pathEdges_split_nodup hq_nodup, ?_⟩
    exact Disjoint.mono_right (by rw [hq_edges]; exact Finset.subset_union_right) hp_disj_q
  have hedges_pq'' : pathEdges p' ∪ pathEdges q'' = pathEdges p ∪ pathEdges q := by
    ext e
    simp only [hp'_edges, hq_edges, q'', Finset.mem_union]
    tauto
  have hD' := hD0.reconfig_two_front hp'_ne hq''_ne hp'_nodup hbq2_nodup hdisj_pq'' hedges_pq''
  refine ⟨hD', ?_, fun z ↦ ?_⟩
  · have hlen := hperm.length_eq
    simp [hlen]
  · have hperm_end := decompEndCount_perm hperm z
    have hc := endCount_prefixTransfer_nonabsorb r_p q1 b q2 z
    simp only [decompEndCount_cons] at hperm_end ⊢
    omega

/-- Disjoint Shared-Endpoint Merge (`absorb_missing_edge_of_disjoint_merge`):
If two paths `p = z :: r_p` and `q = q1 ++ [z]` at distinct positions in `D` share an endpoint `z`
with `q1.Disjoint p`, then merging `p` and `q` into `q1 ++ z :: r_p` and adding `[a, b]` yields
a decomposition of `G` of the same length as `D`. -/
theorem absorb_missing_edge_of_disjoint_merge [DecidableEq V] {G : SimpleGraph V}
    {D D_rest : List (List V)} {a b z : V} {r_p q1 : List V}
    (hD : IsPathListDecomp (G.deleteEdges {s(a, b)}) D)
    (hperm : D.Perm ((z :: r_p) :: (q1 ++ [z]) :: D_rest))
    (hab : G.Adj a b)
    (hdisj_q1 : q1.Disjoint (z :: r_p)) :
    ∃ D' : List (List V),
      IsPathListDecomp G D' ∧
      D'.length = D.length := by
  have hD0 : IsPathListDecomp (G.deleteEdges {s(a, b)}) ((z :: r_p) :: (q1 ++ [z]) :: D_rest) :=
    hD.perm hperm
  let p := z :: r_p
  let q := q1 ++ [z]
  let p' := q1 ++ z :: r_p
  let q' := [a, b]
  have hp_nodup : p.Nodup := hD0.nodup p (by simp [p])
  have hq_nodup : q.Nodup := hD0.nodup q (by simp [q])
  have hp'_ne : p' ≠ [] := by simp [p']
  have hq'_ne : q' ≠ [] := by simp [q']
  have hq1_nodup : q1.Nodup := (List.nodup_append.mp hq_nodup).1
  have hp'_nodup : p'.Nodup := hq1_nodup.append hp_nodup hdisj_q1
  have hq'_nodup : q'.Nodup := by simp [q', G.ne_of_adj hab]
  have hp'_edges : pathEdges p' = pathEdges q ∪ pathEdges p :=
    pathEdges_append_cons q1 z r_p
  have hq'_edges : pathEdges q' = {s(a, b)} := rfl
  have he_not_mem : s(a, b) ∉ (G.deleteEdges {s(a, b)}).edgeSet := by
    simp [edgeSet_deleteEdges]
  have he_not_p' : s(a, b) ∉ pathEdges p' := by
    rw [hp'_edges, Finset.mem_union, not_or]
    exact ⟨fun h ↦ he_not_mem (hD0.pathEdges_subset (by simp [q]) h),
      fun h ↦ he_not_mem (hD0.pathEdges_subset (by simp [p]) h)⟩
  have hdisj_pq' : Disjoint (pathEdges p') (pathEdges q') := by
    rw [hq'_edges, Finset.disjoint_singleton_right]
    exact he_not_p'
  have hedges_pq' : pathEdges p' ∪ pathEdges q' = insert s(a, b) (pathEdges p ∪ pathEdges q) := by
    ext e
    simp only [hp'_edges, hq'_edges, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hG_edges : G.edgeSet = insert s(a, b) (G.deleteEdges {s(a, b)}).edgeSet := by
    ext e
    simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    have hab_mem : s(a, b) ∈ G.edgeSet := by simpa [mem_edgeSet] using hab
    by_cases h : e = s(a, b) <;> subst_vars <;> tauto
  have hD' := hD0.extend_two_front hp'_ne hq'_ne hp'_nodup hq'_nodup hdisj_pq' hedges_pq'
    he_not_mem hG_edges
  refine ⟨p' :: q' :: D_rest, hD', ?_⟩
  have hlen := hperm.length_eq
  simp [hlen]

/- ### Section 5: Path Extraction, Orientation, First-Intersection Split, and Singleton Replacement -/

lemma exists_perm_two_of_ne {D : List (List V)} {p q : List V}
    (hp : p ∈ D) (hq : q ∈ D) (hne : p ≠ q) :
    ∃ D_rest : List (List V), D.Perm (p :: q :: D_rest) := by
  obtain ⟨D1, D2, rfl⟩ := List.append_of_mem hp
  have hperm1 : (D1 ++ p :: D2).Perm (p :: (D1 ++ D2)) := List.perm_middle
  have hq_mem : q ∈ D1 ++ D2 := by
    rw [List.mem_append, List.mem_cons] at hq
    rw [List.mem_append]
    rcases hq with hq1 | rfl | hq2
    · exact Or.inl hq1
    · exact absurd rfl hne
    · exact Or.inr hq2
  obtain ⟨D3, D4, hD12⟩ := List.append_of_mem hq_mem
  have hperm2 : (D1 ++ D2).Perm (q :: (D3 ++ D4)) := by
    rw [hD12]
    exact List.perm_middle
  exact ⟨D3 ++ D4, hperm1.trans (hperm2.cons p)⟩

lemma IsPathListDecomp.reverse_first [DecidableEq V] {G : SimpleGraph V}
    {p : List V} {D : List (List V)} (hD : IsPathListDecomp G (p :: D)) :
    IsPathListDecomp G (p.reverse :: D) :=
  IsPathListDecomp.reverse_single (D1 := []) hD

lemma IsPathListDecomp.reverse_second [DecidableEq V] {G : SimpleGraph V}
    {p q : List V} {D : List (List V)} (hD : IsPathListDecomp G (p :: q :: D)) :
    IsPathListDecomp G (p :: q.reverse :: D) :=
  IsPathListDecomp.reverse_single (D1 := [p]) hD

lemma decompEndCount_reverse_first [DecidableEq V] (p : List V) (D : List (List V)) (z : V) :
    decompEndCount (p.reverse :: D) z = decompEndCount (p :: D) z :=
  decompEndCount_reverse_single [] D p z

lemma decompEndCount_reverse_second [DecidableEq V] (p q : List V) (D : List (List V)) (z : V) :
    decompEndCount (p :: q.reverse :: D) z = decompEndCount (p :: q :: D) z :=
  decompEndCount_reverse_single [p] D q z

/-- Given a vertex list `q` that intersects `p`, split `q` at the FIRST vertex `y ∈ q` belonging
to `p`, so that `q = q1 ++ y :: q2`, `y ∈ p`, and `q1.Disjoint p`. -/
lemma exists_first_mem_split [DecidableEq V] :
    ∀ {q p : List V}, (∃ z ∈ q, z ∈ p) →
    ∃ q1 y q2, q = q1 ++ y :: q2 ∧ y ∈ p ∧ q1.Disjoint p
  | [], _, ⟨_, hz, _⟩ => by cases hz
  | c :: q', p, ⟨z, hz_cq, hz_p⟩ => by
    by_cases hcp : c ∈ p
    · exact ⟨[], c, q', rfl, hcp, List.disjoint_nil_left p⟩
    · rcases List.mem_cons.mp hz_cq with rfl | hzq'
      · exact absurd hz_p hcp
      · obtain ⟨q1, y, q2, hsplit, hyp, hdisj⟩ :=
          exists_first_mem_split ⟨z, hzq', hz_p⟩
        refine ⟨c :: q1, y, q2, by simp [hsplit], hyp, ?_⟩
        exact List.disjoint_cons_left.mpr ⟨hcp, hdisj⟩

/-- If `D` decomposes `G \ {s(a, b)}` (`G.Adj a b`) and contains a singleton path `[z] ∈ D`,
replacing `[z]` with `[a, b]` yields a decomposition of `G` of the same length. -/
theorem absorb_missing_edge_of_singleton [DecidableEq V] {G : SimpleGraph V}
    {D : List (List V)} {a b z : V}
    (hD : IsPathListDecomp (G.deleteEdges {s(a, b)}) D)
    (hab : G.Adj a b)
    (hz : [z] ∈ D) :
    ∃ D' : List (List V),
      IsPathListDecomp G D' ∧
      D'.length = D.length := by
  obtain ⟨D1, D2, rfl⟩ := List.append_of_mem hz
  have hp'_ne : [a, b] ≠ [] := by simp
  have hp'_nodup : [a, b].Nodup := by simp [G.ne_of_adj hab]
  have hp'_edges : pathEdges [a, b] = insert s(a, b) (pathEdges [z]) := rfl
  have he_not_mem : s(a, b) ∉ (G.deleteEdges {s(a, b)}).edgeSet := by
    simp [edgeSet_deleteEdges]
  have hG_edges : G.edgeSet = insert s(a, b) (G.deleteEdges {s(a, b)}).edgeSet := by
    ext e
    simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    have hab_mem : s(a, b) ∈ G.edgeSet := by simpa [mem_edgeSet] using hab
    by_cases h : e = s(a, b) <;> subst_vars <;> tauto
  have hD' := hD.extend_single hp'_ne hp'_nodup hp'_edges he_not_mem hG_edges
  exact ⟨D1 ++ [a, b] :: D2, hD', by simp⟩

end Erdos583
