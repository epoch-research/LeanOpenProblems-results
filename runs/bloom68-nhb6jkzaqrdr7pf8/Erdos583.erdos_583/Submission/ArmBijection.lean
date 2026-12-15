import Submission.PathList

/-!
# Single-Center Arm Reversals and the Arm Bijection

This file formalizes `IsArmAt D u w r` (an arm in a path-list decomposition `D` at center `u`
starting with edge `s(u, w)`), proves that flipping a single arm at `u` moves the missing edge
at `u` from `s(u, (w :: r).getLast _)` to `s(u, w)` while preserving all other arms at `u` and
all `u`-free paths in `D`.
-/

open SimpleGraph

namespace Erdos583

universe u

variable {V : Type u}

/-- Replacing a single path `p` in `D1 ++ p :: D2` with `p.reverse` preserves `IsPathListDecomp`. -/
lemma IsPathListDecomp.reverse_single [DecidableEq V] {G : SimpleGraph V}
    {D1 D2 : List (List V)} {p : List V}
    (hD : IsPathListDecomp G (D1 ++ p :: D2)) :
    IsPathListDecomp G (D1 ++ p.reverse :: D2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [List.mem_append, List.mem_cons] at hq
    rcases hq with hq1 | rfl | hq2
    · exact hD.ne_nil q (List.mem_append_left _ hq1)
    · simpa using hD.ne_nil p (by simp)
    · exact hD.ne_nil q (List.mem_append_right _ (List.mem_cons_of_mem p hq2))
  · intro q hq
    rw [List.mem_append, List.mem_cons] at hq
    rcases hq with hq1 | rfl | hq2
    · exact hD.nodup q (List.mem_append_left _ hq1)
    · simpa using hD.nodup p (by simp)
    · exact hD.nodup q (List.mem_append_right _ (List.mem_cons_of_mem p hq2))
  · refine pairwise_disjoint_replace hD.pairwise_disjoint (fun q _ hdisj ↦ ?_)
    simpa [pathEdges_reverse] using hdisj
  · have hdecomp : decompEdges (D1 ++ p.reverse :: D2) = decompEdges (D1 ++ p :: D2) := by
      simp [decompEdges_append, decompEdges_cons, pathEdges_reverse]
    rw [hdecomp, hD.coe_decompEdges]

/-- In a nodup list, splitting at a vertex `u` is unique. -/
lemma nodup_append_cons_inj :
    ∀ {p1 q1 : List V} {u : V} {s1 s2 : List V},
    (p1 ++ u :: s1).Nodup →
    p1 ++ u :: s1 = q1 ++ u :: s2 →
    p1 = q1 ∧ s1 = s2
  | [], [], _, _, _, _, h => by
    simp only [List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | [], a :: q1, u, s1, s2, hnodup, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [List.nil_append, List.nodup_cons] at hnodup
    exact absurd (by simp : u ∈ q1 ++ u :: s2) hnodup.1
  | a :: p1, [], u, s1, s2, hnodup, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, h⟩
    simp only [List.cons_append, List.nodup_cons] at hnodup
    exact absurd (by simp : a ∈ p1 ++ a :: s1) hnodup.1
  | a :: p1, b :: q1, u, s1, s2, hnodup, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, h⟩
    rw [List.cons_append, List.nodup_cons] at hnodup
    obtain ⟨hpq, hs⟩ := nodup_append_cons_inj hnodup.2 h
    exact ⟨congrArg (a :: ·) hpq, hs⟩

/-- `IsArmAt D u w r` means `w :: r` is the arm at `u` in `D` starting with `s(u, w)`. -/
def IsArmAt (D : List (List V)) (u w : V) (r : List V) : Prop :=
  ∃ p ∈ D, (∃ p1, p = p1 ++ u :: w :: r) ∨ (∃ p1, p.reverse = p1 ++ u :: w :: r)

lemma IsArmAt.reverse_single {D1 D2 : List (List V)} {p : List V} {u w : V} {r : List V}
    (h : IsArmAt (D1 ++ p :: D2) u w r) :
    IsArmAt (D1 ++ p.reverse :: D2) u w r := by
  rcases h with ⟨q, hq, hsplit⟩
  rw [List.mem_append, List.mem_cons] at hq
  rcases hq with hq1 | rfl | hq2
  · exact ⟨q, List.mem_append_left _ hq1, hsplit⟩
  · refine ⟨q.reverse, by simp, ?_⟩
    rw [List.reverse_reverse]
    exact hsplit.symm
  · exact ⟨q, List.mem_append_right _ (List.mem_cons_of_mem p.reverse hq2), hsplit⟩

/-- Every neighbor `w` of `u` in `G'` has an arm `IsArmAt D u w r` in any decomposition `D` of `G'`. -/
lemma exists_isArmAt_of_adj [DecidableEq V] {G' : SimpleGraph V} {D : List (List V)}
    (hD : IsPathListDecomp G' D) {u w : V} (hadj : G'.Adj u w) :
    ∃ r : List V, IsArmAt D u w r := by
  have he : s(u, w) ∈ G'.edgeSet := by simpa [mem_edgeSet] using hadj
  rw [← hD.coe_decompEdges, Finset.mem_coe, mem_decompEdges_iff] at he
  obtain ⟨p, hp, hep⟩ := he
  rcases exists_split_of_mem_pathEdges hep with ⟨p1, r, rfl⟩ | ⟨p1, r, rfl⟩
  · exact ⟨r, p1 ++ u :: w :: r, hp, Or.inl ⟨p1, rfl⟩⟩
  · refine ⟨p1.reverse, p1 ++ w :: u :: r, hp, Or.inr ⟨r.reverse, ?_⟩⟩
    simp [List.reverse_cons, List.append_assoc]

/-- Number of endpoints (out of `head` and `getLast`) of `p` equal to `x`. -/
def endCount [DecidableEq V] (p : List V) (x : V) : ℕ :=
  if hp : p ≠ [] then
    (if p.head hp = x then 1 else 0) + (if p.getLast hp = x then 1 else 0)
  else 0

/-- Total number of path endpoints in `D` equal to `x`. -/
def decompEndCount [DecidableEq V] (D : List (List V)) (x : V) : ℕ :=
  (D.map (fun p ↦ endCount p x)).sum

lemma endCount_reverse [DecidableEq V] (p : List V) (z : V) :
    endCount p.reverse z = endCount p z := by
  by_cases hp : p = []
  · subst hp; rfl
  · have hrev : p.reverse ≠ [] := by simpa using hp
    unfold endCount
    rw [dif_pos hrev, dif_pos hp, List.head_reverse hrev, List.getLast_reverse hrev]
    omega

lemma decompEndCount_append [DecidableEq V] (D1 D2 : List (List V)) (z : V) :
    decompEndCount (D1 ++ D2) z = decompEndCount D1 z + decompEndCount D2 z := by
  simp [decompEndCount, List.map_append, List.sum_append]

lemma decompEndCount_cons [DecidableEq V] (p : List V) (D : List (List V)) (z : V) :
    decompEndCount (p :: D) z = endCount p z + decompEndCount D z := by
  simp [decompEndCount]

lemma decompEndCount_reverse_single [DecidableEq V] (D1 D2 : List (List V)) (p : List V) (z : V) :
    decompEndCount (D1 ++ p.reverse :: D2) z = decompEndCount (D1 ++ p :: D2) z := by
  simp [decompEndCount_append, decompEndCount_cons, endCount_reverse]

lemma endCount_lollipopFlip [DecidableEq V] (p1 : List V) (u w : V) (r : List V) {x : V}
    (hx : (w :: r).getLast (List.cons_ne_nil w r) = x) (z : V) :
    endCount (lollipopFlip p1 u w r) z + (if x = z then 1 else 0) =
      endCount (p1 ++ u :: w :: r) z + (if w = z then 1 else 0) := by
  have hne1 : lollipopFlip p1 u w r ≠ [] := lollipopFlip_ne_nil p1 u w r
  have hne2 : p1 ++ u :: w :: r ≠ [] := by simp
  have hhead : (lollipopFlip p1 u w r).head hne1 = (p1 ++ u :: w :: r).head hne2 := by
    cases p1 <;> rfl
  have hlast1 : (lollipopFlip p1 u w r).getLast hne1 = w := by
    simp [lollipopFlip]
  have hlast2 : (p1 ++ u :: w :: r).getLast hne2 = x := by
    have h : (p1 ++ u :: w :: r).getLast hne2 = (w :: r).getLast (List.cons_ne_nil w r) := by
      simp
    exact h.trans hx
  unfold endCount
  rw [dif_pos hne1, dif_pos hne2, hhead, hlast1, hlast2]
  omega

lemma endCount_cons_of_head [DecidableEq V] {q : List V} (hq : q ≠ []) (a : V) {b : V}
    (hb : q.head hq = b) (z : V) :
    endCount (a :: q) z + (if b = z then 1 else 0) =
      endCount q z + (if a = z then 1 else 0) := by
  have hne : a :: q ≠ [] := List.cons_ne_nil a q
  have hlast : (a :: q).getLast hne = q.getLast hq := List.getLast_cons hq
  unfold endCount
  rw [dif_pos hne, dif_pos hq, List.head_cons, hlast, hb]
  omega

/-- Flipping an arm `w :: r` at center `u` ending at `x = (w :: r).getLast _` moves the missing
edge from `s(u, x)` to `s(u, w)`, while preserving all other arms `IsArmAt D u w' r'` (`w' ≠ w`)
and all `u`-free paths in `D`. -/
lemma flip_arm_at_center_aux [DecidableEq V] {G : SimpleGraph V}
    {D1 D2 : List (List V)} {p1 : List V} {u w : V} {r : List V} {x : V}
    (hD : IsPathListDecomp (G.deleteEdges {s(u, x)}) (D1 ++ (p1 ++ u :: w :: r) :: D2))
    (hux : G.Adj u x)
    (hx : (w :: r).getLast (List.cons_ne_nil w r) = x) :
    let p' := lollipopFlip p1 u w r
    IsPathListDecomp (G.deleteEdges {s(u, w)}) (D1 ++ p' :: D2) ∧
    (D1 ++ p' :: D2).length = (D1 ++ (p1 ++ u :: w :: r) :: D2).length ∧
    (∀ w' r', w' ≠ w → IsArmAt (D1 ++ (p1 ++ u :: w :: r) :: D2) u w' r' →
      IsArmAt (D1 ++ p' :: D2) u w' r') ∧
    (∀ q ∈ D1 ++ (p1 ++ u :: w :: r) :: D2, u ∉ q → q ∈ D1 ++ p' :: D2) ∧
    (∀ z, decompEndCount (D1 ++ p' :: D2) z + (if x = z then 1 else 0) =
      decompEndCount (D1 ++ (p1 ++ u :: w :: r) :: D2) z + (if w = z then 1 else 0)) := by
  intro p'
  let p := p1 ++ u :: w :: r
  have hp_nodup : p.Nodup := hD.nodup p (by simp [p])
  have he_out : s(u, w) ∈ pathEdges p := by
    rw [pathEdges_append_cons_cons]
    exact Finset.mem_insert_self _ _
  have hp'_edges : pathEdges p' = insert s(u, x) ((pathEdges p).erase s(u, w)) := by
    rw [← hx]
    exact pathEdges_lollipopFlip hp_nodup
  have he_in_not_mem : s(u, x) ∉ (G.deleteEdges {s(u, x)}).edgeSet := by
    simp [edgeSet_deleteEdges]
  have hG2_edges : (G.deleteEdges {s(u, w)}).edgeSet =
      insert s(u, x) ((G.deleteEdges {s(u, x)}).edgeSet \ {s(u, w)}) := by
    ext e
    simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    have hux_mem : s(u, x) ∈ G.edgeSet := by simpa [mem_edgeSet] using hux
    have h_ne_uw : s(u, x) ≠ s(u, w) := by
      intro heq
      have he_in_p : s(u, x) ∈ pathEdges p := heq ▸ he_out
      exact he_in_not_mem (hD.pathEdges_subset (by simp [p]) he_in_p)
    constructor
    · rintro ⟨heG, he_ne_uw⟩
      by_cases hex : e = s(u, x)
      · exact Or.inl hex
      · exact Or.inr ⟨⟨heG, hex⟩, he_ne_uw⟩
    · rintro (rfl | ⟨⟨heG, _⟩, he_ne_uw⟩)
      · exact ⟨hux_mem, h_ne_uw⟩
      · exact ⟨heG, he_ne_uw⟩
  have hD' : IsPathListDecomp (G.deleteEdges {s(u, w)}) (D1 ++ p' :: D2) :=
    hD.exchange_single (lollipopFlip_ne_nil p1 u w r) (lollipopFlip_nodup hp_nodup)
      he_out hp'_edges he_in_not_mem hG2_edges
  refine ⟨hD', by simp, ?_, ?_, ?_⟩
  · intro w' r' hne ⟨q, hq, hsplit⟩
    rw [List.mem_append, List.mem_cons] at hq
    rcases hq with hq1 | rfl | hq2
    · exact ⟨q, List.mem_append_left _ hq1, hsplit⟩
    · rcases hsplit with ⟨q1, hq1⟩ | ⟨q1, hq1⟩
      · obtain ⟨_, hs⟩ := nodup_append_cons_inj hp_nodup hq1
        injection hs with hww' _
        exact absurd hww'.symm hne
      · have hp_rev : (p1 ++ u :: w :: r).reverse = (w :: r).reverse ++ u :: p1.reverse := by
          simp [List.reverse_cons, List.append_assoc]
        have hp_rev_nodup : ((w :: r).reverse ++ u :: p1.reverse).Nodup := by
          rw [← hp_rev]
          exact List.nodup_reverse.mpr hp_nodup
        rw [hp_rev] at hq1
        obtain ⟨_, hs⟩ := nodup_append_cons_inj hp_rev_nodup hq1
        refine ⟨p', by simp, Or.inr ⟨w :: r, ?_⟩⟩
        simp [p', lollipopFlip, List.reverse_cons, List.append_assoc, hs]
    · exact ⟨q, List.mem_append_right _ (List.mem_cons_of_mem p' hq2), hsplit⟩
  · intro q hq hu_not_q
    rw [List.mem_append, List.mem_cons] at hq ⊢
    rcases hq with hq1 | rfl | hq2
    · exact Or.inl hq1
    · exact absurd (by simp : u ∈ p1 ++ u :: w :: r) hu_not_q
    · exact Or.inr (Or.inr hq2)
  · intro z
    have hflip := endCount_lollipopFlip p1 u w r hx z
    simp only [decompEndCount_append, decompEndCount_cons, p']
    omega

lemma flip_arm_at_center [DecidableEq V] {G : SimpleGraph V}
    {D : List (List V)} {u w : V} {r : List V} {x : V}
    (hD : IsPathListDecomp (G.deleteEdges {s(u, x)}) D)
    (harm : IsArmAt D u w r)
    (hux : G.Adj u x)
    (hx : (w :: r).getLast (List.cons_ne_nil w r) = x) :
    ∃ D' : List (List V),
      IsPathListDecomp (G.deleteEdges {s(u, w)}) D' ∧
      D'.length = D.length ∧
      (∀ w' r', w' ≠ w → IsArmAt D u w' r' → IsArmAt D' u w' r') ∧
      (∀ q ∈ D, u ∉ q → q ∈ D') ∧
      (∀ z, decompEndCount D' z + (if x = z then 1 else 0) =
        decompEndCount D z + (if w = z then 1 else 0)) := by
  rcases harm with ⟨p, hp, hsplit⟩
  obtain ⟨D1, D2, rfl⟩ := List.append_of_mem hp
  rcases hsplit with ⟨p1, rfl⟩ | ⟨p1, hp_rev⟩
  · obtain ⟨hD', hlen, harm', hufree, hend⟩ := flip_arm_at_center_aux hD hux hx
    exact ⟨_, hD', hlen, harm', hufree, hend⟩
  · have hD_rev : IsPathListDecomp (G.deleteEdges {s(u, x)}) (D1 ++ p.reverse :: D2) :=
      hD.reverse_single
    rw [hp_rev] at hD_rev
    obtain ⟨hD', hlen, harm', hufree, hend⟩ := flip_arm_at_center_aux hD_rev hux hx
    refine ⟨_, hD', ?_, ?_, ?_, ?_⟩
    · simp [hlen]
    · intro w' r' hne h_arm
      have h_arm_rev : IsArmAt (D1 ++ p.reverse :: D2) u w' r' := h_arm.reverse_single
      rw [hp_rev] at h_arm_rev
      exact harm' w' r' hne h_arm_rev
    · intro q hq hu
      rw [List.mem_append, List.mem_cons] at hq
      rcases hq with hq1 | rfl | hq2
      · exact List.mem_append_left _ hq1
      · have hu_rev : u ∈ q.reverse := by
          rw [hp_rev]
          simp
        exact absurd (List.mem_reverse.mp hu_rev) hu
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq2)
    · intro z
      have h1 := hend z
      rw [← hp_rev, decompEndCount_reverse_single] at h1
      exact h1

lemma pathEdges_cons_head [DecidableEq V] {p : List V} (hp : p ≠ []) (a : V) :
    pathEdges (a :: p) = insert s(a, p.head hp) (pathEdges p) := by
  cases p with
  | nil => exact absurd rfl hp
  | cons b rest => rfl

/-- If `D` decomposes `G \ {s(a, b)}` and contains a path `q` starting or ending at `b` with
`a ∉ q`, then `s(a, b)` can be absorbed by extending `q` with `a`, yielding a decomposition of `G`
of the same length and shifting one endpoint from `b` to `a`. -/
lemma absorb_missing_edge_of_endpoint [DecidableEq V] {G : SimpleGraph V}
    {D : List (List V)} {a b : V}
    (hD : IsPathListDecomp (G.deleteEdges {s(a, b)}) D)
    (hab : G.Adj a b)
    {q : List V} (hq : q ∈ D) (ha : a ∉ q)
    (hb : q.head (hD.ne_nil q hq) = b ∨ q.getLast (hD.ne_nil q hq) = b) :
    ∃ D' : List (List V),
      IsPathListDecomp G D' ∧
      D'.length = D.length ∧
      (∀ z, decompEndCount D' z + (if b = z then 1 else 0) =
        decompEndCount D z + (if a = z then 1 else 0)) := by
  obtain ⟨D1, D2, rfl⟩ := List.append_of_mem hq
  have hq_ne : q ≠ [] := hD.ne_nil q (by simp)
  have hq_nodup : q.Nodup := hD.nodup q (by simp)
  have he_not_mem : s(a, b) ∉ (G.deleteEdges {s(a, b)}).edgeSet := by
    simp [edgeSet_deleteEdges]
  have hG_edges : G.edgeSet = insert s(a, b) (G.deleteEdges {s(a, b)}).edgeSet := by
    ext e
    simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    have hab_mem : s(a, b) ∈ G.edgeSet := by simpa [mem_edgeSet] using hab
    by_cases h : e = s(a, b) <;> subst_vars <;> tauto
  rcases hb with hhead | hlast
  · let q' := a :: q
    have hq'_edges : pathEdges q' = insert s(a, b) (pathEdges q) := by
      rw [pathEdges_cons_head hq_ne a, hhead]
    have hD' := hD.extend_single (List.cons_ne_nil a q) (List.nodup_cons.mpr ⟨ha, hq_nodup⟩)
      hq'_edges he_not_mem hG_edges
    refine ⟨D1 ++ q' :: D2, hD', by simp, fun z ↦ ?_⟩
    have hc := endCount_cons_of_head hq_ne a hhead z
    simp only [decompEndCount_append, decompEndCount_cons, q']
    omega
  · let q' := a :: q.reverse
    have hq_rev_ne : q.reverse ≠ [] := by simpa using hq_ne
    have hhead_rev : q.reverse.head hq_rev_ne = b := by
      rw [List.head_reverse hq_rev_ne, hlast]
    have hq'_edges : pathEdges q' = insert s(a, b) (pathEdges q) := by
      rw [pathEdges_cons_head hq_rev_ne a, hhead_rev, pathEdges_reverse]
    have ha_rev : a ∉ q.reverse := by simpa using ha
    have hD' := hD.extend_single (List.cons_ne_nil a q.reverse)
      (List.nodup_cons.mpr ⟨ha_rev, List.nodup_reverse.mpr hq_nodup⟩)
      hq'_edges he_not_mem hG_edges
    refine ⟨D1 ++ q' :: D2, hD', by simp, fun z ↦ ?_⟩
    have hc := endCount_cons_of_head hq_rev_ne a hhead_rev z
    rw [endCount_reverse] at hc
    simp only [decompEndCount_append, decompEndCount_cons, q']
    omega

lemma sum_endCount_in [DecidableEq V] (p : List V) (X : Finset V) :
    ∑ x ∈ X, endCount p x =
      if hp : p ≠ [] then
        (if p.head hp ∈ X then 1 else 0) + (if p.getLast hp ∈ X then 1 else 0)
      else 0 := by
  by_cases hp : p ≠ [] <;> simp [endCount, hp, Finset.sum_add_distrib]

lemma sum_decompEndCount_eq [DecidableEq V] (D : List (List V)) (X : Finset V) :
    ∑ x ∈ X, decompEndCount D x = (D.map (fun p ↦ ∑ x ∈ X, endCount p x)).sum := by
  induction D with
  | nil => simp [decompEndCount]
  | cons p rest ih =>
    simp only [decompEndCount, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    exact congrArg (_ + ·) ih

lemma endCount_le_card_arm_edges [DecidableEq V] {p : List V} (hp : p ≠ []) (hnodup : p.Nodup)
    {u : V} {X S : Finset V}
    (hhead : p.head hp ∈ X → ∃ p1 w r, p.reverse = p1 ++ u :: w :: r ∧ w ∈ S)
    (hlast : p.getLast hp ∈ X → ∃ p1 w r, p = p1 ++ u :: w :: r ∧ w ∈ S) :
    ∑ x ∈ X, endCount p x ≤ (pathEdges p ∩ S.image (fun w ↦ s(u, w))).card := by
  rw [sum_endCount_in, dif_pos hp]
  let E_S := S.image (fun w ↦ s(u, w))
  have hmem_L : ∀ {p1 w r}, p.reverse = p1 ++ u :: w :: r → w ∈ S →
      s(u, w) ∈ pathEdges p ∩ E_S := by
    intro p1 w r hrev hwS
    rw [Finset.mem_inter]
    refine ⟨?_, Finset.mem_image_of_mem _ hwS⟩
    rw [← pathEdges_reverse p, hrev, pathEdges_append_cons_cons]
    exact Finset.mem_insert_self _ _
  have hmem_R : ∀ {p1 w r}, p = p1 ++ u :: w :: r → w ∈ S →
      s(u, w) ∈ pathEdges p ∩ E_S := by
    intro p1 w r heq hwS
    rw [Finset.mem_inter]
    refine ⟨?_, Finset.mem_image_of_mem _ hwS⟩
    rw [heq, pathEdges_append_cons_cons]
    exact Finset.mem_insert_self _ _
  by_cases hh : p.head hp ∈ X <;> by_cases hl : p.getLast hp ∈ X
  · simp only [hh, hl, ↓reduceIte]
    obtain ⟨p1L, wL, rL, hrevL, hwL⟩ := hhead hh
    obtain ⟨p1R, wR, rR, heqR, hwR⟩ := hlast hl
    have heL := hmem_L hrevL hwL
    have heR := hmem_R heqR hwR
    have hne : s(u, wL) ≠ s(u, wR) := by
      have hp_rev : p.reverse = (wR :: rR).reverse ++ u :: p1R.reverse := by
        rw [heqR]
        simp [List.reverse_cons, List.append_assoc]
      have hp_rev_nodup : ((wR :: rR).reverse ++ u :: p1R.reverse).Nodup := by
        rw [← hp_rev]
        exact List.nodup_reverse.mpr hnodup
      rw [hp_rev] at hrevL
      obtain ⟨_, hs⟩ := nodup_append_cons_inj hp_rev_nodup hrevL
      have hwL_mem_p1R : wL ∈ p1R := by
        have hmem_rev : wL ∈ p1R.reverse := by
          rw [hs]
          exact List.mem_cons_self
        exact List.mem_reverse.mp hmem_rev
      have hnodupR : (p1R ++ u :: wR :: rR).Nodup := heqR ▸ hnodup
      rw [List.nodup_append] at hnodupR
      have hwL_ne_u : wL ≠ u := hnodupR.2.2 wL hwL_mem_p1R u List.mem_cons_self
      have hwL_ne_wR : wL ≠ wR :=
        hnodupR.2.2 wL hwL_mem_p1R wR (List.mem_cons_of_mem u List.mem_cons_self)
      rw [ne_eq, Sym2.eq_iff, not_or]
      exact ⟨fun h ↦ hwL_ne_wR h.2, fun h ↦ hwL_ne_u h.2⟩
    exact Finset.one_lt_card.mpr ⟨s(u, wL), heL, s(u, wR), heR, hne⟩
  · simp only [hh, hl, ↓reduceIte, add_zero]
    obtain ⟨p1L, wL, rL, hrevL, hwL⟩ := hhead hh
    exact Finset.card_pos.mpr ⟨s(u, wL), hmem_L hrevL hwL⟩
  · simp only [hh, hl, ↓reduceIte, zero_add]
    obtain ⟨p1R, wR, rR, heqR, hwR⟩ := hlast hl
    exact Finset.card_pos.mpr ⟨s(u, wR), hmem_R heqR hwR⟩
  · simp [hh, hl]

lemma sum_card_inter_eq_decompEdges [DecidableEq V] :
    ∀ {D : List (List V)}
      (_hpw : D.Pairwise (fun p1 p2 ↦ Disjoint (pathEdges p1) (pathEdges p2)))
      (E : Finset (Sym2 V)),
    (D.map (fun p ↦ (pathEdges p ∩ E).card)).sum = (decompEdges D ∩ E).card
  | [], _, _ => by simp
  | p :: rest, hpw, E => by
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hp_disj, hpw_rest⟩
    have hdisj_decomp : Disjoint (pathEdges p) (decompEdges rest) := by
      rw [Finset.disjoint_left]
      intro e hep herest
      rw [mem_decompEdges_iff] at herest
      obtain ⟨q, hq, heq⟩ := herest
      exact Finset.disjoint_left.mp (hp_disj q hq) hep heq
    have hdisj_inter : Disjoint (pathEdges p ∩ E) (decompEdges rest ∩ E) :=
      hdisj_decomp.mono Finset.inter_subset_left Finset.inter_subset_left
    simp only [List.map_cons, List.sum_cons, decompEdges_cons, Finset.union_inter_distrib_right]
    rw [Finset.card_union_of_disjoint hdisj_inter, sum_card_inter_eq_decompEdges hpw_rest E]

lemma sum_add_filter_zero_eq [DecidableEq V] (S : Finset V) (f : V → ℕ) :
    ∑ w ∈ S, f w + (S.filter (fun w ↦ f w = 0)).card =
      ∑ w ∈ S, (f w - 1) + S.card := by
  rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun w _ ↦ ?_)
  cases f w <;> simp

/-- The Exact Master Inequality for single-center arm reversals:
If `X = Y ∪ S` (disjoint) is closed under backward arm steps at `u` and has no `u`-free path
endpoints in `D`, then
`∑ y ∈ Y, decompEndCount D y + ∑ w ∈ S, (decompEndCount D w - 1) ≤ |{w ∈ S : decompEndCount D w = 0}|`. -/
theorem master_inequality_of_closed [DecidableEq V] {G1 : SimpleGraph V} {D : List (List V)}
    (hD : IsPathListDecomp G1 D) {u : V} {Y S : Finset V} (hdisj : Disjoint Y S)
    (hhead : ∀ p ∈ D, ∀ hp : p ≠ [], p.head hp ∈ Y ∪ S →
      ∃ p1 w r, p.reverse = p1 ++ u :: w :: r ∧ w ∈ S)
    (hlast : ∀ p ∈ D, ∀ hp : p ≠ [], p.getLast hp ∈ Y ∪ S →
      ∃ p1 w r, p = p1 ++ u :: w :: r ∧ w ∈ S) :
    ∑ y ∈ Y, decompEndCount D y + ∑ w ∈ S, (decompEndCount D w - 1) ≤
      (S.filter (fun w ↦ decompEndCount D w = 0)).card := by
  let X := Y ∪ S
  let E_S := S.image (fun w ↦ s(u, w))
  have hsum_le : ∑ x ∈ X, decompEndCount D x ≤ S.card := by
    rw [sum_decompEndCount_eq]
    have hle1 : (D.map (fun p ↦ ∑ x ∈ X, endCount p x)).sum ≤
        (D.map (fun p ↦ (pathEdges p ∩ E_S).card)).sum := by
      refine List.sum_le_sum (fun p hp ↦ ?_)
      exact endCount_le_card_arm_edges (hD.ne_nil p hp) (hD.nodup p hp)
        (hhead p hp (hD.ne_nil p hp)) (hlast p hp (hD.ne_nil p hp))
    have hle2 : (D.map (fun p ↦ (pathEdges p ∩ E_S).card)).sum ≤ S.card := by
      rw [sum_card_inter_eq_decompEdges hD.pairwise_disjoint E_S]
      exact (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
    exact hle1.trans hle2
  have hsplit_X : ∑ x ∈ X, decompEndCount D x =
      ∑ y ∈ Y, decompEndCount D y + ∑ w ∈ S, decompEndCount D w :=
    Finset.sum_union hdisj
  have hfilter := sum_add_filter_zero_eq S (decompEndCount D)
  omega

/-- Inductive reachability of missing neighbors `x` of `u` from `v` via arm reversals at `u`. -/
inductive ReachableMissing [DecidableEq V] (G : SimpleGraph V) (D : List (List V)) (u v : V) :
    Finset V → V → Prop
  | base : ReachableMissing G D u v ∅ v
  | step {F : Finset V} {x w : V} {r : List V} :
      ReachableMissing G D u v F x →
      w ∉ F → w ≠ v → G.Adj u w →
      IsArmAt D u w r →
      (w :: r).getLast (List.cons_ne_nil w r) = x →
      ReachableMissing G D u v (insert w F) w

lemma ReachableMissing.mem_F [DecidableEq V] {G : SimpleGraph V} {D : List (List V)}
    {u v : V} {F : Finset V} {x : V} (h : ReachableMissing G D u v F x) :
    ∀ z ∈ F, z ≠ v ∧ G.Adj u z ∧ ∃ F_z, ReachableMissing G D u v F_z z := by
  induction h with
  | base => simp
  | @step F x w r h_prev hwF hwv hadj harm hlast ih =>
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzF
    · exact ⟨hwv, hadj, insert z F, ReachableMissing.step h_prev hwF hwv hadj harm hlast⟩
    · exact ih z hzF

lemma ReachableMissing.exists_decomp [DecidableEq V] {G : SimpleGraph V} {D : List (List V)}
    {u v : V} (hD : IsPathListDecomp (G.deleteEdges {s(u, v)}) D) (huv : G.Adj u v)
    {F : Finset V} {x : V} (h : ReachableMissing G D u v F x) :
    G.Adj u x ∧
    ∃ D' : List (List V),
      IsPathListDecomp (G.deleteEdges {s(u, x)}) D' ∧
      D'.length = D.length ∧
      (∀ w' r', w' ∉ F → IsArmAt D u w' r' → IsArmAt D' u w' r') ∧
      (∀ q ∈ D, u ∉ q → q ∈ D') ∧
      (∀ z, decompEndCount D' z + (if v = z then 1 else 0) =
        decompEndCount D z + (if x = z then 1 else 0)) := by
  induction h with
  | base =>
    exact ⟨huv, D, hD, rfl, fun _ _ _ ha ↦ ha, fun _ hq _ ↦ hq, fun _ ↦ rfl⟩
  | @step F x w r _ hwF _ hadj harm hlast ih =>
    rcases ih with ⟨hux, D_x, hD_x, hlen_x, harm_x, hufree_x, hend_x⟩
    have harm_Dx : IsArmAt D_x u w r := harm_x w r hwF harm
    obtain ⟨D_w, hD_w, hlen_w, harm_w, hufree_w, hend_w⟩ :=
      flip_arm_at_center hD_x harm_Dx hux hlast
    refine ⟨hadj, D_w, hD_w, hlen_w.trans hlen_x, ?_, ?_, ?_⟩
    · intro w' r' hw' ha
      rw [Finset.mem_insert, not_or] at hw'
      exact harm_w w' r' hw'.1 (harm_x w' r' hw'.2 ha)
    · intro q hq hu
      exact hufree_w q (hufree_x q hq hu) hu
    · intro z
      have h1 := hend_x z
      have h2 := hend_w z
      omega

/-- If a missing edge `s(u, v)` cannot be absorbed into `D` towards `u` (preserving length and
shifting one endpoint from `v` to `u`), then there is a subset `S` of neighbors of `u` in
`G \ {s(u, v)}` satisfying the Master Inequality
`decompEndCount D v + ∑ w ∈ S, (decompEndCount D w - 1) ≤ |{w ∈ S : decompEndCount D w = 0}|`. -/
theorem single_edge_master_inequality_with_endCount [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : List (List V)} {u v : V}
    (hD : IsPathListDecomp (G.deleteEdges {s(u, v)}) D)
    (huv : G.Adj u v)
    (hno : ∀ D', IsPathListDecomp G D' → D'.length = D.length →
      ¬ ∀ z, decompEndCount D' z + (if v = z then 1 else 0) =
        decompEndCount D z + (if u = z then 1 else 0)) :
    ∃ S : Finset V,
      (∀ w ∈ S, (G.deleteEdges {s(u, v)}).Adj u w) ∧
      decompEndCount D v + ∑ w ∈ S, (decompEndCount D w - 1) ≤
        (S.filter (fun w ↦ decompEndCount D w = 0)).card := by
  classical
  let S : Finset V := Finset.univ.filter (fun w ↦
    w ≠ v ∧ G.Adj u w ∧ ∃ F, ReachableMissing G D u v F w)
  have hS_adj : ∀ w ∈ S, (G.deleteEdges {s(u, v)}).Adj u w := by
    intro w hw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨hwv, hadj, _⟩
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, not_or]
    exact ⟨hadj, fun h ↦ hwv h.2, fun h ↦ G.ne_of_adj hadj h.2.symm⟩
  have hdisj : Disjoint ({v} : Finset V) S := by
    rw [Finset.disjoint_singleton_left]
    simp [S]
  have hreach_of_mem : ∀ x ∈ ({v} : Finset V) ∪ S, ∃ F, ReachableMissing G D u v F x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxv | hxS
    · rw [Finset.mem_singleton] at hxv
      subst hxv
      exact ⟨∅, ReachableMissing.base⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
      exact hxS.2.2
  have hstep_back : ∀ {x F w r}, ReachableMissing G D u v F x →
      s(u, w) ∈ (G.deleteEdges {s(u, v)}).edgeSet →
      IsArmAt D u w r → (w :: r).getLast (List.cons_ne_nil w r) = x → w ∈ S := by
    intro x F w r hreach he_uw harm hlast
    rw [edgeSet_deleteEdges, Set.mem_sdiff, mem_edgeSet, Set.mem_singleton_iff,
      Sym2.eq_iff, not_or] at he_uw
    have hadj_uw : G.Adj u w := he_uw.1
    have hwv : w ≠ v := fun h ↦ he_uw.2.1 ⟨rfl, h⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hwv, hadj_uw, ?_⟩
    by_cases hwF : w ∈ F
    · exact (hreach.mem_F w hwF).2.2
    · exact ⟨insert w F, ReachableMissing.step hreach hwF hwv hadj_uw harm hlast⟩
  have hhead : ∀ p ∈ D, ∀ hp : p ≠ [], p.head hp ∈ ({v} : Finset V) ∪ S →
      ∃ p1 w r, p.reverse = p1 ++ u :: w :: r ∧ w ∈ S := by
    intro p hp hp_ne hx
    obtain ⟨F, hreach⟩ := hreach_of_mem (p.head hp_ne) hx
    obtain ⟨hux, D_x, hD_x, hlen_x, _, hufree_x, hend_x⟩ := hreach.exists_decomp hD huv
    have hu_mem : u ∈ p := by
      by_contra hu_not
      obtain ⟨D', hD', hlen', hend'⟩ := absorb_missing_edge_of_endpoint hD_x hux
        (hufree_x p hp hu_not) hu_not (Or.inl rfl)
      refine hno D' hD' (hlen'.trans hlen_x) (fun z ↦ ?_)
      have h1 := hend_x z
      have h2 := hend' z
      omega
    have hp_rev_ne : p.reverse ≠ [] := by simpa using hp_ne
    have hu_rev : u ∈ p.reverse := List.mem_reverse.mpr hu_mem
    have hne_last : u ≠ p.reverse.getLast hp_rev_ne := by
      rw [List.getLast_reverse]
      exact G.ne_of_adj hux
    obtain ⟨p1, w, r, hsplit⟩ := exists_split_of_mem_ne_getLast hp_rev_ne hu_rev hne_last
    have he_uw : s(u, w) ∈ (G.deleteEdges {s(u, v)}).edgeSet := by
      apply hD.pathEdges_subset hp
      rw [← pathEdges_reverse p, hsplit, pathEdges_append_cons_cons]
      exact Finset.mem_insert_self _ _
    have harm : IsArmAt D u w r := ⟨p, hp, Or.inr ⟨p1, hsplit⟩⟩
    have hlast : (w :: r).getLast (List.cons_ne_nil w r) = p.head hp_ne := by
      have h1 : p.reverse.getLast hp_rev_ne = (w :: r).getLast (List.cons_ne_nil w r) := by
        simp [hsplit]
      rw [← h1, List.getLast_reverse]
    exact ⟨p1, w, r, hsplit, hstep_back hreach he_uw harm hlast⟩
  have hlast : ∀ p ∈ D, ∀ hp : p ≠ [], p.getLast hp ∈ ({v} : Finset V) ∪ S →
      ∃ p1 w r, p = p1 ++ u :: w :: r ∧ w ∈ S := by
    intro p hp hp_ne hx
    obtain ⟨F, hreach⟩ := hreach_of_mem (p.getLast hp_ne) hx
    obtain ⟨hux, D_x, hD_x, hlen_x, _, hufree_x, hend_x⟩ := hreach.exists_decomp hD huv
    have hu_mem : u ∈ p := by
      by_contra hu_not
      obtain ⟨D', hD', hlen', hend'⟩ := absorb_missing_edge_of_endpoint hD_x hux
        (hufree_x p hp hu_not) hu_not (Or.inr rfl)
      refine hno D' hD' (hlen'.trans hlen_x) (fun z ↦ ?_)
      have h1 := hend_x z
      have h2 := hend' z
      omega
    have hne_last : u ≠ p.getLast hp_ne := G.ne_of_adj hux
    obtain ⟨p1, w, r, hsplit⟩ := exists_split_of_mem_ne_getLast hp_ne hu_mem hne_last
    have he_uw : s(u, w) ∈ (G.deleteEdges {s(u, v)}).edgeSet := by
      apply hD.pathEdges_subset hp
      rw [hsplit, pathEdges_append_cons_cons]
      exact Finset.mem_insert_self _ _
    have harm : IsArmAt D u w r := ⟨p, hp, Or.inl ⟨p1, hsplit⟩⟩
    have hlast_eq : (w :: r).getLast (List.cons_ne_nil w r) = p.getLast hp_ne := by
      simp [hsplit]
    exact ⟨p1, w, r, hsplit, hstep_back hreach he_uw harm hlast_eq⟩
  have hmaster := master_inequality_of_closed hD hdisj hhead hlast
  rw [Finset.sum_singleton] at hmaster
  exact ⟨S, hS_adj, hmaster⟩

/-- If a missing edge `s(u, v)` cannot be absorbed into `D` via arm reversals at `u`, then there is
a subset `S` of neighbors of `u` in `G \ {s(u, v)}` satisfying the Master Inequality
`decompEndCount D v + ∑ w ∈ S, (decompEndCount D w - 1) ≤ |{w ∈ S : decompEndCount D w = 0}|`. -/
theorem single_edge_master_inequality [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : List (List V)} {u v : V}
    (hD : IsPathListDecomp (G.deleteEdges {s(u, v)}) D)
    (huv : G.Adj u v)
    (hno : ∀ D', IsPathListDecomp G D' → D'.length ≠ D.length) :
    ∃ S : Finset V,
      (∀ w ∈ S, (G.deleteEdges {s(u, v)}).Adj u w) ∧
      decompEndCount D v + ∑ w ∈ S, (decompEndCount D w - 1) ≤
        (S.filter (fun w ↦ decompEndCount D w = 0)).card :=
  single_edge_master_inequality_with_endCount hD huv (fun D' hD' hlen _ ↦ hno D' hD' hlen)

/-- Fan's Lemma 3.4 with exact endpoint conservation: if `D` decomposes `G \ {s(u, v)}` and
`decompEndCount D v` exceeds the number of passing neighbors of `u` in `G \ {s(u, v)}`, then `s(u, v)`
is addible towards `u` (producing `D'` of the same length with one endpoint shifted from `v` to `u`). -/
theorem absorb_edge_of_gt_zero_neighbors [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : List (List V)} {u v : V}
    (hD : IsPathListDecomp (G.deleteEdges {s(u, v)}) D)
    (huv : G.Adj u v)
    (W : Finset V)
    (hW : ∀ w, (G.deleteEdges {s(u, v)}).Adj u w → decompEndCount D w = 0 → w ∈ W)
    (hv_gt : W.card < decompEndCount D v) :
    ∃ D' : List (List V),
      IsPathListDecomp G D' ∧
      D'.length = D.length ∧
      (∀ z, decompEndCount D' z + (if v = z then 1 else 0) =
        decompEndCount D z + (if u = z then 1 else 0)) := by
  by_contra hno
  obtain ⟨S, hS_adj, hmaster⟩ := single_edge_master_inequality_with_endCount hD huv
    (fun D' hD' hlen hend ↦ hno ⟨D', hD', hlen, hend⟩)
  have hsub : S.filter (fun w ↦ decompEndCount D w = 0) ⊆ W := by
    intro w hw
    rw [Finset.mem_filter] at hw
    exact hW w (hS_adj w hw.1) hw.2
  have hcard_le : (S.filter (fun w ↦ decompEndCount D w = 0)).card ≤ W.card :=
    Finset.card_le_card hsub
  omega

/-- Fan's Single-Center Absorption Theorem with exact endpoint conservation. -/
theorem absorb_edge_of_pos_endCount_with_endCount [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : List (List V)} {u v : V}
    (hD : IsPathListDecomp (G.deleteEdges {s(u, v)}) D)
    (huv : G.Adj u v)
    (hv_pos : 1 ≤ decompEndCount D v)
    (hw_pos : ∀ w, (G.deleteEdges {s(u, v)}).Adj u w → 1 ≤ decompEndCount D w) :
    ∃ D' : List (List V),
      IsPathListDecomp G D' ∧
      D'.length = D.length ∧
      (∀ z, decompEndCount D' z + (if v = z then 1 else 0) =
        decompEndCount D z + (if u = z then 1 else 0)) := by
  refine absorb_edge_of_gt_zero_neighbors hD huv ∅ (fun w hadj hzero ↦ ?_) (by simp; omega)
  have hpos := hw_pos w hadj
  omega

/-- Fan's Single-Center Absorption Theorem: if `D` decomposes `G \ {s(u, v)}` with
`1 ≤ decompEndCount D v` and every neighbor `w` of `u` in `G \ {s(u, v)}` has
`1 ≤ decompEndCount D w`, then `G` has a path decomposition `D'` of the same length as `D`. -/
theorem absorb_edge_of_pos_endCount [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : List (List V)} {u v : V}
    (hD : IsPathListDecomp (G.deleteEdges {s(u, v)}) D)
    (huv : G.Adj u v)
    (hv_pos : 1 ≤ decompEndCount D v)
    (hw_pos : ∀ w, (G.deleteEdges {s(u, v)}).Adj u w → 1 ≤ decompEndCount D w) :
    ∃ D' : List (List V), IsPathListDecomp G D' ∧ D'.length = D.length := by
  obtain ⟨D', hD', hlen', _⟩ := absorb_edge_of_pos_endCount_with_endCount hD huv hv_pos hw_pos
  exact ⟨D', hD', hlen'⟩

lemma card_incEdges_add_endCount [DecidableEq V] :
    ∀ {p : List V} (_hnodup : p.Nodup) (v : V),
    ((pathEdges p).filter (fun e ↦ v ∈ e)).card + endCount p v =
      if v ∈ p then 2 else 0
  | [], _, v => by simp [endCount]
  | [a], _, v => by
    simp only [pathEdges_singleton, Finset.filter_empty, Finset.card_empty, zero_add,
      endCount, ne_eq, List.cons_ne_nil, not_false_eq_true, ↓reduceDIte, List.head_cons,
      List.getLast_singleton, List.mem_singleton]
    by_cases h : a = v
    · subst h; simp
    · have h' : v ≠ a := Ne.symm h
      simp [h, h']
  | u :: w :: rest, hnodup, v => by
    have hnodup_rest : (w :: rest).Nodup := (List.nodup_cons.mp hnodup).2
    have hu_not : u ∉ w :: rest := (List.nodup_cons.mp hnodup).1
    have ih := card_incEdges_add_endCount hnodup_rest v
    have he_not : s(u, w) ∉ pathEdges (w :: rest) :=
      not_mem_pathEdges_of_not_mem_left hu_not
    have hfilter_card :
        ((pathEdges (u :: w :: rest)).filter (fun e ↦ v ∈ e)).card =
          (if v = u ∨ v = w then 1 else 0) +
            ((pathEdges (w :: rest)).filter (fun e ↦ v ∈ e)).card := by
      simp only [pathEdges_cons_cons, Finset.filter_insert, Sym2.mem_iff]
      split_ifs with hmem
      · have hnot_f : s(u, w) ∉ (pathEdges (w :: rest)).filter (fun e ↦ v ∈ e) := by
          simp [he_not]
        rw [Finset.card_insert_of_notMem hnot_f]
        omega
      · omega
    have hend_eq :
        endCount (u :: w :: rest) v + (if w = v then 1 else 0) =
          endCount (w :: rest) v + (if u = v then 1 else 0) := by
      have hne1 : u :: w :: rest ≠ [] := List.cons_ne_nil _ _
      have hne2 : w :: rest ≠ [] := List.cons_ne_nil _ _
      have hlast : (u :: w :: rest).getLast hne1 = (w :: rest).getLast hne2 :=
        List.getLast_cons hne2
      unfold endCount
      rw [dif_pos hne1, dif_pos hne2, hlast, List.head_cons, List.head_cons]
      omega
    have hu_ne_w : u ≠ w := fun h ↦ hu_not (h ▸ List.mem_cons_self)
    rw [hfilter_card]
    by_cases hvu : v = u
    · subst hvu
      have hmem_u : v ∈ v :: w :: rest := List.mem_cons_self
      simp only [true_or, ↓reduceIte, hu_not, hu_ne_w.symm, hmem_u] at ih hend_eq ⊢
      omega
    · by_cases hvw : v = w
      · subst hvw
        have hw_mem : v ∈ v :: rest := List.mem_cons_self
        have hw_mem2 : v ∈ u :: v :: rest := List.mem_cons_of_mem u List.mem_cons_self
        simp only [hvu, or_true, ↓reduceIte, hw_mem, hw_mem2, hu_ne_w] at ih hend_eq ⊢
        omega
      · have hvw' : w ≠ v := Ne.symm hvw
        have hvu' : u ≠ v := Ne.symm hvu
        have hmem_iff : (v ∈ u :: w :: rest) ↔ (v ∈ w :: rest) := by
          simp [List.mem_cons, hvu]
        simp only [hvu, hvw, or_self, ↓reduceIte, hvw', hvu', hmem_iff] at ih hend_eq ⊢
        omega

lemma sum_card_incEdges_add_decompEndCount [DecidableEq V] :
    ∀ {D : List (List V)} (_hnodup : ∀ p ∈ D, p.Nodup)
      (_hpw : D.Pairwise (fun p1 p2 ↦ Disjoint (pathEdges p1) (pathEdges p2))) (v : V),
    ((decompEdges D).filter (fun e ↦ v ∈ e)).card + decompEndCount D v =
      2 * (D.filter (fun p ↦ decide (v ∈ p))).length
  | [], _, _, _ => by simp [decompEndCount]
  | p :: rest, hnodup, hpw, v => by
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hp_disj, hpw_rest⟩
    have hdisj_decomp : Disjoint (pathEdges p) (decompEdges rest) := by
      rw [Finset.disjoint_left]
      intro e hep herest
      rw [mem_decompEdges_iff] at herest
      obtain ⟨q, hq, heq⟩ := herest
      exact Finset.disjoint_left.mp (hp_disj q hq) hep heq
    have hdisj_filter :
        Disjoint ((pathEdges p).filter (fun e ↦ v ∈ e))
          ((decompEdges rest).filter (fun e ↦ v ∈ e)) :=
      hdisj_decomp.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    simp only [decompEdges_cons, Finset.filter_union, decompEndCount, List.map_cons,
      List.sum_cons, List.filter_cons]
    rw [Finset.card_union_of_disjoint hdisj_filter]
    have hp_eq := card_incEdges_add_endCount (hnodup p List.mem_cons_self) v
    have ih := sum_card_incEdges_add_decompEndCount
      (fun q hq ↦ hnodup q (List.mem_cons_of_mem p hq)) hpw_rest v
    unfold decompEndCount at ih
    by_cases hv : v ∈ p
    · simp only [hv, decide_true, ↓reduceIte, List.length_cons] at hp_eq ⊢
      omega
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte] at hp_eq ⊢
      omega

/-- Exact Degree-Endpoint Identity: in any path-list decomposition `D` of `G`, for every vertex `v`,
`G.degree v + decompEndCount D v = 2 * |{p ∈ D : v ∈ p}|`. -/
theorem degree_add_decompEndCount [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : List (List V)}
    (hD : IsPathListDecomp G D) (v : V) :
    G.degree v + decompEndCount D v = 2 * (D.filter (fun p ↦ decide (v ∈ p))).length := by
  have hfilter_eq : (decompEdges D).filter (fun e ↦ v ∈ e) = G.incidenceFinset v := by
    ext e
    rw [Finset.mem_filter, ← Finset.mem_coe, hD.coe_decompEdges, mem_incidenceFinset,
      incidenceSet]
    rfl
  have hcard : ((decompEdges D).filter (fun e ↦ v ∈ e)).card = G.degree v := by
    rw [hfilter_eq, card_incidenceFinset_eq_degree]
  rw [← hcard]
  exact sum_card_incEdges_add_decompEndCount hD.nodup hD.pairwise_disjoint v

lemma pos_decompEndCount_of_odd_degree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : List (List V)}
    (hD : IsPathListDecomp G D) {v : V} (hodd : Odd (G.degree v)) :
    1 ≤ decompEndCount D v := by
  have heq := degree_add_decompEndCount hD v
  rcases hodd with ⟨k, hk⟩
  omega

lemma degree_add_decompEndCount_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : List (List V)}
    (hD : IsPathListDecomp G D) (v : V) :
    G.degree v + decompEndCount D v ≤ 2 * D.length := by
  have heq := degree_add_decompEndCount hD v
  have hle : (D.filter (fun p ↦ decide (v ∈ p))).length ≤ D.length :=
    List.length_filter_le _ _
  omega

lemma pos_decompEndCount_of_endpoint [DecidableEq V]
    {D : List (List V)} {p : List V} (hp : p ∈ D) (hp_ne : p ≠ []) {v : V}
    (hend : p.head hp_ne = v ∨ p.getLast hp_ne = v) :
    1 ≤ decompEndCount D v := by
  have hp_pos : 1 ≤ endCount p v := by
    unfold endCount
    rw [dif_pos hp_ne]
    rcases hend with h | h <;> simp [h]
  have hle : endCount p v ≤ decompEndCount D v := by
    unfold decompEndCount
    exact List.le_sum_of_mem (List.mem_map_of_mem hp)
  omega

/-- Lovász-Pyber Single-Edge Absorption: if in `G' = G \ {s(u, v)}` (`G.Adj u v`), `v` and every
neighbor `w` of `u` have odd degree in `G'`, then any path decomposition `D` of `G'` can be
reconfigured to a path decomposition `D'` of `G` of the same length. -/
theorem absorb_edge_of_odd_neighbors [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : List (List V)} {u v : V}
    (hD : IsPathListDecomp (G.deleteEdges {s(u, v)}) D)
    (huv : G.Adj u v)
    (hv_odd : Odd ((G.deleteEdges {s(u, v)}).degree v))
    (hw_odd : ∀ w, (G.deleteEdges {s(u, v)}).Adj u w → Odd ((G.deleteEdges {s(u, v)}).degree w)) :
    ∃ D' : List (List V), IsPathListDecomp G D' ∧ D'.length = D.length :=
  absorb_edge_of_pos_endCount hD huv
    (pos_decompEndCount_of_odd_degree hD hv_odd)
    (fun w hw ↦ pos_decompEndCount_of_odd_degree hD (hw_odd w hw))

lemma deleteEdges_starEdges_erase [DecidableEq V] (G : SimpleGraph V) (u : V)
    {Y : Finset V} {y : V} (hy : y ∈ Y) :
    (G.deleteEdges ((Y.erase y).image (fun y' ↦ s(u, y')))).deleteEdges {s(u, y)} =
      G.deleteEdges (Y.image (fun y' ↦ s(u, y'))) := by
  ext a b
  simp only [deleteEdges_adj, Finset.mem_coe, Finset.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hadj, h1⟩, h2⟩
    refine ⟨hadj, ?_⟩
    rintro ⟨y', hy', heq⟩
    by_cases hyy' : y' = y
    · subst hyy'; exact h2 heq.symm
    · exact h1 ⟨y', Finset.mem_erase.mpr ⟨hyy', hy'⟩, heq⟩
  · rintro ⟨hadj, h⟩
    refine ⟨⟨hadj, ?_⟩, ?_⟩
    · rintro ⟨y', hy', heq⟩
      exact h ⟨y', Finset.mem_of_mem_erase hy', heq⟩
    · intro heq
      exact h ⟨y, hy, heq.symm⟩

lemma adj_deleteEdges_starEdges_erase [DecidableEq V] {G : SimpleGraph V} {u : V}
    {Y : Finset V} (hY : ∀ y' ∈ Y, G.Adj u y') {y : V} (hy : y ∈ Y) :
    (G.deleteEdges ((Y.erase y).image (fun y' ↦ s(u, y')))).Adj u y := by
  rw [deleteEdges_adj, Finset.mem_coe, Finset.mem_image]
  refine ⟨hY y hy, ?_⟩
  rintro ⟨y', hy', heq⟩
  rw [Finset.mem_erase] at hy'
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · exact hy'.1 rfl
  · exact G.ne_of_adj (hY u hy) rfl

/-- Multi-edge Master Inequality at center `u` for a set `Y` of missing neighbors of `u`:
if no `y ∈ Y` can be absorbed towards `u` (preserving length and shifting one endpoint from `y` to `u`),
then there is a subset `S` of neighbors of `u` in `G \ {s(u, y) : y ∈ Y}` satisfying
`∑ y ∈ Y, decompEndCount D y + ∑ w ∈ S, (decompEndCount D w - 1) ≤ |{w ∈ S : decompEndCount D w = 0}|`. -/
theorem multi_edge_master_inequality_with_endCount [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : List (List V)} {u : V} {Y : Finset V}
    (hD : IsPathListDecomp (G.deleteEdges (Y.image (fun y ↦ s(u, y)))) D)
    (hY : ∀ y ∈ Y, G.Adj u y)
    (hno : ∀ y ∈ Y, ∀ D',
      IsPathListDecomp (G.deleteEdges ((Y.erase y).image (fun y' ↦ s(u, y')))) D' →
      D'.length = D.length →
      ¬ ∀ z, decompEndCount D' z + (if y = z then 1 else 0) =
        decompEndCount D z + (if u = z then 1 else 0)) :
    ∃ S : Finset V,
      (∀ w ∈ S, (G.deleteEdges (Y.image (fun y ↦ s(u, y)))).Adj u w) ∧
      ∑ y ∈ Y, decompEndCount D y + ∑ w ∈ S, (decompEndCount D w - 1) ≤
        (S.filter (fun w ↦ decompEndCount D w = 0)).card := by
  classical
  let G1 := G.deleteEdges (Y.image (fun y ↦ s(u, y)))
  let H (y : V) := G.deleteEdges ((Y.erase y).image (fun y' ↦ s(u, y')))
  let S : Finset V := Finset.univ.filter (fun w ↦
    G1.Adj u w ∧ ∃ y ∈ Y, ∃ F, ReachableMissing (H y) D u y F w)
  have hS_adj : ∀ w ∈ S, G1.Adj u w := by
    intro w hw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hw.1
  have hdisj : Disjoint Y S := by
    rw [Finset.disjoint_left]
    intro y hyY hyS
    have hadj := hS_adj y hyS
    rw [deleteEdges_adj, Finset.mem_coe, Finset.mem_image] at hadj
    exact hadj.2 ⟨y, hyY, rfl⟩
  have hreach_of_mem : ∀ x ∈ Y ∪ S, ∃ y ∈ Y, ∃ F, ReachableMissing (H y) D u y F x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxY | hxS
    · exact ⟨x, hxY, ∅, ReachableMissing.base⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
      exact hxS.2
  have hstep_back : ∀ {y x F w r}, y ∈ Y → ReachableMissing (H y) D u y F x →
      s(u, w) ∈ G1.edgeSet →
      IsArmAt D u w r → (w :: r).getLast (List.cons_ne_nil w r) = x → w ∈ S := by
    intro y x F w r hyY hreach he_uw harm hlast
    have hadj_G1 : G1.Adj u w := by simpa [mem_edgeSet] using he_uw
    have hwy : w ≠ y := by
      intro h
      subst h
      rw [deleteEdges_adj, Finset.mem_coe, Finset.mem_image] at hadj_G1
      exact hadj_G1.2 ⟨w, hyY, rfl⟩
    have hadj_Hy : (H y).Adj u w := by
      have h_eq := deleteEdges_starEdges_erase G u hyY
      have hadj' : ((H y).deleteEdges {s(u, y)}).Adj u w := by rwa [h_eq]
      exact (deleteEdges_adj.mp hadj').1
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hadj_G1, y, hyY, ?_⟩
    by_cases hwF : w ∈ F
    · exact (hreach.mem_F w hwF).2.2
    · exact ⟨insert w F, ReachableMissing.step hreach hwF hwy hadj_Hy harm hlast⟩
  have hhead : ∀ p ∈ D, ∀ hp : p ≠ [], p.head hp ∈ Y ∪ S →
      ∃ p1 w r, p.reverse = p1 ++ u :: w :: r ∧ w ∈ S := by
    intro p hp hp_ne hx
    obtain ⟨y, hyY, F, hreach⟩ := hreach_of_mem (p.head hp_ne) hx
    have hD_Hy : IsPathListDecomp ((H y).deleteEdges {s(u, y)}) D := by
      rwa [deleteEdges_starEdges_erase G u hyY]
    have huy : (H y).Adj u y := adj_deleteEdges_starEdges_erase hY hyY
    obtain ⟨hux, D_x, hD_x, hlen_x, _, hufree_x, hend_x⟩ := hreach.exists_decomp hD_Hy huy
    have hu_mem : u ∈ p := by
      by_contra hu_not
      obtain ⟨D', hD', hlen', hend'⟩ := absorb_missing_edge_of_endpoint hD_x hux
        (hufree_x p hp hu_not) hu_not (Or.inl rfl)
      refine hno y hyY D' hD' (hlen'.trans hlen_x) (fun z ↦ ?_)
      have h1 := hend_x z
      have h2 := hend' z
      omega
    have hp_rev_ne : p.reverse ≠ [] := by simpa using hp_ne
    have hu_rev : u ∈ p.reverse := List.mem_reverse.mpr hu_mem
    have hne_last : u ≠ p.reverse.getLast hp_rev_ne := by
      rw [List.getLast_reverse]
      exact (H y).ne_of_adj hux
    obtain ⟨p1, w, r, hsplit⟩ := exists_split_of_mem_ne_getLast hp_rev_ne hu_rev hne_last
    have he_uw : s(u, w) ∈ G1.edgeSet := by
      apply hD.pathEdges_subset hp
      rw [← pathEdges_reverse p, hsplit, pathEdges_append_cons_cons]
      exact Finset.mem_insert_self _ _
    have harm : IsArmAt D u w r := ⟨p, hp, Or.inr ⟨p1, hsplit⟩⟩
    have hlast : (w :: r).getLast (List.cons_ne_nil w r) = p.head hp_ne := by
      have h1 : p.reverse.getLast hp_rev_ne = (w :: r).getLast (List.cons_ne_nil w r) := by
        simp [hsplit]
      rw [← h1, List.getLast_reverse]
    exact ⟨p1, w, r, hsplit, hstep_back hyY hreach he_uw harm hlast⟩
  have hlast : ∀ p ∈ D, ∀ hp : p ≠ [], p.getLast hp ∈ Y ∪ S →
      ∃ p1 w r, p = p1 ++ u :: w :: r ∧ w ∈ S := by
    intro p hp hp_ne hx
    obtain ⟨y, hyY, F, hreach⟩ := hreach_of_mem (p.getLast hp_ne) hx
    have hD_Hy : IsPathListDecomp ((H y).deleteEdges {s(u, y)}) D := by
      rwa [deleteEdges_starEdges_erase G u hyY]
    have huy : (H y).Adj u y := adj_deleteEdges_starEdges_erase hY hyY
    obtain ⟨hux, D_x, hD_x, hlen_x, _, hufree_x, hend_x⟩ := hreach.exists_decomp hD_Hy huy
    have hu_mem : u ∈ p := by
      by_contra hu_not
      obtain ⟨D', hD', hlen', hend'⟩ := absorb_missing_edge_of_endpoint hD_x hux
        (hufree_x p hp hu_not) hu_not (Or.inr rfl)
      refine hno y hyY D' hD' (hlen'.trans hlen_x) (fun z ↦ ?_)
      have h1 := hend_x z
      have h2 := hend' z
      omega
    have hne_last : u ≠ p.getLast hp_ne := (H y).ne_of_adj hux
    obtain ⟨p1, w, r, hsplit⟩ := exists_split_of_mem_ne_getLast hp_ne hu_mem hne_last
    have he_uw : s(u, w) ∈ G1.edgeSet := by
      apply hD.pathEdges_subset hp
      rw [hsplit, pathEdges_append_cons_cons]
      exact Finset.mem_insert_self _ _
    have harm : IsArmAt D u w r := ⟨p, hp, Or.inl ⟨p1, hsplit⟩⟩
    have hlast_eq : (w :: r).getLast (List.cons_ne_nil w r) = p.getLast hp_ne := by
      simp [hsplit]
    exact ⟨p1, w, r, hsplit, hstep_back hyY hreach he_uw harm hlast_eq⟩
  exact ⟨S, hS_adj, master_inequality_of_closed hD hdisj hhead hlast⟩

/-- Phase 1 of Star Absorption (Fan's Lemma 3.6 with exact endpoint conservation and Master Inequality):
Given a set `L` of missing neighbors of `u` and a decomposition `D0` of `G \ {s(u, y) : y ∈ L}`,
greedily absorbing a maximal subset `L \ Y` towards `u` yields a remainder `Y ⊆ L`, a decomposition `D1`
of `G \ {s(u, y) : y ∈ Y}`, and a set `S` of neighbors of `u` satisfying exact endpoint conservation
and the Master Inequality on `Y`. -/
theorem exists_maximal_star_absorption [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D0 : List (List V)} {u : V} {L : Finset V}
    (hD0 : IsPathListDecomp (G.deleteEdges (L.image (fun y ↦ s(u, y)))) D0)
    (hL : ∀ y ∈ L, G.Adj u y) :
    ∃ (Y : Finset V) (D1 : List (List V)) (S : Finset V),
      Y ⊆ L ∧
      IsPathListDecomp (G.deleteEdges (Y.image (fun y ↦ s(u, y)))) D1 ∧
      D1.length = D0.length ∧
      (∀ z, decompEndCount D1 z + (if z ∈ L \ Y then 1 else 0) =
        decompEndCount D0 z + (if u = z then (L \ Y).card else 0)) ∧
      (∀ w ∈ S, (G.deleteEdges (Y.image (fun y ↦ s(u, y)))).Adj u w) ∧
      ∑ y ∈ Y, decompEndCount D1 y + ∑ w ∈ S, (decompEndCount D1 w - 1) ≤
        (S.filter (fun w ↦ decompEndCount D1 w = 0)).card := by
  classical
  have haux : ∀ (k : ℕ) (Y0 : Finset V) (D : List (List V)),
      Y0.card = k → Y0 ⊆ L →
      IsPathListDecomp (G.deleteEdges (Y0.image (fun y ↦ s(u, y)))) D →
      D.length = D0.length →
      (∀ z, decompEndCount D z + (if z ∈ L \ Y0 then 1 else 0) =
        decompEndCount D0 z + (if u = z then (L \ Y0).card else 0)) →
      ∃ (Y : Finset V) (D1 : List (List V)) (S : Finset V),
        Y ⊆ L ∧
        IsPathListDecomp (G.deleteEdges (Y.image (fun y ↦ s(u, y)))) D1 ∧
        D1.length = D0.length ∧
        (∀ z, decompEndCount D1 z + (if z ∈ L \ Y then 1 else 0) =
          decompEndCount D0 z + (if u = z then (L \ Y).card else 0)) ∧
        (∀ w ∈ S, (G.deleteEdges (Y.image (fun y ↦ s(u, y)))).Adj u w) ∧
        ∑ y ∈ Y, decompEndCount D1 y + ∑ w ∈ S, (decompEndCount D1 w - 1) ≤
          (S.filter (fun w ↦ decompEndCount D1 w = 0)).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro Y0 D hk hY0_sub hD hlen hend
      by_cases hex : ∃ y ∈ Y0, ∃ D',
          IsPathListDecomp (G.deleteEdges ((Y0.erase y).image (fun y' ↦ s(u, y')))) D' ∧
          D'.length = D.length ∧
          (∀ z, decompEndCount D' z + (if y = z then 1 else 0) =
            decompEndCount D z + (if u = z then 1 else 0))
      · obtain ⟨y, hyY0, D', hD', hlen', hend'⟩ := hex
        have hyL : y ∈ L := hY0_sub hyY0
        have hy_ne_u : u ≠ y := G.ne_of_adj (hL y hyL)
        have hk' : (Y0.erase y).card < k := by
          rw [← hk]
          exact Finset.card_erase_lt_of_mem hyY0
        have hY0'_sub : Y0.erase y ⊆ L := (Finset.erase_subset y Y0).trans hY0_sub
        have hsdiff_eq : L \ (Y0.erase y) = insert y (L \ Y0) := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          by_cases hzy : z = y <;> subst_vars <;> tauto
        have hy_not_sdiff : y ∉ L \ Y0 := by simp [hyY0]
        have hcard_sdiff : (L \ (Y0.erase y)).card = (L \ Y0).card + 1 := by
          rw [hsdiff_eq, Finset.card_insert_of_notMem hy_not_sdiff]
        refine ih (Y0.erase y).card hk' (Y0.erase y) D' rfl hY0'_sub hD' (hlen'.trans hlen) (fun z ↦ ?_)
        have h1 := hend z
        have h2 := hend' z
        rw [hcard_sdiff, hsdiff_eq]
        simp only [Finset.mem_insert]
        by_cases hzy : z = y
        · subst hzy
          simp only [true_or, ↓reduceIte, hy_not_sdiff, hy_ne_u] at h1 h2 ⊢
          omega
        · have hyz : y ≠ z := Ne.symm hzy
          by_cases hzu : u = z <;> simp only [hzy, hyz, hzu, false_or, ↓reduceIte] at h1 h2 ⊢ <;> omega
      · have hno : ∀ y ∈ Y0, ∀ D',
            IsPathListDecomp (G.deleteEdges ((Y0.erase y).image (fun y' ↦ s(u, y')))) D' →
            D'.length = D.length →
            ¬ ∀ z, decompEndCount D' z + (if y = z then 1 else 0) =
              decompEndCount D z + (if u = z then 1 else 0) := by
          intro y hy D' hD' hlen' hend'
          exact hex ⟨y, hy, D', hD', hlen', hend'⟩
        obtain ⟨S, hS_adj, hmaster⟩ :=
          multi_edge_master_inequality_with_endCount hD (fun y hy ↦ hL y (hY0_sub hy)) hno
        exact ⟨Y0, D, S, hY0_sub, hD, hlen, hend, hS_adj, hmaster⟩
  exact haux L.card L D0 rfl (Finset.Subset.refl L) hD0 rfl (by simp)

/-- Phase 2 of Star Absorption: Given a set `Y` of missing neighbors of `u` and a decomposition `D1`
of `G \ {s(u, y) : y ∈ Y}`, if every passing neighbor `w ≠ u` of every `y ∈ Y` lies in a finset `W`
(`u ∉ W`) and `W.card + Y.card ≤ decompEndCount D1 u`, then all edges `{s(u, y) : y ∈ Y}` can be
absorbed outwards from `u` (at centers `y ∈ Y` with target `u`), yielding a decomposition `D2` of `G`
of the same length as `D1`. -/
theorem absorb_star_phase2_of_gt_zero_neighbors [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D1 : List (List V)} {u : V} {Y W : Finset V}
    (hD1 : IsPathListDecomp (G.deleteEdges (Y.image (fun y ↦ s(u, y)))) D1)
    (hY : ∀ y ∈ Y, G.Adj u y)
    (hW : ∀ y ∈ Y, ∀ w, G.Adj y w → w ≠ u → decompEndCount D1 w = 0 → w ∈ W)
    (hle : W.card + Y.card ≤ decompEndCount D1 u) :
    ∃ D2 : List (List V),
      IsPathListDecomp G D2 ∧
      D2.length = D1.length ∧
      (∀ z, decompEndCount D2 z + (if u = z then Y.card else 0) =
        decompEndCount D1 z + (if z ∈ Y then 1 else 0)) := by
  classical
  have hu_not_Y : u ∉ Y := fun huY ↦ G.ne_of_adj (hY u huY) rfl
  have haux : ∀ (k : ℕ) (Y0 : Finset V) (D : List (List V)),
      Y0.card = k → Y0 ⊆ Y →
      IsPathListDecomp (G.deleteEdges (Y0.image (fun y ↦ s(u, y)))) D →
      D.length = D1.length →
      (∀ z, decompEndCount D z + (if u = z then (Y \ Y0).card else 0) =
        decompEndCount D1 z + (if z ∈ Y \ Y0 then 1 else 0)) →
      ∃ D2 : List (List V),
        IsPathListDecomp G D2 ∧
        D2.length = D1.length ∧
        (∀ z, decompEndCount D2 z + (if u = z then Y.card else 0) =
          decompEndCount D1 z + (if z ∈ Y then 1 else 0)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro Y0 D hk hY0_sub hD hlen hend
      by_cases hne : Y0.Nonempty
      · obtain ⟨y, hyY0⟩ := hne
        have hyY : y ∈ Y := hY0_sub hyY0
        have hy_ne_u : u ≠ y := G.ne_of_adj (hY y hyY)
        let H_y := G.deleteEdges ((Y0.erase y).image (fun y' ↦ s(u, y')))
        have hdel_eq : H_y.deleteEdges {s(y, u)} = G.deleteEdges (Y0.image (fun y' ↦ s(u, y'))) := by
          rw [Sym2.eq_swap]
          exact deleteEdges_starEdges_erase G u hyY0
        have hD_Hy : IsPathListDecomp (H_y.deleteEdges {s(y, u)}) D := by
          rwa [hdel_eq]
        have hadj_yu : H_y.Adj y u :=
          (adj_deleteEdges_starEdges_erase (fun y' hy' ↦ hY y' (hY0_sub hy')) hyY0).symm
        have hW_step : ∀ w, (H_y.deleteEdges {s(y, u)}).Adj y w → decompEndCount D w = 0 → w ∈ W := by
          intro w hadj_w hzero_w
          rw [hdel_eq, deleteEdges_adj] at hadj_w
          have hadj_G : G.Adj y w := hadj_w.1
          have hw_ne_u : w ≠ u := by
            intro hwu
            subst hwu
            rw [Finset.mem_coe, Finset.mem_image] at hadj_w
            exact hadj_w.2 ⟨y, hyY0, Sym2.eq_swap⟩
          have hend_w := hend w
          have hu_ne_w : u ≠ w := hw_ne_u.symm
          simp only [hu_ne_w, ↓reduceIte, add_zero] at hend_w
          have hD1_w_zero : decompEndCount D1 w = 0 := by omega
          exact hW y hyY w hadj_G hw_ne_u hD1_w_zero
        have hu_not_sdiff : u ∉ Y \ Y0 := by simp [hu_not_Y]
        have hend_u := hend u
        simp only [↓reduceIte, hu_not_sdiff, add_zero] at hend_u
        have hcard_part : (Y \ Y0).card + Y0.card = Y.card :=
          Finset.card_sdiff_add_card_eq_card hY0_sub
        have hy0_pos : 1 ≤ Y0.card := Finset.card_pos.mpr ⟨y, hyY0⟩
        have hu_gt : W.card < decompEndCount D u := by omega
        obtain ⟨D', hD', hlen', hend'⟩ :=
          absorb_edge_of_gt_zero_neighbors hD_Hy hadj_yu W hW_step hu_gt
        have hk' : (Y0.erase y).card < k := by
          rw [← hk]
          exact Finset.card_erase_lt_of_mem hyY0
        have hY0'_sub : Y0.erase y ⊆ Y := (Finset.erase_subset y Y0).trans hY0_sub
        have hsdiff_eq : Y \ (Y0.erase y) = insert y (Y \ Y0) := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          by_cases hzy : z = y <;> subst_vars <;> tauto
        have hy_not_sdiff : y ∉ Y \ Y0 := by simp [hyY0]
        have hcard_sdiff : (Y \ (Y0.erase y)).card = (Y \ Y0).card + 1 := by
          rw [hsdiff_eq, Finset.card_insert_of_notMem hy_not_sdiff]
        refine ih (Y0.erase y).card hk' (Y0.erase y) D' rfl hY0'_sub hD' (hlen'.trans hlen) (fun z ↦ ?_)
        have h1 := hend z
        have h2 := hend' z
        rw [hcard_sdiff, hsdiff_eq]
        simp only [Finset.mem_insert]
        by_cases hzy : z = y
        · subst hzy
          simp only [true_or, ↓reduceIte, hy_not_sdiff, hy_ne_u] at h1 h2 ⊢
          omega
        · have hyz : y ≠ z := Ne.symm hzy
          by_cases hzu : u = z <;> simp only [hzy, hyz, hzu, false_or, ↓reduceIte] at h1 h2 ⊢ <;> omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        simp only [Finset.image_empty, Finset.coe_empty, deleteEdges_empty, Finset.sdiff_empty] at hD hend
        exact ⟨D, hD, hlen, hend⟩
  exact haux Y.card Y D1 rfl (Finset.Subset.refl Y) hD1 rfl (by simp)

/-- Arbitrary-Subgraph Star Absorption: Given a star `L` of missing neighbors of `u` in `G` and a
decomposition `D0` of `G \ {s(u, y) : y ∈ L}`, if every neighbor of `u` and every neighbor `w ≠ u`
of `y ∈ L` has `1 ≤ decompEndCount D0 w`, and `L.card / 2 ≤ decompEndCount D0 u`, then all edges
of the star can be absorbed (even if `G[L]` contains edges/triangles!). -/
theorem absorb_star_of_div_two_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D0 : List (List V)} {u : V} {L : Finset V}
    (hD0 : IsPathListDecomp (G.deleteEdges (L.image (fun y ↦ s(u, y)))) D0)
    (hL : ∀ y ∈ L, G.Adj u y)
    (hu_nb : ∀ w, G.Adj u w → 1 ≤ decompEndCount D0 w)
    (hL_nb : ∀ y ∈ L, ∀ w, G.Adj y w → w ≠ u → 1 ≤ decompEndCount D0 w)
    (hu_end : L.card / 2 ≤ decompEndCount D0 u) :
    ∃ D2 : List (List V), IsPathListDecomp G D2 ∧ D2.length = D0.length := by
  classical
  have hu_not_L : u ∉ L := fun huL ↦ G.ne_of_adj (hL u huL) rfl
  obtain ⟨Y, D1, S, hY_sub, hD1, hlen1, hend1, hS_adj, hmaster⟩ :=
    exists_maximal_star_absorption hD0 hL
  have hY_sum : Y.card ≤ ∑ y ∈ Y, decompEndCount D1 y := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum (fun y hyY ↦ ?_)
    have hyL : y ∈ L := hY_sub hyY
    have hy_not_sdiff : y ∉ L \ Y := by simp [hyY]
    have hu_ne_y : u ≠ y := G.ne_of_adj (hL y hyL)
    have h1 := hend1 y
    simp only [hy_not_sdiff, hu_ne_y, ↓reduceIte, add_zero] at h1
    have hpos := hu_nb y (hL y hyL)
    omega
  have hS_sub : S.filter (fun w ↦ decompEndCount D1 w = 0) ⊆ L \ Y := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hadj_G : G.Adj u w := (deleteEdges_adj.mp (hS_adj w hw.1)).1
    have hpos : 1 ≤ decompEndCount D0 w := hu_nb w hadj_G
    have hu_ne_w : u ≠ w := G.ne_of_adj hadj_G
    have h1 := hend1 w
    simp only [hw.2, zero_add, hu_ne_w, ↓reduceIte, add_zero] at h1
    by_contra hw_not
    simp only [hw_not, ↓reduceIte] at h1
    omega
  have hS_card : (S.filter (fun w ↦ decompEndCount D1 w = 0)).card ≤ (L \ Y).card :=
    Finset.card_le_card hS_sub
  have hcard_part : (L \ Y).card + Y.card = L.card :=
    Finset.card_sdiff_add_card_eq_card hY_sub
  have hu_not_sdiff : u ∉ L \ Y := by simp [hu_not_L]
  have hend1_u := hend1 u
  simp only [hu_not_sdiff, ↓reduceIte, add_zero] at hend1_u
  have hle_u : (L \ Y).card + Y.card ≤ decompEndCount D1 u := by omega
  have hW_mem : ∀ y ∈ Y, ∀ w, G.Adj y w → w ≠ u → decompEndCount D1 w = 0 → w ∈ L \ Y := by
    intro y hyY w hadj_yw hw_ne_u hzero
    have hpos : 1 ≤ decompEndCount D0 w := hL_nb y (hY_sub hyY) w hadj_yw hw_ne_u
    have hu_ne_w : u ≠ w := hw_ne_u.symm
    have h1 := hend1 w
    simp only [hzero, zero_add, hu_ne_w, ↓reduceIte, add_zero] at h1
    by_contra hw_not
    simp only [hw_not, ↓reduceIte] at h1
    omega
  obtain ⟨D2, hD2, hlen2, _⟩ := absorb_star_phase2_of_gt_zero_neighbors hD1
    (fun y hy ↦ hL y (hY_sub hy)) hW_mem hle_u
  exact ⟨D2, hD2, hlen2.trans hlen1⟩

/-- Independent-Set Star Absorption: Given a star `L` of missing neighbors of `u` in `G` and a
decomposition `D0` of `G \ {s(u, y) : y ∈ L}`, if `L` is an independent set in `G`, and every neighbor of
`u` and every neighbor `w ≠ u` of `y ∈ L` has `1 ≤ decompEndCount D0 w`,
then all edges of the star can be absorbed into `D0` (without any parity or endpoint condition on `u`!). -/
theorem absorb_independent_star [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D0 : List (List V)} {u : V} {L : Finset V}
    (hD0 : IsPathListDecomp (G.deleteEdges (L.image (fun y ↦ s(u, y)))) D0)
    (hL : ∀ y ∈ L, G.Adj u y)
    (hu_nb : ∀ w, G.Adj u w → 1 ≤ decompEndCount D0 w)
    (hL_indep : ∀ y ∈ L, ∀ w, G.Adj y w → w ≠ u → w ∉ L ∧ 1 ≤ decompEndCount D0 w) :
    ∃ D2 : List (List V), IsPathListDecomp G D2 ∧ D2.length = D0.length := by
  classical
  have hu_not_L : u ∉ L := fun huL ↦ G.ne_of_adj (hL u huL) rfl
  obtain ⟨Y, D1, S, hY_sub, hD1, hlen1, hend1, hS_adj, hmaster⟩ :=
    exists_maximal_star_absorption hD0 hL
  have hY_sum : Y.card ≤ ∑ y ∈ Y, decompEndCount D1 y := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum (fun y hyY ↦ ?_)
    have hyL : y ∈ L := hY_sub hyY
    have hy_not_sdiff : y ∉ L \ Y := by simp [hyY]
    have hu_ne_y : u ≠ y := G.ne_of_adj (hL y hyL)
    have h1 := hend1 y
    simp only [hy_not_sdiff, hu_ne_y, ↓reduceIte, add_zero] at h1
    have hpos := hu_nb y (hL y hyL)
    omega
  have hS_sub : S.filter (fun w ↦ decompEndCount D1 w = 0) ⊆ L \ Y := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hadj_G : G.Adj u w := (deleteEdges_adj.mp (hS_adj w hw.1)).1
    have hpos : 1 ≤ decompEndCount D0 w := hu_nb w hadj_G
    have hu_ne_w : u ≠ w := G.ne_of_adj hadj_G
    have h1 := hend1 w
    simp only [hw.2, zero_add, hu_ne_w, ↓reduceIte, add_zero] at h1
    by_contra hw_not
    simp only [hw_not, ↓reduceIte] at h1
    omega
  have hS_card : (S.filter (fun w ↦ decompEndCount D1 w = 0)).card ≤ (L \ Y).card :=
    Finset.card_le_card hS_sub
  have hu_not_sdiff : u ∉ L \ Y := by simp [hu_not_L]
  have hend1_u := hend1 u
  simp only [hu_not_sdiff, ↓reduceIte, add_zero] at hend1_u
  have hle_u : (∅ : Finset V).card + Y.card ≤ decompEndCount D1 u := by
    simp only [Finset.card_empty, zero_add]
    omega
  have hW_mem : ∀ y ∈ Y, ∀ w, G.Adj y w → w ≠ u → decompEndCount D1 w = 0 → w ∈ (∅ : Finset V) := by
    intro y hyY w hadj_yw hw_ne_u hzero
    obtain ⟨hw_not_L, hpos⟩ := hL_indep y (hY_sub hyY) w hadj_yw hw_ne_u
    have hw_not_sdiff : w ∉ L \ Y := fun h ↦ hw_not_L (Finset.sdiff_subset h)
    have hu_ne_w : u ≠ w := hw_ne_u.symm
    have h1 := hend1 w
    simp only [hzero, hw_not_sdiff, hu_ne_w, ↓reduceIte, add_zero] at h1
    omega
  obtain ⟨D2, hD2, hlen2, _⟩ := absorb_star_phase2_of_gt_zero_neighbors hD1
    (fun y hy ↦ hL y (hY_sub hy)) hW_mem hle_u
  exact ⟨D2, hD2, hlen2.trans hlen1⟩

end Erdos583
