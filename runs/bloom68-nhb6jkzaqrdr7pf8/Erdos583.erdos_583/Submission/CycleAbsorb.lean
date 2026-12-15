import Submission.PrefixTransfer

/-!
# Cycle-Edge Absorption in Connected Even-Order Graphs

This file formalizes `ValidDecomp`, `excessEndSum`, closure properties under `ReachableMissing`
and `nonabsorbing_prefixTransfer`, and the absorption of a non-bridge cycle edge between two
positive even-degree vertices in a connected graph of even order.
-/

open SimpleGraph

namespace Erdos583

universe u

variable {V : Type u}

/- ### Section 1: Valid Reconfiguration States and Closure Properties -/

/-- A valid reconfiguration state `(D, a, b)` for `G`: `s(a, b)` is an edge of `G`, `D` is a path
decomposition of `G \ {s(a, b)}` of length `Fintype.card V / 2`, and both `a` and `b` are endpoints
of at least one path in `D`. -/
structure ValidDecomp [Fintype V] [DecidableEq V] (G : SimpleGraph V) (D : List (List V))
    (a b : V) : Prop where
  adj : G.Adj a b
  decomp : IsPathListDecomp (G.deleteEdges {s(a, b)}) D
  length_eq : D.length = Fintype.card V / 2
  pos_a : 1 ≤ decompEndCount D a
  pos_b : 1 ≤ decompEndCount D b

lemma ValidDecomp.symm [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D : List (List V)}
    {a b : V} (h : ValidDecomp G D a b) :
    ValidDecomp G D b a := by
  refine ⟨h.adj.symm, ?_, h.length_eq, h.pos_b, h.pos_a⟩
  rw [Sym2.eq_swap]
  exact h.decomp

lemma ValidDecomp.perm [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D D' : List (List V)}
    {a b : V} (h : ValidDecomp G D a b) (hperm : D.Perm D') :
    ValidDecomp G D' a b := by
  refine ⟨h.adj, h.decomp.perm hperm, hperm.length_eq.symm.trans h.length_eq, ?_, ?_⟩
  · rw [← decompEndCount_perm hperm a]
    exact h.pos_a
  · rw [← decompEndCount_perm hperm b]
    exact h.pos_b

/-- `ValidDecomp` is closed under ALL `ReachableMissing` transitions `(D, a, b) ↦ (D_w, a, w)`. -/
lemma ValidDecomp.reachableMissing [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : List (List V)} {a b w : V} {F : Finset V}
    (hval : ValidDecomp G D a b) (hreach : ReachableMissing G D a b F w) :
    ∃ D_w : List (List V),
      ValidDecomp G D_w a w ∧
      (∀ w' r', w' ∉ F → IsArmAt D a w' r' → IsArmAt D_w a w' r') ∧
      (∀ q ∈ D, a ∉ q → q ∈ D_w) ∧
      (∀ z, decompEndCount D_w z + (if b = z then 1 else 0) =
        decompEndCount D z + (if w = z then 1 else 0)) := by
  obtain ⟨haw, D_w, hD_w, hlen_w, harm_w, hufree_w, hend_w⟩ :=
    hreach.exists_decomp hval.decomp hval.adj
  refine ⟨D_w, ⟨haw, hD_w, hlen_w.trans hval.length_eq, ?_, ?_⟩, harm_w, hufree_w, hend_w⟩
  · have ha := hend_w a
    have hba : b ≠ a := (G.ne_of_adj hval.adj).symm
    have hwa : w ≠ a := (G.ne_of_adj haw).symm
    simp only [hba, hwa, ↓reduceIte, add_zero] at ha
    rw [ha]
    exact hval.pos_a
  · have hw := hend_w w
    by_cases hbw : b = w
    · subst hbw
      simp only [↓reduceIte] at hw
      have hpos := hval.pos_b
      omega
    · simp only [hbw, ↓reduceIte, add_zero] at hw
      omega

/-- `ValidDecomp` is closed under `nonabsorbing_prefixTransfer`, preserving `decompEndCount` everywhere. -/
lemma ValidDecomp.nonabsorbing_prefixTransfer [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D D_rest : List (List V)} {a b x : V} {r_p q1 q2 : List V}
    (hval : ValidDecomp G D a b)
    (hperm : D.Perm ((x :: r_p) :: (q1 ++ x :: q2) :: D_rest))
    (hdisj : q1.Disjoint (x :: r_p)) :
    ValidDecomp G ((q1 ++ x :: r_p) :: (x :: q2) :: D_rest) a b ∧
    (∀ z, decompEndCount ((q1 ++ x :: r_p) :: (x :: q2) :: D_rest) z = decompEndCount D z) := by
  obtain ⟨hD', hlen', hend'⟩ :=
    Erdos583.nonabsorbing_prefixTransfer hval.decomp hperm hdisj
  refine ⟨⟨hval.adj, hD', hlen'.trans hval.length_eq, ?_, ?_⟩, hend'⟩
  · rw [hend' a]
    exact hval.pos_a
  · rw [hend' b]
    exact hval.pos_b

/- ### Section 2: Unabsorbable State Properties and `excessEndSum` -/

/-- Under the hypothesis `hno` that `G` has no path decomposition of length `Fintype.card V / 2`,
no path in a `ValidDecomp` state is a singleton (`2 ≤ p.length` for all `p ∈ D`). -/
lemma ValidDecomp.two_le_length_of_mem [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : List (List V)} {a b : V} (hval : ValidDecomp G D a b)
    (hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2)
    {p : List V} (hp : p ∈ D) :
    2 ≤ p.length := by
  have hp_ne : p ≠ [] := hval.decomp.ne_nil p hp
  rcases p with _ | ⟨z, _ | ⟨y, r⟩⟩
  · exact absurd rfl hp_ne
  · exfalso
    obtain ⟨D', hD', hlen'⟩ := absorb_missing_edge_of_singleton hval.decomp hval.adj hp
    exact hno D' hD' (hlen'.trans hval.length_eq)
  · simp

lemma endCount_le_one_of_two_le_length [DecidableEq V] {p : List V}
    (hnodup : p.Nodup) (hlen : 2 ≤ p.length) (z : V) :
    endCount p z ≤ 1 := by
  rcases p with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp at hlen
  · simp at hlen
  · have hne : x :: y :: r ≠ [] := List.cons_ne_nil _ _
    have hhead : (x :: y :: r).head hne = x := rfl
    have hlast_mem : (x :: y :: r).getLast hne ∈ y :: r :=
      List.getLast_mem (List.cons_ne_nil y r)
    have hx_not_mem : x ∉ y :: r := (List.nodup_cons.mp hnodup).1
    have hhead_ne_last : (x :: y :: r).head hne ≠ (x :: y :: r).getLast hne := by
      rw [hhead]
      intro h_eq
      exact hx_not_mem (h_eq ▸ hlast_mem)
    unfold endCount
    rw [dif_pos hne]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hhead_ne_last
    · omega
    · omega
    · omega

lemma sum_univ_endCount_eq_two [Fintype V] [DecidableEq V] {p : List V}
    (hnodup : p.Nodup) (hlen : 2 ≤ p.length) :
    ∑ z : V, endCount p z = 2 := by
  have hp : p ≠ [] := by
    rcases p with _ | _
    · simp at hlen
    · exact List.cons_ne_nil _ _
  rw [sum_endCount_in, dif_pos hp]
  simp

lemma sum_univ_decompEndCount_eq_two_mul_length [Fintype V] [DecidableEq V] {D : List (List V)}
    (hnodup : ∀ p ∈ D, p.Nodup) (hlen : ∀ p ∈ D, 2 ≤ p.length) :
    ∑ z : V, decompEndCount D z = 2 * D.length := by
  rw [sum_decompEndCount_eq]
  have hmap : D.map (fun p ↦ ∑ z ∈ Finset.univ, endCount p z) = D.map (fun _ ↦ 2) := by
    refine List.map_congr_left (fun p hp ↦ ?_)
    exact sum_univ_endCount_eq_two (hnodup p hp) (hlen p hp)
  rw [hmap]
  simp
  omega

lemma ValidDecomp.sum_univ_decompEndCount_eq_card [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : List (List V)} {a b : V} (hval : ValidDecomp G D a b)
    (h_even : Even (Fintype.card V))
    (hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2) :
    ∑ z : V, decompEndCount D z = Fintype.card V := by
  rw [sum_univ_decompEndCount_eq_two_mul_length hval.decomp.nodup
    (fun p hp ↦ hval.two_le_length_of_mem hno hp), hval.length_eq]
  rcases h_even with ⟨k, hk⟩
  omega

/-- The total excess endpoint sum `∑ z : V, (decompEndCount D z - 1)`. -/
def excessEndSum [Fintype V] [DecidableEq V] (D : List (List V)) : ℕ :=
  ∑ z : V, (decompEndCount D z - 1)

lemma ValidDecomp.excessEndSum_eq_card_zero [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : List (List V)} {a b : V} (hval : ValidDecomp G D a b)
    (h_even : Even (Fintype.card V))
    (hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2) :
    excessEndSum D = (Finset.univ.filter (fun z ↦ decompEndCount D z = 0)).card := by
  have h1 := sum_add_filter_zero_eq (Finset.univ : Finset V) (decompEndCount D)
  have h2 := hval.sum_univ_decompEndCount_eq_card h_even hno
  unfold excessEndSum
  simp only [Finset.card_univ] at h1
  omega

/-- Pointwise and summed identity for `excessEndSum` when transitioning `(D, a, b) ↦ (D_w, a, w)`
at a vertex `w ≠ b` with `decompEndCount D w = 0`. -/
lemma excessEndSum_eq_of_endCount_shift_zero [Fintype V] [DecidableEq V]
    {D D_w : List (List V)} {b w : V}
    (hpos_b : 1 ≤ decompEndCount D b)
    (hw_zero : decompEndCount D w = 0)
    (hend : ∀ z, decompEndCount D_w z + (if b = z then 1 else 0) =
      decompEndCount D z + (if w = z then 1 else 0)) :
    excessEndSum D_w + (if 2 ≤ decompEndCount D b then 1 else 0) = excessEndSum D := by
  have hbw : b ≠ w := by
    intro h
    subst h
    omega
  have hpt : ∀ z : V, (decompEndCount D_w z - 1) +
      (if b = z ∧ 2 ≤ decompEndCount D b then 1 else 0) = decompEndCount D z - 1 := by
    intro z
    have hz := hend z
    by_cases hbz : b = z
    · subst hbz
      have hwz : w ≠ b := hbw.symm
      simp only [↓reduceIte, hwz, true_and] at hz ⊢
      by_cases h2 : 2 ≤ decompEndCount D b <;> simp only [h2, ↓reduceIte] <;> omega
    · by_cases hwz : w = z
      · subst hwz
        simp only [hbz, ↓reduceIte, false_and, add_zero] at hz ⊢
        omega
      · simp only [hbz, hwz, ↓reduceIte, false_and, add_zero] at hz ⊢
        omega
  have hsum : ∑ z : V, ((decompEndCount D_w z - 1) +
      (if b = z ∧ 2 ≤ decompEndCount D b then 1 else 0)) = ∑ z : V, (decompEndCount D z - 1) :=
    Finset.sum_congr rfl (fun z _ ↦ hpt z)
  rw [Finset.sum_add_distrib] at hsum
  have hite : (∑ z : V, if b = z ∧ 2 ≤ decompEndCount D b then 1 else 0) =
      if 2 ≤ decompEndCount D b then 1 else 0 := by
    by_cases h2 : 2 ≤ decompEndCount D b
    · simp [h2]
    · simp [h2]
  rw [hite] at hsum
  exact hsum

/-- Under `hno`, for any `ValidDecomp G D a b`, there exists `w` with `w ≠ b`, `G.Adj a w`,
`decompEndCount D w = 0`, and `∃ F, ReachableMissing G D a b F w`. -/
lemma ValidDecomp.exists_zero_reachableMissing [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : List (List V)} {a b : V} (hval : ValidDecomp G D a b)
    (hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2) :
    ∃ w : V, w ≠ b ∧ G.Adj a w ∧ decompEndCount D w = 0 ∧ ∃ F, ReachableMissing G D a b F w := by
  classical
  let S : Finset V := Finset.univ.filter (fun w ↦
    w ≠ b ∧ G.Adj a w ∧ ∃ F, ReachableMissing G D a b F w)
  have hdisj : Disjoint ({b} : Finset V) S := by
    rw [Finset.disjoint_singleton_left]
    simp [S]
  have hreach_of_mem : ∀ x ∈ ({b} : Finset V) ∪ S, ∃ F, ReachableMissing G D a b F x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxb | hxS
    · rw [Finset.mem_singleton] at hxb
      subst hxb
      exact ⟨∅, ReachableMissing.base⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
      exact hxS.2.2
  have hstep_back : ∀ {x F w r}, ReachableMissing G D a b F x →
      s(a, w) ∈ (G.deleteEdges {s(a, b)}).edgeSet →
      IsArmAt D a w r → (w :: r).getLast (List.cons_ne_nil w r) = x → w ∈ S := by
    intro x F w r hreach he_aw harm hlast
    rw [edgeSet_deleteEdges, Set.mem_sdiff, mem_edgeSet, Set.mem_singleton_iff,
      Sym2.eq_iff, not_or] at he_aw
    have hadj_aw : G.Adj a w := he_aw.1
    have hwb : w ≠ b := fun h ↦ he_aw.2.1 ⟨rfl, h⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hwb, hadj_aw, ?_⟩
    by_cases hwF : w ∈ F
    · exact (hreach.mem_F w hwF).2.2
    · exact ⟨insert w F, ReachableMissing.step hreach hwF hwb hadj_aw harm hlast⟩
  have hhead : ∀ p ∈ D, ∀ hp : p ≠ [], p.head hp ∈ ({b} : Finset V) ∪ S →
      ∃ p1 w r, p.reverse = p1 ++ a :: w :: r ∧ w ∈ S := by
    intro p hp hp_ne hx
    obtain ⟨F, hreach⟩ := hreach_of_mem (p.head hp_ne) hx
    obtain ⟨hax, D_x, hD_x, hlen_x, _, hufree_x, _⟩ := hreach.exists_decomp hval.decomp hval.adj
    have ha_mem : a ∈ p := by
      by_contra ha_not
      obtain ⟨D', hD', hlen', _⟩ := absorb_missing_edge_of_endpoint hD_x hax
        (hufree_x p hp ha_not) ha_not (Or.inl rfl)
      exact hno D' hD' (hlen'.trans (hlen_x.trans hval.length_eq))
    have hp_rev_ne : p.reverse ≠ [] := by simpa using hp_ne
    have ha_rev : a ∈ p.reverse := List.mem_reverse.mpr ha_mem
    have hne_last : a ≠ p.reverse.getLast hp_rev_ne := by
      rw [List.getLast_reverse]
      exact G.ne_of_adj hax
    obtain ⟨p1, w, r, hsplit⟩ := exists_split_of_mem_ne_getLast hp_rev_ne ha_rev hne_last
    have he_aw : s(a, w) ∈ (G.deleteEdges {s(a, b)}).edgeSet := by
      apply hval.decomp.pathEdges_subset hp
      rw [← pathEdges_reverse p, hsplit, pathEdges_append_cons_cons]
      exact Finset.mem_insert_self _ _
    have harm : IsArmAt D a w r := ⟨p, hp, Or.inr ⟨p1, hsplit⟩⟩
    have hlast : (w :: r).getLast (List.cons_ne_nil w r) = p.head hp_ne := by
      have h1 : p.reverse.getLast hp_rev_ne = (w :: r).getLast (List.cons_ne_nil w r) := by
        simp [hsplit]
      rw [← h1, List.getLast_reverse]
    exact ⟨p1, w, r, hsplit, hstep_back hreach he_aw harm hlast⟩
  have hlast : ∀ p ∈ D, ∀ hp : p ≠ [], p.getLast hp ∈ ({b} : Finset V) ∪ S →
      ∃ p1 w r, p = p1 ++ a :: w :: r ∧ w ∈ S := by
    intro p hp hp_ne hx
    obtain ⟨F, hreach⟩ := hreach_of_mem (p.getLast hp_ne) hx
    obtain ⟨hax, D_x, hD_x, hlen_x, _, hufree_x, _⟩ := hreach.exists_decomp hval.decomp hval.adj
    have ha_mem : a ∈ p := by
      by_contra ha_not
      obtain ⟨D', hD', hlen', _⟩ := absorb_missing_edge_of_endpoint hD_x hax
        (hufree_x p hp ha_not) ha_not (Or.inr rfl)
      exact hno D' hD' (hlen'.trans (hlen_x.trans hval.length_eq))
    have hne_last : a ≠ p.getLast hp_ne := G.ne_of_adj hax
    obtain ⟨p1, w, r, hsplit⟩ := exists_split_of_mem_ne_getLast hp_ne ha_mem hne_last
    have he_aw : s(a, w) ∈ (G.deleteEdges {s(a, b)}).edgeSet := by
      apply hval.decomp.pathEdges_subset hp
      rw [hsplit, pathEdges_append_cons_cons]
      exact Finset.mem_insert_self _ _
    have harm : IsArmAt D a w r := ⟨p, hp, Or.inl ⟨p1, hsplit⟩⟩
    have hlast_eq : (w :: r).getLast (List.cons_ne_nil w r) = p.getLast hp_ne := by
      simp [hsplit]
    exact ⟨p1, w, r, hsplit, hstep_back hreach he_aw harm hlast_eq⟩
  have hmaster := master_inequality_of_closed hval.decomp hdisj hhead hlast
  rw [Finset.sum_singleton] at hmaster
  have hpos_b := hval.pos_b
  have hcard_pos : 0 < (S.filter (fun w ↦ decompEndCount D w = 0)).card := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_pos
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  exact ⟨w, hw.1.1, hw.1.2.1, hw.2, hw.1.2.2⟩

/-- At any `ValidDecomp G D a b` state with minimal `excessEndSum D`, both `a` and `b` have
`decompEndCount = 1`. -/
lemma ValidDecomp.decompEndCount_eq_one_of_minimal_excessEndSum [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : List (List V)} {a b : V} (hval : ValidDecomp G D a b)
    (hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2)
    (hmin : ∀ D' a' b', ValidDecomp G D' a' b' → excessEndSum D ≤ excessEndSum D') :
    decompEndCount D a = 1 ∧ decompEndCount D b = 1 := by
  have hb_eq : ∀ {x y : V} (hxy : ValidDecomp G D x y), decompEndCount D y = 1 := by
    intro x y hxy
    obtain ⟨w, _, _, hw_zero, F, hreach⟩ := hxy.exists_zero_reachableMissing hno
    obtain ⟨D_w, hval_w, _, _, hend_w⟩ := hxy.reachableMissing hreach
    have heq := excessEndSum_eq_of_endCount_shift_zero hxy.pos_b hw_zero hend_w
    have hle := hmin D_w x w hval_w
    have hpos := hxy.pos_b
    by_contra hne1
    have h2 : 2 ≤ decompEndCount D y := by omega
    simp only [h2, ↓reduceIte] at heq
    omega
  exact ⟨hb_eq hval.symm, hb_eq hval⟩

/- ### Section 3: Endpoint and Vertex-Set Preservation under `ReachableMissing` -/

lemma endCount_pos_iff [DecidableEq V] {p : List V} (hp : p ≠ []) (z : V) :
    1 ≤ endCount p z ↔ p.head hp = z ∨ p.getLast hp = z := by
  unfold endCount
  rw [dif_pos hp]
  split_ifs <;> simp [*]

lemma endCount_lollipopFlip_center [DecidableEq V] {p1 : List V} {u w : V} {r : List V} {x : V}
    (hp_nodup : (p1 ++ u :: w :: r).Nodup)
    (hux : u ≠ x)
    (hx : (w :: r).getLast (List.cons_ne_nil w r) = x) :
    endCount (lollipopFlip p1 u w r) u = endCount (p1 ++ u :: w :: r) u := by
  have hflip := endCount_lollipopFlip p1 u w r hx u
  have hnodup_uwr : (u :: w :: r).Nodup := (List.nodup_append.mp hp_nodup).2.1
  have hu_ne_w : u ≠ w := fun h ↦ (List.nodup_cons.mp hnodup_uwr).1 (h ▸ List.mem_cons_self)
  have hx_ne_u : x ≠ u := hux.symm
  have hw_ne_u : w ≠ u := hu_ne_w.symm
  simp only [hx_ne_u, hw_ne_u, ↓reduceIte, add_zero] at hflip
  exact hflip

lemma lollipopFlip_eq_of_cons {p1 : List V} {u w w_0 : V} {r r_0 : List V}
    (hp_nodup : (u :: w_0 :: r_0).Nodup)
    (hsplit : u :: w_0 :: r_0 = p1 ++ u :: w :: r ∨
      (u :: w_0 :: r_0).reverse = p1 ++ u :: w :: r) :
    w = w_0 ∧ lollipopFlip p1 u w r = u :: (w_0 :: r_0).reverse := by
  rcases hsplit with h1 | h2
  · have h1' : [] ++ u :: w_0 :: r_0 = p1 ++ u :: w :: r := h1
    obtain ⟨hp1, hwr⟩ := nodup_append_cons_inj hp_nodup h1'
    subst hp1
    injection hwr with hw hr
    subst hw hr
    simp [lollipopFlip]
  · have hrev : (u :: w_0 :: r_0).reverse = (w_0 :: r_0).reverse ++ u :: [] := by
      simp [List.reverse_cons, List.append_assoc]
    have hrev_nodup : ((w_0 :: r_0).reverse ++ u :: []).Nodup :=
      hrev ▸ List.nodup_reverse.mpr hp_nodup
    rw [hrev] at h2
    obtain ⟨_, hwr⟩ := nodup_append_cons_inj hrev_nodup h2
    exact absurd hwr.symm (List.cons_ne_nil w r)

lemma lollipopFlip_eq_of_cons_or_reverse {q_x p1 : List V} {u v w w_1 : V} {r r_1 : List V}
    (hq_nodup : q_x.Nodup) (hwv : w ≠ v)
    (hlast : (w_1 :: r_1).getLast (List.cons_ne_nil w_1 r_1) = v)
    (hq_x : q_x = u :: w_1 :: r_1 ∨ q_x = u :: (w_1 :: r_1).reverse)
    (hsplit : q_x = p1 ++ u :: w :: r ∨ q_x.reverse = p1 ++ u :: w :: r) :
    lollipopFlip p1 u w r = u :: (w_1 :: r_1).reverse := by
  rcases hq_x with rfl | rfl
  · exact (lollipopFlip_eq_of_cons hq_nodup hsplit).2
  · have hrev_ne : (w_1 :: r_1).reverse ≠ [] := by simp
    cases hrev_eq : (w_1 :: r_1).reverse with
    | nil => exact absurd hrev_eq hrev_ne
    | cons w_0 r_0 =>
      rw [hrev_eq] at hq_nodup hsplit
      obtain ⟨hw_eq, _⟩ := lollipopFlip_eq_of_cons hq_nodup hsplit
      have hw_0_eq : w_0 = v := by
        have hhead : ((w_1 :: r_1).reverse).head hrev_ne = w_0 := by simp [hrev_eq]
        rw [List.head_reverse] at hhead
        exact hhead.symm.trans hlast
      exact absurd (hw_eq.trans hw_0_eq) hwv

lemma flip_arm_at_center_perm [DecidableEq V] {G : SimpleGraph V}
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
      (∀ q ∈ D, ∃ q' ∈ D', q'.Perm q ∧ endCount q' u = endCount q u) ∧
      (∀ q' ∈ D', ∃ q ∈ D, endCount q' u = endCount q u ∧
        (q' = q ∨ ∃ p1, (q = p1 ++ u :: w :: r ∨ q.reverse = p1 ++ u :: w :: r) ∧
          q' = lollipopFlip p1 u w r)) ∧
      (∀ z, decompEndCount D' z + (if x = z then 1 else 0) =
        decompEndCount D z + (if w = z then 1 else 0)) := by
  rcases harm with ⟨p, hp, hsplit⟩
  obtain ⟨D1, D2, rfl⟩ := List.append_of_mem hp
  rcases hsplit with ⟨p1, rfl⟩ | ⟨p1, hp_rev⟩
  · obtain ⟨hD', hlen, harm', hufree, hend⟩ := flip_arm_at_center_aux hD hux hx
    refine ⟨_, hD', hlen, harm', hufree, ?_, ?_, hend⟩
    · intro q hq
      rw [List.mem_append, List.mem_cons] at hq
      rcases hq with hq1 | rfl | hq2
      · exact ⟨q, List.mem_append_left _ hq1, List.Perm.refl q, rfl⟩
      · refine ⟨lollipopFlip p1 u w r, by simp, lollipopFlip_perm p1 u w r, ?_⟩
        exact endCount_lollipopFlip_center (hD.nodup _ (by simp)) (G.ne_of_adj hux) hx
      · exact ⟨q, List.mem_append_right _ (List.mem_cons_of_mem _ hq2), List.Perm.refl q, rfl⟩
    · intro q' hq'
      rw [List.mem_append, List.mem_cons] at hq'
      rcases hq' with hq1 | rfl | hq2
      · exact ⟨q', List.mem_append_left _ hq1, rfl, Or.inl rfl⟩
      · refine ⟨p1 ++ u :: w :: r, by simp,
          endCount_lollipopFlip_center (hD.nodup _ (by simp)) (G.ne_of_adj hux) hx,
          Or.inr ⟨p1, Or.inl rfl, rfl⟩⟩
      · exact ⟨q', List.mem_append_right _ (List.mem_cons_of_mem _ hq2), rfl, Or.inl rfl⟩
  · have hD_rev : IsPathListDecomp (G.deleteEdges {s(u, x)}) (D1 ++ p.reverse :: D2) :=
      hD.reverse_single
    rw [hp_rev] at hD_rev
    obtain ⟨hD', hlen, harm', hufree, hend⟩ := flip_arm_at_center_aux hD_rev hux hx
    refine ⟨_, hD', by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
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
    · intro q hq
      rw [List.mem_append, List.mem_cons] at hq
      rcases hq with hq1 | rfl | hq2
      · exact ⟨q, List.mem_append_left _ hq1, List.Perm.refl q, rfl⟩
      · refine ⟨lollipopFlip p1 u w r, by simp,
          (lollipopFlip_perm p1 u w r).trans (hp_rev ▸ List.reverse_perm q), ?_⟩
        have hc := endCount_lollipopFlip_center
          (hD_rev.nodup (p1 ++ u :: w :: r) (by simp)) (G.ne_of_adj hux) hx
        rw [← hp_rev, endCount_reverse] at hc
        exact hc
      · exact ⟨q, List.mem_append_right _ (List.mem_cons_of_mem _ hq2), List.Perm.refl q, rfl⟩
    · intro q' hq'
      rw [List.mem_append, List.mem_cons] at hq'
      rcases hq' with hq1 | rfl | hq2
      · exact ⟨q', List.mem_append_left _ hq1, rfl, Or.inl rfl⟩
      · refine ⟨p, by simp, ?_, Or.inr ⟨p1, Or.inr hp_rev, rfl⟩⟩
        have hc := endCount_lollipopFlip_center
          (hD_rev.nodup (p1 ++ u :: w :: r) (by simp)) (G.ne_of_adj hux) hx
        rw [← hp_rev, endCount_reverse] at hc
        exact hc
      · exact ⟨q', List.mem_append_right _ (List.mem_cons_of_mem _ hq2), rfl, Or.inl rfl⟩
    · intro z
      have h1 := hend z
      rw [← hp_rev, decompEndCount_reverse_single] at h1
      exact h1

lemma ReachableMissing.exists_decomp_perm [DecidableEq V] {G : SimpleGraph V} {D : List (List V)}
    {u v : V} (hD : IsPathListDecomp (G.deleteEdges {s(u, v)}) D) (huv : G.Adj u v)
    {F : Finset V} {x : V} (h : ReachableMissing G D u v F x) :
    G.Adj u x ∧
    ∃ D' : List (List V),
      IsPathListDecomp (G.deleteEdges {s(u, x)}) D' ∧
      D'.length = D.length ∧
      (∀ w' r', w' ∉ F → IsArmAt D u w' r' → IsArmAt D' u w' r') ∧
      (∀ q ∈ D, u ∉ q → q ∈ D') ∧
      (∀ q ∈ D, ∃ q' ∈ D', q'.Perm q ∧ endCount q' u = endCount q u) ∧
      (∀ q' ∈ D', ∃ q ∈ D, endCount q' u = endCount q u ∧
        (∀ w_1 r_1, q = u :: w_1 :: r_1 → (w_1 :: r_1).getLast (List.cons_ne_nil w_1 r_1) = v →
          (q' = u :: w_1 :: r_1 ∨ q' = u :: (w_1 :: r_1).reverse))) ∧
      (∀ z, decompEndCount D' z + (if v = z then 1 else 0) =
        decompEndCount D z + (if x = z then 1 else 0)) := by
  induction h with
  | base =>
    exact ⟨huv, D, hD, rfl, fun _ _ _ ha ↦ ha, fun _ hq _ ↦ hq,
      fun q hq ↦ ⟨q, hq, List.Perm.refl q, rfl⟩,
      fun q hq ↦ ⟨q, hq, rfl, fun _ _ hq_eq _ ↦ Or.inl hq_eq⟩, fun _ ↦ rfl⟩
  | @step F x w r _ hwF hwv hadj harm hlast ih =>
    rcases ih with ⟨hux, D_x, hD_x, hlen_x, harm_x, hufree_x, hperm_x, hrev_x, hend_x⟩
    have harm_Dx : IsArmAt D_x u w r := harm_x w r hwF harm
    obtain ⟨D_w, hD_w, hlen_w, harm_w, hufree_w, hperm_w, hrev_w, hend_w⟩ :=
      flip_arm_at_center_perm hD_x harm_Dx hux hlast
    refine ⟨hadj, D_w, hD_w, hlen_w.trans hlen_x, ?_, ?_, ?_, ?_, ?_⟩
    · intro w' r' hw' h_arm
      rw [Finset.mem_insert, not_or] at hw'
      exact harm_w w' r' hw'.1 (harm_x w' r' hw'.2 h_arm)
    · intro q hq hu
      exact hufree_w q (hufree_x q hq hu) hu
    · intro q hq
      obtain ⟨q_x, hq_x, hp_x, he_x⟩ := hperm_x q hq
      obtain ⟨q_w, hq_w, hp_w, he_w⟩ := hperm_w q_x hq_x
      exact ⟨q_w, hq_w, hp_w.trans hp_x, he_w.trans he_x⟩
    · intro q_w hq_w
      obtain ⟨q_x, hq_x, he_w, hstep_w⟩ := hrev_w q_w hq_w
      obtain ⟨q, hq, he_x, hform_x⟩ := hrev_x q_x hq_x
      refine ⟨q, hq, he_w.trans he_x, fun w_1 r_1 hq_eq hlast_v ↦ ?_⟩
      rcases hstep_w with rfl | ⟨p1, hsplit, rfl⟩
      · exact hform_x w_1 r_1 hq_eq hlast_v
      · exact Or.inr (lollipopFlip_eq_of_cons_or_reverse (hD_x.nodup q_x hq_x) hwv hlast_v
          (hform_x w_1 r_1 hq_eq hlast_v) hsplit)
    · intro z
      have h1 := hend_x z
      have h2 := hend_w z
      omega

/-- Under `hno`, if `q ∈ D` has `a` as an endpoint (`1 ≤ endCount q a`), then EVERY vertex `x`
reachable via `ReachableMissing G D a b F x` belongs to `q`. -/
lemma ValidDecomp.mem_of_reachableMissing_of_endCount_pos [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : List (List V)} {a b : V} (hval : ValidDecomp G D a b)
    (hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2)
    {F : Finset V} {x : V} (hreach : ReachableMissing G D a b F x)
    {q : List V} (hq : q ∈ D) (hend : 1 ≤ endCount q a) :
    x ∈ q := by
  obtain ⟨hax, D_x, hD_x, hlen_x, _, _, hperm_x, _, _⟩ :=
    hreach.exists_decomp_perm hval.decomp hval.adj
  obtain ⟨q', hq', hperm, hend'⟩ := hperm_x q hq
  have hq'_ne : q' ≠ [] := hD_x.ne_nil q' hq'
  have ha_end : q'.head hq'_ne = a ∨ q'.getLast hq'_ne = a :=
    (endCount_pos_iff hq'_ne a).mp (hend'.symm ▸ hend)
  by_contra hx_not
  have hx_not' : x ∉ q' := fun h ↦ hx_not (hperm.subset h)
  have hD_xa : IsPathListDecomp (G.deleteEdges {s(x, a)}) D_x := by
    rwa [Sym2.eq_swap] at hD_x
  obtain ⟨D_star, hD_star, hlen_star, _⟩ :=
    absorb_missing_edge_of_endpoint hD_xa hax.symm hq' hx_not' ha_end
  exact hno D_star hD_star (hlen_star.trans (hlen_x.trans hval.length_eq))

/-- Under `hno`, if `q ∈ D` has `a` as an endpoint (`1 ≤ endCount q a`), then `b ∈ q`. -/
lemma ValidDecomp.mem_of_endCount_pos [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : List (List V)} {a b : V} (hval : ValidDecomp G D a b)
    (hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2)
    {q : List V} (hq : q ∈ D) (hend : 1 ≤ endCount q a) :
    b ∈ q :=
  hval.mem_of_reachableMissing_of_endCount_pos hno ReachableMissing.base hq hend

/- ### Section 4: Shared-Endpoint Single-Edge Shift (`T3`) -/

lemma endCount_cons_cons [DecidableEq V] (u w : V) (rest : List V) (v : V) :
    endCount (u :: w :: rest) v + (if w = v then 1 else 0) =
      endCount (w :: rest) v + (if u = v then 1 else 0) := by
  have hne1 : u :: w :: rest ≠ [] := List.cons_ne_nil _ _
  have hne2 : w :: rest ≠ [] := List.cons_ne_nil _ _
  have hlast : (u :: w :: rest).getLast hne1 = (w :: rest).getLast hne2 :=
    List.getLast_cons hne2
  unfold endCount
  rw [dif_pos hne1, dif_pos hne2, hlast, List.head_cons, List.head_cons]
  omega

/-- Shared-Endpoint Single-Edge Shift (`shared_endpoint_shift`):
Given `D` decomposing `G'` containing `p = z :: w :: r_p` and `q = z :: r_q` at distinct positions
(`D.Perm (p :: q :: D_rest)`), if `w ∉ z :: r_q`, then replacing `p, q` with
`p' = w :: r_p` and `q' = w :: z :: r_q` preserves `IsPathListDecomp G'` and length, and shifts
two endpoints from `z` to `w`. -/
theorem shared_endpoint_shift [DecidableEq V] {G' : SimpleGraph V}
    {D D_rest : List (List V)} {z w : V} {r_p r_q : List V}
    (hD : IsPathListDecomp G' D)
    (hperm : D.Perm ((z :: w :: r_p) :: (z :: r_q) :: D_rest))
    (hw_not : w ∉ z :: r_q) :
    IsPathListDecomp G' ((w :: r_p) :: (w :: z :: r_q) :: D_rest) ∧
    ((w :: r_p) :: (w :: z :: r_q) :: D_rest).length = D.length ∧
    (∀ x, decompEndCount ((w :: r_p) :: (w :: z :: r_q) :: D_rest) x + (if z = x then 2 else 0) =
      decompEndCount D x + (if w = x then 2 else 0)) := by
  have hD0 : IsPathListDecomp G' ((z :: w :: r_p) :: (z :: r_q) :: D_rest) := hD.perm hperm
  let p := z :: w :: r_p
  let q := z :: r_q
  let p' := w :: r_p
  let q' := w :: z :: r_q
  have hp_nodup : p.Nodup := hD0.nodup p (by simp [p])
  have hq_nodup : q.Nodup := hD0.nodup q (by simp [q])
  have hp'_ne : p' ≠ [] := List.cons_ne_nil _ _
  have hq'_ne : q' ≠ [] := List.cons_ne_nil _ _
  have hp'_nodup : p'.Nodup := (List.nodup_cons.mp hp_nodup).2
  have hq'_nodup : q'.Nodup := List.nodup_cons.mpr ⟨hw_not, hq_nodup⟩
  have hp_disj_q : Disjoint (pathEdges p) (pathEdges q) :=
    (List.pairwise_cons.mp hD0.pairwise_disjoint).1 q (by simp [q])
  have hz_not_p' : z ∉ p' := (List.nodup_cons.mp hp_nodup).1
  have hzw_not_p' : s(z, w) ∉ pathEdges p' := not_mem_pathEdges_of_not_mem_left hz_not_p'
  have hp_edges : pathEdges p = insert s(z, w) (pathEdges p') := rfl
  have hq'_edges : pathEdges q' = insert s(z, w) (pathEdges q) := by
    change insert s(w, z) (pathEdges q) = insert s(z, w) (pathEdges q)
    rw [Sym2.eq_swap]
  have hdisj_pq' : Disjoint (pathEdges p') (pathEdges q') := by
    rw [hq'_edges, Finset.disjoint_insert_right]
    refine ⟨hzw_not_p', ?_⟩
    exact Disjoint.mono_left (by rw [hp_edges]; exact Finset.subset_insert _ _) hp_disj_q
  have hedges_pq' : pathEdges p' ∪ pathEdges q' = pathEdges p ∪ pathEdges q := by
    ext e
    simp only [hp_edges, hq'_edges, Finset.mem_union, Finset.mem_insert]
    tauto
  have hD' := hD0.reconfig_two_front hp'_ne hq'_ne hp'_nodup hq'_nodup hdisj_pq' hedges_pq'
  refine ⟨hD', ?_, fun x ↦ ?_⟩
  · have hlen := hperm.length_eq
    simp [hlen]
  · have hperm_end := decompEndCount_perm hperm x
    have hc1 := endCount_cons_cons z w r_p x
    have hc2 := endCount_cons_cons w z r_q x
    simp only [decompEndCount_cons] at hperm_end ⊢
    split_ifs at hc1 hc2 ⊢ <;> omega

/-- `ValidDecomp` is closed under `shared_endpoint_shift` whenever `z ≠ a` and `z ≠ b`. -/
lemma ValidDecomp.shared_endpoint_shift [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D D_rest : List (List V)} {a b z w : V} {r_p r_q : List V}
    (hval : ValidDecomp G D a b)
    (hperm : D.Perm ((z :: w :: r_p) :: (z :: r_q) :: D_rest))
    (hw_not : w ∉ z :: r_q)
    (hza : z ≠ a) (hzb : z ≠ b) :
    ValidDecomp G ((w :: r_p) :: (w :: z :: r_q) :: D_rest) a b ∧
    (∀ x, decompEndCount ((w :: r_p) :: (w :: z :: r_q) :: D_rest) x + (if z = x then 2 else 0) =
      decompEndCount D x + (if w = x then 2 else 0)) := by
  obtain ⟨hD', hlen', hend'⟩ := Erdos583.shared_endpoint_shift hval.decomp hperm hw_not
  refine ⟨⟨hval.adj, hD', hlen'.trans hval.length_eq, ?_, ?_⟩, hend'⟩
  · have ha := hend' a
    have hpos := hval.pos_a
    simp only [hza, ↓reduceIte, add_zero] at ha
    omega
  · have hb := hend' b
    have hpos := hval.pos_b
    simp only [hzb, ↓reduceIte, add_zero] at hb
    omega

/-- Pointwise and summed identity for `excessEndSum` under `shared_endpoint_shift` when
`3 ≤ decompEndCount D z` and `z ≠ w`. -/
lemma excessEndSum_eq_of_shared_endpoint_shift_three [Fintype V] [DecidableEq V]
    {D D' : List (List V)} {z w : V}
    (hz3 : 3 ≤ decompEndCount D z) (hzw : z ≠ w)
    (hend : ∀ x, decompEndCount D' x + (if z = x then 2 else 0) =
      decompEndCount D x + (if w = x then 2 else 0)) :
    excessEndSum D' + (if decompEndCount D w = 0 then 1 else 0) = excessEndSum D := by
  have hpt : ∀ x : V, (decompEndCount D' x - 1) + (if z = x then 2 else 0) =
      (decompEndCount D x - 1) +
        (if w = x then (if decompEndCount D w = 0 then 1 else 2) else 0) := by
    intro x
    have hx := hend x
    by_cases hzx : z = x
    · subst hzx
      simp only [↓reduceIte, hzw.symm, add_zero] at hx ⊢
      omega
    · by_cases hwx : w = x
      · subst hwx
        simp only [hzx, ↓reduceIte, add_zero] at hx ⊢
        by_cases hw0 : decompEndCount D w = 0 <;> simp only [hw0, ↓reduceIte] <;> omega
      · simp only [hzx, hwx, ↓reduceIte, add_zero] at hx ⊢
        omega
  have hsum : ∑ x : V, ((decompEndCount D' x - 1) + (if z = x then 2 else 0)) =
      ∑ x : V, ((decompEndCount D x - 1) +
        (if w = x then (if decompEndCount D w = 0 then 1 else 2) else 0)) :=
    Finset.sum_congr rfl (fun x _ ↦ hpt x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum
  unfold excessEndSum
  by_cases hw0 : decompEndCount D w = 0 <;> simp only [hw0, ↓reduceIte] at hsum ⊢ <;> omega

/-- Pointwise and summed identity for `excessEndSum` under `shared_endpoint_shift` when
`decompEndCount D z = 2`, `decompEndCount D w = 0`, and `z ≠ w`. -/
lemma excessEndSum_eq_of_shared_endpoint_shift_two_zero [Fintype V] [DecidableEq V]
    {D D' : List (List V)} {z w : V}
    (hz2 : decompEndCount D z = 2) (hw0 : decompEndCount D w = 0)
    (hend : ∀ x, decompEndCount D' x + (if z = x then 2 else 0) =
      decompEndCount D x + (if w = x then 2 else 0)) :
    excessEndSum D' = excessEndSum D := by
  have hzw : z ≠ w := by
    intro h
    subst h
    omega
  have hpt : ∀ x : V, (decompEndCount D' x - 1) + (if z = x then 1 else 0) =
      (decompEndCount D x - 1) + (if w = x then 1 else 0) := by
    intro x
    have hx := hend x
    by_cases hzx : z = x
    · subst hzx
      simp only [↓reduceIte, hzw.symm, add_zero] at hx ⊢
      omega
    · by_cases hwx : w = x
      · subst hwx
        simp only [hzx, ↓reduceIte, add_zero] at hx ⊢
        omega
      · simp only [hzx, hwx, ↓reduceIte, add_zero] at hx ⊢
        omega
  have hsum : ∑ x : V, ((decompEndCount D' x - 1) + (if z = x then 1 else 0)) =
      ∑ x : V, ((decompEndCount D x - 1) + (if w = x then 1 else 0)) :=
    Finset.sum_congr rfl (fun x _ ↦ hpt x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum
  unfold excessEndSum
  omega

/- ### Section 5: Non-Absorption Structural Corollaries and Degree-Endpoint Existence -/

/-- Under `hno`, no two distinct paths `p = z :: r_p` and `q = r_q ++ [z]` in `D` can have
`r_q.Disjoint (z :: r_p)` (by `absorb_missing_edge_of_disjoint_merge`). -/
lemma ValidDecomp.not_disjoint_merge [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D D_rest : List (List V)} {a b z : V} {r_p r_q : List V}
    (hval : ValidDecomp G D a b)
    (hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2)
    (hperm : D.Perm ((z :: r_p) :: (r_q ++ [z]) :: D_rest)) :
    ¬ r_q.Disjoint (z :: r_p) := by
  intro hdisj
  obtain ⟨D', hD', hlen'⟩ :=
    absorb_missing_edge_of_disjoint_merge hval.decomp hperm hval.adj hdisj
  exact hno D' hD' (hlen'.trans hval.length_eq)

/-- Under `hno`, if `p = b :: r_p` and `q = q1 ++ b :: q2` are at distinct positions in `D`
with `q1.Disjoint (b :: r_p)`, then `a ∈ b :: q2` (by `absorb_missing_edge_of_internal_endpoint`). -/
lemma ValidDecomp.mem_of_internal_endpoint [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D D_rest : List (List V)} {a b : V} {r_p q1 q2 : List V}
    (hval : ValidDecomp G D a b)
    (hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2)
    (hperm : D.Perm ((b :: r_p) :: (q1 ++ b :: q2) :: D_rest))
    (hdisj : q1.Disjoint (b :: r_p)) :
    a ∈ b :: q2 := by
  by_contra ha_not
  obtain ⟨D', hD', hlen', _⟩ :=
    absorb_missing_edge_of_internal_endpoint hval.decomp hperm hval.adj hdisj ha_not
  exact hno D' hD' (hlen'.trans hval.length_eq)

/-- Under `Even (Fintype.card V)`, any vertex `v` with `decompEndCount D v = 0`
misses at least one path `q ∈ D` (`v ∉ q`). -/
lemma ValidDecomp.exists_not_mem_of_decompEndCount_eq_zero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : List (List V)} {a b v : V}
    (hval : ValidDecomp G D a b) (h_even : Even (Fintype.card V))
    (hv0 : decompEndCount D v = 0) :
    ∃ q ∈ D, v ∉ q := by
  classical
  have hdeg_id := degree_add_decompEndCount hval.decomp v
  have hdeg_lt : (G.deleteEdges {s(a, b)}).degree v < Fintype.card V :=
    (G.deleteEdges {s(a, b)}).degree_lt_card_verts v
  have hcard_eq : 2 * D.length = Fintype.card V := by
    rw [hval.length_eq]
    rcases h_even with ⟨k, hk⟩
    omega
  have hfilt_lt : (D.filter (fun p ↦ decide (v ∈ p))).length < D.length := by omega
  by_contra hall
  push Not at hall
  have hfilt_eq : D.filter (fun p ↦ decide (v ∈ p)) = D :=
    List.filter_eq_self.mpr (fun p hp ↦ decide_eq_true (hall p hp))
  rw [hfilt_eq] at hfilt_lt
  exact lt_irrefl _ hfilt_lt

/-- Under `hno` and `Even (Fintype.card V)`, if `decompEndCount D a = 1`, then `a` misses at least
one path `q ∈ D` (`a ∉ q`). -/
lemma ValidDecomp.exists_not_mem_of_decompEndCount_center_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : List (List V)} {a b : V}
    (hval : ValidDecomp G D a b) (h_even : Even (Fintype.card V))
    (ha1 : decompEndCount D a = 1) :
    ∃ q ∈ D, a ∉ q := by
  classical
  have hdeg_id := degree_add_decompEndCount hval.decomp a
  have hdeg_del : (G.deleteEdges {s(a, b)}).degree a = G.degree a - 1 :=
    degree_deleteEdges_singleton_left hval.adj
  have hdeg_pos : 0 < G.degree a :=
    Finset.card_pos.mpr ⟨b, (mem_neighborFinset G a b).mpr hval.adj⟩
  have hdeg_lt : G.degree a < Fintype.card V := G.degree_lt_card_verts a
  have hcard_eq : 2 * D.length = Fintype.card V := by
    rw [hval.length_eq]
    rcases h_even with ⟨k, hk⟩
    omega
  have hfilt_lt : (D.filter (fun p ↦ decide (a ∈ p))).length < D.length := by omega
  by_contra hall
  push Not at hall
  have hfilt_eq : D.filter (fun p ↦ decide (a ∈ p)) = D :=
    List.filter_eq_self.mpr (fun p hp ↦ decide_eq_true (hall p hp))
  rw [hfilt_eq] at hfilt_lt
  exact lt_irrefl _ hfilt_lt

/- ### Section 6: Reduction from `ab_same = 1` to `ab_same = 0` -/

lemma endCount_le_decompEndCount_of_mem [DecidableEq V] {D : List (List V)} {q : List V}
    (hq : q ∈ D) (z : V) : endCount q z ≤ decompEndCount D z := by
  obtain ⟨D1, D2, rfl⟩ := List.append_of_mem hq
  simp only [decompEndCount_append, decompEndCount_cons]
  omega

lemma ValidDecomp.exists_not_samePath_of_endCount_snd_pos [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D_rest : List (List V)} {a b w_1 : V} {r_1 : List V}
    (hval : ValidDecomp G ((a :: w_1 :: r_1) :: D_rest) a b)
    (hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2)
    (hmin : ∀ D' a' b', ValidDecomp G D' a' b' →
      excessEndSum ((a :: w_1 :: r_1) :: D_rest) ≤ excessEndSum D')
    (hb : (w_1 :: r_1).getLast (List.cons_ne_nil w_1 r_1) = b)
    (hw1_pos : 1 ≤ decompEndCount ((a :: w_1 :: r_1) :: D_rest) w_1) :
    ∃ D' a' b', ValidDecomp G D' a' b' ∧
      excessEndSum D' = excessEndSum ((a :: w_1 :: r_1) :: D_rest) ∧
      ∀ q ∈ D', ¬(1 ≤ endCount q a' ∧ 1 ≤ endCount q b') := by
  obtain ⟨ha1, hb1⟩ := hval.decompEndCount_eq_one_of_minimal_excessEndSum hno hmin
  have hab_ne : a ≠ b := G.ne_of_adj hval.adj
  have hp_end_a : endCount (a :: w_1 :: r_1) a = 1 := by
    unfold endCount
    simp [hab_ne.symm, hb]
  have hrest_a : decompEndCount D_rest a = 0 := by
    rw [decompEndCount_cons, hp_end_a] at ha1
    omega
  obtain ⟨y, hyb, hay, hy0, F, hreach⟩ := hval.exists_zero_reachableMissing hno
  obtain ⟨_, D_y, hD_y, hlen_y, _, _, _, hrev_y, hend_y⟩ :=
    hreach.exists_decomp_perm hval.decomp hval.adj
  have ha_pos_y : 1 ≤ decompEndCount D_y a := by
    have h := hend_y a
    have hay_ne : y ≠ a := (G.ne_of_adj hay).symm
    simp only [hab_ne.symm, hay_ne, ↓reduceIte, add_zero] at h
    omega
  have hy_pos_y : 1 ≤ decompEndCount D_y y := by
    have h := hend_y y
    simp only [hyb.symm, ↓reduceIte, add_zero] at h
    omega
  have hval_y : ValidDecomp G D_y a y :=
    ⟨hay, hD_y, hlen_y.trans hval.length_eq, ha_pos_y, hy_pos_y⟩
  have hex_y : excessEndSum D_y = excessEndSum ((a :: w_1 :: r_1) :: D_rest) := by
    have h := excessEndSum_eq_of_endCount_shift_zero hval.pos_b hy0 hend_y
    rw [hb1] at h
    simpa using h
  refine ⟨D_y, a, y, hval_y, hex_y, fun q' hq' ⟨hqa, hqy⟩ ↦ ?_⟩
  obtain ⟨q, hq, he_a, hform⟩ := hrev_y q' hq'
  rw [List.mem_cons] at hq
  rcases hq with hq_eq | hq_rest
  · have hq'_or := hform w_1 r_1 hq_eq hb
    have hq'_ne : q' ≠ [] := hD_y.ne_nil q' hq'
    have hy_end := (endCount_pos_iff hq'_ne y).mp hqy
    rcases hq'_or with rfl | rfl
    · simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil w_1 r_1), hb] at hy_end
      rcases hy_end with rfl | rfl
      · exact G.ne_of_adj hay rfl
      · exact hyb rfl
    · have hrev_ne : (w_1 :: r_1).reverse ≠ [] := by simp
      have hlast_rev : (a :: (w_1 :: r_1).reverse).getLast hq'_ne = w_1 := by
        rw [List.getLast_cons hrev_ne, List.getLast_reverse]
        rfl
      rw [List.head_cons, hlast_rev] at hy_end
      rcases hy_end with rfl | rfl
      · exact G.ne_of_adj hay rfl
      · omega
  · have hle := endCount_le_decompEndCount_of_mem hq_rest a
    omega

lemma ValidDecomp.rotate_cycle_step [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D_rest : List (List V)} {a b w_1 : V} {r_1 : List V}
    (hval : ValidDecomp G ((a :: w_1 :: r_1) :: D_rest) a b)
    (hb : (w_1 :: r_1).getLast (List.cons_ne_nil w_1 r_1) = b)
    (hb1 : decompEndCount ((a :: w_1 :: r_1) :: D_rest) b = 1)
    (hw0 : decompEndCount ((a :: w_1 :: r_1) :: D_rest) w_1 = 0) :
    ValidDecomp G ((w_1 :: r_1 ++ [a]) :: D_rest) w_1 a ∧
      excessEndSum ((w_1 :: r_1 ++ [a]) :: D_rest) =
        excessEndSum ((a :: w_1 :: r_1) :: D_rest) := by
  have hflip := flip_arm_at_center_aux (D1 := []) (D2 := D_rest) (p1 := []) hval.decomp hval.adj hb
  rcases hflip with ⟨hD_flip, hlen_flip, _, _, hend_flip⟩
  have hD_rev : IsPathListDecomp (G.deleteEdges {s(a, w_1)})
      (((a :: (w_1 :: r_1).reverse).reverse) :: D_rest) :=
    hD_flip.reverse_single (D1 := [])
  have hrev_eq : (a :: (w_1 :: r_1).reverse).reverse = w_1 :: r_1 ++ [a] := by
    simp [List.reverse_cons]
  rw [hrev_eq, Sym2.eq_swap] at hD_rev
  have hadj_aw1 : G.Adj w_1 a := by
    have he_aw1 : s(a, w_1) ∈ (G.deleteEdges {s(a, b)}).edgeSet := by
      apply hval.decomp.pathEdges_subset List.mem_cons_self
      exact Finset.mem_insert_self _ _
    rw [edgeSet_deleteEdges, Set.mem_sdiff, mem_edgeSet] at he_aw1
    exact he_aw1.1.symm
  have hend_rot : ∀ z, decompEndCount ((w_1 :: r_1 ++ [a]) :: D_rest) z + (if b = z then 1 else 0) =
      decompEndCount ((a :: w_1 :: r_1) :: D_rest) z + (if w_1 = z then 1 else 0) := by
    intro z
    have hrev_c := decompEndCount_reverse_single (D1 := []) (p := a :: (w_1 :: r_1).reverse)
      (D2 := D_rest) z
    rw [hrev_eq] at hrev_c
    dsimp only [List.nil_append, lollipopFlip] at hrev_c hend_flip
    rw [hrev_c]
    exact hend_flip z
  have hw1_pos : 1 ≤ decompEndCount ((w_1 :: r_1 ++ [a]) :: D_rest) w_1 := by
    have h := hend_rot w_1
    have hpos_b := hval.pos_b
    have hbw1 : b ≠ w_1 := fun h_eq ↦ by subst h_eq; omega
    simp only [hbw1, ↓reduceIte, add_zero] at h
    omega
  have ha_pos : 1 ≤ decompEndCount ((w_1 :: r_1 ++ [a]) :: D_rest) a := by
    have h := hend_rot a
    have hba : b ≠ a := (G.ne_of_adj hval.adj).symm
    have hpos_a := hval.pos_a
    simp only [hba, ↓reduceIte, add_zero] at h
    omega
  have hval_rot : ValidDecomp G ((w_1 :: r_1 ++ [a]) :: D_rest) w_1 a :=
    ⟨hadj_aw1, hD_rev, by simpa using hval.length_eq, hw1_pos, ha_pos⟩
  refine ⟨hval_rot, ?_⟩
  have h := excessEndSum_eq_of_endCount_shift_zero hval.pos_b hw0 hend_rot
  rw [hb1] at h
  simpa using h

lemma ValidDecomp.rotate_cycle_prefix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D_rest : List (List V)} (L_1 : List V)
    {y : V} {L_2 : List V} (hL2 : L_2 ≠ []) {b : V}
    (hb : (y :: L_2).getLast (List.cons_ne_nil y L_2) = b)
    (hval : ValidDecomp G ((L_1 ++ y :: L_2) :: D_rest)
      ((L_1 ++ y :: L_2).head (by simp)) b)
    (hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2)
    (hmin : ∀ D' a' b', ValidDecomp G D' a' b' →
      excessEndSum ((L_1 ++ y :: L_2) :: D_rest) ≤ excessEndSum D') :
    (∃ D' a' b', ValidDecomp G D' a' b' ∧
      excessEndSum D' = excessEndSum ((L_1 ++ y :: L_2) :: D_rest) ∧
      ∀ q ∈ D', ¬(1 ≤ endCount q a' ∧ 1 ≤ endCount q b')) ∨
    (∃ r_y : List V, ∃ b' : V, r_y ≠ [] ∧
      (y :: r_y).getLast (List.cons_ne_nil y r_y) = b' ∧
      (y :: r_y).Perm (L_1 ++ y :: L_2) ∧
      ValidDecomp G ((y :: r_y) :: D_rest) y b' ∧
      excessEndSum ((y :: r_y) :: D_rest) = excessEndSum ((L_1 ++ y :: L_2) :: D_rest)) := by
  induction L_1 generalizing L_2 b with
  | nil =>
    exact Or.inr ⟨L_2, b, hL2, hb, List.Perm.refl _, hval, rfl⟩
  | cons a L_1' ih =>
    have hrest_ne : L_1' ++ y :: L_2 ≠ [] := by simp
    cases hrest_eq : L_1' ++ y :: L_2 with
    | nil => exact absurd hrest_eq hrest_ne
    | cons w_1 r_1 =>
      have hp_eq : (a :: L_1') ++ y :: L_2 = a :: w_1 :: r_1 := by
        simp [List.cons_append, hrest_eq]
      have hhead_eq : ((a :: L_1') ++ y :: L_2).head (by simp) = a := rfl
      have hb_wr : (w_1 :: r_1).getLast (List.cons_ne_nil w_1 r_1) = b := by
        have h1 : (L_1' ++ y :: L_2).getLast hrest_ne = (y :: L_2).getLast (List.cons_ne_nil y L_2) := by
          simp
        simpa [hrest_eq, hb] using h1
      have hval' : ValidDecomp G ((a :: w_1 :: r_1) :: D_rest) a b := by
        simpa [hp_eq, hhead_eq] using hval
      have hmin' : ∀ D' a' b', ValidDecomp G D' a' b' →
          excessEndSum ((a :: w_1 :: r_1) :: D_rest) ≤ excessEndSum D' := by
        simpa [hp_eq] using hmin
      rcases Nat.eq_zero_or_pos (decompEndCount ((a :: w_1 :: r_1) :: D_rest) w_1) with hw0 | hw_pos
      · obtain ⟨_, hb1⟩ := hval'.decompEndCount_eq_one_of_minimal_excessEndSum hno hmin'
        obtain ⟨hval_rot, hex_rot⟩ := hval'.rotate_cycle_step hb_wr hb1 hw0
        have hrot_eq : w_1 :: r_1 ++ [a] = L_1' ++ y :: (L_2 ++ [a]) := by
          have h1 : (w_1 :: r_1) ++ [a] = (L_1' ++ y :: L_2) ++ [a] := by rw [hrest_eq]
          simpa [List.append_assoc] using h1
        have hhead_rot : (L_1' ++ y :: (L_2 ++ [a])).head (by simp) = w_1 := by
          have h1 : (w_1 :: r_1 ++ [a]).head (by simp) = w_1 := rfl
          simpa [hrot_eq] using h1
        have hval_rot' : ValidDecomp G ((L_1' ++ y :: (L_2 ++ [a])) :: D_rest)
            ((L_1' ++ y :: (L_2 ++ [a])).head (by simp)) a := by
          simpa [hrot_eq, hhead_rot] using hval_rot
        have hex_rot' : excessEndSum ((L_1' ++ y :: (L_2 ++ [a])) :: D_rest) =
            excessEndSum (((a :: L_1') ++ y :: L_2) :: D_rest) := by
          simpa [hrot_eq, hp_eq] using hex_rot
        have hmin_rot : ∀ D' a' b', ValidDecomp G D' a' b' →
            excessEndSum ((L_1' ++ y :: (L_2 ++ [a])) :: D_rest) ≤ excessEndSum D' := by
          intro D' a' b' hD'
          rw [hex_rot']
          exact hmin D' a' b' hD'
        have hL2a_ne : L_2 ++ [a] ≠ [] := by simp
        have hba : (y :: (L_2 ++ [a])).getLast (List.cons_ne_nil y (L_2 ++ [a])) = a := by
          simp
        rcases ih hL2a_ne hba hval_rot' hmin_rot with ⟨D', a', b', hD', hex', hnot⟩ |
          ⟨r_y, b', hry_ne, hry_last, hry_perm, hval_y, hex_y⟩
        · exact Or.inl ⟨D', a', b', hD', hex'.trans hex_rot', hnot⟩
        · have hperm_step : (L_1' ++ y :: (L_2 ++ [a])).Perm ((a :: L_1') ++ y :: L_2) := by
            have h1 : L_1' ++ y :: (L_2 ++ [a]) = (L_1' ++ y :: L_2) ++ [a] := by simp
            rw [h1, List.cons_append]
            exact List.perm_append_singleton a (L_1' ++ y :: L_2)
          exact Or.inr ⟨r_y, b', hry_ne, hry_last, hry_perm.trans hperm_step,
            hval_y, hex_y.trans hex_rot'⟩
      · obtain ⟨D', a', b', hD', hex', hnot⟩ :=
          hval'.exists_not_samePath_of_endCount_snd_pos hno hmin' hb_wr hw_pos
        exact Or.inl ⟨D', a', b', hD', by simpa [hp_eq] using hex', hnot⟩

lemma exists_adj_of_walk_not_mem {G : SimpleGraph V} {p : List V} {u v : V}
    (W : G.Walk u v) (hu : u ∈ p) (hv : v ∉ p) :
    ∃ x y, G.Adj x y ∧ x ∈ p ∧ y ∉ p := by
  induction W with
  | nil => exact absurd hu hv
  | @cons u w v hadj _ ih =>
    by_cases hw : w ∈ p
    · exact ih hw hv
    · exact ⟨u, w, hadj, hu, hw⟩

lemma ValidDecomp.exists_inter_of_connected [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p : List V} {D_rest : List (List V)} {a b : V}
    (hval : ValidDecomp G (p :: D_rest) a b) (hconn : G.Connected)
    (h_even : Even (Fintype.card V))
    (ha1 : decompEndCount (p :: D_rest) a = 1)
    (ha_mem : a ∈ p) (hb_mem : b ∈ p) :
    ∃ q ∈ D_rest, ∃ z ∈ q, z ∈ p := by
  obtain ⟨q_0, hq0_mem, ha_not_q0⟩ :=
    hval.exists_not_mem_of_decompEndCount_center_eq_one h_even ha1
  have hq0_rest : q_0 ∈ D_rest := by
    rcases List.mem_cons.mp hq0_mem with rfl | hrest
    · exact absurd ha_mem ha_not_q0
    · exact hrest
  have hq0_ne : q_0 ≠ [] := hval.decomp.ne_nil q_0 hq0_mem
  let u_0 := q_0.head hq0_ne
  by_cases hu0_p : u_0 ∈ p
  · exact ⟨q_0, hq0_rest, u_0, List.head_mem hq0_ne, hu0_p⟩
  · obtain ⟨x, y, hadj_xy, hx_p, hy_not_p⟩ :=
      exists_adj_of_walk_not_mem (hconn a u_0).some ha_mem hu0_p
    have hxy_ne_ab : s(x, y) ≠ s(a, b) := by
      rw [ne_eq, Sym2.eq_iff, not_or]
      exact ⟨fun h ↦ hy_not_p (h.2 ▸ hb_mem), fun h ↦ hy_not_p (h.2 ▸ ha_mem)⟩
    have he_mem : s(x, y) ∈ decompEdges (p :: D_rest) := by
      rw [← Finset.mem_coe, hval.decomp.coe_decompEdges, edgeSet_deleteEdges, Set.mem_sdiff,
        mem_edgeSet, Set.mem_singleton_iff]
      exact ⟨hadj_xy, hxy_ne_ab⟩
    rw [mem_decompEdges_iff] at he_mem
    obtain ⟨q, hq_mem, he_q⟩ := he_mem
    obtain ⟨hx_q, hy_q⟩ := fst_snd_mem_of_mem_pathEdges he_q
    have hq_rest : q ∈ D_rest := by
      rcases List.mem_cons.mp hq_mem with rfl | hrest
      · exact absurd hy_q hy_not_p
      · exact hrest
    exact ⟨q, hq_rest, x, hx_q, hx_p⟩

lemma ValidDecomp.reverse_first [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p : List V} {D_rest : List (List V)} {a b : V}
    (hval : ValidDecomp G (p :: D_rest) a b) :
    ValidDecomp G (p.reverse :: D_rest) a b ∧
    excessEndSum (p.reverse :: D_rest) = excessEndSum (p :: D_rest) := by
  refine ⟨⟨hval.adj, hval.decomp.reverse_first, by simpa using hval.length_eq, ?_, ?_⟩, ?_⟩
  · rw [decompEndCount_reverse_first]; exact hval.pos_a
  · rw [decompEndCount_reverse_first]; exact hval.pos_b
  · unfold excessEndSum
    simp_rw [decompEndCount_reverse_first]

lemma excessEndSum_perm [Fintype V] [DecidableEq V] {D1 D2 : List (List V)} (h : D1.Perm D2) :
    excessEndSum D1 = excessEndSum D2 := by
  unfold excessEndSum
  simp_rw [decompEndCount_perm h]

lemma ValidDecomp.exists_not_samePath_of_prefixTransfer [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D_rest : List (List V)} {p r_y q1 q2 : List V} {y b' : V}
    (hval_y : ValidDecomp G ((y :: r_y) :: D_rest) y b')
    (hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2)
    (hmin_y : ∀ D' a' b'', ValidDecomp G D' a' b'' →
      excessEndSum ((y :: r_y) :: D_rest) ≤ excessEndSum D')
    (hry_last : (y :: r_y).getLast (List.cons_ne_nil y r_y) = b')
    (hry_perm : (y :: r_y).Perm p)
    (hq_mem : (q1 ++ y :: q2) ∈ D_rest)
    (hdisj : q1.Disjoint p) :
    ∃ D' a' b'', ValidDecomp G D' a' b'' ∧
      excessEndSum D' = excessEndSum ((y :: r_y) :: D_rest) ∧
      ∀ q ∈ D', ¬(1 ≤ endCount q a' ∧ 1 ≤ endCount q b'') := by
  obtain ⟨hy1, hb'1⟩ := hval_y.decompEndCount_eq_one_of_minimal_excessEndSum hno hmin_y
  obtain ⟨D1, D2, hD_rest⟩ := List.append_of_mem hq_mem
  let D_rest' := D1 ++ D2
  have hperm_rest : D_rest.Perm ((q1 ++ y :: q2) :: D_rest') := by
    rw [hD_rest]
    exact List.perm_middle
  have hperm : ((y :: r_y) :: D_rest).Perm ((y :: r_y) :: (q1 ++ y :: q2) :: D_rest') :=
    hperm_rest.cons (y :: r_y)
  have hdisj_y : q1.Disjoint (y :: r_y) :=
    fun x hx1 hxy ↦ hdisj hx1 (hry_perm.subset hxy)
  obtain ⟨hval'', hend''⟩ := hval_y.symm.nonabsorbing_prefixTransfer hperm hdisj_y
  have hex'' : excessEndSum ((q1 ++ y :: r_y) :: (y :: q2) :: D_rest') =
      excessEndSum ((y :: r_y) :: D_rest) := by
    unfold excessEndSum
    simp_rw [hend'']
  refine ⟨(q1 ++ y :: r_y) :: (y :: q2) :: D_rest', b', y, hval'', hex'',
    fun q' hq' ⟨hq'b, hq'y⟩ ↦ ?_⟩
  have h1_y : 1 ≤ endCount (y :: q2) y :=
    (endCount_pos_iff (List.cons_ne_nil y q2) y).mpr (Or.inl rfl)
  have h1_b' : 1 ≤ endCount (q1 ++ y :: r_y) b' := by
    have hne : q1 ++ y :: r_y ≠ [] := by simp
    have hlast : (q1 ++ y :: r_y).getLast hne = b' := by
      simp [hry_last]
    exact (endCount_pos_iff hne b').mpr (Or.inr hlast)
  have hsum_y : endCount (q1 ++ y :: r_y) y + endCount (y :: q2) y +
      decompEndCount D_rest' y = 1 := by
    have h := hend'' y
    rw [hy1] at h
    simp only [decompEndCount_cons] at h
    omega
  have hsum_b' : endCount (q1 ++ y :: r_y) b' + endCount (y :: q2) b' +
      decompEndCount D_rest' b' = 1 := by
    have h := hend'' b'
    rw [hb'1] at h
    simp only [decompEndCount_cons] at h
    omega
  simp only [List.mem_cons] at hq'
  rcases hq' with rfl | rfl | hq'_rest
  · omega
  · omega
  · have hle := endCount_le_decompEndCount_of_mem hq'_rest y
    omega

/-- Main `ab_same = 1` Reduction Theorem:
At any `ValidDecomp G D a b` state with minimal `excessEndSum D` (when `G.Connected` and
`Even (Fintype.card V)`), there exists a `ValidDecomp G D' a' b'` state with the exact same
`excessEndSum` where `a'` and `b'` do NOT lie on the same path (`ab_same = 0`). -/
theorem ValidDecomp.exists_not_samePath [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : List (List V)} {a b : V}
    (hval : ValidDecomp G D a b) (hconn : G.Connected) (h_even : Even (Fintype.card V))
    (hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2)
    (hmin : ∀ D' a' b', ValidDecomp G D' a' b' → excessEndSum D ≤ excessEndSum D') :
    ∃ D' a' b', ValidDecomp G D' a' b' ∧
      excessEndSum D' = excessEndSum D ∧
      ∀ q ∈ D', ¬(1 ≤ endCount q a' ∧ 1 ≤ endCount q b') := by
  by_cases hsame : ∃ p ∈ D, 1 ≤ endCount p a ∧ 1 ≤ endCount p b
  · obtain ⟨p_0, hp0_mem, hp0_a, hp0_b⟩ := hsame
    obtain ⟨D1, D2, hD_eq⟩ := List.append_of_mem hp0_mem
    let D_rest := D1 ++ D2
    have hperm0 : D.Perm (p_0 :: D_rest) := by
      rw [hD_eq]
      exact List.perm_middle
    have hval0 : ValidDecomp G (p_0 :: D_rest) a b := hval.perm hperm0
    have hex0 : excessEndSum (p_0 :: D_rest) = excessEndSum D :=
      (excessEndSum_perm hperm0).symm
    have hp0_ne : p_0 ≠ [] := hval.decomp.ne_nil p_0 hp0_mem
    have hab_ne : a ≠ b := G.ne_of_adj hval.adj
    have ha_end := (endCount_pos_iff hp0_ne a).mp hp0_a
    have hb_end := (endCount_pos_iff hp0_ne b).mp hp0_b
    have hp_orient : ∃ p : List V, p.Perm p_0 ∧
        ∃ hp_ne : p ≠ [], p.head hp_ne = a ∧ p.getLast hp_ne = b ∧
        ValidDecomp G (p :: D_rest) a b ∧
        excessEndSum (p :: D_rest) = excessEndSum D := by
      rcases ha_end with hhead_a | hlast_a
      · have hlast_b : p_0.getLast hp0_ne = b := by
          rcases hb_end with hhead_b | hlast_b
          · exact absurd (hhead_a.symm.trans hhead_b) hab_ne
          · exact hlast_b
        exact ⟨p_0, List.Perm.refl _, hp0_ne, hhead_a, hlast_b, hval0, hex0⟩
      · have hhead_b : p_0.head hp0_ne = b := by
          rcases hb_end with hhead_b | hlast_b
          · exact hhead_b
          · exact absurd (hlast_a.symm.trans hlast_b) hab_ne
        obtain ⟨hval_rev, hex_rev⟩ := hval0.reverse_first
        have hrev_ne : p_0.reverse ≠ [] := by simpa using hp0_ne
        exact ⟨p_0.reverse, List.reverse_perm p_0, hrev_ne,
          by rw [List.head_reverse]; exact hlast_a,
          by rw [List.getLast_reverse]; exact hhead_b,
          hval_rev, hex_rev.trans hex0⟩
    obtain ⟨p, _, hp_ne, hp_head, hp_last, hval_p, hex_p⟩ := hp_orient
    have hmin_p : ∀ D' a' b', ValidDecomp G D' a' b' →
        excessEndSum (p :: D_rest) ≤ excessEndSum D' := by
      intro D' a' b' hD'
      rw [hex_p]
      exact hmin D' a' b' hD'
    obtain ⟨ha1, _⟩ := hval_p.decompEndCount_eq_one_of_minimal_excessEndSum hno hmin_p
    have ha_mem : a ∈ p := hp_head ▸ List.head_mem hp_ne
    have hb_mem : b ∈ p := hp_last ▸ List.getLast_mem hp_ne
    obtain ⟨q, hq_rest, z, hz_q, hz_p⟩ :=
      hval_p.exists_inter_of_connected hconn h_even ha1 ha_mem hb_mem
    obtain ⟨q1, y, q2, rfl, hy_p, hdisj⟩ := exists_first_mem_split ⟨z, hz_q, hz_p⟩
    obtain ⟨L_1, L_2, hp_split⟩ := List.append_of_mem hy_p
    cases L_2 with
    | nil =>
      have hy_eq_b : y = b := by
        have h1 : (L_1 ++ [y]).getLast (by simp) = y := by simp
        have h2 : (L_1 ++ [y]).getLast (by simp) = b := by simpa [hp_split] using hp_last
        exact h1.symm.trans h2
      obtain ⟨hval_rev, hex_rev⟩ := hval_p.reverse_first
      have hval_rev_symm : ValidDecomp G (p.reverse :: D_rest) y a :=
        hy_eq_b ▸ hval_rev.symm
      have hrev_ne : p.reverse ≠ [] := by simpa using hp_ne
      have hrev_head : p.reverse.head hrev_ne = y := by
        rw [List.head_reverse, hy_eq_b]
        exact hp_last
      have hrev_last : p.reverse.getLast hrev_ne = a := by
        rw [List.getLast_reverse]
        exact hp_head
      cases hrev_eq : p.reverse with
      | nil => exact absurd hrev_eq hrev_ne
      | cons y' r_y =>
        have hy'_eq : y' = y := by simpa [hrev_eq] using hrev_head
        subst hy'_eq
        have hry_last : (y' :: r_y).getLast (List.cons_ne_nil y' r_y) = a := by
          simpa [hrev_eq] using hrev_last
        have hry_perm : (y' :: r_y).Perm p := hrev_eq ▸ List.reverse_perm p
        have hval_y : ValidDecomp G ((y' :: r_y) :: D_rest) y' a :=
          hrev_eq ▸ hval_rev_symm
        have hex_y : excessEndSum ((y' :: r_y) :: D_rest) = excessEndSum D := by
          rw [← hrev_eq, hex_rev, hex_p]
        have hmin_y : ∀ D' a' b', ValidDecomp G D' a' b' →
            excessEndSum ((y' :: r_y) :: D_rest) ≤ excessEndSum D' := by
          intro D' a' b' hD'
          rw [hex_y]
          exact hmin D' a' b' hD'
        obtain ⟨D', a', b', hD', hex', hnot⟩ :=
          hval_y.exists_not_samePath_of_prefixTransfer hno hmin_y hry_last hry_perm hq_rest hdisj
        exact ⟨D', a', b', hD', hex'.trans hex_y, hnot⟩
    | cons w_2 L_2' =>
      let L_2 := w_2 :: L_2'
      have hL2_ne : L_2 ≠ [] := List.cons_ne_nil w_2 L_2'
      have hb_yL2 : (y :: L_2).getLast (List.cons_ne_nil y L_2) = b := by
        have h1 : (L_1 ++ y :: L_2).getLast (by simp) = (y :: L_2).getLast (List.cons_ne_nil y L_2) := by
          simp
        have h2 : (L_1 ++ y :: L_2).getLast (by simp) = b := by
          simpa [hp_split] using hp_last
        exact h1.symm.trans h2
      have hhead_split : (L_1 ++ y :: L_2).head (by simp) = a := by
        simpa [hp_split] using hp_head
      have hval_split : ValidDecomp G ((L_1 ++ y :: L_2) :: D_rest)
          ((L_1 ++ y :: L_2).head (by simp)) b := by
        simpa [hp_split, hhead_split] using hval_p
      have hmin_split : ∀ D' a' b', ValidDecomp G D' a' b' →
          excessEndSum ((L_1 ++ y :: L_2) :: D_rest) ≤ excessEndSum D' := by
        simpa [hp_split] using hmin_p
      rcases ValidDecomp.rotate_cycle_prefix L_1 hL2_ne hb_yL2 hval_split hno hmin_split with
        ⟨D', a', b', hD', hex', hnot⟩ |
        ⟨r_y, b', _, hry_last, hry_perm, hval_y, hex_y⟩
      · rw [← hp_split] at hex'
        exact ⟨D', a', b', hD', hex'.trans hex_p, hnot⟩
      · rw [← hp_split] at hex_y
        have hex_y_D : excessEndSum ((y :: r_y) :: D_rest) = excessEndSum D :=
          hex_y.trans hex_p
        have hmin_y : ∀ D' a' b'', ValidDecomp G D' a' b'' →
            excessEndSum ((y :: r_y) :: D_rest) ≤ excessEndSum D' := by
          intro D' a' b'' hD'
          rw [hex_y_D]
          exact hmin D' a' b'' hD'
        have hry_perm_p : (y :: r_y).Perm p := hp_split ▸ hry_perm
        obtain ⟨D', a', b'', hD', hex', hnot⟩ :=
          hval_y.exists_not_samePath_of_prefixTransfer hno hmin_y hry_last hry_perm_p hq_rest hdisj
        exact ⟨D', a', b'', hD', hex'.trans hex_y_D, hnot⟩
  · push Not at hsame
    exact ⟨D, a, b, hval, rfl, fun q hq ⟨hqa, hqb⟩ ↦ Nat.not_le.mpr (hsame q hq hqa) hqb⟩

/- ### Section 7: Elimination of `ab_same = 0` and Main Theorem -/

/-- No minimal-`excessEndSum` reconfiguration state with `ab_same = 0` can exist when `G` is a
connected graph of even order with no decomposition of length `Fintype.card V / 2`. -/
theorem ValidDecomp.false_of_no_decomp [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : List (List V)} {a b : V}
    (hval : ValidDecomp G D a b) (hconn : G.Connected) (h_even : Even (Fintype.card V))
    (hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2)
    (hmin : ∀ D' a' b', ValidDecomp G D' a' b' → excessEndSum D ≤ excessEndSum D')
    (hnot_same : ∀ q ∈ D, ¬(1 ≤ endCount q a ∧ 1 ≤ endCount q b)) : False := by
  sorry

lemma IsPathListDecomp.cons_singleton [DecidableEq V] {G : SimpleGraph V}
    {D : List (List V)} (hD : IsPathListDecomp G D) (u : V) :
    IsPathListDecomp G ([u] :: D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact List.cons_ne_nil u []
    · exact hD.ne_nil p hp'
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact List.nodup_singleton u
    · exact hD.nodup p hp'
  · rw [List.pairwise_cons]
    refine ⟨fun q _ ↦ by simp, hD.pairwise_disjoint⟩
  · simpa [decompEdges_cons] using hD.coe_decompEdges

/-- Absorbing a cycle edge `s(u, v)` between two positive even-degree vertices `u, v` in a
connected graph `G` of even order. -/
theorem absorb_cycle_edge_of_connected [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D0 : List (List V)} {u v : V}
    (hconn : G.Connected) (h_even : Even (Fintype.card V))
    (hu : u ∈ posEvenDegFinset G) (hv : v ∈ posEvenDegFinset G) (huv : G.Adj u v)
    (hD0 : IsPathListDecomp (G.deleteEdges {s(u, v)}) D0)
    (hlen0 : D0.length ≤ Fintype.card V / 2) :
    ∃ D : List (List V), IsPathListDecomp G D ∧ D.length ≤ Fintype.card V / 2 := by
  rcases Nat.lt_or_eq_of_le hlen0 with hlt | heq
  · have hD1 : IsPathListDecomp (G.deleteEdges {s(u, v)}) ([u] :: D0) := hD0.cons_singleton u
    obtain ⟨D, hD, hlen⟩ := absorb_missing_edge_of_singleton hD1 huv List.mem_cons_self
    simp only [List.length_cons] at hlen
    exact ⟨D, hD, by omega⟩
  · by_contra hno_le
    have hno : ∀ D' : List (List V), IsPathListDecomp G D' → D'.length ≠ Fintype.card V / 2 := by
      intro D' hD' hlen'
      exact hno_le ⟨D', hD', hlen'.le⟩
    have hu_prop : 0 < G.degree u ∧ Even (G.degree u) := by
      simpa [posEvenDegFinset] using hu
    have hv_prop : 0 < G.degree v ∧ Even (G.degree v) := by
      simpa [posEvenDegFinset] using hv
    have hu_odd' : Odd ((G.deleteEdges {s(u, v)}).degree u) := by
      rw [degree_deleteEdges_singleton_left huv]
      rcases hu_prop.2 with ⟨k, hk⟩
      have hpos := hu_prop.1
      exact ⟨k - 1, by omega⟩
    have hv_odd' : Odd ((G.deleteEdges {s(u, v)}).degree v) := by
      rw [degree_deleteEdges_singleton_right huv]
      rcases hv_prop.2 with ⟨k, hk⟩
      have hpos := hv_prop.1
      exact ⟨k - 1, by omega⟩
    have hval0 : ValidDecomp G D0 u v :=
      ⟨huv, hD0, heq, pos_decompEndCount_of_odd_degree hD0 hu_odd',
        pos_decompEndCount_of_odd_degree hD0 hv_odd'⟩
    classical
    let P : ℕ → Prop := fun k ↦ ∃ D a b, ValidDecomp G D a b ∧ excessEndSum D = k
    have hP0 : ∃ k, P k := ⟨excessEndSum D0, D0, u, v, hval0, rfl⟩
    obtain ⟨D, a, b, hval, hex_eq⟩ := Nat.find_spec hP0
    have hmin : ∀ D' a' b', ValidDecomp G D' a' b' → excessEndSum D ≤ excessEndSum D' := by
      intro D' a' b' hval'
      rw [hex_eq]
      exact Nat.find_min' hP0 ⟨D', a', b', hval', rfl⟩
    obtain ⟨D', a', b', hval', hex', hnot_same⟩ :=
      hval.exists_not_samePath hconn h_even hno hmin
    have hmin' : ∀ D'' a'' b'', ValidDecomp G D'' a'' b'' → excessEndSum D' ≤ excessEndSum D'' := by
      intro D'' a'' b'' hval''
      rw [hex']
      exact hmin D'' a'' b'' hval''
    exact hval'.false_of_no_decomp hconn h_even hno hmin' hnot_same

/-- Every connected graph `G` on an even number of vertices can be decomposed into at most
`Fintype.card V / 2` paths. -/
theorem exists_decomp_of_connected_even_card [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (h_even : Even (Fintype.card V)) :
    ∃ D : List (List V), IsPathListDecomp G D ∧ D.length ≤ Fintype.card V / 2 := by
  classical
  have hmain : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m → H.Connected →
      ∃ D : List (List V), IsPathListDecomp H D ∧ D.length ≤ Fintype.card V / 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro H _ hm hconnH
      by_cases hforest : IsForestSet H (posEvenDegFinset H)
      · exact exists_decomp_of_isForestSet_posEven H hforest
      · obtain ⟨u, hu, v, hv, huv, hreach⟩ := exists_cycle_edge_of_not_isForestSet hforest
        let H' := H.deleteEdges {s(u, v)}
        have hconnH' : H'.Connected := connected_deleteEdges_of_reachable hconnH hreach
        obtain ⟨hcard_H', hm_pos⟩ := card_edgeFinset_deleteEdges_singleton huv
        have hlt : H'.edgeFinset.card < m := by
          change (H.deleteEdges {s(u, v)}).edgeFinset.card < m
          omega
        obtain ⟨D0, hD0, hlen0⟩ := ih H'.edgeFinset.card hlt H' rfl hconnH'
        exact absorb_cycle_edge_of_connected hconnH h_even hu hv huv hD0 hlen0
  exact hmain G.edgeFinset.card G rfl hconn

end Erdos583
