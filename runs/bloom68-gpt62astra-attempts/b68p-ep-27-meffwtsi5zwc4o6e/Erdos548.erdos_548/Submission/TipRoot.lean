import Submission.TipRootData

namespace Erdos548.Tip
open SimpleGraph Finset

/-- The next step on the path to the root is the unique neighbor of smaller distance. -/
private theorem distance_parent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∃ par : V → V,
      (∀ c, c ≠ r → T.Adj (par c) c ∧ T.dist r (par c) < T.dist r c) ∧
      (∀ {v c}, T.Adj v c → T.dist r v < T.dist r c → par c = v) := by
  choose p hp using fun c => hT.connected.exists_walk_length_eq_dist c r
  refine ⟨fun c => (p c).snd, ?_, ?_⟩
  · intro c hc
    have hn := Walk.not_nil_of_ne (p := p c) hc
    refine ⟨(Walk.adj_snd hn).symm, ?_⟩
    calc
      T.dist r (p c).snd = T.dist (p c).snd r := dist_comm
      _ ≤ (p c).tail.length := dist_le _
      _ < (p c).length := Nat.lt_of_succ_le (Walk.length_tail_add_one hn).le
      _ = T.dist r c := (hp c).trans dist_comm
  · intro v c ha hlt
    -- Prepending the edge from c to v gives another shortest walk from c to r.
    have hle : (Walk.cons ha.symm (p v)).length ≤ T.dist c r := by
      rw [Walk.length_cons, hp, dist_comm (u := v) (v := r), dist_comm (u := c) (v := r)]
      exact hlt
    have he := (hT.existsUnique_path c r).unique ((p c).isPath_of_length_eq_dist (hp c))
      ((Walk.cons ha.symm (p v)).isPath_of_length_eq_dist (hle.antisymm (dist_le _)))
    exact (congrArg Walk.snd he).trans (Walk.snd_cons ..)

/-- Scanning the list transfers its head to `known`. A strictly earlier parent
cannot still be in the unscanned list when its child reaches the head. -/
private theorem ready_of_pairwise {V : Type*} (d : V → ℕ) (par : V → V)
    (l : List V) (known : Set V) (hs : l.Pairwise (fun x y => d x ≤ d y))
    (hcover : ∀ x, x ∈ known ∨ x ∈ l) (hlt : ∀ x ∈ l, d (par x) < d x) :
    CyclicTips.Ready known (l.map (fun c => (par c, c))) := by
  induction l generalizing known with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp hs
    refine ⟨(hcover _).resolve_right ?_, ih _ hs ?_ (fun x hx => hlt x (List.mem_cons_of_mem _ hx))⟩
    · intro h
      have hl := hlt a List.mem_cons_self
      rcases List.mem_cons.mp h with he | hm
      · exact hl.ne (congrArg d he)
      · exact hl.not_ge (ha _ hm)
    · intro x
      simpa only [Set.mem_insert_iff, List.mem_cons, or_assoc, or_left_comm, or_comm] using hcover x

theorem exists_rooting {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) (r : V) :
    Nonempty (Rooting T r) := by
  obtain ⟨par, hpar, huniq⟩ := distance_parent hT r
  let d := T.dist r
  let cmp (x y : V) := decide (d x ≤ d y)
  let l := (univ.erase r).toList.mergeSort cmp
  have hs : l.Pairwise (fun x y => d x ≤ d y) := by
    simpa [l, cmp] using List.pairwise_mergeSort (le := cmp)
      (fun x y z => by simpa [cmp] using (le_trans : d x ≤ d y → d y ≤ d z → d x ≤ d z))
      (fun x y => by simpa [cmp] using le_total (d x) (d y)) (univ.erase r).toList
  have hmem (x : V) : x ∈ l ↔ x ≠ r := by simp [l]
  refine ⟨⟨par, l, List.mergeSort_perm .., fun c hc => (hpar c hc).1,
    ready_of_pairwise d par l {r} hs ?_ (fun x hx => (hpar x ((hmem x).mp hx)).2), ?_⟩⟩
  · intro x
    simpa only [Set.mem_singleton_iff, hmem] using eq_or_ne x r
  · intro v
    let children (v : V) := (univ.erase r).filter (fun c => par c = v)
    have hchild (v c : V) : c ∈ children v ↔ T.Adj v c ∧ d v < d c := by
      simp only [children, mem_filter, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨hc, rfl⟩
        exact hpar c hc
      · rintro ⟨ha, hl⟩
        refine ⟨?_, huniq ha hl⟩
        rintro rfl
        simp [d] at hl
    change (children v).card = _
    by_cases hv : v = r
    · subst v
      have heq : children r = T.neighborFinset r := by
        ext c
        rw [hchild, mem_neighborFinset]
        exact ⟨And.left, fun ha => ⟨ha, by simpa [d] using hT.connected.pos_dist_of_ne ha.ne⟩⟩
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
      have hr := hT.connected.preconnected.degree_pos_of_nontrivial r
      simp [heq, Nat.sub_add_cancel hr]
    · have heq : children v = (T.neighborFinset v).erase (par v) := by
        ext c
        rw [hchild, mem_erase, mem_neighborFinset]
        constructor
        · rintro ⟨ha, hl⟩
          exact ⟨fun he => (he ▸ hl).asymm (hpar v hv).2, ha⟩
        · rintro ⟨hne, ha⟩
          exact ⟨ha, (hT.dist_ne_of_adj r ha).lt_or_gt.resolve_right
            (fun hl => hne (huniq ha.symm hl).symm)⟩
      have hp := (T.mem_neighborFinset v _).mpr (hpar v hv).1.symm
      simp only [heq, card_erase_of_mem hp, card_neighborFinset_eq_degree, if_neg hv, Nat.add_zero]

end Erdos548.Tip
