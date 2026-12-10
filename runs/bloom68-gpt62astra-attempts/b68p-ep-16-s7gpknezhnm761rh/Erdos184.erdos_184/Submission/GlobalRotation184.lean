import Submission.Basic184

/-! The weighted endpoint-rotation alternative. Paths are listed with the rotating
endpoint first. Only the light prefix is rotated; the rest stays attached. -/
namespace EG184
namespace Global
variable {V : Type*}

private abbrev Adj (E : Finset (Sym2 V)) (x y : V) := s(x,y) ∈ E

private theorem adj_symm {E : Finset (Sym2 V)} {x y : V} (h : Adj E x y) : Adj E y x := by
  simpa only [Adj, Sym2.eq_swap] using h

open Classical in
private structure Good (E : Finset (Sym2 V)) (U : Finset V) (l : List V) : Prop where
  nd : l.Nodup
  chain : l.IsChain (Adj E)
  sub : l.toFinset ⊆ U

private theorem longest {E : Finset (Sym2 V)} {U : Finset V} (hu : U.Nonempty) :
    ∃ l : List V, Good E U l ∧ l ≠ [] ∧ ∀ q, Good E U q → q.length ≤ l.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ l : List V, Good E U l ∧ l.length = n
  obtain ⟨v, hv⟩ := hu
  have h1 : P 1 := ⟨[v], ⟨by simp, .singleton _, by simpa⟩, rfl⟩
  have hc : 1 ≤ U.card := Finset.card_pos.mpr ⟨v, hv⟩
  obtain ⟨l, hl, he⟩ := Nat.findGreatest_spec hc h1
  have hpos := Nat.le_findGreatest hc h1
  refine ⟨l, hl, fun hn => ?_, fun q hq => ?_⟩
  · subst l; simp only [List.length_nil] at he; omega
  · rw [he]; apply Nat.le_findGreatest _ (show P q.length from ⟨q, hq, rfl⟩)
    simpa [List.toFinset_card_of_nodup hq.nd] using Finset.card_le_card hq.sub

open Classical in
/-- Cut just after reaching weight 2, or at the end. -/
private theorem cut (w : V → ℝ) (hw : ∀ v, w v ≤ 1) (l : List V) :
    ∃ p b : List V, l = p ++ b ∧ (∑ x ∈ p.toFinset, w x) ≤ 3 ∧
      (b ≠ [] → 2 ≤ ∑ x ∈ p.toFinset, w x) := by
  classical
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | append_singleton l v ih =>
    obtain ⟨p, b, rfl, hle, hb⟩ := ih
    by_cases h : 2 ≤ ∑ x ∈ p.toFinset, w x
    · exact ⟨p, b ++ [v], List.append_assoc .., hle, fun _ => h⟩
    · have : b = [] := by_contra fun hn => h (hb hn)
      subst b
      refine ⟨p ++ [v], [], by simp, ?_, by simp⟩
      by_cases hv : v ∈ p.toFinset
      · simpa [Finset.insert_eq_of_mem hv] using hle
      · simpa [Finset.sum_insert, hv] using (show w v + (∑ x ∈ p.toFinset, w x) ≤ 3 by
          linarith [hw v])

private theorem edges_sub_of_chain {E : Finset (Sym2 V)} {l : List V} (h : l.IsChain (Adj E)) :
    edgeListSet l ⊆ E := by
  classical
  induction l using List.twoStepInduction with
  | nil => simp [edgeListSet, lineEdges]
  | singleton => simp [edgeListSet, lineEdges]
  | cons_cons a b t _ ih =>
    simpa [edgeListSet, lineEdges] using Finset.insert_subset h.rel (ih b h.tail)

private theorem touches (l : List V) (z : V) :
    ∀ x ∈ l, ∃ y, s(x,y) ∈ edgeListSet (l ++ [z]) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp [edgeListSet, lineEdges]
    | cons b t =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, by simp [edgeListSet, lineEdges]⟩
      · obtain ⟨y, hy⟩ := ih _ hx
        exact ⟨y, by simpa [edgeListSet, lineEdges] using Or.inr (a := s(x,y) = s(a,b)) hy⟩

/-- Reverse the portion strictly before a pivot, replacing its last edge
by the chord from the old endpoint. -/
private inductive Spin (E : Finset (Sym2 V)) (p : List V) : List V → Prop
  | base : Spin E p p
  | turn {a : List V} {y : V} {b : List V} (prev : Spin E p (a ++ y :: b))
      (ha : a ≠ []) (chord : Adj E (a.head ha) y) : Spin E p (a.reverse ++ y :: b)

private theorem turn_chain {R : V → V → Prop} (hs : ∀ {x y}, R x y → R y x) {a b : List V} {y : V}
    (ha : a ≠ []) (h : (a ++ y :: b).IsChain R) (hy : R (a.head ha) y) :
    (a.reverse ++ y :: b).IsChain R := by
  refine List.IsChain.append ?_ h.right_of_append ?_
  · exact List.isChain_reverse.mpr (h.left_of_append.imp fun _ _ r => hs r)
  · simpa [List.head?_eq_some_head ha] using hy

private theorem Spin.perm {E : Finset (Sym2 V)} {p q : List V} (hq : Spin E p q) : q.Perm p := by
  induction hq with
  | base => rfl
  | turn _ _ _ ih => exact (List.reverse_perm _ |>.append_right _).trans ih

private theorem Spin.good {E : Finset (Sym2 V)} {U : Finset V} {p q : List V} (hq : Spin E p q)
    {t : List V} (hp : Good E U (p ++ t)) : Good E U (q ++ t) := by
  classical
  have perm := hq.perm.append_right t
  refine ⟨perm.nodup_iff.mpr hp.nd, ?_, ?_⟩
  · clear perm
    induction hq with
    | base => exact hp.chain
    | turn _ ha ch ih =>
      simp only [List.append_assoc, List.cons_append] at ih ⊢
      exact turn_chain (R := Adj E) adj_symm ha ih ch
  · rw [List.toFinset_eq_of_perm _ _ perm]; exact hp.sub

/-- Every unrotated path edge can be located by one of two maps per endpoint. -/
private theorem path_maps {p : List V} (hp : p.Nodup) :
    ∃ f g : V → V, p.IsChain (fun x y => f x = y ∧ g y = x) := by
  classical
  refine ⟨fun x => p[p.idxOf x + 1]?.getD x, fun y => p[p.idxOf y - 1]?.getD y,
    List.isChain_iff_getElem.mpr ?_⟩
  intro i hi
  simp [hp.idxOf_getElem, hi, show i < p.length by omega]

open Classical in
/-- Pósa's invariant in chain form: a path edge is original, or both ends
are in the original closed path-neighborhood of the reachable heads. -/
private theorem posa {E : Finset (Sym2 V)} {p : List V} (hp : p.Nodup) (hne : p ≠ []) :
    ∃ S T : Finset V, S.Nonempty ∧ S ⊆ p.toFinset ∧ S ⊆ T ∧ T.card ≤ 3 * S.card ∧
      (∀ x ∈ S, ∃ l, Spin E p (x :: l)) ∧
      ∀ {x : V} {q : List V}, Spin E p (x :: q) → ∀ y ∈ q, Adj E x y → y ∈ T := by
  classical
  let S := p.toFinset.filter fun x => ∃ l, Spin E p (x :: l)
  have head_mem {q : List V} (hq : Spin E p q) (hn : q ≠ []) : q.head hn ∈ S := by
    cases q with
    | nil => contradiction
    | cons v l => exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hq.perm.mem_iff.mp (by simp)), l, hq⟩
  obtain ⟨f, g, hfg⟩ := path_maps hp
  let T := (S ∪ S.image f) ∪ S.image g
  have hST : S ⊆ T := fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  let R := fun x y => ((f x = y ∧ g y = x) ∨ (f y = x ∧ g x = y)) ∨ (x ∈ T ∧ y ∈ T)
  have sym : ∀ {x y}, R x y → R y x := by
    intro x y h; dsimp [R] at *; tauto
  have near {x y : V} (hx : x ∈ S) (hr : R x y) : y ∈ T := by
    rcases hr with (⟨rfl, _⟩ | ⟨_, rfl⟩) | ⟨_, h⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
    · exact h
  have turn_end {a b : List V} {y : V} (h : Spin E p (a ++ y :: b)) (ha : a ≠ [])
      (ch : Adj E (a.head ha) y) : a.getLast ha ∈ S := by
    simpa [List.head_append_of_ne_nil, ha] using head_mem (h.turn ha ch) (by simp)
  have inv {q : List V} (h : Spin E p q) : q.IsChain R := by
    induction h with
    | base => exact hfg.imp fun _ _ r => Or.inl (Or.inl r)
    | turn prev ha ch ih =>
      apply turn_chain sym ha ih
      apply Or.inr
      exact ⟨hST (by simpa [List.head_append_of_ne_nil, ha] using head_mem prev (by simp)),
        near (turn_end prev ha ch) (ih.rel_getLast_head_of_append ha (by simp))⟩
  refine ⟨S, T, ⟨_, head_mem .base hne⟩, Finset.filter_subset .., hST, ?_,
    fun _ hx => (Finset.mem_filter.mp hx).2, ?_⟩
  · have h₁ := Finset.card_union_le (S ∪ S.image f) (S.image g)
    have h₂ := Finset.card_union_le S (S.image f)
    dsimp [T]; have := Finset.card_image_le (s := S) (f := f)
    have := Finset.card_image_le (s := S) (f := g); omega
  · intro x q h y hy ch
    obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hy
    have h' : Spin E p ((x :: a) ++ y :: b) := h
    exact near (turn_end h' (by simp) ch) ((inv h').rel_getLast_head_of_append (by simp) (by simp))

/-- Either a payable simple cycle, or a light, closed-side patch of controlled order. -/
theorem rotation_alternative {U : Finset V} {E : Finset (Sym2 V)} (hu : U.Nonempty) (onE : On E U)
    (w : V → ℝ) (hw₀ : ∀ v, 0 ≤ w v) (hw₁ : ∀ v, w v ≤ 1) :
    (∃ (B : Finset (Sym2 V)) (A : Finset V), B ⊆ E ∧ CycleSet B ∧ A ⊆ U ∧
      1 ≤ (∑ x ∈ A, w x) ∧ ∀ x ∈ A, ∃ y, s(x,y) ∈ B) ∨
    ∃ S W : Finset V, S.Nonempty ∧ S ⊆ W ∧ W ⊆ U ∧ W.card ≤ 3 * S.card ∧
      (∑ x ∈ S, w x) ≤ 3 ∧ ∀ x ∈ S, ∀ y, s(x,y) ∈ E → y ∈ W := by
  classical
  by_cases light : ∀ (x : V) (t : List V), (x :: t).Nodup → 2 ≤ t.length →
      (x :: (t ++ [x])).IsChain (Adj E) → (∑ v ∈ (x :: t).toFinset, w v) < 1
  · right
    obtain ⟨l, hl, hne, hmax⟩ := longest (E := E) hu
    obtain ⟨p, b, rfl, hwt, hb⟩ := cut w hw₁ l
    have hpne : p ≠ [] := by
      rintro rfl; simp only [List.nil_append] at hne
      have := hb hne; norm_num at this
    obtain ⟨S, T, hs, hSp, hST, hcard, reach, hnear⟩ := posa (E := E) (List.nodup_append.mp hl.nd).1 hpne
    have hpU : p.toFinset ⊆ U := fun x hx => hl.sub (by simp_all)
    refine ⟨S, T ∩ U, hs, Finset.subset_inter hST (hSp.trans hpU), Finset.inter_subset_right,
      (Finset.card_le_card Finset.inter_subset_left).trans hcard, ?_, ?_⟩
    · exact (Finset.sum_le_sum_of_subset_of_nonneg hSp (fun x _ _ => hw₀ x)).trans hwt
    · intro x hx y hxy
      refine Finset.mem_inter.mpr ⟨?_, (onE _ _ hxy).2.1⟩
      obtain ⟨q, hq⟩ := reach x hx
      have hgood := hq.good hl
      have hEq := List.toFinset_eq_of_perm _ _ hq.perm
      have hlen := hq.perm.length_eq
      have hmem : y ∈ (x :: q) ++ b := by
        by_contra hn
        have hg : Good E U (y :: ((x :: q) ++ b)) :=
          ⟨List.nodup_cons.mpr ⟨hn, hgood.nd⟩, hgood.chain.cons_cons (adj_symm hxy),
            by simpa using Finset.insert_subset (onE _ _ hxy).2.1 hgood.sub⟩
        have := hmax _ hg
        simp only [List.length_cons, List.length_append] at this hlen
        omega
      rcases List.mem_append.mp hmem with hy | hy
      · exact hnear hq _ ((List.mem_cons.mp hy).resolve_left (onE _ _ hxy).2.2.symm) hxy
      · -- A pivot beyond the rotating portion closes a cycle enclosing weight ≥ 2.
        have hbig := hb (List.ne_nil_of_mem hy)
        rw [← hEq] at hbig
        have hqne : q ≠ [] := by
          rintro rfl; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.sum_singleton] at hbig; linarith [hw₁ x]
        obtain ⟨a, c, rfl⟩ := List.mem_iff_append.mp hy
        let t := q ++ (a ++ [y])
        have heq : (x :: q) ++ (a ++ y :: c) = (x :: t) ++ c := by simp [t]
        rw [heq] at hgood
        have hc := hgood.chain.left_of_append
        have hclose : (x :: (t ++ [x])).IsChain (Adj E) := by
          apply hc.append (.singleton _) _
          have he : x :: t = ((x :: q) ++ a) ++ [y] := by simp [t]
          rw [he]
          simpa only [List.getLast?_concat, List.head?_cons, Option.mem_some_iff,
            forall_eq, forall_eq'] using adj_symm hxy
        have ht : 2 ≤ t.length := by simp [t]; have := List.length_pos_iff.mpr hqne; omega
        have hlt := light x t (List.nodup_append.mp hgood.nd).1 ht hclose
        have hsub : (x :: q).toFinset ⊆ (x :: t).toFinset := by
          intro v hv; simp [t] at hv ⊢; tauto
        have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw₀ v)
        linarith
  · push Not at light
    obtain ⟨x, t, hnd, hlen, hc, hwt⟩ := light
    let B := edgeListSet ((x :: t) ++ [x])
    have hB : B ⊆ E := edges_sub_of_chain hc
    have htouch : ∀ v ∈ (x :: t).toFinset, ∃ y, s(v,y) ∈ B := fun v hv =>
      touches _ _ v (List.mem_toFinset.mp hv)
    left
    refine ⟨B, (x :: t).toFinset, hB, ⟨x, t, hnd, hlen, rfl⟩, ?_, hwt, htouch⟩
    intro v hv; obtain ⟨y, hy⟩ := htouch v hv; exact (onE _ _ (hB hy)).1

end Global
end EG184
