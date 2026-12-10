import Submission.PosaRot

/-! # The frontier of a rotation class

A vertex outside both the endpoint set and its two immediate path-neighbor images
remains untouched by rotations.
-/

namespace Erdos184Prep.Posa

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

def preceding (P : List V) (v : V) : V := P[P.idxOf v - 1]?.getD v

def succeeding (P : List V) (v : V) : V := P[P.idxOf v + 1]?.getD v

noncomputable def block (G : SimpleGraph V) (P : List V) : Finset V :=
  ends G P ∪ (ends G P).image (preceding P) ∪ (ends G P).image (succeeding P)

variable {G : SimpleGraph V} {P Q : List V}

lemma ends_subset_block : ends G P ⊆ block G P := by
  intro x hx
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)

lemma card_block : (block G P).card ≤ 3 * (ends G P).card := by
  unfold block
  calc
    _ ≤ ((ends G P) ∪ _).card + _ := Finset.card_union_le _ _
    _ ≤ ((ends G P).card + ((ends G P).image (preceding P)).card) +
        ((ends G P).image (succeeding P)).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ ((ends G P).card + (ends G P).card) + (ends G P).card :=
      Nat.add_le_add (Nat.add_le_add_left Finset.card_image_le _) Finset.card_image_le
    _ = _ := by omega

private lemma consecutive_maps {a b : V} {l t : List V}
    (hn : (l ++ a :: b :: t).Nodup) :
    preceding (l ++ a :: b :: t) b = a ∧ succeeding (l ++ a :: b :: t) a = b := by
  have ha : a ∉ l := fun h => (List.nodup_append.mp hn).2.2 _ h a (by simp) rfl
  have hb : b ∉ l := fun h => (List.nodup_append.mp hn).2.2 _ h b (by simp) rfl
  have hab : a ≠ b := fun he => (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1 (by simp [he])
  simp [preceding, succeeding, List.idxOf_append_of_notMem ha, List.idxOf_append_of_notMem hb,
    List.idxOf_cons_ne _ hab]

private def Safe (E : Finset V) (q a b : V) : Prop :=
  (a = q → b ∉ E) ∧ (b = q → a ∉ E)

private lemma safe_symm {E : Finset V} {q a b : V} : Safe E q a b → Safe E q b a := And.symm

private lemma original_safe (hn : P.Nodup) {q : V} (hq : q ∉ block G P) :
    P.IsChain (Safe (ends G P) q) := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  rintro a b l t hP
  have h := consecutive_maps (hP ▸ hn)
  rw [← hP] at h
  constructor
  · rintro rfl hb
    apply hq
    unfold block
    apply Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    rw [← h.1]
    exact Finset.mem_image_of_mem _ hb
  · rintro rfl ha
    apply hq
    unfold block
    apply Finset.mem_union_right _
    rw [← h.2]
    exact Finset.mem_image_of_mem _ ha

private lemma reachable_safe (hn : P.Nodup) {q : V} (hq : q ∉ block G P)
    (h : Reach G P Q) : Q.IsChain (Safe (ends G P) q) := by
  induction h with
  | base => exact original_safe hn hq
  | @rot s v t h hs ha ih =>
    have hx := h.rot_end_mem hs ha
    have hvq : v ≠ q := fun heq => (ih.rel_getLast_head_of_append hs (by simp)).2 heq hx
    apply isChain_rot safe_symm ih hs
    exact ⟨fun heq => False.elim (hq (heq ▸ ends_subset_block (h.head_mem_of_append hs))),
      fun heq => False.elim (hvq heq)⟩

lemma exists_longest (G : SimpleGraph V) [Nonempty V] :
    ∃ P : List V, P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj ∧
    ∀ (Q : List V), Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P.length := by
  classical
  let ok := fun k => ∃ l : List V, l.length = k ∧ l.Nodup ∧ l.IsChain G.Adj
  have hx : ok 1 := ⟨[Classical.arbitrary V], rfl, by simp, .singleton _⟩
  have hle : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨P, hp, hn, hc⟩ := Nat.findGreatest_spec (P := ok) hle hx
  refine ⟨P, ?_, hn, hc, fun Q hQ hcQ => hp ▸ Nat.le_findGreatest hQ.length_le_card ⟨Q,rfl,hQ,hcQ⟩⟩
  have := Nat.le_findGreatest hle hx
  rintro rfl
  simp at hp
  omega

lemma adj_mem_block_of_longest (hn : P.Nodup) (hc : P.IsChain G.Adj)
    (hl : ∀ (Q : List V), Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P.length)
    {x : V} (hx : x ∈ ends G P) {q : V} (ha : G.Adj x q) : q ∈ block G P := by
  classical
  by_contra hq
  obtain ⟨l, h⟩ := mem_ends.mp hx
  have hn' := h.perm.nodup_iff.mpr hn
  have hc' := h.chain hc
  have hmem : q ∈ x :: l := by
    by_contra hnot
    have hh := hl _ (List.nodup_cons.mpr ⟨hnot,hn'⟩) (.cons_cons ha.symm hc')
    have he := h.perm.length_eq
    simp only [List.length_cons] at hh he
    omega
  have hmem' := (List.mem_cons.mp hmem).resolve_left ha.ne.symm
  obtain ⟨s,t, rfl⟩ := List.mem_iff_append.mp hmem'
  change Reach G P ((x :: s) ++ q :: t) at h
  have hsafe := reachable_safe hn hq h
  have hrot := h.rot_end_mem (List.cons_ne_nil x s) ha
  exact (hsafe.rel_getLast_head_of_append (List.cons_ne_nil x s) (List.cons_ne_nil q t)).2 rfl hrot

end Erdos184Prep.Posa
