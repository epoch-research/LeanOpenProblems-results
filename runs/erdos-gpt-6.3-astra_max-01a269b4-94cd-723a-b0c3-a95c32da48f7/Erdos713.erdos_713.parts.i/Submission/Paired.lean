import Submission.Trace

/-! Two strokes with independent starts over their shared labels can recover a
label occurring just once between known endpoints. -/
namespace EP713.Stroke
open Finset
open scoped Classical
variable {V : Type} {F : Canvas V} {s t : Stroke V} {i j : ℕ} {a : Ink}

private lemma Good.labels_le (h : s.Good F) (K : Finset Ink) :
    F.d (K.image s.label) ≤ (K.card : ℝ) * 2 :=
  F.D.image_le K s.label (fun b _ => (h.trace.color b).le)

lemma Good.rest_le (h : s.Good F) (a : Ink) : F.d (s.rest a) ≤ 10 := by
  have hc := h.labels_le (univ.erase a)
  rw [card_erase_of_mem (mem_univ a),card_univ,show Fintype.card Ink = 6 by decide] at hc
  norm_num at hc
  exact hc

lemma restore (s : Stroke V) (a : Ink) : insert (s.label a) (s.rest a) = s.colors := by
  unfold rest colors
  rw [← image_insert,insert_erase (mem_univ a)]

-- With all the labels available, each pair of positions determines the two starts.
private lemma Paired.rank_at (h : Paired F s t) (hi : i ≤ 12) :
    F.d ({s.p i,t.p i} ∪ s.colors) = 14 := by
  have hc : Knows F.d ({s.p i,t.p i} ∪ s.colors) s.colors := Knows.sub subset_union_right
  have hc' : Knows F.d ({s.p i,t.p i} ∪ s.colors) t.colors := by
    unfold colors
    rw [h.same]
    exact hc
  have hs := h.left.trace.walk hi (Nat.zero_le 12) (Knows.mem (by simp)) hc
  have ht := h.right.trace.walk hi (Nat.zero_le 12) (Knows.mem (by simp)) hc'
  refine le_antisymm ?_ (h.full.ge.trans (((hs.pair F.D ht).union F.D hc).le F.D))
  dcalc [F.D.add1 (t.p i) (insert (s.p i) s.colors),h.left.gen hi,h.right.unit hi]

private lemma Paired.step_bound (h : Paired F s t) (hi : i ≤ 12) (a : Ink) :
    4 ≤ F.d {s.p i,t.p i,s.label a} := by
  have h14 := h.rank_at hi
  rw [← s.restore a] at h14
  dcalc [h14,h.left.rest_le a,F.D.sub {s.p i,t.p i,s.label a} (s.rest a)]

lemma Paired.recover (h : Paired F s t) (hj : j ≤ 12) (hu : UniqueIn i j a) :
    Knows F.d ({s.p i,t.p i,s.p j,t.p j} ∪ s.rest a) {s.label a} := by
  obtain ⟨n,hin,hnj,rfl,hu⟩ := hu
  have hn := lt_of_lt_of_le hnj hj
  let A : Finset V := {s.p i,t.p i,s.p j,t.p j} ∪ s.rest (hue n)
  -- Walk in from both ends, stopping just before the missing step on either side.
  have ends {u : Stroke V} (tr : u.Trace F) (hl : u.label = s.label)
      (hi : u.p i ∈ A) (hj' : u.p j ∈ A) :
      Knows F.d A {u.p n} ∧ Knows F.d A {u.p (n+1)} := by
    have hc (m : ℕ) (him : i ≤ m) (hmj : m < j) (hmn : m ≠ n) :
        Knows F.d A {u.label (hue m)} := by
      rw [hl]
      refine Knows.mem (mem_union_right _ (mem_image.mpr ⟨hue m,?_,rfl⟩))
      exact mem_erase.mpr ⟨fun e => hmn (hu m him hmj e),mem_univ _⟩
    refine ⟨tr.up hin hn.le (Knows.mem hi) ?_,tr.down hnj hj (Knows.mem hj') ?_⟩
    · exact fun m him hmn => hc m him (hmn.trans hnj) hmn.ne
    · exact fun m hnm hmj => hc m (by omega) hmj (by omega)
  obtain ⟨hs,hs'⟩ := ends h.left.trace rfl (by simp [A]) (by simp [A])
  obtain ⟨ht,ht'⟩ := ends h.right.trace h.same (by simp [A]) (by simp [A])
  have mt := h.right.trace.moves hn
  rw [h.same] at mt
  exact (hs.cons F.D (hs'.cons F.D (ht.pair F.D ht'))).trans F.D
    ((h.left.trace.moves hn).decode mt (h.step_bound hn.le _))

-- Bound the quantifiers by the twelve steps for the two finite checks below.
private abbrev Lone (i j : ℕ) (n : Fin 12) : Prop :=
  i ≤ n.val ∧ n.val < j ∧
    ∀ m : Fin 12, i ≤ m.val → m.val < j → hue m.val = hue n.val → m.val = n.val

private lemma lone_unique {n : Fin 12} (hj : j ≤ 12) (hn : Lone i j n) :
    UniqueIn i j (hue n.val) := by
  refine ⟨n.val,hn.1,hn.2.1,rfl,?_⟩
  intro m him hmj hm
  exact hn.2.2 ⟨m,lt_of_lt_of_le hmj hj⟩ him hmj hm

private lemma prefix_unique (hi : 0 < i) (hi' : i < 12) : ∃ a, UniqueIn 0 i a := by
  have h : ∀ k : Fin 12, 0 < k.val → ∃ n : Fin 12, Lone 0 k.val n := by decide +kernel
  obtain ⟨n,hn⟩ := h ⟨i,hi'⟩ hi
  exact ⟨_,lone_unique hi'.le hn⟩

private lemma gap_unique (a : Ink) : ∃ b, a ≠ b ∧ UniqueIn (entry a false) (entry a true) b := by
  have h : ∀ a : Ink, ∃ n : Fin 12, a ≠ hue n.val ∧ Lone (entry a false) (entry a true) n := by
    decide +kernel
  obtain ⟨n,hne,hn⟩ := h a
  exact ⟨_,hne,lone_unique (entry_le a true) hn⟩

lemma Paired.prefix (h : Paired F s t) (hi : 0 < i) (hi' : i < 12) :
    ∃ a, Knows F.d ({s.p 0,t.p 0,s.p i,t.p i} ∪ s.rest a) {s.label a} := by
  obtain ⟨a,ha⟩ := prefix_unique hi hi'
  exact ⟨a,h.recover hi'.le ha⟩

lemma Paired.four (h : Paired F s t) (a : Ink) :
    F.d {s.label a,s.p (entry a false),s.p (entry a true),
      t.p (entry a false),t.p (entry a true)} = 6 := by
  let i := entry a false
  let j := entry a true
  have hi : i ≤ 12 := entry_le a false
  have hj : j ≤ 12 := entry_le a true
  -- The four inputs recover a different label b from the rest.
  obtain ⟨b,hne,hu⟩ := gap_unique a
  have hk := h.recover hj hu
  have h14 : 14 ≤ F.d ({s.p i,t.p i,s.p j,t.p j} ∪ s.rest b) := by
    rw [← h.rank_at hi,← s.restore b,← hk.eq]
    exact F.D.mono (by dsub)
  -- Of the five remaining labels, retain a and charge at most eight for the others.
  let K := (univ.erase b).erase a
  have ha : a ∈ univ.erase b := mem_erase.mpr ⟨hne,mem_univ a⟩
  have he : s.rest b = insert (s.label a) (K.image s.label) := by
    unfold rest K
    rw [← image_insert,insert_erase ha]
  rw [he] at h14
  have hc : K.card = 4 := by
    unfold K
    rw [card_erase_of_mem ha,card_erase_of_mem (mem_univ b),card_univ]
    decide
  have h8 := h.left.labels_le K
  rw [hc] at h8
  norm_num at h8
  have h6 : F.d {s.label a,s.p i,s.p j,t.p i,t.p j} ≤ 6 := by
    dcalc [F.D.add1 (s.label a) {s.p i,s.p j,t.p i,t.p j},h.left.trace.color a,
      F.D.sub {s.p i,s.p j} {t.p i,t.p j},h.left.pair hi hj (entry_lt a).ne,
      h.right.pair hi hj (entry_lt a).ne]
  exact (F.D.saturated h6 h8 (by dcalc [h14])).1

end EP713.Stroke
