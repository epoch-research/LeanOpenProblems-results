import Submission.FrameBasic

/-! Adding a leaf to a frame takes the first neighbor from the front. Removing
it restores both that letter and the rejects stored at its parent. -/
namespace TreeFrames548
noncomputable section

variable {V W : Type*} [DecidableEq V] [Fintype W]
  {T : SimpleGraph V} {G : SimpleGraph W} {o : W} {s : Finset V} {v p : V}

omit [DecidableEq V] in
private theorem old_ne_leaf (a : Attach T s v p) {i : V} (hi : i ∈ s) : i ≠ v :=
  fun e => a.fresh (e ▸ hi)

/-! The old neighbor makes the truncated subtraction in `quota` exact at the
parent. No other old vertex gains a neighbor, and the leaf has degree one. -/
private theorem quota_parent (a : Attach T s v p) :
    quota T (insert v s) p = quota T s p + 1 := by
  classical
  obtain ⟨i, hi, hpi⟩ := a.old_neighbor
  have hpos : 0 < (s.filter (T.Adj p)).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hpi⟩⟩
  have hv : v ∉ s.filter (T.Adj p) := fun h => a.fresh (Finset.mem_filter.mp h).1
  have hp : p ∈ insert v s := Finset.mem_insert_of_mem a.parent_mem
  simp only [quota, if_pos hp, if_pos a.parent_mem, Finset.filter_insert,
    if_pos a.edge.symm, Finset.card_insert_of_notMem hv]
  omega

private theorem quota_leaf (a : Attach T s v p) : quota T (insert v s) v = 0 := by
  classical
  have hs : s.filter (T.Adj v) = {p} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hi, hvi⟩ => a.unique i hi hvi, fun e => e.symm ▸ ⟨a.parent_mem, a.edge⟩⟩
  simp [quota, Finset.filter_insert, hs]

private theorem quota_other (a : Attach T s v p) {i : V} (hip : i ≠ p) :
    quota T (insert v s) i = quota T s i := by
  classical
  by_cases hiv : i = v
  · subst i
    rw [quota_leaf a]
    simp [quota, a.fresh]
  by_cases hi : i ∈ s
  · have hnon : ¬ T.Adj i v := fun h => hip (a.unique i hi h.symm)
    simp [quota, hi, Finset.filter_insert, hnon]
  · simp [quota, hiv, hi]

/-- Split at the first successful letter, not just an arbitrary witness. -/
private theorem split_first {α : Type*} (P : α → Prop) (l : List α) (h : ∃ x ∈ l, P x) :
    ∃ (B : List α) (y : α) (tail : List α),
      l = B ++ y :: tail ∧ (∀ x ∈ B, ¬ P x) ∧ P y := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : P x
    · exact ⟨[], x, xs, rfl, by simp, hx⟩
    obtain ⟨z, hz, hPz⟩ := h
    have hzs := (List.mem_cons.mp hz).resolve_left (fun e => hx (e ▸ hPz))
    obtain ⟨B, y, tail, hs, hB, hy⟩ := ih ⟨z, hzs, hPz⟩
    refine ⟨x :: B, y, tail, by simp [hs], ?_, hy⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hx
    · exact hB w hw

/-- Raw equalities common to the two constructions. Keeping the prefix `B`
explicit lets the same calculations be used in both directions. -/
private structure LeafMove (v p : V) (r t : Raw V W) (B : List W) : Prop where
  front_eq : r.front = B ++ t.img v :: t.front
  parent_eq : t.blocks p = B :: r.blocks p
  back_eq : t.back = r.back
  image_eq : ∀ i, i ≠ v → t.img i = r.img i
  blocks_eq : ∀ i, i ≠ p → t.blocks i = r.blocks i

private theorem move_linked {f : Frame T G o s} {g : Frame T G o (insert v s)} {B : List W}
    (m : LeafMove v p f.toRaw g.toRaw B) (hB : ∀ x ∈ B, ¬ G.Adj (f.img p) x) :
    Linked v p f g :=
  ⟨⟨B, hB, m.front_eq, m.parent_eq⟩, m.back_eq, m.image_eq, m.blocks_eq⟩

private def letters (r : Raw V W) (i : V) : Multiset W :=
  {r.img i} + (r.blocks i).flatten

omit [DecidableEq V] in
/-- A front letter cannot equal any planted image: the singleton image plus
all of the front is a submultiset of the repetition-free inventory. -/
private theorem image_not_front (f : Frame T G o s) {i : V} (hi : i ∈ s) :
    f.img i ∉ f.front := by
  have hiSum : ({f.img i} : Multiset W) ≤ ∑ j ∈ s, letters f.toRaw j :=
    (Multiset.le_add_right _ _).trans
      (Finset.single_le_sum_of_canonicallyOrdered (f := letters f.toRaw) hi)
  have hsub : ({f.img i} : Multiset W) + (f.front : Multiset W) ≤ Finset.univ.val := by
    rw [← f.cover_names, add_comm ({f.img i} : Multiset W)]
    exact add_le_add (Multiset.le_add_right (f.front : Multiset W) f.back) hiSum
  rw [Multiset.singleton_add] at hsub
  exact (Multiset.nodup_cons.mp (Multiset.nodup_of_le hsub Finset.univ.nodup)).1

section
omit [Fintype W]

private theorem move_inventory (a : Attach T s v p) {r t : Raw V W} {B : List W}
    (m : LeafMove v p r t B) (hv : t.blocks v = []) :
    inventory (insert v s) t = inventory s r := by
  classical
  change (t.front : Multiset W) + (t.back : Multiset W) + (∑ i ∈ insert v s, letters t i) =
    (r.front : Multiset W) + (r.back : Multiset W) + (∑ i ∈ s, letters r i)
  have herase : ∑ i ∈ s.erase p, letters t i = ∑ i ∈ s.erase p, letters r i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [letters, m.image_eq i (old_ne_leaf a (Finset.mem_of_mem_erase hi)),
      m.blocks_eq i (Finset.ne_of_mem_erase hi)]
  rw [Finset.sum_insert a.fresh, ← Finset.add_sum_erase s (letters t) a.parent_mem,
    ← Finset.add_sum_erase s (letters r) a.parent_mem, herase, m.back_eq, m.front_eq]
  simp only [letters, hv, m.image_eq p (old_ne_leaf a a.parent_mem), m.parent_eq,
    List.flatten_nil, List.flatten_cons, Multiset.coe_nil, add_zero,
    ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
  ac_rfl

private theorem move_sizes (a : Attach T s v p) {r t : Raw V W} {B : List W}
    (m : LeafMove v p r t B) :
    (∀ i, (t.blocks i).length = quota T (insert v s) i) ↔
      ∀ i, (r.blocks i).length = quota T s i := by
  apply forall_congr'
  intro i
  by_cases hip : i = p
  · subst i
    simp only [m.parent_eq, List.length_cons, quota_parent a, Nat.add_right_cancel_iff]
  · rw [m.blocks_eq i hip, quota_other a hip]

omit [DecidableEq V] in
private theorem move_rejected (a : Attach T s v p) {r t : Raw V W} {B : List W}
    (m : LeafMove v p r t B) (hv : t.blocks v = []) :
    (∀ i C, C ∈ t.blocks i → ∀ x ∈ C, ¬ G.Adj (t.img i) x) ↔
      (∀ x ∈ B, ¬ G.Adj (r.img p) x) ∧
      (∀ i C, C ∈ r.blocks i → ∀ x ∈ C, ¬ G.Adj (r.img i) x) := by
  have hpv := old_ne_leaf a a.parent_mem
  have hvr : r.blocks v = [] := (m.blocks_eq v hpv.symm).symm.trans hv
  constructor
  · intro H
    constructor
    · rw [← m.image_eq p hpv]
      exact H p B (by rw [m.parent_eq]; exact List.mem_cons_self ..)
    · intro i C hC
      by_cases hiv : i = v
      · subst i; simp [hvr] at hC
      rw [← m.image_eq i hiv]
      apply H i C
      by_cases hip : i = p
      · subst i; rw [m.parent_eq]; exact List.mem_cons_of_mem _ hC
      · rwa [m.blocks_eq i hip]
  · rintro ⟨hB, H⟩ i C hC
    by_cases hiv : i = v
    · subst i; simp [hv] at hC
    rw [m.image_eq i hiv]
    by_cases hip : i = p
    · subst i
      rw [m.parent_eq] at hC
      rcases List.mem_cons.mp hC with rfl | hC
      · exact hB
      · exact H p C hC
    · exact H i C (m.blocks_eq i hip ▸ hC)

end

/-- Plant the new leaf at the first front letter adjacent to the parent. -/
theorem grow_exists (a : Attach T s v p) (f : Frame T G o s) (hh : Hit p f) :
    ∃ g : Frame T G o (insert v s), Linked v p f g := by
  obtain ⟨B, y, tail, hfront, hB, hy⟩ := split_first (G.Adj (f.img p)) f.front hh
  let t : Raw V W := { f.toRaw with
    img := Function.update f.img v y
    blocks := Function.update f.blocks p (B :: f.blocks p)
    front := tail }
  have hyv : t.img v = y := Function.update_self ..
  have m : LeafMove v p f.toRaw t B := {
    front_eq := by simpa only [hyv] using hfront
    parent_eq := Function.update_self ..
    back_eq := rfl
    image_eq := fun _ h => Function.update_of_ne h _ _
    blocks_eq := fun _ h => Function.update_of_ne h _ _ }
  have himg (i : V) (hi : i ∈ s) : t.img i = f.img i := m.image_eq i (old_ne_leaf a hi)
  have hsizes := (move_sizes a m).mpr f.sizes
  have hnil : t.blocks v = [] := List.length_eq_zero_iff.mp ((hsizes v).trans (quota_leaf a))
  have hedge (i : V) (hi : i ∈ s) (hvi : T.Adj v i) : G.Adj (t.img v) (t.img i) := by
    have e := a.unique i hi hvi
    subst i
    rw [hyv, himg p a.parent_mem]
    exact hy.symm
  let g : Frame T G o (insert v s) := {
    toRaw := t
    outside := by
      intro i hi
      obtain ⟨hiv, his⟩ : i ≠ v ∧ i ∉ s := by
        simpa only [Finset.mem_insert, not_or] using hi
      exact (m.image_eq i hiv).trans (f.outside i his)
    injOn := by
      rw [Finset.coe_insert, Set.injOn_insert (show v ∉ (↑s : Set V) from a.fresh)]
      refine ⟨f.injOn.congr (fun i hi => (himg i hi).symm), ?_⟩
      rintro ⟨i, hi, heq⟩
      apply image_not_front f hi
      rw [(himg i hi).symm.trans (heq.trans hyv), hfront]
      simp
    map_adj := by
      intro i hi j hj hij
      by_cases hiv : i = v
      · subst i
        exact hedge j ((Finset.mem_insert.mp hj).resolve_left hij.ne') hij
      have his := (Finset.mem_insert.mp hi).resolve_left hiv
      by_cases hjv : j = v
      · subst j; exact (hedge i his hij.symm).symm
      have hjs := (Finset.mem_insert.mp hj).resolve_left hjv
      rw [himg i his, himg j hjs]
      exact f.map_adj i his j hjs hij
    sizes := hsizes
    rejected := (move_rejected a m hnil).mpr ⟨hB, f.rejected⟩
    cover_names := (move_inventory a m hnil).trans f.cover_names }
  exact ⟨g, move_linked (g := g) m hB⟩

/-- Unplant the leaf, recovering the prefix from the first block at the parent. -/
theorem shrink_exists (a : Attach T s v p) (g : Frame T G o (insert v s)) :
    ∃ f : Frame T G o s, Linked v p f g := by
  have hlen := (g.sizes p).trans (quota_parent a)
  obtain ⟨B, rest, hblocks⟩ : ∃ B rest, g.blocks p = B :: rest := by
    cases he : g.blocks p with
    | nil => rw [he, List.length_nil] at hlen; omega
    | cons B rest => exact ⟨B, rest, rfl⟩
  let r : Raw V W := { g.toRaw with
    img := Function.update g.img v o
    blocks := Function.update g.blocks p rest
    front := B ++ g.img v :: g.front }
  have m : LeafMove v p r g.toRaw B := {
    front_eq := rfl
    parent_eq := by simpa [r] using hblocks
    back_eq := rfl
    image_eq := fun _ h => (Function.update_of_ne h _ _).symm
    blocks_eq := fun _ h => (Function.update_of_ne h _ _).symm }
  have himg (i : V) (hi : i ∈ s) : g.img i = r.img i := m.image_eq i (old_ne_leaf a hi)
  have hnil : g.blocks v = [] := List.length_eq_zero_iff.mp ((g.sizes v).trans (quota_leaf a))
  obtain ⟨hB, hrej⟩ := (move_rejected a m hnil).mp g.rejected
  let f : Frame T G o s := {
    toRaw := r
    outside := by
      intro i hi
      by_cases hiv : i = v
      · subst i; exact Function.update_self ..
      · rw [← m.image_eq i hiv]
        exact g.outside i (by simp [hiv, hi])
    injOn := by
      intro i hi j hj heq
      apply g.injOn (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj)
      rwa [himg i hi, himg j hj]
    map_adj := by
      intro i hi j hj hij
      rw [← himg i hi, ← himg j hj]
      exact g.map_adj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    sizes := (move_sizes a m).mp g.sizes
    rejected := hrej
    cover_names := (move_inventory a m hnil).symm.trans g.cover_names }
  exact ⟨f, move_linked (f := f) m hB⟩

end
end TreeFrames548
