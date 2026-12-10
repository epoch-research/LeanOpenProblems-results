import Submission.Stages

/-! # Concatenating the jobs of disjoint vertex regions

The conversion to rods is word-exact, so it preserves the permutation of
edge occurrences as well as the disjointness of vertex occurrences in a row.
Schedule size is charged to the cardinality of the actual support; only the
width parameter is shared between the regions.
-/

namespace EG.Route.RichComponents

variable {V : Type*}

/-- A region's schedule, with the two extensive counts charged to `W`. -/
structure RegionPacking (W : Finset V) (F : ES V) (rel : V → V → Prop) (bs : Jobs V) (g : ℕ) :
    Prop extends Packing W F rel bs where
  compatible : Compatible rel bs
  batch_count : bs.length ≤ 20*W.card
  rod_count : bs.flatten.length ≤ 4*W.card*g
  width : ∀ b ∈ bs, b.length ≤ g

private theorem rod_of_length {p : List V} (h : 2 ≤ p.length) : ∃ r : Rod V, r.word = p := by
  rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> try simp at h
  let tail := b :: t
  have ht : tail ≠ [] := List.cons_ne_nil _ _
  exact ⟨⟨a, tail.dropLast, tail.getLast ht⟩, congrArg (List.cons a) (List.dropLast_append_getLast ht)⟩

/-- Lift a list occurrence-by-occurrence through a map, without a default
value (in particular the ambient vertex type is allowed to be empty). -/
private theorem list_preimage {α β : Type*} (f : α → β) (ys : List β)
    (h : ∀ y ∈ ys, ∃ x, f x = y) : ∃ xs : List α, xs.map f = ys := by
  induction ys with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
    obtain ⟨x, hx⟩ := h y (.head _)
    obtain ⟨xs, hxs⟩ := ih (fun z hz => h z (.tail _ hz))
    exact ⟨x :: xs, by simp only [List.map_cons, hx, hxs]⟩

private theorem aligned_of_all {rel : V → V → Prop} {b : Batch V}
    (h : ∀ x ∈ b.flatMap Rod.word, ∀ y ∈ b.flatMap Rod.word, rel x y) : Aligned rel b := by
  intro ⟨p,q⟩ hpq
  obtain ⟨hp, hq⟩ := List.of_mem_zip hpq
  have hq' : q ∈ b := by
    by_cases hl : b.length ≤ 1
    · simpa only [List.rotateLeft, if_pos hl] using hq
    · simp only [List.rotateLeft, if_neg hl] at hq
      exact (List.mem_append.mp hq).elim List.mem_of_mem_drop List.mem_of_mem_take
  exact h _ (List.mem_flatMap.mpr ⟨p, hp, by simp [Rod.word]⟩)
    _ (List.mem_flatMap.mpr ⟨q, hq', .head _⟩)

variable [DecidableEq V]

/-- Run the path-batch solver on one region. We recover the original batches
by mapping `word` on both list levels of the resulting jobs. -/
private theorem pack_one (solve : Batches.BipartiteSolver V) {S : Finset V} {F : ES V} {n : ℕ}
    {rel : V → V → Prop} (hG : Good S F) (hn : S.card ≤ n)
    (hr : ∀ x ∈ S, ∀ y ∈ S, rel x y) :
    ∃ bs, RegionPacking S F rel bs (Nat.clog 2 (2*n)) := by
  obtain ⟨paths, h, hc, hw, ht⟩ := Batches.exists_path_batches_of_le solve S F hG hn
  obtain ⟨bs, rfl⟩ := list_preimage (List.map (Rod.word (V := V))) paths fun b hb =>
    list_preimage Rod.word b fun p hp => rod_of_length (h.paths b hb p hp).length_ge
  have in_paths {b : Batch V} (hb : b ∈ bs) : b.map Rod.word ∈ bs.map (List.map Rod.word) :=
    List.mem_map_of_mem hb
  have supp (b : Batch V) (hb : b ∈ bs) (p : Rod V) (hp : p ∈ b) : ∀ x ∈ p.word, x ∈ S :=
    (h.paths _ (in_paths hb) _ (List.mem_map_of_mem hp)).supported
  have hcomp : Compatible rel bs := by
    intro b hb x hx y hy
    obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hx
    obtain ⟨q, hq, hyq⟩ := List.mem_flatMap.mp hy
    exact hr x (supp b hb p hp x hxp) y (supp b hb q hq y hyq)
  refine ⟨bs, ⟨⟨?_, ?_, supp, fun b hb => aligned_of_all (hcomp b hb), ?_⟩,
    hcomp, ?_, ?_, ?_⟩⟩
  · intro b hb he
    exact h.nonempty _ (in_paths hb) (by simp [he])
  · intro b hb
    simpa only [List.flatten_eq_flatMap, List.flatMap_map, id_eq] using h.nodup_vertices (in_paths hb)
  · change (bs.flatMap fun b => b.flatMap fun r => links r.word).Perm F.toList
    simpa only [List.flatMap_map] using h.edges
  · simpa only [List.length_map] using hc
  · simpa only [List.length_flatten, List.map_map, Function.comp_def, List.length_map] using ht
  · intro b hb
    simpa only [List.length_map] using hw _ (in_paths hb)

private theorem inside_disjoint (E : ES V) {A B : Finset V} (hd : Disjoint A B) :
    Disjoint (inside E A) (inside E B) := by
  apply Finset.disjoint_left.mpr
  intro e h₁ h₂
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hx := Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)
    exact Finset.disjoint_left.mp hd ((Finset.mem_filter.mp h₁).2 hx) ((Finset.mem_filter.mp h₂).2 hx)

private theorem pack_append {A B : Finset V} {E F : ES V} {rel : V → V → Prop}
    {bs cs : Jobs V} {g : ℕ} (hb : RegionPacking A E rel bs g) (hc : RegionPacking B F rel cs g)
    (hv : Disjoint A B) (he : Disjoint E F) : RegionPacking (A ∪ B) (E ∪ F) rel (bs ++ cs) g := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro b h; exact (List.mem_append.mp h).elim (hb.nonempty b) (hc.nonempty b)
  · intro b h; exact (List.mem_append.mp h).elim (hb.nodup b) (hc.nodup b)
  · intro b h p hp x hx
    exact (List.mem_append.mp h).elim (fun h' => Finset.mem_union_left _ (hb.support b h' p hp x hx))
      (fun h' => Finset.mem_union_right _ (hc.support b h' p hp x hx))
  · intro b h; exact (List.mem_append.mp h).elim (hb.aligned b) (hc.aligned b)
  · rw [payload, List.flatMap_append]
    exact (hb.partition.append hc.partition).trans (Batches.append_toList_perm he)
  · intro b h; exact (List.mem_append.mp h).elim (hb.compatible b) (hc.compatible b)
  · rw [List.length_append, Finset.card_union_of_disjoint hv, Nat.mul_add]
    exact Nat.add_le_add hb.batch_count hc.batch_count
  · rw [List.flatten_append, List.length_append, Finset.card_union_of_disjoint hv, Nat.mul_add,
      Nat.add_mul]
    exact Nat.add_le_add hb.rod_count hc.rod_count
  · intro b h; exact (List.mem_append.mp h).elim (hb.width b) (hc.width b)

/-- Concatenate (rather than aligning) schedules on different regions, so
all vertices of each individual batch still lie in one region. Disjointness
makes the vertex charges add exactly, and the edge permutation appends. -/
theorem pack_regions (solve : Batches.BipartiteSolver V) {U : Finset V} {E : ES V} {n : ℕ}
    (hG : Good U E) (T : Finset (Finset V)) {rel : V → V → Prop}
    (hsize : ∀ A ∈ T, A.card ≤ n) (hd : (T : Set (Finset V)).PairwiseDisjoint id)
    (hr : ∀ A ∈ T, ∀ x ∈ A, ∀ y ∈ A, rel x y) :
    ∃ bs, RegionPacking (T.biUnion id) (T.biUnion (inside E)) rel bs (Nat.clog 2 (2*n)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨[], ⟨⟨by simp, by simp, by simp, by simp, by simp [payload]⟩,
      by simp [Compatible], by simp, by simp, by simp⟩⟩
  | insert A T hAT ih =>
    have sub {B : Finset V} (hB : B ∈ T) : B ∈ insert A T := Finset.mem_insert_of_mem hB
    have hA : A ∈ insert A T := Finset.mem_insert_self _ _
    have hrest : (T : Set (Finset V)).PairwiseDisjoint id := fun _ hB _ hC => hd (sub hB) (sub hC)
    have hab (B : Finset V) (hB : B ∈ T) : Disjoint A B :=
      hd hA (sub hB) (fun heq => hAT (heq.symm ▸ hB))
    obtain ⟨bs, hb⟩ := pack_one solve (Potential.good_inside hG A) (hsize A hA) (hr A hA)
    obtain ⟨cs, hc⟩ := ih (fun B hB => hsize B (sub hB)) hrest (fun B hB => hr B (sub hB))
    have hv := (Finset.disjoint_biUnion_right A T id).mpr hab
    have he := (Finset.disjoint_biUnion_right (inside E A) T (inside E)).mpr
      (fun B hB => inside_disjoint E (hab B hB))
    exact ⟨bs ++ cs, by simpa only [Finset.biUnion_insert, id_eq] using pack_append hb hc hv he⟩

end EG.Route.RichComponents
