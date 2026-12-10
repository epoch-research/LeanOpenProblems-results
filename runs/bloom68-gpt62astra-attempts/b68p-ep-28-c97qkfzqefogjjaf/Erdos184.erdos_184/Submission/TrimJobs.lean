import Submission.TrimPaths

/-! # Lifting the trimming certificate to a packing

Deleting empty rows cannot increase any of the schedule sizes. The new
vertex list in each surviving row is a sublist of *one* old row, so the
all-pairs relation there still supplies the wraparound alignment.
-/

namespace EG.Route.Trimming

variable {V : Type*}

/-- A surviving batch always has one original batch witnessing both bounds. -/
structure Rows (bs cs : Jobs V) : Prop where
  batch_count : cs.length ≤ bs.length
  rod_count : cs.flatten.length ≤ bs.flatten.length
  source : ∀ c ∈ cs, c ≠ [] ∧ ∃ b ∈ bs, c.length ≤ b.length ∧
    (c.flatMap Rod.word).Sublist (b.flatMap Rod.word)

variable [DecidableEq V]

/-- Trim all rods and discard empty batches. Accounting at the two list
levels uses the same append law. -/
theorem trimJobs (B : Finset V) (bs : Jobs V) : ∃ cs : Jobs V, Rows bs cs ∧
    Account B (payload bs) (payload cs) (terminals bs) (terminals cs) := by
  induction bs with
  | nil => exact ⟨[], ⟨by simp, by simp, by simp⟩, .nil _⟩
  | cons b bs ih =>
    obtain ⟨c, hc, hw, h⟩ := trimBatch B b
    obtain ⟨cs, rows, hs⟩ := ih
    have src : ∀ d ∈ cs, d ≠ [] ∧ ∃ p ∈ b :: bs, d.length ≤ p.length ∧
        (d.flatMap Rod.word).Sublist (p.flatMap Rod.word) := by
      intro d hd
      obtain ⟨hne, p, hp, hl, hw'⟩ := rows.source d hd
      exact ⟨hne, p, .tail _ hp, hl, hw'⟩
    by_cases he : c = []
    · subst c
      refine ⟨cs, ⟨?_, ?_, src⟩, ?_⟩
      · exact rows.batch_count.trans (Nat.le_succ _)
      · simp only [List.flatten_cons, List.length_append]
        exact rows.rod_count.trans (Nat.le_add_left ..)
      · simpa only [List.flatMap_nil, List.nil_append, payload, terminals, List.flatMap_cons]
          using h.append hs
    · refine ⟨c :: cs, ⟨Nat.succ_le_succ rows.batch_count, ?_, ?_⟩, h.append hs⟩
      · simpa only [List.flatten_cons, List.length_append] using Nat.add_le_add hc rows.rod_count
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ⟨he, b, .head _, hc, hw⟩
        · exact src d hd

omit [DecidableEq V] in
private theorem aligned_of_pairs {rel : V → V → Prop} {b : Batch V}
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

/-- Since the old payload is nodup, all the credits at `v` inject into
`B` (there is just one unordered edge `{v,b}` for each possible `b`). -/
private theorem fan_count {es : List (Sym2 V)} (hn : es.Nodup) (B : Finset V) (v : V) :
    es.countP (fun e => decide (e ∈ fan B v)) ≤ B.card := by
  rw [← hn.card_eq_countP]
  exact (Finset.card_le_card (show es.toFinset.filter (· ∈ fan B v) ⊆ fan B v from
    fun _ he => (Finset.mem_filter.mp he).2)).trans Finset.card_image_le

private theorem discarded_le {U B : Finset V} {F F' : ES V} (hG : Good U F)
    (hit : ∀ e ∈ F \ F', ∃ b ∈ B, b ∈ e) : (F \ F').card ≤ B.card * U.card := by
  let f (p : V × V) := s(p.1,p.2)
  have sub : F \ F' ⊆ (B ×ˢ U).image f := by
    intro e he
    obtain ⟨b, hb, hbe⟩ := hit e he
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hbe
    exact Finset.mem_image.mpr ⟨(b,v), Finset.mem_product.mpr
      ⟨hb, (hG _ _ (Finset.mem_sdiff.mp he).1).2.2⟩, rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (Finset.card_product ..))

/-- The finite, threshold-independent trimming theorem. The new edge set is
*exactly* the payload, including its permutation certificate. -/
theorem trimPacking (B : Finset V) {U W : Finset V} {F : ES V} {rel : V → V → Prop}
    {bs : Jobs V} (hG : Good U F) (hp : Packing W F rel bs) (hc : Compatible rel bs) :
    ∃ F' ⊆ F, ∃ cs : Jobs V, Packing W F' rel cs ∧ Compatible rel cs ∧ Rows bs cs ∧
      (∀ v ∈ B, (terminals cs).count v = 0) ∧
      (∀ v, (terminals cs).count v ≤ (terminals bs).count v + B.card) ∧
      (F \ F').card ≤ B.card * U.card := by
  obtain ⟨cs, rows, h⟩ := trimJobs B bs
  let F' := (payload cs).toFinset
  have hn : (payload bs).Nodup := hp.partition.nodup_iff.mpr F.nodup_toList
  have sub : F' ⊆ F := fun _ he =>
    Finset.mem_toList.mp (hp.partition.subset (h.edges.subset (List.mem_toFinset.mp he)))
  have hcomp : Compatible rel cs := by
    intro c hcs x hx y hy
    obtain ⟨_, b, hb, _, hw⟩ := rows.source c hcs
    exact hc b hb x (hw.subset hx) y (hw.subset hy)
  refine ⟨F', sub, cs, ⟨fun c hcs => (rows.source c hcs).1, ?_, ?_,
    fun c hcs => aligned_of_pairs (hcomp c hcs),
    (List.toFinset_toList (hn.sublist h.edges)).symm⟩, hcomp, rows, ?_, ?_, ?_⟩
  · intro c hcs
    obtain ⟨_, b, hb, _, hw⟩ := rows.source c hcs
    exact (hp.nodup b hb).sublist hw
  · intro c hcs p hpc v hv
    obtain ⟨_, b, hb, _, hw⟩ := rows.source c hcs
    obtain ⟨q, hq, hvq⟩ := List.mem_flatMap.mp (hw.subset (List.mem_flatMap.mpr ⟨p, hpc, hv⟩))
    exact hp.support b hb q hq v hvq
  · intro v hv
    exact List.count_eq_zero_of_not_mem (fun ht => h.light v ht hv)
  · intro v
    exact (h.charge v).trans (Nat.add_le_add_left (fan_count hn B v) _)
  · apply discarded_le hG
    intro e he
    obtain ⟨hf, hout⟩ := Finset.mem_sdiff.mp he
    exact (h.cover e (hp.partition.symm.subset (Finset.mem_toList.mpr hf))).resolve_left
      (fun hm => hout (List.mem_toFinset.mpr hm))

end EG.Route.Trimming
