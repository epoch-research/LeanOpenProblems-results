import Submission.PortAPI

/-! Greedy coloring followed by size-bounded batching of the color classes. -/
namespace E184.Wing

private theorem paint {α : Type*} [DecidableEq α] (S : Finset α) (R : α → α → Prop)
    [DecidableRel R] (sym : ∀ a b, R a b → R b a) (k : ℕ)
    (bound : ∀ a ∈ S, (S.filter (R a)).card < k) :
    ∃ f : α → ℕ, (∀ a ∈ S, f a < k) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → f a = f b → ¬ R a b := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a S ha ih =>
    have sub : S ⊆ insert a S := Finset.subset_insert ..
    obtain ⟨f, hr, hc⟩ := ih (fun b hb => (Finset.card_le_card
      (Finset.filter_subset_filter _ sub)).trans_lt (bound b (sub hb)))
    let bad := (S.filter (R a)).image f
    have hb : bad.card < (Finset.range k).card := by
      rw [Finset.card_range]
      exact (Finset.card_image_le.trans (Finset.card_le_card
        (Finset.filter_subset_filter (R a) sub))).trans_lt (bound a (by simp))
    obtain ⟨i, hi, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
    have fresh' {b : α} (hb : b ∈ S) (he : i = f b) : ¬ R a b := fun hab =>
      fresh (he ▸ Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hb,hab⟩))
    refine ⟨fun b => if b = a then i else f b, ?_, ?_⟩
    · intro b hb
      change (if b = a then i else f b) < k
      split
      · exact Finset.mem_range.mp hi
      · next h => exact hr b ((Finset.mem_insert.mp hb).resolve_left h)
    · intro b hb t ht hbt he
      by_cases hba : b = a <;> by_cases hta : t = a
      · exact (hbt (hba.trans hta.symm)).elim
      · subst b
        exact fresh' ((Finset.mem_insert.mp ht).resolve_left hta) (by simpa [hta] using he)
      · subst t
        exact fun h => fresh' ((Finset.mem_insert.mp hb).resolve_left hba)
          (by simpa [hba] using he.symm) (sym b a h)
      · exact hc b ((Finset.mem_insert.mp hb).resolve_left hba) t
          ((Finset.mem_insert.mp ht).resolve_left hta) hbt (by simpa [hba,hta] using he)

/-- Take full blocks from one class, allowing only its final block to be short. -/
private theorem chunks {α : Type*} (L : ℕ) (pos : 0 < L) (s : List α) :
    ∃ bs : List (List α), bs.flatten = s ∧
      (∀ b ∈ bs, b ≠ [] ∧ b.length ≤ L) ∧ bs.length * L ≤ s.length + L := by
  by_cases he : s = []
  · subst s; exact ⟨[], rfl, by simp, by simp⟩
  by_cases small : s.length ≤ L
  · exact ⟨[s], by simp, by simpa using And.intro he small, by simp⟩
  obtain ⟨bs, hflat, hgood, hnum⟩ := chunks L pos (s.drop L)
  refine ⟨s.take L :: bs, by simp [hflat], ?_, ?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · refine ⟨?_, by simp⟩
      intro h
      have hlen := congrArg List.length h
      rw [List.length_take, List.length_nil, Nat.min_eq_left (by omega)] at hlen
      omega
    · exact hgood b hb
  · simp only [List.length_drop] at hnum
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega
termination_by s.length
decreasing_by simp; omega

/-- Across a list of classes we pay for at most one short block per class. -/
private theorem batchClasses {α : Type*} (L : ℕ) (pos : 0 < L) (cs : List (List α)) :
    ∃ bs : List (List α), bs.flatten = cs.flatten ∧
      (∀ b ∈ bs, (b ≠ [] ∧ b.length ≤ L) ∧ ∃ c ∈ cs, b.Sublist c) ∧
      bs.length * L ≤ cs.flatten.length + cs.length * L := by
  induction cs with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons s cs ih =>
    obtain ⟨as, haf, hag, han⟩ := chunks L pos s
    obtain ⟨bs, hbf, hbg, hbn⟩ := ih
    refine ⟨as ++ bs, by simp [haf, hbf], ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact ⟨hag b hb, s, by simp, haf ▸ List.sublist_flatten_of_mem hb⟩
      · obtain ⟨h, c, hc, hs⟩ := hbg b hb
        exact ⟨h, c, by simp [hc], hs⟩
    · simp only [List.length_append, Nat.add_mul, List.flatten_cons, List.length_cons, Nat.one_mul]
      omega

/-- Color a finite symmetric conflict relation, then batch each color independently.
`k` is the palette size and `L` is the capacity, so the batch count costs only
one per color plus the total size divided by the capacity. -/
theorem batches {α : Type*} [DecidableEq α] (S : Finset α) (R : α → α → Prop)
    [DecidableRel R] (sym : ∀ a b, R a b → R b a) (k L : ℕ) (pos : 0 < L)
    (bound : ∀ a ∈ S, (S.filter (R a)).card < k) :
    ∃ bs : List (List α), bs.flatten.Perm S.toList ∧
      (∀ b ∈ bs, b ≠ [] ∧ b.length ≤ L ∧ b.Pairwise (fun a t => ¬ R a t)) ∧
      bs.length ≤ k + S.card / L := by
  classical
  obtain ⟨f, hr, hc⟩ := paint S R sym k bound
  let I := (Finset.range k).toList
  let cls := fun i => (S.filter (fun a => f a = i)).toList
  have mem {a i} : a ∈ cls i ↔ a ∈ S ∧ f a = i := by simp [cls]
  have dn : (I.flatMap cls).Nodup := List.nodup_flatMap.mpr ⟨fun i _ => Finset.nodup_toList _,
    (Finset.range k).nodup_toList.imp_of_mem (fun _ _ hij a ha hb =>
      hij ((mem.mp ha).2.symm.trans (mem.mp hb).2))⟩
  have hp : (I.flatMap cls).Perm S.toList := by
    apply (List.perm_ext_iff_of_nodup dn S.nodup_toList).mpr
    intro a
    constructor
    · intro ha
      obtain ⟨i, _, ha⟩ := List.mem_flatMap.mp ha
      exact Finset.mem_toList.mpr (mem.mp ha).1
    · intro ha
      have h := Finset.mem_toList.mp ha
      exact List.mem_flatMap.mpr ⟨f a, by simpa [I] using hr a h, mem.mpr ⟨h,rfl⟩⟩
  obtain ⟨bs, hflat, hg, hb⟩ := batchClasses L pos (I.map cls)
  have hcf : (I.map cls).flatten = I.flatMap cls := rfl
  have perm : bs.flatten.Perm S.toList := hflat ▸ hcf ▸ hp
  refine ⟨bs, perm, ?_, ?_⟩
  · intro b hm
    obtain ⟨⟨hne, hsize⟩, cl, hcl, sub⟩ := hg b hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcl
    have hn : b.Nodup := (Finset.nodup_toList _).sublist sub
    refine ⟨hne, hsize, hn.imp_of_mem ?_⟩
    intro a t ha ht hat
    obtain ⟨ha', ea⟩ := mem.mp (sub.subset ha)
    obtain ⟨ht', et⟩ := mem.mp (sub.subset ht)
    exact hc a ha' t ht' hat (ea.trans et.symm)
  · have hlen := hp.length_eq
    simp only [Finset.length_toList] at hlen
    rw [hcf, hlen, List.length_map] at hb
    have hI : I.length = k := by simp [I]
    rw [hI] at hb
    have hdiv : bs.length - k ≤ S.card / L := (Nat.le_div_iff_mul_le pos).mpr (by
      rw [Nat.mul_sub_right_distrib]; omega)
    omega

end E184.Wing
