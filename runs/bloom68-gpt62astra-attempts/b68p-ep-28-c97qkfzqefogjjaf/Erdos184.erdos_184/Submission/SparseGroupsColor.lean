import Submission.Stages

/-! # Coloring finite families of short words

For a word using at most `k` sites, at most `k * D` colors can be forbidden
if each site belongs to at most `D` words. No finiteness assumption on the
ambient type of sites is needed.
-/

namespace EG.Route.SparseGroups

variable {α β κ : Type*}

/-- Listing the fibers of a finite family over its keys lists each element once. -/
theorem fibers_perm [DecidableEq κ] (s : Finset α) (keys : Finset κ) (key : α → κ)
    (hk : ∀ x ∈ s, key x ∈ keys) :
    (keys.toList.flatMap fun k => (s.filter (fun x => key x = k)).toList).Perm s.toList := by
  apply (List.perm_ext_iff_of_nodup ?_ s.nodup_toList).mpr
  · intro x
    simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨key x, hk x hx, hx, rfl⟩⟩
  · refine List.nodup_flatMap.mpr ⟨fun _ _ => Finset.nodup_toList _, ?_⟩
    apply List.Pairwise.imp_of_mem _ keys.nodup_toList
    intro i j _ _ hij x hxi hxj
    exact hij (((Finset.mem_filter.mp (Finset.mem_toList.mp hxi)).2).symm.trans
      (Finset.mem_filter.mp (Finset.mem_toList.mp hxj)).2)

private theorem greedy [DecidableEq α] [DecidableEq β] (sites : α → Finset β)
    (k D : ℕ) (s : Finset α) (hs : ∀ x ∈ s, (sites x).card ≤ k)
    (hD : ∀ v, (s.filter (fun x => v ∈ sites x)).card ≤ D) :
    ∃ f : α → Fin (k * D + 1), ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x = f y →
      Disjoint (sites x) (sites y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s ha ih =>
    have hD' (v : β) : (s.filter (fun x => v ∈ sites x)).card ≤ D :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a s))).trans (hD v)
    obtain ⟨f, hf⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)) hD'
    let seen (v : β) := (s.filter (fun x => v ∈ sites x)).image f
    let bad := (sites a).biUnion seen
    have hb : bad.card ≤ k * D :=
      (Finset.card_biUnion_le_card_mul _ seen D (fun v _ => Finset.card_image_le.trans (hD' v))).trans
        (Nat.mul_le_mul_right D (hs a (Finset.mem_insert_self ..)))
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show bad.card < (Finset.univ : Finset (Fin (k * D + 1))).card by simpa using Nat.lt_succ_of_le hb)
    have safe {y : α} (hy : y ∈ s) (he : c = f y) : Disjoint (sites a) (sites y) := by
      apply Finset.disjoint_left.mpr
      intro v hva hvy
      exact hc (Finset.mem_biUnion.mpr ⟨v, hva, he ▸ Finset.mem_image_of_mem f
        (Finset.mem_filter.mpr ⟨hy, hvy⟩)⟩)
    refine ⟨fun x => if x = a then c else f x, ?_⟩
    intro x hx y hy hxy he
    by_cases hxa : x = a
    · subst x
      exact safe ((Finset.mem_insert.mp hy).resolve_left hxy.symm) (by simpa [hxy.symm] using he)
    · have hx' := (Finset.mem_insert.mp hx).resolve_left hxa
      by_cases hya : y = a
      · subst y
        exact (safe hx' (by simpa [hxa] using he.symm)).symm
      · exact hf x hx' y ((Finset.mem_insert.mp hy).resolve_left hya) hxy (by simpa [hxa, hya] using he)

/-- The color classes as rows. This form is convenient for subsequent
chunking, because it gives a permutation of the original occurrences. -/
theorem color_rows [DecidableEq α] [DecidableEq β] (word : α → List β)
    (s : Finset α) (k D : ℕ) (hn : ∀ p ∈ s, (word p).Nodup)
    (hs : ∀ p ∈ s, (word p).length ≤ k)
    (hD : ∀ v, (s.filter (fun p => v ∈ word p)).card ≤ D) :
    ∃ rs : List (List α), rs.flatten.Perm s.toList ∧ rs.length ≤ k * D + 1 ∧
      ∀ r ∈ rs, (r.flatMap word).Nodup ∧ ∀ p ∈ r, p ∈ s := by
  classical
  obtain ⟨f, hf⟩ := greedy (fun p => (word p).toFinset) k D s
    (fun p hp => (List.toFinset_card_le _).trans (hs p hp)) (by simpa using hD)
  let keys : Finset (Fin (k * D + 1)) := Finset.univ
  let fiber (i) := s.filter (fun p => f p = i)
  refine ⟨keys.toList.map (fun i => (fiber i).toList), ?_, by simp [keys], ?_⟩
  · exact fibers_perm s keys f (fun _ _ => Finset.mem_univ _)
  · intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    have mem {p : α} (hp : p ∈ (fiber i).toList) : p ∈ s ∧ f p = i :=
      Finset.mem_filter.mp (Finset.mem_toList.mp hp)
    refine ⟨List.nodup_flatMap.mpr ⟨fun p hp => hn p (mem hp).1, ?_⟩, fun _ hp => (mem hp).1⟩
    apply List.Pairwise.imp_of_mem _ (fiber i).nodup_toList
    intro p q hp hq hne v hv hv'
    exact Finset.disjoint_left.mp (hf p (mem hp).1 q (mem hq).1 hne ((mem hp).2.trans (mem hq).2.symm))
      (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hv')

end EG.Route.SparseGroups
