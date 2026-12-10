import Submission.WordDefs

namespace ESCount

/-- Collect the role labels at the front, keeping the skipped blocks and the suffix. -/
private theorem split_word {V : Type*} (a : ℕ → V) (B : ℕ → List V) (U : List V)
    (r : ℕ) (L : List (ℕ × ℕ)) :
    (a r :: (body a B L ++ U)).Perm
      ((((r :: L.map Prod.snd).map a) ++ (L.map Prod.fst).flatMap B) ++ U) := by
  suffices h : (body a B L).Perm ((L.map Prod.snd).map a ++ (L.map Prod.fst).flatMap B) from
    (h.cons (a r)).append_right U
  induction L with
  | nil => exact .refl _
  | cons t L ih =>
    change ((B t.1 ++ [a t.2]) ++ body a B L).Perm
      (a t.2 :: ((L.map Prod.snd).map a ++ (B t.1 ++ (L.map Prod.fst).flatMap B)))
    rw [List.append_assoc, List.singleton_append]
    exact List.perm_middle.trans
      (((ih.append_left (B t.1)).trans (List.perm_append_comm_assoc _ _ _)).cons _)

/-- The original schedule lists the labels in range order and the blocks in step order. -/
private theorem split_orig {V : Type*} (a : ℕ → V) (B : ℕ → List V) (U : List V) (j : ℕ) :
    (a 0 :: (body a B (orig j) ++ U)).Perm
      (((List.range (j+1)).map a ++ (List.range' 1 j).flatMap B) ++ U) := by
  have hids : (orig j).map Prod.fst = List.range' 1 j := by
    simp [orig, List.map_map, Function.comp_def]
  have hvs : 0 :: (orig j).map Prod.snd = List.range (j+1) := by
    rw [List.range_eq_range', List.range'_succ]
    simp [orig, List.map_map, Function.comp_def]
  simpa only [hvs, hids] using split_word a B U 0 (orig j)

/-- Reordering the roles and the skipped blocks preserves the word up to permutation. -/
theorem recode_perm {V : Type*} (a : ℕ → V) (B : ℕ → List V) (U : List V) (r j : ℕ)
    (L : List (ℕ × ℕ)) (hids : (L.map Prod.fst).Perm (List.range' 1 j))
    (hvs : (r :: L.map Prod.snd).Perm (List.range (j+1))) :
    (a r :: (body a B L ++ U)).Perm (a 0 :: (body a B (orig j) ++ U)) := by
  exact (split_word a B U r L).trans <|
    (((hvs.map a).append (hids.flatMap_right B)).append_right U).trans (split_orig a B U j).symm

/-- In a duplicate-free original word, distinct roles have distinct labels. -/
theorem orig_labels_injective {V : Type*} (a : ℕ → V) (B : ℕ → List V) (U : List V) (j : ℕ)
    (h : (a 0 :: (body a B (orig j) ++ U)).Nodup) :
    Function.Injective (fun i : Fin (j+1) => a i.val) := by
  have hn := ((split_orig a B U j).nodup h).of_append_left.of_append_left
  intro i k hik
  exact Fin.ext (List.inj_on_of_nodup_map hn (List.mem_range.mpr i.isLt)
    (List.mem_range.mpr k.isLt) hik)

end ESCount
