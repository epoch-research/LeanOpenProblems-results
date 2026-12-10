import Submission.WordDefs

namespace ESCount

/-- A final instruction can use either an initially known pivot or a previous output. -/
private theorem ordered_snoc {p : ℕ → ℕ} {known : List ℕ} {L : List (ℕ × ℕ)} {i c : ℕ}
    (h : Ordered p known L) (hi : p i ∈ known ++ L.map Prod.snd) :
    Ordered p known (L ++ [(i, c)]) := by
  induction L generalizing known with
  | nil => exact ⟨by simpa using hi, trivial⟩
  | cons t L ih =>
    obtain ⟨k, x⟩ := t
    refine ⟨h.1, ih h.2 ?_⟩
    simp only [List.mem_append, List.map_cons, List.mem_cons] at hi ⊢
    tauto

private theorem range'_one_succ (n : ℕ) :
    List.range' 1 (n+1) = List.range' 1 n ++ [n+1] := by
  rw [List.range'_1_concat, Nat.add_comm 1 n]

/-- Use blocks `1,...,n` and the unfinished block `d`, starting from its pivot `p d`.
The mark `j` stays fixed even when a different block becomes the unfinished block. -/
private theorem reroot_aux (p : ℕ → ℕ) (j : ℕ)
    (hp : ∀ i, 0 < i → i ≤ j → p i < i)
    (n : ℕ) (hn : n < j) (d : ℕ) (hd : p d ≤ n) (known : List ℕ) :
    ∃ L : List (ℕ × ℕ), Ordered p (p d :: known) L ∧
      (L.map Prod.fst).Perm (d :: List.range' 1 n) ∧
      (p d :: L.map Prod.snd).Perm (j :: List.range (n+1)) ∧
      (∀ t ∈ L, (∃ i, 0 < i ∧ i < j ∧ ((p t.1 = p i ∧ t.2 = i) ∨
          (p t.1 = i ∧ t.2 = p i))) ∨ (p t.1 = 0 ∧ t.2 = j)) := by
  induction n generalizing d known with
  | zero =>
    have h0 : p d = 0 := Nat.eq_zero_of_le_zero hd
    refine ⟨[(d, j)], ⟨by simp, trivial⟩, List.Perm.rfl, ?_, ?_⟩
    · rw [h0]
      exact List.Perm.swap j 0 []
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact Or.inr ⟨h0, rfl⟩
  | succ n ih =>
    have hparent := hp (n+1) (Nat.succ_pos _) hn.le
    have hn' : n < j := Nat.lt_trans (Nat.lt_succ_self _) hn
    by_cases hv : p d = n+1
    · -- Start at the last vertex: cross its edge backwards using block d.
      obtain ⟨L, ho, hids, hverts, he⟩ :=
        ih hn' (n+1) (Nat.le_of_lt_succ hparent) (p d :: known)
      refine ⟨(d, p (n+1)) :: L, ⟨by simp, ho⟩, ?_, ?_, ?_⟩
      · rw [range'_one_succ]
        exact (hids.trans (List.perm_append_singleton _ _).symm).cons d
      · rw [hv, List.range_succ (n := n+1)]
        exact (List.perm_append_singleton _ _).symm.trans (hverts.append_right _)
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Or.inl ⟨n+1, Nat.succ_pos _, hn, Or.inr ⟨hv, rfl⟩⟩
        · exact he t ht
    · -- Start in the smaller prefix: emit the last vertex after its parent is known.
      obtain ⟨L, ho, hids, hverts, he⟩ := ih hn' d (by omega) known
      have hmem : p (n+1) ∈ p d :: L.map Prod.snd :=
        hverts.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_range.mpr hparent))
      refine ⟨L ++ [(n+1, n+1)], ?_, ?_, ?_, ?_⟩
      · apply ordered_snoc ho
        simp only [List.mem_append, List.mem_cons] at hmem ⊢
        exact hmem.imp Or.inl id
      · rw [range'_one_succ, List.map_append]
        exact hids.append_right [n+1]
      · rw [List.range_succ (n := n+1), List.map_append]
        exact hverts.append_right [n+1]
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact he t ht
        · obtain rfl := List.mem_singleton.mp ht
          exact Or.inl ⟨n+1, Nat.succ_pos _, hn, Or.inl ⟨rfl, rfl⟩⟩

/-- Reroot the prefix at `p j`, keeping every block and attaching the mark `j` to `0`. -/
theorem reroot_schedule (p : ℕ → ℕ) (j : ℕ) (hj : 0 < j)
    (hp : ∀ i, 0 < i → i ≤ j → p i < i) :
    ∃ L : List (ℕ × ℕ), Ordered p [p j] L ∧
      (L.map Prod.fst).Perm (List.range' 1 j) ∧
      ((p j) :: L.map Prod.snd).Perm (List.range (j+1)) ∧
      (∀ t ∈ L, (∃ i, 0 < i ∧ i < j ∧ ((p t.1 = p i ∧ t.2 = i) ∨
          (p t.1 = i ∧ t.2 = p i))) ∨ (p t.1 = 0 ∧ t.2 = j)) := by
  cases j with
  | zero => omega
  | succ n =>
    obtain ⟨L, ho, hids, hverts, he⟩ := reroot_aux p (n+1) hp n (Nat.lt_succ_self n)
      (n+1) (Nat.le_of_lt_succ (hp _ hj le_rfl)) []
    refine ⟨L, ho, ?_, ?_, he⟩
    · rw [range'_one_succ]
      exact hids.trans (List.perm_append_singleton _ _).symm
    · rw [List.range_succ (n := n+1)]
      exact hverts.trans (List.perm_append_singleton _ _).symm

end ESCount
