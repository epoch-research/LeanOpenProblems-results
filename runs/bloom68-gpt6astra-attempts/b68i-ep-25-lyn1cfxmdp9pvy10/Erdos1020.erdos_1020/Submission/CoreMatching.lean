import Submission.Shifting

/-!
# Matchings in the finite core of a shifted family

A minimum-weight matching occupies an initial segment of the vertices. For an
`r`-uniform family, a matching of size `k` therefore lies below vertex `r * k`.
No positivity or ambient-size assumptions are needed.
-/

namespace EMCBasics

open Finset

variable {n r k : ℕ}

private theorem core_swap_edge {i j : Fin n} {e : Finset (Fin n)} (hi : i ∉ e) :
    e.map (Equiv.swap i j).toEmbedding =
      if j ∈ e then insert i (e.erase j) else e := by
  by_cases hj : j ∈ e
  · rw [if_pos hj]
    have hij : i ≠ j := (ne_of_mem_of_not_mem hj hi).symm
    ext x
    by_cases hxi : x = i
    · subst x
      simp [Finset.mem_map_equiv, hj]
    · by_cases hxj : x = j
      · subst x
        simp [Finset.mem_map_equiv, hi, hij.symm]
      · simp [Finset.mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hxi hxj, hxi, hxj]
  · rw [if_neg hj]
    ext x
    by_cases hxi : x = i
    · subst x
      simp [Finset.mem_map_equiv, hi, hj]
    · by_cases hxj : x = j
      · subst x
        simp [Finset.mem_map_equiv, hi, hj]
      · simp [Finset.mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hxi hxj]

/-- Replacing an occupied vertex by a smaller globally unused vertex preserves a
matching in a shifted family and strictly lowers its weight. -/
theorem exists_lower_weight_matching {F M : Finset (Finset (Fin n))}
    (hF : IsShifted F) (hM : M ⊆ F)
    (hd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    {i j : Fin n} (hij : i < j) (hi : ∀ e ∈ M, i ∉ e)
    (hj : ∃ e ∈ M, j ∈ e) :
    ∃ N ⊆ F, N.card = M.card ∧
      (N : Set (Finset (Fin n))).PairwiseDisjoint id ∧ shiftWeight N < shiftWeight M := by
  classical
  let f : Finset (Fin n) → Finset (Fin n) :=
    Finset.map (Equiv.swap i j).toEmbedding
  have hf : Function.Injective f := Finset.map_injective _
  have hlt (e : Finset (Fin n)) (he : e ∈ M) (hje : j ∈ e) :
      (f e).sum Fin.val < e.sum Fin.val := by
    change (e.map (Equiv.swap i j).toEmbedding).sum Fin.val < e.sum Fin.val
    rw [core_swap_edge (hi e he), if_pos hje,
      sum_insert (notMem_mono (erase_subset _ _) (hi e he))]
    calc
      i.val + (e.erase j).sum Fin.val < j.val + (e.erase j).sum Fin.val :=
        Nat.add_lt_add_right hij _
      _ = e.sum Fin.val := by
        simpa only [Nat.add_comm] using sum_erase_add e Fin.val hje
  refine ⟨M.image f, ?_, Finset.card_image_of_injective M hf, ?_, ?_⟩
  · intro b hb
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
    change e.map (Equiv.swap i j).toEmbedding ∈ F
    rw [core_swap_edge (hi e he)]
    split_ifs with hje
    · exact hF e (hM he) i j hij hje (hi e he)
    · exact hM he
  · intro b hb c hc hbc
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨d, hdM, rfl⟩ := Finset.mem_image.mp hc
    exact (Finset.disjoint_map _).mpr (hd he hdM (fun h ↦ hbc (congrArg f h)))
  · unfold shiftWeight
    rw [Finset.sum_image hf.injOn]
    apply Finset.sum_lt_sum
    · intro e he
      by_cases hje : j ∈ e
      · exact (hlt e he hje).le
      · change (e.map (Equiv.swap i j).toEmbedding).sum Fin.val ≤ e.sum Fin.val
        rw [core_swap_edge (hi e he), if_neg hje]
    · obtain ⟨e, he, hje⟩ := hj
      exact ⟨e, he, hlt e he hje⟩

/-- Every matching in a shifted uniform family can be replaced by one of the
same size supported on the first `r * k` vertices. -/
theorem exists_matching_in_core {F : Finset (Finset (Fin n))}
    (hu : ∀ e ∈ F, e.card = r) (hF : IsShifted F) (hm : HasMatching F k) :
    ∃ M ⊆ F, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      ∀ e ∈ M, ∀ x ∈ e, x.val < r * k := by
  classical
  let C : Set (Finset (Finset (Fin n))) :=
    {M | M ⊆ F ∧ M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id}
  obtain ⟨M, hM, hmin⟩ := Set.exists_min_image C shiftWeight (Set.toFinite C) hm
  let U : Finset (Fin n) := M.biUnion id
  have hdown : ∀ j ∈ U, ∀ i : Fin n, i ≤ j → i ∈ U := by
    intro j hj i hij
    by_contra hi
    have hij' : i < j := lt_of_le_of_ne hij (fun h ↦ hi (h ▸ hj))
    have hiM : ∀ e ∈ M, i ∉ e := by
      intro e he hie
      exact hi (Finset.mem_biUnion.mpr ⟨e, he, hie⟩)
    obtain ⟨e, he, hje⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨N, hNF, hcard, hd, hw⟩ :=
      exists_lower_weight_matching hF hM.1 hM.2.2 hij' hiM ⟨e, he, hje⟩
    exact (not_lt_of_ge (hmin N ⟨hNF, hcard.trans hM.2.1, hd⟩)) hw
  have hU : U.card = r * k := by
    rw [Finset.card_biUnion hM.2.2]
    simp only [id_eq]
    rw [Finset.sum_const_nat (fun e he ↦ hu e (hM.1 he)), hM.2.1, Nat.mul_comm]
  refine ⟨M, hM.1, hM.2.1, hM.2.2, ?_⟩
  intro e he x hx
  have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨e, he, hx⟩
  have hsub : Finset.Iic x ⊆ U := by
    intro i hi
    exact hdown x hxU i (Finset.mem_Iic.mp hi)
  have hc := Finset.card_le_card hsub
  rw [Fin.card_Iic, hU] at hc
  omega

/-- The finite-core matching equivalence for shifted uniform families. -/
theorem hasMatching_iff_core {F : Finset (Finset (Fin n))}
    (hu : ∀ e ∈ F, e.card = r) (hF : IsShifted F) :
    HasMatching F k ↔ HasMatching (F.filter (fun e ↦ ∀ x ∈ e, x.val < r * k)) k := by
  classical
  constructor
  · intro hm
    obtain ⟨M, hM, hc, hd, hcore⟩ := exists_matching_in_core hu hF hm
    exact ⟨M, (fun e he ↦ Finset.mem_filter.mpr ⟨hM he, hcore e he⟩), hc, hd⟩
  · rintro ⟨M, hM, hc, hd⟩
    exact ⟨M, (fun e he ↦ (Finset.mem_filter.mp (hM he)).1), hc, hd⟩

end EMCBasics
