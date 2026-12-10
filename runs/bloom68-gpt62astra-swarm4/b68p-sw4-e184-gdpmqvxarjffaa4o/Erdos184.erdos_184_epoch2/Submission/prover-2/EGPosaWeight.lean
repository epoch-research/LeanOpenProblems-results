import Submission.EGGlobalDefs

/-! # Weight of the endpoints reachable by Pósa rotations -/

namespace EG

variable {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)}

/-- Sum over the vertices occurring in a list, with each vertex counted once. -/
private noncomputable def pathWeight (E : Finset (Sym2 V)) (l : List V) : ℝ :=
  ∑ v ∈ l.toFinset, vwt E v

private theorem weight_nonneg (v : V) : 0 ≤ vwt E v := by
  unfold vwt
  positivity

private theorem weight_le_one (v : V) : vwt E v ≤ 1 := by
  unfold vwt
  apply (div_le_one (by positivity)).mpr
  have hd : (0 : ℝ) ≤ deg E v := Nat.cast_nonneg _
  nlinarith [sq_nonneg (deg E v : ℝ)]

private theorem weight_mono {S T : Finset V} (hST : S ⊆ T) :
    ∑ v ∈ S, vwt E v ≤ ∑ v ∈ T, vwt E v :=
  Finset.sum_le_sum_of_subset_of_nonneg hST (fun v _ _ ↦ weight_nonneg v)

omit [DecidableEq V] in
private theorem weight_adj_symm {v w : V} (h : adj E v w) : adj E w v := by
  change s(w, v) ∈ E
  rwa [Sym2.eq_swap (a := w) (b := v)]

private theorem pathEdges_subset_of_chain {l : List V} (hc : l.IsChain (adj E)) :
    pathEdges l ⊆ E := by
  match l with
  | [] | [_] => simp [pathEdges]
  | v :: w :: l =>
    rw [pathEdges, Finset.insert_subset_iff]
    obtain ⟨hvw, ht⟩ := List.isChain_cons_cons.mp hc
    exact ⟨hvw, pathEdges_subset_of_chain ht⟩

omit [DecidableEq V] in
private theorem rotated_chain {v z : V} {a b : List V}
    (hc : ((v :: a) ++ z :: b).IsChain (adj E)) (hz : adj E v z) :
    ((v :: a).reverse ++ z :: b).IsChain (adj E) := by
  refine List.IsChain.append ?_ hc.right_of_append ?_
  · exact List.isChain_reverse.mpr (hc.left_of_append.imp fun _ _ h ↦ weight_adj_symm h)
  · simpa only [List.getLast?_reverse, List.head?_cons, Option.mem_some_iff, forall_eq'] using hz

/-- The prefix through the pivot closes to a simple cycle via the allowed rotation edge. -/
private theorem pivot_cycle_light (h : Light E) {v z : V} {a b : List V}
    (ha : a ≠ []) (hz : adj E v z) (hn : ((v :: a) ++ z :: b).Nodup)
    (hc : ((v :: a) ++ z :: b).IsChain (adj E)) :
    pathWeight E ((v :: a) ++ [z]) ≤ 1 := by
  apply h
  · have hn' : (((v :: a) ++ [z]) ++ b).Nodup := by simpa [List.append_assoc] using hn
    exact (List.nodup_append.mp hn').1
  · have hpos := List.length_pos_iff.mpr ha
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · have hclosed : ((v :: a) ++ z :: v :: []).IsChain (adj E) :=
      List.isChain_append_cons_cons.mpr
        ⟨(List.isChain_split.mp hc).1, weight_adj_symm hz, .singleton _⟩
    simpa [cycEdges, List.append_assoc] using pathEdges_subset_of_chain hclosed

private theorem pathWeight_snoc (l : List V) (v : V) :
    pathWeight E (l ++ [v]) ≤ pathWeight E l + 1 := by
  have heq : (l ++ [v]).toFinset = insert v l.toFinset := by simp
  unfold pathWeight
  rw [heq]
  by_cases hv : v ∈ l.toFinset
  · rw [Finset.insert_eq_of_mem hv]
    linarith
  · rw [Finset.sum_insert hv]
    linarith [weight_le_one (E := E) v]

/-- An overweight list has a prefix at the first crossing of weight one. -/
private theorem exists_heavy_prefix {p : List V} (hp : 1 < pathWeight E p) :
    ∃ A B : List V, p = A ++ B ∧ 1 < pathWeight E A ∧ pathWeight E A ≤ 2 := by
  induction p using List.reverseRecOn with
  | nil => norm_num [pathWeight] at hp
  | append_singleton l v ih =>
    by_cases hl : 1 < pathWeight E l
    · obtain ⟨A, B, heq, hA, hA'⟩ := ih hl
      exact ⟨A, B ++ [v], by rw [heq, List.append_assoc], hA, hA'⟩
    · refine ⟨l ++ [v], [], by simp, hp, ?_⟩
      linarith [pathWeight_snoc (E := E) l v]

/-- Once the original prefix `A` weighs more than one, every rotation keeps the suffix
`B` untouched. Indeed, a rotation extending across `A` would yield an overweight cycle. -/
private theorem heavy_prefix_fixed_suffix {p q A B : List V}
    (hn : p.Nodup) (hc : p.IsChain (adj E)) (heq : p = A ++ B)
    (hA : 1 < pathWeight E A) (h : Light E) (hr : Relation.ReflTransGen (Rot E) p q) :
    q.Nodup ∧ q.IsChain (adj E) ∧ ∃ C, A.Perm C ∧ q = C ++ B := by
  induction hr with
  | refl => exact ⟨hn, hc, A, .rfl, heq⟩
  | tail _ step ih =>
    cases step with
    | turn v a z b ha hz =>
      obtain ⟨hn', hc', C, hAC, hsplit⟩ := ih
      have hrev := (List.reverse_perm (v :: a)).symm
      refine ⟨(hrev.append_right _).nodup hn', rotated_chain hc' hz, ?_⟩
      rcases List.append_eq_append_iff.mp hsplit with ⟨t, hC, hzb⟩ | ⟨t, hv, _⟩
      · refine ⟨(v :: a).reverse ++ t, hAC.trans ?_, ?_⟩
        · rw [hC]
          exact hrev.append_right t
        · rw [hzb, List.append_assoc]
      · have hsub : A.toFinset ⊆ ((v :: a) ++ [z]).toFinset := by
          rw [List.toFinset_eq_of_perm A C hAC, hv]
          simp only [List.toFinset_append]
          exact Finset.subset_union_left.trans Finset.subset_union_left
        have hle : pathWeight E A ≤ 1 :=
          (weight_mono hsub).trans (pivot_cycle_light h ha hz hn' hc')
        exact (hA.not_ge hle).elim

/-- If every simple cycle has vertex weight at most one, the endpoints reachable by
rotations of a longest path have total vertex weight at most two. -/
theorem posa_weight {p : List V} (hp : Longest E p) (h : Light E) :
    ∑ v ∈ ends E p, vwt E v ≤ 2 := by
  classical
  by_cases hl : 1 < pathWeight E p
  · obtain ⟨A, B, heq, hA, hA'⟩ := exists_heavy_prefix hl
    suffices hsub : ends E p ⊆ A.toFinset from (weight_mono hsub).trans hA'
    intro x hx
    obtain ⟨t, hr⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨C, hAC, hsplit⟩ := (heavy_prefix_fixed_suffix hp.2.1 hp.2.2.1 heq hA h hr).2.2
    cases C with
    | nil => norm_num [hAC.eq_nil, pathWeight] at hA
    | cons u c =>
      have hxu : x = u := (List.cons.inj hsplit).1
      exact List.mem_toFinset.mpr (hAC.mem_iff.mpr (hxu ▸ List.mem_cons_self))
  · have hsub : ends E p ⊆ p.toFinset := Finset.filter_subset _ _
    have hle : pathWeight E p ≤ 1 := le_of_not_gt hl
    exact (weight_mono hsub).trans (hle.trans (by norm_num))

end EG
