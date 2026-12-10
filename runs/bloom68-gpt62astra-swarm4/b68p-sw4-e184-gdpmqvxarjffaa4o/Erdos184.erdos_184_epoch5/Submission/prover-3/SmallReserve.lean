import Submission.Glue

/-! # Completing a cycle/edge decomposition with a small vertex reserve

If every residual edge meets `R`, the cut `R`–`Rᶜ` is bipartite and deleting the
cut leaves a graph supported on `R`. In particular, edges at reserve vertices
already used in previous pieces need not be put back.
-/

open SimpleGraph

namespace Erdos184.Highmin

variable {V : Type*}

/-- If `R` meets every edge of `H`, removing its cut leaves no support outside `R`. -/
theorem residual_cut_support (H : SimpleGraph V) (R : Set V)
    (htouch : ∀ ⦃u v⦄, H.Adj u v → u ∈ R ∨ v ∈ R) :
    (H \ H.between R Rᶜ).support ⊆ R := by
  intro u hu
  obtain ⟨v, hv⟩ := (SimpleGraph.mem_support _).mp hu
  obtain ⟨huv, hnot⟩ := (SimpleGraph.sdiff_adj ..).mp hv
  by_contra huR
  exact hnot ⟨huv, Or.inr ⟨huR, (htouch huv).resolve_left huR⟩⟩

set_option exponentiation.threshold 1000 in
/-- At the thousandth-power scale, the entire dyadic cost of the reserve is at
most four times the lower scale bound, including the case `k = 2`. -/
theorem small_reserve_dyadic_cost {k r : ℕ} (hk : 2 ≤ k) (hr : r ≤ k ^ 992) :
    (r.log2 + 2) * r ≤ 4 * k ^ 1000 := by
  have hlog (j : ℕ) (hj : k ≤ 2 ^ j) : r.log2 ≤ j * 992 := by
    have h : r ≤ 2 ^ (j * 992) := calc
      r ≤ k ^ 992 := hr
      _ ≤ (2 ^ j) ^ 992 := Nat.pow_le_pow_left hj _
      _ = _ := (pow_mul (2 : ℕ) j 992).symm
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right h).trans_eq (Nat.log_pow Nat.one_lt_two _)
  have hfactor : r.log2 + 2 ≤ 4 * k ^ 8 := by
    rcases eq_or_lt_of_le hk with h | hk'
    · subst k
      have h := hlog 1 (by decide)
      omega
    · have h₇ : 2187 ≤ k ^ 7 := Nat.pow_le_pow_left (Nat.succ_le_of_lt hk') 7
      have h := hlog k Nat.lt_two_pow_self.le
      calc
        r.log2 + 2 ≤ 994 * k := by omega
        _ ≤ (4 * k ^ 7) * k := Nat.mul_le_mul_right _ (by omega)
        _ = 4 * k ^ 8 := by rw [Nat.mul_assoc, ← Nat.pow_succ]
  calc
    (r.log2 + 2) * r ≤ (4 * k ^ 8) * k ^ 992 := Nat.mul_le_mul hfactor hr
    _ = 4 * k ^ 1000 := by rw [Nat.mul_assoc, ← Nat.pow_add]

variable [Fintype V]

/-- Cost of splitting a graph at a vertex cover: one bipartite cut on `V`,
followed by the dyadic decomposition on the induced support in `R`. -/
theorem residual_bound_of_cover (H : SimpleGraph V) (R : Finset V)
    (htouch : ∀ ⦃u v⦄, H.Adj u v → u ∈ R ∨ v ∈ R) :
    Core.Bound H (2 * Fintype.card V + (R.card.log2 + 2) * R.card) := by
  let s : Set V := R
  have hcut : Core.Bound (H.between s sᶜ) (2 * Fintype.card V) := by
    simpa only [Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card] using
      (Core.between_bound H (disjoint_compl_right : Disjoint s sᶜ))
  have hin : Core.Bound (H \ H.between s sᶜ) ((R.card.log2 + 2) * R.card) := by
    simpa only [s, Set.ncard_coe_finset] using
      (Core.dyadic_bound_of_support_subset _ (residual_cut_support H s htouch))
  exact hcut.of_sdiff hin between_le

/-- A residual graph on at most `N` vertices whose edges all hit a reserve of
size `≤ k^992` costs at most `6*N` pieces. No upper bound on `N` is needed. -/
theorem small_residual_bound (H : SimpleGraph V) (R : Finset V) {k N : ℕ}
    (hN : Fintype.card V ≤ N) (hk : 2 ≤ k) (hscale : k ^ 1000 ≤ N)
    (hsize : R.card ≤ k ^ 992) (htouch : ∀ ⦃u v⦄, H.Adj u v → u ∈ R ∨ v ∈ R) :
    Core.Bound H (6 * N) := by
  apply (residual_bound_of_cover H R htouch).mono
  have := small_reserve_dyadic_cost hk hsize
  omega

/-- Extend a decomposition of `A ≤ G` which covers every edge outside `R`,
without reusing any reserve edges that `A` already contains. -/
theorem finish_small_reserve {G A : SimpleGraph V} (R : Finset V) {a k N : ℕ}
    (hA : Core.Bound A a) (hAG : A ≤ G)
    (hcovered : ∀ ⦃u v⦄, G.Adj u v → u ∉ R → v ∉ R → A.Adj u v)
    (hN : Fintype.card V ≤ N) (hk : 2 ≤ k) (hscale : k ^ 1000 ≤ N) (hsize : R.card ≤ k ^ 992) :
    Core.Bound G (a + 6 * N) := by
  apply hA.of_sdiff _ hAG
  apply small_residual_bound _ R hN hk hscale hsize
  intro u v h
  by_cases hu : u ∈ R
  · exact Or.inl hu
  · exact Or.inr (by_contra fun hv ↦ h.2 (hcovered h.1 hu hv))

open scoped Classical in
/-- Explicit-family version: every supplied piece of `T` belongs to the final
family `D`, not merely to a subgraph for which a bound is known. -/
theorem finish_small_reserve_family (G : SimpleGraph V) (R : Finset V)
    (T : Finset (Finset (Sym2 V))) (hgood : ∀ t ∈ T, Core.Good G t)
    (hdis : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint s t)
    (hcovered : ∀ ⦃u v⦄, G.Adj u v → u ∉ R → v ∉ R → s(u, v) ∈ T.biUnion id)
    {k N : ℕ} (hN : Fintype.card V ≤ N) (hk : 2 ≤ k) (hscale : k ^ 1000 ≤ N)
    (hsize : R.card ≤ k ^ 992) :
    ∃ D : Finset (Finset (Sym2 V)), T ⊆ D ∧ (∀ t ∈ D, Core.Good G t) ∧
      (∀ s ∈ D, ∀ t ∈ D, s ≠ t → Disjoint s t) ∧ D.biUnion id = G.edgeFinset ∧
      D.card ≤ T.card + 6 * N := by
  let E := T.biUnion id
  let H := G.deleteEdges (E : Set (Sym2 V))
  have hHG : H ≤ G := G.deleteEdges_le _
  have hbound : Core.Bound H (6 * N) := by
    apply small_residual_bound H R hN hk hscale hsize
    intro u v huv
    obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp huv
    by_cases hu : u ∈ R
    · exact Or.inl hu
    · exact Or.inr (by_contra fun hv ↦ hnot (hcovered hadj hu hv))
  obtain ⟨U, hgoodU, hdisU, hcovU, hcnt⟩ := hbound
  have hU : U.biUnion id = G.edgeFinset \ E := by
    rw [hcovU]
    ext e
    simp only [mem_edgeFinset, H, edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff]
  have hE : E ⊆ G.edgeFinset := by
    apply Finset.biUnion_subset.mpr
    intro t ht
    rcases hgood t ht with ⟨e, he, rfl⟩ | ⟨x, p, _, rfl⟩
    · exact Finset.singleton_subset_iff.mpr he
    · exact fun e he ↦ mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have cross {s t} (hs : s ∈ T) (ht : t ∈ U) : Disjoint s t := by
    have ht' : t ⊆ G.edgeFinset \ E := by rw [← hU]; exact Finset.subset_biUnion_of_mem id ht
    exact disjoint_sdiff_self_right.mono (Finset.subset_biUnion_of_mem id hs : s ⊆ E) ht'
  refine ⟨T ∪ U, Finset.subset_union_left, ?_, ?_, ?_, (Finset.card_union_le ..).trans
    (Nat.add_le_add_left hcnt _)⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact hgood t ht
    · rcases hgoodU t ht with ⟨e, he, rfl⟩ | ⟨x, p, hp, rfl⟩
      · simp only [mem_edgeFinset] at he
        exact Or.inl ⟨e, mem_edgeFinset.mpr (edgeSet_mono hHG he), rfl⟩
      · exact Or.inr ⟨x, p.mapLe hHG, hp.mapLe hHG, by rw [Walk.edges_mapLe_eq_edges]⟩
  · intro s hs t ht hne
    rcases Finset.mem_union.mp hs with hs | hs <;> rcases Finset.mem_union.mp ht with ht | ht
    · exact hdis s hs t ht hne
    · exact cross hs ht
    · exact (cross ht hs).symm
    · exact hdisU s hs t ht hne
  · rw [Finset.union_biUnion, hU]
    exact Finset.union_sdiff_of_subset hE

end Erdos184.Highmin
