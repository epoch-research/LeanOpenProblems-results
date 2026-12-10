import Submission.Shifting

/-!
# Universal cores and the blocker lift

For an `r`-uniform family `F` on `Fin n`, its universal cores are the
`(r - 1)`-sets whose every one-vertex extension belongs to `F`. The blocker
lift retains the old edges and joins every universal core to a new last
vertex. When `r, k > 0` and `r * k ≤ n`, this preserves `k`-matching-freeness
and has exactly `F.ncard + (universalCores F r).ncard` edges.

For a shifted family, the last link is contained in the universal cores of
its last deletion. Inclusion-maximal admissible shifted families have
equality. These are structural statements only: no general shadow
inequality or Erdős matching upper bound is asserted here.
-/

namespace ErdosMatching

/-- The universal `(r - 1)`-cores of `F`: every extension by a vertex outside
the core is an edge of `F`. -/
def universalCores {α : Type*} (F : Set (Set α)) (r : ℕ) : Set (Set α) :=
  {S | S.ncard = r - 1 ∧ ∀ x ∉ S, insert x S ∈ F}

@[simp]
theorem mem_universalCores {α : Type*} {F : Set (Set α)} {r : ℕ} {S : Set α} :
    S ∈ universalCores F r ↔ S.ncard = r - 1 ∧ ∀ x ∉ S, insert x S ∈ F := Iff.rfl

theorem universalCores_uniform {α : Type*} (F : Set (Set α)) (r : ℕ) :
    Uniform (universalCores F r) (r - 1) := fun _ hS => hS.1

/-- Keep the old edges and adjoin the new last vertex to every universal core. -/
def blockerLift {n : ℕ} (F : Set (Set (Fin n))) (r : ℕ) :
    Set (Set (Fin (n + 1))) :=
  Set.image (Set.image Fin.castSucc) F ∪
    (fun S => insert (Fin.last n) (Fin.castSucc '' S)) '' universalCores F r

/-- Deleting the new vertex recovers exactly the original family. -/
@[simp]
theorem lastDeletion_blockerLift {n r : ℕ} (F : Set (Set (Fin n))) :
    lastDeletion (blockerLift F r) = F := by
  ext S
  constructor
  · rintro (⟨T, hT, hTS⟩ | ⟨T, _, hTS⟩)
    · exact Shifting.image_castSucc_injective n hTS ▸ hT
    · have hlast : Fin.last n ∈ Fin.castSucc '' S := by
        rw [← hTS]
        exact Set.mem_insert _ _
      exact (Shifting.last_notMem_image_castSucc S hlast).elim
  · intro hS
    exact Or.inl ⟨S, hS, rfl⟩

/-- The new vertex has precisely the universal cores as its link. -/
@[simp]
theorem lastLink_blockerLift {n r : ℕ} (F : Set (Set (Fin n))) :
    lastLink (blockerLift F r) = universalCores F r := by
  ext S
  constructor
  · rintro (⟨T, _, hTS⟩ | ⟨T, hT, hTS⟩)
    · have hlast : Fin.last n ∈ Fin.castSucc '' T := by
        rw [hTS]
        exact Set.mem_insert _ _
      exact (Shifting.last_notMem_image_castSucc T hlast).elim
    · exact Shifting.insert_last_image_injective n hTS ▸ hT
  · intro hS
    exact Or.inr ⟨S, hS, rfl⟩

/-- Positive uniformity is preserved by the blocker lift. -/
theorem Uniform.blockerLift {n r : ℕ} {F : Set (Set (Fin n))}
    (hU : Uniform F r) (hr : 0 < r) : Uniform (blockerLift F r) r := by
  rintro e (⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩)
  · rw [Set.ncard_image_of_injective _ (Fin.castSucc_injective n)]
    exact hU S hS
  · rw [Set.ncard_insert_of_notMem (Shifting.last_notMem_image_castSucc S),
      Set.ncard_image_of_injective _ (Fin.castSucc_injective n), hS.1,
      Nat.sub_add_cancel hr]

/-- The old edges and the new-vertex edges contribute without overlap. -/
@[simp]
theorem blockerLift_ncard {n : ℕ} (F : Set (Set (Fin n))) (r : ℕ) :
    (blockerLift F r).ncard = F.ncard + (universalCores F r).ncard := by
  rw [ncard_lastDeletion_add_lastLink, lastDeletion_blockerLift, lastLink_blockerLift]

namespace BlockerLift

/-- Deletion restricts a matching to its old edges. -/
lemma pairwiseDisjoint_lastDeletion {n : ℕ} {M : Set (Set (Fin (n + 1)))}
    (hD : M.PairwiseDisjoint id) : (lastDeletion M).PairwiseDisjoint id := by
  intro S hS T hT hST
  apply (Set.disjoint_image_iff (Fin.castSucc_injective n)).mp
  exact hD hS hT (fun h => hST (Shifting.image_castSucc_injective n h))

/-- At most one edge of a matching can contain the last vertex. -/
lemma lastLink_eq_singleton {n : ℕ} {M : Set (Set (Fin (n + 1)))}
    (hD : M.PairwiseDisjoint id) {S : Set (Fin n)} (hS : S ∈ lastLink M) :
    lastLink M = {S} := by
  apply Set.Subset.antisymm
  · intro T hT
    apply Set.mem_singleton_iff.mpr
    apply Shifting.insert_last_image_injective n
    by_contra hne
    exact Set.disjoint_left.mp (hD hT hS hne) (Set.mem_insert _ _) (Set.mem_insert _ _)
  · exact Set.singleton_subset_iff.mpr hS

/-- The core of the edge through the last vertex avoids all old matching edges. -/
lemma disjoint_lastLink_sUnion_lastDeletion {n : ℕ} {M : Set (Set (Fin (n + 1)))}
    (hD : M.PairwiseDisjoint id) {S : Set (Fin n)} (hS : S ∈ lastLink M) :
    Disjoint S (⋃₀ lastDeletion M) := by
  apply Set.disjoint_sUnion_right.mpr
  intro T hT
  apply Set.disjoint_left.mpr
  intro x hxS hxT
  have hne : insert (Fin.last n) (Fin.castSucc '' S) ≠ Fin.castSucc '' T := by
    intro heq
    apply Shifting.last_notMem_image_castSucc T
    rw [← heq]
    exact Set.mem_insert _ _
  exact Set.disjoint_left.mp (hD hS hT hne)
    (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hxS))
    (Set.mem_image_of_mem _ hxT)

/-- A universal core disjoint from a `(k - 1)`-matching completes it to a
`k`-matching. Its union with the old edges uses exactly `r * k - 1` vertices,
so the threshold `r * k ≤ n` leaves an old vertex available. -/
lemma core_completes_matching {n r k : ℕ} {F N : Set (Set (Fin n))}
    (hU : Uniform F r) (hr : 0 < r) (hn : r * k ≤ n)
    (hNF : N ⊆ F) (hNk : N.ncard + 1 = k) (hD : N.PairwiseDisjoint id)
    {S : Set (Fin n)} (hS : S ∈ universalCores F r) (hSD : Disjoint S (⋃₀ N)) :
    ∃ P ⊆ F, P.ncard = k ∧ P.PairwiseDisjoint id := by
  have hUN : Uniform N r := fun e he => hU e (hNF he)
  have hcount : (S ∪ ⋃₀ N).ncard + 1 = r * k := by
    rw [Set.ncard_union_eq hSD, hS.1, hUN.ncard_sUnion hD, ← hNk]
    calc
      r - 1 + r * N.ncard + 1 = (r - 1 + 1) + r * N.ncard := by omega
      _ = r * (N.ncard + 1) := by rw [Nat.sub_add_cancel hr]; ring
  have hlt : (S ∪ ⋃₀ N).ncard < (Set.univ : Set (Fin n)).ncard := by
    rw [Set.ncard_univ, Nat.card_fin]
    omega
  obtain ⟨x, _, hx⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt
  have hxS : x ∉ S := fun h => hx (Or.inl h)
  have hxN : x ∉ ⋃₀ N := fun h => hx (Or.inr h)
  have heD : ∀ e ∈ N, Disjoint (insert x S) e := by
    intro e he
    apply Set.disjoint_insert_left.mpr
    exact ⟨fun h => hxN (Set.mem_sUnion.mpr ⟨e, he, h⟩),
      (Set.disjoint_sUnion_right.mp hSD) e he⟩
  have heN : insert x S ∉ N := by
    intro he
    exact Set.disjoint_left.mp (heD _ he) (Set.mem_insert _ _) (Set.mem_insert _ _)
  refine ⟨insert (insert x S) N, Set.insert_subset (hS.2 x hxS) hNF, ?_, ?_⟩
  · rw [Set.ncard_insert_of_notMem heN, hNk]
  · exact hD.insert_of_notMem heN heD

end BlockerLift

/-- The blocker lift creates no forbidden matching. In a hypothetical matching,
either every edge is old, or its unique new-vertex edge supplies a universal
core which can be completed using a fresh old vertex. -/
theorem MatchingFree.blockerLift {n r k : ℕ} {F : Set (Set (Fin n))}
    (hM : MatchingFree F k) (hU : Uniform F r) (hr : 0 < r)
    (hn : r * k ≤ n) : MatchingFree (ErdosMatching.blockerLift F r) k := by
  classical
  rintro ⟨M, hML, hMk, hD⟩
  have hNF : ErdosMatching.lastDeletion M ⊆ F := by
    intro e he
    have h : e ∈ ErdosMatching.lastDeletion (ErdosMatching.blockerLift F r) := hML he
    simpa only [lastDeletion_blockerLift] using h
  have hND := BlockerLift.pairwiseDisjoint_lastDeletion hD
  by_cases hL : (lastLink M).Nonempty
  · obtain ⟨S, hS⟩ := hL
    have hSK : S ∈ universalCores F r := by
      have h : S ∈ lastLink (ErdosMatching.blockerLift F r) := hML hS
      simpa only [lastLink_blockerLift] using h
    have hNk : (ErdosMatching.lastDeletion M).ncard + 1 = k := by
      have h := ncard_lastDeletion_add_lastLink M
      rw [BlockerLift.lastLink_eq_singleton hD hS, Set.ncard_singleton, hMk] at h
      exact h.symm
    exact hM (BlockerLift.core_completes_matching hU hr hn hNF hNk hND hSK
      (BlockerLift.disjoint_lastLink_sUnion_lastDeletion hD hS))
  · have hLempty : lastLink M = ∅ := Set.not_nonempty_iff_eq_empty.mp hL
    have hNk : (ErdosMatching.lastDeletion M).ncard = k := by
      have h := ncard_lastDeletion_add_lastLink M
      simpa only [hLempty, Set.ncard_empty, Nat.add_zero, hMk] using h.symm
    exact hM ⟨ErdosMatching.lastDeletion M, hNF, hNk, hND⟩

/-- The lift is admissible and its gain is exactly the number of universal cores.
The matching preservation theorem in fact does not need a separate `k > 0`
assumption. -/
theorem blockerLift_admissible {n r k : ℕ} {F : Set (Set (Fin n))}
    (hU : Uniform F r) (hM : MatchingFree F k) (hr : 0 < r) (hn : r * k ≤ n) :
    Uniform (blockerLift F r) r ∧ MatchingFree (blockerLift F r) k ∧
      (blockerLift F r).ncard = F.ncard + (universalCores F r).ncard :=
  ⟨hU.blockerLift hr, hM.blockerLift hU hr hn, blockerLift_ncard F r⟩

/-- Shiftedness makes every last-link edge a universal core of the deletion.
Neither matching-freeness nor a vertex threshold is needed for this inclusion. -/
theorem Shifted.lastLink_subset_universalCores {n r : ℕ}
    {G : Set (Set (Fin (n + 1)))} (hS : Shifted G) (hU : Uniform G r) :
    lastLink G ⊆ universalCores (lastDeletion G) r := by
  intro S hSL
  refine ⟨hU.lastLink S hSL, ?_⟩
  intro x hx
  change Fin.castSucc '' insert x S ∈ G
  rw [Set.image_insert_eq]
  apply hS.insert_mem_of_mem_lastLink hSL
  simpa only [Set.mem_image, Fin.castSucc_inj, exists_eq_right] using hx

/-- A shifted uniform family is contained in the blocker lift of its deletion. -/
theorem Shifted.subset_blockerLift_lastDeletion {n r : ℕ}
    {G : Set (Set (Fin (n + 1)))} (hS : Shifted G) (hU : Uniform G r) :
    G ⊆ blockerLift (lastDeletion G) r := by
  intro e he
  by_cases hlast : Fin.last n ∈ e
  · have heq : insert (Fin.last n) (Fin.castSucc '' (Fin.castSucc ⁻¹' e)) = e := by
      rw [Shifting.image_preimage_castSucc, Set.insert_sdiff_self_of_mem hlast]
    have hL : Fin.castSucc ⁻¹' e ∈ lastLink G := by
      change insert (Fin.last n) (Fin.castSucc '' (Fin.castSucc ⁻¹' e)) ∈ G
      rwa [heq]
    exact Or.inr ⟨Fin.castSucc ⁻¹' e, hS.lastLink_subset_universalCores hU hL, heq⟩
  · have heq : Fin.castSucc '' (Fin.castSucc ⁻¹' e) = e := by
      rw [Shifting.image_preimage_castSucc, Set.sdiff_singleton_eq_self hlast]
    have hD : Fin.castSucc ⁻¹' e ∈ lastDeletion G := by
      change Fin.castSucc '' (Fin.castSucc ⁻¹' e) ∈ G
      rwa [heq]
    exact Or.inl ⟨Fin.castSucc ⁻¹' e, hD, heq⟩

/-- An inclusion-maximal admissible shifted family is the full blocker lift of
its last deletion. Maximality is among all uniform, matching-free supersets,
not merely among shifted supersets. The threshold concerns the `n` old vertices. -/
theorem Shifted.blockerLift_lastDeletion_eq_of_maximal {n r k : ℕ}
    {G : Set (Set (Fin (n + 1)))} (hS : Shifted G)
    (hU : Uniform G r) (hM : MatchingFree G k) (hr : 0 < r) (hn : r * k ≤ n)
    (hmax : ∀ G' : Set (Set (Fin (n + 1))),
      Uniform G' r → MatchingFree G' k → G ⊆ G' → G' = G) :
    blockerLift (lastDeletion G) r = G := by
  exact hmax _ (hU.lastDeletion.blockerLift hr)
    (hM.lastDeletion.blockerLift hU.lastDeletion hr hn)
    (hS.subset_blockerLift_lastDeletion hU)

/-- In a maximal admissible shifted family, every universal core of the deletion
occurs in the last link. -/
theorem Shifted.lastLink_eq_universalCores_of_maximal {n r k : ℕ}
    {G : Set (Set (Fin (n + 1)))} (hS : Shifted G)
    (hU : Uniform G r) (hM : MatchingFree G k) (hr : 0 < r) (hn : r * k ≤ n)
    (hmax : ∀ G' : Set (Set (Fin (n + 1))),
      Uniform G' r → MatchingFree G' k → G ⊆ G' → G' = G) :
    lastLink G = universalCores (lastDeletion G) r := by
  have heq := hS.blockerLift_lastDeletion_eq_of_maximal hU hM hr hn hmax
  calc
    lastLink G = lastLink (blockerLift (lastDeletion G) r) := congrArg lastLink heq.symm
    _ = universalCores (lastDeletion G) r := lastLink_blockerLift _

/-- The exact deletion/core edge count for a maximal admissible shifted family. -/
theorem Shifted.ncard_eq_deletion_add_universalCores_of_maximal {n r k : ℕ}
    {G : Set (Set (Fin (n + 1)))} (hS : Shifted G)
    (hU : Uniform G r) (hM : MatchingFree G k) (hr : 0 < r) (hn : r * k ≤ n)
    (hmax : ∀ G' : Set (Set (Fin (n + 1))),
      Uniform G' r → MatchingFree G' k → G ⊆ G' → G' = G) :
    G.ncard = (lastDeletion G).ncard + (universalCores (lastDeletion G) r).ncard := by
  rw [ncard_lastDeletion_add_lastLink,
    hS.lastLink_eq_universalCores_of_maximal hU hM hr hn hmax]

/-- Above the old-vertex threshold, some extremizer on `Fin (n + 1)` is a
blocker lift. Thus its size is exactly the deletion/core objective on `Fin n`. -/
theorem exists_blockerLift_maximum {n r k : ℕ}
    (hr : 0 < r) (hk : 0 < k) (hn : r * k ≤ n) :
    ∃ F : Set (Set (Fin n)), Uniform F r ∧ MatchingFree F k ∧
      Shifted (blockerLift F r) ∧
      F.ncard + (universalCores F r).ncard = maximum (n + 1) r k := by
  obtain ⟨G, hU, hM, hS, hcard⟩ := maximum_attained_shifted (n + 1) r hk
  have hmax : ∀ G' : Set (Set (Fin (n + 1))),
      Uniform G' r → MatchingFree G' k → G ⊆ G' → G' = G := by
    intro G' hU' hM' hGG'
    symm
    apply Set.eq_of_subset_of_ncard_le hGG'
    rw [hcard]
    exact ncard_le_maximum hU' hM'
  have heq := hS.blockerLift_lastDeletion_eq_of_maximal hU hM hr hn hmax
  refine ⟨lastDeletion G, hU.lastDeletion, hM.lastDeletion, ?_, ?_⟩
  · rwa [heq]
  · rw [← blockerLift_ncard, heq, hcard]

/-- Exact structural reduction of any upper bound to the deletion/core objective.
This is an equivalence, not a claim that this objective satisfies any particular
shadow inequality or conjectural numerical bound. -/
theorem maximum_succ_le_iff_universalCores {n r k b : ℕ}
    (hr : 0 < r) (hk : 0 < k) (hn : r * k ≤ n) :
    maximum (n + 1) r k ≤ b ↔
      ∀ F : Set (Set (Fin n)), Uniform F r → MatchingFree F k →
        F.ncard + (universalCores F r).ncard ≤ b := by
  constructor
  · intro h F hU hM
    have hle := (ncard_le_maximum (hU.blockerLift hr) (hM.blockerLift hU hr hn)).trans h
    simpa only [blockerLift_ncard] using hle
  · intro h
    obtain ⟨F, hU, hM, _, hcard⟩ := exists_blockerLift_maximum hr hk hn
    rw [← hcard]
    exact h F hU hM

end ErdosMatching
