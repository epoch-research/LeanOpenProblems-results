import Submission.Shifting

/-!
# Deletion and link in a shifted uniform family

The largest-vertex deletion/link recurrence for the exact admissible edge-count
predicate. The link proof assigns distinct unused vertices to the edges of an
alleged matching, then uses downward singleton shifts. We also give the exact
rank-one value. This file does not import `Submission.Spec`.
-/

namespace Erdos1020.Shifting

variable {n r k : ℕ}

/-- A finite uniform matching-free family is an admissible hypergraph, retaining
all ambient vertices (including isolated ones). -/
theorem card_mem_admissibleEdgeCounts_of_uniform_matchingFree
    (F : Finset (Finset (Fin n))) (hu : Uniform r F) (hm : MatchingFree k F) :
    F.card ∈ Erdos1020.admissibleEdgeCounts n r k := by
  classical
  let H : Hypergraph (Fin n) :=
    { vertexSet := Set.univ
      edgeSet := (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) '' (F : Set _)
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  refine ⟨H, rfl, ?_, ?_, ?_⟩
  · rintro e ⟨s, hs, rfl⟩
    simpa only [Set.ncard_coe_finset] using hu s hs
  · rintro ⟨M, hM, hc, hd⟩
    let G : Hypergraph (Fin n) :=
      { vertexSet := Set.univ
        edgeSet := M
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    apply hm
    refine ⟨edgeFamily G, ?_, (card_edgeFamily G).trans hc, ?_⟩
    · intro s hs
      obtain ⟨t, ht, hts⟩ := hM (mem_edgeFamily.mp hs)
      exact Finset.coe_injective hts ▸ ht
    · intro a ha b hb hab
      exact Finset.disjoint_coe.mp (hd (mem_edgeFamily.mp ha) (mem_edgeFamily.mp hb)
        (fun h ↦ hab (Finset.coe_injective h)))
  · change ((fun s : Finset (Fin n) ↦ (s : Set (Fin n))) '' (F : Set _)).ncard = _
    rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

/-- Reverse bridge from a finite family to the supremum in the problem. -/
theorem card_le_sSup_of_uniform_matchingFree
    (F : Finset (Finset (Fin n))) (hu : Uniform r F) (hm : MatchingFree k F) :
    F.card ≤ sSup (Erdos1020.admissibleEdgeCounts n r k) :=
  le_csSup (Erdos1020.admissibleEdgeCounts_bddAbove n r k)
    (card_mem_admissibleEdgeCounts_of_uniform_matchingFree F hu hm)

/-- Include the first `n` vertices into `Fin (n+1)`. -/
def liftEdge (s : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  s.image Fin.castSucc

lemma liftEdge_injective : Function.Injective (@liftEdge n) :=
  Finset.image_injective (Fin.castSucc_injective n)

@[simp] lemma card_liftEdge (s : Finset (Fin n)) : (liftEdge s).card = s.card :=
  Finset.card_image_of_injective s (Fin.castSucc_injective n)

@[simp] lemma castSucc_mem_liftEdge (s : Finset (Fin n)) (i : Fin n) :
    i.castSucc ∈ liftEdge s ↔ i ∈ s := by
  simp [liftEdge]

@[simp] lemma last_notMem_liftEdge (s : Finset (Fin n)) :
    Fin.last n ∉ liftEdge s := by
  simp [liftEdge]

lemma disjoint_liftEdge {s t : Finset (Fin n)} :
    Disjoint (liftEdge s) (liftEdge t) ↔ Disjoint s t :=
  Finset.disjoint_image (Fin.castSucc_injective n)

/-- Adjoin the largest vertex to a lifted edge. -/
def withLast (s : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (liftEdge s)

@[simp] lemma erase_last_withLast (s : Finset (Fin n)) :
    (withLast s).erase (Fin.last n) = liftEdge s := by
  simp [withLast]

@[simp] lemma card_withLast (s : Finset (Fin n)) :
    (withLast s).card = s.card + 1 := by
  simp [withLast]

lemma withLast_injective : Function.Injective (@withLast n) := by
  intro s t h
  apply liftEdge_injective
  simpa only [erase_last_withLast] using congrArg (fun e ↦ e.erase (Fin.last n)) h

/-- Erase the largest vertex and relabel the remaining vertices. -/
def lowerEdge (s : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ i.castSucc ∈ s)

@[simp] lemma liftEdge_lowerEdge (s : Finset (Fin (n + 1))) :
    liftEdge (lowerEdge s) = s.erase (Fin.last n) := by
  ext x
  rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
  · simp [lowerEdge]
  · simp

/-- Largest-vertex deletion, already relabelled onto `Fin n`. -/
def deletion (F : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun s ↦ liftEdge s ∈ F)

/-- Largest-vertex link, already relabelled onto `Fin n`. -/
def link (F : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun s ↦ withLast s ∈ F)

@[simp] lemma mem_deletion {F : Finset (Finset (Fin (n + 1)))} {s : Finset (Fin n)} :
    s ∈ deletion F ↔ liftEdge s ∈ F := by simp [deletion]

@[simp] lemma mem_link {F : Finset (Finset (Fin (n + 1)))} {s : Finset (Fin n)} :
    s ∈ link F ↔ withLast s ∈ F := by simp [link]

/-- The two relabelled families partition the original edges by largest-vertex membership. -/
theorem card_deletion_add_card_link (F : Finset (Finset (Fin (n + 1)))) :
    (deletion F).card + (link F).card = F.card := by
  classical
  have hD : (deletion F).image liftEdge = F.filter (fun s ↦ Fin.last n ∉ s) := by
    ext s
    constructor
    · rintro hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_filter.mpr ⟨mem_deletion.mp ht, last_notMem_liftEdge t⟩
    · intro hs
      obtain ⟨hsF, hs⟩ := Finset.mem_filter.mp hs
      have heq : liftEdge (lowerEdge s) = s := by simp [hs]
      exact Finset.mem_image.mpr ⟨lowerEdge s, mem_deletion.mpr (heq.symm ▸ hsF), heq⟩
  have hL : (link F).image withLast = F.filter (fun s ↦ Fin.last n ∈ s) := by
    ext s
    constructor
    · intro hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_filter.mpr ⟨mem_link.mp ht, Finset.mem_insert_self _ _⟩
    · intro hs
      obtain ⟨hsF, hs⟩ := Finset.mem_filter.mp hs
      have heq : withLast (lowerEdge s) = s := by
        rw [withLast, liftEdge_lowerEdge, Finset.insert_erase hs]
      exact Finset.mem_image.mpr ⟨lowerEdge s, mem_link.mpr (heq.symm ▸ hsF), heq⟩
  calc
    (deletion F).card + (link F).card =
        ((deletion F).image liftEdge).card + ((link F).image withLast).card := by
      rw [Finset.card_image_of_injective _ liftEdge_injective,
        Finset.card_image_of_injective _ withLast_injective]
    _ = F.card := by
      rw [hD, hL, Nat.add_comm]
      exact Finset.card_filter_add_card_filter_not _

theorem Uniform.deletion {F : Finset (Finset (Fin (n + 1)))}
    (hu : Uniform r F) : Uniform r (deletion F) := by
  intro s hs
  simpa only [card_liftEdge] using hu _ (mem_deletion.mp hs)

theorem Uniform.link {F : Finset (Finset (Fin (n + 1)))}
    (hu : Uniform (r + 1) F) : Uniform r (link F) := by
  intro s hs
  have h := hu _ (mem_link.mp hs)
  rw [card_withLast] at h
  omega

theorem MatchingFree.deletion {F : Finset (Finset (Fin (n + 1)))}
    (hm : MatchingFree k F) : MatchingFree k (deletion F) := by
  classical
  rintro ⟨M, hM, hc, hd⟩
  apply hm
  refine ⟨M.image liftEdge, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact mem_deletion.mp (hM ht)
  · rw [Finset.card_image_of_injective _ liftEdge_injective, hc]
  · intro a ha b hb hab
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    exact disjoint_liftEdge.mpr (hd hs ht (fun h ↦ hab (congrArg liftEdge h)))

/-- A matching in the link can be extended to one in the shifted family.
There are at least `k` vertices outside the union of its `k` link edges. Assign
these vertices injectively to the edges; retain the original edge if assigned
the last vertex, and otherwise shift the last vertex down to the assigned one. -/
theorem MatchingFree.link {F : Finset (Finset (Fin (n + 1)))}
    (hm : MatchingFree k F) (hu : Uniform (r + 2) F) (hs : Shifted F)
    (hn : (r + 2) * k ≤ n + 1) : MatchingFree k (link F) := by
  classical
  rintro ⟨M, hM, hc, hd⟩
  have huL : Uniform (r + 1) (Shifting.link F) := hu.link
  let U : Finset (Fin (n + 1)) := M.biUnion liftEdge
  let V : Finset (Fin (n + 1)) := Finset.univ \ U
  have hU : U.card ≤ k * (r + 1) := by
    calc
      U.card ≤ M.card * (r + 1) := Finset.card_biUnion_le_card_mul M liftEdge (r + 1)
        (fun s hs ↦ by rw [card_liftEdge, huL s (hM hs)])
      _ = k * (r + 1) := by rw [hc]
  have hV : k ≤ V.card := by
    have hv : V.card = n + 1 - U.card := by
      simp [V, Finset.card_sdiff_of_subset (Finset.subset_univ U)]
    have hmul : (r + 2) * k = k * (r + 1) + k := by ring
    omega
  obtain ⟨f⟩ : Nonempty (↥M ↪ ↥V) :=
    Function.Embedding.nonempty_of_card_le (by simpa [hc] using hV)
  let v : ↥M → Fin (n + 1) := fun s ↦ (f s).val
  have hv_inj : Function.Injective v := by
    intro s t h
    exact f.injective (Subtype.ext h)
  have hv_not : ∀ (s : ↥M) t, t ∈ M → v s ∉ liftEdge t := by
    intro s t ht hmem
    exact (Finset.mem_sdiff.mp (f s).property).2 (Finset.mem_biUnion.mpr ⟨t, ht, hmem⟩)
  let E : ↥M → Finset (Fin (n + 1)) := fun s ↦ insert (v s) (liftEdge s.val)
  have hEF : ∀ s, E s ∈ F := by
    intro s
    have heF : withLast s.val ∈ F := mem_link.mp (hM s.property)
    by_cases he : v s = Fin.last n
    · simpa only [E, he, withLast] using heF
    · have hmiss : v s ∉ withLast s.val := by
        simpa only [withLast, Finset.mem_insert, not_or] using
          And.intro he (hv_not s s.val s.property)
      simpa only [erase_last_withLast, E] using
        hs (v s) (Fin.last n) (Fin.lt_last_iff_ne_last.mpr he)
          (withLast s.val) heF (Finset.mem_insert_self _ _) hmiss
  have hEd : Pairwise (fun s t ↦ Disjoint (E s) (E t)) := by
    intro s t hst
    have hval : s.val ≠ t.val := fun h ↦ hst (Subtype.ext h)
    dsimp only [E]
    rw [Finset.disjoint_insert_left, Finset.mem_insert, not_or,
      Finset.disjoint_insert_right]
    exact ⟨⟨fun h ↦ hst (hv_inj h), hv_not s t.val t.property⟩,
      hv_not t s.val s.property, disjoint_liftEdge.mpr (hd s.property t.property hval)⟩
  have hEi : Function.Injective E := by
    intro s t heq
    by_contra hst
    have hmem : v s ∈ E s := Finset.mem_insert_self _ _
    exact Finset.disjoint_left.mp (hEd hst) hmem (heq ▸ hmem)
  apply hm
  refine ⟨Finset.univ.image E, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
    exact hEF s
  · rw [Finset.card_image_of_injective _ hEi]
    simpa using hc
  · intro a ha b hb hab
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
    exact hEd (fun h ↦ hab (congrArg E h))

/-- The finite-family version of the upper recurrence. -/
theorem card_le_sSup_add_sSup {F : Finset (Finset (Fin (n + 1)))}
    (hu : Uniform (r + 2) F) (hm : MatchingFree k F) (hs : Shifted F)
    (hn : (r + 2) * k ≤ n + 1) :
    F.card ≤ sSup (Erdos1020.admissibleEdgeCounts n (r + 2) k) +
      sSup (Erdos1020.admissibleEdgeCounts n (r + 1) k) := by
  rw [← card_deletion_add_card_link F]
  exact Nat.add_le_add
    (card_le_sSup_of_uniform_matchingFree _ hu.deletion hm.deletion)
    (card_le_sSup_of_uniform_matchingFree _ hu.link (hm.link hu hs hn))

/-- Distinct singleton edges already form a matching. -/
theorem card_le_pred_of_uniform_one_matchingFree
    (F : Finset (Finset (Fin n))) (hu : Uniform 1 F) (hm : MatchingFree k F) :
    F.card ≤ k - 1 := by
  classical
  have hd : (F : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro a ha b hb hab
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hu a ha)
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (hu b hb)
    exact Finset.disjoint_singleton.mpr (fun h ↦ hab (congrArg singleton h))
  have hlt : F.card < k := by
    by_contra h
    obtain ⟨M, hM, hc⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_gt h)
    exact hm ⟨M, hM, hc, fun _ ha _ hb hab ↦ hd (hM ha) (hM hb) hab⟩
  omega

end Erdos1020.Shifting

namespace Erdos1020

open Shifting

/-- Sharp largest-vertex upper recurrence, in subtraction-free rank notation. -/
theorem sSup_admissibleEdgeCounts_succ_le_add (n r k : ℕ) (hk : 0 < k)
    (hn : (r + 2) * k ≤ n + 1) :
    sSup (admissibleEdgeCounts (n + 1) (r + 2) k) ≤
      sSup (admissibleEdgeCounts n (r + 2) k) +
        sSup (admissibleEdgeCounts n (r + 1) k) := by
  obtain ⟨F, hc, hu, hm, hs⟩ := exists_shifted_of_admissibleEdgeCounts
    (sSup_mem_admissibleEdgeCounts (n + 1) (r + 2) k hk)
  rw [← hc]
  exact card_le_sSup_add_sSup hu hm hs hn

/-- Largest-vertex upper recurrence for every rank at least two.
The vertex bound is sharp: `r*k ≤ n+1`, not the stronger `r*k ≤ n`. -/
theorem sSup_admissibleEdgeCounts_succ_le (n r k : ℕ) (hr : 2 ≤ r) (hk : 0 < k)
    (hn : r * k ≤ n + 1) :
    sSup (admissibleEdgeCounts (n + 1) r k) ≤
      sSup (admissibleEdgeCounts n r k) + sSup (admissibleEdgeCounts n (r - 1) k) := by
  have heq : r - 2 + 2 = r := by omega
  have heq' : r - 2 + 1 = r - 1 := by omega
  have hn' : (r - 2 + 2) * k ≤ n + 1 := by rwa [heq]
  simpa only [heq, heq'] using sSup_admissibleEdgeCounts_succ_le_add n (r - 2) k hk hn'

/-- The required uniformity-one upper bound, including all small ambient sizes. -/
theorem sSup_admissibleEdgeCounts_uniform_one_le (n k : ℕ) :
    sSup (admissibleEdgeCounts n 1 k) ≤ k - 1 := by
  apply csSup_le'
  rintro m ⟨H, _, hu, hm, rfl⟩
  rw [← card_edgeFamily H]
  exact card_le_pred_of_uniform_one_matchingFree (edgeFamily H)
    (uniform_edgeFamily hu) (matchingFree_edgeFamily hm)

/-- Exact uniformity-one value. -/
theorem sSup_admissibleEdgeCounts_uniform_one (n k : ℕ) (hk : 0 < k) :
    sSup (admissibleEdgeCounts n 1 k) = min n (k - 1) := by
  apply le_antisymm
  · exact le_min (by simpa using sSup_admissibleEdgeCounts_le_choose n 1 k)
      (sSup_admissibleEdgeCounts_uniform_one_le n k)
  · obtain ⟨s, _, hs⟩ := Set.exists_subset_card_eq
      (s := (Set.univ : Set (Fin n))) (n := min n (k - 1)) (by simp)
    have hsk : s.ncard < 1 * k := by
      have := min_le_right n (k - 1)
      omega
    apply le_csSup (admissibleEdgeCounts_bddAbove n 1 k)
    simpa [hs] using clique_count_mem (r := 1) (k := k) s hsk

end Erdos1020
