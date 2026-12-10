import Submission.BlockerCritical
import Submission.Shifting

/-!
# Compression-safe critical blocker reduction

This module adds order to the actual finite blocker boundary of
`Submission.BlockerCritical`.  Left compression is exactly `Shifting.Shifted`;
`RightCompressed` is the opposite replacement closure, equivalently left
compression in the order dual.  The ground set in the compression lemmas is the
full finite ordered type.  All partitions and private witnesses retain their
original labels and their full allowed tails.

Main compression and reduction API:
* `beta_shifted` proves that the actual boundary of a right-compressed missing
  family is left-compressed, treating blocking and shadow exclusion separately.
* `privateWitness_shift_root` and `privateWitness_shift_tail` give the two
  literal upward transports.  The first keeps the entire tail; the second
  changes exactly the unique block containing the displaced larger vertex.
* `protectedCriticalEdges_rightCompressed` proves the protected critical-edge
  upset property for any left-compressed protected root family.
* `exists_safe_protected_deletion` and `exists_safe_deletion` delete a suitable
  shift-minimal noncritical edge without losing compression or protected roots.
* `exists_minimal_compressed_protected_support` and `compressedCriticalCore`
  use finite cardinal minimization on `Fin m`.  The core preserves all original
  roots, is fully critical for its recomputed boundary, and is idempotent.
  Its private witnesses can all be chosen at original roots.
* `exists_dynamic_compressed_critical_reduction` instead supplies a finite
  `SafePruning` path preserving every current root at every intermediate step,
  including newly acquired roots.  These are distinct guarantees: the chosen
  cardinal-minimum core is not asserted to come with such a dynamic path.

The optional full-blocker API uses `WithTop α`, the finite option type with one
new largest vertex.  `fullyCritical_iff_minimalFullCompletion` proves the exact
minimal full-blocker correspondence for the completion consisting of old
missing edges and new-vertex edges whose bases are not actual roots.
`fullCompletion_rightCompressed` preserves compression; `beta_internalMissing_iff`
and `fullCompletion_internalMissing_eq` prove the inverse reconstruction from
any uniform minimal right-compressed full blocker.

The compression lemmas need no rank or ground-set-size bounds.  Pruning needs
`k ≥ 2`, and the blocked/boundary equality and full-blocker correspondence also
need `r > 0`.  No equation for the ground-set size is needed, so in particular
all results apply to `Fin (r*k-1)`, `r ≥ 2`, `k ≥ 2`.

These are structural reductions only, not a sharp-chord or matching bound.
No first-hit operator, residual-cover theorem or sharp chord is assumed here.
-/

namespace Erdos1020.BlockerCompression

open BlockerCritical Shifting

section Relabelling

variable {α : Type*} [DecidableEq α]

/-- Transpose two vertices of a labelled finite set. -/
abbrev vertexSwap (i j : α) (E : Finset α) : Finset α :=
  E.map (Equiv.swap i j).toEmbedding

@[simp]
theorem vertexSwap_vertexSwap (i j : α) (E : Finset α) :
    vertexSwap i j (vertexSwap i j E) = E := by
  ext x
  simp [vertexSwap, Finset.mem_map_equiv]

theorem vertexSwap_comm (i j : α) (E : Finset α) :
    vertexSwap i j E = vertexSwap j i E := by
  rw [vertexSwap, Equiv.swap_comm i j]

theorem vertexSwap_replace {i j : α} {E : Finset α} (hi : i ∈ E) (hj : j ∉ E) :
    vertexSwap i j E = insert j (E.erase i) := by
  rw [vertexSwap, map_swap_of_mem_of_notMem hi hj]
  simp [Finset.union_singleton, Finset.sdiff_singleton_eq_erase,
    Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hi hj).symm]

theorem vertexSwap_fixed {i j : α} {E : Finset α} (hi : i ∉ E) (hj : j ∉ E) :
    vertexSwap i j E = E :=
  map_swap_of_notMem_of_notMem hi hj

/-- Relabel every block of a perfect partition by the same embedding.
The allowed-family hypothesis is checked on every old block. -/
theorem partition_map {γ : Type*} [DecidableEq γ]
    {A M : Finset (Finset α)} {W : Finset α} {q : ℕ}
    (h : IsPartition A W q M) (f : α ↪ γ) {B : Finset (Finset γ)}
    (hB : ∀ E ∈ M, E.map f ∈ B) :
    IsPartition B (W.map f) q (M.image (fun E => E.map f)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hF
    exact hB E hE
  · rw [Finset.card_image_of_injective _ (Finset.map_injective _)]
    exact h.card
  · intro E hE F hF hEF
    obtain ⟨E₀, hE₀, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨F₀, hF₀, rfl⟩ := Finset.mem_image.mp hF
    exact (Finset.disjoint_map _).mpr
      (h.matching hE₀ hF₀ (fun heq => hEF (congrArg (fun T => T.map f) heq)))
  · rw [← h.cover]
    ext x
    constructor
    · intro hx
      obtain ⟨F, hF, hxF⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hF
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hxF
      exact Finset.mem_map.mpr ⟨y, Finset.mem_biUnion.mpr ⟨E, hE, hy⟩, rfl⟩
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨E, hE, hyE⟩ := Finset.mem_biUnion.mp hy
      exact Finset.mem_biUnion.mpr ⟨E.map f,
        Finset.mem_image.mpr ⟨E, hE, rfl⟩, Finset.mem_map.mpr ⟨y, hyE, rfl⟩⟩

end Relabelling

section Compression

variable {α : Type*} [LinearOrder α]

/-- Missing families are closed under replacing a vertex by a larger absent
vertex.  Equivalently, they are `Shifting.Shifted` in the order dual. -/
def RightCompressed (D : Finset (Finset α)) : Prop :=
  ∀ ⦃E⦄, E ∈ D → ∀ ⦃i j : α⦄, i < j → i ∈ E → j ∉ E →
    insert j (E.erase i) ∈ D

theorem rightCompressed_iff_dual_shifted (D : Finset (Finset α)) :
    RightCompressed D ↔ Shifting.Shifted (α := αᵒᵈ) D := by
  constructor <;> intro h E hE i j hij hj hi <;> exact h hE hij hj hi

/-- The transposition of a partition avoiding the smaller vertex is an
allowed partition: only the block through the larger vertex can change. -/
theorem partition_swap_of_notMem {A M : Finset (Finset α)} {W : Finset α}
    {q : ℕ} (h : IsPartition A W q M) (hA : Shifted A)
    {i j : α} (hij : i < j) (hiW : i ∉ W) :
    IsPartition A (vertexSwap i j W) q (M.image (vertexSwap i j)) := by
  apply partition_map h (Equiv.swap i j).toEmbedding
  intro E hE
  have hiE : i ∉ E := fun hi => hiW (h.edge_subset hE hi)
  by_cases hjE : j ∈ E
  · change vertexSwap i j E ∈ A
    rw [vertexSwap_comm, vertexSwap_replace hjE hiE]
    exact hA (h.subfamily hE) hij hjE hiE
  · simpa only [vertexSwap_fixed hiE hjE] using h.subfamily hE

/-- There is no one-step right-shift predecessor of `E` in the family.
This is the minimality needed for compression-safe deletion. -/
def ShiftMinimal (D : Finset (Finset α)) (E : Finset α) : Prop :=
  ∀ ⦃F⦄, F ∈ D → ∀ ⦃i j : α⦄, i < j → i ∈ F → j ∉ F →
    insert j (F.erase i) ≠ E

/-- Deleting a shift-minimal edge from an upset preserves its right compression. -/
theorem rightCompressed_erase_of_shiftMinimal {D : Finset (Finset α)} {E : Finset α}
    (hD : RightCompressed D) (hmin : ShiftMinimal D E) :
    RightCompressed (D.erase E) := by
  intro F hF i j hij hi hj
  exact Finset.mem_erase.mpr ⟨hmin (Finset.mem_of_mem_erase hF) hij hi hj,
    hD (Finset.mem_of_mem_erase hF) hij hi hj⟩

variable [Fintype α]

/-- Right compression of the missing family implies ordinary left compression
of its allowed complement. -/
theorem allowed_shifted {r : ℕ} {D : Finset (Finset α)} (hD : RightCompressed D) :
    Shifted (allowed Finset.univ r D) := by
  intro E hE i j hij hj hi
  obtain ⟨_, hcard, hED⟩ := mem_allowed.mp hE
  have hswap : vertexSwap i j E = insert i (E.erase j) := by
    rw [vertexSwap_comm, vertexSwap_replace hj hi]
  have hi' : i ∈ vertexSwap i j E := by simp [hswap]
  have hj' : j ∉ vertexSwap i j E := by simp [hswap, (ne_of_lt hij).symm]
  rw [← hswap]
  refine mem_allowed.mpr ⟨Finset.subset_univ _, by simpa using hcard, ?_⟩
  intro hbad
  have hback := hD hbad hij hi' hj'
  rw [← vertexSwap_replace hi' hj', vertexSwap_vertexSwap] at hback
  exact hED hback

/-- For uniform missing families, right compression is exactly left
compression of the allowed complement. -/
theorem rightCompressed_iff_allowed_shifted {r : ℕ} {D : Finset (Finset α)}
    (hD : D ⊆ edges Finset.univ r) :
    RightCompressed D ↔ Shifted (allowed Finset.univ r D) := by
  refine ⟨allowed_shifted, ?_⟩
  intro hA E hE i j hij hi hj
  have hswap := vertexSwap_replace hi hj
  rw [← hswap]
  by_contra hnew
  have hEA : vertexSwap i j E ∈ allowed Finset.univ r D :=
    mem_allowed.mpr ⟨Finset.subset_univ _,
      by simpa using (Finset.mem_powersetCard.mp (hD hE)).2, hnew⟩
  have hj' : j ∈ vertexSwap i j E := by simp [hswap]
  have hi' : i ∉ vertexSwap i j E := by simp [hswap, ne_of_lt hij]
  have hback := hA hEA hij hj' hi'
  rw [← vertexSwap_replace hj' hi', ← vertexSwap_comm j i,
    vertexSwap_vertexSwap] at hback
  exact (mem_allowed.mp hback).2.2 hE

omit [Fintype α] in
/-- Shadow exclusion itself is left-closed for a right-compressed missing
family.  No cardinality or partition hypotheses are needed. -/
theorem shadowFree_left_shift {D : Finset (Finset α)} (hD : RightCompressed D)
    {S : Finset α} (hS : ShadowFree D S) {i j : α}
    (hij : i < j) (_hj : j ∈ S) (hi : i ∉ S) :
    ShadowFree D (insert i (S.erase j)) := by
  intro E hE hsub
  have hiE : i ∈ E := hsub (Finset.mem_insert_self _ _)
  by_cases hjE : j ∈ E
  · apply hS E hE
    intro x hx
    by_cases hxj : x = j
    · simpa [hxj] using hjE
    · exact hsub (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx⟩))
  · apply hS _ (hD hE hij hiE hjE)
    intro x hx
    by_cases hxj : x = j
    · simp [hxj]
    · have hxi : x ≠ i := fun heq => hi (heq ▸ hx)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxi,
        hsub (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxj, hx⟩))⟩)

/-- **The actual boundary is left-compressed.** Blocking is transported by
transposing the full allowed partition; shadow exclusion is handled separately.
No relation between the ground-set size, rank and number of blocks is needed. -/
theorem beta_shifted {r k : ℕ} {D : Finset (Finset α)} (hD : RightCompressed D) :
    Shifted (beta Finset.univ r k D) := by
  intro S hS i j hij hj hi
  obtain ⟨hblock, hfree⟩ := mem_beta.mp hS
  obtain ⟨_, hcard, hno⟩ := mem_blocked.mp hblock
  have hswap : vertexSwap i j S = insert i (S.erase j) := by
    rw [vertexSwap_comm, vertexSwap_replace hj hi]
  refine mem_beta.mpr ⟨mem_blocked.mpr ⟨Finset.subset_univ _, ?_, ?_⟩,
    shadowFree_left_shift hD hfree hij hj hi⟩
  · rw [← hswap]
    simpa using hcard
  · rintro ⟨M, hM⟩
    have hiW : i ∉ Finset.univ \ insert i (S.erase j) := by simp
    have hp := partition_swap_of_notMem hM (allowed_shifted hD) hij hiW
    have hW : vertexSwap i j (Finset.univ \ insert i (S.erase j)) =
        Finset.univ \ S := by
      rw [← hswap, vertexSwap, Finset.map_sdiff, Finset.map_univ_equiv]
      rw [show (vertexSwap i j S).map (Equiv.swap i j).toEmbedding = S from
        vertexSwap_vertexSwap i j S]
    rw [hW] at hp
    exact hno ⟨_, hp⟩


/-- Transpose a private witness, provided its transposed root is still an
actual root.  Every tail block is transposed, and the smaller vertex originally
lies in the distinguished edge, so all changed tail blocks move left. -/
theorem privateWitness_swap {r k : ℕ} {D M : Finset (Finset α)} {E S : Finset α}
    (h : PrivateWitness Finset.univ r k D E S M) (hD : RightCompressed D)
    {i j : α} (hij : i < j) (hiE : i ∈ E)
    (hroot : vertexSwap i j S ∈ beta Finset.univ r k D) :
    PrivateWitness Finset.univ r k D (vertexSwap i j E) (vertexSwap i j S)
      (M.image (vertexSwap i j)) := by
  refine ⟨hroot, (Finset.disjoint_map _).mpr h.disjoint, ?_⟩
  have hiW : i ∉ Finset.univ \ (S ∪ E) := by simp [hiE]
  have hp := partition_swap_of_notMem h.tail (allowed_shifted hD) hij hiW
  simpa only [vertexSwap, Finset.map_sdiff, Finset.map_union,
    Finset.map_univ_equiv] using hp

/-- **Root case of upward witness transport.** If the displaced larger vertex
is in the root, left-shift that root and keep the entire allowed tail literally
unchanged. -/
theorem privateWitness_shift_root {r k : ℕ} {D M : Finset (Finset α)}
    {E S : Finset α} (h : PrivateWitness Finset.univ r k D E S M)
    (hD : RightCompressed D) {i j : α} (hij : i < j)
    (hiE : i ∈ E) (hjE : j ∉ E) (hjS : j ∈ S) :
    PrivateWitness Finset.univ r k D (insert j (E.erase i))
      (insert i (S.erase j)) M := by
  have hiS : i ∉ S := fun hi => Finset.disjoint_left.mp h.disjoint hi hiE
  have hSswap : vertexSwap i j S = insert i (S.erase j) := by
    rw [vertexSwap_comm, vertexSwap_replace hjS hiS]
  have hroot : vertexSwap i j S ∈ beta Finset.univ r k D := by
    rw [hSswap]
    exact beta_shifted hD h.root hij hjS hiS
  have hfix : M.image (vertexSwap i j) = M := by
    calc
      M.image (vertexSwap i j) = M.image id := by
        apply Finset.image_congr
        intro F hF
        apply vertexSwap_fixed
        · intro hi
          exact (Finset.mem_sdiff.mp (h.tail.edge_subset hF hi)).2
            (Finset.mem_union_right S hiE)
        · intro hj
          exact (Finset.mem_sdiff.mp (h.tail.edge_subset hF hj)).2
            (Finset.mem_union_left E hjS)
      _ = M := Finset.image_id
  simpa only [vertexSwap_replace hiE hjE, hSswap, hfix] using
    privateWitness_swap h hD hij hiE hroot

/-- **Allowed-block case of upward witness transport.** If the larger vertex
is not in the root, it is in a unique block `B` of the full allowed tail.
Replace exactly `B` by its left shift.  Every block of `M.erase B` survives with
its original label, and the root is unchanged. -/
theorem privateWitness_shift_tail {r k : ℕ} {D M : Finset (Finset α)}
    {E S : Finset α} (h : PrivateWitness Finset.univ r k D E S M)
    (hD : RightCompressed D) {i j : α} (hij : i < j)
    (hiE : i ∈ E) (hjE : j ∉ E) (hjS : j ∉ S) :
    ∃ B ∈ M, j ∈ B ∧ (∀ F ∈ M, j ∈ F → F = B) ∧
      insert i (B.erase j) ∈ allowed Finset.univ r D ∧
      PrivateWitness Finset.univ r k D (insert j (E.erase i)) S
        (insert (insert i (B.erase j)) (M.erase B)) := by
  have hiS : i ∉ S := fun hi => Finset.disjoint_left.mp h.disjoint hi hiE
  have hiF : ∀ F ∈ M, i ∉ F := by
    intro F hF hi
    exact (Finset.mem_sdiff.mp (h.tail.edge_subset hF hi)).2
      (Finset.mem_union_right S hiE)
  have hjW : j ∈ Finset.univ \ (S ∪ E) := by simp [hjS, hjE]
  rw [← h.tail.cover] at hjW
  obtain ⟨B, hBM, hjB⟩ := Finset.mem_biUnion.mp hjW
  change j ∈ B at hjB
  have hunique : ∀ F ∈ M, j ∈ F → F = B := by
    intro F hF hjF
    by_contra hFB
    exact Finset.disjoint_left.mp (h.tail.matching hF hBM hFB) hjF hjB
  have hBswap : vertexSwap i j B = insert i (B.erase j) := by
    rw [vertexSwap_comm, vertexSwap_replace hjB (hiF B hBM)]
  have hfix : (M.erase B).image (vertexSwap i j) = M.erase B := by
    calc
      (M.erase B).image (vertexSwap i j) = (M.erase B).image id := by
        apply Finset.image_congr
        intro F hF
        apply vertexSwap_fixed (hiF F (Finset.mem_of_mem_erase hF))
        intro hjF
        exact (Finset.mem_erase.mp hF).1
          (hunique F (Finset.mem_of_mem_erase hF) hjF)
      _ = M.erase B := Finset.image_id
  have himage : M.image (vertexSwap i j) =
      insert (insert i (B.erase j)) (M.erase B) := by
    calc
      M.image (vertexSwap i j) = (insert B (M.erase B)).image (vertexSwap i j) := by
        rw [Finset.insert_erase hBM]
      _ = _ := by rw [Finset.image_insert, hBswap, hfix]
  refine ⟨B, hBM, hjB, hunique,
    allowed_shifted hD (h.tail.subfamily hBM) hij hjB (hiF B hBM), ?_⟩
  have hroot : vertexSwap i j S ∈ beta Finset.univ r k D := by
    rw [vertexSwap_fixed hiS hjS]
    exact h.root
  simpa only [vertexSwap_replace hiE hjE, vertexSwap_fixed hiS hjS, himage] using
    privateWitness_swap h hD hij hiE hroot

/-- Private criticality relative to specified protected roots.  Edge membership
in the missing family is imposed separately, so this predicate retains the
same convention as `PrivateWitness`. -/
def HasProtectedWitness (r k : ℕ) (D R : Finset (Finset α)) (E : Finset α) : Prop :=
  ∃ S ∈ R, S ∈ privateRoots Finset.univ r k D E

/-- The missing edges that have a private witness at a protected root. -/
noncomputable def protectedCriticalEdges (r k : ℕ) (D R : Finset (Finset α)) :
    Finset (Finset α) := by
  classical
  exact D.filter (HasProtectedWitness r k D R)

@[simp]
theorem mem_protectedCriticalEdges {r k : ℕ} {D R : Finset (Finset α)}
    {E : Finset α} :
    E ∈ protectedCriticalEdges r k D R ↔ E ∈ D ∧ HasProtectedWitness r k D R E := by
  classical
  simp [protectedCriticalEdges]

/-- A protected private witness moves upward along a right shift, using the
two literal labelled-tail transformations above. -/
theorem protectedWitness_right_shift {r k : ℕ} {D R : Finset (Finset α)}
    (hD : RightCompressed D) (hR : Shifted R) {E : Finset α}
    (h : HasProtectedWitness r k D R E) {i j : α}
    (hij : i < j) (hiE : i ∈ E) (hjE : j ∉ E) :
    HasProtectedWitness r k D R (insert j (E.erase i)) := by
  obtain ⟨S, hSR, hS⟩ := h
  obtain ⟨M, hM⟩ := mem_privateRoots.mp hS
  by_cases hjS : j ∈ S
  · have hiS : i ∉ S := fun hi => Finset.disjoint_left.mp hM.disjoint hi hiE
    exact ⟨insert i (S.erase j), hR hSR hij hjS hiS,
      mem_privateRoots.mpr ⟨M, privateWitness_shift_root hM hD hij hiE hjE hjS⟩⟩
  · obtain ⟨B, _, _, _, _, hw⟩ := privateWitness_shift_tail hM hD hij hiE hjE hjS
    exact ⟨S, hSR, mem_privateRoots.mpr ⟨_, hw⟩⟩

/-- **Protected critical edges form a right upset.** In particular this applies
to every left-compressed protected subfamily of the actual boundary. -/
theorem protectedCriticalEdges_rightCompressed {r k : ℕ}
    {D R : Finset (Finset α)} (hD : RightCompressed D) (hR : Shifted R) :
    RightCompressed (protectedCriticalEdges r k D R) := by
  intro E hE i j hij hi hj
  obtain ⟨hED, hprivate⟩ := mem_protectedCriticalEdges.mp hE
  exact mem_protectedCriticalEdges.mpr ⟨hD hED hij hi hj,
    protectedWitness_right_shift hD hR hprivate hij hi hj⟩

/-- Protection of the whole actual boundary is ordinary private criticality. -/
theorem hasProtectedWitness_beta_iff {r k : ℕ} {D : Finset (Finset α)} {E : Finset α} :
    HasProtectedWitness r k D (beta Finset.univ r k D) E ↔
      (privateRoots Finset.univ r k D E).Nonempty := by
  constructor
  · rintro ⟨S, _, hS⟩
    exact ⟨S, hS⟩
  · rintro ⟨S, hS⟩
    exact ⟨S, privateRoots_subset_beta _ _ _ _ _ hS, hS⟩

/-- In particular the current critical edges are right-compressed. -/
theorem criticalEdges_rightCompressed {r k : ℕ} {D : Finset (Finset α)}
    (hD : RightCompressed D) :
    RightCompressed (protectedCriticalEdges r k D (beta Finset.univ r k D)) :=
  protectedCriticalEdges_rightCompressed hD (beta_shifted hD)

/-- Exact safe-deletion criterion for a protected root family: no protected
private witness is lost if and only if every protected root survives. -/
theorem protected_roots_subset_erase_iff {r k : ℕ} {D R : Finset (Finset α)}
    {E : Finset α} (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hE : E ∈ D)
    (hR : R ⊆ beta Finset.univ r k D) :
    R ⊆ beta Finset.univ r k (D.erase E) ↔ ¬ HasProtectedWitness r k D R E := by
  classical
  constructor
  · intro hpres hprivate
    obtain ⟨S, hSR, hS⟩ := hprivate
    exact ((lost_iff_private hk (hD hE) hE (hR hSR)).mpr hS) (hpres hSR)
  · intro hno S hSR
    by_contra hlost
    exact hno ⟨S, hSR, (lost_iff_private hk (hD hE) hE (hR hSR)).mp hlost⟩

end Compression

section Pruning

variable {m r k : ℕ}

/-- A strictly increasing potential for nontrivial right shifts on `Fin m`. -/
def edgeWeight (E : Finset (Fin m)) : ℕ := ∑ v ∈ E, v.val

theorem edgeWeight_right_shift_lt {E : Finset (Fin m)} {i j : Fin m}
    (hij : i < j) (hi : i ∈ E) (hj : j ∉ E) :
    edgeWeight E < edgeWeight (insert j (E.erase i)) := by
  unfold edgeWeight
  rw [Finset.sum_insert (fun h => hj (Finset.mem_of_mem_erase h))]
  rw [← Finset.add_sum_erase E (fun v : Fin m => v.val) hi]
  exact Nat.add_lt_add_right hij _

/-- A minimum-weight edge without a protected private witness has no right-
shift predecessor in the whole missing family.  Otherwise upward witness
transport, or strict decrease of weight, gives a contradiction. -/
theorem exists_shiftMinimal_without_protectedWitness
    {D R : Finset (Finset (Fin m))} (hD : RightCompressed D) (hR : Shifted R)
    (hbad : ∃ E ∈ D, ¬ HasProtectedWitness r k D R E) :
    ∃ E ∈ D, ¬ HasProtectedWitness r k D R E ∧ ShiftMinimal D E := by
  classical
  let bad := D.filter (fun E => ¬ HasProtectedWitness r k D R E)
  have hne : bad.Nonempty := by
    obtain ⟨E, hE, hn⟩ := hbad
    exact ⟨E, Finset.mem_filter.mpr ⟨hE, hn⟩⟩
  obtain ⟨E, hE, hmin⟩ := Finset.exists_min_image bad edgeWeight hne
  obtain ⟨hED, hn⟩ := Finset.mem_filter.mp hE
  refine ⟨E, hED, hn, ?_⟩
  intro F hF i j hij hi hj heq
  have hFn : ¬ HasProtectedWitness r k D R F := by
    intro hprivate
    apply hn
    rw [← heq]
    exact protectedWitness_right_shift hD hR hprivate hij hi hj
  have hle := hmin F (Finset.mem_filter.mpr ⟨hF, hFn⟩)
  have hlt := edgeWeight_right_shift_lt hij hi hj
  rw [heq] at hlt
  omega

/-- **Compression-safe protected pruning.** If any edge lacks a private witness
at the protected left-compressed roots, a shift-minimal such edge can be deleted.
The support strictly decreases, stays right-compressed and keeps all protected
roots in its recomputed actual boundary. -/
theorem exists_safe_protected_deletion {D R : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hcomp : RightCompressed D)
    (hR : R ⊆ beta Finset.univ r k D) (hRshift : Shifted R)
    (hbad : ∃ E ∈ D, ¬ HasProtectedWitness r k D R E) :
    ∃ E ∈ D, ShiftMinimal D E ∧ ¬ HasProtectedWitness r k D R E ∧
      RightCompressed (D.erase E) ∧ R ⊆ beta Finset.univ r k (D.erase E) ∧
      (D.erase E).card < D.card := by
  obtain ⟨E, hE, hn, hmin⟩ :=
    exists_shiftMinimal_without_protectedWitness hcomp hRshift hbad
  exact ⟨E, hE, hmin, hn, rightCompressed_erase_of_shiftMinimal hcomp hmin,
    (protected_roots_subset_erase_iff hk hD hE hR).mpr hn,
    Finset.card_erase_lt_of_mem hE⟩

/-- **Dynamic one-step pruning.** Unless the current family is fully critical,
a minimal noncritical edge can be deleted preserving right compression and
*every current root*, not just a previously fixed root family. -/
theorem exists_safe_deletion {D : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hcomp : RightCompressed D)
    (hnot : ¬ FullyCritical Finset.univ r k D) :
    ∃ E ∈ D, ShiftMinimal D E ∧ privateRoots Finset.univ r k D E = ∅ ∧
      RightCompressed (D.erase E) ∧
      beta Finset.univ r k D ⊆ beta Finset.univ r k (D.erase E) ∧
      (D.erase E).card < D.card := by
  classical
  have hbad : ∃ E ∈ D, ¬ HasProtectedWitness r k D (beta Finset.univ r k D) E := by
    by_contra hbad
    push Not at hbad
    exact hnot (fun E hE => hasProtectedWitness_beta_iff.mp (hbad E hE))
  obtain ⟨E, hE, hmin, hn, hc, hb, hlt⟩ := exists_safe_protected_deletion
    hk hD hcomp (Finset.Subset.refl _) (beta_shifted hcomp) hbad
  refine ⟨E, hE, hmin, ?_, hc, hb, hlt⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  exact hn (hasProtectedWitness_beta_iff.mpr ⟨S, hS⟩)

/-- Finite cardinal minimization among right-compressed subfamilies preserving
specified old roots.  The original family is a feasible candidate. -/
theorem exists_card_minimal_compressed_support {D R : Finset (Finset (Fin m))}
    (hcomp : RightCompressed D) (hR : R ⊆ beta Finset.univ r k D) :
    ∃ K, K ⊆ D ∧ RightCompressed K ∧ R ⊆ beta Finset.univ r k K ∧
      ∀ L ⊆ D, RightCompressed L → R ⊆ beta Finset.univ r k L → K.card ≤ L.card := by
  classical
  let candidates := D.powerset.filter
    (fun K => RightCompressed K ∧ R ⊆ beta Finset.univ r k K)
  have hne : candidates.Nonempty := ⟨D, by simp [candidates, hcomp, hR]⟩
  obtain ⟨K, hK, hmin⟩ := Finset.exists_min_image candidates Finset.card hne
  obtain ⟨hKD, hc, hRK⟩ := Finset.mem_filter.mp hK
  refine ⟨K, Finset.mem_powerset.mp hKD, hc, hRK, ?_⟩
  intro L hLD hLc hRL
  exact hmin L (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hLD, hLc, hRL⟩)

/-- A minimum-cardinality compressed support is privately witnessed at original
protected roots, not merely at new roots acquired during reduction. -/
theorem private_roots_of_compressed_card_minimal {D R K : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hKD : K ⊆ D)
    (hcomp : RightCompressed K) (hR : R ⊆ beta Finset.univ r k K) (hRshift : Shifted R)
    (hmin : ∀ L ⊆ D, RightCompressed L → R ⊆ beta Finset.univ r k L → K.card ≤ L.card) :
    ∀ E ∈ K, HasProtectedWitness r k K R E := by
  classical
  intro E hE
  by_contra hn
  obtain ⟨F, _, _, _, hc, hb, hlt⟩ := exists_safe_protected_deletion hk (hKD.trans hD)
    hcomp hR hRshift ⟨E, hE, hn⟩
  have hle := hmin (K.erase F) ((Finset.erase_subset _ _).trans hKD) hc hb
  omega

/-- **Protected compressed critical reduction.** A minimum compressed support
preserves all specified left-compressed original roots, and every retained edge
has a full private witness at one of those original roots. -/
theorem exists_minimal_compressed_protected_support {D R : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hcomp : RightCompressed D)
    (hR : R ⊆ beta Finset.univ r k D) (hRshift : Shifted R) :
    ∃ K, K ⊆ D ∧ RightCompressed K ∧ R ⊆ beta Finset.univ r k K ∧
      (∀ L ⊆ D, RightCompressed L → R ⊆ beta Finset.univ r k L → K.card ≤ L.card) ∧
      ∀ E ∈ K, ∃ S ∈ R, S ∈ privateRoots Finset.univ r k K E := by
  obtain ⟨K, hKD, hc, hRK, hmin⟩ := exists_card_minimal_compressed_support hcomp hR
  exact ⟨K, hKD, hc, hRK, hmin,
    private_roots_of_compressed_card_minimal hk hD hKD hc hRK hRshift hmin⟩

/-- Inclusion-minimality among compressed protected supports already forces
unrestricted private witnesses at the protected roots. -/
theorem minimal_compressed_support_iff_private {D R : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hcomp : RightCompressed D)
    (hR : R ⊆ beta Finset.univ r k D) (hRshift : Shifted R) :
    (∀ K ⊆ D, RightCompressed K → R ⊆ beta Finset.univ r k K → K = D) ↔
      ∀ E ∈ D, HasProtectedWitness r k D R E := by
  classical
  constructor
  · intro hmin E hE
    by_contra hn
    obtain ⟨F, hF, _, _, hc, hb, _⟩ :=
      exists_safe_protected_deletion hk hD hcomp hR hRshift ⟨E, hE, hn⟩
    have heq := hmin (D.erase F) (Finset.erase_subset _ _) hc hb
    exact Finset.notMem_erase F D (heq.symm ▸ hF)
  · intro hprivate K hKD _ hRK
    exact (BlockerCritical.minimal_support_iff_private hk hD hR).mpr hprivate K hKD hRK

/-- For left-compressed protected roots, compressed inclusion-minimality and
unrestricted inclusion-minimality coincide. -/
theorem minimal_compressed_support_iff_minimal {D R : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hcomp : RightCompressed D)
    (hR : R ⊆ beta Finset.univ r k D) (hRshift : Shifted R) :
    (∀ K ⊆ D, RightCompressed K → R ⊆ beta Finset.univ r k K → K = D) ↔
      (∀ K ⊆ D, R ⊆ beta Finset.univ r k K → K = D) := by
  rw [minimal_compressed_support_iff_private hk hD hcomp hR hRshift]
  exact (BlockerCritical.minimal_support_iff_private hk hD hR).symm

/-- Fully critical compressed families are exactly the compressed families
inclusion-minimal for preservation of their actual boundary. -/
theorem fullyCritical_iff_compressed_minimal {D : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hcomp : RightCompressed D) :
    FullyCritical Finset.univ r k D ↔
      ∀ K ⊆ D, RightCompressed K →
        beta Finset.univ r k D ⊆ beta Finset.univ r k K → K = D := by
  rw [minimal_compressed_support_iff_minimal hk hD hcomp
    (Finset.Subset.refl _) (beta_shifted hcomp)]
  exact fullyCritical_iff_minimal hk hD


/-- A chosen cardinal-minimal right-compressed support preserving the original
boundary.  On inputs that are not right-compressed this total operation is the
identity.  This choice need not specify a dynamic deletion path. -/
noncomputable def compressedCriticalCore (r k : ℕ) (D : Finset (Finset (Fin m))) :
    Finset (Finset (Fin m)) := by
  classical
  exact if h : RightCompressed D then
    Classical.choose (exists_card_minimal_compressed_support h
      (show beta Finset.univ r k D ⊆ beta Finset.univ r k D from Finset.Subset.refl _))
    else D

/-- Complete finite-minimization specification of the compressed core. -/
theorem compressedCriticalCore_spec {D : Finset (Finset (Fin m))}
    (hcomp : RightCompressed D) :
    compressedCriticalCore r k D ⊆ D ∧ RightCompressed (compressedCriticalCore r k D) ∧
      beta Finset.univ r k D ⊆ beta Finset.univ r k (compressedCriticalCore r k D) ∧
      ∀ L ⊆ D, RightCompressed L → beta Finset.univ r k D ⊆ beta Finset.univ r k L →
        (compressedCriticalCore r k D).card ≤ L.card := by
  classical
  unfold compressedCriticalCore
  rw [dif_pos hcomp]
  exact Classical.choose_spec (exists_card_minimal_compressed_support hcomp
    (show beta Finset.univ r k D ⊆ beta Finset.univ r k D from Finset.Subset.refl _))

theorem compressedCriticalCore_subset (r k : ℕ) (D : Finset (Finset (Fin m))) :
    compressedCriticalCore r k D ⊆ D := by
  classical
  by_cases h : RightCompressed D
  · exact (compressedCriticalCore_spec h).1
  · simp [compressedCriticalCore, h]

theorem beta_subset_compressedCriticalCore (r k : ℕ) (D : Finset (Finset (Fin m))) :
    beta Finset.univ r k D ⊆ beta Finset.univ r k (compressedCriticalCore r k D) := by
  classical
  by_cases h : RightCompressed D
  · exact (compressedCriticalCore_spec h).2.2.1
  · simp [compressedCriticalCore, h]

theorem compressedCriticalCore_rightCompressed {D : Finset (Finset (Fin m))}
    (hcomp : RightCompressed D) : RightCompressed (compressedCriticalCore r k D) :=
  (compressedCriticalCore_spec hcomp).2.1

/-- Every retained core edge has a private witness at an *original* root. -/
theorem compressedCriticalCore_private_original {D : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hcomp : RightCompressed D) :
    ∀ E ∈ compressedCriticalCore r k D, ∃ S ∈ beta Finset.univ r k D,
      S ∈ privateRoots Finset.univ r k (compressedCriticalCore r k D) E :=
  private_roots_of_compressed_card_minimal hk hD (compressedCriticalCore_spec hcomp).1
    (compressedCriticalCore_spec hcomp).2.1 (compressedCriticalCore_spec hcomp).2.2.1
    (beta_shifted hcomp) (compressedCriticalCore_spec hcomp).2.2.2

/-- Full criticality is for the recomputed actual boundary of the core. -/
theorem compressedCriticalCore_fullyCritical {D : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hcomp : RightCompressed D) :
    FullyCritical Finset.univ r k (compressedCriticalCore r k D) := by
  intro E hE
  obtain ⟨S, _, hS⟩ := compressedCriticalCore_private_original hk hD hcomp E hE
  exact ⟨S, hS⟩

/-- Fully critical inputs are fixed by the compressed reduction. -/
theorem compressedCriticalCore_eq_self {D : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r)
    (hfull : FullyCritical Finset.univ r k D) : compressedCriticalCore r k D = D :=
  (fullyCritical_iff_minimal hk hD).mp hfull _ (compressedCriticalCore_subset r k D)
    (beta_subset_compressedCriticalCore r k D)

/-- **Idempotence** of compression-safe cardinal-minimum critical reduction. -/
theorem compressedCriticalCore_idempotent {D : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hcomp : RightCompressed D) :
    compressedCriticalCore r k (compressedCriticalCore r k D) = compressedCriticalCore r k D :=
  compressedCriticalCore_eq_self hk ((compressedCriticalCore_subset r k D).trans hD)
    (compressedCriticalCore_fullyCritical hk hD hcomp)

/-- At the compressed critical core, blocked faces and actual roots coincide. -/
theorem compressedCriticalCore_blocked_eq_beta {D : Finset (Finset (Fin m))}
    (hr : 0 < r) (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hcomp : RightCompressed D) :
    blocked Finset.univ r k (compressedCriticalCore r k D) =
      beta Finset.univ r k (compressedCriticalCore r k D) :=
  (compressedCriticalCore_fullyCritical hk hD hcomp).blocked_eq_beta hr hk
    ((compressedCriticalCore_subset r k D).trans hD)

/-- **Compression-safe critical reduction on `Fin m`.** No size relation is
needed; in particular this applies to `m = r*k-1`, `r ≥ 2`, `k ≥ 2`.
Every retained edge can be privately witnessed at an original root. -/
theorem exists_compressed_critical_reduction {D : Finset (Finset (Fin m))}
    (hr : 0 < r) (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hcomp : RightCompressed D) :
    ∃ K, K ⊆ D ∧ RightCompressed K ∧ beta Finset.univ r k D ⊆ beta Finset.univ r k K ∧
      FullyCritical Finset.univ r k K ∧ blocked Finset.univ r k K = beta Finset.univ r k K ∧
      ∀ E ∈ K, ∃ S ∈ beta Finset.univ r k D, S ∈ privateRoots Finset.univ r k K E :=
  ⟨compressedCriticalCore r k D, compressedCriticalCore_subset r k D,
    compressedCriticalCore_rightCompressed hcomp, beta_subset_compressedCriticalCore r k D,
    compressedCriticalCore_fullyCritical hk hD hcomp,
    compressedCriticalCore_blocked_eq_beta hr hk hD hcomp,
    compressedCriticalCore_private_original hk hD hcomp⟩


/-- A literal single-edge safe deletion, including minimality of the deleted
edge, its lack of private roots, and compression/boundary preservation. -/
def SafeDeletion (r k : ℕ) (D K : Finset (Finset (Fin m))) : Prop :=
  RightCompressed D ∧ RightCompressed K ∧
    beta Finset.univ r k D ⊆ beta Finset.univ r k K ∧
    ∃ E ∈ D, K = D.erase E ∧ ShiftMinimal D E ∧ privateRoots Finset.univ r k D E = ∅

/-- A finite path of safe deletions, with the actual boundary recomputed at
every step.  The empty path is allowed. -/
abbrev SafePruning (r k : ℕ) : Finset (Finset (Fin m)) → Finset (Finset (Fin m)) → Prop :=
  Relation.ReflTransGen (SafeDeletion r k)

theorem safeDeletion_subset {D K : Finset (Finset (Fin m))} (h : SafeDeletion r k D K) :
    K ⊆ D := by
  obtain ⟨E, _, rfl, _, _⟩ := h.2.2.2
  exact Finset.erase_subset _ _

theorem safeDeletion_card_lt {D K : Finset (Finset (Fin m))} (h : SafeDeletion r k D K) :
    K.card < D.card := by
  obtain ⟨E, hE, rfl, _, _⟩ := h.2.2.2
  exact Finset.card_erase_lt_of_mem hE

theorem safePruning_subset {D K : Finset (Finset (Fin m))} (h : SafePruning r k D K) :
    K ⊆ D := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hstep ih => exact (safeDeletion_subset hstep).trans ih

/-- Every root acquired along the chosen path survives every later step. -/
theorem safePruning_boundary_mono {D K : Finset (Finset (Fin m))}
    (h : SafePruning r k D K) : beta Finset.univ r k D ⊆ beta Finset.univ r k K := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hstep ih => exact ih.trans hstep.2.2.1

theorem safePruning_rightCompressed {D K : Finset (Finset (Fin m))}
    (h : SafePruning r k D K) (hcomp : RightCompressed D) : RightCompressed K := by
  induction h with
  | refl => exact hcomp
  | tail _ hstep _ => exact hstep.2.1

/-- A previously retained private witness persists through the entire dynamic
pruning path, with the same root and the same labelled allowed tail. -/
theorem safePruning_privateWitness {D K M : Finset (Finset (Fin m))} {E S : Finset (Fin m)}
    (h : SafePruning r k D K) (hw : PrivateWitness Finset.univ r k D E S M) :
    PrivateWitness Finset.univ r k K E S M :=
  hw.mono (safePruning_subset h) (safePruning_boundary_mono h hw.root)

/-- Well-founded finite-support induction produces an actual dynamic pruning
path.  Its terminal support is fully critical for its recomputed boundary. -/
theorem exists_safe_pruning {D : Finset (Finset (Fin m))}
    (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hcomp : RightCompressed D) :
    ∃ K, SafePruning r k D K ∧ RightCompressed K ∧ FullyCritical Finset.univ r k K := by
  classical
  revert hD hcomp
  refine Finset.strongInductionOn D ?_
  intro D ih hD hcomp
  by_cases hfull : FullyCritical Finset.univ r k D
  · exact ⟨D, Relation.ReflTransGen.refl, hcomp, hfull⟩
  · obtain ⟨E, hE, hmin, hprivate, hc, hb, _⟩ := exists_safe_deletion hk hD hcomp hfull
    obtain ⟨K, hpath, hcK, hfullK⟩ := ih (D.erase E) (Finset.erase_ssubset hE)
      ((Finset.erase_subset _ _).trans hD) hc
    have hstep : SafeDeletion r k D (D.erase E) :=
      ⟨hcomp, hc, hb, E, hE, rfl, hmin, hprivate⟩
    exact ⟨K, Relation.ReflTransGen.head hstep hpath, hcK, hfullK⟩

/-- Dynamic version of the critical reduction: every intermediate deletion is
safe for *all* roots then present, including all newly acquired roots. -/
theorem exists_dynamic_compressed_critical_reduction {D : Finset (Finset (Fin m))}
    (hr : 0 < r) (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) (hcomp : RightCompressed D) :
    ∃ K, SafePruning r k D K ∧ K ⊆ D ∧ RightCompressed K ∧
      beta Finset.univ r k D ⊆ beta Finset.univ r k K ∧
      FullyCritical Finset.univ r k K ∧ blocked Finset.univ r k K = beta Finset.univ r k K := by
  obtain ⟨K, hpath, hc, hfull⟩ := exists_safe_pruning hk hD hcomp
  have hKD := safePruning_subset hpath
  exact ⟨K, hpath, hKD, hc, safePruning_boundary_mono hpath, hfull,
    hfull.blocked_eq_beta hr hk (hKD.trans hD)⟩

end Pruning

section FullCompletion

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Embed the old vertices below a new largest vertex.  `WithTop α` is the
finite option type with its `none` vertex at the top. -/
def oldVertex : α ↪ WithTop α := ⟨fun x => (x : WithTop α), WithTop.coe_injective⟩

/-- An old edge, with its original vertex labels embedded unchanged. -/
def liftEdge (E : Finset α) : Finset (WithTop α) := E.map oldVertex

/-- The new-vertex edge with old base `S`. -/
def newEdge (S : Finset α) : Finset (WithTop α) := insert ⊤ (liftEdge S)

/-- The old-vertex base of any set, discarding the new vertex if present. -/
def oldBase (U : Finset (WithTop α)) : Finset α :=
  Finset.univ.filter (fun x => (x : WithTop α) ∈ U)

omit [DecidableEq α] [Fintype α] in
@[simp]
theorem mem_liftEdge {E : Finset α} {x : α} : (x : WithTop α) ∈ liftEdge E ↔ x ∈ E := by
  simp [liftEdge, oldVertex]

omit [DecidableEq α] [Fintype α] in
@[simp]
theorem top_notMem_liftEdge (E : Finset α) : (⊤ : WithTop α) ∉ liftEdge E := by
  simp [liftEdge, oldVertex]

omit [DecidableEq α] [Fintype α] in
@[simp]
theorem card_liftEdge (E : Finset α) : (liftEdge E).card = E.card :=
  Finset.card_map oldVertex

omit [Fintype α] in
@[simp]
theorem mem_newEdge {S : Finset α} {x : α} : (x : WithTop α) ∈ newEdge S ↔ x ∈ S := by
  simp [newEdge]

omit [Fintype α] in
@[simp]
theorem top_mem_newEdge (S : Finset α) : (⊤ : WithTop α) ∈ newEdge S := by
  simp [newEdge]

@[simp]
theorem mem_oldBase {U : Finset (WithTop α)} {x : α} : x ∈ oldBase U ↔ (x : WithTop α) ∈ U := by
  simp [oldBase]

@[simp]
theorem oldBase_liftEdge (E : Finset α) : oldBase (liftEdge E) = E := by
  ext x
  simp

@[simp]
theorem oldBase_newEdge (S : Finset α) : oldBase (newEdge S) = S := by
  ext x
  simp

theorem liftEdge_oldBase (U : Finset (WithTop α)) : liftEdge (oldBase U) = U.erase ⊤ := by
  ext x
  induction x using WithTop.recTopCoe <;> simp

theorem liftEdge_oldBase_of_notMem {U : Finset (WithTop α)} (h : (⊤ : WithTop α) ∉ U) :
    liftEdge (oldBase U) = U := by
  rw [liftEdge_oldBase, Finset.erase_eq_of_notMem h]

theorem newEdge_oldBase_of_mem {U : Finset (WithTop α)} (h : (⊤ : WithTop α) ∈ U) :
    newEdge (oldBase U) = U := by
  rw [newEdge, liftEdge_oldBase, Finset.insert_erase h]

omit [DecidableEq α] [Fintype α] in
theorem liftEdge_injective : Function.Injective (liftEdge (α := α)) :=
  Finset.map_injective oldVertex

theorem newEdge_injective : Function.Injective (newEdge (α := α)) := by
  intro S T heq
  simpa only [oldBase_newEdge] using congrArg oldBase heq

omit [DecidableEq α] [Fintype α] in
@[simp]
theorem liftEdge_eq_liftEdge {E F : Finset α} : liftEdge E = liftEdge F ↔ E = F :=
  liftEdge_injective.eq_iff

@[simp]
theorem newEdge_eq_newEdge {S T : Finset α} : newEdge S = newEdge T ↔ S = T :=
  newEdge_injective.eq_iff

omit [Fintype α] in
theorem newEdge_ne_liftEdge (S E : Finset α) : newEdge S ≠ liftEdge E := by
  intro heq
  exact top_notMem_liftEdge E (heq ▸ top_mem_newEdge S)

omit [Fintype α] in
@[simp]
theorem card_newEdge (S : Finset α) : (newEdge S).card = S.card + 1 := by
  simp [newEdge, top_notMem_liftEdge]

theorem univ_sdiff_newEdge (S : Finset α) :
    (Finset.univ : Finset (WithTop α)) \ newEdge S = liftEdge (Finset.univ \ S) := by
  ext x
  induction x using WithTop.recTopCoe <;> simp

theorem newEdge_union_lift_complement (S : Finset α) :
    newEdge S ∪ liftEdge (Finset.univ \ S) = Finset.univ := by
  ext x
  induction x using WithTop.recTopCoe <;> simp
  tauto

theorem newEdge_disjoint_lift_complement (S : Finset α) :
    Disjoint (newEdge S) (liftEdge (Finset.univ \ S)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  induction x using WithTop.recTopCoe <;> simp_all

/-- Lower a partition supported entirely on old vertices, retaining every
block.  Injectivity follows because no block contains the new vertex. -/
theorem partition_oldBase {A N : Finset (Finset (WithTop α))} {W : Finset α} {q : ℕ}
    (h : IsPartition A (liftEdge W) q N) {B : Finset (Finset α)}
    (hB : ∀ F ∈ N, oldBase F ∈ B) :
    IsPartition B W q (N.image oldBase) := by
  have hfix : ∀ F ∈ N, liftEdge (oldBase F) = F := by
    intro F hF
    apply liftEdge_oldBase_of_notMem
    exact fun ht => top_notMem_liftEdge W (h.edge_subset hF ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E hE
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
    exact hB F hF
  · rw [Finset.card_image_of_injOn (show Set.InjOn oldBase (N : Set (Finset (WithTop α))) from ?_)]
    · exact h.card
    · intro F hF G hG heq
      rw [← hfix F hF, ← hfix G hG, heq]
  · intro E hE F hF hEF
    obtain ⟨E₀, hE₀, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨F₀, hF₀, rfl⟩ := Finset.mem_image.mp hF
    apply Finset.disjoint_left.mpr
    intro x hxE hxF
    exact Finset.disjoint_left.mp
      (h.matching hE₀ hF₀ (fun heq => hEF (congrArg oldBase heq)))
      (mem_oldBase.mp hxE) (mem_oldBase.mp hxF)
  · ext x
    constructor
    · intro hx
      obtain ⟨F, hF, hxF⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF
      exact mem_liftEdge.mp (h.edge_subset hG (mem_oldBase.mp hxF))
    · intro hx
      have hx' : (x : WithTop α) ∈ N.biUnion id := by
        rw [h.cover]
        exact mem_liftEdge.mpr hx
      obtain ⟨F, hF, hxF⟩ := Finset.mem_biUnion.mp hx'
      exact Finset.mem_biUnion.mpr ⟨oldBase F, Finset.mem_image.mpr ⟨F, hF, rfl⟩,
        mem_oldBase.mpr hxF⟩

/-- Every full partition has a block through the new vertex. -/
theorem partition_has_newEdge {A N : Finset (Finset (WithTop α))} {q : ℕ}
    (h : IsPartition A Finset.univ q N) : ∃ S, newEdge S ∈ N := by
  have ht : (⊤ : WithTop α) ∈ N.biUnion id := by rw [h.cover]; simp
  obtain ⟨F, hF, htF⟩ := Finset.mem_biUnion.mp ht
  exact ⟨oldBase F, (newEdge_oldBase_of_mem htF).symm ▸ hF⟩

/-- Erase the new-vertex block and lower all remaining blocks to old labels. -/
theorem partition_erase_newEdge {A N : Finset (Finset (WithTop α))} {q : ℕ}
    (h : IsPartition A Finset.univ q N) {S : Finset α} (hS : newEdge S ∈ N)
    {B : Finset (Finset α)} (hB : ∀ E, liftEdge E ∈ A → E ∈ B) :
    IsPartition B (Finset.univ \ S) (q - 1) ((N.erase (newEdge S)).image oldBase) := by
  have hp := h.erase hS
  rw [univ_sdiff_newEdge] at hp
  apply partition_oldBase hp
  intro F hF
  have ht : (⊤ : WithTop α) ∉ F := fun ht =>
    top_notMem_liftEdge _ (hp.edge_subset hF ht)
  apply hB
  rw [liftEdge_oldBase_of_notMem ht]
  exact h.subfamily (Finset.mem_of_mem_erase hF)

/-- Adjoin the new-vertex block to a relabelled old partition. -/
theorem partition_insert_newEdge {B M : Finset (Finset α)} {S : Finset α} {q : ℕ}
    (h : IsPartition B (Finset.univ \ S) q M) {A : Finset (Finset (WithTop α))}
    (hA : ∀ E ∈ B, liftEdge E ∈ A) (hS : newEdge S ∈ A) :
    IsPartition A Finset.univ (q + 1) (insert (newEdge S) (M.image liftEdge)) := by
  have hp := partition_map h oldVertex (fun E hE => hA E (h.subfamily hE))
  have hnot : newEdge S ∉ M.image liftEdge := by
    intro hmem
    obtain ⟨E, _, heq⟩ := Finset.mem_image.mp hmem
    exact newEdge_ne_liftEdge S E heq.symm
  have hfull := hp.insert hS hnot (newEdge_disjoint_lift_complement S)
  change IsPartition A (newEdge S ∪ liftEdge (Finset.univ \ S)) (q + 1)
    (insert (newEdge S) (M.image liftEdge)) at hfull
  rwa [newEdge_union_lift_complement] at hfull

/-- The full blocker completion: old missing edges together with all new-vertex
edges whose bases are not actual roots. -/
noncomputable def fullCompletion (r k : ℕ) (D : Finset (Finset α)) :
    Finset (Finset (WithTop α)) :=
  D.image liftEdge ∪ ((edges Finset.univ (r - 1) \ beta Finset.univ r k D).image newEdge)

@[simp]
theorem mem_fullCompletion_liftEdge {r k : ℕ} {D : Finset (Finset α)} {E : Finset α} :
    liftEdge E ∈ fullCompletion r k D ↔ E ∈ D := by
  classical
  simp only [fullCompletion, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨F, hF, heq⟩ | ⟨S, _, heq⟩)
    · exact liftEdge_injective heq ▸ hF
    · exact (newEdge_ne_liftEdge S E heq).elim
  · intro hE
    exact Or.inl ⟨E, hE, rfl⟩

@[simp]
theorem mem_fullCompletion_newEdge {r k : ℕ} {D : Finset (Finset α)} {S : Finset α} :
    newEdge S ∈ fullCompletion r k D ↔ S ∈ edges Finset.univ (r - 1) ∧
      S ∉ beta Finset.univ r k D := by
  classical
  simp only [fullCompletion, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨E, _, heq⟩ | ⟨T, hT, heq⟩)
    · exact (newEdge_ne_liftEdge S E heq.symm).elim
    · exact Finset.mem_sdiff.mp (newEdge_injective heq ▸ hT)
  · intro hS
    exact Or.inr ⟨S, Finset.mem_sdiff.mpr hS, rfl⟩

theorem fullCompletion_uniform {r k : ℕ} {D : Finset (Finset α)} (hr : 0 < r)
    (hD : D ⊆ edges Finset.univ r) : fullCompletion r k D ⊆ edges Finset.univ r := by
  intro F hF
  rcases Finset.mem_union.mp hF with hF | hF
  · obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hF
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      simpa using (Finset.mem_powersetCard.mp (hD hE)).2⟩
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hF
    have hs := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hS).1).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [card_newEdge, hs]; omega⟩

@[simp]
theorem mem_allowed_fullCompletion_liftEdge {r k : ℕ} {D : Finset (Finset α)} {E : Finset α} :
    liftEdge E ∈ allowed Finset.univ r (fullCompletion r k D) ↔
      E ∈ allowed Finset.univ r D := by
  simp [mem_allowed]

theorem mem_allowed_fullCompletion_newEdge {r k : ℕ} {D : Finset (Finset α)}
    (hr : 0 < r) {S : Finset α} :
    newEdge S ∈ allowed Finset.univ r (fullCompletion r k D) ↔
      S ∈ beta Finset.univ r k D := by
  classical
  constructor
  · intro hS
    obtain ⟨_, hcard, hn⟩ := mem_allowed.mp hS
    rw [card_newEdge] at hcard
    have hface : S ∈ edges Finset.univ (r - 1) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩
    by_contra hroot
    exact hn (mem_fullCompletion_newEdge.mpr ⟨hface, hroot⟩)
  · intro hS
    have hcard := (mem_blocked.mp (mem_beta.mp hS).1).2.1
    refine mem_allowed.mpr ⟨Finset.subset_univ _, ?_, ?_⟩
    · rw [card_newEdge, hcard]
      omega
    · intro hmiss
      exact (mem_fullCompletion_newEdge.mp hmiss).2 hS

@[simp]
theorem mem_allowed_fullCompletion_erase_liftEdge {r k : ℕ} {D : Finset (Finset α)}
    {E F : Finset α} :
    liftEdge F ∈ allowed Finset.univ r ((fullCompletion r k D).erase (liftEdge E)) ↔
      F ∈ allowed Finset.univ r (D.erase E) := by
  simp [mem_allowed]


/-- A missing family meets every perfect `k`-partition of the finite ground
set: there is no full partition using only allowed edges. -/
def FullBlocker (V : Finset α) (r k : ℕ) (F : Finset (Finset α)) : Prop :=
  ¬ ∃ M, IsPartition (allowed V r F) V k M

/-- Unrestricted inclusion-minimality as a full perfect-partition blocker. -/
def MinimalFullBlocker (V : Finset α) (r k : ℕ) (F : Finset (Finset α)) : Prop :=
  FullBlocker V r k F ∧ ∀ G ⊆ F, FullBlocker V r k G → G = F

omit [Fintype α] in
/-- A full blocker is minimal exactly when making any single missing edge
allowed permits a full perfect partition. -/
theorem minimalFullBlocker_iff_private_partitions {V : Finset α} {r k : ℕ}
    {F : Finset (Finset α)} (hblock : FullBlocker V r k F) :
    MinimalFullBlocker V r k F ↔
      ∀ E ∈ F, ∃ M, IsPartition (allowed V r (F.erase E)) V k M := by
  classical
  constructor
  · intro hmin E hE
    by_contra hno
    have heq := hmin.2 (F.erase E) (Finset.erase_subset _ _) hno
    exact Finset.notMem_erase E F (heq.symm ▸ hE)
  · intro hprivate
    refine ⟨hblock, ?_⟩
    intro G hGF hG
    apply Finset.Subset.antisymm hGF
    intro E hEF
    by_contra hEG
    have hGdel : G ⊆ F.erase E := by
      intro X hX
      refine Finset.mem_erase.mpr ⟨?_, hGF hX⟩
      rintro rfl
      exact hEG hX
    obtain ⟨M, hM⟩ := hprivate E hEF
    exact hG ⟨M, hM.mono (allowed_antitone hGdel)⟩

omit [Fintype α] in
/-- Any partition made possible by deleting one edge from a full blocker must
use that deleted edge.  Thus its other blocks are all old allowed blocks. -/
theorem fullBlocker_deleted_edge_mem {V E : Finset α} {r k : ℕ}
    {F M : Finset (Finset α)} (hblock : FullBlocker V r k F)
    (hM : IsPartition (allowed V r (F.erase E)) V k M) : E ∈ M := by
  classical
  by_contra hnot
  apply hblock
  refine ⟨M, hM.change_allowed ?_⟩
  intro G hG
  apply mem_allowed_of_mem_allowed_erase (hM.subfamily hG)
  rintro rfl
  exact hnot hG

/-- The completion blocks every full perfect partition, for arbitrary missing
families.  Its new-vertex block is either missing or has an actual blocked root
as base. -/
theorem fullCompletion_blocker {r k : ℕ} {D : Finset (Finset α)} (hr : 0 < r) :
    FullBlocker Finset.univ r k (fullCompletion r k D) := by
  rintro ⟨N, hN⟩
  obtain ⟨S, hS⟩ := partition_has_newEdge hN
  have hroot := (mem_allowed_fullCompletion_newEdge hr).mp (hN.subfamily hS)
  have hp := partition_erase_newEdge hN hS (fun E hE =>
    mem_allowed_fullCompletion_liftEdge.mp hE)
  exact (mem_blocked.mp (mem_beta.mp hroot).1).2.2 ⟨_, hp⟩

/-- Full criticality supplies a unique-hit full partition for every edge of the
completion.  For old edges it extends the original private witness; for new-
vertex edges it uses `blocked = beta` to partition off the nonroot base. -/
theorem fullCompletion_private_partitions {r k : ℕ} {D : Finset (Finset α)}
    (hr : 0 < r) (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r)
    (hfull : FullyCritical Finset.univ r k D) :
    ∀ F ∈ fullCompletion r k D, ∃ N,
      IsPartition (allowed Finset.univ r ((fullCompletion r k D).erase F)) Finset.univ k N := by
  intro F hF
  rcases Finset.mem_union.mp hF with hF | hF
  · obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨S, hS⟩ := hfull E hE
    obtain ⟨M, hw⟩ := mem_privateRoots.mp hS
    have hp := hw.partition_after_erase hk (hD hE) hE
    have hnew := (allowed_subset_allowed_erase Finset.univ r
      (fullCompletion r k D) (liftEdge E))
      ((mem_allowed_fullCompletion_newEdge hr).mpr hw.root)
    have hP := partition_insert_newEdge hp
      (fun G hG => mem_allowed_fullCompletion_erase_liftEdge.mpr hG) hnew
    rw [show k - 1 + 1 = k by omega] at hP
    exact ⟨_, hP⟩
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hface, hnroot⟩ := Finset.mem_sdiff.mp hS
    obtain ⟨hSV, hScard⟩ := Finset.mem_powersetCard.mp hface
    have hparts : ∃ M, IsPartition (allowed Finset.univ r D) (Finset.univ \ S) (k - 1) M := by
      by_contra hno
      apply hnroot
      rw [← hfull.blocked_eq_beta hr hk hD]
      exact mem_blocked.mpr ⟨hSV, hScard, hno⟩
    obtain ⟨M, hM⟩ := hparts
    have hnew : newEdge S ∈ allowed Finset.univ r ((fullCompletion r k D).erase (newEdge S)) :=
      mem_allowed.mpr ⟨Finset.subset_univ _, by rw [card_newEdge, hScard]; omega,
        Finset.notMem_erase _ _⟩
    have hP := partition_insert_newEdge hM (fun E hE =>
      (allowed_subset_allowed_erase Finset.univ r (fullCompletion r k D) (newEdge S))
        (mem_allowed_fullCompletion_liftEdge.mpr hE)) hnew
    rw [show k - 1 + 1 = k by omega] at hP
    exact ⟨_, hP⟩

/-- **Minimal full-blocker correspondence.** A uniform old missing family is
fully critical exactly when its actual-boundary completion on the finite option
type `WithTop α` is an inclusion-minimal full perfect-partition blocker.
No compression or cardinality-of-ground-set assumption is needed for this iff. -/
theorem fullyCritical_iff_minimalFullCompletion {r k : ℕ} {D : Finset (Finset α)}
    (hr : 0 < r) (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r) :
    FullyCritical Finset.univ r k D ↔
      MinimalFullBlocker Finset.univ r k (fullCompletion r k D) := by
  constructor
  · intro hfull
    exact (minimalFullBlocker_iff_private_partitions (fullCompletion_blocker hr)).mpr
      (fullCompletion_private_partitions hr hk hD hfull)
  · intro hmin E hE
    have hprivate :=
      (minimalFullBlocker_iff_private_partitions (fullCompletion_blocker hr)).mp hmin
    obtain ⟨N, hN⟩ := hprivate (liftEdge E) (mem_fullCompletion_liftEdge.mpr hE)
    obtain ⟨S, hSN⟩ := partition_has_newEdge hN
    have hnew := mem_allowed_of_mem_allowed_erase (hN.subfamily hSN) (newEdge_ne_liftEdge S E)
    have hroot := (mem_allowed_fullCompletion_newEdge hr).mp hnew
    have hp := partition_erase_newEdge hN hSN (fun F hF =>
      mem_allowed_fullCompletion_erase_liftEdge.mp hF)
    have hlost : S ∉ beta Finset.univ r k (D.erase E) := by
      intro hroot'
      exact (mem_blocked.mp (mem_beta.mp hroot').1).2.2 ⟨_, hp⟩
    exact ⟨S, (lost_iff_private hk (hD hE) hE hroot).mp hlost⟩

end FullCompletion


section FullCompletionCompression

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- The complement of a left-compressed family in a uniform layer is right-
compressed.  Together with `rightCompressed_iff_allowed_shifted` this makes the
left/right convention compatible with `Shifting.Shifted`. -/
theorem allowed_rightCompressed_of_shifted {s : ℕ} {A : Finset (Finset α)}
    (hA : Shifted A) : RightCompressed (allowed Finset.univ s A) := by
  apply (rightCompressed_iff_dual_shifted _).mpr
  exact allowed_shifted ((rightCompressed_iff_dual_shifted (α := αᵒᵈ) A).mpr hA)

omit [Fintype α] in
@[simp]
theorem liftEdge_erase (E : Finset α) (i : α) :
    liftEdge (E.erase i) = (liftEdge E).erase (i : WithTop α) :=
  Finset.map_erase oldVertex E i

omit [Fintype α] in
theorem liftEdge_right_shift (E : Finset α) (i j : α) :
    liftEdge (insert j (E.erase i)) = insert (j : WithTop α) ((liftEdge E).erase (i : WithTop α)) := by
  rw [liftEdge, Finset.map_insert, Finset.map_erase]
  rfl

omit [Fintype α] in
theorem newEdge_right_shift (S : Finset α) (i j : α) :
    newEdge (insert j (S.erase i)) = insert (j : WithTop α) ((newEdge S).erase (i : WithTop α)) := by
  simp only [newEdge, liftEdge_right_shift,
    Finset.erase_insert_of_ne (WithTop.top_ne_coe (a := i)), Finset.insert_comm]

/-- **The full completion is right-compressed.** Shifts among old vertices use
right compression of `D` or the complement of its left-compressed boundary.
Shifting an old missing edge to the new top vertex leaves a shadowed base, hence
a nonroot, so the resulting new-vertex edge is missing as well. -/
theorem fullCompletion_rightCompressed {r k : ℕ} {D : Finset (Finset α)}
    (hD : D ⊆ edges Finset.univ r) (hcomp : RightCompressed D) :
    RightCompressed (fullCompletion r k D) := by
  intro F hF i j hij hi hj
  induction i using WithTop.recTopCoe with
  | top => exact (not_lt_of_ge le_top hij).elim
  | coe i =>
    induction j using WithTop.recTopCoe with
    | top =>
      have hfix := liftEdge_oldBase_of_notMem hj
      have hED : oldBase F ∈ D := mem_fullCompletion_liftEdge.mp (hfix.symm ▸ hF)
      have hiE : i ∈ oldBase F := mem_oldBase.mpr hi
      have hface : (oldBase F).erase i ∈ edges Finset.univ (r - 1) := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_erase_of_mem hiE, (Finset.mem_powersetCard.mp (hD hED)).2]
      have hnonroot : (oldBase F).erase i ∉ beta Finset.univ r k D := by
        intro hroot
        exact (mem_beta.mp hroot).2 _ hED (Finset.erase_subset _ _)
      have hnew := mem_fullCompletion_newEdge.mpr ⟨hface, hnonroot⟩
      rw [newEdge, liftEdge_erase, hfix] at hnew
      exact hnew
    | coe j =>
      have hij' : i < j := WithTop.coe_lt_coe.mp hij
      have hiB : i ∈ oldBase F := mem_oldBase.mpr hi
      have hjB : j ∉ oldBase F := fun h => hj (mem_oldBase.mp h)
      by_cases ht : (⊤ : WithTop α) ∈ F
      · have hfix := newEdge_oldBase_of_mem ht
        have hbase := mem_fullCompletion_newEdge.mp (hfix.symm ▸ hF)
        have hbasecomp : RightCompressed (allowed Finset.univ (r - 1) (beta Finset.univ r k D)) :=
          allowed_rightCompressed_of_shifted (beta_shifted hcomp)
        have hnewbase := hbasecomp (Finset.mem_sdiff.mpr hbase) hij' hiB hjB
        have hnew := mem_fullCompletion_newEdge.mpr (Finset.mem_sdiff.mp hnewbase)
        rw [newEdge_right_shift, hfix] at hnew
        exact hnew
      · have hfix := liftEdge_oldBase_of_notMem ht
        have hED := mem_fullCompletion_liftEdge.mp (hfix.symm ▸ hF)
        have hnew := (mem_fullCompletion_liftEdge (r := r) (k := k)).mpr (hcomp hED hij' hiB hjB)
        rw [liftEdge_right_shift, hfix] at hnew
        exact hnew

/-- A fully critical right-compressed old family produces a uniform minimal
right-compressed full blocker on one extra, largest vertex. -/
theorem fullCompletion_minimal_rightCompressed {r k : ℕ} {D : Finset (Finset α)}
    (hr : 0 < r) (hk : 2 ≤ k) (hD : D ⊆ edges Finset.univ r)
    (hcomp : RightCompressed D) (hfull : FullyCritical Finset.univ r k D) :
    fullCompletion r k D ⊆ edges Finset.univ r ∧ RightCompressed (fullCompletion r k D) ∧
      MinimalFullBlocker Finset.univ r k (fullCompletion r k D) :=
  ⟨fullCompletion_uniform hr hD, fullCompletion_rightCompressed hD hcomp,
    (fullyCritical_iff_minimalFullCompletion hr hk hD).mp hfull⟩


/-- The old missing family obtained by deleting the new largest vertex. -/
def internalMissing (r : ℕ) (F : Finset (Finset (WithTop α))) : Finset (Finset α) :=
  (edges Finset.univ r).filter (fun E => liftEdge E ∈ F)

@[simp]
theorem mem_internalMissing {r : ℕ} {F : Finset (Finset (WithTop α))} {E : Finset α} :
    E ∈ internalMissing r F ↔ E ∈ edges Finset.univ r ∧ liftEdge E ∈ F := by
  simp [internalMissing]

theorem internalMissing_uniform (r : ℕ) (F : Finset (Finset (WithTop α))) :
    internalMissing r F ⊆ edges Finset.univ r := Finset.filter_subset _ _

theorem mem_internalMissing_iff_liftEdge {r : ℕ} {F : Finset (Finset (WithTop α))}
    (hF : F ⊆ edges Finset.univ r) {E : Finset α} :
    E ∈ internalMissing r F ↔ liftEdge E ∈ F := by
  constructor
  · exact fun h => (mem_internalMissing.mp h).2
  · intro hE
    exact mem_internalMissing.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by simpa using (Finset.mem_powersetCard.mp (hF hE)).2⟩, hE⟩

@[simp]
theorem mem_allowed_internalMissing {r : ℕ} {F : Finset (Finset (WithTop α))}
    {E : Finset α} :
    E ∈ allowed Finset.univ r (internalMissing r F) ↔
      liftEdge E ∈ allowed Finset.univ r F := by
  simp only [mem_allowed, Finset.subset_univ, mem_internalMissing,
    Finset.mem_powersetCard, card_liftEdge, true_and]
  tauto

theorem internalMissing_rightCompressed {r : ℕ} {F : Finset (Finset (WithTop α))}
    (hcomp : RightCompressed F) : RightCompressed (internalMissing r F) := by
  intro E hE i j hij hi hj
  obtain ⟨hcard, hEF⟩ := mem_internalMissing.mp hE
  refine mem_internalMissing.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
  · rw [← vertexSwap_replace hi hj]
    simpa using (Finset.mem_powersetCard.mp hcard).2
  · rw [liftEdge_right_shift]
    exact hcomp hEF (WithTop.coe_lt_coe.mpr hij) (mem_liftEdge.mpr hi)
      (fun h => hj (mem_liftEdge.mp h))

/-- An allowed new-vertex block in a right-compressed full blocker has an
actual root as its base.  Blocking gives the partition obstruction, while an
extension of the base would shift to that forbidden new-vertex edge. -/
theorem root_of_allowed_newEdge {r k : ℕ} {F : Finset (Finset (WithTop α))}
    (hk : 2 ≤ k) (hblock : FullBlocker Finset.univ r k F) (hcomp : RightCompressed F)
    {S : Finset α} (hS : newEdge S ∈ allowed Finset.univ r F) :
    S ∈ beta Finset.univ r k (internalMissing r F) := by
  have hScard := (mem_allowed.mp hS).2.1
  rw [card_newEdge] at hScard
  refine mem_beta.mpr ⟨mem_blocked.mpr ⟨Finset.subset_univ _, by omega, ?_⟩, ?_⟩
  · rintro ⟨M, hM⟩
    have hp := partition_insert_newEdge hM
      (fun E hE => mem_allowed_internalMissing.mp hE) hS
    rw [show k - 1 + 1 = k by omega] at hp
    exact hblock ⟨_, hp⟩
  · intro E hE hSE
    obtain ⟨hEface, hEF⟩ := mem_internalMissing.mp hE
    have hEcard := (Finset.mem_powersetCard.mp hEface).2
    obtain ⟨i, hiS, hEq⟩ := Finset.exists_eq_insert_iff.mpr
      (show S ⊆ E ∧ S.card + 1 = E.card from ⟨hSE, by omega⟩)
    have hiE : i ∈ E := by rw [← hEq]; simp
    have hnew := hcomp hEF (WithTop.coe_lt_top i) (mem_liftEdge.mpr hiE) (top_notMem_liftEdge E)
    have heq : insert (⊤ : WithTop α) ((liftEdge E).erase (i : WithTop α)) = newEdge S := by
      rw [← liftEdge_erase, ← hEq]
      simp [newEdge, hiS]
    exact (mem_allowed.mp hS).2.2 (heq ▸ hnew)

/-- In a minimal right-compressed full blocker, the actual holes at the new
largest vertex are *exactly* the blocker boundary of its old missing family. -/
theorem beta_internalMissing_iff {r k : ℕ} {F : Finset (Finset (WithTop α))}
    (hr : 0 < r) (hk : 2 ≤ k) (hcomp : RightCompressed F)
    (hmin : MinimalFullBlocker Finset.univ r k F) {S : Finset α} :
    S ∈ beta Finset.univ r k (internalMissing r F) ↔
      S ∈ edges Finset.univ (r - 1) ∧ newEdge S ∉ F := by
  constructor
  · intro hroot
    obtain ⟨hSV, hScard, hno⟩ := mem_blocked.mp (mem_beta.mp hroot).1
    refine ⟨Finset.mem_powersetCard.mpr ⟨hSV, hScard⟩, ?_⟩
    intro hSF
    obtain ⟨N, hN⟩ := (minimalFullBlocker_iff_private_partitions hmin.1).mp hmin (newEdge S) hSF
    have hSN := fullBlocker_deleted_edge_mem hmin.1 hN
    have hp := partition_erase_newEdge hN hSN (fun E hE =>
      mem_allowed_internalMissing.mpr
        (mem_allowed_of_mem_allowed_erase hE (newEdge_ne_liftEdge S E).symm))
    exact hno ⟨_, hp⟩
  · rintro ⟨hface, hnot⟩
    apply root_of_allowed_newEdge hk hmin.1 hcomp
    refine mem_allowed.mpr ⟨Finset.subset_univ _, ?_, hnot⟩
    rw [card_newEdge, (Finset.mem_powersetCard.mp hface).2]
    omega

/-- Setwise hole/boundary identity, retaining the original base labels. -/
theorem beta_internalMissing_eq_holes {r k : ℕ} {F : Finset (Finset (WithTop α))}
    (hr : 0 < r) (hk : 2 ≤ k) (hcomp : RightCompressed F)
    (hmin : MinimalFullBlocker Finset.univ r k F) :
    beta Finset.univ r k (internalMissing r F) =
      (edges Finset.univ (r - 1)).filter (fun S => newEdge S ∉ F) := by
  ext S
  simpa only [Finset.mem_filter] using beta_internalMissing_iff hr hk hcomp hmin

/-- Reconstruct every uniform minimal right-compressed full blocker from its
old missing family and that family's actual boundary. -/
theorem fullCompletion_internalMissing_eq {r k : ℕ} {F : Finset (Finset (WithTop α))}
    (hr : 0 < r) (hk : 2 ≤ k) (hF : F ⊆ edges Finset.univ r)
    (hcomp : RightCompressed F) (hmin : MinimalFullBlocker Finset.univ r k F) :
    fullCompletion r k (internalMissing r F) = F := by
  classical
  ext U
  by_cases ht : (⊤ : WithTop α) ∈ U
  · have hfix := newEdge_oldBase_of_mem ht
    rw [← hfix, mem_fullCompletion_newEdge]
    constructor
    · rintro ⟨hface, hnroot⟩
      by_contra hnot
      exact hnroot ((beta_internalMissing_iff hr hk hcomp hmin).mpr ⟨hface, hnot⟩)
    · intro hUF
      have hcard := (Finset.mem_powersetCard.mp (hF hUF)).2
      rw [card_newEdge] at hcard
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩,
        fun hroot => ((beta_internalMissing_iff hr hk hcomp hmin).mp hroot).2 hUF⟩
  · have hfix := liftEdge_oldBase_of_notMem ht
    rw [← hfix, mem_fullCompletion_liftEdge, mem_internalMissing_iff_liftEdge hF]

/-- Conversely, deleting the new largest vertex from a uniform minimal right-
compressed full blocker leaves a fully critical old family. -/
theorem internalMissing_fullyCritical {r k : ℕ} {F : Finset (Finset (WithTop α))}
    (hr : 0 < r) (hk : 2 ≤ k) (hF : F ⊆ edges Finset.univ r)
    (hcomp : RightCompressed F) (hmin : MinimalFullBlocker Finset.univ r k F) :
    FullyCritical Finset.univ r k (internalMissing r F) := by
  apply (fullyCritical_iff_minimalFullCompletion hr hk (internalMissing_uniform r F)).mpr
  rw [fullCompletion_internalMissing_eq hr hk hF hcomp hmin]
  exact hmin

/-- Deleting the added vertex after completion recovers the original uniform
missing family, independently of criticality or compression. -/
theorem internalMissing_fullCompletion {r k : ℕ} {D : Finset (Finset α)}
    (hD : D ⊆ edges Finset.univ r) : internalMissing r (fullCompletion r k D) = D := by
  ext E
  simp only [mem_internalMissing, mem_fullCompletion_liftEdge]
  exact ⟨fun h => h.2, fun h => ⟨hD h, h⟩⟩

end FullCompletionCompression

end Erdos1020.BlockerCompression
