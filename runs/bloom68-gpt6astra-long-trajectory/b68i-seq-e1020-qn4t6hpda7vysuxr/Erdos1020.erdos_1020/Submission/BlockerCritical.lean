import FormalConjecturesUtil

/-!
# Actual finite blocker boundaries and critical supports

All families, edges and partitions below are finite.  A partition consists of
exactly the stated number of distinct pairwise disjoint allowed edges and its
union is exactly the stated vertex set.  Thus `beta` is the actual shadow-free
blocked boundary, not a relaxation or a first-hit test.

The structural results hold on an arbitrary finite ground set `V`; in particular
they apply when `V.card = r * k - 1`, with `r ≥ 1` and `k ≥ 2`.  Missing families
in the deletion and reduction theorems satisfy `D ⊆ edges V r`.  The ambient type
need not be finite: only the ground set and its edge families are finite.

Main results:
* `PrivateWitness.face_swap` gives the literal replacement partition, keeping
  every block of the labelled allowed tail.
* `deletion_loss`, `deletion_gain`, `deletion_boundary` and
  `deletion_loss_gain_exclusive` give the exact mutually exclusive update.
* `exists_minimal_protected_support` minimizes finite support while protecting
  specified original roots, and supplies a private root for every retained edge.
* `criticalCore` preserves the old boundary, is fully critical and idempotent;
  `criticalCore_blocked_eq_beta` removes the distinction between blocked faces
  and actual roots at the reduced support.

Rank-one qualification: the report's simpler gain test (old blocking plus a
unique missing extension) is exact for `r ≥ 2`, by
`deletion_boundary_of_rank_ge_two`.  At `r = 1`, the empty face does not exclude
`E` from a complementary partition, so `deletionGains` also tests blocking after
the deletion.  In fact `beta_rank_one_eq_empty` proves that the boundary is empty
on `k-1` vertices.  For example, at `r=1`, `k=2`, `V={v}`, `D={{v}}`, the old
blocked unique-extension candidate is the empty face, but there is no actual gain.

No order or compression is assumed or asserted to be preserved.  These are
structural blocker foundations, not a proof of a sharp chord or an extremal
matching conjecture.
-/

namespace Erdos1020.BlockerCritical

variable {α : Type*} [DecidableEq α]

/-- The `r`-edges on the finite ground set `V`. -/
abbrev edges (V : Finset α) (r : ℕ) : Finset (Finset α) := V.powersetCard r

/-- The allowed edges: all ground-set `r`-edges other than the missing family. -/
def allowed (V : Finset α) (r : ℕ) (D : Finset (Finset α)) : Finset (Finset α) :=
  edges V r \ D

@[simp]
theorem mem_allowed {V E : Finset α} {r : ℕ} {D : Finset (Finset α)} :
    E ∈ allowed V r D ↔ E ⊆ V ∧ E.card = r ∧ E ∉ D := by
  simp [allowed, Finset.mem_powersetCard, and_assoc]

/-- Matchings are finite families of pairwise disjoint edges, as in the usual
finite-family matching definition. -/
def IsMatching (M : Finset (Finset α)) : Prop :=
  (M : Set (Finset α)).PairwiseDisjoint id

/-- An allowed perfect partition of `W` into exactly `q` blocks. -/
structure IsPartition (A : Finset (Finset α)) (W : Finset α) (q : ℕ)
    (M : Finset (Finset α)) : Prop where
  subfamily : M ⊆ A
  card : M.card = q
  matching : IsMatching M
  cover : M.biUnion id = W

namespace IsPartition

variable {A B M : Finset (Finset α)} {W E : Finset α} {q : ℕ}

/-- Every partition block is contained in the set partitioned. -/
theorem edge_subset (h : IsPartition A W q M) (hE : E ∈ M) : E ⊆ W := by
  intro x hx
  rw [← h.cover]
  exact Finset.mem_biUnion.mpr ⟨E, hE, hx⟩

/-- Enlarging the allowed family preserves a given partition. -/
theorem mono (h : IsPartition A W q M) (hAB : A ⊆ B) :
    IsPartition B W q M :=
  ⟨h.subfamily.trans hAB, h.card, h.matching, h.cover⟩

/-- One may change the allowed family whenever all the blocks remain allowed. -/
theorem change_allowed (h : IsPartition A W q M) (hMB : M ⊆ B) :
    IsPartition B W q M :=
  ⟨hMB, h.card, h.matching, h.cover⟩

/-- Adjoin a new allowed block disjoint from the whole old partition. -/
theorem insert (h : IsPartition A W q M) (hEA : E ∈ A) (hEM : E ∉ M)
    (hd : Disjoint E W) : IsPartition A (E ∪ W) (q + 1) (insert E M) := by
  refine ⟨Finset.insert_subset_iff.mpr ⟨hEA, h.subfamily⟩,
    by simp [hEM, h.card], ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact hd.mono_right (h.edge_subset hb)
    · exact (hd.mono_right (h.edge_subset ha)).symm
    · exact h.matching ha hb hab
  · simp only [Finset.biUnion_insert, id_eq, h.cover]

/-- Removing a block removes exactly its vertices from the partition. -/
theorem erase (h : IsPartition A W q M) (hE : E ∈ M) :
    IsPartition A (W \ E) (q - 1) (M.erase E) := by
  refine ⟨(Finset.erase_subset _ _).trans h.subfamily,
    by rw [Finset.card_erase_of_mem hE, h.card], ?_, ?_⟩
  · intro a ha b hb hab
    exact h.matching (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
  · ext x
    constructor
    · intro hx
      obtain ⟨F, hF, hxF⟩ := Finset.mem_biUnion.mp hx
      have hFE := Finset.mem_erase.mp hF
      refine Finset.mem_sdiff.mpr ⟨h.edge_subset hFE.2 hxF, ?_⟩
      exact Finset.disjoint_left.mp (h.matching hFE.2 hE hFE.1) hxF
    · intro hx
      obtain ⟨hxW, hxE⟩ := Finset.mem_sdiff.mp hx
      rw [← h.cover] at hxW
      obtain ⟨F, hFM, hxF⟩ := Finset.mem_biUnion.mp hxW
      refine Finset.mem_biUnion.mpr ⟨F, Finset.mem_erase.mpr ⟨?_, hFM⟩, hxF⟩
      rintro rfl
      exact hxE hxF

end IsPartition

/-- A face is shadow-free if no missing edge contains it. -/
def ShadowFree (D : Finset (Finset α)) (S : Finset α) : Prop :=
  ∀ E ∈ D, ¬ S ⊆ E

/-- Missing extensions of a face, with the original edge labels retained. -/
def extensions (D : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  D.filter (fun E => S ⊆ E)

@[simp]
theorem mem_extensions {D : Finset (Finset α)} {S E : Finset α} :
    E ∈ extensions D S ↔ E ∈ D ∧ S ⊆ E := by
  simp [extensions]

/-- Shadow exclusion is exactly absence of missing extensions. -/
theorem shadowFree_iff_extensions_empty {D : Finset (Finset α)} {S : Finset α} :
    ShadowFree D S ↔ extensions D S = ∅ := by
  simp [ShadowFree, extensions, Finset.filter_eq_empty_iff]

/-- All blocked `(r-1)`-faces, including possibly shadowed faces. -/
noncomputable def blocked (V : Finset α) (r k : ℕ) (D : Finset (Finset α)) :
    Finset (Finset α) := by
  classical
  exact (edges V (r - 1)).filter (fun S =>
    ¬ ∃ M, IsPartition (allowed V r D) (V \ S) (k - 1) M)

/-- The actual blocker boundary: blocked faces contained in no missing edge. -/
noncomputable def beta (V : Finset α) (r k : ℕ) (D : Finset (Finset α)) :
    Finset (Finset α) := by
  classical
  exact (blocked V r k D).filter (ShadowFree D)

@[simp]
theorem mem_blocked {V S : Finset α} {r k : ℕ} {D : Finset (Finset α)} :
    S ∈ blocked V r k D ↔ S ⊆ V ∧ S.card = r - 1 ∧
      ¬ ∃ M, IsPartition (allowed V r D) (V \ S) (k - 1) M := by
  classical
  simp [blocked, Finset.mem_powersetCard, and_assoc]

@[simp]
theorem mem_beta {V S : Finset α} {r k : ℕ} {D : Finset (Finset α)} :
    S ∈ beta V r k D ↔ S ∈ blocked V r k D ∧ ShadowFree D S := by
  classical
  simp [beta]

theorem beta_subset_blocked (V : Finset α) (r k : ℕ) (D : Finset (Finset α)) :
    beta V r k D ⊆ blocked V r k D := by
  intro S hS
  exact (mem_beta.mp hS).1

/-- A labelled private witness at an actual root.  Missing-edge membership is
supplied separately in the criticality and deletion theorems. -/
structure PrivateWitness (V : Finset α) (r k : ℕ) (D : Finset (Finset α))
    (E S : Finset α) (M : Finset (Finset α)) : Prop where
  root : S ∈ beta V r k D
  disjoint : Disjoint S E
  tail : IsPartition (allowed V r D) (V \ (S ∪ E)) (k - 2) M

/-- Private roots of `E`, recorded as a finite subfamily of the actual boundary. -/
noncomputable def privateRoots (V : Finset α) (r k : ℕ) (D : Finset (Finset α))
    (E : Finset α) : Finset (Finset α) := by
  classical
  exact (beta V r k D).filter (fun S => ∃ M, PrivateWitness V r k D E S M)

@[simp]
theorem mem_privateRoots {V E S : Finset α} {r k : ℕ} {D : Finset (Finset α)} :
    S ∈ privateRoots V r k D E ↔ ∃ M, PrivateWitness V r k D E S M := by
  classical
  simp only [privateRoots, Finset.mem_filter]
  exact ⟨fun h => h.2, fun ⟨M, h⟩ => ⟨h.root, M, h⟩⟩

theorem privateRoots_subset_beta (V : Finset α) (r k : ℕ)
    (D : Finset (Finset α)) (E : Finset α) : privateRoots V r k D E ⊆ beta V r k D := by
  intro S hS
  obtain ⟨M, hM⟩ := mem_privateRoots.mp hS
  exact hM.root

/-- Removing missing edges only enlarges the allowed family. -/
theorem allowed_antitone {V : Finset α} {r : ℕ} {D K : Finset (Finset α)}
    (hKD : K ⊆ D) : allowed V r D ⊆ allowed V r K := by
  intro E hE
  obtain ⟨hEV, hcard, hED⟩ := mem_allowed.mp hE
  exact mem_allowed.mpr ⟨hEV, hcard, fun h => hED (hKD h)⟩

/-- Deleting missing edges cannot create a new partition obstruction. -/
theorem blocked_mono {V : Finset α} {r k : ℕ} {D K : Finset (Finset α)}
    (hKD : K ⊆ D) : blocked V r k K ⊆ blocked V r k D := by
  intro S hS
  obtain ⟨hSV, hcard, hblock⟩ := mem_blocked.mp hS
  refine mem_blocked.mpr ⟨hSV, hcard, ?_⟩
  rintro ⟨M, hM⟩
  exact hblock ⟨M, hM.mono (allowed_antitone hKD)⟩

omit [DecidableEq α] in
/-- Shadow exclusion persists when missing edges are deleted. -/
theorem ShadowFree.mono {D K : Finset (Finset α)} {S : Finset α}
    (h : ShadowFree D S) (hKD : K ⊆ D) : ShadowFree K S := by
  intro E hE
  exact h E (hKD hE)

/-- An old allowed block stays allowed after one deletion. -/
theorem allowed_subset_allowed_erase (V : Finset α) (r : ℕ)
    (D : Finset (Finset α)) (E : Finset α) :
    allowed V r D ⊆ allowed V r (D.erase E) :=
  allowed_antitone (Finset.erase_subset _ _)

/-- Apart from the deleted edge, newly allowed blocks were already allowed. -/
theorem mem_allowed_of_mem_allowed_erase {V E F : Finset α} {r : ℕ}
    {D : Finset (Finset α)} (hF : F ∈ allowed V r (D.erase E)) (hne : F ≠ E) :
    F ∈ allowed V r D := by
  obtain ⟨hFV, hcard, hFD⟩ := mem_allowed.mp hF
  exact mem_allowed.mpr ⟨hFV, hcard, fun h => hFD (Finset.mem_erase.mpr ⟨hne, h⟩)⟩

namespace PrivateWitness

variable {V E S : Finset α} {r k : ℕ} {D M : Finset (Finset α)}

/-- **Private-witness face swap.** For each `i ∈ E`, replace the missing block
`E` by the allowed block `insert i S`.  The old allowed tail is unchanged. -/
theorem face_swap (h : PrivateWitness V r k D E S M) (hr : 0 < r) (hk : 2 ≤ k)
    (hE : E ∈ edges V r) {i : α} (hi : i ∈ E) :
    IsPartition (allowed V r D) (V \ E.erase i) (k - 1) (insert (insert i S) M) := by
  obtain ⟨hSV, hScard, _⟩ := mem_blocked.mp (mem_beta.mp h.root).1
  obtain ⟨hEV, _⟩ := Finset.mem_powersetCard.mp hE
  have hiS : i ∉ S := fun hiS => Finset.disjoint_left.mp h.disjoint hiS hi
  have hQ : insert i S ∈ allowed V r D := by
    refine mem_allowed.mpr ⟨Finset.insert_subset_iff.mpr ⟨hEV hi, hSV⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hiS, hScard]
      omega
    · intro hQD
      exact (mem_beta.mp h.root).2 _ hQD (Finset.subset_insert _ _)
  have hd : Disjoint (insert i S) (V \ (S ∪ E)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxW
    have hn := (Finset.mem_sdiff.mp hxW).2
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hn (Finset.mem_union_right S hi)
    · exact hn (Finset.mem_union_left E hxS)
  have hQM : insert i S ∉ M := by
    intro hQM
    exact Finset.disjoint_left.mp hd (Finset.mem_insert_self i S)
      (h.tail.edge_subset hQM (Finset.mem_insert_self i S))
  have hcover : insert i S ∪ (V \ (S ∪ E)) = V \ E.erase i := by
    ext x
    by_cases hxS : x ∈ S
    · have hxV := hSV hxS
      have hxE := Finset.disjoint_left.mp h.disjoint hxS
      simp [hxS, hxV, hxE]
    · by_cases hxi : x = i
      · subst x
        simp [hi, hiS, hEV hi]
      · simp [hxS, hxi]
  have hp := h.tail.insert hQ hQM hd
  rw [hcover, show k - 2 + 1 = k - 1 by omega] at hp
  exact hp

/-- Every codimension-one face of a privately witnessed edge has an actual
allowed perfect partition of its complement. -/
theorem face_partition (h : PrivateWitness V r k D E S M) (hr : 0 < r) (hk : 2 ≤ k)
    (hE : E ∈ edges V r) {T : Finset α} (hTE : T ⊆ E) (hT : T.card = r - 1) :
    ∃ N, IsPartition (allowed V r D) (V \ T) (k - 1) N := by
  have hEcard := (Finset.mem_powersetCard.mp hE).2
  obtain ⟨i, hiT, hEq⟩ := Finset.exists_eq_insert_iff.mpr
    (show T ⊆ E ∧ T.card + 1 = E.card from ⟨hTE, by omega⟩)
  have hiE : i ∈ E := by rw [← hEq]; exact Finset.mem_insert_self _ _
  refine ⟨insert (insert i S) M, ?_⟩
  simpa [← hEq, hiT] using h.face_swap hr hk hE hiE

/-- Making the privately witnessed edge allowed destroys its private root. -/
theorem partition_after_erase (h : PrivateWitness V r k D E S M) (hk : 2 ≤ k)
    (hE : E ∈ edges V r) (hED : E ∈ D) :
    IsPartition (allowed V r (D.erase E)) (V \ S) (k - 1) (insert E M) := by
  obtain ⟨hEV, hEcard⟩ := Finset.mem_powersetCard.mp hE
  have hEA : E ∈ allowed V r (D.erase E) :=
    mem_allowed.mpr ⟨hEV, hEcard, Finset.notMem_erase _ _⟩
  have hEM : E ∉ M := fun hEM => (mem_allowed.mp (h.tail.subfamily hEM)).2.2 hED
  have hd : Disjoint E (V \ (S ∪ E)) := by
    apply Finset.disjoint_left.mpr
    intro x hxE hxW
    exact (Finset.mem_sdiff.mp hxW).2 (Finset.mem_union_right S hxE)
  have hcover : E ∪ (V \ (S ∪ E)) = V \ S := by
    ext x
    by_cases hxE : x ∈ E
    · have hxV := hEV hxE
      have hxS := Finset.disjoint_left.mp h.disjoint.symm hxE
      simp [hxE, hxV, hxS]
    · simp [hxE]
  have hp := (h.tail.mono (allowed_subset_allowed_erase V r D E)).insert hEA hEM hd
  rw [hcover, show k - 2 + 1 = k - 1 by omega] at hp
  exact hp

end PrivateWitness

/-- A critical edge has no blocked codimension-one face, even before shadow
exclusion.  This is the obstruction to simultaneous deletion losses and gains. -/
theorem privateRoots_not_blocked_face {V E T : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hr : 0 < r) (hk : 2 ≤ k) (hE : E ∈ edges V r)
    (hprivate : (privateRoots V r k D E).Nonempty) (hTE : T ⊆ E) :
    T ∉ blocked V r k D := by
  obtain ⟨S, hS⟩ := hprivate
  obtain ⟨M, hM⟩ := mem_privateRoots.mp hS
  intro hT
  obtain ⟨_, hTcard, hTblock⟩ := mem_blocked.mp hT
  exact hTblock (hM.face_partition hr hk hE hTE hTcard)

/-- An old root is lost under a single-edge deletion exactly when it is private
for that edge.  The forward direction extracts the allowed tail by erasing `E`
from the newly available partition. -/
theorem lost_iff_private {V E S : Finset α} {r k : ℕ} {D : Finset (Finset α)}
    (hk : 2 ≤ k) (hE : E ∈ edges V r) (hED : E ∈ D) (hS : S ∈ beta V r k D) :
    S ∉ beta V r k (D.erase E) ↔ S ∈ privateRoots V r k D E := by
  obtain ⟨hSblock, hSfree⟩ := mem_beta.mp hS
  obtain ⟨hSV, hScard, hSno⟩ := mem_blocked.mp hSblock
  constructor
  · intro hlost
    have hpart : ∃ N, IsPartition (allowed V r (D.erase E)) (V \ S) (k - 1) N := by
      by_contra hno
      exact hlost (mem_beta.mpr ⟨mem_blocked.mpr ⟨hSV, hScard, hno⟩,
        hSfree.mono (Finset.erase_subset _ _)⟩)
    obtain ⟨N, hN⟩ := hpart
    have hEN : E ∈ N := by
      by_contra hEN
      apply hSno
      refine ⟨N, hN.change_allowed ?_⟩
      intro F hFN
      apply mem_allowed_of_mem_allowed_erase (hN.subfamily hFN)
      rintro rfl
      exact hEN hFN
    have hd : Disjoint S E := by
      apply Finset.disjoint_left.mpr
      intro x hxS hxE
      exact (Finset.mem_sdiff.mp (hN.edge_subset hEN hxE)).2 hxS
    have htail := (hN.erase hEN).change_allowed (B := allowed V r D) (by
      intro F hFN
      exact mem_allowed_of_mem_allowed_erase (hN.subfamily (Finset.mem_of_mem_erase hFN))
        (Finset.mem_erase.mp hFN).1)
    have hcover : (V \ S) \ E = V \ (S ∪ E) := by
      ext x
      simp [and_assoc]
    rw [hcover, show k - 1 - 1 = k - 2 by omega] at htail
    exact mem_privateRoots.mpr ⟨N.erase E, ⟨hS, hd, htail⟩⟩
  · intro hprivate hnew
    obtain ⟨M, hM⟩ := mem_privateRoots.mp hprivate
    exact (mem_blocked.mp (mem_beta.mp hnew).1).2.2
      ⟨insert E M, hM.partition_after_erase hk hE hED⟩

/-- Setwise form of the exact loss classification. -/
theorem deletion_loss {V E : Finset α} {r k : ℕ} {D : Finset (Finset α)}
    (hk : 2 ≤ k) (hD : D ⊆ edges V r) (hE : E ∈ D) :
    beta V r k D \ beta V r k (D.erase E) = privateRoots V r k D E := by
  ext S
  constructor
  · intro hS
    obtain ⟨hS, hlost⟩ := Finset.mem_sdiff.mp hS
    exact (lost_iff_private hk (hD hE) hE hS).mp hlost
  · intro hS
    have hroot := privateRoots_subset_beta V r k D E hS
    exact Finset.mem_sdiff.mpr ⟨hroot, (lost_iff_private hk (hD hE) hE hroot).mpr hS⟩

/-- A singleton extension family identifies both the missing edge and its face. -/
theorem extension_of_singleton {D : Finset (Finset α)} {S E : Finset α}
    (h : extensions D S = {E}) : E ∈ D ∧ S ⊆ E := by
  apply mem_extensions.mp
  rw [h]
  exact Finset.mem_singleton_self _

/-- Unique extension, stated without a degree-count abbreviation. -/
theorem extensions_eq_singleton_iff {D : Finset (Finset α)} {S E : Finset α}
    (hED : E ∈ D) : extensions D S = {E} ↔
      S ⊆ E ∧ ∀ F ∈ D, S ⊆ F → F = E := by
  constructor
  · intro h
    refine ⟨(extension_of_singleton h).2, ?_⟩
    intro F hFD hSF
    have hF := mem_extensions.mpr ⟨hFD, hSF⟩
    rw [h] at hF
    exact Finset.mem_singleton.mp hF
  · intro h
    ext F
    simp only [mem_extensions, Finset.mem_singleton]
    constructor
    · rintro ⟨hFD, hSF⟩
      exact h.2 F hFD hSF
    · rintro rfl
      exact ⟨hED, h.1⟩

/-- The report's gain candidates: old blocked faces whose unique missing
extension is `E`.  They are exactly the gains when `r ≥ 2`. -/
noncomputable def gainFaces (V : Finset α) (r k : ℕ) (D : Finset (Finset α))
    (E : Finset α) : Finset (Finset α) := by
  classical
  exact (blocked V r k D).filter (fun T => extensions D T = {E})

/-- Actual gains, valid also at rank one.  The face must remain blocked after
the deletion.  At positive face size this extra test is redundant. -/
noncomputable def deletionGains (V : Finset α) (r k : ℕ) (D : Finset (Finset α))
    (E : Finset α) : Finset (Finset α) := by
  classical
  exact (blocked V r k (D.erase E)).filter (fun T => extensions D T = {E})

@[simp]
theorem mem_gainFaces {V E T : Finset α} {r k : ℕ} {D : Finset (Finset α)} :
    T ∈ gainFaces V r k D E ↔ T ∈ blocked V r k D ∧ extensions D T = {E} := by
  classical
  simp [gainFaces]

@[simp]
theorem mem_deletionGains {V E T : Finset α} {r k : ℕ} {D : Finset (Finset α)} :
    T ∈ deletionGains V r k D E ↔
      T ∈ blocked V r k (D.erase E) ∧ extensions D T = {E} := by
  classical
  simp [deletionGains]

/-- Gains are always old blocked faces with a unique missing extension. -/
theorem deletionGains_subset_gainFaces (V : Finset α) (r k : ℕ)
    (D : Finset (Finset α)) (E : Finset α) :
    deletionGains V r k D E ⊆ gainFaces V r k D E := by
  intro T hT
  obtain ⟨hblock, hext⟩ := mem_deletionGains.mp hT
  exact mem_gainFaces.mpr ⟨blocked_mono (Finset.erase_subset _ _) hblock, hext⟩

/-- The exact new-root classification.  Unlike the loss classification, this
identity requires no rank, uniformity, or matching-count assumptions. -/
theorem deletion_gain (V : Finset α) (r k : ℕ) (D : Finset (Finset α)) (E : Finset α) :
    beta V r k (D.erase E) \ beta V r k D = deletionGains V r k D E := by
  classical
  ext T
  constructor
  · intro hT
    obtain ⟨hnew, hold⟩ := Finset.mem_sdiff.mp hT
    obtain ⟨hblock, hfree⟩ := mem_beta.mp hnew
    have hOldblock := blocked_mono (Finset.erase_subset _ _) hblock
    have hEE : E ∈ extensions D T := by
      by_contra hEE
      apply hold
      refine mem_beta.mpr ⟨hOldblock, ?_⟩
      intro F hFD hTF
      by_cases hFE : F = E
      · subst F
        exact hEE (mem_extensions.mpr ⟨hFD, hTF⟩)
      · exact hfree F (Finset.mem_erase.mpr ⟨hFE, hFD⟩) hTF
    have hext : extensions D T = {E} := by
      apply (extensions_eq_singleton_iff (mem_extensions.mp hEE).1).mpr
      refine ⟨(mem_extensions.mp hEE).2, ?_⟩
      intro F hFD hTF
      by_contra hFE
      exact hfree F (Finset.mem_erase.mpr ⟨hFE, hFD⟩) hTF
    exact mem_deletionGains.mpr ⟨hblock, hext⟩
  · intro hT
    obtain ⟨hblock, hext⟩ := mem_deletionGains.mp hT
    obtain ⟨hED, hTE⟩ := extension_of_singleton hext
    refine Finset.mem_sdiff.mpr ⟨mem_beta.mpr ⟨hblock, ?_⟩, ?_⟩
    · intro F hFD hTF
      have hFE := (extensions_eq_singleton_iff hED).mp hext |>.2 F
        (Finset.mem_of_mem_erase hFD) hTF
      exact (Finset.mem_erase.mp hFD).1 hFE
    · intro hOld
      exact (mem_beta.mp hOld).2 E hED hTE

/-- **Exact deletion boundary**, with rank-one-safe gains. -/
theorem deletion_boundary {V E : Finset α} {r k : ℕ} {D : Finset (Finset α)}
    (hk : 2 ≤ k) (hD : D ⊆ edges V r) (hE : E ∈ D) :
    beta V r k (D.erase E) =
      (beta V r k D \ privateRoots V r k D E) ∪ deletionGains V r k D E := by
  rw [← deletion_loss hk hD hE, ← deletion_gain V r k D E]
  ext S
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

/-- The displayed surviving roots and gains in the exact update are disjoint. -/
theorem deletion_boundary_disjoint (V : Finset α) (r k : ℕ)
    (D : Finset (Finset α)) (E : Finset α) :
    Disjoint (beta V r k D \ privateRoots V r k D E) (deletionGains V r k D E) := by
  rw [← deletion_gain V r k D E]
  apply Finset.disjoint_left.mpr
  intro S hS hnew
  exact (Finset.mem_sdiff.mp hnew).2 (Finset.mem_sdiff.mp hS).1

/-- A critical edge has no old blocked unique-extension face. -/
theorem gainFaces_eq_empty_of_private {V E : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hr : 0 < r) (hk : 2 ≤ k) (hE : E ∈ edges V r)
    (hprivate : (privateRoots V r k D E).Nonempty) : gainFaces V r k D E = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro T hT
  obtain ⟨hblock, hext⟩ := mem_gainFaces.mp hT
  exact privateRoots_not_blocked_face hr hk hE hprivate (extension_of_singleton hext).2 hblock

/-- **Loss/gain exclusion**: any private root rules out every new root. -/
theorem deletionGains_eq_empty_of_private {V E : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hr : 0 < r) (hk : 2 ≤ k) (hE : E ∈ edges V r)
    (hprivate : (privateRoots V r k D E).Nonempty) : deletionGains V r k D E = ∅ := by
  have hsub := deletionGains_subset_gainFaces V r k D E
  rw [gainFaces_eq_empty_of_private hr hk hE hprivate] at hsub
  exact Finset.subset_empty.mp hsub

/-- A one-edge deletion never both loses old roots and gains new roots. -/
theorem deletion_loss_gain_exclusive {V E : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hr : 0 < r) (hk : 2 ≤ k)
    (hD : D ⊆ edges V r) (hE : E ∈ D) :
    ¬ ((beta V r k D \ beta V r k (D.erase E)).Nonempty ∧
      (beta V r k (D.erase E) \ beta V r k D).Nonempty) := by
  rw [deletion_loss hk hD hE, deletion_gain V r k D E]
  rintro ⟨hloss, hgain⟩
  rw [deletionGains_eq_empty_of_private hr hk (hD hE) hloss] at hgain
  exact Finset.not_nonempty_empty hgain

/-- A noncritical edge can be safely deleted with respect to every current root. -/
theorem boundary_subset_erase_iff {V E : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hk : 2 ≤ k) (hD : D ⊆ edges V r) (hE : E ∈ D) :
    beta V r k D ⊆ beta V r k (D.erase E) ↔ privateRoots V r k D E = ∅ := by
  rw [← Finset.sdiff_eq_empty_iff_subset, deletion_loss hk hD hE]

/-- Exact cardinal balance, with no truncated subtraction on either side. -/
theorem deletion_boundary_card {V E : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hk : 2 ≤ k) (hD : D ⊆ edges V r) (hE : E ∈ D) :
    (beta V r k (D.erase E)).card + (privateRoots V r k D E).card =
      (beta V r k D).card + (deletionGains V r k D E).card := by
  rw [deletion_boundary hk hD hE,
    Finset.card_union_of_disjoint (deletion_boundary_disjoint V r k D E)]
  have hcard := Finset.card_sdiff_add_card_eq_card (privateRoots_subset_beta V r k D E)
  omega

/-- Exact one-edge variation of the edge-minus-boundary gap, for any real
coefficient.  No positivity of the coefficient is needed for this identity. -/
theorem deletion_gap_change {V E : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hk : 2 ≤ k) (hD : D ⊆ edges V r) (hE : E ∈ D) (c : ℝ) :
    ((D.erase E).card : ℝ) - c * (beta V r k (D.erase E)).card -
      ((D.card : ℝ) - c * (beta V r k D).card) =
        -1 + c * (privateRoots V r k D E).card - c * (deletionGains V r k D E).card := by
  have hsize : ((D.erase E).card : ℝ) + 1 = (D.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hE
  have hbalance : ((beta V r k (D.erase E)).card : ℝ) + (privateRoots V r k D E).card =
      (beta V r k D).card + (deletionGains V r k D E).card := by
    exact_mod_cast deletion_boundary_card hk hD hE
  have hscaled := congrArg (fun x : ℝ => c * x) hbalance
  nlinarith only [hsize, hscaled]


/-- If a nonempty face is contained in `E`, no partition of its complement can
use `E`.  Its blocking status is therefore unchanged by the deletion. -/
theorem blocked_erase_iff_of_nonempty_subset {V E T : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hTE : T ⊆ E) (hT : T.Nonempty) :
    T ∈ blocked V r k (D.erase E) ↔ T ∈ blocked V r k D := by
  constructor
  · exact fun h => blocked_mono (Finset.erase_subset _ _) h
  · intro hblock
    obtain ⟨hTV, hcard, hno⟩ := mem_blocked.mp hblock
    refine mem_blocked.mpr ⟨hTV, hcard, ?_⟩
    rintro ⟨M, hM⟩
    apply hno
    refine ⟨M, hM.change_allowed ?_⟩
    intro F hFM
    apply mem_allowed_of_mem_allowed_erase (hM.subfamily hFM)
    rintro rfl
    obtain ⟨i, hiT⟩ := hT
    exact (Finset.mem_sdiff.mp (hM.edge_subset hFM (hTE hiT))).2 hiT

/-- For `r ≥ 2` the report's old-blocked unique-extension test is exact. -/
theorem deletionGains_eq_gainFaces {V E : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hr : 2 ≤ r) :
    deletionGains V r k D E = gainFaces V r k D E := by
  apply Finset.Subset.antisymm (deletionGains_subset_gainFaces V r k D E)
  intro T hT
  obtain ⟨hblock, hext⟩ := mem_gainFaces.mp hT
  have hcard := (mem_blocked.mp hblock).2.1
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  refine mem_deletionGains.mpr ⟨?_, hext⟩
  exact (blocked_erase_iff_of_nonempty_subset (extension_of_singleton hext).2 hTne).mpr hblock

/-- The report's deletion formula, valid for every nonempty face rank. -/
theorem deletion_boundary_of_rank_ge_two {V E : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hD : D ⊆ edges V r) (hE : E ∈ D) :
    beta V r k (D.erase E) =
      (beta V r k D \ privateRoots V r k D E) ∪ gainFaces V r k D E := by
  rw [deletion_boundary hk hD hE, deletionGains_eq_gainFaces hr]

/-- A support is fully critical when every retained missing edge has a private
root at its current, recomputed actual boundary. -/
def FullyCritical (V : Finset α) (r k : ℕ) (D : Finset (Finset α)) : Prop :=
  ∀ E ∈ D, (privateRoots V r k D E).Nonempty

/-- A labelled witness persists through a support reduction if its root is
preserved.  Its allowed tail need not be changed. -/
theorem PrivateWitness.mono {V E S : Finset α} {r k : ℕ}
    {D K M : Finset (Finset α)} (h : PrivateWitness V r k D E S M)
    (hKD : K ⊆ D) (hroot : S ∈ beta V r k K) : PrivateWitness V r k K E S M :=
  ⟨hroot, h.disjoint, h.tail.mono (allowed_antitone hKD)⟩

/-- Safe support reduction preserves all already retained private witnesses. -/
theorem privateRoots_mono {V E : Finset α} {r k : ℕ} {D K : Finset (Finset α)}
    (hKD : K ⊆ D) (hroots : beta V r k D ⊆ beta V r k K) :
    privateRoots V r k D E ⊆ privateRoots V r k K E := by
  intro S hS
  obtain ⟨M, hM⟩ := mem_privateRoots.mp hS
  exact mem_privateRoots.mpr ⟨M, hM.mono hKD (hroots hM.root)⟩

/-- A fully critical support has no shadowed blocked faces. -/
theorem FullyCritical.blocked_eq_beta {V : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (h : FullyCritical V r k D) (hr : 0 < r) (hk : 2 ≤ k)
    (hD : D ⊆ edges V r) : blocked V r k D = beta V r k D := by
  apply Finset.Subset.antisymm ?_ (beta_subset_blocked V r k D)
  intro T hT
  refine mem_beta.mpr ⟨hT, ?_⟩
  intro E hED hTE
  exact privateRoots_not_blocked_face hr hk (hD hED) (h E hED) hTE hT

/-- Finite cardinal minimization among subfamilies protecting a prescribed
family `R` of original roots.  No compression or matching assumption is used
in the minimization itself. -/
theorem exists_card_minimal_support {V : Finset α} {r k : ℕ}
    {D R : Finset (Finset α)} (hR : R ⊆ beta V r k D) :
    ∃ K, K ⊆ D ∧ R ⊆ beta V r k K ∧
      ∀ L ⊆ D, R ⊆ beta V r k L → K.card ≤ L.card := by
  classical
  let candidates := D.powerset.filter (fun K => R ⊆ beta V r k K)
  have hne : candidates.Nonempty := ⟨D, by simp [candidates, hR]⟩
  obtain ⟨K, hK, hmin⟩ := Finset.exists_min_image candidates Finset.card hne
  obtain ⟨hKD, hRK⟩ := Finset.mem_filter.mp hK
  refine ⟨K, Finset.mem_powerset.mp hKD, hRK, ?_⟩
  intro L hLD hRL
  exact hmin L (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hLD, hRL⟩)

/-- Every edge of a cardinal-minimal protected support has a private root in
`R` itself, not merely somewhere in the enlarged, recomputed boundary. -/
theorem private_roots_of_card_minimal {V : Finset α} {r k : ℕ}
    {D R K : Finset (Finset α)} (hk : 2 ≤ k) (hD : D ⊆ edges V r)
    (hKD : K ⊆ D) (hR : R ⊆ beta V r k K)
    (hmin : ∀ L ⊆ D, R ⊆ beta V r k L → K.card ≤ L.card) :
    ∀ E ∈ K, ∃ S ∈ R, S ∈ privateRoots V r k K E := by
  intro E hEK
  have hnot : ¬ R ⊆ beta V r k (K.erase E) := by
    intro hRE
    have hle := hmin (K.erase E) ((Finset.erase_subset _ _).trans hKD) hRE
    have hcard := Finset.card_erase_of_mem hEK
    have hpos := Finset.card_pos.mpr (show K.Nonempty from ⟨E, hEK⟩)
    omega
  obtain ⟨S, hSR, hSlost⟩ := Finset.not_subset.mp hnot
  exact ⟨S, hSR, (lost_iff_private hk (hD (hKD hEK)) hEK (hR hSR)).mp hSlost⟩

/-- **Safe minimal-support reduction with protected roots.** This is stronger
than just obtaining criticality at the final boundary: every retained edge is
private at one of the specified original roots. -/
theorem exists_minimal_protected_support {V : Finset α} {r k : ℕ}
    {D R : Finset (Finset α)} (hk : 2 ≤ k) (hD : D ⊆ edges V r)
    (hR : R ⊆ beta V r k D) :
    ∃ K, K ⊆ D ∧ R ⊆ beta V r k K ∧
      (∀ L ⊆ D, R ⊆ beta V r k L → K.card ≤ L.card) ∧
      ∀ E ∈ K, ∃ S ∈ R, S ∈ privateRoots V r k K E := by
  obtain ⟨K, hKD, hRK, hmin⟩ := exists_card_minimal_support hR
  exact ⟨K, hKD, hRK, hmin, private_roots_of_card_minimal hk hD hKD hRK hmin⟩

/-- Inclusion-minimality while protecting `R` is exactly the existence of a
private witness at a protected root for every edge. -/
theorem minimal_support_iff_private {V : Finset α} {r k : ℕ}
    {D R : Finset (Finset α)} (hk : 2 ≤ k) (hD : D ⊆ edges V r)
    (hR : R ⊆ beta V r k D) :
    (∀ K ⊆ D, R ⊆ beta V r k K → K = D) ↔
      ∀ E ∈ D, ∃ S ∈ R, S ∈ privateRoots V r k D E := by
  constructor
  · intro hmin E hED
    have hnot : ¬ R ⊆ beta V r k (D.erase E) := by
      intro hRE
      have heq := hmin (D.erase E) (Finset.erase_subset _ _) hRE
      exact Finset.notMem_erase E D (heq.symm ▸ hED)
    obtain ⟨S, hSR, hSlost⟩ := Finset.not_subset.mp hnot
    exact ⟨S, hSR, (lost_iff_private hk (hD hED) hED (hR hSR)).mp hSlost⟩
  · intro hprivate K hKD hRK
    apply Finset.Subset.antisymm hKD
    intro E hED
    by_contra hEK
    obtain ⟨S, hSR, hSprivate⟩ := hprivate E hED
    have hSroot := hR hSR
    have hSlost := (lost_iff_private hk (hD hED) hED hSroot).mpr hSprivate
    have hKdel : K ⊆ D.erase E := by
      intro F hFK
      refine Finset.mem_erase.mpr ⟨?_, hKD hFK⟩
      rintro rfl
      exact hEK hFK
    apply hSlost
    exact mem_beta.mpr ⟨blocked_mono hKdel (mem_beta.mp (hRK hSR)).1,
      (mem_beta.mp hSroot).2.mono (Finset.erase_subset _ _)⟩

/-- Full criticality is unrestricted inclusion-minimality for preservation of
the actual boundary. -/
theorem fullyCritical_iff_minimal {V : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hk : 2 ≤ k) (hD : D ⊆ edges V r) :
    FullyCritical V r k D ↔
      ∀ K ⊆ D, beta V r k D ⊆ beta V r k K → K = D := by
  rw [minimal_support_iff_private hk hD (Finset.Subset.refl _)]
  constructor
  · intro h E hE
    obtain ⟨S, hS⟩ := h E hE
    exact ⟨S, privateRoots_subset_beta V r k D E hS, hS⟩
  · intro h E hE
    obtain ⟨S, _, hS⟩ := h E hE
    exact ⟨S, hS⟩

/-- A choice of a minimum-cardinality support preserving every original root.
This is an unrestricted (compression-independent) reduction. -/
noncomputable def criticalCore (V : Finset α) (r k : ℕ) (D : Finset (Finset α)) :
    Finset (Finset α) :=
  Classical.choose (exists_card_minimal_support
    (show beta V r k D ⊆ beta V r k D from Finset.Subset.refl _))

/-- Complete finite-minimization specification of the chosen critical core. -/
theorem criticalCore_spec (V : Finset α) (r k : ℕ) (D : Finset (Finset α)) :
    criticalCore V r k D ⊆ D ∧ beta V r k D ⊆ beta V r k (criticalCore V r k D) ∧
      ∀ L ⊆ D, beta V r k D ⊆ beta V r k L → (criticalCore V r k D).card ≤ L.card :=
  Classical.choose_spec (exists_card_minimal_support
    (show beta V r k D ⊆ beta V r k D from Finset.Subset.refl _))

theorem criticalCore_subset (V : Finset α) (r k : ℕ) (D : Finset (Finset α)) :
    criticalCore V r k D ⊆ D := (criticalCore_spec V r k D).1

theorem beta_subset_criticalCore (V : Finset α) (r k : ℕ) (D : Finset (Finset α)) :
    beta V r k D ⊆ beta V r k (criticalCore V r k D) := (criticalCore_spec V r k D).2.1

/-- The core's private witnesses may all be chosen at original roots. -/
theorem criticalCore_private_original {V : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hk : 2 ≤ k) (hD : D ⊆ edges V r) :
    ∀ E ∈ criticalCore V r k D, ∃ S ∈ beta V r k D,
      S ∈ privateRoots V r k (criticalCore V r k D) E :=
  private_roots_of_card_minimal hk hD (criticalCore_spec V r k D).1
    (criticalCore_spec V r k D).2.1 (criticalCore_spec V r k D).2.2

/-- Every retained core edge is genuinely critical for the recomputed boundary. -/
theorem criticalCore_fullyCritical {V : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hk : 2 ≤ k) (hD : D ⊆ edges V r) :
    FullyCritical V r k (criticalCore V r k D) := by
  intro E hE
  obtain ⟨S, _, hS⟩ := criticalCore_private_original hk hD E hE
  exact ⟨S, hS⟩

/-- A fully critical input is unchanged by minimum-support reduction. -/
theorem criticalCore_eq_self {V : Finset α} {r k : ℕ} {D : Finset (Finset α)}
    (hk : 2 ≤ k) (hD : D ⊆ edges V r) (h : FullyCritical V r k D) :
    criticalCore V r k D = D :=
  (fullyCritical_iff_minimal hk hD).mp h _
    (criticalCore_subset V r k D) (beta_subset_criticalCore V r k D)

/-- **Idempotence** of the unrestricted safe critical reduction. -/
theorem criticalCore_idempotent {V : Finset α} {r k : ℕ} {D : Finset (Finset α)}
    (hk : 2 ≤ k) (hD : D ⊆ edges V r) :
    criticalCore V r k (criticalCore V r k D) = criticalCore V r k D :=
  criticalCore_eq_self hk ((criticalCore_subset V r k D).trans hD)
    (criticalCore_fullyCritical hk hD)

/-- At the reduced support, all blocked faces are actual roots. -/
theorem criticalCore_blocked_eq_beta {V : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hr : 0 < r) (hk : 2 ≤ k) (hD : D ⊆ edges V r) :
    blocked V r k (criticalCore V r k D) = beta V r k (criticalCore V r k D) :=
  (criticalCore_fullyCritical hk hD).blocked_eq_beta hr hk
    ((criticalCore_subset V r k D).trans hD)

/-- **Critical reduction on any finite ground set.** In particular this applies
to every `V` of size `r*k-1`, for `r ≥ 1` and `k ≥ 2`.  It makes no assertion
that the chosen subfamily preserves compression. -/
theorem exists_critical_reduction {V : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hr : 0 < r) (hk : 2 ≤ k) (hD : D ⊆ edges V r) :
    ∃ K, K ⊆ D ∧ beta V r k D ⊆ beta V r k K ∧ FullyCritical V r k K ∧
      blocked V r k K = beta V r k K :=
  ⟨criticalCore V r k D, criticalCore_subset V r k D, beta_subset_criticalCore V r k D,
    criticalCore_fullyCritical hk hD, criticalCore_blocked_eq_beta hr hk hD⟩

/-- The singleton edges give the literal rank-one perfect partition. -/
theorem singleton_partition (V : Finset α) :
    IsPartition (allowed V 1 ∅) V V.card (V.image (fun x => ({x} : Finset α))) := by
  refine ⟨?_, Finset.card_image_of_injective _ Finset.singleton_injective, ?_, ?_⟩
  · intro E hE
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hE
    exact mem_allowed.mpr ⟨Finset.singleton_subset_iff.mpr hx, by simp, by simp⟩
  · intro E hE F hF hEF
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hF
    apply Finset.disjoint_singleton.mpr
    intro hxy
    subst y
    exact hEF rfl
  · ext x
    constructor
    · intro hx
      obtain ⟨F, hF, hxF⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hF
      have hxy : x = y := Finset.mem_singleton.mp hxF
      simpa [hxy] using hy
    · intro hx
      exact Finset.mem_biUnion.mpr ⟨{x}, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        Finset.mem_singleton_self _⟩

/-- At rank one and the requested ground-set size, the actual boundary is
always empty: the empty face is shadowed if there is a missing edge, and
otherwise the singleton partition is allowed. -/
theorem beta_rank_one_eq_empty {V : Finset α} {k : ℕ} {D : Finset (Finset α)}
    (hV : V.card = k - 1) : beta V 1 k D = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨hblock, hfree⟩ := mem_beta.mp hS
  obtain ⟨_, hcard, hno⟩ := mem_blocked.mp hblock
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
  subst S
  have hD0 : D = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro E hE
    exact hfree E hE (Finset.empty_subset _)
  subst D
  apply hno
  exact ⟨V.image (fun x => ({x} : Finset α)), by simpa [hV] using singleton_partition V⟩

/-- In particular there are no actual rank-one gains on `k-1` vertices, even
though the old-blocked unique-extension candidate test can be nonempty. -/
theorem deletionGains_rank_one_eq_empty {V E : Finset α} {k : ℕ}
    {D : Finset (Finset α)} (hV : V.card = k - 1) : deletionGains V 1 k D E = ∅ := by
  rw [← deletion_gain V 1 k D E, beta_rank_one_eq_empty hV, beta_rank_one_eq_empty hV]
  simp

end Erdos1020.BlockerCritical
