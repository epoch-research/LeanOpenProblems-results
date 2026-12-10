import Submission.FiberLocalization
import Submission.GoodPaths24
import Submission.PathCounting2

/-!
# Localization of bad admissible paths

The generic finite-fiber localization lemma is applied to ordered paths, with
center the second vertex.  Maximum degree controls the number of starts, the
center/start fibers, and the reachable suffix endpoints.  Admissibility alone
controls center/start/finish fibers: deleting the fixed first vertex is
injective, and the remaining proper suffix is good.

The principal result is `exists_bad_admissible_local_dense_relation`.  The
stronger intermediate theorem needs only admissibility and an endpoint relation.
No positivity or growth assumption on the good-path threshold is needed here.
-/

namespace Erdos571.Support15

open Finset GoodPaths24 PathPacking24

variable {V : Type*}

/-- The second vertex, used as the localization center. -/
def pathCenter {j : ℕ} (hj : 1 ≤ j) (p : Fin (j + 1) → V) : V :=
  p ⟨1, by omega⟩

@[simp] theorem suffix_one_start {j : ℕ} (hj : 1 ≤ j) (p : Fin (j + 1) → V) :
    seqSuffix p 1 hj 0 = pathCenter hj p := by
  simp [seqSuffix, pathCenter]

@[simp] theorem suffix_one_finish {j : ℕ} (hj : 1 ≤ j) (p : Fin (j + 1) → V) :
    seqSuffix p 1 hj (Fin.last (j - 1)) = p (Fin.last j) := by
  have h : 1 + (j - 1) = j := by omega
  simp [seqSuffix, h, Fin.last]

/-- Once the first vertex is fixed, deleting it is injective. -/
theorem eq_of_start_eq_of_suffix_one_eq {j : ℕ} (hj : 1 ≤ j)
    {p q : Fin (j + 1) → V} (hstart : p 0 = q 0)
    (hsuffix : seqSuffix p 1 hj = seqSuffix q 1 hj) : p = q := by
  funext k
  by_cases hk : k.val = 0
  · have hk0 : k = 0 := Fin.ext hk
    simpa only [hk0] using hstart
  · have h := congrFun hsuffix (⟨k.val - 1, by omega⟩ : Fin (j - 1 + 1))
    have hidx : 1 + (k.val - 1) = k.val := by omega
    simpa [seqSuffix, hidx] using h

section Finite

variable [Fintype V] [decV : DecidableEq V]

/-- Endpoints reached from `v` by a simple path of exactly `n` edges. -/
noncomputable def reachablePathEndpoints (G : SimpleGraph V) (n : ℕ) (v : V) : Finset V :=
  ((pathSequences G n).filter (fun p => p 0 = v)).image (fun p => p (Fin.last n))

@[simp] theorem mem_reachablePathEndpoints {G : SimpleGraph V} {n : ℕ} {v y : V} :
    y ∈ reachablePathEndpoints G n v ↔
      ∃ p : Fin (n + 1) → V, IsPathSeq G p ∧ p 0 = v ∧ p (Fin.last n) = y := by
  classical
  simp only [reachablePathEndpoints, mem_image, mem_filter, mem_pathSequences]
  aesop

open scoped Classical in
/-- At most `D^n` endpoints are reached by length-`n` simple paths from one vertex. -/
theorem reachablePathEndpoints_card_le (G : SimpleGraph V) (D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) (n : ℕ) (v : V) :
    (reachablePathEndpoints G n v).card ≤ D ^ n := by
  classical
  apply card_image_le.trans
  apply PathCounting.family_card_le G D hD n v
  · intro p hp
    exact (mem_filter.mp hp).2
  · intro p hp
    exact (mem_pathSequences.mp (mem_filter.mp hp).1).2

omit [Fintype V] in
/-- The starts of paths whose second vertex is `v` are all neighbors of `v`. -/
theorem center_starts_subset_neighborSet (G : SimpleGraph V) {j : ℕ} (hj : 1 ≤ j)
    (S : Finset (Fin (j + 1) → V)) (hS : ∀ p ∈ S, IsPathSeq G p) (v : V) :
    (↑((S.filter (fun p => pathCenter hj p = v)).image (fun p => p 0)) : Set V) ⊆
      G.neighborSet v := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
  obtain ⟨hpS, hpc⟩ := mem_filter.mp hp
  have ha := ((hS p hpS).2 (⟨0, by omega⟩ : Fin j)).symm
  change G.Adj (pathCenter hj p) (p 0) at ha
  apply (G.mem_neighborSet v (p 0)).mpr
  simpa only [hpc] using ha

open scoped Classical in
/-- The support of the start coordinate in one center fiber is at most `D`. -/
theorem center_starts_card_le (G : SimpleGraph V) (D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) {j : ℕ} (hj : 1 ≤ j)
    (S : Finset (Fin (j + 1) → V)) (hS : ∀ p ∈ S, IsPathSeq G p) (v : V) :
    ((S.filter (fun p => pathCenter hj p = v)).image (fun p => p 0)).card ≤ D := by
  classical
  apply le_trans (b := (G.neighborFinset v).card)
  · apply card_le_card
    intro x hx
    exact (G.mem_neighborFinset v x).mpr ((G.mem_neighborSet v x).mp
      (center_starts_subset_neighborSet G hj S hS v hx))
  · simpa only [G.card_neighborFinset_eq_degree] using hD v

open scoped Classical in
/-- Fixing the start and the center leaves at most `D^(j-1)` full paths. -/
theorem center_start_fiber_card_le (G : SimpleGraph V) (D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) {j : ℕ} (hj : 1 ≤ j)
    (S : Finset (Fin (j + 1) → V)) (hS : ∀ p ∈ S, IsPathSeq G p) (v x : V) :
    ((S.filter (fun p => pathCenter hj p = v)).filter (fun p => p 0 = x)).card ≤
      D ^ (j - 1) := by
  classical
  apply PathCounting.family_fixed_card_le G D hD j x v ⟨1, by omega⟩ (by simp)
  · intro p hp
    exact (mem_filter.mp hp).2
  · intro p hp
    exact (hS p (mem_filter.mp (mem_filter.mp hp).1).1).2
  · intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2

/-- Endpoints in a center fiber are reached by proper suffixes. -/
theorem center_finishes_subset_reachable (G : SimpleGraph V) {j : ℕ} (hj : 1 ≤ j)
    (S : Finset (Fin (j + 1) → V)) (hS : ∀ p ∈ S, IsPathSeq G p) (v : V) :
    (S.filter (fun p => pathCenter hj p = v)).image (fun p => p (Fin.last j)) ⊆
      reachablePathEndpoints G (j - 1) v := by
  classical
  intro y hy
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
  obtain ⟨hpS, hpc⟩ := mem_filter.mp hp
  apply mem_reachablePathEndpoints.mpr
  refine ⟨seqSuffix p 1 hj, ?_, by simpa using hpc, suffix_one_finish hj p⟩
  have hs := segment_isPathSeq (hS p hpS) (Nat.sub_le j 1)
    (⟨1, by omega⟩ : Fin (j - (j - 1) + 1))
  exact hs

open scoped Classical in
/-- Center-fiber endpoints satisfy the same maximum-degree count. -/
theorem center_finishes_card_le (G : SimpleGraph V) (D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) {j : ℕ} (hj : 1 ≤ j)
    (S : Finset (Fin (j + 1) → V)) (hS : ∀ p ∈ S, IsPathSeq G p) (v : V) :
    ((S.filter (fun p => pathCenter hj p = v)).image (fun p => p (Fin.last j))).card ≤
      D ^ (j - 1) :=
  (card_le_card (center_finishes_subset_reachable G hj S hS v)).trans
    (reachablePathEndpoints_card_le G D hD (j - 1) v)

/-- The sharp triple-fiber bound uses no factor `f 1`: the first vertex is fixed,
so a full path is determined by its good suffix. -/
theorem admissible_center_start_finish_fiber_card_le (G : SimpleGraph V) (f : ℕ → ℕ)
    {j : ℕ} (hj : 1 ≤ j) (S : Finset (Fin (j + 1) → V))
    (hS : S ⊆ admissibleSequences G f j) (v x y : V) :
    ((S.filter (fun p => pathCenter hj p = v)).filter
      (fun p => p 0 = x ∧ p (Fin.last j) = y)).card ≤ f (j - 1) := by
  classical
  let T := (S.filter (fun p => pathCenter hj p = v)).filter
    (fun p => p 0 = x ∧ p (Fin.last j) = y)
  have hinj : Set.InjOn (fun p => seqSuffix p 1 hj) (↑T : Set (Fin (j + 1) → V)) := by
    intro p hp q hq hpq
    apply eq_of_start_eq_of_suffix_one_eq hj _ hpq
    exact (mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm
  have hsub : T.image (fun p => seqSuffix p 1 hj) ⊆
      between (goodSequences G f (j - 1)) v y := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨hpc, hpx, hpy⟩ := mem_filter.mp hp
    obtain ⟨hpS, hpv⟩ := mem_filter.mp hpc
    exact mem_between.mpr ⟨suffix_good_of_admissible (hS hpS) (by omega) hj,
      by simpa using hpv, by simpa using hpy⟩
  calc
    T.card = (T.image (fun p => seqSuffix p 1 hj)).card := (card_image_of_injOn hinj).symm
    _ ≤ (between (goodSequences G f (j - 1)) v y).card := card_le_card hsub
    _ ≤ f (j - 1) := good_between_card_le G f (j - 1) v y

open scoped Classical in
/-- A nonempty admissible path family localizes at a second vertex. The selected
starts are actual starts in that fiber; the endpoint set is exactly its endpoint
image, consists of reachable suffix endpoints, and has size at most `D^(j-1)`.
Both density conclusions are division-free. -/
theorem exists_admissible_local_dense_relation (G : SimpleGraph V) (f : ℕ → ℕ)
    (D : ℕ) (hD : ∀ v, G.degree v ≤ D) {j : ℕ} (hj : 1 ≤ j)
    (S : Finset (Fin (j + 1) → V)) (hS : S ⊆ admissibleSequences G f j)
    (hne : S.Nonempty) (R : V → V → Prop)
    (hR : ∀ p ∈ S, R (p 0) (p (Fin.last j))) :
    ∃ v ∈ S.image (pathCenter hj), ∃ X Y : Finset V,
      X.Nonempty ∧ Y.Nonempty ∧
      (X : Set V) ⊆ G.neighborSet v ∧
      X ⊆ (S.filter (fun p => pathCenter hj p = v)).image (fun p => p 0) ∧
      Y = (S.filter (fun p => pathCenter hj p = v)).image (fun p => p (Fin.last j)) ∧
      Y ⊆ reachablePathEndpoints G (j - 1) v ∧
      Y.card ≤ D ^ (j - 1) ∧
      S.card ≤ 2 * Fintype.card V * D ^ (j - 1) * X.card ∧
      ∀ x ∈ X, S.card ≤ 2 * Fintype.card V * D * f (j - 1) *
        (Y.filter (fun y => R x y)).card := by
  classical
  cases Subsingleton.elim decV (Classical.decEq V)
  have hpath : ∀ p ∈ S, IsPathSeq G p := fun p hp => admissible_isPathSeq (hS hp)
  obtain ⟨v, hv, X, hX, hcenter, hlarge, hrel⟩ :=
    exists_local_dense_relation S (pathCenter hj) (fun p => p 0) (fun p => p (Fin.last j))
      R D (D ^ (j - 1)) (f (j - 1)) hne hR
      (center_starts_card_le G D hD hj S hpath)
      (center_start_fiber_card_le G D hD hj S hpath)
      (admissible_center_start_finish_fiber_card_le G f hj S hS)
  let Y := (S.filter (fun p => pathCenter hj p = v)).image (fun p => p (Fin.last j))
  have hXne : X.Nonempty := by
    apply card_pos.mp
    have hpos := card_pos.mpr hne
    by_contra h
    have hzero : X.card = 0 := by omega
    rw [hzero, Nat.mul_zero] at hlarge
    omega
  have hcenters : (S.image (pathCenter hj)).card ≤ Fintype.card V := card_le_univ _
  refine ⟨v, hv, X, Y, hXne, hcenter.image _, ?_, hX, rfl,
    center_finishes_subset_reachable G hj S hpath v,
    center_finishes_card_le G D hD hj S hpath v, ?_, ?_⟩
  · intro x hx
    exact center_starts_subset_neighborSet G hj S hpath v (hX hx)
  · exact hlarge.trans (Nat.mul_le_mul_right X.card
      (Nat.mul_le_mul_right (D ^ (j - 1)) (Nat.mul_le_mul_left 2 hcenters)))
  · intro x hx
    exact (hrel x hx).trans (Nat.mul_le_mul_right (Y.filter (fun y => R x y)).card
      (Nat.mul_le_mul_right (f (j - 1))
        (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hcenters))))

open scoped Classical in
/-- Graph-specific bridge for a finite family of bad admissible paths of length
at least two. No additional fiber bounds or path-counting assumptions remain. -/
theorem exists_bad_admissible_local_dense_relation (G : SimpleGraph V) (f : ℕ → ℕ)
    (D : ℕ) (hD : ∀ v, G.degree v ≤ D) {j : ℕ} (hj : 2 ≤ j)
    (S : Finset (Fin (j + 1) → V))
    (hS : S ⊆ admissibleSequences G f j \ goodSequences G f j)
    (hne : S.Nonempty) (R : V → V → Prop)
    (hR : ∀ p ∈ S, R (p 0) (p (Fin.last j))) :
    ∃ v ∈ S.image (pathCenter (by omega : 1 ≤ j)), ∃ X Y : Finset V,
      X.Nonempty ∧ Y.Nonempty ∧
      (X : Set V) ⊆ G.neighborSet v ∧
      X ⊆ (S.filter (fun p => pathCenter (by omega : 1 ≤ j) p = v)).image (fun p => p 0) ∧
      Y = (S.filter (fun p => pathCenter (by omega : 1 ≤ j) p = v)).image
        (fun p => p (Fin.last j)) ∧
      Y ⊆ reachablePathEndpoints G (j - 1) v ∧
      Y.card ≤ D ^ (j - 1) ∧
      S.card ≤ 2 * Fintype.card V * D ^ (j - 1) * X.card ∧
      ∀ x ∈ X, S.card ≤ 2 * Fintype.card V * D * f (j - 1) *
        (Y.filter (fun y => R x y)).card := by
  classical
  exact exists_admissible_local_dense_relation G f D hD (by omega) S
    (fun p hp => (mem_sdiff.mp (hS hp)).1) hne R hR

end Finite
end Erdos571.Support15
