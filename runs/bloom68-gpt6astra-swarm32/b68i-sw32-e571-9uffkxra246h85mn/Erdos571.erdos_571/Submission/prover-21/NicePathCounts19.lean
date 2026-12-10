import Submission.GoodPaths24

/-!
# Local multiplicities for short-good anchored paths

A full path has length `ell + 2`, fixed anchors at positions `0` and `ell + 2`,
and good segments of every length at most `ell`. No goodness of its length
`ell + 1` segments, and in particular no full-path admissibility, is assumed.

The branch path is the segment from position `1` to position `ell + 1`.
Its interior is exactly the set of vertices at full positions `2, ..., ell`.
We bound coordinate fibers by `f i * f (ell + 2 - i)`, interior incidences
by the sum of these bounds, and ordered branch-endpoint fibers by `f ell`.
-/

namespace Erdos571.NicePathCounts19

open Finset
open GoodPaths24 PathPacking24

variable {V : Type*}

/-- Delete the two anchors of a full vertex sequence. -/
def branchSequence {ell : ℕ} (p : Fin (ell + 3) → V) : Fin (ell + 1) → V :=
  GoodPaths24.segment p (by omega) ⟨1, by omega⟩

@[simp] theorem branchSequence_apply {ell : ℕ} (p : Fin (ell + 3) → V)
    (i : Fin (ell + 1)) : branchSequence p i = p ⟨1 + i.val, by omega⟩ := rfl

@[simp] theorem branchSequence_zero {ell : ℕ} (p : Fin (ell + 3) → V) :
    branchSequence p 0 = p ⟨1, by omega⟩ := rfl

@[simp] theorem branchSequence_last {ell : ℕ} (p : Fin (ell + 3) → V) :
    branchSequence p (Fin.last ell) = p ⟨ell + 1, by omega⟩ := by
  simp [branchSequence, GoodPaths24.segment, Nat.add_comm]

/-- The ordered endpoints of the branch path. -/
def branchKey {ell : ℕ} (p : Fin (ell + 3) → V) : V × V :=
  (p ⟨1, by omega⟩, p ⟨ell + 1, by omega⟩)

/-- Full-sequence positions internal to the branch path, not to the full path. -/
def branchInteriorIndices (ell : ℕ) : Finset (Fin (ell + 3)) :=
  univ.filter (fun i => 2 ≤ i.val ∧ i.val ≤ ell)

@[simp] theorem mem_branchInteriorIndices {ell : ℕ} {i : Fin (ell + 3)} :
    i ∈ branchInteriorIndices ell ↔ 2 ≤ i.val ∧ i.val ≤ ell := by
  simp [branchInteriorIndices]

theorem image_val_branchInteriorIndices (ell : ℕ) :
    (branchInteriorIndices ell).image Fin.val = Icc 2 ell := by
  ext i
  simp only [mem_image, mem_branchInteriorIndices, mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hi
    exact ⟨⟨i, by omega⟩, hi, rfl⟩

@[simp] theorem card_branchInteriorIndices (ell : ℕ) :
    (branchInteriorIndices ell).card = ell - 1 := by
  have h := card_image_of_injective (branchInteriorIndices ell) Fin.val_injective
  rw [image_val_branchInteriorIndices, Nat.card_Icc] at h
  omega

/-- Vertices internal to the branch path, with repetitions removed. -/
def branchInterior [DecidableEq V] {ell : ℕ} (p : Fin (ell + 3) → V) : Finset V :=
  (branchInteriorIndices ell).image p

@[simp] theorem mem_branchInterior [DecidableEq V] {ell : ℕ}
    {p : Fin (ell + 3) → V} {z : V} :
    z ∈ branchInterior p ↔ ∃ i : Fin (ell + 3), 2 ≤ i.val ∧ i.val ≤ ell ∧ p i = z := by
  simp only [branchInterior, mem_image, mem_branchInteriorIndices]
  aesop

theorem branchInterior_card_le [DecidableEq V] {ell : ℕ}
    (p : Fin (ell + 3) → V) : (branchInterior p).card ≤ ell - 1 := by
  exact card_image_le.trans_eq (card_branchInteriorIndices ell)

/-- Compatibility with the canonical path-packing support. -/
theorem branchInterior_eq_interior_branchSequence [DecidableEq V] {ell : ℕ}
    (p : Fin (ell + 3) → V) : branchInterior p = interior (branchSequence p) := by
  ext z
  simp only [mem_branchInterior, PathPacking24.mem_interior]
  constructor
  · rintro ⟨i, hi2, hiell, hiz⟩
    refine ⟨⟨i.val - 1, by omega⟩, by simp; omega, by simp; omega, ?_⟩
    have hi : 1 + (i.val - 1) = i.val := by omega
    simpa [branchSequence_apply, hi] using hiz
  · rintro ⟨i, hi0, hiell, hiz⟩
    exact ⟨⟨1 + i.val, by omega⟩, by simp; omega, by simp; omega, hiz⟩

/-- Fixed anchors and the branch sequence determine the full sequence. -/
theorem eq_of_branchSequence_eq {ell : ℕ} {p q : Fin (ell + 3) → V}
    (hfirst : p 0 = q 0) (hlast : p (Fin.last (ell + 2)) = q (Fin.last (ell + 2)))
    (hbranch : branchSequence p = branchSequence q) : p = q := by
  funext i
  by_cases hi0 : i.val = 0
  · have hi : i = 0 := Fin.ext hi0
    simpa [hi] using hfirst
  · by_cases hilast : i.val = ell + 2
    · have hi : i = Fin.last (ell + 2) := Fin.ext hilast
      simpa [hi] using hlast
    · have h := congrFun hbranch ⟨i.val - 1, by omega⟩
      have hi : 1 + (i.val - 1) = i.val := by omega
      simpa [branchSequence_apply, hi] using h

/-- A nonuniform union bound for incidences in an indexed finite support. -/
theorem incidence_card_le_sum {A I : Type*} [DecidableEq V]
    (P : Finset A) (S : Finset I) (p : A → I → V) (b : I → ℕ)
    (hcoord : ∀ i ∈ S, ∀ z, (P.filter (fun a => p a i = z)).card ≤ b i) (z : V) :
    (P.filter (fun a => z ∈ S.image (p a))).card ≤ ∑ i ∈ S, b i := by
  classical
  have hcover : P.filter (fun a => z ∈ S.image (p a)) ⊆
      S.biUnion (fun i => P.filter (fun a => p a i = z)) := by
    intro a ha
    obtain ⟨i, hi, hiz⟩ := mem_image.1 (mem_filter.1 ha).2
    exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨(mem_filter.1 ha).1, hiz⟩⟩
  exact (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum (fun i hi => hcoord i hi z)))

section Finite

variable [Fintype V] [DecidableEq V]

/-- Generalized coordinate bound: only the two pieces at this cut must be good.
The full sequences need not be admissible, good, or even simple. -/
theorem coordinate_fiber_card_le_of_good_splits (G : SimpleGraph V) (f : ℕ → ℕ)
    {n : ℕ} (P : Finset (Fin (n + 1) → V)) (x y : V) (i : Fin (n + 1))
    (hends : ∀ p ∈ P, p 0 = x ∧ p (Fin.last n) = y)
    (hleft : ∀ p ∈ P, seqPrefix p i.val (by omega) ∈ goodSequences G f i.val)
    (hright : ∀ p ∈ P, seqSuffix p i.val (by omega) ∈ goodSequences G f (n - i.val))
    (z : V) :
    (P.filter (fun p => p i = z)).card ≤ f i.val * f (n - i.val) := by
  classical
  have hL : ((P.filter (fun p => p i = z)).image
      (fun p => seqPrefix p i.val (by omega))).card ≤ f i.val := by
    apply le_trans (card_le_card (t := between (goodSequences G f i.val) x z) ?_)
      (good_between_card_le G f i.val x z)
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨hp, hpz⟩ := mem_filter.1 hp
    refine mem_between.2 ⟨hleft p hp, ?_, ?_⟩
    · simpa [seqPrefix] using (hends p hp).1
    · simpa [seqPrefix] using hpz
  have hR : ((P.filter (fun p => p i = z)).image
      (fun p => seqSuffix p i.val (by omega))).card ≤ f (n - i.val) := by
    apply le_trans (card_le_card (t := between (goodSequences G f (n - i.val)) z y) ?_)
      (good_between_card_le G f (n - i.val) z y)
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨hp, hpz⟩ := mem_filter.1 hp
    refine mem_between.2 ⟨hright p hp, ?_, ?_⟩
    · simpa [seqSuffix] using hpz
    · have hi : i.val + (n - i.val) = n := by omega
      simpa [seqSuffix, hi, Fin.last] using (hends p hp).2
  exact (card_le_prefix_mul_suffix (by omega) _).trans (Nat.mul_le_mul hL hR)

/-- The exact short-good anchored-path hypothesis used in final extraction.
The segment condition includes length zero. It does NOT require length
`ell + 1` segments to be good. -/
structure Nice (G : SimpleGraph V) (f : ℕ → ℕ) (ell : ℕ) (x y : V)
    (p : Fin (ell + 3) → V) : Prop where
  isPathSeq : IsPathSeq G p
  first_eq : p 0 = x
  last_eq : p (Fin.last (ell + 2)) = y
  good_segments : ∀ k (hk : k ≤ ell), ∀ i : Fin (ell + 2 - k + 1),
    GoodPaths24.segment p (by omega) i ∈ goodSequences G f k

theorem Nice.prefix_good {G : SimpleGraph V} {f : ℕ → ℕ} {ell : ℕ}
    {x y : V} {p : Fin (ell + 3) → V} (hp : Nice G f ell x y p)
    (i : Fin (ell + 3)) (hi : i.val ≤ ell) :
    seqPrefix p i.val (by omega) ∈ goodSequences G f i.val := by
  convert hp.good_segments i.val hi (⟨0, by omega⟩ : Fin (ell + 2 - i.val + 1)) using 1
  funext j
  simp [seqPrefix, GoodPaths24.segment]

theorem Nice.suffix_good {G : SimpleGraph V} {f : ℕ → ℕ} {ell : ℕ}
    {x y : V} {p : Fin (ell + 3) → V} (hp : Nice G f ell x y p)
    (i : Fin (ell + 3)) (hi : 2 ≤ i.val) :
    seqSuffix p i.val (by omega) ∈ goodSequences G f (ell + 2 - i.val) := by
  convert hp.good_segments (ell + 2 - i.val) (by omega)
    (⟨i.val, by omega⟩ : Fin (ell + 2 - (ell + 2 - i.val) + 1)) using 1
  rfl

theorem Nice.branch_good {G : SimpleGraph V} {f : ℕ → ℕ} {ell : ℕ}
    {x y : V} {p : Fin (ell + 3) → V} (hp : Nice G f ell x y p) :
    branchSequence p ∈ goodSequences G f ell :=
  hp.good_segments ell le_rfl ⟨1, by omega⟩

/-- At a branch-interior position both anchor-to-position pieces have length
at most `ell`, so their good-path thresholds bound this coordinate fiber. -/
theorem coordinate_fiber_card_le (G : SimpleGraph V) (f : ℕ → ℕ)
    {ell : ℕ} (P : Finset (Fin (ell + 3) → V)) (x y : V)
    (hP : ∀ p ∈ P, Nice G f ell x y p)
    (i : Fin (ell + 3)) (hi2 : 2 ≤ i.val) (hiell : i.val ≤ ell) (z : V) :
    (P.filter (fun p => p i = z)).card ≤ f i.val * f (ell + 2 - i.val) := by
  apply coordinate_fiber_card_le_of_good_splits G f P x y i
  · exact fun p hp => ⟨(hP p hp).first_eq, (hP p hp).last_eq⟩
  · exact fun p hp => (hP p hp).prefix_good i hiell
  · exact fun p hp => (hP p hp).suffix_good i hi2

/-- Summing the coordinate bounds controls all paths whose branch-path interior
contains a prescribed vertex. A path meeting the vertex several times would
still be counted only once, so the union bound itself needs no simplicity. -/
theorem branch_interior_fiber_card_le (G : SimpleGraph V) (f : ℕ → ℕ)
    {ell : ℕ} (P : Finset (Fin (ell + 3) → V)) (x y : V)
    (hP : ∀ p ∈ P, Nice G f ell x y p) (z : V) :
    (P.filter (fun p => z ∈ branchInterior p)).card ≤
      ∑ i ∈ Icc 2 ell, f i * f (ell + 2 - i) := by
  classical
  calc
    _ ≤ ∑ i ∈ branchInteriorIndices ell, f i.val * f (ell + 2 - i.val) := by
      apply incidence_card_le_sum P (branchInteriorIndices ell) (fun p i => p i)
      intro i hi z
      obtain ⟨hi2, hiell⟩ := mem_branchInteriorIndices.1 hi
      exact coordinate_fiber_card_le G f P x y hP i hi2 hiell z
    _ = ∑ i ∈ Icc 2 ell, f i * f (ell + 2 - i) := by
      rw [← image_val_branchInteriorIndices ell]
      exact (sum_image (f := fun i : ℕ => f i * f (ell + 2 - i))
        Fin.val_injective.injOn).symm

/-- Uniform product bounds give an incidence bound with the exact number
`ell - 1` of branch-interior positions. -/
theorem branch_interior_fiber_card_le_of_product_bound (G : SimpleGraph V) (f : ℕ → ℕ)
    {ell : ℕ} (P : Finset (Fin (ell + 3) → V)) (x y : V)
    (hP : ∀ p ∈ P, Nice G f ell x y p) (B : ℕ)
    (hB : ∀ i ∈ Icc 2 ell, f i * f (ell + 2 - i) ≤ B) (z : V) :
    (P.filter (fun p => z ∈ branchInterior p)).card ≤ (ell - 1) * B := by
  apply (branch_interior_fiber_card_le G f P x y hP z).trans
  calc
    _ ≤ ∑ _i ∈ Icc 2 ell, B := sum_le_sum hB
    _ = (ell - 1) * B := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
      congr 1

/-- Bounding all relevant short-path thresholds by `M` bounds the incidence
of any vertex by `(ell - 1) * M^2`, slightly sharper than `ell * M^2`. -/
theorem branch_interior_fiber_card_le_uniform (G : SimpleGraph V) (f : ℕ → ℕ)
    {ell : ℕ} (P : Finset (Fin (ell + 3) → V)) (x y : V)
    (hP : ∀ p ∈ P, Nice G f ell x y p) (M : ℕ)
    (hM : ∀ i ∈ Icc 2 ell, f i ≤ M) (z : V) :
    (P.filter (fun p => z ∈ branchInterior p)).card ≤ (ell - 1) * M ^ 2 := by
  apply branch_interior_fiber_card_le_of_product_bound G f P x y hP (M ^ 2) ?_ z
  intro i hi
  have hi' : ell + 2 - i ∈ Icc 2 ell := by
    simp only [mem_Icc] at hi ⊢
    omega
  simpa only [pow_two] using Nat.mul_le_mul (hM i hi) (hM (ell + 2 - i) hi')

/-- A canonical uniform constant, with no monotonicity assumption on `f`. -/
theorem branch_interior_fiber_card_le_max (G : SimpleGraph V) (f : ℕ → ℕ)
    {ell : ℕ} (P : Finset (Fin (ell + 3) → V)) (x y : V)
    (hP : ∀ p ∈ P, Nice G f ell x y p) (z : V) :
    (P.filter (fun p => z ∈ branchInterior p)).card ≤
      (ell - 1) * ((Icc 2 ell).sup f) ^ 2 :=
  branch_interior_fiber_card_le_uniform G f P x y hP _ (fun _ hi => le_sup hi) z

/-- General ordered-key bound: only fixed anchors and a good branch segment
are needed. No goodness of the two longer segments is involved. -/
theorem branch_key_fiber_card_le_of_good_branch (G : SimpleGraph V) (f : ℕ → ℕ)
    {ell : ℕ} (P : Finset (Fin (ell + 3) → V)) (x y : V)
    (hends : ∀ p ∈ P, p 0 = x ∧ p (Fin.last (ell + 2)) = y)
    (hgood : ∀ p ∈ P, branchSequence p ∈ goodSequences G f ell) (ab : V × V) :
    (P.filter (fun p => branchKey p = ab)).card ≤ f ell := by
  classical
  apply le_trans (card_le_card_of_injOn branchSequence
    (s := P.filter (fun p => branchKey p = ab))
    (t := between (goodSequences G f ell) ab.1 ab.2) ?_ ?_)
    (good_between_card_le G f ell ab.1 ab.2)
  · intro p hp
    obtain ⟨hp, hpkey⟩ := mem_filter.1 hp
    refine mem_between.2 ⟨hgood p hp, ?_, ?_⟩
    · simpa [branchKey] using congrArg Prod.fst hpkey
    · simpa [branchKey, Nat.add_comm] using congrArg Prod.snd hpkey
  · intro p hp q hq hpq
    have hpP : p ∈ P := (mem_filter.1 hp).1
    have hqP : q ∈ P := (mem_filter.1 hq).1
    exact eq_of_branchSequence_eq
      ((hends p hpP).1.trans (hends q hqP).1.symm)
      ((hends p hpP).2.trans (hends q hqP).2.symm) hpq

/-- The multiplicity of an ordered pair of branch endpoints is at most `f ell`. -/
theorem branch_key_fiber_card_le (G : SimpleGraph V) (f : ℕ → ℕ)
    {ell : ℕ} (P : Finset (Fin (ell + 3) → V)) (x y : V)
    (hP : ∀ p ∈ P, Nice G f ell x y p) (ab : V × V) :
    (P.filter (fun p => branchKey p = ab)).card ≤ f ell :=
  branch_key_fiber_card_le_of_good_branch G f P x y
    (fun p hp => ⟨(hP p hp).first_eq, (hP p hp).last_eq⟩)
    (fun p hp => (hP p hp).branch_good) ab

/-- The same ordered-key bound stated directly at full positions `1` and
`ell + 1`. The two outside anchors remain fixed throughout the family. -/
theorem branch_endpoints_fiber_card_le (G : SimpleGraph V) (f : ℕ → ℕ)
    {ell : ℕ} (P : Finset (Fin (ell + 3) → V)) (x y : V)
    (hP : ∀ p ∈ P, Nice G f ell x y p) (a b : V) :
    (P.filter (fun p => p ⟨1, by omega⟩ = a ∧ p ⟨ell + 1, by omega⟩ = b)).card ≤
      f ell := by
  simpa only [branchKey, Prod.mk.injEq] using branch_key_fiber_card_le G f P x y hP (a, b)

end Finite

end Erdos571.NicePathCounts19
