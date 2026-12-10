import FormalConjecturesUtil

/-!
# Internally disjoint paths from bounded coordinate fibers

The finite packing step in the admissible-path method. The statements below
are purely finite combinatorics; graph adjacency is not needed for them.
-/

namespace Erdos571.PathPacking24

open Finset

/-- A maximal packing yields a small set meeting every member. -/
theorem small_cover {I V : Type*} [DecidableEq I] [DecidableEq V]
    (F : Finset I) (s : I → Finset V) (a p : ℕ)
    (hne : ∀ i ∈ F, (s i).Nonempty)
    (hrank : ∀ i ∈ F, (s i).card ≤ a)
    (hpack : ∀ M : Finset I, M ⊆ F →
      (M : Set I).PairwiseDisjoint s → M.card < p) :
    ∃ U : Finset V, U.card ≤ a * (p - 1) ∧
      ∀ i ∈ F, (s i ∩ U).Nonempty := by
  classical
  let packings : Finset (Finset I) :=
    F.powerset.filter (fun M => (M : Set I).PairwiseDisjoint s)
  have hpacks : packings.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [packings]
  obtain ⟨M, hM, hmax⟩ := packings.exists_max_image Finset.card hpacks
  have hsub : M ⊆ F := mem_powerset.1 (mem_filter.1 hM).1
  have hpair : (M : Set I).PairwiseDisjoint s := (mem_filter.1 hM).2
  refine ⟨M.biUnion s, ?_, ?_⟩
  · calc
      (M.biUnion s).card ≤ M.card * a :=
        card_biUnion_le_card_mul M s a (fun i hi => hrank i (hsub hi))
      _ ≤ (p - 1) * a := Nat.mul_le_mul_right a (by have := hpack M hsub hpair; omega)
      _ = a * (p - 1) := Nat.mul_comm _ _
  · intro i hi
    by_contra hhit
    have hdis : Disjoint (s i) (M.biUnion s) := by
      by_contra hn
      exact hhit (not_disjoint_iff_nonempty_inter.mp hn)
    have hnotmem : i ∉ M := by
      intro him
      obtain ⟨v, hvs⟩ := hne i hi
      exact disjoint_left.1 hdis hvs (mem_biUnion.2 ⟨i, him, hvs⟩)
    have hinsub : insert i M ⊆ F := insert_subset hi hsub
    have hinpair : ((insert i M : Finset I) : Set I).PairwiseDisjoint s := by
      rw [coe_insert]
      apply hpair.insert_of_notMem hnotmem
      intro j hj
      exact hdis.mono_right (subset_biUnion_of_mem s hj)
    have hin : insert i M ∈ packings :=
      mem_filter.2 ⟨mem_powerset.2 hinsub, hinpair⟩
    have hh := hmax (insert i M) hin
    rw [card_insert_of_notMem hnotmem] at hh
    omega

/-- A bounded-rank family with bounded vertex multiplicities contains a large
pairwise-disjoint subfamily. -/
theorem packing_of_fiber_bound {I V : Type*} [DecidableEq I] [DecidableEq V]
    (F : Finset I) (s : I → Finset V) (a p B : ℕ)
    (hne : ∀ i ∈ F, (s i).Nonempty)
    (hrank : ∀ i ∈ F, (s i).card ≤ a)
    (hfiber : ∀ v, (F.filter (fun i => v ∈ s i)).card ≤ B)
    (hlarge : a * (p - 1) * B < F.card) :
    ∃ M : Finset I, M ⊆ F ∧ (M : Set I).PairwiseDisjoint s ∧ p ≤ M.card := by
  classical
  by_contra h
  push Not at h
  have hpack : ∀ M : Finset I, M ⊆ F →
      (M : Set I).PairwiseDisjoint s → M.card < p := by
    intro M hM hp
    exact h M hM hp
  obtain ⟨U, hU, hhit⟩ := small_cover F s a p hne hrank hpack
  have hcover : F ⊆ U.biUnion (fun v => F.filter (fun i => v ∈ s i)) := by
    intro i hi
    obtain ⟨v, hv⟩ := hhit i hi
    exact mem_biUnion.2 ⟨v, (mem_inter.1 hv).2,
      mem_filter.2 ⟨hi, (mem_inter.1 hv).1⟩⟩
  have hc : F.card ≤ a * (p - 1) * B := calc
    F.card ≤ (U.biUnion (fun v => F.filter (fun i => v ∈ s i))).card := card_le_card hcover
    _ ≤ U.card * B := card_biUnion_le_card_mul U _ B (fun v _ => hfiber v)
    _ ≤ a * (p - 1) * B := Nat.mul_le_mul_right B hU
  omega

/-- The internal coordinates of a vertex sequence of edge-length `n`. -/
def internalIndices (n : ℕ) : Finset (Fin (n + 1)) :=
  univ.filter (fun i => 0 < i.val ∧ i.val < n)

@[simp] theorem mem_internalIndices {n : ℕ} {i : Fin (n + 1)} :
    i ∈ internalIndices n ↔ 0 < i.val ∧ i.val < n := by
  simp [internalIndices]

/-- Internal vertices, without multiplicity. -/
def interior {V : Type*} [DecidableEq V] {n : ℕ} (p : Fin (n + 1) → V) : Finset V :=
  (internalIndices n).image p

@[simp] theorem mem_interior {V : Type*} [DecidableEq V] {n : ℕ}
    {p : Fin (n + 1) → V} {v : V} :
    v ∈ interior p ↔ ∃ i : Fin (n + 1), 0 < i.val ∧ i.val < n ∧ p i = v := by
  simp only [interior, mem_image, mem_internalIndices]
  aesop

theorem card_internalIndices (n : ℕ) : (internalIndices n).card = n - 1 := by
  classical
  have h : internalIndices n = (Finset.Ioo (0 : Fin (n + 1)) (Fin.last n)) := by
    ext i
    simp only [mem_internalIndices, Finset.mem_Ioo, Fin.lt_def, Fin.val_zero, Fin.val_last]
  rw [h]
  simp

theorem interior_card_le {V : Type*} [DecidableEq V] {n : ℕ}
    (p : Fin (n + 1) → V) : (interior p).card ≤ n - 1 := by
  exact (card_image_le).trans_eq (card_internalIndices n)

theorem interior_nonempty {V : Type*} [DecidableEq V] {n : ℕ}
    (hn : 2 ≤ n) (p : Fin (n + 1) → V) : (interior p).Nonempty := by
  refine ⟨p ⟨1, by omega⟩, mem_interior.2 ?_⟩
  exact ⟨⟨1, by omega⟩, by simp, by change 1 < n; omega, rfl⟩

/-- A coordinate multiplicity bound gives a vertex multiplicity bound. -/
theorem interior_fiber_card_le {V : Type*} [DecidableEq V] {n B : ℕ}
    (F : Finset (Fin (n + 1) → V))
    (hcoord : ∀ i ∈ internalIndices n, ∀ v,
      (F.filter (fun p => p i = v)).card ≤ B) (v : V) :
    (F.filter (fun p => v ∈ interior p)).card ≤ (n - 1) * B := by
  classical
  have hcover : F.filter (fun p => v ∈ interior p) ⊆
      (internalIndices n).biUnion (fun i => F.filter (fun p => p i = v)) := by
    intro p hp
    obtain ⟨i, hi0, hin, hiv⟩ := mem_interior.1 (mem_filter.1 hp).2
    exact mem_biUnion.2 ⟨i, mem_internalIndices.2 ⟨hi0, hin⟩,
      mem_filter.2 ⟨(mem_filter.1 hp).1, hiv⟩⟩
  calc
    _ ≤ ((internalIndices n).biUnion (fun i => F.filter (fun p => p i = v))).card :=
      card_le_card hcover
    _ ≤ (internalIndices n).card * B :=
      card_biUnion_le_card_mul _ _ _ (fun i hi => hcoord i hi v)
    _ = (n - 1) * B := by rw [card_internalIndices]

/-- The core packing lemma used for bad admissible paths. A family with more
than `(p-1)(n-1)^2 B` members contains `p` internally disjoint members whenever
all fixed-position fibers have size at most `B`. -/
theorem many_internally_disjoint {V : Type*} [DecidableEq V] {n p B : ℕ}
    (hn : 2 ≤ n) (F : Finset (Fin (n + 1) → V))
    (hcoord : ∀ i ∈ internalIndices n, ∀ v,
      (F.filter (fun q => q i = v)).card ≤ B)
    (hlarge : (n - 1) * (p - 1) * ((n - 1) * B) < F.card) :
    ∃ M : Finset (Fin (n + 1) → V), M ⊆ F ∧
      (M : Set (Fin (n + 1) → V)).PairwiseDisjoint interior ∧ p ≤ M.card := by
  classical
  apply packing_of_fiber_bound F interior (n - 1) p ((n - 1) * B)
  · exact fun q _ => interior_nonempty hn q
  · exact fun q _ => interior_card_le q
  · exact interior_fiber_card_le F hcoord
  · exact hlarge

/-- Prefix through position `i`. -/
def seqPrefix {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) (i : ℕ) (hi : i ≤ n) :
    Fin (i + 1) → V := fun k => p ⟨k.val, by omega⟩

/-- Suffix starting at position `i`. -/
def seqSuffix {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) (i : ℕ) (hi : i ≤ n) :
    Fin (n - i + 1) → V := fun k => p ⟨i + k.val, by omega⟩

/-- A sequence is determined by its overlapping prefix and suffix. -/
theorem split_injective {V : Type*} {n i : ℕ} (hi : i ≤ n) :
    Function.Injective (fun p : Fin (n + 1) → V => (seqPrefix p i hi, seqSuffix p i hi)) := by
  intro p q hpq
  funext k
  by_cases hk : k.val ≤ i
  · have h := congrFun (congrArg Prod.fst hpq) ⟨k.val, by omega⟩
    simpa [seqPrefix] using h
  · have h := congrFun (congrArg Prod.snd hpq) ⟨k.val - i, by omega⟩
    have hid : i + (k.val - i) = k.val := by omega
    simpa [seqSuffix, hid] using h

/-- Split a finite path family at a prescribed position. The number of full
sequences is at most the product of the prefix and suffix counts. -/
theorem card_le_prefix_mul_suffix {V : Type*} [DecidableEq V] {n i : ℕ}
    (hi : i ≤ n) (F : Finset (Fin (n + 1) → V)) :
    F.card ≤ (F.image (fun p => seqPrefix p i hi)).card *
      (F.image (fun p => seqSuffix p i hi)).card := by
  classical
  have hcover : F.image (fun p => (seqPrefix p i hi, seqSuffix p i hi)) ⊆
      (F.image (fun p => seqPrefix p i hi)) ×ˢ (F.image (fun p => seqSuffix p i hi)) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    exact mem_product.2 ⟨mem_image.2 ⟨p, hp, rfl⟩, mem_image.2 ⟨p, hp, rfl⟩⟩
  calc
    F.card = (F.image (fun p => (seqPrefix p i hi, seqSuffix p i hi))).card :=
      (card_image_of_injective F (split_injective hi)).symm
    _ ≤ ((F.image (fun p => seqPrefix p i hi)) ×ˢ
        (F.image (fun p => seqSuffix p i hi))).card := card_le_card hcover
    _ = _ := card_product _ _

/-- The packing lemma with prefix and suffix bounds, in the exact form needed
for recursively admissible paths. -/
theorem many_internally_disjoint_of_split_bounds
    {V : Type*} [DecidableEq V] {n p B : ℕ}
    (hn : 2 ≤ n) (F : Finset (Fin (n + 1) → V))
    (f : ℕ → ℕ)
    (hleft : ∀ i : Fin (n + 1), i ∈ internalIndices n → ∀ v,
      ((F.filter (fun q => q i = v)).image (fun q => seqPrefix q i.val (by omega))).card ≤ f i.val)
    (hright : ∀ i : Fin (n + 1), i ∈ internalIndices n → ∀ v,
      ((F.filter (fun q => q i = v)).image (fun q => seqSuffix q i.val (by omega))).card ≤
        f (n - i.val))
    (hprod : ∀ i : Fin (n + 1), i ∈ internalIndices n → f i.val * f (n - i.val) ≤ B)
    (hlarge : (n - 1) * (p - 1) * ((n - 1) * B) < F.card) :
    ∃ M : Finset (Fin (n + 1) → V), M ⊆ F ∧
      (M : Set (Fin (n + 1) → V)).PairwiseDisjoint interior ∧ p ≤ M.card := by
  classical
  apply many_internally_disjoint hn F ?_ hlarge
  intro i hi v
  exact (card_le_prefix_mul_suffix (by omega) (F.filter (fun q => q i = v))).trans
    ((Nat.mul_le_mul (hleft i hi v) (hright i hi v)).trans (hprod i hi))

end Erdos571.PathPacking24
