import Mathlib

/-!
# Finite chunks between break levels

For a fixed pivot, label each level by the number of preceding breaks plus the integer
quotient of its preceding point count by `k`.  `exists_partition` partitions precisely
the nonbreak points by these labels.  Its occupied level spans are disjoint at a fixed
pivot, even when there are unoccupied levels between successive points of a chunk.
-/

namespace Erdos104.RunChunks

open Finset

variable {X P : Type*} [DecidableEq P]

/-- All points at `p` strictly below `j`, including points on break levels. -/
def earlier (U : Finset X) (pivot : X → P) (level : X → ℕ) (p : P) (j : ℕ) : Finset X :=
  U.filter fun x => pivot x = p ∧ level x < j

/-- The monotone label on the levels of one pivot. -/
def tag (U : Finset X) (pivot : X → P) (level : X → ℕ) (C : P → Finset ℕ)
    (k : ℕ) (p : P) (j : ℕ) : ℕ :=
  ((C p).filter (· < j)).card + (earlier U pivot level p j).card / k

/-- Full key of a point; only keys of nonbreak points are used. -/
def key (U : Finset X) (pivot : X → P) (level : X → ℕ) (C : P → Finset ℕ)
    (k : ℕ) (x : X) : P × ℕ :=
  (pivot x, tag U pivot level C k (pivot x) (level x))

private theorem earlier_mono (U : Finset X) (pivot : X → P) (level : X → ℕ) (p : P)
    {i j : ℕ} (h : i ≤ j) : earlier U pivot level p i ⊆ earlier U pivot level p j :=
  monotone_filter_right U fun _ _ hx => ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

private theorem cuts_mono (B : Finset ℕ) {i j : ℕ} (h : i ≤ j) :
    B.filter (· < i) ⊆ B.filter (· < j) :=
  monotone_filter_right B fun _ _ hb => lt_of_lt_of_le hb h

theorem tag_mono (U : Finset X) (pivot : X → P) (level : X → ℕ) (C : P → Finset ℕ)
    (k : ℕ) (p : P) : Monotone (tag U pivot level C k p) :=
  fun _ _ h => Nat.add_le_add (card_le_card (cuts_mono (C p) h))
    (Nat.div_le_div_right (card_le_card (earlier_mono U pivot level p h)))

/-- Neither nondecreasing summand can change between equally labelled endpoints. -/
private theorem equal_parts {U : Finset X} {pivot : X → P} {level : X → ℕ} {C : P → Finset ℕ}
    {k : ℕ} {p : P} {i j : ℕ} (hij : i ≤ j)
    (he : tag U pivot level C k p i = tag U pivot level C k p j) :
    (C p).filter (· < i) = (C p).filter (· < j) ∧
      (earlier U pivot level p i).card / k = (earlier U pivot level p j).card / k := by
  have hs := cuts_mono (C p) hij
  have hb := card_le_card hs
  have hq := Nat.div_le_div_right (c := k) (card_le_card (earlier_mono U pivot level p hij))
  unfold tag at he
  exact ⟨eq_of_subset_of_card_le hs (by omega), by omega⟩

private theorem free_span {B : Finset ℕ} {i j : ℕ} (hj : j ∉ B)
    (he : B.filter (· < i) = B.filter (· < j)) : Disjoint (Icc i j) B := by
  apply disjoint_left.mpr
  intro b hbij hb
  obtain ⟨hib, hbj⟩ := mem_Icc.mp hbij
  have hlt : b < j := lt_of_le_of_ne hbj (fun e => hj (e ▸ hb))
  have hmem : b ∈ B.filter (· < j) := mem_filter.mpr ⟨hb, hlt⟩
  rw [← he] at hmem
  exact (not_lt_of_ge hib) (mem_filter.mp hmem).2

/-- Below the last level the span contributes less than `k`; the last level is charged
in full.  This is why a cap on break-level occupancies is not needed. -/
private theorem span_size [DecidableEq X] (U : Finset X) (pivot : X → P) (level : X → ℕ)
    (p : P) {i j k A : ℕ} (hij : i ≤ j) (hk : 0 < k)
    (hq : (earlier U pivot level p i).card / k = (earlier U pivot level p j).card / k)
    (hcap : (U.filter fun x => pivot x = p ∧ level x = j).card ≤ A * k) :
    (U.filter fun x => pivot x = p ∧ level x ∈ Icc i j).card ≤ (A + 1) * k := by
  let L := earlier U pivot level p i
  let H := earlier U pivot level p j
  let E := U.filter fun x => pivot x = p ∧ level x = j
  have hsub : (U.filter fun x => pivot x = p ∧ level x ∈ Icc i j) ⊆ (H \ L) ∪ E := by
    intro x hx
    obtain ⟨hxU, hp, hlev⟩ := mem_filter.mp hx
    obtain ⟨hix, hxj⟩ := mem_Icc.mp hlev
    by_cases he : level x = j
    · exact mem_union_right _ (mem_filter.mpr ⟨hxU, hp, he⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxU, hp, lt_of_le_of_ne hxj he⟩,
        fun hxL => (not_lt_of_ge hix) (mem_filter.mp hxL).2.2⟩)
  have hu := Nat.lt_div_mul_add (a := H.card) hk
  change L.card / k = H.card / k at hq
  rw [← hq] at hu
  have hl := Nat.div_mul_le_self L.card k
  have hs := (card_le_card hsub).trans (card_union_le (H \ L) E)
  rw [card_sdiff_of_subset (show L ⊆ H from earlier_mono U pivot level p hij)] at hs
  change E.card ≤ A * k at hcap
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The data and guarantees of an occupied-key partition.  `lo` and `hi` are relevant
only on `G`; both endpoints there are actual point levels. -/
structure IsPartition (U : Finset X) (S : Finset P) (pivot : X → P) (level : X → ℕ)
    (C : P → Finset ℕ) (m k A : ℕ) (G : Finset (P × ℕ)) (chunk : P × ℕ → Finset X)
    (lo hi : P × ℕ → ℕ) : Prop where
  mem_groups : ∀ g, g ∈ G ↔ (chunk g).Nonempty
  mem_chunk : ∀ g x, x ∈ chunk g ↔ x ∈ U ∧ level x ∉ C (pivot x) ∧ key U pivot level C k x = g
  pivot_mem : ∀ g ∈ G, g.1 ∈ S
  endpoints : ∀ g ∈ G, lo g ∈ (chunk g).image level ∧ hi g ∈ (chunk g).image level
  hi_lt : ∀ g ∈ G, hi g < m
  chunk_levels : ∀ g x, x ∈ chunk g → level x ∈ Icc (lo g) (hi g)
  break_free : ∀ g ∈ G, Disjoint (Icc (lo g) (hi g)) (C g.1)
  tag_on_span : ∀ g ∈ G, ∀ j ∈ Icc (lo g) (hi g), tag U pivot level C k g.1 j = g.2
  chunk_size : ∀ g ∈ G, (chunk g).card ≤ (A + 1) * k
  group_count : G.card * k ≤ k * (S.card + ∑ p ∈ S, (C p).card) + U.card

section Consequences

variable {U : Finset X} {S : Finset P} {pivot : X → P} {level : X → ℕ} {C : P → Finset ℕ}
    {m k A : ℕ} {G : Finset (P × ℕ)} {chunk : P × ℕ → Finset X} {lo hi : P × ℕ → ℕ}

theorem IsPartition.lo_le_hi (h : IsPartition U S pivot level C m k A G chunk lo hi)
    {g : P × ℕ} (hg : g ∈ G) : lo g ≤ hi g := by
  obtain ⟨x, hx, he⟩ := mem_image.mp (h.endpoints g hg).2
  exact he ▸ (mem_Icc.mp (h.chunk_levels g x hx)).1

/-- No missing points and no break points in the union. -/
theorem IsPartition.cover [DecidableEq X]
    (h : IsPartition U S pivot level C m k A G chunk lo hi) :
    G.biUnion chunk = U.filter (fun x => level x ∉ C (pivot x)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨g, _, hxg⟩ := mem_biUnion.mp hx
    obtain ⟨hxU, hnb, _⟩ := (h.mem_chunk g x).mp hxg
    exact mem_filter.mpr ⟨hxU, hnb⟩
  · intro hx
    obtain ⟨hxU, hnb⟩ := mem_filter.mp hx
    let g := key U pivot level C k x
    have hxg := (h.mem_chunk g x).mpr ⟨hxU, hnb, rfl⟩
    exact mem_biUnion.mpr ⟨g, (h.mem_groups g).mpr ⟨x, hxg⟩, hxg⟩

theorem IsPartition.pairwiseDisjoint (h : IsPartition U S pivot level C m k A G chunk lo hi) :
    (G : Set (P × ℕ)).PairwiseDisjoint chunk := by
  intro g _ g' _ hne
  apply disjoint_left.mpr
  intro x hx hx'
  exact hne (((h.mem_chunk g x).mp hx).2.2.symm.trans ((h.mem_chunk g' x).mp hx').2.2)

/-- Disjointness of the full *closed intervals*, not just of their occupied levels. -/
theorem IsPartition.spans_disjoint (h : IsPartition U S pivot level C m k A G chunk lo hi)
    {g g' : P × ℕ} (hg : g ∈ G) (hg' : g' ∈ G) (hp : g.1 = g'.1) (hne : g ≠ g') :
    Disjoint (Icc (lo g) (hi g)) (Icc (lo g') (hi g')) := by
  apply disjoint_left.mpr
  intro j hj hj'
  have ht := h.tag_on_span g hg j hj
  rw [hp] at ht
  exact hne (Prod.ext hp (ht.symm.trans (h.tag_on_span g' hg' j hj')))

/-- A chunk can equivalently be cut out by its pivot and its closed interval. -/
theorem IsPartition.interval_fiber (h : IsPartition U S pivot level C m k A G chunk lo hi)
    {g : P × ℕ} (hg : g ∈ G) :
    chunk g = U.filter (fun x => pivot x = g.1 ∧ level x ∈ Icc (lo g) (hi g)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxU, _, he⟩ := (h.mem_chunk g x).mp hx
    exact mem_filter.mpr ⟨hxU, congrArg Prod.fst he, h.chunk_levels g x hx⟩
  · intro hx
    obtain ⟨hxU, hp, hj⟩ := mem_filter.mp hx
    apply (h.mem_chunk g x).mpr
    refine ⟨hxU, ?_, Prod.ext hp ?_⟩
    · rw [hp]
      exact disjoint_left.mp (h.break_free g hg) hj
    · change tag U pivot level C k (pivot x) (level x) = g.2
      rw [hp]
      exact h.tag_on_span g hg _ hj

end Consequences

/-- At a pivot there are at most `1 + #breaks + mass/k` possible tags. Summing the
last term costs at most the total mass after multiplication by `k`. -/
private theorem count_groups (U : Finset X) (S : Finset P) (pivot : X → P) (C : P → Finset ℕ)
    (k : ℕ) (G : Finset (P × ℕ)) (hpivot : ∀ x ∈ U, pivot x ∈ S)
    (hG : ∀ g ∈ G, g.1 ∈ S ∧ g.2 ≤ (C g.1).card + (U.filter (pivot · = g.1)).card / k) :
    G.card * k ≤ k * (S.card + ∑ p ∈ S, (C p).card) + U.card := by
  let N (p : P) := (U.filter (pivot · = p)).card
  let D (p : P) := G.filter fun g => g.1 = p
  have hD (p : P) : (D p).card ≤ 1 + (C p).card + N p / k := by
    rw [← card_range (1 + (C p).card + N p / k)]
    apply card_le_card_of_injOn Prod.snd
    · intro g hg
      obtain ⟨hgG, he⟩ := mem_filter.mp hg
      have ht := (hG g hgG).2
      change g.2 ≤ (C g.1).card + N g.1 / k at ht
      apply mem_range.mpr
      rw [← he]
      omega
    · intro a ha b hb hab
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
  have hsumG : G.card = ∑ p ∈ S, (D p).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (fun g hg => (hG g hg).1)
  have hsumU : U.card = ∑ p ∈ S, N p := card_eq_sum_card_fiberwise (f := pivot) hpivot
  calc
    G.card * k = ∑ p ∈ S, (D p).card * k := by rw [hsumG, sum_mul]
    _ ≤ ∑ p ∈ S, (k * (1 + (C p).card) + N p) := by
      refine sum_le_sum fun p _ => (Nat.mul_le_mul_right k (hD p)).trans ?_
      rw [Nat.add_mul, Nat.mul_comm (1 + (C p).card) k]
      exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _
    _ = k * (S.card + ∑ p ∈ S, (C p).card) + U.card := by
      rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← hsumU]
      simp

/-- **Finite run-chunk decomposition.** The input cap is only required on nonbreak
levels. No order or finiteness of the ambient pivot type is needed, nor must one
supply a proof that `C p ⊆ range m`. See `IsPartition.cover`, `.pairwiseDisjoint`,
`.interval_fiber` and `.spans_disjoint` for useful consequences of the returned data. -/
theorem exists_partition [DecidableEq X] (U : Finset X) (S : Finset P) (pivot : X → P)
    (level : X → ℕ) (C : P → Finset ℕ) {m k A : ℕ} (hk : 0 < k)
    (hpivot : ∀ x ∈ U, pivot x ∈ S) (hlevel : ∀ x ∈ U, level x < m)
    (hcap : ∀ p ∈ S, ∀ j < m, j ∉ C p → (U.filter fun x => pivot x = p ∧ level x = j).card ≤ A * k) :
    ∃ (G : Finset (P × ℕ)) (chunk : P × ℕ → Finset X) (lo hi : P × ℕ → ℕ),
      IsPartition U S pivot level C m k A G chunk lo hi := by
  let good := U.filter fun x => level x ∉ C (pivot x)
  let K := key U pivot level C k
  let G := good.image K
  let chunk (g : P × ℕ) := good.filter (K · = g)
  have active (g) : g ∈ G ↔ (chunk g).Nonempty := fiber_nonempty_iff_mem_image.symm
  have memC (g x) : x ∈ chunk g ↔ x ∈ U ∧ level x ∉ C (pivot x) ∧ K x = g := by
    simp [chunk, good, and_assoc]
  have bounds (g : P × ℕ) : ∃ i j : ℕ, g ∈ G →
      (i ∈ (chunk g).image level ∧ j ∈ (chunk g).image level) ∧
        ∀ x ∈ chunk g, level x ∈ Icc i j := by
    by_cases hg : g ∈ G
    · obtain ⟨a, ha, hmin⟩ := (chunk g).exists_min_image level ((active g).mp hg)
      obtain ⟨b, hb, hmax⟩ := (chunk g).exists_max_image level ((active g).mp hg)
      exact ⟨level a, level b, fun _ => ⟨⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩,
        fun x hx => mem_Icc.mpr ⟨hmin x hx, hmax x hx⟩⟩⟩
    · exact ⟨0, 0, fun h => (hg h).elim⟩
  choose lo hi hb using bounds
  have atLevel (g) {j} (hj : j ∈ (chunk g).image level) :
      g.1 ∈ S ∧ j < m ∧ j ∉ C g.1 ∧ tag U pivot level C k g.1 j = g.2 := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    obtain ⟨hxU, hnb, he⟩ := (memC g x).mp hx
    have hp : pivot x = g.1 := congrArg Prod.fst he
    have ht : tag U pivot level C k (pivot x) (level x) = g.2 := congrArg Prod.snd he
    exact ⟨hp ▸ hpivot x hxU, hlevel x hxU, hp ▸ hnb, hp ▸ ht⟩
  have hiData (g) (hg : g ∈ G) := atLevel g (hb g hg).1.2
  have tagLo (g) (hg : g ∈ G) := (atLevel g (hb g hg).1.1).2.2.2
  have hle (g) (hg : g ∈ G) : lo g ≤ hi g := by
    obtain ⟨x, hx, he⟩ := mem_image.mp (hb g hg).1.2
    exact he ▸ (mem_Icc.mp ((hb g hg).2 x hx)).1
  have parts (g) (hg : g ∈ G) := equal_parts (hle g hg)
    ((tagLo g hg).trans (hiData g hg).2.2.2.symm)
  refine ⟨G, chunk, lo, hi, {
    mem_groups := active
    mem_chunk := memC
    pivot_mem := fun g hg => (hiData g hg).1
    endpoints := fun g hg => (hb g hg).1
    hi_lt := fun g hg => (hiData g hg).2.1
    chunk_levels := fun g x hx => (hb g ((active g).mpr ⟨x, hx⟩)).2 x hx
    break_free := fun g hg => free_span (hiData g hg).2.2.1 (parts g hg).1
    tag_on_span := ?_
    chunk_size := ?_
    group_count := count_groups U S pivot C k G hpivot ?_ }⟩
  · intro g hg j hj
    obtain ⟨hlj, hjh⟩ := mem_Icc.mp hj
    have mono := tag_mono U pivot level C k g.1
    exact le_antisymm ((mono hjh).trans_eq (hiData g hg).2.2.2)
      ((tagLo g hg).symm.le.trans (mono hlj))
  · intro g hg
    obtain ⟨hp, hj, hnb, _⟩ := hiData g hg
    refine (card_le_card ?_).trans (span_size U pivot level g.1 (hle g hg) hk (parts g hg).2
      (hcap g.1 hp (hi g) hj hnb))
    intro x hx
    obtain ⟨hxU, _, he⟩ := (memC g x).mp hx
    exact mem_filter.mpr ⟨hxU, congrArg Prod.fst he, (hb g hg).2 x hx⟩
  · intro g hg
    refine ⟨(hiData g hg).1, ?_⟩
    rw [← (hiData g hg).2.2.2, tag]
    apply Nat.add_le_add (card_filter_le _ _)
    exact Nat.div_le_div_right (card_le_card (monotone_filter_right U fun x _ hx => hx.1))

end Erdos104.RunChunks

#print axioms Erdos104.RunChunks.exists_partition
#print axioms Erdos104.RunChunks.IsPartition.cover
#print axioms Erdos104.RunChunks.IsPartition.pairwiseDisjoint
#print axioms Erdos104.RunChunks.IsPartition.spans_disjoint
#print axioms Erdos104.RunChunks.IsPartition.interval_fiber
