import Submission.GoodPaths24

/-!
# Bad segments and admissible-path contamination

Every non-good path contains a shortest bad segment, which is itself
admissible. This isolates the recursive logical step from graph-degree
bounds on the number of extensions of a segment.
-/

namespace Erdos571.GoodPaths24

attribute [-simp] mem_admissibleSequences mem_goodSequences

open Finset

variable {V : Type*}

@[simp] theorem segment_full {n : ℕ} (p : Fin (n + 1) → V) :
    segment p le_rfl (0 : Fin (n - n + 1)) = p := by
  funext i
  simp [segment]

/-- Taking a segment of a segment adds its starting positions. -/
theorem segment_segment {n k l : ℕ} (p : Fin (n + 1) → V)
    (hk : k ≤ n) (hl : l ≤ k) (i : Fin (n - k + 1)) (j : Fin (k - l + 1)) :
    segment (segment p hk i) hl j =
      segment p (hl.trans hk) (⟨i.val + j.val, by omega⟩ : Fin (n - l + 1)) := by
  funext z
  simp [segment, Nat.add_assoc]

section Finite

variable [Fintype V] [DecidableEq V]

/-- Goodness is hereditary under arbitrary contiguous segments. -/
theorem segment_good_of_good {G : SimpleGraph V} {f : ℕ → ℕ} {n k : ℕ}
    {p : Fin (n + 1) → V} (hp : p ∈ goodSequences G f n)
    (hk : k ≤ n) (i : Fin (n - k + 1)) : segment p hk i ∈ goodSequences G f k := by
  by_cases hkn : k = n
  · subst k
    have hi : i = 0 := by apply Fin.ext; simp; omega
    subst i
    simpa using hp
  · exact segment_good_of_admissible (mem_goodSequences.1 hp).1 (lt_of_le_of_ne hk hkn) i

/-- An admissible bad path cannot have zero or one edges. -/
theorem two_le_of_not_good {G : SimpleGraph V} {f : ℕ → ℕ} {n : ℕ}
    (hf0 : 1 ≤ f 0) (hf1 : 1 ≤ f 1) {p : Fin (n + 1) → V}
    (hp : IsPathSeq G p) (hbad : p ∉ goodSequences G f n) : 2 ≤ n := by
  by_contra hn
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · exact hbad (good_zero G f hf0 p)
  · exact hbad (good_one G f hf0 hf1 hp)

/-- Every bad path contains a bad admissible contiguous segment. -/
theorem exists_bad_admissible_segment (G : SimpleGraph V) (f : ℕ → ℕ)
    (hf0 : 1 ≤ f 0) (hf1 : 1 ≤ f 1) :
    ∀ n : ℕ, ∀ p : Fin (n + 1) → V, IsPathSeq G p → p ∉ goodSequences G f n →
      ∃ k : ℕ, ∃ hk : k ≤ n, ∃ i : Fin (n - k + 1),
        2 ≤ k ∧ segment p hk i ∈ admissibleSequences G f k ∧
          segment p hk i ∉ goodSequences G f k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp hbad
    by_cases ha : p ∈ admissibleSequences G f n
    · refine ⟨n, le_rfl, 0, two_le_of_not_good hf0 hf1 hp hbad, ?_, ?_⟩
      · simpa using ha
      · simpa using hbad
    · have hex : ∃ k : Fin n, ∃ i : Fin (n - k.val + 1),
          segment p (by omega) i ∉ goodSequences G f k.val := by
        by_contra hnone
        push Not at hnone
        exact ha (mem_admissibleSequences.2 ⟨hp, hnone⟩)
      obtain ⟨k, i, hi⟩ := hex
      obtain ⟨l, hl, j, h2, hA, hG⟩ :=
        ih k.val k.isLt (segment p k.isLt.le i) (segment_isPathSeq hp k.isLt.le i) hi
      refine ⟨l, hl.trans k.isLt.le, ⟨i.val + j.val, by omega⟩, h2, ?_, ?_⟩
      · simpa only [segment_segment] using hA
      · simpa only [segment_segment] using hG

/-- A path is locally good up to `L` when every segment with at most `L`
edges is good. The whole path is still required to be a genuine path. -/
noncomputable def locallyGoodSequences (G : SimpleGraph V) (f : ℕ → ℕ)
    (L n : ℕ) : Finset (Fin (n + 1) → V) := by
  classical
  exact (pathSequences G n).filter (fun p =>
    ∀ k : Fin (n + 1), k.val ≤ L → ∀ i : Fin (n - k.val + 1),
      segment p (by omega) i ∈ goodSequences G f k.val)

@[simp] theorem mem_locallyGoodSequences {G : SimpleGraph V} {f : ℕ → ℕ}
    {L n : ℕ} {p : Fin (n + 1) → V} :
    p ∈ locallyGoodSequences G f L n ↔ IsPathSeq G p ∧
      ∀ k : Fin (n + 1), k.val ≤ L → ∀ i : Fin (n - k.val + 1),
        segment p (by omega) i ∈ goodSequences G f k.val := by
  classical
  simp [locallyGoodSequences]

/-- The family of bad admissible paths. -/
noncomputable def badAdmissibleSequences (G : SimpleGraph V) (f : ℕ → ℕ) (n : ℕ) :
    Finset (Fin (n + 1) → V) :=
  admissibleSequences G f n \ goodSequences G f n

@[simp] theorem mem_badAdmissibleSequences {G : SimpleGraph V} {f : ℕ → ℕ}
    {n : ℕ} {p : Fin (n + 1) → V} :
    p ∈ badAdmissibleSequences G f n ↔
      p ∈ admissibleSequences G f n ∧ p ∉ goodSequences G f n := by
  simp [badAdmissibleSequences]

/-- Long paths carrying a specified bad admissible segment. -/
noncomputable def badSegmentCarrier (G : SimpleGraph V) (f : ℕ → ℕ)
    {n : ℕ} (k : Fin (n + 1)) (i : Fin (n - k.val + 1)) :
    Finset (Fin (n + 1) → V) := by
  classical
  exact (pathSequences G n).filter (fun p =>
    segment p (by omega) i ∈ badAdmissibleSequences G f k.val)

@[simp] theorem mem_badSegmentCarrier {G : SimpleGraph V} {f : ℕ → ℕ}
    {n : ℕ} {k : Fin (n + 1)} {i : Fin (n - k.val + 1)} {p : Fin (n + 1) → V} :
    p ∈ badSegmentCarrier G f k i ↔ IsPathSeq G p ∧
      segment p (by omega) i ∈ badAdmissibleSequences G f k.val := by
  classical
  simp [badSegmentCarrier]

/-- The short lengths which can support a bad admissible segment. -/
def badLengths (n L : ℕ) : Finset (Fin (n + 1)) :=
  univ.filter (fun k => 2 ≤ k.val ∧ k.val ≤ L)

@[simp] theorem mem_badLengths {n L : ℕ} {k : Fin (n + 1)} :
    k ∈ badLengths n L ↔ 2 ≤ k.val ∧ k.val ≤ L := by
  simp [badLengths]

/-- The exact finite-union cover used to count contamination by short bad
segments. This contains no degree estimate or asymptotic assumption. -/
theorem not_locallyGood_subset_badSegmentCarriers (G : SimpleGraph V) (f : ℕ → ℕ)
    (hf0 : 1 ≤ f 0) (hf1 : 1 ≤ f 1) (L n : ℕ) :
    pathSequences G n \ locallyGoodSequences G f L n ⊆
      (badLengths n L).biUnion (fun k =>
        Finset.univ.biUnion (fun i : Fin (n - k.val + 1) => badSegmentCarrier G f k i)) := by
  classical
  intro p hp
  obtain ⟨hpP, hpN⟩ := mem_sdiff.1 hp
  have hpPath := mem_pathSequences.1 hpP
  have hex : ∃ k : Fin (n + 1), k.val ≤ L ∧
      ∃ i : Fin (n - k.val + 1), segment p (by omega) i ∉ goodSequences G f k.val := by
    by_contra hnone
    push Not at hnone
    exact hpN (mem_locallyGoodSequences.2 ⟨hpPath, hnone⟩)
  obtain ⟨k, hkL, i, hi⟩ := hex
  obtain ⟨l, hl, j, h2, hA, hG⟩ := exists_bad_admissible_segment G f hf0 hf1
    k.val (segment p (by omega) i) (segment_isPathSeq hpPath (by omega) i) hi
  let l' : Fin (n + 1) := ⟨l, by omega⟩
  let j' : Fin (n - l + 1) := ⟨i.val + j.val, by omega⟩
  apply mem_biUnion.2
  refine ⟨l', mem_badLengths.2 ⟨h2, hl.trans hkL⟩, ?_⟩
  apply mem_biUnion.2
  refine ⟨j', mem_univ _, mem_badSegmentCarrier.2 ⟨hpPath, ?_⟩⟩
  apply mem_badAdmissibleSequences.2
  constructor
  · simpa only [segment_segment] using hA
  · simpa only [segment_segment] using hG

/-- Summed carrier-cardinality bound for paths failing local goodness. -/
theorem card_not_locallyGood_le_sum_carriers (G : SimpleGraph V) (f : ℕ → ℕ)
    (hf0 : 1 ≤ f 0) (hf1 : 1 ≤ f 1) (L n : ℕ) :
    (pathSequences G n \ locallyGoodSequences G f L n).card ≤
      ∑ k ∈ badLengths n L,
        ∑ i : Fin (n - k.val + 1), (badSegmentCarrier G f k i).card := by
  classical
  apply le_trans (card_le_card (not_locallyGood_subset_badSegmentCarriers G f hf0 hf1 L n))
  apply le_trans (card_biUnion_le)
  apply sum_le_sum
  intro k hk
  exact card_biUnion_le

/-- A convenient uniform carrier bound. -/
theorem card_not_locallyGood_le_uniform (G : SimpleGraph V) (f : ℕ → ℕ)
    (hf0 : 1 ≤ f 0) (hf1 : 1 ≤ f 1) (L n B : ℕ)
    (hB : ∀ k ∈ badLengths n L, ∀ i : Fin (n - k.val + 1),
      (badSegmentCarrier G f k i).card ≤ B) :
    (pathSequences G n \ locallyGoodSequences G f L n).card ≤ (n + 1) ^ 2 * B := by
  classical
  apply (card_not_locallyGood_le_sum_carriers G f hf0 hf1 L n).trans
  calc
    _ ≤ ∑ k ∈ badLengths n L, (n + 1) * B := by
      apply sum_le_sum
      intro k hk
      calc
        ∑ i : Fin (n - k.val + 1), (badSegmentCarrier G f k i).card ≤
            ∑ _i : Fin (n - k.val + 1), B := sum_le_sum (fun i _ => hB k hk i)
        _ = (n - k.val + 1) * B := by simp
        _ ≤ (n + 1) * B := Nat.mul_le_mul_right B (by omega)
    _ = (badLengths n L).card * ((n + 1) * B) := by simp
    _ ≤ (n + 1) * ((n + 1) * B) := by
      apply Nat.mul_le_mul_right
      simpa [badLengths] using (card_le_card (filter_subset (fun k : Fin (n + 1) => 2 ≤ k.val ∧ k.val ≤ L) univ))
    _ = (n + 1) ^ 2 * B := by ring

end Finite
end Erdos571.GoodPaths24
