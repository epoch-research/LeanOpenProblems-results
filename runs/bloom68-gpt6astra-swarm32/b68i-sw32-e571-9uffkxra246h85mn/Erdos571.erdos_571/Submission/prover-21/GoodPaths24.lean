import Submission.PathPacking24

/-!
# Recursively good and admissible paths

This is the finite path formalism for the admissible-path method.  Paths of
edge-length `n` are injective maps `Fin (n+1) → V`, with consecutive vertices
adjacent.  A path is admissible when all its proper contiguous segments are
good.  It is good when in addition its admissible endpoint fiber is small.
-/

namespace Erdos571.GoodPaths24

open Finset
open PathPacking24

variable {V : Type*}

/-- A path represented by its ordered vertices. -/
def IsPathSeq (G : SimpleGraph V) {n : ℕ} (p : Fin (n + 1) → V) : Prop :=
  Function.Injective p ∧ ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)

/-- A contiguous segment of a vertex sequence. -/
def segment {n k : ℕ} (p : Fin (n + 1) → V) (hk : k ≤ n)
    (i : Fin (n - k + 1)) : Fin (k + 1) → V :=
  fun j => p ⟨i.val + j.val, by omega⟩

@[simp] theorem segment_zero {n k : ℕ} (p : Fin (n + 1) → V) (hk : k ≤ n)
    (i : Fin (n - k + 1)) : segment p hk i 0 = p ⟨i.val, by omega⟩ := by
  simp [segment]

@[simp] theorem segment_last {n k : ℕ} (p : Fin (n + 1) → V) (hk : k ≤ n)
    (i : Fin (n - k + 1)) : segment p hk i (Fin.last k) = p ⟨i.val + k, by omega⟩ := rfl

theorem segment_isPathSeq {G : SimpleGraph V} {n k : ℕ} {p : Fin (n + 1) → V}
    (hp : IsPathSeq G p) (hk : k ≤ n) (i : Fin (n - k + 1)) :
    IsPathSeq G (segment p hk i) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    have := hp.1 hab
    apply Fin.ext
    have := congrArg Fin.val this
    simpa using this
  · intro j
    convert hp.2 (⟨i.val + j.val, by omega⟩ : Fin n) using 1 <;>
      congr 1

section Finite

variable [Fintype V] [DecidableEq V]

/-- The finite family of length-`n` paths. -/
noncomputable def pathSequences (G : SimpleGraph V) (n : ℕ) : Finset (Fin (n + 1) → V) := by
  classical
  exact univ.filter (IsPathSeq G)

@[simp] theorem mem_pathSequences {G : SimpleGraph V} {n : ℕ} {p : Fin (n + 1) → V} :
    p ∈ pathSequences G n ↔ IsPathSeq G p := by
  classical
  simp [pathSequences]

/-- Recursive family of good paths.  The threshold function is arbitrary;
positivity hypotheses are needed only when one wants all one-edge paths good. -/
noncomputable def goodSequences (G : SimpleGraph V) (f : ℕ → ℕ) (n : ℕ) :
    Finset (Fin (n + 1) → V) := by
  classical
  let A := (pathSequences G n).filter (fun p =>
    ∀ k : Fin n, ∀ i : Fin (n - k.val + 1),
      segment p (by omega) i ∈ goodSequences G f k.val)
  exact A.filter (fun p =>
    (A.filter (fun q => q 0 = p 0 ∧ q (Fin.last n) = p (Fin.last n))).card ≤ f n)
termination_by n

/-- Admissible paths: every proper segment is good. -/
noncomputable def admissibleSequences (G : SimpleGraph V) (f : ℕ → ℕ) (n : ℕ) :
    Finset (Fin (n + 1) → V) := by
  classical
  exact (pathSequences G n).filter (fun p =>
    ∀ k : Fin n, ∀ i : Fin (n - k.val + 1),
      segment p (by omega) i ∈ goodSequences G f k.val)

/-- The endpoint fiber of a finite sequence family. -/
def between {n : ℕ} (F : Finset (Fin (n + 1) → V)) (u v : V) :
    Finset (Fin (n + 1) → V) :=
  F.filter (fun p => p 0 = u ∧ p (Fin.last n) = v)

@[simp] theorem mem_between {n : ℕ} {F : Finset (Fin (n + 1) → V)}
    {u v : V} {p : Fin (n + 1) → V} :
    p ∈ between F u v ↔ p ∈ F ∧ p 0 = u ∧ p (Fin.last n) = v := by
  simp [between]

/-- The defining equation, separating recursive admissibility and the fiber bound. -/
theorem goodSequences_eq (G : SimpleGraph V) (f : ℕ → ℕ) (n : ℕ) :
    goodSequences G f n =
      (admissibleSequences G f n).filter (fun p =>
        (between (admissibleSequences G f n) (p 0) (p (Fin.last n))).card ≤ f n) := by
  classical
  rw [goodSequences]
  rfl

@[simp] theorem mem_admissibleSequences {G : SimpleGraph V} {f : ℕ → ℕ}
    {n : ℕ} {p : Fin (n + 1) → V} :
    p ∈ admissibleSequences G f n ↔ IsPathSeq G p ∧
      ∀ k : Fin n, ∀ i : Fin (n - k.val + 1),
        segment p (by omega) i ∈ goodSequences G f k.val := by
  classical
  simp [admissibleSequences]

@[simp] theorem mem_goodSequences {G : SimpleGraph V} {f : ℕ → ℕ}
    {n : ℕ} {p : Fin (n + 1) → V} :
    p ∈ goodSequences G f n ↔ p ∈ admissibleSequences G f n ∧
      (between (admissibleSequences G f n) (p 0) (p (Fin.last n))).card ≤ f n := by
  classical
  rw [goodSequences_eq, mem_filter]

theorem good_subset_admissible (G : SimpleGraph V) (f : ℕ → ℕ) (n : ℕ) :
    goodSequences G f n ⊆ admissibleSequences G f n := by
  intro p hp
  exact (mem_goodSequences.1 hp).1

theorem admissible_isPathSeq {G : SimpleGraph V} {f : ℕ → ℕ}
    {n : ℕ} {p : Fin (n + 1) → V} (hp : p ∈ admissibleSequences G f n) :
    IsPathSeq G p := (mem_admissibleSequences.1 hp).1

theorem good_between_card_le (G : SimpleGraph V) (f : ℕ → ℕ) (n : ℕ) (u v : V) :
    (between (goodSequences G f n) u v).card ≤ f n := by
  classical
  by_cases he : (between (goodSequences G f n) u v).Nonempty
  · obtain ⟨p, hp⟩ := he
    obtain ⟨hpG, hu, hv⟩ := mem_between.1 hp
    have h := (mem_goodSequences.1 hpG).2
    rw [hu, hv] at h
    apply le_trans ?_ h
    apply card_le_card
    intro q hq
    obtain ⟨hqG, hqu, hqv⟩ := mem_between.1 hq
    exact mem_between.2 ⟨good_subset_admissible G f n hqG, hqu, hqv⟩
  · simp only [not_nonempty_iff_eq_empty] at he
    rw [he]
    simp

/-- An admissible path has every proper segment good. -/
theorem segment_good_of_admissible {G : SimpleGraph V} {f : ℕ → ℕ}
    {n k : ℕ} {p : Fin (n + 1) → V} (hp : p ∈ admissibleSequences G f n)
    (hk : k < n) (i : Fin (n - k + 1)) :
    segment p hk.le i ∈ goodSequences G f k :=
  (mem_admissibleSequences.1 hp).2 ⟨k, hk⟩ i

theorem prefix_good_of_admissible {G : SimpleGraph V} {f : ℕ → ℕ}
    {n i : ℕ} {p : Fin (n + 1) → V} (hp : p ∈ admissibleSequences G f n)
    (hi : i < n) : seqPrefix p i hi.le ∈ goodSequences G f i := by
  convert segment_good_of_admissible hp hi (⟨0, by omega⟩ : Fin (n - i + 1)) using 1
  funext j
  simp [seqPrefix, segment]

theorem suffix_good_of_admissible {G : SimpleGraph V} {f : ℕ → ℕ}
    {n i : ℕ} {p : Fin (n + 1) → V} (hp : p ∈ admissibleSequences G f n)
    (hi0 : 0 < i) (hi : i ≤ n) : seqSuffix p i hi ∈ goodSequences G f (n - i) := by
  have hlt : n - i < n := by omega
  convert segment_good_of_admissible hp hlt
    (⟨i, by omega⟩ : Fin (n - (n - i) + 1)) using 1
  rfl

/-- Prefix counts in a fixed internal-position fiber are bounded by the good
path threshold at the prefix length. -/
theorem prefix_image_card_le (G : SimpleGraph V) (f : ℕ → ℕ) {n : ℕ}
    (u v : V) (i : Fin (n + 1)) (hi : i.val < n) (w : V) :
    (((between (admissibleSequences G f n) u v).filter (fun p => p i = w)).image
      (fun p => seqPrefix p i.val (by omega))).card ≤ f i.val := by
  classical
  apply le_trans (card_le_card (t := between (goodSequences G f i.val) u w) ?_)
    (good_between_card_le G f i.val u w)
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
  obtain ⟨hp, hpw⟩ := mem_filter.1 hp
  obtain ⟨hpA, hpu, hpv⟩ := mem_between.1 hp
  refine mem_between.2 ⟨prefix_good_of_admissible hpA hi, ?_, ?_⟩
  · simpa [seqPrefix] using hpu
  · simpa [seqPrefix] using hpw

/-- Suffix counts in a fixed internal-position fiber are bounded by the good
path threshold at the suffix length. -/
theorem suffix_image_card_le (G : SimpleGraph V) (f : ℕ → ℕ) {n : ℕ}
    (u v : V) (i : Fin (n + 1)) (hi0 : 0 < i.val) (w : V) :
    (((between (admissibleSequences G f n) u v).filter (fun p => p i = w)).image
      (fun p => seqSuffix p i.val (by omega))).card ≤ f (n - i.val) := by
  classical
  apply le_trans (card_le_card (t := between (goodSequences G f (n - i.val)) w v) ?_)
    (good_between_card_le G f (n - i.val) w v)
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
  obtain ⟨hp, hpw⟩ := mem_filter.1 hp
  obtain ⟨hpA, hpu, hpv⟩ := mem_between.1 hp
  refine mem_between.2 ⟨suffix_good_of_admissible hpA hi0 (by omega), ?_, ?_⟩
  · simpa [seqSuffix] using hpw
  · have hid : i.val + (n - i.val) = n := by omega
    simpa [seqSuffix, hid, Fin.last] using hpv

/-- A coordinate of an admissible endpoint fiber has at most the product of
the two shorter good-path thresholds as multiplicity. -/
theorem coordinate_fiber_card_le (G : SimpleGraph V) (f : ℕ → ℕ) {n : ℕ}
    (u v : V) (i : Fin (n + 1)) (hi0 : 0 < i.val) (hi : i.val < n) (w : V) :
    ((between (admissibleSequences G f n) u v).filter (fun p => p i = w)).card ≤
      f i.val * f (n - i.val) := by
  classical
  exact (card_le_prefix_mul_suffix (by omega) _).trans
    (Nat.mul_le_mul (prefix_image_card_le G f u v i hi w)
      (suffix_image_card_le G f u v i hi0 w))

/-- Quantitative packing for an admissible endpoint fiber. -/
theorem admissible_many_internally_disjoint (G : SimpleGraph V) (f : ℕ → ℕ)
    {n p B : ℕ} (hn : 2 ≤ n) (u v : V)
    (hprod : ∀ i : Fin (n + 1), i ∈ internalIndices n → f i.val * f (n - i.val) ≤ B)
    (hlarge : (n - 1) * (p - 1) * ((n - 1) * B) <
      (between (admissibleSequences G f n) u v).card) :
    ∃ M : Finset (Fin (n + 1) → V), M ⊆ between (admissibleSequences G f n) u v ∧
      (M : Set (Fin (n + 1) → V)).PairwiseDisjoint interior ∧ p ≤ M.card := by
  classical
  apply many_internally_disjoint hn _ ?_ hlarge
  intro i hi w
  obtain ⟨hi0, hin⟩ := mem_internalIndices.1 hi
  exact (coordinate_fiber_card_le G f u v i hi0 hin w).trans (hprod i hi)

/-- The `manydisjoint` lemma: a bad admissible path forces many internally
disjoint admissible paths with the same endpoints. -/
theorem bad_admissible_many_internally_disjoint (G : SimpleGraph V) (f : ℕ → ℕ)
    {n m B : ℕ} (hn : 2 ≤ n) {p : Fin (n + 1) → V}
    (hp : p ∈ admissibleSequences G f n) (hbad : p ∉ goodSequences G f n)
    (hprod : ∀ i : Fin (n + 1), i ∈ internalIndices n → f i.val * f (n - i.val) ≤ B)
    (hthreshold : (n - 1) * (m - 1) * ((n - 1) * B) ≤ f n) :
    ∃ M : Finset (Fin (n + 1) → V),
      M ⊆ between (admissibleSequences G f n) (p 0) (p (Fin.last n)) ∧
      (M : Set (Fin (n + 1) → V)).PairwiseDisjoint interior ∧ m ≤ M.card := by
  classical
  have hbig : f n < (between (admissibleSequences G f n) (p 0) (p (Fin.last n))).card := by
    by_contra h
    exact hbad (mem_goodSequences.2 ⟨hp, by omega⟩)
  exact admissible_many_internally_disjoint G f hn _ _ hprod (hthreshold.trans_lt hbig)

/-- There is at most one path of length zero or one with prescribed endpoints. -/
theorem short_between_card_le_one (G : SimpleGraph V) {n : ℕ} (hn : n ≤ 1) (u v : V) :
    (between (pathSequences G n) u v).card ≤ 1 := by
  classical
  apply card_le_one.2
  intro p hp q hq
  obtain ⟨_, hpu, hpv⟩ := mem_between.1 hp
  obtain ⟨_, hqu, hqv⟩ := mem_between.1 hq
  funext i
  by_cases hi : i.val = 0
  · have h0 : i = 0 := Fin.ext hi
    rw [h0, hpu, hqu]
  · have hl : i = Fin.last n := by apply Fin.ext; simp; omega
    rw [hl, hpv, hqv]

theorem good_zero (G : SimpleGraph V) (f : ℕ → ℕ) (hf : 1 ≤ f 0)
    (p : Fin 1 → V) : p ∈ goodSequences G f 0 := by
  classical
  have hp : p ∈ admissibleSequences G f 0 := by
    apply mem_admissibleSequences.2
    refine ⟨⟨Function.injective_of_subsingleton p, ?_⟩, ?_⟩
    · exact fun i => Fin.elim0 i
    · exact fun k => Fin.elim0 k
  apply mem_goodSequences.2 ⟨hp, ?_⟩
  apply le_trans (b := 1) ?_ hf
  apply le_trans (card_le_card (t := between (pathSequences G 0) (p 0) (p (Fin.last 0))) ?_)
    (short_between_card_le_one G (by omega) _ _)
  intro q hq
  obtain ⟨hq, hu, hv⟩ := mem_between.1 hq
  exact mem_between.2 ⟨mem_pathSequences.2 (admissible_isPathSeq hq), hu, hv⟩

theorem good_one (G : SimpleGraph V) (f : ℕ → ℕ) (hf0 : 1 ≤ f 0) (hf1 : 1 ≤ f 1)
    {p : Fin 2 → V} (hp : IsPathSeq G p) : p ∈ goodSequences G f 1 := by
  classical
  have hpA : p ∈ admissibleSequences G f 1 := by
    apply mem_admissibleSequences.2
    refine ⟨hp, ?_⟩
    intro k i
    fin_cases k
    exact good_zero G f hf0 (segment p (by omega) i)
  apply mem_goodSequences.2 ⟨hpA, ?_⟩
  apply le_trans (b := 1) ?_ hf1
  apply le_trans (card_le_card (t := between (pathSequences G 1) (p 0) (p (Fin.last 1))) ?_)
    (short_between_card_le_one G le_rfl _ _)
  intro q hq
  obtain ⟨hq, hu, hv⟩ := mem_between.1 hq
  exact mem_between.2 ⟨mem_pathSequences.2 (admissible_isPathSeq hq), hu, hv⟩

end Finite
end Erdos571.GoodPaths24
