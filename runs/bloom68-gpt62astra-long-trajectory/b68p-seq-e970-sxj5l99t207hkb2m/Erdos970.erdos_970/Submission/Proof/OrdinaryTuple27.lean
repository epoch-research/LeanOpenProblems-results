import Submission.Proof.PrivateIndices27

/-!
# Ordinary admissibility of a retained cofactor row

Through the cutoff `y` we use the missing index digits of `kept_avoids_through`.
Above `y`, if the row has at most `y` elements, at least one residue is absent
without any further test or deletion. All coordinates and interval endpoints are signed.
-/

namespace Erdos970.Research.OrdinaryTuple27

open Finset Brun.Edge.Buffer.Joint Brun.Edge.Buffer.Joint.PrivateIndices27

/-- A finite set of integers omits a residue class at every prime. -/
def OrdinaryAdmissible (A : Finset ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ b : ℤ, ∀ t ∈ A, ¬ Int.ModEq q t b

/-- Fewer than `q` indices cannot occupy all `q` residue classes, even when
some indices are negative. The modulus need not be prime. -/
theorem exists_missing_class_of_card_lt {A : Finset ℤ} {q : ℕ} (h : A.card < q) :
    ∃ b : ℤ, ∀ t ∈ A, ¬ Int.ModEq q t b := by
  have hlt : (A.image (fun t => t % (q : ℤ))).card < (Ico 0 (q : ℤ)).card := by
    simpa using (card_image_le (s := A) (f := fun t => t % (q : ℤ))).trans_lt h
  obtain ⟨b, hb, hmiss⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨b, fun t ht he => hmiss (mem_image.mpr ⟨t, ht, ?_⟩)⟩
  exact he.eq.trans (Int.emod_eq_of_lt (mem_Ico.mp hb).1 (mem_Ico.mp hb).2)

/-- A cutoff covering the cardinality suffices for ordinary admissibility. -/
theorem ordinaryAdmissible_of_avoids_through {A : Finset ℤ} {y : ℕ} (hcard : A.card ≤ y)
    (havoid : ∀ q ∈ Nat.primesLE y, ∃ b : ℤ, ∀ t ∈ A, ¬ Int.ModEq q t b) :
    OrdinaryAdmissible A := by
  intro q hq
  by_cases hqy : q ≤ y
  · exact havoid q (Nat.mem_primesLE.mpr ⟨hqy, hq⟩)
  · exact exists_missing_class_of_card_lt (hcard.trans_lt (lt_of_not_ge hqy))

variable {x n y p : ℕ} {a : ℤ}

/-- Cardinality version for the retained row, independent of its diameter. -/
theorem kept_ordinaryAdmissible_of_card_le (hfull : Nat.primesLE x ⊆ n.primeFactors)
    (hp : p ∈ middle x) (v d : ℕ → ℤ) (hcard : (keptIndices x n a (fresh x n y) v d p).card ≤ y) :
    OrdinaryAdmissible (keptIndices x n a (fresh x n y) v d p) :=
  ordinaryAdmissible_of_avoids_through hcard fun q hq =>
    ⟨indexBan n p v d q, kept_avoids_through hfull hp v d q hq⟩

private theorem kept_inside {Q : Finset ℕ} {v d : ℕ → ℤ} (row : RowFacts x n a p) :
    keptIndices x n a Q v d p ⊆ Icc (lo a p) (hi x a p) :=
  (filter_subset ..).trans row.inside

/-- Geometric cutoff: the entire signed index interval fits below the size budget. -/
theorem kept_ordinaryAdmissible (hfull : Nat.primesLE x ⊆ n.primeFactors)
    (hp : p ∈ middle x) (v d : ℕ → ℤ) (hy : (x : ℝ) ^ 2 / p + 1 ≤ y) :
    OrdinaryAdmissible (keptIndices x n a (fresh x n y) v d p) := by
  have row := rowFacts_of_installed a hfull hp
  have hs : hi x a p - lo a p < (y : ℤ) := by
    exact_mod_cast (show ((hi x a p - lo a p : ℤ) : ℝ) < y by linarith only [row.span, hy])
  apply kept_ordinaryAdmissible_of_card_le hfull hp v d
  refine (card_le_card (kept_inside row)).trans ?_
  rw [Int.card_Icc]
  omega

/-- Subtracting the left endpoint gives integer offsets with the same count.
At each prime the omitted class is translated by the very same amount. -/
theorem offsets_of_subset_Icc {A : Finset ℤ} {l r : ℤ} (hin : A ⊆ Icc l r)
    (hA : OrdinaryAdmissible A) :
    let B := A.image (· - l)
    B ⊆ Icc 0 (r - l) ∧ B.card = A.card ∧ OrdinaryAdmissible B := by
  refine ⟨?_, card_image_of_injective A sub_left_injective, ?_⟩
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    obtain ⟨hlt, htr⟩ := mem_Icc.mp (hin ht)
    exact mem_Icc.mpr ⟨sub_nonneg.mpr hlt, sub_le_sub_right htr _⟩
  · intro q hq
    obtain ⟨b, hb⟩ := hA q hq
    refine ⟨b - l, ?_⟩
    intro u hu he
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
    apply hb t ht
    simpa only [sub_add_cancel] using he.add_right l

/-- The whole retained row, without selecting a subinterval or discarding sites.
The strict span bound is on its *containing interval*. Cardinal estimates for
`A` therefore apply unchanged to the admissible tuple `B` of offsets. -/
theorem kept_whole_interval (hfull : Nat.primesLE x ⊆ n.primeFactors)
    (hp : p ∈ middle x) (v d : ℕ → ℤ) (hy : (x : ℝ) ^ 2 / p + 1 ≤ y) :
    let A := keptIndices x n a (fresh x n y) v d p
    let l := lo a p
    let r := hi x a p
    let B := A.image (· - l)
    A ⊆ Icc l r ∧ l ≤ r ∧ ((r - l : ℤ) : ℝ) < (x : ℝ) ^ 2 / p ∧ OrdinaryAdmissible A ∧
      B ⊆ Icc 0 (r - l) ∧ B.card = A.card ∧ OrdinaryAdmissible B := by
  have row := rowFacts_of_installed a hfull hp
  have hA := kept_ordinaryAdmissible (a := a) hfull hp v d hy
  exact ⟨kept_inside row, row.ordered, row.span, hA, offsets_of_subset_Icc (kept_inside row) hA⟩


end Erdos970.Research.OrdinaryTuple27
