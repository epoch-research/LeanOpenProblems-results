import FormalConjecturesUtil

/-!
# Counting determined affine lines

For a finite set of points, the determined lines meeting it in exactly `r` points
form a finite set, and their number times `r * (r - 1)` is at most `n * (n - 1)`.
The proof counts distinct ordered pairs: each such line uses `r * (r - 1)` pairs,
and two distinct points determine at most one line.

In particular, a four-point line uses twelve ordered pairs (six unordered pairs).
No restriction on the number of collinear points is needed. This is an elementary
counting bound, not an asymptotic or little-o result.

`countedLines ℝ r S` uses the same defining expression as
`Erdos101.linesWithPointsFor r S`, so the finiteness and counting lemmas below can
be applied to that definition by `change` or by unfolding the two definitions.
This file deliberately does not import `Submission.Spec`.
-/

namespace LineCounting

open scoped Affine

variable (𝕜 : Type*) {V P : Type*}
variable [DivisionRing 𝕜] [AddCommGroup V] [Module 𝕜 V] [AffineSpace V P]

/-- The determined affine lines containing exactly `r` points of `S`. -/
noncomputable def countedLines (r : ℕ) (S : Set P) : Set (AffineSubspace 𝕜 P) :=
  let determinedLines := { affineSpan 𝕜 {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determinedLines | ((L : Set P) ∩ S).ncard = r }

/-- Membership in the counted family, without set-builder notation. -/
theorem mem_countedLines (r : ℕ) (S : Set P) (L : AffineSubspace 𝕜 P) :
    L ∈ countedLines 𝕜 r S ↔
      (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan 𝕜 {p, q} = L) ∧
        ((L : Set P) ∩ S).ncard = r := by
  simp only [countedLines, Set.mem_ofPred_eq, exists_prop]

/-- Finiteness follows by taking the image of the finite set of pairs of points. -/
theorem countedLines_finite (r : ℕ) (S : Set P) (hS : S.Finite) :
    (countedLines 𝕜 r S).Finite := by
  apply ((hS.prod hS).image (fun pq : P × P => affineSpan 𝕜 {pq.1, pq.2})).subset
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

variable {𝕜}

/-- Any two distinct points of a counted line span that line. -/
theorem span_pair_eq_of_mem_countedLines {r : ℕ} {S : Set P}
    {L : AffineSubspace 𝕜 P} (hL : L ∈ countedLines 𝕜 r S)
    {p q : P} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    affineSpan 𝕜 {p, q} = L := by
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩ := hL
  have hcol : Collinear 𝕜 (affineSpan 𝕜 {a, b} : Set P) := by
    rw [Collinear, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
      direction_affineSpan]
    exact collinear_pair 𝕜 a b
  simpa only [AffineSubspace.affineSpan_coe] using hcol.affineSpan_eq_of_ne hp hq hpq

/-- Two counted lines containing the same distinct pair are equal. -/
theorem eq_of_common_pair {r t : ℕ} {S T : Set P} {L M : AffineSubspace 𝕜 P}
    (hL : L ∈ countedLines 𝕜 r S) (hM : M ∈ countedLines 𝕜 t T)
    {p q : P} (hpL : p ∈ L) (hqL : q ∈ L) (hpM : p ∈ M) (hqM : q ∈ M)
    (hpq : p ≠ q) : L = M :=
  (span_pair_eq_of_mem_countedLines hL hpL hqL hpq).symm.trans
    (span_pair_eq_of_mem_countedLines hM hpM hqM hpq)

variable (𝕜)

/-- Count distinct ordered pairs on each line. Their pair sets are disjoint and
are all contained in the `n * (n - 1)` distinct ordered pairs from `S`. -/
theorem countedLines_pair_bound (r : ℕ) (S : Set P) (hS : S.Finite) :
    (r * (r - 1)) * (countedLines 𝕜 r S).ncard ≤ S.ncard * (S.ncard - 1) := by
  classical
  let hLines := countedLines_finite 𝕜 r S hS
  let points (L : AffineSubspace 𝕜 P) : Finset P :=
    (hS.subset (Set.inter_subset_right (s := (L : Set P)))).toFinset
  let pairs (L : AffineSubspace 𝕜 P) := (points L).offDiag
  have mem_points (L : AffineSubspace 𝕜 P) (p : P) :
      p ∈ points L ↔ p ∈ L ∧ p ∈ S := by
    simp [points]
  have card_pairs (L : AffineSubspace 𝕜 P) (hL : L ∈ hLines.toFinset) :
      (pairs L).card = r * (r - 1) := by
    have hc : (points L).card = r := by
      rw [← Set.ncard_eq_toFinset_card ((L : Set P) ∩ S)
        (hS.subset Set.inter_subset_right)]
      exact ((mem_countedLines 𝕜 r S L).mp (hLines.mem_toFinset.mp hL)).2
    change (points L).offDiag.card = _
    rw [Finset.offDiag_card, hc, Nat.mul_sub_one]
  have disjoint_pairs : (hLines.toFinset : Set (AffineSubspace 𝕜 P)).PairwiseDisjoint
      pairs := by
    intro L hL M hM hLM
    apply Finset.disjoint_left.mpr
    intro pq hpL hpM
    rcases Finset.mem_offDiag.mp hpL with ⟨hpL, hqL, hpq⟩
    rcases Finset.mem_offDiag.mp hpM with ⟨hpM, hqM, _⟩
    exact hLM (eq_of_common_pair (hLines.mem_toFinset.mp hL) (hLines.mem_toFinset.mp hM)
      ((mem_points L pq.1).mp hpL).1 ((mem_points L pq.2).mp hqL).1
      ((mem_points M pq.1).mp hpM).1 ((mem_points M pq.2).mp hqM).1 hpq)
  have subset_pairs : hLines.toFinset.biUnion pairs ⊆ hS.toFinset.offDiag := by
    intro pq hpq
    obtain ⟨L, hL, hpq⟩ := Finset.mem_biUnion.mp hpq
    rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
    exact Finset.mem_offDiag.mpr
      ⟨hS.mem_toFinset.mpr ((mem_points L pq.1).mp hp).2,
        hS.mem_toFinset.mpr ((mem_points L pq.2).mp hq).2, hne⟩
  calc
    (r * (r - 1)) * (countedLines 𝕜 r S).ncard =
        (hLines.toFinset.biUnion pairs).card := by
      rw [Finset.card_biUnion disjoint_pairs, Finset.sum_const_nat card_pairs,
        ← Set.ncard_eq_toFinset_card _ hLines, Nat.mul_comm]
    _ ≤ hS.toFinset.offDiag.card := Finset.card_le_card subset_pairs
    _ = S.ncard * (S.ncard - 1) := by
      rw [Finset.offDiag_card, ← Set.ncard_eq_toFinset_card _ hS, Nat.mul_sub_one]

/-- Twelve distinct ordered pairs per four-point line. -/
theorem four_point_line_bound (S : Set P) (hS : S.Finite) :
    12 * (countedLines 𝕜 4 S).ncard ≤ S.ncard * (S.ncard - 1) := by
  simpa using countedLines_pair_bound 𝕜 4 S hS

/-- A weaker square bound, as a direct corollary of the sharp pair bound. -/
theorem four_point_line_bound_square (S : Set P) (hS : S.Finite) :
    12 * (countedLines 𝕜 4 S).ncard ≤ S.ncard ^ 2 := by
  calc
    _ ≤ S.ncard * (S.ncard - 1) := four_point_line_bound 𝕜 S hS
    _ ≤ S.ncard * S.ncard := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = S.ncard ^ 2 := (pow_two _).symm

end LineCounting
