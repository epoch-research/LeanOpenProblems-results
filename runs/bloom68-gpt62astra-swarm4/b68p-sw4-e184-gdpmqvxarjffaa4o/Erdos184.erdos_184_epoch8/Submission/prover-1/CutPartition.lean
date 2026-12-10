import Submission.CutDefs

/-!
# A partition into large cut-dense parts

Maximize the sum of `cut G C C - d * |C|²` over the parts of a partition of `S`.
Splitting a part gives a lower bound on its internal cuts, while merging two parts
bounds the cut between them from above. The latter bound and the ambient minimum
degree imply the size bound in `EG.cutDensePartition`.
-/

namespace EG

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma cut_eq_sum_degreeOn (A B : Finset V) :
    cut G A B = ∑ u ∈ A, degreeOn G B u := by
  simp only [cut, degreeOn, Rel.interedges, card_filter, sum_product]

omit [DecidableEq V] in
private lemma cut_swap (A B : Finset V) : cut G A B = cut G B A := by
  have := G.symm
  exact Rel.card_interedges_comm (r := G.Adj) A B

private lemma cut_union_left {A B : Finset V} (h : Disjoint A B) (D : Finset V) :
    cut G (A ∪ B) D = cut G A D + cut G B D := by
  simp only [cut_eq_sum_degreeOn, sum_union h]

private lemma cut_union_right {A B : Finset V} (h : Disjoint A B) (D : Finset V) :
    cut G D (A ∪ B) = cut G D A + cut G D B := by
  rw [cut_swap G D (A ∪ B), cut_union_left G h, cut_swap G A D, cut_swap G B D]

private noncomputable def partWeight (d : ℝ) (C : Finset V) : ℝ :=
  (cut G C C : ℝ) - d * (C.card : ℝ) ^ 2

omit [DecidableEq V] in
private lemma partWeight_empty (d : ℝ) : partWeight G d ∅ = 0 := by
  simp [partWeight, cut]

private lemma partWeight_union (d : ℝ) {A B : Finset V} (hab : Disjoint A B) :
    partWeight G d (A ∪ B) = partWeight G d A + partWeight G d B +
      2 * ((cut G A B : ℝ) - d * A.card * B.card) := by
  unfold partWeight
  rw [cut_union_left G hab, cut_union_right G hab A, cut_union_right G hab B,
    cut_swap G B A, card_union_of_disjoint hab]
  push_cast
  ring

/-- At a maximizing partition, replacing any subfamily by a partition of the
same union cannot raise the local sum. Empty sets in the replacement are harmless. -/
private lemma replacement_le {S : Finset V} {P : Finpartition S} {w : Finset V → ℝ}
    (hw : w ∅ = 0)
    (hP : ∀ Q : Finpartition S, (∑ C ∈ Q.parts, w C) ≤ ∑ C ∈ P.parts, w C)
    {I J : Finset (Finset V)} (hI : I ⊆ P.parts) (hJ : J.SupIndep id)
    (hs : J.sup id = I.sup id) : (∑ C ∈ J, w C) ≤ ∑ C ∈ I, w C := by
  let R := P.parts \ I
  have hR : R ⊆ P.parts := sdiff_subset
  have hd : Disjoint (J.sup id) (R.sup id) :=
    hs ▸ P.supIndep.disjoint_sup_sup hI hR disjoint_sdiff
  have hJR : Disjoint J R := by
    refine disjoint_left.mpr fun C hCJ hCR ↦ P.ne_bot (hR hCR) ?_
    exact disjoint_self.mp (hd.mono (le_sup (f := id) hCJ) (le_sup (f := id) hCR))
  let Q : Finpartition S := Finpartition.ofErase (J ∪ R) (hJ.union (P.supIndep.subset hR) hd)
    (by rw [sup_union, hs, ← sup_union, show I ∪ R = P.parts from union_sdiff_of_subset hI,
            P.sup_parts])
  have h := hP Q
  change (∑ C ∈ (J ∪ R).erase ∅, w C) ≤ _ at h
  rw [sum_erase _ hw, sum_union hJR] at h
  have hold : (∑ C ∈ R, w C) + (∑ C ∈ I, w C) = ∑ C ∈ P.parts, w C := sum_sdiff hI
  linarith only [h, hold]

/-- The maximizing partition is internally cut-dense and every pair of distinct
parts has cut density at most `d`. No sign condition on `d` is needed here. -/
theorem cutDensePartition_sparseCuts (S : Finset V) (d : ℝ) :
    ∃ P : Finpartition S, (∀ C ∈ P.parts, CutDense G C d) ∧
      ∀ C ∈ P.parts, ∀ D ∈ P.parts, C ≠ D → (cut G C D : ℝ) ≤ d * C.card * D.card := by
  obtain ⟨P, hP⟩ := Finite.exists_max (fun Q : Finpartition S ↦ ∑ C ∈ Q.parts, partWeight G d C)
  refine ⟨P, ?_, ?_⟩
  · intro C hC A hA
    let B := C \ A
    have hab : Disjoint A B := disjoint_sdiff
    have hu : A ∪ B = C := union_sdiff_of_subset hA
    have hne : A ≠ B := by
      intro he
      have hz : A = ∅ := hab.eq_bot_of_le he.le
      exact P.ne_empty hC (by rw [← hu, ← he, union_self, hz])
    have h := replacement_le (partWeight_empty G d) hP (singleton_subset_iff.mpr hC)
      ((supIndep_pair (f := id) hne).mpr hab)
      (by simpa only [sup_insert, sup_singleton, id_eq, sup_eq_union] using hu)
    rw [sum_pair hne, sum_singleton] at h
    have hw := partWeight_union G d hab
    rw [hu] at hw
    change d * (A.card : ℝ) * B.card ≤ cut G A B
    linarith only [h, hw]
  · intro C hC D hD hne
    have hCD : ({C, D} : Finset _) ⊆ P.parts := insert_subset hC (singleton_subset_iff.mpr hD)
    have h := replacement_le (partWeight_empty G d) hP hCD (supIndep_singleton (C ∪ D) id)
      (by simp only [sup_insert, sup_singleton, id_eq, sup_eq_union])
    rw [sum_singleton, sum_pair hne] at h
    have hw := partWeight_union G d (show Disjoint C D from P.disjoint hC hD hne)
    linarith only [h, hw]

/-- If every vertex of `S` has at least `k` neighbors in `S`, there is a
partition into `d`-cut-dense parts of size at least `k - d * S.card`. -/
theorem cutDensePartition (S : Finset V) (d k : ℝ) (hd : 0 ≤ d)
    (hdeg : ∀ u ∈ S, k ≤ degreeOn G S u) :
    ∃ P : Finpartition S, ∀ C ∈ P.parts, CutDense G C d ∧ k - d * S.card ≤ C.card := by
  obtain ⟨P, hdense, hcross⟩ := cutDensePartition_sparseCuts G S d
  refine ⟨P, fun C hC ↦ ⟨hdense C hC, ?_⟩⟩
  have hsizes : (∑ D ∈ P.parts, (D.card : ℝ)) = S.card := by exact_mod_cast P.sum_card_parts
  have hout : (∑ D ∈ P.parts.erase C, (cut G C D : ℝ)) ≤ d * C.card * S.card := calc
    _ ≤ ∑ D ∈ P.parts.erase C, d * C.card * D.card := sum_le_sum fun D hD ↦
      hcross C hC D (mem_of_mem_erase hD) (mem_erase.mp hD).1.symm
    _ = d * C.card * ∑ D ∈ P.parts.erase C, (D.card : ℝ) := (mul_sum ..).symm
    _ ≤ d * C.card * S.card := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← hsizes]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset ..) fun D _ _ ↦ Nat.cast_nonneg _
  have hin : (cut G C C : ℝ) ≤ (C.card : ℝ) * C.card := by
    exact_mod_cast Rel.card_interedges_le_mul G.Adj C C
  have htot : (C.card : ℝ) * k ≤ (C.card : ℝ) * C.card + d * C.card * S.card := calc
    _ = ∑ _u ∈ C, k := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ C, (degreeOn G S u : ℝ) := sum_le_sum fun u hu ↦ hdeg u (P.subset hC hu)
    _ = (cut G C S : ℝ) := by exact_mod_cast (cut_eq_sum_degreeOn G C S).symm
    _ = ∑ D ∈ P.parts, (cut G C D : ℝ) := by
      exact_mod_cast Rel.card_interedges_finpartition_right G.Adj C P
    _ = (cut G C C : ℝ) + ∑ D ∈ P.parts.erase C, (cut G C D : ℝ) := (add_sum_erase _ _ hC).symm
    _ ≤ _ := add_le_add hin hout
  have hpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr (P.nonempty_of_mem_parts hC).card_pos
  apply (mul_le_mul_iff_right₀ hpos).mp
  linarith only [htot]

/-- Count form of `cutDensePartition`: when the size lower bound is positive,
it gives an upper bound on the number of parts by division. -/
theorem cutDensePartition_with_count (S : Finset V) (d k : ℝ) (hd : 0 ≤ d)
    (hdeg : ∀ u ∈ S, k ≤ degreeOn G S u) :
    ∃ P : Finpartition S, ((P.parts.card : ℝ) * (k - d * S.card) ≤ S.card) ∧
      ∀ C ∈ P.parts, CutDense G C d ∧ k - d * S.card ≤ C.card := by
  obtain ⟨P, hP⟩ := cutDensePartition G S d k hd hdeg
  refine ⟨P, ?_, hP⟩
  calc
    _ = ∑ _C ∈ P.parts, (k - d * S.card) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ C ∈ P.parts, (C.card : ℝ) := sum_le_sum fun C hC ↦ (hP C hC).2
    _ = _ := by exact_mod_cast P.sum_card_parts

end EG
