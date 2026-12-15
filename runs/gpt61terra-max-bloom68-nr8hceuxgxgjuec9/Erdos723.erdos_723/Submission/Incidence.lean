import FormalConjecturesUtil

/-!
Incidence-algebra consequences for the exact plane notion in Erdos 723.
This file does not import `Submission.Spec` or any form of the conjecture.
-/

open Configuration Matrix Finset

namespace Erdos723IncidenceResearch

variable {P L R : Type} [Membership P L] [Fintype P] [Fintype L]
variable [ProjectivePlane P L]

noncomputable def incidence (R : Type) [Zero R] [One R] : Matrix P L R := by
  classical
  exact fun p l => if p ∈ l then 1 else 0

open Classical in
lemma lines_through (p : P) :
    (Finset.univ.filter fun l : L => p ∈ l).card = ProjectivePlane.order P L + 1 := by
  classical
  have h := ProjectivePlane.lineCount_eq L p
  simpa only [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using h

open Classical in
omit [Fintype P] in
lemma common_lines (p q : P) (hpq : p ≠ q) :
    (Finset.univ.filter fun l : L => p ∈ l ∧ q ∈ l).card = 1 := by
  classical
  apply Finset.card_eq_one_iff_existsUnique.mpr
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    HasLines.existsUnique_line P L p q hpq

open Classical in
lemma gram_entry [CommSemiring R] (p q : P) :
    ((incidence (P := P) (L := L) R) * (incidence (P := P) (L := L) R)ᵀ) p q =
      if p = q then (ProjectivePlane.order P L : R) + 1 else 1 := by
  classical
  have hm (l : L) : incidence (P := P) (L := L) R p l *
      incidence (P := P) (L := L) R q l = if p ∈ l ∧ q ∈ l then 1 else 0 := by
    simp only [incidence]
    split_ifs <;> simp_all
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hm, Finset.sum_boole]
  by_cases hpq : p = q
  · subst q
    simp only [and_self, if_true, lines_through, Nat.cast_add, Nat.cast_one]
  · simp [hpq, common_lines p q hpq]

lemma incidence_row_sum [CommSemiring R] (p : P) :
    (∑ l : L, incidence (P := P) (L := L) R p l) =
      (ProjectivePlane.order P L : R) + 1 := by
  classical
  simp [incidence, lines_through, Nat.cast_add]

lemma incidence_col_sum [CommSemiring R] (l : L) :
    (∑ p : P, incidence (P := P) (L := L) R p l) =
      (ProjectivePlane.order P L : R) + 1 := by
  classical
  have h := ProjectivePlane.pointCount_eq P l
  have hc : (Finset.univ.filter fun p : P => p ∈ l).card =
      ProjectivePlane.order P L + 1 := by
    simpa only [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using h
  simp [incidence, hc, Nat.cast_add]

open Classical in
lemma gram_matrix [CommSemiring R] :
    (incidence (P := P) (L := L) R) * (incidence (P := P) (L := L) R)ᵀ =
      (ProjectivePlane.order P L : R) • (1 : Matrix P P R) +
        Matrix.of (fun _ _ => 1) := by
  classical
  ext p q
  simp only [gram_entry, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]
  by_cases h : p = q
  · subst q; simp
  · simp [h]

open Classical in
lemma dual_gram_entry [CommSemiring R] (l m : L) :
    ((incidence (P := P) (L := L) R)ᵀ * (incidence (P := P) (L := L) R)) l m =
      if l = m then (ProjectivePlane.order P L : R) + 1 else 1 := by
  classical
  have h := gram_entry (P := Dual L) (L := Dual P) (R := R) l m
  simp only [Matrix.mul_apply, Matrix.transpose_apply, incidence] at h ⊢
  rw [ProjectivePlane.Dual.order P L] at h
  exact h

section RankBounds
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

omit [Fintype I] in
lemma matrix_rank_add_le (A B : Matrix I J K) :
    (A + B).rank ≤ A.rank + B.rank := by
  classical
  rw [Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype I] in
lemma allones_rank_le_one :
    (Matrix.of (fun (_ : I) (_ : J) => (1 : K))).rank ≤ 1 := by
  classical
  let U : Matrix I (Fin 1) K := Matrix.of fun _ _ => 1
  let V : Matrix (Fin 1) J K := Matrix.of fun _ _ => 1
  have h : U * V = Matrix.of (fun (_ : I) (_ : J) => (1 : K)) := by
    ext i j
    simp [U, V, Matrix.mul_apply]
  rw [← h]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using Matrix.rank_le_card_width U)

lemma gram_rank_bound (A : Matrix I J K)
    (hgram : ∀ i j : I, (∑ k : J, A i k * A j k) = 1)
    (hrow : ∀ i : I, (∑ k : J, A i k) = 1)
    (hcard : (Fintype.card J : K) = 1) :
    2 * A.rank ≤ Fintype.card J + 2 := by
  classical
  let T : Matrix I J K := Matrix.of (fun _ _ => 1)
  let B := A - T
  have hBT : B * Bᵀ = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, B,
      Matrix.sub_apply, T, Matrix.of_apply]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_one, one_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hgram, hrow, hrow, hcard]
    ring
  have hb := Matrix.rank_add_rank_le_card_of_mul_eq_zero hBT
  rw [Matrix.rank_transpose] at hb
  have hsub : A.rank ≤ B.rank + 1 := by
    have h := matrix_rank_add_le B T
    have hBTadd : B + T = A := sub_add_cancel A T
    rw [hBTadd] at h
    have hT : T.rank ≤ 1 := allones_rank_le_one (I := I) (J := J) (K := K)
    exact h.trans (Nat.add_le_add_left hT _)
  omega

end RankBounds

/-- Klemm's elementary incidence-code bound, proved for the exact plane axioms. -/
theorem incidence_rank_upper (K : Type) [Field K]
    (hord : (ProjectivePlane.order P L : K) = 0) :
    2 * (incidence (P := P) (L := L) K).rank ≤
      ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 2 := by
  classical
  let A := incidence (P := P) (L := L) K
  have hg : ∀ p q : P, (∑ l : L, A p l * A q l) = 1 := by
    intro p q
    have h := gram_entry (P := P) (L := L) (R := K) p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hord, zero_add, ite_self] at h
    exact h
  have hr : ∀ p : P, (∑ l : L, A p l) = 1 := by
    intro p
    have h := incidence_row_sum (P := P) (L := L) (R := K) p
    simpa only [hord, zero_add] using h
  have hc : (Fintype.card L : K) = 1 := by
    rw [ProjectivePlane.card_lines P L]
    simp [hord]
  have hb := gram_rank_bound A hg hr hc
  dsimp [A] at hb
  rw [ProjectivePlane.card_lines P L] at hb
  have heven : Even (ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L) := by
    have h := Nat.even_mul_succ_self (ProjectivePlane.order P L)
    simpa [pow_two, mul_add] using h
  obtain ⟨k, hk⟩ := heven
  omega


end Erdos723IncidenceResearch
