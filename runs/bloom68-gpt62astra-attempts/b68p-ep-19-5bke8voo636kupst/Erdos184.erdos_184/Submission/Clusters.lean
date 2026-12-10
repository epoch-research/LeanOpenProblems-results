import Submission.Graph
import Submission.ClusterAux

/-! # Large cut-dense clusters in a graph of large minimum degree

Maximizing a finite partition score at density `c / 2` gives both a lower bound on
internal cuts and an upper bound on the density between different parts. Summing
the latter over the other parts forces each part to have more than `c * S.card / 2`
vertices. In particular no exceptional set needs to be redistributed.
-/

namespace EG

open Finset

private theorem large_of_merge_bound {S : Vert} {E : Edges} {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ v ∈ S, c * S.card ≤ (nb E S v).card) (P : Finpartition S)
    (hmerge : ∀ A ∈ P.parts, ∀ B ∈ P.parts, A ≠ B →
      (ec E A B : ℝ) ≤ c / 2 * A.card * B.card) {A : Vert} (hA : A ∈ P.parts) :
    c * S.card / 2 < A.card := by
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast (P.nonempty_of_mem_parts hA).card_pos
  have hlo : c * S.card * A.card ≤ (ec E A S : ℝ) := by
    have h := Finset.sum_le_sum (s := A) (fun v hv => hdeg v (P.subset hA hv))
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm (A.card : ℝ), ← Nat.cast_sum, ec] using h
  have hdiagNat : ec E A A ≤ A.card * A.card := calc
    _ ≤ ∑ _v ∈ A, A.card := Finset.sum_le_sum fun v _ => Finset.card_filter_le _ _
    _ = _ := by simp
  have hdiag : (ec E A A : ℝ) ≤ (A.card : ℝ) ^ 2 := by
    rw [pow_two]
    exact_mod_cast hdiagNat
  have hself : (ec E A A : ℝ) < c / 2 * A.card * A.card + (A.card : ℝ) ^ 2 :=
    hdiag.trans_lt (lt_add_of_pos_left _ (by positivity))
  -- Bound each block's contribution, paying the diagonal allowance only at `B = A`.
  let bound (B : Vert) := c / 2 * A.card * B.card + if B = A then (A.card : ℝ) ^ 2 else 0
  have hB (B : Vert) (hB : B ∈ P.parts) : (ec E A B : ℝ) ≤ bound B := by
    by_cases h : B = A
    · subst B; simpa [bound] using hself.le
    · simpa [bound, h] using hmerge A hA B hB (Ne.symm h)
  have hlt := Finset.sum_lt_sum hB ⟨A, hA, by simpa [bound] using hself⟩
  have hup : (ec E A S : ℝ) < c / 2 * A.card * S.card + (A.card : ℝ) ^ 2 := by
    simpa only [bound, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
      ClusterAux.sum_ec_parts, P.sum_card_parts, Finset.sum_ite_eq', if_pos hA] using hlt
  apply (mul_lt_mul_iff_left₀ ha).mp
  nlinarith only [hlo, hup]

/-- A stronger density `c / 2` and strict part-size bound. Only symmetry of the
edge representation is needed, not the absence of loops or edges outside `S`. -/
theorem clusters_half {S : Vert} {E : Edges} {c : ℝ} (hc : 0 < c)
    (hdeg : ∀ v ∈ S, c * S.card ≤ (nb E S v).card) (hS : S.Nonempty) :
    ∃ P : Finset Vert, (P : Set Vert).PairwiseDisjoint id ∧ P.biUnion id = S ∧
      (∀ A ∈ P, c * S.card / 2 < A.card ∧ CutDense E A (c / 2)) ∧ (P.card : ℝ) ≤ 2 / c := by
  obtain ⟨P, hdense, hmerge⟩ := ClusterAux.exists_stable E S (c / 2)
  have hsize (A : Vert) (hA : A ∈ P.parts) := large_of_merge_bound hc hdeg P hmerge hA
  refine ⟨P.parts, P.disjoint, P.biUnion_parts, fun A hA => ⟨hsize A hA, hdense A hA⟩, ?_⟩
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have h := Finset.sum_le_sum (s := P.parts) fun A hA => (hsize A hA).le
  rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, P.sum_card_parts] at h
  apply (le_div_iff₀ hc).mpr
  apply (mul_le_mul_iff_left₀ hn).mp
  nlinarith only [h]

/-- Every graph of minimum degree at least `c * S.card` has a partition into
large `c ^ 3 / 400`-cut-dense clusters, with at most `2 / c` parts. -/
theorem clusters {S : Vert} {E : Edges} {c : ℝ} (_hOn : On S E)
    (hc : 0 < c) (hc1 : c ≤ 1) (hdeg : ∀ v ∈ S, c * S.card ≤ (nb E S v).card)
    (hS : S.Nonempty) :
    ∃ P : Finset Vert, (P : Set Vert).PairwiseDisjoint id ∧ P.biUnion id = S ∧
      (∀ A ∈ P, c * S.card / 2 ≤ A.card ∧ CutDense E A (c ^ 3 / 400)) ∧
      (P.card : ℝ) ≤ 2 / c := by
  obtain ⟨P, hd, hu, hp, hn⟩ := clusters_half hc hdeg hS
  refine ⟨P, hd, hu, ?_, hn⟩
  have hpow : c ^ 3 ≤ c := by
    simpa using pow_le_pow_of_le_one hc.le hc1 (show 1 ≤ 3 by decide)
  have ha : c ^ 3 / 400 ≤ c / 2 := by linarith
  intro A hA
  refine ⟨(hp A hA).1.le, ?_⟩
  intro X hX
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans ((hp A hA).2 X hX)

end EG
