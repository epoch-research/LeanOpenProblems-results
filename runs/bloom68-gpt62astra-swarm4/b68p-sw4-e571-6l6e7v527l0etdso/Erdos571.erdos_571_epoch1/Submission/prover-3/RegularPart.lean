import FormalConjecturesUtil

/-!
# Capturing interedges in a small vertex set

Among the parts of an equipartition of `S`, choose one receiving the most interedges from `H`.
Adjoining that part to `H` makes those interedges internal.
-/

namespace Erdos571.Regular

/-- A small subset of `S` captures at least a `1 / B` fraction of the interedges from `H` to `S`. -/
theorem choose_small_set {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S H : Finset V) (hH : H ⊆ S) (B : ℕ) (hB : 0 < B) (hBS : B ≤ S.card)
    (hHcard : (H.card : ℝ) ≤ (S.card : ℝ) / B) :
    ∃ U ⊆ S, (U.card : ℝ) ≤ 3 * S.card / B ∧
      ((G.interedges H S).card : ℝ) ≤ B * ((G.interedges U U).card : ℝ) := by
  obtain ⟨P, hP, hparts⟩ := Finpartition.exists_equipartition_card_eq S hB.ne' hBS
  let e (K : Finset V) := (G.interedges H K).card
  obtain ⟨J, hJ, hmax⟩ := P.parts.exists_max_image e (Finset.card_pos.mp (hB.trans_eq hparts.symm))
  have hedge : (G.interedges H S).card ≤ B * e J := calc
    (G.interedges H S).card = ∑ K ∈ P.parts, e K := Rel.card_interedges_finpartition_right G.Adj H P
    _ ≤ P.parts.card • e J := P.parts.sum_le_card_nsmul e (e J) hmax
    _ = B * e J := by rw [hparts, Nat.nsmul_eq_mul]
  refine ⟨H ∪ J, Finset.union_subset hH (P.le hJ), ?_, ?_⟩
  · have hJnat : J.card ≤ S.card / B + 1 := by
      simpa only [hparts] using hP.card_part_le_average_add_one hJ
    have hJcard : (J.card : ℝ) ≤ (S.card : ℝ) / B + 1 := calc
      _ ≤ ((S.card / B : ℕ) : ℝ) + 1 := by exact_mod_cast hJnat
      _ ≤ _ := add_le_add Nat.cast_div_le le_rfl
    have havg : (1 : ℝ) ≤ (S.card : ℝ) / B :=
      (one_le_div (Nat.cast_pos.mpr hB)).mpr (Nat.cast_le.mpr hBS)
    calc
      ((H ∪ J).card : ℝ) ≤ H.card + (J.card : ℝ) := by exact_mod_cast Finset.card_union_le H J
      _ ≤ _ := by
        rw [mul_div_assoc]
        linarith only [hHcard, hJcard, havg]
  · have hmono : e J ≤ (G.interedges (H ∪ J) (H ∪ J)).card :=
      Finset.card_le_card (G.interedges_mono Finset.subset_union_left Finset.subset_union_right)
    exact_mod_cast hedge.trans (Nat.mul_le_mul_left B hmono)

end Erdos571.Regular
