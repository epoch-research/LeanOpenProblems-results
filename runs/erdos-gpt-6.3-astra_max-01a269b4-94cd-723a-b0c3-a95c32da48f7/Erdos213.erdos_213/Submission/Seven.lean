import Submission.Certificate

/-! # The conjectured configurations for sizes at most seven -/

namespace Erdos213

/-- Take a subset of the same configuration. -/
theorem Erdos213For.mono {m n : ℕ} (h : Erdos213For n) (hmn : m ≤ n) : Erdos213For m := by
  obtain ⟨S, hfin, hcard, hline, hcircle, hint⟩ := h
  rw [Set.ncard_eq_toFinset_card S hfin] at hcard
  obtain ⟨T, hsub, hsize⟩ := Finset.exists_subset_card_eq (hmn.trans hcard.ge)
  have ht : (T : Set _) ⊆ S := fun _ h => (hfin.mem_toFinset).mp (hsub h)
  exact ⟨T, T.finite_toSet, (Set.ncard_coe_finset T).trans hsize,
    Set.Triplewise.mono ht hline, fun Q hQ => hcircle Q ⟨hQ.1.trans ht, hQ.2⟩, hint.mono ht⟩

/-- Distance table from Kurz, Noll, Rathbun, and Simmons,
    *Constructing 7-clusters*, arXiv:1312.2318, section 2. -/
def sevenTable : Fin 7 → Fin 7 → ℤ := ![
  ![0, 327990000, 266765200, 245336520, 244343125, 204665760, 200158000],
  ![327990000, 0, 148688800, 148251480, 87416875, 139067760, 178292000],
  ![266765200, 148688800, 0, 223470520, 97162325, 79592240, 222024000],
  ![245336520, 148251480, 223470520, 0, 127563605, 156123240, 46658680],
  ![244343125, 87416875, 97162325, 127563605, 0, 53249365, 133911125],
  ![204665760, 139067760, 79592240, 156123240, 53249365, 0, 146199440],
  ![200158000, 178292000, 222024000, 46658680, 133911125, 146199440, 0]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma sevenTable_good : DistanceTable.Good sevenTable 0 1 2 := by
  unfold DistanceTable.Good DistanceTable.checkRank
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem erdos213For_seven : Erdos213For 7 := DistanceTable.sufficient sevenTable_good

theorem erdos213For_le_seven {n : ℕ} (hn : n ≤ 7) : Erdos213For n :=
  erdos213For_seven.mono hn

end Erdos213
