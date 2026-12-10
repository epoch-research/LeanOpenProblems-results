import Submission.Stage
import Submission.BuildStageAssemble

/-! Build the edge and vertex accounts of a degree window from its bag division. -/

namespace EG

/-- At all sufficiently large scales one uniform coefficient pays both Stage bills. -/
theorem buildStage : ∃ A Q : ℝ, 0 ≤ A ∧ ∀ {S E q}, Q ≤ q →
    ∀ (W : Window S E q), Nonempty (Stage W A) := by
  obtain ⟨C, Q, hC, hQ, localAcc⟩ := StageProof.bag_accounts
  refine ⟨2*C, Q, mul_nonneg (by norm_num) hC, ?_⟩
  intro S E q hq W
  have hq₀ := hQ.trans hq
  obtain ⟨R, J, a, high⟩ := StageProof.collect (q := q) (C := C) (m := q^3/2)
    W.bags W.div.edge_disjoint fun b hb ↦ localAcc hq b.1 b.2 (W.div.valid b hb)
      ((Nat.cast_le.mpr (W.div.small b hb)).trans W.order_small)
  rw [W.div.edge_cover] at a
  have hsum : (bagOrder W.bags : ℝ) ≤ 2 * W.T.card := by exact_mod_cast W.sum_small
  have hbill : C * (bagOrder W.bags : ℝ) ≤ (2*C) * W.T.card :=
    (mul_le_mul_of_nonneg_left hsum hC).trans_eq (by ring)
  refine ⟨⟨R, J, a.subR, a.subJ, ?_, a.paid.trans hbill, fun U hU ↦ (a.repair U hU).trans hbill, ?_⟩⟩
  · exact a.sizeJ.trans ((mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ q^3/2)).trans_eq (by ring))
  · intro x hx hxdeg
    obtain ⟨hxT, hxo⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨b, hb, _, _, hstar⟩ := W.div.whole_star hxT hxo
    have leBag : deg W.work x ≤ deg b.2 x := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨he, hxe⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hstar e he hxe, hxe⟩
    exact high b hb x (hxdeg.trans (Nat.cast_le.mpr leBag))

end EG
