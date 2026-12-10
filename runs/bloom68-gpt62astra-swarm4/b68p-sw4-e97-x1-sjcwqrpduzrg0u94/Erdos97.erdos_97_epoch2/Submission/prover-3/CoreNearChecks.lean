import Submission.CoreNearData

/-! # Finite integer checks for exposure

Central competitors are ordered by increasing ordinate. Each adjacent pair
certifies both of its endpoint slopes. For the two noncentral copies and the
end comparisons it suffices to check the two extreme slopes (affine dependence).
-/
namespace E97Core.Near
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem witnesses : ∀ b : Row, order (rank b) = b ∧
    |slopeI b| * 250000 ≤ K ∧ slopeI 336 ≤ slopeI b ∧ slopeI b ≤ slopeI 165 := by decide +kernel

theorem centerSmall : ∀ b : Row, |(localI b).1| ≤ K ∧ |(localI b).2| ≤ K := by decide +kernel

theorem consecutive : ∀ i : Fin 336,
    let a := order i.castSucc
    let c := order i.succ
    slopeI a < slopeI c ∧ Gap a 0 c 0 a ∧ Gap c 0 a 0 c := by decide +kernel

theorem left0 : ∀ c : Row, Gap 336 (-1) c 0 336 ∧ Gap 165 (-1) c 0 336 := by decide +kernel
theorem right0 : ∀ c : Row, Gap 336 1 c 0 165 ∧ Gap 165 1 c 0 165 := by decide +kernel
theorem left1 : ∀ c : Row, Gap 336 (-2) c (-1) c ∧ Gap 165 (-2) c (-1) c := by decide +kernel
theorem right1 : ∀ c : Row, Gap 336 2 c 1 c ∧ Gap 165 2 c 1 c := by decide +kernel

end E97Core.Near
