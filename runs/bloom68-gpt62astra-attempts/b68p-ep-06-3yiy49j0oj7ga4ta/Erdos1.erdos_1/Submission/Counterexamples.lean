import Submission.NetCard
import Submission.NetFamily
import Submission.NetFlow
import Submission.GroupTransfer.Transfer

/-! # From decision networks to integer counterexamples

For `m` vertices the quotient group costs exactly `2^m` times the root's
miss probability. Two successive copies on the right branch make that
probability tend to zero. A conserved-flow argument gives injectivity on
subsets of equal cardinality. Mixed-radix buffers then remove the restriction
on cardinality without losing the vanishing normalized bound.
-/

namespace Erdos1.Rotor

/-- Balanced group codes whose relative group orders are arbitrarily small. -/
theorem smallSeeds : GroupTransfer.ArbitrarilySmallSeeds.{0} := by
  classical
  intro δ hδ
  obtain ⟨m, D, hp, hδ'⟩ := exists_net δ hδ
  have hc := D.card_group hp
  have hpos : 0 < (Nat.card D.Group : ℚ) := by
    rw [hc]
    exact mul_pos (by positivity) (sub_pos.mpr hp)
  let : Finite D.Group := Nat.finite_of_card_ne_zero (Nat.ne_of_gt (by exact_mod_cast hpos))
  let : Fintype D.Group := Fintype.ofFinite _
  refine ⟨m, D.Group, inferInstance, inferInstance, D.label, D.noBalanced, ?_⟩
  rw [← Nat.card_eq_fintype_card]
  have hc' : (Nat.card D.Group : ℝ) = (2 : ℝ)^m * (1 - (D.prob D.root : ℝ)) := by
    exact_mod_cast hc
  rwa [hc', mul_div_cancel_left₀ _ (by positivity : (2 : ℝ)^m ≠ 0)]

/-- Positive integer sets with distinct subset sums and arbitrarily small
`N / 2 ^ A.card`. -/
theorem counterexamples (ε : ℝ) (hε : 0 < ε) : ∃ (N : ℕ) (A : Finset ℕ),
    GroupTransfer.IsSumDistinctSet A N ∧ N ≠ 0 ∧ A.Nonempty ∧ (N:ℝ)/2^A.card < ε :=
  GroupTransfer.vanishing_transfer smallSeeds ε hε

end Erdos1.Rotor
