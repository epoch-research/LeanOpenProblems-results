import Submission.E184.Frame
import Submission.E184.Scales

/-! # Partial cycle packings with deferred incidence at routing cores -/

namespace Erdos184.EG
open scoped Classical
variable {V : Type*} [DecidableEq V]

/-- The recursive domains are mutually vertex-disjoint; peeled cycles are never put
back, even when some of their vertices move to the exceptional set. -/
structure SparseOut (E : ESet V) (U : Finset V) where
  parts : Finset (Finset V)
  sep : Finset V
  paid : ESet V
  charge : ℕ
  parts_disj : (parts : Set (Finset V)).PairwiseDisjoint id
  sep_sub : sep ⊆ U
  parts_sub : ∀ p ∈ parts, p ⊆ U \ sep
  half : ∀ p ∈ parts, 2*p.card ≤ U.card
  paid_sub : paid ⊆ E
  cost : Cost paid charge
  bill : (charge : ℝ) ≤ (U.card : ℝ) / (Scales.l U.card + (1 : ℝ))^2
  sep_bill : 2*(sep.card : ℝ) ≤ (U.card : ℝ) / (Scales.l U.card + (1 : ℝ))^2
  cover : ∀ e ∈ E \ paid, ¬ Hits e sep → ∃ p ∈ parts, e ∈ within (E \ paid) p

/-- A partial packing: all unpaid edges are either deferred spokes or hit the final
exception domain. Future assembly consumes only available bank reserve edges. -/
structure PlanData (E : ESet V) (U : Finset V) (K H : ℕ) where
  banks : Finset (Bank V)
  phase : V → ℕ
  Z : Finset V
  paid : ESet V
  bill : ℕ
  phase_le : ∀ v ∈ U, phase v ≤ Scales.rankNat U.card
  zone : (banks : Set (Bank V)).PairwiseDisjoint Bank.zone
  zone_level : ∀ b ∈ banks, ∀ v ∈ b.zone, phase v = b.level
  row_level : ∀ b ∈ banks, ∀ r ∈ b.rows, phase r < b.level
  zone_sub : ∀ b ∈ banks, b.zone ⊆ U
  rows_sub : ∀ b ∈ banks, b.rows ⊆ U
  reserve_on : ∀ b ∈ banks, On b.reserve b.zone
  available : ∀ b ∈ banks, b.spokes ∪ b.reserve ⊆ E
  z_sub : Z ⊆ U
  paid_sub : paid ⊆ E
  no_reserved : ∀ b ∈ banks, Disjoint paid (b.spokes ∪ b.reserve)
  cost : Cost paid bill
  cover : ∀ e ∈ E, e ∉ paid → (∀ b ∈ banks, e ∉ b.spokes) → Hits e Z
  bill_le : (bill : ℝ) ≤ (K : ℝ) * U.card + Scales.P U.card
  level_sum : ∑ b ∈ banks, b.level ≤ U.card
  shrink : 2*(Z.card : ℝ) ≤ Scales.P U.card + 2*(H : ℝ)*(U.card-Z.card : ℝ)

end Erdos184.EG
