import Submission.E126Interfaces
import Submission.E126PairLog

/-! Finite nested residue data used to construct the signed laminar Gram certificate. -/

namespace E126Architecture
open Finset

noncomputable def commonLevelCount {I : Type*} (H : ℕ) (r : ℕ → I → I → Prop)
    (i j : I) : ℕ := by
  classical
  exact ((Finset.range (H + 1)).filter (fun h ↦ 0 < h ∧ r h i j)).card

/-- A finite nested residue system. Every field is established from arithmetic in
`E126PrimeResidues`; this structure contains no assertion of existence. -/
structure ThresholdData {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
    (F : I → I → ℝ) where
  height : P → ℕ
  rel : P → ℕ → I → I → Prop
  rel_equiv : ∀ p h, Equivalence (rel p h)
  rel_mono : ∀ p h h' i j, h ≤ h' → rel p h' i j → rel p h i j
  sign : P → I → Bool
  depth : P → I → I → ℕ
  depth_le : ∀ p i j, depth p i j ≤ height p
  threshold : ∀ p h i j, 0 < h → h ≤ height p →
    (h ≤ depth p i j ↔ rel p h i j ∧ sign p i ≠ sign p j)
  weight : P → ℝ
  weight_nonneg : ∀ p, 0 ≤ weight p
  pair_log : ∀ i j, F i j = ∑ p, weight p * (depth p i j : ℝ)
  common_bound : ∀ i j, i ≠ j →
    (∑ p, weight p * (commonLevelCount (height p) (rel p) i j : ℝ)) ≤ 2 * F i j

end E126Architecture
