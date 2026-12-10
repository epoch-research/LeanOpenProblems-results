import Submission.R970.F185.Family
import Submission.R970.F185.NatCounts

/-! # Ready-to-use finite consumer for f185 §3

This module is the single import for clients. All estimates on off columns,
artificial graphs, the size of the original family and deletion of dirty boxes
remain inputs. There is no claim about the production of such families.
-/

namespace Erdos970.F185.Family
open Finset
open scoped BigOperators

/-- First-stop-facing form: use the *actual sites* at each `d`; give any lower
bound `M` for the reciprocal mass before discarding whole dirty boxes. `Pass`
may include membership in the precise support consumed by the next theorem. -/
theorem Clean.extract_sites {ι σ : Type*} [DecidableEq ι] {P G : ι → Type*}
    {b : (i : ι) → Box (P i) (G i)} {I J : Finset ι} {K : Rates} {U δ M : ℝ}
    {sites : ℕ → Finset σ} (D : Clean b J K U (siteCount sites)) (hU : 0 < U)
    (apart : Apart b I) (hJ : J ⊆ I) (cap : ∀ i ∈ J, (b i).Capped K U (siteCount sites))
    (hδ : δ ≤ 1) (dirty : mass (parents b (I \ J)) ≤ δ * mass (parents b I))
    (hmass : M ≤ mass (parents b I)) (Pass : ℕ → Prop)
    (pass : ∀ i ∈ J, ∀ p ∈ (b i).ps, ∀ g ∈ (b i).gs, Pass ((b i).parent p g)) :
    ∃ good : Finset ℕ, good ⊆ parents b J ∧
      (∀ d ∈ good, Pass d ∧ K.level * U ≤ ((sites d).card : ℝ)) ∧
      (K.share * (1-δ)) * M ≤ ∑ d ∈ good, 1 / (d : ℝ) := by
  obtain ⟨good,sub,point,H⟩ := D.extract hU apart hJ cap dirty Pass pass
  refine ⟨good,sub,point, le_trans ?_ H⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hδ)) K.share_pos.le

end Erdos970.F185.Family
