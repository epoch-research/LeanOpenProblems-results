import Submission.RollGraph24
import Submission.RollFarFamily18
import Submission.RollRate25
import Submission.Local

/-! # The deterministic stage input to the finite mask tails

Quantifiers use the true target epoch `v` and true plate width `d`. Per-test probability
for a concrete keep predicate needs only the corresponding field of `geomStage24`.
Nothing here depends on the global finite probability horizon. -/
namespace Erdos66.Roll.Model
open Finset Real

abbrev goodGeom24 (M : Model) (v r s : ℕ) (E : Finset (ℕ × ℕ)) : Prop :=
  M.PackGeom24 r s E M.rate 1 (exp (-log (M.L v)/16)) (exp (-log (M.L v)/16)) (8*log (M.L v))

abbrev rawGeom24 (M : Model) (v d r s : ℕ) (E : Finset (ℕ × ℕ)) : Prop :=
  M.PackGeom24 r s E M.rate ((2:ℝ)^d) (exp (-(log (M.N v)/(128*(d:ℝ)))))
    (exp (-(log (M.N v)/(128*(d:ℝ))))) (2*log (M.N v))

structure geomStage24 (M : Model) (v d : ℕ) : Prop where
  nearGood : ∀ {n r s : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ × ℕ)}, n < M.N (v+1) →
    r ∈ Icc (v-1) v → s ∈ Icc (v-1) v → E ⊆ M.pairs n r s keep →
    (∀ e ∈ E, ¬M.bad n r s e.1 e.2) → M.goodGeom24 v r s E
  nearAny : ∀ {n r s : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ × ℕ)}, n < M.N (v+1) →
    r ∈ Icc (v-1) v → s ∈ Icc (v-1) v → E ⊆ M.pairs n r s keep → M.rawGeom24 v d r s E
  mid : ∀ {n r s : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ × ℕ)}, n < M.N (v+1) →
    (r,s) ∈ M.midFamily v d → E ⊆ M.pairs n r s keep → M.rawGeom24 v d r s E

end Erdos66.Roll.Model
