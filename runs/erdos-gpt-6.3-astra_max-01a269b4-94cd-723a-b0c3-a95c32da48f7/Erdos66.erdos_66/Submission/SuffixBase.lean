import Submission.DistantBase

/-! For a prefix `I` shared with a previously exposed candidate, sparsity
in progressions recovers the missing density. The suffix `U` consists of fresh
digits. We may omit at most three digits: the branching point, and the two
ends of the active window. -/
namespace Erdos66.Book
open Finset Real Filter

def FarSaving : Prop := ∀ (q : Params) (t : ℕ), ∀ᶠ b : ℕ in atTop,
  ∀ (B : Book), B.Window q b b → ∀ j ≤ B.lo b,
    (B.base j : ℝ) ≤ reach q b ∧
    ∀ (I U : Finset ℕ), I ⊆ B.active b → U ⊆ B.active b → Disjoint I U →
      (B.active b \ (I ∪ U)).card ≤ 3 → (B.moduli (range j ∪ I) : ℝ) ≤ reach q b →
      (1+(q.L:ℝ)*t) * (100*(b+1:ℝ)^2 * √(1 + reach q b / B.moduli (range j ∪ I))) *
        B.density U ≤ B.farCost q b j

end Erdos66.Book
