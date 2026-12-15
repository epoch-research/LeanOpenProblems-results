import FormalConjecturesUtil
import Submission.KST
import Submission.Triple

/-!
# Matched `K₃,₃` bounds

This optional bridge combines the independent KST upper bound with the
already established norm-graph lower bound.  It is confined to `r = 3` and
does not assert or assume the general lower-bound conjecture.
-/

open Filter SimpleGraph

namespace Erdos714KST

/-- For every `n ≥ 16`, the exact `K₃,₃` extremal number is squeezed between
    explicit positive multiples of `n^(5/3)`. -/
theorem kst_r3_two_sided (n : ℕ) (hn : 16 ≤ n) :
    (1/1024 : ℝ) * (n : ℝ)^(5/3 : ℝ) ≤
        (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) ∧
      (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) ≤
        2 * (n : ℝ)^(5/3 : ℝ) := by
  constructor
  · have h := Erdos714Triple.erdos_714_r3_bound n hn
    norm_num at h ⊢
    exact h
  · exact kst_r3 n (by omega)

/-- The corresponding eventual two-sided estimate. -/
theorem kst_r3_two_sided_eventually :
    ∀ᶠ n : ℕ in atTop,
      (1/1024 : ℝ) * (n : ℝ)^(5/3 : ℝ) ≤
          (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) ∧
        (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) ≤
          2 * (n : ℝ)^(5/3 : ℝ) :=
  Filter.eventually_atTop.mpr ⟨16, kst_r3_two_sided⟩

#print axioms kst_r3_two_sided
#print axioms kst_r3_two_sided_eventually

end Erdos714KST
