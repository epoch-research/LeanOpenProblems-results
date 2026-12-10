import Submission.UpperTransfer
import Submission.Heavy
import Submission.AlmostRegBatch
import Submission.PatchAux

/-! # Upper transfer for a bipartite pattern

A rich rectangle forces a patch supporting a copy of the old pattern. Together
with the light-batch alternative this discharges both routing hypotheses of
`upper_transform_core`.
-/

namespace Erdos571.Anchor

open SimpleGraph

/-- Transfer a uniform extremal bound for `Q` to `J` when a packed copy of `Q`
in the endpoint graph suffices to embed `J` in the host. -/
theorem upper_transform {W U : Type} [Fintype W] (Q : SimpleGraph W) (J : SimpleGraph U)
    (k : ℕ) (x : ℝ) (hk : 0 < k) (hx : 0 ≤ x) (hx1 : x < 1) (hQ : Q.IsBipartite)
    (base : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n Q : ℝ) ≤ C * (n : ℝ) ^ (1 + x))
    (consume : ∀ {V : Type} (G : SimpleGraph V) (z w : V) (P : Finset (Seq V (k + 2))),
      PackedRoutes G k z w P → Q ⊑ auxGraph P → J ⊑ G) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n J : ℝ) ≤
      C * (n : ℝ) ^ (1 + 1 / ((k : ℝ) + 1 - x)) :=
  upper_transform_core Q J k x hk hx hx1 base consume (patch_aux_copy Q hQ k hk)
    (fun m K hK => patch_or_light_batch k (Fintype.card W) m K hk hK
      (fun _ hj hjk => rectangle_forces_patch hj hjk (Fintype.card W) m))

end Erdos571.Anchor
