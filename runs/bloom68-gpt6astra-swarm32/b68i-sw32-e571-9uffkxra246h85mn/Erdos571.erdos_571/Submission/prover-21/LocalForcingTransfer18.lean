import Submission.BadMassUpper2
import Submission.HeavyBudgets29
import Submission.AnchoredMonotonicity15

/-!
# Transport of local heavy forcing to arbitrary finite bipartite parts

The complete-bipartite forcing theorem may be proved on positive `Fin` parts.
Containment then gives the theorem for every finite pair of original parts,
including empty parts, without changing the host-universe or cutoff order.
-/

namespace Erdos571.BadMassUpper2

universe u v w z

/-- Local forcing is contravariant in the forbidden target graph. -/
theorem LocalForcing.mono_target {W : Type v} {Z : Type w}
    {H : SimpleGraph W} {K : SimpleGraph Z} {j R : ℕ}
    (hHK : H.IsContained K) (hforce : LocalForcing.{u, w} K j R) :
    LocalForcing.{u, v} H j R := by
  intro η hη
  obtain ⟨m, D₀, hforcing⟩ := hforce η hη
  refine ⟨m, D₀, ?_⟩
  intro V _ _ G D hD hdeg x A B hAN hAc hBc hAB
  exact hHK.trans (hforcing V G D hD hdeg x A B hAN hAc hBc hAB)

end Erdos571.BadMassUpper2

namespace Erdos571.AnchoredPaths

universe u v w

variable {A : Type v} {B : Type w} [Fintype A] [Fintype B]

/-- Enlarging each finite part by one gives a positive complete-bipartite target.
No restriction on within-part adjacency of `F` is needed by the canonical graph. -/
theorem isContained_positive_fin_completeBipartite (F : SimpleGraph (A ⊕ B)) (k : ℕ) :
    (graph F k).IsContained
      (graph (completeBipartiteGraph
        (Fin (Fintype.card A + 1)) (Fin (Fintype.card B + 1))) k) :=
  isContained_completeBipartite_of_card_le F k _ _ (Nat.le_succ _) (Nat.le_succ _)

/-- A single finite complete-bipartite local-forcing input transfers to arbitrary
finite source parts with exactly the same fixed seed size and host universe. -/
theorem localForcing_of_positive_fin (F : SimpleGraph (A ⊕ B)) (k j : ℕ)
    (hfin : BadMassUpper2.LocalForcing.{u, 0}
      (graph (completeBipartiteGraph
        (Fin (Fintype.card A + 1)) (Fin (Fintype.card B + 1))) k) j
      (HeavyBudgets29.seedSize (Fintype.card A + 1) (Fintype.card B + 1) (k + 1))) :
    BadMassUpper2.LocalForcing.{u, max v w} (graph F k) j
      (HeavyBudgets29.seedSize (Fintype.card A + 1) (Fintype.card B + 1) (k + 1)) :=
  BadMassUpper2.LocalForcing.mono_target
    (isContained_positive_fin_completeBipartite F k) hfin

/-- The exact generic forcing interface resulting from a positive finite-part
forcing theorem. The finite-part theorem remains an explicit premise here. -/
theorem localForcing_of_fin_completeBipartite
    (hfin : ∀ p q : ℕ, 0 < p → 0 < q → ∀ k j : ℕ, 2 ≤ j → j ≤ k + 1 →
      BadMassUpper2.LocalForcing.{u, 0}
        (graph (completeBipartiteGraph (Fin p) (Fin q)) k) j
        (HeavyBudgets29.seedSize p q (k + 1)))
    (F : SimpleGraph (A ⊕ B)) (k j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k + 1) :
    BadMassUpper2.LocalForcing.{u, max v w} (graph F k) j
      (HeavyBudgets29.seedSize (Fintype.card A + 1) (Fintype.card B + 1) (k + 1)) :=
  localForcing_of_positive_fin F k j
    (hfin _ _ (Nat.succ_pos _) (Nat.succ_pos _) k j hj hjk)

end Erdos571.AnchoredPaths
