import Submission.BadMassUpper2
import Submission.TwoSeedConfiguration25
import Submission.TailFanCopy28

/-!
# Local heavy-path forcing for anchored complete bipartite subdivisions

The reservoir size depends only on the target.  For each positive reservoir
coefficient, the packing multiplicity and the degree cutoff are chosen before
any finite host graph.  The proof extracts two separated finite configurations
and lifts their alternating heavy links to the actual canonical target graph.
-/

namespace Erdos571.LocalHeavyForcing29

open SimpleGraph HeavyBudgets29

universe u

open scoped Classical in
/-- A complete packed endpoint relation with a fixed-size first side and a
large second side forces the anchored subdivision. -/
theorem localForcing (p q ell j : ℕ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hj : 2 ≤ j) (hjell : j ≤ ell) :
    BadMassUpper2.LocalForcing.{u, 0}
      (AnchoredPaths.graph (completeBipartiteGraph (Fin p) (Fin q)) (ell - 1))
      j (seedSize p q ell) := by
  classical
  intro η hη
  obtain ⟨M, D₀, hM, hMZ, hD₀, hlarge⟩ := exists_forcing_parameters p q ell η hη
  refine ⟨M, D₀, ?_⟩
  intro V _ _ G D hD hdeg v A B hA hcard hB hpacked
  have hjpos : 0 < j := by omega
  have hm : 0 < ell / j := Nat.div_pos hjell hjpos
  have hr : ell % j < j := Nat.mod_lt ell hjpos
  have heq : (ell / j) * j + ell % j = ell := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod ell j
  have hell : ell = ell - 1 + 1 := by omega
  have hDpos : 1 ≤ D := by omega
  have hMpos : 0 < M := by omega
  have hAN : A ⊆ G.neighborFinset v := by
    intro a ha
    exact (G.mem_neighborFinset v a).mpr (hA ha)
  obtain ⟨C⟩ := TwoSeedConfiguration25.exists_configuration G D j M p q ell
    (ell % j) A B v hdeg hDpos hj hMpos hp hq hjell hr hAN hcard hpacked
    (fun Z hZ => hlarge D (j - 1) B Z hD hZ (by omega) hB)
  exact TailFanCopy28.isContained_of_star_tailFan G p q (ell - 1)
    (ell / j) j (ell % j) M (poolSize p q ell) C.pool B v C.starRoot C.fanRoot
    C.starLeaves C.fan hm hjpos (heq.trans hell) C.pool_card
    (fun a ha => hA (C.pool_subset ha)) C.star_adj C.star_ends C.fan_ends
    C.fanRoot_not_mem C.fan_avoids
    (fun a ha b hb => hpacked a (C.pool_subset ha) b hb)
    (poolSize_ge_reservoir_budget p q hm hjpos heq)
    ((link_budget_le p q hjpos heq).trans_lt hM)

open scoped Classical in
/-- A single reservoir size works simultaneously for every admissible heavy
path length in the subdivision. -/
theorem exists_localForcing (p q ell : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ j : ℕ, 2 ≤ j → j ≤ ell →
      BadMassUpper2.LocalForcing.{u, 0}
        (AnchoredPaths.graph (completeBipartiteGraph (Fin p) (Fin q)) (ell - 1))
        j R := by
  refine ⟨seedSize p q ell, (by have := seedSize_ge_two p q ell; omega), ?_⟩
  intro j hj hjell
  exact localForcing p q ell j hp hq hj hjell

end Erdos571.LocalHeavyForcing29
