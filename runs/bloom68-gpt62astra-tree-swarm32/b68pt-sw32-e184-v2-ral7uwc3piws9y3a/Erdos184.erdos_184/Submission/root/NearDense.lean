import Submission.CFSResources
import Submission.DenseDirect
import Submission.BipApply
import Submission.PathApply

/-! ## The uniform linear decomposition bound above the minimum-degree threshold -/

namespace EG184
open Filter SimpleGraph
open scoped Classical
universe u

/-- Route the bounded-endpoint paths of the ordinary graph through the cluster reservoirs;
then cover the exceptional and bichromatic residual graphs. -/
theorem eventual_dense_bound : ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V), Fintype.card V = n →
      (∀ v, (n : ℝ) ^ (999 / 1000 : ℝ) ≤ G.degree v) → Covered G ((15 + 6 * 2) * n) := by
  classical
  filter_upwards [Erdos184.CFS.eventually_dense_resources.{u}, small_covered_eventually.{u} 2]
    with n hn hs
  intro V _ _ G hcard hdeg
  obtain ⟨k, cl, col, bad, U, wCap, eCap, lCap, R, hbad, ⟨space⟩, supply, hU, hcl, hw, he⟩ :=
    hn G hcard hdeg
  subst n
  apply dense_resources_cover (pathPack_all (mainGraph G bad col)) space supply hU hcl hw he _ (bip_bound_two V)
  intro F
  apply hs (bip_bound_two _)
  simpa using hbad

end EG184
