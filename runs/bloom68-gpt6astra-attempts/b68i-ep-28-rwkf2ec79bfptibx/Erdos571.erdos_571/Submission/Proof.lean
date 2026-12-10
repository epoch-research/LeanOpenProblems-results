import Submission.Graph.RichAssembly
import Submission.Graph.GoodPaths
import Submission.Graph.UpperTransfer
import Submission.Graph.GenericFibers
import Submission.RationalClosure

/-!
# Rational extremal exponents for one bipartite forbidden graph

The two distinct hub vertices in the subdivision construction give the upper
transfer. Generic polynomial coefficients, constructible projection, and finite
field sampling give matching lower bounds for a sufficiently large rooted power.
The ceiling continued-fraction induction then covers every rational exponent.
-/

namespace Erdos571Proof

/-- The unconditional two-hub upper transfer, including subdivision length one. -/
theorem two_hub_upper_transfer : RationalClosure.UpperTransfer := by
  intro V _ J hJ c k hk x hx0 hx1 hupper
  apply upper_B_transfer hJ c hk ?_ hx0 hx1 hupper
  intro hk2 s t hs ht
  apply cleanForcing_of_richForcing (TwoHubComplete s t k) hk2
  intro K hK
  exact twoHubComplete_richForcing s t k K (by omega) (by omega) hk2 hK

/-- A single sufficiently large rooted power has the matching lower estimate. -/
theorem balanced_lower_realization : RationalClosure.LowerRealization :=
  RationalClosure.lowerRealization_of_certificates
    RootedGraph.balanced_hasPolynomialCertificate

/-- Every rational exponent in the stated interval is realized by one finite
bipartite graph. -/
theorem rational_extremal_exponents :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta Filter.atTop
          (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) :=
  RationalClosure.erdos_571_of_transfer_and_lower
    two_hub_upper_transfer balanced_lower_realization

end Erdos571Proof
