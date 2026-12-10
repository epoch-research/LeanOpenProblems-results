import Submission.Ledger
import Submission.BagSplit
import Submission.GapLoss
import Submission.Contract
import Submission.Router
import Submission.LinearPaths
import Submission.ColorClosure
import Submission.StrongPay
import Submission.EGTools

/-! # The uniform linear cycle-and-edge partition bound

Use the small-boundary router to lift partitions through each dense-bag
contraction. Its internal residue is paid by the strong-expansion theorem,
using simple monochromatic paths and returns through the other colors. The
power-gap locator finds such a contraction whenever the bag is dense enough;
the degree-scale ledger then gives the uniform bound on all graphs.
-/
namespace EG

theorem all_models_bound : ∃ A : ℝ, 0 < A ∧ ∀ X : Model, (X.val : ℝ) ≤ A * X.n := by
  obtain ⟨a, paths⟩ := linearPaths
  have term := strongPay_of_closure paths (colorClosure a)
  obtain ⟨K, gap⟩ := loss_of_contract
  obtain ⟨H, N, hc⟩ := contract_of_routes router term K
  obtain ⟨N', loss⟩ := gap H N hc
  exact Ledger.uniform_of_loss loss bagSplit

end EG
