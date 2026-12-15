import Submission.TMono
import Submission.TBlock
import Submission.TApprox
import Submission.TPow
import Submission.TDrift
import Submission.TPotential

namespace E970.Tree

theorem tree_controls : Charge ∧ Guide := by
  obtain ⟨f, g, hl⟩ := E970.Harm.law_exists
  have ha : Approx f g :=
    approx hl (block_int hl) (block_approx hl mono_mert)
  obtain ⟨k, W, δ, K, hd⟩ :=
    drift hl ha pow_small prime_mass
  exact controls hd

theorem charge : Charge := tree_controls.1

theorem guide : Guide := tree_controls.2

end E970.Tree
