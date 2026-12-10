import Submission.HeavyController713
import Submission.HTRec713

namespace HeavyTag713.Controller
open Filter
open scoped Classical

/-- Apply the fixed-`Γ` trim with `ζ = 1`. Its bound on deleted edges
becomes the controller's additive bound because `J` is a subgraph of `G`. -/
theorem clean_available : Cleanup := by
  intro s M K C
  filter_upwards [HTRec713.exists_trim s M K C (ζ := 1) zero_lt_one] with n trim
  intro G Γ hH hbook hdeg hΓ hweight
  obtain ⟨J, hJG, hcap, hloss⟩ := trim G Γ hH hbook hdeg hΓ hweight
  refine ⟨J, hJG, fun ⦃_ _⦄ hxy => hcap hxy, ?_⟩
  have hfive : (4 : ℝ) + 1 = 5 := by norm_num
  rw [hfive] at hloss
  exact HTRecCleanup713.edge_count_le_of_loss hJG hloss

end HeavyTag713.Controller
