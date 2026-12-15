import Submission.Bank
import Submission.Shell
import Submission.YFace
import Submission.YCross
import Submission.YReturn

/-!
# Breaking the parity bound for the sifted interval

The shell estimate comes with an arbitrary coefficient, and the routing and
initial prime ranges lose only absolute factors. Thus, after returning to the
root we can subtract the entire cost of correcting the parity model.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Filter E970.Tree

theorem survivor : Survivor := by
  obtain ⟨K, hK, hbank⟩ := bank
  have hcross := cross (face layout_law common shell_bound transport) prime_bands
  intro J hJ
  filter_upwards [hcross K (J+K) hK (by linarith), root_return K hK,
    eventually_gt_atTop 0, tendsto_log_atTop.eventually_ge_atTop K] with X hc hr hx ht
  intro a
  obtain ⟨G, hG⟩ := hbank X hx a
  have h := (hc a G hG).trans ((hr.2 a G hG).trans (hG.root _ hr.1 ht))
  rw [add_mul, add_mul, add_div] at h
  exact (add_le_add_iff_right _).mp h

end E970
