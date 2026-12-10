import Submission.Proof.ScalarDataTools
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace Density160.Scalar

/- Each kernel computation checks at most 500 histograms.
Separate opaque theorems, elaborated synchronously, bound the
lifetime of kernel reduction caches. Internal nodes only use
all_cons and finite case analysis; the public statement is unchanged. -/

private theorem scalar_part_0_5_0_0 : (histograms 6 5).all
    (fun t => decide (Valid ([0, 5, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_5_0_1 : (histograms 6 4).all
    (fun t => decide (Valid ([0, 5, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_5_0_2 : (histograms 6 3).all
    (fun t => decide (Valid ([0, 5, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_5_0_3 : (histograms 6 2).all
    (fun t => decide (Valid ([0, 5, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_5_0_4 : (histograms 6 1).all
    (fun t => decide (Valid ([0, 5, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_5_0_5 : (histograms 6 0).all
    (fun t => decide (Valid ([0, 5, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_5_0 : (histograms 7 5).all
    (fun t => decide (Valid ([0, 5, 0] ++ t))) = true := by
  apply all_cons 6 5 [0, 5, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_5_0_0
  · exact scalar_part_0_5_0_1
  · exact scalar_part_0_5_0_2
  · exact scalar_part_0_5_0_3
  · exact scalar_part_0_5_0_4
  · exact scalar_part_0_5_0_5

private theorem scalar_part_0_5_1 : (histograms 7 4).all
    (fun t => decide (Valid ([0, 5, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_5_2 : (histograms 7 3).all
    (fun t => decide (Valid ([0, 5, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_5_3 : (histograms 7 2).all
    (fun t => decide (Valid ([0, 5, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_5_4 : (histograms 7 1).all
    (fun t => decide (Valid ([0, 5, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_5_5 : (histograms 7 0).all
    (fun t => decide (Valid ([0, 5, 5] ++ t))) = true := by decide +kernel

theorem check_0_5 : (histograms 8 5).all
    (fun t => decide (Valid ([0, 5] ++ t))) = true := by
  apply all_cons 7 5 [0, 5]
  intro x hx
  interval_cases x
  · exact scalar_part_0_5_0
  · exact scalar_part_0_5_1
  · exact scalar_part_0_5_2
  · exact scalar_part_0_5_3
  · exact scalar_part_0_5_4
  · exact scalar_part_0_5_5
end Density160.Scalar
