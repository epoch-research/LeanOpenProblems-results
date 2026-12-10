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

private theorem scalar_part_1_4_0_0 : (histograms 6 5).all
    (fun t => decide (Valid ([1, 4, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_4_0_1 : (histograms 6 4).all
    (fun t => decide (Valid ([1, 4, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_4_0_2 : (histograms 6 3).all
    (fun t => decide (Valid ([1, 4, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_4_0_3 : (histograms 6 2).all
    (fun t => decide (Valid ([1, 4, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_4_0_4 : (histograms 6 1).all
    (fun t => decide (Valid ([1, 4, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_4_0_5 : (histograms 6 0).all
    (fun t => decide (Valid ([1, 4, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_4_0 : (histograms 7 5).all
    (fun t => decide (Valid ([1, 4, 0] ++ t))) = true := by
  apply all_cons 6 5 [1, 4, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_1_4_0_0
  · exact scalar_part_1_4_0_1
  · exact scalar_part_1_4_0_2
  · exact scalar_part_1_4_0_3
  · exact scalar_part_1_4_0_4
  · exact scalar_part_1_4_0_5

private theorem scalar_part_1_4_1 : (histograms 7 4).all
    (fun t => decide (Valid ([1, 4, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_4_2 : (histograms 7 3).all
    (fun t => decide (Valid ([1, 4, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_4_3 : (histograms 7 2).all
    (fun t => decide (Valid ([1, 4, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_4_4 : (histograms 7 1).all
    (fun t => decide (Valid ([1, 4, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_4_5 : (histograms 7 0).all
    (fun t => decide (Valid ([1, 4, 5] ++ t))) = true := by decide +kernel

theorem check_1_4 : (histograms 8 5).all
    (fun t => decide (Valid ([1, 4] ++ t))) = true := by
  apply all_cons 7 5 [1, 4]
  intro x hx
  interval_cases x
  · exact scalar_part_1_4_0
  · exact scalar_part_1_4_1
  · exact scalar_part_1_4_2
  · exact scalar_part_1_4_3
  · exact scalar_part_1_4_4
  · exact scalar_part_1_4_5
end Density160.Scalar
