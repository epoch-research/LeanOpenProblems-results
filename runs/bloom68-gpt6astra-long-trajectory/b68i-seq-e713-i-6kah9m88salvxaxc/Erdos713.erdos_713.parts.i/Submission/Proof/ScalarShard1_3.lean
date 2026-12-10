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

private theorem scalar_part_1_3_0_0_0 : (histograms 5 6).all
    (fun t => decide (Valid ([1, 3, 0, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_0_0_1 : (histograms 5 5).all
    (fun t => decide (Valid ([1, 3, 0, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_0_0_2 : (histograms 5 4).all
    (fun t => decide (Valid ([1, 3, 0, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_0_0_3 : (histograms 5 3).all
    (fun t => decide (Valid ([1, 3, 0, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_0_0_4 : (histograms 5 2).all
    (fun t => decide (Valid ([1, 3, 0, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_0_0_5 : (histograms 5 1).all
    (fun t => decide (Valid ([1, 3, 0, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_0_0_6 : (histograms 5 0).all
    (fun t => decide (Valid ([1, 3, 0, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_0_0 : (histograms 6 6).all
    (fun t => decide (Valid ([1, 3, 0, 0] ++ t))) = true := by
  apply all_cons 5 6 [1, 3, 0, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_1_3_0_0_0
  · exact scalar_part_1_3_0_0_1
  · exact scalar_part_1_3_0_0_2
  · exact scalar_part_1_3_0_0_3
  · exact scalar_part_1_3_0_0_4
  · exact scalar_part_1_3_0_0_5
  · exact scalar_part_1_3_0_0_6

private theorem scalar_part_1_3_0_1 : (histograms 6 5).all
    (fun t => decide (Valid ([1, 3, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_0_2 : (histograms 6 4).all
    (fun t => decide (Valid ([1, 3, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_0_3 : (histograms 6 3).all
    (fun t => decide (Valid ([1, 3, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_0_4 : (histograms 6 2).all
    (fun t => decide (Valid ([1, 3, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_0_5 : (histograms 6 1).all
    (fun t => decide (Valid ([1, 3, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_0_6 : (histograms 6 0).all
    (fun t => decide (Valid ([1, 3, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_0 : (histograms 7 6).all
    (fun t => decide (Valid ([1, 3, 0] ++ t))) = true := by
  apply all_cons 6 6 [1, 3, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_1_3_0_0
  · exact scalar_part_1_3_0_1
  · exact scalar_part_1_3_0_2
  · exact scalar_part_1_3_0_3
  · exact scalar_part_1_3_0_4
  · exact scalar_part_1_3_0_5
  · exact scalar_part_1_3_0_6

private theorem scalar_part_1_3_1_0 : (histograms 6 5).all
    (fun t => decide (Valid ([1, 3, 1, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_1_1 : (histograms 6 4).all
    (fun t => decide (Valid ([1, 3, 1, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_1_2 : (histograms 6 3).all
    (fun t => decide (Valid ([1, 3, 1, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_1_3 : (histograms 6 2).all
    (fun t => decide (Valid ([1, 3, 1, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_1_4 : (histograms 6 1).all
    (fun t => decide (Valid ([1, 3, 1, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_1_5 : (histograms 6 0).all
    (fun t => decide (Valid ([1, 3, 1, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_1 : (histograms 7 5).all
    (fun t => decide (Valid ([1, 3, 1] ++ t))) = true := by
  apply all_cons 6 5 [1, 3, 1]
  intro x hx
  interval_cases x
  · exact scalar_part_1_3_1_0
  · exact scalar_part_1_3_1_1
  · exact scalar_part_1_3_1_2
  · exact scalar_part_1_3_1_3
  · exact scalar_part_1_3_1_4
  · exact scalar_part_1_3_1_5

private theorem scalar_part_1_3_2 : (histograms 7 4).all
    (fun t => decide (Valid ([1, 3, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_3 : (histograms 7 3).all
    (fun t => decide (Valid ([1, 3, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_4 : (histograms 7 2).all
    (fun t => decide (Valid ([1, 3, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_5 : (histograms 7 1).all
    (fun t => decide (Valid ([1, 3, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_1_3_6 : (histograms 7 0).all
    (fun t => decide (Valid ([1, 3, 6] ++ t))) = true := by decide +kernel

theorem check_1_3 : (histograms 8 6).all
    (fun t => decide (Valid ([1, 3] ++ t))) = true := by
  apply all_cons 7 6 [1, 3]
  intro x hx
  interval_cases x
  · exact scalar_part_1_3_0
  · exact scalar_part_1_3_1
  · exact scalar_part_1_3_2
  · exact scalar_part_1_3_3
  · exact scalar_part_1_3_4
  · exact scalar_part_1_3_5
  · exact scalar_part_1_3_6
end Density160.Scalar
