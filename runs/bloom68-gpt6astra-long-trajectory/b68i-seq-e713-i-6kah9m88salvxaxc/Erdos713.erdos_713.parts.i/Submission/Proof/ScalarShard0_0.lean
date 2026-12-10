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

private theorem scalar_part_0_0_0_0_0_0_0 : (histograms 3 10).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_0_1 : (histograms 3 9).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_0_2 : (histograms 3 8).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_0_3 : (histograms 3 7).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_0_4 : (histograms 3 6).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_0_5 : (histograms 3 5).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_0_6 : (histograms 3 4).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_0_7 : (histograms 3 3).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_0_8 : (histograms 3 2).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_0_9 : (histograms 3 1).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 0, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_0_10 : (histograms 3 0).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 0, 10] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_0 : (histograms 4 10).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 0] ++ t))) = true := by
  apply all_cons 3 10 [0, 0, 0, 0, 0, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_0_0_0_0
  · exact scalar_part_0_0_0_0_0_0_1
  · exact scalar_part_0_0_0_0_0_0_2
  · exact scalar_part_0_0_0_0_0_0_3
  · exact scalar_part_0_0_0_0_0_0_4
  · exact scalar_part_0_0_0_0_0_0_5
  · exact scalar_part_0_0_0_0_0_0_6
  · exact scalar_part_0_0_0_0_0_0_7
  · exact scalar_part_0_0_0_0_0_0_8
  · exact scalar_part_0_0_0_0_0_0_9
  · exact scalar_part_0_0_0_0_0_0_10

private theorem scalar_part_0_0_0_0_0_1_0 : (histograms 3 9).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 1, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_1_1 : (histograms 3 8).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 1, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_1_2 : (histograms 3 7).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 1, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_1_3 : (histograms 3 6).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 1, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_1_4 : (histograms 3 5).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 1, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_1_5 : (histograms 3 4).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 1, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_1_6 : (histograms 3 3).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 1, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_1_7 : (histograms 3 2).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 1, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_1_8 : (histograms 3 1).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 1, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_1_9 : (histograms 3 0).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 1, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_1 : (histograms 4 9).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 1] ++ t))) = true := by
  apply all_cons 3 9 [0, 0, 0, 0, 0, 1]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_0_0_1_0
  · exact scalar_part_0_0_0_0_0_1_1
  · exact scalar_part_0_0_0_0_0_1_2
  · exact scalar_part_0_0_0_0_0_1_3
  · exact scalar_part_0_0_0_0_0_1_4
  · exact scalar_part_0_0_0_0_0_1_5
  · exact scalar_part_0_0_0_0_0_1_6
  · exact scalar_part_0_0_0_0_0_1_7
  · exact scalar_part_0_0_0_0_0_1_8
  · exact scalar_part_0_0_0_0_0_1_9

private theorem scalar_part_0_0_0_0_0_2 : (histograms 4 8).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_3 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_4 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_5 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_6 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_7 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_8 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_9 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0_10 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0, 10] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_0 : (histograms 5 10).all
    (fun t => decide (Valid ([0, 0, 0, 0, 0] ++ t))) = true := by
  apply all_cons 4 10 [0, 0, 0, 0, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_0_0_0
  · exact scalar_part_0_0_0_0_0_1
  · exact scalar_part_0_0_0_0_0_2
  · exact scalar_part_0_0_0_0_0_3
  · exact scalar_part_0_0_0_0_0_4
  · exact scalar_part_0_0_0_0_0_5
  · exact scalar_part_0_0_0_0_0_6
  · exact scalar_part_0_0_0_0_0_7
  · exact scalar_part_0_0_0_0_0_8
  · exact scalar_part_0_0_0_0_0_9
  · exact scalar_part_0_0_0_0_0_10

private theorem scalar_part_0_0_0_0_1_0_0 : (histograms 3 9).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_0_1 : (histograms 3 8).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_0_2 : (histograms 3 7).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_0_3 : (histograms 3 6).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_0_4 : (histograms 3 5).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_0_5 : (histograms 3 4).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_0_6 : (histograms 3 3).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_0_7 : (histograms 3 2).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_0_8 : (histograms 3 1).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_0_9 : (histograms 3 0).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 0, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_0 : (histograms 4 9).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 0] ++ t))) = true := by
  apply all_cons 3 9 [0, 0, 0, 0, 1, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_0_1_0_0
  · exact scalar_part_0_0_0_0_1_0_1
  · exact scalar_part_0_0_0_0_1_0_2
  · exact scalar_part_0_0_0_0_1_0_3
  · exact scalar_part_0_0_0_0_1_0_4
  · exact scalar_part_0_0_0_0_1_0_5
  · exact scalar_part_0_0_0_0_1_0_6
  · exact scalar_part_0_0_0_0_1_0_7
  · exact scalar_part_0_0_0_0_1_0_8
  · exact scalar_part_0_0_0_0_1_0_9

private theorem scalar_part_0_0_0_0_1_1 : (histograms 4 8).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_2 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_3 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_4 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_5 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_6 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_7 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_8 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1_9 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_1 : (histograms 5 9).all
    (fun t => decide (Valid ([0, 0, 0, 0, 1] ++ t))) = true := by
  apply all_cons 4 9 [0, 0, 0, 0, 1]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_0_1_0
  · exact scalar_part_0_0_0_0_1_1
  · exact scalar_part_0_0_0_0_1_2
  · exact scalar_part_0_0_0_0_1_3
  · exact scalar_part_0_0_0_0_1_4
  · exact scalar_part_0_0_0_0_1_5
  · exact scalar_part_0_0_0_0_1_6
  · exact scalar_part_0_0_0_0_1_7
  · exact scalar_part_0_0_0_0_1_8
  · exact scalar_part_0_0_0_0_1_9

private theorem scalar_part_0_0_0_0_2_0 : (histograms 4 8).all
    (fun t => decide (Valid ([0, 0, 0, 0, 2, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_2_1 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 0, 0, 2, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_2_2 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 0, 0, 2, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_2_3 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 0, 0, 2, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_2_4 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 0, 0, 2, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_2_5 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 0, 0, 2, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_2_6 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 0, 0, 2, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_2_7 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 0, 0, 2, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_2_8 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 0, 0, 2, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_2 : (histograms 5 8).all
    (fun t => decide (Valid ([0, 0, 0, 0, 2] ++ t))) = true := by
  apply all_cons 4 8 [0, 0, 0, 0, 2]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_0_2_0
  · exact scalar_part_0_0_0_0_2_1
  · exact scalar_part_0_0_0_0_2_2
  · exact scalar_part_0_0_0_0_2_3
  · exact scalar_part_0_0_0_0_2_4
  · exact scalar_part_0_0_0_0_2_5
  · exact scalar_part_0_0_0_0_2_6
  · exact scalar_part_0_0_0_0_2_7
  · exact scalar_part_0_0_0_0_2_8

private theorem scalar_part_0_0_0_0_3_0 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 0, 0, 3, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_3_1 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 0, 0, 3, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_3_2 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 0, 0, 3, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_3_3 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 0, 0, 3, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_3_4 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 0, 0, 3, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_3_5 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 0, 0, 3, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_3_6 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 0, 0, 3, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_3_7 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 0, 0, 3, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_3 : (histograms 5 7).all
    (fun t => decide (Valid ([0, 0, 0, 0, 3] ++ t))) = true := by
  apply all_cons 4 7 [0, 0, 0, 0, 3]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_0_3_0
  · exact scalar_part_0_0_0_0_3_1
  · exact scalar_part_0_0_0_0_3_2
  · exact scalar_part_0_0_0_0_3_3
  · exact scalar_part_0_0_0_0_3_4
  · exact scalar_part_0_0_0_0_3_5
  · exact scalar_part_0_0_0_0_3_6
  · exact scalar_part_0_0_0_0_3_7

private theorem scalar_part_0_0_0_0_4 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 0, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_5 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 0, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_6 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 0, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_7 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 0, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_8 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 0, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_9 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 0, 0, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0_10 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 0, 0, 10] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_0 : (histograms 6 10).all
    (fun t => decide (Valid ([0, 0, 0, 0] ++ t))) = true := by
  apply all_cons 5 10 [0, 0, 0, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_0_0
  · exact scalar_part_0_0_0_0_1
  · exact scalar_part_0_0_0_0_2
  · exact scalar_part_0_0_0_0_3
  · exact scalar_part_0_0_0_0_4
  · exact scalar_part_0_0_0_0_5
  · exact scalar_part_0_0_0_0_6
  · exact scalar_part_0_0_0_0_7
  · exact scalar_part_0_0_0_0_8
  · exact scalar_part_0_0_0_0_9
  · exact scalar_part_0_0_0_0_10

private theorem scalar_part_0_0_0_1_0_0_0 : (histograms 3 9).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_0_1 : (histograms 3 8).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_0_2 : (histograms 3 7).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_0_3 : (histograms 3 6).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_0_4 : (histograms 3 5).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_0_5 : (histograms 3 4).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_0_6 : (histograms 3 3).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_0_7 : (histograms 3 2).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_0_8 : (histograms 3 1).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_0_9 : (histograms 3 0).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 0, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_0 : (histograms 4 9).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 0] ++ t))) = true := by
  apply all_cons 3 9 [0, 0, 0, 1, 0, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_1_0_0_0
  · exact scalar_part_0_0_0_1_0_0_1
  · exact scalar_part_0_0_0_1_0_0_2
  · exact scalar_part_0_0_0_1_0_0_3
  · exact scalar_part_0_0_0_1_0_0_4
  · exact scalar_part_0_0_0_1_0_0_5
  · exact scalar_part_0_0_0_1_0_0_6
  · exact scalar_part_0_0_0_1_0_0_7
  · exact scalar_part_0_0_0_1_0_0_8
  · exact scalar_part_0_0_0_1_0_0_9

private theorem scalar_part_0_0_0_1_0_1 : (histograms 4 8).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_2 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_3 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_4 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_5 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_6 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_7 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_8 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0_9 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_0 : (histograms 5 9).all
    (fun t => decide (Valid ([0, 0, 0, 1, 0] ++ t))) = true := by
  apply all_cons 4 9 [0, 0, 0, 1, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_1_0_0
  · exact scalar_part_0_0_0_1_0_1
  · exact scalar_part_0_0_0_1_0_2
  · exact scalar_part_0_0_0_1_0_3
  · exact scalar_part_0_0_0_1_0_4
  · exact scalar_part_0_0_0_1_0_5
  · exact scalar_part_0_0_0_1_0_6
  · exact scalar_part_0_0_0_1_0_7
  · exact scalar_part_0_0_0_1_0_8
  · exact scalar_part_0_0_0_1_0_9

private theorem scalar_part_0_0_0_1_1_0 : (histograms 4 8).all
    (fun t => decide (Valid ([0, 0, 0, 1, 1, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_1_1 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 0, 1, 1, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_1_2 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 0, 1, 1, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_1_3 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 0, 1, 1, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_1_4 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 0, 1, 1, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_1_5 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 0, 1, 1, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_1_6 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 0, 1, 1, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_1_7 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 0, 1, 1, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_1_8 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 0, 1, 1, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_1 : (histograms 5 8).all
    (fun t => decide (Valid ([0, 0, 0, 1, 1] ++ t))) = true := by
  apply all_cons 4 8 [0, 0, 0, 1, 1]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_1_1_0
  · exact scalar_part_0_0_0_1_1_1
  · exact scalar_part_0_0_0_1_1_2
  · exact scalar_part_0_0_0_1_1_3
  · exact scalar_part_0_0_0_1_1_4
  · exact scalar_part_0_0_0_1_1_5
  · exact scalar_part_0_0_0_1_1_6
  · exact scalar_part_0_0_0_1_1_7
  · exact scalar_part_0_0_0_1_1_8

private theorem scalar_part_0_0_0_1_2_0 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 0, 1, 2, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_2_1 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 0, 1, 2, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_2_2 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 0, 1, 2, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_2_3 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 0, 1, 2, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_2_4 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 0, 1, 2, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_2_5 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 0, 1, 2, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_2_6 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 0, 1, 2, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_2_7 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 0, 1, 2, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_2 : (histograms 5 7).all
    (fun t => decide (Valid ([0, 0, 0, 1, 2] ++ t))) = true := by
  apply all_cons 4 7 [0, 0, 0, 1, 2]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_1_2_0
  · exact scalar_part_0_0_0_1_2_1
  · exact scalar_part_0_0_0_1_2_2
  · exact scalar_part_0_0_0_1_2_3
  · exact scalar_part_0_0_0_1_2_4
  · exact scalar_part_0_0_0_1_2_5
  · exact scalar_part_0_0_0_1_2_6
  · exact scalar_part_0_0_0_1_2_7

private theorem scalar_part_0_0_0_1_3 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 0, 1, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_4 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 0, 1, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_5 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 0, 1, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_6 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 0, 1, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_7 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 0, 1, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_8 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 0, 1, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1_9 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 0, 1, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_1 : (histograms 6 9).all
    (fun t => decide (Valid ([0, 0, 0, 1] ++ t))) = true := by
  apply all_cons 5 9 [0, 0, 0, 1]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_1_0
  · exact scalar_part_0_0_0_1_1
  · exact scalar_part_0_0_0_1_2
  · exact scalar_part_0_0_0_1_3
  · exact scalar_part_0_0_0_1_4
  · exact scalar_part_0_0_0_1_5
  · exact scalar_part_0_0_0_1_6
  · exact scalar_part_0_0_0_1_7
  · exact scalar_part_0_0_0_1_8
  · exact scalar_part_0_0_0_1_9

private theorem scalar_part_0_0_0_2_0_0 : (histograms 4 8).all
    (fun t => decide (Valid ([0, 0, 0, 2, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_0_1 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 0, 2, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_0_2 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 0, 2, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_0_3 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 0, 2, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_0_4 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 0, 2, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_0_5 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 0, 2, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_0_6 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 0, 2, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_0_7 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 0, 2, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_0_8 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 0, 2, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_0 : (histograms 5 8).all
    (fun t => decide (Valid ([0, 0, 0, 2, 0] ++ t))) = true := by
  apply all_cons 4 8 [0, 0, 0, 2, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_2_0_0
  · exact scalar_part_0_0_0_2_0_1
  · exact scalar_part_0_0_0_2_0_2
  · exact scalar_part_0_0_0_2_0_3
  · exact scalar_part_0_0_0_2_0_4
  · exact scalar_part_0_0_0_2_0_5
  · exact scalar_part_0_0_0_2_0_6
  · exact scalar_part_0_0_0_2_0_7
  · exact scalar_part_0_0_0_2_0_8

private theorem scalar_part_0_0_0_2_1_0 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 0, 2, 1, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_1_1 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 0, 2, 1, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_1_2 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 0, 2, 1, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_1_3 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 0, 2, 1, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_1_4 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 0, 2, 1, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_1_5 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 0, 2, 1, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_1_6 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 0, 2, 1, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_1_7 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 0, 2, 1, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_1 : (histograms 5 7).all
    (fun t => decide (Valid ([0, 0, 0, 2, 1] ++ t))) = true := by
  apply all_cons 4 7 [0, 0, 0, 2, 1]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_2_1_0
  · exact scalar_part_0_0_0_2_1_1
  · exact scalar_part_0_0_0_2_1_2
  · exact scalar_part_0_0_0_2_1_3
  · exact scalar_part_0_0_0_2_1_4
  · exact scalar_part_0_0_0_2_1_5
  · exact scalar_part_0_0_0_2_1_6
  · exact scalar_part_0_0_0_2_1_7

private theorem scalar_part_0_0_0_2_2 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 0, 2, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_3 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 0, 2, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_4 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 0, 2, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_5 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 0, 2, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_6 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 0, 2, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_7 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 0, 2, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2_8 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 0, 2, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_2 : (histograms 6 8).all
    (fun t => decide (Valid ([0, 0, 0, 2] ++ t))) = true := by
  apply all_cons 5 8 [0, 0, 0, 2]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_2_0
  · exact scalar_part_0_0_0_2_1
  · exact scalar_part_0_0_0_2_2
  · exact scalar_part_0_0_0_2_3
  · exact scalar_part_0_0_0_2_4
  · exact scalar_part_0_0_0_2_5
  · exact scalar_part_0_0_0_2_6
  · exact scalar_part_0_0_0_2_7
  · exact scalar_part_0_0_0_2_8

private theorem scalar_part_0_0_0_3_0_0 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 0, 3, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3_0_1 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 0, 3, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3_0_2 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 0, 3, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3_0_3 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 0, 3, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3_0_4 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 0, 3, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3_0_5 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 0, 3, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3_0_6 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 0, 3, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3_0_7 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 0, 3, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3_0 : (histograms 5 7).all
    (fun t => decide (Valid ([0, 0, 0, 3, 0] ++ t))) = true := by
  apply all_cons 4 7 [0, 0, 0, 3, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_3_0_0
  · exact scalar_part_0_0_0_3_0_1
  · exact scalar_part_0_0_0_3_0_2
  · exact scalar_part_0_0_0_3_0_3
  · exact scalar_part_0_0_0_3_0_4
  · exact scalar_part_0_0_0_3_0_5
  · exact scalar_part_0_0_0_3_0_6
  · exact scalar_part_0_0_0_3_0_7

private theorem scalar_part_0_0_0_3_1 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 0, 3, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3_2 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 0, 3, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3_3 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 0, 3, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3_4 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 0, 3, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3_5 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 0, 3, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3_6 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 0, 3, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3_7 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 0, 3, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_3 : (histograms 6 7).all
    (fun t => decide (Valid ([0, 0, 0, 3] ++ t))) = true := by
  apply all_cons 5 7 [0, 0, 0, 3]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_3_0
  · exact scalar_part_0_0_0_3_1
  · exact scalar_part_0_0_0_3_2
  · exact scalar_part_0_0_0_3_3
  · exact scalar_part_0_0_0_3_4
  · exact scalar_part_0_0_0_3_5
  · exact scalar_part_0_0_0_3_6
  · exact scalar_part_0_0_0_3_7

private theorem scalar_part_0_0_0_4_0 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 0, 4, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_4_1 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 0, 4, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_4_2 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 0, 4, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_4_3 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 0, 4, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_4_4 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 0, 4, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_4_5 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 0, 4, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_4_6 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 0, 4, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_4 : (histograms 6 6).all
    (fun t => decide (Valid ([0, 0, 0, 4] ++ t))) = true := by
  apply all_cons 5 6 [0, 0, 0, 4]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_4_0
  · exact scalar_part_0_0_0_4_1
  · exact scalar_part_0_0_0_4_2
  · exact scalar_part_0_0_0_4_3
  · exact scalar_part_0_0_0_4_4
  · exact scalar_part_0_0_0_4_5
  · exact scalar_part_0_0_0_4_6

private theorem scalar_part_0_0_0_5 : (histograms 6 5).all
    (fun t => decide (Valid ([0, 0, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_6 : (histograms 6 4).all
    (fun t => decide (Valid ([0, 0, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_7 : (histograms 6 3).all
    (fun t => decide (Valid ([0, 0, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_8 : (histograms 6 2).all
    (fun t => decide (Valid ([0, 0, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_9 : (histograms 6 1).all
    (fun t => decide (Valid ([0, 0, 0, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0_10 : (histograms 6 0).all
    (fun t => decide (Valid ([0, 0, 0, 10] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_0 : (histograms 7 10).all
    (fun t => decide (Valid ([0, 0, 0] ++ t))) = true := by
  apply all_cons 6 10 [0, 0, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0_0
  · exact scalar_part_0_0_0_1
  · exact scalar_part_0_0_0_2
  · exact scalar_part_0_0_0_3
  · exact scalar_part_0_0_0_4
  · exact scalar_part_0_0_0_5
  · exact scalar_part_0_0_0_6
  · exact scalar_part_0_0_0_7
  · exact scalar_part_0_0_0_8
  · exact scalar_part_0_0_0_9
  · exact scalar_part_0_0_0_10

private theorem scalar_part_0_0_1_0_0_0_0 : (histograms 3 9).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_0_1 : (histograms 3 8).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_0_2 : (histograms 3 7).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_0_3 : (histograms 3 6).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_0_4 : (histograms 3 5).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_0_5 : (histograms 3 4).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_0_6 : (histograms 3 3).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_0_7 : (histograms 3 2).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_0_8 : (histograms 3 1).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_0_9 : (histograms 3 0).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 0, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_0 : (histograms 4 9).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 0] ++ t))) = true := by
  apply all_cons 3 9 [0, 0, 1, 0, 0, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_1_0_0_0_0
  · exact scalar_part_0_0_1_0_0_0_1
  · exact scalar_part_0_0_1_0_0_0_2
  · exact scalar_part_0_0_1_0_0_0_3
  · exact scalar_part_0_0_1_0_0_0_4
  · exact scalar_part_0_0_1_0_0_0_5
  · exact scalar_part_0_0_1_0_0_0_6
  · exact scalar_part_0_0_1_0_0_0_7
  · exact scalar_part_0_0_1_0_0_0_8
  · exact scalar_part_0_0_1_0_0_0_9

private theorem scalar_part_0_0_1_0_0_1 : (histograms 4 8).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_2 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_3 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_4 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_5 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_6 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_7 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_8 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0_9 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_0 : (histograms 5 9).all
    (fun t => decide (Valid ([0, 0, 1, 0, 0] ++ t))) = true := by
  apply all_cons 4 9 [0, 0, 1, 0, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_1_0_0_0
  · exact scalar_part_0_0_1_0_0_1
  · exact scalar_part_0_0_1_0_0_2
  · exact scalar_part_0_0_1_0_0_3
  · exact scalar_part_0_0_1_0_0_4
  · exact scalar_part_0_0_1_0_0_5
  · exact scalar_part_0_0_1_0_0_6
  · exact scalar_part_0_0_1_0_0_7
  · exact scalar_part_0_0_1_0_0_8
  · exact scalar_part_0_0_1_0_0_9

private theorem scalar_part_0_0_1_0_1_0 : (histograms 4 8).all
    (fun t => decide (Valid ([0, 0, 1, 0, 1, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_1_1 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 1, 0, 1, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_1_2 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 1, 0, 1, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_1_3 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 1, 0, 1, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_1_4 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 1, 0, 1, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_1_5 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 1, 0, 1, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_1_6 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 1, 0, 1, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_1_7 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 1, 0, 1, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_1_8 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 1, 0, 1, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_1 : (histograms 5 8).all
    (fun t => decide (Valid ([0, 0, 1, 0, 1] ++ t))) = true := by
  apply all_cons 4 8 [0, 0, 1, 0, 1]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_1_0_1_0
  · exact scalar_part_0_0_1_0_1_1
  · exact scalar_part_0_0_1_0_1_2
  · exact scalar_part_0_0_1_0_1_3
  · exact scalar_part_0_0_1_0_1_4
  · exact scalar_part_0_0_1_0_1_5
  · exact scalar_part_0_0_1_0_1_6
  · exact scalar_part_0_0_1_0_1_7
  · exact scalar_part_0_0_1_0_1_8

private theorem scalar_part_0_0_1_0_2_0 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 1, 0, 2, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_2_1 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 1, 0, 2, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_2_2 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 1, 0, 2, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_2_3 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 1, 0, 2, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_2_4 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 1, 0, 2, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_2_5 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 1, 0, 2, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_2_6 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 1, 0, 2, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_2_7 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 1, 0, 2, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_2 : (histograms 5 7).all
    (fun t => decide (Valid ([0, 0, 1, 0, 2] ++ t))) = true := by
  apply all_cons 4 7 [0, 0, 1, 0, 2]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_1_0_2_0
  · exact scalar_part_0_0_1_0_2_1
  · exact scalar_part_0_0_1_0_2_2
  · exact scalar_part_0_0_1_0_2_3
  · exact scalar_part_0_0_1_0_2_4
  · exact scalar_part_0_0_1_0_2_5
  · exact scalar_part_0_0_1_0_2_6
  · exact scalar_part_0_0_1_0_2_7

private theorem scalar_part_0_0_1_0_3 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 1, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_4 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 1, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_5 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 1, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_6 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 1, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_7 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 1, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_8 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 1, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0_9 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 1, 0, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_0 : (histograms 6 9).all
    (fun t => decide (Valid ([0, 0, 1, 0] ++ t))) = true := by
  apply all_cons 5 9 [0, 0, 1, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_1_0_0
  · exact scalar_part_0_0_1_0_1
  · exact scalar_part_0_0_1_0_2
  · exact scalar_part_0_0_1_0_3
  · exact scalar_part_0_0_1_0_4
  · exact scalar_part_0_0_1_0_5
  · exact scalar_part_0_0_1_0_6
  · exact scalar_part_0_0_1_0_7
  · exact scalar_part_0_0_1_0_8
  · exact scalar_part_0_0_1_0_9

private theorem scalar_part_0_0_1_1_0_0 : (histograms 4 8).all
    (fun t => decide (Valid ([0, 0, 1, 1, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_0_1 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 1, 1, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_0_2 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 1, 1, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_0_3 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 1, 1, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_0_4 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 1, 1, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_0_5 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 1, 1, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_0_6 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 1, 1, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_0_7 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 1, 1, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_0_8 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 1, 1, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_0 : (histograms 5 8).all
    (fun t => decide (Valid ([0, 0, 1, 1, 0] ++ t))) = true := by
  apply all_cons 4 8 [0, 0, 1, 1, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_1_1_0_0
  · exact scalar_part_0_0_1_1_0_1
  · exact scalar_part_0_0_1_1_0_2
  · exact scalar_part_0_0_1_1_0_3
  · exact scalar_part_0_0_1_1_0_4
  · exact scalar_part_0_0_1_1_0_5
  · exact scalar_part_0_0_1_1_0_6
  · exact scalar_part_0_0_1_1_0_7
  · exact scalar_part_0_0_1_1_0_8

private theorem scalar_part_0_0_1_1_1_0 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 1, 1, 1, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_1_1 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 1, 1, 1, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_1_2 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 1, 1, 1, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_1_3 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 1, 1, 1, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_1_4 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 1, 1, 1, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_1_5 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 1, 1, 1, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_1_6 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 1, 1, 1, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_1_7 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 1, 1, 1, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_1 : (histograms 5 7).all
    (fun t => decide (Valid ([0, 0, 1, 1, 1] ++ t))) = true := by
  apply all_cons 4 7 [0, 0, 1, 1, 1]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_1_1_1_0
  · exact scalar_part_0_0_1_1_1_1
  · exact scalar_part_0_0_1_1_1_2
  · exact scalar_part_0_0_1_1_1_3
  · exact scalar_part_0_0_1_1_1_4
  · exact scalar_part_0_0_1_1_1_5
  · exact scalar_part_0_0_1_1_1_6
  · exact scalar_part_0_0_1_1_1_7

private theorem scalar_part_0_0_1_1_2 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 1, 1, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_3 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 1, 1, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_4 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 1, 1, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_5 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 1, 1, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_6 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 1, 1, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_7 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 1, 1, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1_8 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 1, 1, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_1 : (histograms 6 8).all
    (fun t => decide (Valid ([0, 0, 1, 1] ++ t))) = true := by
  apply all_cons 5 8 [0, 0, 1, 1]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_1_1_0
  · exact scalar_part_0_0_1_1_1
  · exact scalar_part_0_0_1_1_2
  · exact scalar_part_0_0_1_1_3
  · exact scalar_part_0_0_1_1_4
  · exact scalar_part_0_0_1_1_5
  · exact scalar_part_0_0_1_1_6
  · exact scalar_part_0_0_1_1_7
  · exact scalar_part_0_0_1_1_8

private theorem scalar_part_0_0_1_2_0_0 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 1, 2, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2_0_1 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 1, 2, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2_0_2 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 1, 2, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2_0_3 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 1, 2, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2_0_4 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 1, 2, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2_0_5 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 1, 2, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2_0_6 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 1, 2, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2_0_7 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 1, 2, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2_0 : (histograms 5 7).all
    (fun t => decide (Valid ([0, 0, 1, 2, 0] ++ t))) = true := by
  apply all_cons 4 7 [0, 0, 1, 2, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_1_2_0_0
  · exact scalar_part_0_0_1_2_0_1
  · exact scalar_part_0_0_1_2_0_2
  · exact scalar_part_0_0_1_2_0_3
  · exact scalar_part_0_0_1_2_0_4
  · exact scalar_part_0_0_1_2_0_5
  · exact scalar_part_0_0_1_2_0_6
  · exact scalar_part_0_0_1_2_0_7

private theorem scalar_part_0_0_1_2_1 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 1, 2, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2_2 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 1, 2, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2_3 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 1, 2, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2_4 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 1, 2, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2_5 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 1, 2, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2_6 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 1, 2, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2_7 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 1, 2, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_2 : (histograms 6 7).all
    (fun t => decide (Valid ([0, 0, 1, 2] ++ t))) = true := by
  apply all_cons 5 7 [0, 0, 1, 2]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_1_2_0
  · exact scalar_part_0_0_1_2_1
  · exact scalar_part_0_0_1_2_2
  · exact scalar_part_0_0_1_2_3
  · exact scalar_part_0_0_1_2_4
  · exact scalar_part_0_0_1_2_5
  · exact scalar_part_0_0_1_2_6
  · exact scalar_part_0_0_1_2_7

private theorem scalar_part_0_0_1_3_0 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 1, 3, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_3_1 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 1, 3, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_3_2 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 1, 3, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_3_3 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 1, 3, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_3_4 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 1, 3, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_3_5 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 1, 3, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_3_6 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 1, 3, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_3 : (histograms 6 6).all
    (fun t => decide (Valid ([0, 0, 1, 3] ++ t))) = true := by
  apply all_cons 5 6 [0, 0, 1, 3]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_1_3_0
  · exact scalar_part_0_0_1_3_1
  · exact scalar_part_0_0_1_3_2
  · exact scalar_part_0_0_1_3_3
  · exact scalar_part_0_0_1_3_4
  · exact scalar_part_0_0_1_3_5
  · exact scalar_part_0_0_1_3_6

private theorem scalar_part_0_0_1_4 : (histograms 6 5).all
    (fun t => decide (Valid ([0, 0, 1, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_5 : (histograms 6 4).all
    (fun t => decide (Valid ([0, 0, 1, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_6 : (histograms 6 3).all
    (fun t => decide (Valid ([0, 0, 1, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_7 : (histograms 6 2).all
    (fun t => decide (Valid ([0, 0, 1, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_8 : (histograms 6 1).all
    (fun t => decide (Valid ([0, 0, 1, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1_9 : (histograms 6 0).all
    (fun t => decide (Valid ([0, 0, 1, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_1 : (histograms 7 9).all
    (fun t => decide (Valid ([0, 0, 1] ++ t))) = true := by
  apply all_cons 6 9 [0, 0, 1]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_1_0
  · exact scalar_part_0_0_1_1
  · exact scalar_part_0_0_1_2
  · exact scalar_part_0_0_1_3
  · exact scalar_part_0_0_1_4
  · exact scalar_part_0_0_1_5
  · exact scalar_part_0_0_1_6
  · exact scalar_part_0_0_1_7
  · exact scalar_part_0_0_1_8
  · exact scalar_part_0_0_1_9

private theorem scalar_part_0_0_2_0_0_0 : (histograms 4 8).all
    (fun t => decide (Valid ([0, 0, 2, 0, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_0_1 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 2, 0, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_0_2 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 2, 0, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_0_3 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 2, 0, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_0_4 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 2, 0, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_0_5 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 2, 0, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_0_6 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 2, 0, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_0_7 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 2, 0, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_0_8 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 2, 0, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_0 : (histograms 5 8).all
    (fun t => decide (Valid ([0, 0, 2, 0, 0] ++ t))) = true := by
  apply all_cons 4 8 [0, 0, 2, 0, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_2_0_0_0
  · exact scalar_part_0_0_2_0_0_1
  · exact scalar_part_0_0_2_0_0_2
  · exact scalar_part_0_0_2_0_0_3
  · exact scalar_part_0_0_2_0_0_4
  · exact scalar_part_0_0_2_0_0_5
  · exact scalar_part_0_0_2_0_0_6
  · exact scalar_part_0_0_2_0_0_7
  · exact scalar_part_0_0_2_0_0_8

private theorem scalar_part_0_0_2_0_1_0 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 2, 0, 1, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_1_1 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 2, 0, 1, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_1_2 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 2, 0, 1, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_1_3 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 2, 0, 1, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_1_4 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 2, 0, 1, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_1_5 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 2, 0, 1, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_1_6 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 2, 0, 1, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_1_7 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 2, 0, 1, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_1 : (histograms 5 7).all
    (fun t => decide (Valid ([0, 0, 2, 0, 1] ++ t))) = true := by
  apply all_cons 4 7 [0, 0, 2, 0, 1]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_2_0_1_0
  · exact scalar_part_0_0_2_0_1_1
  · exact scalar_part_0_0_2_0_1_2
  · exact scalar_part_0_0_2_0_1_3
  · exact scalar_part_0_0_2_0_1_4
  · exact scalar_part_0_0_2_0_1_5
  · exact scalar_part_0_0_2_0_1_6
  · exact scalar_part_0_0_2_0_1_7

private theorem scalar_part_0_0_2_0_2 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 2, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_3 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 2, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_4 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 2, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_5 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 2, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_6 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 2, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_7 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 2, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0_8 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 2, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_0 : (histograms 6 8).all
    (fun t => decide (Valid ([0, 0, 2, 0] ++ t))) = true := by
  apply all_cons 5 8 [0, 0, 2, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_2_0_0
  · exact scalar_part_0_0_2_0_1
  · exact scalar_part_0_0_2_0_2
  · exact scalar_part_0_0_2_0_3
  · exact scalar_part_0_0_2_0_4
  · exact scalar_part_0_0_2_0_5
  · exact scalar_part_0_0_2_0_6
  · exact scalar_part_0_0_2_0_7
  · exact scalar_part_0_0_2_0_8

private theorem scalar_part_0_0_2_1_0_0 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 2, 1, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1_0_1 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 2, 1, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1_0_2 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 2, 1, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1_0_3 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 2, 1, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1_0_4 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 2, 1, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1_0_5 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 2, 1, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1_0_6 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 2, 1, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1_0_7 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 2, 1, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1_0 : (histograms 5 7).all
    (fun t => decide (Valid ([0, 0, 2, 1, 0] ++ t))) = true := by
  apply all_cons 4 7 [0, 0, 2, 1, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_2_1_0_0
  · exact scalar_part_0_0_2_1_0_1
  · exact scalar_part_0_0_2_1_0_2
  · exact scalar_part_0_0_2_1_0_3
  · exact scalar_part_0_0_2_1_0_4
  · exact scalar_part_0_0_2_1_0_5
  · exact scalar_part_0_0_2_1_0_6
  · exact scalar_part_0_0_2_1_0_7

private theorem scalar_part_0_0_2_1_1 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 2, 1, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1_2 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 2, 1, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1_3 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 2, 1, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1_4 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 2, 1, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1_5 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 2, 1, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1_6 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 2, 1, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1_7 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 2, 1, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_1 : (histograms 6 7).all
    (fun t => decide (Valid ([0, 0, 2, 1] ++ t))) = true := by
  apply all_cons 5 7 [0, 0, 2, 1]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_2_1_0
  · exact scalar_part_0_0_2_1_1
  · exact scalar_part_0_0_2_1_2
  · exact scalar_part_0_0_2_1_3
  · exact scalar_part_0_0_2_1_4
  · exact scalar_part_0_0_2_1_5
  · exact scalar_part_0_0_2_1_6
  · exact scalar_part_0_0_2_1_7

private theorem scalar_part_0_0_2_2_0 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 2, 2, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_2_1 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 2, 2, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_2_2 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 2, 2, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_2_3 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 2, 2, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_2_4 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 2, 2, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_2_5 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 2, 2, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_2_6 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 2, 2, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_2 : (histograms 6 6).all
    (fun t => decide (Valid ([0, 0, 2, 2] ++ t))) = true := by
  apply all_cons 5 6 [0, 0, 2, 2]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_2_2_0
  · exact scalar_part_0_0_2_2_1
  · exact scalar_part_0_0_2_2_2
  · exact scalar_part_0_0_2_2_3
  · exact scalar_part_0_0_2_2_4
  · exact scalar_part_0_0_2_2_5
  · exact scalar_part_0_0_2_2_6

private theorem scalar_part_0_0_2_3 : (histograms 6 5).all
    (fun t => decide (Valid ([0, 0, 2, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_4 : (histograms 6 4).all
    (fun t => decide (Valid ([0, 0, 2, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_5 : (histograms 6 3).all
    (fun t => decide (Valid ([0, 0, 2, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_6 : (histograms 6 2).all
    (fun t => decide (Valid ([0, 0, 2, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_7 : (histograms 6 1).all
    (fun t => decide (Valid ([0, 0, 2, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2_8 : (histograms 6 0).all
    (fun t => decide (Valid ([0, 0, 2, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_2 : (histograms 7 8).all
    (fun t => decide (Valid ([0, 0, 2] ++ t))) = true := by
  apply all_cons 6 8 [0, 0, 2]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_2_0
  · exact scalar_part_0_0_2_1
  · exact scalar_part_0_0_2_2
  · exact scalar_part_0_0_2_3
  · exact scalar_part_0_0_2_4
  · exact scalar_part_0_0_2_5
  · exact scalar_part_0_0_2_6
  · exact scalar_part_0_0_2_7
  · exact scalar_part_0_0_2_8

private theorem scalar_part_0_0_3_0_0_0 : (histograms 4 7).all
    (fun t => decide (Valid ([0, 0, 3, 0, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0_0_1 : (histograms 4 6).all
    (fun t => decide (Valid ([0, 0, 3, 0, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0_0_2 : (histograms 4 5).all
    (fun t => decide (Valid ([0, 0, 3, 0, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0_0_3 : (histograms 4 4).all
    (fun t => decide (Valid ([0, 0, 3, 0, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0_0_4 : (histograms 4 3).all
    (fun t => decide (Valid ([0, 0, 3, 0, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0_0_5 : (histograms 4 2).all
    (fun t => decide (Valid ([0, 0, 3, 0, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0_0_6 : (histograms 4 1).all
    (fun t => decide (Valid ([0, 0, 3, 0, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0_0_7 : (histograms 4 0).all
    (fun t => decide (Valid ([0, 0, 3, 0, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0_0 : (histograms 5 7).all
    (fun t => decide (Valid ([0, 0, 3, 0, 0] ++ t))) = true := by
  apply all_cons 4 7 [0, 0, 3, 0, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_3_0_0_0
  · exact scalar_part_0_0_3_0_0_1
  · exact scalar_part_0_0_3_0_0_2
  · exact scalar_part_0_0_3_0_0_3
  · exact scalar_part_0_0_3_0_0_4
  · exact scalar_part_0_0_3_0_0_5
  · exact scalar_part_0_0_3_0_0_6
  · exact scalar_part_0_0_3_0_0_7

private theorem scalar_part_0_0_3_0_1 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 3, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0_2 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 3, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0_3 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 3, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0_4 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 3, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0_5 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 3, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0_6 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 3, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0_7 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 3, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_0 : (histograms 6 7).all
    (fun t => decide (Valid ([0, 0, 3, 0] ++ t))) = true := by
  apply all_cons 5 7 [0, 0, 3, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_3_0_0
  · exact scalar_part_0_0_3_0_1
  · exact scalar_part_0_0_3_0_2
  · exact scalar_part_0_0_3_0_3
  · exact scalar_part_0_0_3_0_4
  · exact scalar_part_0_0_3_0_5
  · exact scalar_part_0_0_3_0_6
  · exact scalar_part_0_0_3_0_7

private theorem scalar_part_0_0_3_1_0 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 3, 1, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_1_1 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 3, 1, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_1_2 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 3, 1, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_1_3 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 3, 1, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_1_4 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 3, 1, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_1_5 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 3, 1, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_1_6 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 3, 1, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_1 : (histograms 6 6).all
    (fun t => decide (Valid ([0, 0, 3, 1] ++ t))) = true := by
  apply all_cons 5 6 [0, 0, 3, 1]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_3_1_0
  · exact scalar_part_0_0_3_1_1
  · exact scalar_part_0_0_3_1_2
  · exact scalar_part_0_0_3_1_3
  · exact scalar_part_0_0_3_1_4
  · exact scalar_part_0_0_3_1_5
  · exact scalar_part_0_0_3_1_6

private theorem scalar_part_0_0_3_2 : (histograms 6 5).all
    (fun t => decide (Valid ([0, 0, 3, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_3 : (histograms 6 4).all
    (fun t => decide (Valid ([0, 0, 3, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_4 : (histograms 6 3).all
    (fun t => decide (Valid ([0, 0, 3, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_5 : (histograms 6 2).all
    (fun t => decide (Valid ([0, 0, 3, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_6 : (histograms 6 1).all
    (fun t => decide (Valid ([0, 0, 3, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3_7 : (histograms 6 0).all
    (fun t => decide (Valid ([0, 0, 3, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_3 : (histograms 7 7).all
    (fun t => decide (Valid ([0, 0, 3] ++ t))) = true := by
  apply all_cons 6 7 [0, 0, 3]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_3_0
  · exact scalar_part_0_0_3_1
  · exact scalar_part_0_0_3_2
  · exact scalar_part_0_0_3_3
  · exact scalar_part_0_0_3_4
  · exact scalar_part_0_0_3_5
  · exact scalar_part_0_0_3_6
  · exact scalar_part_0_0_3_7

private theorem scalar_part_0_0_4_0_0 : (histograms 5 6).all
    (fun t => decide (Valid ([0, 0, 4, 0, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_4_0_1 : (histograms 5 5).all
    (fun t => decide (Valid ([0, 0, 4, 0, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_4_0_2 : (histograms 5 4).all
    (fun t => decide (Valid ([0, 0, 4, 0, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_4_0_3 : (histograms 5 3).all
    (fun t => decide (Valid ([0, 0, 4, 0, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_4_0_4 : (histograms 5 2).all
    (fun t => decide (Valid ([0, 0, 4, 0, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_4_0_5 : (histograms 5 1).all
    (fun t => decide (Valid ([0, 0, 4, 0, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_4_0_6 : (histograms 5 0).all
    (fun t => decide (Valid ([0, 0, 4, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_4_0 : (histograms 6 6).all
    (fun t => decide (Valid ([0, 0, 4, 0] ++ t))) = true := by
  apply all_cons 5 6 [0, 0, 4, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_4_0_0
  · exact scalar_part_0_0_4_0_1
  · exact scalar_part_0_0_4_0_2
  · exact scalar_part_0_0_4_0_3
  · exact scalar_part_0_0_4_0_4
  · exact scalar_part_0_0_4_0_5
  · exact scalar_part_0_0_4_0_6

private theorem scalar_part_0_0_4_1 : (histograms 6 5).all
    (fun t => decide (Valid ([0, 0, 4, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_4_2 : (histograms 6 4).all
    (fun t => decide (Valid ([0, 0, 4, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_4_3 : (histograms 6 3).all
    (fun t => decide (Valid ([0, 0, 4, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_4_4 : (histograms 6 2).all
    (fun t => decide (Valid ([0, 0, 4, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_4_5 : (histograms 6 1).all
    (fun t => decide (Valid ([0, 0, 4, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_4_6 : (histograms 6 0).all
    (fun t => decide (Valid ([0, 0, 4, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_4 : (histograms 7 6).all
    (fun t => decide (Valid ([0, 0, 4] ++ t))) = true := by
  apply all_cons 6 6 [0, 0, 4]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_4_0
  · exact scalar_part_0_0_4_1
  · exact scalar_part_0_0_4_2
  · exact scalar_part_0_0_4_3
  · exact scalar_part_0_0_4_4
  · exact scalar_part_0_0_4_5
  · exact scalar_part_0_0_4_6

private theorem scalar_part_0_0_5_0 : (histograms 6 5).all
    (fun t => decide (Valid ([0, 0, 5, 0] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_5_1 : (histograms 6 4).all
    (fun t => decide (Valid ([0, 0, 5, 1] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_5_2 : (histograms 6 3).all
    (fun t => decide (Valid ([0, 0, 5, 2] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_5_3 : (histograms 6 2).all
    (fun t => decide (Valid ([0, 0, 5, 3] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_5_4 : (histograms 6 1).all
    (fun t => decide (Valid ([0, 0, 5, 4] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_5_5 : (histograms 6 0).all
    (fun t => decide (Valid ([0, 0, 5, 5] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_5 : (histograms 7 5).all
    (fun t => decide (Valid ([0, 0, 5] ++ t))) = true := by
  apply all_cons 6 5 [0, 0, 5]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_5_0
  · exact scalar_part_0_0_5_1
  · exact scalar_part_0_0_5_2
  · exact scalar_part_0_0_5_3
  · exact scalar_part_0_0_5_4
  · exact scalar_part_0_0_5_5

private theorem scalar_part_0_0_6 : (histograms 7 4).all
    (fun t => decide (Valid ([0, 0, 6] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_7 : (histograms 7 3).all
    (fun t => decide (Valid ([0, 0, 7] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_8 : (histograms 7 2).all
    (fun t => decide (Valid ([0, 0, 8] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_9 : (histograms 7 1).all
    (fun t => decide (Valid ([0, 0, 9] ++ t))) = true := by decide +kernel

private theorem scalar_part_0_0_10 : (histograms 7 0).all
    (fun t => decide (Valid ([0, 0, 10] ++ t))) = true := by decide +kernel

theorem check_0_0 : (histograms 8 10).all
    (fun t => decide (Valid ([0, 0] ++ t))) = true := by
  apply all_cons 7 10 [0, 0]
  intro x hx
  interval_cases x
  · exact scalar_part_0_0_0
  · exact scalar_part_0_0_1
  · exact scalar_part_0_0_2
  · exact scalar_part_0_0_3
  · exact scalar_part_0_0_4
  · exact scalar_part_0_0_5
  · exact scalar_part_0_0_6
  · exact scalar_part_0_0_7
  · exact scalar_part_0_0_8
  · exact scalar_part_0_0_9
  · exact scalar_part_0_0_10
end Density160.Scalar
