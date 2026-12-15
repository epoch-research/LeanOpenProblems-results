import Submission.Flag7ResidualData
import Submission.Flag7Local.Batch00
import Submission.Flag7Local.Batch01
import Submission.Flag7Local.Batch02
import Submission.Flag7Local.Batch03
import Submission.Flag7Local.Batch04
import Submission.Flag7Local.Batch05
import Submission.Flag7Local.Batch06
import Submission.Flag7Local.Batch07
import Submission.Flag7Local.Batch08
import Submission.Flag7Local.Batch09
import Submission.Flag7Local.Batch10

set_option Elab.async false

/-!
# Verified exact uncolored seven-point SOS certificate

The 17 rational PSD blocks, all graph-theoretic target identities, a complete
107-graph catalog, and every exact residual coefficient are proved in the
imported modules. All sampling is with replacement; the final theorem applies
to arbitrary finite triangle-free simple graphs and nonnegative normalized
real vertex weights.
-/
namespace FiniteFlagAlgebra.Flag7Certificate
open Finset FiniteFlagAlgebra.Flag7 FiniteFlagAlgebra.Flag7Local
open FiniteFlagAlgebra.Flag7ResidualData
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The exact residual table is the actual difference between the target and
all seventeen flag blocks on every catalog representative. -/
theorem residual_exact : ∀ i : Fin 107,
    target ℚ (Flag7Catalog.representative i) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative i)) = residualValues i := by
  intro i
  fin_cases i
  · exact residual_000
  · exact residual_001
  · exact residual_002
  · exact residual_003
  · exact residual_004
  · exact residual_005
  · exact residual_006
  · exact residual_007
  · exact residual_008
  · exact residual_009
  · exact residual_010
  · exact residual_011
  · exact residual_012
  · exact residual_013
  · exact residual_014
  · exact residual_015
  · exact residual_016
  · exact residual_017
  · exact residual_018
  · exact residual_019
  · exact residual_020
  · exact residual_021
  · exact residual_022
  · exact residual_023
  · exact residual_024
  · exact residual_025
  · exact residual_026
  · exact residual_027
  · exact residual_028
  · exact residual_029
  · exact residual_030
  · exact residual_031
  · exact residual_032
  · exact residual_033
  · exact residual_034
  · exact residual_035
  · exact residual_036
  · exact residual_037
  · exact residual_038
  · exact residual_039
  · exact residual_040
  · exact residual_041
  · exact residual_042
  · exact residual_043
  · exact residual_044
  · exact residual_045
  · exact residual_046
  · exact residual_047
  · exact residual_048
  · exact residual_049
  · exact residual_050
  · exact residual_051
  · exact residual_052
  · exact residual_053
  · exact residual_054
  · exact residual_055
  · exact residual_056
  · exact residual_057
  · exact residual_058
  · exact residual_059
  · exact residual_060
  · exact residual_061
  · exact residual_062
  · exact residual_063
  · exact residual_064
  · exact residual_065
  · exact residual_066
  · exact residual_067
  · exact residual_068
  · exact residual_069
  · exact residual_070
  · exact residual_071
  · exact residual_072
  · exact residual_073
  · exact residual_074
  · exact residual_075
  · exact residual_076
  · exact residual_077
  · exact residual_078
  · exact residual_079
  · exact residual_080
  · exact residual_081
  · exact residual_082
  · exact residual_083
  · exact residual_084
  · exact residual_085
  · exact residual_086
  · exact residual_087
  · exact residual_088
  · exact residual_089
  · exact residual_090
  · exact residual_091
  · exact residual_092
  · exact residual_093
  · exact residual_094
  · exact residual_095
  · exact residual_096
  · exact residual_097
  · exact residual_098
  · exact residual_099
  · exact residual_100
  · exact residual_101
  · exact residual_102
  · exact residual_103
  · exact residual_104
  · exact residual_105
  · exact residual_106

/-- All 107 local coefficient inequalities have been kernel-checked. -/
theorem representative_check : RepresentativeCheck := by
  intro i
  fin_cases i
  · exact local_000
  · exact local_001
  · exact local_002
  · exact local_003
  · exact local_004
  · exact local_005
  · exact local_006
  · exact local_007
  · exact local_008
  · exact local_009
  · exact local_010
  · exact local_011
  · exact local_012
  · exact local_013
  · exact local_014
  · exact local_015
  · exact local_016
  · exact local_017
  · exact local_018
  · exact local_019
  · exact local_020
  · exact local_021
  · exact local_022
  · exact local_023
  · exact local_024
  · exact local_025
  · exact local_026
  · exact local_027
  · exact local_028
  · exact local_029
  · exact local_030
  · exact local_031
  · exact local_032
  · exact local_033
  · exact local_034
  · exact local_035
  · exact local_036
  · exact local_037
  · exact local_038
  · exact local_039
  · exact local_040
  · exact local_041
  · exact local_042
  · exact local_043
  · exact local_044
  · exact local_045
  · exact local_046
  · exact local_047
  · exact local_048
  · exact local_049
  · exact local_050
  · exact local_051
  · exact local_052
  · exact local_053
  · exact local_054
  · exact local_055
  · exact local_056
  · exact local_057
  · exact local_058
  · exact local_059
  · exact local_060
  · exact local_061
  · exact local_062
  · exact local_063
  · exact local_064
  · exact local_065
  · exact local_066
  · exact local_067
  · exact local_068
  · exact local_069
  · exact local_070
  · exact local_071
  · exact local_072
  · exact local_073
  · exact local_074
  · exact local_075
  · exact local_076
  · exact local_077
  · exact local_078
  · exact local_079
  · exact local_080
  · exact local_081
  · exact local_082
  · exact local_083
  · exact local_084
  · exact local_085
  · exact local_086
  · exact local_087
  · exact local_088
  · exact local_089
  · exact local_090
  · exact local_091
  · exact local_092
  · exact local_093
  · exact local_094
  · exact local_095
  · exact local_096
  · exact local_097
  · exact local_098
  · exact local_099
  · exact local_100
  · exact local_101
  · exact local_102
  · exact local_103
  · exact local_104
  · exact local_105
  · exact local_106

/-- Every simple triangle-free seven-position table has one of the exact
listed residuals, including tables obtained from repeated vertex samples. -/
theorem local_residual_in_table (D : Configuration (Fin 7) Unit)
    (hs : D.Simple) (ht : D.TriangleFree) : ∃ i : Fin 107,
    target ℚ D - (∑ b, (blocks b).coefficient D) = residualValues i := by
  obtain ⟨i, π, hD⟩ := Flag7Catalog.configuration_covered D hs ht
  refine ⟨i, ?_⟩
  rw [hD, target_invariant]
  simp_rw [block_coefficient_invariant]
  exact residual_exact i

/-- **The exact 19/80 inequality for every finite weighted triangle-free graph.**
The five motif densities are induced densities with replacement, and `rho`
is the weighted ordered edge density. -/
theorem weighted_triangle_free_19over80
    {V : Type*} [Fintype V] (wt : V → ℝ)
    (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    let H := Configuration.ofSimpleGraph G (fun _ => ())
    (3 / 2 : ℝ) * (rho wt H)^2 - (6 / 25) * rho wt H ≤
      C4 wt H + (1 / 2) * M4 wt H + (19 / 80) * (D1 wt H + D2 wt H + D3 wt H) := by
  exact weighted_inequality_of_representative_check representative_check wt hwt hunit G hG

/-- The same theorem with ρ displayed explicitly as the conventional ordered
weighted adjacency sum. -/
theorem weighted_triangle_free_19over80_edgeSum
    {V : Type*} [Fintype V] (wt : V → ℝ)
    (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    let H := Configuration.ofSimpleGraph G (fun _ => ())
    let e : ℝ := ∑ x : V, ∑ y : V, wt x * wt y * (if G.Adj x y then 1 else 0)
    (3 / 2 : ℝ) * e^2 - (6 / 25) * e ≤
      C4 wt H + (1 / 2) * M4 wt H + (19 / 80) * (D1 wt H + D2 wt H + D3 wt H) := by
  have h := weighted_triangle_free_19over80 wt hwt hunit G hG
  dsimp only at h ⊢
  rw [← rho_simpleGraph wt hunit G]
  exact h

end FiniteFlagAlgebra.Flag7Certificate
